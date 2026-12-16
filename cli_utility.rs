use std::collections::{BTreeMap, HashMap};
use std::env;
use std::fmt;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

// ============================================================================
// 1. Error Handling Module
// ============================================================================

#[derive(Debug)]
enum EngineError {
    Io(io::Error),
    Parse(String),
    Eval(String),
    Usage(String),
}

impl fmt::Display for EngineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EngineError::Io(err) => write!(f, "I/O error: {}", err),
            EngineError::Parse(msg) => write!(f, "Parse error: {}", msg),
            EngineError::Eval(msg) => write!(f, "Evaluation error: {}", msg),
            EngineError::Usage(msg) => write!(f, "Usage error: {}", msg),
        }
    }
}

impl std::error::Error for EngineError {}

impl From<io::Error> for EngineError {
    fn from(err: io::Error) -> Self {
        EngineError::Io(err)
    }
}

type EngineResult<T> = Result<T, EngineError>;

// ============================================================================
// 2. CLI Configuration Module
// ============================================================================

#[derive(Debug, Clone, PartialEq)]
enum CommandMode {
    Eval {
        expression: String,
        vars: Vec<(String, f64)>,
    },
    AnalyzeCsv {
        input_path: PathBuf,
        delimiter: char,
        output_path: Option<PathBuf>,
        filter_col: Option<String>,
        filter_min: Option<f64>,
        sort_by: Option<String>,
        descending: bool,
    },
    Benchmark {
        iterations: usize,
        seed: u64,
    },
    Help,
}

impl CommandMode {
    fn from_args<I>(mut args: I) -> EngineResult<Self>
    where
        I: Iterator<Item = String>,
    {
        let _program_name = args.next();
        let Some(subcmd) = args.next() else {
            return Ok(CommandMode::Help);
        };

        match subcmd.as_str() {
            "-h" | "--help" | "help" => Ok(CommandMode::Help),
            "eval" => {
                let mut expr_parts = Vec::new();
                let mut vars = Vec::new();
                while let Some(arg) = args.next() {
                    if arg == "--var" {
                        let pair = args
                            .next()
                            .ok_or_else(|| EngineError::Usage("--var requires NAME=VALUE".into()))?;
                        vars.push(parse_var_assignment(&pair)?);
                    } else if let Some(rest) = arg.strip_prefix("--var=") {
                        vars.push(parse_var_assignment(rest)?);
                    } else {
                        expr_parts.push(arg);
                    }
                }
                if expr_parts.is_empty() {
                    return Err(EngineError::Usage(
                        "eval requires an expression, e.g. forge_engine eval \"2 + 3 * 4\"".into(),
                    ));
                }
                Ok(CommandMode::Eval {
                    expression: expr_parts.join(" "),
                    vars,
                })
            }
            "analyze" => {
                let mut input_path: Option<PathBuf> = None;
                let mut output_path: Option<PathBuf> = None;
                let mut delimiter: char = ',';
                let mut filter_col: Option<String> = None;
                let mut filter_min: Option<f64> = None;
                let mut sort_by: Option<String> = None;
                let mut descending = false;

                while let Some(arg) = args.next() {
                    match arg.as_str() {
                        "--input" | "-i" => {
                            let p = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--input requires a path".into()))?;
                            input_path = Some(PathBuf::from(p));
                        }
                        "--output" | "-o" => {
                            let p = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--output requires a path".into()))?;
                            output_path = Some(PathBuf::from(p));
                        }
                        "--delim" | "-d" => {
                            let d = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--delim requires a char".into()))?;
                            let mut chars = d.chars();
                            delimiter = chars
                                .next()
                                .ok_or_else(|| EngineError::Usage("empty delimiter".into()))?;
                            if chars.next().is_some() {
                                return Err(EngineError::Usage(
                                    "delimiter must be a single character".into(),
                                ));
                            }
                        }
                        "--filter-min" => {
                            let col = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--filter-min requires COLUMN".into()))?;
                            let val_str = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--filter-min requires VALUE".into()))?;
                            let val: f64 = val_str.parse().map_err(|_| {
                                EngineError::Usage(format!("invalid float for filter: {}", val_str))
                            })?;
                            filter_col = Some(col);
                            filter_min = Some(val);
                        }
                        "--sort-by" => {
                            let col = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--sort-by requires COLUMN".into()))?;
                            sort_by = Some(col);
                        }
                        "--desc" => descending = true,
                        other => {
                            if input_path.is_none() && !other.starts_with('-') {
                                input_path = Some(PathBuf::from(other));
                            } else {
                                return Err(EngineError::Usage(format!("unknown flag: {}", other)));
                            }
                        }
                    }
                }

                let input_path = input_path
                    .ok_or_else(|| EngineError::Usage("analyze requires an input CSV file".into()))?;

                Ok(CommandMode::AnalyzeCsv {
                    input_path,
                    delimiter,
                    output_path,
                    filter_col,
                    filter_min,
                    sort_by,
                    descending,
                })
            }
            "bench" => {
                let mut iterations: usize = 250_000;
                let mut seed: u64 = 0x5EED_C0DE_1234_5678;
                while let Some(arg) = args.next() {
                    match arg.as_str() {
                        "--iters" | "-n" => {
                            let n = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--iters requires count".into()))?;
                            iterations = n.parse().map_err(|_| {
                                EngineError::Usage(format!("invalid integer for --iters: {}", n))
                            })?;
                        }
                        "--seed" | "-s" => {
                            let s = args
                                .next()
                                .ok_or_else(|| EngineError::Usage("--seed requires u64".into()))?;
                            seed = s.parse().map_err(|_| {
                                EngineError::Usage(format!("invalid u64 for --seed: {}", s))
                            })?;
                        }
                        other => {
                            return Err(EngineError::Usage(format!("unknown bench flag: {}", other)));
                        }
                    }
                }
                Ok(CommandMode::Benchmark { iterations, seed })
            }
            unknown => Err(EngineError::Usage(format!(
                "unknown subcommand '{}'. Run with --help for usage.",
                unknown
            ))),
        }
    }
}

fn parse_var_assignment(raw: &str) -> EngineResult<(String, f64)> {
    let Some((name, val_str)) = raw.split_once('=') else {
        return Err(EngineError::Usage(format!(
            "variable assignment '{}' must match NAME=VALUE",
            raw
        )));
    };
    let name = name.trim();
    if name.is_empty()
        || !name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(EngineError::Usage(format!(
            "invalid variable name '{}'",
            name
        )));
    }
    let val: f64 = val_str.trim().parse().map_err(|_| {
        EngineError::Usage(format!("invalid numeric value '{}' for '{}'", val_str, name))
    })?;
    Ok((name.to_string(), val))
}

// ============================================================================
// 3. Lexer, AST, Parser & Evaluator Module
// ============================================================================

#[derive(Debug, Clone, PartialEq)]
enum Token {
    Number(f64),
    Ident(String),
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Caret,
    LParen,
    RParen,
    Comma,
    Eof,
}

struct Lexer<'a> {
    input: &'a str,
    pos: usize,
}

impl<'a> Lexer<'a> {
    fn new(input: &'a str) -> Self {
        Self { input, pos: 0 }
    }

    fn peek_char(&self) -> Option<char> {
        self.input[self.pos..].chars().next()
    }

    fn next_char(&mut self) -> Option<char> {
        let ch = self.peek_char()?;
        self.pos += ch.len_utf8();
        Some(ch)
    }

    fn skip_whitespace(&mut self) {
        while let Some(ch) = self.peek_char() {
            if ch.is_whitespace() {
                self.next_char();
            } else {
                break;
            }
        }
    }

    fn read_number(&mut self, first: char) -> EngineResult<f64> {
        let start = self.pos - first.len_utf8();
        let mut seen_dot = first == '.';
        let mut seen_exp = false;

        while let Some(ch) = self.peek_char() {
            if ch.is_ascii_digit() || ch == '_' {
                self.next_char();
            } else if ch == '.' && !seen_dot && !seen_exp {
                seen_dot = true;
                self.next_char();
            } else if (ch == 'e' || ch == 'E') && !seen_exp {
                seen_exp = true;
                self.next_char();
                if let Some(sign) = self.peek_char() {
                    if sign == '+' || sign == '-' {
                        self.next_char();
                    }
                }
            } else {
                break;
            }
        }

        let raw_slice = &self.input[start..self.pos];
        let cleaned: String = raw_slice.chars().filter(|&c| c != '_').collect();
        cleaned
            .parse::<f64>()
            .map_err(|_| EngineError::Parse(format!("invalid number literal '{}'", raw_slice)))
    }

    fn read_ident(&mut self, first: char) -> String {
        let mut ident = String::new();
        ident.push(first);
        while let Some(ch) = self.peek_char() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                ident.push(ch);
                self.next_char();
            } else {
                break;
            }
        }
        ident
    }

    fn tokenize(&mut self) -> EngineResult<Vec<Token>> {
        let mut tokens = Vec::new();
        loop {
            self.skip_whitespace();
            let Some(ch) = self.next_char() else {
                tokens.push(Token::Eof);
                break;
            };

            if ch.is_ascii_digit() || ch == '.' {
                let num = self.read_number(ch)?;
                tokens.push(Token::Number(num));
            } else if ch.is_ascii_alphabetic() || ch == '_' {
                let ident = self.read_ident(ch);
                tokens.push(Token::Ident(ident));
            } else {
                match ch {
                    '+' => tokens.push(Token::Plus),
                    '-' => tokens.push(Token::Minus),
                    '*' => tokens.push(Token::Star),
                    '/' => tokens.push(Token::Slash),
                    '%' => tokens.push(Token::Percent),
                    '^' => tokens.push(Token::Caret),
                    '(' => tokens.push(Token::LParen),
                    ')' => tokens.push(Token::RParen),
                    ',' => tokens.push(Token::Comma),
                    other => {
                        return Err(EngineError::Parse(format!(
                            "unexpected character '{}' at byte offset {}",
                            other, self.pos
                        )));
                    }
                }
            }
        }
        Ok(tokens)
    }
}

#[derive(Debug, Clone)]
enum Expr {
    Literal(f64),
    Variable(String),
    UnaryMinus(Box<Expr>),
    Binary {
        left: Box<Expr>,
        op: BinOp,
        right: Box<Expr>,
    },
    Call {
        func: String,
        args: Vec<Expr>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
}

struct Parser {
    tokens: Vec<Token>,
    cursor: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, cursor: 0 }
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.cursor).unwrap_or(&Token::Eof)
    }

    fn advance(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.cursor < self.tokens.len() {
            self.cursor += 1;
        }
        tok
    }

    fn parse_program(&mut self) -> EngineResult<Expr> {
        let expr = self.parse_additive()?;
        if *self.peek() != Token::Eof {
            return Err(EngineError::Parse(format!(
                "unexpected trailing token {:?}",
                self.peek()
            )));
        }
        Ok(expr)
    }

    fn parse_additive(&mut self) -> EngineResult<Expr> {
        let mut node = self.parse_multiplicative()?;
        loop {
            let op = match self.peek() {
                Token::Plus => BinOp::Add,
                Token::Minus => BinOp::Sub,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_multiplicative()?;
            node = Expr::Binary {
                left: Box::new(node),
                op,
                right: Box::new(rhs),
            };
        }
        Ok(node)
    }

    fn parse_multiplicative(&mut self) -> EngineResult<Expr> {
        let mut node = self.parse_power()?;
        loop {
            let op = match self.peek() {
                Token::Star => BinOp::Mul,
                Token::Slash => BinOp::Div,
                Token::Percent => BinOp::Mod,
                _ => break,
            };
            self.advance();
            let rhs = self.parse_power()?;
            node = Expr::Binary {
                left: Box::new(node),
                op,
                right: Box::new(rhs),
            };
        }
        Ok(node)
    }

    fn parse_power(&mut self) -> EngineResult<Expr> {
        let base = self.parse_unary()?;
        if *self.peek() == Token::Caret {
            self.advance();
            // Right-associative exponentiation: a ^ b ^ c == a ^ (b ^ c)
            let exponent = self.parse_power()?;
            return Ok(Expr::Binary {
                left: Box::new(base),
                op: BinOp::Pow,
                right: Box::new(exponent),
            });
        }
        Ok(base)
    }

    fn parse_unary(&mut self) -> EngineResult<Expr> {
        if *self.peek() == Token::Minus {
            self.advance();
            let inner = self.parse_unary()?;
            return Ok(Expr::UnaryMinus(Box::new(inner)));
        }
        if *self.peek() == Token::Plus {
            self.advance();
            return self.parse_unary();
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> EngineResult<Expr> {
        match self.advance() {
            Token::Number(val) => Ok(Expr::Literal(val)),
            Token::Ident(name) => {
                if *self.peek() == Token::LParen {
                    self.advance(); // consume '('
                    let mut args = Vec::new();
                    if *self.peek() != Token::RParen {
                        loop {
                            args.push(self.parse_additive()?);
                            if *self.peek() == Token::Comma {
                                self.advance();
                            } else {
                                break;
                            }
                        }
                    }
                    if self.advance() != Token::RParen {
                        return Err(EngineError::Parse(format!(
                            "expected ')' after arguments to function '{}'",
                            name
                        )));
                    }
                    Ok(Expr::Call { func: name, args })
                } else {
                    Ok(Expr::Variable(name))
                }
            }
            Token::LParen => {
                let inner = self.parse_additive()?;
                if self.advance() != Token::RParen {
                    return Err(EngineError::Parse("expected closing ')'".into()));
                }
                Ok(inner)
            }
            other => Err(EngineError::Parse(format!(
                "expected number, identifier, or '(', found {:?}",
                other
            ))),
        }
    }
}

struct EvalContext {
    vars: HashMap<String, f64>,
}

impl EvalContext {
    fn new(custom_vars: &[(String, f64)]) -> Self {
        let mut vars = HashMap::new();
        vars.insert("pi".to_string(), std::f64::consts::PI);
        vars.insert("e".to_string(), std::f64::consts::E);
        vars.insert("tau".to_string(), std::f64::consts::TAU);
        for (k, v) in custom_vars {
            vars.insert(k.clone(), *v);
        }
        Self { vars }
    }

    fn eval(&self, expr: &Expr) -> EngineResult<f64> {
        match expr {
            Expr::Literal(v) => Ok(*v),
            Expr::Variable(name) => self
                .vars
                .get(name)
                .copied()
                .ok_or_else(|| EngineError::Eval(format!("undefined variable '{}'", name))),
            Expr::UnaryMinus(inner) => Ok(-self.eval(inner)?),
            Expr::Binary { left, op, right } => {
                let lhs = self.eval(left)?;
                let rhs = self.eval(right)?;
                match op {
                    BinOp::Add => Ok(lhs + rhs),
                    BinOp::Sub => Ok(lhs - rhs),
                    BinOp::Mul => Ok(lhs * rhs),
                    BinOp::Div => {
                        if rhs == 0.0 {
                            Err(EngineError::Eval("division by zero".into()))
                        } else {
                            Ok(lhs / rhs)
                        }
                    }
                    BinOp::Mod => {
                        if rhs == 0.0 {
                            Err(EngineError::Eval("modulo by zero".into()))
                        } else {
                            Ok(lhs % rhs)
                        }
                    }
                    BinOp::Pow => Ok(lhs.powf(rhs)),
                }
            }
            Expr::Call { func, args } => self.eval_fn(func, args),
        }
    }

    fn eval_fn(&self, func: &str, args: &[Expr]) -> EngineResult<f64> {
        let mut evaluated_args = Vec::with_capacity(args.len());
        for a in args {
            evaluated_args.push(self.eval(a)?);
        }

        match func.to_ascii_lowercase().as_str() {
            "sqrt" => {
                require_arity(func, &evaluated_args, 1)?;
                if evaluated_args[0] < 0.0 {
                    return Err(EngineError::Eval("sqrt of negative number".into()));
                }
                Ok(evaluated_args[0].sqrt())
            }
            "abs" => {
                require_arity(func, &evaluated_args, 1)?;
                Ok(evaluated_args[0].abs())
            }
            "sin" => {
                require_arity(func, &evaluated_args, 1)?;
                Ok(evaluated_args[0].sin())
            }
            "cos" => {
                require_arity(func, &evaluated_args, 1)?;
                Ok(evaluated_args[0].cos())
            }
            "tan" => {
                require_arity(func, &evaluated_args, 1)?;
                Ok(evaluated_args[0].tan())
            }
            "ln" => {
                require_arity(func, &evaluated_args, 1)?;
                if evaluated_args[0] <= 0.0 {
                    return Err(EngineError::Eval("ln requires positive argument".into()));
                }
                Ok(evaluated_args[0].ln())
            }
            "log10" => {
                require_arity(func, &evaluated_args, 1)?;
                if evaluated_args[0] <= 0.0 {
                    return Err(EngineError::Eval("log10 requires positive argument".into()));
                }
                Ok(evaluated_args[0].log10())
            }
            "floor" => {
                require_arity(func, &evaluated_args, 1)?;
                Ok(evaluated_args[0].floor())
            }
            "ceil" => {
                require_arity(func, &evaluated_args, 1)?;
                Ok(evaluated_args[0].ceil())
            }
            "round" => {
                require_arity(func, &evaluated_args, 1)?;
                Ok(evaluated_args[0].round())
            }
            "min" => {
                if evaluated_args.is_empty() {
                    return Err(EngineError::Eval("min requires at least 1 argument".into()));
                }
                Ok(evaluated_args
                    .into_iter()
                    .fold(f64::INFINITY, f64::min))
            }
            "max" => {
                if evaluated_args.is_empty() {
                    return Err(EngineError::Eval("max requires at least 1 argument".into()));
                }
                Ok(evaluated_args
                    .into_iter()
                    .fold(f64::NEG_INFINITY, f64::max))
            }
            "clamp" => {
                require_arity(func, &evaluated_args, 3)?;
                let (x, lo, hi) = (evaluated_args[0], evaluated_args[1], evaluated_args[2]);
                if lo > hi {
                    return Err(EngineError::Eval("clamp min must not exceed max".into()));
                }
                Ok(x.clamp(lo, hi))
            }
            "hypot" => {
                require_arity(func, &evaluated_args, 2)?;
                Ok(evaluated_args[0].hypot(evaluated_args[1]))
            }
            _ => Err(EngineError::Eval(format!("unknown function '{}'", func))),
        }
    }
}

fn require_arity(func: &str, args: &[f64], expected: usize) -> EngineResult<()> {
    if args.len() != expected {
        Err(EngineError::Eval(format!(
            "function '{}' expects {} argument(s), got {}",
            func,
            expected,
            args.len()
        )))
    } else {
        Ok(())
    }
}

fn evaluate_expression(source: &str, vars: &[(String, f64)]) -> EngineResult<f64> {
    let mut lexer = Lexer::new(source);
    let tokens = lexer.tokenize()?;
    let mut parser = Parser::new(tokens);
    let ast = parser.parse_program()?;
    let ctx = EvalContext::new(vars);
    ctx.eval(&ast)
}

// ============================================================================
// 4. Tabular CSV & Numeric Analytics Module
// ============================================================================

#[derive(Debug, Clone)]
struct DataTable {
    headers: Vec<String>,
    rows: Vec<Vec<String>>,
}

impl DataTable {
    fn from_csv_file(path: &Path, delimiter: char) -> EngineResult<Self> {
        let file = File::open(path)?;
        let reader = BufReader::new(file);
        let mut lines = reader.lines();

        let header_line = lines
            .next()
            .ok_or_else(|| EngineError::Parse("CSV file is empty".into()))??;
        let headers = split_csv_row(&header_line, delimiter);
        if headers.is_empty() {
            return Err(EngineError::Parse("CSV header row has no columns".into()));
        }

        let expected_cols = headers.len();
        let mut rows = Vec::new();
        for (idx, line_res) in lines.enumerate() {
            let line = line_res?;
            if line.trim().is_empty() {
                continue;
            }
            let cells = split_csv_row(&line, delimiter);
            if cells.len() != expected_cols {
                return Err(EngineError::Parse(format!(
                    "row {} has {} columns, expected {}",
                    idx + 2,
                    cells.len(),
                    expected_cols
                )));
            }
            rows.push(cells);
        }

        Ok(Self { headers, rows })
    }

    fn column_index(&self, name: &str) -> Option<usize> {
        self.headers.iter().position(|h| h == name)
    }

    fn filter_min(&mut self, col_name: &str, min_val: f64) -> EngineResult<()> {
        let col_idx = self
            .column_index(col_name)
            .ok_or_else(|| EngineError::Eval(format!("unknown column '{}'", col_name)))?;

        let mut kept = Vec::with_capacity(self.rows.len());
        for row in self.rows.drain(..) {
            if let Ok(num) = row[col_idx].trim().parse::<f64>() {
                if num >= min_val {
                    kept.push(row);
                }
            }
        }
        self.rows = kept;
        Ok(())
    }

    fn sort_by_column(&mut self, col_name: &str, descending: bool) -> EngineResult<()> {
        let col_idx = self
            .column_index(col_name)
            .ok_or_else(|| EngineError::Eval(format!("unknown column '{}'", col_name)))?;

        self.rows.sort_by(|a, b| {
            let sa = a[col_idx].trim();
            let sb = b[col_idx].trim();
            let ord = match (sa.parse::<f64>(), sb.parse::<f64>()) {
                (Ok(na), Ok(nb)) => na.partial_cmp(&nb).unwrap_or(std::cmp::Ordering::Equal),
                _ => sa.cmp(sb),
            };
            if descending {
                ord.reverse()
            } else {
                ord
            }
        });
        Ok(())
    }

    fn numeric_column_stats(&self, col_idx: usize) -> Option<ColumnStats> {
        let mut values: Vec<f64> = Vec::new();
        for row in &self.rows {
            if let Some(cell) = row.get(col_idx) {
                if let Ok(v) = cell.trim().parse::<f64>() {
                    if v.is_finite() {
                        values.push(v);
                    }
                }
            }
        }
        if values.is_empty() {
            return None;
        }
        Some(compute_stats(&mut values))
    }

    fn write_csv(&self, path: &Path, delimiter: char) -> EngineResult<()> {
        let file = File::create(path)?;
        let mut writer = BufWriter::new(file);
        writeln!(
            writer,
            "{}",
            self.headers
                .iter()
                .map(|h| format_csv_cell(h, delimiter))
                .collect::<Vec<_>>()
                .join(&delimiter.to_string())
        )?;
        for row in &self.rows {
            writeln!(
                writer,
                "{}",
                row.iter()
                    .map(|c| format_csv_cell(c, delimiter))
                    .collect::<Vec<_>>()
                    .join(&delimiter.to_string())
            )?;
        }
        writer.flush()?;
        Ok(())
    }
}

#[derive(Debug, Clone)]
struct ColumnStats {
    count: usize,
    sum: f64,
    mean: f64,
    std_dev: f64,
    min: f64,
    median: f64,
    max: f64,
}

fn compute_stats(values: &mut [f64]) -> ColumnStats {
    values.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let count = values.len();
    let sum: f64 = values.iter().sum();
    let mean = sum / (count as f64);

    let variance = if count > 1 {
        values
            .iter()
            .map(|v| {
                let diff = v - mean;
                diff * diff
            })
            .sum::<f64>()
            / ((count - 1) as f64)
    } else {
        0.0
    };
    let std_dev = variance.sqrt();

    let min = values[0];
    let max = values[count - 1];
    let median = if count % 2 == 1 {
        values[count / 2]
    } else {
        (values[count / 2 - 1] + values[count / 2]) / 2.0
    };

    ColumnStats {
        count,
        sum,
        mean,
        std_dev,
        min,
        median,
        max,
    }
}

fn split_csv_row(line: &str, delimiter: char) -> Vec<String> {
    let mut fields = Vec::new();
    let mut current = String::new();
    let mut in_quotes = false;
    let mut chars = line.chars().peekable();

    while let Some(ch) = chars.next() {
        if ch == '"' {
            if in_quotes && chars.peek() == Some(&'"') {
                current.push('"');
                chars.next();
            } else {
                in_quotes = !in_quotes;
            }
        } else if ch == delimiter && !in_quotes {
            fields.push(current.trim().to_string());
            current = String::new();
        } else {
            current.push(ch);
        }
    }
    fields.push(current.trim().to_string());
    fields
}

fn format_csv_cell(cell: &str, delimiter: char) -> String {
    let needs_quotes =
        cell.contains(delimiter) || cell.contains('"') || cell.contains('\n') || cell.contains('\r');
    if !needs_quotes {
        return cell.to_string();
    }
    let escaped = cell.replace('"', "\"\"");
    format!("\"{}\"", escaped)
}

// ============================================================================
// 5. Deterministic PRNG & Benchmark Engine Module
// ============================================================================

struct XorShift64Star {
    state: u64,
}

impl XorShift64Star {
    fn new(seed: u64) -> Self {
        let initial = if seed == 0 { 0x9E37_79B9_7F4A_7C15 } else { seed };
        Self { state: initial }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn next_unit_f64(&mut self) -> f64 {
        let upper = (self.next_u64() >> 11) as f64;
        upper / ((1u64 << 53) as f64)
    }
}

fn run_benchmark(iterations: usize, seed: u64) -> EngineResult<()> {
    let start = Instant::now();
    let mut rng = XorShift64Star::new(seed);
    let mut histogram: BTreeMap<usize, usize> = BTreeMap::new();
    let mut accumulator: f64 = 0.0;

    for _ in 0..iterations {
        let x = rng.next_unit_f64() * 2.0 - 1.0;
        let y = rng.next_unit_f64() * 2.0 - 1.0;
        let r = x.hypot(y);
        let sample = (r * 10.0).sin().abs();
        accumulator += sample;

        let bucket = ((rng.next_unit_f64()) * 10.0).floor() as usize;
        let bucket = bucket.min(9);
        *histogram.entry(bucket).or_insert(0) += 1;
    }

    let elapsed = start.elapsed();
    let ops_per_sec = if elapsed.as_secs_f64() > 0.0 {
        (iterations as f64) / elapsed.as_secs_f64()
    } else {
        0.0
    };

    println!("Benchmark Summary");
    println!("-----------------");
    println!("Iterations : {}", iterations);
    println!("Seed       : {}", seed);
    println!("Elapsed    : {:.4?}", elapsed);
    println!("Throughput : {:.0} iter/s", ops_per_sec);
    println!("Checksum   : {:.6}", accumulator);
    println!("\nBucket Distribution (0..10):");
    for (bucket, count) in &histogram {
        let pct = (*count as f64 / iterations.max(1) as f64) * 100.0;
        println!("  [{}]: {:>8} ({:>5.2}%)", bucket, count, pct);
    }

    Ok(())
}

// ============================================================================
// 6. Report Formatting & Entrypoint
// ============================================================================

fn print_help() {
    println!(
        "\
forge_engine - Expression Evaluator, CSV Analytics & Benchmark CLI

USAGE:
  forge_engine eval <EXPRESSION> [--var NAME=VALUE]...
  forge_engine analyze <FILE.csv> [--delim CHAR] [--filter-min COL VAL] [--sort-by COL] [--desc] [--output OUT.csv]
  forge_engine bench [--iters N] [--seed SEED]
  forge_engine --help

EXAMPLES:
  forge_engine eval \"(sin(pi / 4) + cos(pi / 4)) * 10 ^ 2\"
  forge_engine eval \"hypot(dx, dy) / max(1, dt)\" --var dx=3 --var dy=4 --var dt=2
  forge_engine analyze metrics.csv --filter-min latency_ms 12.5 --sort-by latency_ms --desc
  forge_engine bench --iters 500000 --seed 42
"
    );
}

fn execute_analyze(
    input_path: &Path,
    delimiter: char,
    output_path: Option<&Path>,
    filter_col: Option<&str>,
    filter_min: Option<f64>,
    sort_by: Option<&str>,
    descending: bool,
) -> EngineResult<()> {
    let mut table = DataTable::from_csv_file(input_path, delimiter)?;

    if let (Some(col), Some(min_val)) = (filter_col, filter_min) {
        table.filter_min(col, min_val)?;
    }
    if let Some(col) = sort_by {
        table.sort_by_column(col, descending)?;
    }

    println!("File      : {}", input_path.display());
    println!("Columns   : {}", table.headers.len());
    println!("Rows Kept : {}", table.rows.len());
    println!();

    for (idx, header) in table.headers.iter().enumerate() {
        if let Some(stats) = table.numeric_column_stats(idx) {
            println!("Column '{}' (numeric):", header);
            println!(
                "  count={} sum={:.4} mean={:.4} std={:.4}",
                stats.count, stats.sum, stats.mean, stats.std_dev
            );
            println!(
                "  min={:.4} median={:.4} max={:.4}",
                stats.min, stats.median, stats.max
            );
        }
    }

    if let Some(out_file) = output_path {
        if let Some(parent) = out_file.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)?;
            }
        }
        table.write_csv(out_file, delimiter)?;
        println!("\nWrote filtered/sorted table to {}", out_file.display());
    }

    Ok(())
}

fn main() {
    let mode = match CommandMode::from_args(env::args()) {
        Ok(m) => m,
        Err(err) => {
            eprintln!("{}", err);
            std::process::exit(2);
        }
    };

    let result = match mode {
        CommandMode::Help => {
            print_help();
            Ok(())
        }
        CommandMode::Eval { expression, vars } => match evaluate_expression(&expression, &vars) {
            Ok(val) => {
                println!("{}", val);
                Ok(())
            }
            Err(e) => Err(e),
        },
        CommandMode::AnalyzeCsv {
            input_path,
            delimiter,
            output_path,
            filter_col,
            filter_min,
            sort_by,
            descending,
        } => execute_analyze(
            &input_path,
            delimiter,
            output_path.as_deref(),
            filter_col.as_deref(),
            filter_min,
            sort_by.as_deref(),
            descending,
        ),
        CommandMode::Benchmark { iterations, seed } => run_benchmark(iterations, seed),
    };

    if let Err(err) = result {
        eprintln!("{}", err);
        std::process::exit(1);
    }
}

// ============================================================================
// 7. Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_precedence_and_exponentiation() {
        let v = evaluate_expression("2 + 3 * 4 ^ 2", &[]).unwrap();
        assert!((v - 50.0).abs() < 1e-12);

        // Right-associativity of '^': 2 ^ 3 ^ 2 == 2 ^ 9 == 512
        let right_assoc = evaluate_expression("2 ^ 3 ^ 2", &[]).unwrap();
        assert!((right_assoc - 512.0).abs() < 1e-12);
    }

    #[test]
    fn test_variables_and_functions() {
        let vars = vec![("x".to_string(), 3.0), ("y".to_string(), 4.0)];
        let v = evaluate_expression("hypot(x, y) + clamp(15, 0, 10)", &vars).unwrap();
        assert!((v - 15.0).abs() < 1e-12);
    }

    #[test]
    fn test_division_by_zero_error() {
        let err = evaluate_expression("10 / (5 - 5)", &[]).unwrap_err();
        assert!(matches!(err, EngineError::Eval(_)));
    }

    #[test]
    fn test_csv_row_splitting_and_stats() {
        let row = split_csv_row("sensor_a,\"12.5\",ok", ',');
        assert_eq!(row, vec!["sensor_a", "12.5", "ok"]);

        let mut nums = vec![10.0, 2.0, 8.0, 4.0, 6.0];
        let stats = compute_stats(&mut nums);
        assert_eq!(stats.count, 5);
        assert!((stats.median - 6.0).abs() < 1e-12);
        assert!((stats.mean - 6.0).abs() < 1e-12);
    }
}
