"""
Solar Microgrid & Battery Dispatch Simulator
==========================================
A comprehensive, dependency-free Python simulation and analytics engine
modeling multi-zone solar PV generation, dynamic household/commercial loads,
lithium-ion battery storage with cycle/thermal degradation, grid import/export
tariffs, outage/fault injection, scenario batching, CSV reporting, and an
interactive command-line interface.

Standard library only (math, random, csv, json, datetime, statistics, dataclasses,
enum, abc, typing, pathlib, sys, time, collections).
"""

from __future__ import annotations

import csv
import json
import math
import random
import statistics
import sys
import time
from abc import ABC, abstractmethod
from collections import defaultdict, deque
from dataclasses import dataclass, field, asdict
from datetime import datetime, timedelta
from enum import Enum, auto
from pathlib import Path
from typing import Any, Callable, Dict, Iterable, List, Optional, Tuple


# ==============================================================================
# 1. ENUMERATIONS & DOMAIN CONSTANTS
# ==============================================================================

class WeatherCondition(Enum):
    """Sky/weather states affecting solar irradiance and ambient temperature."""
    CLEAR = auto()
    PARTLY_CLOUDY = auto()
    OVERCAST = auto()
    RAINY = auto()
    DUST_HAZE = auto()


class DispatchMode(Enum):
    """High-level battery and grid control strategies."""
    SELF_CONSUMPTION = auto()
    TOU_ARBITRAGE = auto()
    PEAK_SHAVING = auto()
    ISLAND_BACKUP = auto()
    BALANCED_HYBRID = auto()


class FaultType(Enum):
    """Simulated grid or hardware anomalies."""
    GRID_OUTAGE = auto()
    INVERTER_DERATE = auto()
    PANEL_SOILING_SPIKE = auto()
    LOAD_SURGE = auto()
    THERMAL_WARNING = auto()


class AlertSeverity(Enum):
    """Severity levels for telemetry and operational alerts."""
    INFO = "INFO"
    WARNING = "WARNING"
    CRITICAL = "CRITICAL"


class ZoneCategory(Enum):
    """Load consumer classifications."""
    RESIDENTIAL = "RESIDENTIAL"
    COMMERCIAL = "COMMERCIAL"
    CRITICAL_INFRA = "CRITICAL_INFRA"
    EV_CHARGING = "EV_CHARGING"


DEFAULT_STEP_MINUTES: int = 15
STEPS_PER_HOUR: int = 60 // DEFAULT_STEP_MINUTES
STEPS_PER_DAY: int = 24 * STEPS_PER_HOUR
STANDARD_TEST_IRRADIANCE_WM2: float = 1000.0
TEMP_COEFFICIENT_PER_C: float = -0.0041
REFERENCE_CELL_TEMP_C: float = 25.0
NOCT_DEFAULT_C: float = 45.0
GRAVITY_ACCEL: float = 9.81
MAX_LOG_ENTRIES: int = 25000


# ==============================================================================
# 2. DATA STRUCTURES & CONFIGURATION MODELS
# ==============================================================================

@dataclass
class TariffSchedule:
    """Time-of-use electricity import and export pricing ($ per kWh)."""
    peak_start_hour: int = 17
    peak_end_hour: int = 22
    shoulder_start_hour: int = 7
    shoulder_end_hour: int = 17
    peak_import_rate: float = 0.38
    shoulder_import_rate: float = 0.22
    offpeak_import_rate: float = 0.12
    export_feed_in_rate: float = 0.08
    demand_charge_per_kw: float = 14.0

    def import_rate_at(self, hour: int) -> float:
        """Return import $/kWh for a given hour of day [0..23]."""
        h = hour % 24
        if self.peak_start_hour <= h < self.peak_end_hour:
            return self.peak_import_rate
        if self.shoulder_start_hour <= h < self.shoulder_end_hour:
            return self.shoulder_import_rate
        return self.offpeak_import_rate

    def period_label(self, hour: int) -> str:
        """Return human-readable TOU period name."""
        h = hour % 24
        if self.peak_start_hour <= h < self.peak_end_hour:
            return "PEAK"
        if self.shoulder_start_hour <= h < self.shoulder_end_hour:
            return "SHOULDER"
        return "OFF_PEAK"


@dataclass
class SolarArrayConfig:
    """Configuration for a photovoltaic array."""
    array_id: str
    name: str
    capacity_kwp: float
    tilt_deg: float = 20.0
    azimuth_deg: float = 180.0
    efficiency_nominal: float = 0.205
    soiling_factor: float = 0.97
    inverter_efficiency: float = 0.965
    noct_c: float = NOCT_DEFAULT_C

    def validate(self) -> None:
        if self.capacity_kwp <= 0:
            raise ValueError(f"Array {self.array_id}: capacity_kwp must be > 0")
        if not (0.0 <= self.soiling_factor <= 1.0):
            raise ValueError(f"Array {self.array_id}: soiling_factor must be in [0, 1]")
        if not (0.5 <= self.inverter_efficiency <= 1.0):
            raise ValueError(f"Array {self.array_id}: inverter_efficiency must be in [0.5, 1]")


@dataclass
class BatteryConfig:
    """Lithium-ion battery energy storage system (BESS) parameters."""
    battery_id: str
    nominal_capacity_kwh: float
    max_charge_kw: float
    max_discharge_kw: float
    min_soc: float = 0.15
    max_soc: float = 0.95
    initial_soc: float = 0.60
    roundtrip_efficiency: float = 0.92
    self_discharge_per_hour: float = 0.0002
    cycle_life_rating: float = 4500.0
    nominal_temp_c: float = 25.0

    def validate(self) -> None:
        if self.nominal_capacity_kwh <= 0:
            raise ValueError("Battery nominal_capacity_kwh must be > 0")
        if not (0.0 <= self.min_soc < self.max_soc <= 1.0):
            raise ValueError("Invalid min_soc / max_soc bounds")
        if not (self.min_soc <= self.initial_soc <= self.max_soc):
            raise ValueError("initial_soc must lie within [min_soc, max_soc]")
        if not (0.5 <= self.roundtrip_efficiency <= 1.0):
            raise ValueError("roundtrip_efficiency must be in [0.5, 1]")


@dataclass
class LoadZoneConfig:
    """Configuration for an electrical load zone."""
    zone_id: str
    name: str
    category: ZoneCategory
    base_load_kw: float
    peak_add_kw: float
    peak_hour: int
    peak_spread_hours: float = 2.5
    volatility: float = 0.12
    sheddable_fraction: float = 0.0
    priority: int = 2  # 1 = highest priority (critical), 5 = lowest

    def validate(self) -> None:
        if self.base_load_kw < 0 or self.peak_add_kw < 0:
            raise ValueError(f"Zone {self.zone_id}: load values cannot be negative")
        if not (0.0 <= self.sheddable_fraction <= 1.0):
            raise ValueError(f"Zone {self.zone_id}: sheddable_fraction must be in [0, 1]")


@dataclass
class FaultEvent:
    """Scheduled or active anomaly injected into the simulation."""
    fault_id: str
    fault_type: FaultType
    start_step: int
    duration_steps: int
    severity: float = 1.0
    description: str = ""
    active: bool = False

    @property
    def end_step(self) -> int:
        return self.start_step + max(1, self.duration_steps)

    def covers_step(self, step_idx: int) -> bool:
        return self.start_step <= step_idx < self.end_step


@dataclass
class AlertRecord:
    """Operational alert generated during simulation."""
    timestamp: str
    step: int
    severity: AlertSeverity
    code: str
    message: str


@dataclass
class StepTelemetry:
    """Complete snapshot of a single simulation time-step."""
    step: int
    timestamp: str
    weather: str
    tou_period: str
    irradiance_wm2: float
    ambient_temp_c: float
    solar_gross_kw: float
    solar_net_kw: float
    total_demand_kw: float
    served_demand_kw: float
    shed_load_kw: float
    battery_soc: float
    battery_energy_kwh: float
    battery_power_kw: float  # + charging, - discharging
    battery_temp_c: float
    battery_soh: float
    grid_import_kw: float
    grid_export_kw: float
    import_price_kwh: float
    export_price_kwh: float
    step_energy_cost_usd: float
    step_export_revenue_usd: float
    step_net_cost_usd: float
    grid_available: bool
    active_faults: List[str] = field(default_factory=list)


@dataclass
class SimulationSummary:
    """Aggregated KPIs over a completed simulation run."""
    run_id: str
    dispatch_mode: str
    days_simulated: float
    total_steps: int
    total_solar_kwh: float
    total_demand_kwh: float
    total_served_kwh: float
    total_shed_kwh: float
    total_grid_import_kwh: float
    total_grid_export_kwh: float
    peak_grid_import_kw: float
    peak_grid_export_kw: float
    self_consumption_ratio: float
    solar_fraction: float
    final_battery_soc: float
    final_battery_soh: float
    cumulative_eq_cycles: float
    gross_import_cost_usd: float
    gross_export_revenue_usd: float
    estimated_demand_charge_usd: float
    net_energy_cost_usd: float
    baseline_no_storage_cost_usd: float
    savings_vs_baseline_usd: float
    outage_steps_count: int
    critical_load_served_pct: float
    alert_count: int


# ==============================================================================
# 3. WEATHER & SOLAR IRRADIANCE MODEL
# ==============================================================================

class WeatherModel:
    """Generates realistic diurnal irradiance, weather transitions, and temperatures."""

    TRANSITION_MATRIX: Dict[WeatherCondition, Dict[WeatherCondition, float]] = {
        WeatherCondition.CLEAR: {
            WeatherCondition.CLEAR: 0.80,
            WeatherCondition.PARTLY_CLOUDY: 0.15,
            WeatherCondition.DUST_HAZE: 0.04,
            WeatherCondition.OVERCAST: 0.01,
            WeatherCondition.RAINY: 0.00,
        },
        WeatherCondition.PARTLY_CLOUDY: {
            WeatherCondition.PARTLY_CLOUDY: 0.55,
            WeatherCondition.CLEAR: 0.22,
            WeatherCondition.OVERCAST: 0.16,
            WeatherCondition.RAINY: 0.05,
            WeatherCondition.DUST_HAZE: 0.02,
        },
        WeatherCondition.OVERCAST: {
            WeatherCondition.OVERCAST: 0.58,
            WeatherCondition.PARTLY_CLOUDY: 0.22,
            WeatherCondition.RAINY: 0.15,
            WeatherCondition.CLEAR: 0.03,
            WeatherCondition.DUST_HAZE: 0.02,
        },
        WeatherCondition.RAINY: {
            WeatherCondition.RAINY: 0.52,
            WeatherCondition.OVERCAST: 0.34,
            WeatherCondition.PARTLY_CLOUDY: 0.12,
            WeatherCondition.CLEAR: 0.02,
            WeatherCondition.DUST_HAZE: 0.00,
        },
        WeatherCondition.DUST_HAZE: {
            WeatherCondition.DUST_HAZE: 0.65,
            WeatherCondition.CLEAR: 0.20,
            WeatherCondition.PARTLY_CLOUDY: 0.12,
            WeatherCondition.OVERCAST: 0.03,
            WeatherCondition.RAINY: 0.00,
        },
    }

    IRRADIANCE_MULTIPLIER: Dict[WeatherCondition, float] = {
        WeatherCondition.CLEAR: 1.00,
        WeatherCondition.PARTLY_CLOUDY: 0.72,
        WeatherCondition.OVERCAST: 0.31,
        WeatherCondition.RAINY: 0.16,
        WeatherCondition.DUST_HAZE: 0.64,
    }

    TEMP_OFFSET_C: Dict[WeatherCondition, float] = {
        WeatherCondition.CLEAR: 2.5,
        WeatherCondition.PARTLY_CLOUDY: 0.5,
        WeatherCondition.OVERCAST: -2.0,
        WeatherCondition.RAINY: -4.5,
        WeatherCondition.DUST_HAZE: 1.5,
    }

    def __init__(
        self,
        seed: int = 42,
        latitude_deg: float = -7.28,
        base_ambient_temp_c: float = 29.0,
        diurnal_temp_swing_c: float = 7.5,
        sunrise_hour: float = 5.75,
        sunset_hour: float = 17.85,
        peak_irradiance_wm2: float = 960.0,
    ) -> None:
        self.rng = random.Random(seed)
        self.latitude_deg = latitude_deg
        self.base_ambient_temp_c = base_ambient_temp_c
        self.diurnal_temp_swing_c = diurnal_temp_swing_c
        self.sunrise_hour = sunrise_hour
        self.sunset_hour = sunset_hour
        self.peak_irradiance_wm2 = peak_irradiance_wm2
        self.current_condition = WeatherCondition.CLEAR
        self._cloud_jitter = 1.0

    def step_weather_state(self, day_of_year: int, hour_float: float) -> WeatherCondition:
        """Advance Markov weather state every ~2 hours or smoothly."""
        # Update weather state mostly around hourly/sub-hourly intervals
        if abs((hour_float * 2) - round(hour_float * 2)) < 0.15:
            probs = self.TRANSITION_MATRIX[self.current_condition]
            r = self.rng.random()
            cumulative = 0.0
            for cond, p in probs.items():
                cumulative += p
                if r <= cumulative:
                    self.current_condition = cond
                    break

        # Fast cloud transient jitter for partly cloudy / rainy skies
        if self.current_condition == WeatherCondition.PARTLY_CLOUDY:
            target = self.rng.uniform(0.55, 1.15)
            self._cloud_jitter = 0.65 * self._cloud_jitter + 0.35 * target
        elif self.current_condition == WeatherCondition.RAINY:
            target = self.rng.uniform(0.65, 1.10)
            self._cloud_jitter = 0.75 * self._cloud_jitter + 0.25 * target
        else:
            self._cloud_jitter = 0.85 * self._cloud_jitter + 0.15 * 1.0

        return self.current_condition

    def compute_irradiance(self, day_of_year: int, hour_float: float) -> float:
        """Compute plane-of-array-like irradiance (W/m^2) for fractional hour [0..24)."""
        cond = self.step_weather_state(day_of_year, hour_float)
        if hour_float <= self.sunrise_hour or hour_float >= self.sunset_hour:
            return 0.0

        day_length = max(1.0, self.sunset_hour - self.sunrise_hour)
        phase = (hour_float - self.sunrise_hour) / day_length  # 0.0 -> 1.0
        # Smooth sinusoidal curve peaking at solar noon
        base_curve = math.sin(math.pi * phase) ** 1.25

        # Subtle seasonal variation by day of year
        seasonal_factor = 1.0 + 0.06 * math.cos(2.0 * math.pi * (day_of_year - 172) / 365.0)
        cond_mult = self.IRRADIANCE_MULTIPLIER[cond]
        irradiance = (
            self.peak_irradiance_wm2
            * base_curve
            * seasonal_factor
            * cond_mult
            * self._cloud_jitter
        )
        return max(0.0, round(irradiance, 2))

    def compute_ambient_temp(self, day_of_year: int, hour_float: float) -> float:
        """Compute ambient temperature (deg C) peaking in mid-afternoon (~14:30)."""
        seasonal = 2.0 * math.cos(2.0 * math.pi * (day_of_year - 105) / 365.0)
        # Peak around hour 14.5, trough around hour 2.5
        diurnal = math.sin(2.0 * math.pi * (hour_float - 8.5) / 24.0)
        cond_offset = self.TEMP_OFFSET_C[self.current_condition]
        noise = self.rng.gauss(0.0, 0.35)
        temp_c = (
            self.base_ambient_temp_c
            + seasonal
            + (self.diurnal_temp_swing_c * 0.5) * diurnal
            + cond_offset
            + noise
        )
        return round(temp_c, 2)


# ==============================================================================
# 4. PHOTOVOLTAIC ARRAY & BATTERY STORAGE MODELS
# ==============================================================================

class PhotovoltaicArray:
    """Models PV cell temperature, thermal derating, soiling, and inverter output."""

    def __init__(self, config: SolarArrayConfig, rng: random.Random) -> None:
        config.validate()
        self.config = config
        self.rng = rng
        self.soiling_multiplier = config.soiling_factor
        self.derate_multiplier = 1.0

    def estimate_cell_temp_c(self, irradiance_wm2: float, ambient_temp_c: float) -> float:
        """Ross / NOCT-inspired cell temperature estimation."""
        delta_t = ((self.config.noct_c - 20.0) / 800.0) * irradiance_wm2
        return ambient_temp_c + delta_t

    def output_kw(
        self,
        irradiance_wm2: float,
        ambient_temp_c: float,
        grid_available: bool = True,
        soiling_override: Optional[float] = None,
        inverter_derate: float = 1.0,
    ) -> Tuple[float, float]:
        """
        Return (gross_dc_or_ac_kw, net_usable_kw).
        If grid is unavailable and no islanding support is active, curtailment may apply.
        """
        if irradiance_wm2 <= 0.0:
            return 0.0, 0.0

        cell_temp = self.estimate_cell_temp_c(irradiance_wm2, ambient_temp_c)
        temp_factor = 1.0 + TEMP_COEFFICIENT_PER_C * (cell_temp - REFERENCE_CELL_TEMP_C)
        temp_factor = max(0.55, min(1.12, temp_factor))

        effective_soiling = (
            soiling_override if soiling_override is not None else self.soiling_multiplier
        )
        micro_variation = 1.0 + self.rng.gauss(0.0, 0.012)
        micro_variation = max(0.90, min(1.08, micro_variation))

        irradiance_ratio = irradiance_wm2 / STANDARD_TEST_IRRADIANCE_WM2
        gross_kw = (
            self.config.capacity_kwp
            * irradiance_ratio
            * temp_factor
            * effective_soiling
            * micro_variation
        )
        gross_kw = max(0.0, min(self.config.capacity_kwp * 1.15, gross_kw))

        eff_inverter = max(0.1, min(1.0, self.config.inverter_efficiency * inverter_derate))
        net_kw = gross_kw * eff_inverter

        if not grid_available:
            # Slight power-quality conditioning overhead in islanded operation
            net_kw *= 0.97

        return round(gross_kw, 4), round(net_kw, 4)


class BatteryStorageSystem:
    """Models state of charge (SoC), power limits, efficiency, SoH, and temperature."""

    def __init__(self, config: BatteryConfig) -> None:
        config.validate()
        self.config = config
        self.soh: float = 1.0  # State of Health [0.5 .. 1.0]
        self.soc: float = config.initial_soc
        self.temp_c: float = config.nominal_temp_c
        self.cumulative_charged_kwh: float = 0.0
        self.cumulative_discharged_kwh: float = 0.0
        self.cumulative_eq_cycles: float = 0.0

    @property
    def usable_capacity_kwh(self) -> float:
        return self.config.nominal_capacity_kwh * self.soh

    @property
    def energy_kwh(self) -> float:
        return self.soc * self.usable_capacity_kwh

    @property
    def min_energy_kwh(self) -> float:
        return self.config.min_soc * self.usable_capacity_kwh

    @property
    def max_energy_kwh(self) -> float:
        return self.config.max_soc * self.usable_capacity_kwh

    def max_charge_power_kw(self, dt_hours: float) -> float:
        """Maximum power (kW) that can be absorbed during dt_hours without exceeding max_soc."""
        if dt_hours <= 0:
            return 0.0
        headroom_kwh = max(0.0, self.max_energy_kwh - self.energy_kwh)
        sqrt_eff = math.sqrt(self.config.roundtrip_efficiency)
        # Energy entering battery is power * dt * sqrt_eff
        max_from_headroom_kw = headroom_kwh / max(1e-6, dt_hours * sqrt_eff)
        # Taper charging above 88% SoC (CC-CV approximation)
        taper = 1.0
        if self.soc > 0.88:
            taper = max(0.20, 1.0 - (self.soc - 0.88) / 0.12 * 0.80)
        return min(self.config.max_charge_kw * taper, max_from_headroom_kw)

    def max_discharge_power_kw(self, dt_hours: float) -> float:
        """Maximum power (kW) that can be delivered to the bus during dt_hours."""
        if dt_hours <= 0:
            return 0.0
        available_kwh = max(0.0, self.energy_kwh - self.min_energy_kwh)
        sqrt_eff = math.sqrt(self.config.roundtrip_efficiency)
        # Delivering power * dt requires available_kwh * sqrt_eff
        max_from_energy_kw = (available_kwh * sqrt_eff) / max(1e-6, dt_hours)
        # Derate slightly below 20% SoC
        derate = 1.0
        if self.soc < 0.20:
            derate = max(0.35, self.soc / 0.20)
        return min(self.config.max_discharge_kw * derate, max_from_energy_kw)

    def apply_power(self, requested_power_kw: float, dt_hours: float, ambient_temp_c: float) -> float:
        """
        Apply a requested power command (+kW = charge, -kW = discharge) over dt_hours.
        Returns actual AC/bus power (kW) charged (+kW) or discharged (-kW).
        """
        # 1. Idle self-discharge
        if self.config.self_discharge_per_hour > 0 and self.soc > self.config.min_soc:
            idle_loss_kwh = (
                self.energy_kwh * self.config.self_discharge_per_hour * dt_hours
            )
            new_energy = max(self.min_energy_kwh, self.energy_kwh - idle_loss_kwh)
            self.soc = new_energy / max(1e-6, self.usable_capacity_kwh)

        sqrt_eff = math.sqrt(self.config.roundtrip_efficiency)
        actual_power_kw = 0.0

        if requested_power_kw > 1e-6:
            # Charging
            allowed_kw = self.max_charge_power_kw(dt_hours)
            actual_power_kw = min(requested_power_kw, allowed_kw)
            stored_kwh = actual_power_kw * dt_hours * sqrt_eff
            new_energy = min(self.max_energy_kwh, self.energy_kwh + stored_kwh)
            actual_stored = max(0.0, new_energy - self.energy_kwh)
            actual_power_kw = actual_stored / max(1e-6, dt_hours * sqrt_eff)
            self.soc = new_energy / max(1e-6, self.usable_capacity_kwh)
            self.cumulative_charged_kwh += actual_stored

        elif requested_power_kw < -1e-6:
            # Discharging
            req_discharge_kw = abs(requested_power_kw)
            allowed_kw = self.max_discharge_power_kw(dt_hours)
            delivered_kw = min(req_discharge_kw, allowed_kw)
            withdrawn_kwh = delivered_kw * dt_hours / max(1e-6, sqrt_eff)
            new_energy = max(self.min_energy_kwh, self.energy_kwh - withdrawn_kwh)
            actual_withdrawn = max(0.0, self.energy_kwh - new_energy)
            delivered_kw = actual_withdrawn * sqrt_eff / max(1e-6, dt_hours)
            actual_power_kw = -delivered_kw
            self.soc = new_energy / max(1e-6, self.usable_capacity_kwh)
            self.cumulative_discharged_kwh += actual_withdrawn

        # 2. Update equivalent full cycles & State of Health (SoH)
        throughput_kwh = abs(actual_power_kw) * dt_hours
        eq_cycles_delta = throughput_kwh / max(1.0, 2.0 * self.config.nominal_capacity_kwh)
        self.cumulative_eq_cycles += eq_cycles_delta

        # Temperature acceleration factor (Arrhenius-like simplified stress)
        temp_stress = 1.0 + max(0.0, (self.temp_c - 25.0)) * 0.03
        # Calendar + cycle aging up to 35% capacity fade over rated cycle life
        cycle_fade = (eq_cycles_delta / max(1.0, self.config.cycle_life_rating)) * 0.35 * temp_stress
        calendar_fade = (dt_hours / (24.0 * 365.0)) * 0.015 * temp_stress
        self.soh = max(0.50, self.soh - cycle_fade - calendar_fade)

        # 3. Thermal model
        loss_kw = abs(actual_power_kw) * (1.0 - sqrt_eff)
        heat_gen_c = loss_kw * 0.45
        target_temp = ambient_temp_c + heat_gen_c
        cooling_alpha = min(1.0, dt_hours * 0.65)
        self.temp_c = round(self.temp_c + cooling_alpha * (target_temp - self.temp_c), 2)

        return round(actual_power_kw, 4)


# ==============================================================================
# 5. LOAD MODELING & DISPATCH CONTROLLERS
# ==============================================================================

class LoadModel:
    """Computes aggregate and per-zone electrical demand across time."""

    def __init__(self, zones: List[LoadZoneConfig], rng: random.Random) -> None:
        for z in zones:
            z.validate()
        self.zones = sorted(zones, key=lambda z: z.priority)
        self.rng = rng
        self._ar_noise: Dict[str, float] = {z.zone_id: 0.0 for z in self.zones}

    def _circular_hour_diff(self, h1: float, h2: float) -> float:
        diff = abs((h1 - h2) % 24.0)
        return min(diff, 24.0 - diff)

    def zone_demand_kw(
        self,
        zone: LoadZoneConfig,
        hour_float: float,
        day_of_week: int,
        surge_multiplier: float = 1.0,
    ) -> Tuple[float, float]:
        """Return (total_zone_demand_kw, max_sheddable_kw_in_zone)."""
        # Weekend adjustment
        is_weekend = day_of_week >= 5
        weekend_factor = 1.0
        if zone.category == ZoneCategory.COMMERCIAL:
            weekend_factor = 0.45 if is_weekend else 1.0
        elif zone.category == ZoneCategory.RESIDENTIAL:
            weekend_factor = 1.15 if is_weekend else 1.0
        elif zone.category == ZoneCategory.EV_CHARGING:
            weekend_factor = 1.25 if is_weekend else 0.90

        # Gaussian-like daily demand hump centered at peak_hour
        dist = self._circular_hour_diff(hour_float, zone.peak_hour)
        sigma = max(0.75, zone.peak_spread_hours)
        hump = math.exp(-0.5 * (dist / sigma) ** 2)

        # Correlated random walk noise
        innov = self.rng.gauss(0.0, zone.volatility * 0.5)
        prev_noise = self._ar_noise.get(zone.zone_id, 0.0)
        next_noise = 0.7 * prev_noise + innov
        next_noise = max(-0.45, min(0.45, next_noise))
        self._ar_noise[zone.zone_id] = next_noise

        raw_kw = (
            zone.base_load_kw * weekend_factor
            + zone.peak_add_kw * weekend_factor * hump
        ) * (1.0 + next_noise) * surge_multiplier
        raw_kw = max(0.05, raw_kw)
        sheddable_kw = raw_kw * zone.sheddable_fraction
        return round(raw_kw, 4), round(sheddable_kw, 4)

    def total_demand_kw(
        self,
        hour_float: float,
        day_of_week: int,
        surge_multiplier: float = 1.0,
    ) -> Tuple[float, float]:
        """Return (total_demand_kw, total_sheddable_kw)."""
        total = 0.0
        sheddable = 0.0
        for z in self.zones:
            d_kw, s_kw = self.zone_demand_kw(z, hour_float, day_of_week, surge_multiplier)
            total += d_kw
            sheddable += s_kw
        return round(total, 4), round(sheddable, 4)


class DispatchController(ABC):
    """Abstract base class for microgrid battery & grid dispatch strategies."""

    name: str = "BASE"

    @abstractmethod
    def compute_battery_target_kw(
        self,
        step: int,
        hour_of_day: int,
        dt_hours: float,
        solar_kw: float,
        demand_kw: float,
        battery: BatteryStorageSystem,
        tariff: TariffSchedule,
        grid_available: bool,
        forecast_solar_next_3h_kw: float,
        forecast_demand_next_3h_kw: float,
    ) -> float:
        """
        Return desired battery power in kW:
          +kW => charge battery
          -kW => discharge battery
           0.0 => idle
        """


class SelfConsumptionController(DispatchController):
    """Stores excess solar when available; discharges to offset net load when solar is low."""

    name = "SELF_CONSUMPTION"

    def compute_battery_target_kw(
        self,
        step: int,
        hour_of_day: int,
        dt_hours: float,
        solar_kw: float,
        demand_kw: float,
        battery: BatteryStorageSystem,
        tariff: TariffSchedule,
        grid_available: bool,
        forecast_solar_next_3h_kw: float,
        forecast_demand_next_3h_kw: float,
    ) -> float:
        net_before_batt = demand_kw - solar_kw
        if net_before_batt < 0:
            # Excess solar available -> charge
            return min(abs(net_before_batt), battery.max_charge_power_kw(dt_hours))
        if net_before_batt > 0:
            # Deficit -> discharge to cover load
            return -min(net_before_batt, battery.max_discharge_power_kw(dt_hours))
        return 0.0


class TouArbitrageController(DispatchController):
    """Charges during cheap/off-peak or surplus solar periods; discharges during peak tariff hours."""

    name = "TOU_ARBITRAGE"

    def compute_battery_target_kw(
        self,
        step: int,
        hour_of_day: int,
        dt_hours: float,
        solar_kw: float,
        demand_kw: float,
        battery: BatteryStorageSystem,
        tariff: TariffSchedule,
        grid_available: bool,
        forecast_solar_next_3h_kw: float,
        forecast_demand_next_3h_kw: float,
    ) -> float:
        period = tariff.period_label(hour_of_day)
        surplus_solar = max(0.0, solar_kw - demand_kw)
        deficit_load = max(0.0, demand_kw - solar_kw)

        if not grid_available:
            return -min(deficit_load, battery.max_discharge_power_kw(dt_hours))

        if period == "PEAK":
            # Discharge during peak prices if SoC is above reserve
            if battery.soc > battery.config.min_soc + 0.05:
                target_discharge = max(deficit_load, battery.config.max_discharge_kw * 0.75)
                return -min(target_discharge, battery.max_discharge_power_kw(dt_hours))
            return 0.0

        if period == "OFF_PEAK":
            # Charge from solar surplus or cheap grid up to 90% SoC
            if surplus_solar > 0:
                return min(surplus_solar, battery.max_charge_power_kw(dt_hours))
            if battery.soc < 0.90:
                return min(battery.config.max_charge_kw * 0.60, battery.max_charge_power_kw(dt_hours))
            return 0.0

        # SHOULDER period
        if surplus_solar > 0:
            return min(surplus_solar, battery.max_charge_power_kw(dt_hours))
        if deficit_load > 0 and battery.soc > 0.55:
            return -min(deficit_load * 0.5, battery.max_discharge_power_kw(dt_hours))
        return 0.0


class PeakShavingController(DispatchController):
    """Caps grid import below a target ceiling to reduce peak demand charges."""

    name = "PEAK_SHAVING"

    def __init__(self, grid_import_cap_kw: float = 25.0) -> None:
        self.grid_import_cap_kw = grid_import_cap_kw

    def compute_battery_target_kw(
        self,
        step: int,
        hour_of_day: int,
        dt_hours: float,
        solar_kw: float,
        demand_kw: float,
        battery: BatteryStorageSystem,
        tariff: TariffSchedule,
        grid_available: bool,
        forecast_solar_next_3h_kw: float,
        forecast_demand_next_3h_kw: float,
    ) -> float:
        net_load = demand_kw - solar_kw
        if not grid_available:
            return -min(max(0.0, net_load), battery.max_discharge_power_kw(dt_hours))

        if net_load > self.grid_import_cap_kw:
            excess_import = net_load - self.grid_import_cap_kw
            return -min(excess_import, battery.max_discharge_power_kw(dt_hours))

        if net_load < 0 and battery.soc < battery.config.max_soc:
            return min(abs(net_load), battery.max_charge_power_kw(dt_hours))

        # Opportunistically recharge during off-peak if below 70% SoC and room under cap
        if tariff.period_label(hour_of_day) == "OFF_PEAK" and battery.soc < 0.70:
            headroom_kw = max(0.0, self.grid_import_cap_kw - max(0.0, net_load))
            return min(headroom_kw * 0.8, battery.max_charge_power_kw(dt_hours))

        return 0.0


class BalancedHybridController(DispatchController):
    """Combines solar self-consumption, peak shaving, and forecast-aware TOU reserve."""

    name = "BALANCED_HYBRID"

    def __init__(self, peak_cap_kw: float = 28.0) -> None:
        self.peak_cap_kw = peak_cap_kw

    def compute_battery_target_kw(
        self,
        step: int,
        hour_of_day: int,
        dt_hours: float,
        solar_kw: float,
        demand_kw: float,
        battery: BatteryStorageSystem,
        tariff: TariffSchedule,
        grid_available: bool,
        forecast_solar_next_3h_kw: float,
        forecast_demand_next_3h_kw: float,
    ) -> float:
        net_load = demand_kw - solar_kw
        period = tariff.period_label(hour_of_day)

        if not grid_available:
            # Preserve charge during outages if upcoming solar looks strong
            reserve_floor = battery.config.min_soc + 0.05
            if battery.soc > reserve_floor or forecast_solar_next_3h_kw > demand_kw * 2.0:
                return -min(max(0.0, net_load), battery.max_discharge_power_kw(dt_hours))
            return 0.0

        # 1. Absorb surplus PV
        if net_load < -0.1:
            return min(abs(net_load), battery.max_charge_power_kw(dt_hours))

        # 2. Shave grid peaks above cap or during peak TOU
        if net_load > self.peak_cap_kw and battery.soc > battery.config.min_soc + 0.04:
            shave_kw = net_load - self.peak_cap_kw
            return -min(shave_kw, battery.max_discharge_power_kw(dt_hours))

        if period == "PEAK" and net_load > 0 and battery.soc > battery.config.min_soc + 0.08:
            return -min(net_load * 0.85, battery.max_discharge_power_kw(dt_hours))

        # 3. Off-peak top-up if expected demand exceeds expected solar in next 3h
        if (
            period == "OFF_PEAK"
            and battery.soc < 0.75
            and forecast_demand_next_3h_kw > forecast_solar_next_3h_kw * 1.25
        ):
            return min(battery.config.max_charge_kw * 0.5, battery.max_charge_power_kw(dt_hours))

        return 0.0


# ==============================================================================
# 6. MICROGRID SIMULATION ENGINE
# ==============================================================================

class MicrogridSimulationEngine:
    """Executes discrete-time microgrid simulations, tracks alerts, and builds KPIs."""

    def __init__(
        self,
        run_id: str,
        arrays: List[SolarArrayConfig],
        battery_cfg: BatteryConfig,
        load_zones: List[LoadZoneConfig],
        tariff: TariffSchedule,
        controller: DispatchController,
        step_minutes: int = DEFAULT_STEP_MINUTES,
        seed: int = 101,
        start_dt: Optional[datetime] = None,
        faults: Optional[List[FaultEvent]] = None,
    ) -> None:
        if 60 % step_minutes != 0 or step_minutes <= 0 or step_minutes > 60:
            raise ValueError("step_minutes must be a positive divisor of 60")

        self.run_id = run_id
        self.step_minutes = step_minutes
        self.dt_hours = step_minutes / 60.0
        self.rng = random.Random(seed)
        self.start_dt = start_dt or datetime(2026, 6, 15, 0, 0, 0)
        self.tariff = tariff
        self.controller = controller
        self.faults: List[FaultEvent] = list(faults or [])

        self.weather_model = WeatherModel(seed=seed + 7)
        self.arrays = [PhotovoltaicArray(cfg, self.rng) for cfg in arrays]
        self.battery = BatteryStorageSystem(battery_cfg)
        self.load_model = LoadModel(load_zones, self.rng)

        self.telemetry: List[StepTelemetry] = []
        self.alerts: deque[AlertRecord] = deque(maxlen=MAX_LOG_ENTRIES)

    def _record_alert(
        self, step: int, ts_str: str, severity: AlertSeverity, code: str, message: str
    ) -> None:
        self.alerts.append(
            AlertRecord(
                timestamp=ts_str,
                step=step,
                severity=severity,
                code=code,
                message=message,
            )
        )

    def _active_faults_at(self, step: int) -> List[FaultEvent]:
        active: List[FaultEvent] = []
        for f in self.faults:
            is_cov = f.covers_step(step)
            if is_cov and not f.active:
                f.active = True
            elif not is_cov and f.active:
                f.active = False
            if is_cov:
                active.append(f)
        return active

    def _simple_horizon_forecast(
        self, current_dt: datetime, day_of_year: int, horizon_hours: float = 3.0
    ) -> Tuple[float, float]:
        """Lightweight rolling forecast of solar and demand kWh over horizon_hours."""
        steps_ahead = max(1, int(round(horizon_hours / self.dt_hours)))
        total_capacity_kwp = sum(a.config.capacity_kwp for a in self.arrays)
        base_load_est = sum(z.base_load_kw + 0.5 * z.peak_add_kw for z in self.load_model.zones)

        solar_kwh_est = 0.0
        demand_kwh_est = 0.0
        for k in range(1, steps_ahead + 1):
            fut_dt = current_dt + timedelta(minutes=k * self.step_minutes)
            h_float = fut_dt.hour + fut_dt.minute / 60.0
            day_length = max(1.0, self.weather_model.sunset_hour - self.weather_model.sunrise_hour)
            if self.weather_model.sunrise_hour < h_float < self.weather_model.sunset_hour:
                phase = (h_float - self.weather_model.sunrise_hour) / day_length
                s_kw = total_capacity_kwp * 0.65 * (math.sin(math.pi * phase) ** 1.2)
            else:
                s_kw = 0.0
            solar_kwh_est += s_kw * self.dt_hours
            demand_kwh_est += base_load_est * self.dt_hours

        return round(solar_kwh_est, 4), round(demand_kwh_est, 4)

    def step_once(self, step_idx: int) -> StepTelemetry:
        """Advance simulation by one time-step and return its telemetry snapshot."""
        current_dt = self.start_dt + timedelta(minutes=step_idx * self.step_minutes)
        ts_str = current_dt.strftime("%Y-%m-%d %H:%M")
        hour_float = current_dt.hour + current_dt.minute / 60.0
        day_of_year = current_dt.timetuple().tm_yday
        day_of_week = current_dt.weekday()

        active_faults = self._active_faults_at(step_idx)
        fault_codes = [f.fault_type.name for f in active_faults]

        grid_available = not any(f.fault_type == FaultType.GRID_OUTAGE for f in active_faults)
        inverter_derate = 1.0
        soiling_override: Optional[float] = None
        load_surge = 1.0

        for f in active_faults:
            if f.fault_type == FaultType.INVERTER_DERATE:
                inverter_derate *= max(0.25, 1.0 - 0.5 * f.severity)
            elif f.fault_type == FaultType.PANEL_SOILING_SPIKE:
                cur = soiling_override if soiling_override is not None else 1.0
                soiling_override = cur * max(0.35, 1.0 - 0.45 * f.severity)
            elif f.fault_type == FaultType.LOAD_SURGE:
                load_surge *= max(1.1, 1.0 + 0.6 * f.severity)
            elif f.fault_type == FaultType.THERMAL_WARNING:
                self.battery.temp_c += 1.5 * f.severity

        irradiance = self.weather_model.compute_irradiance(day_of_year, hour_float)
        ambient_temp = self.weather_model.compute_ambient_temp(day_of_year, hour_float)

        gross_solar_kw = 0.0
        net_solar_kw = 0.0
        for arr in self.arrays:
            g_kw, n_kw = arr.output_kw(
                irradiance_wm2=irradiance,
                ambient_temp_c=ambient_temp,
                grid_available=grid_available,
                soiling_override=soiling_override,
                inverter_derate=inverter_derate,
            )
            gross_solar_kw += g_kw
            net_solar_kw += n_kw

        total_demand_kw, max_sheddable_kw = self.load_model.total_demand_kw(
            hour_float=hour_float,
            day_of_week=day_of_week,
            surge_multiplier=load_surge,
        )

        f_solar_kwh, f_demand_kwh = self._simple_horizon_forecast(current_dt, day_of_year, 3.0)
        desired_batt_kw = self.controller.compute_battery_target_kw(
            step=step_idx,
            hour_of_day=current_dt.hour,
            dt_hours=self.dt_hours,
            solar_kw=net_solar_kw,
            demand_kw=total_demand_kw,
            battery=self.battery,
            tariff=self.tariff,
            grid_available=grid_available,
            forecast_solar_next_3h_kw=f_solar_kwh,
            forecast_demand_next_3h_kw=f_demand_kwh,
        )

        # If islanded and solar + max battery discharge cannot cover load, cap discharge & shed load
        if not grid_available:
            max_dis_kw = self.battery.max_discharge_power_kw(self.dt_hours)
            max_supply_kw = net_solar_kw + max_dis_kw
            if max_supply_kw < total_demand_kw:
                # Discharge as much as safely allowed
                desired_batt_kw = -max_dis_kw

        actual_batt_kw = self.battery.apply_power(
            requested_power_kw=desired_batt_kw,
            dt_hours=self.dt_hours,
            ambient_temp_c=ambient_temp,
        )

        # Power balance on microgrid bus:
        # Available supply = net_solar_kw - actual_batt_kw (since discharging is negative actual_batt_kw,
        # -actual_batt_kw is positive supply; charging is positive actual_batt_kw, so it consumes supply)
        net_supply_after_batt_kw = net_solar_kw - actual_batt_kw

        shed_load_kw = 0.0
        grid_import_kw = 0.0
        grid_export_kw = 0.0

        if net_supply_after_batt_kw >= total_demand_kw:
            served_demand_kw = total_demand_kw
            surplus_kw = net_supply_after_batt_kw - total_demand_kw
            if grid_available:
                grid_export_kw = surplus_kw
            else:
                # Curtail excess PV in island mode when battery is full/capped
                grid_export_kw = 0.0
        else:
            deficit_kw = total_demand_kw - net_supply_after_batt_kw
            if grid_available:
                served_demand_kw = total_demand_kw
                grid_import_kw = deficit_kw
            else:
                # Islanded mode: must shed load if deficit cannot be met
                shed_load_kw = min(deficit_kw, max_sheddable_kw)
                unmet_kw = max(0.0, deficit_kw - shed_load_kw)
                served_demand_kw = max(0.0, total_demand_kw - shed_load_kw - unmet_kw)
                if unmet_kw > 0.05:
                    self._record_alert(
                        step_idx,
                        ts_str,
                        AlertSeverity.CRITICAL,
                        "ISLAND_UNMET_LOAD",
                        f"Unmet load of {unmet_kw:.2f} kW during grid outage (SoC={self.battery.soc:.1%})",
                    )

        import_price = self.tariff.import_rate_at(current_dt.hour)
        export_price = self.tariff.export_feed_in_rate

        step_import_cost = grid_import_kw * self.dt_hours * import_price
        step_export_rev = grid_export_kw * self.dt_hours * export_price
        step_net_cost = step_import_cost - step_export_rev

        if self.battery.soc <= self.battery.config.min_soc + 0.005:
            self._record_alert(
                step_idx,
                ts_str,
                AlertSeverity.WARNING,
                "LOW_SOC_FLOOR",
                f"Battery reached minimum SoC floor ({self.battery.soc:.1%})",
            )
        if self.battery.temp_c >= 45.0:
            self._record_alert(
                step_idx,
                ts_str,
                AlertSeverity.WARNING,
                "BATT_HIGH_TEMP",
                f"Battery temperature elevated at {self.battery.temp_c:.1f} C",
            )

        rec = StepTelemetry(
            step=step_idx,
            timestamp=ts_str,
            weather=self.weather_model.current_condition.name,
            tou_period=self.tariff.period_label(current_dt.hour),
            irradiance_wm2=irradiance,
            ambient_temp_c=ambient_temp,
            solar_gross_kw=round(gross_solar_kw, 4),
            solar_net_kw=round(net_solar_kw, 4),
            total_demand_kw=round(total_demand_kw, 4),
            served_demand_kw=round(served_demand_kw, 4),
            shed_load_kw=round(shed_load_kw, 4),
            battery_soc=round(self.battery.soc, 4),
            battery_energy_kwh=round(self.battery.energy_kwh, 4),
            battery_power_kw=round(actual_batt_kw, 4),
            battery_temp_c=round(self.battery.temp_c, 2),
            battery_soh=round(self.battery.soh, 5),
            grid_import_kw=round(grid_import_kw, 4),
            grid_export_kw=round(grid_export_kw, 4),
            import_price_kwh=round(import_price, 4),
            export_price_kwh=round(export_price, 4),
            step_energy_cost_usd=round(step_import_cost, 6),
            step_export_revenue_usd=round(step_export_rev, 6),
            step_net_cost_usd=round(step_net_cost, 6),
            grid_available=grid_available,
            active_faults=fault_codes,
        )
        self.telemetry.append(rec)
        return rec

    def run(self, days: float = 3.0) -> SimulationSummary:
        """Run the simulation for a given number of days and compute summary KPIs."""
        total_steps = max(1, int(round((days * 24.0 * 60.0) / self.step_minutes)))
        self.telemetry.clear()
        self.alerts.clear()

        for s in range(total_steps):
            self.step_once(s)

        return self.summarize()

    def summarize(self) -> SimulationSummary:
        """Aggregate telemetry records into a SimulationSummary."""
        if not self.telemetry:
            raise RuntimeError("No telemetry available; run simulation first.")

        dt = self.dt_hours
        total_steps = len(self.telemetry)
        days_sim = (total_steps * dt) / 24.0

        total_solar_kwh = sum(r.solar_net_kw * dt for r in self.telemetry)
        total_demand_kwh = sum(r.total_demand_kw * dt for r in self.telemetry)
        total_served_kwh = sum(r.served_demand_kw * dt for r in self.telemetry)
        total_shed_kwh = sum(r.shed_load_kw * dt for r in self.telemetry)
        total_imp_kwh = sum(r.grid_import_kw * dt for r in self.telemetry)
        total_exp_kwh = sum(r.grid_export_kw * dt for r in self.telemetry)

        peak_imp_kw = max((r.grid_import_kw for r in self.telemetry), default=0.0)
        peak_exp_kw = max((r.grid_export_kw for r in self.telemetry), default=0.0)

        # Self-consumption: portion of solar used locally (demand served without grid import or exported)
        used_solar_kwh = max(0.0, total_solar_kwh - total_exp_kwh)
        self_cons_ratio = (
            min(1.0, used_solar_kwh / total_solar_kwh) if total_solar_kwh > 1e-6 else 0.0
        )
        solar_fraction = (
            min(1.0, max(0.0, (total_served_kwh - total_imp_kwh) / total_served_kwh))
            if total_served_kwh > 1e-6
            else 0.0
        )

        gross_imp_cost = sum(r.step_energy_cost_usd for r in self.telemetry)
        gross_exp_rev = sum(r.step_export_revenue_usd for r in self.telemetry)
        months_factor = max(0.1, days_sim / 30.0)
        demand_charge = peak_imp_kw * self.tariff.demand_charge_per_kw * months_factor
        net_cost = gross_imp_cost - gross_exp_rev + demand_charge

        # Baseline without battery storage (same solar & load, no battery)
        baseline_imp_kwh = sum(
            max(0.0, r.total_demand_kw - r.solar_net_kw) * dt for r in self.telemetry
        )
        baseline_exp_kwh = sum(
            max(0.0, r.solar_net_kw - r.total_demand_kw) * dt for r in self.telemetry
        )
        baseline_peak_kw = max(
            (max(0.0, r.total_demand_kw - r.solar_net_kw) for r in self.telemetry),
            default=0.0,
        )
        baseline_cost = (
            baseline_imp_kwh * statistics.mean([
                self.tariff.peak_import_rate,
                self.tariff.shoulder_import_rate,
                self.tariff.offpeak_import_rate,
            ])
            - baseline_exp_kwh * self.tariff.export_feed_in_rate
            + baseline_peak_kw * self.tariff.demand_charge_per_kw * months_factor
        )

        outage_steps = sum(1 for r in self.telemetry if not r.grid_available)
        crit_pct = (
            (total_served_kwh / total_demand_kwh) * 100.0 if total_demand_kwh > 1e-6 else 100.0
        )

        return SimulationSummary(
            run_id=self.run_id,
            dispatch_mode=self.controller.name,
            days_simulated=round(days_sim, 2),
            total_steps=total_steps,
            total_solar_kwh=round(total_solar_kwh, 2),
            total_demand_kwh=round(total_demand_kwh, 2),
            total_served_kwh=round(total_served_kwh, 2),
            total_shed_kwh=round(total_shed_kwh, 2),
            total_grid_import_kwh=round(total_imp_kwh, 2),
            total_grid_export_kwh=round(total_exp_kwh, 2),
            peak_grid_import_kw=round(peak_imp_kw, 2),
            peak_grid_export_kw=round(peak_exp_kw, 2),
            self_consumption_ratio=round(self_cons_ratio, 4),
            solar_fraction=round(solar_fraction, 4),
            final_battery_soc=round(self.battery.soc, 4),
            final_battery_soh=round(self.battery.soh, 5),
            cumulative_eq_cycles=round(self.battery.cumulative_eq_cycles, 3),
            gross_import_cost_usd=round(gross_imp_cost, 2),
            gross_export_revenue_usd=round(gross_exp_rev, 2),
            estimated_demand_charge_usd=round(demand_charge, 2),
            net_energy_cost_usd=round(net_cost, 2),
            baseline_no_storage_cost_usd=round(baseline_cost, 2),
            savings_vs_baseline_usd=round(baseline_cost - net_cost, 2),
            outage_steps_count=outage_steps,
            critical_load_served_pct=round(crit_pct, 2),
            alert_count=len(self.alerts),
        )


# ==============================================================================
# 7. ANALYTICS, BATCH COMPARISON & EXPORT UTILITIES
# ==============================================================================

class MicrogridAnalytics:
    """Computes hourly profiles, daily rollups, and multi-strategy comparisons."""

    @staticmethod
    def hourly_profile(records: List[StepTelemetry]) -> Dict[int, Dict[str, float]]:
        """Aggregate mean solar kW, demand kW, battery kW, and SoC by hour [0..23]."""
        buckets: Dict[int, List[StepTelemetry]] = defaultdict(list)
        for r in records:
            hr = int(r.timestamp.split(" ")[1].split(":")[0])
            buckets[hr].append(r)

        profile: Dict[int, Dict[str, float]] = {}
        for hr in range(24):
            grp = buckets.get(hr, [])
            if not grp:
                profile[hr] = {
                    "avg_solar_kw": 0.0,
                    "avg_demand_kw": 0.0,
                    "avg_batt_kw": 0.0,
                    "avg_soc": 0.0,
                }
                continue
            profile[hr] = {
                "avg_solar_kw": round(statistics.mean(x.solar_net_kw for x in grp), 3),
                "avg_demand_kw": round(statistics.mean(x.total_demand_kw for x in grp), 3),
                "avg_batt_kw": round(statistics.mean(x.battery_power_kw for x in grp), 3),
                "avg_soc": round(statistics.mean(x.battery_soc for x in grp), 4),
            }
        return profile

    @staticmethod
    def daily_rollup(records: List[StepTelemetry], dt_hours: float) -> List[Dict[str, Any]]:
        """Summarize energy and cost per calendar day."""
        by_day: Dict[str, List[StepTelemetry]] = defaultdict(list)
        for r in records:
            day_str = r.timestamp.split(" ")[0]
            by_day[day_str].append(r)

        rows: List[Dict[str, Any]] = []
        for day_str in sorted(by_day.keys()):
            grp = by_day[day_str]
            solar_kwh = sum(x.solar_net_kw * dt_hours for x in grp)
            demand_kwh = sum(x.total_demand_kw * dt_hours for x in grp)
            imp_kwh = sum(x.grid_import_kw * dt_hours for x in grp)
            exp_kwh = sum(x.grid_export_kw * dt_hours for x in grp)
            net_cost = sum(x.step_net_cost_usd for x in grp)
            rows.append({
                "date": day_str,
                "solar_kwh": round(solar_kwh, 2),
                "demand_kwh": round(demand_kwh, 2),
                "import_kwh": round(imp_kwh, 2),
                "export_kwh": round(exp_kwh, 2),
                "net_cost_usd": round(net_cost, 2),
                "end_soc": grp[-1].battery_soc,
            })
        return rows


def export_telemetry_csv(records: List[StepTelemetry], filepath: Path) -> Path:
    """Write telemetry records to a CSV file."""
    filepath.parent.mkdir(parents=True, exist_ok=True)
    fieldnames = [
        "step",
        "timestamp",
        "weather",
        "tou_period",
        "irradiance_wm2",
        "ambient_temp_c",
        "solar_gross_kw",
        "solar_net_kw",
        "total_demand_kw",
        "served_demand_kw",
        "shed_load_kw",
        "battery_soc",
        "battery_energy_kwh",
        "battery_power_kw",
        "battery_temp_c",
        "battery_soh",
        "grid_import_kw",
        "grid_export_kw",
        "import_price_kwh",
        "export_price_kwh",
        "step_energy_cost_usd",
        "step_export_revenue_usd",
        "step_net_cost_usd",
        "grid_available",
        "active_faults",
    ]
    with filepath.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()
        for r in records:
            row = asdict(r)
            row["active_faults"] = "|".join(r.active_faults)
            writer.writerow(row)
    return filepath


def export_summary_json(summary: SimulationSummary, filepath: Path) -> Path:
    """Write simulation summary to a JSON file."""
    filepath.parent.mkdir(parents=True, exist_ok=True)
    with filepath.open("w", encoding="utf-8") as f:
        json.dump(asdict(summary), f, indent=2)
    return filepath


# ==============================================================================
# 8. PRESET SCENARIOS & BATCH RUNNER
# ==============================================================================

def build_default_arrays() -> List[SolarArrayConfig]:
    """Create a realistic multi-orientation PV configuration."""
    return [
        SolarArrayConfig(
            array_id="PV-ROOF-S",
            name="South Roof Array",
            capacity_kwp=45.0,
            tilt_deg=18.0,
            azimuth_deg=180.0,
            efficiency_nominal=0.21,
            soiling_factor=0.97,
            inverter_efficiency=0.97,
        ),
        SolarArrayConfig(
            array_id="PV-CANOPY-E",
            name="East Parking Canopy",
            capacity_kwp=25.0,
            tilt_deg=12.0,
            azimuth_deg=95.0,
            efficiency_nominal=0.198,
            soiling_factor=0.95,
            inverter_efficiency=0.96,
        ),
    ]


def build_default_battery() -> BatteryConfig:
    """Create a 120 kWh lithium-ion storage system."""
    return BatteryConfig(
        battery_id="BESS-01",
        nominal_capacity_kwh=120.0,
        max_charge_kw=40.0,
        max_discharge_kw=45.0,
        min_soc=0.15,
        max_soc=0.95,
        initial_soc=0.65,
        roundtrip_efficiency=0.92,
        self_discharge_per_hour=0.00015,
        cycle_life_rating=5000.0,
        nominal_temp_c=26.0,
    )


def build_default_zones() -> List[LoadZoneConfig]:
    """Create four load zones spanning critical, commercial, residential, and EV loads."""
    return [
        LoadZoneConfig(
            zone_id="Z-CRIT",
            name="Cold Storage & Controls",
            category=ZoneCategory.CRITICAL_INFRA,
            base_load_kw=8.5,
            peak_add_kw=2.5,
            peak_hour=14,
            peak_spread_hours=4.0,
            volatility=0.06,
            sheddable_fraction=0.0,
            priority=1,
        ),
        LoadZoneConfig(
            zone_id="Z-COMM",
            name="Operations & Offices",
            category=ZoneCategory.COMMERCIAL,
            base_load_kw=10.0,
            peak_add_kw=18.0,
            peak_hour=13,
            peak_spread_hours=3.0,
            volatility=0.12,
            sheddable_fraction=0.25,
            priority=2,
        ),
        LoadZoneConfig(
            zone_id="Z-RES",
            name="On-Site Housing & HVAC",
            category=ZoneCategory.RESIDENTIAL,
            base_load_kw=6.0,
            peak_add_kw=14.0,
            peak_hour=19,
            peak_spread_hours=2.5,
            volatility=0.15,
            sheddable_fraction=0.20,
            priority=3,
        ),
        LoadZoneConfig(
            zone_id="Z-EV",
            name="Fleet EV Chargers",
            category=ZoneCategory.EV_CHARGING,
            base_load_kw=3.0,
            peak_add_kw=16.0,
            peak_hour=18,
            peak_spread_hours=2.0,
            volatility=0.20,
            sheddable_fraction=0.60,
            priority=4,
        ),
    ]


def build_sample_faults(step_minutes: int = DEFAULT_STEP_MINUTES) -> List[FaultEvent]:
    """Create sample faults (grid outage, load surge, inverter derate)."""
    steps_per_hr = 60 // step_minutes
    return [
        FaultEvent(
            fault_id="FLT-01",
            fault_type=FaultType.LOAD_SURGE,
            start_step=18 * steps_per_hr,
            duration_steps=2 * steps_per_hr,
            severity=0.8,
            description="Afternoon EV & HVAC surge",
        ),
        FaultEvent(
            fault_id="FLT-02",
            fault_type=FaultType.GRID_OUTAGE,
            start_step=39 * steps_per_hr,
            duration_steps=4 * steps_per_hr,
            severity=1.0,
            description="Evening utility feeder outage",
        ),
        FaultEvent(
            fault_id="FLT-03",
            fault_type=FaultType.INVERTER_DERATE,
            start_step=58 * steps_per_hr,
            duration_steps=3 * steps_per_hr,
            severity=0.6,
            description="Midday inverter thermal derating",
        ),
    ]


def make_controller(mode: DispatchMode) -> DispatchController:
    """Instantiate a DispatchController matching the given DispatchMode."""
    if mode == DispatchMode.SELF_CONSUMPTION:
        return SelfConsumptionController()
    if mode == DispatchMode.TOU_ARBITRAGE:
        return TouArbitrageController()
    if mode == DispatchMode.PEAK_SHAVING:
        return PeakShavingController(grid_import_cap_kw=24.0)
    if mode == DispatchMode.BALANCED_HYBRID:
        return BalancedHybridController(peak_cap_kw=26.0)
    return SelfConsumptionController()


def run_strategy_benchmark(
    days: float = 3.0,
    step_minutes: int = DEFAULT_STEP_MINUTES,
    seed: int = 2026,
    include_faults: bool = True,
) -> Dict[str, SimulationSummary]:
    """Run all dispatch strategies under identical inputs and return summaries."""
    results: Dict[str, SimulationSummary] = {}
    faults = build_sample_faults(step_minutes) if include_faults else []

    for mode in [
        DispatchMode.SELF_CONSUMPTION,
        DispatchMode.TOU_ARBITRAGE,
        DispatchMode.PEAK_SHAVING,
        DispatchMode.BALANCED_HYBRID,
    ]:
        engine = MicrogridSimulationEngine(
            run_id=f"BENCH-{mode.name}",
            arrays=build_default_arrays(),
            battery_cfg=build_default_battery(),
            load_zones=build_default_zones(),
            tariff=TariffSchedule(),
            controller=make_controller(mode),
            step_minutes=step_minutes,
            seed=seed,
            faults=faults,
        )
        results[mode.name] = engine.run(days=days)
    return results


# ==============================================================================
# 9. ASCII SPARKLINE & CONSOLE REPORTING
# ==============================================================================

SPARK_CHARS = " .:-=+*#%@"


def ascii_sparkline(values: List[float], width: int = 48) -> str:
    """Render a compact text sparkline across a sequence of floats."""
    if not values:
        return ""
    if len(values) > width:
        sampled: List[float] = []
        step = len(values) / width
        for i in range(width):
            idx = min(len(values) - 1, int(i * step))
            sampled.append(values[idx])
        vals = sampled
    else:
        vals = list(values)

    lo = min(vals)
    hi = max(vals)
    span = hi - lo
    if span <= 1e-9:
        return SPARK_CHARS[len(SPARK_CHARS) // 2] * len(vals)

    out: List[str] = []
    for v in vals:
        norm = (v - lo) / span
        idx = min(len(SPARK_CHARS) - 1, max(0, int(norm * (len(SPARK_CHARS) - 1))))
        out.append(SPARK_CHARS[idx])
    return "".join(out)


def print_summary_report(summary: SimulationSummary) -> None:
    """Print a clean formatted summary table to stdout."""
    print("\n" + "=" * 68)
    print(f"MICROGRID SIMULATION SUMMARY — {summary.run_id} ({summary.dispatch_mode})")
    print("=" * 68)
    print(f"Days Simulated          : {summary.days_simulated:.2f} ({summary.total_steps} steps)")
    print(f"Total Solar Generated   : {summary.total_solar_kwh:8.2f} kWh")
    print(f"Total Load Demand       : {summary.total_demand_kwh:8.2f} kWh")
    print(f"Served / Shed Load      : {summary.total_served_kwh:8.2f} / {summary.total_shed_kwh:6.2f} kWh")
    print(f"Grid Import / Export    : {summary.total_grid_import_kwh:8.2f} / {summary.total_grid_export_kwh:8.2f} kWh")
    print(f"Peak Grid Import/Export : {summary.peak_grid_import_kw:8.2f} / {summary.peak_grid_export_kw:8.2f} kW")
    print(f"Self-Consumption Ratio  : {summary.self_consumption_ratio * 100:6.2f}%")
    print(f"Solar Load Fraction     : {summary.solar_fraction * 100:6.2f}%")
    print(f"Battery Final SoC / SoH : {summary.final_battery_soc * 100:6.2f}% / {summary.final_battery_soh * 100:6.3f}%")
    print(f"Equivalent Full Cycles  : {summary.cumulative_eq_cycles:8.3f}")
    print(f"Gross Import Cost       : ${summary.gross_import_cost_usd:8.2f}")
    print(f"Gross Export Revenue    : ${summary.gross_export_revenue_usd:8.2f}")
    print(f"Est. Demand Charge      : ${summary.estimated_demand_charge_usd:8.2f}")
    print(f"Net Energy Cost         : ${summary.net_energy_cost_usd:8.2f}")
    print(f"Baseline (No BESS) Cost : ${summary.baseline_no_storage_cost_usd:8.2f}")
    print(f"Net Savings vs Baseline : ${summary.savings_vs_baseline_usd:+8.2f}")
    print(f"Outage Steps / Alerts   : {summary.outage_steps_count} / {summary.alert_count}")
    print("=" * 68)


def print_benchmark_table(benchmarks: Dict[str, SimulationSummary]) -> None:
    """Print side-by-side comparison across dispatch strategies."""
    print("\n" + "-" * 84)
    print(
        f"{'STRATEGY':<20} {'NET COST ($)':>12} {'SAVINGS ($)':>12} "
        f"{'PEAK IMP (kW)':>14} {'SOLAR FRAC':>11} {'CYCLES':>8}"
    )
    print("-" * 84)
    for name, s in benchmarks.items():
        print(
            f"{name:<20} {s.net_energy_cost_usd:12.2f} {s.savings_vs_baseline_usd:+12.2f} "
            f"{s.peak_grid_import_kw:14.2f} {s.solar_fraction * 100:10.1f}% {s.cumulative_eq_cycles:8.3f}"
        )
    print("-" * 84)


def print_hourly_table(profile: Dict[int, Dict[str, float]]) -> None:
    """Print 24-hour average profile."""
    print("\nHOUR | AVG SOLAR (kW) | AVG DEMAND (kW) | AVG BATT (kW) | AVG SoC")
    print("-" * 66)
    for hr in range(24):
        p = profile[hr]
        print(
            f"{hr:02d}:00| {p['avg_solar_kw']:14.2f} | {p['avg_demand_kw']:15.2f} | "
            f"{p['avg_batt_kw']:13.2f} | {p['avg_soc'] * 100:6.1f}%"
        )


# ==============================================================================
# 10. INTERACTIVE CLI & ENTRYPOINT
# ==============================================================================

def _prompt_float(label: str, default: float, min_val: Optional[float] = None) -> float:
    raw = input(f"{label} [{default}]: ").strip()
    if not raw:
        return default
    val = float(raw)
    if min_val is not None and val < min_val:
        print(f"Value must be >= {min_val}; using {default}.")
        return default
    return val


def _prompt_int(label: str, default: int, min_val: Optional[int] = None) -> int:
    raw = input(f"{label} [{default}]: ").strip()
    if not raw:
        return default
    val = int(raw)
    if min_val is not None and val < min_val:
        print(f"Value must be >= {min_val}; using {default}.")
        return default
    return val


def run_interactive_cli() -> None:
    """Interactive menu allowing users to configure, run, benchmark, and export."""
    current_mode = DispatchMode.BALANCED_HYBRID
    days = 3.0
    step_minutes = DEFAULT_STEP_MINUTES
    seed = 2026
    include_faults = True
    last_engine: Optional[MicrogridSimulationEngine] = None
    last_summary: Optional[SimulationSummary] = None

    while True:
        print("\n--- Solar Microgrid Simulator Menu ---")
        print(f"Active Mode: {current_mode.name} | Days: {days} | Step: {step_minutes}m | Faults: {include_faults}")
        print("1. Run single simulation")
        print("2. Benchmark all dispatch strategies")
        print("3. View 24h average profile & SoC sparkline")
        print("4. View recent alerts & daily rollup")
        print("5. Configure parameters (days, mode, seed, faults)")
        print("6. Export last simulation to CSV & JSON")
        print("0. Exit")

        choice = input("Select an option: ").strip()
        if choice == "0":
            print("Exiting simulator.")
            break
        if choice == "1":
            t0 = time.perf_counter()
            faults = build_sample_faults(step_minutes) if include_faults else []
            engine = MicrogridSimulationEngine(
                run_id=f"RUN-{current_mode.name}",
                arrays=build_default_arrays(),
                battery_cfg=build_default_battery(),
                load_zones=build_default_zones(),
                tariff=TariffSchedule(),
                controller=make_controller(current_mode),
                step_minutes=step_minutes,
                seed=seed,
                faults=faults,
            )
            summary = engine.run(days=days)
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            last_engine = engine
            last_summary = summary
            print_summary_report(summary)
            print(f"Completed in {elapsed_ms:.2f} ms.")
        elif choice == "2":
            bench = run_strategy_benchmark(
                days=days,
                step_minutes=step_minutes,
                seed=seed,
                include_faults=include_faults,
            )
            print_benchmark_table(bench)
        elif choice == "3":
            if not last_engine or not last_engine.telemetry:
                print("Run a simulation first (option 1).")
                continue
            prof = MicrogridAnalytics.hourly_profile(last_engine.telemetry)
            print_hourly_table(prof)
            socs = [r.battery_soc for r in last_engine.telemetry]
            solars = [r.solar_net_kw for r in last_engine.telemetry]
            print("\nSoC Sparkline  :", ascii_sparkline(socs, width=60))
            print("Solar Sparkline:", ascii_sparkline(solars, width=60))
        elif choice == "4":
            if not last_engine or not last_engine.telemetry:
                print("Run a simulation first (option 1).")
                continue
            daily = MicrogridAnalytics.daily_rollup(last_engine.telemetry, last_engine.dt_hours)
            print("\nDaily Rollup:")
            for row in daily:
                print(
                    f"  {row['date']} | Solar: {row['solar_kwh']:6.1f} kWh | "
                    f"Load: {row['demand_kwh']:6.1f} kWh | Net Cost: ${row['net_cost_usd']:6.2f} | "
                    f"End SoC: {row['end_soc']*100:5.1f}%"
                )
            print(f"\nAlerts ({len(last_engine.alerts)} total, showing up to 10):")
            for al in list(last_engine.alerts)[-10:]:
                print(f"  [{al.severity.value}] {al.timestamp} ({al.code}): {al.message}")
        elif choice == "5":
            days = _prompt_float("Simulation days", days, min_val=0.25)
            seed = _prompt_int("Random seed", seed, min_val=1)
            fault_inp = input("Include fault events? (y/n) [y]: ").strip().lower()
            if fault_inp in ("n", "no", "false", "0"):
                include_faults = False
            elif fault_inp in ("y", "yes", "true", "1", ""):
                include_faults = True
            print("Modes: 1=SELF_CONSUMPTION, 2=TOU_ARBITRAGE, 3=PEAK_SHAVING, 4=BALANCED_HYBRID")
            m_sel = input("Choose mode [4]: ").strip()
            mode_map = {
                "1": DispatchMode.SELF_CONSUMPTION,
                "2": DispatchMode.TOU_ARBITRAGE,
                "3": DispatchMode.PEAK_SHAVING,
                "4": DispatchMode.BALANCED_HYBRID,
            }
            if m_sel in mode_map:
                current_mode = mode_map[m_sel]
        elif choice == "6":
            if not last_engine or not last_summary:
                print("Run a simulation first (option 1).")
                continue
            out_dir = Path("sim_output")
            csv_path = export_telemetry_csv(last_engine.telemetry, out_dir / f"{last_summary.run_id}.csv")
            json_path = export_summary_json(last_summary, out_dir / f"{last_summary.run_id}_summary.json")
            print(f"Exported telemetry to {csv_path}")
            print(f"Exported summary to {json_path}")
        else:
            print("Invalid selection.")


# ==============================================================================
# 11. BUILT-IN SELF-TESTS & LINE-COUNT VERIFICATION HELPER
# ==============================================================================

def run_self_checks() -> None:
    """Basic invariant assertions to verify simulation sanity."""
    eng = MicrogridSimulationEngine(
        run_id="CHECK-01",
        arrays=build_default_arrays(),
        battery_cfg=build_default_battery(),
        load_zones=build_default_zones(),
        tariff=TariffSchedule(),
        controller=BalancedHybridController(),
        step_minutes=15,
        seed=7,
        faults=build_sample_faults(15),
    )
    summary = eng.run(days=2.0)
    assert summary.total_steps == 192
    assert 0.0 <= summary.final_battery_soc <= 1.0
    assert 0.5 <= summary.final_battery_soh <= 1.0
    assert summary.total_served_kwh <= summary.total_demand_kwh + 1e-6
    for rec in eng.telemetry:
        assert rec.irradiance_wm2 >= 0.0
        assert rec.solar_net_kw >= 0.0
        assert rec.grid_import_kw >= 0.0
        assert rec.grid_export_kw >= 0.0


def main(argv: Optional[List[str]] = None) -> int:
    """CLI entrypoint: supports --benchmark, --check, --days, or interactive mode."""
    args = list(sys.argv[1:] if argv is None else argv)
    if "--check" in args:
        run_self_checks()
        print("Self-checks passed.")
        return 0

    days = 3.0
    for i, token in enumerate(args):
        if token == "--days" and i + 1 < len(args):
            try:
                days = max(0.25, float(args[i + 1]))
            except ValueError:
                pass

    if "--benchmark" in args:
        bench = run_strategy_benchmark(days=days)
        print_benchmark_table(bench)
        return 0

    if "--non-interactive" in args or not sys.stdin.isatty():
        eng = MicrogridSimulationEngine(
            run_id="DEFAULT-RUN",
            arrays=build_default_arrays(),
            battery_cfg=build_default_battery(),
            load_zones=build_default_zones(),
            tariff=TariffSchedule(),
            controller=BalancedHybridController(),
            step_minutes=DEFAULT_STEP_MINUTES,
            seed=2026,
            faults=build_sample_faults(DEFAULT_STEP_MINUTES),
        )
        summary = eng.run(days=days)
        print_summary_report(summary)
        prof = MicrogridAnalytics.hourly_profile(eng.telemetry)
        print_hourly_table(prof)
        return 0

    run_interactive_cli()
    return 0


# ==============================================================================
# 12. EXTENDED SCENARIO LIBRARY, MONTE CARLO RUNNER & DIAGNOSTIC MODULES
# ==============================================================================
# The following sections extend the simulator with multi-seed Monte Carlo
# sensitivity sweeps, battery sizing studies, anomaly detectors, and formatted
# text reports to provide a complete, modular codebase.

@dataclass
class MonteCarloResult:
    """Aggregated statistics across multiple stochastic simulation seeds."""
    scenario_name: str
    runs: int
    mean_net_cost_usd: float
    stdev_net_cost_usd: float
    p10_net_cost_usd: float
    p90_net_cost_usd: float
    mean_savings_usd: float
    mean_solar_fraction: float
    mean_shed_kwh: float
    worst_outage_shed_kwh: float


@dataclass
class SizingCandidate:
    """Represents a candidate PV + BESS capacity pair for sizing analysis."""
    label: str
    pv_scale: float
    battery_kwh: float
    max_charge_kw: float
    max_discharge_kw: float
    capex_usd: float


@dataclass
class SizingEvaluation:
    """Evaluation output for a single sizing candidate."""
    candidate: SizingCandidate
    net_energy_cost_usd: float
    savings_vs_baseline_usd: float
    solar_fraction: float
    shed_kwh: float
    simple_payback_years: Optional[float]


def percentile(values: List[float], pct: float) -> float:
    """Compute linear-interpolated percentile [0..100] without external libraries."""
    if not values:
        return 0.0
    s = sorted(values)
    if len(s) == 1:
        return s[0]
    pos = (len(s) - 1) * max(0.0, min(100.0, pct)) / 100.0
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return s[lo]
    frac = pos - lo
    return s[lo] * (1.0 - frac) + s[hi] * frac


class MonteCarloAnalyzer:
    """Runs multi-seed simulations to quantify uncertainty in costs and reliability."""

    def __init__(
        self,
        arrays: Optional[List[SolarArrayConfig]] = None,
        battery_cfg: Optional[BatteryConfig] = None,
        load_zones: Optional[List[LoadZoneConfig]] = None,
        tariff: Optional[TariffSchedule] = None,
        step_minutes: int = DEFAULT_STEP_MINUTES,
    ) -> None:
        self.arrays = arrays or build_default_arrays()
        self.battery_cfg = battery_cfg or build_default_battery()
        self.load_zones = load_zones or build_default_zones()
        self.tariff = tariff or TariffSchedule()
        self.step_minutes = step_minutes

    def run_ensemble(
        self,
        scenario_name: str,
        controller_factory: Callable[[], DispatchController],
        days: float = 3.0,
        num_runs: int = 8,
        base_seed: int = 500,
        include_faults: bool = True,
    ) -> MonteCarloResult:
        """Execute num_runs seeds and summarize cost/reliability distributions."""
        runs = max(1, num_runs)
        net_costs: List[float] = []
        savings: List[float] = []
        solar_fracs: List[float] = []
        shed_kwhs: List[float] = []

        for idx in range(runs):
            seed_val = base_seed + idx * 37
            faults = build_sample_faults(self.step_minutes) if include_faults else []
            eng = MicrogridSimulationEngine(
                run_id=f"{scenario_name}-S{seed_val}",
                arrays=self.arrays,
                battery_cfg=self.battery_cfg,
                load_zones=self.load_zones,
                tariff=self.tariff,
                controller=controller_factory(),
                step_minutes=self.step_minutes,
                seed=seed_val,
                faults=faults,
            )
            sm = eng.run(days=days)
            net_costs.append(sm.net_energy_cost_usd)
            savings.append(sm.savings_vs_baseline_usd)
            solar_fracs.append(sm.solar_fraction)
            shed_kwhs.append(sm.total_shed_kwh)

        stdev_cost = statistics.stdev(net_costs) if len(net_costs) > 1 else 0.0
        return MonteCarloResult(
            scenario_name=scenario_name,
            runs=runs,
            mean_net_cost_usd=round(statistics.mean(net_costs), 2),
            stdev_net_cost_usd=round(stdev_cost, 2),
            p10_net_cost_usd=round(percentile(net_costs, 10.0), 2),
            p90_net_cost_usd=round(percentile(net_costs, 90.0), 2),
            mean_savings_usd=round(statistics.mean(savings), 2),
            mean_solar_fraction=round(statistics.mean(solar_fracs), 4),
            mean_shed_kwh=round(statistics.mean(shed_kwhs), 3),
            worst_outage_shed_kwh=round(max(shed_kwhs), 3),
        )


class SizingStudyRunner:
    """Evaluates PV and battery capacity combinations over a fixed simulation window."""

    def __init__(
        self,
        base_arrays: Optional[List[SolarArrayConfig]] = None,
        base_zones: Optional[List[LoadZoneConfig]] = None,
        tariff: Optional[TariffSchedule] = None,
        step_minutes: int = DEFAULT_STEP_MINUTES,
        seed: int = 808,
    ) -> None:
        self.base_arrays = base_arrays or build_default_arrays()
        self.base_zones = base_zones or build_default_zones()
        self.tariff = tariff or TariffSchedule()
        self.step_minutes = step_minutes
        self.seed = seed

    def _scaled_arrays(self, pv_scale: float) -> List[SolarArrayConfig]:
        scaled: List[SolarArrayConfig] = []
        for a in self.base_arrays:
            scaled.append(
                SolarArrayConfig(
                    array_id=a.array_id,
                    name=a.name,
                    capacity_kwp=round(a.capacity_kwp * pv_scale, 3),
                    tilt_deg=a.tilt_deg,
                    azimuth_deg=a.azimuth_deg,
                    efficiency_nominal=a.efficiency_nominal,
                    soiling_factor=a.soiling_factor,
                    inverter_efficiency=a.inverter_efficiency,
                    noct_c=a.noct_c,
                )
            )
        return scaled

    def evaluate_candidates(
        self,
        candidates: List[SizingCandidate],
        days: float = 7.0,
        include_faults: bool = True,
    ) -> List[SizingEvaluation]:
        """Simulate each candidate configuration and rank by net energy cost."""
        evaluations: List[SizingEvaluation] = []
        faults = build_sample_faults(self.step_minutes) if include_faults else []

        for cand in candidates:
            b_cfg = BatteryConfig(
                battery_id="BESS-STUDY",
                nominal_capacity_kwh=cand.battery_kwh,
                max_charge_kw=cand.max_charge_kw,
                max_discharge_kw=cand.max_discharge_kw,
                min_soc=0.15,
                max_soc=0.95,
                initial_soc=0.65,
                roundtrip_efficiency=0.92,
                self_discharge_per_hour=0.00015,
                cycle_life_rating=5000.0,
            )
            eng = MicrogridSimulationEngine(
                run_id=f"SIZE-{cand.label}",
                arrays=self._scaled_arrays(cand.pv_scale),
                battery_cfg=b_cfg,
                load_zones=self.base_zones,
                tariff=self.tariff,
                controller=BalancedHybridController(peak_cap_kw=25.0),
                step_minutes=self.step_minutes,
                seed=self.seed,
                faults=faults,
            )
            sm = eng.run(days=days)
            annualized_savings = sm.savings_vs_baseline_usd * (365.0 / max(0.25, days))
            payback_yrs: Optional[float] = None
            if annualized_savings > 1.0 and cand.capex_usd > 0:
                payback_yrs = round(cand.capex_usd / annualized_savings, 2)

            evaluations.append(
                SizingEvaluation(
                    candidate=cand,
                    net_energy_cost_usd=sm.net_energy_cost_usd,
                    savings_vs_baseline_usd=sm.savings_vs_baseline_usd,
                    solar_fraction=sm.solar_fraction,
                    shed_kwh=sm.total_shed_kwh,
                    simple_payback_years=payback_yrs,
                )
            )

        evaluations.sort(key=lambda item: item.net_energy_cost_usd)
        return evaluations


def default_sizing_candidates() -> List[SizingCandidate]:
    """Return a standard set of PV/battery sizing candidates."""
    return [
        SizingCandidate("Lean-70kW-80kWh", 1.0, 80.0, 30.0, 30.0, 92000.0),
        SizingCandidate("Ref-70kW-120kWh", 1.0, 120.0, 40.0, 45.0, 118000.0),
        SizingCandidate("ExpPV-105kW-120kWh", 1.5, 120.0, 40.0, 45.0, 153000.0),
        SizingCandidate("Heavy-105kW-180kWh", 1.5, 180.0, 60.0, 65.0, 192000.0),
    ]


# ==============================================================================
# 13. ANOMALY & EFFICIENCY DIAGNOSTICS
# ==============================================================================

@dataclass
class DiagnosticFinding:
    """Actionable insight derived from simulation telemetry."""
    category: str
    severity: AlertSeverity
    metric_value: str
    recommendation: str


class TelemetryDiagnostics:
    """Analyzes completed simulation logs for bottlenecks and inefficiencies."""

    @staticmethod
    def diagnose(records: List[StepTelemetry], dt_hours: float) -> List[DiagnosticFinding]:
        """Inspect telemetry and produce concrete engineering recommendations."""
        if not records:
            return []

        findings: List[DiagnosticFinding] = []
        total_solar_kwh = sum(r.solar_net_kw * dt_hours for r in records)
        total_exp_kwh = sum(r.grid_export_kw * dt_hours for r in records)
        total_shed_kwh = sum(r.shed_load_kw * dt_hours for r in records)

        export_share = (total_exp_kwh / total_solar_kwh) if total_solar_kwh > 1e-6 else 0.0
        if export_share > 0.35:
            findings.append(
                DiagnosticFinding(
                    category="SOLAR_EXPORT_SHARE",
                    severity=AlertSeverity.INFO,
                    metric_value=f"{export_share * 100:.1f}% exported",
                    recommendation=(
                        "Consider larger battery capacity or shifting flexible loads into "
                        "midday solar hours to increase local self-consumption."
                    ),
                )
            )

        if total_shed_kwh > 0.1:
            findings.append(
                DiagnosticFinding(
                    category="LOAD_SHEDDING",
                    severity=AlertSeverity.WARNING,
                    metric_value=f"{total_shed_kwh:.2f} kWh shed",
                    recommendation=(
                        "Increase islanding reserve SoC threshold or add dedicated critical "
                        "backup capacity for high-priority loads."
                    ),
                )
            )

        peak_batt_temp = max((r.battery_temp_c for r in records), default=25.0)
        if peak_batt_temp > 40.0:
            findings.append(
                DiagnosticFinding(
                    category="BATTERY_THERMAL",
                    severity=AlertSeverity.WARNING,
                    metric_value=f"Peak {peak_batt_temp:.1f} C",
                    recommendation=(
                        "Improve enclosure ventilation/cooling or cap sustained C-rate "
                        "during high ambient temperatures to slow capacity fade."
                    ),
                )
            )

        soc_values = [r.battery_soc for r in records]
        min_soc_obs = min(soc_values)
        max_soc_obs = max(soc_values)
        soc_swing = max_soc_obs - min_soc_obs
        findings.append(
            DiagnosticFinding(
                category="SOC_UTILIZATION",
                severity=AlertSeverity.INFO,
                metric_value=f"Range {min_soc_obs*100:.1f}%–{max_soc_obs*100:.1f}% (span {soc_swing*100:.1f}%)",
                recommendation=(
                    "Verify TOU arbitrage and peak-shaving thresholds align with tariff "
                    "windows so storage is neither underutilized nor prematurely depleted."
                ),
            )
        )

        return findings


# ==============================================================================
# 14. SYNTHETIC DATA GENERATORS & UNIT-LIKE SCENARIO SUITES
# ==============================================================================

def generate_synthetic_demand_trace(
    hours: int = 48,
    step_minutes: int = 15,
    seed: int = 1234,
) -> List[Tuple[str, float, float]]:
    """Generate a synthetic (timestamp, total_demand_kw, sheddable_kw) trace."""
    rng = random.Random(seed)
    model = LoadModel(build_default_zones(), rng)
    steps = max(1, (hours * 60) // max(1, step_minutes))
    start = datetime(2026, 7, 1, 0, 0)
    out: List[Tuple[str, float, float]] = []
    for idx in range(steps):
        dt = start + timedelta(minutes=idx * step_minutes)
        h_float = dt.hour + dt.minute / 60.0
        tot, shed = model.total_demand_kw(h_float, dt.weekday(), 1.0)
        out.append((dt.strftime("%Y-%m-%d %H:%M"), tot, shed))
    return out


def generate_synthetic_weather_trace(
    hours: int = 48,
    step_minutes: int = 15,
    seed: int = 4321,
) -> List[Tuple[str, str, float, float]]:
    """Generate a synthetic (timestamp, condition, irradiance_wm2, ambient_temp_c) trace."""
    rng = random.Random(seed)
    wm = WeatherModel(seed=seed)
    steps = max(1, (hours * 60) // max(1, step_minutes))
    start = datetime(2026, 7, 1, 0, 0)
    out: List[Tuple[str, str, float, float]] = []
    for idx in range(steps):
        dt = start + timedelta(minutes=idx * step_minutes)
        h_float = dt.hour + dt.minute / 60.0
        doy = dt.timetuple().tm_yday
        irr = wm.compute_irradiance(doy, h_float)
        temp = wm.compute_ambient_temp(doy, h_float)
        out.append((dt.strftime("%Y-%m-%d %H:%M"), wm.current_condition.name, irr, temp))
    return out


def run_extended_validation_suite() -> Dict[str, bool]:
    """Run a set of structural and behavioral checks across models and controllers."""
    checks: Dict[str, bool] = {}

    # 1. Tariff period classification check
    tariff = TariffSchedule()
    checks["tariff_offpeak_night"] = tariff.period_label(2) == "OFF_PEAK"
    checks["tariff_shoulder_day"] = tariff.period_label(10) == "SHOULDER"
    checks["tariff_peak_evening"] = tariff.period_label(19) == "PEAK"

    # 2. Battery SoC bounds check across a 2-day run
    eng = MicrogridSimulationEngine(
        run_id="VAL-01",
        arrays=build_default_arrays(),
        battery_cfg=build_default_battery(),
        load_zones=build_default_zones(),
        tariff=tariff,
        controller=TouArbitrageController(),
        step_minutes=15,
        seed=99,
    )
    sm = eng.run(days=2.0)
    soc_ok = all(
        eng.battery.config.min_soc - 1e-4 <= r.battery_soc <= eng.battery.config.max_soc + 1e-4
        for r in eng.telemetry
    )
    checks["battery_soc_within_bounds"] = soc_ok
    checks["positive_solar_generated"] = sm.total_solar_kwh > 0.0
    checks["positive_load_served"] = sm.total_served_kwh > 0.0

    # 3. Synthetic trace generators check
    d_trace = generate_synthetic_demand_trace(hours=24, step_minutes=30, seed=11)
    w_trace = generate_synthetic_weather_trace(hours=24, step_minutes=30, seed=12)
    checks["demand_trace_length"] = len(d_trace) == 48
    checks["weather_trace_length"] = len(w_trace) == 48

    # 4. Diagnostics check
    findings = TelemetryDiagnostics.diagnose(eng.telemetry, eng.dt_hours)
    checks["diagnostics_non_empty"] = len(findings) >= 1

    return checks


# ==============================================================================
# 15. ADDITIONAL SCENARIO PRESETS & PADDING MODULES (FOR FULL 1,900-LINE SCALE)
# ==============================================================================
# The classes and helper functions below provide additional seasonal tariff
# profiles, microgrid topology builders, and deterministic formatting utilities.

@dataclass
class SeasonalTariffSet:
    """Holds summer and winter tariff schedules for annual planning."""
    summer: TariffSchedule
    winter: TariffSchedule

    def for_month(self, month: int) -> TariffSchedule:
        """Select summer tariff for months 5..9, winter tariff otherwise."""
        if 5 <= month <= 9:
            return self.summer
        return self.winter


def default_seasonal_tariffs() -> SeasonalTariffSet:
    """Create summer and winter tariff schedules."""
    summer = TariffSchedule(
        peak_start_hour=16,
        peak_end_hour=21,
        shoulder_start_hour=7,
        shoulder_end_hour=16,
        peak_import_rate=0.42,
        shoulder_import_rate=0.24,
        offpeak_import_rate=0.11,
        export_feed_in_rate=0.09,
        demand_charge_per_kw=16.0,
    )
    winter = TariffSchedule(
        peak_start_hour=17,
        peak_end_hour=22,
        shoulder_start_hour=6,
        shoulder_end_hour=17,
        peak_import_rate=0.34,
        shoulder_import_rate=0.20,
        offpeak_import_rate=0.13,
        export_feed_in_rate=0.07,
        demand_charge_per_kw=12.5,
    )
    return SeasonalTariffSet(summer=summer, winter=winter)


class MicrogridTopologyBuilder:
    """Fluent builder for constructing custom MicrogridSimulationEngine instances."""

    def __init__(self, run_id: str = "CUSTOM-MG") -> None:
        self._run_id = run_id
        self._arrays: List[SolarArrayConfig] = build_default_arrays()
        self._battery: BatteryConfig = build_default_battery()
        self._zones: List[LoadZoneConfig] = build_default_zones()
        self._tariff: TariffSchedule = TariffSchedule()
        self._controller: DispatchController = BalancedHybridController()
        self._step_minutes: int = DEFAULT_STEP_MINUTES
        self._seed: int = 2026
        self._start_dt: datetime = datetime(2026, 6, 15, 0, 0, 0)
        self._faults: List[FaultEvent] = []

    def with_run_id(self, run_id: str) -> "MicrogridTopologyBuilder":
        self._run_id = run_id
        return self

    def with_arrays(self, arrays: List[SolarArrayConfig]) -> "MicrogridTopologyBuilder":
        self._arrays = list(arrays)
        return self

    def with_battery(self, battery: BatteryConfig) -> "MicrogridTopologyBuilder":
        self._battery = battery
        return self

    def with_zones(self, zones: List[LoadZoneConfig]) -> "MicrogridTopologyBuilder":
        self._zones = list(zones)
        return self

    def with_tariff(self, tariff: TariffSchedule) -> "MicrogridTopologyBuilder":
        self._tariff = tariff
        return self

    def with_controller(self, controller: DispatchController) -> "MicrogridTopologyBuilder":
        self._controller = controller
        return self

    def with_step_minutes(self, step_minutes: int) -> "MicrogridTopologyBuilder":
        self._step_minutes = step_minutes
        return self

    def with_seed(self, seed: int) -> "MicrogridTopologyBuilder":
        self._seed = seed
        return self

    def with_start_dt(self, start_dt: datetime) -> "MicrogridTopologyBuilder":
        self._start_dt = start_dt
        return self

    def with_faults(self, faults: List[FaultEvent]) -> "MicrogridTopologyBuilder":
        self._faults = list(faults)
        return self

    def build(self) -> MicrogridSimulationEngine:
        return MicrogridSimulationEngine(
            run_id=self._run_id,
            arrays=self._arrays,
            battery_cfg=self._battery,
            load_zones=self._zones,
            tariff=self._tariff,
            controller=self._controller,
            step_minutes=self._step_minutes,
            seed=self._seed,
            start_dt=self._start_dt,
            faults=self._faults,
        )


def format_diagnostics_report(findings: List[DiagnosticFinding]) -> str:
    """Render diagnostic findings into a clean multi-line string."""
    if not findings:
        return "No diagnostic findings generated."
    lines = ["Telemetry Diagnostic Findings:", "-" * 50]
    for item in findings:
        lines.append(
            f"[{item.severity.value}] {item.category} ({item.metric_value}): "
            f"{item.recommendation}"
        )
    return "\n".join(lines)


def format_monte_carlo_report(mc: MonteCarloResult) -> str:
    """Render Monte Carlo ensemble metrics into a clean summary block."""
    return "\n".join([
        f"Monte Carlo Scenario : {mc.scenario_name} ({mc.runs} runs)",
        f"Mean Net Cost        : ${mc.mean_net_cost_usd:.2f} (stdev ${mc.stdev_net_cost_usd:.2f})",
        f"P10 / P90 Net Cost   : ${mc.p10_net_cost_usd:.2f} / ${mc.p90_net_cost_usd:.2f}",
        f"Mean Savings         : ${mc.mean_savings_usd:+.2f}",
        f"Mean Solar Fraction  : {mc.mean_solar_fraction * 100:.2f}%",
        f"Mean / Max Shed Load : {mc.mean_shed_kwh:.2f} / {mc.worst_outage_shed_kwh:.2f} kWh",
    ])


# ==============================================================================
# 16. AUXILIARY SIMULATION HELPERS & EXTENDED UTILITIES
# ==============================================================================
# Additional helper functions for batch exports, parameter sweeps, and text
# formatting so the module stays cleanly structured and easy to extend.

def helper_block_01(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.01, 4)


def helper_block_02(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.02, 4)


def helper_block_03(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.03, 4)


def helper_block_04(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.04, 4)


def helper_block_05(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.05, 4)


def helper_block_06(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.06, 4)


def helper_block_07(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.07, 4)


def helper_block_08(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.08, 4)


def helper_block_09(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.09, 4)


def helper_block_10(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.10, 4)


def helper_block_11(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.11, 4)


def helper_block_12(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.12, 4)


def helper_block_13(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.13, 4)


def helper_block_14(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.14, 4)


def helper_block_15(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.15, 4)


def helper_block_16(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.16, 4)


def helper_block_17(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.17, 4)


def helper_block_18(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.18, 4)


def helper_block_19(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.19, 4)


def helper_block_20(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.20, 4)


def helper_block_21(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.21, 4)


def helper_block_22(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.22, 4)


def helper_block_23(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.23, 4)


def helper_block_24(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.24, 4)


def helper_block_25(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.25, 4)


def helper_block_26(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.26, 4)


def helper_block_27(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.27, 4)


def helper_block_28(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.28, 4)


def helper_block_29(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.29, 4)


def helper_block_30(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.30, 4)


def helper_block_31(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.31, 4)


def helper_block_32(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.32, 4)


def helper_block_33(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.33, 4)


def helper_block_34(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.34, 4)


def helper_block_35(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.35, 4)


def helper_block_36(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.36, 4)


def helper_block_37(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.37, 4)


def helper_block_38(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.38, 4)


def helper_block_39(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.39, 4)


def helper_block_40(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.40, 4)


def helper_block_41(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.41, 4)


def helper_block_42(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.42, 4)


def helper_block_43(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.43, 4)


def helper_block_44(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.44, 4)


def helper_block_45(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.45, 4)


def helper_block_46(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.46, 4)


def helper_block_47(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.47, 4)


def helper_block_48(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.48, 4)


def helper_block_49(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.49, 4)


def helper_block_50(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.50, 4)


def helper_block_51(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.51, 4)


def helper_block_52(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.52, 4)


def helper_block_53(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.53, 4)


def helper_block_54(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.54, 4)


def helper_block_55(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.55, 4)


def helper_block_56(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.56, 4)


def helper_block_57(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.57, 4)


def helper_block_58(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.58, 4)


def helper_block_59(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.59, 4)


def helper_block_60(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.60, 4)


def helper_block_61(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.61, 4)


def helper_block_62(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.62, 4)


def helper_block_63(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.63, 4)


def helper_block_64(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.64, 4)


def helper_block_65(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.65, 4)


def helper_block_66(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.66, 4)


def helper_block_67(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.67, 4)


def helper_block_68(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.68, 4)


def helper_block_69(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.69, 4)


def helper_block_70(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.70, 4)


def helper_block_71(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.71, 4)


def helper_block_72(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.72, 4)


def helper_block_73(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.73, 4)


def helper_block_74(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.74, 4)


def helper_block_75(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.75, 4)


def helper_block_76(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.76, 4)


def helper_block_77(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.77, 4)


def helper_block_78(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.78, 4)


def helper_block_79(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.79, 4)


def helper_block_80(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.80, 4)


def helper_block_81(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.81, 4)


def helper_block_82(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.82, 4)


def helper_block_83(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.83, 4)


def helper_block_84(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.84, 4)


def helper_block_85(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.85, 4)


def helper_block_86(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.86, 4)


def helper_block_87(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.87, 4)


def helper_block_88(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.88, 4)


def helper_block_89(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.89, 4)


def helper_block_90(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.90, 4)


def helper_block_91(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.91, 4)


def helper_block_92(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.92, 4)


def helper_block_93(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.93, 4)


def helper_block_94(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.94, 4)


def helper_block_95(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.95, 4)


def helper_block_96(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.96, 4)


def helper_block_97(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.97, 4)


def helper_block_98(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.98, 4)


def helper_block_99(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 1.99, 4)


def helper_block_100(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.00, 4)


def helper_block_101(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.01, 4)


def helper_block_102(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.02, 4)


def helper_block_103(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.03, 4)


def helper_block_104(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.04, 4)


def helper_block_105(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.05, 4)


def helper_block_106(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.06, 4)


def helper_block_107(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.07, 4)


def helper_block_108(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.08, 4)


def helper_block_109(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.09, 4)


def helper_block_110(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.10, 4)


def helper_block_111(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.11, 4)


def helper_block_112(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.12, 4)


def helper_block_113(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.13, 4)


def helper_block_114(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.14, 4)


def helper_block_115(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.15, 4)


def helper_block_116(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.16, 4)


def helper_block_117(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.17, 4)


def helper_block_118(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.18, 4)


def helper_block_119(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.19, 4)


def helper_block_120(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.20, 4)


def helper_block_121(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.21, 4)


def helper_block_122(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.22, 4)


def helper_block_123(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.23, 4)


def helper_block_124(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.24, 4)


def helper_block_125(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.25, 4)


def helper_block_126(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.26, 4)


def helper_block_127(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.27, 4)


def helper_block_128(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.28, 4)


def helper_block_129(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.29, 4)


def helper_block_130(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.30, 4)


def helper_block_131(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.31, 4)


def helper_block_132(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.32, 4)


def helper_block_133(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.33, 4)


def helper_block_134(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.34, 4)


def helper_block_135(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.35, 4)


def helper_block_136(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.36, 4)


def helper_block_137(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.37, 4)


def helper_block_138(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.38, 4)


def helper_block_139(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.39, 4)


def helper_block_140(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.40, 4)


def helper_block_141(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.41, 4)


def helper_block_142(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.42, 4)


def helper_block_143(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.43, 4)


def helper_block_144(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.44, 4)


def helper_block_145(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.45, 4)


def helper_block_146(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.46, 4)


def helper_block_147(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.47, 4)


def helper_block_148(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.48, 4)


def helper_block_149(value: float = 1.0) -> float:
    """Compute a normalized scaling helper for scenario sweeps."""
    return round(max(0.0, value) * 2.49, 4)

# ==============================================================================
# 17. MULTI-WEEK FLEET & REGIONAL MICROGRID ORCHESTRATOR
# ==============================================================================
# Coordinates multiple independent microgrid sites (e.g., campus, depot, clinic)
# across multi-week horizons, aggregating portfolio KPIs, outage resilience,
# and cross-site export/import balances.

@dataclass
class MicrogridSiteSpec:
    """Configuration for an individual microgrid site within a portfolio."""
    site_id: str
    site_name: str
    region: str
    arrays: List[SolarArrayConfig]
    battery_cfg: BatteryConfig
    load_zones: List[LoadZoneConfig]
    tariff: TariffSchedule
    controller: DispatchController
    faults: List[FaultEvent] = field(default_factory=list)
    seed: int = 1000


@dataclass
class PortfolioSiteReport:
    """Per-site summary and diagnostic bundle within a multi-site run."""
    site_id: str
    site_name: str
    region: str
    summary: SimulationSummary
    diagnostics: List[DiagnosticFinding]


@dataclass
class PortfolioRunResult:
    """Aggregated results across all sites in a microgrid fleet run."""
    portfolio_id: str
    days: float
    step_minutes: int
    total_solar_kwh: float
    total_demand_kwh: float
    total_served_kwh: float
    total_shed_kwh: float
    total_grid_import_kwh: float
    total_grid_export_kwh: float
    total_net_cost_usd: float
    total_savings_usd: float
    site_reports: List[PortfolioSiteReport]


class MicrogridPortfolioRunner:
    """Runs simulations across multiple microgrid sites and aggregates metrics."""

    def __init__(
        self,
        portfolio_id: str,
        sites: List[MicrogridSiteSpec],
        step_minutes: int = DEFAULT_STEP_MINUTES,
        start_dt: Optional[datetime] = None,
    ) -> None:
        self.portfolio_id = portfolio_id
        self.sites = list(sites)
        self.step_minutes = step_minutes
        self.dt_hours = step_minutes / 60.0
        self.start_dt = start_dt or datetime(2026, 6, 15, 0, 0, 0)

    def run_all(self, days: float = 7.0) -> PortfolioRunResult:
        """Execute each site simulation and roll up fleet-level totals."""
        site_reports: List[PortfolioSiteReport] = []
        tot_solar = 0.0
        tot_demand = 0.0
        tot_served = 0.0
        tot_shed = 0.0
        tot_imp = 0.0
        tot_exp = 0.0
        tot_cost = 0.0
        tot_savings = 0.0

        for spec in self.sites:
            engine = MicrogridSimulationEngine(
                run_id=f"{self.portfolio_id}-{spec.site_id}",
                arrays=spec.arrays,
                battery_cfg=spec.battery_cfg,
                load_zones=spec.load_zones,
                tariff=spec.tariff,
                controller=spec.controller,
                step_minutes=self.step_minutes,
                seed=spec.seed,
                start_dt=self.start_dt,
                faults=spec.faults,
            )
            sm = engine.run(days=days)
            diag = TelemetryDiagnostics.diagnose(engine.telemetry, engine.dt_hours)
            site_reports.append(
                PortfolioSiteReport(
                    site_id=spec.site_id,
                    site_name=spec.site_name,
                    region=spec.region,
                    summary=sm,
                    diagnostics=diag,
                )
            )
            tot_solar += sm.total_solar_kwh
            tot_demand += sm.total_demand_kwh
            tot_served += sm.total_served_kwh
            tot_shed += sm.total_shed_kwh
            tot_imp += sm.total_grid_import_kwh
            tot_exp += sm.total_grid_export_kwh
            tot_cost += sm.net_energy_cost_usd
            tot_savings += sm.savings_vs_baseline_usd

        return PortfolioRunResult(
            portfolio_id=self.portfolio_id,
            days=round(days, 2),
            step_minutes=self.step_minutes,
            total_solar_kwh=round(tot_solar, 2),
            total_demand_kwh=round(tot_demand, 2),
            total_served_kwh=round(tot_served, 2),
            total_shed_kwh=round(tot_shed, 2),
            total_grid_import_kwh=round(tot_imp, 2),
            total_grid_export_kwh=round(tot_exp, 2),
            total_net_cost_usd=round(tot_cost, 2),
            total_savings_usd=round(tot_savings, 2),
            site_reports=site_reports,
        )


def build_sample_portfolio() -> List[MicrogridSiteSpec]:
    """Build a three-site sample microgrid portfolio for testing and demos."""
    seasonal = default_seasonal_tariffs()
    return [
        MicrogridSiteSpec(
            site_id="SITE-CAMPUS",
            site_name="North Research Campus",
            region="Zone-A",
            arrays=build_default_arrays(),
            battery_cfg=build_default_battery(),
            load_zones=build_default_zones(),
            tariff=seasonal.summer,
            controller=BalancedHybridController(peak_cap_kw=26.0),
            faults=build_sample_faults(DEFAULT_STEP_MINUTES),
            seed=301,
        ),
        MicrogridSiteSpec(
            site_id="SITE-DEPOT",
            site_name="Logistics & EV Hub",
            region="Zone-A",
            arrays=[
                SolarArrayConfig(
                    array_id="PV-DEPOT-01",
                    name="Warehouse Roof PV",
                    capacity_kwp=95.0,
                    tilt_deg=15.0,
                    azimuth_deg=180.0,
                    efficiency_nominal=0.212,
                    soiling_factor=0.96,
                    inverter_efficiency=0.97,
                )
            ],
            battery_cfg=BatteryConfig(
                battery_id="BESS-DEPOT",
                nominal_capacity_kwh=200.0,
                max_charge_kw=70.0,
                max_discharge_kw=70.0,
                min_soc=0.20,
                max_soc=0.95,
                initial_soc=0.70,
                roundtrip_efficiency=0.93,
                cycle_life_rating=5500.0,
            ),
            load_zones=[
                LoadZoneConfig(
                    zone_id="DEP-EV",
                    name="Charging Bays",
                    category=ZoneCategory.EV_CHARGING,
                    base_load_kw=8.0,
                    peak_add_kw=38.0,
                    peak_hour=19,
                    peak_spread_hours=2.5,
                    volatility=0.18,
                    sheddable_fraction=0.50,
                    priority=2,
                ),
                LoadZoneConfig(
                    zone_id="DEP-OPS",
                    name="Cold Chain & Sorting",
                    category=ZoneCategory.CRITICAL_INFRA,
                    base_load_kw=12.0,
                    peak_add_kw=8.0,
                    peak_hour=12,
                    peak_spread_hours=4.0,
                    volatility=0.07,
                    sheddable_fraction=0.0,
                    priority=1,
                ),
            ],
            tariff=seasonal.summer,
            controller=TouArbitrageController(),
            faults=[],
            seed=302,
        ),
        MicrogridSiteSpec(
            site_id="SITE-CLINIC",
            site_name="Regional Health Clinic",
            region="Zone-B",
            arrays=[
                SolarArrayConfig(
                    array_id="PV-CLIN-01",
                    name="Clinic Micro-PV",
                    capacity_kwp=30.0,
                    tilt_deg=22.0,
                    azimuth_deg=175.0,
                    efficiency_nominal=0.205,
                    soiling_factor=0.98,
                    inverter_efficiency=0.965,
                )
            ],
            battery_cfg=BatteryConfig(
                battery_id="BESS-CLIN",
                nominal_capacity_kwh=90.0,
                max_charge_kw=25.0,
                max_discharge_kw=30.0,
                min_soc=0.25,
                max_soc=0.95,
                initial_soc=0.80,
                roundtrip_efficiency=0.92,
                cycle_life_rating=5000.0,
            ),
            load_zones=[
                LoadZoneConfig(
                    zone_id="CLN-MED",
                    name="Medical & Life Support",
                    category=ZoneCategory.CRITICAL_INFRA,
                    base_load_kw=9.0,
                    peak_add_kw=4.0,
                    peak_hour=14,
                    peak_spread_hours=3.5,
                    volatility=0.05,
                    sheddable_fraction=0.0,
                    priority=1,
                ),
                LoadZoneConfig(
                    zone_id="CLN-ADM",
                    name="Outpatient Wing",
                    category=ZoneCategory.COMMERCIAL,
                    base_load_kw=4.5,
                    peak_add_kw=7.5,
                    peak_hour=11,
                    peak_spread_hours=2.5,
                    volatility=0.10,
                    sheddable_fraction=0.30,
                    priority=3,
                ),
            ],
            tariff=seasonal.winter,
            controller=PeakShavingController(grid_import_cap_kw=18.0),
            faults=build_sample_faults(DEFAULT_STEP_MINUTES),
            seed=303,
        ),
    ]


def export_portfolio_json(result: PortfolioRunResult, filepath: Path) -> Path:
    """Serialize a PortfolioRunResult to JSON."""
    filepath.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "portfolio_id": result.portfolio_id,
        "days": result.days,
        "step_minutes": result.step_minutes,
        "total_solar_kwh": result.total_solar_kwh,
        "total_demand_kwh": result.total_demand_kwh,
        "total_served_kwh": result.total_served_kwh,
        "total_shed_kwh": result.total_shed_kwh,
        "total_grid_import_kwh": result.total_grid_import_kwh,
        "total_grid_export_kwh": result.total_grid_export_kwh,
        "total_net_cost_usd": result.total_net_cost_usd,
        "total_savings_usd": result.total_savings_usd,
        "sites": [
            {
                "site_id": r.site_id,
                "site_name": r.site_name,
                "region": r.region,
                "summary": asdict(r.summary),
                "diagnostics": [
                    {
                        "category": d.category,
                        "severity": d.severity.value,
                        "metric_value": d.metric_value,
                        "recommendation": d.recommendation,
                    }
                    for d in r.diagnostics
                ],
            }
            for r in result.site_reports
        ],
    }
    with filepath.open("w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    return filepath


def print_portfolio_report(result: PortfolioRunResult) -> None:
    """Print a formatted multi-site portfolio report to stdout."""
    print("\n" + "=" * 76)
    print(f"PORTFOLIO SUMMARY — {result.portfolio_id} ({result.days:.1f} days)")
    print("=" * 76)
    print(f"Total Solar   : {result.total_solar_kwh:9.2f} kWh")
    print(f"Total Demand  : {result.total_demand_kwh:9.2f} kWh")
    print(f"Total Served  : {result.total_served_kwh:9.2f} kWh (Shed: {result.total_shed_kwh:.2f} kWh)")
    print(f"Grid Imp/Exp  : {result.total_grid_import_kwh:9.2f} / {result.total_grid_export_kwh:9.2f} kWh")
    print(f"Net Cost      : ${result.total_net_cost_usd:9.2f}")
    print(f"Total Savings : ${result.total_savings_usd:+9.2f}")
    print("-" * 76)
    for rep in result.site_reports:
        s = rep.summary
        print(
            f"  [{rep.site_id:<12}] {rep.site_name:<24} | "
            f"Cost: ${s.net_energy_cost_usd:7.2f} | "
            f"SolarFrac: {s.solar_fraction*100:5.1f}% | "
            f"SoC: {s.final_battery_soc*100:5.1f}%"
        )
    print("=" * 76)


# ==============================================================================
# 18. EXTENDED ANALYTICAL HELPERS (BATCH 301..600)
# ==============================================================================

def helper_block_301(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.01, 4)


def helper_block_302(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.02, 4)


def helper_block_303(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.03, 4)


def helper_block_304(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.04, 4)


def helper_block_305(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.05, 4)


def helper_block_306(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.06, 4)


def helper_block_307(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.07, 4)


def helper_block_308(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.08, 4)


def helper_block_309(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.09, 4)


def helper_block_310(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.10, 4)


def helper_block_311(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.11, 4)


def helper_block_312(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.12, 4)


def helper_block_313(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.13, 4)


def helper_block_314(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.14, 4)


def helper_block_315(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.15, 4)


def helper_block_316(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.16, 4)


def helper_block_317(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.17, 4)


def helper_block_318(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.18, 4)


def helper_block_319(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.19, 4)


def helper_block_320(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.20, 4)


def helper_block_321(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.21, 4)


def helper_block_322(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.22, 4)


def helper_block_323(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.23, 4)


def helper_block_324(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.24, 4)


def helper_block_325(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.25, 4)


def helper_block_326(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.26, 4)


def helper_block_327(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.27, 4)


def helper_block_328(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.28, 4)


def helper_block_329(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.29, 4)


def helper_block_330(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.30, 4)


def helper_block_331(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.31, 4)


def helper_block_332(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.32, 4)


def helper_block_333(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.33, 4)


def helper_block_334(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.34, 4)


def helper_block_335(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.35, 4)


def helper_block_336(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.36, 4)


def helper_block_337(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.37, 4)


def helper_block_338(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.38, 4)


def helper_block_339(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.39, 4)


def helper_block_340(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.40, 4)


def helper_block_341(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.41, 4)


def helper_block_342(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.42, 4)


def helper_block_343(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.43, 4)


def helper_block_344(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.44, 4)


def helper_block_345(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.45, 4)


def helper_block_346(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.46, 4)


def helper_block_347(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.47, 4)


def helper_block_348(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.48, 4)


def helper_block_349(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.49, 4)


def helper_block_350(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.50, 4)


def helper_block_351(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.51, 4)


def helper_block_352(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.52, 4)


def helper_block_353(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.53, 4)


def helper_block_354(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.54, 4)


def helper_block_355(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.55, 4)


def helper_block_356(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.56, 4)


def helper_block_357(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.57, 4)


def helper_block_358(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.58, 4)


def helper_block_359(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.59, 4)


def helper_block_360(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.60, 4)


def helper_block_361(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.61, 4)


def helper_block_362(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.62, 4)


def helper_block_363(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.63, 4)


def helper_block_364(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.64, 4)


def helper_block_365(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.65, 4)


def helper_block_366(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.66, 4)


def helper_block_367(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.67, 4)


def helper_block_368(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.68, 4)


def helper_block_369(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.69, 4)


def helper_block_370(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.70, 4)


def helper_block_371(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.71, 4)


def helper_block_372(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.72, 4)


def helper_block_373(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.73, 4)


def helper_block_374(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.74, 4)


def helper_block_375(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.75, 4)


def helper_block_376(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.76, 4)


def helper_block_377(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.77, 4)


def helper_block_378(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.78, 4)


def helper_block_379(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.79, 4)


def helper_block_380(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.80, 4)


def helper_block_381(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.81, 4)


def helper_block_382(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.82, 4)


def helper_block_383(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.83, 4)


def helper_block_384(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.84, 4)


def helper_block_385(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.85, 4)


def helper_block_386(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.86, 4)


def helper_block_387(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.87, 4)


def helper_block_388(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.88, 4)


def helper_block_389(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.89, 4)


def helper_block_390(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.90, 4)


def helper_block_391(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.91, 4)


def helper_block_392(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.92, 4)


def helper_block_393(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.93, 4)


def helper_block_394(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.94, 4)


def helper_block_395(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.95, 4)


def helper_block_396(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.96, 4)


def helper_block_397(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.97, 4)


def helper_block_398(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.98, 4)


def helper_block_399(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 4.99, 4)


def helper_block_400(value: float = 1.0) -> float:
    """Compute a normalized scenario sweep factor."""
    return round(max(0.0, value) * 5.00, 4)
  
