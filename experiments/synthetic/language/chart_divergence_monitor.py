"""Local chart-risk diagnostics; a warning is not an asymptotic certificate.

Bounds supplied to outward_lower_bound must hold for every possible sample,
not merely the samples observed in this diagnostic batch. Choose the probed
coordinate before drawing a fresh diagnostic batch.
"""
from dataclasses import dataclass
import math
import numpy as np


@dataclass(frozen=True)
class ChartProbe:
    row: int
    column: int
    sign: float
    signed_coordinate: float
    pivot_smallest_singular_value: float
    coordinate_tangent_norm: float


def probe_largest_coordinate(x):
    """Grassmann graph metric, with ||dQ||_F^2 on horizontal frame tangents."""
    x = np.asarray(x, dtype=float)
    if x.ndim != 2 or not np.all(np.isfinite(x)):
        raise ValueError("A finite graph matrix is required")
    i, j = np.unravel_index(np.argmax(abs(x)), x.shape)
    sign = float(1 if x[i, j] >= 0 else -1)
    a = np.eye(x.shape[0]) + x @ x.T
    b = np.eye(x.shape[1]) + x.T @ x
    ei, ej = np.eye(x.shape[0])[:, i], np.eye(x.shape[1])[:, j]
    tangent_norm = math.sqrt(float(np.linalg.solve(a, ei)[i]
                                   * np.linalg.solve(b, ej)[j]))
    largest = np.linalg.norm(x, 2)
    return ChartProbe(int(i), int(j), sign, float(sign * x[i, j]),
        float(1 / np.hypot(1, largest)), tangent_norm)


def confidence_allocation(total_error, check_number):
    """Sum over checks k>=1 of delta/[k(k+1)] equals delta."""
    if not 0 < total_error < 1 or check_number < 1:
        raise ValueError("Require 0<delta<1 and an integer check number >=1")
    return total_error / (check_number * (check_number + 1))


def outward_lower_bound(samples, absolute_bound, error_probability):
    """One-sided Hoeffding bound for independent draws in [-B,B]."""
    samples = np.asarray(samples, dtype=float)
    if samples.ndim != 1 or len(samples) == 0 or not np.all(np.isfinite(samples)):
        raise ValueError("Require a nonempty finite scalar sample")
    if absolute_bound < 0 or not np.isfinite(absolute_bound):
        raise ValueError("Require a justified finite absolute bound")
    if not 0 < error_probability < 1:
        raise ValueError("Require 0<error_probability<1")
    if np.max(abs(samples)) > absolute_bound * (1 + 1e-12) + 1e-15:
        raise ValueError("A sample violates the supplied deterministic bound")
    radius = absolute_bound * math.sqrt(2 * math.log(1 / error_probability) / len(samples))
    return float(samples.mean() - radius), float(radius)


def warning(probe, drift_lower_bound, pivot_threshold=.5, gradient_threshold=.1):
    """Thresholds are declared engineering choices, not universal constants."""
    gradient_lower_bound = max(0., drift_lower_bound) / probe.coordinate_tangent_norm
    trigger = (probe.pivot_smallest_singular_value <= pivot_threshold
               and drift_lower_bound > 0
               and gradient_lower_bound >= gradient_threshold)
    return dict(trigger=bool(trigger), outward_drift_lower_bound=float(drift_lower_bound),
                geometric_gradient_lower_bound=float(gradient_lower_bound),
                pivot_smallest_singular_value=probe.pivot_smallest_singular_value)
