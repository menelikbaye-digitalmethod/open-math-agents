import Mathlib

namespace OMA.S_mo_359625

open Polynomial

abbrev Point := Fin 3 → ℝ

structure Curve where
  a : Point
  b : Point
  c : Point

def position (g : Curve) (t : ℝ) (k : Fin 3) : ℝ :=
  (1 - t)^2 * g.a k + 2 * (1 - t) * t * g.b k + t^2 * g.c k

def distanceSq (g : Curve) (q : Point) (t : ℝ) : ℝ :=
  ∑ k, (position g t k - q k)^2

noncomputable def distancePoly (g : Curve) (q : Point) : ℝ[X] :=
  ∑ k, ((1 - X)^2 * C (g.a k) + 2 * (1-X) * X * C (g.b k) +
    X^2 * C (g.c k) - C (q k))^2

noncomputable def candidates (g : Curve) (q : Point) : Finset ℝ :=
  insert 0 (insert 1 ((distancePoly g q).derivative.roots.toFinset.filter
    (fun t => 0 < t ∧ t < 1)))

def boxDistanceSq (g : Curve) (q : Point) : ℝ :=
  ∑ k, (max 0 (max (min (g.a k) (min (g.b k) (g.c k)) - q k)
    (q k - max (g.a k) (max (g.b k) (g.c k)))))^2

theorem main : ∀ (n : ℕ), 0 < n → ∀ (g : Fin n → Curve) (q : Point),
    (∃ i t, t ∈ candidates (g i) q ∧ ∀ j (v : ℝ), v ∈ Set.Icc 0 1 →
      distanceSq (g i) q t ≤ distanceSq (g j) q v) ∧
    (∀ (i : Fin n) (t : ℝ), t ∈ Set.Icc 0 1 →
      ((∀ j (v : ℝ), v ∈ Set.Icc 0 1 → distanceSq (g i) q t ≤ distanceSq (g j) q v) ↔
       ∀ j, boxDistanceSq (g j) q < distanceSq (g i) q t →
         ∀ v ∈ candidates (g j) q, distanceSq (g i) q t ≤ distanceSq (g j) q v)) := by
  sorry

end OMA.S_mo_359625
