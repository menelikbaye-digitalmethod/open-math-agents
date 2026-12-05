import Mathlib

namespace OMA.S_mo_214596

open Filter Topology

abbrev E (n : ℕ) := Fin n → ℝ

/-- The true feasible set: `K` intersected with the sublevel sets `{G i ≤ 0}`. -/
def Feas {n m : ℕ} (G : Fin m → E n → ℝ) (K : Set (E n)) : Set (E n) :=
  K ∩ ⋂ i, {x | G i x ≤ 0}

/-- The estimated feasible set at stage `N`. -/
def FeasN {n m : ℕ} (Gn : ℕ → Fin m → E n → ℝ) (K : Set (E n)) (N : ℕ) : Set (E n) :=
  K ∩ ⋂ i, {x | Gn N i x ≤ 0}

/-- Deterministic consistency of M-estimators when the constraint set is also estimated:
any limit point of estimated minimizers is a true minimizer of the limiting problem. -/
theorem main :
    ∀ {n m : ℕ} (K : Set (E n)) (H : E n → ℝ) (G : Fin m → E n → ℝ)
    (Hn : ℕ → E n → ℝ) (Gn : ℕ → Fin m → E n → ℝ)
    (x : ℕ → E n) (xlim : E n),
    IsCompact K →
    Convex ℝ K →
    ContinuousOn H K →
    ConvexOn ℝ K H →
    (∀ i, ContinuousOn (G i) K) →
    (∀ i, ConvexOn ℝ K (G i)) →
    (∃ y ∈ K, ∀ i, G i y < 0) →
    TendstoUniformlyOn Hn H atTop K →
    (∀ i, TendstoUniformlyOn (fun N => Gn N i) (G i) atTop K) →
    (∀ N, x N ∈ FeasN Gn K N) →
    (∀ N, ∀ z ∈ FeasN Gn K N, Hn N (x N) ≤ Hn N z) →
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xlim)) →
    xlim ∈ K ∧
    (∀ i, G i xlim ≤ 0) ∧
    (∀ z ∈ K, (∀ i, G i z ≤ 0) → H xlim ≤ H z) := by
  sorry

end OMA.S_mo_214596
