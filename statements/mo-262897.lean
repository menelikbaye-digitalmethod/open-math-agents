import Mathlib

namespace OMA.S_mo_262897

open scoped BigOperators

/-- Coordinate series for local homogeneous lifts of the factors of a Segre curve. -/
abbrev Factors {d : ℕ} (dim : Fin d → ℕ) :=
  (a : Fin d) → Fin (dim a) → PowerSeries ℂ

/-- The lifts are convergent near zero and each factor has nonzero value at zero. -/
def AnalyticAtOrigin {d : ℕ} {dim : Fin d → ℕ} (f : Factors dim) : Prop :=
  (∀ a, ∃ i, PowerSeries.coeff 0 (f a i) ≠ 0) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ a i (z : ℂ), ‖z‖ < r →
      Summable (fun n : ℕ => PowerSeries.coeff n (f a i) * z ^ n)

noncomputable def jet {d : ℕ} {dim : Fin d → ℕ} (f : Factors dim) (n : ℕ)
    (i : (a : Fin d) → Fin (dim a)) : ℂ :=
  PowerSeries.coeff n (∏ a, f a (i a))

noncomputable def jetSpan {d r : ℕ} {dim : Fin d → ℕ} (f : Factors dim)
    (orders : Fin r → ℕ) : Submodule ℂ (((a : Fin d) → Fin (dim a)) → ℂ) :=
  Submodule.span ℂ (Set.range fun j => jet f (orders j))

def jumpOrders (k m : ℕ) (j : Fin (k + 1)) : ℕ :=
  if j.val < k then j.val else m

/-- Taylor coefficients yield the same osculating flags as derivatives. A local
nonvanishing homogeneous lift of a Segre curve factors in some affine chart. -/
theorem main :
    ∀ (d : ℕ) (dim : Fin d → ℕ) (f : Factors dim) (k m : ℕ),
      0 < k → k ≤ m → AnalyticAtOrigin f →
      LinearIndependent ℂ (fun j : Fin (k + 1) => jet f (jumpOrders k m j)) →
      (∀ n, k ≤ n → n < m → jet f n ∈ jetSpan f (fun j : Fin k => j.val)) →
      ∃ g : Factors dim, AnalyticAtOrigin g ∧
        (∀ i, 1 ≤ i → i < k →
          jetSpan g (fun j : Fin (i + 1) => j.val) =
            jetSpan f (fun j : Fin (i + 1) => j.val)) ∧
        jetSpan g (fun j : Fin (k + 1) => j.val) = jetSpan f (jumpOrders k m) := by sorry

end OMA.S_mo_262897
