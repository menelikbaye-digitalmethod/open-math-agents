import Mathlib
/-! # Computing Bohr Radii
https://mathoverflow.net/questions/317314

Reduction to real closed field sample-point computation. Complex variables stand for pairs of
real variables; norms in the finite formulas can be encoded by nonnegative square roots.
-/
namespace OMA.S_mo_317314
abbrev Ind (m n : ℕ) := {a : Fin n → Fin (m+1) // ∑ j, (a j : ℕ) ≤ m}
abbrev Co (m n : ℕ) := Ind m n → ℂ
noncomputable def val {m n} (c : Co m n) (z : Fin n → ℂ) := ∑ a, c a * ∏ j, z j ^ ((a.val j : ℕ))
noncomputable def maj {m n} (c : Co m n) (r : ℝ) := ∑ a, ‖c a‖ * r ^ (∑ j, (a.val j : ℕ))
def disk {n} (z : Fin n → ℂ) := ∀ j, ‖z j‖ ≤ 1
def good (m n : ℕ) (r : ℝ) := ∀ c : Co m n, ∃ z, disk z ∧ maj c r ≤ ‖val c z‖
noncomputable def radius (m n : ℕ) := sSup {r : ℝ | r ∈ Set.Icc 0 1 ∧ good m n r}
/-- Finite ordered-real sample-point query at precision 1/(k+1). -/
def query (m n k : ℕ) (c : Co m n) (t : ℝ) := (∃ a, c a ≠ 0 ∧ 0 < ∑ j, (a.val j : ℕ)) ∧ t ∈ Set.Icc 0 1 ∧
 (∃ z, disk z ∧ maj c t = ‖val c z‖ ∧ ∀ w, disk w → ‖val c w‖ ≤ ‖val c z‖) ∧
 (∀ r ∈ Set.Icc 0 1, good m n r → r ≤ t) ∧ good m n (max 0 (t - 1 / ((k:ℝ)+1)))
theorem main : ∀ m n : ℕ, 0 < m → 0 < n → (∀ k, ∃ c t, query m n k c t) ∧
 ∀ (c : ℕ → Co m n) (t : ℕ → ℝ), (∀ k, query m n k (c k) (t k)) → Filter.Tendsto t Filter.atTop (nhds (radius m n)) := by sorry
end OMA.S_mo_317314
