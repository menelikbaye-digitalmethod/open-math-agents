import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Prime-gap reformulation of the balanced semiprime system (`Erdos396.R1.H2.R1.H2.R1.H2.R2.H2.R1`)

Rewrites the simultaneous 18-form balanced semiprime problem in terms of the prime gap `d = r - p`:
* `H1`: Two gap inequalities `p ≤ 2 * c * d` and `(2 * c - 1) * d < p` imply all four sector
  bounds `p < p + d`, `c * d < p`, `p ≤ 2 * c * d`, and `2 * c * d ≤ p + d`.
* `H2`: Any balanced product `p * (p + d) ≥ 2 * B ^ 2` with `d < p` forces `B < p`.
* `H3`: All 18 residual linear forms `(2431 * 18!) / (i + 1) * (t + 1) - 1` exceed `2 * 18 ^ 2`.
* `H4`: The simplified prime-gap semiprime core with `i < p` eliminated and four sector bounds
  collapsed to two.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1

open Finset

/-- Two gap inequalities imply all four balanced semiprime sector bounds for `r = p + d`. -/
def H1 : Prop :=
  ∀ c p d : ℕ, 1 ≤ c → 1 ≤ d → p ≤ 2 * c * d → (2 * c - 1) * d < p →
    p < p + d ∧ c * ((p + d) - p) < p ∧ p ≤ 2 * (c * ((p + d) - p)) ∧
      2 * (c * ((p + d) - p)) ≤ p + d

/-- A balanced semiprime `p * (p + d)` at least `2 * B ^ 2` with `d < p` forces `B < p`. -/
def H2 : Prop :=
  ∀ B p d : ℕ, d < p → 2 * B ^ 2 ≤ p * (p + d) → B < p

/-- Every one of the 18 linear forms `(2431 * 18!) / (i + 1) * (t + 1) - 1` is at least `2 * 18 ^ 2`. -/
def H3 : Prop :=
  ∀ t : ℕ, ∀ i ∈ range 18, 2 * 18 ^ 2 ≤ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) - 1

/-- Simplified prime-gap semiprime system with `r = p + d`, `i < p` eliminated, and two gap bounds. -/
def H4 : Prop :=
  ∃ t : ℕ, ∀ i ∈ range 18, ∃ p d : ℕ,
    p.Prime ∧ (p + d).Prime ∧ 1 ≤ d ∧
    p ≤ 2 * (i + 1) * d ∧ (2 * (i + 1) - 1) * d < p ∧
    (2431 * Nat.factorial 18) / (i + 1) * (t + 1) - 1 = p * (p + d)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2.H2 := by
  rintro h1 h2 h3 ⟨t, ht⟩
  refine ⟨t, fun i hi => ?_⟩
  obtain ⟨p, d, hp, hpd, hd1, hle, hlt, hfac⟩ := ht i hi
  have hsec := h1 (i + 1) p d (Nat.succ_pos i) hd1 hle hlt
  have hdp : d < p := by
    have hcd : (i + 1) * d < p := by simpa [Nat.add_sub_cancel_left] using hsec.2.1
    have hle_d : d ≤ (i + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos i)
    exact lt_of_le_of_lt hle_d hcd
  have hform : 2 * 18 ^ 2 ≤ p * (p + d) := by
    rw [← hfac]
    exact h3 t i hi
  have h18p : 18 < p := h2 18 p d hdp hform
  have hi18 : i < 18 := mem_range.mp hi
  exact ⟨p, p + d, hp, hpd, lt_trans hi18 h18p, hsec, hfac⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R1
