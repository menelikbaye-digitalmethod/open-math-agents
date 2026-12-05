import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2
import Mathlib

/-!
# A quantitative four-term progression count implies the super-polylogarithmic 4-AP step

The target is step `H3` of reduction `R3.H2.R3.H1.R3.H2.R2` of Erdős 142: for all sufficiently
large primes `q`, every `E ⊆ ZMod q` whose density beats `exp (-c (log log q)^A)` (some `A > 1`,
`c > 0`) and whose balanced indicator has a large derivative spectrum contains a non-degenerate
four-term arithmetic progression.

The literature form of this step (Varnavides' theorem, and the counting half of the arithmetic
removal lemma) is *quantitative*: a dense set with a large derivative spectrum contains not one
but a positive proportion of four-term progressions. This reduction isolates that quantitative
input at explicit constants `A = 2`, `c = 1/4`:

* `H1` is the counting statement at the explicit density scale `exp (-(log log q)^2 / 4)`: it
  bounds the number of non-degenerate four-term progressions of `E` from below by `q^2 α^4 / 8`
  (here `α` is the normalised density and the progressions are counted with their common
  difference `d ≠ 0`);
* `H2` records that a non-empty subset of `ZMod q` has positive normalised density.

For a dense `E` the bound of `H1` is strictly positive, so at least one progression is counted,
which is precisely the conclusion of the target. The whole difficulty of the step is thus moved
into `H1`, the shape in which such density statements are actually proved.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1

open Real Filter
open scoped BigOperators

/-- The quantitative four-term progression count at the explicit density scale
`exp (-(log log q)^2 / 4)`. -/
def H1 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ [Fact q.Prime], ∀ E : Finset (ZMod q),
    let α : ℝ := (E.card : ℝ) / (q : ℝ)
    let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (q : ℝ) * exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) < (E.card : ℝ) →
    (∃ ξ : ZMod q → ZMod q,
      (q : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
        ∑ h : ZMod q,
          ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * π * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
    (q : ℝ) ^ 2 * α ^ 4 / 8 ≤
      (((Finset.univ : Finset (ZMod q × ZMod q)).filter
        (fun p => p.2 ≠ 0 ∧ p.1 ∈ E ∧ p.1 + p.2 ∈ E ∧
          p.1 + 2 * p.2 ∈ E ∧ p.1 + 3 * p.2 ∈ E)).card : ℝ)

/-- A non-empty subset of `ZMod q` has positive normalised density. -/
def H2 : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ [Fact q.Prime] (E : Finset (ZMod q)),
    (0 : ℝ) < (E.card : ℝ) → 0 < (E.card : ℝ) / (q : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2.H3 := by
  rintro hcount hdenspos
  refine ⟨2, 1 / 4, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with q hq
  intro _inst E
  dsimp only
  intro hdens hξ
  have hq3 : 3 ≤ q := hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (by omega : 0 < q)
  have hexp : (0 : ℝ) < exp (-(1 / 4 : ℝ) * log (log (q : ℝ)) ^ (2 : ℝ)) := exp_pos _
  have hEpos : (0 : ℝ) < (E.card : ℝ) := lt_trans (by positivity) hdens
  have hαpos : (0 : ℝ) < (E.card : ℝ) / (q : ℝ) := hdenspos q (by omega) E hEpos
  have hΦ : (0 : ℝ) < (q : ℝ) ^ 2 * ((E.card : ℝ) / (q : ℝ)) ^ 4 / 8 := by
    have h1 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) < ((E.card : ℝ) / (q : ℝ)) ^ 4 := pow_pos hαpos 4
    exact div_pos (mul_pos h1 h2) (by norm_num)
  have hSle := hcount q hq3 E hdens hξ
  have hSpos : (0 : ℝ) < (((Finset.univ : Finset (ZMod q × ZMod q)).filter
        (fun p => p.2 ≠ 0 ∧ p.1 ∈ E ∧ p.1 + p.2 ∈ E ∧
          p.1 + 2 * p.2 ∈ E ∧ p.1 + 3 * p.2 ∈ E)).card : ℝ) :=
    lt_of_lt_of_le hΦ hSle
  have hSpos' : 0 < ((Finset.univ : Finset (ZMod q × ZMod q)).filter
        (fun p => p.2 ≠ 0 ∧ p.1 ∈ E ∧ p.1 + p.2 ∈ E ∧
          p.1 + 2 * p.2 ∈ E ∧ p.1 + 3 * p.2 ∈ E)).card := by
    exact_mod_cast hSpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hSpos'
  rw [Finset.mem_filter] at hp
  obtain ⟨-, hd, h0, h1, h2, h3⟩ := hp
  refine ⟨p.1, p.2, hd, ?_⟩
  intro i hi
  interval_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2
  · simpa using h3

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R3_H2_R2_H3_R1
