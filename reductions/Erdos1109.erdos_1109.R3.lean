import FormalConjectures.ErdosProblems.«1109»
/-! Erdős 1109, split at exponent eleven fifteenths.

Konyagin [Ko04, Izv. Math. 68:3] proved `f N ≪ N ^ (11 / 15 + ε)` for every `ε > 0`; equivalently
`f N ≪ N ^ ε` for every `ε > 11 / 15` (`H1_iff_above` records this equivalence as a kernel check).
What is left open is therefore exactly the range `0 < ε ≤ 11 / 15` (`H2`), the literature frontier.

`H1` is the statement of the repository's already formalised Konyagin theorem
(`variants.konyagin_upper`); `H1_eq_konyagin` is a kernel check that the hypothesis is literally that
theorem's statement. So this file carries no new mathematics: it narrows the open core of the problem
from `(0, 3 / 4]` (the split of `erdos_1109.R1`) to `(0, 11 / 15]`, and `main` closes the gap
`(11 / 15, 3 / 4]` that R1 leaves open by feeding it to Konyagin's theorem. -/
namespace OMA.R_Erdos1109_erdos_1109_R3
open Filter Asymptotics Erdos1109

/-- Konyagin's range, in the form recorded on the site: `f N ≪ N ^ (11 / 15 + ε)` for every `ε > 0`. -/
def H1 : Prop := ∀ ε > (0 : ℝ),
  (fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ((11 : ℝ) / 15 + ε)

/-- `H1` is literally the statement of the repository's Konyagin theorem. -/
lemma H1_eq_konyagin : H1 ↔ type_of% @Erdos1109.erdos_1109.variants.konyagin_upper := Iff.rfl

/-- Konyagin's range in exponent form: every exponent strictly above `11 / 15` is covered. -/
lemma H1_iff_above : H1 ↔ ∀ ε : ℝ, (11 : ℝ) / 15 < ε →
    (fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ε := by
  constructor
  · intro h₁ ε hε
    have hε' : (0 : ℝ) < ε - 11 / 15 := by linarith
    have hpow : (11 : ℝ) / 15 + (ε - 11 / 15) = ε := by ring
    simpa only [hpow] using h₁ (ε - 11 / 15) hε'
  · intro h ε hε
    exact h ((11 : ℝ) / 15 + ε) (by linarith)

/-- The open range: `0 < ε ≤ 11 / 15`. -/
def H2 : Prop := ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) ((11 : ℝ) / 15) →
  (fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ε

theorem main : H1 → H2 → type_of% @Erdos1109.erdos_1109 := by
  intro h₁ h₂ ε hε
  by_cases h : ε ≤ 11 / 15
  · exact h₂ ε ⟨hε, h⟩
  · -- `ε > 11 / 15`: the slice `(11 / 15, 3 / 4]` where R1's split still leaves work is Konyagin's.
    rw [H1_iff_above] at h₁
    exact h₁ ε (not_le.1 h)

end OMA.R_Erdos1109_erdos_1109_R3
