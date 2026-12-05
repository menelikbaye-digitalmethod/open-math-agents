import OMAReductions.R_oeis_a035486_R1

/-!
# Reduction `oeis-a035486.R1.H3.R1`: finite part + residual for the expulsion diagonal

Step `H3` of `oeis-a035486.R1` asks that the diagonal `i ↦ T(i, i)` of
Kimberling's expulsion array hits every positive integer.  We split it into

* `H1`: a finite check — the first `169` diagonal entries already contain
  every integer from `1` to `18`;
* `H2`: the residual statement — every integer greater than `18` is hit
  somewhere on the diagonal.

`H1` is a computation (it is proved in the companion step file); `H2` is the
open asymptotic part of the conjecture.  Together they give `H3`.
-/

namespace OMA.R_oeis_a035486_R1_H3_R1

/-- Finite part: the first `169` diagonal values cover `1, …, 18`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 18 →
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 169 ∧ OMA.S_oeis_a035486.diag i = n

/-- Residual part: every integer above `18` appears on the diagonal. -/
def H2 : Prop :=
  ∀ n : ℕ, 18 < n → ∃ i : ℕ, 1 ≤ i ∧ OMA.S_oeis_a035486.diag i = n

theorem main : H1 → H2 → OMA.R_oeis_a035486_R1.H3 := by
  intro h1 h2 n hn
  simp only [Set.mem_setOf_eq] at hn
  by_cases h : n ≤ 18
  · obtain ⟨i, hi1, -, hid⟩ := h1 n hn h
    exact ⟨i, by simpa using hi1, hid⟩
  · obtain ⟨i, hi1, hid⟩ := h2 n (by omega)
    exact ⟨i, by simpa using hi1, hid⟩

end OMA.R_oeis_a035486_R1_H3_R1
