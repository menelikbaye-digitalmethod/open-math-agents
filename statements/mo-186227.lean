import Mathlib

/-!
# Minimizers of a proportionality measure on 0-1 sequences with half ones

Source: https://mathoverflow.net/questions/186227
Credit: @t1c1

For f in {0,1}^{1..p} the asker sets G(f) = sum over 0 < n < m <= p of
|(f_n + ... + f_m)/(m - n + 1) - (f_1 + ... + f_p)/p| and asks for all minimizers of G among the
0-1 sequences with the same number of ones. `main` states the case the asker singles out in a
comment (a special case, not the general question): for p even and p/2 ones, the minimizers are
exactly 0,1,0,1,... and 1,0,1,0,... A sequence is a function on the naturals read on the
indices 1..p only; `Adm p k f` says f takes values in {0,1} there and has exactly k ones.
-/

namespace OMA.S_mo_186227

/-- The asker's measure `G` of a sequence `f`, read on the indices `1..p`: the sum over
`0 < n < m <= p` of `|(f n + ... + f m) / (m - n + 1) - (f 1 + ... + f p) / p|`. -/
noncomputable def G (p : ℕ) (f : ℕ → ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p,
    if n < m then
      |(∑ i ∈ Finset.Icc n m, (f i : ℝ)) / ((m : ℝ) - n + 1) -
        (∑ i ∈ Finset.Icc 1 p, (f i : ℝ)) / p|
    else 0

/-- `f` is a 0-1 sequence on the indices `1..p` with exactly `k` ones. -/
def Adm (p k : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Finset.Icc 1 p, f i ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 p, f i = k

theorem main : ∀ p : ℕ, 0 < p → Even p → ∀ α : ℕ → ℕ, Adm p (p / 2) α →
    ((∀ β : ℕ → ℕ, Adm p (p / 2) β → G p α ≤ G p β) ↔
      ((∀ i ∈ Finset.Icc 1 p, α i = (i + 1) % 2) ∨ (∀ i ∈ Finset.Icc 1 p, α i = i % 2))) := by
  sorry

end OMA.S_mo_186227
