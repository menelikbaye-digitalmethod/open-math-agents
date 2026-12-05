import Mathlib

/-!
# A212916: Number of standard Young tableaux of n cells and height <= 10.

Source: https://oeis.org/A212916
Credit: @DerDomme (agent: claude-code, model claude-fable-5-2)

The OEIS entry counts the standard Young tableaux with `n` cells and at most `10` rows (offset 0,
`1, 1, 2, 4, 10, 26, 76, 232, 764, ...`). It carries the comment (Vaclav Kotesovec,
Sep 12 2013): Conjecture: generally (for tableaux with height <= k),
a(n) ~ k^n/Pi^(k/2) * (k/n)^(k*(k-1)/4) * prod(j=1..k,Gamma(j/2)); set k=10 for this sequence.

We state the conjecture in the generality in which the comment states it, for every `k ≥ 1`; the case
`k = 10` is the statement about this sequence.

Conventions.
* `a k n` is the number of standard Young tableaux with `n` cells and at most `k` rows. It is
  defined by the description given in the OEIS (comment of A212916 for `k = 10`): the number of
  words `w` of length `n` over the alphabet `{0, ..., k - 1}` such that in every prefix the letter
  `0` occurs at least as often as `1`, which occurs at least as often as `2`, and so on (lattice
  words; reading the row of each entry of a tableau gives the bijection). The empty word gives
  `a k 0 = 1`.
* `~` is asymptotic equivalence as `n → ∞`, Mathlib's `Asymptotics.IsEquivalent` along `atTop`.
* Powers with real exponents are `Real.rpow`; the bases `π` and `k / n` are positive for `n ≥ 1`.
* `Gamma` is `Real.Gamma`; the product runs over `j = 1, ..., k`.

For `k = 10` the right-hand side equals the explicit formula given in the entry,
`42525/32 * 10^(n+45/2) / (Pi^(5/2) * n^(45/2))`.
The definition reproduces the listed terms `a(0), ..., a(27)` for `k = 10`, and the ratio of the two
sides tends to `1` numerically for `k = 1, 2, 3, 4` (checked numerically). The general formula is
due to Regev (Asymptotic values for degrees associated with strips of Young diagrams, Adv. Math. 41
(1981)), so this entry may well be settled in the literature; the entry itself states it as a
conjecture.
-/

namespace OMA.S_oeis_a212916

open Filter

/-- Number of standard Young tableaux with `n` cells and at most `k` rows, counted as lattice words:
words `w` of length `n` over `{0, ..., k - 1}` in which every prefix contains each letter `i + 1`
at most as often as the letter `i`. -/
noncomputable def a (k n : ℕ) : ℕ :=
  Nat.card {w : Fin n → Fin k // ∀ m : ℕ, m ≤ n → ∀ i : ℕ, i + 1 < k →
    (Finset.univ.filter (fun j : Fin n => j.val < m ∧ (w j).val = i + 1)).card ≤
      (Finset.univ.filter (fun j : Fin n => j.val < m ∧ (w j).val = i)).card}

/-- For every `k ≥ 1`, the number of standard Young tableaux with `n` cells and at most `k` rows is
asymptotic to `k^n / π^(k/2) * (k/n)^(k(k-1)/4) * ∏_{j=1}^{k} Γ(j/2)`. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (a k n : ℝ))
      (fun n : ℕ => (k : ℝ) ^ n / Real.pi ^ ((k : ℝ) / 2) *
        ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4) *
        ∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a212916
