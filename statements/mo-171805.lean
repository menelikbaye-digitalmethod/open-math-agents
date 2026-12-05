import Mathlib

/-!
# MathOverflow 171805: probability that a random sequence of polynomials is regular

Source: https://mathoverflow.net/questions/171805
Credit: Sudharsan Rajendiran

Let `k` be a finite field and `m` the maximal ideal of `k[[x_1, ..., x_n]]`. For `N > 0` let
`P_N` be the proportion of regular sequences among all sequences `s_1, ..., s_n` of polynomials
in `m` of total degree at most `N`. The asker asks whether `lim_{N → ∞} P_N` exists and what
it is, and writes that it seems reasonable to expect that it equals `1`. We state this expected
answer for finite fields `k` (the question also allows fields with a height function, such as
number fields; that case is not covered here).

Conventions: a polynomial in `m` of total degree at most `N` is determined by its coefficients
on the exponent vectors `e` with `1 ≤ |e| ≤ N` (no constant term); such exponent vectors are
encoded as `e : Fin n → Fin (N + 1)` with `1 ≤ ∑ e i ≤ N`. Regularity is Mathlib's
`RingTheory.Sequence.IsRegular` of the list `[s_1, ..., s_n]` on the ring
`MvPowerSeries (Fin n) k` (as a module over itself), the polynomials being viewed as power
series. `P_N` is the number of regular coefficient choices divided by the number of all choices.
-/

namespace OMA.S_mo_171805

/-- Exponent vectors `e` with `1 ≤ |e| ≤ N` in `n` variables. -/
abbrev Mon (n N : ℕ) : Type :=
  {e : Fin n → Fin (N + 1) // 1 ≤ ∑ i, (e i : ℕ) ∧ ∑ i, (e i : ℕ) ≤ N}

/-- The polynomial with coefficients `c` on the monomials of `Mon n N`. -/
noncomputable def poly (k : Type) [Field k] (n N : ℕ) (c : Mon n N → k) : MvPolynomial (Fin n) k :=
  ∑ e : Mon n N, MvPolynomial.C (c e) * ∏ j : Fin n, MvPolynomial.X j ^ ((e.1 j : ℕ))

/-- The sequence `s_1, ..., s_n` given by coefficients `c` is a regular sequence in
`k[[x_1, ..., x_n]]`. -/
def IsRegSeq (k : Type) [Field k] (n N : ℕ) (c : Fin n → Mon n N → k) : Prop :=
  RingTheory.Sequence.IsRegular (MvPowerSeries (Fin n) k)
    (List.ofFn fun i => ((poly k n N (c i) : MvPolynomial (Fin n) k) : MvPowerSeries (Fin n) k))

open Classical in
/-- The proportion `P_N` of regular sequences. -/
noncomputable def P (k : Type) [Field k] [Fintype k] (n N : ℕ) : ℝ :=
  ((Finset.univ.filter (fun c : Fin n → Mon n N → k => IsRegSeq k n N c)).card : ℝ) /
    (Fintype.card (Fin n → Mon n N → k) : ℝ)

theorem main :
    ∀ (k : Type) [Field k] [Fintype k] (n : ℕ),
      Filter.Tendsto (fun N : ℕ => P k n N) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_171805
