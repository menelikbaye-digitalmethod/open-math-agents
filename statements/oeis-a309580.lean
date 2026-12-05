import Mathlib

/-!
# OEIS A309580: primes with one zero in a fundamental period of the Pell numbers mod p

Source: https://oeis.org/A309580
Credit: Sudharsan Rajendiran

A309580 lists the primes `p` such that the fundamental period of the Pell sequence A000129
modulo `p` contains exactly one zero (that is, A214027(p) = 1). Jianing Song conjectures that
this sequence has density `7/24` in the primes. We state that the number of such primes `p ≤ N`,
divided by the number of all primes `p ≤ N`, tends to `7/24` as `N → ∞`.

Conventions: Pell numbers `P(0) = 0`, `P(1) = 1`, `P(n+2) = 2 P(n+1) + P(n)`. The fundamental
period mod `n` is the least `k > 0` with `P(k) ≡ 0` and `P(k+1) ≡ 1 (mod n)`, and the number of
zeros counts the `i < k` with `n ∣ P(i)`.
-/

namespace OMA.S_oeis_a309580

/-- The Pell numbers A000129. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- The fundamental period of the Pell numbers mod `n`. -/
noncomputable def per (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ pell k % n = 0 ∧ pell (k + 1) % n = 1 % n}

/-- A214027(n): the number of zeros in the fundamental period of the Pell numbers mod `n`. -/
noncomputable def zeros (n : ℕ) : ℕ :=
  ((Finset.range (per n)).filter (fun i => n ∣ pell i)).card

/-- The number of primes `p ≤ N` in A309580 (one zero in the period mod `p`). -/
noncomputable def cnt (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ zeros p = 1)).card

/-- The number of primes `p ≤ N`. -/
def tot (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime)).card

theorem main :
    Filter.Tendsto (fun N : ℕ => (cnt N : ℝ) / tot N) Filter.atTop (nhds (7 / 24)) := by
  sorry

end OMA.S_oeis_a309580
