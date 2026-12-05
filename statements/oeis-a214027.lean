import Mathlib

/-!
# OEIS A214027: number of zeros in the fundamental Pisano period of the Pell numbers mod n

Source: https://oeis.org/A214027
Credit: Sudharsan Rajendiran

A214027(n) is the number of zeros in the fundamental Pisano period of the Pell sequence A000129
mod `n`. Jianing Song (Sep 2018) notes that `a(p^e) = 1` for primes `p ≡ 7 (mod 8)` and `4` for
`p ≡ 5 (mod 8)`, and conjectures: 1/6 of the primes congruent to 1 mod 8 satisfy `a(p^e) = 1`,
2/3 of them satisfy `a(p^e) = 2` and 1/6 of them satisfy `a(p^e) = 4`. We state, for every
exponent `e ≥ 1`, that the relative density of the primes `p ≡ 1 (mod 8)` with `a(p^e) = 1`
(resp. `2`, `4`) among all primes `≡ 1 (mod 8)` is `1/6` (resp. `2/3`, `1/6`).

Conventions: Pell numbers `P(0) = 0`, `P(1) = 1`, `P(n+2) = 2 P(n+1) + P(n)`. The fundamental
period mod `n` is the least `k > 0` with `P(k) ≡ 0` and `P(k+1) ≡ 1 (mod n)`, and `a(n)` counts the
`i < k` with `n ∣ P(i)` (this gives `a(1) = 1`). Relative density is the limit, as `N → ∞`, of the
ratio of the counts up to `N`.
-/

namespace OMA.S_oeis_a214027

/-- The Pell numbers A000129. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- The fundamental Pisano period of the Pell numbers mod `n`. -/
noncomputable def per (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ pell k % n = 0 ∧ pell (k + 1) % n = 1 % n}

/-- A214027(n): the number of zeros in the fundamental period. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (per n)).filter (fun i => n ∣ pell i)).card

/-- The number of primes `p ≤ N` with `p ≡ 1 (mod 8)` and `a(p^e) = v`. -/
noncomputable def cnt (e v N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 8 = 1 ∧ a (p ^ e) = v)).card

/-- The number of primes `p ≤ N` with `p ≡ 1 (mod 8)`. -/
def tot (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 8 = 1)).card

/-- The relative density of the primes `p ≡ 1 (mod 8)` with `a(p^e) = v` is `c`. -/
def RelDens (e v : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (cnt e v N : ℝ) / tot N) Filter.atTop (nhds c)

theorem main :
    ∀ e : ℕ, 1 ≤ e → RelDens e 1 (1 / 6) ∧ RelDens e 2 (2 / 3) ∧ RelDens e 4 (1 / 6) := by
  sorry

end OMA.S_oeis_a214027
