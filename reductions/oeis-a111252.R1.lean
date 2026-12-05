
import OMAStatements.S_oeis_a111252

-- Reduction oeis-a111252.R1 of A111252: Primes p such that the difference between the closest squares surrounding p is prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A111252: the gap of the surrounding squares, by the residue class of `k`

For a prime `p` with `k^2 < p < (k+1)^2` the gap is `(k+1)^2 - k^2 = 2k+1`, so the defining
condition is `p` prime and `2k+1` prime (this is the OEIS formula, `d = 2*floor(sqrt p) + 1`).

The target counts the primes `p` in those intervals.  Equivalently (shown in `main`) it asks for
infinitely many `k` with `2*k+1` prime and a prime inside `(k^2, (k+1)^2)`.

Only two of the three residue classes of `k` modulo `3` can occur: if `k % 3 = 1` then
`3 ∣ 2*k+1`, and since `2*k+1` is prime this forces `k = 1`, which is excluded by `k ≥ 2`.
The class `k % 3 = 1` is therefore *proved impossible* here, and the two surviving classes are
the two hypotheses:

* `H1`: for `k ≡ 0 (mod 3)` with `2*k+1` prime, the interval contains a prime;
* `H2`: for `k ≡ 2 (mod 3)` with `2*k+1` prime, the interval contains a prime.

Both are instances of the Legendre conjecture (`n^2` and `(n+1)^2` always surround a prime), a
Landau problem that is still open, and the OEIS entry records that its infinitude claim follows
from Legendre.  Conversely each hypothesis only asks for the intervals indexed by one residue
class, so each is strictly weaker than the full Legendre conjecture.

The unconditional part proved below: `Nat.exists_infinite_primes` supplies arbitrarily large
primes `q = 2*k+1` (every prime `> 2` is odd), so arbitrarily large `k` with `2*k+1` prime exist;
the class `k % 3 = 1` is void; and the target follows.

*References:*
- [A111252](https://oeis.org/A111252)
- [Landau's problems](https://mathworld.wolfram.com/LandausProblems.html)
-/

namespace OMA.R_oeis_a111252_R1

open OMA.S_oeis_a111252

/-- The gap between the two squares `k^2` and `(k+1)^2` is `2*k+1`. -/
private lemma sq_gap (k : ℕ) : (k + 1) ^ 2 - k ^ 2 = 2 * k + 1 := by
  have h : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
  rw [h, Nat.add_sub_cancel_left]

/-- A prime strictly between `k^2` and `(k+1)^2` is a term of the sequence, provided `2*k+1` is
prime. -/
lemma mem_of_sq (k p : ℕ) (hp : p.Prime) (h1 : k ^ 2 < p) (h2 : p < (k + 1) ^ 2)
    (hg : (2 * k + 1).Prime) : SurroundingSquareGapPrime p := by
  refine ⟨hp, k, h1, h2, ?_⟩
  rwa [sq_gap]

/-- For every bound there is `k ≥ 2` with `k^2` above it and `2*k+1` prime. -/
lemma exists_good_k (a : ℕ) : ∃ k : ℕ, a < k ^ 2 ∧ 2 ≤ k ∧ (2 * k + 1).Prime := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (max (2 * a + 3) 5)
  have hq5 : 5 ≤ q := le_trans (le_max_right _ _) hq
  have hq3 : 3 ≤ q := by omega
  obtain ⟨k, hk⟩ := hqp.odd_of_ne_two (by omega)
  have hk2 : 2 ≤ k := by omega
  have hka : a + 1 ≤ k := by omega
  refine ⟨k, ?_, hk2, ?_⟩
  · nlinarith
  · rwa [← hk]

/-- If `2*k+1` is prime and `k ≥ 2`, then `k % 3` is `0` or `2`: the class `k % 3 = 1` would put
the prime `3` in the divisor `2*k+1`. -/
lemma mod_three (k : ℕ) (hk2 : 2 ≤ k) (hkp : (2 * k + 1).Prime) :
    k % 3 = 0 ∨ k % 3 = 2 := by
  have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
  have hne : k % 3 ≠ 1 := by
    intro h
    have hdvd : 3 ∣ 2 * k + 1 := by omega
    have hq3 : 2 * k + 1 = 3 := (hkp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hdvd
    omega
  omega

/-- The finite base case `k = 1`, where `2*k+1 = 3` is prime and both square-neighbours are terms. -/
lemma term_two : SurroundingSquareGapPrime 2 :=
  mem_of_sq 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma term_three : SurroundingSquareGapPrime 3 :=
  mem_of_sq 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A term whose gap index is `≡ 0 (mod 3)`: `9^2 = 81 < 97 < 100` and `2*9+1 = 19` is prime. -/
lemma term_ninetyseven : SurroundingSquareGapPrime 97 :=
  mem_of_sq 9 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Legendre's conjecture in the residue class `k ≡ 0 (mod 3)`: the interval between `k^2` and
`(k+1)^2` contains a prime whenever `2*k+1` is prime. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 3 = 0 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

/-- Legendre's conjecture in the residue class `k ≡ 2 (mod 3)`: the interval between `k^2` and
`(k+1)^2` contains a prime whenever `2*k+1` is prime. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111252.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨k, hak, hk2, hkp⟩ := exists_good_k a
  rcases mod_three k hk2 hkp with h | h
  · obtain ⟨p, hpp, hp1, hp2⟩ := h1 k h hkp
    exact ⟨p, mem_of_sq k p hpp hp1 hp2 hkp, lt_trans hak hp1⟩
  · obtain ⟨p, hpp, hp1, hp2⟩ := h2 k h hkp
    exact ⟨p, mem_of_sq k p hpp hp1 hp2 hkp, lt_trans hak hp1⟩

end OMA.R_oeis_a111252_R1
