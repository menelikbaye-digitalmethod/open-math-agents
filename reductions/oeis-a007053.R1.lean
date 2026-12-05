import OMAStatements.S_oeis_a007053

/-!
# Reduction of A007053 (Sun: `π(2^n)` is not a perfect power for `n > 3`)

Any perfect power `x ^ m` with `x > 1`, `m > 1` is a perfect `q`-th power for the prime
`q = minFac m`: writing `m = q * k`, we get `x ^ m = (x ^ k) ^ q` with `x ^ k > 1`.
So the conjecture splits into two genuinely different problems by the prime exponent:

* `H1`: `π(2^n)` is never a perfect square (`n > 3`);
* `H2`: `π(2^n)` is never a perfect `q`-th power for an odd prime `q` (`n > 3`).

Each is strictly weaker than the target (each fixes the shape of the exponent), and together
they imply it. Perfect squares and odd-prime powers are separate questions: the odd-prime case
only concerns far sparser sets of values.
-/

namespace OMA.R_oeis_a007053_R1

/-- `π(2^n)` is not a perfect square of an integer `> 1`, for `n > 3`. -/
def H1 : Prop :=
  ∀ n y : ℕ, 3 < n → 1 < y → Nat.primeCounting (2 ^ n) ≠ y ^ 2

/-- `π(2^n)` is not a perfect `q`-th power of an integer `> 1` for any odd prime `q`, for `n > 3`. -/
def H2 : Prop :=
  ∀ n y q : ℕ, 3 < n → 1 < y → q.Prime → q ≠ 2 → Nat.primeCounting (2 ^ n) ≠ y ^ q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007053.main := by
  intro h1 h2 n x m hn hx hm heq
  have hm1 : m ≠ 1 := by omega
  have hq : m.minFac.Prime := Nat.minFac_prime hm1
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  have hk0 : k ≠ 0 := by
    rintro rfl
    omega
  have hy : 1 < x ^ k := Nat.one_lt_pow hk0 hx
  have hpow : x ^ m = (x ^ k) ^ m.minFac := by
    calc x ^ m = x ^ (m.minFac * k) := by rw [← hk]
      _ = (x ^ k) ^ m.minFac := pow_mul' x m.minFac k
  rw [hpow] at heq
  by_cases h2q : m.minFac = 2
  · rw [h2q] at heq
    exact h1 n (x ^ k) hn hy heq
  · exact h2 n (x ^ k) m.minFac hn hy hq h2q heq

end OMA.R_oeis_a007053_R1
