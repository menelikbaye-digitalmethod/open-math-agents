import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1

/-!
# Reduction: the even case of the almost perfect numbers, second split

The step `AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1` says that
no number `2 ^ a * m` with `a >= 1`, `m` odd and `m > 1` is almost perfect. That is the
"even case" of the conjecture, and it is open. This reduction splits it along the two
published structural theorems about a hypothetical counterexample, plus the residual
arithmetic core.

Suppose `1 + (2 ^ (a+1) - 1) * sigma 1 m = 2 * (2 ^ a * m)` holds with `1 <= a`, `m` odd,
`m > 1`. Then:

* `H1` (R. M. Antalan, *Why even almost perfect number should not be divisible by 3?*,
  AIP Conf. Proc. 1602 (2014) 881-885): `3` does not divide `m`.
* `H2` (folklore, and the closed prime-power case): `m` is the square of an odd
  *composite* `s > 1`.
* `H3` (J. R. M. Antalan, J. A. B. Dris, *Some New Results On Even Almost Perfect
  Numbers Which Are Not Powers Of Two*, arXiv:1602.04248): that square root satisfies
  `2 ^ (a+1) < s`.
* `H4`: the residual core, stated without any reference to `a` or `m`: for an odd
  composite `s > 1` with `3` not dividing `s`, and any `q >= 2` with `q + 1` a power of
  two exceeding `s`, the proper-divisor sum of `s ^ 2` cannot be `(s ^ 2 - 1) / q`.

`H1`, `H2` and `H3` are theorems: their proofs are the companion steps of this
reduction. `H4` is where all the difficulty of the open problem now sits. Nothing here
proves the conjecture.
-/

open scoped ArithmeticFunction.sigma

namespace OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2

/-- Antalan (2014): if `2 ^ a * m` is almost perfect with `m` odd and `m > 1`, then `m`
is not divisible by `3`. -/
def H1 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m →
    1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m) → ¬ 3 ∣ m

/-- The odd part is the square of an odd composite number: `m = s ^ 2` with `s` odd,
`s > 1` and `s` not prime. -/
def H2 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m →
    1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m) →
      ∃ s : ℕ, m = s ^ 2 ∧ Odd s ∧ 1 < s ∧ ¬ s.Prime

/-- Antalan-Dris (2016): the square root of the odd part is larger than `2 ^ (a + 1)`. -/
def H3 : Prop :=
  ∀ a m : ℕ, 1 ≤ a → Odd m → 1 < m →
    1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m) →
      ∀ s : ℕ, m = s ^ 2 → 2 ^ (a + 1) < s

/-- The residual core, with the structure of `H1`, `H2` and `H3` built in: for an odd
composite `s > 1` not divisible by `3`, and `q >= 2` with `q + 1 = 2 ^ (a + 1) > s`,
the proper-divisor sum `d` of `s ^ 2` does not satisfy `q * d = s ^ 2 - 1`. -/
def H4 : Prop :=
  ∀ a s q : ℕ, 1 ≤ a → Odd s → 1 < s → ¬ s.Prime → ¬ 3 ∣ s → 2 ≤ q →
    q + 1 = 2 ^ (a + 1) → 2 ^ (a + 1) < s →
      q * (σ 1 (s ^ 2) - s ^ 2) ≠ s ^ 2 - 1

/- ## Two rewriting lemmas used by `main` -/

lemma le_sigma_aux (m : ℕ) (hm : 0 < m) : m ≤ σ 1 m := by
  have h : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩
  have h' : m ≤ ∑ d ∈ m.divisors, d :=
    Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i) h
  simpa [ArithmeticFunction.sigma_one_apply] using h'

/-- The almost perfect equation rewritten as `q * (sigma 1 m - m) = m - 1`. -/
lemma key_reformulation_aux {a m : ℕ} (hm : 0 < m)
    (h : 1 + (2 ^ (a + 1) - 1) * σ 1 m = 2 * (2 ^ a * m)) :
    (2 ^ (a + 1) - 1) * (σ 1 m - m) = m - 1 := by
  have h2 : 2 * (2 ^ a * m) = 2 ^ (a + 1) * m := by rw [pow_succ]; ring
  rw [h2] at h
  have hsm : m ≤ σ 1 m := le_sigma_aux m hm
  have h3 : (2 ^ (a + 1) - 1) * σ 1 m = 2 ^ (a + 1) * m - 1 := by omega
  have hsplit : (2 ^ (a + 1) - 1) * (σ 1 m - m)
      = (2 ^ (a + 1) - 1) * σ 1 m - (2 ^ (a + 1) - 1) * m := Nat.mul_sub _ _ _
  have hmul : (2 ^ (a + 1) - 1) * m + m = 2 ^ (a + 1) * m := by
    have hX : (2 ^ (a + 1) - 1) + 1 = 2 ^ (a + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
    have h1 : (2 ^ (a + 1) - 1) * m + m = ((2 ^ (a + 1) - 1) + 1) * m := by ring
    rw [h1, hX]
  have hle : (2 ^ (a + 1) - 1) * m ≤ 2 ^ (a + 1) * m - 1 := by omega
  rw [hsplit, h3]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1.H1 := by
  intro hx1 hx2 hx3 hx4 a m ha hm hm1 heq
  have hm0 : 0 < m := lt_trans Nat.zero_lt_one hm1
  have h3m : ¬ 3 ∣ m := hx1 a m ha hm hm1 heq
  obtain ⟨s, hms, hsodd, hs1, hcomp⟩ := hx2 a m ha hm hm1 heq
  have hpow : 2 ^ (a + 1) < s := hx3 a m ha hm hm1 heq s hms
  have h3s : ¬ 3 ∣ s := by
    intro hd
    exact h3m (by rw [hms, pow_two]; exact hd.mul_right s)
  have hq : 2 ≤ 2 ^ (a + 1) - 1 := by
    have h4 : 4 ≤ 2 ^ (a + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq1 : 2 ^ (a + 1) - 1 + 1 = 2 ^ (a + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have hkey : (2 ^ (a + 1) - 1) * (σ 1 m - m) = m - 1 := key_reformulation_aux hm0 heq
  have hcontra : (2 ^ (a + 1) - 1) * (σ 1 (s ^ 2) - s ^ 2) = s ^ 2 - 1 := by
    rw [← hms]
    exact hkey
  exact hx4 a s (2 ^ (a + 1) - 1) ha hsodd hs1 hcomp h3s hq hq1 hpow hcontra

end OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R2
