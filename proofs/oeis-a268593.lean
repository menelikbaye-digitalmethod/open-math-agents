import OMAStatements.S_oeis_a268593
import Mathlib

/-!
Proof of the first three conjectures (they hold for every prime septet).

* `c ≠ 2`: otherwise `a + b + 2` is even (as `a, b` are odd primes) and larger than `2`.
  So `a, b, c` are odd.
* Modulo `3`: `a, b ≥ 5` are not multiples of `3`. If `c = 3`, then either `a ≡ b` and both
  `a - b ± 3` are multiples of `3`, hence `= ±3`, forcing `a = b`, or `a ≡ -b` and both
  `a + b ± 3` are `±3`, impossible. So `c ≥ 5` and none of `a, b, c` is a multiple of `3`;
  then exactly one of `a ± b ± c` is a multiple of `3`, and it must be `±3`. Since
  `a + b + c`, `a + b - c > a` and `a - b + c > c` all exceed `3`, it is `a - b - c = ±3`.
* From `a = b + c ± 3`, the parities and the residues mod `3` give `a < 2b` and `2c < a`.
-/

namespace OMA.A268593Proof

open OMA.S_oeis_a268593

theorem keyp (x : ℤ) (k : ℕ) (hk : k.Prime) (hx : x.natAbs.Prime) (h : (k : ℤ) ∣ x) :
    x = k ∨ x = -k := by
  have hd : k ∣ x.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa using this
  rcases hx.eq_one_or_self_of_dvd k hd with h1 | h1
  · exact absurd h1 hk.one_lt.ne'
  · exact Int.natAbs_eq_iff.mp h1.symm

theorem disj (x : ℤ) (k : ℕ) (hk : k.Prime) (hx : x.natAbs.Prime) :
    ¬ (k : ℤ) ∣ x ∨ x = k ∨ x = -k := by
  by_cases h : (k : ℤ) ∣ x
  · exact Or.inr (keyp x k hk hx h)
  · exact Or.inl h

theorem odd_of_prime {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) : p % 2 = 1 := by
  rcases hp.eq_two_or_odd with h2 | h2
  · omega
  · exact h2

theorem mod3_of_prime {p : ℕ} (hp : p.Prime) (h : 4 ≤ p) : p % 3 = 1 ∨ p % 3 = 2 := by
  have : ¬ 3 ∣ p := by
    intro h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  omega

theorem main_proof (a b c : ℕ) (h : IsSeptet a b c) :
    ((a : ℤ) - b - c = 3 ∨ (a : ℤ) - b - c = -3) ∧ a < 2 * b ∧ 5 ≤ c ∧ 2 * c < a := by
  obtain ⟨ha, hb, hc, hc0, hcb, hba, h1, h2, h3, h4⟩ := h
  have hc2 := hc.two_le
  have hbo : b % 2 = 1 := odd_of_prime hb (by omega)
  have hao : a % 2 = 1 := odd_of_prime ha (by omega)
  have e1 := disj _ 2 Nat.prime_two h1
  have hco : c % 2 = 1 := by
    rcases hc.eq_two_or_odd with hc2' | hc2'
    · subst hc2'
      push_cast at e1
      omega
    · exact hc2'
  have ha3 := mod3_of_prime ha (by omega)
  have hb3 := mod3_of_prime hb (by omega)
  have hc3 : c = 3 ∨ c % 3 = 1 ∨ c % 3 = 2 := by
    by_cases hc3 : c = 3
    · exact Or.inl hc3
    · right; exact mod3_of_prime hc (by omega)
  have d1 := disj _ 3 Nat.prime_three h1
  have d2 := disj _ 3 Nat.prime_three h2
  have d3 := disj _ 3 Nat.prime_three h3
  have d4 := disj _ 3 Nat.prime_three h4
  push_cast at d1 d2 d3 d4
  rcases ha3 with ha3 | ha3 <;> rcases hb3 with hb3 | hb3 <;>
    rcases hc3 with hc3 | hc3 | hc3 <;> omega

end OMA.A268593Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268593.main :=
  fun a b c h => OMA.A268593Proof.main_proof a b c h
