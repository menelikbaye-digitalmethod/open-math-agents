import OMAReductions.R_oeis_a325638_R1
import Mathlib

namespace OMAEa325638

open OMA.S_oeis_a325638 in
lemma cl_even : ∀ f a b : ℕ, Even a → Even (cl f a b)
  | 0, a, b, _ => by simp [cl]
  | f + 1, a, b, ha => by
    show Even ((if b % 2 = 1 then a else 0) ^^^ cl f (2 * a) (b / 2))
    rw [Nat.even_xor]
    exact iff_of_true (by split_ifs; exacts [ha, ⟨0, rfl⟩]) (cl_even f (2 * a) (b / 2) (even_two_mul a))

lemma sum_range_pow_mod (p n : ℕ) (hp : p % 2 = 1) : (∑ j ∈ Finset.range n, p ^ j) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

lemma prod_odd (s : Finset ℕ) (g : ℕ → ℕ) (h : ∀ i ∈ s, g i % 2 = 1) : (∏ i ∈ s, g i) % 2 = 1 := by
  rw [Finset.prod_nat_mod, Finset.prod_eq_one h]
  rfl

lemma sigma_odd (k : ℕ) (hk : Odd k) : Odd (OMA.S_oeis_a325638.sigma (k * k)) := by
  have hk' : k ≠ 0 := by have := hk.pos; omega
  have hk0 : k * k ≠ 0 := mul_ne_zero hk' hk'
  have hs : OMA.S_oeis_a325638.sigma (k * k) = ArithmeticFunction.sigma 1 (k * k) := by
    rw [ArithmeticFunction.sigma_one_apply]; rfl
  rw [hs, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    ArithmeticFunction.isMultiplicative_sigma hk0, Nat.odd_iff]
  have hkk : (k * k) % 2 = 1 := Nat.odd_iff.mp (hk.mul hk)
  have hall : ∀ p ∈ (k * k).factorization.support,
      (ArithmeticFunction.sigma 1 (p ^ (k * k).factorization p)) % 2 = 1 := by
    intro p hp
    rw [Nat.support_factorization] at hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpodd : p % 2 = 1 := by
      by_contra h
      have h2 : 2 ∣ k * k := (Nat.dvd_of_mod_eq_zero (by omega)).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    rw [ArithmeticFunction.sigma_apply_prime_pow hpp]
    simp only [mul_one]
    rw [sum_range_pow_mod p _ hpodd, Nat.factorization_mul hk' hk', Finsupp.add_apply]
    omega
  exact prod_odd _ _ hall

end OMAEa325638

open OMA.S_oeis_a325638 in
theorem OMA.solution : OMA.R_oeis_a325638_R1.H1 := by
  rintro m hm ⟨k, hk⟩ ⟨r, rfl⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hr : Odd r := (Nat.odd_mul.mp hodd).1
  have h1 : Even (sigma (r * r)) := by
    rw [← hk]
    unfold clmul
    exact OMAEa325638.cl_even _ _ _ (even_two_mul _)
  exact (Nat.not_even_iff_odd.mpr (OMAEa325638.sigma_odd r hr)) h1
