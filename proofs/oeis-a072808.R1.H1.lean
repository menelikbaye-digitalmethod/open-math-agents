import OMAReductions.R_oeis_a072808_R1
import Mathlib

-- Step oeis-a072808.R1.H1. Credit: OEIS A072808; proof by claude-code (agent S2b).

/-!
If `σ(m) mod φ(m)` is odd then `m ≥ 3` (for `m ≤ 2`, `φ(m) = 1`), so `φ(m)` is even and `σ(m)` is odd.
Then `m` is a square or twice a square, by induction over coprime prime-power factorizations:
`σ(2^n)` is always odd and `2^n` is `(2^k)^2` or `2 (2^k)^2`; for odd `p`, `σ(p^n) ≡ n + 1 (mod 2)`,
so `n` is even; and two coprime factors cannot both be twice a square.
-/

namespace OMA.A072808Step

theorem geom_parity (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : p ^ k % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [Finset.sum_range_succ]
    omega

theorem sq_or_twice_sq (m : ℕ) :
    m ≠ 0 → Odd (ArithmeticFunction.sigma 1 m) → ∃ s : ℕ, m = s ^ 2 ∨ m = 2 * s ^ 2 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ h
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
    rcases hp.eq_two_or_odd' with hp2 | hpo
    · subst hp2
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
      · exact ⟨2 ^ k, Or.inl (by rw [hk]; ring)⟩
      · exact ⟨2 ^ k, Or.inr (by rw [hk]; ring)⟩
    · have hpar := geom_parity p hpo (n + 1)
      have h' := Nat.odd_iff.mp h
      obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
      · exact ⟨p ^ k, Or.inl (by rw [hk]; ring)⟩
      · exfalso
        omega
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact ⟨1, Or.inl (by norm_num)⟩
  | coprime a b ha hb hab iha ihb =>
    intro hne h
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab] at h
    obtain ⟨hoa, hob⟩ := Nat.odd_mul.mp h
    obtain ⟨s, hs⟩ := iha (by omega) hoa
    obtain ⟨t, ht⟩ := ihb (by omega) hob
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact ⟨s * t, Or.inl (by rw [hs, ht]; ring)⟩
    · exact ⟨s * t, Or.inr (by rw [hs, ht]; ring)⟩
    · exact ⟨s * t, Or.inr (by rw [hs, ht]; ring)⟩
    · exfalso
      have h2a : 2 ∣ a := ⟨s ^ 2, hs⟩
      have h2b : 2 ∣ b := ⟨t ^ 2, ht⟩
      have h21 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
      rw [Nat.Coprime.gcd_eq_one hab] at h21
      exact absurd (Nat.le_of_dvd one_pos h21) (by norm_num)

end OMA.A072808Step

theorem OMA.solution : OMA.R_oeis_a072808_R1.H1 := by
  intro m hm hodd
  have hm3 : 2 < m := by
    by_contra hle
    have hφ : Nat.totient m = 1 := by
      rcases (by omega : m = 1 ∨ m = 2) with h | h
      · subst h; exact Nat.totient_one
      · subst h; exact Nat.totient_two
    rw [hφ, Nat.mod_one] at hodd
    exact absurd hodd (by decide)
  have hσ : Odd (ArithmeticFunction.sigma 1 m) := by
    have he : Even (Nat.totient m) := Nat.totient_even hm3
    rw [← Nat.div_add_mod (ArithmeticFunction.sigma 1 m) (Nat.totient m)]
    exact Even.add_odd (he.mul_right _) hodd
  exact OMA.A072808Step.sq_or_twice_sq m (by omega) hσ

