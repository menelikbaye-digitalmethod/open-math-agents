import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R4
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R4
-- Credit: @perturbedmuffin
-- Two-adic valuation of both sides of u * prod (1 + p) = 2 b * prod p: the right side has exactly a + 1
-- factors of two, every member of S is odd, and a successor divisible by 32 carries at least five.

namespace TwoAdicCount

/-- Comparing the powers of two on both sides of the balance equation. -/
theorem two_count {c a u : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
  have h2S : ∀ p ∈ S, ¬ 2 ∣ p := by
    intro p hp h2
    obtain ⟨hpp, hpb⟩ := hS p hp
    have e : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2
    subst e
    exact hpb (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hP2 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have hP1 : ∏ p ∈ S, (1 + p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => (Nat.add_pos_left Nat.one_pos p).ne')
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hb0 : 2 * (2 ^ a * c) ≠ 0 := by positivity
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_mul] at heq
    exact (mul_ne_zero hb0 hP2) heq.symm
  have hc2 : ¬ 2 ∣ c := by
    intro h
    obtain ⟨m, hm⟩ := hc
    omega
  have hb2 : (2 * (2 ^ a * c)).factorization 2 = a + 1 := by
    have e : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by ring
    rw [e, Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hc2]
  have hs0 : ∑ p ∈ S, p.factorization 2 = 0 :=
    Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (h2S p hp))
  have e1 : (u * ∏ p ∈ S, (1 + p)).factorization 2
      = u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul hu0 hP1, Finsupp.add_apply,
      Nat.factorization_prod (g := fun p => 1 + p)
        (fun p _ => (Nat.add_pos_left Nat.one_pos p).ne'),
      Finsupp.finsetSum_apply]
  have e2 : ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2
      = (a + 1) + ∑ p ∈ S, p.factorization 2 := by
    rw [Nat.factorization_mul hb0 hP2, Finsupp.add_apply,
      Nat.factorization_prod (g := fun p => p) (fun p hp => (hS p hp).1.ne_zero),
      Finsupp.finsetSum_apply, hb2]
  have key : (u * ∏ p ∈ S, (1 + p)).factorization 2
      = ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization 2 := by rw [heq]
  rw [e1, e2, hs0] at key
  omega

/-- Members of S are odd, so each successor contributes at least one factor of two. -/
theorem one_le_val {c a : ℕ} {S : Finset ℕ} (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
  intro p hp
  obtain ⟨hpp, hpb⟩ := hS p hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpb (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hodd : Odd p := hpp.odd_of_ne_two hp2
  have h2 : 2 ∣ 1 + p := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m + 1, by omega⟩
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2

/-- A successor divisible by 32 contributes at least five factors of two. -/
theorem five_le_val {q : ℕ} (h : 32 ∣ 1 + q) : 5 ≤ (1 + q).factorization 2 := by
  have h' : 2 ^ 5 ∣ 1 + q := by simpa using h
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h'

/-- A subfamily whose successors are divisible by 32 costs five factors of two per member. -/
theorem five_card_le {S T : Finset ℕ} (hT : T ⊆ S) (h32 : ∀ q ∈ T, 32 ∣ 1 + q) :
    5 * T.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
  calc 5 * T.card = ∑ _q ∈ T, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ T, (1 + q).factorization 2 := Finset.sum_le_sum (fun q hq => five_le_val (h32 q hq))
    _ ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => Nat.zero_le _)

end TwoAdicCount

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R4.H1 := by
  intro c a S hc ha b u _hSsub hSp heq
  have hcount := TwoAdicCount.two_count hc (by omega) hSp heq
  refine ⟨hcount, ?_⟩
  have h1 : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p).factorization 2 :=
          Finset.sum_le_sum (TwoAdicCount.one_le_val (by omega) hSp)
  omega
