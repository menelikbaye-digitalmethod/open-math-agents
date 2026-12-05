import OMAReductions.R_Mersenne_squarefree_mersenne_of_prime_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity

-- Reduction Mersenne.squarefree_mersenne_of_prime.R1.H2.R1 of step Mersenne.squarefree_mersenne_of_prime.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1

/-- Prime divisors congruent to 1 modulo 8 occur at most once in prime-index Mersenne numbers. -/
def H1 : Prop :=
  ∀ q p : ℕ, q.Prime → p.Prime → p % 8 = 1 → ¬ p ^ 2 ∣ mersenne q

/-- Prime divisors congruent to 7 modulo 8 occur at most once in prime-index Mersenne numbers. -/
def H2 : Prop :=
  ∀ q p : ℕ, q.Prime → p.Prime → p % 8 = 7 → ¬ p ^ 2 ∣ mersenne q

private theorem sq_dvd_mersenne_order {p : ℕ} (hw : IsWieferichPrime p) (hp2 : p ≠ 2) :
    p ^ 2 ∣ mersenne (orderOf (2 : ZMod p)) := by
  have hp := hw.prime
  let : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ 2 := by
    intro hd
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)
  have hne : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact hnd ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
  let q := orderOf (2 : ZMod p)
  change p ^ 2 ∣ mersenne q
  have hq_dvd : q ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hpow : (2 : ZMod p) ^ q = 1 := pow_orderOf_eq_one _
  have hdvd : p ∣ 2 ^ q - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hpow, sub_self]
  have hp_pred_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd hp_pred_pos
  obtain ⟨m, hm⟩ := hq_dvd
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos ⟨q, hm.trans (Nat.mul_comm q m)⟩ hp_pred_pos
  have hm_lt : m < p := by
    have hle : m ≤ q * m := Nat.le_mul_of_pos_left m hq_pos
    omega
  have hmult := Nat.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hp2) hdvd
    (fun h => hnd (hp.dvd_of_dvd_pow h)) m
  rw [emultiplicity_eq_zero.mpr (fun hd => hm_lt.not_ge (Nat.le_of_dvd hm_pos hd)),
    add_zero, one_pow, ← pow_mul, ← hm] at hmult
  apply pow_dvd_iff_le_emultiplicity.mpr
  rw [show mersenne q = 2 ^ q - 1 from rfl, ← hmult]
  exact pow_dvd_iff_le_emultiplicity.mp hw.sq_dvd_pow_sub_one

theorem main : H1 → H2 → OMA.R_Mersenne_squarefree_mersenne_of_prime_R1.H2 := by
  intro h1 h2 p hw hq
  have hp := hw.prime
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ IsWieferichPrime 2) hw
  let q := orderOf (2 : ZMod p)
  change q.Prime at hq
  have hs : p ^ 2 ∣ mersenne q := sq_dvd_mersenne_order hw hp2
  have hq2 : q ≠ 2 := by
    intro h
    rw [h, show mersenne 2 = 3 by decide] at hs
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hs
    have hfour : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    omega
  have hpow : (2 : ZMod p) ^ q = 1 := pow_orderOf_eq_one _
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    rw [← pow_add, show (k + 1) + (k + 1) = q + 1 by omega, pow_succ, hpow, one_mul]
  rcases (ZMod.exists_sq_eq_two_iff hp2).mp hsq with h | h
  · exact h1 q p hq hp h hs
  · exact h2 q p hq hp h hs

end OMA.R_Mersenne_squarefree_mersenne_of_prime_R1_H2_R1
