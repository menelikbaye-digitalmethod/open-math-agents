import OMAStatements.S_oeis_a236128
import Mathlib

/-! An order calculation and a small-divisor criterion for the two Mersenne
factor questions. A single prime divisor at most p²+1 suffices for the least
factor test, independently of the factorization of the rest of the number. -/
namespace OMA.R_oeis_a236128_R1
open OMA.S_oeis_a236128

def H1 : Prop := ∃ B : ℕ, ∀ p ≥ B, Nat.Prime p →
  ∃ r : ℕ, Nat.Prime r ∧ p < r ∧ r ∣ (gpf (2^p-1)-1)/p

def H2 : Prop := {p : ℕ | Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧
  q ∣ 2^p-1 ∧ q ≤ p^2+1}.Infinite

lemma predecessor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q ∣ 2^p-1) :
    p ∣ q-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hpos : 1 ≤ 2^p := Nat.one_le_pow _ _ (by decide)
  have e : (2 : ZMod q)^p = 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have one : (2 : ZMod q) ≠ 1 := by
    intro hh
    have : (1 : ZMod q) = 0 := by linear_combination hh
    exact one_ne_zero this
  have nz : (2 : ZMod q) ≠ 0 := by
    intro hh
    rw [hh, zero_pow hp.ne_zero] at e
    exact zero_ne_one e
  rw [← orderOf_eq_prime e one]
  exact ZMod.orderOf_dvd_card_sub_one nz

lemma gr_mem {n : ℕ} (hn : 1 < n) : gpf n ∈ n.primeFactors := by
  simpa [gpf] using (Finset.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236128.main := by
  classical
  rintro ⟨B, large⟩ small
  constructor
  · apply (Set.finite_lt_nat B).subset
    rintro p ⟨hp,eq⟩
    change p < B
    by_contra! high
    obtain ⟨r, hr, gt, dv⟩ := large p high hp
    have pow4 := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
    have hM : 1 < 2^p-1 := by norm_num at pow4; omega
    have mem := Nat.mem_primeFactors.mp (gr_mem hM)
    have div := predecessor hp mem.1 mem.2.1
    have nonzero := mem.1.two_le
    have rd := dv.trans (Nat.div_dvd_of_dvd div)
    have rm := Nat.mem_primeFactors.mpr ⟨hr, rd, by omega⟩
    have le : r ≤ gpf (gpf (2^p-1)-1) := Finset.le_sup (f := id) rm
    omega
  · apply small.mono
    rintro p ⟨hp,q,hq,dq,upper⟩
    refine ⟨hp,?_⟩
    let a := (2^p-1).minFac
    have pow4 := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
    have hM : 1 < 2^p-1 := by norm_num at pow4; omega
    have ha : a.Prime := Nat.minFac_prime (by omega)
    have hle : a ≤ q := Nat.minFac_le_of_dvd hq.two_le dq
    have d := predecessor hp ha (Nat.minFac_dvd _)
    obtain ⟨k,hk⟩ := d
    have apos := ha.two_le
    have kpos : k ≠ 0 := by rintro rfl; simp at hk; omega
    have kle : k ≤ p := by
      suffices h : p*k ≤ p*p from Nat.le_of_mul_le_mul_left h hp.pos
      · nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ a)]

    change gpf (a-1) = p
    rw [hk]
    have nz : p*k ≠ 0 := Nat.mul_ne_zero hp.ne_zero kpos
    apply le_antisymm
    · apply Finset.sup_le
      intro r hr
      obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
      rcases pr.dvd_mul.mp dr with h | h
      · exact Nat.le_of_dvd hp.pos h
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero kpos) h).trans kle
    · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right p k,nz⟩)

end OMA.R_oeis_a236128_R1