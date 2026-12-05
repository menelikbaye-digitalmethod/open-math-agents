import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H2_R1

/-! Iterating pairwise digit estimates on smooth multiples. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R1

open Finset Nat
open scoped Classical

/-- Exponential savings from digit pairs absorb the logarithmic weight
while the tested prime powers stay within the available range. -/
def H1 : Prop := ∀ k M : ℕ, ∃ v : ℕ, 0 < v ∧
  ∀ p T : ℕ, 2 ≤ p → p^v ≤ T → ∃ d : ℕ,
    p^(4*d+1) ≤ T ∧
    Nat.log 2 (M*T) * (2*(k+1)) ≤ Nat.log 2 p * 2^d

/-- Testing the next pair of digits eliminates at least half of the
smooth multiples that survived the preceding tests. The units digit
is prescribed by divisibility and is skipped. -/
def H2 : Prop := ∀ k v : ℕ,
  let M := (k+1).factorial * primorial (k+2)
  ∃ u C L : ℕ, v ≤ u ∧ ∀ T ≥ L, ∀ i ≤ k,
    let S := (range T).filter fun t =>
      ∀ j ≤ k, ∀ q : ℕ, q.Prime → q ∣ M*(t+1)-1-j → q^u ≤ T
    ∀ p : ℕ, p.Prime → C < p → p^u ≤ T →
      let A := fun d : ℕ => S.filter fun t =>
        p ∣ M*(t+1)-1-i ∧ ∀ r : ℕ, 1 < r → r ≤ 2*d+1 →
          2*((M*(t+1)-1) % p^r) < p^r
      ∀ d : ℕ, p^(4*(d+1)+1) ≤ T → 2*(A (d+1)).card ≤ (A d).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1.H2 := by
  classical
  intro weight thin k
  let M := (k+1).factorial * primorial (k+2)
  obtain ⟨v,hv,hw⟩ := weight k M
  obtain ⟨u,C,L,hu,hs⟩ := thin k v
  refine ⟨u,C,L,hv.trans_le hu,?_⟩
  intro T hT i hi
  let S := (range T).filter fun t =>
    ∀ j ≤ k, ∀ q : ℕ, q.Prime → q ∣ M*(t+1)-1-j → q^u ≤ T
  intro _ p hp hC hpow
  obtain ⟨d,hd,hweight⟩ := hw p T hp.two_le
    ((Nat.pow_le_pow_right hp.pos hu).trans hpow)
  let A := fun b : ℕ => S.filter fun t =>
    p ∣ M*(t+1)-1-i ∧ ∀ r : ℕ, 1 < r → r ≤ 2*b+1 →
      2*((M*(t+1)-1) % p^r) < p^r
  have iter (b : ℕ) (hb : p^(4*b+1) ≤ T) : 2^b*(A b).card ≤ (A 0).card := by
    induction b with
    | zero => simp
    | succ b ih =>
      have hprev : p^(4*b+1) ≤ T :=
        (Nat.pow_le_pow_right hp.pos (by omega : 4*b+1 ≤ 4*(b+1)+1)).trans hb
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (hs T hT i hi p hp hC hpow b hb)).trans (ih hprev)
  let B := S.filter fun t => p ∣ M*(t+1)-1-i ∧
    ∀ r : ℕ, 2*((M*(t+1)-1) % p^r) < p^r
  have hsub : B ⊆ A d := by
    intro t ht
    obtain ⟨ht,hp',hr⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,hp',fun r _ _ => hr r⟩
  calc
    _ ≤ (Nat.log 2 p * 2^d) * (A d).card :=
      Nat.mul_le_mul hweight (card_le_card hsub)
    _ = Nat.log 2 p * (2^d*(A d).card) := Nat.mul_assoc ..
    _ ≤ Nat.log 2 p * (A 0).card := Nat.mul_le_mul_left _ (iter d hd)
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro t ht
      obtain ⟨ht,hdiv,_⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨ht,hdiv⟩

end OMA.R_Erdos396_erdos_396_R6_H2_R3_H2_R1_H2_R1
