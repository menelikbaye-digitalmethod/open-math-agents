import OMAReductions.R_Erdos470_erdos_470_parts_i_R1
import Mathlib

/-! For s=2*t²-1, a pair of primes symmetric about 2s with offset
j and j²<s-j yields u=s-j and v=s+j in the parent's open prime-pair
criterion. An exact finite check handles the initial segment, which
contains inputs where the symmetric construction fails. -/
namespace OMA.R_Erdos470_erdos_470_parts_i_R1_H2_R1

def H1 : Prop := ∀ t : ℕ, 1<t → Odd t → t≤507 →
  let s := 2*t^2-1
  ∃ u v : ℕ, 0 < u ∧ u < v ∧ (s+u).Prime ∧ (s+v).Prime ∧ u*v < s^2 ∧ s^2 < u*(v+1)

def H2 : Prop := ∀ t : ℕ, 507<t → Odd t →
  let s := 2*t^2-1
  ∃ j : ℕ, 0<j ∧ j^2<s-j ∧ (2*s-j).Prime ∧ (2*s+j).Prime

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R1.H2 := by
  intro small close t ht odd
  by_cases isSmall : t≤507
  · exact small t ht odd isSmall
  · let s := 2*t^2-1
    obtain ⟨j,hj,hgap,hp,hq⟩ := close t (by omega) odd
    change j^2 < s-j at hgap
    change (2*s-j).Prime at hp
    change (2*s+j).Prime at hq
    have hjs : j ≤ s := by omega
    have hdiff := Nat.sub_add_cancel hjs
    have he : (s-j)*(s+j)+j^2=s^2 := by
      generalize hx : s-j = x at *
      rw [← hdiff]
      ring
    change  ∃ u v : ℕ, 0 < u ∧ u < v ∧ (s+u).Prime ∧ (s+v).Prime ∧ u*v < s^2 ∧ s^2 < u*(v+1)
    refine ⟨s-j,s+j,by omega,by omega,?_,?_,?_,?_⟩
    · simpa only [show s+(s-j)=2*s-j by omega] using hp
    · simpa only [show s+(s+j)=2*s+j by omega] using hq
    · have jpos : 0<j^2 := pow_pos hj 2
      omega
    · rw [Nat.mul_add,Nat.mul_one]
      omega

end OMA.R_Erdos470_erdos_470_parts_i_R1_H2_R1
