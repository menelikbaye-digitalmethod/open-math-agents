import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-! # Extracting subsets by rotating arcs of different widths

When the image of each point must lie in its own initial arc of a finite
cycle, the starting and ending sites of an unwanted triple suffice to
exclude it from every rotation. Rotational averaging preserves the total
width. This gives a directly testable modular extraction criterion.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2

open Finset

/-- Local endpoint bounds at the selected differences certify a common cut. -/
def H1 : Prop :=
  ∀ (p m : ℕ), 0 < p → ∀ (u : ZMod p) (A : Finset ℕ) (w : ℕ → ℕ),
    (∀ x ∈ A, 2*w x ≤ p+1) →
    (∀ a t : ℕ, 0 < t → m ∣ t → a∈A → a+t∈A → a+2*t∈A →
      w a ≤ 2*(-(u*(t:ZMod p))).val ∧ w (a+2*t) ≤ 2*(u*(t:ZMod p)).val) →
    ∃ C ⊆ A, (∀ a t : ℕ, 0 < t → m ∣ t → a∈C → a+t∈C → a+2*t∉C) ∧
      (∑ x ∈ A, w x) ≤ p*C.card

/-- On the remaining inputs, every choice of modulus, dilation and allowed
endpoint widths has too little total width for the direct cyclic cut. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    (∀ (p m : ℕ), 0 < p → p ≤ 4*N → 0 < m → m ≤ 12 → ∀ (u : ZMod p) (w : ℕ → ℕ),
      (∀ x ∈ A, 2*w x ≤ p+1) →
      (∀ a t : ℕ, 0 < t → m ∣ t → a∈A → a+t∈A → a+2*t∈A →
        w a ≤ 2*(-(u*(t:ZMod p))).val ∧ w (a+2*t) ≤ 2*(u*(t:ZMod p)).val) →
      16*N*(∑ x ∈ A, w x)^2 < p^2*A.card^3) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      ∃ d : Fin r → ℕ → ℕ, (∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) ∧
        A.card^3 * 9^k * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
          (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2 ∧
            ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card) ≤ L*N*B.card^3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2.H2 := by
  classical
  rintro cut ⟨L, core⟩
  refine ⟨max 144 L, ?_⟩
  intro N A hN inside free flat rich doubling
  by_cases small : ∀ (p m : ℕ), 0 < p → p ≤ 4*N → 0 < m → m ≤ 12 → ∀ (u : ZMod p) (w : ℕ → ℕ),
      (∀ x ∈ A, 2*w x ≤ p+1) →
      (∀ a t : ℕ, 0 < t → m ∣ t → a∈A → a+t∈A → a+2*t∈A →
        w a ≤ 2*(-(u*(t:ZMod p))).val ∧ w (a+2*t) ≤ 2*(u*(t:ZMod p)).val) →
      16*N*(∑ x ∈ A, w x)^2 < p^2*A.card^3
  · obtain ⟨B,sub,non,m,k,r,hm,hmk,d,hd,cost⟩ :=
      core N A hN inside free flat rich doubling small
    exact ⟨B,sub,non,m,k,r,hm,hmk,d,hd,
      cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 144 L)))⟩
  push Not at small
  obtain ⟨p,m,hp,_,hm,hm12,u,w,hw,he,large⟩ := small
  obtain ⟨C,hCA,avoids,size⟩ := cut p m hp u A w hw he
  have cube : A.card^3 ≤ 16*N*C.card^2 := by
    apply Nat.le_of_mul_le_mul_left (c := p^2) _ (by positivity)
    calc
      p^2*A.card^3 ≤ 16*N*(∑ x ∈ A, w x)^2 := large
      _ ≤ 16*N*(p*C.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 2)
      _ = p^2*(16*N*C.card^2) := by ring
  have non : C.Nonempty := by
    obtain ⟨q,hq⟩ := card_pos.mp (hN.trans rich)
    have a : A.Nonempty := ⟨q.1, (mem_product.mp (mem_filter.mp hq).1).1⟩
    by_contra! empty
    simp [empty, (card_pos.mpr a).ne'] at cube
  let d : Fin 0 → ℕ → ℕ := fun i => i.elim0
  refine ⟨C,hCA,non,m,1,0,hm,by simpa using hm12,d,fun i => i.elim0,?_⟩
  have no_triples : ((C ×ˢ Icc 1 N).filter (fun v =>
      v.1+v.2∈C ∧ v.1+2*v.2∈C ∧ m∣v.2)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hprod,hmid,hend,hd⟩ := mem_filter.mp hv
    obtain ⟨hstart,hstep⟩ := mem_product.mp hprod
    exact avoids v.1 v.2 (mem_Icc.mp hstep).1 hd hstart hmid hend
  simp only [pow_one, pow_zero, mul_one, Fin.forall_fin_zero, and_true, no_triples, add_zero]
  calc
    _ ≤ (16*N*C.card^2)*9*C.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cube)
    _ = 144*N*C.card^3 := by ring
    _ ≤ max 144 L*N*C.card^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left 144 L))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2
