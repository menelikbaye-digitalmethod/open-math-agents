import OMAStatements.S_mo_418417
import Mathlib

namespace D8Det
open OMA.S_mo_418417
open Equiv.Perm
lemma rows {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P) :
    detLike (fun i j => M (p i) j)=sign p • detLike M := by
  unfold detLike
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ ?_
  intro σ
  simp only [Equiv.coe_mulLeft,smul_smul,Equiv.Perm.sign_mul]
  rw [← mul_assoc,Int.units_mul_self,one_mul]
  rfl
lemma word_col {A : Type*} [NonUnitalNonAssocRing A]
    (M : Matrix (Fin 3) (Fin 3) A) (p σ ρ : P) :
    word (fun i j => M i (p j)) σ ρ=word M (σ*p⁻¹) (p*ρ) := by
  simp [word,Equiv.Perm.mul_apply]
lemma cols {A : Type*} [NonUnitalNonAssocRing A] (M : Matrix (Fin 3) (Fin 3) A) (p : P) :
    detLike (fun i j => M i (p j))=sign p • detLike M := by
  have hs (σ : P) : (∑ ρ : P,word (fun i j => M i (p j)) σ ρ)=
      ∑ ρ : P,word M (σ*p⁻¹) ρ := by
    simp_rw [word_col]
    exact Equiv.sum_comp (Equiv.mulLeft p) (fun ρ : P => word M (σ*p⁻¹) ρ)
  unfold detLike
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight p⁻¹) _ _ ?_
  intro σ
  simp only [Equiv.coe_mulRight,smul_smul,Equiv.Perm.sign_mul,Equiv.Perm.sign_inv]
  rw [mul_left_comm,Int.units_mul_self,mul_one,hs]
lemma word_comm {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (σ ρ : P) :
    word M σ ρ=2*(∏ i : Fin 3,M (σ i) i) := by
  have hh := Equiv.prod_comp ρ (fun i => M (σ i) i)
  simp only [Fin.prod_univ_three] at hh
  dsimp [word]
  calc
    (M (σ (ρ 0)) (ρ 0)*M (σ (ρ 1)) (ρ 1))*M (σ (ρ 2)) (ρ 2)+
        M (σ (ρ 0)) (ρ 0)*(M (σ (ρ 1)) (ρ 1)*M (σ (ρ 2)) (ρ 2))=
      2*(M (σ (ρ 0)) (ρ 0)*M (σ (ρ 1)) (ρ 1)*M (σ (ρ 2)) (ρ 2)) := by ring
    _=2*(∏ i : Fin 3,M (σ i) i) := by rw [hh,Fin.prod_univ_three]
lemma commutative {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    detLike M=12 • M.det := by
  unfold detLike
  simp_rw [word_comm]
  have hh (σ : P) : (∑ _ρ : P,2*(∏ i : Fin 3,M (σ i) i))=
      12 • (∏ i : Fin 3,M (σ i) i) := by
    simp [Fintype.card_perm,nsmul_eq_mul]
    ring
  simp_rw [hh]
  rw [Matrix.det_apply,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact smul_comm (sign σ) 12 _
lemma full : type_of% @OMA.S_mo_418417.main := by
  exact ⟨fun A _ M p => ⟨rows M p,cols M p⟩,fun R _ M => commutative M⟩
end D8Det


theorem OMA.solution : type_of% @OMA.S_mo_418417.main := D8Det.full
