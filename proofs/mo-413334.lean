import OMAStatements.S_mo_413334
import Mathlib

namespace ConjugationCriterion

open OMA.S_mo_413334

lemma criterion (A : Type) [Ring A] :
    HasProduct A ↔ ∀ (u : Aˣ) (b : A), (u : A)*b*((u⁻¹ : Aˣ) : A) = b := by
  constructor
  · rintro ⟨M, _, e, h⟩ u b
    obtain ⟨w, hw, hc⟩ := h b u
    obtain ⟨z, hz⟩ := hc b u
    rw [← hw, mul_assoc, Units.mul_inv, mul_one, hw] at hz
    exact (congrArg Prod.fst (e.injective hz)).symm
  · intro h
    let M := Multiplicative A × A
    let e : A × A ≃ M := Multiplicative.ofAdd.prodCongr (Equiv.refl A)
    refine ⟨M, inferInstanceAs (Monoid (Multiplicative A × A)), e, fun a u => ?_⟩
    let w : (Multiplicative A × A)ˣ :=
      { val := (Multiplicative.ofAdd a, u)
        inv := (Multiplicative.ofAdd (-a), ↑u⁻¹)
        val_inv := Prod.ext (congrArg Multiplicative.ofAdd (add_neg_cancel a)) u.val_inv
        inv_val := Prod.ext (congrArg Multiplicative.ofAdd (neg_add_cancel a)) u.inv_val }
    refine ⟨w, rfl, fun b v => ⟨(u : A)*v*((u⁻¹ : Aˣ) : A), Prod.ext ?_ rfl⟩⟩
    change Multiplicative.ofAdd ((a+b)+ -a) = Multiplicative.ofAdd _
    rw [h]
    congr 1
    abel

end ConjugationCriterion

theorem OMA.solution : type_of% @OMA.S_mo_413334.main := by
  constructor
  · intro 𝕜 A _ _ _
    exact ConjugationCriterion.criterion A
  · intro h
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![0,1; 1,0]
    have hs : S*S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨S, S, hs, hs⟩
    let b : Matrix (Fin 2) (Fin 2) ℝ := !![1,0; 0,0]
    have he := (ConjugationCriterion.criterion _).mp h u b
    have hz := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) he
    change ((S*b)*S) 0 0 = b 0 0 at hz
    norm_num [S,b,Matrix.mul_apply, Fin.sum_univ_two] at hz
