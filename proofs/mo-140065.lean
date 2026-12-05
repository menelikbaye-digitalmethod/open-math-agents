import OMAStatements.S_mo_140065

namespace ZetaAux
open OMA.S_mo_140065

lemma rightMul_mk (H : Subgroup G) (g x : G) :
    rightMul H g (Quotient.mk'' x) = Quotient.mk'' (x * g) := rfl

lemma rightMul_one (H : Subgroup G) (c : RightCosets H) : rightMul H 1 c = c := by
  induction c using Quotient.inductionOn' with
  | h x => simp [rightMul_mk]

lemma rightMul_mul (H : Subgroup G) (x y : G) (c : RightCosets H) :
    rightMul H (x * y) c = rightMul H y (rightMul H x c) := by
  induction c using Quotient.inductionOn' with
  | h z => simp [rightMul_mk, mul_assoc]

lemma commute_all (H : Subgroup G) (K : Type) [Group K] [MulAction K (RightCosets H)]
    (hc : ∀ g ∈ ({g₁, g₁⁻¹, g₂, g₂⁻¹} : Set G), ∀ (k : K) (c : RightCosets H),
      k • rightMul H g c = rightMul H g (k • c)) (x : G) :
    ∀ (k : K) (c : RightCosets H), k • rightMul H x c = rightMul H x (k • c) := by
  induction x using FreeGroup.induction_on with
  | C1 => intro k c; simp [rightMul_one]
  | of i =>
    intro k c
    fin_cases i
    · exact hc g₁ (by simp) k c
    · exact hc g₂ (by simp) k c
  | inv_of i _ =>
    intro k c
    fin_cases i
    · exact hc g₁⁻¹ (by simp) k c
    · exact hc g₂⁻¹ (by simp) k c
  | mul x y hx hy =>
    intro k c
    rw [rightMul_mul, rightMul_mul, hy, hx]

def coset_action (H : Subgroup G) [hN : H.Normal] : MulAction G (RightCosets H) where
  smul g := Quotient.map' (fun x => g * x) (fun a b hab => by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    have := hN.conj_mem _ hab g
    simpa [mul_inv_rev, mul_assoc] using this)
  one_smul c := by
    induction c using Quotient.inductionOn' with
    | h x => exact congrArg Quotient.mk'' (one_mul x)
  mul_smul g h c := by
    induction c using Quotient.inductionOn' with
    | h x => exact congrArg Quotient.mk'' (mul_assoc g h x)

theorem solution_aux : ∀ H : Subgroup G, AnswerIsYes H ↔ H.Normal := by
  intro H
  constructor
  · rintro ⟨K, _, _, htr, hc⟩
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨k, hk⟩ := htr.exists_smul_eq (Quotient.mk'' (1 : G)) (Quotient.mk'' g)
    have h1 : (Quotient.mk'' n : RightCosets H) = Quotient.mk'' (1 : G) := by
      apply Quotient.sound'
      rw [QuotientGroup.rightRel_apply]
      simpa using H.inv_mem hn
    have h2 : k • (Quotient.mk'' n : RightCosets H) = Quotient.mk'' (g * n) := by
      have := commute_all H K hc n k (Quotient.mk'' (1 : G))
      rw [rightMul_mk, one_mul] at this
      rw [this, hk, rightMul_mk]
    rw [h1, hk] at h2
    have := Quotient.exact' h2
    rw [QuotientGroup.rightRel_apply] at this
    simpa [mul_assoc] using this
  · intro hN
    let inst : MulAction G (RightCosets H) := coset_action H
    refine ⟨G, inferInstance, inst, ⟨fun a b => ?_⟩, ?_⟩
    · induction a using Quotient.inductionOn' with
      | h x =>
        induction b using Quotient.inductionOn' with
        | h y =>
          refine ⟨y * x⁻¹, ?_⟩
          exact congrArg Quotient.mk'' (by group)
    · intro g _ k c
      induction c using Quotient.inductionOn' with
      | h x => exact congrArg Quotient.mk'' (mul_assoc k x g).symm

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_140065.main := ZetaAux.solution_aux
