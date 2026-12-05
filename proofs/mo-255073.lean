import OMAStatements.S_mo_255073
import Mathlib
open Finset
open scoped OMA.S_mo_255073
open OMA.S_mo_255073
namespace OMA.Mo255073Proof
variable {G : Type*} [Group G] [Finite G]
noncomputable def tally {A : Type*} (s : Finset A) (p : A → Prop) : ℤ := by
  classical
  exact ∑ a ∈ s, if p a then 1 else 0
theorem tally_congr {A : Type*} {s : Finset A} {p q : A → Prop}
    (h : ∀ a ∈ s, p a ↔ q a) : tally s p = tally s q := by
  classical
  unfold tally
  exact sum_congr rfl fun a ha => if_congr (h a ha) rfl rfl
theorem tally_card {A : Type*} [Fintype A] (p : A → Prop) :
    tally univ p = (Nat.card {a // p a} : ℤ) := by
  classical
  rw [tally, sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem tally_filter {A : Type*} (s : Finset A) (p q : A → Prop) [DecidablePred p] :
    tally (s.filter p) q = tally s (fun a => p a ∧ q a) := by
  classical
  unfold tally
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : p a <;> simp [h]
theorem tally_nonneg {A : Type*} (s : Finset A) (p : A → Prop) :
    0 ≤ tally s p := by
  classical
  unfold tally
  exact sum_nonneg fun a _ => by split <;> norm_num
theorem tally_zero {A : Type*} (s : Finset A) (p : A → Prop) :
    tally s p = 0 ↔ ∀ a ∈ s, ¬p a := by
  classical
  unfold tally
  rw [sum_eq_zero_iff_of_nonneg (fun a _ => by split <;> norm_num)]
  simp
theorem tally_square {A : Type*} [Fintype A] (p : A → Prop) :
    tally (univ : Finset A) p ^ 2 = tally (univ : Finset (A × A)) (fun a => p a.1 ∧ p a.2) := by
  classical
  rw [pow_two]
  unfold tally
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : p a <;> by_cases hb : p b <;> simp [ha, hb]
theorem lower_tally {A : Type*} (s : Finset A) (b : A → Subgroup G) (H : Subgroup G) :
    lowerTransform (fun J => tally s (fun a => b a ≤ J)) H = tally s (fun a => b a = H) := by
  classical
  unfold lowerTransform tally
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  have h : (Iic H).filter (fun J => b a ≤ J) = Icc (b a) H := by
    ext J
    simp [and_comm]
  rw [h, IncidenceAlgebra.sum_Icc_mu_left]
theorem upper_tally {A : Type*} (s : Finset A) (b : A → Subgroup G) (H : Subgroup G) :
    upperTransform (fun J => tally s (fun a => J ≤ b a)) H = tally s (fun a => b a = H) := by
  classical
  unfold upperTransform tally
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter]
  have h : (Ici H).filter (fun J => J ≤ b a) = Icc H (b a) := by
    ext J
    simp
  rw [h, IncidenceAlgebra.sum_Icc_mu_right]
  simp [eq_comm]
theorem cum_tally {A : Type*} (s : Finset A) (b : A → Subgroup G) (H : Subgroup G) :
    (∑ J ∈ Iic H, tally s (fun a => b a = J)) = tally s (fun a => b a ≤ H) := by
  classical
  unfold tally
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  simp
theorem finite_hom : Finite (G →* G) :=
  Finite.of_injective (fun f : G →* G => (f : G → G)) DFunLike.coe_injective
theorem finite_aut : Finite (G ≃* G) :=
  Finite.of_injective (fun f : G ≃* G => (f : G → G)) DFunLike.coe_injective
def prescribes (H : Subgroup G) (f : G →* G) : Prop := ∀ x ∈ H, f x = x
def tableEquiv (H J : Subgroup G) :
    {f : G →* J // ∀ x ∈ H, (f x : G) = x} ≃
      {f : G →* G // prescribes H f ∧ f.range ≤ J} where
  toFun f := ⟨J.subtype.comp f.1, f.2, by
    intro y hy
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hy
    exact (f.1 x).2⟩
  invFun f := ⟨f.1.codRestrict J (fun x => f.2.2 (MonoidHom.mem_range.mpr ⟨x, rfl⟩)), f.2.1⟩
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv f := by apply Subtype.ext; ext x; rfl
noncomputable def prescribed [Fintype (G →* G)] (H : Subgroup G) : Finset (G →* G) := by
  classical
  exact univ.filter (prescribes H)
theorem table_tally [Fintype (G →* G)] (H J : Subgroup G) :
    tableCount H J = tally (prescribed H) (fun f => f.range ≤ J) := by
  classical
  unfold tableCount prescribed
  rw [tally_filter, tally_card, Nat.card_congr (tableEquiv H J)]
noncomputable def autEquiv (H : Subgroup G) :
    {f : G ≃* G // H ≤ fixedSubgroup f} ≃
      {f : G →* G // prescribes H f ∧ f.range = ⊤} where
  toFun f := ⟨f.1.toMonoidHom, f.2, MonoidHom.range_eq_top.mpr f.1.surjective⟩
  invFun f := by
    have hs := MonoidHom.range_eq_top.mp f.2.2
    exact ⟨MulEquiv.ofBijective f.1 ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, f.2.1⟩
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv f := by apply Subtype.ext; ext x; rfl
theorem containing_tally [Fintype (G ≃* G)] (H : Subgroup G) :
    containingCount H = tally univ (fun f : G ≃* G => H ≤ fixedSubgroup f) := by
  classical
  letI : Finite (G →* G) := finite_hom
  letI : Fintype (G →* G) := Fintype.ofFinite _
  unfold containingCount
  have ht : tableCount H = (fun J => tally (prescribed H) (fun f => f.range ≤ J)) := funext (table_tally H)
  rw [ht, lower_tally, prescribed, tally_filter, tally_card, tally_card]
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr (autEquiv H).symm)
theorem exact_tally [Fintype (G ≃* G)] (H : Subgroup G) :
    exactCount H = tally univ (fun f : G ≃* G => fixedSubgroup f = H) := by
  unfold exactCount
  have ht : containingCount (G := G) = (fun J => tally univ (fun f : G ≃* G => J ≤ fixedSubgroup f)) := funext containing_tally
  rw [ht, upper_tally]
theorem contained_tally [Fintype (G ≃* G)] (H : Subgroup G) :
    containedCount H = tally univ (fun f : G ≃* G => fixedSubgroup f ≤ H) := by
  unfold containedCount
  simp_rw [exact_tally]
  exact cum_tally univ fixedSubgroup H
theorem inf_tally [Fintype (G ≃* G)] (H : Subgroup G) :
    upperTransform (fun J => containingCount J ^ 2) H =
      tally univ (fun a : (G ≃* G) × (G ≃* G) => fixedSubgroup a.1 ⊓ fixedSubgroup a.2 = H) := by
  have h : (fun J : Subgroup G => containingCount J ^ 2) =
      (fun J => tally univ (fun a : (G ≃* G) × (G ≃* G) => J ≤ fixedSubgroup a.1 ⊓ fixedSubgroup a.2)) := by
    funext J
    rw [containing_tally, tally_square]
    exact tally_congr fun _ _ => le_inf_iff.symm
  rw [h, upper_tally]
theorem sup_tally [Fintype (G ≃* G)] (H : Subgroup G) :
    lowerTransform (fun J => containedCount J ^ 2) H =
      tally univ (fun a : (G ≃* G) × (G ≃* G) => fixedSubgroup a.1 ⊔ fixedSubgroup a.2 = H) := by
  have h : (fun J : Subgroup G => containedCount J ^ 2) =
      (fun J => tally univ (fun a : (G ≃* G) × (G ≃* G) => fixedSubgroup a.1 ⊔ fixedSubgroup a.2 ≤ J)) := by
    funext J
    rw [contained_tally, tally_square]
    exact tally_congr fun _ _ => sup_le_iff.symm
  rw [h, lower_tally]
theorem exact_zero [Fintype (G ≃* G)] (H : Subgroup G) :
    exactCount H = 0 ↔ H ∉ Set.range (fixedSubgroup (G := G)) := by
  rw [exact_tally, tally_zero]
  simp [Set.mem_range]
end OMA.Mo255073Proof
open OMA.Mo255073Proof in
theorem OMA.solution : type_of% @OMA.S_mo_255073.main := by
  classical
  intro G _ _
  letI : Finite (G ≃* G) := finite_aut
  letI : Fintype (G ≃* G) := Fintype.ofFinite _
  unfold obstruction
  simp_rw [inf_tally, sup_tally]
  rw [sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h H _
      split_ifs with hz
      · have hn := (exact_zero H).mp hz
        apply (add_eq_zero_iff_of_nonneg (tally_nonneg _ _) (tally_nonneg _ _)).mpr
        constructor
        · apply (tally_zero _ _).mpr
          intro a _ ha
          exact hn (ha ▸ h.infClosed ⟨a.1, rfl⟩ ⟨a.2, rfl⟩)
        · apply (tally_zero _ _).mpr
          intro a _ ha
          exact hn (ha ▸ h.supClosed ⟨a.1, rfl⟩ ⟨a.2, rfl⟩)
      · rfl
    · intro h
      have hz (H : Subgroup G) (hn : H ∉ Set.range (fixedSubgroup (G := G))) := by
        have hv := h H (mem_univ H)
        rw [if_pos ((exact_zero H).mpr hn)] at hv
        exact (add_eq_zero_iff_of_nonneg (tally_nonneg _ _) (tally_nonneg _ _)).mp hv
      constructor
      · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
        by_contra hn
        exact (tally_zero _ _).mp (hz _ hn).2 (f, g) (mem_univ _) rfl
      · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
        by_contra hn
        exact (tally_zero _ _).mp (hz _ hn).1 (f, g) (mem_univ _) rfl
  · intro H _
    split_ifs
    · exact add_nonneg (tally_nonneg _ _) (tally_nonneg _ _)
    · rfl
