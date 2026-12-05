import OMAStatements.S_mo_268090
import Mathlib

namespace OMA.P_mo_268090

open Polynomial

instance ne8 : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩

abbrev K8 := CyclotomicField 8 ℚ

instance cyc8 : IsCyclotomicExtension {8} ℚ K8 := CyclotomicField.isCyclotomicExtension 8 ℚ

noncomputable def z : K8 := IsCyclotomicExtension.zeta 8 ℚ K8

lemma hz : IsPrimitiveRoot z 8 := IsCyclotomicExtension.zeta_spec 8 ℚ K8

lemma z4 : z ^ 4 = -1 := by
  have h8 : (z ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  have hne : z ^ 4 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  rcases sq_eq_one_iff.mp h8 with h | h
  · exact absurd h hne
  · exact h

lemma z5 : z ^ 5 = -z := by
  rw [pow_succ, z4]; ring

lemma hz5 : IsPrimitiveRoot (z ^ 5) 8 := hz.pow_of_coprime 5 (by norm_num)

noncomputable def σ : K8 ≃ₐ[ℚ] K8 :=
  IsCyclotomicExtension.fromZetaAut hz5 (cyclotomic.irreducible_rat (by norm_num))

lemma σz : σ z = -z := by
  rw [← z5]; exact IsCyclotomicExtension.fromZetaAut_spec hz5 _

lemma σσ : σ * σ = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply (hz.powerBasis ℚ).algHom_ext
  simp [σz]

lemma zne : z ≠ 0 := hz.ne_zero (by norm_num)

lemma σne : σ ≠ 1 := by
  intro h
  have := σz
  rw [h] at this
  simp only [AlgEquiv.one_apply] at this
  have h2 : (2 : K8) * z = 0 := by linear_combination this
  simp [zne] at h2

def H : Subgroup (K8 ≃ₐ[ℚ] K8) where
  carrier := {1, σ}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [σσ]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    rcases ha with rfl | rfl
    · simp
    · right; exact inv_eq_of_mul_eq_one_right σσ

open Classical in
lemma memH (g : K8 ≃ₐ[ℚ] K8) : g ∈ ({1, σ} : Finset _) ↔ g ∈ H := by
  simp [H]

lemma adj : Algebra.adjoin ℚ {(1 + z : K8)} = ⊤ := by
  rw [eq_top_iff, ← IsCyclotomicExtension.adjoin_primitive_root_eq_top hz, Algebra.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  have h1 : (1 + z : K8) ∈ Algebra.adjoin ℚ {(1 + z : K8)} := Algebra.subset_adjoin rfl
  have h2 := Subalgebra.sub_mem _ h1 (Subalgebra.one_mem (Algebra.adjoin ℚ {(1 + z : K8)}))
  simpa using h2

lemma notRat : (1 - z ^ 2 : K8) ∉ (algebraMap ℚ K8).range := by
  rintro ⟨q, hq⟩
  have h1 : z ^ 2 = algebraMap ℚ K8 (1 - q) := by rw [map_sub, hq]; simp
  have h2 : algebraMap ℚ K8 ((1 - q) ^ 2) = algebraMap ℚ K8 (-1) := by
    rw [map_pow, ← h1, ← pow_mul, z4]; simp
  have h3 := (algebraMap ℚ K8).injective h2
  nlinarith [sq_nonneg (1 - q)]

end OMA.P_mo_268090

open OMA.P_mo_268090 in
theorem OMA.solution : type_of% @OMA.S_mo_268090.main := by
  classical
  refine ⟨K8, inferInstance, inferInstance, inferInstance,
    IsCyclotomicExtension.isGalois {8} ℚ K8, 1 + z, adj, H, inferInstance, ?_⟩
  have hs : (∑ h : H, (h : K8 ≃ₐ[ℚ] K8) (1 + z)) = 2 := by
    rw [← Finset.sum_subtype ({1, σ} : Finset _) memH (fun h : K8 ≃ₐ[ℚ] K8 => h (1 + z)),
      Finset.sum_pair (Ne.symm σne)]
    simp [σz]; ring
  have hp : (∏ h : H, (h : K8 ≃ₐ[ℚ] K8) (1 + z)) = 1 - z ^ 2 := by
    rw [← Finset.prod_subtype ({1, σ} : Finset _) memH (fun h : K8 ≃ₐ[ℚ] K8 => h (1 + z)),
      Finset.prod_pair (Ne.symm σne)]
    simp [σz]; ring
  rw [hs, hp]
  have e1 : (minpoly ℚ (2 : K8)).natDegree = 1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨2, by simp⟩
  have e2 : (minpoly ℚ (1 - z ^ 2 : K8)).natDegree ≠ 1 := fun h =>
    notRat (minpoly.natDegree_eq_one_iff.mp h)
  have e3 : 0 < (minpoly ℚ (1 - z ^ 2 : K8)).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)
  omega
