import OMAStatements.S_mo_222477

open Set Module
open scoped InnerProductSpace BigOperators

namespace SpectralPenalty

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

abbrev Idx (E : Type*) [AddCommGroup E] [Module ℝ E] := Fin (finrank ℝ E)

def eig (T : E →ₗ[ℝ] F) : OrthonormalBasis (Idx E) ℝ E :=
  T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

def rankOne (u : E) (v : F) : E →ₗ[ℝ] F := (innerSL ℝ u).toLinearMap.smulRight v

lemma rankOne_apply (u : E) (v : F) (x : E) : rankOne u v x = ⟪u,x⟫_ℝ • v := rfl

lemma eigenApply (T : E →ₗ[ℝ] F) (i : Idx E) :
    T.adjoint (T (eig T i)) = (T.singularValues i) ^ 2 • eig T i := by
  have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i
  rw [← T.sq_singularValues_fin rfl i] at h
  exact h

lemma coeff_eq (T : E →ₗ[ℝ] F) (i : Idx E) (x : E) :
    ⟪eig T i, T.adjoint (T x)⟫_ℝ = T.singularValues i ^ 2 * ⟪eig T i, x⟫_ℝ := by
  have h := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x i
  simpa [eig, ← T.sq_singularValues_fin rfl i, OrthonormalBasis.repr_apply_apply] using h

lemma norm_sq_coeff (T : E →ₗ[ℝ] F) (x : E) :
    ‖T x‖ ^ 2 = ∑ i : Idx E, T.singularValues i ^ 2 * ⟪eig T i, x⟫_ℝ ^ 2 := by
  calc
    ‖T x‖ ^ 2 = ⟪T.adjoint (T x), x⟫_ℝ := by rw [T.adjoint_inner_left, real_inner_self_eq_norm_sq]
    _ = ∑ i : Idx E, ⟪T.adjoint (T x), eig T i⟫_ℝ * ⟪eig T i, x⟫_ℝ :=
      ((eig T).sum_inner_mul_inner _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (eig T i), coeff_eq]
      ring

lemma coeff_sq_sum (T : E →ₗ[ℝ] F) (x : E) :
    (∑ i : Idx E, ⟪eig T i, x⟫_ℝ ^ 2) = ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (eig T).sum_sq_norm_inner_right x

lemma sv_norm_vector (T : E →ₗ[ℝ] F) (i : Idx E) : ‖T (eig T i)‖ = T.singularValues i := by
  have he : ‖eig T i‖ = 1 := (eig T).orthonormal.norm_eq_one i
  have h := eigenApply T i
  have hs : ‖T (eig T i)‖ ^ 2 = T.singularValues i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← T.adjoint_inner_left, h,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp hs

def spectralPart (T : E →ₗ[ℝ] F) (S : Finset (Idx E)) : E →ₗ[ℝ] F :=
  ∑ i ∈ S, rankOne (eig T i) (T (eig T i))

lemma part_apply (T : E →ₗ[ℝ] F) (S : Finset (Idx E)) (x : E) :
    spectralPart T S x = ∑ i ∈ S, ⟪eig T i,x⟫_ℝ • T (eig T i) := by
  simp [spectralPart, LinearMap.sum_apply, rankOne_apply]

lemma part_univ (T : E →ₗ[ℝ] F) : spectralPart T Finset.univ = T := by
  ext x
  calc
    spectralPart T Finset.univ x = T (∑ j, ⟪eig T j,x⟫_ℝ • eig T j) := by
      rw [part_apply, map_sum]
      simp [map_smul]
    _ = T x := congrArg T ((eig T).sum_repr' x)

lemma part_compl (T : E →ₗ[ℝ] F) (S : Finset (Idx E)) : spectralPart T S + spectralPart T Sᶜ = T := by
  classical
  calc
    spectralPart T S + spectralPart T Sᶜ = spectralPart T Finset.univ := by
      simp only [spectralPart, Finset.sum_add_sum_compl]
    _ = T := part_univ T

lemma part_rank (T : E →ₗ[ℝ] F) (S : Finset (Idx E)) :
    finrank ℝ (spectralPart T S).range ≤ S.card := by
  classical
  let P := Submodule.span ℝ (Set.range (fun i : S => T (eig T i)))
  have hRange : (spectralPart T S).range ≤ P := by
    rintro _ ⟨x, rfl⟩
    rw [part_apply]
    exact Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  have hh := finrank_range_le_card (R := ℝ) (fun i : S => T (eig T i))
  exact (Submodule.finrank_mono hRange).trans (by simpa [P, Set.finrank] using hh)

lemma eig_inner (T : E →ₗ[ℝ] F) (i j : Idx E) :
    ⟪T (eig T i), T (eig T j)⟫_ℝ = if i = j then T.singularValues i ^ 2 else 0 := by
  rw [← T.adjoint_inner_left, eigenApply, real_inner_smul_left,
    orthonormal_iff_ite.mp (eig T).orthonormal]
  split_ifs <;> simp

lemma norm_sq_part (T : E →ₗ[ℝ] F) (S : Finset (Idx E)) (x : E) :
    ‖spectralPart T S x‖^2 = ∑ i ∈ S, (T.singularValues i)^2 * ⟪eig T i,x⟫_ℝ^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, part_apply, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, eig_inner, if_pos rfl]
    ring
  · intro j _ hj
    rw [real_inner_smul_right, eig_inner, if_neg hj.symm, mul_zero]
  · exact fun hn => (hn hi).elim

lemma norm_part_le (T : E →ₗ[ℝ] F) (S : Finset (Idx E)) (a : ℝ) (ha : 0 ≤ a)
    (hS : ∀ i ∈ S, T.singularValues i ≤ a) (x : E) : ‖spectralPart T S x‖ ≤ a * ‖x‖ := by
  have hs : ‖spectralPart T S x‖^2 ≤ (a * ‖x‖)^2 := by
    rw [norm_sq_part, mul_pow, ← coeff_sq_sum T x, Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ S, a ^ 2 * ⟪eig T i,x⟫_ℝ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg i) (hS i hi) 2)
          (sq_nonneg _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  exact le_of_sq_le_sq hs (mul_nonneg ha (norm_nonneg _))

lemma firstRank {i : ℕ} (T : E →ₗ[ℝ] F) :
    finrank ℝ (spectralPart T (Finset.univ.filter fun k : Idx E => k.val < i)).range ≤ i := by
  refine (part_rank T _).trans ?_
  let S := (Finset.univ : Finset (Idx E)).filter fun k : Idx E => k.val < i
  have hinj : Function.Injective (fun k : S => (⟨k.val.val, (Finset.mem_filter.mp k.property).2⟩ : Fin i)) := by
    intro x y he
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun u : Fin i => u.val) he
  simpa using Fintype.card_le_of_injective _ hinj

lemma high_coeff_zero (T : E →ₗ[ℝ] F) (i : ℕ) (hi : i < finrank ℝ E)
    {x : E} (hx : x ∈ Submodule.span ℝ (Set.range (fun j : Fin (i+1) => eig T (Fin.castLE (Nat.succ_le_of_lt hi) j))))
    (j : Idx E) (hj : i < j.val) : ⟪eig T j, x⟫_ℝ = 0 := by
  refine Submodule.span_induction (p := fun v _ => ⟪eig T j,v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    rw [orthonormal_iff_ite.mp (eig T).orthonormal, if_neg]
    intro he
    have he' := congrArg Fin.val he
    have hk := k.isLt
    change j.val = k.val at he'
    omega
  · simp
  · intro x y _ _ hx hy
    simp [inner_add_right, hx, hy]
  · intro a x _ hx
    simp [inner_smul_right, hx]

lemma sv_le_on_kernel (T L : E →ₗ[ℝ] F) (i : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hRank : finrank ℝ L.range ≤ i) (hSmall : ∀ x ∈ L.ker, ‖T x‖ ≤ a * ‖x‖) :
    T.singularValues i ≤ a := by
  by_cases hi : i < finrank ℝ E
  · let Q := Submodule.span ℝ (Set.range (fun j : Fin (i+1) => eig T (Fin.castLE (Nat.succ_le_of_lt hi) j)))
    have hQ : finrank ℝ Q = i+1 := by
      dsimp [Q]
      rw [finrank_span_eq_card]
      · exact Fintype.card_fin _
      · exact (eig T).orthonormal.linearIndependent.comp _ (Fin.castLE_injective _)
    have hKer := L.finrank_range_add_finrank_ker
    have hInf := Submodule.finrank_sup_add_finrank_inf_eq Q L.ker
    have hSup : finrank ℝ ↥(Q ⊔ L.ker) ≤ finrank ℝ E := Submodule.finrank_le _
    have hB : Q ⊓ L.ker ≠ ⊥ := by
      intro he
      rw [he, finrank_bot] at hInf
      omega
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB
    have hl := hSmall x hx.2
    have hσ : T.singularValues i * ‖x‖ ≤ ‖T x‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow, ← coeff_sq_sum T x, Finset.mul_sum, norm_sq_coeff]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j.val ≤ i
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg i)
          (T.singularValues_antitone hj) 2) (sq_nonneg _)
      · have hz := high_coeff_zero T i hi hx.1 j (lt_of_not_ge hj)
        simp [hz]
    exact le_of_mul_le_mul_right (hσ.trans hl) (norm_pos_iff.mpr hn)
  · simpa [T.singularValues_of_finrank_le (le_of_not_gt hi)] using ha

section Nuclear

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

abbrev Active (T : E →ₗ[ℝ] F) := {i : Idx E // 0 < T.singularValues i}

def leftMode (T : E →ₗ[ℝ] F) (i : Active T) : F :=
  (T.singularValues i.val)⁻¹ • T (eig T i.val)

lemma leftMode_orthonormal (T : E →ₗ[ℝ] F) : Orthonormal ℝ (leftMode T) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [leftMode, real_inner_smul_left, real_inner_smul_right, eig_inner]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    field_simp [i.property.ne']
  · have hn : i.val ≠ j.val := fun he => h (Subtype.ext he)
    simp [h, hn]

def nuclear (T : E →ₗ[ℝ] F) : ℝ := ∑ i : Idx E, T.singularValues i

def traceWith (T A : E →ₗ[ℝ] F) : ℝ :=
  ∑ i : Active T, ⟪leftMode T i, A (eig T i.val)⟫_ℝ

lemma traceWith_self (T : E →ₗ[ℝ] F) : traceWith T T = nuclear T := by
  unfold traceWith nuclear
  have h (i : Active T) : ⟪leftMode T i, T (eig T i.val)⟫_ℝ = T.singularValues i.val := by
    rw [leftMode, real_inner_smul_left, eig_inner, if_pos rfl]
    field_simp [i.property.ne']
  simp_rw [h]
  have he := Fintype.sum_subtype_add_sum_subtype (fun i : Idx E => 0 < T.singularValues i)
    (fun i => T.singularValues i)
  have hz : (∑ i : {j : Idx E // ¬0 < T.singularValues j}, T.singularValues i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact le_antisymm (le_of_not_gt i.property) (T.singularValues_nonneg i.val)
  rw [hz, add_zero] at he
  exact he

lemma traceWith_add (T A B : E →ₗ[ℝ] F) : traceWith T (A+B) = traceWith T A + traceWith T B := by
  simp [traceWith, inner_add_right, Finset.sum_add_distrib, LinearMap.add_apply]

lemma traceWith_rank_one (T : E →ₗ[ℝ] F) (u : E) (v : F) :
    traceWith T (rankOne u v) ≤ ‖u‖ * ‖v‖ := by
  classical
  have hre : Orthonormal ℝ (fun i : Active T => eig T i.val) :=
    (eig T).orthonormal.comp (fun i : Active T => i.val) Subtype.val_injective
  have hs₁ : ∑ i : Active T, ⟪eig T i.val, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hre.sum_inner_products_le (s := Finset.univ) u
  have hs₂ : ∑ i : Active T, ⟪leftMode T i, v⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (leftMode_orthonormal T).sum_inner_products_le (s := Finset.univ) v
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Active T))
    (fun i => ⟪eig T i.val, u⟫_ℝ) (fun i => ⟪leftMode T i, v⟫_ℝ)
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow]
  simp_rw [traceWith, rankOne_apply, real_inner_smul_right]
  simpa only [real_inner_comm u] using
    hCS.trans (mul_le_mul hs₁ hs₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

lemma traceWith_part_le (T A : E →ₗ[ℝ] F) (S : Finset (Idx E)) :
    traceWith T (spectralPart A S) ≤ ∑ i ∈ S, A.singularValues i := by
  classical
  unfold traceWith
  simp_rw [part_apply, inner_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have h := traceWith_rank_one T (eig A i) (A (eig A i))
  simp only [(eig A).orthonormal.norm_eq_one i, one_mul, sv_norm_vector] at h
  simpa only [traceWith, rankOne_apply] using h

lemma nuclear_add_part_le (T A : E →ₗ[ℝ] F) (S U : Finset (Idx E)) :
    nuclear (spectralPart T S + spectralPart A U) ≤
      (∑ i ∈ S, T.singularValues i) + ∑ i ∈ U, A.singularValues i := by
  let B := spectralPart T S + spectralPart A U
  rw [← traceWith_self B, traceWith_add]
  exact add_le_add (traceWith_part_le B T S) (traceWith_part_le B A U)

end Nuclear

section Interlacing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def firstIndices (E : Type*) [AddCommGroup E] [Module ℝ E] (r : ℕ) : Finset (Idx E) :=
  Finset.univ.filter fun k : Idx E => k.val < r

def firstPart (T : E →ₗ[ℝ] F) (r : ℕ) : E →ₗ[ℝ] F := spectralPart T (firstIndices E r)

def restPart (T : E →ₗ[ℝ] F) (r : ℕ) : E →ₗ[ℝ] F := spectralPart T (firstIndices E r)ᶜ

lemma first_add_rest (T : E →ₗ[ℝ] F) (r : ℕ) : firstPart T r + restPart T r = T :=
  part_compl T _

lemma first_part_rank (T : E →ₗ[ℝ] F) (r : ℕ) : finrank ℝ (firstPart T r).range ≤ r :=
  firstRank T

lemma rest_part_norm (T : E →ₗ[ℝ] F) (r : ℕ) (x : E) :
    ‖restPart T r x‖ ≤ T.singularValues r * ‖x‖ := by
  apply norm_part_le T _ _ (T.singularValues_nonneg r) _ x
  intro i hi
  have h : r ≤ i.val := by simpa [firstIndices] using hi
  exact T.singularValues_antitone h

lemma rank_add_le (A B : E →ₗ[ℝ] F) :
    finrank ℝ (A+B).range ≤ finrank ℝ A.range + finrank ℝ B.range := by
  have h : (A+B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  refine (Submodule.finrank_mono h).trans ?_
  omega

lemma rank_comp_le_left (P : F →ₗ[ℝ] F) (B : E →ₗ[ℝ] F) (Q : E →ₗ[ℝ] E) :
    finrank ℝ (P ∘ₗ B ∘ₗ Q).range ≤ finrank ℝ B.range := by
  have h₁ : finrank ℝ (B ∘ₗ Q).range ≤ finrank ℝ B.range :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range Q B)
  have h₂ : finrank ℝ (P ∘ₗ (B ∘ₗ Q)).range ≤ finrank ℝ (B ∘ₗ Q).range := by
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le P (B ∘ₗ Q).range
  exact h₂.trans h₁

lemma sv_rank_shift (T A : E →ₗ[ℝ] F) (r : ℕ)
    (hr : finrank ℝ A.range ≤ r) (i : ℕ) :
    (T+A).singularValues (r+i) ≤ T.singularValues i := by
  let L := A + firstPart T i
  apply sv_le_on_kernel _ L _ _ (T.singularValues_nonneg i)
  · exact (rank_add_le _ _).trans (Nat.add_le_add hr (first_part_rank T i))
  · intro x hx
    have hL : L x = 0 := LinearMap.mem_ker.mp hx
    have he : T + A = L + restPart T i := by
      calc
        _ = (firstPart T i + restPart T i) + A := congrArg (fun M => M + A) (first_add_rest T i).symm
        _ = _ := by dsimp [L]; abel
    rw [he, LinearMap.add_apply, hL, zero_add]
    exact rest_part_norm T i x

lemma sv_compression (T : E →ₗ[ℝ] F) (P : F →ₗ[ℝ] F) (Q : E →ₗ[ℝ] E)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (i : ℕ) :
    (P ∘ₗ T ∘ₗ Q).singularValues i ≤ T.singularValues i := by
  let L := P ∘ₗ firstPart T i ∘ₗ Q
  have hL : finrank ℝ L.range ≤ i := (rank_comp_le_left _ _ _).trans (first_part_rank T i)
  apply sv_le_on_kernel _ L i _ (T.singularValues_nonneg i) hL
  intro x hx
  have hLzero : L x = 0 := LinearMap.mem_ker.mp hx
  have he : P ∘ₗ T ∘ₗ Q = L + (P ∘ₗ restPart T i ∘ₗ Q) := by
    calc
      _ = P ∘ₗ (firstPart T i + restPart T i) ∘ₗ Q :=
        congrArg (fun M => P ∘ₗ M ∘ₗ Q) (first_add_rest T i).symm
      _ = _ := by ext y; simp [L]
  rw [he, LinearMap.add_apply, hLzero, zero_add]
  refine (hP _).trans ((rest_part_norm T i (Q x)).trans ?_)
  exact mul_le_mul_of_nonneg_left (hQ x) (T.singularValues_nonneg i)

def capped (T : E →ₗ[ℝ] F) (s : ℝ) : ℝ := ∑ i : Idx E, min (T.singularValues i) s

lemma extend_range {f : ℕ → ℝ} {a b : ℕ} (h : a ≤ b) (hz : ∀ i ≥ a, f i = 0) :
    (∑ i ∈ Finset.range b, f i) = ∑ i ∈ Finset.range a, f i := by
  symm
  exact Finset.sum_subset (Finset.range_mono h) (fun i _ hi => hz i (by simpa [Finset.mem_range] using hi))

lemma capped_rank_bound (D L : E →ₗ[ℝ] F) (r : ℕ) (hRank : finrank ℝ L.range ≤ r)
    (s : ℝ) (hs : 0 ≤ s) : capped (D+L) s ≤ (r : ℝ) * s + nuclear D := by
  unfold capped nuclear
  rw [Fin.sum_univ_eq_sum_range (fun i => min ((D+L).singularValues i) s),
    Fin.sum_univ_eq_sum_range (fun i => D.singularValues i),
    ← extend_range (f := fun i => min ((D+L).singularValues i) s)
      (b := r + finrank ℝ E) (Nat.le_add_left _ _)
      (fun i hi => by rw [LinearMap.singularValues_of_finrank_le _ hi, min_eq_left hs]),
    Finset.sum_range_add]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ Finset.range r, s := Finset.sum_le_sum (fun _ _ => min_le_right _ _)
      _ = _ := by simp [nsmul_eq_mul]
  · refine Finset.sum_le_sum (fun i _ => (min_le_left _ _).trans ?_)
    exact sv_rank_shift D L r hRank i

lemma capped_subadd (T A : E →ₗ[ℝ] F) (s : ℝ) (hs : 0 ≤ s) :
    capped (T+A) s ≤ capped T s + capped A s := by
  classical
  let high (B : E →ₗ[ℝ] F) : Finset (Idx E) := Finset.univ.filter fun i => s < B.singularValues i
  let L := spectralPart T (high T) + spectralPart A (high A)
  let D := spectralPart T (high T)ᶜ + spectralPart A (high A)ᶜ
  have hB : T+A = D+L := by
    calc
      _ = (spectralPart T (high T) + spectralPart T (high T)ᶜ) +
          (spectralPart A (high A) + spectralPart A (high A)ᶜ) := by rw [part_compl, part_compl]
      _ = _ := by dsimp [D,L]; abel
  have hRank : finrank ℝ L.range ≤ (high T).card + (high A).card :=
    (rank_add_le _ _).trans (Nat.add_le_add (part_rank T _) (part_rank A _))
  have hC (B : E →ₗ[ℝ] F) : capped B s = (high B).card * s + ∑ i ∈ (high B)ᶜ, B.singularValues i := by
    unfold capped
    rw [← Finset.sum_add_sum_compl (high B)]
    congr 1
    · calc
        _ = ∑ _i ∈ high B, s := by
          apply Finset.sum_congr rfl
          intro i hi
          exact min_eq_right (Finset.mem_filter.mp hi).2.le
        _ = _ := by simp [nsmul_eq_mul]
    · apply Finset.sum_congr rfl
      intro i hi
      have hh : B.singularValues i ≤ s := by simpa [high] using hi
      exact min_eq_left hh
  rw [hB, hC T, hC A]
  have hcost := capped_rank_bound D L _ hRank s hs
  have hnuc := nuclear_add_part_le T A (high T)ᶜ (high A)ᶜ
  push_cast at hcost
  dsimp [D] at hcost
  linarith

end Interlacing

section ConcavePenalty

private lemma summation_by_parts (a b : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, a i * (b (i+1) - b i)) =
      (∑ i ∈ Finset.range m, (a i - a (i+1)) * b (i+1)) + a m * b m - a 0 * b 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ, ih]
    ring

lemma concave_on_finite_min (p : ℝ → ℝ) (hp : ConcaveOn ℝ (Ici 0) p)
    (hpMono : MonotoneOn p (Ici 0)) (hp₀ : p 0 = 0) (s : Finset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    ∃ (m : ℕ) (r c : ℕ → ℝ),
      (∀ i ∈ Finset.range m, 0 ≤ r (i+1) ∧ 0 ≤ c i) ∧
      ∀ x ∈ s, p x = ∑ i ∈ Finset.range m, c i * min x (r (i+1)) := by
  classical
  let S := insert 0 s
  let m := S.card - 1
  have hCard : S.card = m+1 := by
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
    omega
  let e : Fin (m+1) ≃o S := S.orderIsoOfFin hCard
  let r (i : ℕ) := if hi : i ≤ m then (e ⟨i,by omega⟩).val else 0
  have hEnum (i : ℕ) (hi : i ≤ m) : r i = (e ⟨i,by omega⟩).val := dif_pos hi
  have hNonneg (x : ℝ) (hx : x ∈ S) : 0 ≤ x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact hs x hx
  have hrNonneg (i : ℕ) (hi : i ≤ m) : 0 ≤ r i := by
    rw [hEnum i hi]
    exact hNonneg _ (e ⟨i,by omega⟩).property
  have hrStrict (i j : ℕ) (hij : i < j) (hj : j ≤ m) : r i < r j := by
    rw [hEnum i (hij.le.trans hj), hEnum j hj]
    exact e.strictMono (show (⟨i,by omega⟩ : Fin (m+1)) < ⟨j,by omega⟩ from hij)
  have hRep (x : ℝ) (hx : x ∈ S) : ∃ i ≤ m, r i = x := by
    let i := e.symm ⟨x,hx⟩
    have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    refine ⟨i.val, hi, ?_⟩
    rw [hEnum _ hi]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  have hr0 : r 0 = 0 := by
    obtain ⟨i,hi,h⟩ := hRep 0 (Finset.mem_insert_self _ _)
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · exact h
    · exact ((hrStrict 0 i hp hi).not_ge (h ▸ hrNonneg 0 (Nat.zero_le _))).elim
  let a (i : ℕ) := if i < m then (p (r (i+1)) - p (r i)) / (r (i+1) - r i) else 0
  have hslope (i : ℕ) (hi : i < m) : a i = (p (r (i+1)) - p (r i)) / (r (i+1) - r i) := if_pos hi
  have hslopeNN (i : ℕ) (hi : i < m) : 0 ≤ a i := by
    rw [hslope i hi]
    have hlt := hrStrict i (i+1) (by omega) (by omega)
    exact div_nonneg (sub_nonneg.mpr (hpMono (hrNonneg i hi.le) (hrNonneg (i+1) (by omega)) hlt.le))
      (sub_nonneg.mpr hlt.le)
  have hslopeAnti (i : ℕ) (hi : i < m) : a (i+1) ≤ a i := by
    by_cases h : i+1 < m
    · rw [hslope i hi, hslope (i+1) h]
      exact hp.slope_anti_adjacent (hrNonneg i hi.le) (hrNonneg (i+1+1) (by omega))
        (hrStrict i (i+1) (by omega) (by omega)) (hrStrict (i+1) (i+1+1) (by omega) (by omega))
    · rw [show a (i+1) = 0 from if_neg h]
      exact hslopeNN i hi
  let c (i : ℕ) := a i - a (i+1)
  refine ⟨m, r, c, fun i hi => ⟨hrNonneg _ (by have := Finset.mem_range.mp hi; omega),
    sub_nonneg.mpr (hslopeAnti i (Finset.mem_range.mp hi))⟩, ?_⟩
  intro x hx
  obtain ⟨j,hj,hxj⟩ := hRep x (Finset.mem_insert_of_mem hx)
  have hxNN : 0 ≤ x := hs x hx
  let b (i : ℕ) := min x (r i)
  have hb₀ : b 0 = 0 := by simp [b, hr0, hxNN]
  have haₘ : a m = 0 := if_neg (Nat.lt_irrefl _)
  have hTerm (i : ℕ) (hi : i ∈ Finset.range m) :
      a i * (b (i+1) - b i) = if i < j then p (r (i+1)) - p (r i) else 0 := by
    have hi' := Finset.mem_range.mp hi
    by_cases hij : i < j
    · have hNext : r (i+1) ≤ x := by
        rw [← hxj]
        rcases lt_or_eq_of_le (show i+1 ≤ j by omega) with h | rfl
        · exact (hrStrict _ _ h hj).le
        · rfl
      have hFirst : r i < x := by rw [← hxj]; exact hrStrict _ _ hij hj
      simp only [b, min_eq_right hNext, min_eq_right hFirst.le, if_pos hij]
      rw [hslope i hi', div_mul_cancel₀ _ (sub_pos.mpr (hrStrict i (i+1) (by omega) (by omega))).ne']
    · have hxFirst : x ≤ r i := by
        rw [← hxj]
        rcases lt_or_eq_of_le (le_of_not_gt hij) with h | rfl
        · exact (hrStrict _ _ h hi'.le).le
        · rfl
      have hxNext := hxFirst.trans (hrStrict i (i+1) (by omega) (by omega)).le
      simp [b, min_eq_left hxFirst, min_eq_left hxNext, hij]
  have hRange : ((Finset.range m).filter fun i => i < j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    p x = ∑ i ∈ Finset.range j, (p (r (i+1)) - p (r i)) := by
      rw [Finset.sum_range_sub (fun i => p (r i)), hr0, hp₀, sub_zero, hxj]
    _ = ∑ i ∈ Finset.range m, a i * (b (i+1) - b i) := by
      rw [← hRange, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i hi => (hTerm i hi).symm
    _ = ∑ i ∈ Finset.range m, c i * min x (r (i+1)) := by
      rw [summation_by_parts, hb₀, haₘ, zero_mul, mul_zero, add_zero, sub_zero]

end ConcavePenalty

section Comparison

open OMA.S_mo_222477

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma penalty_fin (p : ℝ → ℝ) (B : E →ₗ[ℝ] F) :
    penalty p B = ∑ i : Idx E, p (B.singularValues i) :=
  (Fin.sum_univ_eq_sum_range (fun i => p (B.singularValues i)) _).symm

lemma penalty_subadd (p : ℝ → ℝ) (hp : ConcaveOn ℝ (Ici 0) p)
    (hpMono : MonotoneOn p (Ici 0)) (hp₀ : p 0 = 0) (T A : E →ₗ[ℝ] F) :
    penalty p (T+A) ≤ penalty p T + penalty p A := by
  classical
  let vals (B : E →ₗ[ℝ] F) := (Finset.univ : Finset (Idx E)).image (fun j : Idx E => B.singularValues j)
  let S := (vals (T+A) ∪ vals T) ∪ vals A
  have hVal (B : E →ₗ[ℝ] F) : ∀ x ∈ vals B, 0 ≤ x := by
    rintro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact B.singularValues_nonneg i
  obtain ⟨m,r,c,hNN,hP⟩ := concave_on_finite_min p hp hpMono hp₀ S
    (fun x hx => by
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact hVal (T+A) x hx
        · exact hVal T x hx
      · exact hVal A x hx)
  have he (B : E →ₗ[ℝ] F) (hB : vals B ⊆ S) :
      penalty p B = ∑ k ∈ Finset.range m, c k * capped B (r (k+1)) := by
    rw [penalty_fin]
    calc
      _ = ∑ j : Idx E, ∑ k ∈ Finset.range m, c k * min (B.singularValues j) (r (k+1)) :=
        Finset.sum_congr rfl fun j _ => hP _ (hB (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
      _ = _ := by
        rw [Finset.sum_comm]
        unfold capped
        simp_rw [Finset.mul_sum]
  rw [he (T+A) (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
    he T (fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)),
    he A (fun _ hx => Finset.mem_union_right _ hx), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (capped_subadd T A _ (hNN i hi).1) (hNN i hi).2

lemma penalty_split (p : ℝ → ℝ) (hp₀ : p 0 = 0) (B : E →ₗ[ℝ] F) (r : ℕ) :
    penalty p B = leadingPenalty p B r + trailingPenalty p B r := by
  unfold penalty leadingPenalty trailingPenalty
  rw [← extend_range (f := fun i => p (B.singularValues i)) (b := r + finrank ℝ E)
    (Nat.le_add_left _ _) (fun i hi => by rw [B.singularValues_of_finrank_le hi, hp₀]),
    Finset.sum_range_add]

lemma penalty_trail_zero (p : ℝ → ℝ) (hp₀ : p 0 = 0) (B : E →ₗ[ℝ] F) (r : ℕ)
    (hRank : finrank ℝ B.range ≤ r) : trailingPenalty p B r = 0 := by
  unfold trailingPenalty
  apply Finset.sum_eq_zero
  intro i _
  rw [B.singularValues_eq_zero_iff_le_finrank_range.mpr (hRank.trans (Nat.le_add_right _ _)), hp₀]

lemma compression_comparison (p : ℝ → ℝ) (ξ : ℝ) (B : E →ₗ[ℝ] F)
    (P : F →ₗ[ℝ] F) (Q : E →ₗ[ℝ] E) (r : ℕ) (hp₀ : p 0 = 0)
    (hpMono : MonotoneOn p (Ici 0)) (hp : ConcaveOn ℝ (Ici 0) p) (hξ : -1 ≤ ξ)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hRank : finrank ℝ (P ∘ₗ B ∘ₗ Q).range ≤ r) : comparison p ξ B (P ∘ₗ B ∘ₗ Q) r := by
  let T := P ∘ₗ B ∘ₗ Q
  let R := B-T
  have hRT : R+T = B := sub_add_cancel _ _
  have hLead : penalty p T ≤ leadingPenalty p B r := by
    rw [penalty_split p hp₀ T r, penalty_trail_zero p hp₀ T r hRank, add_zero]
    unfold leadingPenalty
    exact Finset.sum_le_sum (fun i _ => hpMono (T.singularValues_nonneg i)
      (B.singularValues_nonneg i) (sv_compression B P Q hP hQ i))
  have hTail : trailingPenalty p B r ≤ penalty p R := by
    unfold trailingPenalty penalty
    apply Finset.sum_le_sum
    intro i _
    exact hpMono (B.singularValues_nonneg _) (R.singularValues_nonneg i) (by
      rw [← hRT]
      exact sv_rank_shift R T r hRank i)
  have hTotal := penalty_subadd p hp hpMono hp₀ R T
  rw [hRT, penalty_split p hp₀ B r] at hTotal
  change ξ * penalty p T - penalty p R ≤ ξ * leadingPenalty p B r - trailingPenalty p B r
  by_cases h : 0 ≤ ξ
  · linarith [mul_le_mul_of_nonneg_left hLead h]
  · have hNonneg : 0 ≤ leadingPenalty p B r - penalty p T := sub_nonneg.mpr hLead
    have hb : -ξ ≤ 1 := by linarith
    have hProd := mul_le_mul_of_nonneg_right hb hNonneg
    linarith

lemma regular_penalty (lam : ℝ) (q dq : ℝ → ℝ) (hq₀ : q 0 = 0)
    (hqCont : ContinuousOn q (Ici 0)) (hqConcave : ConcaveOn ℝ (Ici 0) q)
    (hqDeriv : ∀ t > 0, HasDerivAt q (dq t) t ∧ -lam ≤ dq t) :
    let p := fun t => lam * t + q t
    p 0 = 0 ∧ MonotoneOn p (Ici 0) ∧ ConcaveOn ℝ (Ici 0) p := by
  let p := fun t : ℝ => lam * t + q t
  change p 0 = 0 ∧ MonotoneOn p (Ici 0) ∧ ConcaveOn ℝ (Ici 0) p
  have hDeriv (t : ℝ) (ht : 0 < t) : HasDerivAt p (lam + dq t) t := by
    have hl : HasDerivAt (fun x : ℝ => lam * x) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    exact hl.add (hqDeriv t ht).1
  refine ⟨by simp [p,hq₀], ?_, ⟨hqConcave.1, ?_⟩⟩
  · apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    · exact (continuous_const.mul continuous_id).continuousOn.add hqCont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hDeriv t ht).deriv]
      linarith [(hqDeriv t ht).2]
  · intro x hx y hy a b ha hb hab
    have h := hqConcave.2 hx hy ha hb hab
    simp only [p, smul_eq_mul] at h ⊢
    linarith

end Comparison

section Sharp

open OMA.S_mo_222477

private theorem projective_axis (u : Plane) (hu : ‖u‖ = 1) :
    (rankOne u u).adjoint = rankOne u u ∧
    (rankOne u u) ∘ₗ (rankOne u u) = rankOne u u ∧
    finrank ℝ (rankOne u u).range = 1 ∧
    (rankOne u u).singularValues 0 = 1 := by
  let B := rankOne u u
  have hNu : u ≠ 0 := fun h => by simp [h] at hu
  have hUnit : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hBv : B u = u := by
    change ⟪u,u⟫_ℝ • u = u
    rw [hUnit, one_smul]
  have hNorm (x : Plane) : ‖B x‖ ≤ ‖x‖ := by
    rw [show B x = ⟪u,x⟫_ℝ • u from rfl, norm_smul, hu, mul_one, Real.norm_eq_abs]
    simpa [hu] using abs_real_inner_le_norm u x
  have hRank : finrank ℝ B.range = 1 := by
    have he : B.range = Submodule.span ℝ ({u} : Set Plane) := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · apply Submodule.span_le.mpr
        intro x hx
        have hEq := Set.mem_singleton_iff.mp hx
        rw [hEq]
        exact ⟨u,hBv⟩
    rw [he, finrank_span_singleton hNu]
  refine ⟨?_, ?_, hRank, ?_⟩
  · apply LinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left, show B y = ⟪u,y⟫_ℝ • u from rfl,
      show B x = ⟪u,x⟫_ℝ • u from rfl, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u x]
    ring
  · apply LinearMap.ext
    intro x
    change B (⟪u,x⟫_ℝ • u) = B x
    rw [map_smul, hBv]
    rfl
  · have h0 := sv_le_on_kernel B 0 0 1 (by norm_num) (by simp) (fun x _ => by simpa using hNorm x)
    have h1 := norm_part_le B Finset.univ (B.singularValues 0) (B.singularValues_nonneg 0)
      (fun i _ => B.singularValues_antitone (Nat.zero_le i.val)) u
    rw [part_univ, hBv, hu, mul_one] at h1
    exact le_antisymm h0 h1

private theorem sharp_comparison (p : ℝ → ℝ) (ξ : ℝ) (hp₀ : p 0 = 0) (hp₁ : 0 < p 1) (hξ : ξ < -1) :
      ∃ (B P : Plane →ₗ[ℝ] Plane), B.adjoint = B ∧ B ∘ₗ B = B ∧ finrank ℝ B.range = 1 ∧
        P.adjoint = P ∧ P ∘ₗ P = P ∧ finrank ℝ P.range = 1 ∧
        ¬comparison p ξ B (P ∘ₗ B ∘ₗ P) 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let u := b 0
  let v := b 1
  let B := rankOne u u
  let P := rankOne v v
  obtain ⟨hBa,hBB,hBr,hB₀⟩ := projective_axis u (b.orthonormal.norm_eq_one 0)
  obtain ⟨hPa,hPP,hPr,_⟩ := projective_axis v (b.orthonormal.norm_eq_one 1)
  have hOrth : ⟪u,v⟫_ℝ = 0 := by
    exact (orthonormal_iff_ite.mp b.orthonormal 0 1).trans (if_neg (by decide))
  have hT : P ∘ₗ B ∘ₗ P = 0 := by
    apply LinearMap.ext
    intro x
    change P (B (P x)) = 0
    simp [B,P,rankOne_apply,real_inner_smul_right,hOrth]
  have hTrail := penalty_trail_zero p hp₀ B 1 hBr.le
  have hLead : leadingPenalty p B 1 = p 1 := by simp [leadingPenalty, B, hB₀]
  have hPen : penalty p B = p 1 := by rw [penalty_split p hp₀ B 1, hLead, hTrail, add_zero]
  refine ⟨B,P,hBa,hBB,hBr,hPa,hPP,hPr,?_⟩
  unfold comparison
  rw [hT, sub_zero, hPen, hLead, hTrail]
  have hZ : penalty p (0 : Plane →ₗ[ℝ] Plane) = 0 := by simp [penalty, hp₀]
  rw [hZ, mul_zero, sub_zero]
  linarith [mul_neg_of_neg_of_pos (show ξ + 1 < 0 by linarith) hp₁]

end Sharp

end
end SpectralPenalty

theorem OMA.solution : type_of% @OMA.S_mo_222477.main := by
  refine ⟨?_, SpectralPenalty.regular_penalty, SpectralPenalty.sharp_comparison⟩
  intro E F _ _ _ _ _ _ p ξ B P Q r h₀ hm hc hξ hP hQ hR
  exact SpectralPenalty.compression_comparison p ξ B P Q r h₀ hm hc hξ hP hQ hR
