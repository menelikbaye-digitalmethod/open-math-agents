import OMAStatements.S_mo_86614
import Mathlib

namespace OMA.P_mo_86614

open OMA.S_mo_86614 Matrix

theorem main_proof {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ x : Fin n → ℝ, (∀ j, 0 < x j) ∧ (∀ i, 0 < A.mulVec x i)) ↔
    (∀ y : Fin m → ℝ, (∀ i, 0 ≤ y i) → (∀ j, A.transpose.mulVec y j ≤ 0) → y = 0) := by
  constructor
  · -- Forward direction: if x > 0 and A x > 0, no nonzero y ≥ 0 can satisfy Aᵀ y ≤ 0
    rintro ⟨x, hx_pos, hAx_pos⟩ y hy_nn hATy_le
    have hdot_le : y ⬝ᵥ (A.mulVec x) ≤ 0 := by
      have h1 : y ⬝ᵥ (A.mulVec x) = (Aᵀ.mulVec y) ⬝ᵥ x := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h1]
      apply Finset.sum_nonpos
      intro j _
      exact mul_nonpos_of_nonpos_of_nonneg (hATy_le j) (le_of_lt (hx_pos j))
    have hterm_nn : ∀ i : Fin m, 0 ≤ y i * A.mulVec x i := fun i =>
      mul_nonneg (hy_nn i) (le_of_lt (hAx_pos i))
    have hdot_nn : 0 ≤ y ⬝ᵥ (A.mulVec x) := Finset.sum_nonneg fun i _ => hterm_nn i
    have hdot_eq : y ⬝ᵥ (A.mulVec x) = 0 := le_antisymm hdot_le hdot_nn
    ext i
    have hi0 : y i * A.mulVec x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hterm_nn k)).mp hdot_eq i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi0).resolve_right (ne_of_gt (hAx_pos i))
  · -- Reverse direction: geometric Hahn-Banach separation of the simplex image K and nonpositive orthant C
    intro halt
    by_cases hm : m = 0
    · subst hm
      refine ⟨fun _ => 1, fun _ => zero_lt_one, fun i => Fin.elim0 i⟩
    · -- Simplex Δ = {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
      let Δ : Set (Fin m → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
      have hΔ_compact : IsCompact Δ := by
        have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
          intro y hy i _
          refine ⟨hy.1 i, ?_⟩
          have hle : y i ≤ ∑ k : Fin m, y k :=
            Finset.single_le_sum (fun k _ => hy.1 k) (Finset.mem_univ i)
          linarith [hy.2]
        have hclosed : IsClosed Δ := by
          have h1 : IsClosed {y : Fin m → ℝ | ∀ i, 0 ≤ y i} := by
            have heq : {y : Fin m → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : Fin m, {y : Fin m → ℝ | 0 ≤ y i} := by
              ext y; simp
            rw [heq]
            exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
          have h2 : IsClosed {y : Fin m → ℝ | ∑ i : Fin m, y i = 1} :=
            isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
          exact h1.inter h2
        exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
      have hΔ_convex : Convex ℝ Δ := by
        intro y1 hy1 y2 hy2 a b ha hb hab
        refine ⟨fun i => add_nonneg (mul_nonneg ha (hy1.1 i)) (mul_nonneg hb (hy2.1 i)), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hy1.2, hy2.2]
        linarith
      -- Linear map T(y) = Aᵀ *ᵥ y
      let T : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin Aᵀ
      have hT_cont : Continuous T := LinearMap.continuous_of_finiteDimensional T
      let K : Set (Fin n → ℝ) := T '' Δ
      have hK_compact : IsCompact K := hΔ_compact.image hT_cont
      have hK_convex : Convex ℝ K := hΔ_convex.linear_image T
      -- Nonpositive orthant C = {z : Fin n → ℝ | ∀ j, z j ≤ 0}
      let C : Set (Fin n → ℝ) := {z | ∀ j, z j ≤ 0}
      have hC_closed : IsClosed C := by
        have heq : C = ⋂ j : Fin n, {z : Fin n → ℝ | z j ≤ 0} := by ext z; simp [C]
        rw [heq]
        exact isClosed_iInter fun j => isClosed_le (continuous_apply j) continuous_const
      have hC_convex : Convex ℝ C := by
        intro z1 hz1 z2 hz2 a b ha hb _ j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hz1 j))
          (mul_nonpos_of_nonneg_of_nonpos hb (hz2 j))
      -- Disjointness K ∩ C = ∅
      have hdisj : Disjoint C K := by
        rw [Set.disjoint_left]
        rintro z hzC ⟨y, hyΔ, rfl⟩
        have hy0 : y = 0 := halt y hyΔ.1 hzC
        have hsum0 : ∑ i : Fin m, y i = 0 := by simp [hy0]
        linarith [hyΔ.2]
      -- Separate closed convex C and compact convex K
      obtain ⟨f, u, v, hC_lt, huv, hlt_K⟩ :=
        geometric_hahn_banach_closed_compact hC_convex hC_closed hK_convex hK_compact hdisj
      -- From 0 ∈ C, 0 = f 0 < u < v
      have h0C : (0 : Fin n → ℝ) ∈ C := fun _ => le_rfl
      have hv_pos : 0 < v := by
        have h0u : f 0 < u := hC_lt 0 h0C
        rw [map_zero] at h0u
        linarith
      -- Extract coefficients x0 j = f (Pi.single j 1)
      let x0 : Fin n → ℝ := fun j => f (Pi.single j 1)
      have hf_eq : ∀ z : Fin n → ℝ, f z = z ⬝ᵥ x0 := by
        intro z
        have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℝ) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hz]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, dotProduct, x0]
      -- For every j, x0 j ≥ 0 (since -t • e_j ∈ C for all t > 0)
      have hx0_nn : ∀ j : Fin n, 0 ≤ x0 j := by
        intro j
        by_contra hneg
        push Not at hneg
        let t : ℝ := (|u| + 1) / (-x0 j)
        have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
        let z : Fin n → ℝ := (-t) • Pi.single j (1 : ℝ)
        have hzC : z ∈ C := by
          intro k
          simp only [z, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs
          · linarith
          · simp
        have hfz : f z < u := hC_lt z hzC
        have hfz_val : f z = |u| + 1 := by
          simp only [z, map_smul, smul_eq_mul]
          change (-t) * x0 j = |u| + 1
          dsimp [t]
          have hne : x0 j ≠ 0 := by linarith
          field_simp
        have hle_abs : u ≤ |u| := le_abs_self u
        linarith
      -- Perturb x0 slightly by ε > 0 so x > 0 while preserving A x > 0
      let M : ℝ := ∑ i : Fin m, ∑ j : Fin n, |A i j|
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      let ε : ℝ := v / (2 * (M + 1))
      have hε_pos : 0 < ε := div_pos hv_pos (by linarith)
      let x : Fin n → ℝ := fun j => x0 j + ε
      refine ⟨x, fun j => by linarith [hx0_nn j], ?_⟩
      intro i
      -- e_i ∈ Δ, so T e_i ∈ K, hence v < f (T e_i) = (A x0) i
      let ei : Fin m → ℝ := Pi.single i (1 : ℝ)
      have hei_Δ : ei ∈ Δ := by
        refine ⟨fun k => ?_, ?_⟩
        · simp only [ei, Pi.single_apply]; split_ifs <;> norm_num
        · simp [ei]
      have hTei_K : T ei ∈ K := ⟨ei, hei_Δ, rfl⟩
      have hv_lt : v < f (T ei) := hlt_K (T ei) hTei_K
      have hfTei : f (T ei) = A.mulVec x0 i := by
        rw [hf_eq]
        simp only [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, ei,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hAx_split : A.mulVec x i = A.mulVec x0 i + ε * ∑ j : Fin n, A i j := by
        simp only [Matrix.mulVec, dotProduct, x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hrow_bound : -(∑ j : Fin n, A i j) ≤ M := by
        calc -(∑ j : Fin n, A i j)
            ≤ |∑ j : Fin n, A i j| := neg_le_abs _
          _ ≤ ∑ j : Fin n, |A i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ M := Finset.single_le_sum (f := fun k : Fin m => ∑ j : Fin n, |A k j|)
              (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
              (Finset.mem_univ i)
      have hεM : ε * (-(∑ j : Fin n, A i j)) ≤ v / 2 := by
        calc ε * (-(∑ j : Fin n, A i j))
            ≤ ε * M := mul_le_mul_of_nonneg_left hrow_bound (le_of_lt hε_pos)
          _ ≤ ε * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
          _ = v / 2 := by dsimp [ε]; field_simp
      rw [hAx_split, ← hfTei]
      linarith

end OMA.P_mo_86614

theorem OMA.solution : type_of% @OMA.S_mo_86614.main :=
  @OMA.P_mo_86614.main_proof
