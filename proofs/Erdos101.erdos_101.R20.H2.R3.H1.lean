import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3

namespace OMA.P_Erdos101_erdos_101_R20_H2_R3_H1

open EuclideanGeometry
open scoped Classical Finset BigOperators


private lemma exists_avoiding (Bad : Finset ℝ) : ∃ t : ℝ, t ∉ Bad := by
  by_cases hne : Bad.Nonempty
  · exact ⟨Bad.max' hne + 1, fun h => by linarith [Finset.le_max' Bad _ h]⟩
  · exact ⟨0, by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp⟩

-- Lagrange interpolation identity for 4 distinct reals:
-- ∑ i : Fin 4, (z i)^d / ∏ j ≠ i, (z i - z j) = 0 for d = 0, 1, 2
private lemma divdiff_pow_zero (z : Fin 4 → ℝ) (hinj : Function.Injective z) (d : ℕ) (hd : d ≤ 2) :
    ∑ i : Fin 4, (z i) ^ d * (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹ = 0 := by
  -- Use direct polynomial algebra! Let a, b, c, e = z 0, z 1, z 2, z 3
  have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h02 : z 0 - z 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h03 : z 0 - z 3 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h12 : z 1 - z 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h13 : z 1 - z 3 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h23 : z 2 - z 3 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h10 : z 1 - z 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h20 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h21 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h30 : z 3 - z 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h31 : z 3 - z 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h32 : z 3 - z 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  simp only [Fin.sum_univ_four]
  have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [e0, e1, e2, e3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  interval_cases d <;> (field_simp; ring)

-- Conversely, if ∑ i : Fin 4, f i / ∏ j ≠ i, (z i - z j) = 0, then there is a degree ≤ 2 univariate poly
-- a₀ + a₁ X + a₂ X² matching f i at z i for all i : Fin 4!
private lemma exists_quad_of_divdiff_zero (z f : Fin 4 → ℝ) (hinj : Function.Injective z)
    (hzero : ∑ i : Fin 4, f i * (∏ j ∈ Finset.univ.erase i, (z i - z j))⁻¹ = 0) :
    ∃ a0 a1 a2 : ℝ, ∀ i : Fin 4, f i = a0 + a1 * z i + a2 * (z i) ^ 2 := by
  have h01 : z 0 - z 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h02 : z 0 - z 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h03 : z 0 - z 3 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h12 : z 1 - z 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h13 : z 1 - z 3 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h23 : z 2 - z 3 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h10 : z 1 - z 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h20 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h21 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h30 : z 3 - z 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h31 : z 3 - z 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h32 : z 3 - z 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  -- Lagrange interpolant of f at z 0, z 1, z 2:
  let c0 := f 0 / ((z 0 - z 1) * (z 0 - z 2))
  let c1 := f 1 / ((z 1 - z 0) * (z 1 - z 2))
  let c2 := f 2 / ((z 2 - z 0) * (z 2 - z 1))
  let a0 := c0 * (z 1 * z 2) + c1 * (z 0 * z 2) + c2 * (z 0 * z 1)
  let a1 := -(c0 * (z 1 + z 2) + c1 * (z 0 + z 2) + c2 * (z 0 + z 1))
  let a2 := c0 + c1 + c2
  refine ⟨a0, a1, a2, fun i => ?_⟩
  have heval : ∀ t : ℝ, a0 + a1 * t + a2 * t ^ 2 =
      c0 * ((t - z 1) * (t - z 2)) + c1 * ((t - z 0) * (t - z 2)) + c2 * ((t - z 0) * (t - z 1)) := by
    intro t; dsimp only [a0, a1, a2]; ring
  rw [heval]
  match i with
  | 0 => dsimp only [c0, c1, c2]; field_simp; ring
  | 1 => dsimp only [c0, c1, c2]; field_simp; ring
  | 2 => dsimp only [c0, c1, c2]; field_simp; ring
  | 3 =>
    simp only [Fin.sum_univ_four] at hzero
    have e0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
    have e1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
    have e2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
    have e3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    rw [e0, e1, e2, e3] at hzero
    have p0 : ∏ j ∈ ({1, 2, 3} : Finset (Fin 4)), (z 0 - z j) = (z 0 - z 1) * ((z 0 - z 2) * (z 0 - z 3)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have p1 : ∏ j ∈ ({0, 2, 3} : Finset (Fin 4)), (z 1 - z j) = (z 1 - z 0) * ((z 1 - z 2) * (z 1 - z 3)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have p2 : ∏ j ∈ ({0, 1, 3} : Finset (Fin 4)), (z 2 - z j) = (z 2 - z 0) * ((z 2 - z 1) * (z 2 - z 3)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have p3 : ∏ j ∈ ({0, 1, 2} : Finset (Fin 4)), (z 3 - z j) = (z 3 - z 0) * ((z 3 - z 1) * (z 3 - z 2)) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    rw [p0, p1, p2, p3] at hzero
    have ht0 : f 0 * ((z 0 - z 1) * ((z 0 - z 2) * (z 0 - z 3)))⁻¹ = - c0 / (z 3 - z 0) := by
      dsimp only [c0]; field_simp [h01, h02, h03, h30]; ring
    have ht1 : f 1 * ((z 1 - z 0) * ((z 1 - z 2) * (z 1 - z 3)))⁻¹ = - c1 / (z 3 - z 1) := by
      dsimp only [c1]; field_simp [h10, h12, h13, h31]; ring
    have ht2 : f 2 * ((z 2 - z 0) * ((z 2 - z 1) * (z 2 - z 3)))⁻¹ = - c2 / (z 3 - z 2) := by
      dsimp only [c2]; field_simp [h20, h21, h23, h32]; ring
    have ht3 : f 3 * ((z 3 - z 0) * ((z 3 - z 1) * (z 3 - z 2)))⁻¹ =
        f 3 / ((z 3 - z 0) * (z 3 - z 1) * (z 3 - z 2)) := by
      rw [div_eq_mul_inv, mul_assoc]
    rw [ht0, ht1, ht2, ht3] at hzero
    have hmul := congrArg (fun u => u * ((z 3 - z 0) * (z 3 - z 1) * (z 3 - z 2))) hzero
    rw [zero_mul] at hmul
    have hmul' : - c0 * ((z 3 - z 1) * (z 3 - z 2)) + - c1 * ((z 3 - z 0) * (z 3 - z 2)) +
        - c2 * ((z 3 - z 0) * (z 3 - z 1)) + f 3 = 0 := by
      rw [← hmul]; field_simp [h30, h31, h32]
    linarith

-- Abstract linear algebra helper: any matrix A : I → J → ℝ (finite I, J) whose linear map
-- mulVec A : (J → ℝ) →ₗ[ℝ] (I → ℝ) has rank k has a k × k submatrix with det ≠ 0!
private lemma exists_inv_submatrix {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (k : ℕ)
    (hrank : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A)) = k) :
    ∃ (rL : Fin k → I) (cT : Fin k → J),
      Function.Injective cT ∧
      Matrix.det (fun r s : Fin k => A (rL r) (cT s)) ≠ 0 := by
  let colVec : J → (I → ℝ) := fun p L => A L p
  have hspan_col : Submodule.span ℝ (Set.range colVec) = LinearMap.range (Matrix.mulVecLin A) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single (M := fun _ => ℝ) p (1 : ℝ), ?_⟩
      ext L
      change ∑ q : J, A L q * Pi.single (M := fun _ => ℝ) p (1 : ℝ) q = colVec p L
      rw [Finset.sum_eq_single p]
      · simp [colVec]
      · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rintro _ ⟨g, rfl⟩
      have hdecomp : Matrix.mulVecLin A g = ∑ p : J, g p • colVec p := by
        ext L
        change ∑ p : J, A L p * g p = (∑ p : J, g p • colVec p) L
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec]
        refine Finset.sum_congr rfl (fun p _ => mul_comm _ _)
      rw [hdecomp]
      exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))
  obtain ⟨sCol, hsCol_sub, hsCol_span, hsCol_li⟩ := exists_linearIndependent ℝ (Set.range colVec)
  have hsCol_fin : sCol.Finite := (Set.finite_range colVec).subset hsCol_sub
  let sColF : Finset (I → ℝ) := hsCol_fin.toFinset
  have hsColF_coe : (sColF : Set (I → ℝ)) = sCol := Set.Finite.coe_toFinset hsCol_fin
  have hsColF_li : LinearIndependent ℝ (fun u : sColF => (u : I → ℝ)) := by
    have hcomp : (fun u : sColF => (u : I → ℝ)) = (fun u : sCol => (u : I → ℝ)) ∘
        (fun u : sColF => ⟨u.1, hsColF_coe ▸ u.2⟩) := rfl
    rw [hcomp]
    exact hsCol_li.comp _ (fun a b h => Subtype.ext (Subtype.mk.inj h))
  have hsCol_card : sColF.card = k := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun u : sColF => (u : I → ℝ)))) =
        Fintype.card sColF := finrank_span_eq_card hsColF_li
    have hrange : Set.range (fun u : sColF => (u : I → ℝ)) = sCol := by
      ext v; simp [← hsColF_coe]
    rw [hrange, hsCol_span, hspan_col, hrank, Fintype.card_coe] at h1
    exact h1.symm
  let eCol := sColF.equivFinOfCardEq hsCol_card
  have hpick_col : ∀ j : Fin k, ∃ p : J, colVec p = (eCol.symm j).1 := by
    intro j
    exact hsCol_sub ((Set.Finite.mem_toFinset hsCol_fin).mp (eCol.symm j).2)
  choose cT hcT using hpick_col
  have hcT_li : LinearIndependent ℝ (fun j : Fin k => colVec (cT j)) := by
    have hcomp : (fun j : Fin k => colVec (cT j)) = (fun u : sColF => (u : I → ℝ)) ∘
        (fun j : Fin k => eCol.symm j) := by
      ext j L; exact congrFun (hcT j) L
    rw [hcomp]
    exact hsColF_li.comp _ eCol.symm.injective
  have hcT_inj : Function.Injective cT := fun j1 j2 h => by
    by_contra hne
    have hdep : colVec (cT j1) - colVec (cT j2) = 0 := by rw [h, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hcT_li
      (fun j => (if j = j1 then (1 : ℝ) else 0) - (if j = j2 then 1 else 0)) (by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hdep) j1
    simp [hne] at h0
  let rowVec : I → (Fin k → ℝ) := fun L s => A L (cT s)
  have hrow_span_top : Submodule.span ℝ (Set.range rowVec) = ⊤ := by
    by_contra hne
    have hlt : Module.finrank ℝ (Submodule.span ℝ (Set.range rowVec)) < k := by
      have h1 := Submodule.finrank_lt hne
      simpa [Module.finrank_pi] using h1
    let Φ : (Fin k → ℝ) →ₗ[ℝ] Module.Dual ℝ (Submodule.span ℝ (Set.range rowVec)) :=
      { toFun := fun g =>
          { toFun := fun w => ∑ s : Fin k, w.1 s * g s
            map_add' := fun w1 w2 => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun r w => by
              simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun s _ => by ring) }
        map_add' := fun g1 g2 => by ext w; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r g => by
          ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => by ring) }
    have hrank_lt : Module.finrank ℝ (Module.Dual ℝ (Submodule.span ℝ (Set.range rowVec))) <
        Module.finrank ℝ (Fin k → ℝ) := by
      rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_fin]; exact hlt
    have hker_nontriv : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
      have := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    obtain ⟨g, hgker, hgne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
    have hlin0 : ∑ s : Fin k, g s • colVec (cT s) = 0 := by
      ext L
      have hLmem : rowVec L ∈ Submodule.span ℝ (Set.range rowVec) := Submodule.subset_span ⟨L, rfl⟩
      have h0 : Φ g ⟨rowVec L, hLmem⟩ = 0 := by rw [LinearMap.mem_ker.mp hgker]; rfl
      simpa [Φ, rowVec, colVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h0
    have hall0 := Fintype.linearIndependent_iff.mp hcT_li g hlin0
    exact hgne (funext hall0)
  obtain ⟨sRow, hsRow_sub, hsRow_span, hsRow_li⟩ := exists_linearIndependent ℝ (Set.range rowVec)
  have hsRow_fin : sRow.Finite := (Set.finite_range rowVec).subset hsRow_sub
  let sRowF : Finset (Fin k → ℝ) := hsRow_fin.toFinset
  have hsRowF_coe : (sRowF : Set (Fin k → ℝ)) = sRow := Set.Finite.coe_toFinset hsRow_fin
  have hsRowF_li : LinearIndependent ℝ (fun u : sRowF => (u : Fin k → ℝ)) := by
    have hcomp : (fun u : sRowF => (u : Fin k → ℝ)) = (fun u : sRow => (u : Fin k → ℝ)) ∘
        (fun u : sRowF => ⟨u.1, hsRowF_coe ▸ u.2⟩) := rfl
    rw [hcomp]
    exact hsRow_li.comp _ (fun a b h => Subtype.ext (Subtype.mk.inj h))
  have hsRow_card : sRowF.card = k := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun u : sRowF => (u : Fin k → ℝ)))) =
        Fintype.card sRowF := finrank_span_eq_card hsRowF_li
    have hrange : Set.range (fun u : sRowF => (u : Fin k → ℝ)) = sRow := by
      ext v; simp [← hsRowF_coe]
    rw [hrange, hsRow_span, hrow_span_top, finrank_top, Module.finrank_pi, Fintype.card_fin,
      Fintype.card_coe] at h1
    exact h1.symm
  let eRow := sRowF.equivFinOfCardEq hsRow_card
  have hpick_row : ∀ r : Fin k, ∃ L : I, rowVec L = (eRow.symm r).1 := by
    intro r
    exact hsRow_sub ((Set.Finite.mem_toFinset hsRow_fin).mp (eRow.symm r).2)
  choose rL hrL using hpick_row
  have hrL_li : LinearIndependent ℝ (fun r : Fin k => rowVec (rL r)) := by
    have hcomp : (fun r : Fin k => rowVec (rL r)) = (fun u : sRowF => (u : Fin k → ℝ)) ∘
        (fun r : Fin k => eRow.symm r) := by
      ext r s; exact congrFun (hrL r) s
    rw [hcomp]
    exact hsRowF_li.comp _ eRow.symm.injective
  have hdet_ne : Matrix.det (fun r s : Fin k => rowVec (rL r) s) ≠ 0 := by
    intro hdet0
    let Msub : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun r s => rowVec (rL r) s)
    have hdetT : Matrix.det Msub.transpose = 0 := by
      rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨w, hw_ne, hw_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hlin0 : ∑ r : Fin k, w r • rowVec (rL r) = 0 := by
      ext s
      have hs := congrFun hw_zero s
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Msub, Matrix.of_apply,
        Pi.zero_apply] at hs
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hs]
      refine Finset.sum_congr rfl (fun r _ => mul_comm _ _)
    exact hw_ne (funext (Fintype.linearIndependent_iff.mp hrL_li w hlin0))
  exact ⟨rL, cT, hcT_inj, hdet_ne⟩

private theorem h1_r20_r3 :
  ∀ (T : Finset ℝ²) (D : ℝ), NonCollinearFor 5 (T : Set ℝ²) →
    (∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
      (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
      D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0) →
    ∃ (x : ℝ² →ₗ[ℝ] ℝ) (k : ℕ) (v : Fin k → Fin 4 → ℝ²) (c : Fin k → ℝ²),
      Set.InjOn x (T : Set ℝ²) ∧ (T.card : ℝ) ≤ k + D ∧
      Function.Injective c ∧ (∀ s, c s ∈ T) ∧
      (∀ r, Function.Injective (v r) ∧ ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        ∀ i, v r i ∈ T ∧ v r i ∈ L) ∧
      Matrix.det (fun r s => ∑ i : Fin 4, if v r i = c s then
        (∏ j ∈ Finset.univ.erase i, (x (v r i) - x (v r j)))⁻¹ else 0) ≠ 0 := by
  intro T D hcap hdim
  -- 1. Pick a linear functional x : ℝ² →ₗ[ℝ] ℝ injective on T
  let Bad : Finset ℝ := (T.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1)).image
    (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := exists_avoiding Bad
  let x : ℝ² →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0 + t * p 1
      map_add' := fun p q => by simp [PiLp.add_apply]; ring
      map_smul' := fun r p => by simp [PiLp.smul_apply]; ring }
  have hx_inj : Set.InjOn x (T : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hne
    change p 0 + t * p 1 = q 0 + t * q 1 at heq
    by_cases hy : p 1 = q 1
    · rw [hy] at heq
      have hx0 : p 0 = q 0 := by linarith
      apply hne; ext i; match i with | 0 => exact hx0 | 1 => exact hy
    · have hmem : (p, q) ∈ T.offDiag.filter (fun pq => pq.1 1 ≠ pq.2 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩, hy⟩
      have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      have ht_eq : -(p 0 - q 0) / (p 1 - q 1) = t := by rw [div_eq_iff hsub]; linarith
      exact ht (ht_eq ▸ Finset.mem_image_of_mem _ hmem)
  -- 2. Enumerate the finite set of 4-point lines of T, and pick an enumeration vL : Fin 4 → ℝ² for each
  have hline_card4 : ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), (T.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hcoe : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p; simp [and_comm]
    rw [← Set.ncard_coe_finset, hcoe, hL.2]
  have hlines_fin : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
    refine ((T.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet).subset ?_
    intro L hL
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hL.1
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q),
      Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)
  let Lfin : Finset (AffineSubspace ℝ ℝ²) := hlines_fin.toFinset
  have hv_ex : ∀ L ∈ Lfin, ∃ f : Fin 4 → ℝ², Function.Injective f ∧
      (∀ i, f i ∈ T ∧ f i ∈ L) ∧ (∀ p ∈ T, p ∈ L → ∃ i, f i = p) := by
    intro L hL
    have hLmem := (Set.Finite.mem_toFinset hlines_fin).mp hL
    let S_L := T.filter (fun p => p ∈ L)
    have hSL_card : S_L.card = 4 := hline_card4 L hLmem
    let e := S_L.equivFinOfCardEq hSL_card
    refine ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_, fun p hp hpL => ?_⟩
    · exact Finset.mem_filter.mp (e.symm i).2
    · let q : S_L := ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
      exact ⟨e q, by simp [q]⟩
  choose vL hvL_inj hvL_mem hvL_surj using hv_ex
  -- 3. Define the linear map M = Matrix.mulVecLin entry
  let entry : Lfin → T → ℝ := fun L p =>
    ∑ i : Fin 4, if vL L.1 L.2 i = p.1 then
      (∏ j ∈ Finset.univ.erase i, (x (vL L.1 L.2 i) - x (vL L.1 L.2 j)))⁻¹ else 0
  let M : (T → ℝ) →ₗ[ℝ] (Lfin → ℝ) := Matrix.mulVecLin entry
  -- Key lemma: if g ∈ LinearMap.ker M, then g extends to a function on ℝ² restricting to a deg ≤ 2 poly on every L ∈ linesWithPointsFor 4 T!
  have hker_poly : ∀ g : T → ℝ, M g = 0 →
      ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → (if h : p ∈ T then g ⟨p, h⟩ else 0) = MvPolynomial.eval (fun i => p i) Q := by
    intro g hg L hL
    have hLfin : L ∈ Lfin := (Set.Finite.mem_toFinset hlines_fin).mpr hL
    have hrow : ∑ p : T, entry ⟨L, hLfin⟩ p * g p = 0 := congrFun hg ⟨L, hLfin⟩
    have hsum4 : ∑ i : Fin 4, g ⟨vL L hLfin i, (hvL_mem L hLfin i).1⟩ *
        (∏ j ∈ Finset.univ.erase i, (x (vL L hLfin i) - x (vL L hLfin j)))⁻¹ = 0 := by
      have heq : ∑ p : T, entry ⟨L, hLfin⟩ p * g p =
          ∑ i : Fin 4, g ⟨vL L hLfin i, (hvL_mem L hLfin i).1⟩ *
            (∏ j ∈ Finset.univ.erase i, (x (vL L hLfin i) - x (vL L hLfin j)))⁻¹ := by
        simp only [entry, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        let p0 : T := ⟨vL L hLfin i, (hvL_mem L hLfin i).1⟩
        rw [Finset.sum_eq_single p0]
        · simp [p0, mul_comm]
        · intro p _ hpne
          have hne : vL L hLfin i ≠ p.1 := fun h => hpne (Subtype.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← heq, hrow]
    have hz_inj : Function.Injective (fun i : Fin 4 => x (vL L hLfin i)) := fun i j hij =>
      hvL_inj L hLfin (hx_inj (hvL_mem L hLfin i).1 (hvL_mem L hLfin j).1 hij)
    obtain ⟨a0, a1, a2, hquad⟩ := exists_quad_of_divdiff_zero
      (fun i => x (vL L hLfin i)) (fun i => g ⟨vL L hLfin i, (hvL_mem L hLfin i).1⟩) hz_inj hsum4
    let lin : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 + MvPolynomial.C t * MvPolynomial.X 1
    let Q : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C a0 + MvPolynomial.C a1 * lin + MvPolynomial.C a2 * lin ^ 2
    have hlin_deg : lin.totalDegree ≤ 1 := by
      dsimp only [lin]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X _).le
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X _).le
    have hQ_deg : Q.totalDegree ≤ 2 := by
      dsimp only [Q]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]; omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (by omega)
    refine ⟨Q, hQ_deg, fun p hp hpL => ?_⟩
    rw [dif_pos hp]
    obtain ⟨i, hi⟩ := hvL_surj L hLfin p hp hpL
    have hg_eq : g ⟨p, hp⟩ = g ⟨vL L hLfin i, (hvL_mem L hLfin i).1⟩ := by
      congr 1; exact Subtype.ext hi.symm
    rw [hg_eq, hquad i]
    have hx_eval : MvPolynomial.eval (fun j => p j) lin = x (vL L hLfin i) := by
      rw [hi]; simp [lin, x]
    simp only [Q, map_add, map_mul, map_pow, MvPolynomial.eval_C, hx_eval]
  -- 4. Bound finrank (ker M) ≤ D using hdim!
  have hker_le : (Module.finrank ℝ (LinearMap.ker M) : ℝ) ≤ D := by
    by_contra hgt
    push Not at hgt
    set m := Module.finrank ℝ (LinearMap.ker M)
    let b := Module.finBasis ℝ (LinearMap.ker M)
    let F : Fin m → ℝ² → ℝ := fun j p => if h : p ∈ T then (b j).1 ⟨p, h⟩ else 0
    have hFpoly : ∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q := by
      intro j L hL
      exact hker_poly (b j).1 (b j).2 L hL
    obtain ⟨a, ha_ne, ha_zero⟩ := hdim m F hFpoly hgt
    have hlin_zero : ∑ j : Fin m, a j • b j = 0 := by
      apply Subtype.ext
      ext p
      have h1 := ha_zero p.1 p.2
      simp only [F, dif_pos p.2] at h1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    have hall0 : ∀ j : Fin m, a j = 0 := by
      have hli := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      exact hli a hlin_zero
    exact ha_ne (funext hall0)
  -- 5. By Rank-Nullity: finrank (range M) + finrank (ker M) = |T|, so |T| ≤ finrank (range M) + D!
  set k := Module.finrank ℝ (LinearMap.range M)
  have hrn : k + Module.finrank ℝ (LinearMap.ker M) = T.card := by
    have h1 := LinearMap.finrank_range_add_finrank_ker M
    have h2 : Module.finrank ℝ (T → ℝ) = T.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    omega
  have hT_le_kD : (T.card : ℝ) ≤ (k : ℝ) + D := by
    have hrnR : (k : ℝ) + (Module.finrank ℝ (LinearMap.ker M) : ℝ) = (T.card : ℝ) := by
      exact_mod_cast hrn
    linarith
  -- 6. Extract a k × k invertible submatrix of `entry` via `exists_inv_submatrix`!
  obtain ⟨rL, cT, hcT_inj, hdet_ne⟩ := exists_inv_submatrix entry k rfl
  refine ⟨x, k, fun r => vL (rL r).1 (rL r).2, fun s => (cT s).1, hx_inj, hT_le_kD,
    fun s1 s2 h => hcT_inj (Subtype.ext h), fun s => (cT s).2, fun r => ?_, hdet_ne⟩
  exact ⟨hvL_inj (rL r).1 (rL r).2, (rL r).1, (Set.Finite.mem_toFinset hlines_fin).mp (rL r).2,
    hvL_mem (rL r).1 (rL r).2⟩


end OMA.P_Erdos101_erdos_101_R20_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3.H1 :=
  OMA.P_Erdos101_erdos_101_R20_H2_R3_H1.h1_r20_r3
