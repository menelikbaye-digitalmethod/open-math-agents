import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2
import Mathlib

/-!
# Projective Change of Chart at an Anchor-Free Baseline (`R3.H2.R6.H2.R2.H2`)

Given a 5-free finite planar set `T` with anchor set `B ⊆ T` avoiding a four-point baseline
`L ∈ linesWithPointsFor 4 T` containing distinct poles `p, q ∈ T ∩ L`, we pick affine
coordinates `(x, y)` sending `p ↦ (0, 0)`, `q ↦ (1, 0)`, and `L = {y = 0}`, and apply the
projective chart `φ(z) = (x(z) / y(z), (x(z) - 1) / y(z))` on `T' = T \ L`.
This chart is an incidence-preserving bijection on `ℝ² \ L` that sends pencils through `p` and `q`
to vertical and horizontal fibers of size at most `3` (and exact size `3` for rich pencil lines).
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2.H2 := by
  intro T B L p q R hno5 hBT hLR hBL hpT hqT hpL hqL hpq hgen G hGR hGavoid hGcells
  let e1 : ℝ² := q - p
  let e2 : ℝ² := WithLp.toLp 2 ![-(e1.ofLp 1), e1.ofLp 0]
  let Δ : ℝ := e1.ofLp 0 ^ 2 + e1.ofLp 1 ^ 2
  have hΔ : 0 < Δ := by
    have he1 : e1 ≠ 0 := sub_ne_zero.mpr hpq.symm
    have hnot : ¬ (e1.ofLp 0 = 0 ∧ e1.ofLp 1 = 0) := by
      rintro ⟨h0, h1⟩
      apply he1
      ext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    by_cases h0 : e1.ofLp 0 = 0
    · have h1 : e1.ofLp 1 ≠ 0 := fun h1 => hnot ⟨h0, h1⟩
      dsimp [Δ]; nlinarith [sq_pos_of_ne_zero h1]
    · dsimp [Δ]; nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (e1.ofLp 1)]
  let xc (z : ℝ²) : ℝ :=
    ((z.ofLp 0 - p.ofLp 0) * e1.ofLp 0 + (z.ofLp 1 - p.ofLp 1) * e1.ofLp 1) / Δ
  let yc (z : ℝ²) : ℝ :=
    (-(z.ofLp 0 - p.ofLp 0) * e1.ofLp 1 + (z.ofLp 1 - p.ofLp 1) * e1.ofLp 0) / Δ
  have hrecon : ∀ z : ℝ², z = p + xc z • e1 + yc z • e2 := by
    intro z
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xc, yc, e2,
        Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      field_simp [hΔ.ne']
      dsimp [Δ]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, xc, yc, e2,
        Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hΔ.ne']
      dsimp [Δ]; ring
  have hlin_x : ∀ (a b : ℝ²) (t : ℝ),
      xc (AffineMap.lineMap a b t) = (1 - t) * xc a + t * xc b := by
    intro a b t
    rw [AffineMap.lineMap_apply_module']
    simp only [xc, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔ.ne']; ring
  have hlin_y : ∀ (a b : ℝ²) (t : ℝ),
      yc (AffineMap.lineMap a b t) = (1 - t) * yc a + t * yc b := by
    intro a b t
    rw [AffineMap.lineMap_apply_module']
    simp only [yc, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔ.ne']; ring
  have hxp : xc p = 0 := by simp [xc]
  have hyp : yc p = 0 := by simp [yc]
  have hxq : xc q = 1 := by
    simp only [xc, e1, PiLp.sub_apply]
    have hΔ' : (q.ofLp 0 - p.ofLp 0) ^ 2 + (q.ofLp 1 - p.ofLp 1) ^ 2 ≠ 0 := by
      simpa [Δ, e1, PiLp.sub_apply] using hΔ.ne'
    dsimp [Δ, e1]; field_simp [hΔ']
  have hyq : yc q = 0 := by
    simp only [yc, e1, PiLp.sub_apply]
    field_simp [hΔ.ne']; ring
  have hL_eq : L = line[ℝ, p, q] := by
    obtain ⟨a0, _, b0, _, _, hL0⟩ := hLR.1
    rw [← hL0] at hpL hqL ⊢
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm
  have hmemL_iff : ∀ z : ℝ², z ∈ L ↔ yc z = 0 := by
    intro z
    rw [hL_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      rw [hlin_y, hyp, hyq]; ring
    · intro hy
      refine ⟨xc z, ?_⟩
      have hz := hrecon z
      rw [hy, zero_smul, add_zero] at hz
      calc
        AffineMap.lineMap p q (xc z) = p + xc z • e1 := by
          rw [AffineMap.lineMap_apply_module']
          dsimp [e1]
          ext i
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        _ = z := hz.symm
  let φ (z : ℝ²) : ℝ² := WithLp.toLp 2 ![xc z / yc z, (xc z - 1) / yc z]
  let ψ (w : ℝ²) : ℝ² :=
    p + (w.ofLp 0 / (w.ofLp 0 - w.ofLp 1)) • e1 + (1 / (w.ofLp 0 - w.ofLp 1)) • e2
  have hφ0 : ∀ z : ℝ², (φ z).ofLp 0 = xc z / yc z := fun _ => rfl
  have hφ1 : ∀ z : ℝ², (φ z).ofLp 1 = (xc z - 1) / yc z := fun _ => rfl
  have hψφ : ∀ {z : ℝ²}, z ∉ L → ψ (φ z) = z := by
    intro z hz
    have hy : yc z ≠ 0 := fun h => hz ((hmemL_iff z).mpr h)
    have hdiff : (φ z).ofLp 0 - (φ z).ofLp 1 = 1 / yc z := by
      rw [hφ0, hφ1]; field_simp [hy]; ring
    have hdiff_ne : (φ z).ofLp 0 - (φ z).ofLp 1 ≠ 0 := by
      rw [hdiff]; exact one_div_ne_zero hy
    have h1 : (φ z).ofLp 0 / ((φ z).ofLp 0 - (φ z).ofLp 1) = xc z := by
      rw [hdiff, hφ0]; field_simp [hy]
    have h2 : 1 / ((φ z).ofLp 0 - (φ z).ofLp 1) = yc z := by
      rw [hdiff]; field_simp [hy]
    dsimp [ψ]
    rw [h1, h2]
    exact (hrecon z).symm
  have hφ_inj : ∀ {z1 z2 : ℝ²}, z1 ∉ L → z2 ∉ L → φ z1 = φ z2 → z1 = z2 := by
    intro z1 z2 h1 h2 heq
    rw [← hψφ h1, ← hψφ h2, heq]
  have hmem_line_iff : ∀ {a b z : ℝ²}, a ∉ L → b ∉ L → z ∉ L →
      (z ∈ line[ℝ, a, b] ↔ φ z ∈ line[ℝ, φ a, φ b]) := by
    intro a b z ha hb hz
    have hya : yc a ≠ 0 := fun h => ha ((hmemL_iff a).mpr h)
    have hyb : yc b ≠ 0 := fun h => hb ((hmemL_iff b).mpr h)
    have hyz : yc z ≠ 0 := fun h => hz ((hmemL_iff z).mpr h)
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      have hyl : yc (AffineMap.lineMap a b t) ≠ 0 := hyz
      have hly := hlin_y a b t
      have hlx := hlin_x a b t
      refine ⟨t * yc b / yc (AffineMap.lineMap a b t), ?_⟩
      rw [AffineMap.lineMap_apply_module']
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change t * yc b / yc (AffineMap.lineMap a b t) * (xc b / yc b - xc a / yc a) +
          xc a / yc a = xc (AffineMap.lineMap a b t) / yc (AffineMap.lineMap a b t)
        rw [hlx, hly]
        have hly' : (1 - t) * yc a + t * yc b ≠ 0 := hly ▸ hyl
        field_simp [hya, hyb, hly']; ring
      · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change t * yc b / yc (AffineMap.lineMap a b t) *
          ((xc b - 1) / yc b - (xc a - 1) / yc a) + (xc a - 1) / yc a =
          (xc (AffineMap.lineMap a b t) - 1) / yc (AffineMap.lineMap a b t)
        rw [hlx, hly]
        have hly' : (1 - t) * yc a + t * yc b ≠ 0 := hly ▸ hyl
        field_simp [hya, hyb, hly']; ring
    · rintro ⟨s, hs⟩
      rw [AffineMap.lineMap_apply_module'] at hs
      have hs0 : (1 - s) * (xc a / yc a) + s * (xc b / yc b) = xc z / yc z := by
        have h := congrArg (fun w : ℝ² => w.ofLp 0) hs
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hφ0] at h
        linarith
      have hs1 : (1 - s) * ((xc a - 1) / yc a) + s * ((xc b - 1) / yc b) = (xc z - 1) / yc z := by
        have h := congrArg (fun w : ℝ² => w.ofLp 1) hs
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hφ1] at h
        linarith
      have hinv : (1 - s) / yc a + s / yc b = 1 / yc z := by
        have hsub : ((1 - s) * (xc a / yc a) + s * (xc b / yc b)) -
            ((1 - s) * ((xc a - 1) / yc a) + s * ((xc b - 1) / yc b)) =
            xc z / yc z - (xc z - 1) / yc z := by rw [hs0, hs1]
        field_simp [hya, hyb, hyz] at hsub ⊢
        linarith
      refine ⟨s * yc z / yc b, ?_⟩
      have h1mt : 1 - s * yc z / yc b = (1 - s) * yc z / yc a := by
        field_simp [hya, hyb, hyz] at hinv ⊢
        linarith
      have hx_eq : xc (AffineMap.lineMap a b (s * yc z / yc b)) = xc z := by
        rw [hlin_x, h1mt]
        field_simp [hya, hyb, hyz] at hs0 ⊢
        linarith
      have hy_eq : yc (AffineMap.lineMap a b (s * yc z / yc b)) = yc z := by
        rw [hlin_y, h1mt]
        field_simp [hya, hyb, hyz] at hinv ⊢
        linarith
      rw [hrecon (AffineMap.lineMap a b (s * yc z / yc b)), hx_eq, hy_eq, ← hrecon z]
  have hfiber0 : ∀ {z1 z2 : ℝ²}, z1 ∉ L → z2 ∉ L →
      ((φ z1).ofLp 0 = (φ z2).ofLp 0 ↔ z2 ∈ line[ℝ, p, z1]) := by
    intro z1 z2 h1 h2
    have hy1 : yc z1 ≠ 0 := fun h => h1 ((hmemL_iff z1).mpr h)
    have hy2 : yc z2 ≠ 0 := fun h => h2 ((hmemL_iff z2).mpr h)
    rw [hφ0, hφ0, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · intro heq
      refine ⟨yc z2 / yc z1, ?_⟩
      have hx_eq : xc (AffineMap.lineMap p z1 (yc z2 / yc z1)) = xc z2 := by
        rw [hlin_x, hxp]; field_simp [hy1, hy2] at heq ⊢; linarith
      have hy_eq : yc (AffineMap.lineMap p z1 (yc z2 / yc z1)) = yc z2 := by
        rw [hlin_y, hyp]; field_simp [hy1]; ring
      rw [hrecon (AffineMap.lineMap p z1 (yc z2 / yc z1)), hx_eq, hy_eq, ← hrecon z2]
    · rintro ⟨t, rfl⟩
      have hly := hlin_y p z1 t
      have hlx := hlin_x p z1 t
      rw [hyp] at hly
      rw [hxp] at hlx
      have ht : t ≠ 0 := by
        intro ht0
        apply hy2
        rw [hly, ht0]; ring
      rw [hlx, hly]
      field_simp [hy1, ht]; ring
  have hfiber1 : ∀ {z1 z2 : ℝ²}, z1 ∉ L → z2 ∉ L →
      ((φ z1).ofLp 1 = (φ z2).ofLp 1 ↔ z2 ∈ line[ℝ, q, z1]) := by
    intro z1 z2 h1 h2
    have hy1 : yc z1 ≠ 0 := fun h => h1 ((hmemL_iff z1).mpr h)
    have hy2 : yc z2 ≠ 0 := fun h => h2 ((hmemL_iff z2).mpr h)
    rw [hφ1, hφ1, mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · intro heq
      refine ⟨yc z2 / yc z1, ?_⟩
      have hx_eq : xc (AffineMap.lineMap q z1 (yc z2 / yc z1)) = xc z2 := by
        rw [hlin_x, hxq]; field_simp [hy1, hy2] at heq ⊢; linarith
      have hy_eq : yc (AffineMap.lineMap q z1 (yc z2 / yc z1)) = yc z2 := by
        rw [hlin_y, hyq]; field_simp [hy1]; ring
      rw [hrecon (AffineMap.lineMap q z1 (yc z2 / yc z1)), hx_eq, hy_eq, ← hrecon z2]
    · rintro ⟨t, rfl⟩
      have hly := hlin_y q z1 t
      have hlx := hlin_x q z1 t
      rw [hyq] at hly
      rw [hxq] at hlx
      have ht : t ≠ 0 := by
        intro ht0
        apply hy2
        rw [hly, ht0]; ring
      rw [hlx, hly]
      field_simp [hy1, ht]; ring
  have hL_inter_p : ∀ {z1 w : ℝ²}, z1 ∉ L → w ∈ L → w ∈ line[ℝ, p, z1] → w = p := by
    intro z1 w h1 hwL hwl
    have hy1 : yc z1 ≠ 0 := fun h => h1 ((hmemL_iff z1).mpr h)
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hwl
    have hy0 : yc (AffineMap.lineMap p z1 t) = 0 := (hmemL_iff _).mp hwL
    rw [hlin_y, hyp] at hy0
    have ht0 : t = 0 := by
      have : t * yc z1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hy1
    rw [ht0, AffineMap.lineMap_apply_zero]
  have hL_inter_q : ∀ {z1 w : ℝ²}, z1 ∉ L → w ∈ L → w ∈ line[ℝ, q, z1] → w = q := by
    intro z1 w h1 hwL hwl
    have hy1 : yc z1 ≠ 0 := fun h => h1 ((hmemL_iff z1).mpr h)
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hwl
    have hy0 : yc (AffineMap.lineMap q z1 t) = 0 := (hmemL_iff _).mp hwL
    rw [hlin_y, hyq] at hy0
    have ht0 : t = 0 := by
      have : t * yc z1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hy1
    rw [ht0, AffineMap.lineMap_apply_zero]
  have hfour_card : ∀ (U : Finset ℝ²) (M : AffineSubspace ℝ ℝ²),
      M ∈ linesWithPointsFor 4 (U : Set ℝ²) → (U.filter (fun x => x ∈ M)).card = 4 := by
    intro U M hM
    have heq : (↑(U.filter (fun x => x ∈ M)) : Set ℝ²) = (M : Set ℝ²) ∩ (U : Set ℝ²) := by
      ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, heq]
    exact hM.2
  have hline_cap : ∀ (a b : ℝ²), (T.filter (fun x => x ∈ line[ℝ, a, b])).card ≤ 4 := by
    intro a b
    by_contra hgt
    have h5 : 5 ≤ (T.filter (fun x => x ∈ line[ℝ, a, b])).card := by omega
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq h5
    have hCT : (C : Set ℝ²) ⊆ (T : Set ℝ²) :=
      Finset.coe_subset.mpr (hCsub.trans (Finset.filter_subset _ _))
    have hCcol : Collinear ℝ (C : Set ℝ²) := by
      apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      refine ⟨a, b - a, ?_⟩
      intro x hx
      have hxM : x ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hCsub (Finset.mem_coe.mp hx))).2
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxM
      exact ⟨r, by rw [AffineMap.lineMap_apply]; rfl⟩
    exact hno5 (C : Set ℝ²) hCT C.finite_toSet (by rw [Set.ncard_coe_finset, hCcard]) hCcol
  let T' : Finset ℝ² := T.filter (fun z => z ∉ L)
  let S : Finset ℝ² := T'.image φ
  let A : Finset ℝ² := B.image φ
  have hScard_eq : S.card = T'.card :=
    Finset.card_image_of_injOn fun z1 h1 z2 h2 heq =>
      hφ_inj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq
  have hScard : S.card + 4 = T.card := by
    rw [hScard_eq]
    have hL4 : (T.filter (fun z => z ∈ L)).card = 4 := hfour_card T L hLR
    have hsplit : T'.card + (T.filter (fun z => z ∈ L)).card = T.card := by
      have hdisj : Disjoint T' (T.filter (fun z => z ∈ L)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hunion : T' ∪ T.filter (fun z => z ∈ L) = T := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter, T']; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hAcard : A.card = B.card :=
    Finset.card_image_of_injOn fun b1 h1 b2 h2 heq => hφ_inj (hBL b1 h1) (hBL b2 h2) heq
  have hBT' : B ⊆ T' := fun b hb => Finset.mem_filter.mpr ⟨hBT hb, hBL b hb⟩
  have hAS : A ⊆ S := Finset.image_subset_image hBT'
  have hmemS : ∀ {w : ℝ²}, w ∈ S → ∃ z ∈ T, z ∉ L ∧ φ z = w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2, rfl⟩
  have hSno5 : NonCollinearFor 5 (S : Set ℝ²) := by
    intro C hCS hCfin hCcard hCcol
    have hCne2 : 2 ≤ C.ncard := by omega
    have hCne1 : 1 < C.ncard := by omega
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := Set.one_lt_ncard hCfin |>.mp hCne1
    obtain ⟨p0, dir, hdir⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hCcol
    obtain ⟨r1, hr1⟩ := hdir w1 hw1
    obtain ⟨r2, hr2⟩ := hdir w2 hw2
    have hr12 : r1 ≠ r2 := by
      intro h; apply hw12; rw [hr1, hr2, h]
    have hCline : ∀ w ∈ C, w ∈ line[ℝ, w1, w2] := by
      intro w hw
      obtain ⟨r, hr⟩ := hdir w hw
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(r - r1) / (r2 - r1), ?_⟩
      rw [AffineMap.lineMap_apply_module', hr1, hr2, hr]
      have hne : r2 - r1 ≠ 0 := sub_ne_zero.mpr hr12.symm
      ext i
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hne]; ring
    obtain ⟨z1, hz1T, hz1L, rfl⟩ := hmemS (hCS hw1)
    obtain ⟨z2, hz2T, hz2L, rfl⟩ := hmemS (hCS hw2)
    let C0 : Set ℝ² := ψ '' C
    have hC0sub : C0 ⊆ (T : Set ℝ²) := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hzT, hzL, rfl⟩ := hmemS (hCS hw)
      rw [hψφ hzL]; exact hzT
    have hψ_inj : C.InjOn ψ := by
      intro u hu v hv huv
      obtain ⟨zu, _, hzuL, rfl⟩ := hmemS (hCS hu)
      obtain ⟨zv, _, hzvL, rfl⟩ := hmemS (hCS hv)
      rw [hψφ hzuL, hψφ hzvL] at huv
      rw [huv]
    have hC0card : C0.ncard = 5 := by
      rw [hψ_inj.ncard_image, hCcard]
    have hC0col : Collinear ℝ C0 := by
      apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
      refine ⟨z1, z2 - z1, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, _, hzL, rfl⟩ := hmemS (hCS hw)
      rw [hψφ hzL]
      have hzl : z ∈ line[ℝ, z1, z2] := (hmem_line_iff hz1L hz2L hzL).mpr (hCline (φ z) hw)
      obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hzl
      exact ⟨r, by rw [AffineMap.lineMap_apply]; rfl⟩
    exact hno5 C0 hC0sub (hCfin.image ψ) hC0card hC0col
  have hSgen : ∀ z ∈ S, z ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ z ∈ line[ℝ, a, b] ∧ z ∈ line[ℝ, c, d] := by
    intro w hw
    obtain ⟨z, hzT, hzL, rfl⟩ := hmemS hw
    rcases hgen z hzT with hzB | ⟨a, haB, b, hbB, c, hcB, d, hdB, hab, hcd, hneL, hzab, hzcd⟩
    · exact Or.inl (Finset.mem_image_of_mem φ hzB)
    · right
      refine ⟨φ a, Finset.mem_image_of_mem φ haB, φ b, Finset.mem_image_of_mem φ hbB,
        φ c, Finset.mem_image_of_mem φ hcB, φ d, Finset.mem_image_of_mem φ hdB,
        fun h => hab (hφ_inj (hBL a haB) (hBL b hbB) h),
        fun h => hcd (hφ_inj (hBL c hcB) (hBL d hdB) h), ?_,
        (hmem_line_iff (hBL a haB) (hBL b hbB) hzL).mp hzab,
        (hmem_line_iff (hBL c hcB) (hBL d hdB) hzL).mp hzcd⟩
      intro heqL
      apply hneL
      have hc_in : c ∈ line[ℝ, a, b] :=
        (hmem_line_iff (hBL a haB) (hBL b hbB) (hBL c hcB)).mpr
          (heqL ▸ left_mem_affineSpan_pair ℝ (φ c) (φ d))
      have hd_in : d ∈ line[ℝ, a, b] :=
        (hmem_line_iff (hBL a haB) (hBL b hbB) (hBL d hdB)).mpr
          (heqL ▸ right_mem_affineSpan_pair ℝ (φ c) (φ d))
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hc_in hd_in hcd).symm
  have hfiber_card0 : ∀ {z1 : ℝ²}, z1 ∈ T' →
      (S.filter (fun y => y.ofLp 0 = (φ z1).ofLp 0)).card + 1 =
        (T.filter (fun z => z ∈ line[ℝ, p, z1])).card := by
    intro z1 hz1
    have hz1L : z1 ∉ L := (Finset.mem_filter.mp hz1).2
    have h1 : S.filter (fun y => y.ofLp 0 = (φ z1).ofLp 0) =
        (T'.filter (fun z => z ∈ line[ℝ, p, z1])).image φ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hwS, hw0⟩
        obtain ⟨z, hzT, hzL, rfl⟩ := hmemS hwS
        exact ⟨z, ⟨Finset.mem_filter.mpr ⟨hzT, hzL⟩, (hfiber0 hz1L hzL).mp hw0.symm⟩, rfl⟩
      · rintro ⟨z, ⟨hzT', hzl⟩, rfl⟩
        have hzL := (Finset.mem_filter.mp hzT').2
        exact ⟨Finset.mem_image_of_mem φ hzT', ((hfiber0 hz1L hzL).mpr hzl).symm⟩
    have h2 : (S.filter (fun y => y.ofLp 0 = (φ z1).ofLp 0)).card =
        (T'.filter (fun z => z ∈ line[ℝ, p, z1])).card := by
      rw [h1]
      exact Finset.card_image_of_injOn fun a ha b hb heq =>
        hφ_inj (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2 heq
    have h3 : T.filter (fun z => z ∈ line[ℝ, p, z1]) =
        insert p (T'.filter (fun z => z ∈ line[ℝ, p, z1])) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, T']
      constructor
      · rintro ⟨hzT, hzl⟩
        by_cases hzL : z ∈ L
        · exact Or.inl (hL_inter_p hz1L hzL hzl)
        · exact Or.inr ⟨⟨hzT, hzL⟩, hzl⟩
      · rintro (hzp | ⟨⟨hzT, _⟩, hzl⟩)
        · rw [hzp]; exact ⟨hpT, left_mem_affineSpan_pair ℝ p z1⟩
        · exact ⟨hzT, hzl⟩
    have hp_not : p ∉ T'.filter (fun z => z ∈ line[ℝ, p, z1]) := by
      simp [T', hpL]
    rw [h2, h3, Finset.card_insert_of_notMem hp_not]
  have hfiber_card1 : ∀ {z1 : ℝ²}, z1 ∈ T' →
      (S.filter (fun y => y.ofLp 1 = (φ z1).ofLp 1)).card + 1 =
        (T.filter (fun z => z ∈ line[ℝ, q, z1])).card := by
    intro z1 hz1
    have hz1L : z1 ∉ L := (Finset.mem_filter.mp hz1).2
    have h1 : S.filter (fun y => y.ofLp 1 = (φ z1).ofLp 1) =
        (T'.filter (fun z => z ∈ line[ℝ, q, z1])).image φ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hwS, hw1⟩
        obtain ⟨z, hzT, hzL, rfl⟩ := hmemS hwS
        exact ⟨z, ⟨Finset.mem_filter.mpr ⟨hzT, hzL⟩, (hfiber1 hz1L hzL).mp hw1.symm⟩, rfl⟩
      · rintro ⟨z, ⟨hzT', hzl⟩, rfl⟩
        have hzL := (Finset.mem_filter.mp hzT').2
        exact ⟨Finset.mem_image_of_mem φ hzT', ((hfiber1 hz1L hzL).mpr hzl).symm⟩
    have h2 : (S.filter (fun y => y.ofLp 1 = (φ z1).ofLp 1)).card =
        (T'.filter (fun z => z ∈ line[ℝ, q, z1])).card := by
      rw [h1]
      exact Finset.card_image_of_injOn fun a ha b hb heq =>
        hφ_inj (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2 heq
    have h3 : T.filter (fun z => z ∈ line[ℝ, q, z1]) =
        insert q (T'.filter (fun z => z ∈ line[ℝ, q, z1])) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert, T']
      constructor
      · rintro ⟨hzT, hzl⟩
        by_cases hzL : z ∈ L
        · exact Or.inl (hL_inter_q hz1L hzL hzl)
        · exact Or.inr ⟨⟨hzT, hzL⟩, hzl⟩
      · rintro (hzq | ⟨⟨hzT, _⟩, hzl⟩)
        · rw [hzq]; exact ⟨hqT, left_mem_affineSpan_pair ℝ q z1⟩
        · exact ⟨hzT, hzl⟩
    have hq_not : q ∉ T'.filter (fun z => z ∈ line[ℝ, q, z1]) := by
      simp [T', hqL]
    rw [h2, h3, Finset.card_insert_of_notMem hq_not]
  have hfibers : ∀ (i : Fin 2) (t : ℝ), (S.filter (fun x => x.ofLp i = t)).card ≤ 3 := by
    intro i t
    by_cases hne : (S.filter (fun x => x.ofLp i = t)).Nonempty
    · obtain ⟨w, hw⟩ := hne
      obtain ⟨hwS, hwt⟩ := Finset.mem_filter.mp hw
      obtain ⟨z1, hz1T, hz1L, rfl⟩ := hmemS hwS
      have hz1' : z1 ∈ T' := Finset.mem_filter.mpr ⟨hz1T, hz1L⟩
      rw [← hwt]
      fin_cases i
      · change (S.filter (fun x => x.ofLp 0 = (φ z1).ofLp 0)).card ≤ 3
        have hle := hline_cap p z1
        have heq := hfiber_card0 hz1'
        omega
      · change (S.filter (fun x => x.ofLp 1 = (φ z1).ofLp 1)).card ≤ 3
        have hle := hline_cap q z1
        have heq := hfiber_card1 hz1'
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  let mapLine (M : AffineSubspace ℝ ℝ²) : AffineSubspace ℝ ℝ² :=
    if h : ∃ a ∈ T', ∃ b ∈ T', a ≠ b ∧ M = line[ℝ, a, b] then
      line[ℝ, φ h.choose, φ h.choose_spec.2.choose]
    else ⊥
  have hG_rep : ∀ {M : AffineSubspace ℝ ℝ²}, M ∈ G →
      ∃ a ∈ T', ∃ b ∈ T', a ≠ b ∧ M = line[ℝ, a, b] := by
    intro M hMG
    obtain ⟨a, haT, b, hbT, hab, hMeq⟩ := (hGR hMG).1
    have haL : a ∉ L := fun haL =>
      hGavoid M hMG a haT haL (hMeq ▸ left_mem_affineSpan_pair ℝ a b)
    have hbL : b ∉ L := fun hbL =>
      hGavoid M hMG b hbT hbL (hMeq ▸ right_mem_affineSpan_pair ℝ a b)
    exact ⟨a, Finset.mem_filter.mpr ⟨haT, haL⟩, b, Finset.mem_filter.mpr ⟨hbT, hbL⟩, hab, hMeq.symm⟩
  have hmapLine_iff : ∀ {M : AffineSubspace ℝ ℝ²}, M ∈ G → ∀ {z : ℝ²}, z ∉ L →
      (z ∈ M ↔ φ z ∈ mapLine M) := by
    intro M hMG z hzL
    have hex := hG_rep hMG
    dsimp [mapLine]
    rw [dif_pos hex]
    have ha' := hex.choose_spec.1
    have hb' := hex.choose_spec.2.choose_spec.1
    have hMeq := hex.choose_spec.2.choose_spec.2.2
    exact (Iff.of_eq (congrArg (fun X : AffineSubspace ℝ ℝ² => z ∈ X) hMeq)).trans
      (hmem_line_iff (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 hzL)
  let J : Finset (AffineSubspace ℝ ℝ²) := G.image mapLine
  have hJcard : J.card = G.card := by
    apply Finset.card_image_of_injOn
    intro M1 hM1 M2 hM2 heq
    obtain ⟨a, ha', b, hb', hab, hM1eq⟩ := hG_rep hM1
    have haL := (Finset.mem_filter.mp ha').2
    have hbL := (Finset.mem_filter.mp hb').2
    have haM1 : a ∈ M1 := hM1eq ▸ left_mem_affineSpan_pair ℝ a b
    have hbM1 : b ∈ M1 := hM1eq ▸ right_mem_affineSpan_pair ℝ a b
    have haM2 : a ∈ M2 := (hmapLine_iff hM2 haL).mpr (heq ▸ (hmapLine_iff hM1 haL).mp haM1)
    have hbM2 : b ∈ M2 := (hmapLine_iff hM2 hbL).mpr (heq ▸ (hmapLine_iff hM1 hbL).mp hbM1)
    obtain ⟨c, _, d, _, _, hM2eq⟩ := (hGR hM2).1
    rw [hM1eq, ← hM2eq]
    rw [← hM2eq] at haM2 hbM2
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne haM2 hbM2 hab
  have hJrich : (↑J : Set (AffineSubspace ℝ ℝ²)) ⊆ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro M' hM'
    obtain ⟨M, hMG, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hM')
    have hex := hG_rep hMG
    have hdet : mapLine M ∈ {affineSpan ℝ {u, v} | (u ∈ (S : Set ℝ²)) (v ∈ (S : Set ℝ²)) (_ : u ≠ v)} := by
      dsimp [mapLine]
      rw [dif_pos hex]
      have ha' := hex.choose_spec.1
      have hb' := hex.choose_spec.2.choose_spec.1
      have hab := hex.choose_spec.2.choose_spec.2.1
      refine ⟨φ hex.choose, Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha'),
        φ hex.choose_spec.2.choose, Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hb'),
        fun h => hab (hφ_inj (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 h), rfl⟩
    refine ⟨hdet, ?_⟩
    have hfilt : S.filter (fun w => w ∈ mapLine M) = (T.filter (fun z => z ∈ M)).image φ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hwS, hwM⟩
        obtain ⟨z, hzT, hzL, rfl⟩ := hmemS hwS
        exact ⟨z, ⟨hzT, (hmapLine_iff hMG hzL).mpr hwM⟩, rfl⟩
      · rintro ⟨z, ⟨hzT, hzM⟩, rfl⟩
        have hzL : z ∉ L := fun h => hGavoid M hMG z hzT h hzM
        exact ⟨Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨hzT, hzL⟩),
          (hmapLine_iff hMG hzL).mp hzM⟩
    have hcard : (S.filter (fun w => w ∈ mapLine M)).card = 4 := by
      rw [hfilt, Finset.card_image_of_injOn]
      · exact hfour_card T M (hGR hMG)
      · intro z1 h1 z2 h2 heq
        have h1' := Finset.mem_filter.mp h1
        have h2' := Finset.mem_filter.mp h2
        exact hφ_inj (fun h => hGavoid M hMG z1 h1'.1 h h1'.2)
          (fun h => hGavoid M hMG z2 h2'.1 h h2'.2) heq
    have heqS : (mapLine M : Set ℝ²) ∩ (S : Set ℝ²) = ↑(S.filter (fun w => w ∈ mapLine M)) := by
      ext w
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter]
      exact and_comm
    rw [heqS, Set.ncard_coe_finset, hcard]
  have hJcells : ∀ M' ∈ J, 2 ≤ (S.filter (fun x => x ∈ M' ∧ ∀ i : Fin 2,
      (S.filter (fun y => y.ofLp i = x.ofLp i)).card = 3)).card := by
    intro M' hM'
    obtain ⟨M, hMG, rfl⟩ := Finset.mem_image.mp hM'
    let src := T.filter (fun x => x ∈ M ∧ x ∉ L ∧ line[ℝ, p, x] ∈ R ∧ line[ℝ, q, x] ∈ R)
    have hsrc2 : 2 ≤ src.card := hGcells M hMG
    have hsub : src.image φ ⊆ S.filter (fun x => x ∈ mapLine M ∧ ∀ i : Fin 2,
        (S.filter (fun y => y.ofLp i = x.ofLp i)).card = 3) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hxT, hxM, hxL, hpx, hqx⟩ := Finset.mem_filter.mp hx
      have hx' : x ∈ T' := Finset.mem_filter.mpr ⟨hxT, hxL⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ hx',
        (hmapLine_iff hMG hxL).mp hxM, ?_⟩
      intro i
      fin_cases i
      · change (S.filter (fun y => y.ofLp 0 = (φ x).ofLp 0)).card = 3
        have h4 := hfour_card T line[ℝ, p, x] hpx
        have hc := hfiber_card0 hx'
        omega
      · change (S.filter (fun y => y.ofLp 1 = (φ x).ofLp 1)).card = 3
        have h4 := hfour_card T line[ℝ, q, x] hqx
        have hc := hfiber_card1 hx'
        omega
    have himg : (src.image φ).card = src.card :=
      Finset.card_image_of_injOn fun x1 h1 x2 h2 heq =>
        hφ_inj (Finset.mem_filter.mp h1).2.2.1 (Finset.mem_filter.mp h2).2.2.1 heq
    exact hsrc2.trans (himg.symm.le.trans (Finset.card_le_card hsub))
  exact ⟨S, A, hScard, hAcard, hAS, hSno5, hSgen, hfibers, J, hJcard, hJrich, hJcells⟩
