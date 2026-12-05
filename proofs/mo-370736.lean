import OMAStatements.S_mo_370736

open scoped BigOperators
open Matrix Metric

namespace OMA.S_mo_370736

private theorem scale_dist {ι : Type*} {n : ℕ} (p : ι → Point n)
    (a : ℝ) (ha : 0 ≤ a) (i j : ι) :
    dist (scale a p i) (scale a p j) = a * dist (p i) (p j) := by
  rw [scale, scale, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
    ← dist_eq_norm]

private theorem finite_diam_lt {n : ℕ} {S : Set (Point n)} (hS : S.Finite)
    {D : ℝ} (hD : 0 < D) :
    diam S < D ↔ ∀ x ∈ S, ∀ y ∈ S, dist x y < D := by
  constructor
  · intro h x hx y hy
    exact (dist_le_diam_of_mem hS.isBounded hx hy).trans_lt h
  · intro h
    rcases S.eq_empty_or_nonempty with hE | hN
    · simpa [hE] using hD
    · have hC : IsCompact (S ×ˢ S) := hS.isCompact.prod hS.isCompact
      have hcont : Continuous (fun z : Point n × Point n => dist z.1 z.2) :=
        continuous_fst.dist continuous_snd
      obtain ⟨xy, hxy, hmax⟩ := hC.exists_isMaxOn (hN.prod hN) hcont.continuousOn
      have hb : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ dist xy.1 xy.2 :=
        fun x hx y hy => isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩
      exact (diam_le_of_forall_dist_le dist_nonneg hb).trans_lt (h xy.1 hxy.1 xy.2 hxy.2)

private theorem finite_partition {ι : Type} [Fintype ι] (n m : ℕ) (p : ι → Point n)
    (D : ℝ) (hD : 0 < D) (hbound : ∀ i j, dist (p i) (p j) ≤ D) :
    (distanceGraph (scale D⁻¹ p) 1).Colorable m ↔ smallerParts p D m := by
  have hunit (i j : ι) : dist (scale D⁻¹ p i) (scale D⁻¹ p j) = 1 ↔ dist (p i) (p j) = D := by
    rw [scale_dist _ _ (inv_nonneg.mpr hD.le), inv_mul_eq_div, div_eq_iff hD.ne', one_mul]
  constructor
  · rintro ⟨color⟩
    refine ⟨color, fun c => ?_⟩
    apply (finite_diam_lt ((Set.toFinite {i : ι | color i = c}).image p) hD).mpr
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    apply lt_of_le_of_ne (hbound i j)
    intro he
    have hij : i ≠ j := by
      rintro rfl
      exact hD.ne' (by simpa using he.symm)
    exact color.map_rel ⟨hij, (hunit i j).mpr he⟩ (hi.trans hj.symm)
  · rintro ⟨color, hc⟩
    refine ⟨SimpleGraph.Coloring.mk color fun {i j} hij he => ?_⟩
    have hd := (finite_diam_lt ((Set.toFinite {j : ι | color j = color i}).image p) hD).mp (hc (color i))
      (p i) ⟨i, rfl, rfl⟩ (p j) ⟨j, he.symm, rfl⟩
    exact hd.ne ((hunit i j).mp hij.2)

private theorem packing {ι : Type} (n : ℕ) (p : ι → Point n)
    (hp : ∀ i j, i ≠ j → 2 ≤ dist (p i) (p j)) :
    (∀ i j, i ≠ j → Disjoint (ball (p i) 1) (ball (p j) 1)) ∧
      ballGraph p = distanceGraph p 2 := by
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := mem_ball.mp hxi
    have hj := mem_ball.mp hxj
    have ht := dist_triangle (p i) x (p j)
    rw [dist_comm (p i) x] at ht
    linarith [hp i j hij]
  · ext i j
    constructor
    · rintro ⟨hij, x, hxi, hxj⟩
      refine ⟨hij, le_antisymm ?_ (hp i j hij)⟩
      have hi := mem_closedBall.mp hxi
      have hj := mem_closedBall.mp hxj
      have ht := dist_triangle (p i) x (p j)
      rw [dist_comm (p i) x] at ht
      linarith
    · rintro ⟨hij, he⟩
      refine ⟨hij, midpoint ℝ (p i) (p j), ?_, ?_⟩
      · rw [mem_closedBall, dist_midpoint_left, he]
        norm_num
      · rw [mem_closedBall, dist_midpoint_right, he]
        norm_num

private theorem opposite {ι : Type} (n : ℕ) (p : ι → Point n) (a b : ℝ)
    (ha : 0 < a) (hab : a < b)
    (h : ∀ i j, i ≠ j → dist (p i) (p j) = a ∨ dist (p i) (p j) = b) :
    (∀ i j, i ≠ j → 2 ≤ dist (scale (2 / a) p i) (scale (2 / a) p j)) ∧
      ballGraph (scale (2 / a) p) = (distanceGraph p b)ᶜ := by
  have hscale (i j : ι) :=
    scale_dist p (2 / a) (by positivity) i j
  have he : 2 / a * a = 2 := div_mul_cancel₀ _ ha.ne'
  have hscale_pos : 0 < 2 / a := by positivity
  have hsep (i j : ι) (hij : i ≠ j) : 2 ≤ dist (scale (2 / a) p i) (scale (2 / a) p j) := by
    have hle : a ≤ dist (p i) (p j) := by
      obtain hz | hz := h i j hij
      · rw [hz]
      · rw [hz]; exact hab.le
    calc
      2 = 2 / a * a := he.symm
      _ ≤ 2 / a * dist (p i) (p j) := mul_le_mul_of_nonneg_left hle hscale_pos.le
      _ = _ := (hscale i j).symm
  have hlt : 2 < 2 / a * b := calc
    2 = 2 / a * a := he.symm
    _ < _ := mul_lt_mul_of_pos_left hab hscale_pos
  refine ⟨hsep, ?_⟩
  rw [(packing n _ hsep).2]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [distanceGraph]
  obtain hd | hd := h i j hij
  · simp [distanceGraph, hij, hscale, hd, he, hab.ne]
  · simp [distanceGraph, hij, hscale, hd, hlt.ne']

private theorem columns_distance {n : ℕ} (B : Square n) (i j : Fin n) :
    dist (gramColumns B i) (gramColumns B j) ^ 2 =
      (Bᵀ * B) i i + (Bᵀ * B) j j - 2 * (Bᵀ * B) i j := by
  rw [PiLp.dist_sq_eq_of_L2]
  simp only [gramColumns, PiLp.toLp_apply, Real.dist_eq, sq_abs, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro _ _
  ring

private theorem graph_gram {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((2 * (n : ℝ) + 1) • (1 : Square n) + G.adjMatrix ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (Matrix.isSymm_one.smul _).add G.isSymm_adjMatrix
  · have hquad : -(2 * (n : ℝ) * (∑ i, (x i)^2)) ≤ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := calc
      _ = ∑ i : Fin n, ∑ j : Fin n, (-(x i)^2 - (x j)^2) := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      _ ≤ _ := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases h : G.Adj i j
        · rw [SimpleGraph.adjMatrix_apply, if_pos h, one_mul]
          nlinarith [sq_nonneg (x i + x j)]
        · rw [SimpleGraph.adjMatrix_apply, if_neg h, zero_mul, mul_zero]
          nlinarith [sq_nonneg (x i), sq_nonneg (x j)]
    have hd : x ⬝ᵥ x = ∑ i, (x i)^2 := by simp [dotProduct, pow_two]
    have hn : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hd]
    linarith

open scoped MatrixOrder in
private theorem gram_factor {n : ℕ} {M : Square n} (h : M.PosSemidef) :
    ∃ B : Square n, M = Bᵀ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨B, by simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hB⟩

private theorem universal_two_distances (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ (p : Fin n → Point n) (a b : ℝ), 0 < a ∧ a < b ∧
        ∀ i j, i ≠ j → dist (p i) (p j) = if G.Adj i j then a else b := by
  by_cases hn : n = 0
  · subst n
    exact ⟨Fin.elim0, 1, 2, by norm_num, by norm_num, fun i => Fin.elim0 i⟩
  obtain ⟨B, hB⟩ := gram_factor (graph_gram G)
  refine ⟨gramColumns B, Real.sqrt (4 * n), Real.sqrt (4 * n + 2), ?_, ?_, ?_⟩
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    positivity
  · exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  · intro i j hij
    have h := columns_distance B i j
    rw [← hB] at h
    have he (l : Fin n) : ((2 * (n : ℝ) + 1) • (1 : Square n) + G.adjMatrix ℝ) l l =
        2 * n + 1 := by
      simp [SimpleGraph.adjMatrix_apply]
    have hz : ((2 * (n : ℝ) + 1) • (1 : Square n) + G.adjMatrix ℝ) i j =
        if G.Adj i j then 1 else 0 := by
      simp [Matrix.one_apply_ne hij, SimpleGraph.adjMatrix_apply]
    rw [he, he, hz] at h
    split_ifs with ha
    · rw [if_pos ha] at h
      have hp : 0 ≤ 4 * (n : ℝ) := by positivity
      have hh := Real.sq_sqrt hp
      exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp (by linarith)
    · rw [if_neg ha] at h
      have hp : 0 ≤ 4 * (n : ℝ) + 2 := by positivity
      have hh := Real.sq_sqrt hp
      exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp (by linarith)

private theorem allOnes_sq (n : ℕ) :
    allOnes n * allOnes n = (n : ℝ) • allOnes n := by
  ext i j
  simp [allOnes, Matrix.mul_apply]

private theorem spectral_embedding (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k r s : ℝ) (hn : 0 < n) (hrs : r ≠ s)
    (hAJ : G.adjMatrix ℝ * allOnes n = k • allOnes n)
    (hJA : allOnes n * G.adjMatrix ℝ = k • allOnes n)
    (hA₂ : G.adjMatrix ℝ * G.adjMatrix ℝ =
      (r + s) • G.adjMatrix ℝ - (r * s) • (1 : Square n) +
        (((k - r) * (k - s)) / n) • allOnes n) :
    let P := projection G k r s
    Pᵀ = P ∧ P * P = P ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => P.col i))) = P.rank ∧
    ∀ i j, i ≠ j →
      dist (gramColumns P i) (gramColumns P j) ^ 2 =
        2 * (-s - (if G.Adj i j then 1 else 0)) / (r - s) := by
  let A := G.adjMatrix ℝ
  let J := allOnes n
  let q := (k - s) / (n : ℝ)
  let C := A - s • (1 : Square n) - q • J
  let P := projection G k r s
  change Pᵀ = P ∧ P * P = P ∧ _ ∧ _
  have hsym : Pᵀ = P := by
    have hAt : Aᵀ = A := G.isSymm_adjMatrix
    have hJt : Jᵀ = J := rfl
    change ((r - s)⁻¹ • C)ᵀ = (r - s)⁻¹ • C
    simp only [C, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hAt, hJt]
  have hq : q * (n : ℝ) = k - s := div_mul_cancel₀ _ (by positivity)
  have hc : C * C = (r - s) • C := by
    have hExpand : C * C =
        A * A - (2 * s) • A + s ^ 2 • (1 : Square n) -
          q • (A * J + J * A) + (2 * s * q) • J + q ^ 2 • (J * J) := by
      simp only [C, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
      module
    rw [hExpand]
    change G.adjMatrix ℝ * G.adjMatrix ℝ - _ + _ -
      q • (G.adjMatrix ℝ * allOnes n + allOnes n * G.adjMatrix ℝ) + _ +
      q ^ 2 • (allOnes n * allOnes n) = _
    rw [hAJ, hJA, allOnes_sq, hA₂]
    have hQ : ((k - r) * (k - s)) / (n : ℝ) = (k - r) * q := by
      dsimp [q]
      rw [mul_div_assoc]
    have hq2 : q ^ 2 * (n : ℝ) = q * (k - s) := by rw [pow_two, mul_assoc, hq]
    simp only [hQ, smul_add, smul_sub, smul_smul, hq2, C, A, J]
    module
  have hid : P * P = P := by
    change ((r - s)⁻¹ • C) * ((r - s)⁻¹ • C) = (r - s)⁻¹ • C
    rw [Matrix.smul_mul, Matrix.mul_smul, hc, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr hrs), mul_one]
  refine ⟨hsym, hid, (rank_eq_finrank_span_cols P).symm, ?_⟩
  intro i j hij
  rw [columns_distance, hsym, hid]
  have hd (l : Fin n) : P l l = (r - s)⁻¹ * (-s - q) := by
    change ((r - s)⁻¹ • C) l l = _
    simp [C, A, J, allOnes, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  have ho : P i j = (r - s)⁻¹ * ((if G.Adj i j then 1 else 0) - q) := by
    change ((r - s)⁻¹ • C) i j = _
    simp [C, A, J, allOnes, SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne hij, smul_eq_mul]
  rw [hd, hd, ho]
  rw [div_eq_mul_inv]
  ring

end OMA.S_mo_370736

open OMA.S_mo_370736

theorem OMA.solution : type_of% @OMA.S_mo_370736.main := by
  exact ⟨fun _ _ => finite_partition, fun _ => packing, fun _ => opposite,
    universal_two_distances, spectral_embedding⟩
