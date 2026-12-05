import OMAStatements.S_mo_130446

-- Original proof: @alireza-karimi, PR #43511; statement: @connoranderson, PR #36565.
-- Shorter proof: @AlfredMelson; reuse Mathlib's standard geometric bounds.

namespace OMA_mo_130446

open MeasureTheory Finset Filter
open scoped Topology ENNReal BigOperators
open OMA.S_mo_130446

-- ============================================================================
-- Euclidean norm and Lipschitz bounds for score and edgeScore
-- ============================================================================

private lemma eu_nonneg (x : P) : 0 ≤ eu x := norm_nonneg _

private lemma eu_sq (x : P) : (eu x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  unfold eu
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_eu (x : P) (j : Fin 3) : |x j| ≤ eu x := by
  simpa only [eu, Real.norm_eq_abs, PiLp.toLp_apply] using
    PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) j

private lemma eu_le_of_coord_le {x : P} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ j : Fin 3, |x j| ≤ δ) :
    eu x ≤ 2 * δ := by
  have h0 : x 0 ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [h 0, abs_nonneg (x 0)]) (h 0)
  have h1 : x 1 ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [h 1, abs_nonneg (x 1)]) (h 1)
  have h2 : x 2 ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [h 2, abs_nonneg (x 2)]) (h 2)
  have hsq : (eu x) ^ 2 ≤ (2 * δ) ^ 2 := by rw [eu_sq]; nlinarith
  nlinarith [eu_nonneg x]

private lemma abs_eu_sub_eu_le (x y : P) : |eu x - eu y| ≤ eu (x - y) := by
  unfold eu
  exact abs_norm_sub_norm_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))

private lemma eu_xy_le (x : P) : eu (xy x) ≤ eu x := by
  have hsq : (eu (xy x)) ^ 2 ≤ (eu x) ^ 2 := by
    rw [eu_sq, eu_sq]
    simp only [xy, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_two, Nat.one_lt_two,
      lt_self_iff_false, ↓reduceIte]
    nlinarith [sq_nonneg (x 2)]
  nlinarith [eu_nonneg (xy x), eu_nonneg x]

private lemma xy_sub (x y : P) : xy x - xy y = xy (x - y) := by
  ext i
  simp only [Pi.sub_apply, xy]
  split_ifs <;> ring

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| :=
  abs_max_sub_max_le_max a b c d

private lemma abs_score_sub_le (w : Window) (x y : P) :
    |score w x - score w y| ≤ eu (x - y) := by
  cases w with
  | ball r =>
    simp only [score, sub_sub_sub_cancel_right]
    exact abs_eu_sub_eu_le x y
  | box a =>
    simp only [score]
    have h (j : Fin 3) : |(|x j| - a j) - (|y j| - a j)| ≤ eu (x - y) := by
      rw [sub_sub_sub_cancel_right]
      exact (abs_abs_sub_abs_le_abs_sub (x j) (y j)).trans (abs_coord_le_eu (x - y) j)
    exact (abs_max_sub_max_le _ _ _ _).trans
      (max_le (h 0) ((abs_max_sub_max_le _ _ _ _).trans (max_le (h 1) (h 2))))
  | cylinder r h =>
    simp only [score]
    have hxy : |(eu (xy x) - r) - (eu (xy y) - r)| ≤ eu (x - y) := by
      rw [sub_sub_sub_cancel_right]
      calc |eu (xy x) - eu (xy y)| ≤ eu (xy x - xy y) := abs_eu_sub_eu_le _ _
        _ = eu (xy (x - y)) := by rw [xy_sub]
        _ ≤ eu (x - y) := eu_xy_le _
    have hz : |(|x 2| - h) - (|y 2| - h)| ≤ eu (x - y) := by
      rw [sub_sub_sub_cancel_right]
      exact le_trans (abs_abs_sub_abs_le_abs_sub (x 2) (y 2)) (abs_coord_le_eu (x - y) 2)
    exact le_trans (abs_max_sub_max_le _ _ _ _) (max_le hxy hz)

private lemma abs_edgeScore_sub_le {n : ℕ} (near : Bool) (d : ℝ) (e : Edge n) (x y : X n) :
    |edgeScore near d e x - edgeScore near d e y| ≤
      eu (point x e.val.1 - point y e.val.1) + eu (point x e.val.2 - point y e.val.2) := by
  have heu : |eu (point x e.val.1 - point x e.val.2) - eu (point y e.val.1 - point y e.val.2)| ≤
      eu (point x e.val.1 - point y e.val.1) + eu (point x e.val.2 - point y e.val.2) := by
    simpa only [eu, dist_eq_norm, Real.norm_eq_abs, WithLp.toLp_sub] using
      dist_dist_dist_le (WithLp.toLp 2 (point x e.val.1) : EuclideanSpace ℝ (Fin 3))
        (WithLp.toLp 2 (point x e.val.2)) (WithLp.toLp 2 (point y e.val.1))
        (WithLp.toLp 2 (point y e.val.2))
  unfold edgeScore
  cases near
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : d - eu (point x e.val.1 - point x e.val.2) -
        (d - eu (point y e.val.1 - point y e.val.2)) =
        -(eu (point x e.val.1 - point x e.val.2) - eu (point y e.val.1 - point y e.val.2)) := by ring
    rw [this, abs_neg]
    exact heu
  · simp only [↓reduceIte, sub_sub_sub_cancel_right]
    exact heu

-- ============================================================================
-- Continuity and measurability of domains and relaxed sets
-- ============================================================================

private lemma continuous_eu : Continuous eu :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).norm

private lemma continuous_xy : Continuous xy := by
  refine continuous_pi fun i => ?_
  unfold xy
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

private lemma continuous_point {n : ℕ} (i : Fin n) : Continuous (fun x : X n => point x i) :=
  continuous_pi fun j => continuous_apply (i, j)

private lemma continuous_score (w : Window) : Continuous (score w) := by
  cases w with
  | ball r => exact continuous_eu.sub continuous_const
  | box a =>
    exact ((continuous_abs.comp (continuous_apply 0)).sub continuous_const).max
      (((continuous_abs.comp (continuous_apply 1)).sub continuous_const).max
        ((continuous_abs.comp (continuous_apply 2)).sub continuous_const))
  | cylinder r h =>
    exact ((continuous_eu.comp continuous_xy).sub continuous_const).max
      ((continuous_abs.comp (continuous_apply 2)).sub continuous_const)

private lemma continuous_edgeScore {n : ℕ} (near : Bool) (d : ℝ) (e : Edge n) :
    Continuous (edgeScore near d e) := by
  have h : Continuous (fun x : X n => eu (point x e.val.1 - point x e.val.2)) :=
    continuous_eu.comp ((continuous_point e.val.1).sub (continuous_point e.val.2))
  cases near
  · exact continuous_const.sub h
  · exact h.sub continuous_const

private lemma measurableSet_cube (n K : ℕ) : MeasurableSet (cube n K) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma volume_cube_ne_top (n K : ℕ) : (volume : Measure (X n)) (cube n K) ≠ ⊤ := by
  unfold cube
  rw [MeasureTheory.volume_pi_pi]
  exact ENNReal.prod_ne_top fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

private lemma measurableSet_admissible {n : ℕ} {ι : Type*} (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) (err : ℝ) :
    MeasurableSet {x : X n | admissible w near d p s err x} := by
  have h1 : MeasurableSet {x : X n | ∀ i : Fin n, score w (point x i) ≤ err} := by
    have : {x : X n | ∀ i : Fin n, score w (point x i) ≤ err} =
        ⋂ i : Fin n, {x : X n | score w (point x i) ≤ err} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le ((continuous_score w).comp (continuous_point i)) continuous_const).measurableSet
  have h2 : MeasurableSet {x : X n | ∀ a ∈ s, ∀ e ∈ p a, edgeScore near d e x ≤ err} := by
    have : {x : X n | ∀ a ∈ s, ∀ e ∈ p a, edgeScore near d e x ≤ err} =
        ⋂ a ∈ s, ⋂ e ∈ p a, {x : X n | edgeScore near d e x ≤ err} := by ext x; simp
    rw [this]
    exact MeasurableSet.biInter s.countable_toSet fun a _ =>
      MeasurableSet.biInter (p a).countable_toSet fun e _ =>
        (isClosed_le (continuous_edgeScore near d e) continuous_const).measurableSet
  exact h1.inter h2

private def relaxed {n : ℕ} {ι : Type*} (K : ℕ) (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) (err : ℝ) : Set (X n) :=
  cube n K ∩ {x | admissible w near d p s err x}

private lemma measurableSet_relaxed {n : ℕ} {ι : Type*} (K : ℕ) (w : Window) (near : Bool)
    (d : ℝ) (p : ι → Finset (Edge n)) (s : Finset ι) (err : ℝ) :
    MeasurableSet (relaxed K w near d p s err) :=
  (measurableSet_cube n K).inter (measurableSet_admissible w near d p s err)

private lemma volume_relaxed_ne_top {n : ℕ} {ι : Type*} (K : ℕ) (w : Window) (near : Bool)
    (d : ℝ) (p : ι → Finset (Edge n)) (s : Finset ι) (err : ℝ) :
    (volume : Measure (X n)) (relaxed K w near d p s err) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_cube_ne_top n K) (measure_mono Set.inter_subset_left)

private lemma measurableSet_domain (n K : ℕ) (w : Window) : MeasurableSet (domain n K w) := by
  have heq : domain n K w = relaxed K w true 0 (fun e : Edge n => {e}) ∅ 0 := by
    ext x
    simp [domain, relaxed, admissible]
  rw [heq]
  exact measurableSet_relaxed K w true 0 (fun e : Edge n => {e}) ∅ 0

private lemma measurableSet_events {n : ℕ} {ι : Type*} (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (a : ι) : MeasurableSet (events near d p a) := by
  have : events near d p a = ⋂ e ∈ p a, {x : X n | edgeScore near d e x ≤ 0} := by
    ext x; simp [events]
  rw [this]
  exact MeasurableSet.biInter (p a).countable_toSet fun e _ =>
    (isClosed_le (continuous_edgeScore near d e) continuous_const).measurableSet

-- ============================================================================
-- Disjoint half-open subcube partition of cube n K and moment convergence
-- ============================================================================

private lemma mesh_pos (m : ℕ) : 0 < mesh m := by
  unfold mesh
  positivity

private def cell {n K m : ℕ} (g : Grid n K m) : Set (X n) :=
  Set.univ.pi fun idx => Set.Ico (low (g idx)) (low (g idx) + mesh m)

private lemma measurableSet_cell {n K m : ℕ} (g : Grid n K m) : MeasurableSet (cell g) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private lemma cell_subset_cube {n K m : ℕ} (g : Grid n K m) : cell g ⊆ cube n K := by
  intro x hx idx _
  have hidx := hx idx (Set.mem_univ idx)
  have hmp : 0 < mesh m := mesh_pos m
  have hlo : -(K : ℝ) ≤ low (g idx) := by
    unfold low
    have : 0 ≤ ((g idx).val : ℝ) * mesh m := mul_nonneg (Nat.cast_nonneg _) hmp.le
    linarith
  have hhi : low (g idx) + mesh m ≤ (K : ℝ) := by
    unfold low mesh
    have hlt : (g idx).val + 1 ≤ 2 * K * (m + 1) := Nat.succ_le_of_lt (g idx).isLt
    have hcast : ((g idx).val : ℝ) + 1 ≤ 2 * (K : ℝ) * ((m : ℝ) + 1) := by
      exact_mod_cast hlt
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmul : (((g idx).val : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ ≤ 2 * (K : ℝ) := by
      rw [mul_inv_le_iff₀ hm1]
      linarith
    linarith [show ((g idx).val : ℝ) * ((m : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ =
      (((g idx).val : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ by ring]
  exact ⟨le_trans hlo hidx.1, lt_of_lt_of_le hidx.2 hhi⟩

private lemma exists_grid_of_mem_cube {n K m : ℕ} {x : X n} (hx : x ∈ cube n K) :
    ∃ g : Grid n K m, x ∈ cell g := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcoord : ∀ idx : Fin n × Fin 3,
      ∃ j : Fin (2 * K * (m + 1)), low j ≤ x idx ∧ x idx < low j + mesh m := by
    intro idx
    have hidx := hx idx (Set.mem_univ idx)
    set y : ℝ := (x idx + (K : ℝ)) * ((m : ℝ) + 1)
    have hy0 : 0 ≤ y := mul_nonneg (by linarith [hidx.1]) hm1.le
    have hyhi : y < (2 * K * (m + 1) : ℕ) := by
      have : x idx + (K : ℝ) < 2 * (K : ℝ) := by linarith [hidx.2]
      have hmul : y < 2 * (K : ℝ) * ((m : ℝ) + 1) := mul_lt_mul_of_pos_right this hm1
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hmul
    let jn : ℕ := ⌊y⌋₊
    have hjn_lt : jn < 2 * K * (m + 1) := (Nat.floor_lt hy0).mpr hyhi
    refine ⟨⟨jn, hjn_lt⟩, ?_, ?_⟩
    · unfold low mesh
      have hfl : (jn : ℝ) ≤ y := Nat.floor_le hy0
      have hdiv : (jn : ℝ) * ((m : ℝ) + 1)⁻¹ ≤ x idx + (K : ℝ) := by
        rw [mul_inv_le_iff₀ hm1]
        exact hfl
      linarith
    · unfold low mesh
      have hfl : y < (jn : ℝ) + 1 := Nat.lt_floor_add_one y
      have hdiv : x idx + (K : ℝ) < ((jn : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ := by
        rw [lt_mul_inv_iff₀ hm1]
        exact hfl
      linarith [show (jn : ℝ) * ((m : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ =
        ((jn : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ by ring]
  choose g hg using hcoord
  exact ⟨g, fun idx _ => hg idx⟩

private lemma pairwise_disjoint_cell {n K m : ℕ} :
    Pairwise (fun g1 g2 : Grid n K m => Disjoint (cell g1) (cell g2)) := by
  intro g1 g2 hne
  have hex : ∃ idx, g1 idx ≠ g2 idx := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨idx, hidx⟩ := hex
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have h1 := hx1 idx (Set.mem_univ idx)
  have h2 := hx2 idx (Set.mem_univ idx)
  have hmp : 0 < mesh m := mesh_pos m
  have hlt_or : (g1 idx).val < (g2 idx).val ∨ (g2 idx).val < (g1 idx).val :=
    lt_or_gt_of_ne (fun h => hidx (Fin.ext h))
  rcases hlt_or with hlt | hlt
  · have hsucc : ((g1 idx).val : ℝ) + 1 ≤ ((g2 idx).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hsep : low (g1 idx) + mesh m ≤ low (g2 idx) := by
      unfold low
      nlinarith
    linarith [h1.2, h2.1]
  · have hsucc : ((g2 idx).val : ℝ) + 1 ≤ ((g1 idx).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hsep : low (g2 idx) + mesh m ≤ low (g1 idx) := by
      unfold low
      nlinarith
    linarith [h2.2, h1.1]

private lemma volume_cell {n K m : ℕ} (g : Grid n K m) :
    (volume : Measure (X n)) (cell g) = (ENNReal.ofReal (mesh m)) ^ (3 * n) := by
  unfold cell
  rw [MeasureTheory.volume_pi_pi]
  have hsub : ∀ idx : Fin n × Fin 3,
      volume (Set.Ico (low (g idx)) (low (g idx) + mesh m)) = ENNReal.ofReal (mesh m) := by
    intro idx
    rw [Real.volume_Ico, add_sub_cancel_left]
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    mul_comm]

private lemma volume_real_biUnion_cell {n K m : ℕ} (S : Finset (Grid n K m)) :
    (volume : Measure (X n)).real (⋃ g ∈ S, cell g) = (S.card : ℝ) * (mesh m) ^ (3 * n) := by
  have hvol : (volume : Measure (X n)) (⋃ g ∈ S, cell g) =
      (S.card : ℝ≥0∞) * (ENNReal.ofReal (mesh m)) ^ (3 * n) := by
    rw [MeasureTheory.measure_biUnion_finset
      (fun g1 _ g2 _ hne => pairwise_disjoint_cell hne)
      (fun g _ => measurableSet_cell g)]
    simp_rw [volume_cell]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (mesh_pos m).le]

private lemma eu_point_sub_corner_le {n K m : ℕ} {g : Grid n K m} {x : X n}
    (hx : x ∈ cell g) (i : Fin n) :
    eu (point x i - point (corner g) i) ≤ 2 * mesh m := by
  apply eu_le_of_coord_le (mesh_pos m).le
  intro j
  have hij := hx (i, j) (Set.mem_univ (i, j))
  simp only [Pi.sub_apply, point, corner]
  rw [abs_le]
  exact ⟨by linarith [hij.1, mesh_pos m], by linarith [hij.2]⟩

private lemma admissible_transfer {n K m : ℕ} {ι : Type*} (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) {g : Grid n K m} {x : X n}
    (hx : x ∈ cell g) :
    (admissible w near d p s 0 x → admissible w near d p s (6 * mesh m) (corner g)) ∧
    (admissible w near d p s (6 * mesh m) (corner g) →
      admissible w near d p s (12 * mesh m) x) := by
  have hmp : 0 < mesh m := mesh_pos m
  have hsc : ∀ i, |score w (point x i) - score w (point (corner g) i)| ≤ 2 * mesh m :=
    fun i => le_trans (abs_score_sub_le w _ _) (eu_point_sub_corner_le hx i)
  have hed : ∀ e : Edge n, |edgeScore near d e x - edgeScore near d e (corner g)| ≤ 4 * mesh m :=
    fun e => le_trans (abs_edgeScore_sub_le near d e x (corner g))
      (by linarith [eu_point_sub_corner_le hx e.val.1, eu_point_sub_corner_le hx e.val.2])
  constructor
  · intro h0
    refine ⟨fun i => ?_, fun a ha e he => ?_⟩
    · linarith [(abs_le.mp (hsc i)).1, h0.1 i]
    · linarith [(abs_le.mp (hed e)).1, h0.2 a ha e he]
  · intro h6
    refine ⟨fun i => ?_, fun a ha e he => ?_⟩
    · linarith [(abs_le.mp (hsc i)).2, h6.1 i]
    · linarith [(abs_le.mp (hed e)).2, h6.2 a ha e he]

private lemma moment_bounds {n K : ℕ} {ι : Type*} (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) (m : ℕ) :
    (volume : Measure (X n)).real (relaxed K w near d p s 0) ≤
      moment K w near d p s m ∧
    moment K w near d p s m ≤
      (volume : Measure (X n)).real (relaxed K w near d p s (12 * mesh m)) := by
  classical
  let S : Finset (Grid n K m) :=
    Finset.univ.filter fun g => admissible w near d p s (6 * mesh m) (corner g)
  have hmom : moment K w near d p s m = (volume : Measure (X n)).real (⋃ g ∈ S, cell g) := by
    rw [volume_real_biUnion_cell S]
    unfold moment
    convert rfl
  rw [hmom]
  have hsub1 : relaxed K w near d p s 0 ⊆ ⋃ g ∈ S, cell g := by
    intro x hx
    obtain ⟨g, hg⟩ := exists_grid_of_mem_cube (m := m) hx.1
    refine Set.mem_biUnion ?_ hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, (admissible_transfer w near d p s hg).1 hx.2⟩
  have hsub2 : (⋃ g ∈ S, cell g) ⊆ relaxed K w near d p s (12 * mesh m) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨g, hgS, hxg⟩
    rw [Finset.mem_filter] at hgS
    exact ⟨cell_subset_cube g hxg, (admissible_transfer w near d p s hxg).2 hgS.2⟩
  have hU_ne_top : (volume : Measure (X n)) (⋃ g ∈ S, cell g) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_relaxed_ne_top K w near d p s (12 * mesh m)) (measure_mono hsub2)
  exact ⟨MeasureTheory.measureReal_mono hsub1 hU_ne_top,
    MeasureTheory.measureReal_mono hsub2 (volume_relaxed_ne_top K w near d p s (12 * mesh m))⟩

private lemma tendsto_moment {n K : ℕ} {ι : Type*} (w : Window) (near : Bool) (d : ℝ)
    (p : ι → Finset (Edge n)) (s : Finset ι) :
    Tendsto (moment K w near d p s) atTop
      (𝓝 ((volume : Measure (X n)).real (relaxed K w near d p s 0))) := by
  let F : ℕ → Set (X n) := fun m => relaxed K w near d p s (12 * mesh m)
  have hmeas : ∀ m, MeasurableSet (F m) := fun m => measurableSet_relaxed K w near d p s (12 * mesh m)
  have hanti : Antitone F := by
    intro a b hab x hx
    have hmb : mesh b ≤ mesh a := by
      unfold mesh
      exact inv_anti₀ (by positivity : (0 : ℝ) < (a : ℝ) + 1) (by exact_mod_cast Nat.add_le_add_right hab 1)
    exact ⟨hx.1, fun i => le_trans (hx.2.1 i) (by linarith),
      fun c hc e he => le_trans (hx.2.2 c hc e he) (by linarith)⟩
  have hfin : ∃ m, (volume : Measure (X n)) (F m) ≠ ⊤ :=
    ⟨0, volume_relaxed_ne_top K w near d p s (12 * mesh 0)⟩
  have hinter : (⋂ m : ℕ, F m) = relaxed K w near d p s 0 := by
    ext x
    simp only [Set.mem_iInter, F, relaxed, Set.mem_inter_iff, Set.mem_ofPred_eq, admissible]
    constructor
    · intro h
      have hle0 : ∀ r : ℝ, (∀ m : ℕ, r ≤ 12 * mesh m) → r ≤ 0 := by
        intro r hr
        by_contra hpos
        push Not at hpos
        obtain ⟨m, hm⟩ := exists_nat_gt (12 / r)
        have hm1 : 12 / r < (m : ℝ) + 1 := by linarith
        have hlt : 12 * mesh m < r := by
          unfold mesh
          rw [mul_inv_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
          have := (div_lt_iff₀ hpos).mp hm1
          linarith
        linarith [hr m]
      exact ⟨(h 0).1, fun i => hle0 _ (fun m => (h m).2.1 i),
        fun a ha e he => hle0 _ (fun m => (h m).2.2 a ha e he)⟩
    · intro h m
      have hmpos : 0 ≤ 12 * mesh m := by linarith [mesh_pos m]
      exact ⟨h.1, fun i => le_trans (h.2.1 i) hmpos,
        fun a ha e he => le_trans (h.2.2 a ha e he) hmpos⟩
  have hvol_lim : Tendsto (fun m => (volume : Measure (X n)) (F m)) atTop
      (𝓝 ((volume : Measure (X n)) (relaxed K w near d p s 0))) := by
    rw [← hinter]
    exact MeasureTheory.tendsto_measure_iInter_atTop (fun m => (hmeas m).nullMeasurableSet) hanti hfin
  have hreal_lim : Tendsto (fun m => (volume : Measure (X n)).real (F m)) atTop
      (𝓝 ((volume : Measure (X n)).real (relaxed K w near d p s 0))) := by
    have hcont := ENNReal.continuousAt_toReal (volume_relaxed_ne_top K w near d p s 0)
    exact hcont.tendsto.comp hvol_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal_lim
    (fun m => (moment_bounds w near d p s m).1)
    (fun m => (moment_bounds w near d p s m).2)

-- ============================================================================
-- Binomial inversion (inclusion-exclusion) and main formula convergence
-- ============================================================================

private lemma sum_powerset_neg_one_pow {ι : Type*} [DecidableEq ι] (u : Finset ι) :
    ∑ v ∈ u.powerset, (-1 : ℝ) ^ v.card = if u = ∅ then 1 else 0 := by
  by_cases hu : u = ∅
  · subst hu; simp
  · rw [if_neg hu]
    have h := Finset.sum_powerset_apply_card (x := u) (f := fun r => (-1 : ℝ) ^ r)
    rw [h]
    have hbin : ∑ m ∈ Finset.range (u.card + 1), (u.card.choose m : ℝ) * (-1 : ℝ) ^ m =
        ((-1 : ℝ) + 1) ^ u.card := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have heq : ∑ m ∈ Finset.range (u.card + 1), (u.card.choose m : ℝ) * (-1 : ℝ) ^ m =
        ∑ m ∈ Finset.range (u.card + 1), (u.card.choose m : ℕ) • (-1 : ℝ) ^ m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [nsmul_eq_mul]
    rw [← heq, hbin]
    have hne : u.card ≠ 0 := Finset.card_eq_zero.not.mpr hu
    simp [hne]

private lemma binom_inv_pointwise {ι : Type*} [DecidableEq ι] (T : Finset ι) (k : ℕ) :
    ∑ s ∈ T.powerset, (-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ) =
      if T.card = k then 1 else 0 := by
  have hstep1 : ∀ s ∈ T.powerset,
      (-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ) =
      ∑ u ∈ T.powersetCard k, if u ⊆ s then (-1 : ℝ) ^ (s.card - u.card) else 0 := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    have hfilt : (T.powersetCard k).filter (fun u => u ⊆ s) = s.powersetCard k := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨_, hk⟩, hus⟩ => ⟨hus, hk⟩, fun ⟨hus, hk⟩ => ⟨⟨hus.trans hs, hk⟩, hus⟩⟩
    rw [← Finset.sum_filter, hfilt]
    have hconst : ∀ u ∈ s.powersetCard k, (-1 : ℝ) ^ (s.card - u.card) = (-1 : ℝ) ^ (s.card - k) := by
      intro u hu
      rw [(Finset.mem_powersetCard.mp hu).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      mul_comm]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  have hinner : ∀ u ∈ T.powersetCard k,
      (∑ s ∈ T.powerset, if u ⊆ s then (-1 : ℝ) ^ (s.card - u.card) else 0) =
      if u = T then 1 else 0 := by
    intro u hu
    have huT : u ⊆ T := (Finset.mem_powersetCard.mp hu).1
    rw [← Finset.sum_filter]
    have hbij : ∑ s ∈ T.powerset.filter (fun s => u ⊆ s), (-1 : ℝ) ^ (s.card - u.card) =
        ∑ v ∈ (T \ u).powerset, (-1 : ℝ) ^ v.card := by
      refine Finset.sum_bij (fun s _ => s \ u) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_powerset] at hs
        rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hs.1 subset_rfl
      · intro s1 hs1 s2 hs2 heq
        rw [Finset.mem_filter] at hs1 hs2
        rw [← Finset.sdiff_union_of_subset hs1.2, ← Finset.sdiff_union_of_subset hs2.2, heq]
      · intro v hv
        rw [Finset.mem_powerset] at hv
        refine ⟨v ∪ u, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hv.trans Finset.sdiff_subset) huT, Finset.subset_union_right⟩
        · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hv disjoint_sdiff_self_left)
      · intro s hs
        rw [Finset.mem_filter] at hs
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs.2]
    rw [hbij, sum_powerset_neg_one_pow]
    have heq_iff : T \ u = ∅ ↔ u = T := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Finset.Subset.antisymm huT h, fun h => h ▸ subset_rfl⟩
    simp [heq_iff]
  rw [Finset.sum_congr rfl hinner]
  by_cases hTk : T.card = k
  · rw [if_pos hTk]
    have hmem : T ∈ T.powersetCard k := Finset.mem_powersetCard.mpr ⟨subset_rfl, hTk⟩
    rw [Finset.sum_ite_eq' (T.powersetCard k) T (fun _ => (1 : ℝ)), if_pos hmem]
  · rw [if_neg hTk]
    have hnotmem : T ∉ T.powersetCard k := fun h => hTk (Finset.mem_powersetCard.mp h).2
    rw [Finset.sum_ite_eq' (T.powersetCard k) T (fun _ => (1 : ℝ)), if_neg hnotmem]

private lemma formula_tendsto_law {n K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Window) (near : Bool) (d : ℝ) (p : ι → Finset (Edge n)) (k : ℕ)
    (hpos : 0 < (volume : Measure (X n)).real (domain n K w)) :
    Tendsto (formula K w near d p k) atTop
      (𝓝 (law K w (events near d p) k)) := by
  let μ : Measure (X n) := (volume : Measure (X n)).restrict (domain n K w)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    change (volume : Measure (X n)).restrict (domain n K w) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (fun _ hx => hx.1)) (lt_top_iff_ne_top.mpr (volume_cube_ne_top n K))
  let A : ι → Set (X n) := events near d p
  have hA_meas : ∀ a : ι, MeasurableSet (A a) := fun a => measurableSet_events near d p a
  have hinter_eq : ∀ s : Finset ι,
      μ.real (⋂ a ∈ s, A a) = (volume : Measure (X n)).real (relaxed K w near d p s 0) := by
    intro s
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    congr 1
    rw [Measure.restrict_apply' (measurableSet_domain n K w)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, A, events, domain, relaxed, admissible,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2.1, h2.2, h1⟩, fun ⟨hc, hs, he⟩ => ⟨he, hc, hs⟩⟩
  have hIE : μ.real {x : X n | countAt A x = k} =
      ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ((-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ)) *
          (volume : Measure (X n)).real (relaxed K w near d p s 0) := by
    have hpt : ∀ x : X n,
        ({x : X n | countAt A x = k}.indicator (1 : X n → ℝ) x) =
        ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ((-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ)) *
            ((⋂ a ∈ s, A a).indicator (1 : X n → ℝ) x) := by
      intro x
      classical
      let T : Finset ι := Finset.univ.filter fun a => x ∈ A a
      have hcount : countAt A x = T.card := by
        unfold countAt
        congr 1
      have hLHS : ({x : X n | countAt A x = k}.indicator (1 : X n → ℝ) x) =
          if T.card = k then 1 else 0 := by
        simp [Set.indicator, hcount]
      rw [hLHS]
      have hterm : ∀ s ∈ (Finset.univ : Finset ι).powerset,
          ((-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ)) *
            ((⋂ a ∈ s, A a).indicator (1 : X n → ℝ) x) =
          if s ∈ T.powerset then (-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ) else 0 := by
        intro s _
        have hmem_iff : x ∈ (⋂ a ∈ s, A a) ↔ s ∈ T.powerset := by
          simp only [Set.mem_iInter, Finset.mem_powerset, Finset.subset_iff, T, Finset.mem_filter,
            Finset.mem_univ, true_and]
        by_cases hmem : x ∈ (⋂ a ∈ s, A a)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, if_pos (hmem_iff.mp hmem)]
        · rw [Set.indicator_of_notMem hmem, mul_zero, if_neg (mt hmem_iff.mpr hmem)]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ : Finset ι).powerset.filter (fun s => s ∈ T.powerset) = T.powerset := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      rw [hfilt, binom_inv_pointwise T k]
    have hcount_meas : MeasurableSet {x : X n | countAt A x = k} := by
      have heq : {x : X n | countAt A x = k} =
          ⋃ T ∈ (Finset.univ : Finset ι).powersetCard k,
            ((⋂ a ∈ T, A a) ∩ (⋂ a ∈ (Finset.univ \ T), (A a)ᶜ)) := by
        ext x
        classical
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_sdiff]
        constructor
        · intro hk
          let T : Finset ι := Finset.univ.filter fun a => x ∈ A a
          refine ⟨T, ?_, fun a ha => (Finset.mem_filter.mp ha).2, fun a ha => ?_⟩
          · simpa [countAt, T] using hk
          · intro hxa; exact ha.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hxa⟩)
        · rintro ⟨T, hTk, h1, h2⟩
          have hTeq : (Finset.univ.filter fun a => x ∈ A a) = T := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hxa => by by_contra ha; exact h2 a ⟨Finset.mem_univ a, ha⟩ hxa, fun ha => h1 a ha⟩
          simpa [countAt, hTeq] using hTk
      rw [heq]
      exact MeasurableSet.biUnion ((Finset.univ : Finset ι).powersetCard k).countable_toSet fun T _ =>
        (MeasurableSet.biInter T.countable_toSet fun a _ => hA_meas a).inter
          (MeasurableSet.biInter (Finset.univ \ T).countable_toSet fun a _ => (hA_meas a).compl)
    have hL : ∫ x, ({x : X n | countAt A x = k}.indicator (1 : X n → ℝ) x) ∂μ =
        μ.real {x : X n | countAt A x = k} := by
      rw [MeasureTheory.integral_indicator_one hcount_meas]
    have hR : ∫ x, (∑ s ∈ (Finset.univ : Finset ι).powerset,
          ((-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ)) *
            ((⋂ a ∈ s, A a).indicator (1 : X n → ℝ) x)) ∂μ =
        ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ((-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ)) *
            (volume : Measure (X n)).real (relaxed K w near d p s 0) := by
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun s _ => ?_
        have hms : MeasurableSet (⋂ a ∈ s, A a) :=
          MeasurableSet.biInter s.countable_toSet fun a _ => hA_meas a
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_one hms, hinter_eq s]
      · intro s _
        have hms : MeasurableSet (⋂ a ∈ s, A a) :=
          MeasurableSet.biInter s.countable_toSet fun a _ => hA_meas a
        exact (MeasureTheory.integrable_indicator_iff hms).mpr
          (MeasureTheory.integrableOn_const (hs := measure_ne_top μ _)) |>.const_mul _
    rw [← hL, ← hR]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  have hnum : Tendsto (fun m => ∑ s ∈ (Finset.univ : Finset ι).powerset,
        ((-1 : ℝ) ^ (s.card - k) * (s.card.choose k : ℝ)) * moment K w near d p s m) atTop
      (𝓝 (μ.real {x : X n | countAt A x = k})) := by
    rw [hIE]
    exact tendsto_finsetSum _ fun s _ =>
      (tendsto_moment w near d p s).const_mul _
  have hden : Tendsto (mass n K w) atTop (𝓝 ((volume : Measure (X n)).real (domain n K w))) := by
    have heq : domain n K w = relaxed K w true 0 (fun e : Edge n => {e}) ∅ 0 := by
      ext x; simp [domain, relaxed, admissible]
    rw [heq]
    exact tendsto_moment w true 0 (fun e : Edge n => {e}) ∅
  unfold formula law
  exact hnum.div hden (ne_of_gt hpos)

-- ============================================================================
-- Main theorem assembly
-- ============================================================================

theorem main_proof : ∀ (n K : ℕ) (w : Window) (d : ℝ) (k : ℕ),
    0 < volume.real (domain n K w) →
    Tendsto (formula K w true d (fun e : Edge n => {e}) k) atTop
      (𝓝 (law K w (events true d (fun e : Edge n => {e})) k)) ∧
    Tendsto (formula K w false d (incident (n:=n)) k) atTop
      (𝓝 (law K w (events false d (incident (n:=n))) k)) := by
  intro n K w d k hpos
  exact ⟨formula_tendsto_law w true d (fun e : Edge n => {e}) k hpos,
    formula_tendsto_law w false d (incident (n := n)) k hpos⟩

end OMA_mo_130446

theorem OMA.solution : type_of% @OMA.S_mo_130446.main := OMA_mo_130446.main_proof
