import OMAStatements.S_mo_76832

/-!
# mo-76832: minimally 6-connected 3D discrete lines that are convex lattice sets

Yes, for every line `b + ℝ v` with admissible direction, whatever its position.

Generic lines first. If no fixed coordinate of `b` is an integer and no two moving coordinates reach
integers at the same time, take the grid traversal: the voxels whose open box the line passes
through, as in voxel ray traversal. Each grid-plane crossing raises exactly one coordinate by one,
so consecutive voxels are 6-adjacent and each layer `x + y + z = N` holds exactly one voxel; the set
is the set of lattice points of the convex set `b + ℝ v - (0, 1)³`; and projecting onto a coordinate
plane gives the planar traversal, which is the arithmetic strip `μ < w₁ x - w₀ y < μ + w₀ + w₁`.

Arbitrary lines. Shift the line slightly along a fixed direction `u` (`pert v`) and keep the voxels
that lie in the traversal of `b + ε u + ℝ v` for all small `ε > 0`. Small generic shifts exist, and
for each voxel membership is eventually decided (finitely many comparisons of affine functions of
`ε`), so every property transfers to the limit: one voxel per layer and adjacency (pass to one small
generic shift), digitization of the original line (limits of strict inequalities), lattice
convexity (a convex combination uses finitely many voxels), and the projections, which become
standard arithmetic lines whose half-open convention is fixed by the sign of the shift.
The traversal is developed once in any dimension and used for the 3D line and its projections.
-/

namespace Sol76832

open OMA.S_mo_76832 Set

/-- A generic base point for the direction `v`: a coordinate that does not move is never an
integer, and no two moving coordinates reach integer values at the same time. -/
def Generic {n : ℕ} (b v : Fin n → ℝ) : Prop :=
  (∀ i, v i = 0 → ∀ m : ℤ, b i ≠ m) ∧
    (∀ i j, i ≠ j → 0 < v i → 0 < v j → ∀ m k : ℤ, (m - b i) / v i ≠ (k - b j) / v j)

/-- The grid traversal of the line `b + ℝ v`: the cells whose open box the line meets. -/
def trav {n : ℕ} (b v : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {z | ∃ t : ℝ, ∀ i, (z i : ℝ) < b i + t * v i ∧ b i + t * v i < z i + 1}

/-- The unit lattice vector in direction `i`. -/
def unit {n : ℕ} (i : Fin n) : Fin n → ℤ := Pi.single i 1

/-! ### Generic base points -/

lemma exists_not_mem_of_countable {s : Set ℝ} (hs : s.Countable) : ∃ x, x ∉ s := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  exact Cardinal.not_countable_real (hs.mono fun x _ => hc x)

/-- The values of a new coordinate `x` (speed `vx`) that cross an integer at the same time as a
coordinate with base value `a` and speed `va`. -/
def badSet (a va vx : ℝ) : Set ℝ := range (fun p : ℤ × ℤ => (p.2 : ℝ) - vx * ((p.1 - a) / va))

lemma badSet_countable (a va vx : ℝ) : (badSet a va vx).Countable := countable_range _

lemma ne_of_not_mem_badSet {a x va vx : ℝ} (hx : x ∉ badSet a va vx) (hvx : 0 < vx)
    (m k : ℤ) : (m - a) / va ≠ (k - x) / vx := by
  intro h
  apply hx
  refine ⟨(m, k), ?_⟩
  simp only
  rw [h]
  field_simp
  ring

lemma exists_generic (v : Fin 3 → ℝ) : ∃ b : Fin 3 → ℝ, Generic b v := by
  have hZ : (range (Int.cast : ℤ → ℝ)).Countable := countable_range _
  obtain ⟨x0, h0⟩ := exists_not_mem_of_countable hZ
  obtain ⟨x1, h1⟩ := exists_not_mem_of_countable (hZ.union (badSet_countable x0 (v 0) (v 1)))
  obtain ⟨x2, h2⟩ := exists_not_mem_of_countable
    ((hZ.union (badSet_countable x0 (v 0) (v 2))).union (badSet_countable x1 (v 1) (v 2)))
  simp only [mem_union, not_or] at h1 h2
  refine ⟨![x0, x1, x2], ?_, ?_⟩
  · intro i _ m hm
    fin_cases i
    · exact h0 ⟨m, hm.symm⟩
    · exact h1.1 ⟨m, hm.symm⟩
    · exact h2.1.1 ⟨m, hm.symm⟩
  · intro i j hij hi hj m k
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ne_of_not_mem_badSet h1.2 hj m k
    · exact ne_of_not_mem_badSet h2.1.2 hj m k
    · exact (ne_of_not_mem_badSet h1.2 hi k m).symm
    · exact absurd rfl hij
    · exact ne_of_not_mem_badSet h2.2 hj m k
    · exact (ne_of_not_mem_badSet h2.1.2 hi k m).symm
    · exact (ne_of_not_mem_badSet h2.2 hi k m).symm
    · exact absurd rfl hij

lemma generic_drop {b v : Fin 3 → ℝ} (h : Generic b v) (k : Fin 3) :
    Generic (drop k b) (drop k v) :=
  ⟨fun _ hi m => h.1 _ hi m, fun _ _ hij hi hj m l =>
    h.2 _ _ (fun e => hij (Fin.succAbove_right_injective e)) hi hj m l⟩

/-- Some time at which the point of the line has no integer coordinate. -/
lemma trav_nonempty {n : ℕ} {b v : Fin n → ℝ} (h : Generic b v) : (trav b v).Nonempty := by
  have hS : (⋃ i, range (fun m : ℤ => ((m : ℝ) - b i) / v i)).Countable :=
    countable_iUnion fun i => countable_range _
  obtain ⟨t, ht⟩ := exists_not_mem_of_countable hS
  have hni : ∀ i (m : ℤ), b i + t * v i ≠ m := by
    intro i m hm
    by_cases hv : v i = 0
    · rw [hv, mul_zero, add_zero] at hm
      exact h.1 i hv m hm
    · apply ht
      refine mem_iUnion.2 ⟨i, m, ?_⟩
      simp only
      rw [← hm]
      field_simp
      ring
  refine ⟨fun i => ⌊b i + t * v i⌋, t, fun i => ⟨?_, ?_⟩⟩
  · exact lt_of_le_of_ne (Int.floor_le _) (hni i _).symm
  · exact Int.lt_floor_add_one _

/-! ### Easy properties -/

lemma digitizes_trav {n : ℕ} (b v : Fin n → ℝ) : Digitizes (trav b v) b v := by
  intro z hz
  obtain ⟨t, ht⟩ := hz
  refine ⟨b + t • v, fun i => ?_, t, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨(ht i).1.le, (ht i).2.le⟩

lemma convex_trav {n : ℕ} (b v : Fin n → ℝ) :
    trav b v = {z | toReal z ∈ convexHull ℝ (toReal '' trav b v)} := by
  ext z
  constructor
  · intro hz
    exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩
  · intro hz
    let C : Set (Fin n → ℝ) :=
      {x | ∃ t : ℝ, ∀ i, x i < b i + t * v i ∧ b i + t * v i < x i + 1}
    have hC : Convex ℝ C := by
      refine convex_iff_forall_pos.mpr ?_
      intro x hx y hy a c ha hc hac
      obtain ⟨t, ht⟩ := hx
      obtain ⟨s, hs⟩ := hy
      refine ⟨a * t + c * s, fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e : b i + (a * t + c * s) * v i = a * (b i + t * v i) + c * (b i + s * v i) := by
        linear_combination (-(b i)) * hac
      rw [e]
      obtain ⟨h1, h2⟩ := ht i
      obtain ⟨h3, h4⟩ := hs i
      constructor
      · nlinarith [mul_pos ha (sub_pos.2 h1), mul_pos hc (sub_pos.2 h3)]
      · nlinarith [mul_pos ha (sub_pos.2 h2), mul_pos hc (sub_pos.2 h4)]
    have hsub : toReal '' trav b v ⊆ C := by
      rintro _ ⟨w, ⟨t, ht⟩, rfl⟩
      exact ⟨t, ht⟩
    exact convexHull_min hsub hC hz

/-- Two cells of the traversal on the same layer coincide (coordinates are monotone in time). -/
lemma layer_unique {n : ℕ} {b v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) {z w : Fin n → ℤ}
    (hz : z ∈ trav b v) (hw : w ∈ trav b v) (h : ∑ i, z i = ∑ i, w i) : z = w := by
  have key : ∀ {z w : Fin n → ℤ}, ∑ i, z i = ∑ i, w i → ∀ t s : ℝ, t ≤ s →
      (∀ i, (z i : ℝ) < b i + t * v i ∧ b i + t * v i < z i + 1) →
      (∀ i, (w i : ℝ) < b i + s * v i ∧ b i + s * v i < w i + 1) → z = w := by
    intro z w h t s hts ht hs
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), z i ≤ w i := by
      intro i _
      have h1 := (ht i).1
      have h2 := (hs i).2
      have h3 : t * v i ≤ s * v i := mul_le_mul_of_nonneg_right hts (hv i)
      have h4 : (z i : ℝ) < w i + 1 := by linarith
      have h5 : z i < w i + 1 := by exact_mod_cast h4
      omega
    funext i
    exact (Finset.sum_eq_sum_iff_of_le hle).mp h i (Finset.mem_univ i)
  obtain ⟨t, ht⟩ := hz
  obtain ⟨s, hs⟩ := hw
  rcases le_total t s with hts | hst
  · exact key h t s hts ht hs
  · exact (key h.symm s t hst hs ht).symm

/-! ### The next and previous cells -/

open Filter Topology in
/-- After each cell the line enters exactly one neighbour (the first coordinate to cross). -/
lemma succ_mem {n : ℕ} {b v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (hg : Generic b v) {z : Fin n → ℤ} (hz : z ∈ trav b v) :
    ∃ i, z + unit i ∈ trav b v := by
  classical
  obtain ⟨t₀, ht₀⟩ := hz
  set S := Finset.univ.filter (fun i => 0 < v i) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, by simp [hS, hi]⟩
  set s : Fin n → ℝ := fun i => ((z i : ℝ) + 1 - b i) / v i with hs
  obtain ⟨i, hiS, hmin⟩ := S.exists_min_image s hSne
  have hvi : 0 < v i := by simpa [hS] using hiS
  have hsv : ∀ j, 0 < v j → s j * v j = (z j : ℝ) + 1 - b j := fun j hj =>
    div_mul_cancel₀ _ hj.ne'
  have hlt : ∀ j, j ≠ i → 0 < v j → s i < s j := by
    intro j hji hvj
    have hjS : j ∈ S := by simp [hS, hvj]
    refine lt_of_le_of_ne (hmin j hjS) ?_
    have := hg.2 i j (Ne.symm hji) hvi hvj (z i + 1) (z j + 1)
    push_cast at this
    exact this
  have ht₀s : t₀ < s i := by
    have h := (ht₀ i).2
    rw [hs, lt_div_iff₀ hvi]
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (s i),
      s i < t ∧ t < s i + 1 / v i ∧ ∀ j, j ≠ i → 0 < v j → t < s j := by
    refine Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and ?_ ?_)
    · have : 0 < 1 / v i := by positivity
      exact nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    · rw [Filter.eventually_all]
      intro j
      by_cases hj : j ≠ i ∧ 0 < v j
      · exact nhdsWithin_le_nhds ((eventually_lt_nhds (hlt j hj.1 hj.2)).mono
          fun t ht _ _ => ht)
      · exact Filter.Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hj
  obtain ⟨t, hst, hts, htj⟩ := hev.exists
  refine ⟨i, t, fun j => ?_⟩
  have htt : t₀ ≤ t := by linarith
  simp only [unit, Pi.add_apply, Pi.single_apply]
  by_cases hji : j = i
  · subst hji
    simp only [if_true]
    push_cast
    have h1 : s j * v j < t * v j := mul_lt_mul_of_pos_right hst hvi
    have h2 : t * v j < (s j + 1 / v j) * v j := mul_lt_mul_of_pos_right hts hvi
    rw [add_mul, one_div_mul_cancel hvi.ne'] at h2
    rw [hsv j hvi] at h1 h2
    constructor <;> linarith
  · simp only [hji, if_false]
    push_cast
    have hlow : t₀ * v j ≤ t * v j := mul_le_mul_of_nonneg_right htt (hv j)
    have h0 := ht₀ j
    refine ⟨by linarith [h0.1], ?_⟩
    rcases (hv j).lt_or_eq with hvj | hvj
    · have h3 : t * v j < s j * v j := mul_lt_mul_of_pos_right (htj j hji hvj) hvj
      rw [hsv j hvj] at h3
      linarith
    · rw [← hvj] at h0 ⊢
      simpa using h0.2

open Filter Topology in
/-- Before each cell the line comes from a neighbour. -/
lemma pred_mem {n : ℕ} {b v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (hg : Generic b v) {z : Fin n → ℤ} (hz : z ∈ trav b v) :
    ∃ i, z - unit i ∈ trav b v := by
  classical
  obtain ⟨t₀, ht₀⟩ := hz
  set S := Finset.univ.filter (fun i => 0 < v i) with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, by simp [hS, hi]⟩
  set s : Fin n → ℝ := fun i => ((z i : ℝ) - b i) / v i with hs
  obtain ⟨i, hiS, hmax⟩ := S.exists_max_image s hSne
  have hvi : 0 < v i := by simpa [hS] using hiS
  have hsv : ∀ j, 0 < v j → s j * v j = (z j : ℝ) - b j := fun j hj =>
    div_mul_cancel₀ _ hj.ne'
  have hlt : ∀ j, j ≠ i → 0 < v j → s j < s i := by
    intro j hji hvj
    have hjS : j ∈ S := by simp [hS, hvj]
    refine lt_of_le_of_ne (hmax j hjS) ?_
    exact hg.2 j i hji hvj hvi (z j) (z i)
  have ht₀s : s i < t₀ := by
    have h := (ht₀ i).1
    rw [hs, div_lt_iff₀ hvi]
    linarith
  have hev : ∀ᶠ t in 𝓝[<] (s i),
      t < s i ∧ s i - 1 / v i < t ∧ ∀ j, j ≠ i → 0 < v j → s j < t := by
    refine Filter.Eventually.and self_mem_nhdsWithin (Filter.Eventually.and ?_ ?_)
    · have : 0 < 1 / v i := by positivity
      exact nhdsWithin_le_nhds (eventually_gt_nhds (by linarith))
    · rw [Filter.eventually_all]
      intro j
      by_cases hj : j ≠ i ∧ 0 < v j
      · exact nhdsWithin_le_nhds ((eventually_gt_nhds (hlt j hj.1 hj.2)).mono
          fun t ht _ _ => ht)
      · exact Filter.Eventually.of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ hj
  obtain ⟨t, hst, hts, htj⟩ := hev.exists
  refine ⟨i, t, fun j => ?_⟩
  have htt : t ≤ t₀ := by linarith
  simp only [unit, Pi.sub_apply, Pi.single_apply]
  by_cases hji : j = i
  · subst hji
    simp only [if_true]
    push_cast
    have h1 : t * v j < s j * v j := mul_lt_mul_of_pos_right hst hvi
    have h2 : (s j - 1 / v j) * v j < t * v j := mul_lt_mul_of_pos_right hts hvi
    rw [sub_mul, one_div_mul_cancel hvi.ne'] at h2
    rw [hsv j hvi] at h1 h2
    constructor <;> linarith
  · simp only [hji, if_false]
    push_cast
    have hup : t * v j ≤ t₀ * v j := mul_le_mul_of_nonneg_right htt (hv j)
    have h0 := ht₀ j
    refine ⟨?_, by linarith [h0.2]⟩
    rcases (hv j).lt_or_eq with hvj | hvj
    · have h3 : s j * v j < t * v j := mul_lt_mul_of_pos_right (htj j hji hvj) hvj
      rw [hsv j hvj] at h3
      linarith
    · rw [← hvj] at h0 ⊢
      simpa using h0.1

/-! ### Minimal connectedness -/

lemma sum_add_unit {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    ∑ j, (z + unit i) j = ∑ j, z j + 1 := by
  simp [unit, Finset.sum_add_distrib]

lemma sum_sub_unit {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    ∑ j, (z - unit i) j = ∑ j, z j - 1 := by
  simp [unit, Finset.sum_sub_distrib]

lemma adjacent_add_unit {n : ℕ} (z : Fin n → ℤ) (i : Fin n) : Adjacent z (z + unit i) :=
  ⟨i, by simp [unit], fun j hj => by simp [unit, hj]⟩

lemma adjacent_symm {n : ℕ} {z w : Fin n → ℤ} (h : Adjacent z w) : Adjacent w z := by
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, by rw [abs_sub_comm]; exact hi, fun j hji => (hj j hji).symm⟩

lemma onePerLayer_trav {n : ℕ} {b v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (hg : Generic b v) : OnePerLayer (trav b v) := by
  obtain ⟨z₀, hz₀⟩ := trav_nonempty hg
  have up : ∀ k : ℕ, ∃ z ∈ trav b v, ∑ i, z i = ∑ i, z₀ i + k := by
    intro k
    induction k with
    | zero => exact ⟨z₀, hz₀, by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, hzs⟩ := ih
      obtain ⟨i, hi⟩ := succ_mem hv hpos hg hz
      refine ⟨z + unit i, hi, ?_⟩
      rw [sum_add_unit, hzs]
      push_cast
      ring
  have down : ∀ k : ℕ, ∃ z ∈ trav b v, ∑ i, z i = ∑ i, z₀ i - k := by
    intro k
    induction k with
    | zero => exact ⟨z₀, hz₀, by simp⟩
    | succ k ih =>
      obtain ⟨z, hz, hzs⟩ := ih
      obtain ⟨i, hi⟩ := pred_mem hv hpos hg hz
      refine ⟨z - unit i, hi, ?_⟩
      rw [sum_sub_unit, hzs]
      push_cast
      ring
  intro N
  have hex : ∃ z ∈ trav b v, ∑ i, z i = N := by
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (N - ∑ i, z₀ i)
    · obtain ⟨z, hz, hzs⟩ := up k
      exact ⟨z, hz, by rw [hzs]; omega⟩
    · obtain ⟨z, hz, hzs⟩ := down k
      exact ⟨z, hz, by rw [hzs]; omega⟩
  obtain ⟨z, hz, hzs⟩ := hex
  exact ⟨z, ⟨hz, hzs⟩, fun w hw => layer_unique hv hw.1 hz (by rw [hw.2, hzs])⟩

lemma connected_trav {n : ℕ} {b v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (hg : Generic b v) : IsCellConnected (trav b v) := by
  have walk : ∀ k : ℕ, ∀ z ∈ trav b v, ∀ w ∈ trav b v, ∑ i, w i = ∑ i, z i + k →
      Relation.ReflTransGen (fun a c => a ∈ trav b v ∧ c ∈ trav b v ∧ Adjacent a c) z w := by
    intro k
    induction k with
    | zero =>
      intro z hz w hw h
      have : z = w := layer_unique hv hz hw (by simpa using h.symm)
      subst this
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro z hz w hw h
      obtain ⟨i, hi⟩ := succ_mem hv hpos hg hz
      refine Relation.ReflTransGen.head ⟨hz, hi, adjacent_add_unit z i⟩ (ih _ hi w hw ?_)
      rw [sum_add_unit, h]
      push_cast
      ring
  have hsymm : ∀ a c : Fin n → ℤ,
      Relation.ReflTransGen (fun a c => a ∈ trav b v ∧ c ∈ trav b v ∧ Adjacent a c) a c →
      Relation.ReflTransGen (fun a c => a ∈ trav b v ∧ c ∈ trav b v ∧ Adjacent a c) c a := by
    intro a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      exact Relation.ReflTransGen.head ⟨hst.2.1, hst.1, adjacent_symm hst.2.2⟩ ih
  intro z hz w hw
  rcases le_total (∑ i, z i) (∑ i, w i) with hle | hle
  · exact walk (∑ i, w i - ∑ i, z i).toNat z hz w hw (by omega)
  · exact hsymm _ _ (walk (∑ i, z i - ∑ i, w i).toNat w hw z hz (by omega))

/-! ### Projections -/

/-- Projecting the traversal of a generic line gives the traversal of the projected line. -/
lemma drop_trav {b v : Fin 3 → ℝ} (hg : Generic b v) (k : Fin 3) :
    drop k '' trav b v = trav (drop k b) (drop k v) := by
  ext p
  constructor
  · rintro ⟨z, ⟨t, ht⟩, rfl⟩
    exact ⟨t, fun i => ht (k.succAbove i)⟩
  · rintro ⟨t, ht⟩
    set U : Set ℝ := {s | ∀ i, (p i : ℝ) < drop k b i + s * drop k v i ∧
      drop k b i + s * drop k v i < p i + 1}
    have hUo : IsOpen U := by
      have hUeq : U = ⋂ i, ({s : ℝ | (p i : ℝ) < drop k b i + s * drop k v i} ∩
          {s | drop k b i + s * drop k v i < p i + 1}) := by
        ext s
        simp [U]
      rw [hUeq]
      refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
      · exact isOpen_lt continuous_const (by fun_prop)
      · exact isOpen_lt (by fun_prop) continuous_const
    set B : Set ℝ := {s | ∃ m : ℤ, b k + s * v k = m}
    have hB : B.Countable := by
      by_cases hv : v k = 0
      · have hBe : B = ∅ := by
          ext s
          simp only [B, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
          intro m
          rw [hv, mul_zero, add_zero]
          exact hg.1 k hv m
        rw [hBe]
        exact countable_empty
      · refine (countable_range (fun m : ℤ => ((m : ℝ) - b k) / v k)).mono ?_
        rintro s ⟨m, hm⟩
        refine ⟨m, ?_⟩
        simp only
        rw [← hm]
        field_simp
        ring
    obtain ⟨s, hsU, hsB⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hUo ⟨t, ht⟩
    refine ⟨Fin.insertNth k ⌊b k + s * v k⌋ p, ⟨s, fun j => ?_⟩, ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
      · rw [Fin.insertNth_apply_same]
        refine ⟨?_, Int.lt_floor_add_one _⟩
        refine lt_of_le_of_ne (Int.floor_le _) ?_
        intro h
        exact hsB ⟨_, h.symm⟩
      · rw [Fin.insertNth_apply_succAbove]
        exact hsU i
    · funext i
      simp [drop, Fin.insertNth_apply_succAbove]

/-- The traversal of a generic line in the plane is a standard arithmetic line. -/
lemma trav_two {b w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) (hg : Generic b w) :
    trav b w = {z | (w 1 * b 0 - w 0 * b 1 - w 1) ≤ w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) ∧
      w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) < (w 1 * b 0 - w 0 * b 1 - w 1) + w 0 + w 1} := by
  have h0 := hw 0
  have h1 := hw 1
  ext z
  simp only [trav, Set.mem_ofPred_eq, Fin.forall_fin_two]
  constructor
  · rintro ⟨t, ⟨a0, c0⟩, ⟨a1, c1⟩⟩
    have p1 := mul_le_mul_of_nonneg_left c0.le h1
    have p2 := mul_le_mul_of_nonneg_left a1.le h0
    have p3 := mul_le_mul_of_nonneg_left a0.le h1
    have p4 := mul_le_mul_of_nonneg_left c1.le h0
    refine ⟨by nlinarith, ?_⟩
    obtain ⟨i, hi⟩ := hpos
    fin_cases i
    · have q := mul_lt_mul_of_pos_left c1 hi
      simp only [Fin.zero_eta, Fin.isValue] at q
      nlinarith
    · have q := mul_lt_mul_of_pos_left a0 hi
      simp only [Fin.mk_one, Fin.isValue] at q
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hlo' : w 1 * b 0 - w 0 * b 1 - w 1 < w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) := by
      refine lt_of_le_of_ne hlo ?_
      intro heq
      rcases h0.lt_or_eq with hw0 | hw0 <;> rcases h1.lt_or_eq with hw1 | hw1
      · apply hg.2 0 1 (by decide) hw0 hw1 (z 0 + 1) (z 1)
        rw [div_eq_div_iff hw0.ne' hw1.ne']
        push_cast
        linarith
      · apply hg.1 1 hw1.symm (z 1)
        rw [← hw1] at heq
        have e : w 0 * ((z 1 : ℝ) - b 1) = 0 := by linarith
        have e2 := (mul_eq_zero.1 e).resolve_left hw0.ne'
        linarith
      · apply hg.1 0 hw0.symm (z 0 + 1)
        rw [← hw0] at heq
        have e : w 1 * ((z 0 : ℝ) + 1 - b 0) = 0 := by linarith
        have e2 := (mul_eq_zero.1 e).resolve_left hw1.ne'
        push_cast
        linarith
      · obtain ⟨i, hi⟩ := hpos
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue] at hi
          linarith
        · simp only [Fin.mk_one, Fin.isValue] at hi
          linarith
    rcases h0.lt_or_eq with hw0 | hw0 <;> rcases h1.lt_or_eq with hw1 | hw1
    · have k00 : ((z 0 : ℝ) - b 0) / w 0 < ((z 0 : ℝ) + 1 - b 0) / w 0 := by
        rw [div_lt_div_iff₀ hw0 hw0]; nlinarith
      have k11 : ((z 1 : ℝ) - b 1) / w 1 < ((z 1 : ℝ) + 1 - b 1) / w 1 := by
        rw [div_lt_div_iff₀ hw1 hw1]; nlinarith
      have k01 : ((z 0 : ℝ) - b 0) / w 0 < ((z 1 : ℝ) + 1 - b 1) / w 1 := by
        rw [div_lt_div_iff₀ hw0 hw1]; nlinarith
      have k10 : ((z 1 : ℝ) - b 1) / w 1 < ((z 0 : ℝ) + 1 - b 0) / w 0 := by
        rw [div_lt_div_iff₀ hw1 hw0]; nlinarith
      have hm := max_lt (lt_min k00 k01) (lt_min k10 k11)
      obtain ⟨t, ht1, ht2⟩ := exists_between hm
      refine ⟨t, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have q := lt_of_le_of_lt (le_max_left _ _) ht1
        rw [div_lt_iff₀ hw0] at q
        linarith
      · have q := lt_of_lt_of_le ht2 (min_le_left _ _)
        rw [lt_div_iff₀ hw0] at q
        linarith
      · have q := lt_of_le_of_lt (le_max_right _ _) ht1
        rw [div_lt_iff₀ hw1] at q
        linarith
      · have q := lt_of_lt_of_le ht2 (min_le_right _ _)
        rw [lt_div_iff₀ hw1] at q
        linarith
    · rw [← hw1] at hlo' hhi
      have u1 : (z 1 : ℝ) < b 1 := by nlinarith
      have u2 : b 1 < (z 1 : ℝ) + 1 := by nlinarith
      refine ⟨((z 0 : ℝ) + 1 / 2 - b 0) / w 0, ?_⟩
      have e : ((z 0 : ℝ) + 1 / 2 - b 0) / w 0 * w 0 = (z 0 : ℝ) + 1 / 2 - b 0 :=
        div_mul_cancel₀ _ hw0.ne'
      rw [← hw1]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by simp only [mul_zero, add_zero]; linarith,
        by simp only [mul_zero, add_zero]; linarith⟩⟩
    · rw [← hw0] at hlo' hhi
      have u1 : (z 0 : ℝ) < b 0 := by nlinarith
      have u2 : b 0 < (z 0 : ℝ) + 1 := by nlinarith
      refine ⟨((z 1 : ℝ) + 1 / 2 - b 1) / w 1, ?_⟩
      have e : ((z 1 : ℝ) + 1 / 2 - b 1) / w 1 * w 1 = (z 1 : ℝ) + 1 / 2 - b 1 :=
        div_mul_cancel₀ _ hw1.ne'
      rw [← hw0]
      refine ⟨⟨by simp only [mul_zero, add_zero]; linarith,
        by simp only [mul_zero, add_zero]; linarith⟩, ⟨by linarith, by linarith⟩⟩
    · obtain ⟨i, hi⟩ := hpos
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue] at hi
        linarith
      · simp only [Fin.mk_one, Fin.isValue] at hi
        linarith

lemma pos_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : w ≠ 0) : ∃ i, 0 < w i := by
  by_contra hc
  push Not at hc
  exact h (funext fun i => le_antisymm (hc i) (hw i))


/-! ### Arbitrary lines: the limit of slightly shifted generic lines -/

open Filter Topology

/-- The cells in the traversal of every slightly shifted line `b + ε u + ℝ v` for small `ε > 0`:
a consistent tie-break for lines through lattice points. -/
def limU {n : ℕ} (b u v : Fin n → ℝ) : Set (Fin n → ℤ) :=
  {z | ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ trav (b + ε • u) v}

/-- The shift direction used for the direction `v`. -/
noncomputable def pert {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if v i = 0 then 1 else ((i : ℕ) + 1 : ℝ) * v i

/-- Arbitrarily small shifts along `pert v` are generic. -/
lemma frequently_generic {n : ℕ} (b v : Fin n → ℝ) (_hv : ∀ i, 0 ≤ v i) :
    ∃ᶠ ε in 𝓝[>] (0 : ℝ), Generic (b + ε • pert v) v := by
  set B : Set ℝ := (⋃ i, range (fun m : ℤ => (m : ℝ) - b i)) ∪
    ⋃ i, ⋃ j, range (fun p : ℤ × ℤ => (((p.1 : ℝ) - b i) / v i - ((p.2 : ℝ) - b j) / v j) /
      (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)))
  have hB : B.Countable :=
    (countable_iUnion fun i => countable_range _).union
      (countable_iUnion fun i => countable_iUnion fun j => countable_range _)
  have hgood : ∀ ε, ε ∉ B → Generic (b + ε • pert v) v := by
    intro ε hε
    simp only [B, mem_union, not_or, mem_iUnion, mem_range, not_exists] at hε
    refine ⟨fun i hi m hm => ?_, fun i j hij hi hj m k hmk => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pert, hi, if_true, mul_one] at hm
      exact hε.1 i m (by linarith)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pert, hi.ne', hj.ne', if_false]
        at hmk
      have hij' : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≠ 0 := by
        rw [sub_ne_zero, Ne, Nat.cast_inj]
        exact fun e => hij (Fin.ext e)
      have h1 : ((m : ℝ) - b i) / v i =
          ((m : ℝ) - (b i + ε * ((((i : ℕ) : ℝ) + 1) * v i))) / v i + ε * (((i : ℕ) : ℝ) + 1) := by
        field_simp
        ring
      have h2 : ((k : ℝ) - b j) / v j =
          ((k : ℝ) - (b j + ε * ((((j : ℕ) : ℝ) + 1) * v j))) / v j + ε * (((j : ℕ) : ℝ) + 1) := by
        field_simp
        ring
      apply hε.2 i j (m, k)
      simp only
      rw [h1, h2, hmk, div_eq_iff hij']
      ring
  rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
  intro δ hδ
  obtain ⟨s, hs, hsB⟩ :=
    (hB.dense_compl ℝ).inter_open_nonempty (Ioo 0 δ) isOpen_Ioo (nonempty_Ioo.2 hδ)
  exact ⟨s, hs, hgood s hsB⟩

/-- Two distinct coordinates, not both still, give a nonzero cross term with the shift. -/
lemma pert_coeff_aux {n : ℕ} (v : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (h : v i ≠ 0 ∨ v j ≠ 0) : v j * pert v i - v i * pert v j ≠ 0 := by
  have hij' : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) ≠ 0 := by
    rw [sub_ne_zero, Ne, Nat.cast_inj]
    exact fun e => hij (Fin.ext e)
  unfold pert
  split_ifs with hi hj hj
  · simp [hi, hj] at h
  · simpa [hi] using hj
  · simpa [hj] using hi
  · have he : v j * ((((i : ℕ) : ℝ) + 1) * v i) - v i * ((((j : ℕ) : ℝ) + 1) * v j) =
        v i * v j * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero hi hj) hij'

/-- The shift is not parallel to any projected direction. -/
lemma pert_coeff_ne_zero (v : Fin 3 → ℝ) (_hv : ∀ i, 0 ≤ v i) (hdrop : ∀ k, drop k v ≠ 0)
    (k : Fin 3) : drop k v 1 * drop k (pert v) 0 - drop k v 0 * drop k (pert v) 1 ≠ 0 := by
  have key : drop k v 1 * drop k (pert v) 0 - drop k v 0 * drop k (pert v) 1 =
      v (k.succAbove 1) * pert v (k.succAbove 0) - v (k.succAbove 0) * pert v (k.succAbove 1) :=
    rfl
  rw [key]
  refine pert_coeff_aux v (fun e => ?_) ?_
  · exact absurd (Fin.succAbove_right_injective e) (by decide)
  · by_contra hc
    simp only [not_or, not_not] at hc
    apply hdrop k
    funext i
    fin_cases i
    · exact hc.1
    · exact hc.2

/-- Membership in the traversal through the entry and exit times of the moving coordinates. -/
lemma mem_trav_iff {n : ℕ} (c v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (z : Fin n → ℤ) :
    z ∈ trav c v ↔ (∀ i, v i = 0 → (z i : ℝ) < c i ∧ c i < z i + 1) ∧
      (∀ i j, 0 < v i → 0 < v j → ((z i : ℝ) - c i) / v i < ((z j : ℝ) + 1 - c j) / v j) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
    · have := ht i
      rw [hi, mul_zero, add_zero] at this
      exact this
    · have h1 := (ht i).1
      have h2 := (ht j).2
      calc ((z i : ℝ) - c i) / v i < t := by rw [div_lt_iff₀ hi]; linarith
        _ < ((z j : ℝ) + 1 - c j) / v j := by rw [lt_div_iff₀ hj]; linarith
  · rintro ⟨h0, h1⟩
    classical
    by_cases hne : (Finset.univ.filter (fun i => 0 < v i)).Nonempty
    · have hlt : (Finset.univ.filter (fun i => 0 < v i)).sup' hne
            (fun i => ((z i : ℝ) - c i) / v i) <
          (Finset.univ.filter (fun i => 0 < v i)).inf' hne
            (fun j => ((z j : ℝ) + 1 - c j) / v j) := by
        rw [Finset.sup'_lt_iff]
        intro i hi
        rw [Finset.lt_inf'_iff]
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact h1 i j hi hj
      obtain ⟨t, htL, htU⟩ := exists_between hlt
      refine ⟨t, fun i => ?_⟩
      rcases (hv i).eq_or_lt with h | h
      · have := h0 i h.symm
        rw [← h, mul_zero, add_zero]
        exact this
      · have hi : i ∈ Finset.univ.filter (fun i => 0 < v i) := by simp [h]
        have hL := lt_of_le_of_lt (Finset.le_sup' (fun i => ((z i : ℝ) - c i) / v i) hi) htL
        have hU := lt_of_lt_of_le htU (Finset.inf'_le (fun j => ((z j : ℝ) + 1 - c j) / v j) hi)
        rw [div_lt_iff₀ h] at hL
        rw [lt_div_iff₀ h] at hU
        constructor <;> linarith
    · refine ⟨0, fun i => ?_⟩
      have h : v i = 0 := by
        by_contra hne'
        exact hne ⟨i, by simp [lt_of_le_of_ne (hv i) (Ne.symm hne')]⟩
      rw [h, mul_zero, add_zero]
      exact h0 i h

/-- A comparison of two affine functions of `ε` is eventually decided as `ε → 0⁺`. -/
lemma evdec_affine (a p a' q : ℝ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε * p < a' + ε * q) ∨
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ (a + ε * p < a' + ε * q)) := by
  have hc1 : Continuous fun ε : ℝ => a + ε * p := by fun_prop
  have hc2 : Continuous fun ε : ℝ => a' + ε * q := by fun_prop
  rcases lt_trichotomy a a' with h | rfl | h
  · left
    have : ∀ᶠ ε in 𝓝 (0 : ℝ), a + ε * p < a' + ε * q :=
      hc1.continuousAt.eventually_lt hc2.continuousAt (by simpa using h)
    exact eventually_nhdsWithin_of_eventually_nhds this
  · by_cases hpq : p < q
    · left
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have := mul_lt_mul_of_pos_left hpq (show (0 : ℝ) < ε from hε)
      linarith
    · right
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have := mul_le_mul_of_nonneg_left (not_lt.mp hpq) (le_of_lt (show (0 : ℝ) < ε from hε))
      exact not_lt.mpr (by linarith)
  · right
    have : ∀ᶠ ε in 𝓝 (0 : ℝ), a' + ε * q < a + ε * p :=
      hc2.continuousAt.eventually_lt hc1.continuousAt (by simpa using h)
    exact eventually_nhdsWithin_of_eventually_nhds (this.mono fun ε hε => not_lt.mpr hε.le)

lemma evdec_and {l : Filter ℝ} {P Q : ℝ → Prop}
    (hP : (∀ᶠ x in l, P x) ∨ (∀ᶠ x in l, ¬ P x)) (hQ : (∀ᶠ x in l, Q x) ∨ (∀ᶠ x in l, ¬ Q x)) :
    (∀ᶠ x in l, P x ∧ Q x) ∨ (∀ᶠ x in l, ¬ (P x ∧ Q x)) := by
  rcases hP with hP | hP
  · rcases hQ with hQ | hQ
    · exact Or.inl (hP.and hQ)
    · exact Or.inr (hQ.mono fun x hx hpq => hx hpq.2)
  · exact Or.inr (hP.mono fun x hx hpq => hx hpq.1)

lemma evdec_forall {ι : Type*} [Finite ι] {l : Filter ℝ} {P : ι → ℝ → Prop}
    (h : ∀ i, (∀ᶠ x in l, P i x) ∨ (∀ᶠ x in l, ¬ P i x)) :
    (∀ᶠ x in l, ∀ i, P i x) ∨ (∀ᶠ x in l, ¬ ∀ i, P i x) := by
  by_cases hall : ∀ i, ∀ᶠ x in l, P i x
  · exact Or.inl (Filter.eventually_all.mpr hall)
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    rcases h i with h' | h'
    · exact absurd h' hi
    · exact Or.inr (h'.mono fun x hx hall => hx (hall i))

lemma evdec_imp {l : Filter ℝ} {p : Prop} {P : ℝ → Prop}
    (h : (∀ᶠ x in l, P x) ∨ (∀ᶠ x in l, ¬ P x)) :
    (∀ᶠ x in l, p → P x) ∨ (∀ᶠ x in l, ¬ (p → P x)) := by
  by_cases hp : p
  · rcases h with h | h
    · exact Or.inl (h.mono fun x hx _ => hx)
    · exact Or.inr (h.mono fun x hx hpx => hx (hpx hp))
  · exact Or.inl (Filter.Eventually.of_forall fun x hp' => absurd hp' hp)

/-- Membership of a cell in the traversal of the shifted line is eventually decided. -/
lemma trav_eventually_dec {n : ℕ} (b u v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (z : Fin n → ℤ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ trav (b + ε • u) v) ∨
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∉ trav (b + ε • u) v) := by
  have key : ∀ ε : ℝ, z ∈ trav (b + ε • u) v ↔
      (∀ i, v i = 0 → ((z i : ℝ) + ε * 0 < b i + ε * u i ∧
        b i + ε * u i < ((z i : ℝ) + 1) + ε * 0)) ∧
      (∀ i j, 0 < v i → 0 < v j → ((z i : ℝ) - b i) / v i + ε * (-u i / v i) <
        ((z j : ℝ) + 1 - b j) / v j + ε * (-u j / v j)) := by
    intro ε
    rw [mem_trav_iff _ _ hv]
    have e1 : ∀ i, ((z i : ℝ) - (b i + ε * u i)) / v i =
        ((z i : ℝ) - b i) / v i + ε * (-u i / v i) := fun i => by ring
    have e2 : ∀ j, ((z j : ℝ) + 1 - (b j + ε * u j)) / v j =
        ((z j : ℝ) + 1 - b j) / v j + ε * (-u j / v j) := fun j => by ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero, e1, e2]
  have hdec := evdec_and
    (evdec_forall fun i => evdec_imp (evdec_and (evdec_affine _ _ _ _) (evdec_affine _ _ _ _)))
    (evdec_forall fun i => evdec_forall fun j => evdec_imp (evdec_imp (evdec_affine _ _ _ _)))
    (l := 𝓝[>] (0 : ℝ)) (P := fun ε => ∀ i, v i = 0 → ((z i : ℝ) + ε * 0 < b i + ε * u i ∧
        b i + ε * u i < ((z i : ℝ) + 1) + ε * 0))
    (Q := fun ε => ∀ i j, 0 < v i → 0 < v j → ((z i : ℝ) - b i) / v i + ε * (-u i / v i) <
        ((z j : ℝ) + 1 - b j) / v j + ε * (-u j / v j))
  rcases hdec with h | h
  · exact Or.inl (h.mono fun ε hε => (key ε).mpr hε)
  · exact Or.inr (h.mono fun ε hε hm => hε ((key ε).mp hm))

/-- If arbitrarily small shifts put some cell of a finite set in the traversal, one of them is in
the limit. -/
lemma exists_mem_limU {n : ℕ} {b u v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (F : Finset (Fin n → ℤ))
    (h : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ z ∈ F, z ∈ trav (b + ε • u) v) : ∃ z ∈ F, z ∈ limU b u v := by
  by_contra hcon'
  have hcon : ∀ z ∈ F, z ∉ limU b u v := fun z hz hm => hcon' ⟨z, hz, hm⟩
  have hout : ∀ z ∈ F, ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∉ trav (b + ε • u) v := by
    intro z hz
    rcases trav_eventually_dec b u v hv z with h' | h'
    · exact (hcon z hz h').elim
    · exact h'
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ F, z ∉ trav (b + ε • u) v :=
    (Filter.eventually_all_finset F).mpr hout
  obtain ⟨ε, ⟨z, hz, hm⟩, hε⟩ := (h.and_eventually hall).exists
  exact hε z hz hm

/-- A strict inequality between continuous functions for all small `ε > 0` gives a non-strict one
at `0`. -/
lemma le_of_eventually_lt_nhdsGT {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < g ε) : f 0 ≤ g 0 := by
  have ht := ((hg.sub hf).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h0 : 0 ≤ (g - f) 0 := ge_of_tendsto ht (h.mono fun ε hε => (sub_pos.2 hε).le)
  simp only [Pi.sub_apply, sub_nonneg] at h0
  exact h0

lemma digitizes_limU {n : ℕ} (b u v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i) :
    Digitizes (limU b u v) b v := by
  intro z hz
  have hz' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ s : ℝ, ∀ i,
      (z i : ℝ) < b i + ε * u i + s * v i ∧ b i + ε * u i + s * v i < z i + 1 := by
    have hz0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ trav (b + ε • u) v := hz
    refine hz0.mono fun ε hε => ?_
    obtain ⟨s, hs⟩ := hε
    refine ⟨s, fun i => ?_⟩
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs i
  have hst : ∀ i, v i = 0 → (z i : ℝ) ≤ b i ∧ b i ≤ z i + 1 := by
    intro i hi
    constructor
    · have := le_of_eventually_lt_nhdsGT (f := fun _ => (z i : ℝ)) (g := fun ε => b i + ε * u i)
        (by fun_prop) (by fun_prop) (hz'.mono fun ε hε => by
          obtain ⟨s, hs⟩ := hε
          have h1 := (hs i).1
          rw [hi, mul_zero, add_zero] at h1
          exact h1)
      simpa using this
    · have := le_of_eventually_lt_nhdsGT (f := fun ε => b i + ε * u i) (g := fun _ => (z i : ℝ) + 1)
        (by fun_prop) (by fun_prop) (hz'.mono fun ε hε => by
          obtain ⟨s, hs⟩ := hε
          have h1 := (hs i).2
          rw [hi, mul_zero, add_zero] at h1
          exact h1)
      simpa using this
  have hmv : ∀ k i, 0 < v k → 0 < v i →
      ((z k : ℝ) - b k) * v i ≤ ((z i : ℝ) + 1 - b i) * v k := by
    intro k i hk hi
    have := le_of_eventually_lt_nhdsGT (f := fun ε => ((z k : ℝ) - b k - ε * u k) * v i)
      (g := fun ε => ((z i : ℝ) + 1 - b i - ε * u i) * v k) (by fun_prop) (by fun_prop)
      (hz'.mono fun ε hε => by
        obtain ⟨s, hs⟩ := hε
        have h1 := (hs k).1
        have h2 := (hs i).2
        have e1 : ((z k : ℝ) - b k - ε * u k) * v i < (s * v k) * v i :=
          mul_lt_mul_of_pos_right (by linarith) hi
        have e2 : (s * v i) * v k < ((z i : ℝ) + 1 - b i - ε * u i) * v k :=
          mul_lt_mul_of_pos_right (by linarith) hk
        have e3 : (s * v k) * v i = (s * v i) * v k := by ring
        linarith)
    simpa using this
  obtain ⟨j, hj⟩ := hpos
  let M : Finset (Fin n) := Finset.univ.filter (fun i => 0 < v i)
  have hM : M.Nonempty := ⟨j, by simp [M, hj]⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = M.sup' hM (fun i => ((z i : ℝ) - b i) / v i) := ⟨_, rfl⟩
  refine ⟨b + t • v, fun i => ?_, t, rfl⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases (hv i).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, add_zero]
    exact hst i h0.symm
  · have hiM : i ∈ M := by simp [M, h0]
    constructor
    · have hle : ((z i : ℝ) - b i) / v i ≤ t := by
        rw [ht]
        exact Finset.le_sup' (fun i => ((z i : ℝ) - b i) / v i) hiM
      rw [div_le_iff₀ h0] at hle
      linarith
    · have hle : t ≤ ((z i : ℝ) + 1 - b i) / v i := by
        rw [ht]
        refine Finset.sup'_le _ _ fun k hk => ?_
        have hk' : 0 < v k := by simpa [M] using hk
        rw [div_le_div_iff₀ hk' h0]
        exact hmv k i hk' h0
      rw [le_div_iff₀ h0] at hle
      linarith

lemma convex_limU {n : ℕ} (b u v : Fin n → ℝ) :
    limU b u v = {z | toReal z ∈ convexHull ℝ (toReal '' limU b u v)} := by
  ext z
  constructor
  · intro hz
    exact subset_convexHull ℝ _ ⟨z, hz, rfl⟩
  · intro hz
    rw [convexHull_eq_union_convexHull_finite_subsets] at hz
    simp only [mem_iUnion] at hz
    obtain ⟨T, hT, hzT⟩ := hz
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ T, x ∈ toReal '' trav (b + ε • u) v := by
      rw [Filter.eventually_all_finset]
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hT hx
      have hw0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ∈ trav (b + ε • u) v := hw
      exact hw0.mono fun ε hε => ⟨w, hε, rfl⟩
    show ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ trav (b + ε • u) v
    refine hev.mono fun ε hε => ?_
    rw [convex_trav (b + ε • u) v]
    exact convexHull_mono (fun x hx => hε x hx) hzT

/-- Two cells of the limit on the same layer coincide. -/
lemma limU_layer_unique {n : ℕ} {b u v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) {z w : Fin n → ℤ}
    (hz : z ∈ limU b u v) (hw : w ∈ limU b u v) (h : ∑ i, z i = ∑ i, w i) : z = w := by
  simp only [limU, Set.mem_ofPred_eq] at hz hw
  obtain ⟨ε, hzε, hwε⟩ := (Filter.Eventually.and hz hw).exists
  exact layer_unique hv hzε hwε h

/-- For shifts `0 < ε < 1`, the cells of a layer in the traversal lie in a fixed finite set. -/
lemma layer_finite {n : ℕ} {b u v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (N : ℤ) : ∃ F : Finset (Fin n → ℤ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ z ∈ trav (b + ε • u) v,
      ∑ i, z i = N → z ∈ F := by
  set K : ℝ := |(N : ℝ)| + ∑ i, |b i| + ∑ i, |u i| + n with hK
  set R : ℝ := K / ∑ i, v i with hR
  set M : Fin n → ℝ := fun i => |b i| + |u i| + R * v i with hM
  refine ⟨Finset.Icc (fun i => -⌈M i⌉ - 1) (fun i => ⌈M i⌉), ?_⟩
  intro ε hε0 hε1 z hz hzN
  obtain ⟨t, ht⟩ := hz
  have ht' : ∀ i, (z i : ℝ) < b i + ε * u i + t * v i ∧ b i + ε * u i + t * v i < z i + 1 := by
    intro i
    have := ht i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this
  have hSv : 0 < ∑ i, v i := by
    obtain ⟨i, hi⟩ := hpos
    exact Finset.sum_pos' (fun j _ => hv j) ⟨i, Finset.mem_univ _, hi⟩
  have hN : ∑ i, ((z i : ℝ)) = N := by
    rw [← hzN]
    push_cast
    rfl
  have hexp : ∑ i, (b i + ε * u i + t * v i) = ∑ i, b i + ε * ∑ i, u i + t * ∑ i, v i := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum1 : (N : ℝ) ≤ ∑ i, b i + ε * ∑ i, u i + t * ∑ i, v i := by
    have : ∑ i, ((z i : ℝ)) ≤ ∑ i, (b i + ε * u i + t * v i) :=
      Finset.sum_le_sum fun i _ => (ht' i).1.le
    rw [hexp, hN] at this
    exact this
  have hsum2 : ∑ i, b i + ε * ∑ i, u i + t * ∑ i, v i ≤ N + n := by
    have : ∑ i, (b i + ε * u i + t * v i) ≤ ∑ i, ((z i : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => (ht' i).2.le
    rw [hexp, Finset.sum_add_distrib, hN] at this
    simpa using this
  have hb := abs_le.mp (Finset.abs_sum_le_sum_abs (fun i => b i) Finset.univ)
  have hu := abs_le.mp (Finset.abs_sum_le_sum_abs (fun i => u i) Finset.univ)
  have hU0 : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hNa := abs_le.mp (le_refl |(N : ℝ)|)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hεu1 : ε * ∑ i, u i ≤ ∑ i, |u i| := by
    nlinarith [mul_le_mul_of_nonneg_left hu.2 hε0.le]
  have hεu2 : -∑ i, |u i| ≤ ε * ∑ i, u i := by
    nlinarith [mul_le_mul_of_nonneg_left hu.1 hε0.le]
  have htR : t ≤ R := by
    rw [hR, le_div_iff₀ hSv]
    linarith
  have htR' : -R ≤ t := by
    rw [hR, neg_div', div_le_iff₀ hSv]
    linarith
  rw [Finset.mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · intro i
    have h1 := (ht' i).2
    have h2 : -R * v i ≤ t * v i := mul_le_mul_of_nonneg_right htR' (hv i)
    have h3 : -|u i| ≤ ε * u i := by
      have := neg_abs_le (u i)
      have := le_abs_self (u i)
      nlinarith [abs_nonneg (u i)]
    have h4 := neg_abs_le (b i)
    have h5 := Int.le_ceil (M i)
    have h6 : -(⌈M i⌉ : ℝ) - 1 < z i := by
      simp only [hM] at h5
      nlinarith
    have h7 : -⌈M i⌉ - 1 < z i := by exact_mod_cast h6
    omega
  · intro i
    have h1 := (ht' i).1
    have h2 : t * v i ≤ R * v i := mul_le_mul_of_nonneg_right htR (hv i)
    have h3 : ε * u i ≤ |u i| := by
      have := neg_abs_le (u i)
      have := le_abs_self (u i)
      nlinarith [abs_nonneg (u i)]
    have h4 := le_abs_self (b i)
    have h5 := Int.le_ceil (M i)
    have h6 : (z i : ℝ) < ⌈M i⌉ := by
      simp only [hM] at h5
      nlinarith
    have h7 : z i < ⌈M i⌉ := by exact_mod_cast h6
    omega

lemma onePerLayer_limU {n : ℕ} {b u v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), Generic (b + ε • u) v) : OnePerLayer (limU b u v) := by
  classical
  intro N
  obtain ⟨F, hF⟩ := layer_finite (b := b) (u := u) hv hpos N
  have hfr : ∃ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ z ∈ F.filter (fun z => ∑ i, z i = N), z ∈ trav (b + ε • u) v := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
    refine (hfreq.and_eventually h1).mono ?_
    rintro ε ⟨hg, hε⟩
    obtain ⟨z, ⟨hz, hzN⟩, _⟩ := onePerLayer_trav hv hpos hg N
    exact ⟨z, Finset.mem_filter.2 ⟨hF ε hε.1 hε.2 z hz hzN, hzN⟩, hz⟩
  obtain ⟨z, hzF, hz⟩ := exists_mem_limU hv _ hfr
  have hzN := (Finset.mem_filter.1 hzF).2
  exact ⟨z, ⟨hz, hzN⟩, fun w hw => limU_layer_unique hv hw.1 hz (by rw [hw.2, hzN])⟩

/-- Cells of the limit on consecutive layers are adjacent. -/
lemma adjacent_limU {n : ℕ} {b u v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), Generic (b + ε • u) v) {z w : Fin n → ℤ}
    (hz : z ∈ limU b u v) (hw : w ∈ limU b u v) (h : ∑ i, w i = ∑ i, z i + 1) :
    Adjacent z w := by
  simp only [limU, Set.mem_ofPred_eq] at hz hw
  obtain ⟨ε, hg, hzε, hwε⟩ := (hfreq.and_eventually (Filter.Eventually.and hz hw)).exists
  obtain ⟨i, hi⟩ := succ_mem hv hpos hg hzε
  have e : z + unit i = w := layer_unique hv hi hwε (by rw [sum_add_unit, h])
  rw [← e]
  exact adjacent_add_unit z i

lemma connected_limU {n : ℕ} {b u v : Fin n → ℝ} (hv : ∀ i, 0 ≤ v i) (hpos : ∃ i, 0 < v i)
    (hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), Generic (b + ε • u) v) : IsCellConnected (limU b u v) := by
  have walk : ∀ k : ℕ, ∀ z ∈ limU b u v, ∀ w ∈ limU b u v, ∑ i, w i = ∑ i, z i + k →
      Relation.ReflTransGen
        (fun a c => a ∈ limU b u v ∧ c ∈ limU b u v ∧ Adjacent a c) z w := by
    intro k
    induction k with
    | zero =>
      intro z hz w hw h
      have : z = w := limU_layer_unique hv hz hw (by simpa using h.symm)
      subst this
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro z hz w hw h
      obtain ⟨c, ⟨hc, hcs⟩, _⟩ := onePerLayer_limU hv hpos hfreq (∑ i, z i + 1)
      refine Relation.ReflTransGen.head ⟨hz, hc, adjacent_limU hv hpos hfreq hz hc hcs⟩
        (ih _ hc w hw ?_)
      rw [hcs, h]
      push_cast
      ring
  have hsymm : ∀ a c : Fin n → ℤ,
      Relation.ReflTransGen
        (fun a c => a ∈ limU b u v ∧ c ∈ limU b u v ∧ Adjacent a c) a c →
      Relation.ReflTransGen
        (fun a c => a ∈ limU b u v ∧ c ∈ limU b u v ∧ Adjacent a c) c a := by
    intro a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      exact Relation.ReflTransGen.head ⟨hst.2.1, hst.1, adjacent_symm hst.2.2⟩ ih
  intro z hz w hw
  rcases le_total (∑ i, z i) (∑ i, w i) with hle | hle
  · exact walk (∑ i, w i - ∑ i, z i).toNat z hz w hw (by omega)
  · exact hsymm _ _ (walk (∑ i, z i - ∑ i, w i).toNat w hw z hz (by omega))

/-- The planar traversal of any line is the open arithmetic strip. -/
lemma trav_two_open {b w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) :
    trav b w = {z | (w 1 * b 0 - w 0 * b 1 - w 1) < w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) ∧
      w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) < (w 1 * b 0 - w 0 * b 1 - w 1) + w 0 + w 1} := by
  have h0 := hw 0
  have h1 := hw 1
  ext z
  simp only [trav, Set.mem_ofPred_eq, Fin.forall_fin_two]
  constructor
  · rintro ⟨t, ⟨a0, c0⟩, ⟨a1, c1⟩⟩
    have p1 := mul_le_mul_of_nonneg_left c0.le h1
    have p2 := mul_le_mul_of_nonneg_left a1.le h0
    have p3 := mul_le_mul_of_nonneg_left a0.le h1
    have p4 := mul_le_mul_of_nonneg_left c1.le h0
    obtain ⟨i, hi⟩ := hpos
    fin_cases i
    · have q := mul_lt_mul_of_pos_left c1 hi
      have q' := mul_lt_mul_of_pos_left a1 hi
      simp only [Fin.zero_eta, Fin.isValue] at q q'
      constructor <;> nlinarith
    · have q := mul_lt_mul_of_pos_left a0 hi
      have q' := mul_lt_mul_of_pos_left c0 hi
      simp only [Fin.mk_one, Fin.isValue] at q q'
      constructor <;> nlinarith
  · rintro ⟨hlo', hhi⟩
    rcases h0.lt_or_eq with hw0 | hw0 <;> rcases h1.lt_or_eq with hw1 | hw1
    · have k00 : ((z 0 : ℝ) - b 0) / w 0 < ((z 0 : ℝ) + 1 - b 0) / w 0 := by
        rw [div_lt_div_iff₀ hw0 hw0]; nlinarith
      have k11 : ((z 1 : ℝ) - b 1) / w 1 < ((z 1 : ℝ) + 1 - b 1) / w 1 := by
        rw [div_lt_div_iff₀ hw1 hw1]; nlinarith
      have k01 : ((z 0 : ℝ) - b 0) / w 0 < ((z 1 : ℝ) + 1 - b 1) / w 1 := by
        rw [div_lt_div_iff₀ hw0 hw1]; nlinarith
      have k10 : ((z 1 : ℝ) - b 1) / w 1 < ((z 0 : ℝ) + 1 - b 0) / w 0 := by
        rw [div_lt_div_iff₀ hw1 hw0]; nlinarith
      have hm := max_lt (lt_min k00 k01) (lt_min k10 k11)
      obtain ⟨t, ht1, ht2⟩ := exists_between hm
      refine ⟨t, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have q := lt_of_le_of_lt (le_max_left _ _) ht1
        rw [div_lt_iff₀ hw0] at q
        linarith
      · have q := lt_of_lt_of_le ht2 (min_le_left _ _)
        rw [lt_div_iff₀ hw0] at q
        linarith
      · have q := lt_of_le_of_lt (le_max_right _ _) ht1
        rw [div_lt_iff₀ hw1] at q
        linarith
      · have q := lt_of_lt_of_le ht2 (min_le_right _ _)
        rw [lt_div_iff₀ hw1] at q
        linarith
    · rw [← hw1] at hlo' hhi
      have u1 : (z 1 : ℝ) < b 1 := by nlinarith
      have u2 : b 1 < (z 1 : ℝ) + 1 := by nlinarith
      refine ⟨((z 0 : ℝ) + 1 / 2 - b 0) / w 0, ?_⟩
      have e : ((z 0 : ℝ) + 1 / 2 - b 0) / w 0 * w 0 = (z 0 : ℝ) + 1 / 2 - b 0 :=
        div_mul_cancel₀ _ hw0.ne'
      rw [← hw1]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by simp only [mul_zero, add_zero]; linarith,
        by simp only [mul_zero, add_zero]; linarith⟩⟩
    · rw [← hw0] at hlo' hhi
      have u1 : (z 0 : ℝ) < b 0 := by nlinarith
      have u2 : b 0 < (z 0 : ℝ) + 1 := by nlinarith
      refine ⟨((z 1 : ℝ) + 1 / 2 - b 1) / w 1, ?_⟩
      have e : ((z 1 : ℝ) + 1 / 2 - b 1) / w 1 * w 1 = (z 1 : ℝ) + 1 / 2 - b 1 :=
        div_mul_cancel₀ _ hw1.ne'
      rw [← hw0]
      refine ⟨⟨by simp only [mul_zero, add_zero]; linarith,
        by simp only [mul_zero, add_zero]; linarith⟩, ⟨by linarith, by linarith⟩⟩
    · obtain ⟨i, hi⟩ := hpos
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue] at hi
        linarith
      · simp only [Fin.mk_one, Fin.isValue] at hi
        linarith

/-- Membership in the traversal of a shifted planar line. -/
lemma mem_trav_shift {b u w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i) (ε : ℝ)
    (z : Fin 2 → ℤ) : z ∈ trav (b + ε • u) w ↔
      (w 1 * b 0 - w 0 * b 1 - w 1) + ε * (w 1 * u 0 - w 0 * u 1) <
          w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) ∧
        w 1 * (z 0 : ℝ) - w 0 * (z 1 : ℝ) - (w 0 + w 1) <
          (w 1 * b 0 - w 0 * b 1 - w 1) + ε * (w 1 * u 0 - w 0 * u 1) := by
  rw [trav_two_open hw hpos]
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma tendsto_shift (a c : ℝ) : Tendsto (fun ε : ℝ => a + ε * c) (𝓝[>] 0) (𝓝 a) := by
  have h : Tendsto (fun ε : ℝ => a + ε * c) (𝓝 0) (𝓝 (a + 0 * c)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
  rw [zero_mul, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma eventually_strip_pos {μ c ω x : ℝ} (hc : 0 < c) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), μ + ε * c < x ∧ x - ω < μ + ε * c) ↔ (μ < x ∧ x ≤ μ + ω) := by
  have ht := tendsto_shift μ c
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_nhdsWithin_of_forall fun ε hε => hε
  constructor
  · intro h
    obtain ⟨ε, ⟨h1, _⟩, hε⟩ := (h.and hp).exists
    have hε' : 0 < ε * c := mul_pos hε hc
    refine ⟨by linarith, ?_⟩
    have := ge_of_tendsto ht (h.mono fun ε h => h.2.le)
    linarith
  · rintro ⟨h1, h2⟩
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ + ε * c < x := ht.eventually (gt_mem_nhds h1)
    have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x - ω < μ + ε * c := hp.mono fun ε hε => by
      have : 0 < ε * c := mul_pos hε hc
      linarith
    exact e1.and e2

lemma eventually_strip_neg {μ c ω x : ℝ} (hc : c < 0) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), μ + ε * c < x ∧ x - ω < μ + ε * c) ↔ (μ ≤ x ∧ x < μ + ω) := by
  have ht := tendsto_shift μ c
  have hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_nhdsWithin_of_forall fun ε hε => hε
  constructor
  · intro h
    obtain ⟨ε, ⟨_, h2⟩, hε⟩ := (h.and hp).exists
    have hε' : ε * c < 0 := mul_neg_of_pos_of_neg hε hc
    refine ⟨le_of_tendsto ht (h.mono fun ε h => h.1.le), by linarith⟩
  · rintro ⟨h1, h2⟩
    have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ + ε * c < x := hp.mono fun ε hε => by
      have : ε * c < 0 := mul_neg_of_pos_of_neg hε hc
      linarith
    have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x - ω < μ + ε * c :=
      ht.eventually (lt_mem_nhds (by linarith))
    exact e1.and e2

/-- In the plane the limit is a standard arithmetic line; the sign of the shift decides which
half-open convention. -/
lemma limU_two {b u w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) (hpos : ∃ i, 0 < w i)
    (hc : w 1 * u 0 - w 0 * u 1 ≠ 0) : IsDiscreteLine2 (limU b u w) w := by
  refine ⟨w 1 * b 0 - w 0 * b 1 - w 1, ?_⟩
  rcases hc.lt_or_gt with hneg | hpos'
  · left
    ext z
    simp only [limU, Set.mem_ofPred_eq]
    simp_rw [mem_trav_shift hw hpos]
    rw [eventually_strip_neg hneg]
    simp only [add_assoc]
  · right
    ext z
    simp only [limU, Set.mem_ofPred_eq]
    simp_rw [mem_trav_shift hw hpos]
    rw [eventually_strip_pos hpos']
    simp only [add_assoc]

lemma drop_add_smul (k : Fin 3) (b u : Fin 3 → ℝ) (ε : ℝ) :
    drop k (b + ε • u) = drop k b + ε • drop k u := by
  funext i
  rfl

lemma insertNth_drop (k : Fin 3) (z : Fin 3 → ℤ) : Fin.insertNth k (z k) (drop k z) = z := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove k j with rfl | ⟨i, rfl⟩
  · rw [Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    rfl

lemma drop_insertNth (k : Fin 3) (m : ℤ) (p : Fin 2 → ℤ) : drop k (Fin.insertNth k m p) = p := by
  funext i
  simp [drop, Fin.insertNth_apply_succAbove]

/-- Projecting the limit gives the limit of the projected lines. -/
lemma drop_limU {b u v : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hfreq : ∃ᶠ ε in 𝓝[>] (0 : ℝ), Generic (b + ε • u) v) (k : Fin 3)
    (hposk : ∃ i, 0 < drop k v i) :
    drop k '' limU b u v = limU (drop k b) (drop k u) (drop k v) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z ∈ trav (b + ε • u) v := hz
    refine hz'.mono fun ε hε => ?_
    obtain ⟨t, ht⟩ := hε
    exact ⟨t, fun i => ht (k.succAbove i)⟩
  · intro hp
    have hp' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p ∈ trav (drop k b + ε • drop k u) (drop k v) := hp
    obtain ⟨j, hj⟩ := hposk
    have ha : 0 < v (k.succAbove j) := hj
    obtain ⟨T, hT⟩ : ∃ T : ℝ,
        T = (|(p j : ℝ)| + 1 + |b (k.succAbove j)| + |u (k.succAbove j)|) / v (k.succAbove j) :=
      ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |b k| + |u k| + T * v k := ⟨_, rfl⟩
    let F : Finset (Fin 3 → ℤ) :=
      (Finset.Icc (-⌈M⌉ - 1) ⌈M⌉).image (fun m => Fin.insertNth k m p)
    have key : ∀ ε : ℝ, 0 < ε → ε < 1 → Generic (b + ε • u) v →
        p ∈ trav (drop k b + ε • drop k u) (drop k v) → ∃ z ∈ F, z ∈ trav (b + ε • u) v := by
      intro ε hε0 hε1 hg hpε
      rw [← drop_add_smul, ← drop_trav hg k] at hpε
      obtain ⟨z, hz, hzp⟩ := hpε
      refine ⟨z, ?_, hz⟩
      obtain ⟨t, ht⟩ := hz
      have hzj : z (k.succAbove j) = p j := by rw [← hzp]; rfl
      have hj1 := ht (k.succAbove j)
      have hk1 := ht k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj1 hk1
      rw [hzj] at hj1
      have hu1 : |ε * u (k.succAbove j)| ≤ |u (k.succAbove j)| := by
        rw [abs_mul, abs_of_pos hε0]
        exact mul_le_of_le_one_left (abs_nonneg _) hε1.le
      have hu2 : |ε * u k| ≤ |u k| := by
        rw [abs_mul, abs_of_pos hε0]
        exact mul_le_of_le_one_left (abs_nonneg _) hε1.le
      have hTa : T * v (k.succAbove j) =
          |(p j : ℝ)| + 1 + |b (k.succAbove j)| + |u (k.succAbove j)| := by
        rw [hT, div_mul_cancel₀ _ ha.ne']
      have htT : t * v (k.succAbove j) ≤ T * v (k.succAbove j) := by
        rw [hTa]
        linarith [le_abs_self (p j : ℝ), neg_abs_le (b (k.succAbove j)),
          neg_abs_le (ε * u (k.succAbove j))]
      have htT' : -T * v (k.succAbove j) ≤ t * v (k.succAbove j) := by
        rw [neg_mul, hTa]
        linarith [neg_abs_le (p j : ℝ), le_abs_self (b (k.succAbove j)),
          le_abs_self (ε * u (k.succAbove j))]
      have ht1 : t ≤ T := le_of_mul_le_mul_right htT ha
      have ht2 : -T ≤ t := le_of_mul_le_mul_right htT' ha
      have hc1 : t * v k ≤ T * v k := mul_le_mul_of_nonneg_right ht1 (hv k)
      have hc2 : -T * v k ≤ t * v k := mul_le_mul_of_nonneg_right ht2 (hv k)
      have hzM : (z k : ℝ) < M := by
        rw [hM]
        linarith [le_abs_self (b k), le_abs_self (ε * u k)]
      have hzM' : -M - 1 < (z k : ℝ) := by
        rw [hM]
        linarith [neg_abs_le (b k), neg_abs_le (ε * u k)]
      have hc := Int.le_ceil M
      have hzk : z k ∈ Finset.Icc (-⌈M⌉ - 1) ⌈M⌉ := by
        rw [Finset.mem_Icc]
        constructor
        · have : ((-⌈M⌉ - 1 : ℤ) : ℝ) < z k := by
            push_cast
            linarith
          exact_mod_cast this.le
        · have : (z k : ℝ) < (⌈M⌉ : ℝ) := by linarith
          exact_mod_cast this.le
      refine Finset.mem_image.2 ⟨z k, hzk, ?_⟩
      rw [← hzp]
      exact insertNth_drop k z
    have hfr : ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∃ z ∈ F, z ∈ trav (b + ε • u) v := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
        nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
      refine (hfreq.and_eventually ((h1.and h2).and hp')).mono ?_
      rintro ε ⟨hg, ⟨h0, h1⟩, hpε⟩
      exact key ε h0 h1 hg hpε
    obtain ⟨z, hzF, hzl⟩ := exists_mem_limU hv F hfr
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hzF
    exact ⟨_, hzl, drop_insertNth k m p⟩

end Sol76832

open Sol76832 in
theorem OMA.solution : type_of% @OMA.S_mo_76832.main := by
  intro v hv hdrop b
  have hpos : ∃ i, 0 < v i := by
    obtain ⟨i, hi⟩ := pos_of_ne_zero (fun i => hv _) (hdrop 0)
    exact ⟨_, hi⟩
  have hfreq := frequently_generic b v hv
  refine ⟨limU b (pert v) v, digitizes_limU b _ v hv hpos, connected_limU hv hpos hfreq,
    onePerLayer_limU hv hpos hfreq, fun k => ?_, convex_limU b _ v⟩
  have hvk : ∀ i, 0 ≤ OMA.S_mo_76832.drop k v i := fun i => hv _
  have hposk := pos_of_ne_zero hvk (hdrop k)
  rw [drop_limU hv hfreq k hposk]
  exact limU_two hvk hposk (pert_coeff_ne_zero v hv hdrop k)
