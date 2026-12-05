import OMAStatements.S_mo_144081

/-!
# Integer witnesses for the planar Steiner ratio

A strict violation persists after dilation and coordinatewise rounding of both
terminals and auxiliary points. Each rounded edge incurs at most four units of
length error, independently of the dilation. Both lengths in the grid problems
are ordinary finite minimum spanning lengths.

The density principle is due to A. O. Ivanov and A. A. Tuzhilin, *Branched
coverings and Steiner ratio*, Lemma 3.1 and Assertion 3.2, doi:10.1111/itor.12182.
The six-terminal cutoff uses the scope of J. H. Rubinstein and D. A. Thomas,
*The Steiner ratio conjecture for six points*, doi:10.1016/0097-3165(91)90073-P.
-/

namespace OMA.R_mo_144081_R1

open OMA.S_mo_144081
open Classical

/-- The integer-grid comparison for two through six terminals. -/
def H1 : Prop :=
  ∀ P Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → 2 ≤ P.card → P.card ≤ 6 →
    (∀ x ∈ Q, ∀ i : Fin 2, ∃ z : ℤ, x i = (z : ℝ)) →
    Real.sqrt 3 / 2 * mstLength P ≤ mstLength Q

/-- The integer-grid comparison for seven or more terminals when every auxiliary
point strictly increases the minimum spanning length upon removal. -/
def H2 : Prop :=
  ∀ P Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q → 7 ≤ P.card →
    (∀ x ∈ Q, ∀ i : Fin 2, ∃ z : ℤ, x i = (z : ℝ)) →
    (∀ x ∈ Q, x ∉ P → mstLength Q < mstLength (Q.erase x)) →
    Real.sqrt 3 / 2 * mstLength P ≤ mstLength Q

section GraphBounds

private theorem mst_attained (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P.Nonempty) :
    ∃ G : SimpleGraph P, G.Connected ∧ mstLength P =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : P → P → ℝ), dist_comm⟩ e := by
  classical
  let w : Sym2 P → ℝ := Sym2.lift ⟨(dist : P → P → ℝ), dist_comm⟩
  let cost (G : SimpleGraph P) : ℝ := ∑ e ∈ G.edgeFinset, w e
  let s : Set ℝ := {a | ∃ G : SimpleGraph P, ∃ _ : DecidableRel G.Adj, G.Connected ∧
    a = ∑ e ∈ G.edgeFinset, w e}
  have hs : s = cost '' {G | G.Connected} := by
    ext a
    constructor
    · rintro ⟨G, inst, hG, rfl⟩
      refine ⟨G, hG, ?_⟩
      rw [Subsingleton.elim inst (fun x y => Classical.propDecidable (G.Adj x y))]
    · rintro ⟨G, hG, rfl⟩
      exact ⟨G, inferInstance, hG, rfl⟩
  have : Nonempty P := hP.to_subtype
  have hne : s.Nonempty := ⟨_, (⊤ : SimpleGraph P), inferInstance, SimpleGraph.connected_top, rfl⟩
  have hfin : s.Finite := hs ▸ (Set.toFinite _).image cost
  obtain ⟨G, inst, hconn, heq⟩ := hne.csInf_mem hfin
  rw [Subsingleton.elim inst (fun x y => Classical.propDecidable (G.Adj x y))] at heq
  exact ⟨G, hconn, heq⟩

private theorem mst_le_graph (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (G : SimpleGraph P) [dec : DecidableRel G.Adj] (hG : G.Connected) : mstLength P ≤
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨(dist : P → P → ℝ), dist_comm⟩ e := by
  classical
  unfold mstLength
  apply csInf_le
  case h₂ => exact ⟨G, dec, hG, rfl⟩
  refine ⟨0, ?_⟩
  rintro a ⟨F, inst, hF, rfl⟩
  apply Finset.sum_nonneg
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y => exact dist_nonneg (x := (x : EuclideanSpace ℝ (Fin 2))) (y := (y : EuclideanSpace ℝ (Fin 2)))

theorem mstLength_attained_by_tree (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P.Nonempty) :
    ∃ T : SimpleGraph P, T.IsTree ∧ mstLength P =
      ∑ e ∈ T.edgeFinset, Sym2.lift ⟨(dist : P → P → ℝ), dist_comm⟩ e := by
  classical
  obtain ⟨G, hG, hcost⟩ := mst_attained P hP
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  refine ⟨T, hT, le_antisymm (mst_le_graph P T hT.connected) ?_⟩
  rw [hcost]
  apply Finset.sum_le_sum_of_subset_of_nonneg (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG)
  intro e _ _
  induction e using Sym2.inductionOn with
  | _ x y => exact dist_nonneg (x := x) (y := y)

/-- Transport a minimum spanning tree through a bijection, allowing a fixed
additive error for each edge and separate scale factors on the two sides. -/
private theorem mst_compare (P Q : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P.Nonempty)
    (e : P ≃ Q) {a b d : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y : P, a * dist (e x) (e y) ≤ b * dist x y + d) :
    a * mstLength Q ≤ b * mstLength P + ((P.card - 1 : ℕ) : ℝ) * d := by
  classical
  let wP : Sym2 P → ℝ := Sym2.lift ⟨(dist : P → P → ℝ), dist_comm⟩
  let wQ : Sym2 Q → ℝ := Sym2.lift ⟨(dist : Q → Q → ℝ), dist_comm⟩
  obtain ⟨G, hG, hcost⟩ := mstLength_attained_by_tree P hP
  have hmap := (SimpleGraph.Iso.map e G).connected_iff.mp hG.connected
  have hcostQ := mst_le_graph Q (G.map e.toEmbedding) hmap
  change mstLength Q ≤ ∑ s ∈ (G.map e.toEmbedding).edgeFinset, wQ s at hcostQ
  rw [SimpleGraph.edgeFinset_map, Finset.sum_map] at hcostQ
  have hedge (s : Sym2 P) : a * wQ (e.toEmbedding.sym2Map s) ≤ b * wP s + d := by
    induction s using Sym2.inductionOn with
    | _ x y => exact h x y
  have hn : G.edgeFinset.card = P.card - 1 := by
    have hcount : G.edgeFinset.card + 1 = P.card := by simpa using hG.card_edgeFinset
    omega
  calc
    a * mstLength Q ≤ a * ∑ s ∈ G.edgeFinset, wQ (e.toEmbedding.sym2Map s) :=
      mul_le_mul_of_nonneg_left hcostQ ha
    _ = ∑ s ∈ G.edgeFinset, a * wQ (e.toEmbedding.sym2Map s) := Finset.mul_sum ..
    _ ≤ ∑ s ∈ G.edgeFinset, (b * wP s + d) := Finset.sum_le_sum fun s _ => hedge s
    _ = b * mstLength P + (G.edgeFinset.card : ℝ) * d := by
      rw [hcost, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [hn]

end GraphBounds

/-- With pointwise distance error at most four, the minimum spanning length
has error at most four times the number of edges in a spanning tree. -/
theorem mst_image_error (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P.Nonempty)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hf : Set.InjOn f P)
    {t : ℝ} (ht : 0 ≤ t)
    (herr : ∀ x y, |dist (f x) (f y) - t * dist x y| ≤ 4) :
    |mstLength (P.image f) - t * mstLength P| ≤ ((P.card - 1 : ℕ) : ℝ) * 4 := by
  classical
  let g (x : P) : P.image f := ⟨f x, Finset.mem_image_of_mem f x.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact Subtype.ext (hf x.property y.property (congrArg Subtype.val h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : P ≃ P.image f := Equiv.ofBijective g hg
  have hc : (P.image f).card = P.card := Finset.card_image_of_injOn hf
  have hu := mst_compare P (P.image f) hP e (a := 1) (b := t) (d := 4)
    (by norm_num) (by
      intro x y
      have h := (abs_le.mp (herr x y)).2
      change 1 * dist (f x) (f y) ≤ t * dist (x : EuclideanSpace ℝ (Fin 2)) y + 4
      linarith)
  have hl := mst_compare (P.image f) P (hP.image f) e.symm (a := t) (b := 1) (d := 4)
    ht (by
      intro x y
      obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [e.symm_apply_apply, e.symm_apply_apply]
      have h := (abs_le.mp (herr x y)).1
      change t * dist (x : EuclideanSpace ℝ (Fin 2)) y ≤ 1 * dist (f x) (f y) + 4
      linarith)
  rw [hc] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem floor_dist (x : EuclideanSpace ℝ (Fin 2)) :
    dist (WithLp.toLp 2 (fun i => (⌊x i⌋ : ℝ))) x ≤ 2 := by
  have h (i : Fin 2) : dist (⌊x i⌋ : ℝ) (x i) ^ 2 ≤ 1 := by
    have hle : dist (⌊x i⌋ : ℝ) (x i) ≤ 1 := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (x i)]
    nlinarith [mul_nonneg (dist_nonneg (x := (⌊x i⌋ : ℝ)) (y := x i)) (sub_nonneg.mpr hle)]
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by norm_num)]
  calc
    _ ≤ ∑ _ : Fin 2, (1 : ℝ) := Finset.sum_le_sum (fun i _ => h i)
    _ ≤ _ := by norm_num

/-- Rounding preserves all distinctions in a fixed finite set at large scale. -/
private theorem eventually_injOn (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (r : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (herr : ∀ t, 0 ≤ t → ∀ x y, |dist (r t x) (r t y) - t * dist x y| ≤ 4) :
    ∀ᶠ t in Filter.atTop, Set.InjOn (r t) Q := by
  classical
  have hall : ∀ᶠ t : ℝ in Filter.atTop, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → r t x ≠ r t y := by
    apply (Q.eventually_all).2
    intro x _
    apply (Q.eventually_all).2
    intro y _
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall (by simp [hxy])
    have hd : 0 < dist x y := dist_pos.mpr hxy
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), Filter.eventually_gt_atTop (4 / dist x y)]
      with t ht hbig
    intro _ heq
    have hs := (abs_le.mp (herr t ht x y)).1
    rw [heq, dist_self] at hs
    linarith [(div_lt_iff₀ hd).mp hbig]
  filter_upwards [hall] with t ht x hx y hy
  intro heq
  by_contra hne
  exact ht x hx y hy hne heq

/-- Scale a strict gap until it exceeds the total rounding error of both MSTs. -/
theorem realComparison_of_grid (c : ℝ) (hc : 0 ≤ c)
    (P Q : Finset (EuclideanSpace ℝ (Fin 2))) (hPQ : P ⊆ Q) (hP : P.Nonempty)
    (grid : ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), A ⊆ B → A.card = P.card →
      (∀ x ∈ B, ∀ i : Fin 2, ∃ z : ℤ, x i = (z : ℝ)) → c * mstLength A ≤ mstLength B) :
    c * mstLength P ≤ mstLength Q := by
  classical
  let r (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i => (⌊(t • x) i⌋ : ℝ))
  have herr (t : ℝ) (ht : 0 ≤ t) (x y : EuclideanSpace ℝ (Fin 2)) :
      |dist (r t x) (r t y) - t * dist x y| ≤ 4 := by
    have h := dist_dist_dist_le (r t x) (r t y) (t • x) (t • y)
    rw [Real.dist_eq, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg ht] at h
    exact h.trans (by linarith [floor_dist (t • x), floor_dist (t • y)])
  by_contra! hgap
  let K := c * (((P.card - 1 : ℕ) : ℝ) * 4) + ((Q.card - 1 : ℕ) : ℝ) * 4
  have hpos : 0 < c * mstLength P - mstLength Q := sub_pos.mpr hgap
  obtain ⟨t, ht, hit, hlarge⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and
    ((eventually_injOn Q r herr).and (Filter.eventually_gt_atTop (K / (c * mstLength P - mstLength Q))))).exists
  have hinjP : Set.InjOn (r t) (P : Set _) := Set.InjOn.mono (Finset.coe_subset.mpr hPQ) hit
  have hgrid := grid (P.image (r t)) (Q.image (r t)) (Finset.image_subset_image hPQ)
    (Finset.card_image_of_injOn hinjP) (by
      intro x hx i
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨⌊(t • y) i⌋, rfl⟩)
  have hpErr := (abs_le.mp (mst_image_error P hP (r t) hinjP ht (herr t ht))).1
  have hqErr := (abs_le.mp (mst_image_error Q (hP.mono hPQ) (r t) hit ht (herr t ht))).2
  have hlarge' := (div_lt_iff₀ hpos).mp hlarge
  dsimp [K] at hlarge'
  nlinarith only [hlarge', mul_le_mul_of_nonneg_left hpErr hc, hqErr, hgrid]

/-- Repeatedly discard an auxiliary point whose deletion has no cost. -/
theorem exists_essential_subset (P Q : Finset (EuclideanSpace ℝ (Fin 2))) (hPQ : P ⊆ Q) :
    ∃ U, P ⊆ U ∧ U ⊆ Q ∧ mstLength U ≤ mstLength Q ∧
      ∀ x ∈ U, x ∉ P → mstLength U < mstLength (U.erase x) := by
  classical
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases h : ∀ x ∈ Q, x ∉ P → mstLength Q < mstLength (Q.erase x)
    · exact ⟨Q, hPQ, Finset.Subset.rfl, le_rfl, h⟩
    push Not at h
    obtain ⟨x, hx, hxP, hcost⟩ := h
    have hkeep : P ⊆ Q.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun hxy => hxP (hxy ▸ hy), hPQ hy⟩
    obtain ⟨U, hPU, hUQ, hUcost, hU⟩ := ih (Q.erase x) (Finset.erase_ssubset hx) hkeep
    exact ⟨U, hPU, hUQ.trans (Finset.erase_subset _ _), hUcost.trans hcost, hU⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_144081.main := by
  classical
  intro hsmall hlarge P hcard
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  apply le_csInf (show {L | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), L = mstLength (P ∪ S)}.Nonempty from
    ⟨_, ∅, rfl⟩)
  rintro _ ⟨S, rfl⟩
  apply realComparison_of_grid _ (by positivity) P (P ∪ S) Finset.subset_union_left hne
  intro A B hAB hA hB
  by_cases h : P.card ≤ 6
  · exact hsmall A B hAB (by omega) (by omega) hB
  · obtain ⟨U, hAU, hUB, hcost, hU⟩ := exists_essential_subset A B hAB
    exact (hlarge A U hAU (by omega) (fun x hx => hB x (hUB hx)) hU).trans hcost

end OMA.R_mo_144081_R1
