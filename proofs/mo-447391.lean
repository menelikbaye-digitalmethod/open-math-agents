import OMAStatements.S_mo_447391

/-! A distant square is a stagewise complement of every bounded attractor lying
sufficiently far to its southwest. The two one-step images in our construction are disjoint.
-/

namespace OMA.S_mo_447391

noncomputable section

open Set
open scoped NNReal

private lemma invariant_subset {F : Family} (hF : FiniteIFS F) {A B : Set Plane}
    (hA : IsCompact A) (ha : A.Nonempty) (hfixedA : stage F A = A)
    (hB : IsCompact B) (hb : B.Nonempty) (hfixedB : stage F B = B) : A ⊆ B := by
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn ha (Metric.continuous_infDist_pt B).continuousOn
  have hx' : x ∈ stage F A := by rwa [hfixedA]
  obtain ⟨f, hf, y, hy, hfy⟩ := hx'
  obtain ⟨K, hlt, hlip⟩ := hF.2 _ hf
  obtain ⟨z, hz, hdist⟩ := hB.exists_infDist_eq_dist hb y
  have hfz : f z ∈ B := hfixedB ▸ (show f z ∈ stage F B from ⟨f, hf, z, hz, rfl⟩)
  have hclose : Metric.infDist x B ≤ K * Metric.infDist x B := calc
    Metric.infDist x B ≤ dist x (f z) := Metric.infDist_le_dist_of_mem hfz
    _ = dist (f y) (f z) := by rw [hfy]
    _ ≤ K * dist y z := hlip.dist_le_mul _ _
    _ = K * Metric.infDist y B := by rw [hdist]
    _ ≤ K * Metric.infDist x B := mul_le_mul_of_nonneg_left (hmax hy) K.coe_nonneg
  have hzero : Metric.infDist x B = 0 := by
    by_contra! h
    have hpos := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm h)
    have hK : (K : ℝ) < 1 := hlt
    nlinarith
  intro y hy
  apply (hB.isClosed.mem_iff_infDist_zero hb).2
  exact le_antisymm (hzero ▸ hmax hy) Metric.infDist_nonneg

/-- This identifies the invariant compact sets used in `Attractor` with the actual unique
nonempty compact fixed points from the question. -/
theorem compact_invariant_unique {F : Family} (hF : FiniteIFS F) {A B : Set Plane}
    (hA : IsCompact A) (ha : A.Nonempty) (hfixedA : stage F A = A)
    (hB : IsCompact B) (hb : B.Nonempty) (hfixedB : stage F B = B) : A = B :=
  Set.Subset.antisymm (invariant_subset hF hA ha hfixedA hB hb hfixedB)
    (invariant_subset hF hB hb hfixedB hA ha hfixedA)

/-- This stronger complement witness records that the one-step images partition the ambient
compact set disjointly, and that the ambient set contains an open subset of the plane. -/
def StrongComplement (A B : Set Plane) : Prop :=
  ∃ F G : Family, FiniteIFS F ∧ FiniteIFS G ∧ stage F A = A ∧ stage G B = B ∧
    ∃ X : Set Plane, IsCompact X ∧ (interior X).Nonempty ∧
      stage F X ∪ stage G X = X ∧ Disjoint (stage F X) (stage G X)

theorem StrongComplement.symm {A B : Set Plane} (h : StrongComplement A B) :
    StrongComplement B A := by
  obtain ⟨F, G, hF, hG, hA, hB, X, hX, hU, hcover, hdis⟩ := h
  exact ⟨G, F, hG, hF, hB, hA, X, hX, hU, union_comm .. ▸ hcover, hdis.symm⟩

private def coordinateMap (u : Fin 2 → ℝ → ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 fun i => u i (x i)

private lemma coordinateMap_lipschitz {K : ℝ≥0} (u : Fin 2 → ℝ → ℝ)
    (hu : ∀ i, LipschitzWith K (u i)) : LipschitzWith K (coordinateMap u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h : dist (coordinateMap u x) (coordinateMap u y) ^ 2 ≤
      ((K : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change dist (u i (x i)) (u i (y i)) ^ 2 ≤ (K : ℝ) ^ 2 * dist (x i) (y i) ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ dist_nonneg ((hu i).dist_le_mul _ _) _
  exact le_of_sq_le_sq h (mul_nonneg K.coe_nonneg dist_nonneg)

/-- Fold back the two positive coordinate tails. -/
private def fold (R : ℝ) (a : Plane) : Plane → Plane :=
  coordinateMap fun i t => min t (max (a i) (2 * R - t))

private lemma fold_lipschitz (R : ℝ) (a : Plane) : LipschitzWith 1 (fold R a) := by
  apply coordinateMap_lipschitz
  intro i
  have h : LipschitzWith 1 (fun t : ℝ => 2 * R - t) := by
    apply LipschitzWith.of_dist_le_mul
    intro t u
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rw [show 2 * R - t - (2 * R - u) = -(t-u) by ring, abs_neg]
  simpa only [max_self, id_eq] using LipschitzWith.id.min (h.const_max (a i))

private lemma fold_fixed {R : ℝ} {a x : Plane} (hx : ∀ i, x i ≤ R) :
    fold R a x = x := by
  ext i
  change min (x i) (max (a i) (2 * R - x i)) = x i
  exact min_eq_left ((by linarith [hx i] : x i ≤ 2 * R - x i).trans (le_max_right ..))

private lemma fold_constant {R : ℝ} {a x : Plane}
    (ha : ∀ i, |a i| ≤ R) (hx : ∀ i, 3 * R ≤ x i) : fold R a x = a := by
  ext i
  change min (x i) (max (a i) (2 * R - x i)) = a i
  obtain ⟨hl, hu⟩ := abs_le.mp (ha i)
  rw [max_eq_left (by linarith [hx i]), min_eq_right (by linarith [hx i])]

private def square (t : ℝ) : Set Plane := {x | ∀ i, x i ∈ Icc t (t + 1)}

private def point (t : ℝ) : Plane := WithLp.toLp 2 fun _ => t

private lemma square_compact (t : ℝ) : IsCompact (square t) := by
  let K : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Icc t (t + 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have heq : square t = (WithLp.toLp 2) '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ => hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i (Set.mem_univ _)
  rw [heq]
  exact hK.image (PiLp.continuous_toLp 2 _)

private lemma square_nontrivial (t : ℝ) : (square t).Nontrivial := by
  refine ⟨point t, fun _ => ⟨le_rfl, by change t ≤ t + 1; linarith⟩, point (t+1),
    fun _ => ⟨by change t ≤ t + 1; linarith, le_rfl⟩, ?_⟩
  intro heq
  have h := congrArg (fun x : Plane => x (0 : Fin 2)) heq
  change t = t + 1 at h
  linarith

private lemma square_interior (t : ℝ) : (interior (square t)).Nonempty := by
  let U : Set Plane := ⋂ i : Fin 2, {x : Plane | x i ∈ Ioo t (t + 1)}
  have hopen : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hsub : U ⊆ square t := fun _ hx i => Ioo_subset_Icc_self ((mem_iInter.mp hx) i)
  refine ⟨point (t + 1/2), interior_maximal hsub hopen ?_⟩
  · apply mem_iInter.mpr
    intro _
    change t < t + 1/2 ∧ t + 1/2 < t + 1
    constructor <;> linarith

private def clip (t x : ℝ) : ℝ := min (t + 1) (max t x)

private lemma clip_range (t x : ℝ) : clip t x ∈ Icc t (t+1) :=
  ⟨le_min (by linarith) (le_max_left ..), min_le_left ..⟩

private lemma clip_fixed {t x : ℝ} (hx : x ∈ Icc t (t+1)) : clip t x = x := by
  rw [clip, max_eq_right hx.1, min_eq_right hx.2]

private lemma clip_lipschitz (t : ℝ) : LipschitzWith 1 (clip t) := by
  change LipschitzWith 1 (fun x : ℝ => min (t+1) (max t x))
  simpa only [id_eq] using (LipschitzWith.id.const_max t).const_min (t+1)

private def quarter (t : ℝ) (b : Fin 2 → Bool) : Plane → Plane :=
  coordinateMap fun i x => (clip t x + t + (if b i then 1 else 0))/2

private lemma quarter_contracts (t : ℝ) (b : Fin 2 → Bool) :
    ContractingWith (1/2) (quarter t b) := by
  refine ⟨by norm_num, coordinateMap_lipschitz _ (fun i => ?_)⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (clip_lipschitz t).dist_le_mul x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [show (clip t x + t + (if b i then 1 else 0))/2 -
        (clip t y + t + (if b i then 1 else 0))/2 = (clip t x - clip t y)/2 by ring,
    abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

private lemma quarter_mem (t : ℝ) (b : Fin 2 → Bool) (x : Plane) :
    quarter t b x ∈ square t := by
  intro i
  change t ≤ (clip t (x i) + t + (if b i then 1 else 0))/2 ∧
    (clip t (x i) + t + (if b i then 1 else 0))/2 ≤ t + 1
  obtain ⟨hl, hu⟩ := clip_range t (x i)
  split <;> constructor <;> linarith

private def quarters (t : ℝ) : Family := range (quarter t)

private lemma quarters_ifs (t : ℝ) : FiniteIFS (quarters t) := by
  refine ⟨finite_range _, ?_⟩
  rintro f ⟨b, rfl⟩
  exact ⟨_, quarter_contracts t b⟩

private lemma quarters_stage (t : ℝ) {X : Set Plane} (hXZ : square t ⊆ X) :
    stage (quarters t) X = square t := by
  ext y
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, x, _, rfl⟩
    exact quarter_mem t b x
  · intro hy
    let b (i : Fin 2) : Bool := decide (t + 1/2 < y i)
    let x : Plane := WithLp.toLp 2 fun i => 2 * y i - t - (if b i then 1 else 0)
    have hx : x ∈ square t := by
      intro i
      have ⟨hl, hu⟩ := hy i
      change t ≤ 2 * y i - t - (if b i then 1 else 0) ∧
        2 * y i - t - (if b i then 1 else 0) ≤ t + 1
      by_cases h : t + 1/2 < y i
      · have hb : b i = true := decide_eq_true h
        rw [if_pos hb]
        constructor <;> linarith
      · have hb : b i ≠ true := by
          intro ht
          exact h (of_decide_eq_true ht)
        rw [if_neg hb]
        constructor <;> linarith
    refine ⟨quarter t b, ⟨b, rfl⟩, x, hXZ hx, ?_⟩
    ext i
    change (clip t (x i) + t + (if b i then 1 else 0))/2 = y i
    rw [clip_fixed (hx i)]
    change (2 * y i - t - (if b i then 1 else 0) + t + (if b i then 1 else 0))/2 = y i
    ring

private lemma square_attractor (t : ℝ) : Attractor (square t) :=
  ⟨square_compact t, square_nontrivial t, quarters t, quarters_ifs t, quarters_stage t Subset.rfl⟩

private def folded (F : Family) (r : Plane → Plane) : Family := (fun f => f ∘ r) '' F

private lemma folded_ifs {F : Family} (hF : FiniteIFS F)
    {r : Plane → Plane} (hr : LipschitzWith 1 r) : FiniteIFS (folded F r) := by
  refine ⟨hF.1.image _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨K, hK, hfK⟩ := hF.2 f hf
  exact ⟨K, hK, by simpa only [mul_one] using hfK.comp hr⟩

private lemma folded_stage {F : Family} {r : Plane → Plane} {A X : Set Plane}
    (hfix : stage F A = A) (hr : r '' X = A) : stage (folded F r) X = A := by
  rw [← hfix]
  ext y
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, x, hx, rfl⟩
    exact ⟨f, hf, r x, hr ▸ mem_image_of_mem _ hx, rfl⟩
  · rintro ⟨f, hf, a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hr ▸ ha
    exact ⟨f ∘ r, ⟨f, hf, rfl⟩, x, hx, rfl⟩

/-- Every attractor has every sufficiently distant positive-diagonal unit square
as a complement. The compact ambient set is the disjoint union of the two attractors. -/
private theorem far_squares {A : Set Plane} (hA : Attractor A) :
    ∃ T : ℝ, ∀ t > T, StrongComplement A (square t) := by
  obtain ⟨hc, hn, F, hF, hinv⟩ := hA
  obtain ⟨a, ha⟩ := hn.nonempty
  obtain ⟨R, hR, hbound⟩ := hc.isBounded.exists_pos_norm_le
  have hcoords : ∀ x ∈ A, ∀ i, |x i| ≤ R := by
    intro x hx i
    exact (PiLp.norm_apply_le x i).trans (hbound x hx)
  refine ⟨3 * R, ?_⟩
  intro t ht
  let r := fold R a
  have hfixed (x : Plane) (hx : x ∈ A) : r x = x :=
    fold_fixed (fun i => (abs_le.mp (hcoords x hx i)).2)
  have hconstant (z : Plane) (hz : z ∈ square t) : r z = a :=
    fold_constant (hcoords a ha) (fun i => ht.le.trans (hz i).1)
  have hfix : r '' A = A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [hfixed x hx] using hx
    · intro hy
      exact ⟨y, hy, hfixed y hy⟩
  have himage : r '' (A ∪ square t) = A := by
    rw [image_union, hfix, union_eq_left]
    rintro _ ⟨z, hz, rfl⟩
    rwa [hconstant z hz]
  have hdis : Disjoint A (square t) := by
    apply Set.disjoint_left.mpr
    intro x hx hz
    have h1 := (abs_le.mp (hcoords x hx 0)).2
    have h2 := (hz (0 : Fin 2)).1
    linarith
  refine ⟨folded F r, quarters t, folded_ifs hF (fold_lipschitz R a),
    quarters_ifs t, folded_stage hinv hfix, quarters_stage t Subset.rfl,
    A ∪ square t, hc.union (square_compact t),
    (square_interior t).mono (interior_mono subset_union_right), ?_, ?_⟩
  · rw [folded_stage hinv himage, quarters_stage t subset_union_right]
  · rwa [folded_stage hinv himage, quarters_stage t subset_union_right]

/-- Any two attractors admit complementary chains of both parities. In particular they
are related whether the word "length" counts vertices or edges. -/
theorem universal_complement_chains {A B : Set Plane} (hA : Attractor A) (hB : Attractor B) :
    (∃ Z : Set Plane, Attractor Z ∧ StrongComplement A Z ∧ StrongComplement Z B) ∧
    (∃ Z W : Set Plane, Attractor Z ∧ Attractor W ∧
      StrongComplement A Z ∧ StrongComplement Z W ∧ StrongComplement W B) := by
  obtain ⟨a, ha⟩ := far_squares hA
  obtain ⟨b, hb⟩ := far_squares hB
  obtain ⟨t, ht⟩ := exists_gt (max a b)
  have htA := lt_of_le_of_lt (le_max_left a b) ht
  have htB := lt_of_le_of_lt (le_max_right a b) ht
  have hZ := square_attractor t
  constructor
  · exact ⟨square t, hZ, ha t htA, (hb t htB).symm⟩
  · obtain ⟨u, hu⟩ := far_squares hZ
    obtain ⟨s, hs⟩ := exists_gt (max u b)
    have hsZ := lt_of_le_of_lt (le_max_left u b) hs
    have hsB := lt_of_le_of_lt (le_max_right u b) hs
    exact ⟨square t, square s, hZ, square_attractor s,
      ha t htA, hu s hsZ, (hb s hsB).symm⟩

private theorem StrongComplement.toComplement {A B : Set Plane} (h : StrongComplement A B) :
    Complement A B := by
  obtain ⟨F, G, hF, hG, hA, hB, X, hcomp, hi, hu, hd⟩ := h
  exact ⟨F, G, hF, hG, hA, hB, X, hcomp, hi, hu, by rw [Set.disjoint_iff_inter_eq_empty.mp hd, interior_empty]⟩

private theorem both_chain_lengths (A B : Fractal) : Chain A 2 B ∧ Chain A 3 B := by
  obtain ⟨⟨C, hC, hAC, hCB⟩, ⟨Z, W, hZ, hW, hAZ, hZW, hWB⟩⟩ :=
    universal_complement_chains A.prop B.prop
  have h1 : Chain A 1 ⟨C, hC⟩ := Chain.step Chain.start hAC.toComplement
  have h2 : Chain A 1 ⟨Z, hZ⟩ := Chain.step Chain.start hAZ.toComplement
  have h3 : Chain A 2 ⟨W, hW⟩ := Chain.step h2 hZW.toComplement
  exact ⟨Chain.step h1 hCB.toComplement, Chain.step h3 hWB.toComplement⟩

private theorem class_univ (A : Fractal) : {B : Fractal | Plementary A B} = univ := by
  apply eq_univ_of_forall
  intro B
  exact ⟨1, (both_chain_lengths A B).2⟩

end
end OMA.S_mo_447391

open Set OMA.S_mo_447391 in
theorem OMA.solution : type_of% @OMA.S_mo_447391.main := by
  refine ⟨?_, both_chain_lengths⟩
  ext S
  constructor
  · rintro ⟨A, rfl⟩
    exact mem_singleton_iff.mpr (class_univ A)
  · rintro (rfl : S = univ)
    exact ⟨⟨square 0, square_attractor 0⟩, class_univ _⟩
