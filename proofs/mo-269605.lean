import OMAStatements.S_mo_269605

open scoped BigOperators ENNReal Pointwise
open MeasureTheory ProbabilityTheory Matrix

namespace OMA.S_mo_269605

private def score {n : ℕ} (w : Vec n) : Vec n →ₗ[ℝ] ℝ where
  toFun x := ∑ i, w i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_left_comm]

private theorem isExtreme_of_unique_max {n : ℕ} (s : Set (Vec n)) (x : Vec n)
    (hx : x ∈ s) (w : Vec n)
    (h : ∀ y ∈ s, y ≠ x → score w y < score w x) :
    x ∈ (convexHull ℝ s).extremePoints ℝ := by
  let l := score w
  let H : Set (Vec n) := {y | l y ≤ l x ∧ (l x ≤ l y → y = x)}
  have hsub : s ⊆ H := by
    intro y hy
    by_cases hxy : y = x
    · simp [H, hxy]
    · exact ⟨(h y hy hxy).le, fun hle => False.elim ((not_le_of_gt (h y hy hxy)) hle)⟩
  have hconv : Convex ℝ H := by
    intro y hy z hz a b ha hb hab
    change l y ≤ l x ∧ _ at hy
    change l z ≤ l x ∧ _ at hz
    change l (a • y + b • z) ≤ l x ∧ (_ → _)
    have hlin : l (a • y + b • z) = a * l y + b * l z := by simp
    rw [hlin]
    have hbound : a * l y + b * l z ≤ l x := calc
      _ ≤ a * l x + b * l x := add_le_add (mul_le_mul_of_nonneg_left hy.1 ha)
        (mul_le_mul_of_nonneg_left hz.1 hb)
      _ = l x := by rw [← add_mul, hab, one_mul]
    refine ⟨hbound, fun hle => ?_⟩
    by_cases ha0 : a = 0
    · have hbx : b = 1 := by linarith
      have hzv : l x ≤ l z := by simpa [ha0, hbx] using hle
      simp [ha0, hbx, hz.2 hzv]
    · by_cases hb0 : b = 0
      · have hax : a = 1 := by linarith
        have hyv : l x ≤ l y := by simpa [hb0, hax] using hle
        simp [hb0, hax, hy.2 hyv]
      · have hyv : l x ≤ l y := by
          by_contra! hlt
          have hr := mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne ha (Ne.symm ha0))
          have hs := mul_le_mul_of_nonneg_left hz.1 hb
          nlinarith [congrArg (fun t : ℝ => t * l x) hab]
        have hzv : l x ≤ l z := by
          by_contra! hlt
          have hr := mul_lt_mul_of_pos_left hlt (lt_of_le_of_ne hb (Ne.symm hb0))
          have hs := mul_le_mul_of_nonneg_left hy.1 ha
          nlinarith [congrArg (fun t : ℝ => t * l x) hab]
        rw [hy.2 hyv, hz.2 hzv, ← add_smul, hab, one_smul]
  apply exposedPoints_subset_extremePoints (𝕜 := ℝ)
  exact ⟨subset_convexHull ℝ _ hx, l.toContinuousLinearMap, convexHull_min hsub hconv⟩

private theorem bit_sq (b : Bool) : signBit b * signBit b = 1 := by cases b <;> norm_num [signBit]

private theorem bit_mul_le (b c : Bool) : signBit b * signBit c ≤ 1 := by
  cases b <;> cases c <;> norm_num [signBit]

private theorem bit_mul_lt (b c : Bool) (h : b ≠ c) : signBit b * signBit c < 1 := by
  cases b <;> cases c <;> simp_all [signBit]

private theorem unique_vertex_score {n : ℕ} {L : ℝ} (hL : 1 < L) (t : Tag n) :
    ∃ w : Vec n, ∀ u : Tag n, u ≠ t → score w (vertex n L u) < score w (vertex n L t) := by
  classical
  obtain b | b := t
  · let weight (i : Fin (n + 2)) : ℝ := if i = 0 then (2*L)⁻¹ else 1
    have hw (i : Fin (n + 2)) : 0 < weight i := by
      unfold weight
      split <;> positivity
    refine ⟨fun i => weight i * signBit (b i), ?_⟩
    intro u hu
    have hself : score (fun i => weight i * signBit (b i)) (vertex n L (Sum.inl b)) =
        ∑ i, weight i := by
      change ∑ i, weight i * signBit (b i) * signBit (b i) = _
      simp [mul_assoc, bit_sq]
    rw [hself]
    obtain c | c := u
    · have hn : c ≠ b := fun he => hu (congrArg Sum.inl he)
      have hd : ∃ i, b i ≠ c i := by
        by_contra! h
        exact hn (funext fun i => (h i).symm)
      change (∑ i, weight i * signBit (b i) * signBit (c i)) < _
      simp only [mul_assoc]
      apply Finset.sum_lt_sum
      · intro i _
        simpa using mul_le_mul_of_nonneg_left (bit_mul_le (b i) (c i)) (hw i).le
      · obtain ⟨i, hi⟩ := hd
        exact ⟨i, Finset.mem_univ _, by
          simpa using mul_lt_mul_of_pos_left (bit_mul_lt _ _ hi) (hw i)⟩
    · have hspike : score (fun i => weight i * signBit (b i)) (vertex n L (Sum.inr c)) =
          signBit (b 0) * signBit c / 2 := by
        change ∑ i, weight i * signBit (b i) * (Pi.single (0 : Fin (n + 2)) (L * signBit c) : Vec n) i = _
        rw [Finset.sum_eq_single 0]
        · simp [weight]
          field_simp
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · simp
      rw [hspike]
      have hsum : 1 ≤ ∑ i, weight i := by
        have h := Finset.single_le_sum (f := weight) (fun i _ => (hw i).le)
          (Finset.mem_univ (1 : Fin (n + 2)))
        simpa [weight] using h
      linarith [bit_mul_le (b 0) c]
  · refine ⟨Pi.single 0 (signBit b), ?_⟩
    intro u hu
    have hs (x : Vec n) : score (Pi.single 0 (signBit b)) x = signBit b * x 0 := by
      change ∑ i, (Pi.single (0 : Fin (n + 2)) (signBit b) : Vec n) i * x i = _
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    rw [hs, hs]
    obtain c | c := u
    · change signBit b * signBit (c 0) < signBit b * (Pi.single (0 : Fin (n + 2)) (L * signBit b) : Vec n) 0
      rw [Pi.single_eq_same]
      have he : signBit b * (L * signBit b) = L := by
        cases b <;> simp [signBit]
      rw [he]
      exact (bit_mul_le _ _).trans_lt hL
    · have hne : c ≠ b := fun he => hu (congrArg Sum.inr he)
      change signBit b * (Pi.single (0 : Fin (n + 2)) (L * signBit c) : Vec n) 0 < signBit b * (Pi.single (0 : Fin (n + 2)) (L * signBit b) : Vec n) 0
      simp only [Pi.single_eq_same]
      cases b <;> cases c <;> simp_all [signBit] <;> linarith

private theorem vertices {n : ℕ} {L : ℝ} (hL : 1 < L) :
    Function.Injective (vertex n L) ∧
      (body n L).extremePoints ℝ = Set.range (vertex n L) := by
  constructor
  · intro a b hab
    by_contra hn
    obtain ⟨w, hw⟩ := unique_vertex_score hL b
    simpa [hab] using hw a hn
  · refine subset_antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨a, rfl⟩
    obtain ⟨w, hw⟩ := unique_vertex_score hL a
    apply isExtreme_of_unique_max (Set.range (vertex n L)) _ (Set.mem_range_self a) w
    rintro _ ⟨b, rfl⟩ h
    exact hw b (fun e => h (congrArg (vertex n L) e))

private def flip {n : ℕ} : Tag n → Tag n
  | Sum.inl b => Sum.inl fun i => !b i
  | Sum.inr b => Sum.inr (!b)

private theorem flip_inv {n : ℕ} : Function.Involutive (flip (n := n)) := by
  rintro (b | b) <;> simp [flip]

private theorem flip_vertex {n : ℕ} (L : ℝ) (t : Tag n) (i : Fin (n + 2)) :
    vertex n L (flip t) i = -vertex n L t i := by
  have hsign (b : Bool) : signBit (!b) = -signBit b := by cases b <;> norm_num [signBit]
  obtain b | b := t
  · exact hsign (b i)
  · by_cases hi : i = 0
    · subst i
      simp [vertex, flip, hsign]
    · simp [vertex, flip, Pi.single_eq_of_ne hi]

private theorem zero_mean (n : ℕ) (L : ℝ) (i : Fin (n + 2)) :
    (∑ t : Tag n, vertex n L t i) = 0 := by
  have h := Equiv.sum_comp ((flip_inv (n := n)).toPerm flip) (fun t : Tag n => vertex n L t i)
  simp only [Function.Involutive.coe_toPerm, flip_vertex, Finset.sum_neg_distrib] at h
  linarith

private theorem symmetric_body (n : ℕ) (L : ℝ) (x : Vec n) (hx : x ∈ body n L) :
    -x ∈ body n L := by
  have hr : -Set.range (vertex n L) = Set.range (vertex n L) := by
    ext y
    rw [← Set.image_neg_eq_neg]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨flip v, funext (flip_vertex L v)⟩
    · rintro ⟨v, rfl⟩
      exact ⟨vertex n L (flip v), Set.mem_range_self _, by
        funext i
        change -vertex n L (flip v) i = vertex n L v i
        rw [flip_vertex, neg_neg]⟩
  have h := convexHull_neg (𝕜 := ℝ) (Set.range (vertex n L))
  rw [hr] at h
  change -x ∈ convexHull ℝ (Set.range (vertex n L))
  rw [h, ← Set.image_neg_eq_neg]
  exact ⟨x, hx, rfl⟩

private theorem center_translation {n : ℕ} {L : ℝ} (T : Square n) (a : Vec n)
    (h : ∀ v : Vec n, (∑ i, (v i)^2) ≤ 1 → a + T *ᵥ v ∈ body n L) :
    T ∈ admissible n L := by
  intro v hv
  have hminus := symmetric_body n L _ (h (-v) (by simpa using hv))
  rw [Matrix.mulVec_neg, neg_add, neg_neg] at hminus
  have hm := convex_convexHull ℝ (Set.range (vertex n L)) (h v hv) hminus
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  have heq : (1/2 : ℝ) • (a + T *ᵥ v) + (1/2 : ℝ) • (-a + T *ᵥ v) = T *ᵥ v := by
    module
  rwa [heq] at hm

private theorem cube_subset (n : ℕ) (L : ℝ) :
    {x : Vec n | ∀ i, |x i| ≤ 1} ⊆ body n L := by
  intro x hx
  have heq : Set.range (fun b : Fin (n+2) → Bool => fun i => signBit (b i)) =
      Set.univ.pi (fun _ : Fin (n+2) => ({-1, 1} : Set ℝ)) := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      intro i _
      cases b i <;> norm_num [signBit]
    · intro hz
      refine ⟨fun i => decide (z i = 1), ?_⟩
      funext i
      have hi := hz i (Set.mem_univ _)
      rcases Set.mem_insert_iff.mp hi with h | h
      · norm_num [signBit, h]
      · simp [signBit, Set.mem_singleton_iff.mp h]
  apply convexHull_mono (s := Set.range (fun b : Fin (n+2) → Bool => fun i => signBit (b i)))
      (t := Set.range (vertex n L)) (fun _ ⟨b, hb⟩ => ⟨Sum.inl b, hb⟩)
  rw [heq, convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num)]
  exact abs_le.mp (hx i)

private theorem abs_vertex_le {n : ℕ} {L : ℝ} (hL : 1 < L) (t : Tag n) (i : Fin (n+2)) :
    |vertex n L t i| ≤ L := by
  obtain b | b := t
  · cases h : b i <;> have hL' := hL.le <;> simpa [vertex, signBit, h] using hL'
  · change |(Pi.single (0 : Fin (n+2)) (L * signBit b) : Vec n) i| ≤ L
    by_cases hi : i = 0
    · subst i
      cases b <;> simp [signBit, abs_of_pos (zero_lt_one.trans hL)]
    · simp [Pi.single_eq_of_ne hi, (zero_lt_one.trans hL).le]

private theorem body_subset_box {n : ℕ} {L : ℝ} (hL : 1 < L) :
    body n L ⊆ {x : Vec n | ∀ i, |x i| ≤ L} := by
  apply convexHull_min
  · rintro _ ⟨b, rfl⟩ i
    exact abs_vertex_le hL b i
  · have heq : {x : Vec n | ∀ i, |x i| ≤ L} =
        Set.univ.pi (fun _ : Fin (n+2) => Set.Icc (-L) L) := by
      ext x
      exact ⟨fun h i _ => abs_le.mp (h i), fun h i => abs_le.mpr (h i (Set.mem_univ _))⟩
    rw [heq]
    exact convex_pi (fun i _ => convex_Icc _ _)

private theorem basis_mem_ball {n : ℕ} (j : Fin (n+2)) :
    (∑ i, ((Pi.single j (1 : ℝ) : Vec n) i)^2) ≤ 1 := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem john_exists {n : ℕ} {L : ℝ} (hL : 1 < L) : ∃ T, john n L T := by
  have hc : IsCompact (body n L) := (Set.finite_range _).isCompact_convexHull ℝ
  have hclosed : IsClosed (admissible n L) := by
    have he : admissible n L =
        ⋂ v : {v : Vec n // (∑ i, (v i)^2) ≤ 1},
          (fun T : Square n => T *ᵥ v.1) ⁻¹' body n L := by
      ext T
      simp [admissible]
    rw [he]
    exact isClosed_iInter fun _ => hc.isClosed.preimage (continuous_id.matrix_mulVec continuous_const)
  let box : Set (Square n) :=
    Set.univ.pi (fun _ : Fin (n+2) => Set.univ.pi (fun _ : Fin (n+2) => Set.Icc (-L) L))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hincl : admissible n L ⊆ box := by
    intro T hT i _ j _
    apply abs_le.mp
    have h := body_subset_box hL (hT (Pi.single j 1) (basis_mem_ball j)) i
    change |(T *ᵥ (Pi.single j (1 : ℝ) : Vec n)) i| ≤ L at h
    simpa [Matrix.mulVec_single] using h
  have hK := hbox.of_isClosed_subset hclosed hincl
  have hzero : (0 : Square n) ∈ admissible n L := by
    intro v hv
    rw [Matrix.zero_mulVec]
    exact cube_subset n L (by simp)
  exact hK.exists_isMaxOn ⟨0, hzero⟩ (continuous_id.matrix_det.abs.continuousOn)

private theorem ball_coord {n : ℕ} {v : Vec n} (hv : (∑ i, (v i)^2) ≤ 1)
    (i : Fin (n+2)) : |v i| ≤ 1 := by
  have hi := (Finset.single_le_sum (f := fun i => (v i)^2) (fun j _ => sq_nonneg (v j))
    (Finset.mem_univ i)).trans hv
  rw [abs_le]
  constructor <;> nlinarith

private noncomputable def tall {n : ℕ} (L : ℝ) : Square n :=
  diagonal (fun i => (1 / 2) * if i = 0 then L else 1)

private theorem tall_feasible {n : ℕ} {L : ℝ} : tall L ∈ admissible n L := by
  intro v hv
  let axis : Vec n := Pi.single 0 (L * v 0)
  let equator : Vec n := fun i => if i = 0 then 0 else v i
  have ha : axis ∈ body n L := by
    have hpos : vertex n L (Sum.inr true) ∈ body n L :=
      subset_convexHull ℝ _ (Set.mem_range_self _)
    have hneg : vertex n L (Sum.inr false) ∈ body n L :=
      subset_convexHull ℝ _ (Set.mem_range_self _)
    obtain ⟨hlo, hhi⟩ := abs_le.mp (ball_coord hv 0)
    have h := convex_convexHull ℝ (Set.range (vertex n L))
        hpos hneg (show 0 ≤ (1 + v 0) / 2 by linarith)
        (show 0 ≤ (1 - v 0) / 2 by linarith)
        (show (1 + v 0) / 2 + (1 - v 0) / 2 = 1 by ring)
    have heq : axis = ((1 + v 0) / 2) • vertex n L (Sum.inr true) +
        ((1 - v 0) / 2) • vertex n L (Sum.inr false) := by
      funext i
      by_cases hi : i = 0
      · subst i
        simp [axis, vertex, signBit]
        ring
      · simp [axis, vertex, Pi.single_eq_of_ne hi]
    rw [heq]
    exact h
  have hb : equator ∈ body n L := by
    apply cube_subset
    intro i
    by_cases hi : i = 0
    · simp [equator, hi]
    · simpa [equator, hi] using ball_coord hv i
  have hm := convex_convexHull ℝ (Set.range (vertex n L)) ha hb
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) + 1/2 = 1 by norm_num)
  have heq : tall L *ᵥ v = (1/2 : ℝ) • axis + (1/2 : ℝ) • equator := by
    funext i
    rw [tall, mulVec_diagonal]
    by_cases hi : i = 0
    · subst i
      simp [axis, equator, mul_assoc]
    · simp [axis, equator, hi]
  rw [heq]
  exact hm

private theorem tall_det {n : ℕ} (L : ℝ) :
    (tall L : Square n).det = L / 2 ^ (n + 2) := by
  rw [tall, det_diagonal, Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq', Fintype.card_fin]
  ring

private theorem volume_ratio (n : ℕ) (factor : ℝ) (hf : 1 ≤ factor) :
    ∃ L > 1, ∀ T S, john n L T → john n 2 S → factor * |S.det| < |T.det| := by
  obtain ⟨S, hS⟩ := john_exists (n := n) (L := 2) (by norm_num)
  let L := max 2 (factor * |S.det| * 2 ^ (n + 2) + 1)
  have hL : 1 < L := (show (1 : ℝ) < 2 by norm_num).trans_le (le_max_left _ _)
  refine ⟨L, hL, fun T S' hT hS' => ?_⟩
  have hs : |S'.det| ≤ |S.det| := hS.2 hS'.1
  have ht : |(tall L : Square n).det| ≤ |T.det| := hT.2 tall_feasible
  have hlarge : factor * |S.det| < L / 2 ^ (n + 2) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    exact (lt_add_one _).trans_le (le_max_right _ _)
  rw [tall_det, abs_of_pos (by positivity : 0 < L / 2 ^ (n + 2))] at ht
  exact ((mul_le_mul_of_nonneg_left hs (by linarith)).trans_lt hlarge).trans_le ht

private theorem sample_counts (n m : ℕ) :
    Nat.card {ω : Fin m → Tag n // ∀ j, cubeTag (ω j)} = (2 ^ (n + 2)) ^ m ∧
      Fintype.card (Fin m → Tag n) = (2 ^ (n + 2) + 2) ^ m := by
  classical
  let e : {ω : Fin m → Tag n // ∀ j, cubeTag (ω j)} ≃ (Fin m → Fin (n + 2) → Bool) :=
    { toFun := fun s j => (s.2 j).choose
      invFun := fun b => ⟨fun j => Sum.inl (b j), fun j => ⟨b j, rfl⟩⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext j
        exact (s.2 j).choose_spec.symm
      right_inv := by
        intro b
        funext j
        exact Sum.inl.inj (((show ∃ a : Fin (n+2) → Bool, Sum.inl (b j) = Sum.inl a from
          ⟨b j, rfl⟩).choose_spec).symm) }
  constructor
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp
  · simp

private theorem mean_variance {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) (m : ℕ) (hm : 0 < m) :
    (∫ ω, sampleMean m f ω ∂Measure.pi (fun _ : Fin m => μ)) = ∫ x, f x ∂μ ∧
    variance (sampleMean m f) (Measure.pi (fun _ : Fin m => μ)) = variance f μ / m := by
  let ν : (i : Fin m) → Measure Ω := fun _ => μ
  have hc : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · have hi (j : Fin m) : Integrable (fun ω : Fin m → Ω => f (ω j)) (Measure.pi ν) :=
      (measurePreserving_eval ν j).integrable_comp_of_integrable (hf.integrable (by norm_num))
    have hj (j : Fin m) : ∫ ω : Fin m → Ω, f (ω j) ∂Measure.pi ν = ∫ x, f x ∂μ := by
      have h := measurePreserving_eval ν j
      have ha : AEStronglyMeasurable f ((Measure.pi ν).map (Function.eval j)) := by
        rw [h.map_eq]
        exact hf.aestronglyMeasurable
      rw [← integral_map h.measurable.aemeasurable ha, h.map_eq]
    unfold sampleMean
    change (∫ ω, (m : ℝ)⁻¹ * ∑ j : Fin m, f (ω j) ∂Measure.pi ν) = _
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => hi j)]
    simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · unfold sampleMean
    rw [variance_const_mul]
    have hv := variance_sum_pi (μ := ν) (X := fun _ : Fin m => f) (fun _ => hf)
    have hs : (fun ω : Fin m → Ω => ∑ j : Fin m, f (ω j)) =
        ∑ j : Fin m, fun ω : Fin m → Ω => f (ω j) := by
      funext ω
      simp only [Finset.sum_apply]
    change (m : ℝ)⁻¹ ^ 2 *
      variance (fun ω : Fin m → Ω => ∑ j : Fin m, f (ω j)) (Measure.pi ν) = variance f μ / m
    rw [hs, hv]
    simp only [ν, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

end OMA.S_mo_269605

open OMA.S_mo_269605

theorem OMA.solution : type_of% @OMA.S_mo_269605.main := by
  classical
  refine ⟨fun Ω _ μ _ f hf m hm => mean_variance μ f hf m hm, ?_, volume_ratio, ?_⟩
  · intro n L hL
    exact ⟨(vertices hL).1, (vertices hL).2, zero_mean n L, symmetric_body n L, center_translation, john_exists hL⟩
  · intro n m
    refine ⟨(sample_counts n m).1, (sample_counts n m).2, ?_⟩
    intro L L' ω hω
    funext j
    obtain ⟨b, hb⟩ := hω j
    rw [hb]
    rfl
