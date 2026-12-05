import OMAStatements.S_mo_366424
import Mathlib

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology BigOperators Matrix

namespace OMA.P_mo_366424

open OMA.S_mo_366424
open OMA.S_mo_366424.HullCubes
open OMA.S_mo_366424.HullOriginal

/-! ### 1. Basic `unitLaw` and `iid` measure facts + translation reduction -/

lemma unitLaw_univ : unitLaw Set.univ = 1 := by
  simp [unitLaw, Real.volume_Ico]

lemma isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw :=
  ⟨unitLaw_univ⟩

lemma isProbabilityMeasure_iid (ι : Type*) [Fintype ι] : IsProbabilityMeasure (iid ι) := by
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  dsimp only [iid]
  infer_instance

def unitCube (ι : Type*) : Set (ι → ℝ) :=
  Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1)

lemma measurableSet_unitCube (ι : Type*) [Fintype ι] : MeasurableSet (unitCube ι) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma iid_eq_restrict_volume (ι : Type*) [Fintype ι] :
    iid ι = (volume : Measure (ι → ℝ)).restrict (unitCube ι) := by
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  refine Measure.pi_eq (μ := fun _ : ι => unitLaw) fun s hs => ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ unitCube ι = Set.univ.pi (fun i => s i ∩ Set.Ico 0 1) := by
    ext x; simp [unitCube, forall_and]
  rw [hinter]
  have hpi : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => (volume : Measure ℝ)) := rfl
  rw [hpi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [unitLaw, Measure.restrict_apply (hs i)]

lemma iid_apply_eq_volume {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) :
    iid ι S = volume (S ∩ unitCube ι) := by
  rw [iid_eq_restrict_volume, Measure.restrict_apply' (measurableSet_unitCube ι)]

lemma volume_cell {ι : Type*} [Fintype ι] {K : ℕ} (a : ι → Fin K) :
    volume (cell a) = (ENNReal.ofReal (1 / (K : ℝ))) ^ Fintype.card ι := by
  unfold cell
  have hpi : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => (volume : Measure ℝ)) := rfl
  rw [hpi, Measure.pi_pi]
  have hterm : ∀ i : ι, volume (Set.Ico (((a i).val : ℝ) / K) ((((a i).val : ℝ) + 1) / K)) =
      ENNReal.ofReal (1 / (K : ℝ)) := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ]

lemma cell_subset_unitCube {ι : Type*} {K : ℕ} (hK : 0 < K) (a : ι → Fin K) :
    cell a ⊆ unitCube ι := by
  intro x hx i _
  have hxi := hx i (Set.mem_univ i)
  simp only [Set.mem_Ico] at hxi ⊢
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ha_lt : ((a i).val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (a i).isLt
  constructor
  · exact le_trans (by positivity) hxi.1
  · exact lt_of_lt_of_le hxi.2 ((div_le_one hKpos).mpr ha_lt)

lemma cell_pairwiseDisjoint {ι : Type*} {K : ℕ} (hK : 0 < K) :
    Pairwise (fun a b : ι → Fin K => Disjoint (cell a) (cell b)) := by
  intro a b hne
  rw [Set.disjoint_left]
  intro x hxa hxb
  apply hne
  funext i
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h1 := hxa i (Set.mem_univ i)
  have h2 := hxb i (Set.mem_univ i)
  simp only [Set.mem_Ico] at h1 h2
  have hlt1 : ((a i).val : ℝ) < ((b i).val : ℝ) + 1 := by
    have := lt_of_le_of_lt h1.1 h2.2
    exact (div_lt_div_iff_of_pos_right hKpos).mp this
  have hlt2 : ((b i).val : ℝ) < ((a i).val : ℝ) + 1 := by
    have := lt_of_le_of_lt h2.1 h1.2
    exact (div_lt_div_iff_of_pos_right hKpos).mp this
  have h1n : (a i).val < (b i).val + 1 := by exact_mod_cast hlt1
  have h2n : (b i).val < (a i).val + 1 := by exact_mod_cast hlt2
  exact Fin.ext (by omega)

lemma iUnion_cell_eq_unitCube {ι : Type*} {K : ℕ} (hK : 0 < K) :
    (⋃ a : ι → Fin K, cell a) = unitCube ι := by
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨a, ha⟩
    exact cell_subset_unitCube hK a ha
  · intro hx
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hlt : ∀ i : ι, ⌊(K : ℝ) * x i⌋₊ < K := by
      intro i
      have hxi := hx i (Set.mem_univ i)
      simp only [Set.mem_Ico] at hxi
      have hprod : (K : ℝ) * x i < (K : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (le_of_lt hKpos) hxi.1)).mpr hprod
    refine Set.mem_iUnion.mpr ⟨fun i => ⟨⌊(K : ℝ) * x i⌋₊, hlt i⟩, fun i _ => ?_⟩
    have hxi := hx i (Set.mem_univ i)
    simp only [Set.mem_Ico] at hxi ⊢
    have hnn : 0 ≤ (K : ℝ) * x i := mul_nonneg (le_of_lt hKpos) hxi.1
    constructor
    · rw [div_le_iff₀ hKpos, mul_comm (x i)]
      exact Nat.floor_le hnn
    · rw [lt_div_iff₀ hKpos, mul_comm (x i)]
      exact Nat.lt_floor_add_one _

/-- Splitting step `0` off from `Fin (m + 1) × Fin d`. -/
def splitFirstEquiv (m d : ℕ) :
    (Fin (m + 1) × Fin d) ≃ (Fin d ⊕ (Fin m × Fin d)) where
  toFun p := Fin.cases (Sum.inl p.2) (fun q => Sum.inr (q, p.2)) p.1
  invFun s := match s with
    | Sum.inl j => (0, j)
    | Sum.inr (q, j) => (q.succ, j)
  left_inv p := by
    rcases p with ⟨i, j⟩
    refine Fin.cases rfl (fun _ => rfl) i
  right_inv s := by
    rcases s with j | ⟨q, j⟩ <;> rfl

lemma arrive_eq_vadd_positions {m d : ℕ} (x : Input (m + 1) d) (t : Fin (m + 1)) :
    arrive x t = (fun j => x (0, j)) + positions (fun p => x (p.1.succ, p.2)) t := by
  funext j
  unfold arrive positions
  rw [Pi.add_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.val_succ, Nat.succ_le_iff]

lemma convexIndependent_const_add {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) (p : ι → E) :
    ConvexIndependent ℝ (fun i => c + p i) ↔ ConvexIndependent ℝ p := by
  have himg : ∀ s : Set ι, (fun k => c + p k) '' s = (c + ·) '' (p '' s) := fun s =>
    Set.image_comp (c + ·) p s
  have hcvx : ∀ S : Set E, convexHull ℝ ((c + ·) '' S) = (c + ·) '' convexHull ℝ S := by
    intro S
    have h := (AffineMap.image_convexHull (AffineEquiv.constVAdd ℝ E c).toAffineMap S).symm
    simpa [AffineEquiv.constVAdd_apply] using h
  constructor <;> intro h s i hmem
  · apply h s i
    rw [himg, hcvx]
    exact ⟨p i, hmem, rfl⟩
  · rw [himg, hcvx] at hmem
    rcases hmem with ⟨y, hy, hyc⟩
    have : y = p i := add_left_cancel hyc
    subst this
    exact h s i hy

lemma convexIndependent_arrive_iff {m d : ℕ} (x : Input (m + 1) d) :
    ConvexIndependent ℝ (arrive x) ↔ Good (fun p : Fin m × Fin d => x (p.1.succ, p.2)) := by
  unfold Good
  have heq : arrive x = fun t => (fun j => x (0, j)) + positions (fun p => x (p.1.succ, p.2)) t :=
    funext (arrive_eq_vadd_positions x)
  rw [heq]
  exact convexIndependent_const_add _ _

lemma probability_eq_iid_good (m d : ℕ) :
    probability m d = iid (Fin m × Fin d) {x : Input m d | Good x} := by
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  have : IsProbabilityMeasure (iid (Fin d)) := isProbabilityMeasure_iid (Fin d)
  have : IsProbabilityMeasure (iid (Fin m × Fin d)) := isProbabilityMeasure_iid (Fin m × Fin d)
  unfold probability
  let e := splitFirstEquiv m d
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin d ⊕ (Fin m × Fin d) => ℝ) e
  let e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ (Fin m × Fin d) => ℝ)
  let mp1 : MeasurePreserving e1
      (iid (Fin (m + 1) × Fin d)) (iid (Fin d ⊕ (Fin m × Fin d))) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => unitLaw) e
  let mp2 : MeasurePreserving e2
      (iid (Fin d ⊕ (Fin m × Fin d))) ((iid (Fin d)).prod (iid (Fin m × Fin d))) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => unitLaw)
  let mp := mp2.comp mp1
  let E : Set (Input m d) := {x | Good x}
  have hpre : (e2 ∘ e1) ⁻¹' (Set.univ ×ˢ E) =
      {x : Input (m + 1) d | ConvexIndependent ℝ (arrive x)} := by
    ext x
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, E]
    have htail : (e2 (e1 x)).2 = fun p : Fin m × Fin d => x (p.1.succ, p.2) := by
      funext ⟨q, j⟩
      rfl
    rw [htail, convexIndependent_arrive_iff]
  rw [← hpre, mp.measure_preimage_emb (e1.trans e2).measurableEmbedding]
  rw [Measure.prod_prod, measure_univ, one_mul]

/-! ### 2. Openness of `ConvexIndependent` and Clause 1 (dyadic exhaustion) -/

lemma mem_inner_iff {ι : Type*} [Fintype ι] {E : Set (ι → ℝ)} {j : ℕ} {a : ι → Fin (2 ^ j)} :
    a ∈ HullCubes.inner E j ↔ cell a ⊆ E := by
  unfold HullCubes.inner
  simp

lemma mem_convexHull_image_iff_simplex {ι : Type*} [Fintype ι] {d : ℕ}
    (p : ι → (Fin d → ℝ)) (y : Fin d → ℝ) :
    y ∈ convexHull ℝ (Set.range p) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∑ i, w i • p i = y) := by
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Finset.convexHull_eq]
  constructor
  · rintro ⟨w, hw0, hw1, hcm⟩
    classical
    have hsurj : ∀ z ∈ Finset.univ.image p, ∃ i : ι, p i = z := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    choose pick hpick using hsurj
    let v : ι → ℝ := fun i =>
      ∑ z ∈ (Finset.univ.image p).attach, if pick z.1 z.2 = i then w z.1 else 0
    refine ⟨v, ?_, ?_, ?_⟩
    · intro i
      exact Finset.sum_nonneg fun z _ => by split_ifs; exact hw0 z.1 z.2; exact le_rfl
    · dsimp only [v]
      rw [Finset.sum_comm]
      have hinner : ∀ z ∈ (Finset.univ.image p).attach,
          (∑ i : ι, if pick z.1 z.2 = i then w z.1 else 0) = w z.1 := fun z _ => by
        simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_attach (Finset.univ.image p) w, hw1]
    · dsimp only [v]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      have hinner : ∀ z ∈ (Finset.univ.image p).attach,
          (∑ i : ι, (if pick z.1 z.2 = i then w z.1 else 0) • p i) = w z.1 • z.1 := by
        intro z _
        simp [hpick z.1 z.2]
      rw [Finset.sum_congr rfl hinner,
        Finset.sum_attach (Finset.univ.image p) (fun z => w z • z)]
      rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hcm
      exact hcm
  · rintro ⟨w, hw0, hw1, hsum⟩
    classical
    let u : (Fin d → ℝ) → ℝ := fun z => ∑ i ∈ Finset.univ.filter (fun i => p i = z), w i
    refine ⟨u, ?_, ?_, ?_⟩
    · intro z _
      exact Finset.sum_nonneg fun i _ => hw0 i
    · dsimp only [u]
      rw [Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
        (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
      exact hw1
    · rw [Finset.centerMass_eq_of_sum_1 _ id]
      · dsimp only [u, id]
        have hfib : ∀ z ∈ Finset.univ.image p,
            (∑ i ∈ Finset.univ.filter (fun i => p i = z), w i) • z =
            ∑ i ∈ Finset.univ.filter (fun i => p i = z), w i • p i := by
          intro z _
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hfib,
          Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
            (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
        exact hsum
      · dsimp only [u]
        rw [Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ.image p)
          (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
        exact hw1

lemma convexIndependent_iff_not_mem_compl {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ι → E) :
    ConvexIndependent ℝ p ↔ ∀ i : ι, p i ∉ convexHull ℝ (p '' {j | j ≠ i}) := by
  constructor
  · intro h i hmem
    exact h {j | j ≠ i} i hmem rfl
  · intro h s i hmem
    by_contra his
    have hsub : s ⊆ {j | j ≠ i} := fun j hj heq => his (heq ▸ hj)
    exact h i (convexHull_mono (Set.image_mono hsub) hmem)

lemma isOpen_convexIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} :
    IsOpen {p : ι → (Fin d → ℝ) | ConvexIndependent ℝ p} := by
  have heq : {p : ι → (Fin d → ℝ) | ConvexIndependent ℝ p} =
      ⋂ i : ι, ({p : ι → (Fin d → ℝ) | p i ∈ convexHull ℝ (p '' {j | j ≠ i})})ᶜ := by
    ext p
    simp [convexIndependent_iff_not_mem_compl]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => isClosed_compl_iff.mp ?_
  rw [compl_compl]
  refine IsSeqClosed.isClosed fun seq p hseq hlim => ?_
  let K : Set ({j : ι // j ≠ i} → ℝ) :=
    {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.univ.pi fun _ : {j : ι // j ≠ i} => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset ?_ ?_
    · have hc1 : IsClosed {w : {j : ι // j ≠ i} → ℝ | ∀ j, 0 ≤ w j} := by
        have : {w : {j : ι // j ≠ i} → ℝ | ∀ j, 0 ≤ w j} =
            ⋂ j, {w | 0 ≤ w j} := by ext w; simp
        rw [this]
        exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
      have hc2 : IsClosed {w : {j : ι // j ≠ i} → ℝ | ∑ j, w j = 1} :=
        isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
      exact hc1.inter hc2
    · intro w hw j _
      refine ⟨hw.1 j, ?_⟩
      have hle : w j ≤ ∑ k : {j : ι // j ≠ i}, w k :=
        Finset.single_le_sum (fun k _ => hw.1 k) (Finset.mem_univ j)
      linarith [hw.2]
  have hrange : ∀ q : ι → (Fin d → ℝ), q '' {j | j ≠ i} = Set.range (fun j : {j : ι // j ≠ i} => q j.1) := by
    intro q; ext z; simp
  have hex : ∀ n : ℕ, ∃ w ∈ K, ∑ j : {j : ι // j ≠ i}, w j • seq n j.1 = seq n i := by
    intro n
    have hn := hseq n
    rw [Set.mem_ofPred_eq, hrange] at hn
    obtain ⟨w, hw0, hw1, hsum⟩ := (mem_convexHull_image_iff_simplex _ _).mp hn
    exact ⟨w, ⟨hw0, hw1⟩, hsum⟩
  choose w hwK hwsum using hex
  obtain ⟨w0, hw0K, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hwK
  have hlim_phi : Tendsto (seq ∘ φ) atTop (𝓝 p) := hlim.comp hφ_mono.tendsto_atTop
  have hsum_lim : Tendsto (fun n => ∑ j : {j : ι // j ≠ i}, w (φ n) j • seq (φ n) j.1)
      atTop (𝓝 (∑ j : {j : ι // j ≠ i}, w0 j • p j.1)) := by
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    have h1 : Tendsto (fun n => w (φ n) j) atTop (𝓝 (w0 j)) :=
      (continuous_apply j).continuousAt.tendsto.comp hφ_lim
    have h2 : Tendsto (fun n => seq (φ n) j.1) atTop (𝓝 (p j.1)) :=
      (continuous_apply j.1).continuousAt.tendsto.comp hlim_phi
    exact h1.smul h2
  have hrhs_lim : Tendsto (fun n => seq (φ n) i) atTop (𝓝 (p i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hlim_phi
  have hsum_eq : (fun n => ∑ j : {j : ι // j ≠ i}, w (φ n) j • seq (φ n) j.1) =
      fun n => seq (φ n) i := funext fun n => hwsum (φ n)
  rw [hsum_eq] at hsum_lim
  have heq_val : ∑ j : {j : ι // j ≠ i}, w0 j • p j.1 = p i :=
    tendsto_nhds_unique hsum_lim hrhs_lim
  rw [Set.mem_ofPred_eq, hrange]
  exact (mem_convexHull_image_iff_simplex _ _).mpr ⟨w0, hw0K.1, hw0K.2, heq_val⟩

lemma continuous_positions (m d : ℕ) : Continuous (positions (m := m) (d := d)) := by
  refine continuous_pi fun t => continuous_pi fun j => ?_
  unfold positions
  refine continuous_finsetSum Finset.univ fun q _ => ?_
  split_ifs
  · exact continuous_apply (q, j)
  · exact continuous_const

lemma isOpen_good (m d : ℕ) : IsOpen {x : Input m d | Good x} :=
  isOpen_convexIndependent.preimage (continuous_positions m d)

lemma clause1_dyadic (m d : ℕ) :
    probability m d =
      ⨆ j : ℕ, (inner {x : Input m d | Good x} j).card *
        (ENNReal.ofReal (1 / (2 ^ j : ℝ))) ^ (m * d) := by
  rw [probability_eq_iid_good, iid_apply_eq_volume]
  let U : Set (Input m d) := {x | Good x}
  have hUopen : IsOpen U := isOpen_good m d
  let S : ℕ → Set (Input m d) := fun j => ⋃ a ∈ inner U j, cell a
  have hS_mono : Monotone S := by
    intro j1 j2 hle
    have hstep : ∀ j, S j ⊆ S (j + 1) := by
      intro j x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨a, ha_in, hx_cell⟩
      have ha_sub : cell a ⊆ U := mem_inner_iff.mp ha_in
      let b : (Fin m × Fin d) → Fin (2 ^ (j + 1)) := fun i =>
        if (2 * (a i).val + 1 : ℝ) / (2 ^ (j + 1) : ℝ) ≤ x i then
          ⟨2 * (a i).val + 1, by have := (a i).isLt; rw [pow_succ]; omega⟩
        else
          ⟨2 * (a i).val, by have := (a i).isLt; rw [pow_succ]; omega⟩
      have hcell_sub : cell b ⊆ cell a := by
        intro y hy i _
        have hyi := hy i (Set.mem_univ i)
        simp only [Set.mem_Ico] at hyi ⊢
        dsimp only [b] at hyi
        have hpow : (2 ^ (j + 1) : ℝ) = 2 * (2 ^ j : ℝ) := by rw [pow_succ, mul_comm]
        push_cast at hyi ⊢
        split_ifs at hyi with hcmp
        · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hyi
          have h1 : ((a i).val : ℝ) / (2 ^ j : ℝ) ≤ (2 * ((a i).val : ℝ) + 1) / (2 ^ (j + 1) : ℝ) := by
            rw [hpow]; field_simp; linarith
          have h2 : (2 * ((a i).val : ℝ) + 1 + 1) / (2 ^ (j + 1) : ℝ) = (((a i).val : ℝ) + 1) / (2 ^ j : ℝ) := by
            rw [hpow]; field_simp; ring
          exact ⟨le_trans h1 hyi.1, by linarith⟩
        · simp only [Nat.cast_mul, Nat.cast_ofNat] at hyi
          have h1 : (2 * ((a i).val : ℝ)) / (2 ^ (j + 1) : ℝ) = ((a i).val : ℝ) / (2 ^ j : ℝ) := by
            rw [hpow]; field_simp
          have h2 : (2 * ((a i).val : ℝ) + 1) / (2 ^ (j + 1) : ℝ) ≤ (((a i).val : ℝ) + 1) / (2 ^ j : ℝ) := by
            rw [hpow]; field_simp; linarith
          exact ⟨by linarith, lt_of_lt_of_le hyi.2 h2⟩
      have hxb : x ∈ cell b := by
        intro i _
        have hxi := hx_cell i (Set.mem_univ i)
        simp only [Set.mem_Ico] at hxi ⊢
        have hpow : (2 ^ (j + 1) : ℝ) = 2 * (2 ^ j : ℝ) := by rw [pow_succ, mul_comm]
        push_cast at hxi ⊢
        dsimp only [b]
        split_ifs with hcmp
        · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          refine ⟨hcmp, ?_⟩
          have h2 : (2 * ((a i).val : ℝ) + 1 + 1) / (2 ^ (j + 1) : ℝ) = (((a i).val : ℝ) + 1) / (2 ^ j : ℝ) := by
            rw [hpow]; field_simp; ring
          linarith
        · simp only [Nat.cast_mul, Nat.cast_ofNat]
          refine ⟨?_, lt_of_not_ge hcmp⟩
          have h1 : (2 * ((a i).val : ℝ)) / (2 ^ (j + 1) : ℝ) = ((a i).val : ℝ) / (2 ^ j : ℝ) := by
            rw [hpow]; field_simp
          linarith
      exact Set.mem_iUnion₂.mpr ⟨b, mem_inner_iff.mpr (Set.Subset.trans hcell_sub ha_sub), hxb⟩
    induction hle with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans ih (hstep _)
  have hUnion : (⋃ j : ℕ, S j) = U ∩ unitCube (Fin m × Fin d) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
      rcases Set.mem_iUnion₂.mp hj with ⟨a, ha_in, hxa⟩
      exact ⟨mem_inner_iff.mp ha_in hxa,
        cell_subset_unitCube (by positivity : 0 < 2 ^ j) a hxa⟩
    · rintro ⟨hxU, hxcube⟩
      obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hUopen x hxU
      obtain ⟨j, hj⟩ : ∃ j : ℕ, 1 / (2 ^ j : ℝ) < r := by
        obtain ⟨j, hj⟩ := exists_nat_gt (1 / r)
        refine ⟨j, ?_⟩
        have h2j : (j : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
        have hinv : 1 / r < (2 ^ j : ℝ) := lt_trans hj h2j
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ j : ℝ))]
        rw [div_lt_iff₀ hrpos] at hinv
        linarith
      have h2pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
      have hlt : ∀ i : Fin m × Fin d, ⌊(2 ^ j : ℝ) * x i⌋₊ < 2 ^ j := by
        intro i
        have hxi := hxcube i (Set.mem_univ i)
        simp only [Set.mem_Ico] at hxi
        have hprod : (2 ^ j : ℝ) * x i < ((2 ^ j : ℕ) : ℝ) := by push_cast; nlinarith
        exact (Nat.floor_lt (mul_nonneg (le_of_lt h2pos) hxi.1)).mpr hprod
      let a : (Fin m × Fin d) → Fin (2 ^ j) := fun i => ⟨⌊(2 ^ j : ℝ) * x i⌋₊, hlt i⟩
      have hxa : x ∈ cell a := by
        intro i _
        have hxi := hxcube i (Set.mem_univ i)
        simp only [Set.mem_Ico] at hxi ⊢
        have hnn : 0 ≤ (2 ^ j : ℝ) * x i := mul_nonneg (le_of_lt h2pos) hxi.1
        dsimp only [a]
        push_cast
        constructor
        · rw [div_le_iff₀ h2pos, mul_comm (x i)]; exact Nat.floor_le hnn
        · rw [lt_div_iff₀ h2pos, mul_comm (x i)]; exact Nat.lt_floor_add_one _
      have hcell_sub : cell a ⊆ U := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, dist_pi_lt_iff hrpos]
        intro i
        have hxi := hxa i (Set.mem_univ i)
        have hyi := hy i (Set.mem_univ i)
        simp only [Set.mem_Ico] at hxi hyi
        push_cast at hxi hyi
        rw [Real.dist_eq, abs_lt]
        have hdiff : (((a i).val : ℝ) + 1) / (2 ^ j : ℝ) - ((a i).val : ℝ) / (2 ^ j : ℝ) =
            1 / (2 ^ j : ℝ) := by ring
        constructor <;> linarith
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨a, mem_inner_iff.mpr hcell_sub, hxa⟩⟩
  rw [← hUnion, hS_mono.measure_iUnion]
  refine iSup_congr fun j => ?_
  have hmeas : ∀ a : (Fin m × Fin d) → Fin (2 ^ j), MeasurableSet (cell a) := fun a =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hdisj : Set.PairwiseDisjoint (inner U j : Set ((Fin m × Fin d) → Fin (2 ^ j))) cell :=
    fun a _ b _ hne => cell_pairwiseDisjoint (by positivity : 0 < 2 ^ j) hne
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun a _ => hmeas a)]
  have hterm : ∀ a ∈ inner U j,
      volume (cell a) = (ENNReal.ofReal (1 / (2 ^ j : ℝ))) ^ (m * d) := by
    intro a _
    rw [volume_cell a]
    simp [Fintype.card_prod]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-! ### 3. Clauses 2, 3, and 4: Carathéodory exit, multilinearity, and leading principal minors -/

/-- The `d' × d'` matrix of consecutive block increments determined by a `(d' + 1)`-subset `T`. -/
def blockMatrix {m d d' : ℕ} {T : Finset (Fin (m + 1))} (hT : T.card = d' + 1) (hd' : d' ≤ d)
    (x : Input m d) : Matrix (Fin d') (Fin d') ℝ :=
  let t := T.orderEmbOfFin hT
  Matrix.of fun r j =>
    ∑ q : Fin m,
      if (t r.castSucc).val ≤ q.val ∧ q.val < (t r.succ).val then
        x (q, ⟨j.val, by omega⟩)
      else 0

lemma blockMatrix_entry_eq_sub {m d d' : ℕ} {T : Finset (Fin (m + 1))}
    (hT : T.card = d' + 1) (hd' : d' ≤ d) (x : Input m d) (r j : Fin d') :
    let t := T.orderEmbOfFin hT
    blockMatrix hT hd' x r j =
      positions x (t r.succ) ⟨j.val, by omega⟩ - positions x (t r.castSucc) ⟨j.val, by omega⟩ := by
  intro t
  unfold blockMatrix positions
  simp only [Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hlt : (T.orderEmbOfFin hT r.castSucc).val < (T.orderEmbOfFin hT r.succ).val :=
    (T.orderEmbOfFin hT).strictMono Fin.castSucc_lt_succ
  dsimp only [t]
  by_cases h1 : q.val < (T.orderEmbOfFin hT r.succ).val <;>
    by_cases h2 : q.val < (T.orderEmbOfFin hT r.castSucc).val
  · simp [h1, h2]
  · have hyes : (T.orderEmbOfFin hT r.castSucc).val ≤ q.val ∧
        q.val < (T.orderEmbOfFin hT r.succ).val := by omega
    simp [h1, h2, hyes]
  · omega
  · simp [h1, h2]

lemma abel_sum_fin {n : ℕ} (w : Fin (n + 1) → ℝ) (f : Fin (n + 1) → ℝ) :
    ∑ r : Fin n, (∑ i : Fin (n + 1), if r.val < i.val then w i else 0) * (f r.succ - f r.castSucc) =
      (∑ i : Fin (n + 1), w i * f i) - (∑ i : Fin (n + 1), w i) * f 0 := by
  have hswap :
      ∑ r : Fin n, (∑ i : Fin (n + 1), if r.val < i.val then w i else 0) * (f r.succ - f r.castSucc) =
      ∑ i : Fin (n + 1), w i * (∑ r : Fin n, if r.val < i.val then (f r.succ - f r.castSucc) else 0) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [hswap]
  have htele : ∀ k : ℕ, (hk : k < n + 1) →
      (∑ r : Fin n, if r.val < k then (f r.succ - f r.castSucc) else 0) = f ⟨k, hk⟩ - f 0 := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hsplit : ∀ r : Fin n,
          (if r.val < k + 1 then (f r.succ - f r.castSucc) else 0) =
          (if r.val < k then (f r.succ - f r.castSucc) else 0) +
          (if r = ⟨k, hk'⟩ then (f r.succ - f r.castSucc) else 0) := by
        intro r
        by_cases hr1 : r.val < k
        · have hr2 : r.val < k + 1 := by omega
          have hr3 : r ≠ ⟨k, hk'⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [hr1, hr2, hr3]
        · by_cases hr3 : r = ⟨k, hk'⟩
          · subst hr3; simp
          · have hr2 : ¬ r.val < k + 1 := by
              intro hlt; apply hr3; exact Fin.ext (by dsimp only; omega)
            simp [hr1, hr2, hr3]
      rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib,
        ih (by omega)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h1 : (⟨k, hk'⟩ : Fin n).succ = ⟨k + 1, hk⟩ := Fin.ext rfl
      have h2 : (⟨k, hk'⟩ : Fin n).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
      rw [h1, h2]; ring
  have hinner : ∀ i : Fin (n + 1),
      w i * (∑ r : Fin n, if r.val < i.val then (f r.succ - f r.castSucc) else 0) =
      w i * f i - w i * f 0 := by
    intro i
    rw [htele i.val i.isLt]
    ring
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_sub_distrib, ← Finset.sum_mul]

lemma affineIndependent_of_blockMatrix_det_ne_zero {m d d' : ℕ} {T : Finset (Fin (m + 1))}
    (hT : T.card = d' + 1) (hd' : d' ≤ d) {x : Input m d}
    (hdet : (blockMatrix hT hd' x).det ≠ 0) :
    let t := T.orderEmbOfFin hT
    AffineIndependent ℝ (fun i : Fin (d' + 1) => positions x (t i)) := by
  intro t
  rw [affineIndependent_iff]
  intro s w hw_sum hvs
  let wFull : Fin (d' + 1) → ℝ := fun i => if i ∈ s then w i else 0
  have hwFull_sum : ∑ i : Fin (d' + 1), wFull i = 0 := by
    dsimp only [wFull]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hw_sum
  have hwFull_pts : ∀ j : Fin d, ∑ i : Fin (d' + 1), wFull i * positions x (t i) j = 0 := by
    intro j
    have h0 := congrFun hvs j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    dsimp only [wFull]
    have : ∑ i : Fin (d' + 1), (if i ∈ s then w i else 0) * positions x (t i) j =
        ∑ i ∈ s, w i * positions x (t i) j := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun i _ => rfl
    rw [this]
    exact h0
  let c : Fin d' → ℝ := fun r => ∑ i : Fin (d' + 1), if r.val < i.val then wFull i else 0
  have hcM : c ᵥ* blockMatrix hT hd' x = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hrew : ∀ r : Fin d', c r * blockMatrix hT hd' x r j =
        c r * (positions x (t r.succ) ⟨j.val, by omega⟩ -
          positions x (t r.castSucc) ⟨j.val, by omega⟩) := fun r => by
      rw [blockMatrix_entry_eq_sub hT hd' x r j]
    rw [Finset.sum_congr rfl fun r _ => hrew r]
    dsimp only [c]
    rw [abel_sum_fin wFull (fun i => positions x (t i) ⟨j.val, by omega⟩),
      hwFull_pts ⟨j.val, by omega⟩, hwFull_sum]
    ring
  have hc0 : c = 0 := by
    have hmul : (c ᵥ* blockMatrix hT hd' x) ᵥ* (blockMatrix hT hd' x).adjugate = 0 := by
      rw [hcM, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hdet
  have hwFull_zero : ∀ i : Fin (d' + 1), wFull i = 0 := by
    have hsucc : ∀ r : Fin d', wFull r.succ = 0 := by
      intro r
      have hcr : c r = 0 := congrFun hc0 r
      by_cases hlast : r.val + 1 = d'
      · have heq : c r = wFull r.succ := by
          dsimp only [c]
          rw [Finset.sum_eq_single r.succ]
          · simp
          · intro i _ hne
            have : ¬ r.val < i.val := by
              intro hlt; apply hne; exact Fin.ext (by have := i.isLt; simp; omega)
            rw [if_neg this]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
      · let r' : Fin d' := ⟨r.val + 1, by omega⟩
        have hcr' : c r' = 0 := congrFun hc0 r'
        have hdiff : c r - c r' = wFull r.succ := by
          dsimp only [c, r']
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r.succ]
          · simp
          · intro i _ hne
            have h1 : r.val < i.val ↔ r.val + 1 < i.val := by
              constructor <;> intro h
              · have : i.val ≠ r.val + 1 := fun heq => hne (Fin.ext (by simp [heq]))
                omega
              · omega
            by_cases hlt : r.val < i.val
            · rw [if_pos hlt, if_pos (h1.mp hlt), sub_self]
            · rw [if_neg hlt, if_neg (fun h => hlt (h1.mpr h)), sub_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        linarith
    intro i
    refine Fin.cases ?_ hsucc i
    rw [Fin.sum_univ_succ] at hwFull_sum
    have hrest : ∑ r : Fin d', wFull r.succ = 0 := Finset.sum_eq_zero fun r _ => hsucc r
    linarith
  intro i hi
  have := hwFull_zero i
  dsimp only [wFull] at this
  rw [if_pos hi] at this
  exact this

lemma convexIndependent_of_affineIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {p : ι → (Fin d → ℝ)} (haff : AffineIndependent ℝ p) :
    ConvexIndependent ℝ p := by
  rw [convexIndependent_iff_not_mem_compl]
  intro i hmem
  have hrange : p '' {j | j ≠ i} = Set.range (fun j : {j : ι // j ≠ i} => p j.1) := by
    ext z; simp
  rw [hrange] at hmem
  obtain ⟨w, _, hw1, hwsum⟩ := (mem_convexHull_image_iff_simplex _ _).mp hmem
  let c : ι → ℝ := fun j => if h : j = i then -1 else w ⟨j, h⟩
  have hc_sum : ∑ j : ι, c j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)]
    have hci : c i = -1 := by simp [c]
    have hrest : ∑ j ∈ Finset.univ.erase i, c j = ∑ j : {j : ι // j ≠ i}, w j := by
      symm
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro j _; dsimp only [c]; rw [dif_neg j.2]
    rw [hci, hrest, hw1]; ring
  have hc_pts : ∑ j : ι, c j • p j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => c j • p j) (Finset.mem_univ i)]
    have hci : c i = -1 := by simp [c]
    have hrest : ∑ j ∈ Finset.univ.erase i, c j • p j = ∑ j : {j : ι // j ≠ i}, w j • p j.1 := by
      symm
      refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro j hj; exact ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
      · intro j _; dsimp only [c]; rw [dif_neg j.2]
    rw [hci, hrest, hwsum, neg_one_smul, neg_add_cancel]
  have hzero := (affineIndependent_iff.mp haff) Finset.univ c hc_sum hc_pts i (Finset.mem_univ i)
  have hci : c i = -1 := by simp [c]
  linarith

lemma card_le_add_one_of_affineIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {p : ι → (Fin d → ℝ)} (haff : AffineIndependent ℝ p) :
    Fintype.card ι ≤ d + 1 := by
  by_cases hne : Nonempty ι
  · obtain ⟨i0⟩ := hne
    have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p i0).mp haff
    have hle := hli.fintype_card_le_finrank
    rw [Module.finrank_fin_fun] at hle
    have hcard_sub : Fintype.card {j : ι // j ≠ i0} = Fintype.card ι - 1 := by
      have h1 : Fintype.card {j : ι // j ≠ i0} = (Finset.univ.erase i0).card :=
        Fintype.card_of_subtype (Finset.univ.erase i0) (by simp)
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega
  · have h0 : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    omega

lemma exists_zero_det_in_cell {m d K : ℕ} (_hm : 0 < m) (hd : 0 < d)
    {a : (Fin m × Fin d) → Fin K} {u v : Input m d}
    (hu : u ∈ cell a) (hv : v ∈ cell a) (hGoodU : Good u) (hBadV : ¬ Good v) :
    ∃ y ∈ cell a, ∃ T : Finset (Fin (m + 1)),
      ∃ hT : T.card = min d m + 1,
        (blockMatrix hT (Nat.min_le_left d m) y).det = 0 := by
  classical
  by_cases hmd : m ≤ d
  · -- Case m ≤ d: min d m = m, T = univ, y = v works directly!
    have hmin : min d m = m := Nat.min_eq_right hmd
    have hT : (Finset.univ : Finset (Fin (m + 1))).card = min d m + 1 := by
      simp [hmin]
    refine ⟨v, hv, Finset.univ, hT, ?_⟩
    by_contra hdet
    have haff := affineIndependent_of_blockMatrix_det_ne_zero hT (Nat.min_le_left d m) hdet
    have hcvx := convexIndependent_of_affineIndependent haff
    -- Reindex from Fin (min d m + 1) back to Fin (m + 1) via orderEmbOfFin (bijective on univ)
    let t := (Finset.univ : Finset (Fin (m + 1))).orderEmbOfFin hT
    have hsurj : Function.Surjective t := by
      intro i
      have hi : i ∈ ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) :=
        Finset.mem_coe.mpr (Finset.mem_univ i)
      rw [← Finset.range_orderEmbOfFin (Finset.univ : Finset (Fin (m + 1))) hT] at hi
      exact hi
    apply hBadV
    unfold Good
    rw [convexIndependent_iff_not_mem_compl]
    intro i hmem
    obtain ⟨k, rfl⟩ := hsurj i
    have himg : positions v '' {j | j ≠ t k} =
        (fun r => positions v (t r)) '' {r | r ≠ k} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hne, rfl⟩
        obtain ⟨r, rfl⟩ := hsurj j
        exact ⟨r, fun hr => hne (congrArg t hr), rfl⟩
      · rintro ⟨r, hne, rfl⟩
        exact ⟨t r, fun ht => hne (t.injective ht), rfl⟩
    rw [himg] at hmem
    exact (convexIndependent_iff_not_mem_compl _).mp hcvx k hmem
  · -- Case d < m: min d m = d; walk along segment from u to v to the first exit point y*
    have hdm : d < m := by omega
    have hmin : min d m = d := Nat.min_eq_left (by omega)
    let γ : ℝ → Input m d := fun s => (1 - s) • u + s • v
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_cell : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ cell a := by
      have hconv : Convex ℝ (cell a) := convex_pi fun _ _ => convex_Ico _ _
      intro s hs
      have h0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      exact hconv hu hv h0 hs.1 (by ring)
    let BadSet : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ¬ Good (γ s)}
    have h1_mem : (1 : ℝ) ∈ BadSet := by
      refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
      have hγ1 : γ 1 = v := by simp [γ]
      rwa [hγ1]
    have hBad_closed : IsClosed BadSet :=
      isClosed_Icc.inter ((isOpen_good m d).isClosed_compl.preimage hγ_cont)
    let sStar : ℝ := sInf BadSet
    have hsStar_mem : sStar ∈ BadSet :=
      hBad_closed.csInf_mem ⟨1, h1_mem⟩ ⟨0, fun s hs => hs.1.1⟩
    have hsStar_pos : 0 < sStar := by
      have hγ0 : γ 0 = u := by simp [γ]
      have hopen0 : IsOpen (γ ⁻¹' {x | Good x}) := (isOpen_good m d).preimage hγ_cont
      have h0_in : (0 : ℝ) ∈ γ ⁻¹' {x | Good x} := by simp [hγ0, hGoodU]
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen0 0 h0_in
      have hle : min (1 : ℝ) (ε / 2) ≤ sStar := by
        refine le_csInf ⟨1, h1_mem⟩ fun s hs => ?_
        by_contra hlt
        have hdist : dist s 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.1]
          have : s < ε / 2 := lt_of_lt_of_le (not_le.mp hlt) (min_le_right _ _)
          linarith
        exact hs.2 (hball hdist)
      have hmin_pos : 0 < min (1 : ℝ) (ε / 2) := lt_min one_pos (half_pos hεpos)
      linarith
    have hgood_before : ∀ s ∈ Set.Ico (0 : ℝ) sStar, Good (γ s) := by
      intro s hs
      by_contra hbad
      have hs_in : s ∈ BadSet := ⟨⟨hs.1, le_trans (le_of_lt hs.2) hsStar_mem.1.2⟩, hbad⟩
      have hle := csInf_le ⟨0, fun t ht => ht.1.1⟩ hs_in
      linarith [hs.2]
    let yStar : Input m d := γ sStar
    have hyStar_cell : yStar ∈ cell a := hγ_cell sStar hsStar_mem.1
    have hyStar_bad : ¬ Good yStar := hsStar_mem.2
    -- Extract i₀ with positions yStar i₀ ∈ convexHull ℝ (positions yStar '' {j | j ≠ i₀})
    unfold Good at hyStar_bad
    rw [convexIndependent_iff_not_mem_compl] at hyStar_bad
    push Not at hyStar_bad
    obtain ⟨i₀, hi₀_mem⟩ := hyStar_bad
    -- Apply Carathéodory (convexHull_eq_union)
    rw [convexHull_eq_union] at hi₀_mem
    rcases Set.mem_iUnion.mp hi₀_mem with ⟨tPts, ht1⟩
    rcases Set.mem_iUnion.mp ht1 with ⟨ht_sub, ht2⟩
    rcases Set.mem_iUnion.mp ht2 with ⟨ht_aff, hi₀_in_t⟩
    -- Pull tPts back injectively to a finset S ⊆ univ.erase i₀
    have hpre : ∀ z ∈ tPts, ∃ j : Fin (m + 1), j ≠ i₀ ∧ positions yStar j = z := fun z hz => by
      rcases ht_sub hz with ⟨j, hjne, hjz⟩
      exact ⟨j, hjne, hjz⟩
    choose idx hidx_ne hidx_eq using hpre
    let S : Finset (Fin (m + 1)) := tPts.attach.image (fun z => idx z.1 z.2)
    have hi₀_not_S : i₀ ∉ S := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨z, _, hz⟩
      exact hidx_ne z.1 z.2 hz
    have hS_inj : Set.InjOn (positions yStar) (S : Set (Fin (m + 1))) := by
      intro j1 hj1 j2 hj2 heq
      rcases Finset.mem_image.mp hj1 with ⟨z1, _, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨z2, _, rfl⟩
      have hzeq : z1.1 = z2.1 := by rw [← hidx_eq z1.1 z1.2, ← hidx_eq z2.1 z2.2, heq]
      have hzsub : z1 = z2 := Subtype.ext hzeq
      rw [hzsub]
    have hS_img : positions yStar '' (S : Set (Fin (m + 1))) = (tPts : Set (Fin d → ℝ)) := by
      ext z
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨z', _, rfl⟩
        rw [hidx_eq z'.1 z'.2]; exact z'.2
      · intro hz
        exact ⟨idx z hz, Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩, hidx_eq z hz⟩
    have hS_card : S.card = tPts.card := by
      have himg_fin : S.image (positions yStar) = tPts := by
        rw [← Finset.coe_inj, Finset.coe_image]; exact hS_img
      rw [← himg_fin, Finset.card_image_of_injOn hS_inj]
    have hS_aff : AffineIndependent ℝ (fun j : S => positions yStar j.1) := by
      let e : S ≃ tPts := Equiv.ofBijective
        (fun j => ⟨positions yStar j.1, by
          have : positions yStar j.1 ∈ (tPts : Set (Fin d → ℝ)) := by
            rw [← hS_img]; exact ⟨j.1, j.2, rfl⟩
          exact this⟩)
        ⟨fun j1 j2 h => Subtype.ext (hS_inj j1.2 j2.2 (congrArg Subtype.val h)),
         fun z => ⟨⟨idx z.1 z.2, Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, rfl⟩⟩,
           Subtype.ext (hidx_eq z.1 z.2)⟩⟩
      exact ht_aff.comp_embedding e.toEmbedding
    have hS_le : S.card ≤ d + 1 := by
      have hfin := card_le_add_one_of_affineIndependent hS_aff
      simpa [Fintype.card_coe] using hfin
    -- Express positions yStar i₀ as a convex combination over S
    have hi₀_range : positions yStar i₀ ∈ convexHull ℝ (Set.range (fun j : S => positions yStar j.1)) := by
      have : Set.range (fun j : S => positions yStar j.1) = (tPts : Set (Fin d → ℝ)) := by
        rw [← hS_img]; ext z; simp
      rw [this]; exact hi₀_in_t
    obtain ⟨w, hw0, hw1, hwsum⟩ := (mem_convexHull_image_iff_simplex _ _).mp hi₀_range
    -- Show we can find S₀ ⊆ S with S₀.card ≤ d and positions yStar i₀ ∈ convexHull ℝ (positions yStar '' S₀)
    have hExistsS0 : ∃ S₀ : Finset (Fin (m + 1)), S₀ ⊆ S ∧ S₀.card ≤ d ∧
        positions yStar i₀ ∈ convexHull ℝ (positions yStar '' (S₀ : Set (Fin (m + 1)))) := by
      by_cases hcard_le : S.card ≤ d
      · refine ⟨S, Finset.Subset.rfl, hcard_le, ?_⟩
        rw [hS_img]; exact hi₀_in_t
      · have hcard_eq : S.card = d + 1 := by omega
        by_cases hzero : ∃ j1 : S, w j1 = 0
        · obtain ⟨j1, hj1_zero⟩ := hzero
          let S₀ := S.erase j1.1
          have hS₀_sub : S₀ ⊆ S := Finset.erase_subset _ _
          have hS₀_card : S₀.card ≤ d := by
            rw [Finset.card_erase_of_mem j1.2, hcard_eq]; omega
          refine ⟨S₀, hS₀_sub, hS₀_card, ?_⟩
          have hrange0 : positions yStar '' (S₀ : Set (Fin (m + 1))) =
              Set.range (fun j : S₀ => positions yStar j.1) := by ext z; simp
          rw [hrange0]
          refine (mem_convexHull_image_iff_simplex _ _).mpr ⟨fun j => w ⟨j.1, hS₀_sub j.2⟩,
            fun j => hw0 _, ?_, ?_⟩
          · have hsum_erase : ∑ j : S₀, w ⟨j.1, hS₀_sub j.2⟩ = ∑ j ∈ Finset.univ.erase j1, w j := by
              refine Finset.sum_bij (fun j _ => ⟨j.1, hS₀_sub j.2⟩) ?_ ?_ ?_ ?_
              · intro j _
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                intro heq
                exact (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val heq)
              · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : S → Fin (m + 1)) h)
              · intro j hj
                have hjne : j.1 ≠ j1.1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
                exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨hjne, j.2⟩⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j1), hj1_zero,
              zero_add] at hw1
            rw [hsum_erase, hw1]
          · have hsum_erase : ∑ j : S₀, w ⟨j.1, hS₀_sub j.2⟩ • positions yStar j.1 =
                ∑ j ∈ Finset.univ.erase j1, w j • positions yStar j.1 := by
              refine Finset.sum_bij (fun j _ => ⟨j.1, hS₀_sub j.2⟩) ?_ ?_ ?_ ?_
              · intro j _
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                intro heq
                exact (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val heq)
              · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : S → Fin (m + 1)) h)
              · intro j hj
                have hjne : j.1 ≠ j1.1 := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
                exact ⟨⟨j.1, Finset.mem_erase.mpr ⟨hjne, j.2⟩⟩, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            rw [hsum_erase]
            have hadd := Finset.add_sum_erase Finset.univ (fun j : S => w j • positions yStar j.1)
              (Finset.mem_univ j1)
            rw [hj1_zero, zero_smul, zero_add] at hadd
            rw [hadd]; exact hwsum
        · -- Impossible: all d + 1 barycentric weights strictly positive contradicts Good (γ s) for s < sStar!
          exfalso
          push Not at hzero
          have hw_pos : ∀ j : S, 0 < w j := fun j => lt_of_le_of_ne (hw0 j) (Ne.symm (hzero j))
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨j0_val, hj0_mem⟩ := hSne
          let j0 : S := ⟨j0_val, hj0_mem⟩
          let S' := {j : S // j ≠ j0}
          have hS'_card : Fintype.card S' = d := by
            have h1 : Fintype.card S' = (Finset.univ.erase j0).card :=
              Fintype.card_of_subtype (Finset.univ.erase j0) (by simp)
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
              Fintype.card_coe, hcard_eq]; omega
          let eS : Fin d ≃ S' := (Fintype.equivFinOfCardEq hS'_card).symm
          let B : ℝ → Matrix (Fin d) (Fin d) ℝ := fun s =>
            Matrix.of fun r k => positions (γ s) (eS r).1.1 k - positions (γ s) j0.1 k
          have hB_cont : Continuous B := by
            refine continuous_pi fun r => continuous_pi fun k => ?_
            have h1 : Continuous (fun s => positions (γ s) (eS r).1.1 k) :=
              ((continuous_apply k).comp ((continuous_apply (eS r).1.1).comp
                ((continuous_positions m d).comp hγ_cont)))
            have h2 : Continuous (fun s => positions (γ s) j0.1 k) :=
              ((continuous_apply k).comp ((continuous_apply j0.1).comp
                ((continuous_positions m d).comp hγ_cont)))
            exact h1.sub h2
          -- B sStar has linearly independent rows, hence det (B sStar) ≠ 0
          have hB_det_ne : (B sStar).det ≠ 0 := by
            have hli_vsub := (affineIndependent_iff_linearIndependent_vsub ℝ
              (fun j : S => positions yStar j.1) j0).mp hS_aff
            have hli_rows : LinearIndependent ℝ (fun r : Fin d => B sStar r) := by
              have hcomp : (fun r : Fin d => B sStar r) =
                  (fun j : S' => positions yStar j.1.1 -ᵥ positions yStar j0.1) ∘ eS := by
                funext r k; rfl
              rw [hcomp]
              exact hli_vsub.comp eS eS.injective
            -- If det = 0, transpose has a nontrivial kernel vector giving linear dependence of rows
            intro hdet0
            have hker : ∃ v : Fin d → ℝ, v ≠ 0 ∧ (B sStar)ᵀ.mulVec v = 0 :=
              (Matrix.exists_mulVec_eq_zero_iff (M := (B sStar)ᵀ)).mpr
                (by rw [Matrix.det_transpose (B sStar)]; exact hdet0)
            obtain ⟨v, hvne, hvmul⟩ := hker
            have hvlin : ∑ r : Fin d, v r • B sStar r = 0 := by
              funext k
              have hk := congrFun hvmul k
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hk
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
              simpa [mul_comm] using hk
            have hv0 : ∀ r : Fin d, v r = 0 := fun r =>
              Fintype.linearIndependent_iff.mp hli_rows v hvlin r
            exact hvne (funext hv0)
          -- Continuous Cramer barycentric weights around sStar
          let rhs : ℝ → (Fin d → ℝ) := fun s => positions (γ s) i₀ - positions (γ s) j0.1
          have hrhs_cont : Continuous rhs := by
            have h1 := (continuous_apply i₀).comp ((continuous_positions m d).comp hγ_cont)
            have h2 := (continuous_apply j0.1).comp ((continuous_positions m d).comp hγ_cont)
            exact h1.sub h2
          let wC : ℝ → (Fin d → ℝ) := fun s =>
            ((B s).det)⁻¹ • (rhs s ᵥ* (B s).adjugate)
          have hwC_at : wC sStar = fun r : Fin d => w (eS r).1 := by
            have hsol : (fun r : Fin d => w (eS r).1) ᵥ* B sStar = rhs sStar := by
              funext k
              simp only [Matrix.vecMul, dotProduct, B, Matrix.of_apply, rhs, Pi.sub_apply]
              have hsum_k := congrFun hwsum k
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum_k
              rw [← Finset.add_sum_erase Finset.univ (fun j : S => w j * positions yStar j.1 k)
                (Finset.mem_univ j0)] at hsum_k
              rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j0)] at hw1
              have hbij : ∑ r : Fin d, w (eS r).1 * (positions yStar (eS r).1.1 k - positions yStar j0.1 k) =
                  ∑ j ∈ Finset.univ.erase j0, w j * (positions yStar j.1 k - positions yStar j0.1 k) := by
                refine Finset.sum_bij (fun r _ => (eS r).1) ?_ ?_ ?_ ?_
                · intro r _; exact Finset.mem_erase.mpr ⟨(eS r).2, Finset.mem_univ _⟩
                · intro r1 _ r2 _ h; exact eS.injective (Subtype.ext h)
                · intro j hj
                  have hjne := (Finset.mem_erase.mp hj).1
                  exact ⟨eS.symm ⟨j, hjne⟩, Finset.mem_univ _, by simp⟩
                · intro _ _; rfl
              rw [hbij]
              simp_rw [mul_sub]
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
              have hsum_w : ∑ j ∈ Finset.univ.erase j0, w j = 1 - w j0 := by linarith
              rw [hsum_w]
              dsimp only [yStar] at hsum_k ⊢
              linarith
            dsimp only [wC]
            rw [← hsol, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
              Matrix.vecMul_one, smul_smul, inv_mul_cancel₀ hB_det_ne, one_smul]
          have hdet_cont : Continuous (fun s => (B s).det) := Continuous.matrix_det hB_cont
          have hadj_cont : Continuous (fun s => (B s).adjugate) := Continuous.matrix_adjugate hB_cont
          have hwC_contAt : ContinuousAt wC sStar := by
            have hinv : ContinuousAt (fun s => ((B s).det)⁻¹) sStar :=
              hdet_cont.continuousAt.inv₀ hB_det_ne
            have hvm : Continuous (fun s => rhs s ᵥ* (B s).adjugate) := by
              refine continuous_pi fun j => ?_
              simp only [Matrix.vecMul, dotProduct]
              refine continuous_finsetSum Finset.univ fun r _ => ?_
              exact ((continuous_apply r).comp hrhs_cont).mul
                (((continuous_apply j).comp ((continuous_apply r).comp hadj_cont)))
            exact hinv.smul hvm.continuousAt
          have hrem_contAt : ContinuousAt (fun s => 1 - ∑ r : Fin d, wC s r) sStar :=
            continuousAt_const.sub (tendsto_finsetSum Finset.univ fun r _ =>
              (continuous_apply r).continuousAt.comp hwC_contAt)
          have hrem_pos : 0 < 1 - ∑ r : Fin d, wC sStar r := by
            rw [hwC_at]
            have hsum_eS : ∑ r : Fin d, w (eS r).1 = ∑ j ∈ Finset.univ.erase j0, w j := by
              refine Finset.sum_bij (fun r _ => (eS r).1) ?_ ?_ ?_ ?_
              · intro r _; exact Finset.mem_erase.mpr ⟨(eS r).2, Finset.mem_univ _⟩
              · intro r1 _ r2 _ h; exact eS.injective (Subtype.ext h)
              · intro j hj
                exact ⟨eS.symm ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩
              · intro _ _; rfl
            rw [hsum_eS]
            have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j0)
            have hj0_pos := hw_pos j0
            linarith
          -- Open neighborhood around sStar where det ≠ 0, wC r > 0, and 1 - ∑ wC r > 0
          have hnhds : ∀ᶠ s in 𝓝 sStar,
              (B s).det ≠ 0 ∧ (∀ r : Fin d, 0 < wC s r) ∧ 0 < 1 - ∑ r : Fin d, wC s r := by
            have h1 : ∀ᶠ s in 𝓝 sStar, (B s).det ≠ 0 :=
              hdet_cont.continuousAt.eventually_ne hB_det_ne
            have h2 : ∀ᶠ s in 𝓝 sStar, ∀ r : Fin d, 0 < wC s r := by
              rw [Filter.eventually_all]
              intro r
              have hr_pos : 0 < wC sStar r := by rw [hwC_at]; exact hw_pos (eS r).1
              exact ((continuous_apply r).continuousAt.comp hwC_contAt).eventually
                (lt_mem_nhds hr_pos)
            have h3 : ∀ᶠ s in 𝓝 sStar, 0 < 1 - ∑ r : Fin d, wC s r :=
              hrem_contAt.eventually (lt_mem_nhds hrem_pos)
            exact h1.and (h2.and h3)
          obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
          let s1 := max (0 : ℝ) (sStar - δ / 2)
          have hs1_in : s1 ∈ Set.Ico (0 : ℝ) sStar := by
            refine ⟨le_max_left _ _, max_lt hsStar_pos (by linarith)⟩
          have hs1_dist : dist s1 sStar < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : sStar - δ / 2 ≤ s1 := le_max_right _ _
            have h2 : s1 < sStar := hs1_in.2
            constructor <;> linarith
          obtain ⟨hdet1, hw1_pos, hrem1_pos⟩ := hball hs1_dist
          -- Show positions (γ s1) i₀ ∈ convexHull ℝ (positions (γ s1) '' {j | j ≠ i₀})
          have hbad1 : ¬ Good (γ s1) := by
            intro hgood1
            apply (convexIndependent_iff_not_mem_compl _).mp hgood1 i₀
            have hsub_img : positions (γ s1) '' (S : Set (Fin (m + 1))) ⊆
                positions (γ s1) '' {j | j ≠ i₀} :=
              Set.image_mono fun j hj heq => hi₀_not_S (heq ▸ hj)
            refine convexHull_mono hsub_img ?_
            have hrangeS : positions (γ s1) '' (S : Set (Fin (m + 1))) =
                Set.range (fun j : S => positions (γ s1) j.1) := by ext z; simp
            rw [hrangeS]
            let w1 : S → ℝ := fun j =>
              if h : j = j0 then 1 - ∑ r : Fin d, wC s1 r else wC s1 (eS.symm ⟨j, h⟩)
            refine (mem_convexHull_image_iff_simplex _ _).mpr ⟨w1, ?_, ?_, ?_⟩
            · intro j; dsimp only [w1]; split_ifs
              · exact le_of_lt hrem1_pos
              · exact le_of_lt (hw1_pos _)
            · rw [← Finset.add_sum_erase Finset.univ w1 (Finset.mem_univ j0)]
              have hj0_val : w1 j0 = 1 - ∑ r : Fin d, wC s1 r := by simp [w1]
              have hrest : ∑ j ∈ Finset.univ.erase j0, w1 j = ∑ r : Fin d, wC s1 r := by
                symm
                refine Finset.sum_bij (fun r _ => (eS r).1) ?_ ?_ ?_ ?_
                · intro r _; exact Finset.mem_erase.mpr ⟨(eS r).2, Finset.mem_univ _⟩
                · intro r1 _ r2 _ h; exact eS.injective (Subtype.ext h)
                · intro j hj
                  exact ⟨eS.symm ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩
                · intro r _; dsimp only [w1]; rw [dif_neg (eS r).2]; simp
              rw [hj0_val, hrest]; ring
            · have hmul_B : wC s1 ᵥ* B s1 = rhs s1 := by
                dsimp only [wC]
                rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul,
                  Matrix.vecMul_smul, Matrix.vecMul_one, smul_smul, inv_mul_cancel₀ hdet1, one_smul]
              funext k
              have hk := congrFun hmul_B k
              simp only [Matrix.vecMul, dotProduct, B, Matrix.of_apply, rhs, Pi.sub_apply] at hk
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [← Finset.add_sum_erase Finset.univ
                (fun j : S => w1 j * positions (γ s1) j.1 k) (Finset.mem_univ j0)]
              have hj0_val : w1 j0 = 1 - ∑ r : Fin d, wC s1 r := by simp [w1]
              have hrest : ∑ j ∈ Finset.univ.erase j0, w1 j * positions (γ s1) j.1 k =
                  ∑ r : Fin d, wC s1 r * positions (γ s1) (eS r).1.1 k := by
                symm
                refine Finset.sum_bij (fun r _ => (eS r).1) ?_ ?_ ?_ ?_
                · intro r _; exact Finset.mem_erase.mpr ⟨(eS r).2, Finset.mem_univ _⟩
                · intro r1 _ r2 _ h; exact eS.injective (Subtype.ext h)
                · intro j hj
                  exact ⟨eS.symm ⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, by simp⟩
                · intro r _; dsimp only [w1]; rw [dif_neg (eS r).2]; simp
              rw [hj0_val, hrest]
              simp_rw [mul_sub] at hk
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hk
              linarith
          exact hbad1 (hgood_before s1 hs1_in)
    obtain ⟨S₀, hS₀_sub, hS₀_card, hi₀_S₀⟩ := hExistsS0
    -- Extend insert i₀ S₀ (size ≤ d + 1) to a (d + 1)-subset T ⊆ univ
    have hcard_ins : (insert i₀ S₀).card ≤ min d m + 1 := by
      have hi₀_not_S₀ : i₀ ∉ S₀ := fun h => hi₀_not_S (hS₀_sub h)
      rw [Finset.card_insert_of_notMem hi₀_not_S₀, hmin]; omega
    have hcomp_ge : min d m + 1 - (insert i₀ S₀).card ≤ (Finset.univ \ insert i₀ S₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [hmin]; omega
    obtain ⟨Extra, hExtra_sub, hExtra_card⟩ := Finset.exists_subset_card_eq hcomp_ge
    let T := insert i₀ S₀ ∪ Extra
    have hsub_T : insert i₀ S₀ ⊆ T := Finset.subset_union_left
    have hdisj_T : Disjoint (insert i₀ S₀) Extra :=
      Disjoint.mono_right hExtra_sub disjoint_sdiff_self_right
    have hTcard : T.card = min d m + 1 := by
      dsimp only [T]
      rw [Finset.card_union_of_disjoint hdisj_T, hExtra_card]
      omega
    refine ⟨yStar, hyStar_cell, T, hTcard, ?_⟩
    by_contra hdet
    have haff := affineIndependent_of_blockMatrix_det_ne_zero hTcard (Nat.min_le_left d m) hdet
    have hcvx := convexIndependent_of_affineIndependent haff
    let t := T.orderEmbOfFin hTcard
    have hi₀_T : i₀ ∈ T := hsub_T (Finset.mem_insert_self i₀ S₀)
    have hrange_t : Set.range t = (T : Set (Fin (m + 1))) := Finset.range_orderEmbOfFin T hTcard
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t k₀ = i₀ := by
      have : i₀ ∈ Set.range t := by rw [hrange_t]; exact hi₀_T
      exact this
    have himg_sub : positions yStar '' (S₀ : Set (Fin (m + 1))) ⊆
        (fun r => positions yStar (t r)) '' {r | r ≠ k₀} := by
      rintro z ⟨j, hjS₀, rfl⟩
      have hjT : j ∈ (T : Set (Fin (m + 1))) :=
        Finset.mem_coe.mpr (hsub_T (Finset.mem_insert_of_mem hjS₀))
      obtain ⟨r, rfl⟩ : ∃ r, t r = j := by rw [← hrange_t] at hjT; exact hjT
      refine ⟨r, ?_, rfl⟩
      intro hrk
      subst hrk
      rw [hk₀] at hjS₀
      exact hi₀_not_S (hS₀_sub hjS₀)
    have hmem_k₀ := convexHull_mono himg_sub hi₀_S₀
    rw [← hk₀] at hmem_k₀
    exact (convexIndependent_iff_not_mem_compl _).mp hcvx k₀ hmem_k₀

lemma abs_prod_sub_prod_le {n : ℕ} (a b : Fin n → ℝ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M) (hab : ∀ i, |a i - b i| ≤ δ) :
    |∏ i : Fin n, a i - ∏ i : Fin n, b i| ≤ (n : ℝ) * δ * M ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hrew : a 0 * (∏ i : Fin n, a i.succ) - b 0 * (∏ i : Fin n, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin n, a i.succ) + b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ) := by
      ring
    rw [hrew]
    have hprod_a : |∏ i : Fin n, a i.succ| ≤ M ^ n := by
      rw [Finset.abs_prod]
      calc ∏ i : Fin n, |a i.succ| ≤ ∏ _i : Fin n, M :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => ha i.succ)
        _ = M ^ n := by simp
    have htail := ih (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) (fun i => hab i.succ)
    have htri := abs_add_le ((a 0 - b 0) * ∏ i : Fin n, a i.succ)
      (b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ))
    rw [abs_mul, abs_mul] at htri
    have h1 : |a 0 - b 0| * |∏ i : Fin n, a i.succ| ≤ δ * M ^ n :=
      mul_le_mul (hab 0) hprod_a (abs_nonneg _) hδ
    cases n with
    | zero =>
      simpa using hab 0
    | succ k =>
      have h2 : |b 0| * |∏ i : Fin (k + 1), a i.succ - ∏ i : Fin (k + 1), b i.succ| ≤
          M * ((k + 1 : ℝ) * δ * M ^ k) :=
        mul_le_mul (hb 0) (by simpa using htail) (abs_nonneg _) hM
      have hpow : M * ((k + 1 : ℝ) * δ * M ^ k) = (k + 1 : ℝ) * δ * M ^ (k + 1) := by
        rw [pow_succ]; ring
      simp only [Nat.add_sub_cancel]
      push_cast
      linarith

lemma abs_det_sub_det_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M) (hAB : ∀ i j, |A i j - B i j| ≤ δ) :
    |A.det - B.det| ≤ (n.factorial : ℝ) * (n : ℝ) * δ * M ^ (n - 1) := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  calc |∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i -
           (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, B (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A (σ i) i -
           (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, B (σ i) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ((n : ℝ) * δ * M ^ (n - 1)) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [← smul_sub, zsmul_eq_mul, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        exact abs_prod_sub_prod_le (fun i => A (σ i) i) (fun i => B (σ i) i)
          hM hδ (fun i => hA (σ i) i) (fun i => hB (σ i) i) (fun i => hAB (σ i) i)
    _ = (n.factorial : ℝ) * (n : ℝ) * δ * M ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma abs_det_blockMatrix_le_radius {m d d' K : ℕ} (hd'pos : 0 < d') (hK : 0 < K)
    {T : Finset (Fin (m + 1))} (hT : T.card = d' + 1) (hd' : d' ≤ d)
    {a : (Fin m × Fin d) → Fin K} {x y : Input m d}
    (hx : x ∈ cell a) (hy : y ∈ cell a) (hdet0 : (blockMatrix hT hd' y).det = 0) :
    |(blockMatrix hT hd' x).det| ≤ HullGridBound.radius m d' K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hbd : ∀ z ∈ cell a, ∀ r j : Fin d', |blockMatrix hT hd' z r j| ≤ (m : ℝ) := by
    intro z hz r j
    unfold blockMatrix
    simp only [Matrix.of_apply]
    calc |∑ q : Fin m, if (T.orderEmbOfFin hT r.castSucc).val ≤ q.val ∧
            q.val < (T.orderEmbOfFin hT r.succ).val then z (q, ⟨j.val, by omega⟩) else 0|
        ≤ ∑ q : Fin m, |if (T.orderEmbOfFin hT r.castSucc).val ≤ q.val ∧
            q.val < (T.orderEmbOfFin hT r.succ).val then z (q, ⟨j.val, by omega⟩) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : Fin m, (1 : ℝ) := by
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs
          · have hq := cell_subset_unitCube hK a hz (q, ⟨j.val, by omega⟩) (Set.mem_univ _)
            simp only [Set.mem_Ico] at hq
            rw [abs_of_nonneg hq.1]; exact le_of_lt hq.2
          · simp
      _ = (m : ℝ) := by simp
  have hdiff : ∀ r j : Fin d',
      |blockMatrix hT hd' x r j - blockMatrix hT hd' y r j| ≤ (m : ℝ) / (K : ℝ) := by
    intro r j
    unfold blockMatrix
    simp only [Matrix.of_apply]
    rw [← Finset.sum_sub_distrib]
    calc |∑ q : Fin m, _|
        ≤ ∑ q : Fin m, |(if (T.orderEmbOfFin hT r.castSucc).val ≤ q.val ∧
            q.val < (T.orderEmbOfFin hT r.succ).val then x (q, ⟨j.val, by omega⟩) else 0) -
            (if (T.orderEmbOfFin hT r.castSucc).val ≤ q.val ∧
            q.val < (T.orderEmbOfFin hT r.succ).val then y (q, ⟨j.val, by omega⟩) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : Fin m, (1 / (K : ℝ)) := by
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs
          · have hx1 := hx (q, ⟨j.val, by omega⟩) (Set.mem_univ _)
            have hy1 := hy (q, ⟨j.val, by omega⟩) (Set.mem_univ _)
            simp only [Set.mem_Ico] at hx1 hy1
            rw [abs_le]
            have hstep : (((a (q, ⟨j.val, by omega⟩)).val : ℝ) + 1) / K -
                ((a (q, ⟨j.val, by omega⟩)).val : ℝ) / K = 1 / K := by ring
            constructor <;> linarith
          · simp
      _ = (m : ℝ) / (K : ℝ) := by simp [div_eq_mul_inv]
  have hle := abs_det_sub_det_le (blockMatrix hT hd' x) (blockMatrix hT hd' y)
    (by positivity : (0 : ℝ) ≤ (m : ℝ)) (by positivity : (0 : ℝ) ≤ (m : ℝ) / (K : ℝ))
    (hbd x hx) (hbd y hy) hdiff
  rw [hdet0, sub_zero] at hle
  unfold HullGridBound.radius
  have hpow : (m : ℝ) / (K : ℝ) * (m : ℝ) ^ (d' - 1) = (1 / (K : ℝ)) * (m : ℝ) ^ d' := by
    have hd'_eq : d' = (d' - 1) + 1 := by omega
    conv_rhs => rw [hd'_eq, pow_succ]
    ring
  calc |(blockMatrix hT hd' x).det|
      ≤ (d'.factorial : ℝ) * (d' : ℝ) * ((m : ℝ) / (K : ℝ)) * (m : ℝ) ^ (d' - 1) := hle
    _ = (d'.factorial : ℝ) * (d' : ℝ) * ((m : ℝ) / (K : ℝ) * (m : ℝ) ^ (d' - 1)) := by ring
    _ = (d'.factorial : ℝ) * (d' : ℝ) * (1 / (K : ℝ)) * (m : ℝ) ^ d' := by rw [hpow]; ring

lemma det_update_last_entry {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (u : ℝ) :
    let A' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun r j => if r = Fin.last k ∧ j = Fin.last k then A r j + u else A r j
    A'.det = A.det + u * (A.submatrix Fin.castSucc Fin.castSucc).det := by
  intro A'
  rw [Matrix.det_succ_row A' (Fin.last k), Matrix.det_succ_row A (Fin.last k)]
  have hsub : ∀ j : Fin (k + 1),
      A'.submatrix (Fin.last k).succAbove j.succAbove =
      A.submatrix (Fin.last k).succAbove j.succAbove := by
    intro j; ext r c
    simp only [Matrix.submatrix_apply, A', Matrix.of_apply]
    have hne : (Fin.last k).succAbove r ≠ Fin.last k := Fin.succAbove_ne (Fin.last k) r
    rw [if_neg (fun h => hne h.1)]
  simp_rw [hsub]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last k)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last k))]
  have hrest : ∑ j ∈ Finset.univ.erase (Fin.last k),
      (-1 : ℝ) ^ ((Fin.last k : ℕ) + (j : ℕ)) * A' (Fin.last k) j *
        (A.submatrix (Fin.last k).succAbove j.succAbove).det =
      ∑ j ∈ Finset.univ.erase (Fin.last k),
      (-1 : ℝ) ^ ((Fin.last k : ℕ) + (j : ℕ)) * A (Fin.last k) j *
        (A.submatrix (Fin.last k).succAbove j.succAbove).det := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ Fin.last k := (Finset.mem_erase.mp hj).1
    have hA' : A' (Fin.last k) j = A (Fin.last k) j := by
      dsimp only [A']; simp [hne]
    rw [hA']
  rw [hrest]
  have hsign : (-1 : ℝ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hlast_eq : A' (Fin.last k) (Fin.last k) = A (Fin.last k) (Fin.last k) + u := by
    simp [A']
  have hcast : (Fin.last k).succAbove = Fin.castSucc := by
    funext i; simp [Fin.succAbove_last]
  rw [hsign, hlast_eq, hcast]
  ring

lemma unitLaw_abs_linear_le {a b c : ℝ} (ha : a ≠ 0) (hc : 0 ≤ c) :
    unitLaw {u : ℝ | |a * u + b| ≤ c} ≤ ENNReal.ofReal (2 * c / |a|) := by
  have hsub : {u : ℝ | |a * u + b| ≤ c} ⊆
      Set.Icc ((-b - c / |a| * |a|) / a) ((-b + c / |a| * |a|) / a) ∪
      Set.Icc ((-b + c / |a| * |a|) / a) ((-b - c / |a| * |a|) / a) := by
    intro u hu
    rw [Set.mem_ofPred_eq, abs_le] at hu
    have habs : |a| ≠ 0 := abs_ne_zero.mpr ha
    have hca : c / |a| * |a| = c := div_mul_cancel₀ c habs
    rw [hca]
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · right
      refine ⟨?_, ?_⟩
      · rw [div_le_iff_of_neg hneg]; linarith
      · rw [le_div_iff_of_neg hneg]; linarith
    · left
      refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hpos]; linarith
      · rw [le_div_iff₀ hpos]; linarith
  have hIcc : ∀ x y : ℝ, |y - x| = 2 * c / |a| →
      unitLaw (Set.Icc x y) ≤ ENNReal.ofReal (2 * c / |a|) := by
    intro x y hxy
    calc unitLaw (Set.Icc x y) ≤ volume (Set.Icc x y) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (y - x) := Real.volume_Icc
      _ ≤ ENNReal.ofReal (2 * c / |a|) := by
          apply ENNReal.ofReal_le_ofReal
          rw [← hxy]; exact le_abs_self _
  have habs : |a| ≠ 0 := abs_ne_zero.mpr ha
  have hca : c / |a| * |a| = c := div_mul_cancel₀ c habs
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hsub' : {u : ℝ | |a * u + b| ≤ c} ⊆ Set.Icc ((-b + c) / a) ((-b - c) / a) := by
      intro u hu
      rw [Set.mem_ofPred_eq, abs_le] at hu
      exact ⟨(div_le_iff_of_neg hneg).mpr (by linarith), (le_div_iff_of_neg hneg).mpr (by linarith)⟩
    refine le_trans (measure_mono hsub') (hIcc _ _ ?_)
    have hdiff : (-b - c) / a - (-b + c) / a = -(2 * c / a) := by ring
    rw [hdiff, abs_neg, abs_div, abs_of_nonneg (by linarith : 0 ≤ 2 * c)]
  · have hsub' : {u : ℝ | |a * u + b| ≤ c} ⊆ Set.Icc ((-b - c) / a) ((-b + c) / a) := by
      intro u hu
      rw [Set.mem_ofPred_eq, abs_le] at hu
      exact ⟨(div_le_iff₀ hpos).mpr (by linarith), (le_div_iff₀ hpos).mpr (by linarith)⟩
    refine le_trans (measure_mono hsub') (hIcc _ _ ?_)
    have hdiff : (-b + c) / a - (-b - c) / a = 2 * c / a := by ring
    rw [hdiff, abs_div, abs_of_nonneg (by linarith : 0 ≤ 2 * c)]

lemma iid_abs_det_blockMatrix_le {m d d' : ℕ} (hd'pos : 0 < d')
    {T : Finset (Fin (m + 1))} (hT : T.card = d' + 1) (hd' : d' ≤ d)
    {R : ℝ} (hR : 0 < R) :
    iid (Fin m × Fin d) {x : Input m d | |(blockMatrix hT hd' x).det| ≤ R} ≤
      ENNReal.ofReal (2 * (d' : ℝ) * R ^ (1 / (d' : ℝ))) := by
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  let t := T.orderEmbOfFin hT
  let s : ℝ := R ^ (1 / (d' : ℝ))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hR _
  have hs_pow : s ^ d' = R := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hR)]
    have hne : (d' : ℝ) ≠ 0 := by exact_mod_cast (by omega : d' ≠ 0)
    rw [one_div_mul_cancel hne, Real.rpow_one]
  -- Leading k × k principal minor Δ k x
  let Δ : (k : ℕ) → k ≤ d' → Input m d → ℝ := fun k hk x =>
    ((blockMatrix hT hd' x).submatrix (Fin.castLE hk) (Fin.castLE hk)).det
  have hΔ0 : ∀ x, Δ 0 (Nat.zero_le d') x = 1 := fun x => by simp [Δ]
  have hΔd' : ∀ x, Δ d' le_rfl x = (blockMatrix hT hd' x).det := fun x => by
    dsimp only [Δ]
    congr 1
  have hΔ_eq : ∀ {x : Input m d} {a b : ℕ} (ha : a ≤ d') (hb : b ≤ d'), a = b →
      Δ a ha x = Δ b hb x := by
    rintro x a _ ha _ rfl; rfl
  -- Every x with |Δ d' x| ≤ s^d' hits some first k : Fin d' with |Δ k x| ≥ s^k and |Δ (k+1) x| ≤ s^(k+1)
  have hcover : {x : Input m d | |(blockMatrix hT hd' x).det| ≤ R} ⊆
      ⋃ k : Fin d', {x : Input m d |
        s ^ k.val ≤ |Δ k.val (by omega) x| ∧ |Δ (k.val + 1) (by omega) x| ≤ s ^ (k.val + 1)} := by
    intro x hx
    rw [Set.mem_ofPred_eq, ← hs_pow, ← hΔd'] at hx
    classical
    let P : ℕ → Prop := fun k => ∃ hk : k < d', |Δ (k + 1) (by omega) x| ≤ s ^ (k + 1)
    have hex : ∃ k : ℕ, P k := by
      refine ⟨d' - 1, by omega, ?_⟩
      have hsub : d' - 1 + 1 = d' := Nat.sub_add_cancel hd'pos
      rw [hΔ_eq (by omega) le_rfl hsub, hsub]
      exact hx
    let k0 := Nat.find hex
    obtain ⟨hk0_lt, hk0_le⟩ := Nat.find_spec hex
    refine Set.mem_iUnion.mpr ⟨⟨k0, hk0_lt⟩, ?_, hk0_le⟩
    dsimp only
    by_cases hk0 : k0 = 0
    · rw [hΔ_eq (by omega) (Nat.zero_le d') hk0, hΔ0, hk0, abs_one, pow_zero]
    · have hj_lt : k0 - 1 < k0 := by omega
      have hnotP : ¬ P (k0 - 1) := Nat.find_min hex hj_lt
      have hgt : s ^ (k0 - 1 + 1) < |Δ (k0 - 1 + 1) (by omega) x| := by
        by_contra hle
        exact hnotP ⟨by omega, not_lt.mp hle⟩
      have hsub : k0 - 1 + 1 = k0 := by omega
      rw [hΔ_eq (by omega) (by omega) hsub, hsub] at hgt
      exact le_of_lt hgt
  -- Bound each k-slice by ENNReal.ofReal (2 * s) via single-coordinate Fubini
  have hslice : ∀ k : Fin d',
      iid (Fin m × Fin d) {x : Input m d |
        s ^ k.val ≤ |Δ k.val (by omega) x| ∧ |Δ (k.val + 1) (by omega) x| ≤ s ^ (k.val + 1)} ≤
      ENNReal.ofReal (2 * s) := by
    intro k
    have htk_lt : (t k.castSucc).val < m := by
      have h1 : (t k.castSucc).val < (t k.succ).val := t.strictMono Fin.castSucc_lt_succ
      have h2 := (t k.succ).isLt
      omega
    let idx : Fin m × Fin d := (⟨(t k.castSucc).val, htk_lt⟩, ⟨k.val, by omega⟩)
    let Rest := {p : Fin m × Fin d // p ≠ idx}
    have : IsProbabilityMeasure (iid Unit) := isProbabilityMeasure_iid Unit
    have : IsProbabilityMeasure (iid Rest) := isProbabilityMeasure_iid Rest
    let eIdx : (Fin m × Fin d) ≃ (Unit ⊕ Rest) :=
      { toFun := fun p => if h : p = idx then Sum.inl () else Sum.inr ⟨p, h⟩
        invFun := fun q => match q with | Sum.inl () => idx | Sum.inr p => p.1
        left_inv := fun p => by by_cases h : p = idx <;> simp [h]
        right_inv := fun q => by
          rcases q with ⟨⟩ | ⟨p, hp⟩
          · simp
          · simp [hp] }
    let e1 := MeasurableEquiv.piCongrLeft (fun _ : Unit ⊕ Rest => ℝ) eIdx
    let e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Rest => ℝ)
    let mp1 : MeasurePreserving e1 (iid (Fin m × Fin d)) (iid (Unit ⊕ Rest)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => unitLaw) eIdx
    let mp2 : MeasurePreserving e2 (iid (Unit ⊕ Rest)) ((iid Unit).prod (iid Rest)) :=
      MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => unitLaw)
    let mp := mp2.comp mp1
    let e := e1.trans e2
    let E : Set (Input m d) := {x |
      s ^ k.val ≤ |Δ k.val (by omega) x| ∧ |Δ (k.val + 1) (by omega) x| ≤ s ^ (k.val + 1)}
    -- E is closed hence measurable
    have hcont_blk : Continuous (blockMatrix hT hd') := by
      refine continuous_pi fun r => continuous_pi fun j => ?_
      unfold blockMatrix
      simp only [Matrix.of_apply]
      refine continuous_finsetSum Finset.univ fun q _ => ?_
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    have hcont_Δ : ∀ (n : ℕ) (hn : n ≤ d'), Continuous (Δ n hn) := fun n hn => by
      refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun j => ?_)
      exact (continuous_apply (Fin.castLE hn j)).comp
        ((continuous_apply (Fin.castLE hn r)).comp hcont_blk)
    have hE_meas : MeasurableSet E := by
      have h1 : IsClosed {x : Input m d | s ^ k.val ≤ |Δ k.val (by omega) x|} :=
        isClosed_le continuous_const ((hcont_Δ k.val (by omega)).abs)
      have h2 : IsClosed {x : Input m d | |Δ (k.val + 1) (by omega) x| ≤ s ^ (k.val + 1)} :=
        isClosed_le ((hcont_Δ (k.val + 1) (by omega)).abs) continuous_const
      exact (h1.inter h2).measurableSet
    let F : Set ((Unit → ℝ) × (Rest → ℝ)) := e.symm ⁻¹' E
    have hF_meas : MeasurableSet F := hE_meas.preimage e.symm.measurable
    have hpre_E : (e2 ∘ e1) ⁻¹' F = E := by
      ext x; simp [F, e]
    change iid (Fin m × Fin d) E ≤ ENNReal.ofReal (2 * s)
    rw [← hpre_E, mp.measure_preimage_emb (e2.measurableEmbedding.comp e1.measurableEmbedding)]
    rw [Measure.prod_apply_symm hF_meas]
    -- Show each y-fiber has iid Unit measure ≤ ENNReal.ofReal (2 * s)
    have hfiber : ∀ y : Rest → ℝ,
        iid Unit ((Prod.mk · y) ⁻¹' F) ≤ ENNReal.ofReal (2 * s) := by
      intro y
      let x0 : Input m d := e.symm (fun _ => 0, y)
      have hrebuild : ∀ (f : Unit → ℝ) (p : Fin m × Fin d),
          e.symm (f, y) p = if p = idx then f () else x0 p := by
        intro f p
        dsimp only [x0, e, e1, e2]
        change (Sum.elim f y) (eIdx p) = if p = idx then f () else (Sum.elim (fun _ => (0 : ℝ)) y) (eIdx p)
        by_cases h : p = idx <;> simp [eIdx, h]
      have hx0_idx : x0 idx = 0 := by
        dsimp only [x0, e, e1, e2]
        change (Sum.elim (fun _ => (0 : ℝ)) y) (eIdx idx) = 0
        simp [eIdx]
      -- Compare the (k + 1) × (k + 1) submatrix of blockMatrix at e.symm (f, y) vs x0
      have hsub_eq : ∀ f : Unit → ℝ,
          ((blockMatrix hT hd' (e.symm (f, y))).submatrix
            (Fin.castLE (by omega : k.val + 1 ≤ d')) (Fin.castLE (by omega : k.val + 1 ≤ d'))) =
          Matrix.of fun r j : Fin (k.val + 1) =>
            if r = Fin.last k.val ∧ j = Fin.last k.val then
              ((blockMatrix hT hd' x0).submatrix
                (Fin.castLE (by omega : k.val + 1 ≤ d')) (Fin.castLE (by omega : k.val + 1 ≤ d'))) r j + f ()
            else
              ((blockMatrix hT hd' x0).submatrix
                (Fin.castLE (by omega : k.val + 1 ≤ d')) (Fin.castLE (by omega : k.val + 1 ≤ d'))) r j := by
        intro f; ext r j
        simp only [Matrix.submatrix_apply, Matrix.of_apply, blockMatrix]
        by_cases hlast : r = Fin.last k.val ∧ j = Fin.last k.val
        · rw [if_pos hlast]
          rcases hlast with ⟨rfl, rfl⟩
          have hr_eq : Fin.castLE (by omega : k.val + 1 ≤ d') (Fin.last k.val) = k :=
            Fin.ext (by simp)
          rw [hr_eq]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx.1),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx.1)]
          have hcond_idx : (t k.castSucc).val ≤ idx.1.val ∧ idx.1.val < (t k.succ).val := by
            have hlt : (t k.castSucc).val < (t k.succ).val := t.strictMono Fin.castSucc_lt_succ
            dsimp only [idx]; exact ⟨le_rfl, hlt⟩
          have hterm_idx_f : (if (t k.castSucc).val ≤ idx.1.val ∧ idx.1.val < (t k.succ).val then
              e.symm (f, y) (idx.1, ⟨k.val, by omega⟩) else 0) = f () := by
            rw [if_pos hcond_idx]
            have hp : (idx.1, (⟨k.val, by omega⟩ : Fin d)) = idx := rfl
            rw [hp, hrebuild f idx, if_pos rfl]
          have hterm_idx_0 : (if (t k.castSucc).val ≤ idx.1.val ∧ idx.1.val < (t k.succ).val then
              x0 (idx.1, ⟨k.val, by omega⟩) else 0) = 0 := by
            rw [if_pos hcond_idx]
            have hp : (idx.1, (⟨k.val, by omega⟩ : Fin d)) = idx := rfl
            rw [hp, hx0_idx]
          have hrest : ∑ q ∈ Finset.univ.erase idx.1,
              (if (t k.castSucc).val ≤ q.val ∧ q.val < (t k.succ).val then
                e.symm (f, y) (q, ⟨k.val, by omega⟩) else 0) =
              ∑ q ∈ Finset.univ.erase idx.1,
              (if (t k.castSucc).val ≤ q.val ∧ q.val < (t k.succ).val then
                x0 (q, ⟨k.val, by omega⟩) else 0) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hne : (q, (⟨k.val, by omega⟩ : Fin d)) ≠ idx := fun heq =>
              (Finset.mem_erase.mp hq).1 (congrArg Prod.fst heq)
            rw [hrebuild f _, if_neg hne]
          rw [hterm_idx_f, hterm_idx_0, hrest]; ring
        · rw [if_neg hlast]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs with hcond
          · have hne : (q, (⟨(Fin.castLE (by omega : k.val + 1 ≤ d') j).val, by omega⟩ : Fin d)) ≠ idx := by
              intro heq
              have hq_eq : q.val = (t k.castSucc).val := congrArg (fun p => p.1.val) heq
              have hj_eq : j.val = k.val := congrArg (fun p => p.2.val) heq
              have hj_last : j = Fin.last k.val := Fin.ext hj_eq
              have hr_ne : r ≠ Fin.last k.val := fun hr => hlast ⟨hr, hj_last⟩
              have hr_lt : r.val < k.val := by have := r.isLt; omega
              have hr_succ_le : (Fin.castLE (by omega : k.val + 1 ≤ d') r).succ ≤ k.castSucc := by
                change r.val + 1 ≤ k.val; omega
              have hmono : (T.orderEmbOfFin hT (Fin.castLE (by omega : k.val + 1 ≤ d') r).succ).val ≤
                  (T.orderEmbOfFin hT k.castSucc).val := t.monotone hr_succ_le
              have hlt := hcond.2
              have hq_eq' : q.val = (T.orderEmbOfFin hT k.castSucc).val := hq_eq
              omega
            rw [hrebuild f _, if_neg hne]
          · rfl
      have hΔk_eq : ∀ f : Unit → ℝ,
          Δ k.val (by omega) (e.symm (f, y)) = Δ k.val (by omega) x0 := by
        intro f
        dsimp only [Δ]
        congr 1; ext r j
        have h1 := congrFun (congrFun (hsub_eq f) r.castSucc) j.castSucc
        simp only [Matrix.submatrix_apply, Matrix.of_apply] at h1 ⊢
        have hne : ¬ (r.castSucc = Fin.last k.val ∧ j.castSucc = Fin.last k.val) := fun h =>
          Fin.castSucc_ne_last r h.1
        rw [if_neg hne] at h1
        exact h1
      have hΔk1_eq : ∀ f : Unit → ℝ,
          Δ (k.val + 1) (by omega) (e.symm (f, y)) =
          Δ k.val (by omega) x0 * f () + Δ (k.val + 1) (by omega) x0 := by
        intro f
        dsimp only [Δ]
        rw [hsub_eq f, det_update_last_entry]
        have hsub2 : ((blockMatrix hT hd' x0).submatrix
              (Fin.castLE (by omega : k.val + 1 ≤ d')) (Fin.castLE (by omega : k.val + 1 ≤ d'))).submatrix
              Fin.castSucc Fin.castSucc =
            (blockMatrix hT hd' x0).submatrix
              (Fin.castLE (by omega : k.val ≤ d')) (Fin.castLE (by omega : k.val ≤ d')) := by
          ext r j; rfl
        rw [hsub2]; ring
      by_cases hge : s ^ k.val ≤ |Δ k.val (by omega) x0|
      · have ha_ne : Δ k.val (by omega) x0 ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hge; linarith [pow_pos hs_pos k.val]
        let eU := MeasurableEquiv.funUnique Unit ℝ
        have hmpU : MeasurePreserving eU (iid Unit) unitLaw :=
          MeasureTheory.measurePreserving_funUnique unitLaw Unit
        let Slin : Set ℝ := {u : ℝ | |Δ k.val (by omega) x0 * u + Δ (k.val + 1) (by omega) x0| ≤ s ^ (k.val + 1)}
        have hsub_fib : ((Prod.mk · y) ⁻¹' F) ⊆ eU ⁻¹' Slin := by
          intro f hf
          have hmem : e.symm (f, y) ∈ E := hf
          have h2 := hmem.2
          rw [hΔk1_eq f] at h2
          exact h2
        have hle1 : iid Unit ((Prod.mk · y) ⁻¹' F) ≤ unitLaw Slin := by
          calc iid Unit ((Prod.mk · y) ⁻¹' F) ≤ iid Unit (eU ⁻¹' Slin) := measure_mono hsub_fib
            _ = unitLaw Slin := hmpU.measure_preimage_emb eU.measurableEmbedding Slin
        have hle2 := unitLaw_abs_linear_le (b := Δ (k.val + 1) (by omega) x0)
          ha_ne (pow_nonneg (le_of_lt hs_pos) (k.val + 1))
        have hdiv_le : 2 * s ^ (k.val + 1) / |Δ k.val (by omega) x0| ≤ 2 * s := by
          have habs_pos : 0 < |Δ k.val (by omega) x0| := abs_pos.mpr ha_ne
          rw [div_le_iff₀ habs_pos, pow_succ]
          have : 2 * s * s ^ k.val ≤ 2 * s * |Δ k.val (by omega) x0| :=
            mul_le_mul_of_nonneg_left hge (by linarith)
          linarith
        exact le_trans hle1 (le_trans hle2 (ENNReal.ofReal_le_ofReal hdiv_le))
      · have hemp : ((Prod.mk · y) ⁻¹' F) = ∅ := by
          ext f; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hf
          have hmem : e.symm (f, y) ∈ E := hf
          have h1 := hmem.1
          rw [hΔk_eq f] at h1
          exact hge h1
        rw [hemp, measure_empty]; exact bot_le
    calc ∫⁻ y, iid Unit ((Prod.mk · y) ⁻¹' F) ∂(iid Rest)
        ≤ ∫⁻ _y, ENNReal.ofReal (2 * s) ∂(iid Rest) := lintegral_mono hfiber
      _ = ENNReal.ofReal (2 * s) := by simp
  calc iid (Fin m × Fin d) {x : Input m d | |(blockMatrix hT hd' x).det| ≤ R}
      ≤ iid (Fin m × Fin d) (⋃ k : Fin d', {x : Input m d |
          s ^ k.val ≤ |Δ k.val (by omega) x| ∧ |Δ (k.val + 1) (by omega) x| ≤ s ^ (k.val + 1)}) :=
        measure_mono hcover
    _ ≤ ∑ k : Fin d', iid (Fin m × Fin d) {x : Input m d |
          s ^ k.val ≤ |Δ k.val (by omega) x| ∧ |Δ (k.val + 1) (by omega) x| ≤ s ^ (k.val + 1)} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin d', ENNReal.ofReal (2 * s) := Finset.sum_le_sum fun k _ => hslice k
    _ = (d' : ℝ≥0∞) * ENNReal.ofReal (2 * s) := by simp
    _ = ENNReal.ofReal (2 * (d' : ℝ) * s) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma mem_gridPoints_iff {ι : Type*} [Fintype ι] {K : ℕ} {E : Set (ι → ℝ)} {a : ι → Fin K} :
    a ∈ HullGridLaw.gridPoints K E ↔ HullGridLaw.corner a ∈ E := by
  unfold HullGridLaw.gridPoints
  simp

lemma corner_mem_cell {ι : Type*} {K : ℕ} (hK : 0 < K) (a : ι → Fin K) :
    HullGridLaw.corner a ∈ cell a := by
  intro i _
  simp only [HullGridLaw.corner, Set.mem_Ico]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine ⟨le_rfl, (div_lt_div_iff_of_pos_right hKpos).mpr (by linarith)⟩

lemma clause2_grid_error (m d K : ℕ) (hm : 0 < m) (hd : 0 < d) (hK : 0 < K) :
    |(probability m d).toReal -
      (HullGridLaw.gridPoints K {x : Input m d | Good x}).card / (K : ℝ) ^ (m * d)| ≤
      HullGridBound.error m (min d m) K := by
  classical
  let U : Set (Input m d) := {x | Good x}
  let d' := min d m
  have hd'pos : 0 < d' := lt_min hd hm
  have hd'_le_d : d' ≤ d := Nat.min_le_left d m
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let BadCells : Finset ((Fin m × Fin d) → Fin K) :=
    Finset.univ.filter (fun a => ∃ x ∈ cell a, ¬ (Good (HullGridLaw.corner a) ↔ Good x))
  have hcell_vol : ∀ a : (Fin m × Fin d) → Fin K,
      (volume (cell a)).toReal = (1 / (K : ℝ)) ^ (m * d) := by
    intro a
    rw [volume_cell a]
    simp only [Fintype.card_prod, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (K : ℝ))]
  have hcell_ne_top : ∀ a : (Fin m × Fin d) → Fin K, volume (cell a) ≠ ⊤ := by
    intro a; rw [volume_cell a]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- Decompose probability m d over the K^(m*d) cells
  have hprob_sum : (probability m d).toReal =
      ∑ a : (Fin m × Fin d) → Fin K, (volume (cell a ∩ U)).toReal := by
    rw [probability_eq_iid_good, iid_apply_eq_volume, ← iUnion_cell_eq_unitCube hK,
      Set.inter_iUnion]
    have hdisj : Pairwise (fun a b : (Fin m × Fin d) → Fin K => Disjoint (U ∩ cell a) (U ∩ cell b)) :=
      fun a b hne => (cell_pairwiseDisjoint hK hne).mono Set.inter_subset_right Set.inter_subset_right
    have hmeas : ∀ a : (Fin m × Fin d) → Fin K, MeasurableSet (U ∩ cell a) := fun a =>
      (isOpen_good m d).measurableSet.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    rw [measure_iUnion hdisj hmeas, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun a _ => by rw [Set.inter_comm]
    · intro a _
      exact ne_top_of_le_ne_top (hcell_ne_top a) (measure_mono Set.inter_subset_right)
  have hgrid_sum : ((HullGridLaw.gridPoints K U).card : ℝ) / (K : ℝ) ^ (m * d) =
      ∑ a : (Fin m × Fin d) → Fin K,
        if HullGridLaw.corner a ∈ U then (1 / (K : ℝ)) ^ (m * d) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfeq : Finset.univ.filter (fun a : (Fin m × Fin d) → Fin K => HullGridLaw.corner a ∈ U) =
        HullGridLaw.gridPoints K U := by
      ext a; simp [mem_gridPoints_iff]
    rw [hfeq, one_div, inv_pow, div_eq_mul_inv]
  have hdiff_le : |(probability m d).toReal -
      ((HullGridLaw.gridPoints K U).card : ℝ) / (K : ℝ) ^ (m * d)| ≤
      (volume (⋃ a ∈ BadCells, cell a)).toReal := by
    rw [hprob_sum, hgrid_sum, ← Finset.sum_sub_distrib]
    have hvol_bad : (volume (⋃ a ∈ BadCells, cell a)).toReal =
        ∑ a ∈ BadCells, (1 / (K : ℝ)) ^ (m * d) := by
      have hdisj : Set.PairwiseDisjoint (BadCells : Set ((Fin m × Fin d) → Fin K)) cell :=
        fun a _ b _ hne => cell_pairwiseDisjoint hK hne
      have hmeas : ∀ a ∈ BadCells, MeasurableSet (cell a) := fun _ _ =>
        MeasurableSet.univ_pi fun _ => measurableSet_Ico
      rw [MeasureTheory.measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun a _ => hcell_vol a
      · intro a _; exact hcell_ne_top a
    rw [hvol_bad]
    calc |∑ a : (Fin m × Fin d) → Fin K,
            ((volume (cell a ∩ U)).toReal - if HullGridLaw.corner a ∈ U then (1 / (K : ℝ)) ^ (m * d) else 0)|
        ≤ ∑ a : (Fin m × Fin d) → Fin K,
            |(volume (cell a ∩ U)).toReal - if HullGridLaw.corner a ∈ U then (1 / (K : ℝ)) ^ (m * d) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : (Fin m × Fin d) → Fin K,
            if a ∈ BadCells then (1 / (K : ℝ)) ^ (m * d) else 0 := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hbad : a ∈ BadCells
          · rw [if_pos hbad]
            have hle_vol : (volume (cell a ∩ U)).toReal ≤ (1 / (K : ℝ)) ^ (m * d) := by
              rw [← hcell_vol a]
              exact ENNReal.toReal_mono (hcell_ne_top a) (measure_mono Set.inter_subset_left)
            have hnn_vol : 0 ≤ (volume (cell a ∩ U)).toReal := ENNReal.toReal_nonneg
            have hnn_c : 0 ≤ (1 / (K : ℝ)) ^ (m * d) := by positivity
            split_ifs <;> rw [abs_le] <;> constructor <;> linarith
          · rw [if_neg hbad]
            have hconst : ∀ x ∈ cell a, (Good (HullGridLaw.corner a) ↔ Good x) := by
              intro x hx
              by_contra hnot
              exact hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨x, hx, hnot⟩⟩)
            by_cases hc : HullGridLaw.corner a ∈ U
            · rw [if_pos hc]
              have heq : cell a ∩ U = cell a :=
                Set.inter_eq_left.mpr fun x hx => (hconst x hx).mp hc
              rw [heq, hcell_vol a, sub_self, abs_zero]
            · rw [if_neg hc]
              have heq : cell a ∩ U = ∅ := by
                ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
                intro hx hU; exact hc ((hconst x hx).mpr hU)
              rw [heq, measure_empty, ENNReal.toReal_zero, sub_self, abs_zero]
      _ = ∑ a ∈ BadCells, (1 / (K : ℝ)) ^ (m * d) := by
          rw [← Finset.sum_filter]
          congr 1; ext a; simp
  -- Every x ∈ ⋃ a ∈ BadCells, cell a lies in unitCube and satisfies |det(blockMatrix T x)| ≤ radius for some T
  let Ts := (Finset.univ : Finset (Fin (m + 1))).powersetCard (d' + 1)
  have hbad_sub : (⋃ a ∈ BadCells, cell a) ⊆
      ⋃ T ∈ Ts.attach,
        {x : Input m d | |(blockMatrix (Finset.mem_powersetCard.mp T.2).2 hd'_le_d x).det| ≤
          HullGridBound.radius m d' K} ∩ unitCube (Fin m × Fin d) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨a, ha_bad, hxa⟩
    obtain ⟨z, hza, hdiff⟩ := (Finset.mem_filter.mp ha_bad).2
    have hca : HullGridLaw.corner a ∈ cell a := corner_mem_cell hK a
    have hex_y : ∃ y ∈ cell a, ∃ T : Finset (Fin (m + 1)), ∃ hT : T.card = d' + 1,
        (blockMatrix hT hd'_le_d y).det = 0 := by
      by_cases hc : Good (HullGridLaw.corner a)
      · have hzbad : ¬ Good z := fun hgz => hdiff ⟨fun _ => hgz, fun _ => hc⟩
        exact exists_zero_det_in_cell hm hd hca hza hc hzbad
      · have hzgood : Good z := by
          by_contra hzbad; exact hdiff ⟨fun h => absurd h hc, fun h => absurd h hzbad⟩
        exact exists_zero_det_in_cell hm hd hza hca hzgood hc
    obtain ⟨y, hya, T, hT, hdet0⟩ := hex_y
    have hTmem : T ∈ Ts := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩
    refine Set.mem_iUnion₂.mpr ⟨⟨T, hTmem⟩, Finset.mem_attach _ _, ?_, cell_subset_unitCube hK a hxa⟩
    exact abs_det_blockMatrix_le_radius hd'pos hK hT hd'_le_d hxa hya hdet0
  have hRpos : 0 < HullGridBound.radius m d' K := by
    unfold HullGridBound.radius
    have hfac : (0 : ℝ) < (d'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d'
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hd'r : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'pos
    positivity
  have hmeas_union : volume (⋃ a ∈ BadCells, cell a) ≤
      ENNReal.ofReal (HullGridBound.error m d' K) := by
    calc volume (⋃ a ∈ BadCells, cell a)
        ≤ volume (⋃ T ∈ Ts.attach,
            {x : Input m d | |(blockMatrix (Finset.mem_powersetCard.mp T.2).2 hd'_le_d x).det| ≤
              HullGridBound.radius m d' K} ∩ unitCube (Fin m × Fin d)) := measure_mono hbad_sub
      _ ≤ ∑ T ∈ Ts.attach, volume
            ({x : Input m d | |(blockMatrix (Finset.mem_powersetCard.mp T.2).2 hd'_le_d x).det| ≤
              HullGridBound.radius m d' K} ∩ unitCube (Fin m × Fin d)) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _T ∈ Ts.attach, ENNReal.ofReal (2 * (d' : ℝ) * (HullGridBound.radius m d' K) ^ (1 / (d' : ℝ))) := by
          refine Finset.sum_le_sum fun T _ => ?_
          rw [← iid_apply_eq_volume]
          exact iid_abs_det_blockMatrix_le hd'pos (Finset.mem_powersetCard.mp T.2).2 hd'_le_d hRpos
      _ = (Ts.card : ℝ≥0∞) * ENNReal.ofReal (2 * (d' : ℝ) * (HullGridBound.radius m d' K) ^ (1 / (d' : ℝ))) := by
          simp
      _ = ENNReal.ofReal (HullGridBound.error m d' K) := by
          have hTscard : Ts.card = (m + 1).choose (d' + 1) := by
            dsimp only [Ts]; simp
          rw [hTscard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          rfl
  have herr_nn : 0 ≤ HullGridBound.error m d' K := by
    unfold HullGridBound.error
    have := Real.rpow_nonneg (le_of_lt hRpos) (1 / (d' : ℝ))
    positivity
  calc |(probability m d).toReal -
          ((HullGridLaw.gridPoints K U).card : ℝ) / (K : ℝ) ^ (m * d)|
      ≤ (volume (⋃ a ∈ BadCells, cell a)).toReal := hdiff_le
    _ ≤ (ENNReal.ofReal (HullGridBound.error m d' K)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_union
    _ = HullGridBound.error m d' K := ENNReal.toReal_ofReal herr_nn

lemma clause3_grid_tendsto (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    Tendsto (fun K : ℕ => (HullGridLaw.gridPoints K {x : Input m d | Good x}).card / (K : ℝ) ^ (m * d))
      atTop (𝓝 (probability m d).toReal) := by
  let d' := min d m
  have hd'pos : 0 < d' := lt_min hd hm
  have hrad_zero : Tendsto (fun K : ℕ => HullGridBound.radius m d' K) atTop (𝓝 0) := by
    unfold HullGridBound.radius
    have hinv : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    have hrew : (fun K : ℕ => (d'.factorial : ℝ) * (d' : ℝ) * (1 / (K : ℝ)) * (m : ℝ) ^ d') =
        fun K : ℕ => ((d'.factorial : ℝ) * (d' : ℝ) * (m : ℝ) ^ d') * (1 / (K : ℝ)) := by
      funext K; ring
    rw [hrew]
    simpa using hinv.const_mul ((d'.factorial : ℝ) * (d' : ℝ) * (m : ℝ) ^ d')
  have herr_zero : Tendsto (fun K : ℕ => HullGridBound.error m d' K) atTop (𝓝 0) := by
    unfold HullGridBound.error
    have hexp_pos : (0 : ℝ) < 1 / (d' : ℝ) := by positivity
    have hrpow : Tendsto (fun K : ℕ => (HullGridBound.radius m d' K) ^ (1 / (d' : ℝ))) atTop (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => t ^ (1 / (d' : ℝ))) :=
        Real.continuous_rpow_const (le_of_lt hexp_pos)
      have h0 : (0 : ℝ) ^ (1 / (d' : ℝ)) = 0 := Real.zero_rpow (ne_of_gt hexp_pos)
      rw [← h0]
      exact (hcont.tendsto 0).comp hrad_zero
    have hrew : (fun K : ℕ => (((m + 1).choose (d' + 1) : ℕ) : ℝ) *
        (2 * (d' : ℝ) * (HullGridBound.radius m d' K) ^ (1 / (d' : ℝ)))) =
        fun K : ℕ => ((((m + 1).choose (d' + 1) : ℕ) : ℝ) * (2 * (d' : ℝ))) *
          (HullGridBound.radius m d' K) ^ (1 / (d' : ℝ)) := by
      funext K; ring
    rw [hrew]
    simpa using hrpow.const_mul ((((m + 1).choose (d' + 1) : ℕ) : ℝ) * (2 * (d' : ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ herr_zero
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact clause2_grid_error m d K hm hd hK

lemma clause4_le_dim_eq_one (m d : ℕ) (hmd : m ≤ d) :
    probability m d = 1 := by
  rw [probability_eq_iid_good]
  cases m with
  | zero =>
    have : IsProbabilityMeasure (iid (Fin 0 × Fin d)) := isProbabilityMeasure_iid (Fin 0 × Fin d)
    have hall : {x : Input 0 d | Good x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Good]
      rw [convexIndependent_iff_not_mem_compl]
      intro i
      have hemp : {j : Fin 1 | j ≠ i} = ∅ := by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact Subsingleton.elim j i
      rw [hemp, Set.image_empty, convexHull_empty]
      exact Set.notMem_empty _
    rw [hall, measure_univ]
  | succ m' =>
    have : IsProbabilityMeasure (iid (Fin (m' + 1) × Fin d)) :=
      isProbabilityMeasure_iid (Fin (m' + 1) × Fin d)
    have hm_pos : 0 < m' + 1 := Nat.succ_pos m'
    have hT : (Finset.univ : Finset (Fin (m' + 1 + 1))).card = (m' + 1) + 1 := by simp
    have hbad_sub : {x : Input (m' + 1) d | ¬ Good x} ⊆
        {x : Input (m' + 1) d | (blockMatrix hT hmd x).det = 0} := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx ⊢
      by_contra hdet
      have haff := affineIndependent_of_blockMatrix_det_ne_zero hT hmd hdet
      have hcvx := convexIndependent_of_affineIndependent haff
      let t := (Finset.univ : Finset (Fin (m' + 1 + 1))).orderEmbOfFin hT
      have hsurj : Function.Surjective t := by
        intro i
        have hi : i ∈ ((Finset.univ : Finset (Fin (m' + 1 + 1))) : Set (Fin (m' + 1 + 1))) :=
          Finset.mem_coe.mpr (Finset.mem_univ i)
        rw [← Finset.range_orderEmbOfFin (Finset.univ : Finset (Fin (m' + 1 + 1))) hT] at hi
        exact hi
      apply hx
      unfold Good
      rw [convexIndependent_iff_not_mem_compl]
      intro i hmem
      obtain ⟨k, rfl⟩ := hsurj i
      have himg : positions x '' {j | j ≠ t k} = (fun r => positions x (t r)) '' {r | r ≠ k} := by
        ext z; simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨j, hne, rfl⟩; obtain ⟨r, rfl⟩ := hsurj j; exact ⟨r, fun hr => hne (congrArg t hr), rfl⟩
        · rintro ⟨r, hne, rfl⟩; exact ⟨t r, fun ht => hne (t.injective ht), rfl⟩
      rw [himg] at hmem
      exact (convexIndependent_iff_not_mem_compl _).mp hcvx k hmem
    have hzero : iid (Fin (m' + 1) × Fin d) {x : Input (m' + 1) d | ¬ Good x} = 0 := by
      refine le_antisymm ?_ bot_le
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      -- Pick R > 0 small enough that ENNReal.ofReal (2 * (m'+1) * R^(1/(m'+1))) ≤ ε
      have htop_or : ε = ⊤ ∨ ε < ⊤ := eq_top_or_lt_top ε
      rcases htop_or with rfl | hε_lt
      · exact le_top
      · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) (ne_of_lt hε_lt)
        let s := ε.toReal / (2 * ((m' + 1 : ℕ) : ℝ))
        have hs_pos : 0 < s := by dsimp only [s]; positivity
        let R := s ^ (m' + 1)
        have hR_pos : 0 < R := pow_pos hs_pos (m' + 1)
        have hsubR : {x : Input (m' + 1) d | ¬ Good x} ⊆
            {x : Input (m' + 1) d | |(blockMatrix hT hmd x).det| ≤ R} := fun x hx => by
          have h0 : (blockMatrix hT hmd x).det = 0 := hbad_sub hx
          rw [Set.mem_ofPred_eq, h0, abs_zero]
          exact le_of_lt hR_pos
        calc iid (Fin (m' + 1) × Fin d) {x | ¬ Good x}
            ≤ iid (Fin (m' + 1) × Fin d) {x | |(blockMatrix hT hmd x).det| ≤ R} :=
              measure_mono hsubR
          _ ≤ ENNReal.ofReal (2 * ((m' + 1 : ℕ) : ℝ) * R ^ (1 / ((m' + 1 : ℕ) : ℝ))) :=
              iid_abs_det_blockMatrix_le hm_pos hT hmd hR_pos
          _ = ε := by
              have hr : R ^ (1 / ((m' + 1 : ℕ) : ℝ)) = s := by
                dsimp only [R]
                rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs_pos)]
                have hne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                rw [mul_one_div_cancel hne, Real.rpow_one]
              rw [hr]
              dsimp only [s]
              have hne : (2 * ((m' + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
              rw [mul_div_cancel₀ _ hne, ENNReal.ofReal_toReal (ne_of_lt hε_lt)]
    have hgood_meas : MeasurableSet {x : Input (m' + 1) d | Good x} :=
      (isOpen_good (m' + 1) d).measurableSet
    have hadd := measure_add_measure_compl (μ := iid (Fin (m' + 1) × Fin d)) hgood_meas
    rw [measure_univ] at hadd
    have hcompl : ({x : Input (m' + 1) d | Good x})ᶜ = {x : Input (m' + 1) d | ¬ Good x} := rfl
    rw [hcompl, hzero, add_zero] at hadd
    exact hadd

/-! ### 4. Clause 5: Monotone-slope lower bound `2 / m! ≤ (probability m 2).toReal` -/

lemma convexIndependent_comp_linearEquiv {ι E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) {p : ι → E} (hp : ConvexIndependent ℝ p) :
    ConvexIndependent ℝ (e ∘ p) := by
  rw [convexIndependent_iff_not_mem_compl]
  intro i hmem
  have himg : (e ∘ p) '' {j | j ≠ i} = (e.toLinearMap.toAffineMap) '' (p '' {j | j ≠ i}) := by
    ext z; simp
  rw [himg, ← AffineMap.image_convexHull e.toLinearMap.toAffineMap] at hmem
  rcases hmem with ⟨y, hy, hye⟩
  have heq : y = p i := e.injective hye
  subst heq
  exact (convexIndependent_iff_not_mem_compl p).mp hp i hy

lemma convexIndependent_of_strict_separator {ι : Type*} [Fintype ι] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (p : ι → E)
    (hsep : ∀ k : ι, ∃ L : E →ₗ[ℝ] ℝ, ∀ j : ι, j ≠ k → L (p k) < L (p j)) :
    ConvexIndependent ℝ p := by
  classical
  rw [convexIndependent_iff_not_mem_compl]
  intro k hmem
  have hrange : p '' {j | j ≠ k} = Set.range (fun j : {j : ι // j ≠ k} => p j.1) := by
    ext z; simp
  rw [hrange] at hmem
  -- Pull convex combination via Finset.convexHull_eq directly (no Fin d restriction)
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Finset.convexHull_eq] at hmem
  rcases hmem with ⟨w, hw0, hw1, hcm⟩
  obtain ⟨L, hL⟩ := hsep k
  have hLcm : L (p k) = ∑ z ∈ Finset.univ.image (fun j : {j : ι // j ≠ k} => p j.1), w z * L z := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1, map_sum]
    refine Finset.sum_congr rfl fun z _ => by simp [smul_eq_mul]
  have hstrict : ∑ z ∈ Finset.univ.image (fun j : {j : ι // j ≠ k} => p j.1), w z * L (p k) <
      ∑ z ∈ Finset.univ.image (fun j : {j : ι // j ≠ k} => p j.1), w z * L z := by
    have hne_exists : ∃ z ∈ Finset.univ.image (fun j : {j : ι // j ≠ k} => p j.1), 0 < w z := by
      by_contra hall; push Not at hall
      have h0 : ∑ z ∈ Finset.univ.image (fun j : {j : ι // j ≠ k} => p j.1), w z = 0 :=
        Finset.sum_eq_zero fun z hz => le_antisymm (hall z hz) (hw0 z hz)
      linarith
    obtain ⟨z0, hz0_mem, hz0_pos⟩ := hne_exists
    refine Finset.sum_lt_sum (fun z hz => ?_) ⟨z0, hz0_mem, ?_⟩
    · rcases Finset.mem_image.mp hz with ⟨⟨j, hjne⟩, _, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_of_lt (hL j hjne)) (hw0 _ hz)
    · rcases Finset.mem_image.mp hz0_mem with ⟨⟨j, hjne⟩, _, rfl⟩
      exact mul_lt_mul_of_pos_left (hL j hjne) hz0_pos
  rw [← Finset.sum_mul, hw1, one_mul] at hstrict
  linarith

noncomputable def slope2 {m : ℕ} (x : Input m 2) (q : Fin m) : ℝ := x (q, 1) / x (q, 0)

lemma good_of_strictMono_slope {m : ℕ} {x : Input m 2}
    (hxpos : ∀ q : Fin m, 0 < x (q, 0)) (hmono : StrictMono (slope2 x)) :
    Good x := by
  unfold Good
  refine convexIndependent_of_strict_separator (positions x) fun k => ?_
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, fun j hne => absurd (Fin.ext (by omega)) hne⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    -- Choose separating slope lam: strictly > slope2 x q for q < k, strictly < slope2 x q for q ≥ k
    let lam : ℝ :=
      if hk0 : k.val = 0 then slope2 x ⟨0, hm_pos⟩ - 1
      else if hkm : k.val = m then slope2 x ⟨m - 1, by omega⟩ + 1
      else (slope2 x ⟨k.val - 1, by omega⟩ + slope2 x ⟨k.val, by omega⟩) / 2
    have hlt_lam : ∀ q : Fin m, q.val < k.val → slope2 x q < lam := by
      intro q hq
      dsimp only [lam]
      split_ifs with hk0 hkm
      · omega
      · have hle : q ≤ ⟨m - 1, by omega⟩ := by change q.val ≤ m - 1; omega
        have := hmono.monotone hle
        linarith
      · have hle : q ≤ ⟨k.val - 1, by omega⟩ := by change q.val ≤ k.val - 1; omega
        have h1 : slope2 x q ≤ slope2 x ⟨k.val - 1, by omega⟩ := hmono.monotone hle
        have h2 : slope2 x ⟨k.val - 1, by omega⟩ < slope2 x ⟨k.val, by omega⟩ :=
          hmono (show (⟨k.val - 1, by omega⟩ : Fin m) < ⟨k.val, by omega⟩ from by
            change k.val - 1 < k.val; omega)
        linarith
    have hgt_lam : ∀ q : Fin m, k.val ≤ q.val → lam < slope2 x q := by
      intro q hq
      dsimp only [lam]
      split_ifs with hk0 hkm
      · have hle : (⟨0, hm_pos⟩ : Fin m) ≤ q := by change 0 ≤ q.val; omega
        have := hmono.monotone hle
        linarith
      · omega
      · have hle : (⟨k.val, by omega⟩ : Fin m) ≤ q := by change k.val ≤ q.val; omega
        have h1 : slope2 x ⟨k.val, by omega⟩ ≤ slope2 x q := hmono.monotone hle
        have h2 : slope2 x ⟨k.val - 1, by omega⟩ < slope2 x ⟨k.val, by omega⟩ :=
          hmono (show (⟨k.val - 1, by omega⟩ : Fin m) < ⟨k.val, by omega⟩ from by
            change k.val - 1 < k.val; omega)
        linarith
    let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v => v 1 - lam * v 0
        map_add' := fun u v => by simp; ring
        map_smul' := fun c u => by simp; ring }
    refine ⟨L, fun j hne => ?_⟩
    have hdiff : L (positions x j) - L (positions x k) =
        ∑ q : Fin m,
          ((if q.val < j.val then 1 else 0) - (if q.val < k.val then 1 else 0)) *
            (x (q, 1) - lam * x (q, 0)) := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, positions]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    have hpos_diff : 0 < L (positions x j) - L (positions x k) := by
      rw [hdiff]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · -- j < k: sum over j ≤ q < k of (lam * x(q,0) - x(q,1)) > 0
        have hnonneg : ∀ q : Fin m, 0 ≤ ((if q.val < j.val then (1 : ℝ) else 0) -
            (if q.val < k.val then 1 else 0)) * (x (q, 1) - lam * x (q, 0)) := by
          intro q
          by_cases h1 : q.val < j.val
          · have h2 : q.val < k.val := by omega
            simp [h1, h2]
          · by_cases h2 : q.val < k.val
            · simp only [h1, h2, ↓reduceIte, zero_sub, neg_mul, neg_nonneg]
              have hsq : slope2 x q < lam := hlt_lam q h2
              have hx0 : 0 < x (q, 0) := hxpos q
              unfold slope2 at hsq
              rw [div_lt_iff₀ hx0] at hsq
              linarith
            · simp [h1, h2]
        let q0 : Fin m := ⟨j.val, by have := k.isLt; omega⟩
        have hq0_pos : 0 < ((if q0.val < j.val then (1 : ℝ) else 0) -
            (if q0.val < k.val then 1 else 0)) * (x (q0, 1) - lam * x (q0, 0)) := by
          have h1 : ¬ q0.val < j.val := by simp [q0]
          have h2 : q0.val < k.val := by simp [q0, hlt]
          simp only [h1, h2, ↓reduceIte, zero_sub, neg_mul, neg_pos]
          have hsq : slope2 x q0 < lam := hlt_lam q0 h2
          have hx0 : 0 < x (q0, 0) := hxpos q0
          unfold slope2 at hsq
          rw [div_lt_iff₀ hx0] at hsq
          linarith
        exact Finset.sum_pos' (fun q _ => hnonneg q) ⟨q0, Finset.mem_univ q0, hq0_pos⟩
      · -- k < j: sum over k ≤ q < j of (x(q,1) - lam * x(q,0)) > 0
        have hnonneg : ∀ q : Fin m, 0 ≤ ((if q.val < j.val then (1 : ℝ) else 0) -
            (if q.val < k.val then 1 else 0)) * (x (q, 1) - lam * x (q, 0)) := by
          intro q
          by_cases h2 : q.val < k.val
          · have h1 : q.val < j.val := by omega
            simp [h1, h2]
          · by_cases h1 : q.val < j.val
            · simp only [h1, h2, ↓reduceIte, sub_zero, one_mul]
              have hsq : lam < slope2 x q := hgt_lam q (by omega)
              have hx0 : 0 < x (q, 0) := hxpos q
              unfold slope2 at hsq
              rw [lt_div_iff₀ hx0] at hsq
              linarith
            · simp [h1, h2]
        let q0 : Fin m := ⟨k.val, by have := j.isLt; omega⟩
        have hq0_pos : 0 < ((if q0.val < j.val then (1 : ℝ) else 0) -
            (if q0.val < k.val then 1 else 0)) * (x (q0, 1) - lam * x (q0, 0)) := by
          have h2 : ¬ q0.val < k.val := by simp [q0]
          have h1 : q0.val < j.val := by simp [q0, hgt]
          simp only [h1, h2, ↓reduceIte, sub_zero, one_mul]
          have hsq : lam < slope2 x q0 := hgt_lam q0 (by simp [q0])
          have hx0 : 0 < x (q0, 0) := hxpos q0
          unfold slope2 at hsq
          rw [lt_div_iff₀ hx0] at hsq
          linarith
        exact Finset.sum_pos' (fun q _ => hnonneg q) ⟨q0, Finset.mem_univ q0, hq0_pos⟩
    linarith

lemma good_of_strictAnti_slope {m : ℕ} {x : Input m 2}
    (hxpos : ∀ q : Fin m, 0 < x (q, 0)) (hanti : StrictAnti (slope2 x)) :
    Good x := by
  let x' : Input m 2 := fun p => if p.2 = 0 then x p else -x p
  have hx'pos : ∀ q : Fin m, 0 < x' (q, 0) := fun q => by simpa [x'] using hxpos q
  have hmono' : StrictMono (slope2 x') := by
    intro a b hab
    have h := hanti hab
    unfold slope2 at h ⊢
    dsimp only [x']
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, neg_div]
    linarith
  have hgood' : Good x' := good_of_strictMono_slope hx'pos hmono'
  -- Reflect y-coordinate back via linear automorphism
  let refl : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v j => if j = 0 then v 0 else -v j
      invFun := fun v j => if j = 0 then v 0 else -v j
      map_add' := fun u v => by funext j; fin_cases j <;> simp [add_comm]
      map_smul' := fun c u => by funext j; fin_cases j <;> simp
      left_inv := fun v => by funext j; fin_cases j <;> simp
      right_inv := fun v => by funext j; fin_cases j <;> simp }
  have hpos_eq : positions x = refl ∘ positions x' := by
    funext t j
    simp only [Function.comp_apply, refl, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      positions, x']
    split_ifs with hj
    · subst hj; rfl
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  unfold Good at hgood' ⊢
  rw [hpos_eq]
  exact convexIndependent_comp_linearEquiv refl hgood'

lemma iid_coord_eq_zero {ι : Type*} [Fintype ι] (i0 : ι) :
    iid ι {x : ι → ℝ | x i0 = 0} = 0 := by
  classical
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  have hpi : {x : ι → ℝ | x i0 = 0} = Set.univ.pi (fun i => if i = i0 then {0} else Set.univ) := by
    ext x; simp
  rw [hpi]
  unfold iid
  rw [Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
  simp [unitLaw]

lemma iid_pair_slope_eq_zero {m : ℕ} {q1 q2 : Fin m} (hne : q1 ≠ q2) :
    iid (Fin m × Fin 2) {x : Input m 2 |
      0 < x (q1, 0) ∧ x (q1, 0) * x (q2, 1) = x (q1, 1) * x (q2, 0)} = 0 := by
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  let idx : Fin m × Fin 2 := (q2, 1)
  let Rest := {p : Fin m × Fin 2 // p ≠ idx}
  have : IsProbabilityMeasure (iid Unit) := isProbabilityMeasure_iid Unit
  have : IsProbabilityMeasure (iid Rest) := isProbabilityMeasure_iid Rest
  let eIdx : (Fin m × Fin 2) ≃ (Unit ⊕ Rest) :=
    { toFun := fun p => if h : p = idx then Sum.inl () else Sum.inr ⟨p, h⟩
      invFun := fun q => match q with | Sum.inl () => idx | Sum.inr p => p.1
      left_inv := fun p => by by_cases h : p = idx <;> simp [h]
      right_inv := fun q => by
        rcases q with ⟨⟩ | ⟨p, hp⟩
        · simp
        · simp [hp] }
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Unit ⊕ Rest => ℝ) eIdx
  let e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Rest => ℝ)
  let mp := (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => unitLaw)).comp
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ => unitLaw) eIdx)
  let e := e1.trans e2
  let E : Set (Input m 2) := {x | 0 < x (q1, 0) ∧ x (q1, 0) * x (q2, 1) = x (q1, 1) * x (q2, 0)}
  have hE_meas : MeasurableSet E := by
    have h1 : IsOpen {x : Input m 2 | 0 < x (q1, 0)} :=
      isOpen_lt continuous_const (continuous_apply (q1, 0))
    have h2 : IsClosed {x : Input m 2 | x (q1, 0) * x (q2, 1) = x (q1, 1) * x (q2, 0)} :=
      isClosed_eq ((continuous_apply (q1, 0)).mul (continuous_apply (q2, 1)))
        ((continuous_apply (q1, 1)).mul (continuous_apply (q2, 0)))
    exact h1.measurableSet.inter h2.measurableSet
  let F : Set ((Unit → ℝ) × (Rest → ℝ)) := e.symm ⁻¹' E
  have hpre : (e2 ∘ e1) ⁻¹' F = E := by ext x; simp [F, e]
  change Measure.pi (fun _ : Fin m × Fin 2 => unitLaw) E = 0
  rw [← hpre, mp.measure_preimage_emb (e2.measurableEmbedding.comp e1.measurableEmbedding),
    Measure.prod_apply_symm (hE_meas.preimage e.symm.measurable)]
  have hfib : ∀ y : Rest → ℝ, iid Unit ((Prod.mk · y) ⁻¹' F) = 0 := by
    intro y
    have hne1 : (q1, (0 : Fin 2)) ≠ idx := fun h => hne (congrArg Prod.fst h)
    have hne2 : (q1, (1 : Fin 2)) ≠ idx := fun h => hne (congrArg Prod.fst h)
    have hne3 : (q2, (0 : Fin 2)) ≠ idx := fun h => by
      have := congrArg Prod.snd h; simp [idx] at this
    let a := y ⟨(q1, 0), hne1⟩
    let b := y ⟨(q1, 1), hne2⟩
    let c := y ⟨(q2, 0), hne3⟩
    have hsub : ((Prod.mk · y) ⁻¹' F) ⊆ {f : Unit → ℝ | f () = b * c / a} := by
      intro f hf
      have hmem : e.symm (f, y) ∈ E := hf
      have hval : ∀ p : Fin m × Fin 2, e.symm (f, y) p =
          if h : p = idx then f () else y ⟨p, h⟩ := by
        intro p
        change (Sum.elim f y) (eIdx p) = _
        by_cases h : p = idx <;> simp [eIdx, h]
      have h1 : 0 < a := by simpa [hval, hne1, a] using hmem.1
      have h2 : a * f () = b * c := by
        have := hmem.2
        rw [hval (q1, 0), dif_neg hne1, hval (q2, 1), dif_pos rfl,
          hval (q1, 1), dif_neg hne2, hval (q2, 0), dif_neg hne3] at this
        exact this
      rw [Set.mem_ofPred_eq, eq_div_iff (ne_of_gt h1)]
      linarith
    refine le_antisymm ?_ bot_le
    calc iid Unit ((Prod.mk · y) ⁻¹' F)
        ≤ iid Unit {f : Unit → ℝ | f () = b * c / a} := measure_mono hsub
      _ = 0 := by
          have hpi : {f : Unit → ℝ | f () = b * c / a} =
              Set.univ.pi (fun _ : Unit => {b * c / a}) := by
            ext f; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
            exact ⟨fun h _ => h, fun h => h ()⟩
          rw [hpi]; unfold iid; rw [Measure.pi_pi]
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
          rw [unitLaw, Measure.restrict_apply (measurableSet_singleton _)]
          exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  change ∫⁻ y, iid Unit ((Prod.mk · y) ⁻¹' F) ∂(iid Rest) = 0
  simp [hfib]

lemma clause5_lower (m : ℕ) (hm : 2 ≤ m) :
    2 / (m.factorial : ℝ) ≤ (probability m 2).toReal := by
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  have : IsProbabilityMeasure (iid (Fin m × Fin 2)) := isProbabilityMeasure_iid (Fin m × Fin 2)
  rw [probability_eq_iid_good]
  let GoodSlopes : Set (Input m 2) :=
    {x | (∀ q : Fin m, 0 < x (q, 0)) ∧ Function.Injective (slope2 x)}
  have hGS_one : iid (Fin m × Fin 2) GoodSlopes = 1 := by
    have hbad_sub : GoodSlopesᶜ ∩ unitCube (Fin m × Fin 2) ⊆
        (⋃ q : Fin m, {x : Input m 2 | x (q, 0) = 0}) ∪
        (⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2},
          {x : Input m 2 | 0 < x (p.1.1, 0) ∧
            x (p.1.1, 0) * x (p.1.2, 1) = x (p.1.1, 1) * x (p.1.2, 0)}) := by
      intro x ⟨hnot, hcube⟩
      by_cases hpos : ∀ q : Fin m, 0 < x (q, 0)
      · right
        have hnot_inj : ¬ Function.Injective (slope2 x) := fun hinj => hnot ⟨hpos, hinj⟩
        unfold Function.Injective at hnot_inj
        push Not at hnot_inj
        obtain ⟨q1, q2, hseq, hne⟩ := hnot_inj
        refine Set.mem_iUnion.mpr ⟨⟨(q1, q2), hne⟩, hpos q1, ?_⟩
        unfold slope2 at hseq
        have h1 : x (q1, 0) ≠ 0 := ne_of_gt (hpos q1)
        have h2 : x (q2, 0) ≠ 0 := ne_of_gt (hpos q2)
        have := (div_eq_div_iff h1 h2).mp hseq
        linarith
      · left
        push Not at hpos
        obtain ⟨q, hq⟩ := hpos
        have hq0 := (hcube (q, 0) (Set.mem_univ _)).1
        exact Set.mem_iUnion.mpr ⟨q, le_antisymm hq hq0⟩
    have hbad_zero : iid (Fin m × Fin 2) GoodSlopesᶜ = 0 := by
      rw [iid_apply_eq_volume]
      refine le_antisymm ?_ bot_le
      calc volume (GoodSlopesᶜ ∩ unitCube (Fin m × Fin 2))
          ≤ volume (((⋃ q : Fin m, {x : Input m 2 | x (q, 0) = 0}) ∪
              (⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2},
                {x : Input m 2 | 0 < x (p.1.1, 0) ∧
                  x (p.1.1, 0) * x (p.1.2, 1) = x (p.1.1, 1) * x (p.1.2, 0)})) ∩
              unitCube (Fin m × Fin 2)) :=
            measure_mono (Set.subset_inter hbad_sub Set.inter_subset_right)
        _ = iid (Fin m × Fin 2) ((⋃ q : Fin m, {x : Input m 2 | x (q, 0) = 0}) ∪
              (⋃ p : {p : Fin m × Fin m // p.1 ≠ p.2},
                {x : Input m 2 | 0 < x (p.1.1, 0) ∧
                  x (p.1.1, 0) * x (p.1.2, 1) = x (p.1.1, 1) * x (p.1.2, 0)})) :=
            (iid_apply_eq_volume _).symm
        _ ≤ (∑ q : Fin m, iid (Fin m × Fin 2) {x : Input m 2 | x (q, 0) = 0}) +
            (∑ p : {p : Fin m × Fin m // p.1 ≠ p.2},
              iid (Fin m × Fin 2) {x : Input m 2 | 0 < x (p.1.1, 0) ∧
                x (p.1.1, 0) * x (p.1.2, 1) = x (p.1.1, 1) * x (p.1.2, 0)}) :=
            le_trans (measure_union_le _ _)
              (add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _))
        _ = 0 := by
            simp [iid_coord_eq_zero, fun p : {p : Fin m × Fin m // p.1 ≠ p.2} =>
              iid_pair_slope_eq_zero p.2]
    have hGS_meas : MeasurableSet GoodSlopes := by
      have h1 : MeasurableSet {x : Input m 2 | ∀ q : Fin m, 0 < x (q, 0)} := by
        have : {x : Input m 2 | ∀ q : Fin m, 0 < x (q, 0)} = ⋂ q : Fin m, {x | 0 < x (q, 0)} := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun q => (isOpen_lt continuous_const (continuous_apply (q, 0))).measurableSet
      have h2 : MeasurableSet {x : Input m 2 | Function.Injective (slope2 x)} := by
        have : {x : Input m 2 | Function.Injective (slope2 x)} =
            ⋂ p : {p : Fin m × Fin m // p.1 ≠ p.2}, {x | slope2 x p.1.1 ≠ slope2 x p.1.2} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Function.Injective]
          constructor
          · intro h ⟨⟨a, b⟩, hne⟩ heq; exact hne (h heq)
          · intro h a b heq; by_contra hne; exact h ⟨(a, b), hne⟩ heq
        rw [this]
        refine MeasurableSet.iInter fun p => ?_
        have hm1 : Measurable (fun x : Input m 2 => slope2 x p.1.1) :=
          (continuous_apply (p.1.1, 1)).measurable.div (continuous_apply (p.1.1, 0)).measurable
        have hm2 : Measurable (fun x : Input m 2 => slope2 x p.1.2) :=
          (continuous_apply (p.1.2, 1)).measurable.div (continuous_apply (p.1.2, 0)).measurable
        exact (measurableSet_eq_fun hm1 hm2).compl
      exact h1.inter h2
    have hadd := measure_add_measure_compl (μ := iid (Fin m × Fin 2)) hGS_meas
    rw [measure_univ, hbad_zero, add_zero] at hadd
    exact hadd
  -- Partition GoodSlopes into m! congruent sectors indexed by Equiv.Perm (Fin m)
  let Sec : Equiv.Perm (Fin m) → Set (Input m 2) := fun σ =>
    {x ∈ GoodSlopes | StrictMono (fun q => slope2 x (σ q))}
  have hSec_meas : ∀ σ : Equiv.Perm (Fin m), MeasurableSet (Sec σ) := by
    intro σ
    have h1 : MeasurableSet GoodSlopes := by
      have hpos : MeasurableSet {x : Input m 2 | ∀ q : Fin m, 0 < x (q, 0)} := by
        have : {x : Input m 2 | ∀ q : Fin m, 0 < x (q, 0)} = ⋂ q : Fin m, {x | 0 < x (q, 0)} := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun q => (isOpen_lt continuous_const (continuous_apply (q, 0))).measurableSet
      have hinj : MeasurableSet {x : Input m 2 | Function.Injective (slope2 x)} := by
        have : {x : Input m 2 | Function.Injective (slope2 x)} =
            ⋂ p : {p : Fin m × Fin m // p.1 ≠ p.2}, {x | slope2 x p.1.1 ≠ slope2 x p.1.2} := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Function.Injective]
          exact ⟨fun h ⟨⟨a, b⟩, hne⟩ heq => hne (h heq),
            fun h a b heq => by by_contra hne; exact h ⟨(a, b), hne⟩ heq⟩
        rw [this]
        exact MeasurableSet.iInter fun p =>
          (measurableSet_eq_fun
            ((continuous_apply (p.1.1, 1)).measurable.div (continuous_apply (p.1.1, 0)).measurable)
            ((continuous_apply (p.1.2, 1)).measurable.div (continuous_apply (p.1.2, 0)).measurable)).compl
      exact hpos.inter hinj
    have h2 : MeasurableSet {x : Input m 2 | StrictMono (fun q => slope2 x (σ q))} := by
      have : {x : Input m 2 | StrictMono (fun q => slope2 x (σ q))} =
          ⋂ p : {p : Fin m × Fin m // p.1 < p.2}, {x | slope2 x (σ p.1.1) < slope2 x (σ p.1.2)} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, StrictMono]
        exact ⟨fun h ⟨⟨a, b⟩, hlt⟩ => h hlt, fun h a b hlt => h ⟨(a, b), hlt⟩⟩
      rw [this]
      exact MeasurableSet.iInter fun p =>
        measurableSet_lt
          ((continuous_apply (σ p.1.1, 1)).measurable.div (continuous_apply (σ p.1.1, 0)).measurable)
          ((continuous_apply (σ p.1.2, 1)).measurable.div (continuous_apply (σ p.1.2, 0)).measurable)
    exact h1.inter h2
  have hperm_eq_of_strictMono : ∀ (π : Equiv.Perm (Fin m)), StrictMono π → π = 1 := by
    intro π hπ
    have hge : ∀ (k : ℕ) (hk : k < m), k ≤ (π ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro hk; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : (π ⟨k, by omega⟩).val < (π ⟨k + 1, hk⟩).val :=
          hπ (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ from by change k < k + 1; omega)
        have h1 := ih (by omega)
        omega
    have hπ_symm : StrictMono π.symm := fun a b hab => by
      by_contra hle
      have hge' : π.symm b ≤ π.symm a := not_lt.mp hle
      have hba : b ≤ a := by simpa using hπ.monotone hge'
      exact not_le_of_gt hab hba
    have hge_symm : ∀ (k : ℕ) (hk : k < m), k ≤ (π.symm ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro hk; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : (π.symm ⟨k, by omega⟩).val < (π.symm ⟨k + 1, hk⟩).val :=
          hπ_symm (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ from by change k < k + 1; omega)
        have h1 := ih (by omega)
        omega
    ext i
    have h1 : i.val ≤ (π i).val := hge i.val i.isLt
    have h2 : (π i).val ≤ (π.symm (π i)).val := hge_symm (π i).val (π i).isLt
    simp only [Equiv.symm_apply_apply] at h2
    exact le_antisymm h2 h1
  have hSec_disj : Pairwise (fun σ τ : Equiv.Perm (Fin m) => Disjoint (Sec σ) (Sec τ)) := by
    intro σ τ hne
    rw [Set.disjoint_left]
    intro x hσ hτ
    apply hne
    have hmono : StrictMono (τ⁻¹ * σ) := fun a b hab => by
      have h1 : slope2 x (σ a) < slope2 x (σ b) := hσ.2 hab
      exact hτ.2.lt_iff_lt.mp (by simpa [Equiv.Perm.mul_apply] using h1)
    have hid : τ⁻¹ * σ = 1 := hperm_eq_of_strictMono (τ⁻¹ * σ) hmono
    exact (inv_mul_eq_one.mp hid).symm
  have hSec_union : (⋃ σ : Equiv.Perm (Fin m), Sec σ) = GoodSlopes := by
    ext x
    constructor
    · intro hx; rcases Set.mem_iUnion.mp hx with ⟨σ, hσ⟩; exact hσ.1
    · intro hx
      let σ : Equiv.Perm (Fin m) := Tuple.sort (slope2 x)
      refine Set.mem_iUnion.mpr ⟨σ, hx, ?_⟩
      intro a b hab
      have hle : slope2 x (σ a) ≤ slope2 x (σ b) := Tuple.monotone_sort (slope2 x) (le_of_lt hab)
      have hne : slope2 x (σ a) ≠ slope2 x (σ b) := fun heq =>
        ne_of_lt hab (σ.injective (hx.2 heq))
      exact lt_of_le_of_ne hle hne
  have hSec_eq : ∀ σ : Equiv.Perm (Fin m), iid (Fin m × Fin 2) (Sec σ) = iid (Fin m × Fin 2) (Sec 1) := by
    intro σ
    let ePerm : (Fin m × Fin 2) ≃ (Fin m × Fin 2) := σ.symm.prodCongr (Equiv.refl (Fin 2))
    let eM := MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin 2 => ℝ) ePerm
    have hmp : MeasurePreserving eM (iid (Fin m × Fin 2)) (iid (Fin m × Fin 2)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => unitLaw) ePerm
    have hpre : eM ⁻¹' Sec 1 = Sec σ := by
      ext x
      have heval : ∀ q : Fin m, ∀ j : Fin 2, eM x (q, j) = x (σ q, j) := fun q j => by
        have h := MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : Fin m × Fin 2 => ℝ) ePerm x (σ q, j)
        simpa [eM, ePerm] using h
      have hslope : ∀ q : Fin m, slope2 (eM x) q = slope2 x (σ q) := fun q => by
        unfold slope2; rw [heval, heval]
      simp only [Set.mem_preimage, Sec, GoodSlopes, Set.mem_ofPred_eq, Equiv.Perm.coe_one, id_eq]
      constructor
      · rintro ⟨⟨hpos, hinj⟩, hmono⟩
        refine ⟨⟨fun q => by simpa [heval] using hpos (σ.symm q), fun a b hab => ?_⟩,
          fun a b hab => by dsimp only; rw [← hslope a, ← hslope b]; exact hmono hab⟩
        have h1 : slope2 (eM x) (σ.symm a) = slope2 (eM x) (σ.symm b) := by
          rw [hslope, hslope, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hab
        exact σ.symm.injective (hinj h1)
      · rintro ⟨⟨hpos, hinj⟩, hmono⟩
        refine ⟨⟨fun q => by rw [heval]; exact hpos (σ q), fun a b hab => ?_⟩,
          fun a b hab => by dsimp only; rw [hslope a, hslope b]; exact hmono hab⟩
        rw [hslope a, hslope b] at hab
        exact σ.injective (hinj hab)
    rw [← hpre, hmp.measure_preimage_emb eM.measurableEmbedding]
  have hSec1_val : iid (Fin m × Fin 2) (Sec 1) = (m.factorial : ℝ≥0∞)⁻¹ := by
    have hsum : ∑ σ : Equiv.Perm (Fin m), iid (Fin m × Fin 2) (Sec σ) = 1 := by
      rw [← hGS_one, ← hSec_union, measure_iUnion hSec_disj hSec_meas, tsum_fintype]
    simp_rw [hSec_eq] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hne0 : (m.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hnetop : (m.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc iid (Fin m × Fin 2) (Sec 1)
        = (m.factorial : ℝ≥0∞)⁻¹ * ((m.factorial : ℝ≥0∞) * iid (Fin m × Fin 2) (Sec 1)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      _ = (m.factorial : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
  -- Pick the reversal permutation rev : Fin m ≃ Fin m; distinct from 1 since 2 ≤ m
  let rev : Equiv.Perm (Fin m) := Fin.revPerm
  have hrev_ne : rev ≠ 1 := by
    intro heq
    have h0 := congrArg (fun π : Equiv.Perm (Fin m) => (π ⟨0, by omega⟩).val) heq
    simp [rev, Fin.rev] at h0
    omega
  have hsub1 : Sec 1 ⊆ {x : Input m 2 | Good x} := fun x hx =>
    good_of_strictMono_slope hx.1.1 (by simpa using hx.2)
  have hsub2 : Sec rev ⊆ {x : Input m 2 | Good x} := fun x hx => by
    refine good_of_strictAnti_slope hx.1.1 fun a b hab => ?_
    have hlt : rev b < rev a := by
      change (Fin.rev b).val < (Fin.rev a).val
      simp only [Fin.val_rev]
      have := a.isLt; have := b.isLt; change a.val < b.val at hab; omega
    have h := hx.2 hlt
    simpa [rev, Fin.rev_rev] using h
  have hunion_sub : Sec 1 ∪ Sec rev ⊆ {x : Input m 2 | Good x} := Set.union_subset hsub1 hsub2
  have hmeas_le : (2 : ℝ≥0∞) * (m.factorial : ℝ≥0∞)⁻¹ ≤ iid (Fin m × Fin 2) {x : Input m 2 | Good x} := by
    calc (2 : ℝ≥0∞) * (m.factorial : ℝ≥0∞)⁻¹
        = iid (Fin m × Fin 2) (Sec 1) + iid (Fin m × Fin 2) (Sec rev) := by
          rw [hSec_eq rev, hSec1_val, two_mul]
      _ = iid (Fin m × Fin 2) (Sec 1 ∪ Sec rev) :=
          (measure_union (hSec_disj hrev_ne.symm) (hSec_meas rev)).symm
      _ ≤ iid (Fin m × Fin 2) {x : Input m 2 | Good x} := measure_mono hunion_sub
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ← div_eq_mul_inv] at htoReal
  exact htoReal

/-! ### 5. Clause 6: Valtr upper bound `(probability m 2).toReal ≤ HullPlanarRate.valtrUpper m` -/

lemma det_prefixSum_matrix (m : ℕ) (c : ℝ) :
    (Matrix.of (fun t q : Fin m => if q.val ≤ t.val then c else 0)).det = c ^ m := by
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t q => if q.val ≤ t.val then c else 0
  have hlt : M.IsLowerTriangular := by
    intro t q hlt
    dsimp only [M, Matrix.of_apply]
    have hnot : ¬ q.val ≤ t.val := by change t.val < q.val at hlt; omega
    rw [if_neg hnot]
  rw [Matrix.det_of_isLowerTriangular M hlt]
  have hdiag : ∀ t : Fin m, M t t = c := fun t => by simp [M]
  simp [hdiag]

lemma convexIndependent_smul_pos {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : 0 < c) {p : ι → E} (hp : ConvexIndependent ℝ p) :
    ConvexIndependent ℝ (fun i => c • p i) := by
  let f : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c (ne_of_gt hc)
  exact convexIndependent_comp_linearEquiv f hp

lemma clause6_valtr_upper (m : ℕ) (hm : 0 < m)
    (hvaltr : volume.real (HullPlanarRate.iidEvent m) =
      ((((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2) :
    (probability m 2).toReal ≤ HullPlanarRate.valtrUpper m := by
  have : IsProbabilityMeasure unitLaw := isProbabilityMeasure_unitLaw
  have : IsProbabilityMeasure (iid (Fin m × Fin 2)) := isProbabilityMeasure_iid (Fin m × Fin 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Map Input m 2 ≃ᵐ Walk m via coordinate splitting
  let eSplit : (Fin m × Fin 2) ≃ (Fin m ⊕ Fin m) :=
    { toFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      invFun := fun s => match s with | Sum.inl q => (q, 0) | Sum.inr q => (q, 1)
      left_inv := fun ⟨q, j⟩ => by fin_cases j <;> rfl
      right_inv := fun s => by rcases s with q | q <;> simp }
  let e1 := MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m => ℝ) eSplit
  let e2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m => ℝ)
  let eProd : Input m 2 ≃ᵐ HullPlanarRate.Walk m := e1.trans e2
  have hmp_vol : MeasurePreserving eProd (volume : Measure (Input m 2))
      (volume : Measure (HullPlanarRate.Walk m)) := by
    have h1 : MeasurePreserving e1 (volume : Measure (Input m 2))
        (volume : Measure (Fin m ⊕ Fin m → ℝ)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) eSplit
    have h2 : MeasurePreserving e2 (volume : Measure (Fin m ⊕ Fin m → ℝ))
        (volume : Measure (HullPlanarRate.Walk m)) :=
      MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ))
    exact h2.comp h1
  -- Rescaled prefix sum linear map T on (Fin m → ℝ), and Prod.map T T on (Fin m → ℝ) × (Fin m → ℝ)
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun t q => if q.val ≤ t.val then 1 / (m : ℝ) else 0
  let T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := Matrix.toLin' A
  let Φ : ((Fin m → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)) := LinearMap.prodMap T T
  have hdetT : LinearMap.det T = (1 / (m : ℝ)) ^ m := by
    dsimp only [T]
    rw [LinearMap.det_toLin']
    exact det_prefixSum_matrix m (1 / (m : ℝ))
  have hdetΦ : LinearMap.det Φ = (1 / (m : ℝ)) ^ (2 * m) := by
    dsimp only [Φ]
    rw [LinearMap.det_prodMap, hdetT, ← pow_add, two_mul]
  -- Define the good positive-x domain S₀ ⊆ Input m 2
  let S₀ : Set (Input m 2) :=
    {x : Input m 2 | Good x} ∩ unitCube (Fin m × Fin 2) ∩ {x : Input m 2 | ∀ q : Fin m, 0 < x (q, 0)}
  have hS₀_vol : volume S₀ = probability m 2 := by
    rw [probability_eq_iid_good, iid_apply_eq_volume]
    have hdiff_sub : ({x : Input m 2 | Good x} ∩ unitCube (Fin m × Fin 2)) \ S₀ ⊆
        (⋃ q : Fin m, {x : Input m 2 | x (q, 0) = 0}) ∩ unitCube (Fin m × Fin 2) := by
      intro x ⟨⟨hxG, hxcube⟩, hnotS⟩
      refine ⟨?_, hxcube⟩
      have hnotpos : ¬ ∀ q : Fin m, 0 < x (q, 0) := fun hpos => hnotS ⟨⟨hxG, hxcube⟩, hpos⟩
      push Not at hnotpos
      obtain ⟨q, hq⟩ := hnotpos
      have hq0 := (hxcube (q, 0) (Set.mem_univ _)).1
      exact Set.mem_iUnion.mpr ⟨q, le_antisymm hq hq0⟩
    have hdiff_zero : volume (({x : Input m 2 | Good x} ∩ unitCube (Fin m × Fin 2)) \ S₀) = 0 := by
      refine le_antisymm ?_ bot_le
      calc volume (({x : Input m 2 | Good x} ∩ unitCube (Fin m × Fin 2)) \ S₀)
          ≤ volume ((⋃ q : Fin m, {x : Input m 2 | x (q, 0) = 0}) ∩ unitCube (Fin m × Fin 2)) :=
            measure_mono hdiff_sub
        _ = iid (Fin m × Fin 2) (⋃ q : Fin m, {x : Input m 2 | x (q, 0) = 0}) :=
            (iid_apply_eq_volume _).symm
        _ ≤ ∑ q : Fin m, iid (Fin m × Fin 2) {x : Input m 2 | x (q, 0) = 0} :=
            measure_iUnion_fintype_le _ _
        _ = 0 := by simp [iid_coord_eq_zero]
    have hS₀_sub : S₀ ⊆ {x : Input m 2 | Good x} ∩ unitCube (Fin m × Fin 2) := Set.inter_subset_left
    have hS₀_meas : MeasurableSet S₀ := by
      have hpos : MeasurableSet {x : Input m 2 | ∀ q : Fin m, 0 < x (q, 0)} := by
        have : {x : Input m 2 | ∀ q : Fin m, 0 < x (q, 0)} = ⋂ q : Fin m, {x | 0 < x (q, 0)} := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun q => (isOpen_lt continuous_const (continuous_apply (q, 0))).measurableSet
      exact ((isOpen_good m 2).measurableSet.inter (measurableSet_unitCube _)).inter hpos
    have hadd := measure_inter_add_sdiff
      ({x : Input m 2 | Good x} ∩ unitCube (Fin m × Fin 2)) hS₀_meas (μ := volume)
    rw [Set.inter_eq_right.mpr hS₀_sub, hdiff_zero, add_zero] at hadd
    exact hadd
  -- Image of eProd '' S₀ under Φ lies in the strictly x-increasing sector of iidEvent m
  let Sector : Equiv.Perm (Fin m) → Set (HullPlanarRate.Walk m) := fun σ =>
    HullPlanarRate.iidEvent m ∩ {w : HullPlanarRate.Walk m | StrictMono (w.1 ∘ σ)}
  have himg_sub : Φ '' (eProd '' S₀) ⊆ Sector 1 := by
    rintro w ⟨w0, ⟨x, ⟨⟨hxG, hxcube⟩, hxpos⟩, rfl⟩, rfl⟩
    have hw_eval1 : ∀ t : Fin m, (Φ (eProd x)).1 t =
        (1 / (m : ℝ)) * ∑ q : Fin m, if q.val ≤ t.val then x (q, 0) else 0 := by
      intro t
      simp only [Φ, LinearMap.prodMap_apply, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        A, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have he : (eProd x).1 q = x (q, 0) := rfl
      rw [he]; split_ifs <;> ring
    have hw_eval2 : ∀ t : Fin m, (Φ (eProd x)).2 t =
        (1 / (m : ℝ)) * ∑ q : Fin m, if q.val ≤ t.val then x (q, 1) else 0 := by
      intro t
      simp only [Φ, LinearMap.prodMap_apply, T, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        A, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have he : (eProd x).2 q = x (q, 1) := rfl
      rw [he]; split_ifs <;> ring
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- In box m
      intro t
      have hbd : ∀ j : Fin 2, 0 ≤ (1 / (m : ℝ)) * ∑ q : Fin m, (if q.val ≤ t.val then x (q, j) else 0) ∧
          (1 / (m : ℝ)) * ∑ q : Fin m, (if q.val ≤ t.val then x (q, j) else 0) ≤ 1 := by
        intro j
        have hsum_nn : 0 ≤ ∑ q : Fin m, if q.val ≤ t.val then x (q, j) else 0 :=
          Finset.sum_nonneg fun q _ => by
            split_ifs
            · exact (hxcube (q, j) (Set.mem_univ _)).1
            · exact le_rfl
        have hsum_le : ∑ q : Fin m, (if q.val ≤ t.val then x (q, j) else 0) ≤ (m : ℝ) := by
          calc ∑ q : Fin m, (if q.val ≤ t.val then x (q, j) else 0)
              ≤ ∑ _q : Fin m, (1 : ℝ) := Finset.sum_le_sum fun q _ => by
                split_ifs
                · exact le_of_lt (hxcube (q, j) (Set.mem_univ _)).2
                · norm_num
            _ = (m : ℝ) := by simp
        refine ⟨mul_nonneg (by positivity) hsum_nn, ?_⟩
        rw [one_div_mul_eq_div, div_le_one hm_pos]; exact hsum_le
      rw [hw_eval1 t, hw_eval2 t]
      exact ⟨hbd 0, hbd 1⟩
    · -- ConvexIndependent ℝ (HullPlanarRate.point (Φ (eProd x)))
      have hpos_sub : ConvexIndependent ℝ (fun t : Fin m => positions x t.succ) := by
        rw [convexIndependent_iff_not_mem_compl]
        intro t hmem
        apply (convexIndependent_iff_not_mem_compl _).mp hxG t.succ
        have hsub_img : (fun r : Fin m => positions x r.succ) '' {r | r ≠ t} ⊆
            positions x '' {j | j ≠ t.succ} := by
          rintro z ⟨r, hne, rfl⟩
          exact ⟨r.succ, fun h => hne (Fin.succ_injective _ h), rfl⟩
        exact convexHull_mono hsub_img hmem
      have hscaled := convexIndependent_smul_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ)) hpos_sub
      -- Identify Fin 2 → ℝ with ℝ × ℝ via LinearEquiv
      let eR2 : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun v => (v 0, v 1)
          invFun := fun p j => if j = 0 then p.1 else p.2
          map_add' := fun u v => rfl
          map_smul' := fun c u => rfl
          left_inv := fun v => by funext j; fin_cases j <;> rfl
          right_inv := fun ⟨a, b⟩ => rfl }
      have hpt_eq : HullPlanarRate.point (Φ (eProd x)) =
          eR2 ∘ (fun t : Fin m => (1 / (m : ℝ)) • positions x t.succ) := by
        funext t
        ext
        · simp only [HullPlanarRate.point, Function.comp_apply, eR2, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, positions, Fin.val_succ,
            Nat.lt_succ_iff]
          exact hw_eval1 t
        · simp only [HullPlanarRate.point, Function.comp_apply, eR2, LinearEquiv.coe_mk,
            LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, positions, Fin.val_succ,
            Nat.lt_succ_iff]
          exact hw_eval2 t
      change ConvexIndependent ℝ (HullPlanarRate.point (Φ (eProd x)))
      rw [hpt_eq]
      exact convexIndependent_comp_linearEquiv eR2 hscaled
    · -- StrictMono (Φ (eProd x)).1
      intro t1 t2 hlt
      simp only [Equiv.Perm.coe_one, Function.comp_id]
      rw [hw_eval1 t1, hw_eval1 t2]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      refine Finset.sum_lt_sum (fun q _ => ?_) ⟨t2, Finset.mem_univ t2, ?_⟩
      · by_cases h1 : q.val ≤ t1.val
        · have h2 : q.val ≤ t2.val := by change t1.val < t2.val at hlt; omega
          simp [h1, h2]
        · by_cases h2 : q.val ≤ t2.val
          · simp only [h1, h2, ↓reduceIte]; exact le_of_lt (hxpos q)
          · simp [h1, h2]
      · have h1 : ¬ t2.val ≤ t1.val := by change t1.val < t2.val at hlt; omega
        simp only [h1, le_rfl, ↓reduceIte]
        exact hxpos t2
  -- Sectors are pairwise disjoint measurable subsets of iidEvent m of equal volume
  have hvol_img : volume (Φ '' (eProd '' S₀)) =
      ENNReal.ofReal ((1 / (m : ℝ)) ^ (2 * m)) * probability m 2 := by
    let eProdLin : Input m 2 ≃ₗ[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)) :=
      { toFun := fun x => (fun q => x (q, 0), fun q => x (q, 1))
        invFun := fun w p => if p.2 = 0 then w.1 p.1 else w.2 p.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by funext ⟨q, j⟩; fin_cases j <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have heProd_eq : ∀ x : Input m 2, eProd x = eProdLin x := fun x =>
      Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
    let Φ' : Input m 2 →ₗ[ℝ] Input m 2 :=
      (eProdLin.symm : ((Fin m → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] Input m 2) ∘ₗ Φ ∘ₗ
      (eProdLin : Input m 2 →ₗ[ℝ] ((Fin m → ℝ) × (Fin m → ℝ)))
    have hdetΦ' : LinearMap.det Φ' = (1 / (m : ℝ)) ^ (2 * m) := by
      have hconj := LinearMap.det_conj Φ eProdLin.symm
      simpa [Φ', hdetΦ] using hconj
    have himg_eq : Φ '' (eProd '' S₀) = eProd.symm ⁻¹' (Φ' '' S₀) := by
      ext w
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        apply eProd.injective
        rw [eProd.apply_symm_apply, heProd_eq]
        dsimp only [Φ', LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [eProdLin.apply_symm_apply, heProd_eq]
      · rintro ⟨x, hx, hxEq⟩
        refine ⟨eProd x, ⟨x, hx, rfl⟩, ?_⟩
        have h1 : eProd (Φ' x) = w := by rw [hxEq, eProd.apply_symm_apply]
        rw [← h1, heProd_eq (Φ' x), heProd_eq x]
        dsimp only [Φ', LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [eProdLin.apply_symm_apply]
    rw [himg_eq, hmp_vol.symm.measure_preimage_emb eProd.symm.measurableEmbedding,
      MeasureTheory.Measure.addHaar_image_linearMap, hdetΦ',
      abs_of_nonneg (by positivity : 0 ≤ (1 / (m : ℝ)) ^ (2 * m)), hS₀_vol]
  -- S_m symmetry on Walk m preserves volume and iidEvent m
  have hSec_vol : ∀ σ : Equiv.Perm (Fin m), volume (Sector σ) = volume (Sector 1) := by
    intro σ
    let eW1 := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
    let eW : HullPlanarRate.Walk m ≃ᵐ HullPlanarRate.Walk m := eW1.prodCongr eW1
    have hmpW : MeasurePreserving eW (volume : Measure (HullPlanarRate.Walk m))
        (volume : Measure (HullPlanarRate.Walk m)) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) σ.symm).prod
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) σ.symm)
    have hpre : eW ⁻¹' Sector 1 = Sector σ := by
      ext w
      have h1 : (eW w).1 = w.1 ∘ σ := by
        funext t
        change eW1 w.1 t = w.1 (σ t)
        have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => ℝ) σ.symm w.1 (σ t)
        simpa [eW1] using h
      have h2 : (eW w).2 = w.2 ∘ σ := by
        funext t
        change eW1 w.2 t = w.2 (σ t)
        have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => ℝ) σ.symm w.2 (σ t)
        simpa [eW1] using h
      simp only [Set.mem_preimage, Sector, HullPlanarRate.iidEvent, HullPlanarRate.box,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Equiv.Perm.coe_one, Function.comp_id]
      have heW_eq : eW w = (w.1 ∘ σ, w.2 ∘ σ) := Prod.ext h1 h2
      rw [heW_eq]
      have hbox : (∀ i, (w.1 ∘ σ) i ∈ Set.Icc (0 : ℝ) 1 ∧ (w.2 ∘ σ) i ∈ Set.Icc (0 : ℝ) 1) ↔
          (∀ i, w.1 i ∈ Set.Icc (0 : ℝ) 1 ∧ w.2 i ∈ Set.Icc (0 : ℝ) 1) :=
        ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩
      have hcvx : ConvexIndependent ℝ (HullPlanarRate.point (w.1 ∘ σ, w.2 ∘ σ)) ↔
          ConvexIndependent ℝ (HullPlanarRate.point w) := by
        have hcomp : HullPlanarRate.point (w.1 ∘ σ, w.2 ∘ σ) = HullPlanarRate.point w ∘ σ := rfl
        rw [hcomp, convexIndependent_iff_not_mem_compl, convexIndependent_iff_not_mem_compl]
        constructor
        · intro h i hmem
          apply h (σ.symm i)
          have himg : (HullPlanarRate.point w ∘ σ) '' {j | j ≠ σ.symm i} =
              HullPlanarRate.point w '' {j | j ≠ i} := by
            ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
            constructor
            · rintro ⟨j, hne, rfl⟩; exact ⟨σ j, fun heq => hne (by rw [← heq, Equiv.symm_apply_apply]), rfl⟩
            · rintro ⟨j, hne, rfl⟩; exact ⟨σ.symm j, fun heq => hne (σ.symm.injective heq), by simp⟩
          rw [himg]; simpa using hmem
        · intro h i hmem
          apply h (σ i)
          have himg : HullPlanarRate.point w '' {j | j ≠ σ i} =
              (HullPlanarRate.point w ∘ σ) '' {j | j ≠ i} := by
            ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
            constructor
            · rintro ⟨j, hne, rfl⟩; exact ⟨σ.symm j, fun heq => hne (by rw [← heq, Equiv.apply_symm_apply]), by simp⟩
            · rintro ⟨j, hne, rfl⟩; exact ⟨σ j, fun heq => hne (σ.injective heq), rfl⟩
          rw [himg]; exact hmem
      simp only [hbox, hcvx]
    rw [← hpre, hmpW.measure_preimage_emb eW.measurableEmbedding]
  have hSec_disj : Pairwise (fun σ τ : Equiv.Perm (Fin m) => Disjoint (Sector σ) (Sector τ)) := by
    have hperm_eq_of_strictMono : ∀ (π : Equiv.Perm (Fin m)), StrictMono π → π = 1 := by
      intro π hπ
      have hge : ∀ (k : ℕ) (hk : k < m), k ≤ (π ⟨k, hk⟩).val := by
        intro k; induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hlt : (π ⟨k, by omega⟩).val < (π ⟨k + 1, hk⟩).val :=
            hπ (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ from by change k < k + 1; omega)
          have := ih (by omega); omega
      have hπs : StrictMono π.symm := fun a b hab => by
        by_contra hle; exact not_le_of_gt hab (by simpa using hπ.monotone (not_lt.mp hle))
      have hges : ∀ (k : ℕ) (hk : k < m), k ≤ (π.symm ⟨k, hk⟩).val := by
        intro k; induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k ih =>
          intro hk
          have hlt : (π.symm ⟨k, by omega⟩).val < (π.symm ⟨k + 1, hk⟩).val :=
            hπs (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ from by change k < k + 1; omega)
          have := ih (by omega); omega
      ext i
      have h1 := hge i.val i.isLt
      have h2 := hges (π i).val (π i).isLt
      simp only [Fin.eta, Equiv.symm_apply_apply] at h2
      exact le_antisymm h2 h1
    intro σ τ hne
    rw [Set.disjoint_left]
    intro w hσ hτ
    apply hne
    have hmono : StrictMono (τ⁻¹ * σ) := fun a b hab =>
      hτ.2.lt_iff_lt.mp (by simpa [Equiv.Perm.mul_apply] using hσ.2 hab)
    exact (inv_mul_eq_one.mp (hperm_eq_of_strictMono _ hmono)).symm
  have hSec_meas : ∀ σ : Equiv.Perm (Fin m), MeasurableSet (Sector σ) := by
    intro σ
    have hbox_meas : MeasurableSet (HullPlanarRate.box m) := by
      have : HullPlanarRate.box m =
          (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) ×ˢ
          (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
        ext w
        simp only [HullPlanarRate.box, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
      rw [this]
      exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    have hcvx_open : IsOpen {w : HullPlanarRate.Walk m | ConvexIndependent ℝ (HullPlanarRate.point w)} := by
      let toFun2 : HullPlanarRate.Walk m → (Fin m → Fin 2 → ℝ) := fun w t j =>
        if j = 0 then w.1 t else w.2 t
      have hcont : Continuous toFun2 := by
        refine continuous_pi fun t => continuous_pi fun j => ?_
        dsimp only [toFun2]; split_ifs
        · exact (continuous_apply t).comp continuous_fst
        · exact (continuous_apply t).comp continuous_snd
      have heq_set : {w : HullPlanarRate.Walk m | ConvexIndependent ℝ (HullPlanarRate.point w)} =
          toFun2 ⁻¹' {p : Fin m → Fin 2 → ℝ | ConvexIndependent ℝ p} := by
        ext w
        let eR2 : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
          { toFun := fun v => (v 0, v 1)
            invFun := fun p j => if j = 0 then p.1 else p.2
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun v => by funext j; fin_cases j <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hcomp : HullPlanarRate.point w = eR2 ∘ toFun2 w := by
          funext t; ext <;> rfl
        have hcomp' : toFun2 w = eR2.symm ∘ HullPlanarRate.point w := by
          funext t; rw [hcomp]; exact (eR2.symm_apply_apply _).symm
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        exact ⟨fun h => hcomp' ▸ convexIndependent_comp_linearEquiv eR2.symm h,
          fun h => hcomp ▸ convexIndependent_comp_linearEquiv eR2 h⟩
      rw [heq_set]; exact isOpen_convexIndependent.preimage hcont
    have hmono_meas : MeasurableSet {w : HullPlanarRate.Walk m | StrictMono (w.1 ∘ σ)} := by
      have : {w : HullPlanarRate.Walk m | StrictMono (w.1 ∘ σ)} =
          ⋂ p : {p : Fin m × Fin m // p.1 < p.2}, {w | w.1 (σ p.1.1) < w.1 (σ p.1.2)} := by
        ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, StrictMono, Function.comp_apply]
        exact ⟨fun h ⟨⟨a, b⟩, hlt⟩ => h hlt, fun h a b hlt => h ⟨(a, b), hlt⟩⟩
      rw [this]
      exact MeasurableSet.iInter fun p =>
        (isOpen_lt ((continuous_apply (σ p.1.1)).comp continuous_fst)
          ((continuous_apply (σ p.1.2)).comp continuous_fst)).measurableSet
    exact (hbox_meas.inter hcvx_open.measurableSet).inter hmono_meas
  have hbox_fin : volume (HullPlanarRate.iidEvent m) ≠ ⊤ := by
    have hsub : HullPlanarRate.iidEvent m ⊆
        (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) := by
      intro w hw; exact ⟨fun i _ => (hw.1 i).1, fun i _ => (hw.1 i).2⟩
    have hvol_box : volume ((Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1)) = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      have h1 : (volume : Measure (Fin m → ℝ)) (Set.univ.pi fun _ : Fin m => Set.Icc (0 : ℝ) 1) = 1 := by
        have hpi : (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ => (volume : Measure ℝ)) := rfl
        rw [hpi, Measure.pi_pi]; simp [Real.volume_Icc]
      rw [h1, one_mul]
    exact ne_top_of_le_ne_top (by rw [hvol_box]; exact ENNReal.one_ne_top) (measure_mono hsub)
  have hle_enn : (m.factorial : ℝ≥0∞) * (ENNReal.ofReal ((1 / (m : ℝ)) ^ (2 * m)) * probability m 2) ≤
      volume (HullPlanarRate.iidEvent m) := by
    calc (m.factorial : ℝ≥0∞) * (ENNReal.ofReal ((1 / (m : ℝ)) ^ (2 * m)) * probability m 2)
        = (m.factorial : ℝ≥0∞) * volume (Φ '' (eProd '' S₀)) := by rw [hvol_img]
      _ ≤ (m.factorial : ℝ≥0∞) * volume (Sector 1) := by gcongr
      _ = ∑ σ : Equiv.Perm (Fin m), volume (Sector σ) := by
          simp_rw [hSec_vol]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = volume (⋃ σ : Equiv.Perm (Fin m), Sector σ) := by
          rw [measure_iUnion hSec_disj hSec_meas, tsum_fintype]
      _ ≤ volume (HullPlanarRate.iidEvent m) := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_left)
  have hle_real := ENNReal.toReal_mono hbox_fin hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / (m : ℝ)) ^ (2 * m))] at hle_real
  change (m.factorial : ℝ) * ((1 / (m : ℝ)) ^ (2 * m) * (probability m 2).toReal) ≤
    volume.real (HullPlanarRate.iidEvent m) at hle_real
  rw [hvaltr] at hle_real
  unfold HullPlanarRate.valtrUpper
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (2 * m) := by positivity
  have h1 : (probability m 2).toReal ≤
      (m : ℝ) ^ (2 * m) * ((((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2 /
        (m.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos]
    have hmul : (m : ℝ) ^ (2 * m) * (1 / (m : ℝ)) ^ (2 * m) = 1 := by
      rw [one_div, inv_pow, mul_inv_cancel₀ (ne_of_gt hpow_pos)]
    calc (probability m 2).toReal * (m.factorial : ℝ)
        = (m : ℝ) ^ (2 * m) * ((m.factorial : ℝ) * ((1 / (m : ℝ)) ^ (2 * m) * (probability m 2).toReal)) := by
          have : (m : ℝ) ^ (2 * m) * ((m.factorial : ℝ) * ((1 / (m : ℝ)) ^ (2 * m) * (probability m 2).toReal)) =
              ((m : ℝ) ^ (2 * m) * (1 / (m : ℝ)) ^ (2 * m)) * ((probability m 2).toReal * (m.factorial : ℝ)) := by ring
          rw [this, hmul, one_mul]
      _ ≤ (m : ℝ) ^ (2 * m) * ((((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hle_real (le_of_lt hpow_pos)
  have hrew : (m : ℝ) ^ (2 * m) * ((((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2 /
        (m.factorial : ℝ) =
      (m : ℝ) ^ (2 * m) * (((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) ^ 2 / (m.factorial : ℝ) ^ 3 := by
    field_simp
  rwa [hrew] at h1

/-! ### 6. Clause 7 (`HullFive`: 6 or 8 successful permutations) and Clause 8 (asymptotic `-1`) -/

lemma convexIndependent_five_iff {P : Fin 5 → ℝ × ℝ}
    (hx : StrictMono (fun i : Fin 5 => (P i).1))
    (hgen : ∀ a b c : Fin 5, a < b → b < c → HullFiveGeometry.turn (P a) (P b) (P c) ≠ 0) :
    ConvexIndependent ℝ P ↔
      (∀ a b c : Fin 5, a < b → b < c →
        (a = 0 ∨ HullFiveGeometry.turn (P 0) (P a) (P 4) < 0) →
        HullFiveGeometry.turn (P 0) (P b) (P 4) < 0 →
        (c = 4 ∨ HullFiveGeometry.turn (P 0) (P c) (P 4) < 0) →
        HullFiveGeometry.turn (P a) (P b) (P c) < 0) ∧
      (∀ a b c : Fin 5, a < b → b < c →
        (a = 0 ∨ 0 < HullFiveGeometry.turn (P 0) (P a) (P 4)) →
        0 < HullFiveGeometry.turn (P 0) (P b) (P 4) →
        (c = 4 ∨ 0 < HullFiveGeometry.turn (P 0) (P c) (P 4)) →
        0 < HullFiveGeometry.turn (P a) (P b) (P c)) := by
  have hturn_slope : ∀ a b c : Fin 5, a < b → b < c →
      (HullFiveGeometry.turn (P a) (P b) (P c) > 0 ↔
        ((P b).2 - (P a).2) / ((P b).1 - (P a).1) < ((P c).2 - (P b).2) / ((P c).1 - (P b).1)) ∧
      (HullFiveGeometry.turn (P a) (P b) (P c) < 0 ↔
        ((P c).2 - (P b).2) / ((P c).1 - (P b).1) < ((P b).2 - (P a).2) / ((P b).1 - (P a).1)) := by
    intro a b c hab hbc
    have h1 : 0 < (P b).1 - (P a).1 := sub_pos.mpr (hx hab)
    have h2 : 0 < (P c).1 - (P b).1 := sub_pos.mpr (hx hbc)
    unfold HullFiveGeometry.turn HullFiveGeometry.cross
    simp only [Prod.fst_sub, Prod.snd_sub]
    constructor
    · rw [div_lt_div_iff₀ h1 h2]; constructor <;> intro h <;> linarith
    · rw [div_lt_div_iff₀ h2 h1]; constructor <;> intro h <;> linarith
  -- Vertical interpolation point Q on segment (P a, P c) at x = (P b).1
  have hinterp : ∀ a b c : Fin 5, a < b → b < c →
      ∃ Q : ℝ × ℝ, Q ∈ convexHull ℝ ({P a, P c} : Set (ℝ × ℝ)) ∧ Q.1 = (P b).1 ∧
        (HullFiveGeometry.turn (P a) (P b) (P c) > 0 → (P b).2 < Q.2) ∧
        (HullFiveGeometry.turn (P a) (P b) (P c) < 0 → Q.2 < (P b).2) := by
    intro a b c hab hbc
    have h1 : 0 < (P b).1 - (P a).1 := sub_pos.mpr (hx hab)
    have h2 : 0 < (P c).1 - (P b).1 := sub_pos.mpr (hx hbc)
    have h12 : 0 < (P c).1 - (P a).1 := by linarith
    let lam : ℝ := ((P b).1 - (P a).1) / ((P c).1 - (P a).1)
    have hlam0 : 0 ≤ lam := by dsimp only [lam]; positivity
    have hlam1 : lam ≤ 1 := by dsimp only [lam]; rw [div_le_one h12]; linarith
    let Q : ℝ × ℝ := (1 - lam) • P a + lam • P c
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · have hconv : Convex ℝ (convexHull ℝ ({P a, P c} : Set (ℝ × ℝ))) := convex_convexHull _ _
      exact hconv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (sub_nonneg.mpr hlam1) hlam0 (by ring)
    · dsimp only [Q, lam]
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp; ring
    · intro hpos
      dsimp only [Q, lam]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      unfold HullFiveGeometry.turn HullFiveGeometry.cross at hpos
      simp only [Prod.fst_sub, Prod.snd_sub] at hpos
      have hdiff : ((1 - ((P b).1 - (P a).1) / ((P c).1 - (P a).1)) * (P a).2 +
          ((P b).1 - (P a).1) / ((P c).1 - (P a).1) * (P c).2) - (P b).2 =
          (((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
            ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) / ((P c).1 - (P a).1) := by
        field_simp; ring
      have hpos' : 0 < (((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) / ((P c).1 - (P a).1) :=
        div_pos hpos h12
      linarith
    · intro hneg
      dsimp only [Q, lam]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      unfold HullFiveGeometry.turn HullFiveGeometry.cross at hneg
      simp only [Prod.fst_sub, Prod.snd_sub] at hneg
      have hdiff : ((1 - ((P b).1 - (P a).1) / ((P c).1 - (P a).1)) * (P a).2 +
          ((P b).1 - (P a).1) / ((P c).1 - (P a).1) * (P c).2) - (P b).2 =
          (((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
            ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) / ((P c).1 - (P a).1) := by
        field_simp; ring
      have hneg' : (((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) / ((P c).1 - (P a).1) < 0 :=
        div_neg_of_neg_of_pos hneg h12
      linarith
  constructor
  · intro hcvx
    refine ⟨?_, ?_⟩
    · intro a b c hab hbc _ hbU _
      by_contra hge
      have hpos : HullFiveGeometry.turn (P a) (P b) (P c) > 0 :=
        lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hgen a b c hab hbc))
      have h0b : (0 : Fin 5) < b := lt_of_le_of_lt (Fin.zero_le a) hab
      have hb4 : b < (4 : Fin 5) := lt_of_lt_of_le hbc (Fin.le_last c)
      obtain ⟨Qup, hQup_mem, hQup_x, hQup_y, _⟩ := hinterp a b c hab hbc
      obtain ⟨Qlo, hQlo_mem, hQlo_x, _, hQlo_y⟩ := hinterp 0 b 4 h0b hb4
      have hy_lo : Qlo.2 < (P b).2 := hQlo_y hbU
      have hy_up : (P b).2 < Qup.2 := hQup_y hpos
      have hsub1 : ({P a, P c} : Set (ℝ × ℝ)) ⊆ P '' {j | j ≠ b} := by
        rintro z (rfl | rfl)
        · exact ⟨a, ne_of_lt hab, rfl⟩
        · exact ⟨c, ne_of_gt hbc, rfl⟩
      have hsub2 : ({P 0, P 4} : Set (ℝ × ℝ)) ⊆ P '' {j | j ≠ b} := by
        rintro z (rfl | rfl)
        · exact ⟨0, ne_of_lt h0b, rfl⟩
        · exact ⟨4, ne_of_gt hb4, rfl⟩
      have hQup_in : Qup ∈ convexHull ℝ (P '' {j | j ≠ b}) := convexHull_mono hsub1 hQup_mem
      have hQlo_in : Qlo ∈ convexHull ℝ (P '' {j | j ≠ b}) := convexHull_mono hsub2 hQlo_mem
      let μ : ℝ := ((P b).2 - Qlo.2) / (Qup.2 - Qlo.2)
      have hden : 0 < Qup.2 - Qlo.2 := by linarith
      have hμ0 : 0 ≤ μ := by dsimp only [μ]; positivity
      have hμ1 : μ ≤ 1 := by dsimp only [μ]; rw [div_le_one hden]; linarith
      have hPb_eq : (1 - μ) • Qlo + μ • Qup = P b := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hQlo_x, hQup_x]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, μ]; field_simp; ring
      have hPb_in : P b ∈ convexHull ℝ (P '' {j | j ≠ b}) := by
        rw [← hPb_eq]
        exact convex_convexHull ℝ _ hQlo_in hQup_in (sub_nonneg.mpr hμ1) hμ0 (by ring)
      exact (convexIndependent_iff_not_mem_compl P).mp hcvx b hPb_in
    · intro a b c hab hbc _ hbL _
      by_contra hle
      have hneg : HullFiveGeometry.turn (P a) (P b) (P c) < 0 :=
        lt_of_le_of_ne (not_lt.mp hle) (hgen a b c hab hbc)
      have h0b : (0 : Fin 5) < b := lt_of_le_of_lt (Fin.zero_le a) hab
      have hb4 : b < (4 : Fin 5) := lt_of_lt_of_le hbc (Fin.le_last c)
      obtain ⟨Qlo, hQlo_mem, hQlo_x, _, hQlo_y⟩ := hinterp a b c hab hbc
      obtain ⟨Qup, hQup_mem, hQup_x, hQup_y, _⟩ := hinterp 0 b 4 h0b hb4
      have hy_lo : Qlo.2 < (P b).2 := hQlo_y hneg
      have hy_up : (P b).2 < Qup.2 := hQup_y hbL
      have hsub1 : ({P a, P c} : Set (ℝ × ℝ)) ⊆ P '' {j | j ≠ b} := by
        rintro z (rfl | rfl)
        · exact ⟨a, ne_of_lt hab, rfl⟩
        · exact ⟨c, ne_of_gt hbc, rfl⟩
      have hsub2 : ({P 0, P 4} : Set (ℝ × ℝ)) ⊆ P '' {j | j ≠ b} := by
        rintro z (rfl | rfl)
        · exact ⟨0, ne_of_lt h0b, rfl⟩
        · exact ⟨4, ne_of_gt hb4, rfl⟩
      have hQlo_in : Qlo ∈ convexHull ℝ (P '' {j | j ≠ b}) := convexHull_mono hsub1 hQlo_mem
      have hQup_in : Qup ∈ convexHull ℝ (P '' {j | j ≠ b}) := convexHull_mono hsub2 hQup_mem
      let μ : ℝ := ((P b).2 - Qlo.2) / (Qup.2 - Qlo.2)
      have hden : 0 < Qup.2 - Qlo.2 := by linarith
      have hμ0 : 0 ≤ μ := by dsimp only [μ]; positivity
      have hμ1 : μ ≤ 1 := by dsimp only [μ]; rw [div_le_one hden]; linarith
      have hPb_eq : (1 - μ) • Qlo + μ • Qup = P b := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hQlo_x, hQup_x]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, μ]; field_simp; ring
      have hPb_in : P b ∈ convexHull ℝ (P '' {j | j ≠ b}) := by
        rw [← hPb_eq]
        exact convex_convexHull ℝ _ hQlo_in hQup_in (sub_nonneg.mpr hμ1) hμ0 (by ring)
      exact (convexIndependent_iff_not_mem_compl P).mp hcvx b hPb_in
  · rintro ⟨hUp, hLo⟩
    refine convexIndependent_of_strict_separator P fun k => ?_
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨LinearMap.fst ℝ ℝ ℝ, fun j hne => hx (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hne))⟩
    · by_cases hk4 : k = 4
      · subst hk4
        refine ⟨-LinearMap.fst ℝ ℝ ℝ, fun j hne => by
          simp only [LinearMap.neg_apply, LinearMap.fst_apply, neg_lt_neg_iff]
          exact hx (lt_of_le_of_ne (Fin.le_last j) hne)⟩
      · have h0k : (0 : Fin 5) < k := lt_of_le_of_ne (Fin.zero_le k) (Ne.symm hk0)
        have hk4_lt : k < (4 : Fin 5) := lt_of_le_of_ne (Fin.le_last k) hk4
        have hturn_k_ne : HullFiveGeometry.turn (P 0) (P k) (P 4) ≠ 0 := hgen 0 k 4 h0k hk4_lt
        let slopeSeg : Fin 5 → Fin 5 → ℝ := fun a b => ((P b).2 - (P a).2) / ((P b).1 - (P a).1)
        rcases lt_or_gt_of_ne hturn_k_ne with hkU | hkL
        · -- k is on the upper chain
          let LeftU : Finset (Fin 5) := Finset.univ.filter (fun a => a < k ∧
            (a = 0 ∨ HullFiveGeometry.turn (P 0) (P a) (P 4) < 0))
          let RightU : Finset (Fin 5) := Finset.univ.filter (fun c => k < c ∧
            (c = 4 ∨ HullFiveGeometry.turn (P 0) (P c) (P 4) < 0))
          have hLne : LeftU.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0k, Or.inl rfl⟩⟩
          have hRne : RightU.Nonempty := ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ 4, hk4_lt, Or.inl rfl⟩⟩
          let a := LeftU.max' hLne
          let c := RightU.min' hRne
          have ha_mem := (Finset.mem_filter.mp (Finset.max'_mem LeftU hLne)).2
          have hc_mem := (Finset.mem_filter.mp (Finset.min'_mem RightU hRne)).2
          have hturn_akc : HullFiveGeometry.turn (P a) (P k) (P c) < 0 :=
            hUp a k c ha_mem.1 hc_mem.1 ha_mem.2 hkU hc_mem.2
          have hsl_lt : slopeSeg k c < slopeSeg a k :=
            (hturn_slope a k c ha_mem.1 hc_mem.1).2.mp hturn_akc
          let lam : ℝ := (slopeSeg a k + slopeSeg k c) / 2
          have hlam_lt : lam < slopeSeg a k := by dsimp only [lam]; linarith
          have hlam_gt : slopeSeg k c < lam := by dsimp only [lam]; linarith
          let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun p => lam * p.1 - p.2
              map_add' := fun u v => by simp; ring
              map_smul' := fun r u => by simp; ring }
          have hUp_sep : ∀ j : Fin 5, j ≠ k →
              (j = 0 ∨ j = 4 ∨ HullFiveGeometry.turn (P 0) (P j) (P 4) < 0) →
              L (P k) < L (P j) := by
            intro j hne hjU
            rcases lt_or_gt_of_ne hne with hjk | hkj
            · have hj_in : j ∈ LeftU := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, by
                rcases hjU with rfl | rfl | h
                · exact Or.inl rfl
                · exact absurd hjk (not_lt_of_ge (Fin.le_last k))
                · exact Or.inr h⟩
              have hja : j ≤ a := Finset.le_max' LeftU j hj_in
              have hdx_jk : 0 < (P k).1 - (P j).1 := sub_pos.mpr (hx hjk)
              have hsl_jk : lam < slopeSeg j k := by
                rcases eq_or_lt_of_le hja with rfl | hja_lt
                · exact hlam_lt
                · have ha_ne0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hja_lt)
                  have haU : HullFiveGeometry.turn (P 0) (P a) (P 4) < 0 := ha_mem.2.resolve_left ha_ne0
                  have hturn_jak : HullFiveGeometry.turn (P j) (P a) (P k) < 0 :=
                    hUp j a k hja_lt ha_mem.1 (Finset.mem_filter.mp hj_in).2.2 haU (Or.inr hkU)
                  have hsl_ja : slopeSeg a k < slopeSeg j a :=
                    (hturn_slope j a k hja_lt ha_mem.1).2.mp hturn_jak
                  have hdx1 : 0 < (P a).1 - (P j).1 := sub_pos.mpr (hx hja_lt)
                  have hdx2 : 0 < (P k).1 - (P a).1 := sub_pos.mpr (hx ha_mem.1)
                  dsimp only [slopeSeg] at hsl_ja hlam_lt ⊢
                  rw [lt_div_iff₀ hdx_jk]
                  have h1 : lam * ((P a).1 - (P j).1) < (P a).2 - (P j).2 := by
                    have : lam < ((P a).2 - (P j).2) / ((P a).1 - (P j).1) := lt_trans hlam_lt hsl_ja
                    rwa [lt_div_iff₀ hdx1] at this
                  have h2 : lam * ((P k).1 - (P a).1) < (P k).2 - (P a).2 := by
                    rwa [lt_div_iff₀ hdx2] at hlam_lt
                  linarith
              dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, slopeSeg] at hsl_jk ⊢
              rw [lt_div_iff₀ hdx_jk] at hsl_jk
              linarith
            · have hj_in : j ∈ RightU := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj, by
                rcases hjU with rfl | rfl | h
                · exact absurd hkj (not_lt_of_ge (Fin.zero_le k))
                · exact Or.inl rfl
                · exact Or.inr h⟩
              have hcj : c ≤ j := Finset.min'_le RightU j hj_in
              have hdx_kj : 0 < (P j).1 - (P k).1 := sub_pos.mpr (hx hkj)
              have hsl_kj : slopeSeg k j < lam := by
                rcases eq_or_lt_of_le hcj with rfl | hcj_lt
                · exact hlam_gt
                · have hc_ne4 : c ≠ 4 := ne_of_lt (lt_of_lt_of_le hcj_lt (Fin.le_last j))
                  have hcU : HullFiveGeometry.turn (P 0) (P c) (P 4) < 0 := hc_mem.2.resolve_left hc_ne4
                  have hturn_kcj : HullFiveGeometry.turn (P k) (P c) (P j) < 0 :=
                    hUp k c j hc_mem.1 hcj_lt (Or.inr hkU) hcU (Finset.mem_filter.mp hj_in).2.2
                  have hsl_cj : slopeSeg c j < slopeSeg k c :=
                    (hturn_slope k c j hc_mem.1 hcj_lt).2.mp hturn_kcj
                  have hdx1 : 0 < (P c).1 - (P k).1 := sub_pos.mpr (hx hc_mem.1)
                  have hdx2 : 0 < (P j).1 - (P c).1 := sub_pos.mpr (hx hcj_lt)
                  dsimp only [slopeSeg] at hsl_cj hlam_gt ⊢
                  rw [div_lt_iff₀ hdx_kj]
                  have h1 : (P c).2 - (P k).2 < lam * ((P c).1 - (P k).1) := by
                    rwa [div_lt_iff₀ hdx1] at hlam_gt
                  have h2 : (P j).2 - (P c).2 < lam * ((P j).1 - (P c).1) := by
                    have : ((P j).2 - (P c).2) / ((P j).1 - (P c).1) < lam := lt_trans hsl_cj hlam_gt
                    rwa [div_lt_iff₀ hdx2] at this
                  linarith
              dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, slopeSeg] at hsl_kj ⊢
              rw [div_lt_iff₀ hdx_kj] at hsl_kj
              linarith
          refine ⟨L, fun j hne => ?_⟩
          by_cases hj0 : j = 0
          · exact hUp_sep j hne (Or.inl hj0)
          · by_cases hj4 : j = 4
            · exact hUp_sep j hne (Or.inr (Or.inl hj4))
            · have h0j : (0 : Fin 5) < j := lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj0)
              have hj4_lt : j < (4 : Fin 5) := lt_of_le_of_ne (Fin.le_last j) hj4
              rcases lt_or_gt_of_ne (hgen 0 j 4 h0j hj4_lt) with hjU | hjL
              · exact hUp_sep j hne (Or.inr (Or.inr hjU))
              · -- j is strictly below chord P 0 P 4; interpolate Q on segment P 0 P 4 at x = (P j).1
                obtain ⟨Q, hQ_mem, hQ_x, hQ_y, _⟩ := hinterp 0 j 4 h0j hj4_lt
                have hQ_gt : (P j).2 < Q.2 := hQ_y hjL
                have hL0 : L (P k) < L (P 0) := hUp_sep 0 (Ne.symm hk0) (Or.inl rfl)
                have hL4 : L (P k) < L (P 4) := hUp_sep 4 (Ne.symm hk4) (Or.inr (Or.inl rfl))
                have hLQ : L (P k) < L Q := by
                  have hsub : convexHull ℝ ({P 0, P 4} : Set (ℝ × ℝ)) ⊆ {z | L (P k) < L z} := by
                    refine convexHull_min ?_ ?_
                    · rintro z (rfl | rfl); exact hL0; exact hL4
                    · intro z1 hz1 z2 hz2 a1 a2 ha1 ha2 hsum
                      rw [Set.mem_ofPred_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                      rw [Set.mem_ofPred_eq] at hz1 hz2
                      have h1 : 0 < a1 * (L z1 - L (P k)) + a2 * (L z2 - L (P k)) := by
                        rcases eq_or_lt_of_le ha1 with rfl | ha1p
                        · have : a2 = 1 := by linarith
                          rw [this]; linarith
                        · have hp1 : 0 < a1 * (L z1 - L (P k)) := mul_pos ha1p (sub_pos.mpr hz1)
                          have hn2 : 0 ≤ a2 * (L z2 - L (P k)) := mul_nonneg ha2 (sub_nonneg.mpr (le_of_lt hz2))
                          linarith
                      have h2 : a1 * L z1 + a2 * L z2 - L (P k) =
                          a1 * (L z1 - L (P k)) + a2 * (L z2 - L (P k)) := by
                        calc a1 * L z1 + a2 * L z2 - L (P k)
                            = a1 * L z1 + a2 * L z2 - (a1 + a2) * L (P k) := by rw [hsum, one_mul]
                          _ = a1 * (L z1 - L (P k)) + a2 * (L z2 - L (P k)) := by ring
                      linarith
                  exact hsub hQ_mem
                have hLQ_lt : L Q < L (P j) := by
                  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [hQ_x]; linarith
                exact lt_trans hLQ hLQ_lt
        · -- k is on the lower chain (symmetric)
          let LeftL : Finset (Fin 5) := Finset.univ.filter (fun a => a < k ∧
            (a = 0 ∨ 0 < HullFiveGeometry.turn (P 0) (P a) (P 4)))
          let RightL : Finset (Fin 5) := Finset.univ.filter (fun c => k < c ∧
            (c = 4 ∨ 0 < HullFiveGeometry.turn (P 0) (P c) (P 4)))
          have hLne : LeftL.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0k, Or.inl rfl⟩⟩
          have hRne : RightL.Nonempty := ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ 4, hk4_lt, Or.inl rfl⟩⟩
          let a := LeftL.max' hLne
          let c := RightL.min' hRne
          have ha_mem := (Finset.mem_filter.mp (Finset.max'_mem LeftL hLne)).2
          have hc_mem := (Finset.mem_filter.mp (Finset.min'_mem RightL hRne)).2
          have hturn_akc : 0 < HullFiveGeometry.turn (P a) (P k) (P c) :=
            hLo a k c ha_mem.1 hc_mem.1 ha_mem.2 hkL hc_mem.2
          have hsl_lt : slopeSeg a k < slopeSeg k c :=
            (hturn_slope a k c ha_mem.1 hc_mem.1).1.mp hturn_akc
          let lam : ℝ := (slopeSeg a k + slopeSeg k c) / 2
          have hlam_gt : slopeSeg a k < lam := by dsimp only [lam]; linarith
          have hlam_lt : lam < slopeSeg k c := by dsimp only [lam]; linarith
          let L : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun p => p.2 - lam * p.1
              map_add' := fun u v => by simp; ring
              map_smul' := fun r u => by simp; ring }
          have hLo_sep : ∀ j : Fin 5, j ≠ k →
              (j = 0 ∨ j = 4 ∨ 0 < HullFiveGeometry.turn (P 0) (P j) (P 4)) →
              L (P k) < L (P j) := by
            intro j hne hjL
            rcases lt_or_gt_of_ne hne with hjk | hkj
            · have hj_in : j ∈ LeftL := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, by
                rcases hjL with rfl | rfl | h
                · exact Or.inl rfl
                · exact absurd hjk (not_lt_of_ge (Fin.le_last k))
                · exact Or.inr h⟩
              have hja : j ≤ a := Finset.le_max' LeftL j hj_in
              have hdx_jk : 0 < (P k).1 - (P j).1 := sub_pos.mpr (hx hjk)
              have hsl_jk : slopeSeg j k < lam := by
                rcases eq_or_lt_of_le hja with rfl | hja_lt
                · exact hlam_gt
                · have ha_ne0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hja_lt)
                  have haL : 0 < HullFiveGeometry.turn (P 0) (P a) (P 4) := ha_mem.2.resolve_left ha_ne0
                  have hturn_jak : 0 < HullFiveGeometry.turn (P j) (P a) (P k) :=
                    hLo j a k hja_lt ha_mem.1 (Finset.mem_filter.mp hj_in).2.2 haL (Or.inr hkL)
                  have hsl_ja : slopeSeg j a < slopeSeg a k :=
                    (hturn_slope j a k hja_lt ha_mem.1).1.mp hturn_jak
                  have hdx1 : 0 < (P a).1 - (P j).1 := sub_pos.mpr (hx hja_lt)
                  have hdx2 : 0 < (P k).1 - (P a).1 := sub_pos.mpr (hx ha_mem.1)
                  dsimp only [slopeSeg] at hsl_ja hlam_gt ⊢
                  rw [div_lt_iff₀ hdx_jk]
                  have h1 : (P a).2 - (P j).2 < lam * ((P a).1 - (P j).1) := by
                    have : ((P a).2 - (P j).2) / ((P a).1 - (P j).1) < lam := lt_trans hsl_ja hlam_gt
                    rwa [div_lt_iff₀ hdx1] at this
                  have h2 : (P k).2 - (P a).2 < lam * ((P k).1 - (P a).1) := by
                    rwa [div_lt_iff₀ hdx2] at hlam_gt
                  linarith
              dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, slopeSeg] at hsl_jk ⊢
              rw [div_lt_iff₀ hdx_jk] at hsl_jk
              linarith
            · have hj_in : j ∈ RightL := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj, by
                rcases hjL with rfl | rfl | h
                · exact absurd hkj (not_lt_of_ge (Fin.zero_le k))
                · exact Or.inl rfl
                · exact Or.inr h⟩
              have hcj : c ≤ j := Finset.min'_le RightL j hj_in
              have hdx_kj : 0 < (P j).1 - (P k).1 := sub_pos.mpr (hx hkj)
              have hsl_kj : lam < slopeSeg k j := by
                rcases eq_or_lt_of_le hcj with rfl | hcj_lt
                · exact hlam_lt
                · have hc_ne4 : c ≠ 4 := ne_of_lt (lt_of_lt_of_le hcj_lt (Fin.le_last j))
                  have hcL : 0 < HullFiveGeometry.turn (P 0) (P c) (P 4) := hc_mem.2.resolve_left hc_ne4
                  have hturn_kcj : 0 < HullFiveGeometry.turn (P k) (P c) (P j) :=
                    hLo k c j hc_mem.1 hcj_lt (Or.inr hkL) hcL (Finset.mem_filter.mp hj_in).2.2
                  have hsl_cj : slopeSeg k c < slopeSeg c j :=
                    (hturn_slope k c j hc_mem.1 hcj_lt).1.mp hturn_kcj
                  have hdx1 : 0 < (P c).1 - (P k).1 := sub_pos.mpr (hx hc_mem.1)
                  have hdx2 : 0 < (P j).1 - (P c).1 := sub_pos.mpr (hx hcj_lt)
                  dsimp only [slopeSeg] at hsl_cj hlam_lt ⊢
                  rw [lt_div_iff₀ hdx_kj]
                  have h1 : lam * ((P c).1 - (P k).1) < (P c).2 - (P k).2 := by
                    rwa [lt_div_iff₀ hdx1] at hlam_lt
                  have h2 : lam * ((P j).1 - (P c).1) < (P j).2 - (P c).2 := by
                    have : lam < ((P j).2 - (P c).2) / ((P j).1 - (P c).1) := lt_trans hlam_lt hsl_cj
                    rwa [lt_div_iff₀ hdx2] at this
                  linarith
              dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, slopeSeg] at hsl_kj ⊢
              rw [lt_div_iff₀ hdx_kj] at hsl_kj
              linarith
          refine ⟨L, fun j hne => ?_⟩
          by_cases hj0 : j = 0
          · exact hLo_sep j hne (Or.inl hj0)
          · by_cases hj4 : j = 4
            · exact hLo_sep j hne (Or.inr (Or.inl hj4))
            · have h0j : (0 : Fin 5) < j := lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj0)
              have hj4_lt : j < (4 : Fin 5) := lt_of_le_of_ne (Fin.le_last j) hj4
              rcases lt_or_gt_of_ne (hgen 0 j 4 h0j hj4_lt) with hjU | hjL
              · obtain ⟨Q, hQ_mem, hQ_x, _, hQ_y⟩ := hinterp 0 j 4 h0j hj4_lt
                have hQ_lt : Q.2 < (P j).2 := hQ_y hjU
                have hL0 : L (P k) < L (P 0) := hLo_sep 0 (Ne.symm hk0) (Or.inl rfl)
                have hL4 : L (P k) < L (P 4) := hLo_sep 4 (Ne.symm hk4) (Or.inr (Or.inl rfl))
                have hLQ : L (P k) < L Q := by
                  have hsub : convexHull ℝ ({P 0, P 4} : Set (ℝ × ℝ)) ⊆ {z | L (P k) < L z} := by
                    refine convexHull_min ?_ ?_
                    · rintro z (rfl | rfl); exact hL0; exact hL4
                    · intro z1 hz1 z2 hz2 a1 a2 ha1 ha2 hsum
                      rw [Set.mem_ofPred_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                      rw [Set.mem_ofPred_eq] at hz1 hz2
                      have h1 : 0 < a1 * (L z1 - L (P k)) + a2 * (L z2 - L (P k)) := by
                        rcases eq_or_lt_of_le ha1 with rfl | ha1p
                        · have : a2 = 1 := by linarith
                          rw [this]; linarith
                        · have hp1 : 0 < a1 * (L z1 - L (P k)) := mul_pos ha1p (sub_pos.mpr hz1)
                          have hn2 : 0 ≤ a2 * (L z2 - L (P k)) := mul_nonneg ha2 (sub_nonneg.mpr (le_of_lt hz2))
                          linarith
                      have h2 : a1 * L z1 + a2 * L z2 - L (P k) =
                          a1 * (L z1 - L (P k)) + a2 * (L z2 - L (P k)) := by
                        calc a1 * L z1 + a2 * L z2 - L (P k)
                            = a1 * L z1 + a2 * L z2 - (a1 + a2) * L (P k) := by rw [hsum, one_mul]
                          _ = a1 * (L z1 - L (P k)) + a2 * (L z2 - L (P k)) := by ring
                      linarith
                  exact hsub hQ_mem
                have hLQ_lt : L Q < L (P j) := by
                  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [hQ_x]; linarith
                exact lt_trans hLQ hLQ_lt
              · exact hLo_sep j hne (Or.inr (Or.inr hjL))

-- Boolean decision engine for the 8 nontrivial subset cross-product signs of 4 slope-sorted vectors
def maskBit (i : Fin 4) : ℕ := 2 ^ i.val

def sliceMask (p : Fin 4 → Fin 4) (a b : Fin 5) : ℕ :=
  (if a.val ≤ 0 ∧ 0 < b.val then maskBit (p 0) else 0) +
  (if a.val ≤ 1 ∧ 1 < b.val then maskBit (p 1) else 0) +
  (if a.val ≤ 2 ∧ 2 < b.val then maskBit (p 2) else 0) +
  (if a.val ≤ 3 ∧ 3 < b.val then maskBit (p 3) else 0)

lemma sliceMask_eq_sum (p : Fin 4 → Fin 4) (a b : Fin 5) :
    sliceMask p a b =
    (Finset.univ.filter (fun r : Fin 4 => a.val ≤ r.val ∧ r.val < b.val)).sum (fun r => maskBit (p r)) := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  rfl

def allLtMask (mA mB : ℕ) : Bool :=
  (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      !((mA / 2 ^ i.val) % 2 == 1 && (mB / 2 ^ j.val) % 2 == 1) || decide (i.val < j.val)

def isSpecialPair (x y : ℕ) : Bool :=
  (x == 5 && y == 2) || (x == 2 && y == 5) ||
  (x == 9 && y == 2) || (x == 2 && y == 9) ||
  (x == 9 && y == 4) || (x == 4 && y == 9) ||
  (x == 10 && y == 4) || (x == 4 && y == 10) ||
  (x == 13 && y == 2) || (x == 2 && y == 13) ||
  (x == 11 && y == 4) || (x == 4 && y == 11) ||
  (x == 5 && y == 10) || (x == 10 && y == 5) ||
  (x == 9 && y == 6) || (x == 6 && y == 9)

def sLtMask (b : Fin 8 → Bool) (mA mB : ℕ) : Bool :=
  if mA == 5 && mB == 2 then b 0
  else if mA == 2 && mB == 5 then !(b 0)
  else if mA == 9 && mB == 2 then b 1
  else if mA == 2 && mB == 9 then !(b 1)
  else if mA == 9 && mB == 4 then b 2
  else if mA == 4 && mB == 9 then !(b 2)
  else if mA == 10 && mB == 4 then b 3
  else if mA == 4 && mB == 10 then !(b 3)
  else if mA == 13 && mB == 2 then b 4
  else if mA == 2 && mB == 13 then !(b 4)
  else if mA == 11 && mB == 4 then b 5
  else if mA == 4 && mB == 11 then !(b 5)
  else if mA == 5 && mB == 10 then b 6
  else if mA == 10 && mB == 5 then !(b 6)
  else if mA == 9 && mB == 6 then b 7
  else if mA == 6 && mB == 9 then !(b 7)
  else allLtMask mA mB

lemma sLtMask_of_not_special (b : Fin 8 → Bool) {x y : ℕ} (h : isSpecialPair x y = false) :
    sLtMask b x y = allLtMask x y := by
  simp only [isSpecialPair, Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
  simp [sLtMask, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

def triples5 : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4), (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

lemma mem_triples5_iff (a c d : Fin 5) : (a, c, d) ∈ triples5 ↔ a < c ∧ c < d := by
  revert a c d; decide

def isGoodPermBool (b : Fin 8 → Bool) (p : Fin 4 → Fin 4) : Bool :=
  let turnPos : Fin 5 → Fin 5 → Fin 5 → Bool := fun i j k =>
    sLtMask b (sliceMask p i j) (sliceMask p j k)
  let inU : Fin 5 → Bool := fun i => i == 0 || i == 4 || !turnPos 0 i 4
  let inL : Fin 5 → Bool := fun i => i == 0 || i == 4 || turnPos 0 i 4
  triples5.all fun t =>
    let a := t.1; let c := t.2.1; let d := t.2.2
    (!(inU a && !turnPos 0 c 4 && inU d) || !turnPos a c d) &&
    (!(inL a && turnPos 0 c 4 && inL d) || turnPos a c d)

lemma isGoodPermBool_eq_true_iff (b : Fin 8 → Bool) (p : Fin 4 → Fin 4) :
    isGoodPermBool b p = true ↔
    (∀ a c d : Fin 5, a < c → c < d →
      (a = 0 ∨ a = 4 ∨ sLtMask b (sliceMask p 0 a) (sliceMask p a 4) = false) →
      sLtMask b (sliceMask p 0 c) (sliceMask p c 4) = false →
      (d = 0 ∨ d = 4 ∨ sLtMask b (sliceMask p 0 d) (sliceMask p d 4) = false) →
      sLtMask b (sliceMask p a c) (sliceMask p c d) = false) ∧
    (∀ a c d : Fin 5, a < c → c < d →
      (a = 0 ∨ a = 4 ∨ sLtMask b (sliceMask p 0 a) (sliceMask p a 4) = true) →
      sLtMask b (sliceMask p 0 c) (sliceMask p c 4) = true →
      (d = 0 ∨ d = 4 ∨ sLtMask b (sliceMask p 0 d) (sliceMask p d 4) = true) →
      sLtMask b (sliceMask p a c) (sliceMask p c d) = true) := by
  unfold isGoodPermBool
  rw [List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun a c d hac hcd ha hc hd => ?_, fun a c d hac hcd ha hc hd => ?_⟩
    · have ht := h (a, c, d) ((mem_triples5_iff a c d).mpr ⟨hac, hcd⟩)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
        beq_eq_false_iff_ne] at ht
      rcases ht.1 with hnot | hok
      · exfalso
        cases ha_b : sLtMask b (sliceMask p 0 a) (sliceMask p a 4) <;>
        cases hd_b : sLtMask b (sliceMask p 0 d) (sliceMask p d 4) <;>
        (simp_all; try tauto)
      · exact hok
    · have ht := h (a, c, d) ((mem_triples5_iff a c d).mpr ⟨hac, hcd⟩)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
        beq_eq_false_iff_ne] at ht
      rcases ht.2 with hnot | hok
      · exfalso
        cases ha_b : sLtMask b (sliceMask p 0 a) (sliceMask p a 4) <;>
        cases hd_b : sLtMask b (sliceMask p 0 d) (sliceMask p d 4) <;>
        (simp_all; try tauto)
      · exact hok
  · rintro ⟨hU, hL⟩ ⟨a, c, d⟩ hmem
    obtain ⟨hac, hcd⟩ := (mem_triples5_iff a c d).mp hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
      beq_eq_false_iff_ne]
    constructor
    · by_cases hpre : (a = 0 ∨ a = 4 ∨ sLtMask b (sliceMask p 0 a) (sliceMask p a 4) = false) ∧
          sLtMask b (sliceMask p 0 c) (sliceMask p c 4) = false ∧
          (d = 0 ∨ d = 4 ∨ sLtMask b (sliceMask p 0 d) (sliceMask p d 4) = false)
      · exact Or.inr (hU a c d hac hcd hpre.1 hpre.2.1 hpre.2.2)
      · left
        generalize sLtMask b (sliceMask p 0 a) (sliceMask p a 4) = ba at hpre ⊢
        generalize sLtMask b (sliceMask p 0 c) (sliceMask p c 4) = bc at hpre ⊢
        generalize sLtMask b (sliceMask p 0 d) (sliceMask p d 4) = bd at hpre ⊢
        cases ba <;> cases bc <;> cases bd <;> (simp_all; try tauto)
    · by_cases hpre : (a = 0 ∨ a = 4 ∨ sLtMask b (sliceMask p 0 a) (sliceMask p a 4) = true) ∧
          sLtMask b (sliceMask p 0 c) (sliceMask p c 4) = true ∧
          (d = 0 ∨ d = 4 ∨ sLtMask b (sliceMask p 0 d) (sliceMask p d 4) = true)
      · exact Or.inr (hL a c d hac hcd hpre.1 hpre.2.1 hpre.2.2)
      · left
        generalize sLtMask b (sliceMask p 0 a) (sliceMask p a 4) = ba at hpre ⊢
        generalize sLtMask b (sliceMask p 0 c) (sliceMask p c 4) = bc at hpre ⊢
        generalize sLtMask b (sliceMask p 0 d) (sliceMask p d 4) = bd at hpre ⊢
        cases ba <;> cases bc <;> cases bd <;> (simp_all; try tauto)

def consistent8 (b : Fin 8 → Bool) : Bool :=
  (!b 4 || b 0) &&
  (!b 4 || b 1) &&
  (!b 2 || b 5) &&
  (!b 3 || b 5) &&
  (b 1 || b 2 || !b 7) &&
  (!b 1 || !b 2 || b 7) &&
  (!b 0 || b 6) &&
  (b 3 || b 6) &&
  (!b 1 || b 2) &&
  (!b 4 || b 5)

def tupleToFun (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4 :=
  fun i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2

def allPerms4Tuples : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

def countGood8 (b : Fin 8 → Bool) : ℕ :=
  (allPerms4Tuples.filter (fun t => isGoodPermBool b (tupleToFun t))).length

def mkB (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool :=
  fun i => match i with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7

lemma countGood8_eq_six_or_eight_mkB :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      let b := mkB b0 b1 b2 b3 b4 b5 b6 b7
      consistent8 b = true → countGood8 b = 6 ∨ countGood8 b = 8 := by
  decide

lemma countGood8_eq_six_or_eight (b : Fin 8 → Bool) (h : consistent8 b = true) :
    countGood8 b = 6 ∨ countGood8 b = 8 := by
  have heq : b = mkB (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) := by
    funext i; fin_cases i <;> rfl
  rw [heq] at h ⊢
  exact countGood8_eq_six_or_eight_mkB (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) h

lemma allPerms4Tuples_nodup_and_cover :
    allPerms4Tuples.Nodup ∧
    (∀ σ : Equiv.Perm (Fin 4), (σ 0, σ 1, σ 2, σ 3) ∈ allPerms4Tuples) ∧
    (∀ t ∈ allPerms4Tuples, Function.Bijective (tupleToFun t)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro σ
    have hmem : ∀ a b c d : Fin 4,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        (a, b, c, d) ∈ allPerms4Tuples := by decide
    exact hmem (σ 0) (σ 1) (σ 2) (σ 3)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  · intro t ht
    have hdist_all : allPerms4Tuples.all (fun x =>
        (x.1 != x.2.1) && (x.1 != x.2.2.1) && (x.1 != x.2.2.2) &&
        (x.2.1 != x.2.2.1) && (x.2.1 != x.2.2.2) && (x.2.2.1 != x.2.2.2)) = true := by decide
    have hdist_t := List.all_eq_true.mp hdist_all t ht
    simp only [Bool.and_eq_true, bne_iff_ne] at hdist_t
    rcases hdist_t with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
    refine Finite.injective_iff_bijective.mp ?_
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (simp only [tupleToFun] at hij
         first | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
               | exact absurd hij.symm h01 | exact absurd hij h12 | exact absurd hij h13
               | exact absurd hij.symm h02 | exact absurd hij.symm h12 | exact absurd hij h23
               | exact absurd hij.symm h03 | exact absurd hij.symm h13 | exact absurd hij.symm h23)

lemma sumMask_cross_sign {v : Fin 4 → ℝ × ℝ}
    (hx : ∀ i : Fin 4, 0 < (v i).1)
    (hcross_mono : ∀ i j : Fin 4, i < j → 0 < HullFiveGeometry.cross (v i) (v j))
    (hgen : ∀ (σ : Equiv.Perm (Fin 4)) (i j k : Fin 5), i < j → j < k →
      HullFiveGeometry.turn (HullFive.prefixPath v σ i) (HullFive.prefixPath v σ j)
        (HullFive.prefixPath v σ k) ≠ 0) :
    let b : Fin 8 → Bool :=
      ![decide (0 < HullFiveGeometry.cross (v 0 + v 2) (v 1)),
        decide (0 < HullFiveGeometry.cross (v 0 + v 3) (v 1)),
        decide (0 < HullFiveGeometry.cross (v 0 + v 3) (v 2)),
        decide (0 < HullFiveGeometry.cross (v 1 + v 3) (v 2)),
        decide (0 < HullFiveGeometry.cross (v 0 + v 2 + v 3) (v 1)),
        decide (0 < HullFiveGeometry.cross (v 0 + v 1 + v 3) (v 2)),
        decide (0 < HullFiveGeometry.cross (v 0 + v 2) (v 1 + v 3)),
        decide (0 < HullFiveGeometry.cross (v 0 + v 3) (v 1 + v 2))]
    consistent8 b = true ∧
    ∀ (σ : Equiv.Perm (Fin 4)) (a c d : Fin 5), a < c → c < d →
      (0 < HullFiveGeometry.turn (HullFive.prefixPath v σ a) (HullFive.prefixPath v σ c)
        (HullFive.prefixPath v σ d) ↔
        sLtMask b (sliceMask σ a c) (sliceMask σ c d) = true) := by
  classical
  intro b
  have hcross_add_left : ∀ p q r : ℝ × ℝ,
      HullFiveGeometry.cross (p + q) r = HullFiveGeometry.cross p r + HullFiveGeometry.cross q r := by
    intro p q r; unfold HullFiveGeometry.cross; simp; ring
  have hcross_add_right : ∀ p q r : ℝ × ℝ,
      HullFiveGeometry.cross p (q + r) = HullFiveGeometry.cross p q + HullFiveGeometry.cross p r := by
    intro p q r; unfold HullFiveGeometry.cross; simp; ring
  have hcross_skew : ∀ p q : ℝ × ℝ, HullFiveGeometry.cross p q = -HullFiveGeometry.cross q p := by
    intro p q; unfold HullFiveGeometry.cross; ring
  have hcross_trans : ∀ p q r : ℝ × ℝ, 0 < p.1 → 0 < q.1 → 0 < r.1 →
      0 < HullFiveGeometry.cross p q → 0 < HullFiveGeometry.cross q r →
      0 < HullFiveGeometry.cross p r := by
    intro p q r hp hq hr h1 h2
    unfold HullFiveGeometry.cross at h1 h2 ⊢
    have hs1 : p.2 / p.1 < q.2 / q.1 := by rw [div_lt_div_iff₀ hp hq]; linarith
    have hs2 : q.2 / q.1 < r.2 / r.1 := by rw [div_lt_div_iff₀ hq hr]; linarith
    have hs3 : p.2 / p.1 < r.2 / r.1 := lt_trans hs1 hs2
    rw [div_lt_div_iff₀ hp hr] at hs3; linarith
  have h01 : 0 < HullFiveGeometry.cross (v 0) (v 1) := hcross_mono 0 1 (by decide)
  have h02 : 0 < HullFiveGeometry.cross (v 0) (v 2) := hcross_mono 0 2 (by decide)
  have h03 : 0 < HullFiveGeometry.cross (v 0) (v 3) := hcross_mono 0 3 (by decide)
  have h12 : 0 < HullFiveGeometry.cross (v 1) (v 2) := hcross_mono 1 2 (by decide)
  have h13 : 0 < HullFiveGeometry.cross (v 1) (v 3) := hcross_mono 1 3 (by decide)
  have h23 : 0 < HullFiveGeometry.cross (v 2) (v 3) := hcross_mono 2 3 (by decide)
  have hcons : consistent8 b = true := by
    unfold consistent8
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', b,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · -- !b4 || b0
      by_cases h : 0 < HullFiveGeometry.cross (v 0 + v 2 + v 3) (v 1)
      · right; rw [hcross_add_left, hcross_skew (v 3) (v 1)] at h; linarith
      · left; exact h
    · -- !b4 || b1
      by_cases h : 0 < HullFiveGeometry.cross (v 0 + v 2 + v 3) (v 1)
      · right
        have hrew : v 0 + v 2 + v 3 = (v 0 + v 3) + v 2 := by abel
        rw [hrew, hcross_add_left, hcross_skew (v 2) (v 1)] at h; linarith
      · left; exact h
    · -- !b2 || b5
      by_cases h : 0 < HullFiveGeometry.cross (v 0 + v 3) (v 2)
      · right
        have hrew : v 0 + v 1 + v 3 = (v 0 + v 3) + v 1 := by abel
        rw [hrew, hcross_add_left]; linarith
      · left; exact h
    · -- !b3 || b5
      by_cases h : 0 < HullFiveGeometry.cross (v 1 + v 3) (v 2)
      · right
        have hrew : v 0 + v 1 + v 3 = (v 1 + v 3) + v 0 := by abel
        rw [hrew, hcross_add_left]; linarith
      · left; exact h
    · -- b1 || b2 || !b7
      by_cases h1 : 0 < HullFiveGeometry.cross (v 0 + v 3) (v 1)
      · left; left; exact h1
      · by_cases h2 : 0 < HullFiveGeometry.cross (v 0 + v 3) (v 2)
        · left; right; exact h2
        · right; rw [hcross_add_right]; linarith
    · -- !b1 || !b2 || b7
      by_cases h1 : 0 < HullFiveGeometry.cross (v 0 + v 3) (v 1)
      · by_cases h2 : 0 < HullFiveGeometry.cross (v 0 + v 3) (v 2)
        · right; rw [hcross_add_right]; linarith
        · left; right; exact h2
      · left; left; exact h1
    · -- !b0 || b6
      by_cases h : 0 < HullFiveGeometry.cross (v 0 + v 2) (v 1)
      · right; rw [hcross_add_right, hcross_add_left (v 0) (v 2) (v 3)]; linarith
      · left; exact h
    · -- b3 || b6
      by_cases h : 0 < HullFiveGeometry.cross (v 1 + v 3) (v 2)
      · left; exact h
      · right
        rw [hcross_add_left, hcross_add_right (v 0), hcross_skew (v 2) (v 1 + v 3)]; linarith
    · -- !b1 || b2
      by_cases h : 0 < HullFiveGeometry.cross (v 0 + v 3) (v 1)
      · right
        exact hcross_trans (v 0 + v 3) (v 1) (v 2) (by simp; linarith [hx 0, hx 3]) (hx 1) (hx 2) h h12
      · left; exact h
    · -- !b4 || b5
      by_cases h : 0 < HullFiveGeometry.cross (v 0 + v 2 + v 3) (v 1)
      · right
        have htot1 : HullFiveGeometry.cross (v 0 + v 1 + v 2 + v 3) (v 1) =
            HullFiveGeometry.cross (v 0 + v 2 + v 3) (v 1) := by
          unfold HullFiveGeometry.cross; simp; ring
        have htot2 : HullFiveGeometry.cross (v 0 + v 1 + v 2 + v 3) (v 2) =
            HullFiveGeometry.cross (v 0 + v 1 + v 3) (v 2) := by
          unfold HullFiveGeometry.cross; simp; ring
        rw [← htot2]
        exact hcross_trans (v 0 + v 1 + v 2 + v 3) (v 1) (v 2)
          (by simp; linarith [hx 0, hx 1, hx 2, hx 3]) (hx 1) (hx 2) (by rw [htot1]; exact h) h12
      · left; exact h
  refine ⟨hcons, fun σ a c d hac hcd => ?_⟩
  -- Express turn as cross of subset sums
  have hsub_sum : ∀ (lo hi : Fin 5), lo < hi →
      HullFive.prefixPath v σ hi - HullFive.prefixPath v σ lo =
      ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => lo.val ≤ r.val ∧ r.val < hi.val), v (σ r) := by
    intro lo hi hlt
    unfold HullFive.prefixPath
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : r.val < hi.val <;> by_cases h2 : r.val < lo.val
    · simp [h1, h2]
    · have : lo.val ≤ r.val ∧ r.val < hi.val := by omega
      simp [h1, h2, this]
    · have : lo.val < hi.val := hlt; omega
    · simp [h1, h2]
  -- Represent any Finset (Fin 4) by its 4-bit mask
  let sumByMask : ℕ → ℝ × ℝ := fun m =>
    ∑ i : Fin 4, if (m / 2 ^ i.val) % 2 = 1 then v i else 0
  have hslice_eq : ∀ (lo hi : Fin 5), lo < hi →
      HullFive.prefixPath v σ hi - HullFive.prefixPath v σ lo =
      sumByMask (sliceMask σ lo hi) := by
    intro lo hi hlt
    rw [hsub_sum lo hi hlt]
    let S := (Finset.univ.filter (fun r : Fin 4 => lo.val ≤ r.val ∧ r.val < hi.val)).image σ
    have hsum_S : ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => lo.val ≤ r.val ∧ r.val < hi.val), v (σ r) =
        ∑ i ∈ S, v i := (Finset.sum_image (fun x _ y _ h => σ.injective h)).symm
    have hmask_S : sliceMask σ lo hi = S.sum maskBit := by
      rw [sliceMask_eq_sum]
      exact (Finset.sum_image (fun x _ y _ h => σ.injective h)).symm
    rw [hsum_S, hmask_S]
    dsimp only [sumByMask]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    -- For every subset S of Fin 4 and i : Fin 4, ((S.sum maskBit) / 2^i) % 2 = 1 ↔ i ∈ S
    have hbit_iff : ∀ (S : Finset (Fin 4)) (i : Fin 4),
        ((S.sum maskBit) / 2 ^ i.val) % 2 = 1 ↔ i ∈ S := by decide
    ext i; simp [hbit_iff]
  have hturn_eq : HullFiveGeometry.turn (HullFive.prefixPath v σ a) (HullFive.prefixPath v σ c)
      (HullFive.prefixPath v σ d) =
      HullFiveGeometry.cross (sumByMask (sliceMask σ a c)) (sumByMask (sliceMask σ c d)) := by
    unfold HullFiveGeometry.turn
    rw [hslice_eq a c hac, hslice_eq c d hcd]
  have hne0 : HullFiveGeometry.cross (sumByMask (sliceMask σ a c)) (sumByMask (sliceMask σ c d)) ≠ 0 := by
    rw [← hturn_eq]; exact hgen σ a c d hac hcd
  rw [hturn_eq]
  -- Show both masks are disjoint nonempty masks in 1..15
  let mA := sliceMask σ a c
  let mB := sliceMask σ c d
  change HullFiveGeometry.cross (sumByMask mA) (sumByMask mB) ≠ 0 at hne0
  change 0 < HullFiveGeometry.cross (sumByMask mA) (sumByMask mB) ↔ sLtMask b mA mB = true
  have hdisj_masks : ∀ i : Fin 4, ¬ (((mA / 2 ^ i.val) % 2 = 1) ∧ ((mB / 2 ^ i.val) % 2 = 1)) := by
    have hbit : ∀ (S : Finset (Fin 4)) (i : Fin 4),
        ((S.sum maskBit) / 2 ^ i.val) % 2 = 1 ↔ i ∈ S := by decide
    intro i ⟨hA, hB⟩
    let SA := (Finset.univ.filter (fun r : Fin 4 => a.val ≤ r.val ∧ r.val < c.val)).image σ
    let SB := (Finset.univ.filter (fun r : Fin 4 => c.val ≤ r.val ∧ r.val < d.val)).image σ
    have hmA : mA = SA.sum maskBit := by
      dsimp only [mA]; rw [sliceMask_eq_sum]
      exact (Finset.sum_image (fun x _ y _ h => σ.injective h)).symm
    have hmB : mB = SB.sum maskBit := by
      dsimp only [mB]; rw [sliceMask_eq_sum]
      exact (Finset.sum_image (fun x _ y _ h => σ.injective h)).symm
    rw [hmA, hbit] at hA; rw [hmB, hbit] at hB
    rcases Finset.mem_image.mp hA with ⟨r1, hr1, h1⟩
    rcases Finset.mem_image.mp hB with ⟨r2, hr2, h2⟩
    have hr : r1 = r2 := σ.injective (h1.trans h2.symm)
    subst hr
    have h1' := (Finset.mem_filter.mp hr1).2
    have h2' := (Finset.mem_filter.mp hr2).2
    omega
  have hmA_pos : 0 < mA ∧ mA < 16 := by
    have h1 : ∀ (S : Finset (Fin 4)), S.Nonempty → 0 < S.sum maskBit ∧ S.sum maskBit < 16 := by decide
    let SA := (Finset.univ.filter (fun r : Fin 4 => a.val ≤ r.val ∧ r.val < c.val)).image σ
    have hmA : mA = SA.sum maskBit := by
      dsimp only [mA]; rw [sliceMask_eq_sum]
      exact (Finset.sum_image (fun x _ y _ h => σ.injective h)).symm
    rw [hmA]
    refine h1 SA ⟨σ ⟨a.val, by have := c.isLt; change a.val < c.val at hac; omega⟩,
      Finset.mem_image.mpr ⟨⟨a.val, by have := c.isLt; change a.val < c.val at hac; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hac⟩, rfl⟩⟩
  have hmB_pos : 0 < mB ∧ mB < 16 := by
    have h1 : ∀ (S : Finset (Fin 4)), S.Nonempty → 0 < S.sum maskBit ∧ S.sum maskBit < 16 := by decide
    let SB := (Finset.univ.filter (fun r : Fin 4 => c.val ≤ r.val ∧ r.val < d.val)).image σ
    have hmB : mB = SB.sum maskBit := by
      dsimp only [mB]; rw [sliceMask_eq_sum]
      exact (Finset.sum_image (fun x _ y _ h => σ.injective h)).symm
    rw [hmB]
    refine h1 SB ⟨σ ⟨c.val, by have := d.isLt; change c.val < d.val at hcd; omega⟩,
      Finset.mem_image.mpr ⟨⟨c.val, by have := d.isLt; change c.val < d.val at hcd; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hcd⟩, rfl⟩⟩
  -- Bilinear expansion of cross (sumByMask mA) (sumByMask mB)
  have hbilin : ∀ m1 m2 : ℕ,
      HullFiveGeometry.cross (sumByMask m1) (sumByMask m2) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        if (m1 / 2 ^ i.val) % 2 = 1 ∧ (m2 / 2 ^ j.val) % 2 = 1 then
          HullFiveGeometry.cross (v i) (v j) else 0 := by
    intro m1 m2
    dsimp only [sumByMask]
    unfold HullFiveGeometry.cross
    rw [Prod.fst_sum, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum,
      Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | tauto | rfl | simp
  have hall_lt : ∀ m1 m2 : ℕ, 0 < m1 → m1 < 16 → 0 < m2 → m2 < 16 →
      (∀ i j : Fin 4, (m1 / 2 ^ i.val) % 2 = 1 → (m2 / 2 ^ j.val) % 2 = 1 → i.val < j.val) →
      0 < HullFiveGeometry.cross (sumByMask m1) (sumByMask m2) := by
    intro m1 m2 h1p h1u h2p h2u hord
    rw [hbilin]
    have hex_fin : ∀ n : Fin 16, 0 < n.val → ∃ i : Fin 4, (n.val / 2 ^ i.val) % 2 = 1 := by decide
    obtain ⟨i0, hi0⟩ := hex_fin ⟨m1, h1u⟩ h1p
    obtain ⟨j0, hj0⟩ := hex_fin ⟨m2, h2u⟩ h2p
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ?_)
      ⟨i0, Finset.mem_univ i0, Finset.sum_pos' (fun j _ => ?_) ⟨j0, Finset.mem_univ j0, ?_⟩⟩
    · split_ifs with h
      · exact le_of_lt (hcross_mono i j (hord i j h.1 h.2))
      · exact le_rfl
    · split_ifs with h
      · exact le_of_lt (hcross_mono i0 j (hord i0 j h.1 h.2))
      · exact le_rfl
    · rw [if_pos ⟨hi0, hj0⟩]; exact hcross_mono i0 j0 (hord i0 j0 hi0 hj0)
  -- Check the finite classification of disjoint nonempty masks (mA, mB) in 1..15
  have hcase_or :
      (mA = 5 ∧ mB = 2) ∨ (mA = 2 ∧ mB = 5) ∨
      (mA = 9 ∧ mB = 2) ∨ (mA = 2 ∧ mB = 9) ∨
      (mA = 9 ∧ mB = 4) ∨ (mA = 4 ∧ mB = 9) ∨
      (mA = 10 ∧ mB = 4) ∨ (mA = 4 ∧ mB = 10) ∨
      (mA = 13 ∧ mB = 2) ∨ (mA = 2 ∧ mB = 13) ∨
      (mA = 11 ∧ mB = 4) ∨ (mA = 4 ∧ mB = 11) ∨
      (mA = 5 ∧ mB = 10) ∨ (mA = 10 ∧ mB = 5) ∨
      (mA = 9 ∧ mB = 6) ∨ (mA = 6 ∧ mB = 9) ∨
      (∀ i j : Fin 4, (mA / 2 ^ i.val) % 2 = 1 → (mB / 2 ^ j.val) % 2 = 1 → i.val < j.val) ∨
      (∀ i j : Fin 4, (mB / 2 ^ i.val) % 2 = 1 → (mA / 2 ^ j.val) % 2 = 1 → i.val < j.val) := by
    have hdec : ∀ x y : Fin 16, 0 < x.val → 0 < y.val →
        (∀ i : Fin 4, ¬ ((x.val / 2 ^ i.val) % 2 = 1 ∧ (y.val / 2 ^ i.val) % 2 = 1)) →
        (x.val = 5 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 5) ∨
        (x.val = 9 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 9) ∨
        (x.val = 9 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 9) ∨
        (x.val = 10 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 10) ∨
        (x.val = 13 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 13) ∨
        (x.val = 11 ∧ y.val = 4) ∨ (x.val = 4 ∧ y.val = 11) ∨
        (x.val = 5 ∧ y.val = 10) ∨ (x.val = 10 ∧ y.val = 5) ∨
        (x.val = 9 ∧ y.val = 6) ∨ (x.val = 6 ∧ y.val = 9) ∨
        (∀ i j : Fin 4, (x.val / 2 ^ i.val) % 2 = 1 → (y.val / 2 ^ j.val) % 2 = 1 → i.val < j.val) ∨
        (∀ i j : Fin 4, (y.val / 2 ^ i.val) % 2 = 1 → (x.val / 2 ^ j.val) % 2 = 1 → i.val < j.val) := by
      decide
    exact hdec ⟨mA, hmA_pos.2⟩ ⟨mB, hmB_pos.2⟩ hmA_pos.1 hmB_pos.1 hdisj_masks
  have hsum_eval :
      sumByMask 2 = v 1 ∧ sumByMask 4 = v 2 ∧ sumByMask 5 = v 0 + v 2 ∧
      sumByMask 6 = v 1 + v 2 ∧ sumByMask 9 = v 0 + v 3 ∧ sumByMask 10 = v 1 + v 3 ∧
      sumByMask 11 = v 0 + v 1 + v 3 ∧ sumByMask 13 = v 0 + v 2 + v 3 := by
    dsimp only [sumByMask]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Fin.sum_univ_four]
  rcases hcase_or with
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩ |
    hltAB | hltBA
  · rw [hA, hB, hsum_eval.2.2.1, hsum_eval.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.1, hsum_eval.2.2.1] at hne0 ⊢
    rw [hcross_skew (v 1)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · rw [hA, hB, hsum_eval.2.2.2.2.1, hsum_eval.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.1, hsum_eval.2.2.2.2.1] at hne0 ⊢
    rw [hcross_skew (v 1)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · rw [hA, hB, hsum_eval.2.2.2.2.1, hsum_eval.2.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.2.1, hsum_eval.2.2.2.2.1] at hne0 ⊢
    rw [hcross_skew (v 2)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · rw [hA, hB, hsum_eval.2.2.2.2.2.1, hsum_eval.2.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.2.1, hsum_eval.2.2.2.2.2.1] at hne0 ⊢
    rw [hcross_skew (v 2)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · rw [hA, hB, hsum_eval.2.2.2.2.2.2.2, hsum_eval.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.1, hsum_eval.2.2.2.2.2.2.2] at hne0 ⊢
    rw [hcross_skew (v 1)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · rw [hA, hB, hsum_eval.2.2.2.2.2.2.1, hsum_eval.2.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.2.1, hsum_eval.2.2.2.2.2.2.1] at hne0 ⊢
    rw [hcross_skew (v 2)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · rw [hA, hB, hsum_eval.2.2.1, hsum_eval.2.2.2.2.2.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.2.2.2.2.2.1, hsum_eval.2.2.1] at hne0 ⊢
    rw [hcross_skew (v 1 + v 3)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · rw [hA, hB, hsum_eval.2.2.2.2.1, hsum_eval.2.2.2.1]; simp [sLtMask, b]
  · rw [hA, hB, hsum_eval.2.2.2.1, hsum_eval.2.2.2.2.1] at hne0 ⊢
    rw [hcross_skew (v 1 + v 2)] at hne0 ⊢
    simp only [sLtMask, b, Nat.reduceBEq, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, Matrix.cons_val, Bool.not_eq_true',
      decide_eq_false_iff_not]
    rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> constructor <;> intro h <;> linarith
  · have hpos := hall_lt mA mB hmA_pos.1 hmA_pos.2 hmB_pos.1 hmB_pos.2 hltAB
    have hsTrue : sLtMask b mA mB = true := by
      have hcheck : ∀ x y : Fin 16,
          (∀ i j : Fin 4, (x.val / 2 ^ i.val) % 2 = 1 → (y.val / 2 ^ j.val) % 2 = 1 → i.val < j.val) →
          0 < x.val → 0 < y.val →
          isSpecialPair x.val y.val = false ∧ allLtMask x.val y.val = true := by decide
      obtain ⟨hns, hall⟩ := hcheck ⟨mA, hmA_pos.2⟩ ⟨mB, hmB_pos.2⟩ hltAB hmA_pos.1 hmB_pos.1
      rw [sLtMask_of_not_special b hns, hall]
    simp [hpos, hsTrue]
  · have hpos := hall_lt mB mA hmB_pos.1 hmB_pos.2 hmA_pos.1 hmA_pos.2 hltBA
    have hneg : HullFiveGeometry.cross (sumByMask mA) (sumByMask mB) < 0 := by
      rw [hcross_skew]; linarith
    have hsFalse : sLtMask b mA mB = false := by
      have hcheck : ∀ x y : Fin 16,
          (∀ i j : Fin 4, (y.val / 2 ^ i.val) % 2 = 1 → (x.val / 2 ^ j.val) % 2 = 1 → i.val < j.val) →
          0 < x.val → 0 < y.val →
          isSpecialPair x.val y.val = false ∧ allLtMask x.val y.val = false := by decide
      obtain ⟨hns, hall⟩ := hcheck ⟨mA, hmA_pos.2⟩ ⟨mB, hmB_pos.2⟩ hltBA hmA_pos.1 hmB_pos.1
      rw [sLtMask_of_not_special b hns, hall]
    simp [not_lt_of_gt hneg, hsFalse]

lemma clause7_hullFive (v : Fin 4 → ℝ × ℝ)
    (hx : ∀ i : Fin 4, 0 < (v i).1)
    (hgen : ∀ (σ : Equiv.Perm (Fin 4)) (i j k : Fin 5), i < j → j < k →
      HullFiveGeometry.turn (HullFive.prefixPath v σ i) (HullFive.prefixPath v σ j)
        (HullFive.prefixPath v σ k) ≠ 0) :
    (HullFive.successful v).card = 6 ∨ (HullFive.successful v).card = 8 := by
  classical
  -- Step 1: Sort v by slope s i = (v i).2 / (v i).1; reindexing preserves (successful v).card
  let sl : Fin 4 → ℝ := fun i => (v i).2 / (v i).1
  have hsl_inj : Function.Injective sl := by
    intro i j hij
    by_contra hne
    -- Build a permutation σ with σ 0 = i and σ 1 = j
    let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i
    let j' : Fin 4 := σ1.symm j
    have hj'_ne0 : j' ≠ 0 := fun h => hne (by
      have := congrArg σ1 h; simpa [j', σ1] using this.symm)
    let σ : Equiv.Perm (Fin 4) := σ1 * Equiv.swap 1 j'
    have hσ0 : σ 0 = i := by
      simp only [σ, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (Ne.symm hj'_ne0)]
      simp [σ1]
    have hσ1 : σ 1 = j := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, j', Equiv.apply_symm_apply]
    have hturn0 := hgen σ 0 1 2 (by decide) (by decide)
    have hp0 : HullFive.prefixPath v σ 0 = 0 := by simp [HullFive.prefixPath]
    have hp1 : HullFive.prefixPath v σ 1 = v i := by
      unfold HullFive.prefixPath
      rw [Fin.sum_univ_four]; simp [hσ0]
    have hp2 : HullFive.prefixPath v σ 2 = v i + v j := by
      unfold HullFive.prefixPath
      rw [Fin.sum_univ_four]; simp [hσ0, hσ1]
    rw [hp0, hp1, hp2] at hturn0
    unfold HullFiveGeometry.turn HullFiveGeometry.cross at hturn0
    simp only [sub_zero, add_sub_cancel_left] at hturn0
    dsimp only [sl] at hij
    have hmul := (div_eq_div_iff (ne_of_gt (hx i)) (ne_of_gt (hx j))).mp hij
    apply hturn0; linarith
  let τ : Equiv.Perm (Fin 4) := Tuple.sort sl
  let v' : Fin 4 → ℝ × ℝ := v ∘ τ
  have hcard_eq : (HullFive.successful v).card = (HullFive.successful v').card := by
    refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      have hcvx : ConvexIndependent ℝ (HullFive.prefixPath v σ) := by
        unfold HullFive.successful at hσ; exact (Finset.mem_filter.mp hσ).2
      have hpath : HullFive.prefixPath v' (τ⁻¹ * σ) = HullFive.prefixPath v σ := by
        funext t; unfold HullFive.prefixPath v'; simp [Equiv.Perm.mul_apply]
      unfold HullFive.successful; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hpath ▸ hcvx⟩
    · intro σ1 _ σ2 _ h; exact mul_left_cancel h
    · intro σ hσ
      have hcvx : ConvexIndependent ℝ (HullFive.prefixPath v' σ) := by
        unfold HullFive.successful at hσ; exact (Finset.mem_filter.mp hσ).2
      have hpath : HullFive.prefixPath v (τ * σ) = HullFive.prefixPath v' σ := by
        funext t; unfold HullFive.prefixPath v'; simp [Equiv.Perm.mul_apply]
      refine ⟨τ * σ, ?_, by simp⟩
      unfold HullFive.successful; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hpath ▸ hcvx⟩
  rw [hcard_eq]
  have hx' : ∀ i : Fin 4, 0 < (v' i).1 := fun i => hx (τ i)
  have hcross_mono : ∀ i j : Fin 4, i < j → 0 < HullFiveGeometry.cross (v' i) (v' j) := by
    intro i j hij
    have hle : sl (τ i) ≤ sl (τ j) := Tuple.monotone_sort sl (le_of_lt hij)
    have hne : sl (τ i) ≠ sl (τ j) := fun heq => ne_of_lt hij (τ.injective (hsl_inj heq))
    have hlt : sl (τ i) < sl (τ j) := lt_of_le_of_ne hle hne
    dsimp only [sl, v', Function.comp_apply] at hlt ⊢
    rw [div_lt_div_iff₀ (hx (τ i)) (hx (τ j))] at hlt
    unfold HullFiveGeometry.cross; linarith
  have hgen' : ∀ (σ : Equiv.Perm (Fin 4)) (i j k : Fin 5), i < j → j < k →
      HullFiveGeometry.turn (HullFive.prefixPath v' σ i) (HullFive.prefixPath v' σ j)
        (HullFive.prefixPath v' σ k) ≠ 0 := by
    intro σ i j k hij hjk
    have hpath : HullFive.prefixPath v' σ = HullFive.prefixPath v (τ * σ) := by
      funext t; unfold HullFive.prefixPath v'; simp [Equiv.Perm.mul_apply]
    rw [hpath]; exact hgen (τ * σ) i j k hij hjk
  -- Step 2: Apply boolean engine
  let b : Fin 8 → Bool :=
    ![decide (0 < HullFiveGeometry.cross (v' 0 + v' 2) (v' 1)),
      decide (0 < HullFiveGeometry.cross (v' 0 + v' 3) (v' 1)),
      decide (0 < HullFiveGeometry.cross (v' 0 + v' 3) (v' 2)),
      decide (0 < HullFiveGeometry.cross (v' 1 + v' 3) (v' 2)),
      decide (0 < HullFiveGeometry.cross (v' 0 + v' 2 + v' 3) (v' 1)),
      decide (0 < HullFiveGeometry.cross (v' 0 + v' 1 + v' 3) (v' 2)),
      decide (0 < HullFiveGeometry.cross (v' 0 + v' 2) (v' 1 + v' 3)),
      decide (0 < HullFiveGeometry.cross (v' 0 + v' 3) (v' 1 + v' 2))]
  obtain ⟨hcons, hturn_iff⟩ := sumMask_cross_sign hx' hcross_mono hgen'
  have hgood_iff : ∀ σ : Equiv.Perm (Fin 4),
      σ ∈ HullFive.successful v' ↔ isGoodPermBool b σ = true := by
    intro σ
    have hx_mono : StrictMono (fun t : Fin 5 => (HullFive.prefixPath v' σ t).1) := by
      intro t1 t2 hlt
      dsimp only
      unfold HullFive.prefixPath
      rw [Prod.fst_sum, Prod.fst_sum]
      refine Finset.sum_lt_sum (fun r _ => ?_)
        ⟨⟨t1.val, by have := t2.isLt; change t1.val < t2.val at hlt; omega⟩, Finset.mem_univ _, ?_⟩
      · by_cases h1 : r.val < t1.val
        · have h2 : r.val < t2.val := lt_trans h1 hlt
          simp [h1, h2]
        · by_cases h2 : r.val < t2.val
          · simp only [h1, h2, ↓reduceIte, Prod.fst_zero]; exact le_of_lt (hx' (σ r))
          · simp [h1, h2]
      · have h1 : ¬ t1.val < t1.val := lt_irrefl _
        have hlt' : t1.val < t2.val := hlt
        simp only [h1, hlt', ↓reduceIte, Prod.fst_zero]
        exact hx' (σ ⟨t1.val, by have := t2.isLt; change t1.val < t2.val at hlt; omega⟩)
    unfold HullFive.successful
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [convexIndependent_five_iff hx_mono (hgen' σ), isGoodPermBool_eq_true_iff]
    have hneg_iff : ∀ a c d : Fin 5, a < c → c < d →
        (HullFiveGeometry.turn (HullFive.prefixPath v' σ a) (HullFive.prefixPath v' σ c)
          (HullFive.prefixPath v' σ d) < 0 ↔
          sLtMask b (sliceMask σ a c) (sliceMask σ c d) = false) := by
      intro a c d hac hcd
      have hne := hgen' σ a c d hac hcd
      have ht := hturn_iff σ a c d hac hcd
      cases hval : sLtMask b (sliceMask σ a c) (sliceMask σ c d)
      · rw [hval] at ht
        simp only [Bool.false_eq_true, iff_false] at ht
        simp only [iff_true]
        exact lt_of_le_of_ne (not_lt.mp ht) hne
      · rw [hval] at ht
        simp only [iff_true] at ht
        simp only [Bool.true_eq_false, iff_false]
        linarith
    have h04_neg : ∀ i : Fin 5, i ≠ 0 → i ≠ 4 →
        (HullFiveGeometry.turn (HullFive.prefixPath v' σ 0) (HullFive.prefixPath v' σ i)
          (HullFive.prefixPath v' σ 4) < 0 ↔
          sLtMask b (sliceMask σ 0 i) (sliceMask σ i 4) = false) := fun i hi0 hi4 =>
      hneg_iff 0 i 4 (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi0))
        (lt_of_le_of_ne (Fin.le_last i) hi4)
    have h04_pos : ∀ i : Fin 5, i ≠ 0 → i ≠ 4 →
        (0 < HullFiveGeometry.turn (HullFive.prefixPath v' σ 0) (HullFive.prefixPath v' σ i)
          (HullFive.prefixPath v' σ 4) ↔
          sLtMask b (sliceMask σ 0 i) (sliceMask σ i 4) = true) := fun i hi0 hi4 =>
      hturn_iff σ 0 i 4 (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi0))
        (lt_of_le_of_ne (Fin.le_last i) hi4)
    constructor
    · rintro ⟨hU, hL⟩
      refine ⟨fun a c d hac hcd ha hc hd => ?_, fun a c d hac hcd ha hc hd => ?_⟩
      · have hc0 : c ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hac)
        have hc4 : c ≠ 4 := ne_of_lt (lt_of_lt_of_le hcd (Fin.le_last d))
        have ha' : a = 0 ∨ HullFiveGeometry.turn (HullFive.prefixPath v' σ 0)
            (HullFive.prefixPath v' σ a) (HullFive.prefixPath v' σ 4) < 0 := by
          rcases ha with rfl | rfl | ha'
          · exact Or.inl rfl
          · exact absurd hac (not_lt_of_ge (Fin.le_last c))
          · by_cases ha0 : a = 0
            · exact Or.inl ha0
            · exact Or.inr ((h04_neg a ha0 (ne_of_lt (lt_trans hac (lt_of_lt_of_le hcd (Fin.le_last d))))).mpr ha')
        have hd' : d = 4 ∨ HullFiveGeometry.turn (HullFive.prefixPath v' σ 0)
            (HullFive.prefixPath v' σ d) (HullFive.prefixPath v' σ 4) < 0 := by
          rcases hd with rfl | rfl | hd'
          · exact absurd hcd (not_lt_of_ge (Fin.zero_le c))
          · exact Or.inl rfl
          · by_cases hd4 : d = 4
            · exact Or.inl hd4
            · exact Or.inr ((h04_neg d (ne_of_gt (lt_trans (lt_of_le_of_lt (Fin.zero_le a) hac) hcd)) hd4).mpr hd')
        exact (hneg_iff a c d hac hcd).mp (hU a c d hac hcd ha' ((h04_neg c hc0 hc4).mpr hc) hd')
      · have hc0 : c ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hac)
        have hc4 : c ≠ 4 := ne_of_lt (lt_of_lt_of_le hcd (Fin.le_last d))
        have ha' : a = 0 ∨ 0 < HullFiveGeometry.turn (HullFive.prefixPath v' σ 0)
            (HullFive.prefixPath v' σ a) (HullFive.prefixPath v' σ 4) := by
          rcases ha with rfl | rfl | ha'
          · exact Or.inl rfl
          · exact absurd hac (not_lt_of_ge (Fin.le_last c))
          · by_cases ha0 : a = 0
            · exact Or.inl ha0
            · exact Or.inr ((h04_pos a ha0 (ne_of_lt (lt_trans hac (lt_of_lt_of_le hcd (Fin.le_last d))))).mpr ha')
        have hd' : d = 4 ∨ 0 < HullFiveGeometry.turn (HullFive.prefixPath v' σ 0)
            (HullFive.prefixPath v' σ d) (HullFive.prefixPath v' σ 4) := by
          rcases hd with rfl | rfl | hd'
          · exact absurd hcd (not_lt_of_ge (Fin.zero_le c))
          · exact Or.inl rfl
          · by_cases hd4 : d = 4
            · exact Or.inl hd4
            · exact Or.inr ((h04_pos d (ne_of_gt (lt_trans (lt_of_le_of_lt (Fin.zero_le a) hac) hcd)) hd4).mpr hd')
        exact (hturn_iff σ a c d hac hcd).mp (hL a c d hac hcd ha' ((h04_pos c hc0 hc4).mpr hc) hd')
    · rintro ⟨hU, hL⟩
      refine ⟨fun a c d hac hcd ha hc hd => ?_, fun a c d hac hcd ha hc hd => ?_⟩
      · have hc0 : c ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hac)
        have hc4 : c ≠ 4 := ne_of_lt (lt_of_lt_of_le hcd (Fin.le_last d))
        have ha' : a = 0 ∨ a = 4 ∨ sLtMask b (sliceMask σ 0 a) (sliceMask σ a 4) = false := by
          rcases ha with rfl | ha'
          · exact Or.inl rfl
          · by_cases ha0 : a = 0
            · exact Or.inl ha0
            · exact Or.inr (Or.inr ((h04_neg a ha0 (ne_of_lt (lt_trans hac (lt_of_lt_of_le hcd (Fin.le_last d))))).mp ha'))
        have hd' : d = 0 ∨ d = 4 ∨ sLtMask b (sliceMask σ 0 d) (sliceMask σ d 4) = false := by
          rcases hd with rfl | hd'
          · exact Or.inr (Or.inl rfl)
          · by_cases hd4 : d = 4
            · exact Or.inr (Or.inl hd4)
            · exact Or.inr (Or.inr ((h04_neg d (ne_of_gt (lt_trans (lt_of_le_of_lt (Fin.zero_le a) hac) hcd)) hd4).mp hd'))
        exact (hneg_iff a c d hac hcd).mpr (hU a c d hac hcd ha' ((h04_neg c hc0 hc4).mp hc) hd')
      · have hc0 : c ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hac)
        have hc4 : c ≠ 4 := ne_of_lt (lt_of_lt_of_le hcd (Fin.le_last d))
        have ha' : a = 0 ∨ a = 4 ∨ sLtMask b (sliceMask σ 0 a) (sliceMask σ a 4) = true := by
          rcases ha with rfl | ha'
          · exact Or.inl rfl
          · by_cases ha0 : a = 0
            · exact Or.inl ha0
            · exact Or.inr (Or.inr ((h04_pos a ha0 (ne_of_lt (lt_trans hac (lt_of_lt_of_le hcd (Fin.le_last d))))).mp ha'))
        have hd' : d = 0 ∨ d = 4 ∨ sLtMask b (sliceMask σ 0 d) (sliceMask σ d 4) = true := by
          rcases hd with rfl | hd'
          · exact Or.inr (Or.inl rfl)
          · by_cases hd4 : d = 4
            · exact Or.inr (Or.inl hd4)
            · exact Or.inr (Or.inr ((h04_pos d (ne_of_gt (lt_trans (lt_of_le_of_lt (Fin.zero_le a) hac) hcd)) hd4).mp hd'))
        exact (hturn_iff σ a c d hac hcd).mpr (hL a c d hac hcd ha' ((h04_pos c hc0 hc4).mp hc) hd')
  -- Identify (HullFive.successful v').card with countGood8 b
  have hcard_count : (HullFive.successful v').card = countGood8 b := by
    have ⟨hnodup, hcov, hbij⟩ := allPerms4Tuples_nodup_and_cover
    unfold countGood8
    rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
    refine Finset.card_bij (fun σ _ => (σ 0, σ 1, σ 2, σ 3)) ?_ ?_ ?_
    · intro σ hσ
      rw [List.mem_toFinset, List.mem_filter]
      have htf : tupleToFun (σ 0, σ 1, σ 2, σ 3) = ⇑σ := by
        funext i; fin_cases i <;> rfl
      exact ⟨hcov σ, by rw [htf]; exact (hgood_iff σ).mp hσ⟩
    · intro σ1 _ σ2 _ h
      ext i
      have h0 : σ1 0 = σ2 0 := congrArg Prod.fst h
      have h1 : σ1 1 = σ2 1 := congrArg (fun t => t.2.1) h
      have h2 : σ1 2 = σ2 2 := congrArg (fun t => t.2.2.1) h
      have h3 : σ1 3 = σ2 3 := congrArg (fun t => t.2.2.2) h
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
      · exact congrArg Fin.val h2
      · exact congrArg Fin.val h3
    · intro t ht
      rw [List.mem_toFinset, List.mem_filter] at ht
      let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (tupleToFun t) (hbij t ht.1)
      have hσ_eq : ⇑σ = tupleToFun t := rfl
      refine ⟨σ, (hgood_iff σ).mpr (by rw [hσ_eq]; exact ht.2), ?_⟩
      rcases t with ⟨a, b', c, d⟩
      rfl
  rw [hcard_count]
  exact countGood8_eq_six_or_eight b hcons

lemma clause8_asymptotic
    (hvaltr : ∀ᶠ m : ℕ in atTop, volume.real (HullPlanarRate.iidEvent m) =
      ((((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2) :
    Tendsto (fun m : ℕ => Real.log (probability m 2).toReal /
      (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))) atTop (𝓝 (-1)) := by
  have hlog_div : Tendsto (fun m : ℕ => (m : ℝ) * Real.log (m : ℝ) /
      (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun m => by simp [Nat.cast_add, Nat.cast_one]
      have hrew : (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) =
          fun m : ℕ => 1 - 1 / ((m : ℝ) + 1) := by
        funext m; have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        field_simp; ring
      rw [hrew]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have h2 : Tendsto (fun m : ℕ => Real.log (m : ℝ) / Real.log ((m : ℝ) + 1)) atTop (𝓝 1) := by
      -- 0 ≤ log(m+1) - log(m) = log(1 + 1/m) ≤ 1/m, and log(m+1) → ∞
      have hdiff : Tendsto (fun m : ℕ => (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) /
          Real.log ((m : ℝ) + 1)) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat 1)
        · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
          have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : 1 < m + 1)
          have hlog_pos : 0 < Real.log ((m : ℝ) + 1) := Real.log_pos hm1
          have hle : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
            Real.log_le_log (by positivity) (by linarith)
          exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hlog_pos)
        · filter_upwards [Filter.eventually_ge_atTop 3] with m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm1 : Real.exp 1 ≤ (m : ℝ) + 1 := by
            have := Real.exp_one_lt_d9
            have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          have hlog_ge1 : 1 ≤ Real.log ((m : ℝ) + 1) := by
            have h := Real.log_le_log (Real.exp_pos 1) hm1
            rwa [Real.log_exp] at h
          have hsub_le : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
            rw [← Real.log_div (by positivity) (ne_of_gt hm_pos)]
            have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((m : ℝ) + 1) / (m : ℝ))
            have heq : ((m : ℝ) + 1) / (m : ℝ) - 1 = 1 / (m : ℝ) := by field_simp; ring
            linarith
          calc (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) / Real.log ((m : ℝ) + 1)
              ≤ (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) / 1 :=
                div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.log_le_log hm_pos (by linarith)))
                  one_pos hlog_ge1
            _ = Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := div_one _
            _ ≤ 1 / (m : ℝ) := hsub_le
      have hrew : ∀ᶠ m : ℕ in atTop,
          Real.log (m : ℝ) / Real.log ((m : ℝ) + 1) =
          1 - (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) / Real.log ((m : ℝ) + 1) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with m hm
        have hlog_ne : Real.log ((m : ℝ) + 1) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1)))
        field_simp; ring
      exact Filter.Tendsto.congr' (hrew.mono fun _ h => h.symm)
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff)
    have hprod := h1.mul h2
    simp only [mul_one] at hprod
    exact hprod.congr fun m => by rw [div_mul_div_comm]
  have hlin_zero : ∀ C : ℝ,
      Tendsto (fun m : ℕ => C * (m : ℝ) / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))) atTop (𝓝 0) := by
    intro C
    have hlog_top : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    have hinv_log : Tendsto (fun m : ℕ => C / Real.log ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + 1)) * (C / Real.log ((m : ℝ) + 1)))
        atTop (𝓝 0) := by
      have hrat : Tendsto (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
            fun m => by simp [Nat.cast_add, Nat.cast_one]
        have hrew : (fun m : ℕ => (m : ℝ) / ((m : ℝ) + 1)) =
            fun m : ℕ => 1 - 1 / ((m : ℝ) + 1) := by
          funext m
          have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          field_simp; ring
        rw [hrew]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      simpa using hrat.mul hinv_log
    exact h1.congr fun m => by rw [div_mul_div_comm, mul_comm (m : ℝ) C]
  have hconst_zero : ∀ C : ℝ,
      Tendsto (fun m : ℕ => C / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))) atTop (𝓝 0) := by
    intro C
    have hden : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds).atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds))
    exact tendsto_const_nhds.div_atTop hden
  -- Lower bound sequence: (log 2 - m log m) / ((m+1) log(m+1)) → -1
  let lo : ℕ → ℝ := fun m => (Real.log 2 - (m : ℝ) * Real.log (m : ℝ)) /
    (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))
  have hlo_lim : Tendsto lo atTop (𝓝 (-1)) := by
    have hrew : lo = fun m : ℕ => Real.log 2 / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) -
        (m : ℝ) * Real.log (m : ℝ) / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) := by
      funext m; dsimp only [lo]; ring
    rw [hrew]
    simpa using (hconst_zero (Real.log 2)).sub hlog_div
  -- Upper bound sequence: (m * log(16 * exp 3) - m log m) / ((m+1) log(m+1)) → -1
  let hi : ℕ → ℝ := fun m =>
    ((m : ℝ) * Real.log (16 * Real.exp 3) - (m : ℝ) * Real.log (m : ℝ)) /
      (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))
  have hhi_lim : Tendsto hi atTop (𝓝 (-1)) := by
    have hrew : hi = fun m : ℕ =>
        Real.log (16 * Real.exp 3) * (m : ℝ) / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) -
        (m : ℝ) * Real.log (m : ℝ) / (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) := by
      funext m; dsimp only [hi]; ring
    rw [hrew]
    simpa using (hlin_zero (Real.log (16 * Real.exp 3))).sub hlog_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hden_pos : 0 < ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1)))
    have hprob_lb : 2 / (m.factorial : ℝ) ≤ (probability m 2).toReal := clause5_lower m hm
    have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hprob_ge : 2 / (m : ℝ) ^ m ≤ (probability m 2).toReal :=
      le_trans (div_le_div_of_nonneg_left (by norm_num) hfac_pos hfac_le) hprob_lb
    have hlog_ge : Real.log 2 - (m : ℝ) * Real.log (m : ℝ) ≤ Real.log (probability m 2).toReal := by
      have h1 := Real.log_le_log (by positivity) hprob_ge
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow] at h1
      exact h1
    exact div_le_div_of_nonneg_right hlog_ge (le_of_lt hden_pos)
  · filter_upwards [Filter.eventually_ge_atTop 2, hvaltr] with m hm hvm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hden_pos : 0 < ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1)))
    have hprob_pos : 0 < (probability m 2).toReal :=
      lt_of_lt_of_le (by have := Nat.factorial_pos m; positivity) (clause5_lower m hm)
    have hprob_ub : (probability m 2).toReal ≤ HullPlanarRate.valtrUpper m :=
      clause6_valtr_upper m (by omega) hvm
    -- Elementary bounds: choose(2(m-1), m-1) ≤ 4^m and (m / e)^m ≤ m!
    have hch_le : (((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
      have hnat : (2 * (m - 1)).choose (m - 1) ≤ 4 ^ m := by
        calc (2 * (m - 1)).choose (m - 1) ≤ 2 ^ (2 * (m - 1)) := Nat.choose_le_two_pow _ _
          _ = 4 ^ (m - 1) := by rw [pow_mul]; norm_num
          _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m 1)
      exact_mod_cast hnat
    have hfac_ge : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
      have hexp := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      rw [div_le_iff₀ hfac_pos] at hexp
      rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m), ← Real.exp_nat_mul, mul_one]
      linarith
    have hval_le : HullPlanarRate.valtrUpper m ≤ (16 * Real.exp 3) ^ m / (m : ℝ) ^ m := by
      unfold HullPlanarRate.valtrUpper
      have hnum : (m : ℝ) ^ (2 * m) * (((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) ^ 2 ≤
          (m : ℝ) ^ (2 * m) * ((4 : ℝ) ^ m) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hch_le 2) (by positivity)
      have hden_ge : (((m : ℝ) / Real.exp 1) ^ m) ^ 3 ≤ (m.factorial : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hfac_ge 3
      have hdiv1 := div_le_div₀ (by positivity) hnum (by positivity) hden_ge
      have hsimp : (m : ℝ) ^ (2 * m) * ((4 : ℝ) ^ m) ^ 2 / (((m : ℝ) / Real.exp 1) ^ m) ^ 3 =
          (16 * Real.exp 3) ^ m / (m : ℝ) ^ m := by
        have h4 : ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have he3 : (Real.exp 1 ^ m) ^ 3 = (Real.exp 3) ^ m := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
        have hm2 : (m : ℝ) ^ (2 * m) = ((m : ℝ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
        have hm3 : (((m : ℝ) / Real.exp 1) ^ m) ^ 3 = ((m : ℝ) ^ m) ^ 3 / (Real.exp 3) ^ m := by
          rw [div_pow, div_pow, he3]
        rw [h4, hm2, hm3, mul_pow, div_div_eq_mul_div]
        have hm_ne : (m : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      exact hsimp ▸ hdiv1
    have hlog_le : Real.log (probability m 2).toReal ≤
        (m : ℝ) * Real.log (16 * Real.exp 3) - (m : ℝ) * Real.log (m : ℝ) := by
      have h1 := Real.log_le_log hprob_pos (le_trans hprob_ub hval_le)
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
      exact h1
    exact div_le_div_of_nonneg_right hlog_le (le_of_lt hden_pos)

theorem main_proof :
    (∀ m d, HullOriginal.probability m d =
      ⨆ j : ℕ, (HullCubes.inner {x : Input m d | Good x} j).card *
        (ENNReal.ofReal (1 / (2 ^ j : ℝ))) ^ (m * d)) ∧
    (∀ m d K : ℕ, 0 < m → 0 < d → 0 < K →
      |(HullOriginal.probability m d).toReal -
        (HullGridLaw.gridPoints K {x : Input m d | Good x}).card / (K : ℝ) ^ (m * d)| ≤
        HullGridBound.error m (min d m) K) ∧
    (∀ m d : ℕ, 0 < m → 0 < d →
      Tendsto (fun K : ℕ => (HullGridLaw.gridPoints K {x : Input m d | Good x}).card / (K : ℝ) ^ (m * d))
        atTop (𝓝 (HullOriginal.probability m d).toReal)) ∧
    (∀ m d, m ≤ d → HullOriginal.probability m d = 1) ∧
    (∀ m, 2 ≤ m → 2 / (m.factorial : ℝ) ≤ (HullOriginal.probability m 2).toReal) ∧
    (∀ m, 0 < m → volume.real (HullPlanarRate.iidEvent m) =
      ((((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2 →
      (HullOriginal.probability m 2).toReal ≤ HullPlanarRate.valtrUpper m) ∧
    (∀ v : Fin 4 → ℝ × ℝ, (∀ i, 0 < (v i).1) →
      (∀ (σ : Equiv.Perm (Fin 4)) (i j k : Fin 5), i < j → j < k →
        HullFiveGeometry.turn (HullFive.prefixPath v σ i) (HullFive.prefixPath v σ j)
          (HullFive.prefixPath v σ k) ≠ 0) →
      (HullFive.successful v).card = 6 ∨ (HullFive.successful v).card = 8) ∧
    ((∀ᶠ m : ℕ in atTop, volume.real (HullPlanarRate.iidEvent m) =
      ((((2 * (m - 1)).choose (m - 1) : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2) →
      Tendsto (fun m : ℕ => Real.log (HullOriginal.probability m 2).toReal /
        (((m : ℝ) + 1) * Real.log ((m : ℝ) + 1))) atTop (𝓝 (-1))) :=
  ⟨clause1_dyadic, clause2_grid_error, clause3_grid_tendsto, clause4_le_dim_eq_one,
   clause5_lower, clause6_valtr_upper, clause7_hullFive, clause8_asymptotic⟩

end OMA.P_mo_366424

theorem OMA.solution : type_of% @OMA.S_mo_366424.main :=
  OMA.P_mo_366424.main_proof
