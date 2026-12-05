import OMAStatements.S_mo_475241
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
namespace VariableExponent
open Real
/-- The modular cost of the input on each piece of the pasted test function. -/
theorem modular_cost {p r v a b : ℝ} (hp : 1 < p) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 < b)
    (hbad : r ^ (p-1) ≤ a * (v/b)) :
    r ^ p ≤ a * ((v/b) ^ (p/(p-1))) := by
  let q := p / (p-1)
  have hd : 0 < p-1 := by linarith
  have hq : 1 ≤ q := (le_div_iff₀ hd).mpr (by linarith)
  have hpq : (p-1)*q = p := by dsimp [q]; field_simp
  calc
    r ^ p = (r ^ (p-1)) ^ q := by rw [← Real.rpow_mul hr, hpq]
    _ ≤ (a*(v/b))^q := Real.rpow_le_rpow (Real.rpow_nonneg hr _) hbad (by linarith)
    _ = a^q * (v/b)^q := Real.mul_rpow ha (div_nonneg hv hb.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one ha ha' hq)
      (Real.rpow_nonneg (div_nonneg hv hb.le) _)

/-- A common bound at all rational arguments extends to all real arguments,
on each fiber where the Carathéodory continuity hypothesis holds. -/
theorem bound_of_rational {f : ℝ → ℝ} (hf : Continuous f) {g c s : ℝ} (hs : 0 < s)
    (h : ∀ r : ℚ, |f r| ≤ g + c * |(r : ℝ)| ^ s) :
    ∀ t : ℝ, |f t| ≤ g + c * |t| ^ s := by
  have hc : Continuous (fun t : ℝ => g + c * |t| ^ s) :=
    continuous_const.add (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hs.le)))
  intro t
  apply closure_minimal (s := Set.range ((↑) : ℚ → ℝ)) _
    (isClosed_le hf.abs hc) (Rat.denseRange_cast t)
  rintro _ ⟨r,rfl⟩
  exact h r
end VariableExponent

namespace VariableExponent
open MeasureTheory Set
open scoped ENNReal

/-- Cut a finite atomless weight at a prescribed mass. The measurable
embedding avoids choosing a projection adapted to the particular weight. -/
theorem slice_mass {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {a : ℝ≥0∞} (ha : a < μ univ) :
    ∃ D : Set X, MeasurableSet D ∧ μ D = a := by
  obtain ⟨f,hf⟩ := exists_measurableEmbedding_real X
  let ν := μ.map f
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have : NullSingletonClass ν := ⟨fun r => by
    change μ.map f {r} = 0
    rw [Measure.map_apply hf.measurable (measurableSet_singleton _)]
    by_cases hr : r ∈ range f
    · obtain ⟨x,rfl⟩ := hr
      have hx : f ⁻¹' {f x} = {x} := by ext y; simp [hf.injective.eq_iff]
      rw [hx, measure_singleton]
    · have : f ⁻¹' {r} = ∅ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hr ⟨x,h⟩
      simp [this]⟩
  have νuniv : ν univ = μ univ := by simp [ν, Measure.map_apply hf.measurable]
  have mono : Monotone (fun i : ℕ => Metric.ball (0:ℝ) (i:ℝ)) :=
    fun _ _ h => Metric.ball_subset_ball (by exact_mod_cast h)
  have hab : a < ⨆ i : ℕ, ν (Metric.ball (0:ℝ) (i:ℝ)) := by
    rw [← mono.measure_iUnion, Metric.iUnion_ball_nat, νuniv]
    exact ha
  obtain ⟨m,hm⟩ := lt_iSup_iff.mp hab
  let l : ℝ := -(m:ℝ)
  let r : ℝ := m
  have lr : l ≤ r := by dsimp [l,r]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let F (t : ℝ) := ∫ _ in Ioc l t, (1:ℝ) ∂ν
  have cont : ContinuousOn F (Icc l r) :=
    intervalIntegral.continuousOn_primitive (integrable_const (1:ℝ)).integrableOn
  have lower : F l ≤ a.toReal := by simp [F, ENNReal.toReal_nonneg]
  have sub : Metric.ball (0:ℝ) (m:ℝ) ⊆ Ioc l r := by
    rw [Real.ball_eq_Ioo]
    simpa [l,r] using (Ioo_subset_Ioc_self : Ioo (-(m:ℝ)) m ⊆ Ioc (-(m:ℝ)) m)
  have val (t : ℝ) : F t = ν.real (Ioc l t) := by simp [F, measureReal_def]
  have upper : a.toReal ≤ F r := by
    rw [val]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hm.le.trans (measure_mono sub))
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc lr cont ⟨lower,upper⟩
  refine ⟨f ⁻¹' Ioc l t, hf.measurable measurableSet_Ioc, ?_⟩
  rw [← Measure.map_apply hf.measurable measurableSet_Ioc]
  change ν (Ioc l t) = a
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ha.trans_le le_top).ne).mp
  exact (val t).symm.trans ht
end VariableExponent

namespace VariableExponent
open MeasureTheory Set
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
variable {w : ℕ → X → ℝ≥0∞}

/-- Reserve one measurable test region without exhausting the weights required by
future tests. Monotonicity of the weights avoids a Baire category argument. -/
theorem reserve_region (hm : ∀ j, Measurable (w j)) (hw : Antitone w)
    {E : Set X} (hE : MeasurableSet E) (hinf : ∀ j, ∫⁻ x in E, w j x ∂μ = ∞)
    (j : ℕ) : ∃ U ⊆ E, MeasurableSet U ∧ 1 < ∫⁻ x in U, w j x ∂μ ∧
      ∀ i, ∫⁻ x in E \ U, w i x ∂μ = ∞ := by
  classical
  let T := E ∩ ⋂ l, {x | w l x = ∞}
  have mT : MeasurableSet T := hE.inter (MeasurableSet.iInter fun l => measurableSet_eq_fun (hm l) measurable_const)
  have heavy {s : Set X} (ms : MeasurableSet s) (hs : s ⊆ T) (pos : μ s ≠ 0) (i : ℕ) :
      ∫⁻ x in s, w i x ∂μ = ∞ := by
    have eq : ∀ x ∈ s, w i x = ∞ := fun x hx => mem_iInter.mp (hs hx).2 i
    rw [setLIntegral_congr_fun ms eq, setLIntegral_const, ENNReal.top_mul pos]
  by_cases pos : μ T ≠ 0
  · obtain ⟨D,mD,hD⟩ := slice_mass (μ.restrict T) (a := μ T/2)
      (by simpa using ENNReal.half_lt_self pos (measure_ne_top _ _))
    rw [Measure.restrict_apply mD] at hD
    let U := D ∩ T
    have mU : MeasurableSet U := mD.inter mT
    have sub : U ⊆ T := inter_subset_right
    have posU : μ U ≠ 0 := hD.trans_ne (ENNReal.half_pos pos).ne'
    have rem : μ (T \ U) ≠ 0 := by
      rw [measure_sdiff sub mU.nullMeasurableSet (measure_ne_top _ _)]
      apply ne_of_gt (tsub_pos_of_lt _)
      exact hD.trans_lt (ENNReal.half_lt_self pos (measure_ne_top _ _))
    refine ⟨U,sub.trans inter_subset_left,mU,by rw [heavy mU sub posU]; exact ENNReal.one_lt_top,?_⟩
    intro i
    apply top_unique
    rw [← heavy (mT.diff mU) sdiff_subset rem i]
    exact lintegral_mono_set (sdiff_subset_sdiff_left inter_subset_left)
  · let A (l : ℕ) := E ∩ {x | w l x ≤ l}
    have ma (l) : MeasurableSet (A l) := hE.inter (measurableSet_le (hm l) measurable_const)
    have inc : Monotone A := fun i l h x hx =>
      ⟨hx.1,((hw h x).trans hx.2).trans (by exact_mod_cast h)⟩
    have cover : E ⊆ (⋃ l, A l) ∪ T := by
      intro x hx
      by_cases ht : x ∈ T
      · exact Or.inr ht
      · have ex : ∃ i, w i x ≠ ∞ := by
          by_contra! h
          exact ht ⟨hx,mem_iInter.mpr h⟩
        obtain ⟨i,hi⟩ := ex
        obtain ⟨l,hl⟩ := ENNReal.exists_nat_gt hi
        exact Or.inl (mem_iUnion.mpr ⟨max i l, hx, ((hw (le_max_left i l) x).trans hl.le).trans
          (by exact_mod_cast le_max_right i l)⟩)
    have huge : (∫⁻ x in ⋃ l, A l, w j x ∂μ) = ∞ := by
      have h := (lintegral_mono_set (μ := μ) (f := w j) cover).trans (lintegral_union_le _ _ _)
      rw [hinf,Measure.restrict_eq_zero.mpr (not_ne_iff.mp pos), lintegral_zero_measure, add_zero] at h
      exact top_unique h
    rw [setLIntegral_iUnion_of_directed _ inc.directed_le] at huge
    obtain ⟨l,hl⟩ := lt_iSup_iff.mp (huge ▸ ENNReal.one_lt_top : 1 < ⨆ l, ∫⁻ x in A l, w j x ∂μ)
    refine ⟨A l,inter_subset_left,ma l,hl,?_⟩
    intro i
    let k := max i l
    have finite : (∫⁻ x in A l, w k x ∂μ) ≠ ∞ := by
      apply ne_of_lt
      apply lt_of_le_of_lt (setLIntegral_mono' (ma l) (g := fun _ => (l:ℝ≥0∞))
        (fun x hx => (hw (le_max_right i l) x).trans hx.2))
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (by simp) (measure_ne_top _ _).lt_top
    have h := lintegral_union_le (μ := μ) (w k) (E \ A l) (A l)
    rw [sdiff_union_of_subset (show A l ⊆ E from inter_subset_left), hinf] at h
    have eq := (ENNReal.add_eq_top.mp (top_unique h)).resolve_right finite
    apply top_unique
    rw [← eq]
    exact lintegral_mono (hw (le_max_left i l))
end VariableExponent

namespace VariableExponent
open MeasureTheory Set
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]

theorem disjoint_regions {w : ℕ → X → ℝ≥0∞} (hm : ∀ j, Measurable (w j))
    (hw : Antitone w) (hinf : ∀ j, ∫⁻ x, w j x ∂μ = ∞) :
    ∃ U : ℕ → Set X, (∀ j, MeasurableSet (U j)) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      ∀ j, 1 < ∫⁻ x in U j, w j x ∂μ := by
  classical
  let R := {E : Set X // MeasurableSet E ∧ ∀ j, ∫⁻ x in E, w j x ∂μ = ∞}
  have h (n : ℕ) (E : R) := reserve_region μ hm hw E.property.1 E.property.2 n
  choose piece sub m mass rem using h
  let res : ℕ → R := Nat.rec ⟨univ,MeasurableSet.univ, by simpa using hinf⟩
    (fun n e => ⟨e.val \ piece n e, e.property.1.diff (m n e), rem n e⟩)
  have anti : Antitone (fun n => (res n).val) :=
    antitone_nat_of_succ_le fun _ => sdiff_subset
  refine ⟨fun n => piece n (res n),fun n => m n _,?_,fun n => mass n _⟩
  apply Pairwise.of_lt
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact (anti (Nat.succ_le_of_lt hij) (sub j _ hx')).2 hx

/-- A measurable maximizing selector for the first n+1 tests. -/
private noncomputable def best (v : ℕ → X → ℝ≥0∞) : ℕ → X → ℕ
  | 0 => fun _ => 0
  | n+1 => fun x => if v (best v n x) x < v (n+1) x then n+1 else best v n x

omit [StandardBorelSpace X] in
private theorem eval_measurable {Y : Type*} [MeasurableSpace Y] {v : ℕ → X → Y}
    (hv : ∀ r, Measurable (v r)) {g : X → ℕ} (hg : Measurable g) :
    Measurable (fun x => v (g x) x) :=
  (measurable_from_prod_countable_left (f := fun p : X × ℕ => v p.2 p.1) hv).comp
    (measurable_id.prodMk hg)

private theorem best_measurable {v : ℕ → X → ℝ≥0∞} (hv : ∀ r, Measurable (v r))
    (n : ℕ) : Measurable (best v n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.ite (measurableSet_lt (eval_measurable hv ih) (hv _)) ih

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem best_le {v : ℕ → X → ℝ≥0∞} (n : ℕ) (x : X) :
    ∀ r ≤ n, v r x ≤ v (best v n x) x := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    intro r hr
    unfold best
    split_ifs with h
    · rcases Nat.eq_or_lt_of_le hr with rfl | h'
      · rfl
      · exact (ih r (by omega)).trans h.le
    · rcases Nat.eq_or_lt_of_le hr with rfl | h'
      · exact le_of_not_gt h
      · exact ih r (by omega)

omit [MeasurableSpace X] [StandardBorelSpace X] in
private theorem best_mono (v : ℕ → X → ℝ≥0∞) :
    Monotone (fun n x => v (best v n x) x) := by
  apply monotone_nat_of_le_succ
  intro n x
  change v (best v n x) x ≤ v (if _ then _ else best v n x) x
  split_ifs with h
  · exact h.le
  · rfl

/-- Choose a measurable rational index, restrict to a bounded weight, and
slice to a unit of mass where the selected test has strictly positive weight. -/
theorem select_unit {v : ℕ → X → ℝ≥0∞} (hv : ∀ r, Measurable (v r))
    (finite : ∀ r x, v r x ≠ ∞) {U : Set X} (hu : MeasurableSet U)
    (large : 1 < ∫⁻ x in U, ⨆ r, v r x ∂μ) :
    ∃ (g : X → ℕ) (D : Set X), Measurable g ∧ MeasurableSet D ∧ D ⊆ U ∧
      (∀ x ∈ D, 0 < v (g x) x) ∧ (∫⁻ x in D, v (g x) x ∂μ) = 1 := by
  classical
  have eq (x : X) : (⨆ n, v n x) = ⨆ n, v (best v n x) x := by
    apply le_antisymm (iSup_le (fun n => (best_le n x n le_rfl).trans (le_iSup (fun l => v (best v l x) x) n)))
    exact iSup_le fun n => le_iSup (fun r => v r x) (best v n x)
  simp_rw [eq] at large
  rw [lintegral_iSup (fun n => eval_measurable hv (best_measurable hv n)) (best_mono v)] at large
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp large
  let g := best v n
  let z := fun x => v (g x) x
  have mg : Measurable g := best_measurable hv n
  have mz : Measurable z := eval_measurable hv mg
  let S (m : ℕ) := U ∩ {x | z x ≤ m}
  have ms (m) : MeasurableSet (S m) := hu.inter (measurableSet_le mz measurable_const)
  have inc : Monotone S := fun a b h x hx => ⟨hx.1,le_trans (show z x ≤ (a:ℝ≥0∞) from hx.2) (by exact_mod_cast h : (a:ℝ≥0∞) ≤ (b:ℝ≥0∞))⟩
  have cover : (⋃ m, S m) = U := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt (finite (g x) x)
    exact mem_iUnion.mpr ⟨m,hx,hm.le⟩
  change 1 < ∫⁻ x in U, z x ∂μ at hn
  rw [← cover, setLIntegral_iUnion_of_directed _ inc.directed_le] at hn
  obtain ⟨m,hm⟩ := lt_iSup_iff.mp hn
  let ν := (μ.restrict (S m)).withDensity z
  have val : ν univ = ∫⁻ x in S m, z x ∂μ := by
    simp [ν,withDensity_apply]
  have : IsFiniteMeasure ν := ⟨by
    rw [val]
    apply lt_of_le_of_lt (setLIntegral_mono' (ms m) (g := fun _ => (m:ℝ≥0∞)) (fun x hx => hx.2))
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (by simp) (measure_ne_top _ _).lt_top⟩
  have : NullSingletonClass ν := by dsimp [ν]; infer_instance
  obtain ⟨D,md,hD⟩ := slice_mass ν (a := 1) (val ▸ hm)
  let B := D ∩ S m
  have mb : MeasurableSet B := md.inter (ms m)
  have vb : ∫⁻ x in B, z x ∂μ = 1 := by
    simpa [ν,B,withDensity_apply _ md, Measure.restrict_restrict md] using hD
  let J := B ∩ {x | 0 < z x}
  have mj : MeasurableSet J := mb.inter (measurableSet_lt measurable_const mz)
  refine ⟨g,J,mg,mj,fun x hx => hx.1.2.1,fun x hx => hx.2,?_⟩
  change ∫⁻ x in J, z x ∂μ = 1
  have dead : (∫⁻ x in B \ J, z x ∂μ) = 0 := by
    rw [setLIntegral_congr_fun (mb.diff mj) (g := fun _ => 0) (fun x hx =>
      nonpos_iff_eq_zero.mp (le_of_not_gt fun h => hx.2 ⟨hx.1,h⟩))]
    simp
  rw [← vb, ← sdiff_union_of_subset (show J ⊆ B from inter_subset_left),
    lintegral_union mj disjoint_sdiff_left,dead,zero_add]
end VariableExponent

namespace VariableExponent
open MeasureTheory Set
open scoped ENNReal
/-- If every measurable input of finite cost has finite output at some scale,
the pointwise supremum of the bad tests is integrable at some scale. -/
theorem finite_envelope {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (cost : ℕ → X → ℝ≥0∞) (v : ℕ → ℕ → X → ℝ≥0∞)
    (hv : ∀ j i, Measurable (v j i)) (fin : ∀ j i x, v j i x ≠ ∞)
    (dec : Antitone v) (i₀ : ℕ) (zero : ∀ x, cost i₀ x = 0)
    (cheap : ∀ j i x, 0 < v j i x → cost i x ≤ (2⁻¹:ℝ≥0∞)^j * v j i x)
    (maps : ∀ g : X → ℕ, Measurable g → (∫⁻ x, cost (g x) x ∂μ) < ∞ →
      ∃ m, (∫⁻ x, v m (g x) x ∂μ) < ∞) :
    ∃ j, (∫⁻ x, ⨆ i, v j i x ∂μ) < ∞ := by
  classical
  by_contra! bad
  let w (j : ℕ) (x : X) := ⨆ i, v j i x
  have wm (j) : Measurable (w j) := Measurable.iSup (hv j)
  have decreasing : Antitone w := fun _ _ h x => iSup_mono fun i => dec h i x
  obtain ⟨U,mU,dis,large⟩ := disjoint_regions μ wm decreasing (fun j => top_unique (bad j))
  choose g D mg md sub positive mass using
    fun j => select_unit μ (hv j) (fin j) (mU j) (large j)
  have dd : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun i j hij => (dis hij).mono (sub i) (sub j)
  obtain ⟨u,mu,agrees⟩ := exists_measurable_piecewise D md g mg
    (fun i j hij x hx => False.elim (Set.disjoint_left.mp (dd hij) hx.1 hx.2))
  let S := ⋃ j, D j
  have ms : MeasurableSet S := MeasurableSet.iUnion md
  let u' := S.piecewise u (fun _ => i₀)
  have mu' : Measurable u' := mu.piecewise ms measurable_const
  have matchD (j x) (hx : x ∈ D j) : u' x = g j x := by
    change S.piecewise u _ x = _
    rw [Set.piecewise_eq_of_mem S _ _ (show x ∈ S from mem_iUnion.mpr ⟨j,hx⟩)]
    exact agrees j hx
  have bound (j) : (∫⁻ x in D j, cost (u' x) x ∂μ) ≤ (2⁻¹:ℝ≥0∞)^j := by
    calc
      _ ≤ ∫⁻ x in D j, (2⁻¹:ℝ≥0∞)^j * v j (g j x) x ∂μ := by
        apply setLIntegral_mono' (md j)
        intro x hx
        rw [matchD j x hx]
        exact cheap j _ x (positive j x hx)
      _ = _ := by rw [lintegral_const_mul _ (eval_measurable (hv j) (mg j)), mass, mul_one]
  have input : (∫⁻ x, cost (u' x) x ∂μ) < ∞ := by
    rw [← lintegral_add_compl _ ms]
    have hzero : (∫⁻ x in Sᶜ, cost (u' x) x ∂μ) = 0 := by
      rw [setLIntegral_congr_fun ms.compl (g := fun _ => 0) (fun x hx => by
        change cost (S.piecewise u _ x) x = 0
        rw [Set.piecewise_eq_of_notMem S _ _ hx, zero])]
      simp
    rw [hzero,add_zero]
    change (∫⁻ x in ⋃ j, D j, cost (u' x) x ∂μ) < ∞
    rw [lintegral_iUnion md dd]
    exact (ENNReal.tsum_le_tsum bound).trans_lt (by simp)
  obtain ⟨m,out⟩ := maps u' mu' input
  have one (a : ℕ) : (1 : ℝ≥0∞) ≤ ∫⁻ x in D (m+a), v m (u' x) x ∂μ := by
    rw [← mass (m+a)]
    apply setLIntegral_mono' (md _)
    intro x hx
    rw [matchD _ x hx]
    exact dec (Nat.le_add_right _ _) _ x
  let R (a : ℕ) := D (m+a)
  have disR : Pairwise (fun a b => Disjoint (R a) (R b)) :=
    fun _ _ h => dd (fun he => h (Nat.add_left_cancel he))
  have htop := ENNReal.tsum_le_tsum one
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at htop
  have hbound := @lintegral_mono_set X _ μ (⋃ a, R a) univ (fun x => v m (u' x) x) (subset_univ _)
  rw [lintegral_iUnion (fun a => md (m+a)) disR, Measure.restrict_univ] at hbound
  exact (not_le_of_gt out) (htop.trans hbound)
end VariableExponent

namespace VariableExponent
open MeasureTheory Set
open scoped ENNReal
private def scale (j : ℕ) : ℝ := (j:ℝ)+1
private def slope (j : ℕ) : ℝ := scale j * 2^j
private theorem scale_pos (j) : 0 < scale j := by unfold scale; positivity
private theorem scale_mono : Monotone scale := fun _ _ h => by dsimp [scale]; exact_mod_cast (Nat.succ_le_succ h)
private theorem slope_mono : Monotone slope := fun _ _ h =>
  mul_le_mul (scale_mono h) (pow_le_pow_right₀ (by norm_num) h) (by positivity) (scale_pos _).le

/-- The scores discard the rational tests already controlled by the slope. -/
private noncomputable def score {X : Type*} (P : X → ℝ) (F : ℕ → X → ℝ) (r : ℕ → ℝ)
    (j i : ℕ) (x : X) : ℝ≥0∞ :=
  if slope j * |r i| ^ (P x-1) < |F i x| then
    ENNReal.ofReal ((|F i x| / scale j) ^ (P x / (P x-1))) else 0

private theorem score_decreasing {X : Type*} (P : X → ℝ) (hP : ∀ x, 1 < P x)
    (F : ℕ → X → ℝ) (r : ℕ → ℝ) : Antitone (score P F r) := by
  intro j l h i x
  dsimp only [score]
  split_ifs with hl hj hj
  · apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (scale_pos _).le)
      (div_le_div_of_nonneg_left (abs_nonneg _) (scale_pos _) (scale_mono h))
      (div_nonneg (by linarith [hP x]) (by linarith [hP x]))
  · exact False.elim (hj ((mul_le_mul_of_nonneg_right (slope_mono h)
      (Real.rpow_nonneg (abs_nonneg _) _)).trans_lt hl))
  · exact bot_le
  · rfl

private theorem score_measurable {X : Type*} [MeasurableSpace X] {P : X → ℝ}
    (mP : Measurable P) {F : ℕ → X → ℝ} (mF : ∀ i, Measurable (F i))
    (r : ℕ → ℝ) (j i : ℕ) : Measurable (score P F r j i) := by
  unfold score
  apply Measurable.ite (measurableSet_lt
    (measurable_const.mul (Measurable.pow measurable_const (mP.sub measurable_const))) (continuous_abs.measurable.comp (mF i)))
  · exact (((continuous_abs.measurable.comp (mF i)).div measurable_const).pow (mP.div (mP.sub measurable_const))).ennreal_ofReal
  · exact measurable_const

private theorem score_cheap {X : Type*} {P : X → ℝ} (hP : ∀ x, 1 < P x)
    (F : ℕ → X → ℝ) (r : ℕ → ℝ) (j i : ℕ) (x : X) (h : 0 < score P F r j i x) :
    ENNReal.ofReal (|r i| ^ P x) ≤ (2⁻¹:ℝ≥0∞)^j * score P F r j i x := by
  unfold score at h ⊢
  split_ifs at h ⊢ with bad
  · have he : |r i|^(P x-1) ≤ (2⁻¹:ℝ)^j * (|F i x|/scale j) := by
      rw [inv_pow, ← div_eq_inv_mul, div_div, le_div_iff₀ (mul_pos (scale_pos j) (by positivity))]
      simpa [slope, mul_comm, mul_assoc, mul_left_comm] using bad.le
    have hh := modular_cost (hP x) (abs_nonneg (r i)) (abs_nonneg (F i x))
      (a := (2⁻¹:ℝ)^j) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (scale_pos j) he
    convert ENNReal.ofReal_le_ofReal hh using 1
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · exact False.elim (lt_irrefl _ h)
end VariableExponent

namespace VariableExponent
open MeasureTheory Set OMA.S_mo_475241
open scoped ENNReal

theorem mapping_growth (n : ℕ) (hn : 0 < n) (Ω : Set (V n)) (bounded : Bornology.IsBounded Ω)
    (p : V n → ℝ) (f : V n → ℝ → ℝ) (μ := volume.restrict Ω)
    (hμ : μ = volume.restrict Ω := by rfl)
    (mp : AEMeasurable p μ) (hp : ∀ᵐ x ∂μ, 1 < p x)
    (cont : ∀ᵐ x ∂μ, Continuous (f x)) (mf : ∀ t, AEMeasurable (fun x => f x t) μ)
    (maps : ∀ u, belongs μ p u → belongs μ (fun x => p x/(p x-1)) (fun x => f x (u x))) :
    ∃ g : V n → ℝ, belongs μ (fun x => p x/(p x-1)) g ∧ ∃ c : ℝ, 0 ≤ c ∧
      ∀ᵐ x ∂μ, ∀ t : ℝ, |f x t| ≤ g x + c * |t| ^ (p x-1) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have : IsFiniteMeasure μ := hμ ▸ isFiniteMeasure_restrict.mpr bounded.measure_lt_top.ne
  have : NullSingletonClass μ := by rw [hμ]; infer_instance
  obtain ⟨rat,surj⟩ := exists_surjective_nat ℚ
  let r (i : ℕ) : ℝ := rat i
  obtain ⟨i₀,hi₀⟩ := surj 0
  have rz : r i₀ = 0 := by simp [r,hi₀]
  let P (x : V n) := if 1 < mp.mk p x then mp.mk p x else 2
  have mP : Measurable P := mp.measurable_mk.ite (measurableSet_lt measurable_const mp.measurable_mk) measurable_const
  have good (x) : 1 < P x := by dsimp [P]; split_ifs <;> first | assumption | norm_num
  have ep : ∀ᵐ x ∂μ, p x = P x := by
    filter_upwards [hp,mp.ae_eq_mk] with x hx he
    simp [P,← he,hx]
  let F (i : ℕ) := (mf (r i)).mk (fun x => f x (r i))
  have mF (i) : Measurable (F i) := (mf _).measurable_mk
  have ef : ∀ᵐ x ∂μ, ∀ i, f x (r i) = F i x := ae_all_iff.mpr (fun i => (mf _).ae_eq_mk)
  let q (x) := P x / (P x-1)
  have mq : Measurable q := mP.div (mP.sub measurable_const)
  have qpos (x) : 0 < q x := div_pos (by linarith [good x]) (by linarith [good x])
  let v := score P F r
  let cost (i : ℕ) (x : V n) := ENNReal.ofReal (|r i| ^ P x)
  have mfv := score_measurable mP mF r
  have finite (j i x) : v j i x ≠ ∞ := by
    dsimp [v, score]; split_ifs <;> simp
  have transfer (a : V n → ℕ) (ma : Measurable a) (ha : (∫⁻ x, cost (a x) x ∂μ) < ∞) :
      ∃ m, (∫⁻ x, v m (a x) x ∂μ) < ∞ := by
    have input : belongs μ p (fun x => r (a x)) := by
      refine ⟨((measurable_of_countable r).comp ma).aemeasurable,1,zero_lt_one,?_⟩
      refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ha
      filter_upwards [ep] with x hx
      simp [cost,hx]
    obtain ⟨_,b,hb,output⟩ := maps _ input
    obtain ⟨m,hm⟩ := exists_nat_ge b
    refine ⟨m,lt_of_le_of_lt (lintegral_mono_ae ?_) output⟩
    filter_upwards [ep,ef] with x ex efx
    dsimp only [v,score]
    split_ifs
    · rw [ex,efx]
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (div_nonneg (abs_nonneg _) (scale_pos _).le) _ (qpos x).le
      exact div_le_div_of_nonneg_left (abs_nonneg _) hb (by dsimp [scale]; linarith)
    · exact bot_le
  obtain ⟨j,integral⟩ := finite_envelope μ cost v mfv finite (score_decreasing P good F r)
    i₀ (fun x => by simp [cost,rz,Real.zero_rpow (by linarith [good x] : P x ≠ 0)])
    (score_cheap good F r) transfer
  let w (x : V n) := ⨆ i, v j i x
  have mw : Measurable w := Measurable.iSup (mfv j)
  have wf : ∀ᵐ x ∂μ, w x < ∞ := ae_lt_top mw integral.ne
  let g (x) := scale j * (w x).toReal ^ (q x)⁻¹
  have mg : Measurable g := measurable_const.mul (mw.ennreal_toReal.pow mq.inv)
  have gpos (x) : 0 ≤ g x := mul_nonneg (scale_pos _).le (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  refine ⟨g, ⟨mg.aemeasurable,scale j,scale_pos j,?_⟩,slope j,
    mul_nonneg (scale_pos j).le (by positivity),?_⟩
  · apply lt_of_eq_of_lt (lintegral_congr_ae _) integral
    filter_upwards [ep,wf] with x hx hfin
    rw [hx, abs_of_nonneg (gpos x)]
    change ENNReal.ofReal ((scale j * (w x).toReal ^ (q x)⁻¹ / scale j) ^ q x) = w x
    rw [mul_div_cancel_left₀ _ (scale_pos _).ne',Real.rpow_inv_rpow ENNReal.toReal_nonneg (qpos _).ne',
      ENNReal.ofReal_toReal hfin.ne]
  · filter_upwards [ep,ef,cont,wf] with x ex efx cx hfin
    rw [ex]
    apply bound_of_rational cx (by linarith [good x])
    intro t
    obtain ⟨i,rfl⟩ := surj t
    change |f x (r i)| ≤ _
    rw [efx]
    by_cases h : slope j * |r i| ^ (P x-1) < |F i x|
    · have hvw : v j i x ≤ w x := le_iSup (fun l => v j l x) i
      change (if _ then _ else _) ≤ w x at hvw
      rw [if_pos h, ENNReal.ofReal_le_iff_le_toReal hfin.ne] at hvw
      have root := (Real.le_rpow_inv_iff_of_pos (div_nonneg (abs_nonneg _) (scale_pos _).le)
        ENNReal.toReal_nonneg (qpos x)).mpr hvw
      have below : |F i x| ≤ g x := by
        simpa [g,mul_comm] using (div_le_iff₀ (scale_pos _)).mp root
      exact below.trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (scale_pos _).le (by positivity)) (Real.rpow_nonneg (abs_nonneg _) _)))
    · exact (le_of_not_gt h).trans (le_add_of_nonneg_left (gpos x))
end VariableExponent

theorem OMA.solution : type_of% @OMA.S_mo_475241.main := by
  intro n hn Ω _ bounded _ p f
  dsimp only
  intro mp hp _ cont mf maps
  exact VariableExponent.mapping_growth n hn Ω bounded p f _ rfl mp hp cont mf maps
