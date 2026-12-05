import OMAStatements.S_mo_301494
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.ULift
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Tactic.Abel

open Filter MeasureTheory Set
open scoped Topology

namespace OMA.S_mo_301494

private abbrev CantorIndex := ℕ → Bool

private def prefixBits (n : ℕ) (t : CantorIndex) : Fin n → Bool :=
  fun k => t k

private theorem prefix_mono {m n : ℕ} (hmn : m ≤ n) {s t : CantorIndex}
    (h : prefixBits n s = prefixBits n t) : prefixBits m s = prefixBits m t := by
  funext k
  exact congrFun h (Fin.castLE hmn k)

/- A function in the counterexample has finite range and is constant on a
sufficiently small punctured cylinder about each point. -/
private def puncturedConstant (f : CantorIndex → ℝ) : Prop :=
  ∀ t, ∃ n a, ∀ s, prefixBits n s = prefixBits n t → s ≠ t → f s = a

private def space : Submodule ℝ (CantorIndex → ℝ) where
  carrier := {f | (range f).Finite ∧ puncturedConstant f}
  zero_mem' := ⟨finite_range_const, fun _ => ⟨0, 0, fun _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro f g ⟨hf, hfp⟩ ⟨hg, hgp⟩
    constructor
    · refine ((hf.prod hg).image (fun p : ℝ × ℝ => p.1 + p.2)).subset ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨(f t, g t), ⟨mem_range_self t, mem_range_self t⟩, rfl⟩
    · intro t
      obtain ⟨m, a, ha⟩ := hfp t
      obtain ⟨n, b, hb⟩ := hgp t
      refine ⟨max m n, a + b, fun s hs hst => ?_⟩
      change f s + g s = a + b
      rw [ha s (prefix_mono (le_max_left _ _) hs) hst,
        hb s (prefix_mono (le_max_right _ _) hs) hst]
  smul_mem' := by
    rintro c f ⟨hf, hfp⟩
    constructor
    · refine (hf.image (fun a => c * a)).subset ?_
      rintro _ ⟨t, rfl⟩
      exact ⟨f t, mem_range_self t, rfl⟩
    · intro t
      obtain ⟨n, a, ha⟩ := hfp t
      refine ⟨n, c * a, fun s hs hst => ?_⟩
      change c * f s = c * a
      rw [ha s hs hst]

private abbrev X := ↥space

local instance : CoeFun X (fun _ => CantorIndex → ℝ) := ⟨fun f => f.val⟩

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private theorem finite_values (f : X) : (range fun t => f t).Finite :=
  f.property.1

private theorem continuous_eval (t : CantorIndex) : Continuous (fun f : X => f t) :=
  (continuous_apply t).comp continuous_subtype_val

private def extend (n : ℕ) (a : (Fin n → Bool) → ℝ) : X :=
  ⟨fun t => a (prefixBits n t), (finite_range a).subset (range_comp_subset_range _ _),
    fun t => ⟨n, a (prefixBits n t), fun _ hs _ => congrArg a hs⟩⟩

private theorem continuous_extend (n : ℕ) : Continuous (extend n) :=
  (continuous_pi fun t => continuous_apply (prefixBits n t)).subtype_mk _

/- The representative of a prefix at level n has its last true bit at n.
A fixed point can therefore be a representative at at most one level. -/
private def representative (n : ℕ) (p : Fin n → Bool) : CantorIndex :=
  fun k => if h : k < n then p ⟨k, h⟩ else decide (k = n)

private theorem prefix_representative (n : ℕ) (p : Fin n → Bool) :
    prefixBits n (representative n p) = p := by
  funext k
  simp [prefixBits, representative, k.isLt]

private theorem eventually_representative_ne (t : CantorIndex) :
    ∀ᶠ n in atTop, representative n (prefixBits n t) ≠ t := by
  by_cases h : ∃ m, representative m (prefixBits m t) = t
  · obtain ⟨m, hm⟩ := h
    filter_upwards [eventually_gt_atTop m] with n hn he
    have heq := congrFun (he.trans hm.symm) n
    simp [representative, Nat.not_lt_of_ge hn.le, hn.ne'] at heq
  · exact Eventually.of_forall fun n he => h ⟨n, he⟩

private def cylinder (n : ℕ) (p : Fin n → Bool) : Set CantorIndex :=
  {t | prefixBits n t = p}

private def cellValues (n : ℕ) (p : Fin n → Bool) (f : X) : Set ℝ :=
  (fun t => f t) '' cylinder n p

private theorem finite_cellValues (n : ℕ) (p : Fin n → Bool) (f : X) :
    (cellValues n p f).Finite :=
  (finite_values f).subset (image_subset_range _ _)

private theorem nonempty_cellValues (n : ℕ) (p : Fin n → Bool) (f : X) :
    (cellValues n p f).Nonempty :=
  ⟨f (representative n p), representative n p, prefix_representative n p, rfl⟩

private theorem measurable_sup (n : ℕ) (p : Fin n → Bool) :
    Measurable (fun f : X => sSup (cellValues n p f)) := by
  apply measurable_of_Ioi
  intro a
  have h :
      (fun f : X => sSup (cellValues n p f)) ⁻¹' Ioi a =
        ⋃ t : cylinder n p, (fun f : X => f t) ⁻¹' Ioi a := by
    ext f
    change (a < sSup (cellValues n p f)) ↔ _
    rw [lt_csSup_iff (finite_cellValues n p f).bddAbove (nonempty_cellValues n p f)]
    simp [cellValues]
  rw [h]
  exact (isOpen_iUnion fun t : cylinder n p =>
    isOpen_Ioi.preimage (continuous_eval t)).measurableSet

private theorem measurable_inf (n : ℕ) (p : Fin n → Bool) :
    Measurable (fun f : X => sInf (cellValues n p f)) := by
  apply measurable_of_Iio
  intro a
  have h :
      (fun f : X => sInf (cellValues n p f)) ⁻¹' Iio a =
        ⋃ t : cylinder n p, (fun f : X => f t) ⁻¹' Iio a := by
    ext f
    change (sInf (cellValues n p f) < a) ↔ _
    rw [csInf_lt_iff (finite_cellValues n p f).bddBelow (nonempty_cellValues n p f)]
    simp [cellValues]
  rw [h]
  exact (isOpen_iUnion fun t : cylinder n p =>
    isOpen_Iio.preimage (continuous_eval t)).measurableSet

/- Eventually a cylinder about t gives just the value at t and the
constant value on the punctured cylinder. The representative gives
the latter value. -/
private noncomputable def recover (n : ℕ) (p : Fin n → Bool) (f : X) : ℝ :=
  sSup (cellValues n p f) + sInf (cellValues n p f) - f (representative n p)

private theorem measurable_recover (n : ℕ) (p : Fin n → Bool) :
    Measurable (recover n p) :=
  ((measurable_sup n p).add (measurable_inf n p)).sub
    (continuous_eval (representative n p)).measurable

private theorem eventually_recover (f : X) (t : CantorIndex) :
    ∀ᶠ n in atTop, recover n (prefixBits n t) f = f t := by
  obtain ⟨m, a, ha⟩ := f.property.2 t
  filter_upwards [eventually_ge_atTop m, eventually_representative_ne t] with n hn hrep
  have hval : f (representative n (prefixBits n t)) = a :=
    ha _ (prefix_mono hn (prefix_representative n (prefixBits n t))) hrep
  have hcell : cellValues n (prefixBits n t) f = {f t, f (representative n (prefixBits n t))} := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      by_cases hs' : s = t
      · simp [hs']
      · exact mem_insert_of_mem _ (mem_singleton_iff.mpr
          ((ha s (prefix_mono hn hs) hs').trans hval.symm))
    · intro hy
      rcases mem_insert_iff.mp hy with rfl | hy
      · exact ⟨t, rfl, rfl⟩
      · rw [mem_singleton_iff] at hy
        exact ⟨representative n (prefixBits n t), prefix_representative n _, hy.symm⟩
  rw [recover, hcell, csSup_pair, csInf_pair]
  rcases le_total (f t) (f (representative n (prefixBits n t))) with h | h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h]
    abel
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h, add_sub_cancel_right]

private noncomputable def quantize (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id univ 0 (mem_univ _) n

private theorem tendsto_quantize (a : ℝ) :
    Tendsto (fun n => quantize n a) atTop (𝓝 a) :=
  SimpleFunc.tendsto_approxOn measurable_id (mem_univ (0 : ℝ))
    (x := a) (by simp)

private noncomputable def coefficients (n : ℕ) (f : X) (p : Fin n → Bool) : ℝ :=
  quantize n (recover n p f)

private noncomputable def approx (n : ℕ) (f : X) : X :=
  extend n (coefficients n f)

private theorem finite_approx (n : ℕ) : (range (approx n)).Finite := by
  have hf : (range (quantize n : ℝ → ℝ)).Finite := (quantize n).finite_range
  let : Finite (range (quantize n : ℝ → ℝ)) := hf.to_subtype
  let g (a : (Fin n → Bool) → range (quantize n : ℝ → ℝ)) : X :=
    extend n (fun p => a p)
  apply (finite_range g).subset
  rintro _ ⟨f, rfl⟩
  exact ⟨fun p => ⟨coefficients n f p, mem_range_self (recover n p f)⟩, rfl⟩

private theorem measurable_approx (n : ℕ) : Measurable (approx n) :=
  (continuous_extend n).measurable.comp
    (measurable_pi_lambda _ fun p => (quantize n).measurable.comp (measurable_recover n p))

private theorem tendsto_approx (f : X) :
    Tendsto (fun n => approx n f) atTop (𝓝 f) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro t
  apply (tendsto_quantize (f t)).congr'
  filter_upwards [eventually_recover f t] with n hn
  change quantize n (f t) = quantize n (recover n (prefixBits n t) f)
  rw [hn]

private noncomputable def spike (t : CantorIndex) : X := by
  classical
  let f (s : CantorIndex) : ℝ := if s = t then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · refine (finite_singleton (0 : ℝ) |>.insert 1).subset ?_
    rintro _ ⟨s, rfl⟩
    by_cases h : s = t <;> simp [f, h]
  · intro s
    by_cases h : s = t
    · subst s
      exact ⟨0, 0, fun r _ hr => if_neg hr⟩
    · obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by
        by_contra! he
        exact h (funext he)
      refine ⟨k + 1, 0, fun r hr _ => if_neg ?_⟩
      rintro rfl
      exact hk (congrFun hr ⟨k, Nat.lt_succ_self k⟩).symm

private theorem spike_apply (s t : CantorIndex) [Decidable (s = t)] :
    spike t s = if s = t then 1 else 0 := by
  classical
  by_cases h : s = t <;> simp [spike, h]

private theorem spike_pos_iff (s t : CantorIndex) : 0 < spike t s ↔ s = t := by
  classical
  rw [spike_apply]
  by_cases h : s = t <;> simp [h]

private theorem spike_injective : Function.Injective spike := by
  intro t s h
  have hp := (spike_pos_iff t t).mpr rfl
  rw [h] at hp
  exact (spike_pos_iff t s).mp hp

private theorem discrete_spikes : IsDiscrete (range spike) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨t, rfl⟩
  refine ⟨(fun f : X => f t) ⁻¹' Ioi 0, isOpen_Ioi.preimage (continuous_eval t), ?_⟩
  ext f
  constructor
  · rintro ⟨hf, ⟨s, rfl⟩⟩
    exact mem_singleton_iff.mpr (congrArg spike ((spike_pos_iff t s).mp hf).symm)
  · rintro hf
    rw [mem_singleton_iff] at hf
    subst f
    exact ⟨(spike_pos_iff t t).mpr rfl, mem_range_self _⟩

private theorem not_lindelof_spikes : ¬ IsLindelof (range spike) := by
  intro h
  have hcount := (h.countable_of_isDiscrete discrete_spikes).preimage spike_injective
  have : Countable CantorIndex := countable_univ_iff.mp (by simpa using hcount)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → CantorIndex, Function.Surjective f :=
    exists_surjective_nat _
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have he := congrFun hn n
  cases hval : f n n <;> simp [hval] at he

universe u v

scoped instance : IsTopologicalDivisionRing (ULift.{u} ℝ) where
  toIsTopologicalRing := inferInstance
  continuousAt_inv₀ x hx :=
    continuous_uliftUp.continuousAt.comp
      ((continuousAt_inv₀ (show x.down ≠ 0 from fun he => hx (ULift.ext _ _ he))).comp
        continuous_uliftDown.continuousAt)

scoped instance : IsTopologicalAddGroup (ULift.{v} X) where
  continuous_add := continuous_uliftUp.comp
    ((continuous_uliftDown.comp continuous_fst).add
      (continuous_uliftDown.comp continuous_snd))
  continuous_neg := continuous_uliftUp.comp continuous_uliftDown.neg

scoped instance : ContinuousSMul (ULift.{u} ℝ) (ULift.{v} X) where
  continuous_smul := continuous_uliftUp.comp
    ((continuous_smul (M := ℝ) (X := X)).comp₂
      (continuous_uliftDown.comp continuous_fst) (continuous_uliftDown.comp continuous_snd))

local instance : MeasurableSpace (ULift.{v} X) := borel _
local instance : BorelSpace (ULift.{v} X) := ⟨rfl⟩

private noncomputable def liftedApprox (n : ℕ) (x : ULift.{v} X) : ULift.{v} X :=
  ULift.up (approx n x.down)

private theorem finite_liftedApprox (n : ℕ) : (range (liftedApprox n)).Finite := by
  apply ((finite_approx n).image ULift.up).subset
  rintro _ ⟨x, rfl⟩
  exact ⟨approx n x.down, mem_range_self _, rfl⟩

private theorem measurable_liftedApprox (n : ℕ) : Measurable (liftedApprox.{v} n) :=
  continuous_uliftUp.measurable.comp
    ((measurable_approx n).comp continuous_uliftDown.measurable)

private theorem tendsto_liftedApprox (x : ULift.{v} X) :
    Tendsto (fun n => liftedApprox n x) atTop (𝓝 x) :=
  continuous_uliftUp.continuousAt.tendsto.comp (tendsto_approx x.down)

end OMA.S_mo_301494

open OMA.S_mo_301494 in
open scoped OMA.S_mo_301494 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301494.main) := by
  intro h
  have hl := h (ULift ℝ) (ULift X)
    ⟨liftedApprox, finite_liftedApprox, measurable_liftedApprox, tendsto_liftedApprox⟩
    (ULift.down ⁻¹' range spike)
  apply not_lindelof_spikes
  simpa only [image_preimage_eq _ ULift.down_surjective] using hl.image continuous_uliftDown
