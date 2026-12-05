import OMAStatements.S_mo_424474

/-!
# A counterexample for the quotient of injective paths by reparametrization

The saturated family consists of marked arcs indexed by the unit interval.
A continuously varying path in this family has constant index. Its quotient,
however, admits a continuous path between the images of the two endpoint
indices. The quotient projection therefore fails to be injective on path
components.
-/

noncomputable section
namespace OMA.S_mo_424474.Split
open Set

abbrev J := unitInterval
abbrev Ambient := J × (J → J)

def half : J := ⟨1/2, by norm_num, by norm_num⟩
def quarter : J := ⟨1/4, by norm_num, by norm_num⟩
def threeQuarters : J := ⟨3/4, by norm_num, by norm_num⟩

/-- Collapse the closed middle half of the interval. -/
def collapse (t : J) : J :=
  ⟨min (2*(t:ℝ)) (1/2) + max (2*(t:ℝ)-3/2) 0, by
    constructor
    · have h := t.2.1
      exact add_nonneg (le_min (by linarith) (by norm_num)) (le_max_right _ _)
    · have h := t.2.2
      have hl := min_le_right (2*(t:ℝ)) (1/2)
      have hr : max (2*(t:ℝ)-3/2) 0 ≤ 1/2 := max_le (by linarith) (by norm_num)
      linarith⟩

@[simp] theorem collapse_zero : collapse 0 = 0 := by apply Subtype.ext; norm_num [collapse]
@[simp] theorem collapse_one : collapse 1 = 1 := by apply Subtype.ext; norm_num [collapse]

theorem continuous_collapse : Continuous collapse := by unfold collapse; fun_prop

theorem monotone_collapse : Monotone collapse := by
  intro x y h
  have hl : (x:ℝ) ≤ (y:ℝ) := h
  change min (2*(x:ℝ)) (1/2) + max (2*(x:ℝ)-3/2) 0 ≤ min (2*(y:ℝ)) (1/2) + max (2*(y:ℝ)-3/2) 0
  exact add_le_add (min_le_min (by linarith) le_rfl) (max_le_max (by linarith) le_rfl)

theorem collapse_eq_half {t : J} (hl : quarter ≤ t) (hr : t ≤ threeQuarters) :
    collapse t = half := by
  apply Subtype.ext
  change (1/4:ℝ) ≤ t at hl
  change (t:ℝ) ≤ 3/4 at hr
  change min _ _ + max _ _ = (1/2:ℝ)
  rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero]

theorem strictMonoOn_collapse_left : StrictMonoOn collapse (Set.Icc 0 quarter) := by
  intro x hx y hy hxy
  have hx' : (x:ℝ) ≤ 1/4 := hx.2
  have hy' : (y:ℝ) ≤ 1/4 := hy.2
  have ht : (x:ℝ) < (y:ℝ) := hxy
  change min (2*(x:ℝ)) (1/2) + max (2*(x:ℝ)-3/2) 0 < min (2*(y:ℝ)) (1/2) + max (2*(y:ℝ)-3/2) 0
  rw [min_eq_left (by linarith), min_eq_left (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  linarith

theorem strictMonoOn_collapse_right : StrictMonoOn collapse (Set.Icc threeQuarters 1) := by
  intro x hx y hy hxy
  have hx' : (3/4:ℝ) ≤ x := hx.1
  have hy' : (3/4:ℝ) ≤ y := hy.1
  have ht : (x:ℝ) < (y:ℝ) := hxy
  change min (2*(x:ℝ)) (1/2) + max (2*(x:ℝ)-3/2) 0 < min (2*(y:ℝ)) (1/2) + max (2*(y:ℝ)-3/2) 0
  rw [min_eq_right (by linarith), min_eq_right (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith)]
  linarith

def delta (b a : J) : J :=
  ⟨dist b a, dist_nonneg, by
    change |(b:ℝ)-(a:ℝ)| ≤ 1
    have hb := b.2
    have ha := a.2
    exact abs_le.mpr ⟨by linarith [hb.1,ha.2],by linarith [hb.2,ha.1]⟩⟩

@[simp] theorem delta_self (a : J) : delta a a = 0 := by apply Subtype.ext; simp [delta]
theorem delta_pos {b a : J} (h : a ≠ b) : 0 < (delta b a : ℝ) := dist_pos.mpr h.symm
theorem continuous_delta : Continuous (fun z : J × J => delta z.1 z.2) := by
  unfold delta; fun_prop

def clock (d t : J) : J := Set.Icc.convexComb (collapse t) t d

@[simp] theorem clock_zero_param (t : J) : clock 0 t = collapse t := by simp [clock]
@[simp] theorem clock_left (d : J) : clock d 0 = 0 := by simp [clock]
@[simp] theorem clock_right (d : J) : clock d 1 = 1 := by simp [clock]

theorem continuous_clock : Continuous (fun z : J × J => clock z.1 z.2) := by
  exact Set.Icc.continuous_convexComb_prod.comp ((continuous_collapse.comp continuous_snd).prodMk (continuous_snd.prodMk continuous_fst))

theorem strictMono_clock {d : J} (hd : 0 < (d:ℝ)) : StrictMono (clock d) := by
  intro x y h
  have h1 := mul_le_mul_of_nonneg_left (show (collapse x:ℝ) ≤ (collapse y:ℝ) from monotone_collapse h.le) (unitInterval.one_minus_nonneg d)
  have h2 := mul_lt_mul_of_pos_left (show (x:ℝ) < (y:ℝ) from h) hd
  exact add_lt_add_of_le_of_lt h1 h2

theorem clock_surjective (d : J) : Function.Surjective (clock d) := by
  intro y
  have hcont : Continuous (clock d) := continuous_clock.comp (continuous_const.prodMk continuous_id)
  apply intermediate_value_univ (f := clock d) (0:J) 1 hcont
  rw [clock_left,clock_right]
  exact ⟨y.2.1,y.2.2⟩

def clockIso (d : J) (hd : 0 < (d:ℝ)) : J ≃o J :=
  (strictMono_clock hd).orderIsoOfSurjective (clock d) (clock_surjective d)

@[simp] theorem clockIso_apply (d : J) (hd) (t : J) : clockIso d hd t = clock d t := rfl
@[simp] theorem clock_inverse (d : J) (hd) (s : J) :
    clock d ((clockIso d hd).symm s) = s := (clockIso d hd).apply_symm_apply s

def fiberSet (b : J) : Set Ambient := {z | ∀ a, z.1 = clock (delta b a) (z.2 a)}
abbrev Fiber (b : J) := fiberSet b

theorem isClosed_fiberSet (b : J) : IsClosed (fiberSet b) := by
  change IsClosed {z : Ambient | ∀ a, z.1 = clock (delta b a) (z.2 a)}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_eq continuous_fst
  exact continuous_clock.comp (continuous_const.prodMk ((continuous_apply a).comp continuous_snd))

instance fiberCompactSpace (b : J) : CompactSpace (Fiber b) :=
  isCompact_iff_compactSpace.mp (isClosed_fiberSet b).isCompact

/-- At the distinguished coordinate the parameter is retained. All other
coordinates use the inverse of a strictly increasing clock. -/
def coordinate (b a t : J) : J :=
  if h : a = b then t else (clockIso (delta b a) (delta_pos h)).symm (collapse t)

@[simp] theorem coordinate_self (b t : J) : coordinate b b t = t := by simp [coordinate]
@[simp] theorem clock_coordinate (b a t : J) :
    clock (delta b a) (coordinate b a t) = collapse t := by
  by_cases h : a = b
  · subst a; simp
  · simp [coordinate,h]

theorem continuous_coordinate (b a : J) : Continuous (coordinate b a) := by
  change Continuous (fun t => coordinate b a t)
  by_cases h : a = b
  · subst a; simp only [coordinate_self]; exact continuous_id'
  · simpa only [coordinate,dif_neg h,Function.comp_def] using (clockIso (delta b a) (delta_pos h)).symm.continuous.comp continuous_collapse

theorem monotone_coordinate (b a : J) : Monotone (coordinate b a) := by
  change Monotone (fun t => coordinate b a t)
  by_cases h : a = b
  · subst a; intro x y hxy; simpa using hxy
  · simpa only [coordinate,dif_neg h,Function.comp_def] using (clockIso (delta b a) (delta_pos h)).symm.monotone.comp monotone_collapse

@[simp] theorem coordinate_zero (b a : J) : coordinate b a 0 = 0 := by
  by_cases h : a = b
  · subst a; simp
  · apply (strictMono_clock (delta_pos h)).injective
    simp

@[simp] theorem coordinate_one (b a : J) : coordinate b a 1 = 1 := by
  by_cases h : a = b
  · subst a; simp
  · apply (strictMono_clock (delta_pos h)).injective
    simp

def arc (b t : J) : Ambient := (collapse t, fun a => coordinate b a t)
@[simp] theorem arc_fst (b t : J) : (arc b t).1 = collapse t := rfl
@[simp] theorem arc_self (b t : J) : (arc b t).2 b = t := coordinate_self b t
@[simp] theorem arc_zero (b : J) : arc b 0 = (0,fun _ => 0) := by ext <;> simp [arc]
@[simp] theorem arc_one (b : J) : arc b 1 = (1,fun _ => 1) := by ext <;> simp [arc]
theorem arc_mem (b t : J) : arc b t ∈ fiberSet b := fun a => (clock_coordinate b a t).symm
theorem continuous_arc (b : J) : Continuous (arc b) :=
  continuous_collapse.prodMk (continuous_pi (continuous_coordinate b))
theorem monotone_arc (b : J) : Monotone (arc b) :=
  fun _ _ h => ⟨monotone_collapse h,fun a => monotone_coordinate b a h⟩
theorem arc_injective (b : J) : Function.Injective (arc b) :=
  fun _ _ h => by simpa using congrArg (fun z : Ambient => z.2 b) h

theorem arc_of_mem {b : J} {z : Ambient} (hz : z ∈ fiberSet b) : arc b (z.2 b) = z := by
  have hs : collapse (z.2 b) = z.1 := by simpa using (hz b).symm
  apply Prod.ext hs
  funext a
  by_cases h : a = b
  · subst a; simp
  · apply (strictMono_clock (delta_pos h)).injective
    change clock (delta b a) (coordinate b a (z.2 b)) = clock (delta b a) (z.2 a)
    rw [clock_coordinate,hs,hz a]

def fiberHomeomorph (b : J) : J ≃ₜ Fiber b where
  toFun t := ⟨arc b t,arc_mem b t⟩
  invFun z := z.1.2 b
  left_inv t := arc_self b t
  right_inv z := Subtype.ext (arc_of_mem z.2)
  continuous_toFun := (continuous_arc b).subtype_mk _
  continuous_invFun := (continuous_apply b).comp (continuous_snd.comp continuous_subtype_val)

def fiberOrderIso (b : J) : J ≃o Fiber b :=
  (fiberHomeomorph b).toEquiv.toOrderIso (fun _ _ h => monotone_arc b h) (fun _ _ h => h.2 b)

@[simp] theorem collapse_half : collapse half = half :=
  collapse_eq_half (by change (1/4:ℝ) ≤ 1/2; norm_num) (by change (1/2:ℝ) ≤ 3/4; norm_num)

@[simp] theorem clock_half (d : J) : clock d half = half := by simp [clock]

theorem coordinate_eq_half {b a t : J} (h : a ≠ b) (ht : collapse t = half) :
    coordinate b a t = half := by
  apply (strictMono_clock (delta_pos h)).injective
  simp [ht]

theorem arc_off_level {b a t : J} (h : a ≠ b) (ht : (arc b t).1 = half) :
    (arc b t).2 a = half := coordinate_eq_half h ht

theorem exceptional_quarter (b : J) :
    (arc b quarter).1 = half ∧ (arc b quarter).2 b ≠ half := by
  constructor
  · exact collapse_eq_half le_rfl (by change (1/4:ℝ) ≤ 3/4; norm_num)
  · rw [arc_self]
    intro h
    have eq := congrArg Subtype.val h
    norm_num [quarter,half] at eq

theorem isClosed_incidence : IsClosed {w : J × Ambient | w.2 ∈ fiberSet w.1} := by
  change IsClosed {w : J × Ambient | ∀ a, w.2.1 = clock (delta w.1 a) (w.2.2 a)}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_eq (continuous_fst.comp continuous_snd)
  exact continuous_clock.comp ((continuous_delta.comp (continuous_fst.prodMk continuous_const)).prodMk
    ((continuous_apply a).comp (continuous_snd.comp continuous_snd)))

end OMA.S_mo_424474.Split

end

section

open Set
open scoped unitInterval

namespace SplitPaths

/-- On a fixed level in the square, each exceptional coordinate defines a relatively
open set. The coordinate labels actually attained therefore form a countable set. -/
theorem range_countable_of_exceptional_coordinate {ι X Y : Type*} [TopologicalSpace Y]
    [T1Space Y] (idx : I → ι) (s : I × I → X) (coords : ι → C(I × I, Y))
    (level : X) (ordinary : Y)
    (hw : ∀ t, ∃ u, s (t,u) = level ∧ coords (idx t) (t,u) ≠ ordinary)
    (hoff : ∀ t u, s (t,u) = level → ∀ a, a ≠ idx t → coords a (t,u) = ordinary) :
    (Set.range idx).Countable := by
  let K := {p : I × I // s p = level}
  let V (a : ι) : Set K := {p | coords a p.val ≠ ordinary}
  have ho (a : ι) : IsOpen (V a) :=
    isOpen_compl_singleton.preimage ((coords a).continuous.comp continuous_subtype_val)
  have he {a : ι} {p : K} (hp : p ∈ V a) : a = idx p.val.1 := by
    by_contra h
    exact hp (hoff p.val.1 p.val.2 p.property a h)
  have hd : (Set.range idx).PairwiseDisjoint V := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro p ha hb
    exact hab ((he ha).trans (he hb).symm)
  refine hd.countable_of_isOpen (fun a _ => ho a) ?_
  rintro a ⟨t,rfl⟩
  obtain ⟨u, hlevel, hex⟩ := hw t
  exact ⟨⟨(t,u),hlevel⟩,hex⟩

/-- A continuous path in the interval with countable range has one value. -/
theorem eq_of_countable_index (idx : C(I,I)) (hcount : (Set.range idx).Countable)
    (t t' : I) : idx t = idx t' := by
  let f (z : I) : ℝ := idx z
  have hf : Continuous f := continuous_subtype_val.comp idx.continuous
  have hc : (range f).Countable := by
    simpa only [f, ← Set.range_comp', Function.comp_def] using hcount.image (Subtype.val : I → ℝ)
  have hle (a b : I) : f b ≤ f a :=
    Cardinal.Real.Icc_countable_iff.mp (hc.mono (intermediate_value_univ a b hf))
  exact Subtype.ext (le_antisymm (hle t' t) (hle t t'))

/-- Continuously varying exceptional labels cannot connect distinct indices. -/
theorem index_constant {X Y : Type*} [TopologicalSpace Y] [T1Space Y]
    (idx : C(I,I)) (s : I × I → X) (coords : I → C(I × I, Y))
    (level : X) (ordinary : Y)
    (hw : ∀ t, ∃ u, s (t,u) = level ∧ coords (idx t) (t,u) ≠ ordinary)
    (hoff : ∀ t u, s (t,u) = level → ∀ a, a ≠ idx t → coords a (t,u) = ordinary)
    (t t' : I) : idx t = idx t' :=
  eq_of_countable_index idx (range_countable_of_exceptional_coordinate idx s coords level ordinary hw hoff) t t'

end SplitPaths

end

noncomputable section
namespace OMA.S_mo_424474.Split

/-- The sums of the two clocks and a positive regularizer determine an increasing
reparametrization. The regularizer may vanish if the second clock is the identity. -/
theorem exists_inverse_gauge (s h : unitInterval → unitInterval)
    (hs : Continuous s) (hh : Continuous h) (ms : Monotone s) (mh : Monotone h)
    (s0 : s 0 = 0) (s1 : s 1 = 1) (h0 : h 0 = 0) (h1 : h 1 = 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hstrict : 0 < ε ∨ h = id) :
    ∃ e : unitInterval ≃o unitInterval, ∀ t,
      (s (e t) : ℝ) + (h (e t) : ℝ) + ε * (e t : ℝ) = (2 + ε) * (t : ℝ) := by
  have hden : 0 < 2 + ε := by linarith
  let θ (t : unitInterval) : unitInterval :=
    ⟨((s t : ℝ) + (h t : ℝ) + ε * (t : ℝ)) / (2 + ε), by
      constructor
      · exact div_nonneg (add_nonneg (add_nonneg (s t).2.1 (h t).2.1)
          (mul_nonneg hε t.2.1)) hden.le
      · apply (div_le_iff₀ hden).mpr
        have hεt := mul_le_mul_of_nonneg_left t.2.2 hε
        linarith [(s t).2.2, (h t).2.2]⟩
  have hc : Continuous θ := by
    apply Continuous.subtype_mk
    exact (((continuous_subtype_val.comp hs).add (continuous_subtype_val.comp hh)).add
      (continuous_const.mul continuous_subtype_val)).div_const _
  have h0' : θ 0 = 0 := by apply Subtype.ext; simp [θ, s0, h0]
  have h1' : θ 1 = 1 := by
    apply Subtype.ext
    simp [θ, s1, h1, show 2 + ε ≠ 0 from hden.ne', show (1:ℝ)+1 = 2 by norm_num]
  have hm : StrictMono θ := by
    intro x y hxy
    change (_ : ℝ) / (2 + ε) < _ / (2 + ε)
    apply (div_lt_div_iff_of_pos_right hden).mpr
    have hsxy : (s x : ℝ) ≤ s y := ms hxy.le
    have hhxy : (h x : ℝ) ≤ h y := mh hxy.le
    have hxy' : (x : ℝ) < y := hxy
    rcases hstrict with hpos | rfl
    · exact add_lt_add_of_le_of_lt (add_le_add hsxy hhxy) (mul_lt_mul_of_pos_left hxy' hpos)
    · exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hsxy hxy')
        (mul_le_mul_of_nonneg_left hxy'.le hε)
  have hsur : Function.Surjective θ := by
    intro y
    have him := hc.continuousOn.surjOn_Icc
      (a := (0 : unitInterval)) (b := (1 : unitInterval)) (s := Set.univ)
      (Set.mem_univ _) (Set.mem_univ _)
    have hy : y ∈ Set.Icc (θ 0) (θ 1) := by
      rw [h0', h1']; exact ⟨y.2.1, y.2.2⟩
    obtain ⟨x, _, hx⟩ := him hy
    exact ⟨x, hx⟩
  let e := StrictMono.orderIsoOfSurjective θ hm hsur
  refine ⟨e.symm, fun t => ?_⟩
  have he : θ (e.symm t) = t := e.apply_symm_apply t
  have hv := congrArg Subtype.val he
  change _ / (2 + ε) = (t : ℝ) at hv
  simpa [mul_comm] using (div_eq_iff hden.ne').mp hv

end OMA.S_mo_424474.Split

end

section

namespace OMA.S_mo_424474.Split
open Set Filter
open scoped Topology

/-- Continuity of the evaluations along a whole parameter fiber gives continuity
of the curried map at that parameter in the compact-open topology. -/
theorem continuousAt_compactOpen_of_fiber {B T X : Type*}
    [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace X]
    (F : B → C(T, X)) (b : B)
    (hc : ∀ t, ContinuousAt (fun q : B × T => F q.1 q.2) (b, t)) :
    ContinuousAt F b := by
  rw [ContinuousAt, ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hm
  let V : Set (B × T) := {q | F q.1 q.2 ∈ U}
  have ht : V ∈ 𝓝 b ×ˢ 𝓝ˢ K := hK.mem_prod_nhdsSet_of_forall (fun t ht => by
    rw [← nhds_prod_eq]
    exact hc t (hU.mem_nhds (hm ht)))
  obtain ⟨A, hA, D, hD, hAD⟩ := Filter.mem_prod_iff.mp ht
  apply mem_of_superset hA
  intro a ha t ht
  exact hAD (show (a, t) ∈ A ×ˢ D from ⟨ha, subset_of_mem_nhdsSet hD ht⟩)

end OMA.S_mo_424474.Split

end

section

open scoped unitInterval
open OMA.S_mo_424474
namespace GaucherOrbit

variable {X : Type} [TopologicalSpace X]

/-- The strict increasing reparametrization from the merged statement. -/
def reparam (q : C(I, X)) (e : I ≃o I) : C(I, X) :=
  q.comp ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩

@[simp] theorem reparam_apply (q : C(I, X)) (e : I ≃o I) (t : I) :
    reparam q e t = q (e t) := rfl

theorem reparam_twice (q : C(I, X)) (e d : I ≃o I) :
    reparam (reparam q e) d = reparam q (d.trans e) := by ext t; rfl

/-- The union of all reparametrization orbits of the indexed paths. -/
def family (p : I → C(I, X)) : Set C(I, X) := {q | ∃ b e, q = reparam (p b) e}

def representative (p : I → C(I, X)) (b : I) (e : I ≃o I) : family p :=
  ⟨reparam (p b) e, b, e, rfl⟩

def canonical (p : I → C(I, X)) (b : I) : family p :=
  ⟨p b, b, OrderIso.refl I, by ext t; rfl⟩

theorem family_invariant (p : I → C(I, X)) :
    ∀ q ∈ family p, ∀ e : I ≃o I,
      q.comp ⟨e.toHomeomorph, e.toHomeomorph.continuous⟩ ∈ family p := by
  rintro _ ⟨b,e,rfl⟩ d
  exact ⟨b, d.trans e, reparam_twice _ _ _⟩

theorem family_endpoints (p : I → C(I, X)) (x y : X)
    (hp : ∀ b, p b 0 = x ∧ p b 1 = y ∧ Function.Injective (p b)) :
    ∀ q ∈ family p, q 0 = x ∧ q 1 = y ∧ Function.Injective q := by
  rintro _ ⟨b,e,rfl⟩
  refine ⟨?_, ?_, (hp b).2.2.comp e.injective⟩
  · change (p b) (e ⊥) = x
    rw [e.map_bot]
    exact (hp b).1
  · change (p b) (e ⊤) = y
    rw [e.map_top]
    exact (hp b).2.1

theorem projection_eq_of_representation (p : I → C(I, X)) (q : family p) (b : I)
    (e : I ≃o I) (he : ∀ t, q.val t = p b (e t)) :
    quotientProjection (family p) q = quotientProjection (family p) (canonical p b) := by
  apply Quotient.sound
  exact ⟨e, he⟩

@[simp] theorem projection_representative (p : I → C(I, X)) (b : I) (e : I ≃o I) :
    quotientProjection (family p) (representative p b e) =
      quotientProjection (family p) (canonical p b) :=
  projection_eq_of_representation p _ b e fun _ => rfl

theorem exists_canonical (p : I → C(I, X)) (q : family p) :
    ∃ b, quotientProjection (family p) q = quotientProjection (family p) (canonical p b) := by
  obtain ⟨b,e,he⟩ := q.property
  refine ⟨b, projection_eq_of_representation p q b e fun t => ?_⟩
  rw [he]
  rfl

/-- The representatives chosen at one index may differ from those chosen at all other indices. -/
theorem quotient_joined (p : I → C(I, X))
    (lift : ∀ b₀, ∃ r : I → family p, ContinuousAt r b₀ ∧
      ∀ b, quotientProjection (family p) (r b) = quotientProjection (family p) (canonical p b)) :
    Joined (quotientProjection (family p) (canonical p 0))
      (quotientProjection (family p) (canonical p 1)) := by
  have cont : Continuous (fun b => quotientProjection (family p) (canonical p b)) := by
    apply continuous_iff_continuousAt.mpr
    intro b₀
    obtain ⟨r, hr, he⟩ := lift b₀
    exact ((quotientProjection (family p)).continuous.continuousAt.comp hr).congr
      (Filter.Eventually.of_forall he)
  exact ⟨⟨⟨_,cont⟩,rfl,rfl⟩⟩

/-- A local reparametrization can be discontinuous as an order-automorphism-valued function.
Only the resulting map into the space of paths must be continuous at the base index. -/
theorem quotient_joined_of_reparam (p : I → C(I, X))
    (lift : ∀ b₀, ∃ e : I → (I ≃o I),
      ContinuousAt (fun b => reparam (p b) (e b)) b₀) :
    Joined (quotientProjection (family p) (canonical p 0))
      (quotientProjection (family p) (canonical p 1)) := by
  apply quotient_joined
  intro b₀
  obtain ⟨e,he⟩ := lift b₀
  exact ⟨fun b => representative p b (e b), tendsto_subtype_rng.mpr he,
    fun b => projection_representative _ _ _⟩

/-- Failure to reflect a path between the endpoint-index orbits refutes the merged assertion. -/
theorem disproof_of_orbit_family [T2Space X] (x y : X) (hxy : x ≠ y) (p : I → C(I, X))
    (hp : ∀ b, p b 0 = x ∧ p b 1 = y ∧ Function.Injective (p b))
    (lift : ∀ b₀, ∃ r : I → family p, ContinuousAt r b₀ ∧
      ∀ b, quotientProjection (family p) (r b) = quotientProjection (family p) (canonical p b))
    (apart : ¬ Joined (canonical p 0) (canonical p 1)) :
    ¬ type_of% @OMA.S_mo_424474.main := by
  intro claim
  have weak := claim X x y hxy (family p) (family_endpoints p x y hp) (family_invariant p)
  exact apart (weak.2.1 _ _ (quotient_joined p lift))

theorem disproof_of_reparam [T2Space X] (x y : X) (hxy : x ≠ y) (p : I → C(I, X))
    (hp : ∀ b, p b 0 = x ∧ p b 1 = y ∧ Function.Injective (p b))
    (lift : ∀ b₀, ∃ e : I → (I ≃o I),
      ContinuousAt (fun b => reparam (p b) (e b)) b₀)
    (apart : ¬ Joined (canonical p 0) (canonical p 1)) :
    ¬ type_of% @OMA.S_mo_424474.main := by
  intro claim
  have weak := claim X x y hxy (family p) (family_endpoints p x y hp) (family_invariant p)
  exact apart (weak.2.1 _ _ (quotient_joined_of_reparam p lift))

end GaucherOrbit

end

noncomputable section

namespace OMA.S_mo_424474.Split

abbrev Marked := ℝ × Ambient

/-- The marker collapses at the two endpoints and records the index in the interior. -/
def mark (b : J) (z : Ambient) : Marked :=
  ((b : ℝ) * ((z.1 : ℝ) * (1 - (z.1 : ℝ))), z)

theorem continuous_mark : Continuous (fun w : J × Ambient => mark w.1 w.2) := by
  unfold mark
  fun_prop

def path (b : J) : C(J,Marked) :=
  ⟨fun t => mark b (arc b t), continuous_mark.comp (continuous_const.prodMk (continuous_arc b))⟩

@[simp] theorem path_apply_snd (b t : J) : (path b t).2 = arc b t := rfl

def startPoint : Marked := (0, 0, fun _ => 0)
def endPoint : Marked := (0, 1, fun _ => 1)

theorem path_endpoints (b : J) : path b 0 = startPoint ∧ path b 1 = endPoint ∧
    Function.Injective (path b) := by
  constructor
  · change mark b (arc b 0) = startPoint
    simp [mark, startPoint]
  constructor
  · change mark b (arc b 1) = endPoint
    simp [mark, endPoint]
  · intro t u h
    exact arc_injective b (congrArg Prod.snd h)

theorem start_ne_end : startPoint ≠ endPoint := by
  intro h
  exact zero_ne_one (congrArg (fun z : Marked => z.2.1) h)

private theorem collapse_interior {t : J} (h₀ : (0 : ℝ) < t) (h₁ : (t : ℝ) < 1) :
    0 < (collapse t : ℝ) ∧ (collapse t : ℝ) < 1 := by
  change 0 < min _ _ + max _ _ ∧ min _ _ + max _ _ < 1
  constructor
  · have hl : (0 : ℝ) < min (2 * (t : ℝ)) (1 / 2) := lt_min (by linarith) (by norm_num)
    exact add_pos_of_pos_of_nonneg hl (le_max_right _ _)
  · have hl := min_le_right (2 * (t:ℝ)) (1 / 2)
    have hr : max (2 * (t:ℝ) - 3 / 2) 0 < 1 / 2 := max_lt (by linarith) (by norm_num)
    linarith

private theorem iso_half_interior (e : J ≃o J) :
    0 < (e half : ℝ) ∧ (e half : ℝ) < 1 := by
  have hl : (⊥ : J) < half := by change (0 : ℝ) < 1 / 2; norm_num
  have hr : half < (⊤ : J) := by change (1 / 2 : ℝ) < 1; norm_num
  change (⊥ : J) < e half ∧ e half < (⊤ : J)
  exact ⟨by simpa only [e.map_bot] using e.strictMono hl,
    by simpa only [e.map_top] using e.strictMono hr⟩

def weight (q : C(J,Marked)) : ℝ :=
  ((q half).2.1 : ℝ) * (1 - ((q half).2.1 : ℝ))

def rawLabel (q : C(J,Marked)) : ℝ := (q half).1 / weight q

private theorem rep_weight_pos (b : J) (e : J ≃o J) :
    0 < weight (GaucherOrbit.reparam (path b) e) := by
  obtain ⟨hl,hr⟩ := iso_half_interior e
  obtain ⟨hl',hr'⟩ := collapse_interior hl hr
  exact mul_pos hl' (sub_pos.mpr hr')

private theorem rawLabel_reparam (b : J) (e : J ≃o J) :
    rawLabel (GaucherOrbit.reparam (path b) e) = (b : ℝ) := by
  exact mul_div_cancel_right₀ _ (rep_weight_pos b e).ne'

def label : C(GaucherOrbit.family path,J) where
  toFun q := ⟨rawLabel q.1, by
    obtain ⟨b,e,he⟩ := q.2
    rw [he,rawLabel_reparam]
    exact b.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hev : Continuous (fun q : GaucherOrbit.family path => q.1 half) :=
      (continuous_eval_const half).comp continuous_subtype_val
    have hs : Continuous (fun q : GaucherOrbit.family path => ((q.1 half).2.1 : ℝ)) :=
      continuous_subtype_val.comp hev.snd.fst
    exact hev.fst.div (hs.mul (continuous_const.sub hs)) fun q => by
      obtain ⟨b,e,he⟩ := q.2
      change weight q.1 ≠ 0
      rw [he]
      exact (rep_weight_pos b e).ne'

@[simp] theorem label_representative (b : J) (e : J ≃o J) :
    label (GaucherOrbit.representative path b e) = b :=
  Subtype.ext (rawLabel_reparam b e)

@[simp] theorem label_canonical (b : J) :
    label (GaucherOrbit.canonical path b) = b :=
  Subtype.ext (rawLabel_reparam b (OrderIso.refl J))

theorem range_proj_path (q : GaucherOrbit.family path) :
    Set.range (fun u => (q.1 u).2) = fiberSet (label q) := by
  obtain ⟨b,e,he⟩ := q.2
  have hq : q = GaucherOrbit.representative path b e := Subtype.ext he
  rw [hq, label_representative]
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    exact arc_mem b (e u)
  · intro hz
    refine ⟨e.symm (z.2 b), ?_⟩
    change arc b (e (e.symm (z.2 b))) = z
    rw [e.apply_symm_apply]
    exact arc_of_mem hz

end OMA.S_mo_424474.Split

end

section

open Set
namespace OMA.S_mo_424474.Split

/-- The range of one parametrized arc is its entire closed fiber. -/
theorem range_arc_eq_fiberSet (b : J) : Set.range (arc b) = fiberSet b := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact arc_mem b t
  · intro hz
    exact ⟨z.2 b, arc_of_mem hz⟩

/-- Any continuous family of parametrized arcs has a constant label. -/
theorem index_constant_of_fiber_ranges (idx : C(J,J)) (F : C(J × J, Ambient))
    (hr : ∀ t, Set.range (fun u => F (t,u)) = fiberSet (idx t))
    (t t' : J) : idx t = idx t' := by
  let coords (a : J) : C(J × J, J) :=
    ⟨fun z => (F z).2 a, (continuous_apply a).comp (continuous_snd.comp F.continuous)⟩
  apply SplitPaths.index_constant idx (fun z => (F z).1) coords half half _ _ t t'
  · intro v
    have hq : arc (idx v) quarter ∈ Set.range (fun u => F (v,u)) := by
      rw [hr v]
      exact arc_mem _ _
    obtain ⟨u, hu⟩ := hq
    change F (v,u) = arc (idx v) quarter at hu
    refine ⟨u, ?_⟩
    change (F (v,u)).1 = half ∧ (F (v,u)).2 (idx v) ≠ half
    rw [hu]
    exact exceptional_quarter _
  · intro v u hlevel a ha
    have hf : F (v,u) ∈ fiberSet (idx v) := by
      rw [← hr v]
      exact ⟨u,rfl⟩
    change (F (v,u)).1 = half at hlevel
    change (F (v,u)).2 a = half
    have he := arc_of_mem hf
    exact (congrArg (fun z : Ambient => z.2 a) he).symm.trans
      (arc_off_level ha ((congrArg Prod.fst he).trans hlevel))

end OMA.S_mo_424474.Split

end

noncomputable section

namespace OMA.S_mo_424474.Split

/-- A path in the saturated family would continuously carry the exceptional
fiber from index zero to index one, contradicting countability of its labels. -/
theorem canonical_not_joined :
    ¬ Joined (GaucherOrbit.canonical path 0) (GaucherOrbit.canonical path 1) := by
  rintro ⟨σ⟩
  let idx : C(J,J) := label.comp σ.toContinuousMap
  let F : C(J × J,Ambient) :=
    ⟨fun z => ((σ z.1).1 z.2).2, by
      have hc : Continuous (fun z : J × J => (σ z.1).1) :=
        continuous_subtype_val.comp (σ.continuous.comp continuous_fst)
      exact (continuous_eval.comp (hc.prodMk continuous_snd)).snd⟩
  have h := index_constant_of_fiber_ranges idx F (fun t => range_proj_path (σ t)) 0 1
  change label (σ 0) = label (σ 1) at h
  rw [σ.source,σ.target,label_canonical,label_canonical] at h
  exact zero_ne_one h

end OMA.S_mo_424474.Split

end

noncomputable section
namespace OMA.S_mo_424474.Split
open Filter
open scoped Topology

/-- At a given index, fix a coordinate in which to measure time. At neighboring
indices give their own exceptional coordinate a time weight tending to zero. -/
theorem inverse_gauge_spec (a b : J) : ∃ e : J ≃o J, ∀ t,
    (collapse (e t) : ℝ) + (coordinate b a (e t) : ℝ) + dist b a * (e t : ℝ) =
      (2 + dist b a) * (t : ℝ) := by
  apply exists_inverse_gauge collapse (coordinate b a) continuous_collapse
    (continuous_coordinate _ _) monotone_collapse (monotone_coordinate _ _)
    collapse_zero collapse_one (coordinate_zero _ _) (coordinate_one _ _) _ dist_nonneg
  by_cases hb : a=b
  · right; subst b; funext t; exact coordinate_self _ _
  · exact Or.inl (dist_pos.mpr (Ne.symm hb))

def inverseGauge (a b : J) : J ≃o J := (inverse_gauge_spec a b).choose

theorem inverseGauge_eq (a b t : J) :
    (collapse (inverseGauge a b t) : ℝ) + (coordinate b a (inverseGauge a b t) : ℝ) +
    dist b a * (inverseGauge a b t : ℝ) = (2 + dist b a) * (t : ℝ) :=
  (inverse_gauge_spec a b).choose_spec t

private theorem collapse_plus_self_injective :
    Function.Injective (fun u : J => (collapse u : ℝ) + (u : ℝ)) := by
  apply StrictMono.injective
  intro u v huv
  exact add_lt_add_of_le_of_lt (show (collapse u : ℝ) ≤ (collapse v : ℝ) from
    monotone_collapse huv.le) (show (u : ℝ) < (v : ℝ) from huv)

/-- As the index tends to the chosen coordinate, the reparametrized arcs converge
jointly in index and time. The fiber equations determine every cluster point. -/
theorem arc_gauge_continuousAt (a t : J) :
    ContinuousAt (fun p : J × J => arc p.1 (inverseGauge a p.1 p.2)) (a,t) := by
  rw [continuousAt_iff_ultrafilter]
  intro F hF
  let v (p : J × J) := inverseGauge a p.1 p.2
  let G (p : J × J) := (arc p.1 (v p), v p)
  let z := (F.map G).lim
  have hG : Tendsto G (F : Filter (J × J)) (𝓝 z) := (F.map G).le_nhds_lim
  have hb : Tendsto (fun p : J × J => p.1) (F : Filter (J × J)) (𝓝 a) :=
    continuous_fst.continuousAt.tendsto.mono_left hF
  have ht : Tendsto (fun p : J × J => p.2) (F : Filter (J × J)) (𝓝 t) :=
    continuous_snd.continuousAt.tendsto.mono_left hF
  have hs := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hG
  have hy (i : J) : Tendsto (fun p => (G p).1.2 i) (F : Filter (J × J)) (𝓝 (z.1.2 i)) :=
    (continuous_apply i).continuousAt.tendsto.comp ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hG)
  have hz : z.1 ∈ fiberSet a := by
    intro i
    have hd : Tendsto (fun p : J × J => delta p.1 i) (F : Filter _) (𝓝 (delta a i)) :=
      continuous_delta.continuousAt.tendsto.comp (hb.prodMk_nhds tendsto_const_nhds)
    have hclock := continuous_clock.continuousAt.tendsto.comp (hd.prodMk_nhds (hy i))
    apply tendsto_nhds_unique hs
    exact hclock.congr (fun p => (arc_mem p.1 (v p) i).symm)
  have hd : Tendsto (fun p : J × J => dist p.1 a) (F : Filter _) (𝓝 0) := by
    simpa using hb.dist (tendsto_const_nhds (x := a))
  have realJ : Continuous (fun u : J => (u : ℝ)) := continuous_subtype_val
  have hsum := ((realJ.continuousAt.tendsto.comp hs).add
    (realJ.continuousAt.tendsto.comp (hy a))).add
    (hd.mul (realJ.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hG)))
  have hrhs := ((tendsto_const_nhds (x := (2:ℝ))).add hd).mul
    (realJ.continuousAt.tendsto.comp ht)
  have hlim : (z.1.1 : ℝ) + (z.1.2 a : ℝ) + 0 * (z.2 : ℝ) = (2 + 0) * (t : ℝ) :=
    tendsto_nhds_unique hsum (hrhs.congr fun p => (inverseGauge_eq a p.1 p.2).symm)
  have hc := inverseGauge_eq a a t
  simp only [dist_self,coordinate_self,zero_mul,add_zero] at hc hlim
  have hheight : collapse (z.1.2 a) = z.1.1 := (by simpa using (hz a).symm)
  have he : z.1.2 a = inverseGauge a a t := by
    apply collapse_plus_self_injective
    change (collapse (z.1.2 a) : ℝ) + (z.1.2 a : ℝ) = _
    rw [hheight]; exact hlim.trans hc.symm
  have heq : z.1 = arc a (inverseGauge a a t) := (arc_of_mem hz).symm.trans (congrArg (arc a) he)
  rw [← heq]; exact continuous_fst.continuousAt.tendsto.comp hG

end OMA.S_mo_424474.Split

end

noncomputable section
open OMA.S_mo_424474.Split
/-- On the split-interval family the quotient joins two components upstairs. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424474.main) := by
  apply GaucherOrbit.disproof_of_reparam startPoint endPoint start_ne_end path path_endpoints
  · intro a
    refine ⟨inverseGauge a, continuousAt_compactOpen_of_fiber _ _ ?_⟩
    intro t
    exact continuous_mark.continuousAt.comp
      (continuous_fst.continuousAt.prodMk (arc_gauge_continuousAt a t))
  · exact canonical_not_joined

end
