import OMAStatements.S_mo_94397

open scoped Manifold ContDiff Topology
open Bundle FiberBundle Set Function Filter Topology ContinuousLinearMap
open OMA.S_mo_94397

noncomputable section

namespace OMA.Mo94397Proof

section

universe u v w
variable {M : Type u} [TopologicalSpace M]
variable {E : Type v} [TopologicalSpace E]
variable {F : Type w} [TopologicalSpace F]

def PreservesTime (f : M → ℝ) (e : OpenPartialHomeomorph (ℝ × E) M) : Prop :=
  ∀ ⦃x⦄, x ∈ e.source → f (e x) = x.1

/-- Restrict a time-preserving change of charts to a single transverse slice. -/
def fiberSlice (e : OpenPartialHomeomorph (ℝ × E) (ℝ × F)) (a : ℝ)
    (hf : ∀ ⦃x⦄, x ∈ e.source → (e x).1 = x.1) :
    OpenPartialHomeomorph E F where
  toFun y := (e (a,y)).2
  invFun z := (e.symm (a,z)).2
  source := (fun y ↦ (a,y)) ⁻¹' e.source
  target := (fun z ↦ (a,z)) ⁻¹' e.target
  map_source' := by
    intro y hy
    change (a,(e (a,y)).2) ∈ e.target
    have h : (a,(e (a,y)).2) = e (a,y) := Prod.ext (hf hy).symm rfl
    rw [h]
    exact e.map_source hy
  map_target' := by
    intro z hz
    change (a,(e.symm (a,z)).2) ∈ e.source
    have h : (e.symm (a,z)).1 = a :=
      (hf (e.map_target hz)).symm.trans (congrArg Prod.fst (e.right_inv hz))
    rw [show (a,(e.symm (a,z)).2) = e.symm (a,z) from Prod.ext h.symm rfl]
    exact e.map_target hz
  left_inv' := by
    intro y hy
    have h : (a,(e (a,y)).2) = e (a,y) := Prod.ext (hf hy).symm rfl
    change (e.symm (a,(e (a,y)).2)).2 = y
    rw [h, e.left_inv hy]
  right_inv' := by
    intro z hz
    have h : (e.symm (a,z)).1 = a :=
      (hf (e.map_target hz)).symm.trans (congrArg Prod.fst (e.right_inv hz))
    change (e (a,(e.symm (a,z)).2)).2 = z
    rw [show (a,(e.symm (a,z)).2) = e.symm (a,z) from Prod.ext h.symm rfl, e.right_inv hz]
  open_source := e.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := e.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun :=
    continuous_snd.comp_continuousOn
      (e.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h ↦ h)
  continuousOn_invFun :=
    continuous_snd.comp_continuousOn
      (e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn fun _ h ↦ h)

/-- Freeze the transition map at a common time and use it to join two product charts.
The chart on the left retains its entire domain below the cut. -/
theorem glueFiberCharts {f : M → ℝ} (e : OpenPartialHomeomorph (ℝ × E) M)
    (g : OpenPartialHomeomorph (ℝ × F) M) (he : PreservesTime f e)
    (hg : PreservesTime f g) (a : ℝ) :
    ∃ k : OpenPartialHomeomorph (ℝ × E) M, PreservesTime f k ∧
      (∀ x : ℝ × E, x.1 < a → (x ∈ k.source ↔ x ∈ e.source) ∧ k x = e x) ∧
      ∀ (y : E) (z : F), (a,y) ∈ e.source → (a,z) ∈ g.source → e (a,y) = g (a,z) →
        ∀ t ≥ a, (t,z) ∈ g.source → (t,y) ∈ k.source ∧ k (t,y) = g (t,z) := by
  classical
  let tr := e.trans g.symm
  have htr ⦃x⦄ (hx : x ∈ tr.source) : (tr x).1 = x.1 := by
    have hxe : x ∈ e.source := hx.1
    have hxg : e x ∈ g.target := hx.2
    exact (hg (g.map_target hxg)).symm.trans (by rw [g.right_inv hxg, he hxe])
  let s := fiberSlice tr a htr
  let r := ((OpenPartialHomeomorph.refl ℝ).prod s).trans g
  let A : Set (ℝ × E) := {x | x.1 ≠ a} ∪ tr.source
  have hA : IsOpen A :=
    (isClosed_eq continuous_fst continuous_const).isOpen_compl.union tr.open_source
  let l := e.restrOpen A hA
  have hl : PreservesTime f l := fun {_} hx ↦ he hx.1
  have hr : PreservesTime f r := fun {_} hx ↦ hg hx.2
  let S : Set (ℝ × E) := {x | x.1 ≤ a}
  let T : Set M := {x | f x ≤ a}
  have hleft : l.IsImage S T := by
    intro x hx
    change f (l x) ≤ a ↔ x.1 ≤ a
    rw [hl hx]
  have hright : r.IsImage S T := by
    intro x hx
    change f (r x) ≤ a ↔ x.1 ≤ a
    rw [hr hx]
  have hfr : ∀ x ∈ frontier S, x.1 = a :=
    fun _ hx ↦ frontier_le_subset_eq continuous_fst continuous_const hx
  have ha (y : E) (hy : (a,y) ∈ tr.source) : (a,s y) = tr (a,y) :=
    Prod.ext (htr hy).symm rfl
  have haeq (y : E) (hy : (a,y) ∈ tr.source) : r (a,y) = e (a,y) := by
    change g (a,s y) = e (a,y)
    rw [ha y hy]
    exact g.right_inv hy.2
  have hlmem (y : E) : (a,y) ∈ l.source ↔ (a,y) ∈ tr.source := by
    change (a,y) ∈ e.source ∧ ((a : ℝ) ≠ a ∨ (a,y) ∈ tr.source) ↔ _
    simp only [ne_eq, not_true_eq_false, false_or]
    exact and_iff_right_of_imp fun h ↦ h.1
  have hrmem (y : E) : (a,y) ∈ r.source ↔ (a,y) ∈ tr.source := by
    change (True ∧ (a,y) ∈ tr.source) ∧ (a,s y) ∈ g.source ↔ _
    simp only [true_and]
    refine and_iff_left_of_imp fun hy ↦ ?_
    rw [ha y hy]
    exact g.map_target hy.2
  have hs : l.source ∩ frontier S = r.source ∩ frontier S := by
    apply Set.ext
    intro ⟨t,y⟩
    change ((t,y) ∈ l.source ∧ (t,y) ∈ frontier S) ↔
      ((t,y) ∈ r.source ∧ (t,y) ∈ frontier S)
    refine and_congr_left ?_
    intro ht
    have ht' : t = a := hfr _ ht
    subst t
    rw [hlmem, hrmem]
  have hEq : EqOn l r (l.source ∩ frontier S) := by
    rintro ⟨t,y⟩ ⟨ht, hb⟩
    have ht' : t = a := hfr _ hb
    subst t
    exact (haeq y ((hlmem y).1 ht)).symm
  let k := l.piecewise r S T hleft hright hs hEq
  refine ⟨k, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ S.ite l.source r.source at hx
    change f (S.piecewise l r x) = x.1
    by_cases h : x ∈ S
    · simpa only [Set.piecewise, if_pos h] using hl (by simpa [Set.ite, h] using hx : x ∈ l.source)
    · simpa only [Set.piecewise, if_neg h] using hr (by simpa [Set.ite, h] using hx : x ∈ r.source)
  · intro x h
    have hxs : x ∈ S := h.le
    refine ⟨?_, ?_⟩
    · change x ∈ S.ite l.source r.source ↔ x ∈ e.source
      simp [Set.ite, hxs, l, A, h.ne]
    · change S.piecewise l r x = e x
      simp only [Set.piecewise, if_pos hxs]
      rfl
  · intro y z hy hz h t ht ht'
    have hyz : (a,y) ∈ tr.source := ⟨hy, by
      change e (a,y) ∈ g.target
      rw [h]
      exact g.map_source hz⟩
    by_cases hta : t = a
    · subst t
      have haS : (a,y) ∈ S := show a ≤ a from le_rfl
      refine ⟨?_, ?_⟩
      · change (a,y) ∈ S.ite l.source r.source
        simpa [Set.ite, haS] using (hlmem y).2 hyz
      · change S.piecewise l r (a,y) = _
        simp only [Set.piecewise, if_pos haS]
        exact h
    · have htS : (t,y) ∉ S := not_le.mpr (lt_of_le_of_ne ht (Ne.symm hta))
      have hsz : s y = z := by
        change (g.symm (e (a,y))).2 = z
        rw [h, g.left_inv hz]
      have hr' : (t,y) ∈ r.source := by
        change (True ∧ (a,y) ∈ tr.source) ∧ (t,s y) ∈ g.source
        rw [hsz]
        exact ⟨⟨trivial, hyz⟩, ht'⟩
      refine ⟨?_, ?_⟩
      · change (t,y) ∈ S.ite l.source r.source
        simpa [Set.ite, htS] using hr'
      · change S.piecewise l r (t,y) = _
        simp only [Set.piecewise, if_neg htS]
        change g (t,s y) = _
        rw [hsz]

section Patches

structure TubePatch (u : ℝ → M) (f : M → ℝ) where
  Fiber : Type w
  [normed : NormedAddCommGroup Fiber]
  [scalar : NormedSpace ℝ Fiber]
  chart : OpenPartialHomeomorph (ℝ × Fiber) M
  time : PreservesTime f chart
  times : Set ℝ
  open_times : IsOpen times
  follows : ∀ t ∈ times, (t,0) ∈ chart.source ∧ chart (t,0) = u t

variable [Zero E]

def Follows (e : OpenPartialHomeomorph (ℝ × E) M) (u : ℝ → M) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, (t,0) ∈ e.source ∧ e (t,0) = u t

def ExtendsOn (s : Set ℝ) (k e : OpenPartialHomeomorph (ℝ × E) M) : Prop :=
  ∀ x : ℝ × E, x.1 ∈ s → (x ∈ k.source ↔ x ∈ e.source) ∧ k x = e x

omit [Zero E] in
theorem ExtendsOn.trans {s : Set ℝ} {e g k : OpenPartialHomeomorph (ℝ × E) M}
    (h : ExtendsOn s k g) (h' : ExtendsOn s g e) : ExtendsOn s k e :=
  fun x hx ↦ ⟨(h x hx).1.trans (h' x hx).1, (h x hx).2.trans (h' x hx).2⟩

omit [Zero E] in
theorem ExtendsOn.mono {s s' : Set ℝ} {e k : OpenPartialHomeomorph (ℝ × E) M}
    (h : ExtendsOn s k e) (h' : s' ⊆ s) : ExtendsOn s' k e :=
  fun x hx ↦ h x (h' hx)

/-- Subdivide a compact time interval and join charts successively at the subdivision points. -/
theorem extendAlongRight {u : ℝ → M} {f : M → ℝ}
    (hcover : ∀ t, ∃ p : TubePatch.{u,w} u f, t ∈ p.times)
    (e : OpenPartialHomeomorph (ℝ × E) M) (he : PreservesTime f e)
    {a b : ℝ} (hab : a ≤ b) (ha : (a,0) ∈ e.source ∧ e (a,0) = u a) :
    ∃ k : OpenPartialHomeomorph (ℝ × E) M,
      PreservesTime f k ∧ Follows k u (Icc a b) ∧ ExtendsOn (Iio a) k e := by
  let c (p : TubePatch.{u,w} u f) : Set (Icc a b) := Subtype.val ⁻¹' p.times
  have hc (p : TubePatch.{u,w} u f) : IsOpen (c p) :=
    p.open_times.preimage continuous_subtype_val
  have hcov : univ ⊆ ⋃ p, c p := fun t _ ↦ mem_iUnion.mpr (hcover t)
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, htseg⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab hc hcov
  suffices h : ∀ n, ∃ k : OpenPartialHomeomorph (ℝ × E) M,
      PreservesTime f k ∧ Follows k u (Icc a (t n : ℝ)) ∧ ExtendsOn (Iio a) k e by
    simpa only [hN N le_rfl] using h N
  intro n
  induction n with
  | zero =>
    refine ⟨e, he, ?_, fun _ _ ↦ ⟨Iff.rfl, rfl⟩⟩
    intro r hr
    rw [ht0, Icc_self, mem_singleton_iff] at hr
    subst r
    exact ha
  | succ n ih =>
    obtain ⟨k, hk, hku, hke⟩ := ih
    obtain ⟨p, hp⟩ := htseg n
    let := p.normed
    let := p.scalar
    have hmono : (t n : ℝ) ≤ (t (n+1) : ℝ) := htmono n.le_succ
    have hpa : (t n : ℝ) ∈ p.times := hp ⟨le_rfl, hmono⟩
    obtain ⟨j, hj, hjk, htail⟩ := glueFiberCharts k p.chart hk p.time (t n)
    have hkn := hku (t n) ⟨(t n).2.1, le_rfl⟩
    have hpn := p.follows (t n) hpa
    have htail' := htail 0 0 hkn.1 hpn.1 (hkn.2.trans hpn.2.symm)
    refine ⟨j, hj, ?_, (show ExtendsOn (Iio (t n : ℝ)) j k from hjk).mono
      (Iio_subset_Iio (t n).2.1) |>.trans hke⟩
    intro r hr
    by_cases hlt : r < t n
    · have h' := hjk (r,0) hlt
      have h'' := hku r ⟨hr.1, hlt.le⟩
      exact ⟨h'.1.mpr h''.1, h'.2.trans h''.2⟩
    · have hrp : r ∈ p.times := hp (a := ⟨r, hr.1, hr.2.trans (t (n+1)).2.2⟩)
        ⟨le_of_not_gt hlt, hr.2⟩
      have hpr := p.follows r hrp
      have hjr := htail' r (le_of_not_gt hlt) hpr.1
      exact ⟨hjr.1, hjr.2.trans hpr.2⟩

open scoped Pointwise

def flipChart (e : OpenPartialHomeomorph (ℝ × E) M) : OpenPartialHomeomorph (ℝ × E) M :=
  ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl E)).transOpenPartialHomeomorph e

omit [Zero E] in
theorem flipChart_source (e : OpenPartialHomeomorph (ℝ × E) M) (t : ℝ) (y : E) :
    (t,y) ∈ (flipChart e).source ↔ (-t,y) ∈ e.source := Iff.rfl

omit [Zero E] in
theorem flipChart_apply (e : OpenPartialHomeomorph (ℝ × E) M) (t : ℝ) (y : E) :
    flipChart e (t,y) = e (-t,y) := rfl

omit [Zero E] in
theorem flipChart_time {e : OpenPartialHomeomorph (ℝ × E) M} {f : M → ℝ}
    (h : PreservesTime f e) : PreservesTime (fun m ↦ -f m) (flipChart e) := by
  rintro ⟨t,y⟩ ht
  have ht' := (flipChart_source e t y).1 ht
  simp only [flipChart_apply, h ht', neg_neg]

theorem extendAlongLeft {u : ℝ → M} {f : M → ℝ}
    (hcover : ∀ t, ∃ p : TubePatch.{u,w} u f, t ∈ p.times)
    (e : OpenPartialHomeomorph (ℝ × E) M) (he : PreservesTime f e)
    {a b : ℝ} (hab : a ≤ b) (hb : (b,0) ∈ e.source ∧ e (b,0) = u b) :
    ∃ k : OpenPartialHomeomorph (ℝ × E) M,
      PreservesTime f k ∧ Follows k u (Icc a b) ∧ ExtendsOn (Ioi b) k e := by
  have hcov : ∀ t, ∃ p : TubePatch.{u,w} (fun s ↦ u (-s)) (fun m ↦ -f m), t ∈ p.times := by
    intro t
    obtain ⟨p, hp⟩ := hcover (-t)
    let := p.normed
    let := p.scalar
    refine ⟨{
      Fiber := p.Fiber
      normed := p.normed
      scalar := p.scalar
      chart := flipChart p.chart
      time := flipChart_time p.time
      times := (fun s : ℝ ↦ -s) ⁻¹' p.times
      open_times := p.open_times.preimage continuous_neg
      follows := ?_ }, hp⟩
    intro s hs
    have hs' := p.follows (-s) hs
    exact ⟨(flipChart_source p.chart s 0).2 hs'.1, (flipChart_apply p.chart s 0).trans hs'.2⟩
  have hb' : (-b,0) ∈ (flipChart e).source ∧ flipChart e (-b,0) = u (- -b) := by
    simpa only [flipChart_source, flipChart_apply, neg_neg] using hb
  obtain ⟨j, hj, hju, hje⟩ := extendAlongRight hcov (flipChart e) (flipChart_time he)
    (neg_le_neg hab) hb'
  refine ⟨flipChart j, ?_, ?_, ?_⟩
  · simpa only [neg_neg] using flipChart_time hj
  · intro r hr
    simpa only [flipChart_source, flipChart_apply, neg_neg] using
      hju (-r) ⟨neg_le_neg hr.2, neg_le_neg hr.1⟩
  · intro ⟨r,y⟩ hr
    simpa only [flipChart_source, flipChart_apply, neg_neg] using
      hje (-r,y) (show -r < -b from neg_lt_neg (show b < r from hr))

end Patches

theorem extendExhaustion [Zero E] {u : ℝ → M} {f : M → ℝ}
    (hcover : ∀ t, ∃ p : TubePatch.{u,w} u f, t ∈ p.times)
    (n : ℕ) (e : OpenPartialHomeomorph (ℝ × E) M) (he : PreservesTime f e)
    (heu : Follows e u (Icc (-(n : ℝ)) n)) :
    ∃ k : OpenPartialHomeomorph (ℝ × E) M,
      PreservesTime f k ∧ Follows k u (Icc (-(n+1 : ℝ)) (n+1)) ∧
      ExtendsOn {t | |t| < (n : ℝ)} k e := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hright := heu n ⟨by linarith, le_rfl⟩
  obtain ⟨j, hj, hju, hje⟩ := extendAlongRight hcover e he
    (show (n : ℝ) ≤ n+1 by linarith) hright
  have hjall : Follows j u (Icc (-(n : ℝ)) (n+1)) := by
    intro r hr
    by_cases h : r < (n : ℝ)
    · have h' := hje (r,0) h
      have he' := heu r ⟨hr.1, h.le⟩
      exact ⟨h'.1.mpr he'.1, h'.2.trans he'.2⟩
    · exact hju r ⟨le_of_not_gt h, hr.2⟩
  obtain ⟨k, hk, hku, hkj⟩ := extendAlongLeft hcover j hj
    (show -(n+1 : ℝ) ≤ -(n : ℝ) by linarith) (hjall _ ⟨le_rfl, by linarith⟩)
  refine ⟨k, hk, ?_, fun x hx ↦ ?_⟩
  · intro r hr
    by_cases h : -(n : ℝ) < r
    · have h' := hkj (r,0) h
      have hj' := hjall r ⟨h.le, hr.2⟩
      exact ⟨h'.1.mpr hj'.1, h'.2.trans hj'.2⟩
    · exact hku r ⟨hr.1, le_of_not_gt h⟩
  · have hx' := abs_lt.mp (show |x.1| < (n : ℝ) from hx)
    exact ⟨(hkj x hx'.1).1.trans (hje x hx'.2).1, (hkj x hx'.1).2.trans (hje x hx'.2).2⟩

/-- Compatible charts on an exhaustion by time bands give one chart containing the whole axis. -/
theorem glueExhaustion [Zero E] {u : ℝ → M} {f : M → ℝ}
    (e : ℕ → OpenPartialHomeomorph (ℝ × E) M)
    (ht : ∀ n, PreservesTime f (e n))
    (hu : ∀ n, Follows (e n) u (Icc (-(n : ℝ)) n))
    (hstep : ∀ n : ℕ, ExtendsOn {t | |t| < (n : ℝ)} (e (n+1)) (e n)) :
    ∃ k : OpenPartialHomeomorph (ℝ × E) M, Follows k u univ := by
  classical
  have hcompat {n m : ℕ} (hle : n ≤ m) : ExtendsOn {t | |t| < (n : ℝ)} (e m) (e n) := by
    induction m, hle using Nat.le_induction with
    | base => exact fun x _ ↦ ⟨Iff.rfl, rfl⟩
    | succ m hnm ih =>
      have hsub : {t : ℝ | |t| < (n : ℝ)} ⊆ {t : ℝ | |t| < (m : ℝ)} :=
        fun t h ↦ lt_of_lt_of_le (show |t| < (n : ℝ) from h) (Nat.cast_le.mpr hnm)
      exact ((hstep m).mono hsub).trans ih
  have hagree (n m : ℕ) (x : ℝ × E) (hn : |x.1| < (n : ℝ)) (hm : |x.1| < (m : ℝ)) :
      (x ∈ (e m).source ↔ x ∈ (e n).source) ∧ e m x = e n x := by
    rcases le_total n m with h | h
    · exact hcompat h x hn
    · have h' := hcompat h x hm
      exact ⟨h'.1.symm, h'.2.symm⟩
  have hagree_inv (n m : ℕ) (y : M) (hn : |f y| < (n : ℝ)) (hm : |f y| < (m : ℝ))
      (hy : y ∈ (e n).target) : y ∈ (e m).target ∧ (e m).symm y = (e n).symm y := by
    have hx := (e n).map_target hy
    have hxy := (e n).right_inv hy
    have htime : ((e n).symm y).1 = f y := by rw [← ht n hx, hxy]
    have hh := hagree n m ((e n).symm y) (htime ▸ hn) (htime ▸ hm)
    have hxm := hh.1.mpr hx
    have hym : e m ((e n).symm y) = y := hh.2.trans hxy
    exact ⟨hym ▸ (e m).map_source hxm, (congrArg (e m).symm hym.symm).trans ((e m).left_inv hxm)⟩
  choose N hN using fun t : ℝ ↦ exists_nat_gt |t|
  let S (n : ℕ) : Set (ℝ × E) := {x | |x.1| < (n : ℝ)} ∩ (e n).source
  let T (n : ℕ) : Set M := {y | |f y| < (n : ℝ)} ∩ (e n).target
  have hS n : IsOpen (S n) := (isOpen_lt continuous_fst.abs continuous_const).inter (e n).open_source
  have hT n : IsOpen (T n) := by
    have himg : T n = e n '' S n := by
      ext y
      constructor
      · rintro ⟨hy, hyt⟩
        have hx := (e n).map_target hyt
        have hxy := (e n).right_inv hyt
        exact ⟨(e n).symm y, ⟨by change |((e n).symm y).1| < _; rw [← ht n hx, hxy]; exact hy, hx⟩, hxy⟩
      · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
        exact ⟨by change |f (e n x)| < _; rw [ht n hxs]; exact hx, (e n).map_source hxs⟩
    rw [himg]
    exact (e n).isOpen_image_of_subset_source (hS n) inter_subset_right
  let Fw (x : ℝ × E) : M := e (N x.1) x
  let Bw (y : M) : ℝ × E := (e (N (f y))).symm y
  have hFw n : EqOn Fw (e n) (S n) :=
    fun x hx ↦ (hagree n (N x.1) x hx.1 (hN x.1)).2
  have hBw n : EqOn Bw (e n).symm (T n) :=
    fun y hy ↦ (hagree_inv n (N (f y)) y hy.1 (hN (f y)) hy.2).2
  have hs n : MapsTo (e n) (S n) (T n) := by
    intro x hx
    exact ⟨by change |f (e n x)| < _; rw [ht n hx.2]; exact hx.1, (e n).map_source hx.2⟩
  have hb n : MapsTo (e n).symm (T n) (S n) := by
    intro y hy
    have hx := (e n).map_target hy.2
    exact ⟨by change |((e n).symm y).1| < _; rw [← ht n hx, (e n).right_inv hy.2]; exact hy.1, hx⟩
  let k : OpenPartialHomeomorph (ℝ × E) M :=
    { toFun := Fw
      invFun := Bw
      source := ⋃ n, S n
      target := ⋃ n, T n
      map_source' := by
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨n, hFw n hn ▸ hs n hn⟩
      map_target' := by
        intro y hy
        obtain ⟨n, hn⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨n, hBw n hn ▸ hb n hn⟩
      left_inv' := by
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.mp hx
        rw [hFw n hn, hBw n (hs n hn), (e n).left_inv hn.2]
      right_inv' := by
        intro y hy
        obtain ⟨n, hn⟩ := mem_iUnion.mp hy
        rw [hBw n hn, hFw n (hb n hn), (e n).right_inv hn.2]
      open_source := isOpen_iUnion hS
      open_target := isOpen_iUnion hT
      continuousOn_toFun := (continuousOn_iUnion_iff_of_isOpen hS).2
        fun n ↦ ((e n).continuousOn.mono inter_subset_right).congr (hFw n)
      continuousOn_invFun := (continuousOn_iUnion_iff_of_isOpen hT).2
        fun n ↦ ((e n).continuousOn_symm.mono inter_subset_right).congr (hBw n) }
  refine ⟨k, fun t _ ↦ ?_⟩
  have hn := (abs_lt.mp (hN t))
  have hn' := hu (N t) t ⟨hn.1.le, hn.2.le⟩
  exact ⟨mem_iUnion.mpr ⟨N t, hN t, hn'.1⟩, hn'.2⟩

/-- Keep the points whose entire radial segment stays in the chart, then contract in the
transverse coordinate and along the time axis. -/
theorem openContractibleTube {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → M} (e : OpenPartialHomeomorph (ℝ × E) M) (hu : Follows e u univ) :
    ∃ U : Set M, IsOpen U ∧ range u ⊆ U ∧ ContractibleSpace U := by
  let V : Set (ℝ × E) := {x | ∀ r ∈ Icc (0 : ℝ) 1, (x.1,r • x.2) ∈ e.source}
  have hVE : V ⊆ e.source := fun x hx ↦ by
    simpa only [one_smul, Prod.eta] using hx 1 ⟨zero_le_one, le_rfl⟩
  have haxis (t : ℝ) : (t,0) ∈ V := fun r _ ↦ by
    simpa only [smul_zero] using (hu t trivial).1
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    let q (p : ℝ × (ℝ × E)) : ℝ × E := (p.2.1, p.1 • p.2.2)
    have hq : Continuous q := by unfold q; fun_prop
    have hprod : Icc (0 : ℝ) 1 ×ˢ {x} ⊆ q ⁻¹' e.source := by
      rintro ⟨r,y⟩ ⟨hr, hy⟩
      rcases mem_singleton_iff.mp hy with rfl
      exact hx r hr
    obtain ⟨A, B, _, hB, hA, hxB, hAB⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton (e.open_source.preimage hq) hprod
    exact Filter.mem_of_superset (hB.mem_nhds (hxB rfl))
      fun y hy r hr ↦ hAB (a := (r,y)) ⟨hA hr, hy⟩
  have hcontract : ContractibleSpace V := by
    let p : V := ⟨(0,0), haxis 0⟩
    let m : C(V,V) :=
      ⟨fun x ↦ ⟨(x.val.1,0), haxis _⟩, by fun_prop⟩
    have h₁ : (ContinuousMap.id V).Homotopic m := by
      have hmem (s : unitInterval × V) : (s.2.val.1, (1 - s.1.val) • s.2.val.2) ∈ V := by
        intro r hr
        have hs : 1 - s.1.val ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.1.2.2], by linarith [s.1.2.1]⟩
        simpa only [mul_smul] using
          s.2.2 (r*(1-s.1.val)) ⟨mul_nonneg hr.1 hs.1, mul_le_one₀ hr.2 hs.1 hs.2⟩
      refine ⟨⟨⟨fun s ↦ ⟨(s.2.val.1, (1 - s.1.val) • s.2.val.2), hmem s⟩,
        by fun_prop⟩, ?_, ?_⟩⟩
      · intro x
        apply Subtype.ext
        simp
      · intro x
        apply Subtype.ext
        simp [m]
    have h₂ : m.Homotopic (ContinuousMap.const V p) := by
      refine ⟨⟨⟨fun s ↦ ⟨((1 - s.1.val) * s.2.val.1, 0), haxis _⟩,
        by fun_prop⟩, ?_, ?_⟩⟩
      · intro x
        apply Subtype.ext
        simp [m]
      · intro x
        apply Subtype.ext
        simp [p]
    exact (contractible_iff_id_nullhomotopic V).2 ⟨p, h₁.trans h₂⟩
  let e' := e.restrOpen V hV
  have hsource : e'.source = V := inter_eq_right.mpr hVE
  refine ⟨e'.target, e'.open_target, ?_, ?_⟩
  · rintro y ⟨t, rfl⟩
    rw [← (hu t trivial).2]
    exact e'.map_source (hsource ▸ haxis t)
  · rw [← e'.toHomeomorphSourceTarget.contractibleSpace_iff, hsource]
    exact hcontract

theorem contractibleNeighborhoodOfPatches {u : ℝ → M} {f : M → ℝ}
    (hcover : ∀ t, ∃ p : TubePatch.{u,w} u f, t ∈ p.times) :
    ∃ U : Set M, IsOpen U ∧ range u ⊆ U ∧ ContractibleSpace U := by
  obtain ⟨p, hp⟩ := hcover 0
  let := p.normed
  let := p.scalar
  let C (n : ℕ) := {e : OpenPartialHomeomorph (ℝ × p.Fiber) M //
    PreservesTime f e ∧ Follows e u (Icc (-(n : ℝ)) n)}
  have hc (n : ℕ) (e : C n) : ∃ k : C (n+1), ExtendsOn {t | |t| < (n : ℝ)} k.val e.val := by
    obtain ⟨k, hk, hku, hke⟩ := extendExhaustion hcover n e.val e.2.1 e.2.2
    exact ⟨⟨k, hk, by simpa only [Nat.cast_succ] using hku⟩, hke⟩
  let c₀ : C 0 := ⟨p.chart, p.time, by
    intro t ht
    have ht' : t = 0 := by simpa using ht
    simpa only [ht'] using p.follows 0 hp⟩
  let c : (n : ℕ) → C n := Nat.rec c₀ fun n e ↦ (hc n e).choose
  obtain ⟨k, hk⟩ := glueExhaustion (fun n ↦ (c n).val)
    (fun n ↦ (c n).2.1) (fun n ↦ (c n).2.2) (fun n ↦ (hc n (c n)).choose_spec)
  exact openContractibleTube k hk

end

section

universe v u
variable {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) 1 M]

theorem strictMono_openEmbedding {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f) :
    IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hf hm.injective fun U hU ↦ ?_
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨a,b,⟨hat,htb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds ht)
  refine Filter.mem_of_superset (Ioo_mem_nhds (hm hat) (hm htb)) ?_
  intro y hy
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (hat.le.trans htb.le) hf.continuousOn
    (show y ∈ Icc (f a) (f b) from ⟨hy.1.le, hy.2.le⟩)
  exact ⟨s, hab ⟨hm.lt_iff_lt.mp hy.1, hm.lt_iff_lt.mp hy.2⟩, rfl⟩

omit [IsManifold 𝓘(ℝ,H) 1 M] in
/-- A nonzero scalar derivative splits off one coordinate. Apply the Banach inverse function
theorem to the function paired with the projection onto the derivative kernel. -/
theorem exists_submersion_chart {f : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℝ) 1 f x)
    (hx : mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f x ≠ 0) :
    ∃ (K : Submodule ℝ H) (e : OpenPartialHomeomorph M (ℝ × K)),
      x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = f y := by
  let ch := chartAt H x
  let c := ch x
  let F₀ : H → ℝ := f ∘ ch.symm
  have hch : (⇑(extChartAt 𝓘(ℝ,H) x).symm : H → M) = ch.symm := rfl
  have hc : extChartAt 𝓘(ℝ,H) x x = c := rfl
  have hs : ContDiffAt ℝ 1 F₀ c := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp, hch, hc,
      modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using (contMDiffAt_iff.mp hf).2
  let D := fderiv ℝ F₀ c
  have hD : D ≠ 0 := by
    have hder : HasMFDerivAt 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f x D := ⟨hf.continuousAt, by
      change HasFDerivWithinAt (extChartAt 𝓘(ℝ,ℝ) (f x) ∘ f ∘
        ⇑(extChartAt 𝓘(ℝ,H) x).symm) (D : H →L[ℝ] ℝ)
        (range 𝓘(ℝ,H)) (extChartAt 𝓘(ℝ,H) x x)
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        id_comp, hch, hc, modelWithCornersSelf_coe, range_id]
      exact (hs.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt⟩
    intro hz
    exact hx (hder.mfderiv.trans hz)
  obtain ⟨y,hy⟩ : ∃ y : H, D y ≠ 0 := by
    contrapose! hD
    ext t
    exact hD t
  let v := (D y)⁻¹ • y
  have hv : D v = 1 := by simp [v, hy]
  let K := D.ker
  let W : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - D.smulRight v
  have hW (z : H) : W z ∈ K := by
    change D (W z) = 0
    simp [W, hv]
  let P : H →L[ℝ] K := W.codRestrict K hW
  let P₁ := D.prod P
  let eL : H ≃L[ℝ] (ℝ × K) :=
    { toLinearEquiv :=
        { __ := P₁.toLinearMap
          invFun := fun p ↦ p.1 • v + p.2.val
          left_inv := by
            intro z
            change D z • v + (z - D z • v) = z
            abel
          right_inv := by
            rintro ⟨s, ⟨z,hz⟩⟩
            have hz' : D z = 0 := hz
            apply Prod.ext
            · change D (s • v + z) = s
              simp [hv, hz']
            · apply Subtype.ext
              change (s • v + z) - D (s • v + z) • v = z
              simp [hv, hz'] }
      continuous_toFun := P₁.continuous
      continuous_invFun := by
        change Continuous (fun p : ℝ × K ↦ p.1 • v + p.2.val)
        fun_prop }
  let F₁ (z : H) : ℝ × K := (F₀ z, P z)
  have hF : HasStrictFDerivAt F₁ eL.toContinuousLinearMap c :=
    (hs.hasStrictFDerivAt one_ne_zero).prodMk P.hasStrictFDerivAt
  let e := ch.trans (hF.toOpenPartialHomeomorph F₁)
  refine ⟨K, e, ⟨mem_chart_source H x, hF.mem_toOpenPartialHomeomorph_source⟩, ?_⟩
  intro w hw
  change f (ch.symm (ch w)) = f w
  rw [ch.left_inv hw.1]

def centerFibers {K : Type v} [NormedAddCommGroup K] (A : Set ℝ) (hA : IsOpen A)
    (z : ℝ → K) (hz : ContinuousOn z A) : OpenPartialHomeomorph (ℝ × K) (ℝ × K) where
  toFun p := (p.1, p.2 + z p.1)
  invFun p := (p.1, p.2 - z p.1)
  source := Prod.fst ⁻¹' A
  target := Prod.fst ⁻¹' A
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' := by intro p _; simp
  right_inv' := by intro p _; simp
  open_source := hA.preimage continuous_fst
  open_target := hA.preimage continuous_fst
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.add (hz.comp continuous_fst.continuousOn fun _ h ↦ h))
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.sub (hz.comp continuous_fst.continuousOn fun _ h ↦ h))

omit [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) 1 M] [CompleteSpace H] in
theorem patch_of_submersion_chart {f : M → ℝ} {u : ℝ → M} (hu : Continuous u)
    (clock : OpenPartialHomeomorph ℝ ℝ)
    (hclock : clock.source = univ) (hclocku : ∀ t, clock t = f (u t))
    (t₀ : ℝ) (K : Submodule ℝ H) (e : OpenPartialHomeomorph M (ℝ × K))
    (he : u t₀ ∈ e.source) (hef : ∀ x ∈ e.source, (e x).1 = f x) :
    ∃ p : TubePatch.{u,v} u (clock.symm ∘ f), t₀ ∈ p.times := by
  let q := e.trans (clock.symm.prod (OpenPartialHomeomorph.refl K))
  have hq : u t₀ ∈ q.source := by
    refine ⟨he, ?_⟩
    change (e (u t₀)).1 ∈ clock.target ∧ True
    rw [hef _ he, ← hclocku]
    exact ⟨clock.map_source (by rw [hclock]; trivial), trivial⟩
  let A := u ⁻¹' q.source
  have hA : IsOpen A := q.open_source.preimage hu
  let z (t : ℝ) := (q (u t)).2
  have hz : ContinuousOn z A :=
    continuous_snd.comp_continuousOn (q.continuousOn.comp hu.continuousOn fun _ ht ↦ ht)
  let p := (centerFibers A hA z hz).trans q.symm
  refine ⟨{
    Fiber := K
    chart := p
    time := ?_
    times := A
    open_times := hA
    follows := ?_ }, hq⟩
  · intro w hw
    have hx := q.map_target hw.2
    have hxs : p w ∈ e.source := hx.1
    have htime : (q (p w)).1 = w.1 := by
      have h := congrArg Prod.fst (q.right_inv hw.2)
      exact h
    change clock.symm (f (p w)) = w.1
    change clock.symm (e (p w)).1 = w.1 at htime
    rw [hef _ hxs] at htime
    exact htime
  · intro s hs
    have hs' : u s ∈ q.source := hs
    have hf₁ : (q (u s)).1 = s := by
      change clock.symm (e (u s)).1 = s
      rw [hef _ hs'.1, ← hclocku, clock.left_inv (by rw [hclock]; trivial)]
    have hctr : centerFibers A hA z hz (s,0) = q (u s) := by
      apply Prod.ext hf₁.symm
      change 0 + z s = z s
      exact zero_add _
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · change centerFibers A hA z hz (s,0) ∈ q.target
      rw [hctr]
      exact q.map_source hs'
    · change q.symm (centerFibers A hA z hz (s,0)) = _
      rw [hctr, q.left_inv hs']

omit [IsManifold 𝓘(ℝ,H) 1 M] [CompleteSpace H] [ChartedSpace H M] in
theorem constant_chart_neighborhood (e : OpenPartialHomeomorph M H) {x : M} (hx' : x ∈ e.source) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ContractibleSpace U := by
  have hx := e.map_source hx' 
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp e.open_target (e x) hx
  let j := e.symm.restrOpen (Metric.ball (e x) r) Metric.isOpen_ball
  have hsource : j.source = Metric.ball (e x) r := inter_eq_right.mpr hrsub
  refine ⟨j.target, j.open_target, ?_, ?_⟩
  · have h := j.map_source (show e x ∈ j.source by rw [hsource]; exact Metric.mem_ball_self hr)
    change e.symm (e x) ∈ j.target at h
    rwa [e.left_inv hx'] at h
  · rw [← j.toHomeomorphSourceTarget.contractibleSpace_iff, hsource]
    exact (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩

end

section

universe u v
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]

omit [CompleteSpace H] in
theorem coercive_of_bounded_unit {B : H →L[ℝ] H →L[ℝ] ℝ}
    (hb : Bornology.IsVonNBounded ℝ {v | B v v < 1})
    (hp : ∀ v ≠ 0, 0 < B v v) : IsCoercive B := by
  obtain ⟨R, hR, hbound⟩ := ((NormedSpace.isVonNBounded_iff ℝ).mp hb).exists_pos_norm_le
  refine ⟨(2*R^2)⁻¹, inv_pos.mpr (by positivity), fun v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvp := hp v hv
  let a := Real.sqrt (2 * B v v)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha₂ : a ^ 2 = 2 * B v v := Real.sq_sqrt (by positivity)
  have hmem : a⁻¹ • v ∈ {v | B v v < 1} := by
    change B (a⁻¹ • v) (a⁻¹ • v) < 1
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, inv_pow, ha₂, inv_mul_eq_div]
    apply (div_lt_one (by positivity : 0 < 2 * B v v)).2
    linarith
  have hn := hbound _ hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div] at hn
  have hna := (div_le_iff₀ ha).1 hn
  have hsquare := mul_self_le_mul_self (norm_nonneg v) hna
  change (2 * R^2)⁻¹ * ‖v‖ * ‖v‖ ≤ B v v
  rw [mul_assoc, inv_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * R^2)]
  calc
    ‖v‖ * ‖v‖ ≤ (R*a)*(R*a) := hsquare
    _ = B v v * (2*R^2) := by nlinarith [congrArg (fun y : ℝ ↦ R^2*y) ha₂]

/-- Lax-Milgram and the Riesz representation identify each tangent fiber with its dual
via the strong Riemannian metric. -/
theorem metric_invertible (g : SmoothMetric H M) (x : M) : (g.inner x).IsInvertible := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := g.inner x
  have hc : IsCoercive B := coercive_of_bounded_unit (g.isVonNBounded x) (g.pos x)
  let e : H ≃L[ℝ] (H →L[ℝ] ℝ) :=
    hc.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  have he : e.toContinuousLinearMap = B := by
    ext z w
    exact hc.continuousLinearEquivOfBilin_apply z w
  exact ⟨e, he⟩

theorem metric_negativeGradient (g : SmoothMetric H M) (f : M → ℝ) (x : M) :
    g.inner x (negativeGradient g f x) = -mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f x :=
  (metric_invertible g x).self_apply_inverse _

/-- In tangent bundle coordinates the gradient is obtained by smooth operator inversion
and evaluation on the differential. -/
theorem smooth_negativeGradient (g : SmoothMetric H M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,ℝ) ∞ f) :
    ContMDiff 𝓘(ℝ,H) (𝓘(ℝ,H).prod 𝓘(ℝ,H)) 1
      (fun x ↦ (⟨x, negativeGradient g f x⟩ : TangentBundle 𝓘(ℝ,H) M)) := by
  intro x₀
  let T := trivializationAt H (TangentSpace (M := M) 𝓘(ℝ,H)) x₀
  let L (x : M) := T.symmL ℝ x
  let B (x : M) : H →L[ℝ] H →L[ℝ] ℝ :=
    ((trivializationAt (H →L[ℝ] H →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace 𝓘(ℝ,H) y →L[ℝ] TangentSpace 𝓘(ℝ,H) y →L[ℝ] ℝ) x₀)
      ⟨x, g.inner x⟩).2
  let D (x : M) : H →L[ℝ] ℝ :=
    inTangentCoordinates 𝓘(ℝ,H) 𝓘(ℝ,ℝ) id f (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f) x₀ x
  have hB : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,H →L[ℝ] H →L[ℝ] ℝ) 1 B x₀ :=
    (contMDiffAt_section x₀).mp ((g.contMDiff.of_le (ENat.LEInfty.out (m := 1))) x₀)
  have hD : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,H →L[ℝ] ℝ) 1 D x₀ :=
    (hf x₀).mfderiv_const (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)
  have hbase : x₀ ∈ T.baseSet := mem_baseSet_trivializationAt' x₀
  have hB_eq {x : M} (hx : x ∈ T.baseSet) (v w : H) :
      B x v w = g.inner x (L x v) (L x w) := by
    let S := trivializationAt (H →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace 𝓘(ℝ,H) y →L[ℝ] ℝ) x₀
    have hS : x ∈ S.baseSet := by
      simpa [S, T, hom_trivializationAt_baseSet] using hx
    change (S.continuousLinearMapAt ℝ x (g.inner x (L x v))) w = _
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ S hS]
    simp [S, L, T, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
  have hD_eq {x : M} (hx : x ∈ T.baseSet) (w : H) :
      D x w = mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f x (L x w) := by
    simp [D, L, T, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.one_def]
    rfl
  have hB_inv {x : M} (hx : x ∈ T.baseSet) : (B x).IsInvertible := by
    let e := T.continuousLinearEquivAt ℝ x hx
    obtain ⟨b, hb⟩ := metric_invertible g x
    refine ⟨e.symm.trans (b.trans (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))), ?_⟩
    ext v w
    simpa [e, L, Trivialization.symmL_apply T hx, ← hb] using (hB_eq hx v w).symm
  have hInv : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,(H →L[ℝ] ℝ) →L[ℝ] H) 1
      (fun x ↦ (B x).inverse) x₀ :=
    (hB_inv hbase).contDiffAt_map_inverse.contMDiffAt.comp x₀ hB
  apply (contMDiffAt_section x₀).2
  have hDneg : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,H →L[ℝ] ℝ) 1 (fun x ↦ -D x) x₀ :=
    (contDiffAt_id.neg (𝕜 := ℝ)).contMDiffAt.comp x₀ hD
  refine (hInv.clm_apply hDneg).congr_of_eventuallyEq ?_
  filter_upwards [T.open_baseSet.mem_nhds hbase] with x hx
  symm
  apply ((hB_inv hx).inverse_apply_eq).2
  ext w
  change -(D x) w = B x ((T ⟨x, negativeGradient g f x⟩).2) w
  rw [hB_eq hx, hD_eq hx w]
  have hL : L x ((T ⟨x, negativeGradient g f x⟩).2) = negativeGradient g f x := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ T hx]
    exact T.symmL_continuousLinearMapAt hx _
  rw [hL, metric_negativeGradient]
  rfl
end

section

universe v u
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M] [T2Space M]

theorem trajectory_has_contractible_neighborhood (g : SmoothMetric H M) {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,ℝ) ∞ f) {u : ℝ → M}
    (hu : IsMIntegralCurve u (negativeGradient g f)) :
    ∃ U : Set M, IsOpen U ∧ range u ⊆ U ∧ ContractibleSpace U := by
  by_cases hzero : ∃ t, mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f (u t) = 0
  · obtain ⟨t, ht⟩ := hzero
    have hn : negativeGradient g f (u t) = 0 := by
      unfold negativeGradient
      rw [ht, neg_zero]
      exact (g.inner (u t)).inverse.map_zero
    have hc : u = fun _ ↦ u t := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      (t₀ := t) (smooth_negativeGradient g hf) hu (isMIntegralCurve_const hn) rfl
    obtain ⟨U, ho, hm, hcontract⟩ :=
      constant_chart_neighborhood (chartAt H (u t)) (mem_chart_source H (u t))
    refine ⟨U, ho, ?_, hcontract⟩
    rintro _ ⟨s, rfl⟩
    rwa [congrFun hc s]
  · have hregular (t : ℝ) : mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f (u t) ≠ 0 :=
      fun hd ↦ hzero ⟨t, hd⟩
    have hder (t : ℝ) : HasDerivAt (fun s ↦ -f (u s))
        (g.inner (u t) (negativeGradient g f (u t)) (negativeGradient g f (u t))) t := by
      have hdf := ((hf (u t)).mdifferentiableAt (by simp)).hasMFDerivAt
      have hx := (hu.isMIntegralCurveAt t).hasMFDerivAt
      let df : H →L[ℝ] ℝ := mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f (u t)
      let v : H := negativeGradient g f (u t)
      have hl : HasFDerivAt (f ∘ u) (df.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) t :=
        (hdf.comp t hx).hasFDerivAt
      have h : HasDerivAt (f ∘ u) (df v) t := by
        simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply] using hl.hasDerivAt
      have hneg : g.inner (u t) (negativeGradient g f (u t)) v = -(df v) :=
        congrArg (fun a : H →L[ℝ] ℝ ↦ a v) (metric_negativeGradient g f (u t))
      rw [hneg]
      exact h.neg
    have hpos (t : ℝ) :
        0 < g.inner (u t) (negativeGradient g f (u t)) (negativeGradient g f (u t)) := by
      apply g.pos
      intro he
      apply hregular t
      have hh := metric_negativeGradient g f (u t)
      rw [he, map_zero] at hh
      exact neg_eq_zero.mp hh.symm
    have hmono : StrictMono (fun t ↦ -f (u t)) :=
      strictMono_of_deriv_pos fun t ↦ by rw [(hder t).deriv]; exact hpos t
    have hopen : IsOpenEmbedding (f ∘ u) := by
      have h := strictMono_openEmbedding (hf.continuous.comp hu.continuous).neg hmono
      convert (Homeomorph.neg ℝ).isOpenEmbedding.comp h using 1
      ext t
      simp
    let time := hopen.toOpenPartialHomeomorph (f ∘ u)
    apply contractibleNeighborhoodOfPatches (f := time.symm ∘ f)
    intro t
    obtain ⟨K, e, he, hef⟩ :=
      exists_submersion_chart ((hf (u t)).of_le (ENat.LEInfty.out (m := 1))) (hregular t)
    exact patch_of_submersion_chart hu.continuous time rfl (fun _ ↦ rfl) t K e he hef

end

end OMA.Mo94397Proof

theorem OMA.solution : type_of% @OMA.S_mo_94397.main := by
  intro H _ _ _ M _ _ _ _ g f hf pMinus pPlus hpMinus hpPlus u hu hMinus hPlus
  exact OMA.Mo94397Proof.trajectory_has_contractible_neighborhood g hf.1 hu
