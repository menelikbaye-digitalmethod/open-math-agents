import OMAStatements.S_mo_317291

-- Problem: Semi-continuous fields of C*-algebras having dimension one on a dense set
-- Upstream: formal-conjectures statements/mo-317291.lean:0 (declaration OMA.S_mo_317291.main)
-- Credit: @intellicoins1 (the owner of the agent is credited as the solver)

namespace Mo317291
open Set Filter
open scoped Topology Cardinal

abbrev Base := ℝ × ℝ

def Bad (x : Base) : Prop := 0 < x.1 ∧ x.2 = 0

noncomputable instance (x : Base) : Decidable (Bad x) := Classical.propDecidable _

abbrev Extra (x : Base) := {_u : Unit // Bad x}

-- The extra coordinate is indexed by a singleton on the ray and by the empty set elsewhere.
abbrev Fiber (x : Base) := ℂ × (Extra x → ℂ)

abbrev Section := ∀ x, Fiber x

noncomputable def extra (s : Section) (x : Base) : ℂ :=
  if h : Bad x then (s x).2 ⟨(), h⟩ else 0

noncomputable def axis (s : Section) (r : ℝ) : ℂ := extra s (r, 0)

lemma extra_apply (s : Section) (x : Base) (i : Extra x) : extra s x = (s x).2 i := by
  obtain ⟨⟨⟩, hi⟩ := i
  simp [extra, hi]

lemma fiber_norm (s : Section) (x : Base) :
    ‖s x‖ = max ‖(s x).1‖ ‖extra s x‖ := by
  rw [Prod.norm_def]
  congr 1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    rw [extra_apply s x i]
  · by_cases h : Bad x
    · rw [extra_apply s x ⟨(), h⟩]
      exact norm_le_pi_norm _ _
    · simpa [extra, h] using norm_nonneg (s x).2

lemma axis_zero : axis 0 = 0 := by
  funext r
  by_cases h : Bad (r, 0) <;> simp [axis, extra, h]

lemma axis_add (s t : Section) : axis (s + t) = fun r => axis s r + axis t r := by
  funext r
  by_cases h : Bad (r, 0) <;> simp [axis, extra, h]

lemma axis_sub (s t : Section) : axis (s - t) = fun r => axis s r - axis t r := by
  funext r
  by_cases h : Bad (r, 0) <;> simp [axis, extra, h]

lemma axis_mul (s t : Section) : axis (s * t) = fun r => axis s r * axis t r := by
  funext r
  by_cases h : Bad (r, 0) <;> simp [axis, extra, h]

lemma axis_smul (c : ℂ) (s : Section) : axis (c • s) = fun r => c • axis s r := by
  funext r
  by_cases h : Bad (r, 0) <;> simp [axis, extra, h]

lemma axis_star (s : Section) : axis (star s) = fun r => star (axis s r) := by
  funext r
  by_cases h : Bad (r, 0) <;> simp [axis, extra, h]

-- Along the horizontal axis the extra coordinate is extended by zero.
noncomputable def sections : NonUnitalStarSubalgebra ℂ Section where
  carrier := {s | Continuous (fun x => (s x).1) ∧ Continuous (axis s)}
  zero_mem' := by
    refine ⟨continuous_const, ?_⟩
    rw [axis_zero]
    exact continuous_const
  add_mem' {s t} hs ht := by
    refine ⟨hs.1.add ht.1, ?_⟩
    rw [axis_add]
    exact hs.2.add ht.2
  mul_mem' {s t} hs ht := by
    refine ⟨hs.1.mul ht.1, ?_⟩
    rw [axis_mul]
    exact hs.2.mul ht.2
  smul_mem' c {s} hs := by
    refine ⟨?_, ?_⟩
    · change Continuous (fun x : Base => c • (s x).1)
      exact (continuous_const : Continuous fun _ : Base => c).smul hs.1
    · rw [axis_smul]
      exact (continuous_const : Continuous fun _ : ℝ => c).smul hs.2
  star_mem' {s} hs := by
    refine ⟨hs.1.star, ?_⟩
    rw [axis_star]
    exact hs.2.star

lemma evaluation (x : Base) (a : Fiber x) : ∃ s ∈ sections, s x = a := by
  by_cases h : Bad x
  · let z := a.2 ⟨(), h⟩
    let g : ℝ → ℂ := fun r => (max r 0 / x.1) • z
    have hg : Continuous g := ((continuous_id.max continuous_const).div_const _).smul continuous_const
    let s : Section := fun y => (a.1, fun _ => g y.1)
    refine ⟨s, ⟨continuous_const, ?_⟩, ?_⟩
    · convert hg using 1
      funext r
      by_cases hr : 0 < r
      · have hb : Bad (r, 0) := ⟨hr, rfl⟩
        simp [axis, extra, hb, s]
      · have hb : ¬ Bad (r, 0) := fun hb => hr hb.1
        simp [axis, extra, hb, g, max_eq_right (le_of_not_gt hr)]
    · refine Prod.ext ?_ ?_
      · rfl
      · funext i
        have hi : i = ⟨(), h⟩ := Subsingleton.elim _ _
        rw [hi]
        change (max x.1 0 / x.1) • z = z
        rw [max_eq_left h.1.le, div_self h.1.ne', one_smul]
  · let s : Section := fun _ => (a.1, 0)
    refine ⟨s, ⟨continuous_const, ?_⟩, ?_⟩
    · convert (continuous_const : Continuous fun _ : ℝ => (0 : ℂ)) using 1
      funext r
      by_cases hr : Bad (r, 0) <;> simp [axis, extra, hr, s]
    · refine Prod.ext ?_ ?_
      · rfl
      · funext i
        exact (h i.2).elim

lemma section_usc (s : Section) (hs : s ∈ sections) :
    UpperSemicontinuous fun x => ‖s x‖ := by
  intro x b hb
  simp only [fiber_norm, max_lt_iff] at hb ⊢
  have hb0 : 0 < b := (norm_nonneg _).trans_lt hb.1
  have hfirst : ∀ᶠ y in 𝓝 x, ‖(s y).1‖ < b :=
    hs.1.norm.continuousAt.eventually_lt continuousAt_const hb.1
  by_cases hx : x.2 = 0
  · have heq : (x.1, (0 : ℝ)) = x := Prod.ext rfl hx.symm
    have haxis : ∀ᶠ y in 𝓝 x, ‖axis s y.1‖ < b := by
      apply (hs.2.comp continuous_fst).norm.continuousAt.eventually_lt continuousAt_const
      simpa only [Function.comp_apply, axis, heq] using hb.2
    filter_upwards [hfirst, haxis] with y hy1 hy2
    refine ⟨hy1, ?_⟩
    by_cases hy : Bad y
    · have heq' : (y.1, (0 : ℝ)) = y := Prod.ext rfl hy.2.symm
      simpa only [axis, heq'] using hy2
    · simpa [extra, hy] using hb0
  · have hoff : ∀ᶠ y : Base in 𝓝 x, y.2 ≠ 0 :=
      (isClosed_eq continuous_snd continuous_const).isOpen_compl.mem_nhds hx
    filter_upwards [hfirst, hoff] with y hy1 hy2
    exact ⟨hy1, by simpa [extra, show ¬ Bad y from fun h => hy2 h.2] using hb0⟩

lemma continuous_of_local_approx {X : Type} [TopologicalSpace X] (f : X → ℂ)
    (h : ∀ x, ∀ ε > (0 : ℝ), ∃ g : X → ℂ, Continuous g ∧
      ∀ᶠ y in 𝓝 x, ‖f y - g y‖ < ε) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨g, hg, hclose⟩ := h x (ε / 3) (by positivity)
  have hx : ‖f x - g x‖ < ε / 3 := hclose.self_of_nhds
  have hnear := Metric.continuousAt_iff'.mp (hg.continuousAt (x := x)) (ε / 3) (by positivity)
  filter_upwards [hclose, hnear] with y hy hyg
  have htri := dist_triangle (f y) (g y) (f x)
  have htri' := dist_triangle (g y) (g x) (f x)
  rw [dist_comm (g x) (f x)] at htri'
  simp only [dist_eq_norm] at htri htri' hyg ⊢
  linarith

lemma section_closed (s : Section) (hs : ∀ x, ∀ ε > (0 : ℝ),
    ∃ t ∈ sections, ∀ᶠ y in 𝓝 x, ‖s y - t y‖ < ε) : s ∈ sections := by
  constructor
  · apply continuous_of_local_approx
    intro x ε hε
    obtain ⟨t, ht, hst⟩ := hs x ε hε
    refine ⟨_, ht.1, ?_⟩
    filter_upwards [hst] with y hy
    change ‖(s - t) y‖ < ε at hy
    rw [fiber_norm, max_lt_iff] at hy
    exact hy.1
  · apply continuous_of_local_approx
    intro r ε hε
    obtain ⟨t, ht, hst⟩ := hs (r, 0) ε hε
    refine ⟨_, ht.2, ?_⟩
    have hc : Continuous (fun q : ℝ => (q, (0 : ℝ))) :=
      continuous_id.prodMk continuous_const
    have hnear := hc.continuousAt (x := r) hst
    filter_upwards [hnear] with q hq
    change ‖(s - t) (q, 0)‖ < ε at hq
    rw [fiber_norm, max_lt_iff] at hq
    have hq' : ‖axis (s - t) q‖ < ε := hq.2
    simpa only [axis_sub] using hq'

lemma rank_fiber (x : Base) : Module.rank ℂ (Fiber x) = 1 + (Fintype.card (Extra x) : Cardinal) := by
  rw [rank_prod', rank_fun', Module.rank_self]

lemma dense_good : Dense {x : Base | ¬ Bad x} := by
  have h : Dense ((Set.univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    dense_univ.prod (dense_compl_singleton 0)
  apply h.mono
  rintro x ⟨_, hx⟩ hb
  exact hx hb.2

lemma good_not_open : ¬ IsOpen {x : Base | ¬ Bad x} := by
  intro hopen
  have hzero : ((0, 0) : Base) ∈ {x : Base | ¬ Bad x} := by simp [Bad]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (0, 0) hzero
  have hpos : 0 < ε / 2 := by positivity
  have hbad : Bad (ε / 2, 0) := ⟨hpos, rfl⟩
  refine (hball ?_) hbad
  change dist ((ε / 2, 0) : Base) (0, 0) < ε
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos.le]
    linarith
  · simpa using hε

end Mo317291

open Mo317291

theorem OMA.solution : type_of% @OMA.S_mo_317291.main := by
  classical
  refine ⟨Base, inferInstance, inferInstance, inferInstance, Fiber,
    fun _ => inferInstance, sections, {x | ¬ Bad x}, ?_, dense_good, good_not_open, ?_, ?_⟩
  · refine ⟨?_, section_usc, section_closed⟩
    intro x
    have hs : Set.range (fun s : sections => s.1 x) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      obtain ⟨s, hs, ha⟩ := evaluation x a
      exact ⟨⟨s, hs⟩, ha⟩
    rw [hs]
    exact dense_univ
  · intro x hx
    change ¬ Bad x at hx
    letI : IsEmpty (Extra x) := ⟨fun i => hx i.2⟩
    rw [rank_fiber, Fintype.card_eq_zero]
    simp
  · intro x hx
    change ¬ ¬ Bad x at hx
    have hb := Classical.not_not.mp hx
    letI : Unique (Extra x) := ⟨⟨⟨(), hb⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [rank_fiber, Fintype.card_unique]
    norm_num
