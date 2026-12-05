import OMAReductions.R_oeis_a033487_R1

open Set OMA.S_oeis_a033487
open scoped Topology

namespace OMA.A033487Splice

def xy : ℂ ≃ₜ Plane where
  toEquiv := Complex.equivRealProd
  continuous_toFun := Complex.equivRealProdCLM.continuous
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous

lemma range_avoids {k} (D : Drawing k) (v : Vertex k) (e : Edge k)
    (h₀ : e.1.1 ≠ v) (h₁ : e.1.2 ≠ v) : D.pos v ∉ range (D.arc e) := by
  rintro ⟨t, ht⟩
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h | h
  · subst t
    exact h₀ (D.pos_injective ((D.arc e).source.symm.trans ht))
  rcases eq_or_lt_of_le (show t ≤ 1 from le_top) with h' | h'
  · subst t
    exact h₁ (D.pos_injective ((D.arc e).target.symm.trans ht))
  exact D.avoids_vertices e t ⟨h, h'⟩ v ht

/-- Compactness separates the removed vertex from every nonincident edge, other vertex, and old crossing. -/
lemma disk_clear {k} (D : Drawing k) (hD : Admissible D) (v : Vertex k) :
    ∃ r : ℝ, 0 < r ∧
      (∀ p ∈ crossingPoints D, r < dist (xy.symm p) (xy.symm (D.pos v))) ∧
      (∀ w ≠ v, r < dist (xy.symm (D.pos w)) (xy.symm (D.pos v))) ∧
      (∀ e : Edge k, e.1.1 ≠ v → e.1.2 ≠ v →
        ∀ t, r < dist (xy.symm (D.arc e t)) (xy.symm (D.pos v))) := by
  classical
  let F := {e : Edge k // e.1.1 ≠ v ∧ e.1.2 ≠ v}
  let A := ⋃ e : F, range (D.arc e.val)
  let B := D.pos '' ({v}ᶜ : Set (Vertex k))
  have hA : IsClosed A := isClosed_iUnion_of_finite fun e : F =>
    (isCompact_range (D.arc e.val).continuous).isClosed
  have hB : IsClosed B := ((toFinite _).image D.pos).isClosed
  have h₀ : D.pos v ∉ A := by
    simpa [A, F] using fun (e : Edge k) (h₀ : e.1.1 ≠ v) (h₁ : e.1.2 ≠ v) =>
      range_avoids D v e h₀ h₁
  have h₁ : D.pos v ∉ B := by
    rintro ⟨w, hw, h⟩
    exact hw (D.pos_injective h)
  have h₂ : D.pos v ∉ crossingPoints D := by
    rintro ⟨e, f, hef, ⟨t, ht, h⟩, _⟩
    exact D.avoids_vertices e t ht v h
  let U := (A ∪ B ∪ crossingPoints D)ᶜ
  have ho : IsOpen (xy ⁻¹' U) :=
    ((hA.union hB).union hD.1.isClosed).isOpen_compl.preimage xy.continuous
  have hm : xy.symm (D.pos v) ∈ xy ⁻¹' U := by
    simpa [U] using And.intro (And.intro h₀ h₁) h₂
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hm)
  have hh {p : Plane} (hp : p ∈ A ∪ B ∪ crossingPoints D) :
      r < dist (xy.symm p) (xy.symm (D.pos v)) := by
    by_contra! h
    have := hball (show xy.symm p ∈ Metric.closedBall _ r from h)
    exact this (by simpa using hp)
  refine ⟨r, hr, fun p hp => hh (.inr hp), fun w hw => hh (.inl (.inr ⟨w, hw, rfl⟩)), ?_⟩
  intro e he₀ he₁ t
  exact hh (.inl (.inl (mem_iUnion.mpr ⟨(⟨e, he₀, he₁⟩ : F), t, rfl⟩)))

lemma first_entrance (f : unitInterval → ℝ) (hf : Continuous f) {r : ℝ}
    (hs : r < f 0) (he : f 1 < r) :
    ∃ t : unitInterval, t ∈ Ioo 0 1 ∧ f t = r ∧ ∀ u < t, r < f u := by
  let K := {u | f u ≤ r}
  have hK : IsClosed K := isClosed_le hf continuous_const
  obtain ⟨t, ht, hmin⟩ := hK.isCompact.exists_isMinOn (f := id) ⟨1, he.le⟩ continuous_id.continuousOn
  have hleft : ∀ u < t, r < f u := by
    intro u hu
    by_contra! h
    exact hu.not_ge (isMinOn_iff.mp hmin u h)
  have htk : f t ≤ r := ht
  obtain ⟨u, hut, hu⟩ := intermediate_value_Icc' (show 0 ≤ t from bot_le) hf.continuousOn
    (show r ∈ Icc (f t) (f 0) from ⟨htk, hs.le⟩)
  obtain rfl : u = t := le_antisymm hut.2 (isMinOn_iff.mp hmin u hu.le)
  refine ⟨u, ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩, hu, hleft⟩
  · rintro rfl
    exact hs.ne hu.symm
  · rintro rfl
    exact he.ne hu

lemma cut_spoke {k} (D : Drawing k) (v : Vertex k) (e : Edge k) (he : e.1.2 = v)
    (r : ℝ) (hr : 0 < r) (hs : r < dist (xy.symm (D.pos e.1.1)) (xy.symm (D.pos v))) :
    ∃ t : unitInterval, t ∈ Ioo 0 1 ∧ dist (xy.symm (D.arc e t)) (xy.symm (D.pos v)) = r ∧
      ∀ u < t, r < dist (xy.symm (D.arc e u)) (xy.symm (D.pos v)) := by
  apply first_entrance
  · exact (xy.symm.continuous.comp (D.arc e).continuous).dist continuous_const
  · simpa using hs
  · simpa [he] using hr

lemma concat_inj {X : Type*} [TopologicalSpace X] {a b c : X}
    (f : Path a b) (g : Path b c) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ s t, f s = g t → s = 1 ∧ t = 0) : Function.Injective (f.trans g) := by
  intro s t he
  simp only [Path.trans_apply] at he
  split at he <;> split at he
  · have h' := congrArg Subtype.val (hf he)
    exact Subtype.ext (by dsimp at h'; linarith)
  · obtain ⟨h₁,h₂⟩ := h _ _ he
    apply_fun Subtype.val at h₁
    apply_fun Subtype.val at h₂
    exact Subtype.ext (by dsimp at h₁ h₂; linarith)
  · obtain ⟨h₁,h₂⟩ := h _ _ he.symm
    apply_fun Subtype.val at h₁
    apply_fun Subtype.val at h₂
    exact Subtype.ext (by dsimp at h₁ h₂; linarith)
  · have h' := congrArg Subtype.val (hg he)
    exact Subtype.ext (by dsimp at h'; linarith)

lemma subpath_inj {X : Type*} [TopologicalSpace X] {a b : X}
    (f : Path a b) (hf : Function.Injective f) {s t : unitInterval} (h : s ≠ t) :
    Function.Injective (f.subpath s t) := by
  intro u v he
  have hh := congrArg Subtype.val (hf he)
  change (1-u.val)*s.val + u.val*t.val = (1-v.val)*s.val + v.val*t.val at hh
  have h' : s.val ≠ t.val := fun heq => h (Subtype.ext heq)
  apply Subtype.ext
  have hh' : (s.val - t.val) * (u.val - v.val) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr h'))

lemma path_interior_range {X : Type*} [TopologicalSpace X] {a b : X}
    (f : Path a b) (hf : Function.Injective f) :
    f '' Ioo 0 1 = range f \ {a,b} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨mem_range_self t, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => ht.1.ne' (hf (h.trans f.source.symm)), fun h => ht.2.ne (hf (h.trans f.target.symm))⟩
  · rintro ⟨⟨t, rfl⟩, h⟩
    refine ⟨t, ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩, rfl⟩
    · rintro rfl
      exact h (by simp)
    · rintro rfl
      exact h (by simp)

lemma cross_germ {A B A' B' : Set Plane} {p : Plane} (h : crossesAt A B p)
    (ha : A =ᶠ[𝓝 p] A') (hb : B =ᶠ[𝓝 p] B') : crossesAt A' B' p := by
  obtain ⟨e, he, hp, hA, hB⟩ := h
  obtain ⟨U, hU, ho, hpu⟩ := mem_nhds_iff.mp (ha.and hb)
  let d := e.restrOpen U ho
  refine ⟨d, ⟨he,hpu⟩, hp, ?_, ?_⟩
  all_goals
    rw [d.image_source_inter_eq']
    ext q
    simp only [mem_inter_iff, mem_preimage, and_congr_right_iff]
    intro hq
    have hq' := d.map_target hq
    change e.symm q ∈ e.source ∩ U at hq'
    have hqe : q ∈ e.target := hq.1
    rw [e.image_source_inter_eq'] at hA hB
    have ha' := Set.ext_iff.mp hA q
    have hb' := Set.ext_iff.mp hB q
    simp only [mem_inter_iff, hqe, true_and, mem_preimage, mem_ofPred_eq] at ha' hb'
    have hz := hU hq'.2
    first | exact hz.1.symm.to_iff.trans ha' | exact hz.2.symm.to_iff.trans hb'

def Traces {X : Type*} [TopologicalSpace X] (a b : X) (S : Set X) : Prop :=
  ∃ f : Path a b, Function.Injective f ∧ range f = S

lemma Traces.join {X : Type*} [TopologicalSpace X] {a b c : X} {S T : Set X}
    (hf : Traces a b S) (hg : Traces b c T) (h : ∀ p ∈ S, p ∈ T → p = b) :
    Traces a c (S ∪ T) := by
  obtain ⟨f, hf, rfl⟩ := hf
  obtain ⟨g, hg, rfl⟩ := hg
  refine ⟨f.trans g, concat_inj _ _ hf hg ?_, f.trans_range g⟩
  intro s t hst
  have he := h (f s) (mem_range_self s) ⟨t, hst.symm⟩
  exact ⟨hf (he.trans f.target.symm), hg (hst.symm.trans (he.trans g.source.symm))⟩

lemma Traces.rev {X : Type*} [TopologicalSpace X] {a b : X} {S : Set X}
    (h : Traces a b S) : Traces b a S := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨f.symm, hf.comp unitInterval.symm_bijective.injective, f.symm_range⟩

lemma Traces.map_on {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : X}
    {S : Set X} (h : Traces a b S) (f : X → Y) (hf : ContinuousOn f S)
    (hi : InjOn f S) : Traces (f a) (f b) (f '' S) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.map' hf, ?_, ?_⟩
  · exact fun u v he => hg (hi (mem_range_self u) (mem_range_self v) he)
  · exact range_comp f g

/-- In coordinates (radius, angle), follow two radii and a circular arc between them. -/
def rail (R a b d : ℝ) : Set Plane :=
  {p | ((p.2 = a ∨ p.2 = b) ∧ d ≤ p.1 ∧ p.1 ≤ R) ∨ (p.1 = d ∧ a ≤ p.2 ∧ p.2 ≤ b)}

lemma real_trace {a b : ℝ} (h : a < b) : Traces a b (Icc a b) :=
  ⟨Path.segment a b, Path.segment_injective_of_ne h.ne, (Path.range_segment a b).trans (segment_eq_Icc h.le)⟩

lemma fixed_snd_trace {a b : ℝ} (h : a < b) (y : ℝ) :
    Traces (a,y) (b,y) {p : Plane | p.2 = y ∧ a ≤ p.1 ∧ p.1 ≤ b} := by
  convert (real_trace h).map_on (fun x => (x,y)) (by fun_prop) (fun u _ v _ he => congrArg Prod.fst he) using 1
  ext ⟨x,z⟩
  simp [and_comm, eq_comm]

lemma fixed_fst_trace {a b : ℝ} (h : a < b) (x : ℝ) :
    Traces (x,a) (x,b) {p : Plane | p.1 = x ∧ a ≤ p.2 ∧ p.2 ≤ b} := by
  convert (real_trace h).map_on (fun y => (x,y)) (by fun_prop) (fun u _ v _ he => congrArg Prod.snd he) using 1
  ext ⟨z,y⟩
  simp [and_comm, eq_comm]

lemma rail_trace {R a b d : ℝ} (ha : a < b) (hd : d < R) :
    Traces (R,a) (R,b) (rail R a b d) := by
  have h₁ := ((fixed_snd_trace hd a).rev).join (fixed_fst_trace ha d) (by
    intro p hp hq
    exact Prod.ext hq.1 hp.1)
  have h₂ := h₁.join (fixed_snd_trace hd b) (by
    intro p hp hq
    rcases hp with hp | hp
    · exact (ha.ne (hp.1.symm.trans hq.1)).elim
    · exact Prod.ext hp.1 hq.1)
  convert h₂ using 1
  ext p
  simp only [rail, mem_union, mem_ofPred_eq]
  tauto

/-- The route with the greater right endpoint runs deeper into the disk.
Its left radial segment is the only part that can meet the shallower route. -/
lemma rail_meet {R a b d A B D : ℝ} (h₀ : a < b)
    (hb : b < B) (hd : D < d) (haA : a ≠ A) (hbA : b ≠ A)
    {p : Plane} (hp : p ∈ rail R a b d) (hq : p ∈ rail R A B D) :
    p = (d,A) ∧ a < A ∧ A < b := by
  rcases hp with ⟨h | h, hl, hu⟩ | ⟨h, hl, hu⟩ <;>
    rcases hq with ⟨h' | h', hl', hu'⟩ | ⟨h', hl', hu'⟩ <;>
    first | exact ⟨Prod.ext h h', lt_of_le_of_ne (h' ▸ hl) haA, lt_of_le_of_ne (h' ▸ hu) hbA.symm⟩
          | exfalso; grind

lemma rail_vertical {R a b d : ℝ} {p : Plane} (hl : a < p.2) (hr : p.2 < b) :
    rail R a b d =ᶠ[𝓝 p] {q | q.1 = d} := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hl,
    (isOpen_lt continuous_snd continuous_const).mem_nhds hr] with q h₁ h₂
  change (q ∈ rail R a b d) = (q.1 = d)
  have h₁' : a < q.2 := h₁
  have h₂' : q.2 < b := h₂
  simp [rail, h₁'.ne', h₂'.ne, h₁'.le, h₂'.le]

lemma rail_horizontal {R a b d : ℝ} {p : Plane} (hl : d < p.1) (hr : p.1 < R)
    (hb : p.2 < b) :
    rail R a b d =ᶠ[𝓝 p] {q | q.2 = a} := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hl,
    (isOpen_lt continuous_fst continuous_const).mem_nhds hr,
    (isOpen_lt continuous_snd continuous_const).mem_nhds hb] with q h₁ h₂ h₃
  change (q ∈ rail R a b d) = (q.2 = a)
  have h₁' : d < q.1 := h₁
  have h₂' : q.1 < R := h₂
  have h₃' : q.2 < b := h₃
  simp [rail, h₁'.ne', h₁'.le, h₂'.le, h₃'.ne]

lemma cross_axes (p : Plane) : crossesAt {q : Plane | q.2 = p.2} {q : Plane | q.1 = p.1} p := by
  let e := (Homeomorph.subRight p).toOpenPartialHomeomorph
  refine ⟨e, mem_univ _, sub_self _, ?_, ?_⟩
  all_goals
    rw [e.image_source_inter_eq']
    ext q
    simp [e, Homeomorph.subRight]

lemma cross_swap {A B : Set Plane} {p : Plane} (h : crossesAt A B p) : crossesAt B A p := by
  obtain ⟨e, he, hp, h₁, h₂⟩ := h
  let s := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
  refine ⟨e.trans s, ⟨he, mem_univ _⟩, ?_, ?_, ?_⟩
  · change (e p).swap = _
    simp [hp]
  all_goals
    have hs : (e.trans s).source = e.source := by ext; simp [s]
    rw [hs]
    change (Prod.swap ∘ e) '' _ = _
    rw [image_comp]
    first | rw [h₂] | rw [h₁]
    ext ⟨x,y⟩
    simp [s, Homeomorph.prodComm, and_assoc] <;> grind

lemma rail_proper {R a b d A B D : ℝ} (hab : a < b) (hAB : A < B) (he : d < R)
    (hb : b < B) (hd : D < d) (haA : a ≠ A) (hbA : b ≠ A)
    {p : Plane} (hp : p ∈ rail R a b d) (hq : p ∈ rail R A B D) :
    crossesAt (rail R a b d) (rail R A B D) p := by
  obtain ⟨rfl, h₁, h₂⟩ := rail_meet hab hb hd haA hbA hp hq
  apply cross_germ (cross_swap (cross_axes (d,A)))
  · exact (rail_vertical h₁ h₂).symm
  · exact (rail_horizontal hd he hAB).symm

lemma chart_axis_iff (e : OpenPartialHomeomorph Plane Plane) (S T : Set Plane) :
    e '' (e.source ∩ S) = e.target ∩ T ↔ ∀ q ∈ e.source, (q ∈ S ↔ e q ∈ T) := by
  rw [e.image_source_inter_eq']
  constructor
  · intro h q hq
    have h' := Set.ext_iff.mp h (e q)
    simpa [e.map_source hq, e.left_inv hq] using h'
  · intro h
    ext y
    simp only [mem_inter_iff, mem_preimage, and_congr_right_iff]
    intro hy
    simpa [e.right_inv hy] using h _ (e.map_target hy)

lemma cross_pull (e : OpenPartialHomeomorph Plane Plane) {A B : Set Plane}
    (hA : A ⊆ e.target) (hB : B ⊆ e.target) {p : Plane} (hp : p ∈ e.target)
    (h : crossesAt A B p) : crossesAt (e.symm '' A) (e.symm '' B) (e.symm p) := by
  obtain ⟨c, hc, hc₀, h₁, h₂⟩ := h
  have hh₁ := (chart_axis_iff _ _ _).mp h₁
  have hh₂ := (chart_axis_iff _ _ _).mp h₂
  have mem_im (S : Set Plane) (hs : S ⊆ e.target) (x : Plane) (hx : x ∈ e.source) :
      x ∈ e.symm '' S ↔ e x ∈ S := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [e.right_inv (hs hz)] using hz
    · exact fun h => ⟨e x, h, e.left_inv hx⟩
  refine ⟨e.trans c, ⟨e.map_target hp, ?_⟩, ?_, ?_, ?_⟩
  · simpa [e.right_inv hp] using hc
  · simpa [OpenPartialHomeomorph.trans_apply, e.right_inv hp] using hc₀
  all_goals
    apply (chart_axis_iff _ _ _).mpr
    intro q hq
    rw [mem_im _ (by assumption) q hq.1]
    first | exact hh₁ _ hq.2 | exact hh₂ _ hq.2

lemma Traces.closed {a b : Plane} {S : Set Plane} (h : Traces a b S) : IsClosed S := by
  obtain ⟨f, _, rfl⟩ := h
  exact (isCompact_range f.continuous).isClosed

lemma general_count {m : ℕ} (S : Fin m → Set Plane)
    (hu : ∀ i j, i ≠ j → (S i ∩ S j).Subsingleton) :
    let X := {p | ∃ i j, i ≠ j ∧ p ∈ S i ∩ S j}
    X.Finite ∧ X.ncard ≤ m.choose 2 := by
  classical
  intro X
  let F := (Finset.univ : Finset (Fin m)).powersetCard 2
  have hlookup (p : X) : ∃ i j : Fin m, i ≠ j ∧ p.1 ∈ S i ∩ S j := p.property
  choose i j hij hm using hlookup
  let f (p : X) : F := ⟨{i p, j p}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hij]⟩⟩
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    apply hu (i p) (j p) (hij p) (hm p)
    have hh : ({i p, j p} : Finset _) = {i q, j q} := congrArg Subtype.val h
    have hmem (u : Fin m) (hx : u ∈ ({i p, j p} : Finset _)) : q.val ∈ S u := by
      rw [hh, Finset.mem_insert, Finset.mem_singleton] at hx
      obtain hp | hp := hx
      · simpa [hp] using (hm q).1
      · simpa [hp] using (hm q).2
    exact ⟨hmem _ (by simp), hmem _ (by simp)⟩
  have fin : Finite X := Finite.of_injective f hf
  refine ⟨finite_coe_iff.mp fin, ?_⟩
  have hh := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := F), F, Finset.card_powersetCard] using hh

/-- Rotate polar coordinates so that none of the prescribed boundary points lies on the cut. -/
lemma disk_chart {ι : Type*} [Finite ι] (z : ι → Plane) (o : Plane)
    {R : ℝ} (hR : 0 < R) (hz : ∀ i, dist (xy.symm (z i)) (xy.symm o) = R) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      e.target = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi ∧
      (∀ i, z i ∈ e.source) ∧ ∀ q, (e q).1 = dist (xy.symm q) (xy.symm o) := by
  classical
  let f (q : Plane) := xy.symm q - xy.symm o
  obtain ⟨s, hs⟩ := (finite_range (fun i => -(f (z i)).re / (f (z i)).im)).exists_notMem
  let c : ℂ := s + Complex.I
  have hc : c ≠ 0 := by
    intro h
    simpa [c] using congrArg Complex.im h
  let u : ℂ := c / (‖c‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, hc]
  have hunit : u ≠ 0 := by intro h; simp [h] at hu
  let k := (xy.symm.trans (Homeomorph.subRight (xy.symm o))).trans (Homeomorph.mulLeft₀ u hunit)
  let e := k.transOpenPartialHomeomorph Complex.polarCoord
  have he (q : Plane) : k q = u * f q := rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · ext q
    simp [e, Complex.polarCoord_target]
  · intro i
    change k (z i) ∈ Complex.slitPlane
    apply Complex.mem_slitPlane_iff.mpr
    right
    rw [he, show u * f (z i) = (c * f (z i)) / (‖c‖ : ℂ) by dsimp [u]; ring]
    rw [Complex.div_ofReal_im]
    apply div_ne_zero _ (norm_ne_zero_iff.mpr hc)
    simp only [c, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add, one_mul]
    intro h
    by_cases hy : (f (z i)).im = 0
    · have hx : f (z i) = 0 := Complex.ext (by simpa [hy] using h) hy
      have hnorm : ‖f (z i)‖ = R := (dist_eq_norm _ _).symm.trans (hz i)
      simp [hx] at hnorm
      exact hR.ne hnorm
    · apply hs
      exact ⟨i, (div_eq_iff hy).mpr (by linarith)⟩
  · intro q
    change (Complex.polarCoord (k q)).1 = _
    rw [Complex.polarCoord_apply, he, dist_eq_norm]
    simp [hu, f]

structure Bridges {m : ℕ} (z : Fin m × Bool → Plane) (o : Plane) (R : ℝ) where
  carrier : Fin m → Set Plane
  traces : ∀ i, Traces (z (i,false)) (z (i,true)) (carrier i)
  inside : ∀ i p, p ∈ carrier i → dist (xy.symm p) (xy.symm o) ≤ R
  boundary : ∀ i p, p ∈ carrier i → dist (xy.symm p) (xy.symm o) = R →
    p = z (i,false) ∨ p = z (i,true)
  uniqueMeet : ∀ i j, i ≠ j → (carrier i ∩ carrier j).Subsingleton
  proper : ∀ i j, i ≠ j → ∀ p ∈ carrier i ∩ carrier j, crossesAt (carrier i) (carrier j) p
  noThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ p ∈ carrier i ∩ carrier j, p ∉ carrier k

lemma make_bridges {m : ℕ} (z : Fin m × Bool → Plane) (hz₀ : Function.Injective z)
    (o : Plane) {R : ℝ} (hR : 0 < R) (hz : ∀ i, dist (xy.symm (z i)) (xy.symm o) = R) :
    Nonempty (Bridges z o R) := by
  classical
  obtain ⟨e, het, hes, her⟩ := disk_chart z o hR hz
  let u (i : Fin m × Bool) := (e (z i)).2
  have hp (i) : e (z i) = (R,u i) := Prod.ext ((her _).trans (hz i)) rfl
  have hui : Function.Injective u := by
    intro x y h
    exact hz₀ (e.injOn (hes x) (hes y) (by rw [hp, hp y, h]))
  have hθ (i) : u i ∈ Ioo (-Real.pi) Real.pi := by
    have := e.map_source (hes i)
    rw [het] at this
    exact this.2
  let a (i : Fin m) := min (u (i,false)) (u (i,true))
  let b (i : Fin m) := max (u (i,false)) (u (i,true))
  have ha (i) : ∃ t : Bool, a i = u (i,t) := by rcases min_choice (u (i,false)) (u (i,true)) with h|h; exact ⟨false,h⟩; exact ⟨true,h⟩
  have hb (i) : ∃ t : Bool, b i = u (i,t) := by rcases max_choice (u (i,false)) (u (i,true)) with h|h; exact ⟨false,h⟩; exact ⟨true,h⟩
  have hab (i) : a i < b i := by
    have hn : u (i,false) ≠ u (i,true) := fun h => (by simpa using hui h : False)
    dsimp [a,b]
    grind
  have haθ (i) : a i ∈ Ioo (-Real.pi) Real.pi := by obtain ⟨t,ht⟩ := ha i; rw [ht]; exact hθ _
  have hbθ (i) : b i ∈ Ioo (-Real.pi) Real.pi := by obtain ⟨t,ht⟩ := hb i; rw [ht]; exact hθ _
  have noeq {i j : Fin m} (h : i ≠ j) {x y : ℝ} (hx : ∃ t, x = u (i,t)) (hy : ∃ t, y = u (j,t)) : x ≠ y := by
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact fun he => h (congrArg Prod.fst (hui he))
  have hai : Function.Injective a := fun i j h => Classical.byContradiction fun hn => noeq hn (ha i) (ha j) h
  have hbi : Function.Injective b := fun i j h => Classical.byContradiction fun hn => noeq hn (hb i) (hb j) h
  -- Distinct right endpoints give distinct radii, in reverse order.
  let d (i : Fin m) := R * ((2 * Real.pi - b i) / (4 * Real.pi))
  have hdp (i) : 0 < d i := mul_pos hR (div_pos (by linarith [(hbθ i).2, Real.pi_pos]) (by positivity))
  have hdR (i) : d i < R := by
    apply (mul_lt_iff_lt_one_right hR).mpr
    apply (div_lt_one (by positivity)).mpr
    linarith [(hbθ i).1, Real.pi_pos]
  have hanti {i j} (h : b i < b j) : d j < d i := by
    apply (mul_lt_mul_iff_right₀ hR).mpr
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    linarith
  have hdi : Function.Injective d := by
    intro i j he
    apply hbi
    rcases lt_trichotomy (b i) (b j) with h|h|h
    · exact (he.not_gt (hanti h)).elim
    · exact h
    · exact (he.not_lt (hanti h)).elim
  let T i := rail R (a i) (b i) (d i)
  have bounds {i q} (hq : q ∈ T i) :
      d i ≤ q.1 ∧ q.1 ≤ R ∧ a i ≤ q.2 ∧ q.2 ≤ b i := by
    rcases hq with ⟨h | h, hl, hr⟩ | ⟨h, hl, hr⟩
    · exact ⟨hl, hr, h.ge, h ▸ (hab i).le⟩
    · exact ⟨hl, hr, h ▸ (hab i).le, h.le⟩
    · exact ⟨h.ge, h ▸ (hdR i).le, hl, hr⟩
  have htarg (i) : T i ⊆ e.target := by
    intro q hq
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds hq
    rw [het]
    exact ⟨(hdp i).trans_le h₁, (haθ i).1.trans_le h₃, h₄.trans_lt (hbθ i).2⟩
  let S (i : Fin m) := e.symm '' T i
  have hmem {i p} (h : p ∈ S i) : p ∈ e.source ∧ e p ∈ T i := by
    obtain ⟨q,hq,rfl⟩ := h
    exact ⟨e.map_target (htarg i hq), (e.right_inv (htarg i hq)).symm ▸ hq⟩
  have meet {i j} (h : b i < b j) {q} (hq : q ∈ T i ∩ T j) : q = (d i,a j) :=
    (rail_meet (hab i) h (hanti h) (noeq (hbi.ne_iff.mp h.ne) (ha i) (ha j))
      (noeq (hbi.ne_iff.mp h.ne) (hb i) (ha j)) hq.1 hq.2).1
  have eq_or_eq {i j} (h : i ≠ j) {q} (hi : q ∈ T i) (hj : q ∈ T j) :
      q = (d i,a j) ∨ q = (d j,a i) := by
    rcases lt_or_gt_of_ne (hbi.ne h) with h'|h'
    · exact Or.inl (meet h' ⟨hi,hj⟩)
    · exact Or.inr (meet h' ⟨hj,hi⟩)
  have proper' {i j} (h : b i < b j) {p} (hi : p ∈ S i) (hj : p ∈ S j) :
      crossesAt (S i) (S j) p := by
    have hp := hmem hi
    have hc := rail_proper (hab i) (hab j) (hdR i) h (hanti h)
      (noeq (hbi.ne_iff.mp h.ne) (ha i) (ha j)) (noeq (hbi.ne_iff.mp h.ne) (hb i) (ha j)) hp.2 (hmem hj).2
    have := cross_pull e (htarg i) (htarg j) (e.map_source hp.1) hc
    rwa [e.left_inv hp.1] at this
  refine ⟨⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have htrace := rail_trace (hab i) (hdR i)
    have h : Traces (R,u (i,false)) (R,u (i,true)) (T i) := by
      rcases le_total (u (i,false)) (u (i,true)) with h|h
      · simpa [T,a,b,h] using htrace
      · simpa [T,a,b,h] using htrace.rev
    have hh := h.map_on e.symm (e.continuousOn_symm.mono (htarg i)) (e.symm.injOn.mono (htarg i))
    simpa only [← hp, e.left_inv (hes _)] using hh
  · intro i p hp'
    exact her p ▸ (bounds (hmem hp').2).2.1
  · intro i p hm he
    have he' := (her p).trans he
    obtain ⟨hs, hT⟩ := hmem hm
    have hk : (e p).2 = a i ∨ (e p).2 = b i := by
      rcases hT with ⟨h,_⟩|⟨h,_⟩
      · exact h
      · linarith [hdR i]
    have hz' (t : Bool) (ht : (e p).2 = u (i,t)) : p = z (i,t) :=
      e.injOn hs (hes _) (by rw [hp]; exact Prod.ext he' ht)
    rcases hk with hk|hk
    · obtain ⟨t,ht⟩ := ha i
      cases t <;> first | exact Or.inl (hz' _ (hk.trans ht)) | exact Or.inr (hz' _ (hk.trans ht))
    · obtain ⟨t,ht⟩ := hb i
      cases t <;> first | exact Or.inl (hz' _ (hk.trans ht)) | exact Or.inr (hz' _ (hk.trans ht))
  · intro i j h p hp' q hq'
    apply e.injOn (hmem hp'.1).1 (hmem hq'.1).1
    rcases lt_or_gt_of_ne (hbi.ne h) with h'|h'
    · exact (meet h' ⟨(hmem hp'.1).2,(hmem hp'.2).2⟩).trans (meet h' ⟨(hmem hq'.1).2,(hmem hq'.2).2⟩).symm
    · exact (meet h' ⟨(hmem hp'.2).2,(hmem hp'.1).2⟩).trans (meet h' ⟨(hmem hq'.2).2,(hmem hq'.1).2⟩).symm
  · intro i j h p hp'
    rcases lt_or_gt_of_ne (hbi.ne h) with h'|h'
    · exact proper' h' hp'.1 hp'.2
    · exact cross_swap (proper' h' hp'.2 hp'.1)
  · intro i j k hij hjk hik p hh hk
    have hh₁ := eq_or_eq hij (hmem hh.1).2 (hmem hh.2).2
    have hh₂ := eq_or_eq hjk (hmem hh.2).2 (hmem hk).2
    rcases hh₁ with h|h <;> rcases hh₂ with h'|h'
    all_goals
      have eq := h.symm.trans h'
      have hi₁ := hdi (congrArg Prod.fst eq)
      have hi₂ := hai (congrArg Prod.snd eq)
      grind

abbrev Vpair (m : ℕ) := Fin m × Bool

def hub (m : ℕ) : Vertex (m+1) := (Fin.last m, true)

def tip {m : ℕ} (w : Vpair m) : Vertex (m+1) := (w.1.castSucc,w.2)

lemma tip_inj {m} : Function.Injective (@tip m) := by
  intro x y h
  exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst h)) (congrArg (fun w : Vertex (m+1) => w.2) h)

lemma tip_ne_hub {m} (w : Vpair m) : tip w ≠ hub m := by
  intro h
  exact (Fin.castSucc_lt_last w.1).ne (congrArg Prod.fst h)

def spoke {m} (w : Vpair m) : Edge (m+1) := ⟨(tip w, hub m), Fin.castSucc_lt_last w.1⟩

lemma spoke_inj {m} : Function.Injective (@spoke m) := fun _ _ h => tip_inj (congrArg (fun e => e.val.1) h)

abbrev Key (m : ℕ) := {e : Edge (m+1) // e.val.2 ≠ hub m} ⊕ Fin m

def start {m} : Key m → Vertex (m+1)
  | .inl e => e.val.val.1
  | .inr i => tip (i,false)

def stop {m} : Key m → Vertex (m+1)
  | .inl e => e.val.val.2
  | .inr i => tip (i,true)

def tags {m} : Key m → Set (Edge (m+1))
  | .inl e => {e.val}
  | .inr i => {spoke (i,false),spoke (i,true)}

lemma tags_inj {m} {k l : Key m} {e : Edge (m+1)} (hk : e ∈ tags k) (hl : e ∈ tags l) : k = l := by
  cases k with
  | inl x =>
    change e = x.val at hk
    subst e
    cases l with
    | inl y => exact congrArg Sum.inl (Subtype.ext hl)
    | inr j =>
      rcases hl with h|h <;> exact (x.property (congrArg (fun z => z.val.2) h)).elim
  | inr i =>
    cases l with
    | inl x =>
      change e = x.val at hl
      subst e
      rcases hk with h|h <;> exact (x.property (congrArg (fun z => z.val.2) h)).elim
    | inr j =>
      rcases hk with h|h <;> rcases hl with h'|h' <;>
        exact congrArg Sum.inr (congrArg Prod.fst (spoke_inj (h.symm.trans h')))

def pref {a b : Plane} (g : Path a b) (s : unitInterval) := g '' Icc 0 s

lemma pref_closed {a b : Plane} (g : Path a b) (s) : IsClosed (pref g s) :=
  (isCompact_Icc.image g.continuous).isClosed

lemma pref_trace {a b : Plane} (g : Path a b) (hg : Function.Injective g) {s : unitInterval} (hs : 0 < s) :
    Traces a (g s) (pref g s) := by
  exact ⟨(g.subpath 0 s).cast g.source.symm rfl, subpath_inj _ hg hs.ne, g.range_subpath_of_le _ _ hs.le⟩

lemma pref_germ {a b : Plane} (g : Path a b) (hg : Function.Injective g) {s : unitInterval}
    {p : Plane} (hp : p ∈ pref g s) (hx : p ≠ a) (hy : p ≠ g s) :
    pref g s =ᶠ[𝓝 p] (g '' Ioo 0 1) := by
  obtain ⟨t,ht,rfl⟩ := hp
  have hn : g t ∉ g '' Icc s 1 := by
    rintro ⟨u, hu, he⟩
    obtain rfl := hg he
    exact hy (congrArg g (le_antisymm ht.2 hu.1))
  filter_upwards [((isCompact_Icc.image g.continuous).isClosed.isOpen_compl.mem_nhds hn),
    (isClosed_singleton (X := Plane) (x := a)).isOpen_compl.mem_nhds hx] with q hq hq'
  apply propext
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v, ⟨lt_of_le_of_ne bot_le (fun h => hq' (h ▸ g.source)), lt_of_le_of_ne le_top
      (fun h => hq ⟨v, ⟨h ▸ le_top, le_top⟩, rfl⟩)⟩, rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v, ⟨bot_le, le_of_not_ge (fun h => hq ⟨v, ⟨h, le_top⟩, rfl⟩)⟩, rfl⟩

lemma diff_germ {S T : Set Plane} {p : Plane} (hc : IsClosed T) (hn : p ∉ T) :
    S \ T =ᶠ[𝓝 p] S := by
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with q hq
  exact propext (and_iff_left hq)

/-- Outside the disk a route agrees locally with an old edge, except at a cut point or
at a junction between two of its own old edges. Inside it agrees locally with its bridge. -/
structure Route {m : ℕ} (D : Drawing (m+1)) (o : Plane) (R : ℝ)
    (B : Fin m → Set Plane) (k : Key m) where
  S : Set Plane
  draws : Traces (D.pos (start k)) (D.pos (stop k)) S
  avoid : ∀ w, w ≠ hub m → D.pos w ∈ S → w = start k ∨ w = stop k
  far : ∀ p ∈ S \ {D.pos (start k), D.pos (stop k)}, R ≤ dist (xy.symm p) (xy.symm o) →
    ∃ e ∈ tags k, p ∈ arcInterior D e ∧
      (S =ᶠ[𝓝 p] arcInterior D e ∨ dist (xy.symm p) (xy.symm o) = R ∨ ∃ f ∈ tags k, f ≠ e ∧ p ∈ arcInterior D f)
  near : ∀ p ∈ S, dist (xy.symm p) (xy.symm o) < R → ∃ i, k = .inr i ∧ p ∈ B i ∧ S =ᶠ[𝓝 p] B i

/-- If the exterior portions of the two spokes meet, join them at their first meeting
along the first spoke. Otherwise use the bridge in the disk. -/
lemma trim_pair {a b c : Plane} (f : Path a c) (g : Path b c)
    (hf : Function.Injective f) (hg : Function.Injective g) {s t : unitInterval}
    (hs : 0 < s) (ht : 0 < t) (ha : a ∉ pref g t) (hb : b ∉ pref f s)
    {B : Set Plane} (hB : Traces (f s) (g t) B)
    (hfb : ∀ p ∈ pref f s, p ∈ B → p = f s) (hgb : ∀ p ∈ pref g t, p ∈ B → p = g t) :
    ∃ u v : unitInterval, ∃ K : Set Plane, u ∈ Ioc 0 s ∧ v ∈ Ioc 0 t ∧
      Traces a b (pref f u ∪ pref g v ∪ K) ∧
      ((u = s ∧ v = t ∧ K = B) ∨ (f u = g v ∧ K = ∅)) := by
  classical
  by_cases h : (pref f s ∩ pref g t).Nonempty
  · obtain ⟨_,⟨x,hx,rfl⟩,hxg⟩ := h
    let A := Icc 0 s ∩ (f ⁻¹' pref g t)
    have hc : IsClosed A := isClosed_Icc.inter ((pref_closed g t).preimage f.continuous)
    obtain ⟨u,hu,hmin⟩ := hc.isCompact.exists_isMinOn (f := id) ⟨x,hx,hxg⟩ continuous_id.continuousOn
    obtain ⟨v,hv,hvu⟩ := hu.2
    have hum : 0 < u := lt_of_le_of_ne bot_le (by rintro rfl; exact ha (f.source ▸ hu.2))
    have hvm : 0 < v := lt_of_le_of_ne bot_le (by
      rintro rfl
      exact hb ⟨u,hu.1,hvu.symm.trans g.source⟩)
    refine ⟨u,v,∅,⟨hum,hu.1.2⟩,⟨hvm,hv.2⟩,?_,.inr ⟨hvu.symm,rfl⟩⟩
    rw [union_empty]
    have hg' := (pref_trace g hg hvm).rev
    rw [hvu] at hg'
    apply (pref_trace f hf hum).join hg'
    rintro p ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hux := isMinOn_iff.mp hmin x (show x ∈ A from
      ⟨⟨hx.1, hx.2.trans hu.1.2⟩, y, ⟨hy.1,hy.2.trans hv.2⟩, he⟩)
    exact congrArg f (le_antisymm hx.2 hux)
  · refine ⟨s,t,B,⟨hs,le_rfl⟩,⟨ht,le_rfl⟩,?_,.inl ⟨rfl,rfl,rfl⟩⟩
    have h₁ := (pref_trace f hf hs).join hB hfb
    have h₂ := h₁.join (pref_trace g hg ht).rev (by
      intro p hp hpg
      obtain hp|hp := hp
      · exact (h ⟨p,hp,hpg⟩).elim
      · exact hgb p hpg hp)
    simpa [union_right_comm] using h₂

lemma pref_vertex {m} (D : Drawing (m+1)) (w : Vpair m) {s : unitInterval}
    (hs : s < 1) {v} (hp : D.pos v ∈ pref (D.arc (spoke w)) s) : v = tip w := by
  obtain ⟨u, hu, he⟩ := hp
  rcases eq_or_lt_of_le hu.1 with h|h
  · subst u
    exact D.pos_injective (he.symm.trans (D.arc _).source)
  · exact (D.avoids_vertices _ u ⟨h,hu.2.trans_lt hs⟩ _ he).elim

lemma pref_old {m} (D : Drawing (m+1)) (w : Vpair m) {s : unitInterval}
    (hs : s < 1) {p} (hp : p ∈ pref (D.arc (spoke w)) s) (hn : p ≠ D.pos (tip w)) :
    p ∈ arcInterior D (spoke w) := by
  obtain ⟨u,hu,rfl⟩ := hp
  refine ⟨u, ⟨lt_of_le_of_ne bot_le ?_, hu.2.trans_lt hs⟩,rfl⟩
  rintro rfl
  exact hn (D.arc _).source

lemma single_route {m} (D : Drawing (m+1)) (R : ℝ) (B : Fin m → Set Plane)
    (e : {e : Edge (m+1) // e.val.2 ≠ hub m})
    (he : ∀ t, R < dist (xy.symm (D.arc e.val t)) (xy.symm (D.pos (hub m)))) :
    Nonempty (Route D (D.pos (hub m)) R B (.inl e)) := by
  let g := D.arc e.val
  have hi := D.arc_injective e.val
  refine ⟨⟨range g, ⟨g,hi,rfl⟩, ?_, ?_, ?_⟩⟩
  · rintro w _ ⟨t,ht⟩
    rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with h|h
    · subst t
      exact Or.inl (D.pos_injective (ht.symm.trans g.source))
    rcases eq_or_lt_of_le (show t ≤ 1 from le_top) with h'|h'
    · subst t
      exact Or.inr (D.pos_injective (ht.symm.trans g.target))
    exact (D.avoids_vertices e.val t ⟨h,h'⟩ w ht).elim
  · intro p hp _
    change p ∈ range g \ {_,_} at hp
    have hg := path_interior_range g hi
    refine ⟨e.val,rfl,(by change p ∈ g '' _; rwa [hg]), .inl ?_⟩
    change range g =ᶠ[𝓝 p] g '' Ioo 0 1
    rw [hg]
    exact (diff_germ (((finite_singleton _).insert _).isClosed) hp.2).symm
  · rintro p ⟨t,rfl⟩ hp
    exact ((he t).not_gt hp).elim

structure Cuts {m : ℕ} (D : Drawing (m+1)) (R : ℝ) where
  time : Vpair m → unitInterval
  middle : ∀ w, time w ∈ Ioo 0 1
  onCircle : ∀ w, dist (xy.symm (D.arc (spoke w) (time w))) (xy.symm (D.pos (hub m))) = R
  before : ∀ w u, u < time w → R < dist (xy.symm (D.arc (spoke w) u)) (xy.symm (D.pos (hub m)))

def Cuts.cutpt {m} {D : Drawing (m+1)} {R} (c : Cuts D R) (w : Vpair m) := D.arc (spoke w) (c.time w)

lemma cutpt_inj {m} {D : Drawing (m+1)} {R} (c : Cuts D R)
    (hc : ∀ p ∈ crossingPoints D, R < dist (xy.symm p) (xy.symm (D.pos (hub m)))) : Function.Injective c.cutpt := by
  intro w v h
  by_contra hn
  have hp : c.cutpt w ∈ crossingPoints D :=
    ⟨spoke w, spoke v, spoke_inj.ne hn, ⟨c.time w,c.middle w,rfl⟩, ⟨c.time v,c.middle v,h.symm⟩⟩
  exact (hc _ hp).ne (c.onCircle w).symm

lemma Cuts.outside {m} {D : Drawing (m+1)} {R} (c : Cuts D R) {w : Vpair m} {s : unitInterval}
    (hs : s ≤ c.time w) {p : Plane} (hp : p ∈ pref (D.arc (spoke w)) s) :
    R ≤ dist (xy.symm p) (xy.symm (D.pos (hub m))) := by
  obtain ⟨u,hu,rfl⟩ := hp
  rcases (hu.2.trans hs).eq_or_lt with h|h
  · simpa [h] using (c.onCircle w).ge
  · exact (c.before w u h).le

lemma drop_union {A B : Set Plane} {p : Plane} (hB : IsClosed B) (hp : p ∉ B) :
    (A ∪ B : Set Plane) =ᶠ[𝓝 p] A := by
  filter_upwards [hB.isOpen_compl.mem_nhds hp] with q hq
  exact propext (or_iff_left hq)

lemma paired_route {m} (D : Drawing (m+1)) {R} (c : Cuts D R) (G : Bridges c.cutpt (D.pos (hub m)) R)
    (hvert : ∀ w ≠ hub m, R < dist (xy.symm (D.pos w)) (xy.symm (D.pos (hub m)))) (i : Fin m) :
    Nonempty (Route D (D.pos (hub m)) R G.carrier (.inr i)) := by
  classical
  let x : Vpair m := (i,false)
  let y : Vpair m := (i,true)
  let f := D.arc (spoke x)
  let g := D.arc (spoke y)
  have hxy : x ≠ y := by simp [x,y]
  have hfg : spoke x ≠ spoke y := spoke_inj.ne hxy
  have hfb {w : Vpair m} (p) (h : p ∈ pref (D.arc (spoke w)) (c.time w)) (hB : p ∈ G.carrier i) :
      p = c.cutpt w := by
    obtain ⟨t,ht,rfl⟩ := h
    rcases ht.2.eq_or_lt with ht|ht
    · simp [Cuts.cutpt,ht]
    · exact ((c.before w t ht).not_ge (G.inside i _ hB)).elim
  obtain ⟨u,v,K,hu,hv,draws,hcase⟩ := trim_pair f g (D.arc_injective _) (D.arc_injective _)
    (c.middle x).1 (c.middle y).1
    (fun h => hxy (tip_inj (pref_vertex D y (c.middle y).2 h)))
    (fun h => hxy.symm (tip_inj (pref_vertex D x (c.middle x).2 h))) (G.traces i)
    (hfb (w := x)) (hfb (w := y))
  let F := pref f u
  let H := pref g v
  let S := F ∪ H ∪ K
  have hk : K ⊆ G.carrier i := by rcases hcase with ⟨_,_,rfl⟩ | ⟨_,rfl⟩; exact Subset.rfl; exact empty_subset _
  have hkc : IsClosed K := by rcases hcase with ⟨_,_,rfl⟩ | ⟨_,rfl⟩; exact (G.traces i).closed; exact isClosed_empty
  have hfu : u < 1 := hu.2.trans_lt (c.middle x).2
  have hgv : v < 1 := hv.2.trans_lt (c.middle y).2
  have hfend : f u ∈ F := ⟨u,⟨bot_le,le_rfl⟩,rfl⟩
  have hgend : g v ∈ H := ⟨v,⟨bot_le,le_rfl⟩,rfl⟩
  refine ⟨⟨S,draws,?_,?_,?_⟩⟩
  · intro w hw hp
    rcases hp with (hp|hp)|hp
    · exact Or.inl (pref_vertex D x hfu hp)
    · exact Or.inr (pref_vertex D y hgv hp)
    · exact ((hvert w hw).not_ge (G.inside i _ (hk hp))).elim
  · intro p hp hfar
    have hpx : p ≠ D.pos (tip x) := fun h => hp.2 (Or.inl h)
    have hpy : p ≠ D.pos (tip y) := fun h => hp.2 (Or.inr h)
    have hparts : p ∈ F ∨ p ∈ H := by
      rcases hp.1 with hFH|hK
      · exact hFH
      have hδ := le_antisymm (G.inside i p (hk hK)) hfar
      rcases hcase with ⟨he,he',_⟩ | ⟨_,hem⟩
      · rcases G.boundary i p (hk hK) hδ with h|h
        · exact Or.inl ((show p = f u from h.trans (congrArg f he.symm)) ▸ hfend)
        · exact Or.inr ((show p = g v from h.trans (congrArg g he'.symm)) ▸ hgend)
      · exact (hem ▸ hK : p ∈ (∅ : Set Plane)).elim
    have tx : spoke x ∈ tags (.inr i : Key m) := Or.inl rfl
    have ty : spoke y ∈ tags (.inr i : Key m) := Or.inr rfl
    have hox (h : p ∈ F) := pref_old D x hfu h hpx
    have hoy (h : p ∈ H) := pref_old D y hgv h hpy
    by_cases hF : p ∈ F
    · refine ⟨spoke x, tx, hox hF, ?_⟩
      by_cases hH : p ∈ H
      · exact .inr (.inr ⟨spoke y,ty,hfg.symm,hoy hH⟩)
      rcases hfar.eq_or_lt with h|h
      · exact .inr (.inl h.symm)
      have hK : p ∉ K := fun h' => h.not_ge (G.inside i p (hk h'))
      have hend : p ≠ f u := by
        rintro rfl
        rcases hcase with ⟨rfl,_,_⟩|⟨he,_⟩
        · exact h.ne (c.onCircle x).symm
        · exact hH (he ▸ hgend)
      exact .inl ((drop_union hkc hK).trans ((drop_union (pref_closed g v) hH).trans
        (pref_germ f (D.arc_injective _) hF hpx hend)))
    · have hH := hparts.resolve_left hF
      refine ⟨spoke y,ty,hoy hH,?_⟩
      rcases hfar.eq_or_lt with h|h
      · exact .inr (.inl h.symm)
      have hK : p ∉ K := fun h' => h.not_ge (G.inside i p (hk h'))
      have hend : p ≠ g v := by
        rintro rfl
        rcases hcase with ⟨_,rfl,_⟩|⟨he,_⟩
        · exact h.ne (c.onCircle y).symm
        · exact hF (he ▸ hfend)
      have hdrop : (F ∪ H : Set Plane) =ᶠ[𝓝 p] H := union_comm F H ▸ drop_union (pref_closed f u) hF
      exact .inl ((drop_union hkc hK).trans (hdrop.trans (pref_germ g (D.arc_injective _) hH hpy hend)))
  · intro p hp hnear
    have hn : p ∉ F ∪ H := by
      rintro (h|h)
      · exact hnear.not_ge (c.outside hu.2 h)
      · exact hnear.not_ge (c.outside hv.2 h)
    have hK := hp.resolve_left hn
    rcases hcase with ⟨_,_,rfl⟩ | ⟨_,rfl⟩
    · refine ⟨i,rfl,hK,?_⟩
      change (F ∪ H ∪ G.carrier i : Set Plane) =ᶠ[𝓝 p] G.carrier i
      rw [union_comm (F ∪ H)]
      exact drop_union ((pref_closed f u).union (pref_closed g v)) hn
    · exact hK.elim

def hits {ι : Type*} (I : ι → Set Plane) : Set Plane := {p | ∃ i j, i ≠ j ∧ p ∈ I i ∩ I j}

/-- Crossings outside the disk inherit their charts from the original drawing.
A crossing there cannot be a junction, since that would put three old edges through it. -/
lemma validate_routes {m : ℕ} {D : Drawing (m+1)} (hD : Admissible D)
    {R : ℝ} {c : Cuts D R} (G : Bridges c.cutpt (D.pos (hub m)) R)
    (hc : ∀ p ∈ crossingPoints D, R < dist (xy.symm p) (xy.symm (D.pos (hub m))))
    {ι : Type*} (k : ι → Key m) (hinj : Function.Injective k)
    (r : ∀ i, Route D (D.pos (hub m)) R G.carrier (k i)) (I : ι → Set Plane)
    (hI : ∀ i, I i = (r i).S \ {D.pos (start (k i)),D.pos (stop (k i))}) :
    (hits I).Finite ∧ (∀ i j, i ≠ j → ∀ p ∈ I i ∩ I j, crossesAt (I i) (I j) p) ∧
    (∀ i j l, i ≠ j → j ≠ l → i ≠ l → I i ∩ I j ∩ I l = ∅) ∧
    (hits I).ncard ≤ (crossingPoints D).ncard + m.choose 2 := by
  let o := D.pos (hub m)
  have hS {i p} (h : p ∈ I i) : I i =ᶠ[𝓝 p] (r i).S := by
    rw [hI] at h ⊢
    exact diff_germ (((finite_singleton _).insert _).isClosed) h.2
  have near {i p} (hp : p ∈ I i) (h : dist (xy.symm p) (xy.symm o) < R) :
      ∃ j, k i = .inr j ∧ p ∈ G.carrier j ∧ I i =ᶠ[𝓝 p] G.carrier j := by
    obtain ⟨j,hj,hp',he⟩ := (r i).near p ((hI i ▸ hp).1) h
    exact ⟨j,hj,hp',(hS hp).trans he⟩
  have far {i p} (h : p ∈ I i) (hδ : R ≤ dist (xy.symm p) (xy.symm o)) :=
    (r i).far p (hI i ▸ h) hδ
  have neq_tags {i j} (h : i ≠ j) {e f} (he : e ∈ tags (k i)) (hf : f ∈ tags (k j)) :
      e ≠ f := fun h' => h (hinj (tags_inj (h' ▸ he) hf))
  have neq_idx {i j} (h : i ≠ j) {a b : Fin m} (ha : k i = .inr a) (hb : k j = .inr b) :
      a ≠ b := fun h' => h (hinj (ha.trans ((congrArg Sum.inr h').trans hb.symm)))
  have no3 {e f g : Edge (m+1)} (hef : e ≠ f) (hfg : f ≠ g) (heg : e ≠ g) {p}
      (hp : p ∈ arcInterior D e) (hq : p ∈ arcInterior D f) (hs : p ∈ arcInterior D g) : False := by
    have hm : p ∈ arcInterior D e ∩ arcInterior D f ∩ arcInterior D g := ⟨⟨hp,hq⟩,hs⟩
    rw [hD.2.2 e f g hef hfg heg] at hm
    exact hm
  have good {i j} (hij : i ≠ j) {p e f} (h : p ∈ I i)
      (he : e ∈ tags (k i)) (hf : f ∈ tags (k j)) (hpe : p ∈ arcInterior D e) (hpf : p ∈ arcInterior D f)
      (hg : (r i).S =ᶠ[𝓝 p] arcInterior D e ∨ dist (xy.symm p) (xy.symm o) = R ∨ ∃ g ∈ tags (k i), g ≠ e ∧ p ∈ arcInterior D g) :
      I i =ᶠ[𝓝 p] arcInterior D e := by
    have hef := neq_tags hij he hf
    obtain hg|hg|⟨g,ht,hne,hp⟩ := hg
    · exact (hS h).trans hg
    · exact ((hc p ⟨e,f,hef,hpe,hpf⟩).ne hg.symm).elim
    · exact (no3 hef (neq_tags hij ht hf).symm hne.symm hpe hpf hp).elim
  have hsub : hits I ⊆ crossingPoints D ∪ hits G.carrier := by
    rintro p ⟨i,j,hij,hi,hj⟩
    rcases lt_or_ge (dist (xy.symm p) (xy.symm o)) R with h|h
    · obtain ⟨a,ha,hpa,_⟩ := near hi h
      obtain ⟨b,hb,hpb,_⟩ := near hj h
      exact Or.inr ⟨a,b,neq_idx hij ha hb,hpa,hpb⟩
    · obtain ⟨e,he,hpe,_⟩ := far hi h
      obtain ⟨f,hf,hpf,_⟩ := far hj h
      exact Or.inl ⟨e,f,neq_tags hij he hf,hpe,hpf⟩
  obtain ⟨hfin,hbound⟩ := general_count G.carrier G.uniqueMeet
  have hfU : (crossingPoints D ∪ hits G.carrier).Finite := hD.1.union hfin
  refine ⟨hfU.subset hsub, ?_, ?_, (ncard_le_ncard hsub hfU).trans ((ncard_union_le _ _).trans (Nat.add_le_add_left hbound _))⟩
  · intro i j hij p hp
    rcases lt_or_ge (dist (xy.symm p) (xy.symm o)) R with h|h
    · obtain ⟨a,ha,hpa,hea⟩ := near hp.1 h
      obtain ⟨b,hb,hpb,heb⟩ := near hp.2 h
      exact cross_germ (G.proper a b (neq_idx hij ha hb) p ⟨hpa,hpb⟩) hea.symm heb.symm
    · obtain ⟨e,he,hpe,hge⟩ := far hp.1 h
      obtain ⟨f,hf,hpf,hgf⟩ := far hp.2 h
      exact cross_germ (hD.2.1 e f (neq_tags hij he hf) p ⟨hpe,hpf⟩)
        (good hij hp.1 he hf hpe hpf hge).symm (good hij.symm hp.2 hf he hpf hpe hgf).symm
  · intro i j l hij hjl hil
    apply eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨hi,hj⟩,hl⟩
    rcases lt_or_ge (dist (xy.symm p) (xy.symm o)) R with h|h
    · obtain ⟨a,ha,hpa,_⟩ := near hi h
      obtain ⟨b,hb,hpb,_⟩ := near hj h
      obtain ⟨v,hv,hpv,_⟩ := near hl h
      exact G.noThree a b v (neq_idx hij ha hb) (neq_idx hjl hb hv) (neq_idx hil ha hv) p ⟨hpa,hpb⟩ hpv
    · obtain ⟨e,he,hpe,_⟩ := far hi h
      obtain ⟨f,hf,hpf,_⟩ := far hj h
      obtain ⟨g,hg,hpg,_⟩ := far hl h
      exact no3 (neq_tags hij he hf) (neq_tags hjl hf hg) (neq_tags hil he hg) hpe hpf hpg

def vertex {m : ℕ} (v : Fin (2*m+1)) : Vertex (m+1) :=
  (⟨v.val / 2, by have := v.isLt; omega⟩, decide (v.val % 2 = 1))

lemma vertex_inj {m} : Function.Injective (@vertex m) := by
  intro x y h
  have h₁ := congrArg (fun w : Vertex (m+1) => w.1.val) h
  have h₂ := congrArg (fun w : Vertex (m+1) => w.2) h
  simp only [vertex, decide_eq_decide] at h₁ h₂
  exact Fin.ext (by omega)

lemma vertex_ne_hub {m} (v : Fin (2*m+1)) : vertex v ≠ hub m := by
  intro h
  have h₁ := congrArg (fun w : Vertex (m+1) => w.1.val) h
  have h₂ := congrArg (fun w : Vertex (m+1) => w.2) h
  simp [vertex,hub] at h₁ h₂
  have := v.isLt
  omega

lemma key_exists {m} {x y : Fin (2*m+1)} (hxy : x < y) :
    ∃ k : Key m, start k = vertex x ∧ stop k = vertex y := by
  have h : x.val < y.val := hxy
  have hle : x.val / 2 ≤ y.val / 2 := by omega
  rcases hle.eq_or_lt with he|hlt
  · have hym := y.isLt
    let i : Fin m := ⟨x.val / 2, by omega⟩
    refine ⟨.inr i, Prod.ext (Fin.ext rfl) ?_, Prod.ext (Fin.ext he) ?_⟩
    · change false = decide (x.val % 2 = 1)
      simp [show x.val % 2 ≠ 1 by omega]
    · change true = decide (y.val % 2 = 1)
      simp [show y.val % 2 = 1 by omega]
  · let e : Edge (m+1) := ⟨(vertex x,vertex y), hlt⟩
    exact ⟨.inl ⟨e,vertex_ne_hub y⟩,rfl,rfl⟩

end OMA.A033487Splice
open OMA.A033487Splice

theorem OMA.solution : OMA.R_oeis_a033487_R1.H2 := by
  classical
  intro n D hD
  let m := n+2
  let o := D.pos (hub m)
  obtain ⟨R,hR,hcross,hvert,hedge⟩ := disk_clear D hD (hub m)
  have cut (w : Vpair m) := cut_spoke D (hub m) (spoke w) rfl R hR (hvert _ (tip_ne_hub w))
  choose t ht htR hbefore using cut
  let c : Cuts (m := m) D R := ⟨t,ht,htR,hbefore⟩
  obtain ⟨G⟩ := make_bridges c.cutpt (cutpt_inj c hcross) o hR c.onCircle
  have make (k : Key m) : Nonempty (Route D o R G.carrier k) := by
    cases k with
    | inl e =>
      apply single_route
      apply hedge e.val _ e.property
      intro h
      have hlt := e.val.property
      rw [h] at hlt
      exact (Fin.le_last _).not_gt hlt
    | inr i => exact paired_route D c G hvert i
  let route (k : Key m) := Classical.choice (make k)
  let V := Fin (2 * m + 1)
  let E := {e : V × V // e.1 < e.2}
  choose label hstart hstop using (fun e : E => key_exists e.property)
  have hlabel : Function.Injective label := by
    intro e f h
    apply Subtype.ext
    exact Prod.ext (vertex_inj ((hstart e).symm.trans ((congrArg start h).trans (hstart f))))
      (vertex_inj ((hstop e).symm.trans ((congrArg stop h).trans (hstop f))))
  let pos (v : V) := D.pos (vertex v)
  have realise (e : E) : Traces (pos e.1.1) (pos e.1.2) (route (label e)).S := by
    have h := (route (label e)).draws
    rwa [hstart,hstop] at h
  choose arc harc hrange using realise
  let I (e : E) := arc e '' Ioo (0 : unitInterval) 1
  have hI (e : E) : I e = (route (label e)).S \ {D.pos (start (label e)),D.pos (stop (label e))} := by
    rw [hstart,hstop,← hrange]
    exact path_interior_range (arc e) (harc e)
  obtain ⟨hfin,hproper,htriple,hbound⟩ := validate_routes hD G hcross label hlabel
    (fun e => route (label e)) I hI
  refine ⟨pos,arc,D.pos_injective.comp vertex_inj,harc,?_,hfin,hproper,htriple,hbound⟩
  intro e p hp v h
  change p ∈ I e at hp
  subst p
  rw [hI] at hp
  rcases (route (label e)).avoid (vertex v) (vertex_ne_hub v) hp.1 with h|h
  · exact hp.2 (Or.inl (congrArg D.pos h))
  · exact hp.2 (Or.inr (congrArg D.pos h))
