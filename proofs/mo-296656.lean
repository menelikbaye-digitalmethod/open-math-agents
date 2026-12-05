import OMAStatements.S_mo_296656
import Mathlib

open Set Filter Topology OMA.S_mo_296656

section

universe u

private abbrev LayeredSpace := Option (ℕ × Bool × ULift.{u} ℝ)

private def tail (n : ℕ) : Set LayeredSpace.{u} :=
  {x | match x with
    | none => False
    | some a => n ≤ a.1}

private lemma tail_antitone : Antitone (tail : ℕ → Set LayeredSpace.{u}) := by
  intro n m h x hx
  cases x with
  | none => exact hx
  | some a => exact h.trans hx

/-- The point `none` has neighborhoods containing a tail up to countably many exceptions. -/
local instance : TopologicalSpace LayeredSpace.{u} where
  IsOpen U := none ∈ U → ∃ n, (tail n \ U).Countable
  isOpen_univ := by
    intro _
    exact ⟨0, by simp⟩
  isOpen_inter := by
    intro U V hU hV hp
    obtain ⟨n, hn⟩ := hU hp.1
    obtain ⟨m, hm⟩ := hV hp.2
    refine ⟨max n m, (hn.union hm).mono ?_⟩
    intro x hx
    by_cases h : x ∈ U
    · exact Or.inr ⟨tail_antitone (le_max_right n m) hx.1, fun hv => hx.2 ⟨h, hv⟩⟩
    · exact Or.inl ⟨tail_antitone (le_max_left n m) hx.1, h⟩
  isOpen_sUnion := by
    intro S hS hp
    obtain ⟨U, hU, hpU⟩ := mem_sUnion.mp hp
    obtain ⟨n, hn⟩ := hS U hU hpU
    refine ⟨n, hn.mono ?_⟩
    intro x hx
    exact ⟨hx.1, fun h => hx.2 (mem_sUnion_of_mem h hU)⟩

private lemma layered_isOpen {U : Set LayeredSpace.{u}} :
    IsOpen U ↔ (none ∈ U → ∃ n, (tail n \ U).Countable) := Iff.rfl

private lemma isOpen_of_none_not_mem {U : Set LayeredSpace.{u}} (h : none ∉ U) : IsOpen U :=
  layered_isOpen.mpr fun hp => (h hp).elim

private lemma isClosed_of_countable {A : Set LayeredSpace.{u}} (hA : A.Countable) : IsClosed A := by
  rw [← isOpen_compl_iff, layered_isOpen]
  exact fun _ => ⟨0, hA.mono fun _ hx => by simpa using hx.2⟩

/-- A closed set avoiding `none` is clopen, so it separates itself from any disjoint closed set. -/
local instance : T4Space LayeredSpace.{u} where
  t1 x := isClosed_of_countable (countable_singleton x)
  normal S T hS hT hST := by
    have separate (A B : Set LayeredSpace.{u}) (hA : IsClosed A) (hp : none ∉ A)
        (hd : Disjoint A B) : SeparatedNhds A B :=
      ⟨A, Aᶜ, isOpen_of_none_not_mem hp, hA.isOpen_compl, Subset.rfl,
        fun _ hb ha => Set.disjoint_left.mp hd ha hb, disjoint_compl_right⟩
    by_cases hp : none ∈ S
    · exact (separate T S hT (fun ht => Set.disjoint_left.mp hST hp ht) hST.symm).symm
    · exact separate S T hS hp hST

private lemma layered_bDiscrete : BDiscrete LayeredSpace.{u} := by
  intro A hA
  have hClosed := isClosed_of_countable hA
  refine ⟨hClosed, ?_⟩
  intro g
  obtain ⟨G, -, hG⟩ := g.exists_norm_eq_domRestrict_eq_of_closed hClosed
  exact ⟨G, fun a => DFunLike.congr_fun hG a⟩

private lemma continuous_of_tail {Y : Type*} [TopologicalSpace Y] {f : LayeredSpace.{u} → Y}
    (h : ∀ U ∈ 𝓝 (f none), ∃ n, MapsTo f (tail n) U) : Continuous f := by
  rw [continuous_def]
  intro U hU
  apply layered_isOpen.mpr
  intro hp
  obtain ⟨n, hn⟩ := h U (hU.mem_nhds hp)
  exact ⟨n, countable_empty.mono fun _ hx => (hx.2 (hn hx.1)).elim⟩

private noncomputable def layerCode (q : Bool × ULift.{u} ℝ) : ℝ :=
  if q.1 then Real.exp q.2.down else -Real.exp q.2.down

private lemma layerCode_ne_zero (q : Bool × ULift.{u} ℝ) : layerCode q ≠ 0 := by
  rcases q with ⟨b, r⟩
  cases b <;> simp [layerCode, Real.exp_ne_zero]

private lemma layerCode_injective : Function.Injective (layerCode : Bool × ULift.{u} ℝ → ℝ) := by
  rintro ⟨b, ⟨r⟩⟩ ⟨c, ⟨s⟩⟩ h
  cases b <;> cases c <;> simp [layerCode] at h ⊢ <;>
    first | exact h | linarith [Real.exp_pos r, Real.exp_pos s]

/-- Each coordinate records the points of a single layer. -/
private noncomputable def layerCoordinates : LayeredSpace.{u} → ℕ → ℝ
  | none, _ => 0
  | some (n, q), k => if n = k then layerCode q else 0

private lemma layered_countableInjectiveWeight : HasCountableInjectiveWeight LayeredSpace.{u} := by
  refine ⟨layerCoordinates, continuous_pi fun k => ?_, ?_⟩
  · apply continuous_of_tail
    intro U hU
    refine ⟨k + 1, ?_⟩
    intro x hx
    cases x with
    | none => exact hx.elim
    | some a =>
      obtain ⟨n, q⟩ := a
      change k + 1 ≤ n at hx
      have hnk : n ≠ k := by omega
      simpa [layerCoordinates, hnk] using mem_of_mem_nhds hU
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some a =>
        obtain ⟨n, q⟩ := a
        exact (layerCode_ne_zero q (by simpa [layerCoordinates] using (congrFun h n).symm)).elim
    | some a =>
      obtain ⟨n, q⟩ := a
      cases y with
      | none =>
        exact (layerCode_ne_zero q (by simpa [layerCoordinates] using congrFun h n)).elim
      | some a =>
        obtain ⟨m, r⟩ := a
        have hmn : m = n := by
          by_contra hmn
          exact layerCode_ne_zero q (by simpa [layerCoordinates, hmn] using congrFun h n)
        subst m
        have hqr : q = r := layerCode_injective (by simpa [layerCoordinates] using congrFun h n)
        subst r
        rfl

private lemma exists_point_on_half {U : Set LayeredSpace.{u}} {n : ℕ}
    (h : (tail n \ U).Countable) (b : Bool) :
    ∃ r : ℝ, some (n, b, ULift.up r) ∈ U := by
  by_contra! hU
  let e (r : ℝ) : LayeredSpace.{u} := some (n, b, ULift.up r)
  have he : Function.Injective e := by
    intro r s hrs
    simpa [e] using hrs
  apply not_countable_univ (α := ℝ)
  refine (h.preimage he).mono ?_
  intro r _
  exact ⟨Nat.le_refl n, hU r⟩

private noncomputable def halfHeight : LayeredSpace.{u} → ℝ
  | none => 0
  | some (n, b, _) => if b then 1 / ((n : ℝ) + 1) else 0

private lemma halfHeight_continuous : Continuous (halfHeight : LayeredSpace.{u} → ℝ) := by
  apply continuous_of_tail
  intro U hU
  have hU₀ : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
  have hEventually : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ∈ U :=
    tendsto_one_div_add_atTop_nhds_zero_nat hU
  obtain ⟨n, hn⟩ := eventually_atTop.mp hEventually
  refine ⟨n, ?_⟩
  intro x hx
  cases x with
  | none => exact hx.elim
  | some a =>
    obtain ⟨m, b, r⟩ := a
    cases b
    · exact hU₀
    · exact hn m hx

private lemma layered_not_basicallyDisconnected : ¬ BasicallyDisconnected LayeredSpace.{u} := by
  let f : C(LayeredSpace.{u}, ℝ) := ⟨halfHeight, halfHeight_continuous⟩
  let U : Set LayeredSpace.{u} := {x | f x ≠ 0}
  have htrue (n : ℕ) (r : ℝ) : some (n, true, ULift.up r) ∈ U := by
    change 1 / ((n : ℝ) + 1) ≠ 0
    positivity
  have hfalse (n : ℕ) (r : ℝ) : some (n, false, ULift.up r) ∉ closure U := by
    intro hx
    let x : LayeredSpace.{u} := some (n, false, ULift.up r)
    have hopen : IsOpen ({x} : Set LayeredSpace.{u}) := isOpen_of_none_not_mem (by simp [x])
    obtain ⟨y, hy, hyU⟩ := mem_closure_iff.mp hx {x} hopen (mem_singleton x)
    rw [mem_singleton_iff.mp hy] at hyU
    exact hyU rfl
  have hp : none ∈ closure U := by
    rw [mem_closure_iff]
    intro V hV hp
    obtain ⟨n, hn⟩ := layered_isOpen.mp hV hp
    obtain ⟨r, hr⟩ := exists_point_on_half hn true
    exact ⟨some (n, true, ULift.up r), hr, htrue n r⟩
  intro hOpen
  obtain ⟨n, hn⟩ := layered_isOpen.mp (hOpen f) hp
  obtain ⟨r, hr⟩ := exists_point_on_half hn false
  exact hfalse n r hr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296656.main) := by
  intro h
  exact layered_not_basicallyDisconnected
    (h LayeredSpace layered_bDiscrete layered_countableInjectiveWeight)

end
