import OMAStatements.S_mo_453519

/-!
# Disproof of Stone-topological/profinite equivalence for quandles

Disproves `OMA.S_mo_453519.main` using `ULift (OnePoint ℤ ⊕ Unit)`, where right action by the
isolated `Unit` point translates `ℤ` (`n ↦ n + 1`) and fixes `OnePoint.infty`. This space is
compact, Hausdorff, and totally disconnected with continuous quandle operations, yet every
continuous homomorphism into a discrete quandle must identify all integers with `OnePoint.infty`,
so no inverse system of discrete quandles can separate points.
-/

namespace OMA.P453519

open OMA.S_mo_453519

universe u

private abbrev BaseQ : Type := OnePoint ℤ ⊕ Unit

private def shiftBase (k : ℤ) : OnePoint ℤ → OnePoint ℤ
  | OnePoint.some n => OnePoint.some (n + k)
  | OnePoint.infty => OnePoint.infty

@[simp] private lemma shiftBase_some (k n : ℤ) :
    shiftBase k (OnePoint.some n) = OnePoint.some (n + k) := rfl

@[simp] private lemma shiftBase_infty (k : ℤ) :
    shiftBase k OnePoint.infty = OnePoint.infty := rfl

@[simp] private lemma shiftBase_zero (x : OnePoint ℤ) : shiftBase 0 x = x := by
  cases x using OnePoint.rec with
  | infty => rfl
  | coe n => simp [shiftBase]

private lemma shiftBase_comp (a b : ℤ) (x : OnePoint ℤ) :
    shiftBase a (shiftBase b x) = shiftBase (b + a) x := by
  cases x using OnePoint.rec with
  | infty => rfl
  | coe n => simp [shiftBase, add_assoc]

private lemma shiftBase_continuous (k : ℤ) : Continuous (shiftBase k) := by
  rw [OnePoint.continuous_iff_from_discrete]
  have hid : Filter.Tendsto (OnePoint.some : ℤ → OnePoint ℤ) Filter.cofinite (nhds OnePoint.infty) :=
    (OnePoint.continuous_iff_from_discrete (f := (id : OnePoint ℤ → OnePoint ℤ))).mp continuous_id
  have hadd : Filter.Tendsto (fun n : ℤ => n + k) Filter.cofinite Filter.cofinite :=
    (add_left_injective k).tendsto_cofinite
  simpa [Function.comp_def, shiftBase_some, shiftBase_infty] using hid.comp hadd

private def shiftSum (k : ℤ) : BaseQ → BaseQ :=
  Sum.elim (Sum.inl ∘ shiftBase k) Sum.inr

private lemma shiftSum_continuous (k : ℤ) : Continuous (shiftSum k) :=
  Continuous.sumElim (continuous_inl.comp (shiftBase_continuous k)) continuous_inr

private def actBase : BaseQ → BaseQ → BaseQ
  | x, Sum.inl _ => x
  | x, Sum.inr () => shiftSum 1 x

private def invBase : BaseQ → BaseQ → BaseQ
  | x, Sum.inl _ => x
  | x, Sum.inr () => shiftSum (-1) x

private lemma actBase_inl_inr (a : OnePoint ℤ) :
    actBase (Sum.inl a) (Sum.inr ()) = Sum.inl (shiftBase 1 a) := rfl

private lemma invBase_inl_inr (a : OnePoint ℤ) :
    invBase (Sum.inl a) (Sum.inr ()) = Sum.inl (shiftBase (-1) a) := rfl

private def quandleBase : QuandleOps BaseQ where
  act := actBase
  inv := invBase
  idem x := by
    cases x with
    | inl _ => rfl
    | inr _ => rfl
  right_inv x y := by
    cases y with
    | inl _ => rfl
    | inr u =>
      cases u
      cases x with
      | inl a => simp [actBase, invBase, shiftSum, shiftBase_comp]
      | inr _ => rfl
  left_inv x y := by
    cases y with
    | inl _ => rfl
    | inr u =>
      cases u
      cases x with
      | inl a => simp [actBase, invBase, shiftSum, shiftBase_comp]
      | inr _ => rfl
  distrib x y z := by
    cases z with
    | inl _ =>
      cases y with
      | inl _ => rfl
      | inr _ => rfl
    | inr u =>
      cases u
      cases y with
      | inl _ => rfl
      | inr _ => rfl

private lemma continuous_actBase : Continuous (fun p : BaseQ × BaseQ => quandleBase.act p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases p with ⟨x, y⟩
  cases y with
  | inl b =>
    have hopen : IsOpen ((Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inl : OnePoint ℤ → BaseQ)) :=
      isOpen_univ.prod (isOpen_range_inl (X := OnePoint ℤ) (Y := Unit))
    have hmem : (x, Sum.inl b) ∈ (Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inl : OnePoint ℤ → BaseQ) :=
      ⟨trivial, b, rfl⟩
    refine (continuous_fst.continuousAt.congr_of_eventuallyEq ?_)
    filter_upwards [hopen.mem_nhds hmem] with q hq
    rcases hq.2 with ⟨c, hc⟩
    rw [← hc]
    rfl
  | inr u =>
    have hopen : IsOpen ((Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inr : Unit → BaseQ)) :=
      isOpen_univ.prod (isOpen_range_inr (X := OnePoint ℤ) (Y := Unit))
    have hmem : (x, Sum.inr u) ∈ (Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inr : Unit → BaseQ) :=
      ⟨trivial, u, rfl⟩
    refine ((shiftSum_continuous 1).comp continuous_fst).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    rcases hq.2 with ⟨v, hv⟩
    cases v
    change quandleBase.act q.1 q.2 = shiftSum 1 q.1
    rw [← hv]
    rfl

private lemma continuous_invBase : Continuous (fun p : BaseQ × BaseQ => quandleBase.inv p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases p with ⟨x, y⟩
  cases y with
  | inl b =>
    have hopen : IsOpen ((Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inl : OnePoint ℤ → BaseQ)) :=
      isOpen_univ.prod (isOpen_range_inl (X := OnePoint ℤ) (Y := Unit))
    have hmem : (x, Sum.inl b) ∈ (Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inl : OnePoint ℤ → BaseQ) :=
      ⟨trivial, b, rfl⟩
    refine (continuous_fst.continuousAt.congr_of_eventuallyEq ?_)
    filter_upwards [hopen.mem_nhds hmem] with q hq
    rcases hq.2 with ⟨c, hc⟩
    rw [← hc]
    rfl
  | inr u =>
    have hopen : IsOpen ((Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inr : Unit → BaseQ)) :=
      isOpen_univ.prod (isOpen_range_inr (X := OnePoint ℤ) (Y := Unit))
    have hmem : (x, Sum.inr u) ∈ (Set.univ : Set BaseQ) ×ˢ Set.range (Sum.inr : Unit → BaseQ) :=
      ⟨trivial, u, rfl⟩
    refine ((shiftSum_continuous (-1)).comp continuous_fst).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with q hq
    rcases hq.2 with ⟨v, hv⟩
    cases v
    change quandleBase.inv q.1 q.2 = shiftSum (-1) q.1
    rw [← hv]
    rfl

private def quandleULift : QuandleOps (ULift.{u} BaseQ) where
  act x y := ULift.up (quandleBase.act x.down y.down)
  inv x y := ULift.up (quandleBase.inv x.down y.down)
  idem x := congrArg ULift.up (quandleBase.idem x.down)
  right_inv x y := congrArg ULift.up (quandleBase.right_inv x.down y.down)
  left_inv x y := congrArg ULift.up (quandleBase.left_inv x.down y.down)
  distrib x y z := congrArg ULift.up (quandleBase.distrib x.down y.down z.down)

private lemma continuous_hom_const_on_int {Y : Type*} (B : QuandleOps Y)
    (φ : ULift.{u} BaseQ → Y)
    (hcont : @Continuous (ULift.{u} BaseQ) Y _ ⊥ φ)
    (hhom : IsHom quandleULift.{u} B φ) :
    φ (ULift.up (Sum.inl (OnePoint.some 0))) = φ (ULift.up (Sum.inl OnePoint.infty)) := by
  let _topY : TopologicalSpace Y := ⊥
  have _discY : DiscreteTopology Y := ⟨rfl⟩
  let g : OnePoint ℤ → Y := fun z => φ (ULift.up (Sum.inl z))
  have hg_cont : Continuous g :=
    hcont.comp (continuous_uliftUp.comp continuous_inl)
  have htend : Filter.Tendsto (fun n : ℤ => g (OnePoint.some n)) Filter.cofinite (nhds (g OnePoint.infty)) :=
    (OnePoint.continuous_iff_from_discrete (f := g)).mp hg_cont
  rw [nhds_discrete] at htend
  have hfreq : ∃ n : ℤ, g (OnePoint.some n) = g OnePoint.infty := by
    have hev : ∀ᶠ n : ℤ in Filter.cofinite, g (OnePoint.some n) = g OnePoint.infty :=
      htend (show ({y : Y | y = g OnePoint.infty} : Set Y) ∈ pure (g OnePoint.infty) from rfl)
    obtain ⟨n, hn⟩ := hev.exists
    exact ⟨n, hn⟩
  obtain ⟨n₀, hn₀⟩ := hfreq
  let u₀ : ULift.{u} BaseQ := ULift.up (Sum.inr ())
  have hstep_pos : ∀ n : ℤ, g (OnePoint.some n) = g OnePoint.infty →
      g (OnePoint.some (n + 1)) = g OnePoint.infty := by
    intro n hn
    have hL : quandleULift.act (ULift.up (Sum.inl (OnePoint.some n))) u₀ =
        ULift.up (Sum.inl (OnePoint.some (n + 1))) := rfl
    have hR : quandleULift.act (ULift.up (Sum.inl OnePoint.infty)) u₀ =
        ULift.up (Sum.inl OnePoint.infty) := rfl
    calc g (OnePoint.some (n + 1))
        = φ (quandleULift.act (ULift.up (Sum.inl (OnePoint.some n))) u₀) := by rw [hL]
      _ = B.act (g (OnePoint.some n)) (φ u₀) := hhom.1 _ _
      _ = B.act (g OnePoint.infty) (φ u₀) := by rw [hn]
      _ = φ (quandleULift.act (ULift.up (Sum.inl OnePoint.infty)) u₀) := (hhom.1 _ _).symm
      _ = g OnePoint.infty := by rw [hR]
  have hstep_neg : ∀ n : ℤ, g (OnePoint.some n) = g OnePoint.infty →
      g (OnePoint.some (n - 1)) = g OnePoint.infty := by
    intro n hn
    have hL : quandleULift.inv (ULift.up (Sum.inl (OnePoint.some n))) u₀ =
        ULift.up (Sum.inl (OnePoint.some (n - 1))) := rfl
    have hR : quandleULift.inv (ULift.up (Sum.inl OnePoint.infty)) u₀ =
        ULift.up (Sum.inl OnePoint.infty) := rfl
    calc g (OnePoint.some (n - 1))
        = φ (quandleULift.inv (ULift.up (Sum.inl (OnePoint.some n))) u₀) := by rw [hL]
      _ = B.inv (g (OnePoint.some n)) (φ u₀) := hhom.2 _ _
      _ = B.inv (g OnePoint.infty) (φ u₀) := by rw [hn]
      _ = φ (quandleULift.inv (ULift.up (Sum.inl OnePoint.infty)) u₀) := (hhom.2 _ _).symm
      _ = g OnePoint.infty := by rw [hR]
  have hall_diff : ∀ d : ℤ, g (OnePoint.some (n₀ + d)) = g OnePoint.infty := by
    intro d
    induction d using Int.induction_on with
    | zero => simpa using hn₀
    | succ k ih =>
      have : n₀ + (↑k + 1 : ℤ) = (n₀ + ↑k) + 1 := by ring
      rw [this]
      exact hstep_pos _ ih
    | pred k ih =>
      have : n₀ + (-(↑k : ℤ) - 1) = (n₀ + -(↑k : ℤ)) - 1 := by ring
      rw [this]
      exact hstep_neg _ ih
  simpa using hall_diff (-n₀)

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_453519.main.{u}) := by
  intro hmain
  have hact_cont : Continuous (fun p : ULift.{u} BaseQ × ULift.{u} BaseQ =>
      quandleULift.{u}.act p.1 p.2) :=
    continuous_uliftUp.comp (continuous_actBase.comp
      ((continuous_uliftDown.comp continuous_fst).prodMk
        (continuous_uliftDown.comp continuous_snd)))
  have hinv_cont : Continuous (fun p : ULift.{u} BaseQ × ULift.{u} BaseQ =>
      quandleULift.{u}.inv p.1 p.2) :=
    continuous_uliftUp.comp (continuous_invBase.comp
      ((continuous_uliftDown.comp continuous_fst).prodMk
        (continuous_uliftDown.comp continuous_snd)))
  have hiff := hmain (ULift.{u} BaseQ) inferInstance quandleULift.{u} hact_cont hinv_cont
  have htd : TotallyDisconnectedSpace (ULift.{u} BaseQ) := by
    refine ⟨fun s _ hconn x hx y hy => ?_⟩
    have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := BaseQ)
      (ULift.down '' s) (Set.subset_univ _)
      (hconn.image ULift.down continuous_uliftDown.continuousOn)
      (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
    exact ULift.down_injective hsub
  have hstone : CompactSpace (ULift.{u} BaseQ) ∧ T2Space (ULift.{u} BaseQ) ∧
      TotallyDisconnectedSpace (ULift.{u} BaseQ) :=
    ⟨inferInstance, inferInstance, htd⟩
  rcases hiff.mp hstone with
    ⟨I, ⟨i₀⟩, ord, _, F, _, B, bond, _, _, _, e, he_hom⟩
  let _ordI : Preorder I := ord
  let _topF : ∀ i, TopologicalSpace (F i) := fun _ => ⊥
  have he_eq : e (ULift.up (Sum.inl (OnePoint.some 0))) =
      e (ULift.up (Sum.inl OnePoint.infty)) := by
    apply Subtype.ext
    ext i
    have hcont_i : @Continuous (ULift.{u} BaseQ) (F i) _ ⊥ (fun x => (e x).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp e.continuous)
    exact continuous_hom_const_on_int (B i) (fun x => (e x).val i) hcont_i (he_hom i)
  have hinj := e.injective he_eq
  have hbase : (OnePoint.some (0 : ℤ) : OnePoint ℤ) = OnePoint.infty :=
    Sum.inl.inj (congrArg ULift.down hinj)
  exact OnePoint.coe_ne_infty 0 hbase

end OMA.P453519

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453519.main) :=
  OMA.P453519.disproof_aux
