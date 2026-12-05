import OMAStatements.S_mo_184230
import Mathlib

open OMA.S_mo_184230

theorem OMA.solution : type_of% @OMA.S_mo_184230.main := by
  intro V G _ hG X _ _ _
  letI : TopologicalSpace V := ⊥
  intro i hi hd
  let q := Quot.mk (Glue G)
  let v (a : V) := q (Sum.inl a)
  let arc (e : Edge G) (t : unitInterval) := q (Sum.inr ⟨e,t⟩)
  have hc (e : Edge G) : Continuous (arc e) :=
    continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk (i := e)))
  have hl (e : Edge G) : arc e 0 = v e.val.1 := Quot.sound (.left e)
  have hr (e : Edge G) : arc e 1 = v e.val.2 := Quot.sound (.right e)
  have seg (t : unitInterval) : Joined 0 t :=
    ⟨{ toFun := fun s => s * t, continuous_toFun := continuous_id.mul continuous_const,
       source' := zero_mul _, target' := one_mul _ }⟩
  have step {a b : V} (hab : G.Adj a b) : Joined (v a) (v b) := by
    let e : Edge G := ⟨(a,b),hab⟩
    have h := (seg 1).map (hc e)
    rw [hl, hr] at h
    exact h
  have vv (a b : V) : Joined (v a) (v b) := by
    obtain ⟨w⟩ := hG a b
    induction w with
    | nil => exact Joined.refl _
    | cons hab _ ih => exact (step hab).trans ih
  obtain ⟨a⟩ := hG.nonempty
  have allp (z : Complex G) : Joined (v a) z := by
    induction z using Quot.inductionOn with
    | _ z =>
      rcases z with b | ⟨e,t⟩
      · exact vv a b
      · have h := (seg t).map (hc e)
        rw [hl] at h
        exact (vv a e.val.1).trans h
  letI : PathConnectedSpace (Complex G) := ⟨⟨v a⟩, fun x y => (allp x).symm.trans (allp y)⟩
  letI : PreconnectedSpace X := hd.preconnectedSpace hi.continuous
  exact { toNonempty := ⟨i (v a)⟩ }
