import OMAStatements.S_mo_150567
import Mathlib
namespace OMA.S_mo_150567
lemma genus_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : genus G = genus H := by
  classical
  unfold genus
  have hs : (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℤ) else 0) =
      ∑ x : W, ∑ y : W, if H.Adj x y then (1 : ℤ) else 0 := by
    apply Fintype.sum_equiv e.toEquiv
    intro x
    apply Fintype.sum_equiv e.toEquiv
    intro y
    change (if G.Adj x y then (1 : ℤ) else 0) = if H.Adj (e x) (e y) then 1 else 0
    rw [e.map_adj_iff]
  rw [hs, Fintype.card_congr e.toEquiv]
lemma transport {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (hv : Weierstrass G v) : Weierstrass H (e v) := by
  classical
  intro w
  obtain ⟨f, hf⟩ := hv (e.symm w)
  refine ⟨fun y => f (e.symm y), ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := e.toEquiv.surjective x
  have hl : lap H (fun y => f (e.symm y)) (e a) = lap G f a := by
    unfold lap
    apply Eq.symm
    apply Fintype.sum_equiv e.toEquiv
    intro y
    change (if G.Adj a y then f a - f y else 0) = if H.Adj (e a) (e y) then f (e.symm (e a)) - f (e.symm (e y)) else 0
    rw [e.map_adj_iff]
    simp
  change 0 ≤ pointDiv (genus H) (e v) w (e a) + lap H (fun y => f (e.symm y)) (e a)
  rw [hl, ← genus_iso e]
  have hp : pointDiv (genus G) (e v) w (e a) = pointDiv (genus G) v (e.symm w) a := by
    unfold pointDiv
    simp only [e.injective.eq_iff]
    have he : e a = w ↔ a = e.symm w := by
      constructor
      · intro h; simpa using congrArg e.symm h
      · intro h; simp [h]
    rw [he]
  rw [hp]
  exact hf a
end OMA.S_mo_150567
theorem OMA.solution : type_of% @OMA.S_mo_150567.main := by
  intro V W _ _ G H _ _ e v
  constructor
  · exact OMA.S_mo_150567.transport e v
  · intro h
    simpa using OMA.S_mo_150567.transport e.symm (e v) h
