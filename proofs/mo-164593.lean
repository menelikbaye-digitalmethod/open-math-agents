import OMAStatements.S_mo_164593
import Mathlib
open CategoryTheory OMA.S_mo_164593
private theorem both {A : Ambient} {X Y : Space A} (h : Same X Y) : Acts LinearMap.id X Y ∧ Acts LinearMap.id Y X := by
  obtain ⟨e,h⟩ := h
  exact ⟨⟨e.toContinuousLinearMap,h⟩, ⟨e.symm.toContinuousLinearMap, fun y => by simpa using (h (e.symm y)).symm⟩⟩
private theorem sameOf {A : Ambient} {X Y : Space A} (h : Acts LinearMap.id X Y) (k : Acts LinearMap.id Y X) : Same X Y := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  have l : Function.LeftInverse g f := fun x => X.inj ((k (f x)).trans (h x))
  have r : Function.RightInverse g f := fun y => Y.inj ((h (g y)).trans (k y))
  exact ⟨{ toLinearEquiv := { f.toLinearMap with invFun := g, left_inv := l, right_inv := r }, continuous_toFun := f.continuous, continuous_invFun := g.continuous },h⟩
theorem OMA.solution : type_of% @OMA.S_mo_164593.main := by
  intro I
  constructor
  · intro h a b c d hab _
    let η : (restrict I a b ⋙ restrict I c d) ≅ restrict I (mix a b c) (mix a b d) :=
      NatIso.ofComponents (fun X =>
        let p := both (h X a b c hab)
        let q := both (h X a b d hab)
        { hom := ⟨LinearMap.id,p.1,q.1⟩, inv := ⟨LinearMap.id,p.2,q.2⟩, hom_inv_id := Subtype.ext rfl, inv_hom_id := Subtype.ext rfl })
        (fun _ => Subtype.ext rfl)
    exact ⟨η, fun _ => ⟨rfl,rfl⟩⟩
  · intro h X a b t hab
    let d : Param := mix t ⟨(1+t.val)/2, by constructor <;> linarith [t.property.1,t.property.2]⟩ ⟨1/2, by norm_num⟩
    have ht : t < d := by
      change t.val < (1-(1/2:ℝ))*t.val+(1/2:ℝ)*((1+t.val)/2)
      linarith [t.property.2]
    obtain ⟨η,hη⟩ := h a b t d hab ht
    have p := (η.hom.app X).property.1
    have q := (η.inv.app X).property.1
    change Acts (η.hom.app X).val (I.atP ((restrict I a b).obj X) t) (I.atP X (mix a b t)) at p
    change Acts (η.inv.app X).val (I.atP X (mix a b t)) (I.atP ((restrict I a b).obj X) t) at q
    rw [(hη X).1] at p
    rw [(hη X).2] at q
    exact sameOf p q
