import OMAStatements.S_mo_427464
import Mathlib

open OMA.S_mo_427464 in
theorem OMA.solution : type_of% @OMA.S_mo_427464.main := by
  intro V E G _ _ _ _ s t A B
  constructor
  · rintro ⟨g, hg⟩ v
    have key : ∀ {x y : V} (p : Walk s t x y), hol B p = (g x)⁻¹ * hol A p * g y := by
      intro x y p
      induction p with
      | nil v => simp [hol]
      | edge e => simpa [hol] using hg e
      | append p q ihp ihq => simp only [hol, ihp, ihq]; group
      | reverse p ih => simp only [hol, ih]; group
    exact ⟨g v, fun p => key p⟩
  · intro h
    classical
    choose c hc using h
    have key : ∀ (e : E) (r r' : V) (p : Walk s t r (s e)) (q : Walk s t r' (t e)), r = r' →
        B e = ((hol A p)⁻¹ * c r * hol B p)⁻¹ * A e * ((hol A q)⁻¹ * c r' * hol B q) := by
      intro e r r' p q hrr
      subst hrr
      have h' := hc r (Walk.append (Walk.append p (Walk.edge e)) (Walk.reverse q))
      simp only [hol] at h'
      calc B e = (hol B p)⁻¹ * (hol B p * B e * (hol B q)⁻¹) * hol B q := by group
        _ = (hol B p)⁻¹ * ((c r)⁻¹ * (hol A p * A e * (hol A q)⁻¹) * c r) * hol B q := by
              rw [h']
        _ = _ := by group
    have eqv : Equivalence (fun x y : V => Nonempty (Walk s t x y)) :=
      ⟨fun x => ⟨.nil x⟩, fun {x y} h => h.elim fun p => ⟨.reverse p⟩,
        fun {x y z} h1 h2 => h1.elim fun p => h2.elim fun q => ⟨.append p q⟩⟩
    let S : Setoid V := ⟨_, eqv⟩
    let rep : V → V := fun w => (Quotient.mk S w).out
    have hP : ∀ w, Nonempty (Walk s t (rep w) w) := fun w => Quotient.mk_out (s := S) w
    let P : ∀ w, Walk s t (rep w) w := fun w => Classical.choice (hP w)
    have hrep : ∀ x y : V, Walk s t x y → rep x = rep y := by
      intro x y p
      have : Quotient.mk S x = Quotient.mk S y := Quotient.sound ⟨p⟩
      show (Quotient.mk S x).out = (Quotient.mk S y).out
      rw [this]
    refine ⟨fun w => (hol A (P w))⁻¹ * c (rep w) * hol B (P w), ?_⟩
    intro e
    exact key e _ _ (P _) (P _) (hrep _ _ (Walk.edge e))
