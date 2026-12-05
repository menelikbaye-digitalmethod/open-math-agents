import OMAStatements.S_mo_218808
import Mathlib

/-!
AI-assisted (Claude). Credit @timlantin.

Standard untwisting: if the H-action on V extends to G, then
G ×_H V → G/H × V, [g, v] ↦ (gH, g • v) is a bijection with inverse
(gH, w) ↦ [g, g⁻¹ • w].
-/

namespace OMA.P218808

open OMA.S_mo_218808

universe u v

variable {G : Type u} [Group G] {H : Subgroup G} {V : Type v} [MulAction H V] [MulAction G V]

theorem coe_inv_smul (hext : ExtendsRepresentation G H V) (h : H) (v : V) :
    (h⁻¹ : H) • v = ((h : G)⁻¹) • v := by
  rw [← hext]
  simp

def fwd (hext : ExtendsRepresentation G H V) : AssociatedBundle G H V → RightCoset G H × V :=
  Quotient.lift
    (fun p : G × V => ((Quotient.mk (rightCosetSetoid G H) p.1 : RightCoset G H), p.1 • p.2))
    (by
      rintro ⟨g, v⟩ ⟨g', v'⟩ ⟨h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      refine Prod.ext (Quotient.sound ⟨h, rfl⟩) ?_
      show g • v = (g * (h : G)) • ((h⁻¹ : H) • v)
      rw [coe_inv_smul hext, mul_smul, smul_inv_smul])

def bwd (hext : ExtendsRepresentation G H V) (x : RightCoset G H × V) : AssociatedBundle G H V :=
  Quotient.lift
    (fun g : G => (Quotient.mk (assocSetoid G H V) (g, g⁻¹ • x.2) : AssociatedBundle G H V))
    (by
      rintro a b ⟨h, hb⟩
      subst hb
      refine Quotient.sound ⟨h, rfl, ?_⟩
      show (a * (h : G))⁻¹ • x.2 = (h⁻¹ : H) • (a⁻¹ • x.2)
      rw [coe_inv_smul hext, mul_inv_rev, mul_smul])
    x.1

theorem left_inv (hext : ExtendsRepresentation G H V) (x : AssociatedBundle G H V) :
    bwd hext (fwd hext x) = x := by
  induction x using Quotient.ind with
  | _ p =>
    obtain ⟨g, v⟩ := p
    show (Quotient.mk (assocSetoid G H V) (g, g⁻¹ • g • v) : AssociatedBundle G H V)
      = Quotient.mk (assocSetoid G H V) (g, v)
    rw [inv_smul_smul]

theorem right_inv (hext : ExtendsRepresentation G H V) (x : RightCoset G H × V) :
    fwd hext (bwd hext x) = x := by
  obtain ⟨c, w⟩ := x
  induction c using Quotient.ind with
  | _ g =>
    show ((Quotient.mk (rightCosetSetoid G H) g : RightCoset G H), g • g⁻¹ • w)
      = (Quotient.mk (rightCosetSetoid G H) g, w)
    rw [smul_inv_smul]

end OMA.P218808

theorem OMA.solution : type_of% @OMA.S_mo_218808.main := by
  intro G _ H V _ _ hext
  exact ⟨⟨OMA.P218808.fwd hext, OMA.P218808.bwd hext,
    OMA.P218808.left_inv hext, OMA.P218808.right_inv hext⟩⟩
