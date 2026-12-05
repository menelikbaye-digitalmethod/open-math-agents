import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1.H2.R1.H2
-- Shorter proof of the identical statement: port of the merged proof of WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1.H2.R1.H2 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

import Mathlib

/-! Count points fibrewise over the x-coordinate. -/

theorem wc_two_roots {F : Type} [Field F] (W : WeierstrassCurve F) (x y1 y2 y3 : F)
    (h1 : W.toAffine.Equation x y1) (h2 : W.toAffine.Equation x y2)
    (h3 : W.toAffine.Equation x y3) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) : y2 = y3 := by
  rw [WeierstrassCurve.Affine.equation_iff] at h1 h2 h3
  have k2 : (y1 - y2) * (y1 + y2 + W.toAffine.a₁ * x + W.toAffine.a₃) = 0 := by
    linear_combination h1 - h2
  have k3 : (y1 - y3) * (y1 + y3 + W.toAffine.a₁ * x + W.toAffine.a₃) = 0 := by
    linear_combination h1 - h3
  have l2 := (mul_eq_zero.mp k2).resolve_left (sub_ne_zero.mpr h12)
  have l3 := (mul_eq_zero.mp k3).resolve_left (sub_ne_zero.mpr h13)
  linear_combination l2 - l3

theorem wc_fibre_le {F : Type} [Field F] (W : WeierstrassCurve F) (s : Finset (F × F))
    (hs : ∀ p ∈ s, W.toAffine.Equation p.1 p.2) (x : F) (hx : ∀ p ∈ s, p.1 = x) :
    s.card ≤ 2 := by
  by_contra h
  push_neg at h
  obtain ⟨⟨xa, ya⟩, ha, ⟨xb, yb⟩, hb, ⟨xc, yc⟩, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have xa' : xa = x := hx _ ha
  have xb' : xb = x := hx _ hb
  have xc' : xc = x := hx _ hc
  have ea : W.toAffine.Equation x ya := by rw [← xa']; exact hs _ ha
  have eb : W.toAffine.Equation x yb := by rw [← xb']; exact hs _ hb
  have ec : W.toAffine.Equation x yc := by rw [← xc']; exact hs _ hc
  have nab : ya ≠ yb := fun e => hab (Prod.ext (xa'.trans xb'.symm) e)
  have nac : ya ≠ yc := fun e => hac (Prod.ext (xa'.trans xc'.symm) e)
  exact hbc (Prod.ext (xb'.trans xc'.symm) (wc_two_roots W x ya yb yc ea eb ec nab nac))

theorem wc_affine_card_le {F : Type} [Field F] [Fintype F] (W : WeierstrassCurve F)
    (A : Finset (F × F)) (hA : ∀ p ∈ A, W.toAffine.Equation p.1 p.2) :
    A.card ≤ 2 * Fintype.card F := by
  classical
  calc A.card ≤ 2 * (A.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro b _
        apply wc_fibre_le W _ (fun p hp => hA p (Finset.mem_filter.mp hp).1) b
        intro p hp
        exact (Finset.mem_filter.mp hp).2
    _ ≤ 2 * Fintype.card F := by
        gcongr
        exact Finset.card_le_univ _

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro F _ _ W
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have hN : Nat.card W.toAffine.Point =
      Nat.card {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} + 1 := by
    have e : W.toAffine.Point ≃ Option {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} :=
      WeierstrassCurve.Affine.nonsingularPointEquiv W.toAffine
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
      Nat.card_eq_fintype_card]
  have hS : Nat.card {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} ≤
      2 * Fintype.card F := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply wc_affine_card_le W
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have h1 : 1 ≤ Nat.card W.toAffine.Point := by omega
  have h2 : Nat.card W.toAffine.Point ≤ 2 * Nat.card F + 1 := by omega
  have r1 : (1 : ℝ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast h1
  have r2 : (Nat.card W.toAffine.Point : ℝ) ≤ 2 * Nat.card F + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith
