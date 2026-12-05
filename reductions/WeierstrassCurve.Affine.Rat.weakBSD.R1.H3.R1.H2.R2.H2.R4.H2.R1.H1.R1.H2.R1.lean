import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1

open scoped Classical
-- Unique factorization of Gaussian integers gives four ordered factorizations
-- at a pair of coprime norms, one for each unit acting on the first factor.
def H1 : Prop := ∀ a b : ℕ, a.Coprime b →
  ∃ e : ({z : GaussianInt // z.norm = (a : ℤ)} × {z : GaussianInt // z.norm = (b : ℤ)}) ≃ ({z : GaussianInt // z.norm = ((a*b : ℕ) : ℤ)} × Fin 4),
    ∀ z, (e z).1.val = z.1.val * z.2.val

-- The norm fiber is contained in the square of side twice the norm plus one.
def H2 : Prop := ∀ n : ℕ, Finite {z : GaussianInt // z.norm = (n : ℤ)}

-- The four Gaussian units give the normalized coefficient at one.
def H3 : Prop := ∀ w : GaussianInt → ℂ, (∀ u : GaussianIntˣ, w u.val = 1) →
  (∑' z : GaussianInt, if z.norm = (1 : ℤ) then w z else 0) = 4

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1.H2 := by
  classical
  intro hfac hfin hone m hm h4 χ
  dsimp only
  intro hu
  let q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
  let w := fun z : GaussianInt => χ (q z) * GaussianInt.toComplex z
  have hw (x y : GaussianInt) : w (x*y) = w x * w y := by
    simp [w, map_mul]
    ring
  let V (n : ℕ) := ↥({z : GaussianInt | z.norm = (n : ℤ)} : Set GaussianInt)
  letI (n : ℕ) : Fintype (V n) := @Fintype.ofFinite _ (hfin n)
  have hv (n : ℕ) : (∑' z : GaussianInt, if z.norm = (n : ℤ) then w z else 0) =
      ∑ z : V n, w z.val := by
    rw [← tsum_fintype (L := .unconditional _)]
    symm
    calc
      _ = ∑' x : GaussianInt, ({z : GaussianInt | z.norm = (n : ℤ)} : Set GaussianInt).indicator w x :=
        tsum_subtype (s := {z : GaussianInt | z.norm = (n : ℤ)}) (f := w)
      _ = _ := tsum_congr (fun z => by by_cases hz : z.norm = (n : ℤ) <;> simp [Set.indicator, hz])
  constructor
  · change (∑' z : GaussianInt, if z.norm = ((1 : ℕ) : ℤ) then w z else 0) / 4 = 1
    norm_cast
    rw [hone w hu]
    norm_num
  · intro a b hab
    change (∑' z : GaussianInt, if z.norm = ((a*b : ℕ) : ℤ) then w z else 0) / 4 =
      ((∑' z : GaussianInt, if z.norm = (a : ℤ) then w z else 0) / 4) *
      ((∑' z : GaussianInt, if z.norm = (b : ℤ) then w z else 0) / 4)
    simp only [hv]
    obtain ⟨e,he⟩ := hfac a b hab
    let e' : V a × V b ≃ V (a*b) × Fin 4 := e
    have hs : (∑ p : V a × V b, w p.1.val * w p.2.val) =
        ∑ p : V (a*b) × Fin 4, w p.1.val := by
      apply Fintype.sum_equiv e'
      intro z
      change w z.1.val * w z.2.val = w (e z).1.val
      rw [he,hw]
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, ← Finset.sum_mul] at hs
    linear_combination -hs / 16

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1
