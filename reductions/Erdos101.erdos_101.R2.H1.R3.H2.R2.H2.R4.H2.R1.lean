import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4
import Mathlib

/-!
# Coordinate Elimination of Barycentric Coefficients (`Erdos101.R2.H1.R3.H2.R2.H2.R4.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H2` by eliminating the auxiliary
barycentric coefficient functions `a`, `b`, and `d`:
1. `H1`: On any collinear triple `(x, y, z)` in `ℝ²` with distinct first coordinates and
   barycentric relation `a + b = 1`, `a • x + b • y = z`, `d = b / a`, we have `z ∈ line[ℝ, x, y]`
   and `a`, `b`, `d` are explicitly determined by the first coordinates `x 0`, `y 0`, `z 0`.
2. `H2`: Bounded-ratio core extraction phrased directly in terms of the collinearity condition
   `e.2.2 ∈ line[ℝ, e.1, e.2.1]` and the explicit first-coordinate triangle ratio over `ℝ`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Explicit first-coordinate formulas and collinearity for a barycentric triple in `ℝ²`. -/
def H1 : Prop :=
  ∀ x y z : ℝ², x 0 ≠ y 0 → x 0 ≠ z 0 → y 0 ≠ z 0 →
    ∀ a b d : ℝˣ, (a : ℝ) + (b : ℝ) = 1 → (a : ℝ) • x + (b : ℝ) • y = z → d = b / a →
      z ∈ line[ℝ, x, y] ∧
      (a : ℝ) = (z 0 - y 0) / (x 0 - y 0) ∧
      (b : ℝ) = (z 0 - x 0) / (y 0 - x 0) ∧
      (d : ℝ) = (x 0 - z 0) / (z 0 - y 0)

/-- Bounded-ratio core extraction using explicit first-coordinate triangle ratios over `ℝ`. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
    ∀ T₁ : Finset (S × S × S), ExplicitDisjoint T₁ → (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∃ c : S → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T₁,
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 162) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) →
    ∃ T : Finset (S × S × S), T ⊆ T₁ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝ, K.card ≤ k ∧ ∀ w₁ w₂ w₃ x y z : S,
        (x, y, w₁) ∈ T → (x, w₂, z) ∈ T → (w₃, y, z) ∈ T →
          (((z : ℝ²) 0 - (w₂ : ℝ²) 0) / ((x : ℝ²) 0 - (w₂ : ℝ²) 0)) *
          (((x : ℝ²) 0 - (w₁ : ℝ²) 0) / ((w₁ : ℝ²) 0 - (y : ℝ²) 0)) /
          (((z : ℝ²) 0 - (w₃ : ℝ²) 0) / ((y : ℝ²) 0 - (w₃ : ℝ²) 0)) ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨k, η, hη, N, hCore⟩ := h2 η₀ hη₀
  refine ⟨k, η, hη, N, ?_⟩
  intro S hS hcap hgp T₁ hED hcard hInj hPts hcol hdeg a b d hBary
  have hPts' : ∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e he
    obtain ⟨h12, h13, h23, hline⟩ := hPts e he
    obtain ⟨hsum, hlin, hd⟩ := hBary e he
    have h01 : (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 :=
      (hgp e.1.1 e.1.2 e.2.1.1 e.2.1.2 (fun h => h12 (Subtype.ext h))).1
    have h02 : (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 :=
      (hgp e.1.1 e.1.2 e.2.2.1 e.2.2.2 (fun h => h13 (Subtype.ext h))).1
    have h12' : (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 :=
      (hgp e.2.1.1 e.2.1.2 e.2.2.1 e.2.2.2 (fun h => h23 (Subtype.ext h))).1
    have hmem := (h1 (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) h01 h02 h12'
      (a e.1 e.2.2) (b e.2.1 e.2.2) (d e.1 e.2.1) hsum hlin hd).1
    exact ⟨h12, h13, h23, hmem, hline⟩
  obtain ⟨T, hTsub, hTcard, K, hKcard, hKmem⟩ :=
    hCore S hS hcap hgp T₁ hED hcard hInj hPts' hcol hdeg
  let K' : Finset ℝˣ :=
    K.attach.image (fun r => if hr : r.1 = 0 then 1 else Units.mk0 r.1 hr)
  refine ⟨T, hTsub, hTcard, K', ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hKcard)
  · intro x y z ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ⟨w₃, hw₃⟩
    have hw₁' : (x, y, w₁) ∈ T₁ := hTsub hw₁
    have hw₂' : (x, w₂, z) ∈ T₁ := hTsub hw₂
    have hw₃' : (w₃, y, z) ∈ T₁ := hTsub hw₃
    have ha : (a x z : ℝ) = ((z : ℝ²) 0 - (w₂ : ℝ²) 0) / ((x : ℝ²) 0 - (w₂ : ℝ²) 0) := by
      obtain ⟨h12, h13, h23, _⟩ := hPts (x, w₂, z) hw₂'
      obtain ⟨hsum, hlin, hd⟩ := hBary (x, w₂, z) hw₂'
      exact (h1 (x : ℝ²) (w₂ : ℝ²) (z : ℝ²)
        (hgp x.1 x.2 w₂.1 w₂.2 (fun h => h12 (Subtype.ext h))).1
        (hgp x.1 x.2 z.1 z.2 (fun h => h13 (Subtype.ext h))).1
        (hgp w₂.1 w₂.2 z.1 z.2 (fun h => h23 (Subtype.ext h))).1
        (a x z) (b w₂ z) (d x w₂) hsum hlin hd).2.1
    have hd : (d x y : ℝ) = ((x : ℝ²) 0 - (w₁ : ℝ²) 0) / ((w₁ : ℝ²) 0 - (y : ℝ²) 0) := by
      obtain ⟨h12, h13, h23, _⟩ := hPts (x, y, w₁) hw₁'
      obtain ⟨hsum, hlin, hd⟩ := hBary (x, y, w₁) hw₁'
      exact (h1 (x : ℝ²) (y : ℝ²) (w₁ : ℝ²)
        (hgp x.1 x.2 y.1 y.2 (fun h => h12 (Subtype.ext h))).1
        (hgp x.1 x.2 w₁.1 w₁.2 (fun h => h13 (Subtype.ext h))).1
        (hgp y.1 y.2 w₁.1 w₁.2 (fun h => h23 (Subtype.ext h))).1
        (a x w₁) (b y w₁) (d x y) hsum hlin hd).2.2.2
    have hb : (b y z : ℝ) = ((z : ℝ²) 0 - (w₃ : ℝ²) 0) / ((y : ℝ²) 0 - (w₃ : ℝ²) 0) := by
      obtain ⟨h12, h13, h23, _⟩ := hPts (w₃, y, z) hw₃'
      obtain ⟨hsum, hlin, hd⟩ := hBary (w₃, y, z) hw₃'
      exact (h1 (w₃ : ℝ²) (y : ℝ²) (z : ℝ²)
        (hgp w₃.1 w₃.2 y.1 y.2 (fun h => h12 (Subtype.ext h))).1
        (hgp w₃.1 w₃.2 z.1 z.2 (fun h => h13 (Subtype.ext h))).1
        (hgp y.1 y.2 z.1 z.2 (fun h => h23 (Subtype.ext h))).1
        (a w₃ z) (b y z) (d w₃ y) hsum hlin hd).2.2.1
    have hmemK : ((a x z * d x y / b y z : ℝˣ) : ℝ) ∈ K := by
      have hr : ((a x z * d x y / b y z : ℝˣ) : ℝ) =
          (((z : ℝ²) 0 - (w₂ : ℝ²) 0) / ((x : ℝ²) 0 - (w₂ : ℝ²) 0)) *
          (((x : ℝ²) 0 - (w₁ : ℝ²) 0) / ((w₁ : ℝ²) 0 - (y : ℝ²) 0)) /
          (((z : ℝ²) 0 - (w₃ : ℝ²) 0) / ((y : ℝ²) 0 - (w₃ : ℝ²) 0)) := by
        simp only [Units.val_div_eq_div_val, Units.val_mul]
        rw [ha, hd, hb]
      rw [hr]
      exact hKmem w₁ w₂ w₃ x y z hw₁ hw₂ hw₃
    refine Finset.mem_image.mpr ⟨⟨_, hmemK⟩, Finset.mem_attach _ _, ?_⟩
    have hne : ((a x z * d x y / b y z : ℝˣ) : ℝ) ≠ 0 := Units.ne_zero _
    rw [dif_neg hne]
    exact Units.ext rfl

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R4_H2_R1
