import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5
import Mathlib

/-!
# Coordinate Non-Degeneracy and Barycentric Ratio Elimination (`Erdos101.R2.H1.R3.H2.R1.H2.R5.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H2` by proving first-coordinate
distinctness for all three points of each non-vertical barycentric triple and eliminating the
auxiliary coefficient functions `a`, `b`, and `d`:
1. `H1`: Whenever `x 0 ≠ y 0` and `(a : ℝ) + (b : ℝ) = 1`, `(a : ℝ) • x + (b : ℝ) • y = z`,
   `d = b / a` with units `a, b, d : ℝˣ`, it follows that `x 0 ≠ z 0`, `y 0 ≠ z 0`,
   `z ∈ line[ℝ, x, y]`, and `a`, `b`, `d` equal the explicit first-coordinate ratios.
2. `H2`: The uniform minimum-degree bounded-ratio core extraction stated directly in terms of
   first-coordinate ratios over `ℝ` with pairwise distinct first coordinates on every triple.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Non-vertical barycentric triples have pairwise distinct first coordinates, lie on `line[ℝ, x, y]`,
and have coefficients explicitly determined by first coordinates. -/
def H1 : Prop :=
  ∀ x y z : ℝ², x 0 ≠ y 0 →
    ∀ a b d : ℝˣ, (a : ℝ) + (b : ℝ) = 1 → (a : ℝ) • x + (b : ℝ) • y = z → d = b / a →
      x 0 ≠ z 0 ∧ y 0 ≠ z 0 ∧ z ∈ line[ℝ, x, y] ∧
      (a : ℝ) = (z 0 - y 0) / (x 0 - y 0) ∧
      (b : ℝ) = (z 0 - x 0) / (y 0 - x 0) ∧
      (d : ℝ) = (x 0 - z 0) / (z 0 - y 0)

/-- Minimum-degree bounded-ratio core extraction using explicit first-coordinate triangle ratios over `ℝ`. -/
def H2 : Prop :=
  ∀ η₀ : ℝ, 0 < η₀ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T₂ : Finset (S × S × S), ExplicitDisjoint T₂ → η₀ * (S.card : ℝ) ^ 2 ≤ T₂.card →
      (T₂ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
        (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0) →
      (∀ e ∈ T₂,
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.1 = e.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.1 = e.2.1)).card ∧
        (η₀ / 3) * (S.card : ℝ) ≤ (T₂.filter (fun f => f.2.2 = e.2.2)).card) →
    ∃ T : Finset (S × S × S), T ⊆ T₂ ∧ η * (S.card : ℝ) ^ 2 ≤ T.card ∧
      ∃ K : Finset ℝ, K.card ≤ k ∧ ∀ w₁ w₂ w₃ x y z : S,
        (x, y, w₁) ∈ T → (x, w₂, z) ∈ T → (w₃, y, z) ∈ T →
          (((z : ℝ²) 0 - (w₂ : ℝ²) 0) / ((x : ℝ²) 0 - (w₂ : ℝ²) 0)) *
          (((x : ℝ²) 0 - (w₁ : ℝ²) 0) / ((w₁ : ℝ²) 0 - (y : ℝ²) 0)) /
          (((z : ℝ²) 0 - (w₃ : ℝ²) 0) / ((y : ℝ²) 0 - (w₃ : ℝ²) 0)) ∈ K

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5.H2 := by
  intro h1 h2 η₀ hη₀
  obtain ⟨k, η, hη, N, hCore⟩ := h2 η₀ hη₀
  refine ⟨k, η, hη, N, ?_⟩
  intro S hS hcap T₂ hED hcard hInj hPts hdeg a b d hBary
  have hPts' : ∀ e ∈ T₂, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
      (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 := by
    intro e he
    obtain ⟨h12, h13, h23, hline, h01⟩ := hPts e he
    obtain ⟨hsum, hlin, hd⟩ := hBary e he
    obtain ⟨h02, h12', hmem, _⟩ := h1 (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²) h01
      (a e.1 e.2.2) (b e.2.1 e.2.2) (d e.1 e.2.1) hsum hlin hd
    exact ⟨h12, h13, h23, hmem, hline, h01, h02, h12'⟩
  obtain ⟨T, hTsub, hTcard, K, hKcard, hKmem⟩ :=
    hCore S hS hcap T₂ hED hcard hInj hPts' hdeg
  let K' : Finset ℝˣ :=
    K.attach.image (fun r => if hr : r.1 = 0 then 1 else Units.mk0 r.1 hr)
  refine ⟨T, hTsub, hTcard, K', ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hKcard)
  · intro x y z ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ⟨w₃, hw₃⟩
    have hw₁' : (x, y, w₁) ∈ T₂ := hTsub hw₁
    have hw₂' : (x, w₂, z) ∈ T₂ := hTsub hw₂
    have hw₃' : (w₃, y, z) ∈ T₂ := hTsub hw₃
    have ha : (a x z : ℝ) = ((z : ℝ²) 0 - (w₂ : ℝ²) 0) / ((x : ℝ²) 0 - (w₂ : ℝ²) 0) := by
      have h01 := (hPts (x, w₂, z) hw₂').2.2.2.2
      obtain ⟨hsum, hlin, hd⟩ := hBary (x, w₂, z) hw₂'
      exact (h1 (x : ℝ²) (w₂ : ℝ²) (z : ℝ²) h01
        (a x z) (b w₂ z) (d x w₂) hsum hlin hd).2.2.2.1
    have hd : (d x y : ℝ) = ((x : ℝ²) 0 - (w₁ : ℝ²) 0) / ((w₁ : ℝ²) 0 - (y : ℝ²) 0) := by
      have h01 := (hPts (x, y, w₁) hw₁').2.2.2.2
      obtain ⟨hsum, hlin, hd⟩ := hBary (x, y, w₁) hw₁'
      exact (h1 (x : ℝ²) (y : ℝ²) (w₁ : ℝ²) h01
        (a x w₁) (b y w₁) (d x y) hsum hlin hd).2.2.2.2.2
    have hb : (b y z : ℝ) = ((z : ℝ²) 0 - (w₃ : ℝ²) 0) / ((y : ℝ²) 0 - (w₃ : ℝ²) 0) := by
      have h01 := (hPts (w₃, y, z) hw₃').2.2.2.2
      obtain ⟨hsum, hlin, hd⟩ := hBary (w₃, y, z) hw₃'
      exact (h1 (w₃ : ℝ²) (y : ℝ²) (z : ℝ²) h01
        (a w₃ z) (b y z) (d w₃ y) hsum hlin hd).2.2.2.2.1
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

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R5_H2_R1
