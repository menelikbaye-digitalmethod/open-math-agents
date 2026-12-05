import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
# Monotone tripartite extraction on the positive-slope branch

H1 extracts from any family of positive-slope 3-point lines over a finite planar
set U a pairwise disjoint 3-partition W1, W2, W3 of subsets of U together with
a line-injective set T of at least A.card / 27 collinear triples whose points
are strictly increasing in both coordinates.

H2 isolates the remaining open curve-extraction step on such a dense monotone
tripartite configuration with 12-colored witness points in B.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Positive-slope 3-point lines yield a disjoint 3-partition with a 1/27-dense
    line-injective family of strictly x- and y-monotone collinear triples. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, (∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) ∧
      ∃ p₁ ∈ U, ∃ p₂ ∈ U, ∃ p₃ ∈ U,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) →
    ∃ W1 W2 W3 : Finset ℝ²,
      W1 ⊆ U ∧ W2 ⊆ U ∧ W3 ⊆ U ∧
      Disjoint W1 W2 ∧ Disjoint W1 W3 ∧ Disjoint W2 W3 ∧
      ∃ T : Finset (ℝ² × ℝ² × ℝ²),
        A.card ≤ 27 * T.card ∧
        (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
          e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0 ∧
          e.1 1 < e.2.1 1 ∧ e.2.1 1 < e.2.2 1 ∧
          e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧ line[ℝ, e.1, e.2.1] ∈ A) ∧
        (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1])

/-- Curve extraction from a dense monotone tripartite family of witnessed lines. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B W1 W2 W3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
    W1 ⊆ W \ B → W2 ⊆ W \ B → W3 ⊆ W \ B →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ∀ χ : ℝ² → Fin 12, ∀ T : Finset (ℝ² × ℝ² × ℝ²),
      η * (W.card : ℝ) ^ 2 ≤ (T.card : ℝ) →
      (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
      (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
        e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0 ∧
        e.1 1 < e.2.1 1 ∧ e.2.1 1 < e.2.2 1 ∧
        e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
        (∀ q ∈ B, q ∉ line[ℝ, e.1, e.2.1]) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
          line[ℝ, e.1, e.2.1] = line[ℝ, p₁, p₂] ∧ p₃ ∈ line[ℝ, e.1, e.2.1] ∧
          ∃ w : Fin 12 → ℝ², Function.Injective w ∧ (∀ i, w i ∈ B ∧ χ (w i) = i) ∧
            line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p₁ ∈ line[ℝ, w 0, w 1] ∧ p₁ ∈ line[ℝ, w 2, w 3] ∧
            line[ℝ, w 4, w 5] ≠ line[ℝ, w 6, w 7] ∧ p₂ ∈ line[ℝ, w 4, w 5] ∧ p₂ ∈ line[ℝ, w 6, w 7] ∧
            line[ℝ, w 8, w 9] ≠ line[ℝ, w 10, w 11] ∧ p₃ ∈ line[ℝ, w 8, w 9] ∧ p₃ ∈ line[ℝ, w 10, w 11]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 C ρ hρ _
  obtain ⟨d, c, hc, N, hN⟩ := h2 C (ρ / 108) (by positivity)
  refine ⟨d, c, hc, N, ?_⟩
  intro W B Uhi hW h5 hB hBc _ χ A Ahi Adir hAdir_sub hAhi_sub _ _ hAdir_card hslope _ _ _ hAwit _
  have hAdir_hyp : ∀ L ∈ Adir, (∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < (x 0 - y 0) * (x 1 - y 1)) ∧
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L := by
    intro L hL
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hs := hslope L hL x hx y hy hxy
      simpa only [one_mul] using hs
    · obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L, _⟩ :=
        hAwit L (hAhi_sub (hAdir_sub hL))
      exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp₃L⟩
  obtain ⟨W1, W2, W3, hW1, hW2, hW3, h12, h13, h23, T, hTbound, hTmem, hTinj⟩ :=
    h1 (W \ B) Adir hAdir_hyp
  have hTcard : (ρ / 108) * (W.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by
    have hTboundR : (Adir.card : ℝ) ≤ 27 * (T.card : ℝ) := by exact_mod_cast hTbound
    linarith
  refine hN W B W1 W2 W3 hW h5 hB hBc hW1 hW2 hW3 h12 h13 h23 χ T hTcard hTinj ?_
  intro e he
  obtain ⟨he1, he2, he3, hx12, hx23, hy12, hy23, hecol, heAdir⟩ := hTmem e he
  obtain ⟨hBdisj, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12p, h13p, h23p, hLeq, hp₃L, hwit⟩ :=
    hAwit (line[ℝ, e.1, e.2.1]) (hAhi_sub (hAdir_sub heAdir))
  exact ⟨he1, he2, he3, hx12, hx23, hy12, hy23, hecol, hBdisj,
    p₁, hp₁, p₂, hp₂, p₃, hp₃, h12p, h13p, h23p, hLeq, hp₃L, hwit⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R1_H2_R1_H1_R1
