import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3
import Mathlib

/-!
# Vertical-Line Quadruple Elimination for Concurrent-Quadruple Energy

We reduce `OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.H2` by removing concurrent quadruples
`((x₁, x₂), (y₁, y₂))` for which either `line[ℝ, x₁, y₁]` or `line[ℝ, x₂, y₂]` is vertical:
under `NonCollinearFor 5 (U ∪ V ∪ W)`, at most `4` points lie on any line, so fixing the
two `U`-coordinates leaves at most `4^3 = 64` choices when one line is vertical, giving at
most `128 * n^2` vertical quadruples altogether (negligible compared to `η * n^3`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Under `NonCollinearFor 5 (U ∪ V ∪ W)` with `Disjoint U V` and `|U|, |V|, |W| ≤ n`, at
most `128 * n^2` concurrent quadruples `((x₁, x₂), (y₁, y₂)) ∈ (U × U) × (V × V)` have a
vertical line `x₁ 0 = y₁ 0` or `x₂ 0 = y₂ 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
    Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
    (((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      (q.1.1 0 = q.2.1 0 ∨ q.1.2 0 = q.2.2 0) ∧
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card ≤ 128 * n ^ 2

/-- Disjoint-curve concurrent-quadruple energy bound restricted to quadruples whose two
concurrent lines are both non-vertical (`q.1.1 0 ≠ q.2.1 0 ∧ q.1.2 0 ≠ q.2.2 0`). -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
        Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
        (∀ x ∈ U, eval (fun i => x i) F = 0) →
        (∀ y ∈ V, eval (fun i => y i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        ((((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
          q.1.1 0 ≠ q.2.1 0 ∧ q.1.2 0 ≠ q.2.2 0 ∧
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
          ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
            z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 d η hη
  obtain ⟨N₀, hN₀⟩ := h2 d (η / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (256 / η) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn F G H hF hG hH hFG hF2 hG2 hH2 hFd hGd hHd U V W hU hV hW hdisj hcap hUF hVG hWH
  let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  let Qv := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    (q.1.1 0 = q.2.1 0 ∨ q.1.2 0 = q.2.2 0) ∧
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  let Qnv := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 0 ≠ q.2.1 0 ∧ q.1.2 0 ≠ q.2.2 0 ∧
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  have hQsub : Q ⊆ Qv ∪ Qnv := by
    intro q hq
    obtain ⟨hqmem, hrest⟩ := Finset.mem_filter.mp hq
    by_cases hv : q.1.1 0 = q.2.1 0 ∨ q.1.2 0 = q.2.2 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqmem, hv, hrest⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqmem, ?_, ?_, hrest⟩)
      · intro h; exact hv (Or.inl h)
      · intro h; exact hv (Or.inr h)
  have hcard : Q.card ≤ Qv.card + Qnv.card :=
    (Finset.card_le_card hQsub).trans (Finset.card_union_le Qv Qnv)
  have hcardR : (Q.card : ℝ) ≤ (Qv.card : ℝ) + (Qnv.card : ℝ) := by exact_mod_cast hcard
  have hvR : (Qv.card : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by
    exact_mod_cast h1 n U V W hU hV hW hdisj hcap
  have hnvR : (Qnv.card : ℝ) ≤ (η / 2) * (n : ℝ) ^ 3 :=
    hN₀ n ((le_max_left N₀ N₁).trans hn) F G H hF hG hH hFG hF2 hG2 hH2 hFd hGd hHd
      U V W hU hV hW hdisj hcap hUF hVG hWH
  have hn_ge : 256 / η ≤ (n : ℝ) := by
    have hc : 256 / η ≤ (Nat.ceil (256 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (256 / η) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc.trans (by exact_mod_cast hle)
  have h256 : (256 : ℝ) ≤ η * (n : ℝ) := by
    have := (div_le_iff₀ hη).mp hn_ge
    linarith
  have h128 : 128 * (n : ℝ) ^ 2 ≤ (η / 2) * (n : ℝ) ^ 3 := by
    have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
    nlinarith
  change (Q.card : ℝ) ≤ η * (n : ℝ) ^ 3
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1
