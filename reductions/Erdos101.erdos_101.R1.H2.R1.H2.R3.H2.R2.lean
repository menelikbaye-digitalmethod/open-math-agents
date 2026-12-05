import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3

/-!
# Center-fiber disjoint decomposition and general-position shear for R1.H2.R1.H2.R3.H2

We reduce `Erdos101.erdos_101.R1.H2.R1.H2.R3.H2` (disjoint-curve concurrent-quadruple energy
bound) into three steps:
- `H1`: two distinct concurrent lines meet in a unique point, so partitioning concurrent
  quadruples by their concurrency center `z ∈ W` yields the exact disjoint fiber sum
  `Q.card = ∑ z ∈ W, (Q_z).card`.
- `H2`: general-position horizontal shear `p ↦ p 0 + t * p 1` injective on `U ∪ V ∪ W`.
- `H3`: concurrent-quadruple energy bound `o(n^3)` equipped with the exact fiberwise center sum
  and general-position shear coordinate.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Exact disjoint center-fiber decomposition of concurrent quadruples over `z ∈ W`. -/
def H1 : Prop :=
  ∀ U V W : Finset ℝ²,
    let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
    Q.card = ∑ z ∈ W, (Q.filter (fun q =>
      z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card

/-- General-position horizontal shear projection injective on a finite point set. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q

/-- Disjoint-curve concurrent-quadruple energy bound equipped with the exact center-fiber
sum and injective shear coordinate `t` on `U ∪ V ∪ W`. -/
def H3 : Prop :=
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
        let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
          ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
            z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
        Q.card = ∑ z ∈ W, (Q.filter (fun q =>
          z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
          z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card →
        ∀ t : ℝ, (∀ p ∈ U ∪ V ∪ W, ∀ q ∈ U ∪ V ∪ W, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        (Q.card : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 d η hη
  obtain ⟨N, hN⟩ := h3 d η hη
  refine ⟨N, fun n hn F G H hF hG hH hFG hdF hdG hdH hFd hGd hHd U V W hU hV hW hdisj hNC hUF hVG hWH => ?_⟩
  have hfib := h1 U V W
  obtain ⟨t, ht⟩ := h2 (U ∪ V ∪ W)
  exact hN n hn F G H hF hG hH hFG hdF hdG hdH hFd hGd hHd U V W hU hV hW hdisj hNC hUF hVG hWH hfib t ht

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2
