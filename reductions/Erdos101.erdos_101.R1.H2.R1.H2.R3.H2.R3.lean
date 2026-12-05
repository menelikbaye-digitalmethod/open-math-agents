import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3

/-!
# Heavy concurrent center extraction and single-center secant-pair squaring for R1.H2.R1.H2.R3.H2

We reduce `Erdos101.erdos_101.R1.H2.R1.H2.R3.H2` (disjoint-curve concurrent-quadruple energy
bound `o(n^3)`) to a single-center `U × V` secant-pair bound:
- `H1`: if `η * n ^ 3 < Q.card` with `W.card ≤ n`, averaging over `W` yields a heavy center
  `z₀ ∈ W` whose concurrent-quadruple fiber satisfies `η * n ^ 2 < (Q_{z₀}).card`.
- `H2`: every concurrent-quadruple fiber `Q_{z₀}` embeds injectively into the square of the
  single-center secant set `S(z₀) = {(x, y) ∈ U × V | z₀ ≠ x ∧ z₀ ≠ y ∧ z₀ ∈ line[ℝ, x, y]}`,
  forcing `(Q_{z₀}).card ≤ S(z₀).card ^ 2`.
- `H3`: ruling out a point `z₀ ∈ W` with `η * n ^ 2 < S(z₀).card ^ 2` on three nonlinear
  irreducible curves `F, G, H`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Pigeonholing over `W` extracts a heavy concurrent center `z₀ ∈ W` with quadratic fiber
`η * n ^ 2 < (Q_{z₀}).card`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ n : ℕ, ∀ U V W : Finset ℝ², W.card ≤ n →
    let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
    η * (n : ℝ) ^ 3 < (Q.card : ℝ) →
    ∃ z₀ ∈ W, η * (n : ℝ) ^ 2 < ((Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ)

/-- Every center fiber `Q_{z₀}` embeds injectively into `S(z₀) × S(z₀)` where `S(z₀)` is the set
of `U × V` secant pairs collinear with `z₀`. -/
def H2 : Prop :=
  ∀ U V W : Finset ℝ², ∀ z₀ ∈ W,
    let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
    (Q.filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])).card ≤
    ((U ×ˢ V).filter (fun xy => z₀ ≠ xy.1 ∧ z₀ ≠ xy.2 ∧ z₀ ∈ line[ℝ, xy.1, xy.2])).card ^ 2

/-- Ruling out a single point `z₀ ∈ W` with `η * n ^ 2 < S(z₀).card ^ 2` for `U ⊆ Z(F)`,
`V ⊆ Z(G)` disjoint and `W ⊆ Z(H)` on nonlinear irreducible curves of degree at most `d`. -/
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
        ∀ z₀ ∈ W,
          (((U ×ˢ V).filter (fun xy => z₀ ≠ xy.1 ∧ z₀ ≠ xy.2 ∧ z₀ ∈ line[ℝ, xy.1, xy.2])).card : ℝ) ^ 2 ≤
            η * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 d η hη
  obtain ⟨N, hN⟩ := h3 d η hη
  refine ⟨N, fun n hn F G H hF hG hH hFG hdF hdG hdH hFd hGd hHd U V W hU hV hW hdisj hNC hUF hVG hWH => ?_⟩
  by_contra hnot
  have hgt := lt_of_not_ge hnot
  obtain ⟨z₀, hz₀, hfib⟩ := h1 η hη n U V W hW hgt
  have hsq : (((((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).filter (fun q =>
      z₀ ≠ q.1.1 ∧ z₀ ≠ q.2.1 ∧ z₀ ≠ q.1.2 ∧ z₀ ≠ q.2.2 ∧
      z₀ ∈ line[ℝ, q.1.1, q.2.1] ∧ z₀ ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) ≤
      (((U ×ˢ V).filter (fun xy => z₀ ≠ xy.1 ∧ z₀ ≠ xy.2 ∧ z₀ ∈ line[ℝ, xy.1, xy.2])).card : ℝ) ^ 2 := by
    exact_mod_cast h2 U V W z₀ hz₀
  have hle := hN n hn F G H hF hG hH hFG hdF hdG hdH hFd hGd hHd U V W hU hV hW hdisj hNC hUF hVG hWH z₀ hz₀
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3
