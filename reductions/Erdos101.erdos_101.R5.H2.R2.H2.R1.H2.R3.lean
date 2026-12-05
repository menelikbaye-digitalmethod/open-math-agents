import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R1

-- Reduction Erdos101.erdos_101.R5.H2.R2.H2.R1.H2.R3 of step Erdos101.erdos_101.R5.H2.R2.H2.R1.H2
-- Credit: @zazesty

/-!
# Separation of Component Identification and Single-Curve Degree Bound (`R5.H2.R2.H2.R1.H2.R3`)

Splits the nonlinear Elekes-Szabo triple-line rigidity target
`Erdos101.erdos_101.R5.H2.R2.H2.R1.H2` (`F.totalDegree ≤ 3 ∧ G ∣ F ∧ H ∣ F`) into its
two canonical geometric ingredients:
- `H1`: Non-associated component sparsity: if `F, G, H` are nonlinear irreducible curves
  of degree at most `d` with `¬ (G ∣ F)`, then at most `< δ |S|²` lines meet `S ∩ V(F)`,
  `S ∩ V(G)`, and `S ∩ V(H)` at three distinct points.
- `H2`: Single-curve degree-four exclusion: a single irreducible curve `F` of degree
  `4 ≤ deg F ≤ d` supports fewer than `δ |S|²` lines meeting `S ∩ V(F)` in three distinct
  points.

In `main`, `H1` applied to `(F, G, H)` forces `G ∣ F`; swapping `(y, z)` along each line
`line[ℝ, x, y] = line[ℝ, x, z]` and applying `H1` to `(F, H, G)` forces `H ∣ F`; divisibility
then puts all three marked points of every line in `B` onto `V(F)`, where `H2` forces
`F.totalDegree ≤ 3`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Non-associated component sparsity: three nonlinear irreducible plane curves `F, G, H`
of degree at most `d` with `¬ (G ∣ F)` cannot support `δ |S|²` lines carrying distinct
points `x ∈ S ∩ V(F)`, `y ∈ S ∩ V(G)`, and `z ∈ S ∩ V(H)`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
      Irreducible G → 2 ≤ G.totalDegree → G.totalDegree ≤ d →
      Irreducible H → 2 ≤ H.totalDegree → H.totalDegree ≤ d →
      ¬ (G ∣ F) →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
          eval (fun k => x k) F = 0 ∧ eval (fun k => y k) G = 0 ∧ eval (fun k => z k) H = 0) →
        (B.card : ℝ) < δ * (S.card : ℝ) ^ 2

/-- Single-curve degree-four exclusion: an irreducible plane curve `F` of degree
`4 ≤ deg F ≤ d` supports fewer than `δ |S|²` lines carrying three distinct points of
`S ∩ V(F)`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    ∀ F : MvPolynomial (Fin 2) ℝ,
      Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
      ∀ B : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
          eval (fun k => x k) F = 0 ∧ eval (fun k => y k) F = 0 ∧ eval (fun k => z k) F = 0) →
        (B.card : ℝ) < δ * (S.card : ℝ) ^ 2

lemma eval_zero_of_dvd {P Q : MvPolynomial (Fin 2) ℝ} (hdvd : P ∣ Q) {p : ℝ²}
    (hP : eval (fun k => p k) P = 0) : eval (fun k => p k) Q = 0 := by
  obtain ⟨R, rfl⟩ := hdvd
  rw [map_mul, hP, zero_mul]

lemma line_swap_points {x y z : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hxz : x ≠ z) (hL : line[ℝ, x, y] = L) (hzL : z ∈ L) :
    line[ℝ, x, z] = L ∧ y ∈ L := by
  have hxL : x ∈ L := hL ▸ left_mem_affineSpan_pair ℝ x y
  have hyL : y ∈ L := hL ▸ right_mem_affineSpan_pair ℝ x y
  have hxzL : line[ℝ, x, z] = L := by
    rw [← hL]
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ x y) (hL ▸ hzL) hxz
  exact ⟨hxzL, hyL⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1.H2 := by
  intro hdistinct hsingle d δ hδ
  obtain ⟨N1, hN1⟩ := hdistinct d δ hδ
  obtain ⟨N2, hN2⟩ := hsingle d δ hδ
  refine ⟨max N1 N2, ?_⟩
  intro S hNS F G H hP B hBcard hBwit
  have hF := hP F (by simp)
  have hG := hP G (by simp)
  have hH := hP H (by simp)
  have hGF : G ∣ F := by
    by_contra hndvd
    have hlt := hN1 S ((le_max_left N1 N2).trans hNS) F G H
      hF.1 hF.2.1 hF.2.2 hG.1 hG.2.1 hG.2.2 hH.1 hH.2.1 hH.2.2 hndvd B hBwit
    linarith
  have hHF : H ∣ F := by
    by_contra hndvd
    have hBwit' : ∀ L ∈ B, ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ S,
        x ≠ z ∧ x ≠ y ∧ z ≠ y ∧ line[ℝ, x, z] = L ∧ y ∈ L ∧
        eval (fun k => x k) F = 0 ∧ eval (fun k => z k) H = 0 ∧ eval (fun k => y k) G = 0 := by
      intro L hL
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hline, hzL, hFx, hGy, hHz⟩ := hBwit L hL
      obtain ⟨hxzL, hyL⟩ := line_swap_points hxz hline hzL
      exact ⟨x, hx, z, hz, y, hy, hxz, hxy, hyz.symm, hxzL, hyL, hFx, hHz, hGy⟩
    have hlt := hN1 S ((le_max_left N1 N2).trans hNS) F H G
      hF.1 hF.2.1 hF.2.2 hH.1 hH.2.1 hH.2.2 hG.1 hG.2.1 hG.2.2 hndvd B hBwit'
    linarith
  have hFdeg3 : F.totalDegree ≤ 3 := by
    by_contra hgt
    push Not at hgt
    have hBwitF : ∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
        eval (fun k => x k) F = 0 ∧ eval (fun k => y k) F = 0 ∧ eval (fun k => z k) F = 0 := by
      intro L hL
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hline, hzL, hFx, hGy, hHz⟩ := hBwit L hL
      exact ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz, hline, hzL, hFx,
        eval_zero_of_dvd hGF hGy, eval_zero_of_dvd hHF hHz⟩
    have hlt := hN2 S ((le_max_right N1 N2).trans hNS) F hF.1 hgt hF.2.2 B hBwitF
    linarith
  exact ⟨hFdeg3, hGF, hHF⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R1_H2_R3
