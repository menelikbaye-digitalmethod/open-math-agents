import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4

/-! Dense marked triples on two irreducible cubics and their shared secants. -/
namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- In a dense family of marked collinear triples on a curve without linear
components, a single irreducible cubic carries a positive-density subfamily.
This is the component pigeonhole consequence of the Elekes–Szabó triple-line theorem. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 → G.totalDegree ≤ d →
      (∀ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q → Q ∣ G → 2 ≤ Q.totalDegree) →
      (∀ p ∈ T, eval (fun i => p i) G = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), ε * (T.card : ℝ)^2 ≤ A.card →
    ∀ x y z : AffineSubspace ℝ ℝ² → ℝ²,
      (∀ L ∈ A, x L ∈ T ∧ y L ∈ T ∧ z L ∈ T ∧
        x L ≠ y L ∧ x L ≠ z L ∧ y L ≠ z L ∧ line[ℝ, x L, y L] = L ∧ z L ∈ L) →
      ∃ Q : MvPolynomial (Fin 2) ℝ, Irreducible Q ∧ Q.totalDegree = 3 ∧
        ∃ D ⊆ A, δ * (T.card : ℝ)^2 ≤ D.card ∧
          ∀ L ∈ D, eval (fun i => x L i) Q = 0 ∧
            eval (fun i => y L i) Q = 0 ∧ eval (fun i => z L i) Q = 0

/-- Two irreducible plane cubics can support at most 36 lines carrying
overlapping triples with four distinct marks. For distinct curves each
line joins two of at most nine common points; for coincident curves a
fourth distinct zero forces a line component. -/
def H2 : Prop :=
  ∀ Q R : MvPolynomial (Fin 2) ℝ,
    Irreducible Q → Q.totalDegree = 3 → Irreducible R → R.totalDegree = 3 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, ∃ p : Fin 4 → ℝ², Function.Injective p ∧ line[ℝ, p 0, p 1] = L ∧
        p 2 ∈ L ∧ p 3 ∈ L ∧
        eval (fun i => p 0 i) Q = 0 ∧ eval (fun i => p 1 i) Q = 0 ∧
        eval (fun i => p 2 i) Q = 0 ∧ eval (fun i => p 0 i) R = 0 ∧
        eval (fun i => p 1 i) R = 0 ∧ eval (fun i => p 3 i) R = 0) →
      A.card ≤ 36

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4.H2 := by
  classical
  intro capture overlap d C η hη
  obtain ⟨δ, hδ, N, hN⟩ := capture d η hη
  obtain ⟨γ, hγ, M, hM⟩ := capture d δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (36 / γ)
  refine ⟨max (max N M) (max K 1), ?_⟩
  intro T B hsize hcap _ _ G hG _ _ hdeg hnl hzero A hA
  by_contra! hdense
  have hn : N ≤ T.card := by omega
  have hm : M ≤ T.card := by omega
  have hrich L (hL : L ∈ A) := (hA L hL).1
  let U (L : AffineSubspace ℝ ℝ²) := T.filter (fun p => p ∈ L)
  let p (L : AffineSubspace ℝ ℝ²) (i : Fin 4) : ℝ² :=
    if h : L ∈ A then
      ((Finset.equivFinOfCardEq (s := U L)
        (OMA.R_Erdos101_erdos_101_R1.four_points (hrich L h))).symm i).val
    else 0
  have hmem L (hL : L ∈ A) (i : Fin 4) : p L i ∈ T ∧ p L i ∈ L := by
    simp only [p, dif_pos hL]
    exact Finset.mem_filter.mp (Subtype.property _)
  have hinj L (hL : L ∈ A) : Function.Injective (p L) := by
    intro i j he
    simp only [p, dif_pos hL] at he
    exact Equiv.injective _ (Subtype.ext he)
  have hline L (hL : L ∈ A) : line[ℝ, p L 0, p L 1] = L :=
    OMA.R_Erdos101_erdos_101_R1.line_through (hrich L hL)
      (hmem L hL 0).2 (hmem L hL 1).2 ((hinj L hL).ne (by decide))
  have triple L (hL : L ∈ A) (k : Fin 4) (hk₀ : 0 ≠ k) (hk₁ : 1 ≠ k) :
      p L 0 ∈ T ∧ p L 1 ∈ T ∧ p L k ∈ T ∧
      p L 0 ≠ p L 1 ∧ p L 0 ≠ p L k ∧ p L 1 ≠ p L k ∧
      line[ℝ, p L 0, p L 1] = L ∧ p L k ∈ L :=
    ⟨(hmem L hL 0).1, (hmem L hL 1).1, (hmem L hL k).1,
      (hinj L hL).ne (show (0 : Fin 4) ≠ 1 by decide), (hinj L hL).ne hk₀,
      (hinj L hL).ne hk₁, hline L hL, (hmem L hL k).2⟩
  obtain ⟨Q, hQ, hdQ, D, hDA, hD, hDQ⟩ := hN T hn hcap G hG hdeg hnl hzero A hdense
    (fun L => p L 0) (fun L => p L 1) (fun L => p L 2)
    (fun L hL => triple L hL 2 (by decide) (by decide))
  obtain ⟨R, hR, hdR, E, hED, hE, hER⟩ := hM T hm hcap G hG hdeg hnl hzero D hD
    (fun L => p L 0) (fun L => p L 1) (fun L => p L 3)
    (fun L hL => triple L (hDA hL) 3 (by decide) (by decide))
  have hbound := overlap Q R hQ hdQ hR hdR E (by
    intro L hL
    have ha := hDA (hED hL)
    obtain ⟨q₀, q₁, q₂⟩ := hDQ L (hED hL)
    obtain ⟨r₀, r₁, r₃⟩ := hER L hL
    exact ⟨p L, hinj L ha, hline L ha, (hmem L ha 2).2, (hmem L ha 3).2,
      q₀, q₁, q₂, r₀, r₁, r₃⟩)
  have hkt : (K : ℝ) ≤ T.card := by exact_mod_cast (show K ≤ T.card by omega)
  have ht : (1 : ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
  have hsq : (T.card : ℝ) ≤ (T.card : ℝ)^2 := by nlinarith
  have hlarge := (div_lt_iff₀ hγ).mp (hK.trans_le (hkt.trans hsq))
  have hsmall : (E.card : ℝ) ≤ 36 := by exact_mod_cast hbound
  linarith only [hlarge, hsmall, hE]

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3
