import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1

open EuclideanGeometry
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K N : ℕ, ∀ U W : Finset ℝ²,
    N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ≤ W.card → ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
    (∀ f : ℝ² → ℝ, (f = (fun p => p 0) ∨ f = (fun p => p 1) ∨
      f = (fun p => p 0 + p 1) ∨ f = (fun p => p 1 - lam*p 0)) →
      ∃ B : Finset ℝ, δ * (U.card : ℝ) ≤ B.card ∧
        ∀ b ∈ B, 3 ≤ (U.filter (fun p => f p = b)).card) →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
    ∀ Lob : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ)^2 ≤ Lob.card →
    (∀ L ∈ Lob, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0+p 1 ≠ q 0+q 1 ∧ p 1-lam*p 0 ≠ q 1-lam*q 0) →

    ∃ (S : Finset (AffineSubspace ℝ ℝ²)) (q : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
      S.Nonempty ∧ S ⊆ Lob ∧
      (∀ L ∈ S, (∀ i, q L i ∈ W ∧ q L i ∈ L) ∧ Function.Injective (fun i => q L i 0)) ∧
      S.card * U.card^2 ≤ K * ∑ L ∈ S, (S.filter (fun M =>
        ∃ a b d e : ℝ, a*e-b*d ≠ 0 ∧ ∀ i, d*q L i 0+e ≠ 0 ∧
          q M i 0 * (d*q L i 0+e) = a*q L i 0+b)).card

def H2 : Prop :=
  ∀ (x y : Fin 4 → ℝ) (a b d e : ℝ), a*e-b*d ≠ 0 →
    (∀ i, d*x i+e ≠ 0 ∧ y i*(d*x i+e) = a*x i+b) →
    Function.Injective x → Function.Injective y →
    ((y 3-y 2)*(y 1-y 0))/((y 3-y 0)*(y 1-y 2)) =
    ((x 3-x 2)*(x 1-x 0))/((x 3-x 0)*(x 1-x 2))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1.H1 := by
  classical
  intro geom invariant δ hδ
  obtain ⟨K,N,hK⟩ := geom δ hδ
  refine ⟨K,N,?_⟩
  intro U W hn hw hnc hd lam h0 h1 hf hc Lob hl ho
  obtain ⟨S,q,hs,hsub,hq,hm⟩ := hK U W hn hw hnc hd lam h0 h1 hf hc Lob hl ho
  let x := fun (L : AffineSubspace ℝ ℝ²) (i : Fin 4) => q L i 0
  let c := fun L => ((x L 3-x L 2)*(x L 1-x L 0))/((x L 3-x L 0)*(x L 1-x L 2))
  refine ⟨S,c,hs,hsub,hm.trans (Nat.mul_le_mul_left K (Finset.sum_le_sum ?_)),?_⟩
  · intro L hL
    apply Finset.card_le_card
    intro M hM
    obtain ⟨hmS,a,b,d,e,hdet,he⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_filter.mpr ⟨hmS,invariant (x L) (x M) a b d e hdet he
      (hq L hL).2 (hq M hmS).2⟩
  · intro L hL
    obtain ⟨hp,hi⟩ := hq L hL
    refine ⟨q L,hp,hi,?_⟩
    have hn₁ : x L 3 ≠ x L 0 := hi.ne (by decide : (3 : Fin 4) ≠ 0)
    have hn₂ : x L 1 ≠ x L 2 := hi.ne (by decide : (1 : Fin 4) ≠ 2)
    exact (div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hn₁) (sub_ne_zero.mpr hn₂))).symm

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1
