import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2

-- Reduction Erdos101.erdos_101.R7.H2.R2.H2.R2.H2.R1 of step Erdos101.erdos_101.R7.H2.R2.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators

-- Count ordered collisions of realized cross-ratios on a family of carriers.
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
    ∃ (S : Finset (AffineSubspace ℝ ℝ²)) (c : AffineSubspace ℝ ℝ² → ℝ),
      S.Nonempty ∧ S ⊆ Lob ∧
      S.card * U.card^2 ≤ K * ∑ L ∈ S, (S.filter (fun M => c M = c L)).card ∧
      ∀ L ∈ S, ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L) ∧
        Function.Injective (fun i => q i 0) ∧
        (q 3 0-q 2 0)*(q 1 0-q 0 0) = c L*((q 3 0-q 0 0)*(q 1 0-q 2 0))

-- A collision lower bound forces a large monochromatic fiber.
def H2 : Prop :=
  ∀ {α : Type} (S : Finset α) (c : α → ℝ) (K m : ℕ), S.Nonempty →
    S.card * m ≤ K * ∑ a ∈ S, (S.filter (fun b => c b = c a)).card →
    ∃ r : ℝ, m ≤ K * (S.filter (fun b => c b = r)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2.H2 := by
  classical
  intro collisions extract δ hδ
  obtain ⟨K,N,hK⟩ := collisions δ hδ
  refine ⟨K+1,N,?_⟩
  intro U W hn hW hnc hw lam h0 h1 frame core Lob dense oblique
  obtain ⟨S,c,hs,hsub,hmass,hq⟩ :=
    hK U W hn hW hnc hw lam h0 h1 frame core Lob dense oblique
  obtain ⟨r,hr⟩ := extract S c K (U.card^2) hs hmass
  let F := S.filter (fun b => c b = r)
  refine ⟨{r},fun _ => W,fun _ => F,?_,?_,?_⟩
  · simpa only [Finset.sum_singleton] using
      (Finset.card_le_card hW).trans (Nat.le_mul_of_pos_left U.card (Nat.zero_lt_succ K))
  · simpa only [Finset.sum_singleton] using
      hr.trans (Nat.mul_le_mul_right F.card (Nat.le_succ K))
  · intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    refine ⟨fun _ h => h,fun _ h => hsub (Finset.mem_filter.mp h).1,?_⟩
    intro L hL
    obtain ⟨hS,he⟩ := Finset.mem_filter.mp hL
    obtain ⟨q,hqL,hinj,heq⟩ := hq L hS
    refine ⟨⟨q 0,(hqL 0).1,q 1,(hqL 1).1,?_,(hqL 0).2,(hqL 1).2⟩,
      q,hqL,hinj,he ▸ heq⟩
    intro h
    have hi : (0 : Fin 4) = 1 := hinj (congrArg (fun p : ℝ² => p 0) h)
    exact (by decide : (0 : Fin 4) ≠ 1) hi

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1
