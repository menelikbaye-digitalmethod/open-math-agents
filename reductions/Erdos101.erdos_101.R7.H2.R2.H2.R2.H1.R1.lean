import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2

-- Reduction Erdos101.erdos_101.R7.H2.R2.H2.R2.H1.R1 of step Erdos101.erdos_101.R7.H2.R2.H2.R2.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1

open EuclideanGeometry
open scoped Classical

-- Averaging over four-colorings retains a fixed fraction of any indexed
-- family of ordered quadruples, even when different quadruples overlap.
def H1 : Prop :=
  ∀ (F : Finset (AffineSubspace ℝ ℝ²)) (q : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
    (∀ L ∈ F, Function.Injective (q L)) →
    ∃ (c : ℝ² → Fin 4) (G : Finset (AffineSubspace ℝ ℝ²)), G ⊆ F ∧
      F.card ≤ 256 * G.card ∧ ∀ L ∈ G, ∀ i, c (q L i) = i

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ W : Finset ℝ², W.card ≤ n → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ (r : ℝ) (F : Finset (AffineSubspace ℝ ℝ²)),
      ∀ c : ℝ² → Fin 4,
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        ∃ q : Fin 4 → ℝ², (∀ i, q i ∈ W ∧ q i ∈ L ∧ c (q i) = i) ∧
          Function.Injective (fun i => q i 0) ∧
          (q 3 0-q 2 0)*(q 1 0-q 0 0) = r*((q 3 0-q 0 0)*(q 1 0-q 2 0))) →
      k^2 * F.card ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2.H1 := by
  classical
  intro extract bound k hk
  obtain ⟨N, hN⟩ := bound (16*k) (by omega)
  refine ⟨N, ?_⟩
  intro n hn W hw hnc r F hF
  choose q hmem hinj heq using fun L (h : L ∈ F) => (hF L h).2
  let Q (L : AffineSubspace ℝ ℝ²) : Fin 4 → ℝ² :=
    if h : L ∈ F then q L h else fun _ => 0
  have hQ (L) (h : L ∈ F) : Q L = q L h := dif_pos h
  obtain ⟨c,G,hsub,hcard,hcol⟩ := extract F Q (by
    intro L h
    rw [hQ L h]
    exact fun i j hij => hinj L h (congrArg (fun p : ℝ² => p 0) hij))
  have small := hN n hn W hw hnc r G c (by
    intro L h
    have hm := hsub h
    refine ⟨(hF L hm).1, q L hm, ?_, hinj L hm, heq L hm⟩
    intro i
    exact ⟨(hmem L hm i).1, (hmem L hm i).2, by simpa only [hQ L hm] using hcol L h i⟩)
  calc
    k^2 * F.card ≤ k^2 * (256 * G.card) := Nat.mul_le_mul_left _ hcard
    _ = (16*k)^2 * G.card := by ring
    _ ≤ n^2 := small

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H1_R1
