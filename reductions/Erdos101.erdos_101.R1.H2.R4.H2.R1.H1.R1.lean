import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1

/-!
A quadratically dense family of triple lines forces a common curve of degree at most
three. Two nonassociated irreducible factors of degree at least two already require
degree four. The degree bound is proved below for every nonzero common multiple.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1

open EuclideanGeometry MvPolynomial

/-- The cubic exception in the Elekes–Szabó triple-line theorem. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U0 U1 U2 : Finset ℝ², U0.card ≤ n → U1.card ≤ n → U2.card ≤ n →
      ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 →
        2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
        2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
        2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ B, ∃ p0 ∈ U0, ∃ p1 ∈ U1, ∃ p2 ∈ U2,
            p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧ L = line[ℝ, p0, p1] ∧ p2 ∈ L) →
          η * (n : ℝ) ^ 2 ≤ (B.card : ℝ) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            G0 ∣ P ∧ G1 ∣ P ∧ G2 ∣ P

/-- Distinct irreducible factors contribute additively to total degree. -/
def H2 : Prop :=
  ∀ F G P : MvPolynomial (Fin 2) ℝ,
    Irreducible F → Irreducible G → ¬ Associated F G →
    P ≠ 0 → F ∣ P → G ∣ P → F.totalDegree + G.totalDegree ≤ P.totalDegree

lemma degree_of_common_multiple : H2 := by
  intro F G P hF hG hFG hP hFP hGP
  obtain ⟨Q, hQ⟩ := hFP
  have hnot : ¬ G ∣ F := fun h => hFG (hG.associated_of_dvd hF h).symm
  rw [hQ] at hGP
  obtain ⟨R, hR⟩ := (hG.prime.dvd_mul.mp hGP).resolve_left hnot
  have hprod : F * G ∣ P := ⟨R, by rw [hQ, hR, mul_assoc]⟩
  simpa only [totalDegree_mul_of_isDomain hF.ne_zero hG.ne_zero] using
    totalDegree_le_of_dvd_of_isDomain hprod hP

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1.H1 := by
  intro rigidity degree d η hη
  obtain ⟨N, hN⟩ := rigidity d η hη
  refine ⟨N, ?_⟩
  intro n hn U0 U1 U2 hu0 hu1 hu2 G0 G1 G2 hi0 hi1 hi2 hl0 hd0 hl1 hd1 hl2 hd2
    hdistinct hz0 hz1 hz2 B hB
  by_contra! hdense
  obtain ⟨P, hP, hdeg, h0, h1, _⟩ :=
    hN n hn U0 U1 U2 hu0 hu1 hu2 G0 G1 G2 hi0 hi1 hi2
      hl0 hd0 hl1 hd1 hl2 hd2 hz0 hz1 hz2 B hB hdense
  have hsum := degree G0 G1 P hi0 hi1 hdistinct hP h0 h1
  omega

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1
