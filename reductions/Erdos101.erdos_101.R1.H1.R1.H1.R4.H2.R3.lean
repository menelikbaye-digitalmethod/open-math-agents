import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R4.H2.R3 of step Erdos101.erdos_101.R1.H1.R1.H1.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop := ∀ d : ℕ, ∀ G : MvPolynomial (Fin 2) ℝ,
  G ≠ 0 → G.totalDegree ≤ d → ∀ S : Finset ℝ²,
  ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
  (∀ L ∈ A, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G = 0) →
  ∃ F : MvPolynomial (Fin 2) ℝ, Irreducible F ∧ F ∣ G ∧ F.totalDegree ≤ d ∧
    ∃ B ⊆ A, A.card ≤ max 1 d * B.card ∧
      ∀ L ∈ B, ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) F = 0

def H2 : Prop := ∀ d : ℕ, ∀ δ : ℝ, 0<δ → ∃ e : ℕ, ∃ κ : ℝ, 0<κ ∧ ∃ N : ℕ,
  ∀ S V : Finset ℝ², N ≤ S.card → V ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G → G.totalDegree ≤ d →
    (∀ p ∈ V, eval (fun i => p i) G ≠ 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), δ*(S.card:ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      3 ≤ (V.filter (fun p => p ∈ L)).card ∧ ∃ q ∈ S, q ∈ L ∧ eval (fun i => q i) G=0) →
    ∃ P : Polynomial (MvPolynomial (Fin 2) ℝ), P ≠ 0 ∧
      (∀ j, (P.coeff j).totalDegree ≤ e) ∧ (P.natDegree:ℝ) ≤ κ*S.card/2 ∧
      ∃ T : ℝ² → Finset ℝ, κ*(S.card:ℝ)^2 ≤ ∑ p ∈ V, ((T p).card:ℝ) ∧
        ∀ p ∈ V, ∀ t ∈ T p,
          (∃ q ∈ S, q 1 ≠ p 1 ∧ line[ℝ,p,q] ∈ A ∧ t=(q 0-p 0)/(q 1-p 1)) ∧
          (P.map (eval (fun i => p i))).eval t=0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4.H2 := by
  classical
  intro hfac hirr d δ hδ
  let m : ℕ := max 1 d
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < max 1 d by omega)
  obtain ⟨e,κ,hκ,N,hN⟩ := hirr d (δ/m) (div_pos hδ hm)
  refine ⟨e,κ,hκ,max 1 N,?_⟩
  intro S V hn hVS hcap G hG hd hoff A hA hr
  have hs : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have ha : A.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (lt_of_lt_of_le (mul_pos hδ (pow_pos hs 2)) hA))
  obtain ⟨F,hi,hdvd,hdeg,B,hBA,hcount,hhit⟩ := hfac d G hG hd S A ha
    (fun L hL => (hr L hL).2.2)
  have hc : (A.card:ℝ) ≤ (m:ℝ)*B.card := by exact_mod_cast hcount
  have hb : δ/m*(S.card:ℝ)^2 ≤ B.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    simpa [mul_comm] using hA.trans hc
  obtain ⟨D,hD⟩ := hdvd
  have hf (p) (hp : p ∈ V) : eval (fun i => p i) F ≠ 0 := by
    intro hz
    apply hoff p hp
    rw [hD, map_mul, hz, zero_mul]
  obtain ⟨P,hP,hE,hK,T,hT,hroot⟩ := hN S V (by omega) hVS hcap F hi hdeg hf B hb
    (fun L hL => ⟨(hr L (hBA hL)).1,(hr L (hBA hL)).2.1,hhit L hL⟩)
  refine ⟨P,hP,hE,hK,T,hT,?_⟩
  intro p hp t ht
  obtain ⟨⟨q,hq,hy,hl,he⟩,hz⟩ := hroot p hp t ht
  exact ⟨⟨q,hq,hy,hBA hl,he⟩,hz⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H2_R3
