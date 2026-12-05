import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1

/-!
# From collinear triples on curves to a bound on distinct lines

One point set of bounded size gives a linear bound by counting its pairs with
another set. When all three polynomials stay irreducible over the complex
numbers, each line is determined by a triple with vanishing determinant.
Both estimates give the required threshold uniformly over curves of bounded degree.

Credit: @proxical
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- A real irreducible polynomial that splits over the complex numbers has few real
zeros. They lie on both a complex factor and its distinct conjugate, so Bézout
gives a bound depending only on the degree. -/
def H1 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G →
    ¬ Irreducible (G.map (algebraMap ℝ ℂ)) →
    ∀ S : Finset ℝ², (∀ p ∈ S, eval (fun i => p i) G = 0) →
      S.card ≤ G.totalDegree ^ 2

/-- The real-point specialization of the proper collinear-triple estimate for
absolutely irreducible curves (Raz, Sharir and de Zeeuw, arXiv:1504.05012,
Theorem 6.1). Raising the estimate to the sixth power expresses the exponent
11/6 using only natural numbers. Disjointness makes every triple proper. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ n : ℕ, ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
    Irreducible (G0.map (algebraMap ℝ ℂ)) →
    Irreducible (G1.map (algebraMap ℝ ℂ)) →
    Irreducible (G2.map (algebraMap ℝ ℂ)) →
    2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
    2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
    2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
    ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
    ∀ S0 S1 S2 : Finset ℝ²,
      S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
      Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S1 S2 →
      (∀ p ∈ S0, eval (fun i => p i) G0 = 0) →
      (∀ p ∈ S1, eval (fun i => p i) G1 = 0) →
      (∀ p ∈ S2, eval (fun i => p i) G2 = 0) →
      ((S0 ×ˢ (S1 ×ˢ S2)).filter (fun ⟨p, q, r⟩ =>
        (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0))).card ^ 6 ≤ K * n ^ 11

lemma card_le_pair_product (A : Finset (AffineSubspace ℝ ℝ²)) (S T : Finset ℝ²)
    (h : ∀ L ∈ A, ∃ p ∈ S, ∃ q ∈ T, L = line[ℝ, p, q]) :
    A.card ≤ S.card * T.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_surjOn (fun x : ℝ² × ℝ² => line[ℝ, x.1, x.2])
  intro L hL
  obtain ⟨p, hp, q, hq, heq⟩ := h L hL
  exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, heq.symm⟩

lemma det_eq_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [AffineMap.lineMap_apply_module']
  change (q 0 - p 0) * (t * (q 1 - p 1) + p 1 - p 1) =
    (q 1 - p 1) * (t * (q 0 - p 0) + p 0 - p 0)
  ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1.H3 := by
  intro hfinite htriples d c hc
  obtain ⟨K, hK⟩ := htriples d
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((d : ℝ) ^ 2 / c) ((K : ℝ) / c ^ 6))
  refine ⟨N, ?_⟩
  intro n hn G0 G1 G2 hi0 hi1 hi2 hlo0 hdeg0 hlo1 hdeg1 hlo2 hdeg2 hcubic
    S0 S1 S2 hs0 hs1 hs2 hd01 hd02 hd12 hz0 hz1 hz2 A hA _
  have hcut := hN.trans_le (show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have hlinear := (le_max_left _ _).trans_lt hcut
  have hnpos : 0 < (n : ℝ) :=
    lt_of_le_of_lt (by positivity : 0 ≤ (d : ℝ) ^ 2 / c) hlinear
  by_cases habs : Irreducible (G0.map (algebraMap ℝ ℂ)) ∧
      Irreducible (G1.map (algebraMap ℝ ℂ)) ∧ Irreducible (G2.map (algebraMap ℝ ℂ))
  · let T := (S0 ×ˢ (S1 ×ˢ S2)).filter (fun ⟨p, q, r⟩ =>
      (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0))
    have hlines : A.card ≤ T.card := by
      apply Finset.card_le_card_of_surjOn (fun x : ℝ² × ℝ² × ℝ² => line[ℝ, x.1, x.2.1])
      intro L hL
      obtain ⟨p, hp, q, hq, r, hr, rfl, hrL⟩ := hA L hL
      exact ⟨(p, q, r), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩,
          det_eq_of_mem_line hrL⟩, rfl⟩
    have hT : T.card ^ 6 ≤ K * n ^ 11 :=
      hK n G0 G1 G2 habs.1 habs.2.1 habs.2.2 hlo0 hdeg0 hlo1 hdeg1 hlo2 hdeg2 hcubic
        S0 S1 S2 hs0 hs1 hs2 hd01 hd02 hd12 hz0 hz1 hz2
    have hpow := (Nat.pow_le_pow_left hlines 6).trans hT
    have hcoeff := (div_lt_iff₀ (pow_pos hc 6)).mp ((le_max_right _ _).trans_lt hcut)
    apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
    calc
      (A.card : ℝ) ^ 6 ≤ (K : ℝ) * (n : ℝ) ^ 11 := by exact_mod_cast hpow
      _ < ((n : ℝ) * c ^ 6) * (n : ℝ) ^ 11 :=
        mul_lt_mul_of_pos_right hcoeff (pow_pos hnpos 11)
      _ = (c * (n : ℝ) ^ 2) ^ 6 := by ring
  · have finish (h : A.card ≤ d ^ 2 * n) : (A.card : ℝ) < c * (n : ℝ) ^ 2 := by
      calc
        (A.card : ℝ) ≤ (d : ℝ) ^ 2 * (n : ℝ) := by exact_mod_cast h
        _ < ((n : ℝ) * c) * (n : ℝ) :=
          mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hlinear) hnpos
        _ = c * (n : ℝ) ^ 2 := by ring
    have h01 : A.card ≤ S0.card * S1.card := by
      apply card_le_pair_product
      intro L hL
      obtain ⟨p, hp, q, hq, _, _, heq, _⟩ := hA L hL
      exact ⟨p, hp, q, hq, heq⟩
    simp only [not_and_or] at habs
    rcases habs with h0 | h1 | h2
    · have hs := (hfinite G0 hi0 h0 S0 hz0).trans (Nat.pow_le_pow_left hdeg0 2)
      exact finish (h01.trans (Nat.mul_le_mul hs hs1))
    · have hs := (hfinite G1 hi1 h1 S1 hz1).trans (Nat.pow_le_pow_left hdeg1 2)
      rw [Nat.mul_comm S0.card S1.card] at h01
      exact finish (h01.trans (Nat.mul_le_mul hs hs0))
    · have hs := (hfinite G2 hi2 h2 S2 hz2).trans (Nat.pow_le_pow_left hdeg2 2)
      have h20 : A.card ≤ S2.card * S0.card := by
        apply card_le_pair_product
        intro L hL
        obtain ⟨p, hp, q, _, r, hr, rfl, hrL⟩ := hA L hL
        have hrp : r ≠ p := fun e => Finset.disjoint_left.mp hd02 hp (e ▸ hr)
        exact ⟨r, hr, p, hp, (affineSpan_pair_eq_of_mem_of_mem_of_ne
          hrL (left_mem_affineSpan_pair ℝ p q) hrp).symm⟩
      exact finish (h20.trans (Nat.mul_le_mul hs hs0))

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R1
