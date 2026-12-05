import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1

-- Reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R3.H3.R1.H2.R1 of step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R3.H3.R1.H2
-- Credit: @survexman

/-!
# Collinear triples on three curves: split into the Elekes–Szabó core and a real-points bound

The step is the collinear-triples theorem of Raz, Sharir and de Zeeuw (Polynomials vanishing on
Cartesian products: the Elekes–Szabó theorem revisited, Duke Math. J. 165 (2016), Theorem 6.1):
three irreducible plane curves of degree at most `d`, with `n` points on each, carry
`O_d(n^(11/6))` proper collinear triples unless their union is a line or a cubic.

* `H1` is that theorem for real polynomials that stay irreducible over `ℂ` (so that the complex
  zero sets are irreducible curves, as in the reference), in the form `T.card ^ 6 ≤ C * n ^ 11`.
  As all degrees are at least `2`, the union is never a line, and it is a cubic exactly when
  the three polynomials are associated of degree `3`.
* `H2` covers the polynomials irreducible over `ℝ` but not over `ℂ`: such a `G` is `c * H * conj H`,
  its real zeros are common zeros of the coprime real and imaginary parts of `H`, so there are
  at most `d ^ 2` of them (Bezout).

`main` combines the two: if some `G_i` splits over `ℂ`, the class `S_i` has at most `d ^ 2` points
and the lines are counted by pairs; otherwise each line gives its own collinear triple and `H1`
applies.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open Finset

/-- Raz–Sharir–de Zeeuw: collinear triples on three absolutely irreducible curves, not all the
same cubic. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ n : ℕ,
  ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
  Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G0) →
  Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G1) →
  Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G2) →
  2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
  2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
  2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
  ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
  ∀ S0 S1 S2 : Finset ℝ²,
  S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
  Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S1 S2 →
  (∀ p ∈ S0, MvPolynomial.eval (fun i => p i) G0 = 0) →
  (∀ p ∈ S1, MvPolynomial.eval (fun i => p i) G1 = 0) →
  (∀ p ∈ S2, MvPolynomial.eval (fun i => p i) G2 = 0) →
  ((S0 ×ˢ S1 ×ˢ S2).filter (fun t => t.2.2 ∈ line[ℝ, t.1, t.2.1])).card ^ 6 ≤ C * n ^ 11

/-- A polynomial irreducible over `ℝ` but not over `ℂ` has at most `d ^ 2` real zeros. -/
def H2 : Prop :=
  ∀ (d : ℕ) (G : MvPolynomial (Fin 2) ℝ), Irreducible G → G.totalDegree ≤ d →
  ¬ Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G) →
  ∀ S : Finset ℝ², (∀ p ∈ S, MvPolynomial.eval (fun i => p i) G = 0) → S.card ≤ d ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1.H2
  intro _ _ d c hc
  obtain ⟨C, hC⟩ := h1 d
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((C:ℝ) / c^6) ((d:ℝ)^2 / c))
  refine ⟨N, fun n hn G0 G1 G2 i0 i1 i2 a0 b0 a1 b1 a2 b2 hna S0 S1 S2 c0 c1 c2 d01 d02 d12
    z0 z1 z2 A hA hAle => ?_⟩
  have hnN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (C:ℝ)/c^6 < n := lt_of_lt_of_le ((le_max_left _ _).trans_lt hN) hnN
  have hn2 : (d:ℝ)^2/c < n := lt_of_lt_of_le ((le_max_right _ _).trans_lt hN) hnN
  have hnpos : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn2
  have small : ∀ k : ℕ, A.card ≤ k * n → k ≤ d^2 → (A.card:ℝ) < c * (n:ℝ)^2 := by
    intro k hk hkd
    have e1 : (A.card:ℝ) ≤ k * n := by exact_mod_cast hk
    have e2 : (k:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hkd
    have e3 : (d:ℝ)^2 < n * c := by rwa [div_lt_iff₀ hc] at hn2
    have e4 : (k:ℝ) * n ≤ (d:ℝ)^2 * n := mul_le_mul_of_nonneg_right e2 hnpos.le
    have e5 : (d:ℝ)^2 * n < n * c * n := mul_lt_mul_of_pos_right e3 hnpos
    nlinarith
  by_cases hi0 : Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G0)
  swap
  · have hS := h2 d G0 i0 b0 hi0 S0 z0
    exact small S0.card (hAle.trans (Nat.mul_le_mul_left _ c1)) hS
  by_cases hi1 : Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G1)
  swap
  · have hS := h2 d G1 i1 b1 hi1 S1 z1
    rw [mul_comm] at hAle
    exact small S1.card (hAle.trans (Nat.mul_le_mul_left _ c0)) hS
  choose! fp hfp fq hfq fr hfr hL hr using hA
  by_cases hi2 : Irreducible (MvPolynomial.map (algebraMap ℝ ℂ) G2)
  swap
  · have hS := h2 d G2 i2 b2 hi2 S2 z2
    have hline : ∀ p q r : ℝ², r ∈ line[ℝ, p, q] → r ≠ p → line[ℝ, p, q] = line[ℝ, p, r] := by
      intro p q r hr hne
      apply le_antisymm
      · apply affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p r)
        obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hr
        have ht : t ≠ 0 := by
          rintro rfl
          simp at hne
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨t⁻¹, ?_⟩
        simp [AffineMap.lineMap_apply, smul_smul, ht]
      · exact affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p q) hr
    have hinj : A.card ≤ (S2 ×ˢ S0).card := by
      apply Finset.card_le_card_of_injOn (fun L => (fr L, fp L))
      · intro L hL'
        simp [hfp L hL', hfr L hL']
      · intro L1 hL1 L2 hL2 heq
        simp only [Prod.mk.injEq] at heq
        have ne1 : fr L1 ≠ fp L1 := fun e =>
          Finset.disjoint_left.1 d02 (hfp L1 hL1) (e ▸ hfr L1 hL1)
        have ne2 : fr L2 ≠ fp L2 := fun e =>
          Finset.disjoint_left.1 d02 (hfp L2 hL2) (e ▸ hfr L2 hL2)
        have m1 : fr L1 ∈ line[ℝ, fp L1, fq L1] := le_of_eq (hL L1 hL1) (hr L1 hL1)
        have m2 : fr L2 ∈ line[ℝ, fp L2, fq L2] := le_of_eq (hL L2 hL2) (hr L2 hL2)
        rw [hL L1 hL1, hL L2 hL2, hline _ _ _ m1 ne1, hline _ _ _ m2 ne2, heq.1, heq.2]
    rw [Finset.card_product] at hinj
    exact small S2.card (hinj.trans (Nat.mul_le_mul_left _ c0)) hS
  have hT := hC n G0 G1 G2 hi0 hi1 hi2 a0 b0 a1 b1 a2 b2 hna S0 S1 S2 c0 c1 c2 d01 d02 d12 z0 z1 z2
  have hAT : A.card ≤
      ((S0 ×ˢ S1 ×ˢ S2).filter (fun t => t.2.2 ∈ line[ℝ, t.1, t.2.1])).card := by
    apply Finset.card_le_card_of_injOn (fun L => (fp L, fq L, fr L))
    · intro L hL'
      have m1 : fr L ∈ line[ℝ, fp L, fq L] := le_of_eq (hL L hL') (hr L hL')
      simp [hfp L hL', hfq L hL', hfr L hL', m1]
    · intro L1 hL1 L2 hL2 heq
      simp only [Prod.mk.injEq] at heq
      rw [hL L1 hL1, hL L2 hL2, heq.1, heq.2.1]
  by_contra hcon
  replace hcon := not_lt.1 hcon
  have t1 : (((S0 ×ˢ S1 ×ˢ S2).filter (fun t => t.2.2 ∈ line[ℝ, t.1, t.2.1])).card : ℝ)^6
      ≤ C * (n:ℝ)^11 := by exact_mod_cast hT
  have t2 : c * (n:ℝ)^2 ≤
      (((S0 ×ˢ S1 ×ˢ S2).filter (fun t => t.2.2 ∈ line[ℝ, t.1, t.2.1])).card : ℝ) :=
    hcon.trans (by exact_mod_cast hAT)
  have t3 := pow_le_pow_left₀ (by positivity) t2 6
  have t4 : (C:ℝ) < n * c^6 := by rwa [div_lt_iff₀ (by positivity)] at hn1
  have t5 : (C:ℝ) * (n:ℝ)^11 < n * c^6 * (n:ℝ)^11 :=
    mul_lt_mul_of_pos_right t4 (by positivity)
  have t6 : (c * (n:ℝ)^2)^6 = n * c^6 * (n:ℝ)^11 := by ring
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R1_H2_R1
