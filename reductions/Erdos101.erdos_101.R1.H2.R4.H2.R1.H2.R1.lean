import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1

/-! Reduction to a real zero count and the ordered trisecant estimate. -/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- In the geometrically reducible case, real zeros lie in the intersection
of conjugate components, whose size is bounded by Bézout. -/
def H1 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℝ, Irreducible G →
    ¬ Irreducible (G.map (algebraMap ℝ ℂ)) →
    ∀ U : Finset ℝ², (∀ p ∈ U, eval (fun i => p i) G = 0) →
      U.card ≤ G.totalDegree ^ 2

/-- The single-curve case of the Raz–Sharir–de Zeeuw ordered triple
estimate, with the sixth power clearing the exponent 11/6. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ K : ℝ, ∀ G : MvPolynomial (Fin 2) ℝ,
    Irreducible (G.map (algebraMap ℝ ℂ)) → 4 ≤ G.totalDegree → G.totalDegree ≤ d →
    ∀ U : Finset ℝ², (∀ p ∈ U, eval (fun i => p i) G = 0) →
    (((U ×ˢ (U ×ˢ U)).filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        t.2.2 ∈ line[ℝ, t.1, t.2.1])).card : ℝ) ^ 6 ≤ K * (U.card : ℝ) ^ 11

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1.H2 := by
  classical
  intro hfinite htrip d η hη
  obtain ⟨K, hK⟩ := htrip d
  let C := max K 0 * 3 ^ 11
  obtain ⟨N, hN⟩ := exists_nat_gt (max ((d : ℝ) ^ 2 / η) (C / η ^ 6))
  refine ⟨N, ?_⟩
  intro n hn U0 U1 U2 h0 h1 h2 G hir hfour hd z0 z1 z2 B hB
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall := (div_lt_iff₀ hη).mp ((le_max_left _ _).trans_lt (hN.trans_le hn'))
  have hlarge := (div_lt_iff₀ (pow_pos hη 6)).mp
    ((le_max_right _ _).trans_lt (hN.trans_le hn'))
  have hnpos : 0 < (n : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hη.le
    nlinarith [sq_nonneg (d : ℝ)]
  by_cases habs : Irreducible (G.map (algebraMap ℝ ℂ))
  · let U := U0 ∪ U1 ∪ U2
    have hz : ∀ p ∈ U, eval (fun i => p i) G = 0 := by
      intro p hp
      simp only [U, Finset.mem_union] at hp
      exact hp.elim (fun h => h.elim (z0 p) (z1 p)) (z2 p)
    have hu : (U.card : ℝ) ≤ 3 * n := by
      exact_mod_cast (show U.card ≤ 3 * n by
        have := Finset.card_union_le (U0 ∪ U1) U2
        have := Finset.card_union_le U0 U1
        dsimp [U]
        omega)
    let T := (U ×ˢ (U ×ˢ U)).filter (fun t =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])
    have hsub : B ⊆ T.image (fun t => line[ℝ, t.1, t.2.1]) := by
      intro L hL
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, rfl, hm⟩ := hB L hL
      refine Finset.mem_image.mpr ⟨(a,b,c), Finset.mem_filter.mpr ⟨?_, hab, hac, hbc, hm⟩, rfl⟩
      simp [U, ha, hb, hc]
    have hcard : (B.card : ℝ) ≤ T.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
    calc
      (B.card : ℝ) ^ 6 ≤ (T.card : ℝ) ^ 6 := by gcongr
      _ ≤ K * (U.card : ℝ) ^ 11 := hK G habs hfour hd U hz
      _ ≤ max K 0 * (3 * (n : ℝ)) ^ 11 := by gcongr <;> first | positivity | exact le_max_left _ _
      _ = C * (n : ℝ) ^ 11 := by simp [C, mul_pow, mul_assoc]
      _ < ((n : ℝ) * η ^ 6) * (n : ℝ) ^ 11 := by gcongr
      _ = (η * (n : ℝ) ^ 2) ^ 6 := by ring
  · have hu := hfinite G hir habs U0 z0
    have hsub : B ⊆ (U0 ×ˢ U1).image (fun t => line[ℝ, t.1, t.2]) := by
      intro L hL
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, rfl, hm⟩ := hB L hL
      exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
    have hb := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_product] at hb
    have hbd : (B.card : ℝ) ≤ (d : ℝ) ^ 2 * n := by
      exact_mod_cast hb.trans (Nat.mul_le_mul (hu.trans (Nat.pow_le_pow_left hd 2)) h1)
    calc
      (B.card : ℝ) ≤ (d : ℝ) ^ 2 * n := hbd
      _ < ((n : ℝ) * η) * n := mul_lt_mul_of_pos_right hsmall hnpos
      _ = η * (n : ℝ) ^ 2 := by ring

end OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H2_R1
