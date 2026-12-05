import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2
-- Credit: @futurum-dev

/-! A line through two distinct points with the same value c of x0 - 2 x1 is exactly the level set
{x0 - 2 x1 = c}. So two lines of the family sharing a point are equal, the 4-point sets cut out on S
by the lines of the family are pairwise disjoint, and 4 |A| <= |S|. -/

theorem slope_level_line_aux (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (a b p q : EuclideanSpace ℝ (Fin 2)) (hL : L = affineSpan ℝ {a, b}) (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) (hrel : p 0 - 2 * p 1 = q 0 - 2 * q 1) (s : EuclideanSpace ℝ (Fin 2)) :
    s ∈ L ↔ s 0 - 2 * s 1 = p 0 - 2 * p 1 := by
  constructor
  · intro hs
    have hp' := hp
    have hq' := hq
    rw [hL] at hp' hq' hs
    obtain ⟨rp, hrp⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp'
    obtain ⟨rq, hrq⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq'
    obtain ⟨rs, hrs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hs
    have hp0 : rp * (b 1 - a 1) + a 1 = p 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hrp
      simpa [AffineMap.lineMap_apply] using h
    have hp1 : rp * (b 0 - a 0) + a 0 = p 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hrp
      simpa [AffineMap.lineMap_apply] using h
    have hq0 : rq * (b 1 - a 1) + a 1 = q 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hrq
      simpa [AffineMap.lineMap_apply] using h
    have hq1 : rq * (b 0 - a 0) + a 0 = q 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hrq
      simpa [AffineMap.lineMap_apply] using h
    have hs0 : rs * (b 1 - a 1) + a 1 = s 1 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hrs
      simpa [AffineMap.lineMap_apply] using h
    have hs1 : rs * (b 0 - a 0) + a 0 = s 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hrs
      simpa [AffineMap.lineMap_apply] using h
    by_cases hD : (b 0 - a 0) - 2 * (b 1 - a 1) = 0
    · linear_combination (-1 : ℝ) * hs1 + 2 * hs0 + hp1 - 2 * hp0 + (rs - rp) * hD
    · exfalso
      apply hpq
      have hmul : (rp - rq) * ((b 0 - a 0) - 2 * (b 1 - a 1)) = 0 := by
        linear_combination hrel + hp1 - 2 * hp0 - hq1 + 2 * hq0
      have hr : rp = rq := by
        rcases mul_eq_zero.mp hmul with h | h
        · linarith
        · exact absurd h hD
      rw [← hrp, ← hrq, hr]
  · intro hs
    have hden : q 1 - p 1 ≠ 0 := by
      intro h0
      apply hpq
      have e1 : p 1 = q 1 := by linarith
      have e0 : p 0 = q 0 := by linarith
      ext i
      fin_cases i
      · simpa using e0
      · simpa using e1
    have hs' : s = AffineMap.lineMap p q ((s 1 - p 1) / (q 1 - p 1)) := by
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        field_simp
        linear_combination (q 1 - p 1) * hs + (s 1 - p 1) * hrel
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
    rw [hs']
    exact AffineMap.lineMap_mem _ hp hq

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2.H2 := by
  classical
  intro S A hA
  have hF : ∀ L ∈ A, (S.filter (fun t => t ∈ L)).card = 4 := by
    intro L hL
    have h4 : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = 4 :=
      (hA L hL).1.2
    have hco : ((S.filter (fun t => t ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = (L : Set (EuclideanSpace ℝ (Fin 2))) ∩ S := by
      ext t
      simp [and_comm]
    rw [← hco, Set.ncard_coe_finset] at h4
    exact h4
  have hdisj : ∀ L1 ∈ A, ∀ L2 ∈ A, L1 ≠ L2 →
      Disjoint (S.filter (fun t => t ∈ L1)) (S.filter (fun t => t ∈ L2)) := by
    intro L1 h1 L2 h2 hne
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    apply hne
    obtain ⟨⟨⟨a1, _, b1, _, _, hab1⟩, _⟩, p1, _, q1, _, hp1, hq1, hpq1, hrel1⟩ := hA L1 h1
    obtain ⟨⟨⟨a2, _, b2, _, _, hab2⟩, _⟩, p2, _, q2, _, hp2, hq2, hpq2, hrel2⟩ := hA L2 h2
    have e1 := slope_level_line_aux L1 a1 b1 p1 q1 hab1.symm hp1 hq1 hpq1 hrel1
    have e2 := slope_level_line_aux L2 a2 b2 p2 q2 hab2.symm hp2 hq2 hpq2 hrel2
    have ht1' := (e1 t).mp (Finset.mem_filter.mp ht1).2
    have ht2' := (e2 t).mp (Finset.mem_filter.mp ht2).2
    refine SetLike.ext (fun s => ?_)
    rw [e1 s, e2 s]
    constructor <;> intro h <;> linarith
  have hsum : (A.biUnion (fun L => S.filter (fun t => t ∈ L))).card = ∑ _L ∈ A, 4 := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hF
  have hle : (A.biUnion (fun L => S.filter (fun t => t ∈ L))).card ≤ S.card := by
    refine Finset.card_le_card (fun t ht => ?_)
    obtain ⟨L, _, h⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp h).1
  rw [Finset.sum_const, smul_eq_mul] at hsum
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega
