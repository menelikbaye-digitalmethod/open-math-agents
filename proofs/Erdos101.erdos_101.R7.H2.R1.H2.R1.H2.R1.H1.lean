import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1
import Mathlib
/- Ordered common-neighbor extraction for @bennybuoy's #80749.
Incidence transposition follows #76474.H1 and @futurum-dev's #67549. -/
open scoped Classical Finset
open Finset

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ε hε
  let δ := ε^2/4
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  refine ⟨δ,hd,N,?_⟩
  intro V W A B E hn ha hb edges
  let n : ℝ := W.card
  have large : 1/δ < n := hN.trans_le (by dsimp [n]; exact_mod_cast hn)
  have hn0 : 0 < n := lt_trans (by positivity) large
  have diagBudget : 1 ≤ δ*n := by have := (div_lt_iff₀ hd).mp large; linarith
  let D (s : V) := (A.filter fun x => E x s).card
  let F (p : V × V) := (B.filter fun s => E p.1 s ∧ E p.2 s).card
  let R := A ×ˢ A
  let G := R.filter fun p => p.1 ≠ p.2 ∧ δ*n ≤ (F p : ℝ)
  have ecount : ((A ×ˢ B).filter (fun p => E p.1 p.2)).card = ∑ s ∈ B, D s := by
    simp only [D,Finset.card_filter,Finset.sum_product]
    exact Finset.sum_comm
  have incidence := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := B)
    (fun p s => E p.1 s ∧ E p.2 s)
  simp only [Finset.bipartiteAbove,Finset.bipartiteBelow] at incidence
  have rect (s : V) : (R.filter (fun p => E p.1 s ∧ E p.2 s)) =
      (A.filter (fun x => E x s)) ×ˢ (A.filter (fun x => E x s)) := by ext; simp [R]; tauto
  simp_rw [rect,card_product] at incidence
  have moment : ∑ p ∈ R, (F p : ℝ) = ∑ s ∈ B, (D s : ℝ)^2 := by
    exact_mod_cast (by simpa only [pow_two] using incidence :
      ∑ p ∈ R, F p = ∑ s ∈ B, (D s)^2)
  rw [ecount,Nat.cast_sum] at edges
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) B (fun _ => 1) (fun s => (D s : ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have bcap : (B.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_card hb
  have acap : (A.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_card ha
  have dg : (R.filter (fun p => p.1=p.2)).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro x hx y hy h
      exact Prod.ext h ((mem_filter.mp hx).2.symm.trans (h.trans (mem_filter.mp hy).2))
  have pt (p) (hp : p ∈ R) : (F p : ℝ) ≤
      (if p.1=p.2 then n else 0) + (if p ∈ G then n else 0) + δ*n := by
    have cap : (F p : ℝ) ≤ n := (Nat.cast_le.mpr (card_filter_le ..)).trans bcap
    by_cases eq : p.1=p.2
    · simp [eq]; split <;> nlinarith [mul_pos hd hn0]
    · by_cases hg : p ∈ G
      · simp [eq,hg]; nlinarith [mul_pos hd hn0]
      · have hh : ¬ δ*n ≤ (F p : ℝ) := fun h => hg (mem_filter.mpr ⟨hp,eq,h⟩)
        simpa [eq,hg] using le_of_not_ge hh
  have upper := sum_le_sum pt
  simp only [sum_add_distrib,← sum_filter, sum_const,nsmul_eq_mul] at upper
  have fg : R.filter (fun x => x ∈ G) = G := by ext p; simp [G]
  rw [fg] at upper
  have rr : (R.card : ℝ) ≤ n^2 := by
    simp only [R,card_product,Nat.cast_mul]; nlinarith [mul_self_le_mul_self (Nat.cast_nonneg A.card) acap]
  have dd : ((R.filter (fun p => p.1=p.2)).card : ℝ) ≤ n := (Nat.cast_le.mpr dg).trans acap
  have big : ε^2*n^4 ≤ n * (∑ p ∈ R, (F p : ℝ)) := by
    rw [moment]
    change ε*n^2 ≤ _ at edges
    have sqb : (ε*n^2)^2 ≤ (∑ s ∈ B, (D s : ℝ))^2 := pow_le_pow_left₀ (show 0 ≤ ε*n^2 by positivity) edges 2
    have hncs : (∑ s ∈ B, (D s : ℝ))^2 ≤ n * ∑ s ∈ B, (D s : ℝ)^2 := cs.trans (mul_le_mul_of_nonneg_right bcap (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith
  change δ*n^2 ≤ (G.card : ℝ)
  by_contra! small
  have uu : ∑ p ∈ R, (F p : ℝ) < 4*δ*n^3 := by
    have hdiag := mul_le_mul_of_nonneg_right dd hn0.le
    have hg := mul_lt_mul_of_pos_right small hn0
    have ht := mul_le_mul_of_nonneg_right rr (mul_pos hd hn0).le
    have hbudget := mul_le_mul_of_nonneg_right diagBudget (sq_nonneg n)
    nlinarith
  have := mul_lt_mul_of_pos_left uu hn0
  dsimp [δ] at this
  nlinarith

