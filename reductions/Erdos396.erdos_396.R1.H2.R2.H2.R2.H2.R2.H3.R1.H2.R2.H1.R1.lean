import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2
import Mathlib

/-!
# Reduction to a bounded number of digits at the largest primes

At width m, the progression is n=m!(t+1)-1. The reciprocal masses of
the prime shells (2^a,2^(2a)] are bounded uniformly. Together with the
one-prime digit count this gives the explicit loss in H1. A qualifying
set for H2 can lose at most half its density when these tests are restored.

For each prescribed r, the remaining primes satisfy p^(2(r+1))>T.
Once T exceeds (2m!)^(2(r+1)), any such divisor of a window term must
supply a carry at a position between 2 and 2(r+1), inclusive.

The complete unconditional proof of the H1 estimate is in the research
file PowerCutoff.lean, commit 428d082cf0692ecf8348379e5771d072eebd2057
on the author's fork. It builds on the merged R5 digit estimates. H2 is
equivalent to the original positive-density core.

Credit: @novnski.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2_H1_R1
open Finset
open scoped Classical

/-- A uniform upper bound for the loss below a fixed-power prime cutoff. -/
def H1 : Prop := ∀ m b r T : ℕ, 2 ≤ m → 2 ≤ b → 2 ≤ r → b^(2*(r+1)) ≤ T →
  let F := (range T).filter fun t =>
    let n := m.factorial*(t+1)-1
    ∃ i < m, ∃ p : ℕ, p.Prime ∧ m < p ∧ p≤b ∧ p∣n-i ∧ ¬p∣n.centralBinom
  (F.card:ℝ) ≤ 16*(m:ℝ)*T*(2/3:ℝ)^r

/-- Positive upper density after imposing only the bounded-digit tail.
The density denominator may depend on k and is uniform in r. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 0<C ∧ ∀ r : ℕ, 2 ≤ r →
    ∀ L : ℕ, ∃ T ≥ L, ∃ G : Finset ℕ, G ⊆ range T ∧ T<C*G.card ∧ ∀ t ∈ G,
      let m := k+1
      let n := m.factorial*(t+1)-1
      (∀ p : ℕ, p.Prime → p ≤ m →
        (n.descFactorial m).factorization p ≤ (n+1).factorization p) ∧
      (∀ p : ℕ, p.Prime → m < p → T<p^(2*(r+1)) → ∀ i ≤ k, p∣n-i → p∣n.centralBinom)

lemma tail_of_core
    (h : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2.H1) : H2 := by
  intro k hk
  obtain ⟨C,pos,many⟩ := h k hk
  refine ⟨C,pos,fun _ _ L => ?_⟩
  obtain ⟨T,hT,G,inside,size,good⟩ := many L
  exact ⟨T,hT,G,inside,size,fun t ht => ⟨(good t ht).1,
    fun p hp hm _ i hi hit => (good t ht).2 p hp hm i hi hit⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2.H1 := by
  intro small tail k hk
  let m := k+1
  have hm : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨C,pos,large⟩ := tail k hk
  have constant : (0:ℝ)<32*m*C := by positivity
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr constant) (by norm_num : (2/3:ℝ)<1)
  let r := max j 2
  have r2 : 2 ≤ r := le_max_right ..
  have cost : (2/3:ℝ)^r ≤ 1/(32*m*C) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left j 2)).trans hj.le
  refine ⟨2*C,by omega,?_⟩
  intro L
  let d := 2*(r+1)
  obtain ⟨T,hT,G,sub,size,ok⟩ := large r r2 (max L (2^d))
  have room : 2^d ≤ T := (le_max_right ..).trans hT
  have two : 2 ≤ T := (Nat.le_self_pow (by dsimp [d]; omega) 2).trans room
  let b := Nat.findGreatest (fun p => p^d ≤ T) T
  have b2 : 2 ≤ b := Nat.le_findGreatest two room
  have limit : b^d ≤ T := Nat.findGreatest_spec (P:=fun p => p^d ≤ T) (m:=2) two room
  let F := (range T).filter fun t =>
    let n := m.factorial*(t+1)-1
    ∃ i < m, ∃ p : ℕ, p.Prime ∧ m < p ∧ p≤b ∧ p∣n-i ∧ ¬p∣n.centralBinom
  have hF : (F.card:ℝ) ≤ 16*(m:ℝ)*T*(2/3:ℝ)^r := small m b r T hm b2 r2 limit
  have realCost : 2*(C:ℝ)*F.card ≤ T := by
    have scale := mul_le_mul_of_nonneg_left hF (show (0:ℝ) ≤ 2*C by positivity)
    have timesT := mul_le_mul_of_nonneg_right ((le_div_iff₀ constant).mp cost) (Nat.cast_nonneg T)
    nlinarith only [scale,timesT]
  have smallCost : 2*C*F.card ≤ T := by exact_mod_cast realCost
  have cover : G ⊆ (G \ F) ∪ F := by
    intro t ht
    by_cases bad : t∈F
    · exact mem_union_right _ bad
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,bad⟩)
  have many : T < (2*C)*(G \ F).card := by
    have count := (card_le_card cover).trans (card_union_le (G \ F) F)
    have twice := Nat.mul_le_mul_left (2*C) count
    nlinarith only [twice,smallCost,size]
  refine ⟨T,(le_max_left ..).trans hT,G \ F,sdiff_subset.trans sub,many,?_⟩
  intro t ht
  obtain ⟨inG,free⟩ := mem_sdiff.mp ht
  refine ⟨(ok t inG).1,?_⟩
  intro p hp hmp i hi hit
  by_cases high : T<p^d
  · exact (ok t inG).2 p hp hmp high i hi hit
  by_contra no
  have pT := (Nat.le_self_pow (show d ≠ 0 by dsimp [d]; omega) p).trans (Nat.le_of_not_gt high)
  have pb : p ≤ b := Nat.le_findGreatest pT (Nat.le_of_not_gt high)
  exact free (mem_filter.mpr ⟨sub inG,i,by dsimp [m]; omega,p,hp,hmp,pb,hit,no⟩)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2_H1_R1
