import OMAStatements.S_oeis_a246780

/-! The prime-root sequence is unbounded by the elementary bound p^(1+1/n) ≥ p + log p. Once a finite initial record is reached, an unbounded integer sequence with upward steps bounded by one visits every larger value as its next record. The two remaining hypotheses are established by the explicit prime-gap estimate and integer certificate in https://github.com/lefttosolve2/open-math-agents/pull/57452#issuecomment-7271488997 . -/

namespace OMA.R_oeis_a246780_R2
open OMA.S_oeis_a246780

/-- Later integer prime-root values can rise by at most one in a single step. -/
def H1 : Prop := ∀ n : ℕ, 31 ≤ n → b (n+1) ≤ b n + 1

/-- The starting point of the consecutive records, including the preceding prefix. -/
def H2 : Prop := a 16 = 21 ∧ b 31 = 21 ∧ ∀ n : ℕ, 1 ≤ n → n < 31 → b n ≤ 20

lemma nth_bound : ∀ n : ℕ, n+1 ≤ Nat.nth Nat.Prime n := by
  intro n
  induction n with
  | zero => simp
  | succ i ih =>
    have h : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    exact (Nat.succ_le_succ ih).trans h

lemma unbounded (v i : ℕ) : ∃ n : ℕ, i < n ∧ v < b n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp ((v:ℝ)+2))
  let n := max m i + 1
  let P := Nat.nth Nat.Prime (n-1)
  have hn : 0 < n := by dsimp [n]; omega
  have hnP : n ≤ P := by
    have h := nth_bound (n-1)
    dsimp only [P]; omega
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hnr : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hnl : (n:ℝ) ≤ P := by exact_mod_cast hnP
  have hmi : m < n := by dsimp [n]; omega
  have hl : (v:ℝ)+2 < Real.log P := by
    apply (Real.lt_log_iff_exp_lt hP).mpr
    exact hm.trans_le (by exact_mod_cast (show m ≤ P by omega))
  have hpow : (P:ℝ) + Real.log P ≤ (P:ℝ)^(1+1/(n:ℝ)) := by
    rw [Real.rpow_add hP,Real.rpow_one,Real.rpow_def_of_pos hP]
    have e := Real.add_one_le_exp (Real.log (P:ℝ)*(1/(n:ℝ)))
    have hlog : 0 ≤ Real.log P := by linarith
    have hmul := mul_le_mul_of_nonneg_left e hP.le
    have hnle : Real.log P ≤ (P:ℝ)*(Real.log P*(1/(n:ℝ))) := by
      rw [show (P:ℝ)*(Real.log P*(1/(n:ℝ))) = ((P:ℝ)*Real.log P)/(n:ℝ) by ring]
      apply (le_div_iff₀ hnr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hnl hlog]
    linarith
  have hc : P+v+1 ≤ ⌊(P:ℝ)^(1+1/(n:ℝ))⌋₊ := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hP.le _)).mpr
    push_cast
    linarith
  refine ⟨n,by dsimp [n]; omega,?_⟩
  change v < ⌊(P:ℝ)^(1+1/(n:ℝ))⌋₊ - P
  omega

lemma next_record (jump : H1) (early : ∀ i : ℕ, 1 ≤ i → i < 31 → b i ≤ 20)
    {v : ℕ} (hv : 21 ≤ v) (seen : ∃ i : ℕ, 1 ≤ i ∧ b i = v) :
    nextVal v = v+1 ∧ ∃ i : ℕ, 1 ≤ i ∧ b i=v+1 := by
  classical
  have mem : firstPos v ∈ {n : ℕ | 1 ≤ n ∧ b n=v} := Nat.sInf_mem seen
  obtain ⟨hpos,hval⟩ := mem
  have hlate : 31 ≤ firstPos v := by
    by_contra! h
    have hsmall := early _ hpos h
    omega
  let S := {n : ℕ | firstPos v < n ∧ v < b n}
  have hne : S.Nonempty := unbounded v (firstPos v)
  let j := sInf S
  have hj : firstPos v < j ∧ v < b j := Nat.sInf_mem hne
  have hj1 : j-1+1=j := by omega
  have hprev : b (j-1) ≤ v := by
    by_contra! h
    by_cases he : j-1=firstPos v
    · rw [he,hval] at h
      omega
    · have hprevMem : j-1 ∈ S := ⟨by omega,h⟩
      have hl : j ≤ j-1 := Nat.sInf_le hprevMem
      omega
  have hunit := jump (j-1) (by omega)
  rw [hj1] at hunit
  have eq : b j=v+1 := by omega
  exact ⟨eq, j, by omega, eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246780.main := by
  intro h1 h2 n hn
  obtain ⟨base,at31,early⟩ := h2
  have step : ∀ k : ℕ, a (16+k)=21+k ∧ ∃ i : ℕ, 1 ≤ i ∧ b i=21+k := by
    intro k
    induction k with
    | zero => exact ⟨base,31,by decide,at31⟩
    | succ k ih =>
      obtain ⟨nx,seen⟩ := next_record h1 early (show 21 ≤ 21+k by omega) ih.2
      have hchange : a (16+(k+1)) = nextVal (a (16+k)) := by
        unfold a
        rw [show 16+(k+1)-1=(16+k-1)+1 by omega]
        rfl
      rw [hchange,ih.1,nx]
      exact ⟨rfl,seen⟩
  obtain ⟨k,hk⟩ : ∃ k, n=16+k := ⟨n-16,by omega⟩
  rw [hk,(step k).1]
  omega

end OMA.R_oeis_a246780_R2
