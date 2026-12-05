import OMAStatements.S_oeis_a246056

open OMA.S_oeis_a246056 Finset

private def summand (n j : ℕ) : ZMod 3 :=
  (n.choose j : ZMod 3)^2 * 2^j

private def value (n : ℕ) : ZMod 3 :=
  ∑ j ∈ range (n+1), summand n j

private theorem cast_value (n : ℕ) : (a n : ZMod 3) = value n := by
  unfold a value
  push_cast
  rw [Finset.sum_eq_single 0]
  · simp [summand]
  · intro k hk hk0
    have hz : (3 : ZMod 3) = 0 := by decide
    rw [hz, zero_pow hk0, zero_mul]
  · simp

private theorem summand_step (n j : ℕ) :
    summand n j = summand (n/3) (j/3) * summand (n%3) (j%3) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=3) (n:=n) (k:=j)
  have hc := (ZMod.natCast_eq_natCast_iff _ _ 3).mpr h
  push_cast at hc
  have hp : (2 : ZMod 3)^j = 2^(j%3) * 2^(j/3) := by
    conv_lhs => rw [show j = j % 3 + 3*(j/3) by omega]
    rw [pow_add, pow_mul, show (2 : ZMod 3)^3 = 2 by decide]
  unfold summand
  rw [hc, hp]
  ring

private theorem ternary_digit_sum (r : Fin 3) :
    (∑ j ∈ range 3, summand r.val j) = if r.val = 1 then 0 else 1 := by
  fin_cases r <;> decide

private theorem value_step (n : ℕ) :
    value n = value (n/3) * (if n%3 = 1 then 0 else 1) := by
  unfold value
  let q := n/3
  have hs : (∑ j ∈ range (n+1), summand n j) =
      ∑ j ∈ range (3*(q+1)), summand n j := by
    apply sum_subset
    · apply range_mono
      dsimp [q]
      omega
    · intro j _ hj
      rw [mem_range] at hj
      have he : n.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [summand, he]
  rw [hs]
  simp only [summand_step n]
  have hr := ternary_digit_sum ⟨n%3, by omega⟩
  change (∑ j ∈ range 3, summand (n%3) j) = _ at hr
  rw [← hr, show 3 * (q + 1) = (n / 3 + 1) * 3 by dsimp [q]; omega, sum_mul_sum]
  simpa [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range, finProdFinEquiv] using
    (finProdFinEquiv (m := n / 3 + 1) (n := 3)).symm.sum_comp
      (fun ij => summand (n / 3) ij.1.val * summand (n % 3) ij.2.val)

private theorem no_two_step (m t : ℕ) (ht : t<3) :
    NoTwo (3*m+t) ↔ t ≠ 2 ∧ NoTwo m := by
  by_cases hz : 3*m+t=0
  · have h1 : m=0 := by omega
    have h2 : t=0 := by omega
    subst m
    subst t
    simp [NoTwo]
  · have hh : 0<3*m+t := by omega
    have hdiv : (3*m+t)/3=m := by omega
    have hmod : (3*m+t)%3=t := by omega
    unfold NoTwo
    rw [Nat.digits_def' (by decide) hh, hdiv, hmod]
    simp

private def good (n : ℕ) : Prop :=
  Even n ∧ NoTwo (n/2)

private theorem good_step (n : ℕ) : good n ↔ n%3 ≠ 1 ∧ good (n/3) := by
  unfold good
  simp only [Nat.even_iff]
  let q := n/3
  change (n%2=0 ∧ NoTwo (n/2)) ↔ n%3 ≠ 1 ∧ q%2=0 ∧ NoTwo (q/2)
  rcases (by omega : n%3=0 ∨ n%3=1 ∨ n%3=2) with h | h | h
  · have he : n%2=0 ↔ q%2=0 := by dsimp [q]; omega
    have hd (hh : q%2=0) : n/2 = 3*(q/2)+0 := by dsimp [q] at *; omega
    constructor
    · rintro ⟨hh,hn⟩
      have hq := he.mp hh
      rw [hd hq, no_two_step _ _ (by decide)] at hn
      exact ⟨by omega,hq,hn.2⟩
    · rintro ⟨_,hq,hn⟩
      refine ⟨he.mpr hq, ?_⟩
      rw [hd hq, no_two_step _ _ (by decide)]
      exact ⟨by decide, hn⟩
  · constructor
    · rintro ⟨hh,hn⟩
      have hd : n/2 = 3*(q/2)+2 := by dsimp [q]; omega
      rw [hd, no_two_step _ _ (by decide)] at hn
      exact (hn.1 rfl).elim
    · intro hn
      exact (hn.1 h).elim
  · have he : n%2=0 ↔ q%2=0 := by dsimp [q]; omega
    have hd (hh : q%2=0) : n/2 = 3*(q/2)+1 := by dsimp [q] at *; omega
    constructor
    · rintro ⟨hh,hn⟩
      have hq := he.mp hh
      rw [hd hq, no_two_step _ _ (by decide)] at hn
      exact ⟨by omega,hq,hn.2⟩
    · rintro ⟨_,hq,hn⟩
      refine ⟨he.mpr hq, ?_⟩
      rw [hd hq, no_two_step _ _ (by decide)]
      exact ⟨by decide, hn⟩

open Classical in
private theorem value_good (n : ℕ) :
    value n = if good n then 1 else 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n=0
    · subst n
      have h0 : good 0 := by simp [good,NoTwo]
      rw [if_pos h0]
      decide
    · rw [value_step, ih (n/3) (by omega)]
      by_cases hm : n%3 = 1
      · have hNG : ¬ good n := fun h => (good_step n).mp h |>.1 hm
        simp [hm,hNG]
      · have hG : good n ↔ good (n/3) := (good_step n).trans (by simp [hm])
        simp [hm,hG]

theorem OMA.solution : type_of% @OMA.S_oeis_a246056.main := by
  intro n
  classical
  have he := (cast_value n).trans (value_good n)
  constructor
  · intro h
    rw [if_pos (show good n from h)] at he
    simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val he
  · intro h
    rw [if_neg (show ¬ good n from h)] at he
    simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val he