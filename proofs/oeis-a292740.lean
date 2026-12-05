import OMAStatements.S_oeis_a292740

-- Problem and generating function: Václav Kotešovec, OEIS A292740 and A292547
-- (OEIS text CC BY-SA 4.0). Statement formalized by Sudharsan Rajendiran.
open PowerSeries
noncomputable def w (k : ℕ) := (2*k+1)^3
noncomputable def bits : Nat → Nat
  | 0 => 1
  | k+1 => let p := bits k; p ||| (p <<< w k)
noncomputable def prod (k : ℕ) : PowerSeries ℕ :=
  ∏ j ∈ Finset.Icc 1 k, (1 + X ^ ((2*j-1)^3))
theorem sound (k n : ℕ) (h : (bits k).testBit n = true) :
    0 < coeff n (prod k) := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by
      change (2^1-1 : ℕ).testBit n = true at h
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
      omega
    subst n
    simp [prod]
  | succ k ih =>
    simp only [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have r : prod (k+1) = prod k * (1 + X ^ w k) := by
      unfold prod
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k+1)]
      simp [w, Nat.mul_add]
    rw [r, mul_add, mul_one, map_add, coeff_mul_X_pow']
    rcases h with h | ⟨hl,h⟩
    · exact Nat.add_pos_left (ih n h) _
    · rw [if_pos hl]; exact Nat.add_pos_right _ (ih _ h)
theorem baseCase (n : ℕ) (lo : 212595 ≤ n) (hi : n < 212595 + w 26) :
    (bits 26).testBit n = true := by
  have eqn : ((bits 26 >>> 212595) &&& (2^148877-1)) = (2^148877-1) := by decide +kernel
  have h := congrArg (fun m : ℕ => m.testBit (n-212595)) eqn
  change n < 212595 + 148877 at hi
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, show n-212595 < 148877 by omega,
    show 212595+(n-212595) = n by omega, decide_true, Bool.and_true] using h
theorem coverage (k : ℕ) (hk : 26 ≤ k) (n : ℕ) (lo : 212595 ≤ n)
    (hi : n < 212595 + w k) : (bits k).testBit n = true := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => exact baseCase n lo hi
  | succ k hk ih =>
    have growth : w (k+1) ≤ w k + w k := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
      unfold w
      ring_nf
      omega
    simp only [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    by_cases hn : n < 212595 + w k
    · exact Or.inl (ih _ lo hn)
    · exact Or.inr ⟨by omega, ih _ (by omega) (by omega)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a292740.main := by
  intro n hn
  apply Nat.ne_of_gt
  apply sound n n
  apply coverage n (by omega) n (by omega)
  unfold w
  nlinarith [Nat.zero_le (n*n), Nat.zero_le (n*n*n)]
