import OMAStatements.S_oeis_a118739

open OMA.S_oeis_a118739

-- The decimal rotation bound in Robert Israel's OEIS comment of December 26, 2017.
private theorem rotateLeft_lt (d x : ℕ) (hx : x < 10 ^ (d + 1) + 10 ^ d) :
    rotateLeft x < 10 ^ (d + 1) := by
  have hplace : (10 : ℕ) ^ (d + 1) = 10 * 10 ^ d := pow_succ' _ _
  let w : ℕ := 10 ^ Nat.log 10 x
  have hwpos : 0 < w := Nat.pow_pos (by decide)
  change 10 * (x % w) + x / w < 10 ^ (d + 1)
  by_cases hsmall : x < 10 ^ (d + 1)
  · -- Rotation preserves the digit count or drops initial zeros.
    have hlog : Nat.log 10 x < d + 1 :=
      Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero d) hsmall
    have hwle : w ≤ 10 ^ d :=
      Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp hlog)
    have hxw : x < 10 * w := by
      dsimp [w]
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) x
    have hfirst : x / w < 10 := (Nat.div_lt_iff_lt_mul hwpos).2 hxw
    have hsuffix : x % w < 10 ^ d := (Nat.mod_lt x hwpos).trans_le hwle
    omega
  · -- Above the cutoff, the leading digit is 1 and the suffix is below 10^d.
    have hge : 10 ^ (d + 1) ≤ x := Nat.le_of_not_gt hsmall
    have hnext : x < 10 ^ ((d + 1) + 1) := by
      rw [pow_succ']
      omega
    have hw : w = 10 ^ (d + 1) := by
      dsimp [w]
      rw [Nat.log_eq_of_pow_le_of_lt_pow hge hnext]
    have hfirstLower : 1 ≤ x / w :=
      (Nat.le_div_iff_mul_le hwpos).2 (by simpa only [one_mul, hw] using hge)
    have hfirstUpper : x / w < 2 := (Nat.div_lt_iff_lt_mul hwpos).2 (by omega)
    have hfirst : x / w = 1 := by omega
    have hsplit : x % w + w = x := by
      simpa only [hfirst, Nat.mul_one] using Nat.mod_add_div x w
    have hsuffix : x % w < 10 ^ d := by omega
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a118739.main := by
  intro n hn
  let d := Nat.log 10 n + 1
  let bound : ℕ := 10 ^ (d + 1) + 10 ^ d
  have hnB : n < 10 ^ d := Nat.lt_pow_succ_log_self (by decide) n
  have horbit : ∀ k, L n k < bound := by
    intro k
    induction k with
    | zero =>
        change 1 < 10 ^ (d + 1) + 10 ^ d
        omega
    | succ k ih =>
        have hrotate := rotateLeft_lt d (L n k) ih
        change rotateLeft (L n k) + n < 10 ^ (d + 1) + 10 ^ d
        omega
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (⟨L n k, horbit k⟩ : Fin bound)
  have hs : L n i = L n j := congrArg Fin.val heq
  exact (lt_or_gt_of_ne hne).elim (⟨i, j, ·, hs⟩) (⟨j, i, ·, hs.symm⟩)
