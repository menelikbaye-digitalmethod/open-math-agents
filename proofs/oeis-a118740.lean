import OMAStatements.S_oeis_a118740

-- Robert Israel's bounded-orbit argument (OEIS A118739), first formalized for
-- A118740 in PR #66796. Here the invariant interval ends at a power of ten plus n.
open OMA.S_oeis_a118740

private theorem rotation_bound {d n x : ℕ} (hd : d ≠ 0)
    (hn : 10 * n + 1 < 10 ^ d) (hx : x < 10 ^ d + n) : rotate x < 10 ^ d := by
  let p := 10 ^ d
  change x < p + n at hx
  change 10 * n + 1 < p at hn
  change rotate x < p
  by_cases h : x < p
  · let q := 10 ^ Nat.log 10 x
    have hq : 0 < q := by dsimp [q]; positivity
    have hxq : x < 10 * q := by
      simpa only [q, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) x
    have hqp : 10 * q ≤ p := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (Nat.log_lt_of_lt_pow' hd h)
    have := (Nat.div_lt_iff_lt_mul hq).2 hxq
    have := Nat.mod_lt x hq
    change 10 * (x % q) + x / q < p
    omega
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hr : r < p := by omega
    have hp : 0 < p := by omega
    have log_eq : Nat.log 10 (p + r) = d := by
      apply (Nat.log_eq_iff (Or.inl hd)).2
      rw [pow_succ']
      change p ≤ p + r ∧ p + r < 10 * p
      omega
    rw [rotate, log_eq]
    change 10 * ((p + r) % p) + (p + r) / p < p
    rw [Nat.add_comm p r, Nat.add_mod_right, Nat.add_div_right _ hp,
      Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a118740.main := by
  intro n _
  let d := Nat.log 10 (10 * n + 1) + 1
  have hn : 10 * n + 1 < 10 ^ d := Nat.lt_pow_succ_log_self (by decide) _
  have bounded (k : ℕ) : L n k < 10 ^ d + n := by
    induction k with
    | zero => change 1 < 10 ^ d + n; omega
    | succ k ih => exact Nat.add_lt_add_right (rotation_bound (Nat.succ_ne_zero _) hn ih) _
  obtain ⟨i, j, hij, eq⟩ := (Set.finite_lt_nat _).exists_lt_map_eq_of_forall_mem
    (f := L n) bounded
  refine ⟨i, j - i, by omega, ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa [Nat.add_sub_of_le hij.le] using eq.symm
  | succ k _ ih => simpa only [Nat.succ_add, L] using congrArg (fun x => rotate x + n) ih
