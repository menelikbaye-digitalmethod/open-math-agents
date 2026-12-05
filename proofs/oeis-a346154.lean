import OMAStatements.S_oeis_a346154

/-!
Each row gives a divisor, an exponent period and residue, and a residue
of the base. The base was chosen by the Chinese remainder theorem, with
the extra condition that it be divisible by 3.
-/

namespace A346154

private def base : ℕ := 106246877453467872311021917237783697328

private structure Row where
  divisor : ℕ
  period : ℕ
  residue : ℕ
  baseResidue : ℕ

private def cover : List Row :=
  [⟨5, 4, 0, 3⟩, ⟨7, 6, 1, 3⟩, ⟨11, 5, 0, 9⟩, ⟨13, 12, 10, 2⟩,
   ⟨17, 8, 1, 8⟩, ⟨19, 9, 0, 17⟩, ⟨31, 15, 9, 28⟩, ⟨37, 18, 3, 25⟩,
   ⟨61, 3, 2, 13⟩, ⟨757, 36, 6, 26⟩, ⟨2161, 90, 51, 99⟩,
   ⟨3511, 45, 33, 3409⟩, ⟨9091, 45, 42, 6657⟩, ⟨19891, 90, 12, 14584⟩,
   ⟨35281, 45, 3, 34376⟩, ⟨221581, 180, 66, 3907⟩]

private def valid (c : Row) : Prop :=
  c.period ∣ 360 ∧ 1 < c.divisor ∧ c.divisor < base ∧
  base ≡ c.baseResidue [MOD c.divisor] ∧
  c.baseResidue ^ c.period ≡ 1 [MOD c.divisor] ∧
  c.baseResidue ^ c.residue + c.baseResidue + 1 ≡ 0 [MOD c.divisor]

private instance (c : Row) : Decidable (valid c) := by
  unfold valid
  infer_instance

private theorem valid_of_mem (c : Row) (hc : c ∈ cover) : valid c := by
  have h : cover.all (fun row => decide (valid row)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

set_option maxRecDepth 4096 in
private theorem covered (k : ℕ) : ∃ c ∈ cover, k % c.period = c.residue := by
  have h : (List.range 360).all (fun i =>
      cover.any (fun c => i % c.period == c.residue)) = true := by decide
  have hk : k % 360 ∈ List.range 360 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨c, hc, hr⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ hk)
  have hperiod := (valid_of_mem c hc).1
  exact ⟨c, hc, (Nat.mod_mod_of_dvd k hperiod).symm.trans (beq_iff_eq.mp hr)⟩

private theorem divisor_dvd (k : ℕ) (c : Row) (hc : valid c)
    (hr : k % c.period = c.residue) : c.divisor ∣ base ^ k + base + 1 := by
  obtain ⟨_, _, _, hbase, hperiod, hresidue⟩ := hc
  have he : c.period * (k / c.period) + c.residue = k := by
    rw [← hr, Nat.div_add_mod]
  have hpow : c.baseResidue ^ k ≡ c.baseResidue ^ c.residue [MOD c.divisor] := by
    rw [← he, pow_add, pow_mul]
    simpa using (hperiod.pow (k / c.period)).mul
      (Nat.ModEq.refl (c.baseResidue ^ c.residue))
  exact Nat.modEq_zero_iff_dvd.mp
    (((((hbase.pow k).trans hpow).add hbase).add_right 1).trans hresidue)

theorem counterexample : ∃ n : ℕ, 1 ≤ n ∧ (n = 1 ∨ n % 3 ≠ 1) ∧
    ∀ k : ℕ, ¬ (n ^ k + n + 1).Prime := by
  refine ⟨base, by decide, by decide, ?_⟩
  intro k hp
  obtain ⟨c, hc, hr⟩ := covered k
  have hv := valid_of_mem c hc
  have hd := divisor_dvd k c hv hr
  have hne : c.divisor ≠ 1 := by have := hv.2.1; omega
  have hlt : c.divisor < base ^ k + base + 1 := by have := hv.2.2.1; omega
  exact (Nat.ne_of_gt hlt) ((hp.dvd_iff_eq hne).mp hd)

end A346154

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a346154.main) := by
  intro h
  obtain ⟨n, hn, hmod, hcomp⟩ := A346154.counterexample
  obtain ⟨k, _, hp⟩ := h n hn hmod
  exact hcomp k hp
