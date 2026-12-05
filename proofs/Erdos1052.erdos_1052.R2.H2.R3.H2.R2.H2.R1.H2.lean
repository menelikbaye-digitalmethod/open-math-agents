import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1

/-! The images of these high jumps are distinct primes congruent to two modulo three.
Their shifted factors consume at most one more factor of three than occurs in the fixed core. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1.H2 := by
  classical
  intro c hc _
  refine ⟨c.factorization 3 + 1, ?_⟩
  intro a S b u d E _ _ _ support balance
  have inj : Set.InjOn d (E : Set ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.balanced_injective hc support balance
  -- Each image prime r is 2 modulo 3, so its factor 1+r consumes a 3 in the balance.
  have divides : (∏ r ∈ S, (1+r)) ∣ (2*b) * ∏ r ∈ S, r := by
    rw [← balance]
    exact dvd_mul_left _ _
  have budget := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget
    (c := 2*b) (d := fun r => 1+r)
    (show 2*b ≠ 0 by dsimp [b]; exact mul_ne_zero (by decide) (mul_ne_zero (by positivity) hc.pos.ne'))
    (fun r hr => (support r hr).1) (fun r _ => by omega) divides Nat.prime_three
  have valuation : (2*b).factorization 3 = c.factorization 3 := by
    change (2*(2^a*c)).factorization 3 = _
    rw [← Nat.mul_assoc, ← pow_succ', Nat.factorization_mul (by positivity) hc.pos.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h =>
        (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)), zero_add]
  rw [valuation] at budget
  refine le_trans (Finset.card_le_card_of_injOn (t := S.filter (fun r => 3 ∣ 1+r)) d ?_ ?_) ?_
  · intro q hq
    obtain ⟨_, hnext, hmod, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnext).1, by omega⟩
  · intro q hq r hr heq
    exact inj (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1 heq
  · split_ifs at budget <;> omega
