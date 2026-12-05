import FormalConjectures.ErdosProblems.«675»

/-! Preserve small prime squares with a factorial-squared period and bound large-square exceptions in ℕ. -/

open Finset in
theorem OMA.solution : type_of% @Erdos675.erdos_675.variants.squarefree := by
  classical
  intro n
  let P := 2 * n + 1
  let M := P.factorial * P.factorial
  let m := M * P + n
  let K := P * m
  have hM0 : 0 < M := by positivity
  have hPm : P ≤ m := by dsimp [m]; nlinarith
  have hsum : ∀ r, P ≤ r → ∑ p ∈ Ioc P r, (K / (p * p) + 1) + K / r ≤ K / P + r :=
    Nat.le_induction (by simp) fun r hr ih => by
      rw [sum_Ioc_succ_top hr]
      have : K / ((r + 1) * (r + 1)) + K / (r + 1) ≤ K / r := by
        refine (Nat.le_div_iff_mul_le (by omega)).2 (Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r))
        have := Nat.div_mul_le_self K ((r + 1) * (r + 1))
        have := Nat.mul_le_mul_right r (Nat.div_mul_le_self K (r + 1))
        nlinarith
      omega
  let B := (Icc 1 n).biUnion fun a => (Ioc P m).biUnion fun p =>
    (Icc 1 K).filter fun k => p.Prime ∧ p * p ∣ a + M * k
  have hB : B.card < K := by
    have hle : B.card ≤ ∑ _ ∈ Icc 1 n, ∑ p ∈ Ioc P m, (K / (p * p) + 1) :=
      card_biUnion_le.trans <| sum_le_sum fun a _ =>
        card_biUnion_le.trans <| sum_le_sum fun p hpI => by
          by_cases hp : p.Prime
          · let d := p * p
            have hc := hp.coprime_factorial_of_lt (mem_Ioc.1 hpI).1
            have hc := hc.mul_left hc
            simpa using card_le_card_of_injOn (t := range (K / d + 1)) (· / d)
              (fun k hk => mem_range.2 <| Nat.lt_succ_of_le <|
                Nat.div_le_div_right (mem_Icc.1 (mem_filter.1 hk).1).2)
              (fun k hk l hl h => by
                have hm := (Nat.ModEq.add_left_cancel' a
                  ((mem_filter.1 hk).2.2.modEq_zero_nat.trans
                    (mem_filter.1 hl).2.2.zero_modEq_nat)).cancel_left_of_coprime (hc.mul_right hc)
                rw [← Nat.mod_add_div k d, ← Nat.mod_add_div l d]
                exact congrArg₂ (· + d * ·) hm h)
          · simp [hp]
    simp at hle
    have hS := Nat.le_of_add_right_le (hsum m hPm)
    rw [Nat.mul_div_cancel_left m (by omega)] at hS
    have := hle.trans (Nat.mul_le_mul_left n hS)
    dsimp [P, K] at *; nlinarith
  obtain ⟨k, hk, hnot⟩ := exists_mem_notMem_of_card_lt_card (t := Icc 1 K) (by simpa using hB)
  simp [B] at hnot hk
  refine ⟨M * k, Nat.mul_pos hM0 hk.1, fun a ha han => ?_⟩
  simp only [Set.mem_ofPred_eq, Nat.squarefree_iff_prime_squarefree]
  refine forall_congr' fun p => imp_congr_right fun hp => not_congr ?_
  by_cases hpP : p ≤ P
  · have hd := Nat.dvd_factorial hp.pos hpP
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (mul_dvd_mul hd hd) _)).symm
  · refine iff_of_false (fun h => absurd (Nat.le_of_dvd ha h) (by dsimp [P] at *; nlinarith)) fun hd => ?_
    exact hnot a ha han p (by omega)
      (by have := Nat.le_of_dvd (by omega) hd; dsimp [P, K, m] at *; nlinarith) hk.1 hk.2 hp hd
