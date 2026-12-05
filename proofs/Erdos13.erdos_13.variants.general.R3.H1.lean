import OMAReductions.R_Erdos13_erdos_13_variants_general_R3

-- Credit: @sntntHb

open Finset in
theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R3.H1 := by
  intro r hr; refine ⟨1, fun N A sub free => ?_⟩
  interval_cases r
  · rw [eq_empty_of_forall_notMem fun a ha => free a ha nofun nofun nofun (by simp)]
    simp; positivity
  · have odd : ∀ a ∈ A, ordCompl[2] a % 2 = 1 := fun a ha =>
      Nat.odd_iff.1 (Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two
        (by have := (mem_Icc.1 (sub ha)).1; omega)))
    have h : A.card ≤ (N + 1) / 2 :=
      (card_le_card_of_injOn (t := range ((N + 1) / 2)) (fun a => ordCompl[2] a / 2)
        (fun a ha => by
          have := odd a ha
          have := (Nat.ordCompl_le a 2).trans (mem_Icc.1 (sub ha)).2
          simp only [coe_range, Set.mem_Iio]; omega)
        (fun a ha b hb e => by
          have oa := odd a ha; have ob := odd b hb
          have hc : ordCompl[2] a = ordCompl[2] b := by dsimp at e; omega
          wlog hk : a.factorization 2 ≤ b.factorization 2 generalizing a b
          · exact (this b hb a ha e.symm ob oa hc.symm (by omega)).symm
          have hd : a ∣ b := by
            rw [← Nat.ordProj_mul_ordCompl_eq_self a 2, ← Nat.ordProj_mul_ordCompl_eq_self b 2, hc]
            exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hk) _
          by_contra hne
          have := (mem_Icc.1 (sub hb)).1
          exact free a ha (fun _ => b) (fun _ => hb)
            (fun _ => lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne) (by simpa using hd))).trans_eq
        (card_range _)
    have : (2 : ℝ) * A.card ≤ N + 1 := by exact_mod_cast (show 2 * A.card ≤ N + 1 by omega)
    norm_num; linarith
