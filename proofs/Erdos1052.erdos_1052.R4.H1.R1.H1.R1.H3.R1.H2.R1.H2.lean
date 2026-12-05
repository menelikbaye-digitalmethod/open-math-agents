import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1

/-!
# Mersenne product budget for large primes of order d

For any `d > 0` and `C`, every prime `p` with `orderOf (2 : ZMod p) = d` divides `2^d - 1`.
Since distinct primes are pairwise coprime, their product divides `2^d - 1 < 2^d`.
If every `p ∈ S` satisfies `2^d ≤ p^C`, raising the product bound to the `C`-th power
yields `(2^d)^|S| ≤ (∏ p)^C < (2^d)^C`, hence `|S| < C`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  classical
  intro C d hd S hS
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  by_cases hC : C = 0
  · subst hC
    by_cases hne : S = ∅
    · simp [hne]
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hle := (hS p hp).2.2
      simp only [pow_zero] at hle
      omega
  · have hdiv : ∀ p ∈ S, p.Prime ∧ p ∣ 2 ^ d - 1 := by
      intro p hp
      refine ⟨(hS p hp).1, ?_⟩
      have hord : orderOf (2 : ZMod p) = d := (hS p hp).2.1
      have hpow : (2 : ZMod p) ^ d = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one (2 : ZMod p)
      have hcast : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ d)]
        push_cast
        rw [hpow, sub_self]
      exact (ZMod.natCast_eq_zero_iff (2 ^ d - 1) p).mp hcast
    have hdvd_gen : ∀ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ p ∣ 2 ^ d - 1) → (∏ p ∈ T, p) ∣ 2 ^ d - 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a T ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha_p : a.Prime := (hT a (Finset.mem_insert_self a T)).1
        have ha_d : a ∣ 2 ^ d - 1 := (hT a (Finset.mem_insert_self a T)).2
        have hT_d : (∏ p ∈ T, p) ∣ 2 ^ d - 1 :=
          ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
        have hcop : Nat.Coprime a (∏ p ∈ T, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_p (hT p (Finset.mem_insert_of_mem hp)).1).mpr
              (fun h => ha (h ▸ hp))
        exact hcop.mul_dvd_of_dvd_of_dvd ha_d hT_d
    have hdvd : (∏ p ∈ S, p) ∣ 2 ^ d - 1 := hdvd_gen S hdiv
    have hprod_lt : (∏ p ∈ S, p) < 2 ^ d :=
      lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd) (by omega)
    have hpow_le : (2 ^ d) ^ S.card ≤ (∏ p ∈ S, p) ^ C := by
      rw [← Finset.prod_const, ← Finset.prod_pow]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hS p hp).2.2)
    have hpow_lt : (∏ p ∈ S, p) ^ C < (2 ^ d) ^ C :=
      Nat.pow_lt_pow_left hprod_lt hC
    have hlt : (2 ^ d) ^ S.card < (2 ^ d) ^ C := lt_of_le_of_lt hpow_le hpow_lt
    have hcard_lt : S.card < C := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2 ^ d)).mp hlt
    omega
