import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R2.H2.R1.H1: an order dividing 2r but not r has 2-adic valuation v2(r)+1 and its odd part divides that of r; it divides the totient of p^k

namespace OMA.P_Erdos1052_ordpk

-- If d divides 2 r but not r then v2(d) = v2(r) + 1 and the odd part of d divides the odd part of r; the order of a unit divides the totient.
theorem step : ∀ p k q r : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ p → 1 ≤ k →
    orderOf (q : ZMod (p ^ k)) ≠ 0 →
    orderOf (q : ZMod (p ^ k)) ∣ 2 * r →
    ¬ orderOf (q : ZMod (p ^ k)) ∣ r →
    0 < r ∧
    orderOf (q : ZMod (p ^ k)) ∣ p ^ (k - 1) * (p - 1) ∧
    padicValNat 2 (orderOf (q : ZMod (p ^ k))) = padicValNat 2 r + 1 ∧
    ordCompl[2] (orderOf (q : ZMod (p ^ k))) ∣ ordCompl[2] r := by
  intro p k q r hp _ hq hqp hk ho0 hdvd hnd
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      apply hnd
      rw [h]
      exact dvd_zero _
    · exact h
  have hr0 : r ≠ 0 := hr.ne'
  have h2r0 : 2 * r ≠ 0 := by omega
  have htot : orderOf (q : ZMod (p ^ k)) ∣ p ^ (k - 1) * (p - 1) := by
    rw [← Nat.totient_prime_pow hp (by omega : 0 < k)]
    apply orderOf_dvd_of_pow_eq_one
    have hc : Nat.Coprime q (p ^ k) :=
      Nat.Coprime.pow_right k ((Nat.coprime_primes hq hp).mpr hqp)
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
    push_cast at h
    exact h
  generalize orderOf (q : ZMod (p ^ k)) = d at ho0 hdvd hnd htot ⊢
  have key : ∀ s, d.factorization s ≤ (if 2 = s then 1 else 0) + r.factorization s := by
    intro s
    have hle := (Nat.factorization_le_iff_dvd ho0 h2r0).mpr hdvd s
    rw [Nat.factorization_mul two_ne_zero hr0, Finsupp.add_apply, Nat.prime_two.factorization,
      Finsupp.single_apply] at hle
    exact hle
  refine ⟨hr, htot, ?_, ?_⟩
  · rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def r Nat.prime_two]
    have k2 := key 2
    rw [if_pos rfl] at k2
    by_contra hne
    apply hnd
    rw [← Nat.factorization_le_iff_dvd ho0 hr0]
    intro s
    by_cases hs : 2 = s
    · subst hs
      omega
    · have ks := key s
      rw [if_neg hs, zero_add] at ks
      exact ks
  · have h1 := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd 2
    rw [Nat.ordCompl_mul 2 r 2] at h1
    have e : ordCompl[2] 2 = 1 := by
      have h2 := Nat.ordCompl_self_pow (k := 1) Nat.prime_two
      rw [pow_one] at h2
      exact h2
    rw [e, one_mul] at h1
    exact h1

end OMA.P_Erdos1052_ordpk

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1.H1 :=
  OMA.P_Erdos1052_ordpk.step
