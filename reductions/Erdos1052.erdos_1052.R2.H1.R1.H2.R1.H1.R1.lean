import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

/-!
The unitary divisor-sum equation gives an exact local budget. At an odd prime
q the valuation of the product of the pure sink shifts is the exponent of q
in n less the contributions from all complementary prime-power blocks.
Consequently even the joint sink product divides the repeated core. To bound
it uniformly, it suffices to exclude large prime divisors of individual sink
shifts and to bound each fixed prime's deficit in the complementary blocks.
The deficit bound may depend on the prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

/-- A uniform cutoff on the primes occurring in any individual pure sink shift. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ (ordCompl[2] (p + 1)).primeFactors, q ≤ Q

/-- At each fixed odd prime the complementary blocks leave bounded unsupplied exponent. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
      n.factorization q ≤ (∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) + E

theorem sinkProduct_pos (T : Finset ℕ) : 0 < (∏ p ∈ T, ordCompl[2] (p + 1)) :=
  Finset.prod_pos fun p _ => Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)

theorem sink_witness {T : Finset ℕ} {q : ℕ} (hq : q ∈ (∏ p ∈ T, ordCompl[2] (p + 1)).primeFactors) :
    ∃ p ∈ T, q ∈ (ordCompl[2] (p + 1)).primeFactors := by
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  change q ∣ ∏ p ∈ T, ordCompl[2] (p + 1) at hd
  obtain ⟨p, hps, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  exact ⟨p, hps, Nat.mem_primeFactors.mpr
    ⟨hp, hdiv, (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne'⟩⟩

theorem sink_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (hsimple : T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hq : q ≠ 2) :
    (∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) +
      (∏ p ∈ T, ordCompl[2] (p + 1)).factorization q = n.factorization q := by
  obtain ⟨hnpos, hbal⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hbal
  have h := congrArg (fun m : ℕ => m.factorization q) hbal
  change (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization q =
    (2 * n).factorization q at h
  rw [Nat.factorization_prod_apply (g := fun r => 1 + r ^ n.factorization r) (fun r _ => by positivity),
    Nat.factorization_mul (by decide) hnpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq, zero_add] at h
  have hs : T ⊆ n.primeFactors := fun p hp =>
    (Finset.mem_filter.mp (hsimple hp)).1
  rw [← h, ← Finset.sum_sdiff (f := fun r => (1 + r ^ n.factorization r).factorization q) hs]
  apply congrArg ((∑ r ∈ n.primeFactors \ T, (1 + r ^ n.factorization r).factorization q) + ·)
  rw [Nat.factorization_prod_apply (fun p _ => (Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)).ne')]
  apply Finset.sum_congr rfl
  intro p hp
  have hval := (Finset.mem_filter.mp (hsimple hp)).2.2
  simp [Nat.factorization_ordCompl, Finsupp.erase_ne hq, hval, add_comm]

/-- Individual sink divisibilities combine without exceeding any core valuation. -/
theorem sinkProduct_dvd_core {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (hsimple : T ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    (∀ p ∈ T, ordCompl[2] (p + 1) ∣ c) → (∏ p ∈ T, ordCompl[2] (p + 1)) ∣ c := by
  intro R c hdiv
  apply (Nat.factorization_le_iff_dvd (sinkProduct_pos T).ne' (core_odd (n := n)).pos.ne').mp
  intro q
  by_cases hq : q ∈ (∏ p ∈ T, ordCompl[2] (p + 1)).primeFactors
  · obtain ⟨p, hp, hqp⟩ := sink_witness hq
    have hd := (Nat.dvd_of_mem_primeFactors hqp).trans (hdiv p hp)
    have hcpos : 0 < c := core_odd.pos
    have hqc := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqp, hd, hcpos.ne'⟩
    change q ∈ (∏ r ∈ R, r ^ n.factorization r).primeFactors at hqc
    rw [primeFactors_ppart (Finset.filter_subset _ _)] at hqc
    have hq2 := (Finset.mem_filter.mp hqc).2.1
    have h := sink_balance hn hsimple hq2
    have hc : c.factorization q = n.factorization q := by
      dsimp only [c, R]
      rw [factorization_core, if_pos hqc]
    change _ ≤ c.factorization q
    rw [hc, ← h]
    exact Nat.le_add_left _ _
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hq
    simp [hq]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨Q, hQ⟩ hlocal
  choose E hE using hlocal
  refine ⟨∏ q ∈ Finset.range (Q + 1), (max 1 q) ^ E q, fun n hn hs hr ha => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ r ∈ R, r ^ n.factorization r
  let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
  let P := (∏ p ∈ T, ordCompl[2] (p + 1))
  have hsimple : T ⊆ S := Finset.filter_subset _ _
  change c.gcd P ≤ _
  rw [Nat.gcd_eq_right (sinkProduct_dvd_core hn hsimple (fun p hp => (Finset.mem_filter.mp hp).2.2))]
  have hsub : P.primeFactors ⊆ Finset.range (Q + 1) := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := sink_witness hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hQ n hn hs hr ha p hp q hqp))
  have hfac : ∀ q ∈ P.primeFactors, P.factorization q ≤ E q := by
    intro q hq
    obtain ⟨p, _, hqp⟩ := sink_witness hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) (Nat.dvd_of_mem_primeFactors hqp)
    have hb := sink_balance hn hsimple hq2
    have he := hE q n hn hs hr ha (Nat.prime_of_mem_primeFactors hq) hq2
    exact Nat.le_of_add_le_add_left (hb.le.trans he)
  have hprod : ∏ q ∈ P.primeFactors, q ^ P.factorization q =
      P := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (sinkProduct_pos T).ne'
  calc
    P = _ := hprod.symm
    _ ≤ ∏ q ∈ P.primeFactors, (max 1 q) ^ E q := by
      apply Finset.prod_le_prod'
      intro q hq
      exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hfac q hq)).trans
        (Nat.pow_le_pow_left (le_max_right 1 q) _)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' hsub fun q _ _ =>
      one_le_pow₀ (le_max_left 1 q)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1
