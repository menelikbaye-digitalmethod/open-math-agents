import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4

/-!
# Separating the repeated prime from its exponent valuation

In the single repeated-prime case, the valuation of the seed at `q` is the
sum of the valuation of `2^(q-1)-1` and the valuation of `a = v₂(n)`.
The first depends only on `q`. A bound on the repeated prime and a bound
on the valuation of the exponent for each fixed prime therefore suffice.

Credit: @Payday1sNTtomorr0wX
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1

open scoped BigOperators

private theorem prime_dvd_fermat_two {q : ℕ} (hq : q.Prime) (hq_ne_two : q ≠ 2) :
    q ∣ 2 ^ (q - 1) - 1 := by
  have htwo : ¬ q ∣ 2 := fun h => hq_ne_two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  exact Nat.dvd_of_mod_eq_zero <|
    Nat.pow_card_sub_one_sub_one_mod_card hq ((hq.coprime_iff_not_dvd.mpr htwo).symm)

/-- Apply lifting the exponent to `2^(q - 1) - 1` and `2^(2*a) - 1`
to compute the valuation of `2^a + 1`. -/
private theorem seed_factorization_eq_fermat_add_exponent {q a : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (ha : 0 < a)
    (hseed : q ∣ 2 ^ a + 1) :
    (2 ^ a + 1).factorization q =
      (2 ^ (q - 1) - 1).factorization q + a.factorization q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have htwo : ¬ q ∣ 2 := fun h => hq_ne_two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hpow (n : ℕ) : ¬ q ∣ (2 : ℕ) ^ n := fun h => htwo (hq.dvd_of_dvd_pow h)
  have hq_sub_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hsq_exp_pos : 0 < a * 2 := by omega
  have hseed_base_gt : 1 < (2 : ℕ) ^ a :=
    one_lt_pow₀ (by decide) ha.ne'
  have hflt := prime_dvd_fermat_two hq hq_ne_two
  have hsplit : (2 : ℕ) ^ (a * 2) - 1 = (2 ^ a + 1) * (2 ^ a - 1) := by
    rw [pow_mul]
    simpa only [one_pow] using Nat.sq_sub_sq ((2 : ℕ) ^ a) 1
  have hseed_sq : q ∣ (2 : ℕ) ^ (a * 2) - 1 := by
    rw [hsplit]
    exact dvd_mul_of_dvd_left hseed _
  have hminus : ¬ q ∣ (2 : ℕ) ^ a - 1 := by
    intro hd
    have hdiff : (2 : ℕ) ^ a + 1 - (2 ^ a - 1) = 2 := by omega
    exact htwo (hdiff ▸ Nat.dvd_sub hseed hd)
  have hval_seed : padicValNat q ((2 : ℕ) ^ (a * 2) - 1) = padicValNat q (2 ^ a + 1) := by
    rw [hsplit, padicValNat.mul (Nat.succ_ne_zero _) (Nat.sub_ne_zero_of_lt hseed_base_gt),
      padicValNat.eq_zero_of_not_dvd hminus, add_zero]
  have hval_exponent : padicValNat q (a * 2) = padicValNat q a := by
    rw [padicValNat.mul ha.ne' (by decide : (2 : ℕ) ≠ 0),
      padicValNat.eq_zero_of_not_dvd htwo, add_zero]
  have hval_fermat_exp : padicValNat q (q - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hq_sub_pos (by omega))
  have hodd := hq.odd_of_ne_two hq_ne_two
  have hleft := padicValNat.pow_sub_pow (p := q) (y := 1) hodd
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hq_sub_pos.ne') hflt (hpow _)
    hsq_exp_pos.ne'
  have hright := padicValNat.pow_sub_pow (p := q) (y := 1) hodd
    (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hsq_exp_pos.ne') hseed_sq (hpow _)
    hq_sub_pos.ne'
  simp only [one_pow, ← pow_mul] at hleft hright
  rw [Nat.mul_comm (q - 1) (a * 2), hright, hval_seed, hval_fermat_exp, add_zero,
    hval_exponent] at hleft
  simpa only [Nat.factorization_def _ hq] using hleft

/-- Only finitely many primes can occur as the repeated odd prime in this case. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    q ≤ B

/-- For each repeated odd prime, its valuation in the binary exponent is bounded. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k → q ∣ 2 ^ a + 1 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    a.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4.H1 := by
  classical
  rintro ⟨B, hB⟩ h2
  choose E hE using h2
  let bound (q : ℕ) := q ^ ((2 ^ (q - 1) - 1).factorization q + E q)
  refine ⟨(Finset.range (B + 1)).sup bound, ?_⟩
  intro n q hn S R a k hS hR ha hq hq_ne_two hk hq_seed hsq hforced hval
  have hq_le := hB n q hn hS hR ha hq hq_ne_two hk hq_seed hsq hforced hval
  have hv_le := hE q n hn hS hR ha hq hq_ne_two hk hq_seed hsq hforced hval
  have ha_pos : 0 < n.factorization 2 := by omega
  rw [seed_factorization_eq_fermat_add_exponent hq hq_ne_two ha_pos hq_seed]
  have hpoint :
      q ^ ((2 ^ (q - 1) - 1).factorization q + (n.factorization 2).factorization q) ≤ bound q :=
    Nat.pow_le_pow_right hq.pos (Nat.add_le_add_left hv_le _)
  exact hpoint.trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H1_R1
