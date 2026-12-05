import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

/-!
# Split non-Fermat seed-quotient collisions by multiplicity

Reduction of `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H2` (bounding the prime-power GCD
between the repeated odd core `c` and the non-Fermat part of the quotient `(2^a + 1) / F`).

Unconditionally proved below:
1. `quotient_factorization_of_not_dvd_fermat`: away from primes dividing `F = 2^(2^v_2(a)) + 1`,
   the quotient `Q = (2^a + 1) / F` has the exact same `p`-adic valuation as `2^a + 1`.
2. `exists_other_odd_shift_dvd_of_val_one`: if a repeated odd prime `p ∈ R` divides `2^a + 1`
   to the first power (`v_p(2^a + 1) = 1`), then since `2 ≤ v_p(n)` in `sigma*(n) = 2 * n`,
   at least one factor of `p` must come from some other odd shift `1 + q^(v_q(n))` (`q ≠ p`).
3. `quotient_collision_dvd`: the prime-power collision product divides the product of the
   `2 ≤ v_p(Q)` collision block and the `v_p(Q) = 1` multi-shift collision block.

This splits `H2` cleanly into two independent subproblems on `Q = (2^a + 1) / F`:
- `H1`: repeated prime-power collisions `2 ≤ v_p(Q)` at primes `p ∈ R` with `¬ p ∣ F`.
- `H2`: simple quotient collisions `v_p(Q) = 1` at primes `p ∈ R` with `¬ p ∣ F`, which must
  simultaneously divide another odd unitary shift `1 + q^(v_q(n))` (`q ∈ n.primeFactors.erase 2`,
  `q ≠ p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1

open scoped Classical BigOperators

/-- Valuation of a product of prime powers over a Finset of primes. -/
lemma valProd (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q)
    (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  trans ∑ q ∈ s, if q = p then f p else 0
  · apply Finset.sum_congr rfl
    intro q hq
    rw [(hs q hq).factorization_pow]
    by_cases h : q = p <;> simp [h]
  · simp

/-- Away from Fermat primes dividing F, Q = (2^a + 1) / F has the same valuation as 2^a + 1. -/
lemma quotient_factorization_of_not_dvd_fermat {a p : ℕ} (ha : 0 < a)
    (hp : ¬ p ∣ 2 ^ (2 ^ a.factorization 2) + 1) :
    ((2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)).factorization p =
      (2 ^ a + 1).factorization p := by
  let F := 2 ^ (2 ^ a.factorization 2) + 1
  let Q := (2 ^ a + 1) / F
  have hF_dvd : F ∣ 2 ^ a + 1 := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2.fermat_dvd_seed ha
  have hFQ : F * Q = 2 ^ a + 1 := Nat.mul_div_cancel' hF_dvd
  have hF_ne : F ≠ 0 := by positivity
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hFQ
    exact Nat.succ_ne_zero _ hFQ.symm
  have hF_val : F.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp
  have hmul : (2 ^ a + 1).factorization p = F.factorization p + Q.factorization p := by
    rw [← hFQ, Nat.factorization_mul hF_ne hQ_ne, Finsupp.add_apply]
  change Q.factorization p = (2 ^ a + 1).factorization p
  omega

/-- A repeated odd prime p dividing 2^a + 1 once must also divide another odd unitary shift. -/
lemma exists_other_odd_shift_dvd_of_val_one {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ n.factorization 2)
    (hpR : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hval : (2 ^ n.factorization 2 + 1).factorization p = 1) :
    ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ∣ 1 + q ^ n.factorization q := by
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hbal : (2 ^ n.factorization 2 + 1) *
      (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) = 2 * n := by
    rw [add_comm (2 ^ n.factorization 2) 1,
      Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) h2mem]
    exact hsum
  obtain ⟨hpF, hp2, hpne1⟩ := Finset.mem_filter.mp hpR
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpF
  have hvp_pos : 1 ≤ n.factorization p :=
    hp_prime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hpF)
  have hQ_ne : (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by dsimp; positivity
  have hz_ne : 2 ^ n.factorization 2 + 1 ≠ 0 := by positivity
  have hfac_bal := congrArg (fun x : ℕ => x.factorization p) hbal
  rw [Nat.factorization_mul hz_ne hQ_ne, Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) hnpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hp2),
    zero_add, hval] at hfac_bal
  have hQ_val_pos :
      1 ≤ (∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)).factorization p := by
    omega
  have hp_dvd_Q : p ∣ ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q) :=
    (hp_prime.dvd_iff_one_le_factorization hQ_ne).mpr hQ_val_pos
  obtain ⟨q, hq_mem, hp_dvd_q⟩ := (hp_prime.prime.dvd_finsetProd_iff _).mp hp_dvd_Q
  refine ⟨q, hq_mem, ?_, hp_dvd_q⟩
  intro hqp
  subst q
  have hpow : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
  have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hp_dvd_q
  exact hp_prime.not_dvd_one h1

/-- Pointwise prime-power factorization inequality implies product inequality via divisibility. -/
lemma prod_pow_le_of_pointwise {L T₁ T₂ : Finset ℕ}
    (hL : ∀ p ∈ L, p.Prime) (hT1 : ∀ p ∈ T₁, p.Prime) (hT2 : ∀ p ∈ T₂, p.Prime)
    (fL f1 : ℕ → ℕ)
    (hpt : ∀ p ∈ L, fL p ≤ (if p ∈ T₁ then f1 p else 0) + (if p ∈ T₂ then 1 else 0)) :
    (∏ p ∈ L, p ^ fL p) ≤ (∏ p ∈ T₁, p ^ f1 p) * (∏ p ∈ T₂, p) := by
  classical
  let P₁ := ∏ p ∈ T₁, p ^ f1 p
  let P₂ := ∏ p ∈ T₂, p
  have hLHS_ne : (∏ p ∈ L, p ^ fL p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hL p hp).ne_zero
  have hP1_ne : P₁ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT1 p hp).ne_zero
  have hP2_ne : P₂ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hT2 p hp).ne_zero
  have hP2_eq : P₂ = ∏ p ∈ T₂, p ^ 1 := Finset.prod_congr rfl fun p _ => (pow_one p).symm
  have hP1P2_pos : 0 < P₁ * P₂ := Nat.mul_pos (Nat.pos_of_ne_zero hP1_ne) (Nat.pos_of_ne_zero hP2_ne)
  refine Nat.le_of_dvd hP1P2_pos ?_
  rw [← Nat.factorization_le_iff_dvd hLHS_ne (mul_ne_zero hP1_ne hP2_ne)]
  intro p
  rw [Nat.factorization_mul hP1_ne hP2_ne, Finsupp.add_apply,
    valProd L hL fL p, valProd T₁ hT1 f1 p, hP2_eq, valProd T₂ hT2 (fun _ => 1) p]
  by_cases hpL : p ∈ L
  · simpa only [if_pos hpL] using hpt p hpL
  · simp only [if_neg hpL]
    exact Nat.zero_le _

/-- Divisibility bound splitting non-Fermat seed-quotient collisions into v_p(Q) >= 2 and v_p(Q) = 1. -/
lemma quotient_collision_dvd {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ n.factorization 2) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let F := 2 ^ (2 ^ a.factorization 2) + 1
    let Q := (2 ^ a + 1) / F
    (∏ p ∈ c.primeFactors.filter (fun p => ¬ p ∣ F),
      p ^ min (c.factorization p) ((2 ^ a + 1).factorization p)) ≤
    (∏ p ∈ R.filter (fun p => ¬ p ∣ F ∧ 2 ≤ Q.factorization p),
      p ^ min (n.factorization p) (Q.factorization p)) *
    (∏ p ∈ R.filter (fun p => ¬ p ∣ F ∧ Q.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ∣ 1 + q ^ n.factorization q), p) := by
  intro R c a F Q
  have hR_sub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hc_pf : c.primeFactors = R := OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart hR_sub
  have hc_val : ∀ p, c.factorization p = if p ∈ R then n.factorization p else 0 :=
    OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart hR_sub
  let L := c.primeFactors.filter (fun p => ¬ p ∣ F)
  let T₁ := R.filter (fun p => ¬ p ∣ F ∧ 2 ≤ Q.factorization p)
  let T₂ := R.filter (fun p => ¬ p ∣ F ∧ Q.factorization p = 1 ∧
    ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ∣ 1 + q ^ n.factorization q)
  have hL_prime : ∀ p ∈ L, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hT1_prime : ∀ p ∈ T₁, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hT2_prime : ∀ p ∈ T₂, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  refine prod_pow_le_of_pointwise hL_prime hT1_prime hT2_prime _ _ fun p hpL => ?_
  have hpL' := Finset.mem_filter.mp hpL
  have hpR : p ∈ R := hc_pf ▸ hpL'.1
  have hpnF : ¬ p ∣ F := hpL'.2
  have hQeq : Q.factorization p = (2 ^ a + 1).factorization p :=
    quotient_factorization_of_not_dvd_fermat (by omega) hpnF
  have hceq : c.factorization p = n.factorization p := by rw [hc_val, if_pos hpR]
  by_cases hQ0 : Q.factorization p = 0
  · have hval0 : (2 ^ a + 1).factorization p = 0 := by omega
    rw [hval0]
    omega
  · by_cases hQ1 : Q.factorization p = 1
    · have hval1 : (2 ^ a + 1).factorization p = 1 := by omega
      have hex : ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ∣ 1 + q ^ n.factorization q :=
        exists_other_odd_shift_dvd_of_val_one hn ha hpR hval1
      have hpT2 : p ∈ T₂ := Finset.mem_filter.mpr ⟨hpR, hpnF, hQ1, hex⟩
      rw [if_pos hpT2, hceq, hval1]
      omega
    · have hQ2 : 2 ≤ Q.factorization p := by omega
      have hpT1 : p ∈ T₁ := Finset.mem_filter.mpr ⟨hpR, hpnF, hQ2⟩
      rw [if_pos hpT1, hceq, hQeq]
      exact Nat.le_add_right _ _

/-- Repeated non-Fermat quotient prime-power collisions (v_p(Q) >= 2). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let F := 2 ^ (2 ^ a.factorization 2) + 1
    let Q := (2 ^ a + 1) / F
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
      (∏ p ∈ R.filter (fun p => ¬ p ∣ F ∧ 2 ≤ Q.factorization p),
        p ^ min (n.factorization p) (Q.factorization p)) ≤ A

/-- Simple non-Fermat quotient primes in R must divide another odd unitary shift. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let F := 2 ^ (2 ^ a.factorization 2) + 1
    let Q := (2 ^ a + 1) / F
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a →
      (∏ p ∈ R.filter (fun p => ¬ p ∣ F ∧ Q.factorization p = 1 ∧
          ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ∣ 1 + q ^ n.factorization q),
        p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha hm
  exact (quotient_collision_dvd hn ha).trans
    (Nat.mul_le_mul (hA n hn hS hR ha hm) (hB n hn hS hR ha hm))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H2_R1
