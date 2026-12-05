import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2

/-!
# Decompose the forced-prime multiplicity via Lifting the Exponent

For a fixed cofactor `b`, any odd prime `q` dividing `2 ^ b + 1` belongs to the
finite set `(2 ^ b + 1).primeFactors`. For a unitary perfect number `n` with
`padicValNat 2 n = q ^ k * b`, taking `q`-adic valuations of the unitary divisor
balance equation `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
splits `padicValNat q n` into three pieces:
- the fixed base valuation `padicValNat q (2 ^ b + 1)` from the `2`-component;
- the lifting exponent `k`, by Lifting the Exponent on `2 ^ (q ^ k * b) + 1`;
- the valuation sum `∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat q (1 + p ^ n.factorization p)`
  from the remaining odd prime factors of `n` (since `q` itself contributes `0`).

Bounding `k` (`H1`) and the odd-prime contribution (`H2`) separately for each
pair `(b, q)`, then taking the supremum over `q ∈ (2 ^ b + 1).primeFactors`,
yields a uniform bound `E` on `padicValNat q n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1

/-- For each fixed cofactor `b` and odd prime `q ∣ 2 ^ b + 1` not dividing `b`,
bound the lifting exponent `k` in `padicValNat 2 n = q ^ k * b`. -/
def H1 : Prop :=
  ∀ b q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ b + 1 → ¬ q ∣ b →
    ∃ K : ℕ, ∀ n k : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < k →
      padicValNat 2 n = q ^ k * b → k ≤ K

/-- For each fixed cofactor `b` and odd prime `q ∣ 2 ^ b + 1` not dividing `b`,
bound the total `q`-adic valuation contributed by the odd prime factors `p ≠ q`
of `n` in the unitary divisor product. -/
def H2 : Prop :=
  ∀ b q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ b + 1 → ¬ q ∣ b →
    ∃ M : ℕ, ∀ n k : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < k →
      padicValNat 2 n = q ^ k * b →
      ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat q (1 + p ^ n.factorization p) ≤ M

/-- Lifting the exponent on `1 + 2 ^ (q ^ k * b)` for an odd prime `q ∣ 2 ^ b + 1`. -/
lemma padicValNat_one_add_two_pow {q k b : ℕ} (hq : q.Prime) (hne : q ≠ 2)
    (hd : q ∣ 2 ^ b + 1) :
    padicValNat q (1 + 2 ^ (q ^ k * b)) = padicValNat q (2 ^ b + 1) + k := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : ¬ q ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hodd := hq.odd_of_ne_two hne
  have hlift := padicValNat.pow_add_pow hodd hd
    (fun h => hq2 (hq.dvd_of_dvd_pow h)) (hodd.pow (n := k))
  simp only [one_pow, padicValNat.pow q k, padicValNat_self, mul_one] at hlift
  rw [Nat.add_comm, Nat.mul_comm, pow_mul]
  exact hlift

/-- A prime `q` never divides `1 + q ^ e` for `e > 0`, so its own factor
contributes zero to `padicValNat q (2 * n)`. -/
lemma padicValNat_one_add_self_pow {q e : ℕ} (hq : q.Prime) (he : 0 < e) :
    padicValNat q (1 + q ^ e) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  have hqpow : q ∣ q ^ e := dvd_pow_self q he.ne'
  have h1 : q ∣ 1 := (Nat.dvd_add_left hqpow).mp hd
  exact hq.not_dvd_one h1

/-- Exact decomposition of `padicValNat q n` into the `2`-component (evaluated
by LTE) and the sum over odd prime factors `p ≠ q` of `n`. -/
lemma padicValNat_eq_base_add_k_add_odd_sum {n q k b : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hne : q ≠ 2)
    (hd : q ∣ 2 ^ b + 1) (hfree : ¬ q ∣ b) (he : padicValNat 2 n = q ^ k * b) :
    padicValNat q n =
      padicValNat q (2 ^ b + 1) + k +
        ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat q (1 + p ^ n.factorization p) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : ¬ q ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hfree (dvd_zero q)
  have ha0 : padicValNat 2 n ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero k hq.ne_zero) hb0
  have hmem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (Nat.pos_of_ne_zero ha0), hn.2.ne'⟩
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hval_prod :
      padicValNat q (2 * n) =
        ∑ p ∈ n.primeFactors, padicValNat q (1 + p ^ n.factorization p) := by
    rw [← Nat.factorization_def (2 * n) hq, ← hprod,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl ?_
    intro p _
    exact Nat.factorization_def (1 + p ^ n.factorization p) hq
  have hval_two : padicValNat q (2 * n) = padicValNat q n := by
    rw [padicValNat.mul (by decide : 2 ≠ 0) hn.2.ne', padicValNat.eq_zero_of_not_dvd hq2, zero_add]
  have hsplit2 :
      ∑ p ∈ n.primeFactors, padicValNat q (1 + p ^ n.factorization p) =
        padicValNat q (1 + 2 ^ n.factorization 2) +
          ∑ p ∈ n.primeFactors.erase 2, padicValNat q (1 + p ^ n.factorization p) := by
    rw [← Finset.add_sum_erase _ _ hmem2]
  have hdropq :
      ∑ p ∈ n.primeFactors.erase 2, padicValNat q (1 + p ^ n.factorization p) =
        ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat q (1 + p ^ n.factorization p) := by
    by_cases hqmem : q ∈ n.primeFactors.erase 2
    · rw [← Finset.add_sum_erase _ _ hqmem]
      have hqpf : q ∈ n.primeFactors := Finset.mem_of_mem_erase hqmem
      have hqe : 0 < n.factorization q :=
        hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqpf)
      rw [padicValNat_one_add_self_pow hq hqe, zero_add]
    · rw [Finset.erase_eq_of_notMem hqmem]
  rw [← hval_two, hval_prod, hsplit2, hdropq, Nat.factorization_def n Nat.prime_two, he,
    padicValNat_one_add_two_pow hq hne hd, Nat.add_assoc]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2.H2 := by
  classical
  intro hK hM b
  let bound (q : ℕ) : ℕ :=
    if h : q.Prime ∧ q ≠ 2 ∧ q ∣ 2 ^ b + 1 ∧ ¬ q ∣ b then
      padicValNat q (2 ^ b + 1) +
        Classical.choose (hK b q h.1 h.2.1 h.2.2.1 h.2.2.2) +
        Classical.choose (hM b q h.1 h.2.1 h.2.2.1 h.2.2.2)
    else 0
  refine ⟨(2 ^ b + 1).primeFactors.sup bound, ?_⟩
  intro n q k hn hq hne hd hfree hk he
  have hcond : q.Prime ∧ q ≠ 2 ∧ q ∣ 2 ^ b + 1 ∧ ¬ q ∣ b := ⟨hq, hne, hd, hfree⟩
  have hqmem : q ∈ (2 ^ b + 1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hd, by positivity⟩
  have h1 : k ≤ Classical.choose (hK b q hq hne hd hfree) :=
    Classical.choose_spec (hK b q hq hne hd hfree) n k hn hk he
  have h2 :
      ∑ p ∈ (n.primeFactors.erase 2).erase q, padicValNat q (1 + p ^ n.factorization p) ≤
        Classical.choose (hM b q hq hne hd hfree) :=
    Classical.choose_spec (hM b q hq hne hd hfree) n k hn hk he
  have hdecomp := padicValNat_eq_base_add_k_add_odd_sum hn hq hne hd hfree he
  have hle_bound : padicValNat q n ≤ bound q := by
    rw [hdecomp]
    simp only [bound, dif_pos hcond]
    omega
  exact hle_bound.trans (Finset.le_sup (f := bound) hqmem)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2_H2_R1
