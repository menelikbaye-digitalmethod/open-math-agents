import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2
import Mathlib

/-!
Prime-base versus shared-valuation-exponent decomposition for repeated odd prime-power
contributions to `gcd(c, prod_{p in S} (p + 1))` in Erdos problem 1052, unconditionally
proving `2 * q <= p + 1`, `2 <= v_q(n)`, positivity of `sum_{p in S} v_q(p + 1)`, and
divisibility into `gcd(n, prod_{p in S} (p + 1))`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1

theorem prod_factorization_eq_sum {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hprod0 : (∏ x ∈ s, f x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hs0
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Nat.factorization_mul ha0 hprod0, Finsupp.coe_add, Pi.add_apply, ih hs0]

theorem repeated_odd_prime_facts {n q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    q.Prime ∧ q ≠ 2 ∧ 2 ≤ n.factorization q := by
  obtain ⟨hqf, hq2, hq1⟩ := Finset.mem_filter.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqf
  have hne0 : n.factorization q ≠ 0 := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hqf
  exact ⟨hqp, hq2, by omega⟩

theorem simple_supplier_ge_two_mul {n q p : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hp : p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd : q ∣ p + 1) : 2 * q ≤ p + 1 := by
  obtain ⟨hqp, hq2, _⟩ := repeated_odd_prime_facts hq
  obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
  have h2p1 : 2 ∣ p + 1 := by omega
  have hcop : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hq2 ((Nat.dvd_prime hqp).mp h |>.resolve_left (by decide)).symm
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p1 hd)

theorem shared_val_pos_and_dvd_gcd {n q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (hex : ∃ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), q ∣ p + 1) :
    1 ≤ ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (p + 1).factorization q ∧
    q ^ min (n.factorization q)
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (p + 1).factorization q) ∣
      Nat.gcd n (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1)) := by
  obtain ⟨hqp, _, _⟩ := repeated_odd_prime_facts hq
  have hn0 : n ≠ 0 := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.2
  obtain ⟨p, hpS, hqd⟩ := hex
  have h1 : 1 ≤ (p + 1).factorization q :=
    (Nat.Prime.dvd_iff_one_le_factorization hqp (Nat.succ_ne_zero p)).mp hqd
  have hle : (p + 1).factorization q ≤
      ∑ r ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (r + 1).factorization q :=
    Finset.single_le_sum (f := fun r => (r + 1).factorization q) (fun _ _ => Nat.zero_le _) hpS
  refine ⟨by omega, Nat.dvd_gcd ?_ ?_⟩
  · exact (hqp.pow_dvd_iff_le_factorization hn0).mpr (min_le_left _ _)
  · set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    have hP0 : (∏ r ∈ S, (r + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
    have hP_eq : (∏ r ∈ S, (r + 1)).factorization q = ∑ r ∈ S, (r + 1).factorization q :=
      prod_factorization_eq_sum S (fun r => r + 1) (fun _ _ => Nat.succ_ne_zero _) q
    exact (hqp.pow_dvd_iff_le_factorization hP0).mpr (hP_eq ▸ min_le_right _ _)

/-- Uniform prime-base bound `q <= Q` for repeated odd primes dividing a shifted simple prime. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) → q ≤ Q

/-- Uniform shared-exponent bound `min(v_q(n), sum_{p in S} v_q(p + 1)) <= E`. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 2 ≤ n.factorization q →
      1 ≤ ∑ p ∈ S, (p + 1).factorization q →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ∣
        Nat.gcd n (∏ p ∈ S, (p + 1)) →
      (∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1) →
      min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ E

/-- Combines the prime-base bound `Q` and shared-exponent bound `E` into `(Q + 1) ^ E`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2.H2 := by
  rintro ⟨Q, hQ⟩ ⟨E, hE⟩
  refine ⟨(Q + 1) ^ E, fun n hn => ?_⟩
  dsimp only
  intro hS4 q hqR hex
  obtain ⟨p, hpS, hqd⟩ := hex
  obtain ⟨_, _, hqfac⟩ := repeated_odd_prime_facts hqR
  have h2q : 2 * q ≤ p + 1 := simple_supplier_ge_two_mul hqR hpS hqd
  obtain ⟨hsum_pos, hdvd_gcd⟩ := shared_val_pos_and_dvd_gcd hqR ⟨p, hpS, hqd⟩
  have hq_le : q ≤ Q := hQ n hn hS4 q hqR hqfac ⟨p, hpS, h2q, hqd⟩
  have he_le : min (n.factorization q)
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (p + 1).factorization q) ≤ E :=
    hE n hn hS4 q hqR hqfac hsum_pos hdvd_gcd ⟨p, hpS, h2q, hqd⟩
  calc q ^ min (n.factorization q)
        (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
          (p + 1).factorization q)
      ≤ (Q + 1) ^ min (n.factorization q)
          (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
            (p + 1).factorization q) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Q + 1) ^ E := Nat.pow_le_pow_right (by omega) he_le

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1
