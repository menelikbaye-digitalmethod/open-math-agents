import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1
import Mathlib

/-!
# Prime-power factorization reduction for simple-shift contributions to the repeated odd core

Splits the uniform bound on `gcd(c, ∏_{p ∈ S} (p + 1))` into:
- `H1`: a uniform bound on the number of repeated odd prime factors `q ∈ R` dividing `p + 1`
  for at least one simple odd prime factor `p ∈ S`.
- `H2`: a uniform bound on each prime-power contribution
  `q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2

private lemma prod_factorization_eq_sum {α : Type*} [DecidableEq α]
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

private lemma core_factorization_eq {n q : ℕ}
    (hq : q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      p ^ n.factorization p).factorization q = n.factorization q := by
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hR_ne : ∀ r ∈ R, r ^ n.factorization r ≠ 0 := by
    intro r hr
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero
  change (∏ r ∈ R, r ^ n.factorization r).factorization q = n.factorization q
  rw [prod_factorization_eq_sum R (fun r => r ^ n.factorization r) hR_ne q]
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [Finset.sum_eq_single q]
  · exact Nat.factorization_pow_self hq_prime
  · intro r hr hne
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    have hnot_dvd : ¬ q ∣ r := by
      intro hdvd
      have hqr : q = r := ((Nat.dvd_prime hr_prime).mp hdvd).resolve_left hq_prime.ne_one
      exact hne hqr.symm
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd, mul_zero]
  · intro hnot
    exact absurd hq hnot

/-- Uniform bound on the count of repeated odd primes dividing a shifted simple prime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → (R.filter (fun q => ∃ p ∈ S, q ∣ p + 1)).card ≤ K

/-- Uniform bound on each repeated odd prime-power contribution to the simple-shift gcd. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, (∃ p ∈ S, q ∣ p + 1) →
      q ^ min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) ≤ M

/-- Bounding the active prime count and each prime-power factor bounds the gcd. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h1
  obtain ⟨M, hM⟩ := h2
  refine ⟨(M + 1) ^ K, fun n hn hcard => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p ^ n.factorization p
  let P := ∏ p ∈ S, (p + 1)
  let g := Nat.gcd c P
  change g ≤ (M + 1) ^ K
  have hc_pos : 0 < c := Finset.prod_pos fun r hr =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hP_pos : 0 < P := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hg_ne : g ≠ 0 := (Nat.gcd_pos_of_pos_left P hc_pos).ne'
  have hsub : g.primeFactors ⊆ R.filter (fun q => ∃ p ∈ S, q ∣ p + 1) := by
    intro q hq
    obtain ⟨hq_prime, hq_dvd_g, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨hq_c, hq_P⟩ := Nat.dvd_gcd_iff.mp hq_dvd_g
    rw [hq_prime.prime.dvd_finsetProd_iff] at hq_c hq_P
    obtain ⟨r, hr_R, hq_rpow⟩ := hq_c
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr_R).1
    have hq_r : q ∣ r := hq_prime.dvd_of_dvd_pow hq_rpow
    have hqr : q = r := ((Nat.dvd_prime hr_prime).mp hq_r).resolve_left hq_prime.ne_one
    subst hqr
    exact Finset.mem_filter.mpr ⟨hr_R, hq_P⟩
  have hfactor : ∀ q ∈ g.primeFactors, q ^ g.factorization q ≤ M + 1 := by
    intro q hq
    obtain ⟨hq_R, hex_S⟩ := Finset.mem_filter.mp (hsub hq)
    have hval : g.factorization q =
        min (n.factorization q) (∑ p ∈ S, (p + 1).factorization q) := by
      dsimp only [g]
      have hc_eq : c.factorization q = n.factorization q := core_factorization_eq hq_R
      have hP_eq : P.factorization q = ∑ p ∈ S, (p + 1).factorization q :=
        prod_factorization_eq_sum S (fun p => p + 1) (fun p _ => Nat.succ_ne_zero p) q
      rw [Nat.factorization_gcd hc_pos.ne' hP_pos.ne', Finsupp.inf_apply, hc_eq, hP_eq]
    rw [hval]
    exact (hM n hn hcard q hq_R hex_S).trans (Nat.le_succ M)
  have hg_eq : (∏ q ∈ g.primeFactors, q ^ g.factorization q) = g := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hg_ne
  rw [← hg_eq]
  calc
    (∏ q ∈ g.primeFactors, q ^ g.factorization q)
        ≤ ∏ _q ∈ g.primeFactors, (M + 1) := Finset.prod_le_prod' hfactor
    _ = (M + 1) ^ g.primeFactors.card := by simp
    _ ≤ (M + 1) ^ (R.filter (fun q => ∃ p ∈ S, q ∣ p + 1)).card :=
        Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
    _ ≤ (M + 1) ^ K := Nat.pow_le_pow_right (by omega) (hK n hn hcard)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2
