import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R2.H3
-- Credit: @tsik2011-dev

/-!
# Subbarao-Wall 2-adic prime-count ceiling and odd-part S-P partition for R3.H2.R2.H3

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H3` by extracting:
- `H1`: Subbarao-Wall `mod 4` weighted `2`-adic prime-count bound on `n.primeFactors.erase 2`.
- `H2`: Disjoint partition `S ∪ P = n.primeFactors.erase 2` and exact odd-part factorization
  `(∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ padicValNat 2 n`.
- `H3`: Remaining uniform `padicValNat 2 n ≤ A₂` bound equipped with both invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- Any prime `q` with `q ^ 2 ∣ n` (`n ≠ 0`) lies in `n.primeFactors` with `2 ≤ n.factorization q`. -/
theorem mem_primeFactors_and_two_le_of_sq_dvd {n q : ℕ} (hn0 : n ≠ 0)
    (hq : q.Prime) (hdvd : q ^ 2 ∣ n) :
    q ∈ n.primeFactors ∧ 2 ≤ n.factorization q := by
  have hqn : q ∣ n := dvd_trans ⟨q, by ring⟩ hdvd
  refine ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩, ?_⟩
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hq.ne_zero) hn0).mpr hdvd q
  rw [hq.factorization_pow, Finsupp.single_eq_same] at hle
  exact hle

/-- For even `n ≠ 0`, the product over `n.primeFactors.erase 2` equals `n / 2 ^ padicValNat 2 n`. -/
theorem odd_part_eq_prod_erase_two {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ padicValNat 2 n) :
    ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n / 2 ^ padicValNat 2 n := by
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hprod := prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
    hfac2] at hprod
  have hdiv : (2 ^ padicValNat 2 n * ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x) /
      2 ^ padicValNat 2 n = ∏ x ∈ n.primeFactors.erase 2, x ^ n.factorization x :=
    Nat.mul_div_cancel_left _ (by positivity)
  rw [hprod] at hdiv
  exact hdiv.symm

/-- Subbarao-Wall weighted `2`-adic prime-count bound over `n.primeFactors.erase 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        padicValNat 2 n + 1

/-- Partition of `n.primeFactors.erase 2` into `S` and `P` and unitary odd-part equality. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := padicValNat 2 n
    1 ≤ a →
    Disjoint S P ∧
    S ∪ P = n.primeFactors.erase 2 ∧
    (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a

/-- Uniform bound on `padicValNat 2 n` carrying Subbarao-Wall `2`-adic count and `S ∪ P` partition. -/
def H3 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    (2 ^ padicValNat 2 n + 1).primeFactors.card + S.card ≤ padicValNat 2 n + 1 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
        padicValNat 2 n + 1 →
    Disjoint S (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
    S ∪ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = n.primeFactors.erase 2 →
    (∏ q ∈ S, q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) =
        n / 2 ^ padicValNat 2 n →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2.H3 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA₂⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 hsum2 hSne hsubP hcnt => ?_⟩
  have hmod4 := h1 n hn hsum2
  obtain ⟨hdisj, hunion, hpart⟩ := h2 n hn S hS ha1
  exact hA₂ n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 hsum2 hSne hsubP hcnt
    hmod4 hdisj hunion hpart

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R2_H3_R3
