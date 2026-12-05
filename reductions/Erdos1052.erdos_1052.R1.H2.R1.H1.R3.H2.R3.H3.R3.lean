import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R3.H3
-- Credit: @tsik2011-dev

/-!
# Odd-part S-P partition and Fermat-seed prime-product embedding for R3.H2.R3.H3

Splits `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3.H3` by extracting:
- `H1`: Disjoint partition `S ∪ P = n.primeFactors.erase 2` and exact odd-part factorization
  `(∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ padicValNat 2 n`.
- `H2`: Squarefree Fermat-seed embedding `(2 ^ a + 1).primeFactors ⊆ P`, `Disjoint S F`, and
  exact prime-product identity `∏ p ∈ F, p = 2 ^ a + 1`.
- `H3`: Remaining uniform `padicValNat 2 n ≤ A₂` bound carrying both structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3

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

/-- Partition of `n.primeFactors.erase 2` into `S` and `P` and unitary odd-part equality. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := padicValNat 2 n
    1 ≤ a →
    Disjoint S P ∧
    S ∪ P = n.primeFactors.erase 2 ∧
    (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a

/-- Squarefree Fermat-seed prime embedding into `P`, disjointness from `S`, and prime product. -/
def H2 : Prop :=
  ∀ n : ℕ,
    ∀ S : Finset ℕ,
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let F := (2 ^ padicValNat 2 n + 1).primeFactors
    Disjoint S P →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    F ⊆ n.primeFactors.erase 2 →
    F ⊆ P ∧ Disjoint S F ∧ ∏ p ∈ F, p = 2 ^ padicValNat 2 n + 1

/-- Uniform bound on `padicValNat 2 n` carrying `S ∪ P` odd-part partition and Fermat prime product. -/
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
    (4 / 3 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) < 2 →
    S.Nonempty →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    Disjoint S (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) →
    S ∪ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) = n.primeFactors.erase 2 →
    (∏ q ∈ S, q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) =
        n / 2 ^ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) →
    Disjoint S (2 ^ padicValNat 2 n + 1).primeFactors →
    ∏ p ∈ (2 ^ padicValNat 2 n + 1).primeFactors, p = 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3.H3 := by
  intro h1 h2 h3
  obtain ⟨A₂, hA⟩ := h3
  refine ⟨A₂, fun n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 h43 hlt2 hSne hsub => ?_⟩
  obtain ⟨hdisj, hunion, hpart⟩ := h1 n hn S hS ha1
  obtain ⟨hFP, hSF, hFprod⟩ := h2 n S hdisj hsq hsimp hsub
  exact hA n hn hnsq S hS hnot hdec hsq hsimp hdvd ha1 h43 hlt2 hSne hsub
    hdisj hunion hpart hFP hSF hFprod

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3
