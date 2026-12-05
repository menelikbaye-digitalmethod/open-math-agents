import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4
import Mathlib

/-! Route odd prime powers to their suppliers and use paths from Mersenne leaves
to reduce the classification to binary exponents below ten. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1

/-- Each odd prime has one supplier and its entire valuation there. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    2 ∈ n.primeFactors ∧
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) ∧
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r)

/-- Allocate each component to its least descendant leaf. Each block is a path
and every subset of a block above a given threshold obeys the telescoping cap. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, n ≠ 0 → 2 ∈ n.primeFactors →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) →
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    let C := (n.primeFactors.erase 2).image V
    let L := C.filter (fun y => ¬ ∃ z ∈ C, z ∣ 1 + y)
    ∃ leaf : ℕ → ℕ,
      let block := fun y => C.filter (fun x => leaf x = y)
      (∀ x ∈ C, leaf x ∈ L ∧ leaf x ≤ x) ∧
      (∀ y ∈ L, leaf y = y ∧ ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1) ∧
      (∀ x ∈ C, ∀ z ∈ C, z ∣ 1 + x → leaf x ≤ leaf z) ∧
      (∀ y ∈ L, ∀ x ∈ block y, x ≠ y → ∃! z, z ∈ block y ∧ z ∣ 1 + x) ∧
      (∀ y ∈ L, ∀ S ⊆ block y, ∀ A : ℕ, 1 < A → (∀ x ∈ S, A ≤ x) →
        (∏ x ∈ S, ((x : ℚ) + 1) / x) ≤ ((A : ℚ) + 1) / ((A : ℚ) - 1))

/-- Given the priced leaf paths, the sharp remote-tail cap and four first-parent
cuts force the binary exponent below ten for a balanced product. -/
def H3 : Prop := by
  classical
  exact ∀ n : ℕ, n ≠ 0 → 2 ∈ n.primeFactors →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) →
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    let C := (n.primeFactors.erase 2).image V
    let L := C.filter (fun y => ¬ ∃ z ∈ C, z ∣ 1 + y)
    ∀ leaf : ℕ → ℕ,
      let block := fun y => C.filter (fun x => leaf x = y)
      (∀ x ∈ C, leaf x ∈ L ∧ leaf x ≤ x) →
      (∀ y ∈ L, leaf y = y ∧ ∃ k : ℕ, k.Prime ∧ y = 2 ^ k - 1) →
      (∀ x ∈ C, ∀ z ∈ C, z ∣ 1 + x → leaf x ≤ leaf z) →
      (∀ y ∈ L, ∀ x ∈ block y, x ≠ y → ∃! z, z ∈ block y ∧ z ∣ 1 + x) →
      (∀ y ∈ L, ∀ S ⊆ block y, ∀ A : ℕ, 1 < A → (∀ x ∈ S, A ≤ x) →
        (∏ x ∈ S, ((x : ℚ) + 1) / x) ≤ ((A : ℚ) + 1) / ((A : ℚ) - 1)) →
      (∏ p ∈ n.primeFactors, (1 + V p)) = 2 * n →
      n.factorization 2 < 10

/-- Exhaust the bounded binary exponents by closing the shifts under their odd
prime powers. An overlap invalidates a closure. -/
def H4 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ∈ n.primeFactors →
    let V := fun p : ℕ => p ^ n.factorization p
    (∀ r ∈ n.primeFactors.erase 2, ∃ q ∈ n.primeFactors, V r ∣ 1 + V q) →
    (∀ q ∈ n.primeFactors, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + V q →
      n.factorization r = (1 + V q).factorization r) →
    (∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + V q → r ∣ 1 + V t → q = t) →
    n.factorization 2 < 10 → n = 6 ∨ n = 60 ∨ n = 87360

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4.H2 := by
  intro route paths cutoff census n hn
  change (∀ r ∈ n.primeFactors.erase 2, ¬ ∃ q ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
    q ≠ t ∧ r ∣ 1 + q ^ n.factorization q ∧ r ∣ 1 + t ^ n.factorization t) → _
  intro hdisjoint
  have huniq : ∀ r ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors, ∀ t ∈ n.primeFactors,
      r ∣ 1 + q ^ n.factorization q → r ∣ 1 + t ^ n.factorization t → q = t := by
    intro r hr q hq t ht hqr htr
    by_contra hne
    exact hdisjoint r hr ⟨q, hq, t, ht, hne, hqr, htr⟩
  obtain ⟨htwo, hsupply, hvaluation⟩ := route n hn huniq
  obtain ⟨leaf, hblock, hmersenne, hminimal, hchild, hcap⟩ :=
    paths n hn.2.ne' htwo hsupply hvaluation huniq
  have hbalance := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  exact census n hn htwo hsupply hvaluation huniq
    (cutoff n hn.2.ne' htwo hsupply hvaluation huniq
      leaf hblock hmersenne hminimal hchild hcap hbalance)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4_H2_R1
