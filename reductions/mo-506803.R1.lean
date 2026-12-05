import OMAStatements.S_mo_506803
import Mathlib

/-!
Reduction mo-506803.R1: split the Nakao conjecture
A^4 + B^4 + C^4 = 2 n^2 D^4 (n square-free, coprime to 290) into three cases.

* H1 (finite, known): the cases n ≤ 1000. The statement header records that all
  admissible n ≤ 1000 are solved: the asker found solutions for most, Vepir
  supplied the remaining 88 (plus n = 673), and all 88 listed solutions were
  checked exactly. What a step proof still owes is the finite formal
  verification of those listed witnesses.
* H2 (known family, literature input): the cases 1000 < n with n = 3 p^2 + q^2.
  Tomita and Couto gave polynomial solutions for this form, as quoted in the
  statement header. This is a cited paper input, not reproved here; a step
  proof owes its formalization as a polynomial identity.
* H3 (open residual): the cases 1000 < n not of the form 3 p^2 + q^2. This is
  where the open K3 local-global problem remains; no progress on it is claimed.

An exact search (kept outside this file) found no uniform polynomial witness
family in n: degrees force 4 * max(deg A, deg B, deg C) = 4 * deg D + 2, which
is impossible, and the Tomita form covers only 143 of the 326 admissible
n ≤ 1000. The main theorem below is only the case split.

Credit: muse-code / muse-wonder-full-1.0
-/

namespace OMA.R_mo_506803_R1

/-- Finite half: every admissible n ≤ 1000 has a solution. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Nat.Coprime n 290 → n ≤ 1000 →
    ∃ A B C D : ℤ, D ≠ 0 ∧ A ^ 4 + B ^ 4 + C ^ 4 = 2 * (n : ℤ) ^ 2 * D ^ 4

/-- Tomita--Couto family half: admissible n of the form 3 p^2 + q^2. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Nat.Coprime n 290 → 1000 < n →
    (∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2) →
    ∃ A B C D : ℤ, D ≠ 0 ∧ A ^ 4 + B ^ 4 + C ^ 4 = 2 * (n : ℤ) ^ 2 * D ^ 4

/-- Open residual: admissible n not of the form 3 p^2 + q^2. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → Nat.Coprime n 290 → 1000 < n →
    ¬ (∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2) →
    ∃ A B C D : ℤ, D ≠ 0 ∧ A ^ 4 + B ^ 4 + C ^ 4 = 2 * (n : ℤ) ^ 2 * D ^ 4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_506803.main := by
  intro h1 h2 h3 n hsq hcop
  by_cases hle : n ≤ 1000
  · exact h1 n hsq hcop hle
  · by_cases hform : ∃ p q : ℤ, (n : ℤ) = 3 * p ^ 2 + q ^ 2
    · exact h2 n hsq hcop (by omega) hform
    · exact h3 n hsq hcop (by omega) hform

end OMA.R_mo_506803_R1
