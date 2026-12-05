import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1

/-!
# The weight-twelve hyperoval case, the heavy-line case, and the weight-fifteen case

The weight-twelve/weight-fifteen exclusion of step `R1.H2.R1.H2` is split by the shape of the
support of a weight-twelve word: either every line meets it in at most two points (the hyperoval
case, excluded by Lam--Thiel--Swiercz--McKay 1983) or some line meets it in at least three points.
The second case and the weight-fifteen case (MacWilliams--Sloane--Thompson 1973) are the two
counting exclusions.  Note that, for a weight-twelve codeword, every line meets the support evenly
(the incidence code of a plane of order ten is self-orthogonal), and the identities
`sum k = 11 * 12` and `sum k * (k - 1) = 12 * 11` then force `k` to be `0` or `2` on every line;
so the heavy-line case is in fact the `k >= 4` case and is empty.  That argument is not
formalized here because helper definitions cannot be declared in a reduction file and the code
toolkit lives in proofs/Erdos723...R1.H2.R1.H3.R1.H1.lean, which cannot be imported.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1

open Finset

-- No weight-twelve codeword whose support is a hyperoval (every line meets it in at most two points).
def H1 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let s : (Fin 111 → ZMod 2) → Fin 111 → ZMod 2 := fun a p =>
      ∑ l, a l * (if incidence l p = true then 1 else 0)
    ¬ ∃ a, hammingNorm (s a) = 12 ∧
      ∀ l, (Finset.univ.filter fun p : Fin 111 => incidence l p = true ∧ s a p ≠ 0).card ≤ 2

-- No weight-twelve codeword with three support points on one line.
def H2 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let s : (Fin 111 → ZMod 2) → Fin 111 → ZMod 2 := fun a p =>
      ∑ l, a l * (if incidence l p = true then 1 else 0)
    ¬ ∃ a, hammingNorm (s a) = 12 ∧
      ∃ l, 3 ≤ (Finset.univ.filter fun p : Fin 111 => incidence l p = true ∧ s a p ≠ 0).card

-- No weight-fifteen codeword.
def H3 : Prop :=
  ∀ incidence : Fin 111 → Fin 111 → Bool,
    (∀ l, (Finset.univ.filter fun p => incidence l p = true).card = 11) →
    (∀ p, (Finset.univ.filter fun l => incidence l p = true).card = 11) →
    (∀ l m, l ≠ m → ∃! p, incidence l p = true ∧ incidence m p = true) →
    (∀ p q, p ≠ q → ∃! l, incidence l p = true ∧ incidence l q = true) →
    let s : (Fin 111 → ZMod 2) → Fin 111 → ZMod 2 := fun a p =>
      ∑ l, a l * (if incidence l p = true then 1 else 0)
    ¬ ∃ a, hammingNorm (s a) = 15

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1.H2 := by
  intro noHyper noHeavy noFifteen incidence rowSize columnSize rowPairs columnPairs
  dsimp only
  rintro ⟨a, hw | hw⟩
  · have hw12 : hammingNorm
        (fun p : Fin 111 => ∑ l, a l * (if incidence l p = true then 1 else 0)) = 12 := by
      simpa only [Fin.cons_succ] using hw
    by_cases hheavy : ∃ l,
        3 ≤ (Finset.univ.filter fun p : Fin 111 => incidence l p = true ∧
          (∑ l', a l' * (if incidence l' p = true then 1 else 0)) ≠ 0).card
    · exact noHeavy incidence rowSize columnSize rowPairs columnPairs ⟨a, hw12, hheavy⟩
    · push_neg at hheavy
      refine noHyper incidence rowSize columnSize rowPairs columnPairs ⟨a, hw12, fun l => ?_⟩
      show (Finset.univ.filter fun p : Fin 111 => incidence l p = true ∧
        (∑ l', a l' * (if incidence l' p = true then 1 else 0)) ≠ 0).card ≤ 2
      have := hheavy l
      omega
  · exact noFifteen incidence rowSize columnSize rowPairs columnPairs ⟨a, hw⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H2_R1
