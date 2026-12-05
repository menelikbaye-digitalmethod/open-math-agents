import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Reduction opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H2.R1 of step opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H2

/-!
# Ground-Set Compression to Full-Support `Fin n` Families with Minimum Nonempty Size `≥ 4`

Reduces the open no-size-3 branch
`opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H2.R1.H2` over arbitrary types `α` to concrete
union-closed families `B : Finset (Finset (Fin n))` (`4 ≤ n`) with full support
(`Finset.univ ∈ B`), every nonempty member of cardinality at least `4`, and non-closed
intersections.
-/

namespace OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- Ground-set support compression: any union-closed family `F` over `α` avoiding sizes `1, 2, 3`
and failing intersection closure compresses bijectively onto `Fin n` (`n = |(F.sup id)| ≥ 4`)
with `Finset.univ ∈ B`, every nonempty member of size `≥ 4`, non-closed intersections, and exact
preservation of element frequencies. -/
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    (∀ x : Fin 3 ↪ α, Finset.univ.map x ∉ F) →
    ∃ (n : ℕ) (B : Finset (Finset (Fin n))),
      4 ≤ n ∧ Finset.univ ∈ B ∧
      (∀ S ∈ B, ∀ T ∈ B, S ∪ T ∈ B) ∧
      (∀ S ∈ B, S.Nonempty → 4 ≤ S.card) ∧
      (∃ S ∈ B, ∃ T ∈ B, S ∩ T ∉ B) ∧
      ((∃ i : Fin n, B.card ≤ 2 * (B.filter (fun S => i ∈ S)).card) →
        ∃ z : α, F.card ≤ 2 * (F.filter (fun S => z ∈ S)).card)

/-- Frankl's union-closed conjecture for concrete full-support families on `Fin n` (`4 ≤ n`)
whose nonempty sets all have cardinality at least `4` and which are not intersection-closed. -/
def H2 : Prop :=
  ∀ (n : ℕ) (B : Finset (Finset (Fin n))),
    4 ≤ n → Finset.univ ∈ B →
    (∀ S ∈ B, ∀ T ∈ B, S ∪ T ∈ B) →
    (∀ S ∈ B, S.Nonempty → 4 ≤ S.card) →
    (∃ S ∈ B, ∃ T ∈ B, S ∩ T ∉ B) →
    ∃ i : Fin n, B.card ≤ 2 * (B.filter (fun S => i ∈ S)).card

theorem main : H1 → H2 → OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 α _ F hF hU h12 hNI h3
  obtain ⟨n, B, hn4, huniv, hBU, hB4, hBNI, hlift⟩ := h1 α F hF hU h12 hNI h3
  exact hlift (h2 n B hn4 huniv hBU hB4 hBNI)

end OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1_H2_R1_H2_R1
