import Mathlib

/-!
# Word problem for braid groups with a power relation

Source: https://mathoverflow.net/questions/255318/is-the-word-problem-in-the-braid-group-quotient-b-n-n-solvable-where-n-is
Credit: @romechenko

Adjoin the relations that each Artin generator raised to the power
`2 * r` equals the identity. This presents the quotient by their normal
closure. The time bound is polynomial in the length of a signed word,
for each fixed number of strands and each fixed exponent parameter.
The normal form is interpreted as a computable canonical representative.
-/

namespace OMA.S_mo_255318

open Computability

abbrev Word (n : ℕ) := List (Fin (n - 1) × Bool)

/-- Artin commutation and braid relations, together with the power relations. -/
def relations (n r : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  let gen := FreeGroup.of (α := Fin (n - 1))
  { w | ∃ i j : Fin (n - 1), i.val + 1 < j.val ∧
      w = (gen i * gen j) * (gen j * gen i)⁻¹ } ∪
  { w | ∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
      w = (gen i * gen j * gen i) * (gen j * gen i * gen j)⁻¹ } ∪
  Set.range (fun i => gen i ^ (2 * r))

/-- Evaluate a word in the quotient, using `true` for a positive letter. -/
def wordValue {n : ℕ} (r : ℕ) (w : Word n) : PresentedGroup (relations n r) :=
  (w.map fun (i, positive) =>
    let g := PresentedGroup.of (rels := relations n r) i
    if positive then g else g⁻¹).prod

theorem main :
    ∀ n r : ℕ, 2 ≤ r →
      (∃ decideWord : Word n → Bool,
        Nonempty (Turing.TM2ComputableInPolyTime id encodeBool decideWord) ∧
          ∀ w, decideWord w = true ↔ wordValue r w = 1) ∧
      (∃ normalForm : Word n → Word n,
        Nonempty (Turing.TM2Computable id id normalForm) ∧
          (∀ w, wordValue r (normalForm w) = wordValue r w) ∧
          ∀ u v, normalForm u = normalForm v ↔ wordValue r u = wordValue r v) := by
  sorry

end OMA.S_mo_255318
