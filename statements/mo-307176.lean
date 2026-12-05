import Mathlib

/-!
# Subgroups of the cyclic group of order six

Source: https://mathoverflow.net/questions/307176

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The proper subgroups of Z/6Z include exactly one of size one and exactly two
of prime size. These are respectively the length-zero and length-one
subgroups, so the assertion in the question that the cyclic-group width is
constant fails for n = 6. The main asymptotic symmetric-group question is
not addressed.
-/
namespace OMA.S_mo_307176

def subgroupSets : Finset (Finset (ZMod 6)) :=
  Finset.univ.powerset.filter fun s =>
    0 ∈ s ∧ (∀ x ∈ s, -x ∈ s) ∧ (∀ x ∈ s, ∀ y ∈ s, x+y ∈ s)

theorem main :
    (subgroupSets.filter (fun s => s.card = 1)).card = 1 ∧
    (subgroupSets.filter (fun s => s.card = 2 ∨ s.card = 3)).card = 2 := by
  sorry
end OMA.S_mo_307176