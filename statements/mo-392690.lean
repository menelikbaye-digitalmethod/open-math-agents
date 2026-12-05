import Mathlib

/-!
# Computability of stable free envelope rank

Source: https://mathoverflow.net/questions/392690
Credit: @lozeio (Codex)

A finite free basis is indexed by `Fin n`. The input lists, in basis order,
the signed words representing the images of the generators of an endomorphism.
The source asks to compute the infimum of the free envelope ranks of its positive
iterates. This is the minimum rank of a subgroup containing the entire image
of at least one positive iterate. The ambient free group itself provides an
overgroup of finite rank at every iterate.
-/

namespace OMA.S_mo_392690

/-- A possible rank for an overgroup of the image of a positive iterate.
An isomorphism with the free group on `k` generators specifies free rank `k`. -/
def IterateEnvelopeRanks {n : ℕ} (φ : Monoid.End (FreeGroup (Fin n))) : Set ℕ :=
  {k | ∃ (j : ℕ) (H : Subgroup (FreeGroup (Fin n))), 0 < j ∧
    (φ ^ j).range ≤ H ∧ Nonempty (H ≃* FreeGroup (Fin k))}

/-- Erase the bounds on the generator indices to give a single input type for
all ranks. The length of the outer list recovers the size of the basis. -/
def encodeImages {n : ℕ} (words : Fin n → List (Fin n × Bool)) : List (List (ℕ × Bool)) :=
  List.ofFn (fun i => (words i).map (fun a => (a.1.val, a.2)))

theorem main :
    ∃ algorithm : List (List (ℕ × Bool)) → ℕ, Computable algorithm ∧
      ∀ (n : ℕ) (words : Fin n → List (Fin n × Bool)),
        IsLeast (IterateEnvelopeRanks (FreeGroup.lift (fun i => FreeGroup.mk (words i))))
          (algorithm (encodeImages words)) := by
  sorry

end OMA.S_mo_392690
