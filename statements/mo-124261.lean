import Mathlib

/-! Source: https://mathoverflow.net/questions/124261 -/

namespace OMA.S_mo_124261

abbrev Word (n : ℕ) := List (Fin n × Bool)
abbrev Factor (n r : ℕ) := Word n × Fin r × Bool

def rels {n r : ℕ} (R : Fin r → Word n) : Set (FreeGroup (Fin n)) :=
  Set.range (fun j => FreeGroup.mk (R j))

def factor {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) : FreeGroup (Fin n) :=
  FreeGroup.mk p.1 *
    (if p.2.2 then FreeGroup.mk (R p.2.1) else (FreeGroup.mk (R p.2.1))⁻¹) *
    (FreeGroup.mk p.1)⁻¹

def candidate {n r : ℕ} (R : Fin r → Word n) (forward : Fin n → Word n)
    (i : Fin n) (k : ℕ) : Option (Word n) :=
  match (Encodable.decode k : Option (Word n × List (Factor n r))) with
  | none => none
  | some (w, cert) =>
    if FreeGroup.lift (fun j => FreeGroup.mk (forward j)) (FreeGroup.mk w) *
        (FreeGroup.of i)⁻¹ = (cert.map (factor R)).prod
    then some w
    else none

/-- Enumerating words and certificates in the free group computes the generator
images of the inverse automorphism. Equality in the presented group is used
only in the proof of the algorithm. -/
theorem main : ∀ (n r : ℕ) (R : Fin r → Word n) (forward : Fin n → Word n)
    (φ : PresentedGroup (rels R) ≃* PresentedGroup (rels R)),
    (∀ i, φ (PresentedGroup.of i) = PresentedGroup.mk (rels R) (FreeGroup.mk (forward i))) →
    ∀ i : Fin n, (∃ k, (candidate R forward i k).isSome) ∧
      ∀ k w, candidate R forward i k = some w →
        PresentedGroup.mk (rels R) (FreeGroup.mk w) = φ.symm (PresentedGroup.of i) := by sorry

end OMA.S_mo_124261
