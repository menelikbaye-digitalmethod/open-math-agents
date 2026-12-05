import Mathlib

/-!
# Pairwise independent vectors in the binary plane

For m = 2 and the field with two elements in the question, the maximum size
of a set of vectors for which every two distinct vectors are independent is
3. The theorem exhibits three such vectors and proves that no four distinct
vectors have that property. The four vectors are encoded by two-bit indices;
the theorem checks that this encoding is injective.

Source: https://mathoverflow.net/questions/233844
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_233844

def vector (v : Fin 4) (i : Fin 2) : ZMod 2 :=
  if i = 0 then (v.val / 2 : ℕ) else (v.val % 2 : ℕ)

def independentPair (v w : Fin 4) : Prop :=
  ∀ a b : Fin 2, (∀ i, (a.val : ZMod 2) * vector v i + (b.val : ZMod 2) * vector w i = 0) → a = 0 ∧ b = 0

theorem main : (∀ v w : Fin 4, (∀ i, vector v i = vector w i) → v = w) ∧
    (∀ x y : Fin 2, ∃ v : Fin 4, vector v 0 = (x.val : ZMod 2) ∧ vector v 1 = (y.val : ZMod 2)) ∧
    independentPair 1 2 ∧ independentPair 1 3 ∧ independentPair 2 3 ∧
    (∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (independentPair a b ∧ independentPair a c ∧ independentPair a d ∧
         independentPair b c ∧ independentPair b d ∧ independentPair c d)) := by sorry

end OMA.S_mo_233844