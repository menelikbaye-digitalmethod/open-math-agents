import Mathlib

/-!
# Edge contraction preserves Cartan data

Yiqiang Li, *Quantum groups and edge contractions*, Lemma 1.1.1.
https://arxiv.org/abs/2308.16306

A Cartan datum is represented by the matrix of its integral bilinear form on the
distinguished basis. Contracting the distinguished edge replaces its two endpoints
by their sum and keeps all other basis vectors. The restricted form is again a
Cartan datum.
-/

namespace OMA.S_arxiv_2308_16306

def IsCartan {ι : Type*} (B : ι → ι → ℤ) : Prop :=
  (∀ i j, B i j = B j i) ∧
  (∀ i, ∃ n : ℕ, 0 < n ∧ B i i = 2 * (n : ℤ)) ∧
  (∀ i j, i ≠ j → ∃ n : ℕ, 2 * B i j = -(n : ℤ) * B i i)

def contracted {ι : Type*} (B : ι → ι → ℤ) (p m : ι) :
    Option {i : ι // i ≠ p ∧ i ≠ m} → Option {i : ι // i ≠ p ∧ i ≠ m} → ℤ
  | none, none => B p p + B p m + B m p + B m m
  | none, some j => B p j + B m j
  | some i, none => B i p + B i m
  | some i, some j => B i j

theorem main : ∀ {ι : Type*} [Finite ι] (B : ι → ι → ℤ) (p m : ι)
    (hB : IsCartan B) (hpp : B p p = -2 * B p m) (hmm : B m m = B p p),
    IsCartan (contracted B p m) := by
  sorry

end OMA.S_arxiv_2308_16306
