import Mathlib

/-!
# Generating a free group by a crossed-homomorphism kernel and one element

Source: https://mathoverflow.net/questions/206946
Credit: Sudharsan Rajendiran

Let F be a free group of countably infinite rank and L ≤ F a finite index subgroup. Let p be
a prime, k ∈ ℕ and σ : L → GL_k(ℤ/pℤ) an irreducible representation, making A = (ℤ/pℤ)^k a
simple L-module. For a crossed homomorphism f : L → A (f(xy) = f(x) + x f(y)) let Ker(f) be
its zero set, and let M be the intersection of Ker(f) over all crossed homomorphisms f.
The asker (MathOverflow question 206946) asks whether there can exist a ∈ F with
⟨M ∪ {a}⟩ = F, says they hope the answer is negative, and sketches a proof for trivial σ.
We state the hoped-for negative answer.

Formalization: F = FreeGroup ℕ; σ is a group hom from L to
Matrix.GeneralLinearGroup (Fin k) (ZMod p), acting on Fin k → ZMod p by matrix-vector
multiplication. Simplicity of A is encoded as 0 < k together with: every L-invariant
ZMod p-submodule is ⊥ or ⊤. M is the set of y ∈ L killed by every crossed homomorphism.
-/

namespace OMA.S_mo_206946

/-- The free group of countably infinite rank. -/
abbrev F := FreeGroup ℕ

/-- The action of x ∈ L on A = Fin k → ZMod p through σ. -/
def act {p k : ℕ} {L : Subgroup F}
    (σ : L →* Matrix.GeneralLinearGroup (Fin k) (ZMod p)) (x : L)
    (v : Fin k → ZMod p) : Fin k → ZMod p :=
  Matrix.mulVec (σ x).val v

/-- The module A is simple: A is nonzero and has no L-invariant submodule other than ⊥ and ⊤. -/
def IsIrred {p k : ℕ} {L : Subgroup F}
    (σ : L →* Matrix.GeneralLinearGroup (Fin k) (ZMod p)) : Prop :=
  0 < k ∧ ∀ W : Submodule (ZMod p) (Fin k → ZMod p),
    (∀ x : L, ∀ v ∈ W, act σ x v ∈ W) → W = ⊥ ∨ W = ⊤

/-- f : L → A is a crossed homomorphism: f(xy) = f(x) + x f(y). -/
def IsCrossedHom {p k : ℕ} {L : Subgroup F}
    (σ : L →* Matrix.GeneralLinearGroup (Fin k) (ZMod p)) (f : L → (Fin k → ZMod p)) : Prop :=
  ∀ x y : L, f (x * y) = f x + act σ x (f y)

/-- M: the elements of L lying in the kernel of every crossed homomorphism L → A. -/
def M {p k : ℕ} {L : Subgroup F}
    (σ : L →* Matrix.GeneralLinearGroup (Fin k) (ZMod p)) : Set F :=
  {y | ∃ h : y ∈ L, ∀ f : L → (Fin k → ZMod p), IsCrossedHom σ f → f ⟨y, h⟩ = 0}

theorem main :
    ∀ (p k : ℕ) (L : Subgroup F)
      (σ : L →* Matrix.GeneralLinearGroup (Fin k) (ZMod p)),
      p.Prime → L.FiniteIndex → IsIrred σ →
        ¬ ∃ a : F, Subgroup.closure (M σ ∪ {a}) = ⊤ := by
  sorry

end OMA.S_mo_206946
