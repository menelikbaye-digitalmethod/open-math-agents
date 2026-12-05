import Mathlib

/-! # Fusion categories with permutation “associativity matrices”
https://mathoverflow.net/questions/154543

We use skeletal multiplicity data for the permutation-basis hypothesis. A basis
vector for a triple is a pair of multiplicity labels with a common intermediate
simple. The pentagon is equality of the two maps of fourfold path bases.
Rigidity supplies the nonzero coefficient from the left unit channel to the
right unit channel for `(x, x*, x; x)` by the snake identity; in a permutation
matrix this says exactly that the left unit path goes to the right unit path.
The function `d` records Frobenius–Perron dimensions.
-/
namespace OMA.S_mo_154543

abbrev Path {I : Type*} (N : I → I → I → ℕ) (a b c s : I) :=
  Σ r : I, Fin (N a b r) × Fin (N r c s)

abbrev Assoc {I : Type*} (N : I → I → I → ℕ) :=
  ∀ a b c s : I, Path N a b c s ≃ (Σ r : I, Fin (N b c r) × Fin (N a r s))

abbrev RightPath {I : Type*} (N : I → I → I → ℕ) (a b c d s : I) :=
  Σ z : I, Fin (N c d z) × (Σ w : I, Fin (N b z w) × Fin (N a w s))

def shortPath {I : Type*} {N : I → I → I → ℕ} (A : Assoc N)
    (a b c d s p q : I) (i : Fin (N a b p)) (j : Fin (N p c q))
    (k : Fin (N q d s)) : RightPath N a b c d s :=
  let U := A p c d s ⟨q, j, k⟩
  let V := A a b U.1 s ⟨p, i, U.2.2⟩
  ⟨U.1, U.2.1, V.1, V.2.1, V.2.2⟩

def longPath {I : Type*} {N : I → I → I → ℕ} (A : Assoc N)
    (a b c d s p q : I) (i : Fin (N a b p)) (j : Fin (N p c q))
    (k : Fin (N q d s)) : RightPath N a b c d s :=
  let U := A a b c q ⟨p, i, j⟩
  let V := A a U.1 d s ⟨q, U.2.2, k⟩
  let W := A b c d V.1 ⟨U.1, U.2.1, V.2.1⟩
  ⟨W.1, W.2.1, V.1, W.2.2, V.2.2⟩

theorem main :
    ∀ {I : Type*} [Fintype I] (e : I) (dual : I → I) (N : I → I → I → ℕ)
      (A : Assoc N) (d : I → ℝ),
      Function.Involutive dual →
      (∀ x, N e x x = 1) → (∀ x, N x e x = 1) →
      (∀ x s, 0 < N e x s → s = x) → (∀ x s, 0 < N x e s → s = x) →
      (∀ x, N x (dual x) e = 1) →
      (∀ x (i : Fin (N x (dual x) e)) (j : Fin (N e x x)),
        (A x (dual x) x x ⟨e, i, j⟩).1 = e) →
      (∀ a b c f s p q (i : Fin (N a b p)) (j : Fin (N p c q))
          (k : Fin (N q f s)),
        shortPath A a b c f s p q i j k = longPath A a b c f s p q i j k) →
      d e = 1 → (∀ x, 0 < d x) → (∀ x, d (dual x) = d x) →
      (∀ x y, ∑ s, (N x y s : ℝ) * d s = d x * d y) →
      ∀ x, d x = 1 := by sorry

end OMA.S_mo_154543
