import Mathlib

/-!
# Coboundary of a cup-product

Source: https://mathoverflow.net/questions/198168

Work in the cochain description of the pair. Restriction to the subspace is
surjective, and relative cochains are its kernel. Lift each cocycle, apply
the cup product, and take the coboundary. The signed Leibniz expression
is a relative cocycle and its relative cohomology class is independent of
the two lifts.
-/

namespace OMA.S_mo_198168

def shiftDegree {C : ℕ → Type*} {p q : ℕ} (x : C ((p + 1) + q)) : C (p + q + 1) :=
  cast (congrArg C (by omega)) x

theorem main : ∀ {R : Type*} [CommRing R] {C A : ℕ → Type*}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    (dC : ∀ n, C n →ₗ[R] C (n + 1)) (dA : ∀ n, A n →ₗ[R] A (n + 1))
    (res : ∀ n, C n →ₗ[R] A n)
    (cupC : ∀ p q, C p → C q → C (p + q))
    (cupA : ∀ p q, A p → A q → A (p + q))
    (dSquared : ∀ n x, dC (n + 1) (dC n x) = 0)
    (resSurj : ∀ n, Function.Surjective (res n))
    (resD : ∀ n x, res (n + 1) (dC n x) = dA n (res n x))
    (resCup : ∀ p q x y, res (p + q) (cupC p q x y) = cupA p q (res p x) (res q y))
    (leibniz : ∀ p q x y, dC (p + q) (cupC p q x y) =
      shiftDegree (cupC (p + 1) q (dC p x) y) + (-1 : R) ^ p • cupC p (q + 1) x (dC q y))
    (p q : ℕ) (α : A p) (β : A q)
    (closedCup : dA (p + q) (cupA p q α β) = 0),
    ∃ x : C p, ∃ y : C q, res p x = α ∧ res q y = β ∧
      let u := shiftDegree (cupC (p + 1) q (dC p x) y) +
        (-1 : R) ^ p • cupC p (q + 1) x (dC q y)
      u = dC (p + q) (cupC p q x y) ∧
      res (p + q + 1) u = 0 ∧ dC (p + q + 1) u = 0 ∧
      ∀ x' y', res p x' = α → res q y' = β →
        ∃ v : C (p + q), res (p + q) v = 0 ∧
          u - (shiftDegree (cupC (p + 1) q (dC p x') y') +
            (-1 : R) ^ p • cupC p (q + 1) x' (dC q y')) = dC (p + q) v := by
  sorry

end OMA.S_mo_198168
