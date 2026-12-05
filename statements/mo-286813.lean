import Mathlib

/-!
# Chord law words on irreducible cubic hypersurfaces

Source: https://mathoverflow.net/questions/286813
Credit: @t1c1

For points x, y of a cubic hypersurface X, x o y is the third point of X on the line xy. The
asker guesses that a word not universally undefined might be meaningful at general points of any
smooth (irreducible?) hypersurface. `main` states the irreducible variant in a weak form: such a
word is defined at some tuple of points of every irreducible cubic hypersurface over an
algebraically closed field. Conventions: points are nonzero vectors; with a, b the coefficients of
t and t ^ 2 in F (x + t y), x o y is b x - a y, undefined (`none`) when x, y are proportional (all
2 by 2 minors vanish) or a = b = 0.
-/

namespace OMA.S_mo_286813
open MvPolynomial

/-- The coefficient of `t ^ k` in `F (x + t y)`. -/
noncomputable def lineCoeff {K : Type*} [Field K] {m : ℕ} (F : MvPolynomial (Fin m) K)
    (x y : Fin m → K) (k : ℕ) : K :=
  (aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) F).coeff k

open Classical in
/-- The partial chord law on the hypersurface `F = 0`, with `none` as the undefined value. -/
noncomputable def chord {K : Type*} [Field K] {m : ℕ} (F : MvPolynomial (Fin m) K) :
    Option (Fin m → K) → Option (Fin m → K) → Option (Fin m → K)
  | some x, some y =>
      if (∀ i j, x i * y j = x j * y i) ∨ (lineCoeff F x y 1 = 0 ∧ lineCoeff F x y 2 = 0) then
        none
      else some (lineCoeff F x y 2 • x - lineCoeff F x y 1 • y)
  | _, _ => none

/-- The value of a word at a tuple of points. -/
noncomputable def evalWord {K : Type*} [Field K] {m r : ℕ} (F : MvPolynomial (Fin m) K)
    (pts : Fin r → Fin m → K) : FreeMagma (Fin r) → Option (Fin m → K)
  | FreeMagma.of i => some (pts i)
  | FreeMagma.mul u v => chord F (evalWord F pts u) (evalWord F pts v)

theorem main : ∀ (r : ℕ) (w : FreeMagma (Fin r)),
    (∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (n : ℕ) (G : MvPolynomial (Fin n) L)
      (pts : Fin r → Fin n → L), G ≠ 0 ∧ G.IsHomogeneous 3 ∧
      (∀ i, pts i ≠ 0 ∧ eval (pts i) G = 0) ∧ evalWord G pts w ≠ none) →
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (F : MvPolynomial (Fin n) K),
      F.IsHomogeneous 3 → Irreducible F →
      ∃ pts : Fin r → Fin n → K, (∀ i, pts i ≠ 0 ∧ eval (pts i) F = 0) ∧
        evalWord F pts w ≠ none := by
  sorry

end OMA.S_mo_286813
