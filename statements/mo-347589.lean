import Mathlib

/-!
# Milnor's and Spivak's definitions of a smooth k-manifold in R^n are equivalent

Source: https://mathoverflow.net/questions/347589

The question (title: are these two definitions of smooth k-manifold as a Euclidean subset
equivalent?) asks to reconcile the definition of a smooth k-manifold in R^n of Milnor
(Topology from the differentiable viewpoint, p. 1) with the one of Spivak (Calculus on
manifolds, p. 109). The asker sees that Spivak implies Milnor and asks how to obtain the
converse. `main` is the affirmative claim: for every subset M of R^n the two definitions agree.

Conventions and reading choices.

* R^n is `Fin n → ℝ` (0-based coordinates), smooth means C^infinity, written
  `ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)` on an open set.
* `SmoothOnSubset f X` is Milnor's smoothness of a map defined on an arbitrary subset X, as quoted
  in the question: every point p of X has an open neighbourhood U in R^n and a C^infinity map F on U
  that agrees with f on X ∩ U. Maps are total functions; only their values on X matter.
* `Diffeomorphic X Y` is Milnor's notion as quoted in the question: a smooth map from X to Y with
  a two-sided inverse from Y to X which is also smooth.
* `IsMilnorManifold k M`: every point x of M has a neighbourhood M ∩ W (W open in R^n) which is
  diffeomorphic to an open subset of R^k. This is Milnor's definition as printed in his book. The
  question's paraphrase drops the words 'each point has a neighbourhood'; a comment under the
  question points out that the definition must be read locally (otherwise closed curves are
  missed, and with the global reading the equivalence is false, e.g. for a circle), so the local
  reading of the cited book is the one formalized. The direction the asker asks about (a set that
  is diffeomorphic as a whole to an open subset of R^k satisfies Spivak's condition) is the
  special case W = R^n of the implication from left to right.
* `IsSpivakManifold k M`: as quoted in the question, every point p of M has an open
  neighbourhood U in R^n, an open set V in R^n and a diffeomorphism f from U onto V (a C^infinity
  map with a two-sided C^infinity inverse g) such that f (M ∩ U) = V ∩ (R^k × {0}), where
  R^k × {0} is the set of points whose coordinates of index at least k vanish.
* Spivak's condition speaks of R^k × {0} inside R^n, so the dimensions satisfy k ≤ n; this is
  the hypothesis `k ≤ n` of `main` (for k > n the set R^k × {0} is not defined in the source).
-/

namespace OMA.S_mo_347589

/-- Milnor's smoothness of a map on an arbitrary subset `X` of R^n: near every point of `X` the
map agrees on `X` with a C^infinity map defined on an open subset of R^n. -/
def SmoothOnSubset {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (X : Set (Fin n → ℝ)) : Prop :=
  ∀ p ∈ X, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ p ∈ U ∧
    ∃ F : (Fin n → ℝ) → (Fin m → ℝ),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F U ∧ ∀ x ∈ X ∩ U, F x = f x

/-- Milnor's diffeomorphism between subsets of Euclidean spaces: a smooth map from `X` to `Y`
with a two-sided inverse which is also smooth. -/
def Diffeomorphic {n m : ℕ} (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) : Prop :=
  ∃ (f : (Fin n → ℝ) → (Fin m → ℝ)) (g : (Fin m → ℝ) → (Fin n → ℝ)),
    Set.MapsTo f X Y ∧ Set.MapsTo g Y X ∧ (∀ x ∈ X, g (f x) = x) ∧ (∀ y ∈ Y, f (g y) = y) ∧
      SmoothOnSubset f X ∧ SmoothOnSubset g Y

/-- Milnor's definition: every point of `M` has a neighbourhood `M ∩ W` in `M` that is
diffeomorphic to an open subset of R^k. -/
def IsMilnorManifold (k : ℕ) {n : ℕ} (M : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ M, ∃ W : Set (Fin n → ℝ), IsOpen W ∧ x ∈ W ∧
    ∃ V : Set (Fin k → ℝ), IsOpen V ∧ Diffeomorphic (M ∩ W) V

/-- Spivak's definition: every point of `M` has an open neighbourhood `U` in R^n and a
diffeomorphism `f` of `U` onto an open set `V` of R^n (with inverse `g`) such that
`f (M ∩ U) = V ∩ (R^k × {0})`. -/
def IsSpivakManifold (k : ℕ) {n : ℕ} (M : Set (Fin n → ℝ)) : Prop :=
  ∀ p ∈ M, ∃ U V : Set (Fin n → ℝ), IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
    ∃ f g : (Fin n → ℝ) → (Fin n → ℝ),
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g V ∧
      Set.MapsTo f U V ∧ Set.MapsTo g V U ∧ (∀ x ∈ U, g (f x) = x) ∧ (∀ y ∈ V, f (g y) = y) ∧
      f '' (M ∩ U) = V ∩ {y | ∀ i : Fin n, k ≤ i.1 → y i = 0}

theorem main : ∀ (n k : ℕ), k ≤ n → ∀ M : Set (Fin n → ℝ),
    IsMilnorManifold k M ↔ IsSpivakManifold k M := by sorry

end OMA.S_mo_347589
