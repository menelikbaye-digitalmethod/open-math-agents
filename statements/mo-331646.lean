import Mathlib

/-!
# mo-331646: k-tuples of asymptotic points in a minimal subshift

Source: https://mathoverflow.net/questions/331646

Let `(X, T)` be an infinite minimal subshift over a finite alphabet `A`, i.e. `X` is a
nonempty closed shift-invariant subset of `A^ℤ` with no proper nonempty closed invariant
subset, and `T` is the shift. Two points `x, y` are asymptotic if `d(T^n x, T^n y) → 0`
as `n → ∞`. The question asks: is it true that for every `k ≥ 1` there are `k` points
`x_1, …, x_k ∈ X` that are pairwise asymptotic?

Translation choices:
* The finite alphabet is `Fin m` (any finite alphabet is in bijection with some `Fin m`).
  It carries its discrete topology and uniformity, and `ℤ → Fin m` carries the product
  topology and product uniformity, which are those of the usual metric on `A^ℤ`.
* `T` is the left shift `(T x)_n = x_{n+1}`. A subshift is a closed set `X` with `T(X) = X`.
* Minimality: `X` is nonempty and every nonempty closed `Y ⊆ X` with `T(Y) ⊆ Y` equals `X`.
* `d(T^n x, T^n y) → 0` is stated metric-free: the pair `(T^n x, T^n y)` tends to the
  uniformity filter of `ℤ → Fin m`. For any metric giving the product uniformity
  (such as `d(x,y) = 2^(-min{|i| : x_i ≠ y_i})`) this is the same as `d(T^n x, T^n y) → 0`.
* The `k` points are required to be distinct (an injective family `Fin k → X`);
  without distinctness the question would be trivial (take `x_1 = ⋯ = x_k`).
-/

namespace OMA.S_mo_331646

open Filter Topology Uniformity

/-- The left shift `(T x)_n = x_{n+1}` on bi-infinite sequences. -/
def shift {A : Type} (x : ℤ → A) : ℤ → A := fun n => x (n + 1)

/-- `X ⊆ (Fin m)^ℤ` is a subshift: closed and shift-invariant (`T(X) = X`). -/
def IsSubshift {m : ℕ} (X : Set (ℤ → Fin m)) : Prop :=
  IsClosed X ∧ shift '' X = X

/-- `X` is a minimal subshift: a nonempty subshift with no proper nonempty closed
`T`-invariant subset. -/
def IsMinimalSubshift {m : ℕ} (X : Set (ℤ → Fin m)) : Prop :=
  IsSubshift X ∧ X.Nonempty ∧
    ∀ Y : Set (ℤ → Fin m), Y ⊆ X → Y.Nonempty → IsClosed Y → Set.MapsTo shift Y Y → Y = X

/-- `x` and `y` are (forward) asymptotic: `d(T^n x, T^n y) → 0` as `n → ∞`, where
`Fin m` carries the discrete uniformity `⊥` and `ℤ → Fin m` the product uniformity. -/
def Asymptotic {m : ℕ} (x y : ℤ → Fin m) : Prop :=
  letI : UniformSpace (Fin m) := ⊥
  Tendsto (fun n : ℕ => (shift^[n] x, shift^[n] y)) atTop (𝓤 (ℤ → Fin m))

/-- For every infinite minimal subshift and every `k ≥ 1` there are `k` distinct points of
`X` that are pairwise asymptotic. -/
theorem main : ∀ (m : ℕ) (X : Set (ℤ → Fin m)), IsMinimalSubshift X → X.Infinite →
    ∀ k : ℕ, 1 ≤ k → ∃ x : Fin k → (ℤ → Fin m), Function.Injective x ∧ (∀ i, x i ∈ X) ∧
      ∀ i j, Asymptotic (x i) (x j) := by
  sorry

end OMA.S_mo_331646
