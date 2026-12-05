import Mathlib

/-!
# Matching number versus Independence number in a graph

Source: https://mathoverflow.net/questions/333310
Credit: @marcusbuffett

The question considers partial functions f : V → V on a finite simple graph G such that
(1) the range f(V) is an independent set, and
(2) the kernel equivalence relation on the domain of f (v ~ w iff f v = f w) has
classes of exactly two elements, each class being an edge (so the classes form a matching).
It asks for the largest possible rank (size of the range) of such a function, noting the
upper bound min(matching number, independence number), and whether more can be said.

A partial function is modelled by its domain `D : Finset (Fin n)` and a function `f`
(only its values on `D` matter). We state that a rank `m` is achievable exactly when
`G` has a matching with `m` edges and an independent set with `m` vertices; in
particular the largest rank equals min(matching number, independence number).
-/

namespace OMA.S_mo_333310

/-- `f` restricted to `D` satisfies the two conditions of the question. -/
def IsKernelMatchingMap {n : ℕ} (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (f : Fin n → Fin n) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj (f x) (f y)) ∧
  (∀ x ∈ D, ∃ y ∈ D, y ≠ x ∧ f y = f x ∧ G.Adj x y) ∧
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, f x = f y → f y = f z → x = y ∨ y = z ∨ x = z)

/-- `G` has a matching with `m` edges `{a i, b i}`. -/
def HasMatching {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∃ a b : Fin m → Fin n, (∀ i, G.Adj (a i) (b i)) ∧ Function.Injective (Sum.elim a b)

/-- `G` has an independent set with `m` vertices. -/
def HasIndependentSet {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  ∃ c : Fin m → Fin n, Function.Injective c ∧ ∀ i j, ¬ G.Adj (c i) (c j)

/-- The ranks achieved by such partial functions are exactly the `m` for which there are
both a matching of size `m` and an independent set of size `m`; hence the largest rank is
min(matching number, independence number). -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (m : ℕ),
    (∃ (D : Finset (Fin n)) (f : Fin n → Fin n),
        IsKernelMatchingMap G D f ∧ (D.image f).card = m) ↔
      (HasMatching G m ∧ HasIndependentSet G m) := by
  sorry

end OMA.S_mo_333310
