import Mathlib

namespace OMA.S_mo_448797

/-!
MathOverflow 448797, "Root space inner products and the partial order on roots"
(https://mathoverflow.net/questions/448797).

For a root system `R` with positive roots `R⁺` and simple roots `Π`, the root poset orders `R⁺`
by `α ≤ β` iff `β - α` is a non-negative integer combination of `Π`. If `(α, β) > 0` then `α`
and `β` are comparable. The asker asks: "What happens for the case `(α,β) < 0`? Is it always
true that, as in the `A`-series, `α` and `β` are incomparable?"

We formalise this question (the first one asked) for the root system `D₄` in its standard
realisation in `ℤ⁴` with the standard inner product: the roots are `±eᵢ ± eⱼ` (`i ≠ j`), the
simple roots are `e₁ - e₂, e₂ - e₃, e₃ - e₄, e₃ + e₄`, and the positive roots are the roots that
are non-negative integer combinations of the simple roots. `main` states the asker's guess
for `D₄` (negative pairing forces incomparability); it is false, so the answer to "is it always
true" is no.
-/

/-- the simple roots `e₁ - e₂, e₂ - e₃, e₃ - e₄, e₃ + e₄` of `D₄` -/
def simpleRoot : Fin 4 → (Fin 4 → ℤ) :=
  ![![1, -1, 0, 0], ![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 1, 1]]

/-- the roots of `D₄`: the vectors `s eᵢ + t eⱼ` with `i < j` and `s, t ∈ {1, -1}` -/
def roots : Set (Fin 4 → ℤ) :=
  {v | ∃ i j : Fin 4, i < j ∧ ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    v = s • Pi.single i 1 + t • Pi.single j 1}

/-- `v` is a non-negative integer combination of the simple roots -/
def NonnegComb (v : Fin 4 → ℤ) : Prop :=
  ∃ c : Fin 4 → ℕ, v = ∑ k, (c k : ℤ) • simpleRoot k

/-- the positive roots -/
def positiveRoots : Set (Fin 4 → ℤ) := {v | v ∈ roots ∧ NonnegComb v}

/-- the root poset order: `α ≤ β` iff `β - α` is a non-negative combination of simple roots -/
def RootLE (α β : Fin 4 → ℤ) : Prop := NonnegComb (β - α)

/-- the standard inner product on `ℤ⁴` -/
def pairing (α β : Fin 4 → ℤ) : ℤ := ∑ i, α i * β i

theorem main :
    ∀ α ∈ positiveRoots, ∀ β ∈ positiveRoots, pairing α β < 0 →
      ¬ RootLE α β ∧ ¬ RootLE β α := by
  sorry

end OMA.S_mo_448797
