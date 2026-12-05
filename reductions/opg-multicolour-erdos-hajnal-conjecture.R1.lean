import OMAStatements.S_opg_multicolour_erdos_hajnal_conjecture

/-!
# Multicolour Erdős–Hajnal conjecture: an integer-exponent core

The conjecture asks for a real exponent `ε > 0` such that every `m`-colouring of `K_n` contains
either a copy of `χ` or a set of at least `n^ε` vertices whose edges use at most `m - 1` colours.
`H2` is the integer core: a natural `t ≥ 1` with the set size bound `n ≤ |S|^t` (no real powers).
`H1` is the bridge: `n ≤ |S|^t` gives `n^(1/t) ≤ |S|`, so `ε = 1/t` works.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1

open OMA.S_opg_multicolour_erdos_hajnal_conjecture

/-- Integer core: an exponent `t ≥ 1` such that every colouring contains `χ` or a set `S` with
`n ≤ |S|^t` spanning at most `m - 1` colours. -/
def H2 : Prop :=
  ∀ (k m : ℕ) (χ : Sym2 (Fin k) → Fin m), 2 ≤ k → 2 ≤ m →
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ m - 1)

/-- Bridge: the integer-exponent core gives the statement with `ε = 1/t`. -/
def H1 : Prop :=
  (∀ (k m : ℕ) (χ : Sym2 (Fin k) → Fin m), 2 ≤ k → 2 ≤ m →
    ∃ t : ℕ, 0 < t ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), n ≤ S.card ^ t ∧ (colorsOn col S).card ≤ m - 1)) →
  ∀ (k m : ℕ) (χ : Sym2 (Fin k) → Fin m), 2 ≤ k → 2 ≤ m →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (col : Sym2 (Fin n) → Fin m),
      (∃ f : Fin k → Fin n, Function.Injective f ∧
        ∀ a b : Fin k, a ≠ b → col s(f a, f b) = χ s(a, b)) ∨
      (∃ S : Finset (Fin n), (n : ℝ) ^ ε ≤ (S.card : ℝ) ∧ (colorsOn col S).card ≤ m - 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_multicolour_erdos_hajnal_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1
