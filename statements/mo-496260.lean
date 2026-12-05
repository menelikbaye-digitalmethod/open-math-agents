import Mathlib

/-!
# Kleene–Brouwer order types of the Paris–Harrington trees

Source: https://mathoverflow.net/questions/496260
Credit: Sudharsan Rajendiran

For positive integers `d, r`, the tree `T_{d,r} ⊆ ω^{<ω}` consists of the finite sequences
`(a_1, …, a_n)` of natural numbers such that there is an `r`-colouring of the `d`-element subsets
of `{1, …, n}` for which every `S ⊆ {1, …, n}` with `|S| > a_{min S}` contains two `d`-element
subsets of different colours. Each `T_{d,r}` is well-founded (by Ramsey's theorem), so its
Kleene–Brouwer order is a well-order.

Conjecture of the asker (MathOverflow question 496260, 2025): for `r > 1` the order type of the
Kleene–Brouwer order of `T_{d,r}` does not depend on `r`, and the supremum of these order types
(over all `d, r`) is `ε₀`.

Formalization conventions:
* a sequence is a `List ℕ`, with `a_i` (1-indexed) being `a.getD (i - 1) 0`; a colouring is any
  map `Finset ℕ → Fin r` (only its values on `d`-subsets of `{1, …, n}` matter);
* the Kleene–Brouwer order: `s <_KB t` iff `s` is a proper extension of `t`, or at the first
  position `i` where they differ, `s_i < t_i`;
* the order type is the least ordinal `o` whose `ToType` (with `<`) is order isomorphic to the
  Kleene–Brouwer order on the tree (this is the usual order type, since the order is a well-order);
* the supremum claim is stated as `IsLUB` of the set of all these order types (`d, r ≥ 1`), with
  `ε₀ = Ordinal.epsilon 0`.
-/

namespace OMA.S_mo_496260

/-- Membership of a finite sequence `a = (a_1, …, a_n)` in the tree `T_{d,r}`. -/
def InTree (d r : ℕ) (a : List ℕ) : Prop :=
  ∃ c : Finset ℕ → Fin r, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 a.length → ∀ h : S.Nonempty,
    a.getD (S.min' h - 1) 0 < S.card →
      ∃ A B : Finset ℕ, A ⊆ S ∧ B ⊆ S ∧ A.card = d ∧ B.card = d ∧ c A ≠ c B

/-- The tree `T_{d,r}` as a type. -/
abbrev Tree (d r : ℕ) : Type := {a : List ℕ // InTree d r a}

/-- The Kleene–Brouwer order on `T_{d,r}`: `KB s t` means `s <_KB t`. -/
def KB (d r : ℕ) (s t : Tree d r) : Prop :=
  (List.IsPrefix t.1 s.1 ∧ t.1 ≠ s.1) ∨
    ∃ i : ℕ, ∃ hs : i < s.1.length, ∃ ht : i < t.1.length,
      s.1.take i = t.1.take i ∧ s.1[i] < t.1[i]

/-- The order type of the Kleene–Brouwer order of `T_{d,r}`. -/
noncomputable def kbType (d r : ℕ) : Ordinal.{0} :=
  sInf {o : Ordinal.{0} |
    Nonempty (RelIso (KB d r) ((· < ·) : o.ToType → o.ToType → Prop))}

theorem main :
    (∀ d r r' : ℕ, 1 ≤ d → 2 ≤ r → 2 ≤ r' → kbType d r = kbType d r') ∧
      IsLUB {o : Ordinal.{0} | ∃ d r : ℕ, 1 ≤ d ∧ 1 ≤ r ∧ kbType d r = o}
        (Ordinal.epsilon 0) := by
  sorry

end OMA.S_mo_496260
