import Mathlib

/-!
# Erdős Problem 1172

Source: https://www.erdosproblems.com/1172
Credit: @wezn

A problem of Erdős and Hajnal [ErHa74, p. 272], [Va99, 7.87]. Establish whether the following are
true assuming the generalised continuum hypothesis:
$$\omega_3 \to (\omega_2, \omega_1 + 2)^2,$$
$$\omega_3 \to (\omega_2 + \omega_1, \omega_2 + \omega)^2,$$
$$\omega_2 \to (\omega_1^{\omega + 2} + 2, \omega_1 + 2)^2.$$
Establish whether the following is consistent with the generalised continuum hypothesis:
$\omega_2 \to (\omega_1 + \omega)_2^2$, or even $\omega_2 \to (\xi)_2^2$ for all $\xi < \omega_2$.

Formalization notes:
* `main` states the first part: GCH implies all three displayed partition relations.
  The second part (consistency with GCH) is a metamathematical statement about ZFC and is not
  stated here.
* `OrdinalRamsey α β γ` is the binary partition relation $\alpha \to (\beta, \gamma)^2$: for
  every red/blue colouring of the pairs of elements of $\alpha$ (a pair of complementary graphs
  on `α.ToType`), there is a red clique of order type $\beta$ or a blue clique of order type
  $\gamma$. The order type of a set `s` is that of `α`'s order restricted to `s`. This is the
  same definition as `Erdos118.OrdinalRamsey` in google-deepmind/formal-conjectures.
* `ω_ n` is Mathlib's `Ordinal.omega n`, the initial ordinal of `ℵ_ n`; `ω` is `Ordinal.omega0`.
  All ordinal arithmetic (`+`, `^`) is ordinal arithmetic.
* `GCH` is the generalised continuum hypothesis $2^{\aleph_o} = \aleph_{o+1}$ for every ordinal
  `o`, as in formal-conjectures' `FormalConjecturesForMathlib/SetTheory/Cardinal/
  ContinuumHypothesis.lean`.
-/

namespace OMA.S_erdos_1172

open Cardinal Ordinal

/-- The generalised continuum hypothesis. -/
def GCH : Prop := ∀ o : Ordinal.{0}, (2 : Cardinal.{0}) ^ ℵ_ o = ℵ_ (Order.succ o)

/-- The order type of a subset of an ordinal's type, with the induced order. -/
noncomputable def orderTypeOf {α : Ordinal.{0}} (s : Set α.ToType) : Ordinal.{0} :=
  Ordinal.type ((· < ·) : s → s → Prop)

/-- The partition relation $\alpha \to (\beta, \gamma)^2$. -/
def OrdinalRamsey (α β γ : Ordinal.{0}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ orderTypeOf s = β) ∨
    (∃ s, blue.IsClique s ∧ orderTypeOf s = γ)

/-- Erdős Problem 1172 (first part): under GCH,
$\omega_3 \to (\omega_2, \omega_1 + 2)^2$, $\omega_3 \to (\omega_2 + \omega_1, \omega_2 + \omega)^2$
and $\omega_2 \to (\omega_1^{\omega + 2} + 2, \omega_1 + 2)^2$. -/
theorem main : GCH →
    OrdinalRamsey (ω_ 3) (ω_ 2) (ω_ 1 + 2) ∧
    OrdinalRamsey (ω_ 3) (ω_ 2 + ω_ 1) (ω_ 2 + ω) ∧
    OrdinalRamsey (ω_ 2) (ω_ 1 ^ (ω + 2) + 2) (ω_ 1 + 2) := by
  sorry

end OMA.S_erdos_1172
