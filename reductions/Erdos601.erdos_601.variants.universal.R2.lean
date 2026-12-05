import FormalConjectures.ErdosProblems.«601»

-- Reduction Erdos601.erdos_601.variants.universal.R2 of Erdős–Hajnal–Milner conjecture: every limit ordinal
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős–Hajnal–Milner: below `ω₁ ^ (ω + 2)` is known, the rest is open

* `H1` is the Erdős–Hajnal–Milner theorem (1970): every graph on a limit ordinal
  `α < ω₁ ^ (ω + 2)` has an infinite path or an independent set of order type `α`. It is the
  sibling row `Erdos601.erdos_601.variants.erdos_hajnal_milner_1970` word for word and has a
  merged proof (`proofs/Erdos601.erdos_601.variants.erdos_hajnal_milner_1970.lean`, PR 5299 by
  @TheWaler).
* `H2` is the conjecture for the remaining limit ordinals `α ≥ ω₁ ^ (ω + 2)`, the open part
  (its first case is the sibling row `Erdos601.erdos_601.variants.omega_1_omega_plus_2`).
  Larson (1990) proved it under Martin's axiom only for `α < 2 ^ ℵ₀`.
-/

namespace OMA.R_Erdos601_erdos_601_variants_universal_R2

open Cardinal Ordinal

/-- The Erdős–Hajnal–Milner theorem: limit ordinals below `ω₁ ^ (ω + 2)`. -/
def H1 : Prop :=
  ∀ α : Ordinal.{0},
    Order.IsSuccLimit α →
    α < Ordinal.omega 1 ^ (Ordinal.omega0 + 2) →
    Erdos601.HasPathOrIndepSetOfType α

/-- The open part: limit ordinals at least `ω₁ ^ (ω + 2)`. -/
def H2 : Prop :=
  ∀ α : Ordinal.{0},
    Order.IsSuccLimit α →
    Ordinal.omega 1 ^ (Ordinal.omega0 + 2) ≤ α →
    Erdos601.HasPathOrIndepSetOfType α

theorem main : H1 → H2 → type_of% @Erdos601.erdos_601.variants.universal := by
  intro h1 h2 α hα
  rcases lt_or_ge α (Ordinal.omega 1 ^ (Ordinal.omega0 + 2)) with h | h
  · exact h1 α hα h
  · exact h2 α hα h

end OMA.R_Erdos601_erdos_601_variants_universal_R2
