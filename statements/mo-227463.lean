import Mathlib

/-! MathOverflow 227463 asks for conditions on a binary mask B which guarantee
full column rank of stacked masked copies of X in general position.
A linear combination of the mask columns can isolate a small part of any
candidate dependence. General position of X refers to its N-column minors. -/
namespace OMA.S_mo_227463

def kernelVector {I : Type} {T : ℕ} (X : I → Fin T → ℝ) (c : Fin T → ℝ) : Prop :=
  ∀ i, ∑ t, X i t * c t = 0

def fullRank {I : Type} {T : ℕ} (X : I → Fin T → ℝ) : Prop :=
  ∀ c, kernelVector X c → ∀ t, c t = 0

def generalPosition {N T : ℕ} (X : Fin N → Fin T → ℝ) : Prop :=
  ∀ U : Finset (Fin T), U.card = N → ∀ c : Fin T → ℝ,
    (∀ t, t ∉ U → c t = 0) → kernelVector X c → ∀ t, c t = 0

def stack {N M T : ℕ} (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ)
    (p : Fin M × Fin N) (t : Fin T) : ℝ :=
  if B t p.1 then X p.2 t else 0

def maskValue {M T : ℕ} (B : Fin T → Fin M → Bool) (v : Fin M → ℝ) (t : Fin T) : ℝ :=
  ∑ j, if B t j then v j else 0

/-- On each nonempty set S, some combination of the mask columns is nonzero
somewhere on S and vanishes throughout S outside a set of N indices. -/
def separates {M T : ℕ} (B : Fin T → Fin M → Bool) (N : ℕ) : Prop :=
  ∀ S : Finset (Fin T), S.Nonempty →
    ∃ (v : Fin M → ℝ) (U : Finset (Fin T)), U.card = N ∧
    (∃ t ∈ S, maskValue B v t ≠ 0) ∧
    ∀ t ∈ S, t ∉ U → maskValue B v t = 0

/-- The first clause gives a B-only sufficient condition. The second shows
that for a fixed, otherwise unspecified X, B alone cannot determine the rank. -/
theorem main :
    (∀ (N M T : ℕ) (B : Fin T → Fin M → Bool) (X : Fin N → Fin T → ℝ),
      max M N < T → T < M*N → generalPosition X → separates B N → fullRank (stack B X)) ∧
    (∃ (N M T : ℕ) (B : Fin T → Fin M → Bool) (X Y : Fin N → Fin T → ℝ),
      max M N < T ∧ T < M*N ∧ generalPosition X ∧ generalPosition Y ∧
      fullRank (stack B X) ∧ ¬ fullRank (stack B Y)) := by sorry

end OMA.S_mo_227463

