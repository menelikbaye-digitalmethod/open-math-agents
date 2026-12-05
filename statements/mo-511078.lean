import Mathlib

/-! # Questions on the proof of Proposition 2.1(i) in the "Cheap Nonstandard Analysis" framework
Source: https://mathoverflow.net/questions/511078 -/

namespace OMA.S_mo_511078

open Filter

/-- A representative on the (possibly restricted) index sequence belongs to the
variable set if it belongs to the coordinate sets eventually. -/
def IsMember {α : Type*} (E : ℕ → Set α) (s : ℕ → ℕ) (x : ℕ → α) : Prop :=
  ∀ᶠ k in atTop, x k ∈ E (s k)

def PointwiseBounded {α : Type*} (E : ℕ → Set α) (f : ℕ → α → ℂ)
    (s : ℕ → ℕ) : Prop :=
  ∀ x : ℕ → α, IsMember E s x → ∃ C : ℝ, ∀ᶠ k in atTop, ‖f (s k) (x k)‖ ≤ C

def UniformlyBounded {α : Type*} (E : ℕ → Set α) (f : ℕ → α → ℂ)
    (s : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop, ∀ a ∈ E (s k), ‖f (s k) a‖ ≤ C

/-- Restriction gives the appropriate variable membership. A restricted member can
be extended (at least eventually on the subsequence) precisely when the original
coordinate sets are eventually nonempty. The pointwise hypothesis on the full
sequence gives the proposition's conclusion on some subsequence, and gives the
conclusion on the full sequence when such extension is possible. If the pointwise
hypothesis is required on every subsequence, no subsequence is needed in the
conclusion. Without either qualification, the full-sequence conclusion can fail. -/
theorem main :
    (∀ {α : Type} (E : ℕ → Set α) (f : ℕ → α → ℂ),
      (∀ (s : ℕ → ℕ) (y : ℕ → α), StrictMono s → IsMember E s y →
        ((∃ x : ℕ → α, IsMember E id x ∧ ∀ᶠ k in atTop, x (s k) = y k) ↔
          ∀ᶠ n in atTop, (E n).Nonempty)) ∧
      (PointwiseBounded E f id → ∃ s : ℕ → ℕ, StrictMono s ∧ UniformlyBounded E f s) ∧
      ((∀ᶠ n in atTop, (E n).Nonempty) →
        PointwiseBounded E f id → UniformlyBounded E f id) ∧
      ((∀ s : ℕ → ℕ, StrictMono s → PointwiseBounded E f s) ↔ UniformlyBounded E f id)) ∧
    (∃ (E : ℕ → Set Unit) (f : ℕ → Unit → ℂ),
      PointwiseBounded E f id ∧ ¬UniformlyBounded E f id) := by
  sorry

end OMA.S_mo_511078
