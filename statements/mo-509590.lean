import Mathlib
/-! # Is this controlled invariance problem with unspecified dynamics well-posed?
https://mathoverflow.net/questions/509590

The question is whether invariance can be decided from the constraint set,
transaction flow, parameters, and one-dimensional feedback alone when the
state dynamics `F` are left unspecified.  The theorem below gives a fixed
closed constraint set and fixed data for which no such `F`-independent
criterion exists.
-/
namespace OMA.S_mo_509590
open Set

def Viable (KS KM : Set ℝ) (T : ℝ × ℝ → ℝ) (ied : ℝ → ℝ) (a b : ℝ)
    (phi : ℝ → ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ s ∈ KS, ∀ m ∈ KM, ∃ S M : ℝ → ℝ,
    S 0 = s ∧ M 0 = m ∧ ∀ t ∈ Ici (0 : ℝ), S t ∈ KS ∧ M t ∈ KM ∧
    HasDerivWithinAt S (F (S t, M t)) (Ici 0) t ∧
    HasDerivWithinAt M (phi (ied (S t)) - a * M t - b * T (S t, M t)) (Ici 0) t

theorem main : ∀ lo hi a b : ℝ, a ∈ Icc lo hi → b ∈ Icc lo hi →
    ∀ ied : ℝ → ℝ, Continuous ied →
    ¬ ∃ criterion : Prop, ∀ F : ℝ × ℝ → ℝ, LocallyLipschitz F →
      (Viable (Icc (0 : ℝ) 2) ({0} : Set ℝ) (fun _ => 0) ied a b
        (fun _ => 0) F ↔ criterion) := by sorry
end OMA.S_mo_509590
