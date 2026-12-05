import Mathlib

/-!
# Number of periodic points of subshift of finite type

Source: https://mathoverflow.net/questions/481348
Credit: @JeremyDevs

Question (MathOverflow 481348). Let `(X, σ) ⊂ ({0,1,2,3}^ℕ, σ)` be a subshift of finite type.
Let `P_n` be the set of `n`-periodic points. If `|P_n| = 2^n` for all `n ≥ 1`, then is it true
that `(X, σ)` is conjugated to a full shift of two letters?

`main` states that the answer is no.

Conventions:
* The alphabet `{0,1,2,3}` is `Fin 4`; points are one-sided sequences `ℕ → Fin 4` and `σ` is the
  left shift `shift x n = x (n + 1)`.
* A subshift of finite type is a set of sequences defined by a set of forbidden words of some
  fixed length `L`: `x ∈ X` iff no window `(x i, …, x (i + L - 1))` is forbidden (`IsSFT`).
* The `n`-periodic points are the `x ∈ X` with `σ^[n] x = x`; `|P_n|` is `Set.ncard`.
* "Conjugated to the full shift of two letters" means: there is a homeomorphism
  `h : X ≃ₜ (ℕ → Fin 2)` (product topology of discrete spaces, subspace topology on `X`) with
  `h ∘ σ = σ ∘ h`, written as `h y = shift (h x)` whenever `y = shift x` for `x, y ∈ X`.
-/

namespace OMA.S_mo_481348

/-- The one-sided left shift. -/
def shift {α : Type} (x : ℕ → α) : ℕ → α := fun n => x (n + 1)

/-- `X` is a (one-sided) subshift of finite type: it is cut out by a set of forbidden words of a
fixed length `L`. -/
def IsSFT {α : Type} (X : Set (ℕ → α)) : Prop :=
  ∃ (L : ℕ) (F : Set (Fin L → α)), X = {x | ∀ i : ℕ, (fun j : Fin L => x (i + j)) ∉ F}

/-- Having `2^n` points of period `n` for all `n ≥ 1` does not force a subshift of finite type
over four letters to be conjugate to the full two-shift. -/
theorem main : ¬ ∀ X : Set (ℕ → Fin 4), IsSFT X →
    (∀ n : ℕ, 1 ≤ n → {x ∈ X | shift^[n] x = x}.ncard = 2 ^ n) →
    ∃ h : X ≃ₜ (ℕ → Fin 2), ∀ x y : X, (y : ℕ → Fin 4) = shift (x : ℕ → Fin 4) →
      h y = shift (h x) := by
  sorry

end OMA.S_mo_481348
