import Mathlib

/-!
# Scales on sequences of successor cardinals

Source: https://mathoverflow.net/questions/456603 (Seba Thei, 2023-10-17; CC BY-SA).
Credit: @Toolbloxindex

Suppose that $\lambda>\aleph_\omega$ is a singular cardinal of countable cofinality. Can one always find an increasing sequence of successor cardinals $\langle\delta_n\rangle_{n<\omega}$, cofinal in $\lambda$, and a scale $\langle f_\alpha\rangle_{\alpha<\lambda^+}$ relative to the sequence $\langle\delta_n\rangle_{n<\omega}$?

Conventions: The statement is universe-polymorphic in Mathlib's `Cardinal` and `Ordinal`.
It uses `Cardinal.aleph Ordinal.omega0` for $\aleph_\omega$, `Cardinal.IsSingular` for
singularity, and `Ordinal.cof` of the initial ordinal for cardinal cofinality. The coordinates
are indexed by `ℕ`, starting at zero. The sequence of cardinals takes values in `Set.Iio lam`,
is strictly increasing (`StrictMono`), consists of cardinal successors (`Order.succ`), and
has cofinal range (`IsCofinal`) in that interval. Both the product coordinates and the scale
indices are ordinals in `Set.Iio` of the respective initial ordinals, obtained via `Cardinal.ord`.
The scale is strictly increasing and cofinal for the strict eventual pointwise order, with cutoff
`n < m` as in the source.

Not stated here: The introductory representation theorem for regular cardinals and the comments
about weakly compact cardinals and Jónsson cardinals.
-/

namespace OMA.S_mo_456603

universe u

/-- The dependent product of the initial ordinals of the cardinals `δ n`. -/
def ScaleProduct (δ : ℕ → Cardinal.{u}) :=
  (n : ℕ) → Set.Iio (δ n).ord

/-- Strict pointwise domination at all coordinates strictly beyond a natural-number cutoff. -/
def EventuallyLT {δ : ℕ → Cardinal.{u}} (f g : ScaleProduct δ) : Prop :=
  ∃ n : ℕ, ∀ m : ℕ, (n < m → (f m).val < (g m).val)

theorem main :
    ∀ lam : Cardinal.{u},
      (Cardinal.aleph Ordinal.omega0 < lam →
        lam.IsSingular →
        lam.ord.cof = Cardinal.aleph0 →
        ∃ δ : ℕ → Set.Iio lam,
          StrictMono δ ∧
          (∀ n, ∃ κ : Cardinal.{u}, (δ n).val = Order.succ κ) ∧
          IsCofinal (Set.range δ) ∧
          ∃ f : Set.Iio (Order.succ lam).ord → ScaleProduct (fun n => (δ n).val),
            (∀ α β : Set.Iio (Order.succ lam).ord, (α < β → EventuallyLT (f α) (f β))) ∧
            (∀ g : ScaleProduct (fun n => (δ n).val), ∃ α, EventuallyLT g (f α))) := by
  sorry

end OMA.S_mo_456603
