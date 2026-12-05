import Mathlib

/-!
# Can an infinite abelian $p$-group be tall and thin?

Source: https://mathoverflow.net/questions/376901
Credit: @huddster2000

First question of the post: does there exist an abelian `p`-group `A` with countable Ulm
invariants and uncountable height? There are no answers; this statement records the
affirmative claim, for every prime `p`.

Conventions, as in the post:
* `p^0 A = A`, `p^(α+1) A = p (p^α A)`, and `p^λ A = ⋂_{α<λ} p^α A` for limit `λ`. A family
  `F : Ordinal → AddSubgroup A` satisfying these three equations (`IsPPowerFiltration`) is unique,
  so it is quantified existentially.
* The height is the least `ρ` with `p^ρ A` divisible; it is uncountable exactly when `p^α A` is not
  divisible for every `α < ω₁`.
* The `α`-th Ulm invariant is `dim_{𝔽_p} (p^α A)[p] / (p^(α+1) A)[p]`, where `[p]` is the kernel of
  multiplication by `p`. This dimension is countable exactly when some countable subset of
  `(p^α A)[p]` meets every coset of `(p^(α+1) A)[p]` (`UlmCountable`). Invariants with `α` beyond the
  height are zero, so asking this for every `α` is the same as asking it for `α` below the height.
-/

namespace OMA.S_mo_376901

/-- `F α = p^α A` for every ordinal `α`. -/
def IsPPowerFiltration {A : Type} [AddCommGroup A] (p : ℕ) (F : Ordinal.{0} → AddSubgroup A) :
    Prop :=
  (F 0 = ⊤) ∧
  (∀ α : Ordinal.{0}, ∀ x : A, x ∈ F (Order.succ α) ↔ ∃ y ∈ F α, x = p • y) ∧
  (∀ l : Ordinal.{0}, Order.IsSuccLimit l → ∀ x : A, x ∈ F l ↔ ∀ β < l, x ∈ F β)

/-- The subgroup `H` is divisible. -/
def IsDivisibleSubgroup {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x ∈ H, ∃ y ∈ H, x = n • y

/-- The `α`-th Ulm invariant of the filtration `F` is countable. -/
def UlmCountable {A : Type} [AddCommGroup A] (p : ℕ) (F : Ordinal.{0} → AddSubgroup A)
    (α : Ordinal.{0}) : Prop :=
  ∃ S : Set A, S.Countable ∧ (∀ s ∈ S, s ∈ F α ∧ p • s = 0) ∧
    ∀ x ∈ F α, p • x = 0 → ∃ s ∈ S, x - s ∈ F (Order.succ α)

theorem main : ∀ p : ℕ, p.Prime →
    ∃ (A : Type) (_ : AddCommGroup A) (F : Ordinal.{0} → AddSubgroup A),
      (∀ x : A, ∃ k : ℕ, p ^ k • x = 0) ∧
      IsPPowerFiltration p F ∧
      (∀ α : Ordinal.{0}, UlmCountable p F α) ∧
      ∀ α < (Cardinal.aleph 1).ord, ¬ IsDivisibleSubgroup (F α) := by
  sorry

end OMA.S_mo_376901
