import Mathlib

/-!
# Completeness of the field of fractions of a ring of formal power series

Source: https://mathoverflow.net/questions/350404
Credit: @Andyi955

Let `k` be a field, `k[[X, Y]] := MvPowerSeries (Fin 2) k` be the ring of formal power series in
two indeterminates over `k`, and `k((X, Y)) := FractionRing (MvPowerSeries (Fin 2) k)` be its field
of fractions. For a nonzero `F : k[[X, Y]]`, `v(F) := F.order.toNat` is the least total degree of a
monomial appearing in `F`, extended to `k((X, Y))` by `v(F / G) = v(F) - v(G)` and `v(0) = ⊤`.
The valuation `v` induces the non-Archimedean absolute value `|x| = 2 ^ (-v(x))`, under which a
sequence `(s_n)` is Cauchy (resp. converges to `L`) if and only if `v(s_m - s_n) → ⊤` as
`m, n → ∞` (resp. `v(s_n - L) → ⊤` as `n → ∞`). The question asks whether `k((X, Y))` is complete
with respect to this valuation / absolute value.
-/

namespace OMA.S_mo_350404

/-- The total-degree order valuation `v(F / G) = order(F) - order(G)` on the field of fractions
`k((X, Y)) := FractionRing (MvPowerSeries (Fin 2) k)`, taking value `⊤` at `0`. -/
noncomputable def fracVal {k : Type*} [Field k]
    (x : FractionRing (MvPowerSeries (Fin 2) k)) : WithTop ℤ := by
  classical
  exact Localization.liftOn x
    (fun (F : MvPowerSeries (Fin 2) k) (G : nonZeroDivisors (MvPowerSeries (Fin 2) k)) =>
      if F = 0 then (⊤ : WithTop ℤ)
      else ((((F.order.toNat : ℤ) - (G.1.order.toNat : ℤ)) : ℤ) : WithTop ℤ))
    (by
      intro F₁ F₂ G₁ G₂ h
      have hmul : F₁ * G₂.1 = F₂ * G₁.1 := by
        obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
        have hc' : c.1 * (F₁ * G₂.1) = c.1 * (F₂ * G₁.1) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hc
        exact mul_left_cancel₀ (nonZeroDivisors.ne_zero c.2) hc'
      have hG₁ : G₁.1 ≠ 0 := nonZeroDivisors.ne_zero G₁.2
      have hG₂ : G₂.1 ≠ 0 := nonZeroDivisors.ne_zero G₂.2
      by_cases hF₁ : F₁ = 0
      · have hF₂ : F₂ = 0 := by
          have : F₂ * G₁.1 = 0 := by simpa [hF₁] using hmul.symm
          exact (mul_eq_zero.mp this).resolve_right hG₁
        simp [hF₁, hF₂]
      · have hF₂ : F₂ ≠ 0 := by
          intro h0
          have : F₁ * G₂.1 = 0 := by simpa [h0] using hmul
          exact hF₁ ((mul_eq_zero.mp this).resolve_right hG₂)
        simp only [hF₁, hF₂, ↓reduceIte, WithTop.coe_eq_coe]
        have hord : F₁.order + G₂.1.order = F₂.order + G₁.1.order := by
          rw [← MvPowerSeries.order_mul, ← MvPowerSeries.order_mul, hmul]
        have h1 : (F₁.order.toNat : ℕ∞) = F₁.order :=
          (MvPowerSeries.ne_zero_iff_order_finite).mp hF₁
        have h2 : (F₂.order.toNat : ℕ∞) = F₂.order :=
          (MvPowerSeries.ne_zero_iff_order_finite).mp hF₂
        have h3 : (G₁.1.order.toNat : ℕ∞) = G₁.1.order :=
          (MvPowerSeries.ne_zero_iff_order_finite).mp hG₁
        have h4 : (G₂.1.order.toNat : ℕ∞) = G₂.1.order :=
          (MvPowerSeries.ne_zero_iff_order_finite).mp hG₂
        rw [← h1, ← h2, ← h3, ← h4, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj] at hord
        omega)

/-- A sequence in `k((X, Y))` is Cauchy with respect to the total-degree order valuation `fracVal`
(equivalently, with respect to the induced absolute value `|x| = 2 ^ (-v(x))`). -/
def IsValCauchy {k : Type*} [Field k]
    (s : ℕ → FractionRing (MvPowerSeries (Fin 2) k)) : Prop :=
  ∀ M : ℤ, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → (M : WithTop ℤ) ≤ fracVal (s m - s n)

/-- A sequence in `k((X, Y))` converges to `L` with respect to the total-degree order valuation
`fracVal` (equivalently, with respect to the induced absolute value `|x| = 2 ^ (-v(x))`). -/
def ValTendsto {k : Type*} [Field k]
    (s : ℕ → FractionRing (MvPowerSeries (Fin 2) k))
    (L : FractionRing (MvPowerSeries (Fin 2) k)) : Prop :=
  ∀ M : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (M : WithTop ℤ) ≤ fracVal (s n - L)

/-- For every field `k`, is the field of fractions `k((X, Y))` of `k[[X, Y]]` complete with respect
to the total-degree order valuation `v(F / G) = order(F) - order(G)`? -/
theorem main :
    ∀ (k : Type) [Field k],
      ∀ s : ℕ → FractionRing (MvPowerSeries (Fin 2) k),
        IsValCauchy s → ∃ L, ValTendsto s L := by
  sorry

end OMA.S_mo_350404
