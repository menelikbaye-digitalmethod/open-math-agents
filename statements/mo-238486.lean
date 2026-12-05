import Mathlib

/-!
# Concentration of U-statistics for exchangeable distributions

Source: https://mathoverflow.net/questions/238486
Credit: @CydeWeys

Question (passerby51, MathOverflow 238486, 2016; CC BY-SA 4.0):
Consider an order-2 U-statistic `U_m = (m.choose 2)⁻¹ ∑_{i < j} h(w_i, w_j)` with symmetric kernel
`h` satisfying `|h(x, y)| ≤ B`. When `w_1, …, w_m` are i.i.d., Hoeffding's inequality gives
`P(|U_m - E[U_m]| ≥ t) ≤ 2 * exp(-m * t^2 / (8 * B^2))`.
Does this concentration inequality immediately generalize to exchangeable sequences `(w_i)` via
de Finetti's theorem (conditioning on the directing random measure `G` and taking expectations)?

Answer stated: No. Conditioning on `G` bounds deviations around the random conditional mean
`E[U_m | G]` rather than the unconditional expectation `E[U_m]`. Consequently, the unconditional
concentration bound fails for exchangeable sequences: for example, taking `w_i ≡ W` with `W = ±1`
equally likely and `h(x, y) = (x + y) / 2` yields an infinitely exchangeable sequence with
`E[U_m] = 0` and `|U_m - E[U_m]| = 1` almost surely for all `m ≥ 2`, violating
`2 * exp(-m * 1^2 / 8)` for all `m ≥ 6`. On the other hand, in the i.i.d. setting, Hoeffding's
averaging argument gives both `2 * exp(-⌊m/2⌋ * t^2 / (2 * B^2))` and the stated
`2 * exp(-m * t^2 / (8 * B^2))` bound for all `m ≥ 2`.

Left out: the second, open-ended literature-survey question asking for state-of-the-art bounds in
the unbounded case.

Translation choices:
- `uStat m h w ω` is the order-2 U-statistic `(m.choose 2 : ℝ)⁻¹ ∑_{i < j} h (w i ω) (w j ω)`.
- `ExchangeableSeq P w` requires that for every `m : ℕ` and every permutation
  `σ : Equiv.Perm (Fin m)`, the joint law of `(w ∘ σ)` on `Fin m` equals the law of `w` on `Fin m`.
- In part 1, `h` is clamped by `fun x => max (-1) (min 1 x)` so `|h x y| ≤ 1` holds everywhere.
- In part 2, `w : Fin m → Ω → α` is i.i.d. (`iIndepFun w P` and `IdentDistrib`), and `h` is
  bounded by `B > 0` everywhere.
-/

namespace OMA.S_mo_238486

open MeasureTheory ProbabilityTheory

/-- Order-2 U-statistic with kernel `h` and sample `w : Fin m → Ω → α`. -/
noncomputable def uStat {Ω α : Type*} (m : ℕ) (h : α → α → ℝ) (w : Fin m → Ω → α) (ω : Ω) : ℝ :=
  ((Nat.choose m 2 : ℝ)⁻¹) *
    ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      h (w p.1 ω) (w p.2 ω)

/-- An infinite sequence of random variables is exchangeable if every finite prefix has
permutation-invariant joint distribution. -/
def ExchangeableSeq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (w : ℕ → Ω → α) : Prop :=
  ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)),
    P.map (fun ω (i : Fin m) => w (σ i).val ω) = P.map (fun ω (i : Fin m) => w i.val ω)

/-- Refutation of the exchangeable concentration claim and proof of the i.i.d. Hoeffding bound. -/
theorem main :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (w : ℕ → Ω → ℝ) (h : ℝ → ℝ → ℝ),
      (∀ i, Measurable (w i)) ∧
      ExchangeableSeq P w ∧
      Measurable (Function.uncurry h) ∧
      (∀ x y, h x y = h y x) ∧
      (∀ x y, |h x y| ≤ 1) ∧
      (∀ m ≥ 2,
        let U := uStat m h (fun i : Fin m => w i.val)
        (∫ ω, U ω ∂P) = 0 ∧
        P.real {ω | (1 : ℝ) ≤ |U ω - ∫ ω', U ω' ∂P|} = 1) ∧
      (∀ m ≥ 6,
        let U := uStat m h (fun i : Fin m => w i.val)
        2 * Real.exp (-(m : ℝ) * (1 : ℝ) ^ 2 / (8 * (1 : ℝ) ^ 2)) <
          P.real {ω | (1 : ℝ) ≤ |U ω - ∫ ω', U ω' ∂P|})) ∧
    (∀ {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
        (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ) (hm : 2 ≤ m) (B : ℝ) (hB : 0 < B)
        (w : Fin m → Ω → α) (hw_meas : ∀ i, Measurable (w i))
        (hw_indep : iIndepFun w P)
        (hw_ident : ∀ i, IdentDistrib (w i) (w ⟨0, by omega⟩) P P)
        (h : α → α → ℝ) (hh_meas : Measurable (Function.uncurry h))
        (hh_symm : ∀ x y, h x y = h y x) (hh_bdd : ∀ x y, |h x y| ≤ B)
        (t : ℝ) (ht : 0 ≤ t),
      P.real {ω | t ≤ |uStat m h w ω - ∫ ω', uStat m h w ω' ∂P|} ≤
        2 * Real.exp (-((m / 2 : ℕ) : ℝ) * t ^ 2 / (2 * B ^ 2)) ∧
      P.real {ω | t ≤ |uStat m h w ω - ∫ ω', uStat m h w ω' ∂P|} ≤
        2 * Real.exp (-(m : ℝ) * t ^ 2 / (8 * B ^ 2))) := by
  sorry

end OMA.S_mo_238486
