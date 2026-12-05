import OMAReductions.R_CongruentNumber_Tunnell_odd_R1
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

/-!
# Reduction `R2` of `CongruentNumber.Tunnell_odd.R1.H2`

Reduces the Coates–Wiles implication for the congruent-number elliptic curve
`E_n : y² = x³ - n² x` (infinite-order point implies `L 1 = 0` for any entire continuation `L`)
to three clean modular/arithmetic theorems:
1. `H1`: **Mordell–Weil theorem** (`Module.Finite ℤ E_n(ℚ)`).
2. `H2`: **Modularity of `E_n`** via a weight-2 cusp form `f : CuspForm (Gamma0 N) 2` matching
   `E_n.LFunction` for `m ≥ 1`.
3. `H3`: **Coates–Wiles theorem for `ModularForm.L`** when `1 ≤ Module.finrank ℤ E_n(ℚ)`.

Unconditionally proved inside this file:
- `entire_eq_of_eq_on_re_gt_two`: any two entire functions agreeing on `{Re s > 2}` agree
  everywhere on `ℂ` (by the Identity Theorem `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`).
- `one_le_finrank_of_infinite_order`: a finitely generated `ℤ`-module with an infinite-order
  element has `1 ≤ Module.finrank ℤ G`.
- `cuspForm_differentiable_and_LSeries`: constructs `ModularForm.L` as an entire continuation
  agreeing with `WeierstrassCurve.LSeries` on `{Re s > 2}`.
-/

-- Reduction CongruentNumber.Tunnell_odd.R1.H2.R2 of step CongruentNumber.Tunnell_odd.R1.H2
-- Credit: @tanaeem-moosa

namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R2

/-- **Mordell–Weil Theorem for `E_n`**:
for every `n ≠ 0`, the group of rational points `E_n(ℚ)` is finitely generated over `ℤ`. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≠ 0 →
    Module.Finite ℤ (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point

/-- **Modularity of `E_n` via weight-2 cusp forms**:
for every `n ≠ 0`, there exist a level `N ≠ 0` and a cusp form
`f : CuspForm (CongruenceSubgroup.Gamma0 N) 2` whose `q`-expansion coefficients match
`E_n.LFunction m` for `1 ≤ m`. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ≠ 0 →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      ∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)

/-- **Coates–Wiles theorem on modular `L`-functions of positive-rank `E_n`**:
if `1 ≤ Module.finrank ℤ E_n(ℚ)`, then `ModularForm.L _ f 1 = 0` for any weight-2 cusp form
`f` matching `E_n.LFunction`. -/
def H3 : Prop :=
  ∀ (n : ℕ), n ≠ 0 →
    1 ≤ Module.finrank ℤ (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point →
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      (∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)) →
      ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0

lemma entire_eq_of_eq_on_re_gt_two {L₁ L₂ : ℂ → ℂ}
    (hL₁ : Differentiable ℂ L₁) (hL₂ : Differentiable ℂ L₂)
    (heq : ∀ s : ℂ, 2 < s.re → L₁ s = L₂ s) :
    ∀ s : ℂ, L₁ s = L₂ s := by
  have h1 : AnalyticOnNhd ℂ L₁ Set.univ :=
    (hL₁.differentiableOn).analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ L₂ Set.univ :=
    (hL₂.differentiableOn).analyticOnNhd isOpen_univ
  have hopen : IsOpen {s : ℂ | (2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hev : L₁ =ᶠ[nhds (3 : ℂ)] L₂ :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds (by norm_num)) fun s hs => heq s hs
  intro s
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ
    (Set.mem_univ (3 : ℂ)) hev (Set.mem_univ s)

lemma one_le_finrank_of_infinite_order (G : Type) [AddCommGroup G] [Module.Finite ℤ G]
    (P : G) (hP : ∀ m : ℕ, 0 < m → m • P ≠ 0) :
    1 ≤ Module.finrank ℤ G := by
  let v : Unit → G := fun _ => P
  have hv : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, v] at hg
    cases i
    by_contra hc
    rcases lt_or_gt_of_ne hc with hcneg | hcpos
    · let m : ℕ := (-g PUnit.unit).toNat
      have hm : 0 < m := by omega
      have hcm : -(m : ℤ) = g PUnit.unit := by dsimp [m]; omega
      rw [← hcm, neg_smul, neg_eq_zero, Nat.cast_smul_eq_nsmul] at hg
      exact hP m hm hg
    · let m : ℕ := (g PUnit.unit).toNat
      have hm : 0 < m := by omega
      have hcm : (m : ℤ) = g PUnit.unit := by dsimp [m]; omega
      rw [← hcm, Nat.cast_smul_eq_nsmul] at hg
      exact hP m hm hg
  have hcard : (1 : Cardinal) ≤ Module.rank ℤ G := by
    simpa using hv.cardinal_le_rank
  have hrank : (Module.finrank ℤ G : Cardinal) = Module.rank ℤ G :=
    Module.finrank_eq_rank ℤ G
  rw [← hrank] at hcard
  exact_mod_cast hcard

lemma cuspForm_differentiable_and_LSeries {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (W : WeierstrassCurve ℚ)
    (hcoeff : ∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = (W.LFunction m : ℂ)) :
    let L : ℂ → ℂ := ModularForm.L (by decide : (0 : ℤ) < 2) f
    Differentiable ℂ L ∧ ∀ s : ℂ, 2 < s.re → L s = W.LSeries s := by
  have hk : (0 : ℤ) < 2 := by decide
  refine ⟨CuspForm.differentiable_L hk f, ?_⟩
  intro s hs
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; exact hs
  have hsum := CuspForm.hasSum_L (hk := hk) f hs'
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at hsum
  have h1 : ((1 : ℝ) : ℂ) ^ (-s) = 1 := by
    rw [Complex.ofReal_one, Complex.one_cpow]
  rw [h1, one_mul] at hsum
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    norm_num at hs
  have htsum : (∑' m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m / (m : ℂ) ^ s) =
      ModularForm.L hk f s := hsum.tsum_eq
  rw [← htsum]
  change (∑' m : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff m / (m : ℂ) ^ s) =
    ∑' m : ℕ, LSeries.term ((↑) ∘ W.LFunction) s m
  refine tsum_congr fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [LSeries.term_def, Complex.zero_cpow hs_ne]
  · rw [LSeries.term_def, if_neg hm.ne', hcoeff m hm]
    rfl

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R1.H2 := by
  intro hmw hmod hcw n hn L hL hLser ⟨P, hP⟩
  have : Module.Finite ℤ (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point :=
    hmw n hn
  have hrank : 1 ≤ Module.finrank ℤ
      (⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩ : WeierstrassCurve ℚ).toAffine.Point :=
    one_le_finrank_of_infinite_order _ P hP
  obtain ⟨N, _, f, hcoeff⟩ := hmod n hn
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -((n : ℚ) ^ 2), 0⟩
  obtain ⟨hdiff_f, hLser_f⟩ := cuspForm_differentiable_and_LSeries f W hcoeff
  have heq : ∀ s : ℂ, 2 < s.re → L s = ModularForm.L (by decide : (0 : ℤ) < 2) f s := by
    intro s hs
    rw [hLser s hs, hLser_f s hs]
  have hL1 : L 1 = ModularForm.L (by decide : (0 : ℤ) < 2) f 1 :=
    entire_eq_of_eq_on_re_gt_two hL hdiff_f heq 1
  rw [hL1]
  exact hcw n hn hrank N f hcoeff

end OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R2
