import OMAReductions.R_CongruentNumber_Tunnell_odd_R2
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

/-!
# Reduction `R2` of `CongruentNumber.Tunnell_odd.R2.H1`

Reduces the odd squarefree `n ≡ 1, 3 (mod 8)` Coates–Wiles hypothesis of `Tunnell_odd.R2` to:
1. `H1`: **Mordell–Weil Theorem** (`Module.Finite ℤ E_n(ℚ)`).
2. `H2`: **Modularity of `E_n`** via a weight-2 cusp form `f : CuspForm (Gamma0 N) 2` matching
   `E_n.LFunction` for `m ≥ 1`.
3. `H3`: **Coates–Wiles theorem on `ModularForm.L`** when `1 ≤ Module.finrank ℤ E_n(ℚ)`.

Unconditionally proved inside this file:
- `one_le_finrank_of_infinite_order`: a finitely generated `ℤ`-module with an infinite-order
  element has `1 ≤ Module.finrank ℤ G`.
- `cuspForm_analytic_and_LSeries`: constructs `ModularForm.L` as an analytic continuation on
  `{s : ℂ | 1 / 2 < s.re}` agreeing with `WeierstrassCurve.LSeries` on `{Re s > 2}`.
-/

-- Reduction CongruentNumber.Tunnell_odd.R2.H1.R2 of step CongruentNumber.Tunnell_odd.R2.H1
-- Credit: @tanaeem-moosa

namespace OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R2

/-- **Mordell–Weil Theorem for `E_n` (`n ≡ 1, 3 mod 8`)**:
the group of rational points `E_n(ℚ)` is finitely generated over `ℤ`. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    Module.Finite ℤ (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point

/-- **Modularity of `E_n` (`n ≡ 1, 3 mod 8`) via weight-2 cusp forms**:
there exist a level `N ≠ 0` and a cusp form `f : CuspForm (Gamma0 N) 2` whose
`q`-expansion coefficients match `E_n.LFunction m` for `1 ≤ m`. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    ∃ (N : ℕ) (_ : NeZero N)
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      ∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)

/-- **Coates–Wiles theorem on modular `L`-functions of positive-rank `E_n`**:
if `1 ≤ Module.finrank ℤ E_n(ℚ)`, then `ModularForm.L _ f 1 = 0` for any weight-2 cusp form
`f` matching `E_n.LFunction`. -/
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → Odd n → (n % 8 = 1 ∨ n % 8 = 3) →
    1 ≤ Module.finrank ℤ (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point →
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
      (∀ m : ℕ, 1 ≤ m →
        (UpperHalfPlane.qExpansion 1 f).coeff m =
          (((⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).LFunction m : ℤ) : ℂ)) →
      ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = 0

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

lemma cuspForm_analytic_and_LSeries {N : ℕ} [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (W : WeierstrassCurve ℚ)
    (hcoeff : ∀ m : ℕ, 1 ≤ m → (UpperHalfPlane.qExpansion 1 f).coeff m = (W.LFunction m : ℂ)) :
    let L : ℂ → ℂ := ModularForm.L (by decide : (0 : ℤ) < 2) f
    AnalyticOnNhd ℂ L {s : ℂ | (1 / 2 : ℝ) < s.re} ∧ ∀ s : ℂ, 2 < s.re → L s = W.LSeries s := by
  have hk : (0 : ℤ) < 2 := by decide
  refine ⟨fun s _ => (CuspForm.differentiable_L hk f).analyticAt s, ?_⟩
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

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_R2.H1 := by
  intro hmw hmod hcw n hsqf hodd hmod8 W ⟨P, hP⟩
  have : Module.Finite ℤ (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point :=
    hmw n hsqf hodd hmod8
  have hrank : 1 ≤ Module.finrank ℤ
      (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine.Point :=
    one_le_finrank_of_infinite_order _ P hP
  obtain ⟨N, _, f, hcoeff⟩ := hmod n hsqf hodd hmod8
  obtain ⟨han, hLser⟩ := cuspForm_analytic_and_LSeries f W hcoeff
  exact ⟨ModularForm.L (by decide : (0 : ℤ) < 2) f, han, hLser,
    hcw n hsqf hodd hmod8 hrank N f hcoeff⟩

end OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R2
