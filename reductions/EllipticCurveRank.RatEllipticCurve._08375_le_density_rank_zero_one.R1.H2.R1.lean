import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Reduction of `EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2`

Separates Mordell–Weil finite generation (`H1`) from 5-Selmer rank bounds and Bhargava–Shankar
Theorems 1 & 6 (`H2`).

Inside this file we prove unconditionally:
1. `finite_quot_five_of_finite`: for any finitely generated `ℤ`-module `G`, the quotient
   `G ⧸ 5G` is finite.
2. `five_pow_finrank_le_card_quot`: for any finitely generated `ℤ`-module `G`,
   `5 ^ Module.finrank ℤ G ≤ Nat.card (G ⧸ 5G)` (via the torsion-free quotient `G ⧸ G_tors`,
   freeness of finitely generated torsion-free modules over the PID `ℤ`, and reduction mod `5`).
3. `odd_filter_card_of_subfamily`: transferring density `≥ 0.5501 - ε` and subfamily odd density
   `≥ 0.5 - ε` (at `ε = 1 / 200000`) to global odd density `≥ 0.27504`.
-/

-- Reduction EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R1 of step EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2
-- Credit: @tanaeem-moosa

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Finset Filter
open scoped BigOperators

lemma finite_quot_five_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let Q := G ⧸ N
  have h5 : ∀ y : Q, (5 : ℤ) • y = 0 := by
    intro y
    obtain ⟨g, rfl⟩ := N.mkQ_surjective y
    rw [← N.mkQ.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨g, rfl⟩
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ Q)
  let f : (s → Fin 5) → Q := fun c => ∑ x : s, (c x : ℤ) • x.1
  refine Finite.of_surjective f ?_
  intro y
  have hy : y ∈ Submodule.span ℤ (s : Set Q) := by rw [hs]; trivial
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hy
  let c : s → Fin 5 := fun x => ⟨(g x.1 % 5).toNat, by omega⟩
  refine ⟨c, ?_⟩
  dsimp [f]
  have hterm : ∀ x : s, (c x : ℤ) • x.1 = g x.1 • x.1 := by
    intro x
    have hrem : (c x : ℤ) = g x.1 % 5 := by
      change (((g x.1 % 5).toNat : ℕ) : ℤ) = g x.1 % 5
      omega
    have hdiv : g x.1 = 5 * (g x.1 / 5) + g x.1 % 5 := by omega
    calc (c x : ℤ) • x.1
        = (g x.1 % 5) • x.1 := by rw [hrem]
      _ = (5 * (g x.1 / 5) + g x.1 % 5) • x.1 := by
          rw [add_smul, mul_smul, smul_comm, h5 x.1, smul_zero, zero_add]
      _ = g x.1 • x.1 := by rw [← hdiv]
  calc ∑ x : s, (c x : ℤ) • x.1
      = ∑ x : s, g x.1 • x.1 := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ s, g x • x := Finset.sum_coe_sort s (fun x => g x • x)
    _ = y := hg

lemma five_pow_finrank_le_card_quot (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    5 ^ Module.finrank ℤ G ≤
      Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  have : Finite (G ⧸ N) := finite_quot_five_of_finite G
  let F := G ⧸ Submodule.torsion ℤ G
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 5) :=
    { toFun := fun g i => (b.equivFun ((Submodule.torsion ℤ G).mkQ g) i : ZMod 5)
      map_add' := fun g₁ g₂ => by
        ext i
        simp only [map_add, Pi.add_apply, Int.cast_add]
      map_smul' := fun c g => by
        ext i
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul,
          RingHom.id_apply] }
  have h5z : (5 : ZMod 5) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    ext i
    change (φ ((5 : ℤ) • g)) i = 0
    rw [φ.map_smul]
    simp [zsmul_eq_mul, h5z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 5) := N.liftQ φ hker
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨g, hg⟩ :=
      (Submodule.torsion ℤ G).mkQ_surjective (b.equivFun.symm (fun i => ((v i).val : ℤ)))
    refine ⟨N.mkQ g, ?_⟩
    change φ g = v
    ext i
    change (b.equivFun ((Submodule.torsion ℤ G).mkQ g) i : ZMod 5) = v i
    rw [hg, b.equivFun.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  have hcard := Nat.card_le_card_of_surjective ψ hsurj
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  rw [hr] at hcard
  exact hcard

lemma finrank_le_of_quot_five_card_le (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    {k : ℕ} (hk : Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) ≤ 5 ^ k) :
    Module.finrank ℤ G ≤ k := by
  have hpow : 5 ^ Module.finrank ℤ G ≤ 5 ^ k := (five_pow_finrank_le_card_quot G).trans hk
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 5)).mp hpow

lemma odd_filter_card_of_subfamily {α : Type*} (T F : Finset α)
    (P : α → Prop) [DecidablePred P]
    (hFT : F ⊆ T)
    (hFcard : (0.5501 - 1 / 200000 : ℝ) * (T.card : ℝ) ≤ (F.card : ℝ))
    (hPcard : (0.5 - 1 / 200000 : ℝ) * (F.card : ℝ) ≤ ((F.filter P).card : ℝ)) :
    0.27504 * (T.card : ℝ) ≤ ((T.filter P).card : ℝ) := by
  have hsub : F.filter P ⊆ T.filter P := Finset.filter_subset_filter P hFT
  have hle : ((F.filter P).card : ℝ) ≤ ((T.filter P).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hTnonneg : (0 : ℝ) ≤ T.card := Nat.cast_nonneg T.card
  have hmul : (0.5 - 1 / 200000 : ℝ) * ((0.5501 - 1 / 200000 : ℝ) * (T.card : ℝ)) ≤
      (0.5 - 1 / 200000 : ℝ) * (F.card : ℝ) :=
    mul_le_mul_of_nonneg_left hFcard (by norm_num)
  linarith

/-- **Mordell–Weil Theorem over `ℚ`**: for every rational elliptic curve `E`, its group of
rational points `E(ℚ)` is finitely generated over `ℤ`. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, Module.Finite ℤ E.toWeierstrass.Point

/-- **Weak Mordell–Weil + 5-Selmer descent + Bhargava–Shankar Theorems 1 & 6**:
there exists a 5-Selmer rank upper bound `s : RatEllipticCurve → ℕ` dominating `|E(ℚ)/5E(ℚ)|`
with asymptotic 5-moment average at most `6 + ε` and an asymptotic subfamily `F` of density at
least `0.5501 - ε` on which `Odd (s E)` has density at least `0.5 - ε`. -/
def H2 : Prop :=
  ∃ s : RatEllipticCurve → ℕ,
    (∀ E : RatEllipticCurve,
      let Q := E.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)
      Finite Q ∧ Nat.card Q ≤ 5 ^ s E) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      ∀ T : Finset RatEllipticCurve, (T : Set RatEllipticCurve) = heightLE H →
        (∑ E ∈ T, (5 : ℝ) ^ s E) ≤ (6 + ε) * (T.card : ℝ) ∧
        ∃ F ⊆ T, (0.5501 - ε) * (T.card : ℝ) ≤ (F.card : ℝ) ∧
          (0.5 - ε) * (F.card : ℝ) ≤ ((F.filter fun E ↦ Odd (s E)).card : ℝ)

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1.H2 := by
  classical
  intro hmw hsel
  obtain ⟨s, hs_dom, hs_stat⟩ := hsel
  refine ⟨s, ?_, ?_⟩
  · intro E
    have : Module.Finite ℤ E.toWeierstrass.Point := hmw E
    exact finrank_le_of_quot_five_card_le E.toWeierstrass.Point (hs_dom E).2
  · filter_upwards [hs_stat (1 / 200000) (by norm_num)] with H hdata T hT
    obtain ⟨hmean, F, hFT, hFcard, hOcard⟩ := hdata T hT
    have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg T.card
    refine ⟨?_, ?_⟩
    · linarith
    · convert odd_filter_card_of_subfamily T F (fun E ↦ Odd (s E)) hFT hFcard (by convert hOcard)

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R1
