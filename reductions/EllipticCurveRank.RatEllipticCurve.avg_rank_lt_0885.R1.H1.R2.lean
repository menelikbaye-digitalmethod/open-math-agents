import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Reduction `R2` of `EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H1`

Separates Mordell–Weil finite generation (`H1`) from Weak Mordell–Weil + Bhargava–Shankar
Theorem 1 on the weak Mordell–Weil quotient `E(ℚ) / 5E(ℚ)` (`H2`).

Unconditionally proved inside this file:
1. `heightLE_finite`: `RatEllipticCurve.heightLE H` is finite for every `H : ℕ`.
2. `heightLE_nonempty`: `RatEllipticCurve.heightLE H` is nonempty for all `H ≥ 27`
   (witnessed by `y² = x³ + 1`).
3. `finite_quot_five_of_finite` & `five_pow_finrank_le_card_quot`: for any finitely generated
   `ℤ`-module `G`, `5 ^ Module.finrank ℤ G ≤ Nat.card (G ⧸ 5G)`.
4. `main`: deduces the asymptotic average bound on `5 ^ E.rank` from `H1` and `H2`.
-/

-- Reduction EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H1.R2 of step EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H1
-- Credit: @tanaeem-moosa

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter
open scoped BigOperators

lemma heightLE_finite (H : ℕ) : (heightLE H).Finite := by
  let f : RatEllipticCurve → ℤ × ℤ := fun E => (E.A, E.B)
  have hinj : Function.Injective f := by
    intro E₁ E₂ h
    cases E₁
    cases E₂
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  let S : Set (ℤ × ℤ) := Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H
  have hS : S.Finite := (Set.finite_Icc (-(H : ℤ)) H).prod (Set.finite_Icc (-(H : ℤ)) H)
  have himg : (f '' heightLE H) ⊆ S := by
    rintro _ ⟨E, hE, rfl⟩
    have hA3 : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans hE
    have hB2 : 27 * E.B.natAbs ^ 2 ≤ H := (le_max_right _ _).trans hE
    have hA : E.A.natAbs ≤ H := by
      have ha1 : E.A.natAbs ≤ E.A.natAbs ^ 3 := by
        rcases Nat.eq_zero_or_pos E.A.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 3 ≠ 0) _
      omega
    have hB : E.B.natAbs ≤ H := by
      have hb1 : E.B.natAbs ≤ E.B.natAbs ^ 2 := by
        rcases Nat.eq_zero_or_pos E.B.natAbs with h0 | hpos
        · simp [h0]
        · exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      omega
    dsimp [f]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact (hS.subset himg).of_finite_image hinj.injOn

lemma heightLE_nonempty (H : ℕ) (hH : 27 ≤ H) : (heightLE H).Nonempty := by
  let E₀ : RatEllipticCurve :=
    { A := 0
      B := 1
      reduced := by
        intro p hp ⟨_, hdvd1⟩
        have hle : p ^ 6 ≤ 1 := by
          exact_mod_cast Int.le_of_dvd (by norm_num) hdvd1
        have h1lt : 1 < p ^ 6 := one_lt_pow₀ hp.one_lt (by decide : 6 ≠ 0)
        omega
      Δ_ne_zero := by norm_num }
  refine ⟨E₀, ?_⟩
  change max (4 * (0 : ℤ).natAbs ^ 3) (27 * (1 : ℤ).natAbs ^ 2) ≤ H
  norm_num
  exact hH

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

/-- **Mordell–Weil Theorem over `ℚ`**: for every rational elliptic curve `E`, its group of
rational points `E(ℚ)` is finitely generated over `ℤ`. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, Module.Finite ℤ E.toWeierstrass.Point

/-- **Weak Mordell–Weil + Bhargava–Shankar Theorem 1**:
for every `E`, `E(ℚ)/5E(ℚ)` is finite, and the asymptotic average of `|E(ℚ)/5E(ℚ)|` over
`heightLE H` is at most `6 + ε` (since `|E(ℚ)/5E(ℚ)| ≤ |Sel₅(E)|` and the average 5-Selmer
size is `6`). -/
def H2 : Prop :=
  (∀ E : RatEllipticCurve,
    Finite (E.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point))) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
    (∑ᶠ E : heightLE H, (Nat.card (E.1.toWeierstrass.Point ⧸
      LinearMap.range ((5 : ℤ) • LinearMap.id : E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) : ℝ)) /
      (heightLE H).ncard ≤ 6 + ε

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1.H1 := by
  classical
  intro hmw ⟨_, havg⟩ ε hε
  filter_upwards [havg ε hε, eventually_ge_atTop 27] with H hH h27
  have hfin : (heightLE H).Finite := heightLE_finite H
  have hne : (heightLE H).Nonempty := heightLE_nonempty H h27
  have : Finite (heightLE H) := hfin.to_subtype
  have hcard_pos : (0 : ℝ) < (heightLE H).ncard := by
    exact_mod_cast (Set.ncard_pos hfin).mpr hne
  let : Fintype (heightLE H) := Fintype.ofFinite (heightLE H)
  have hsum_le : (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) ≤
      ∑ᶠ E : heightLE H, (Nat.card (E.1.toWeierstrass.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id : E.1.toWeierstrass.Point →ₗ[ℤ] E.1.toWeierstrass.Point)) : ℝ) := by
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine Finset.sum_le_sum fun E _ => ?_
    have : Module.Finite ℤ E.1.toWeierstrass.Point := hmw E.1
    exact_mod_cast five_pow_finrank_le_card_quot E.1.toWeierstrass.Point
  exact (div_le_div_of_nonneg_right hsum_le hcard_pos.le).trans hH

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R2
