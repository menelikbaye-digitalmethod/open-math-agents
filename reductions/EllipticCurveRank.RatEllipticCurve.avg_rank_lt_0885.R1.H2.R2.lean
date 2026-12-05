import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Reduction `R2` of `EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H2`

Separates Mordell–Weil finite generation (`H1`) from Weak Mordell–Weil + Bhargava–Shankar
Theorems 1 & 6 congruence-subfamily statistics (`H2`) in proving the rank-0 density lower
bound `16503 / 80000 - ε` (`= 0.5501 * (3 / 8) - ε`).

Unconditionally proved inside this file:
1. `heightLE_finite`: `RatEllipticCurve.heightLE H` is finite for every `H : ℕ`.
2. `heightLE_nonempty`: `RatEllipticCurve.heightLE H` is nonempty for all `H ≥ 27`.
3. `finite_quot_five_of_finite` & `five_pow_finrank_le_card_quot`: for any finitely generated
   `ℤ`-module `G`, `5 ^ Module.finrank ℤ G ≤ Nat.card (G ⧸ 5G)`, hence `Nat.card (G ⧸ 5G) ≤ 1`
   implies `Module.finrank ℤ G = 0`.
4. `weight_five_even` & `tally_five_even`: `5 + 20 * 1_{Even k} ≤ 5 ^ k + 24 * 1_{k = 0}`
   summed over `F`.
5. `main`: uses `δ = min ε (1 / 4)` to combine the subfamily density, parity, and 5-moment
   bounds into `16503 / 80000 - ε ≤ {E ∈ heightLE H | E.rank = 0}.ncard / (heightLE H).ncard`.
-/

-- Reduction EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H2.R2 of step EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R1.H2
-- Credit: @tanaeem-moosa

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter Finset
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

lemma rank_zero_of_card_quot_le_one (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    (hcard : Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) ≤ 1) :
    Module.finrank ℤ G = 0 := by
  have hpow : 5 ^ Module.finrank ℤ G ≤ 1 := (five_pow_finrank_le_card_quot G).trans hcard
  by_contra h0
  have h5 : 5 ^ 1 ≤ 5 ^ Module.finrank ℤ G :=
    Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.pos_of_ne_zero h0)
  omega

lemma weight_five_even (k : ℕ) :
    5 + (if Even k then 20 else 0) ≤ 5 ^ k + (if k = 0 then 24 else 0) := by
  rcases k with _ | k
  · decide
  rcases k with _ | k
  · decide
  have h := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ k + 2 by omega)
  change 5 + (if Even (k + 2) then 20 else 0) ≤ 5 ^ (k + 2) + (if k + 2 = 0 then 24 else 0)
  rw [if_neg (by omega : k + 2 ≠ 0), add_zero]
  split <;> omega

lemma tally_five_even {α : Type*} (F : Finset α) (s : α → ℕ) :
    5 * F.card + 20 * (F.filter fun E => Even (s E)).card ≤
      (∑ E ∈ F, 5 ^ s E) + 24 * (F.filter fun E => s E = 0).card := by
  have h := Finset.sum_le_sum (s := F) (fun E _ => weight_five_even (s E))
  have h1 : (∑ E ∈ F, if Even (s E) then 20 else 0) =
      20 * (F.filter fun E => Even (s E)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have h2 : (∑ E ∈ F, if s E = 0 then 24 else 0) =
      24 * (F.filter fun E => s E = 0).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    h1, h2] at h
  linarith

/-- **Mordell–Weil Theorem over `ℚ`**: for every rational elliptic curve `E`, its group of
rational points `E(ℚ)` is finitely generated over `ℤ`. -/
def H1 : Prop :=
  ∀ E : RatEllipticCurve, Module.Finite ℤ E.toWeierstrass.Point

/-- **Weak Mordell–Weil + Bhargava–Shankar Theorems 1 & 6 (Section 6)**:
for every `δ > 0` and sufficiently large `H`, every `U` enumerating `heightLE H` contains a
subfamily `F` of density `≥ 0.5501 - δ` with `Even` 5-Selmer rank density `≥ 0.5 - δ`,
5-moment at most `(6 + δ) * F.card`, and `|E(ℚ)/5E(ℚ)| ≤ 1` whenever `s E = 0`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    ∀ U : Finset RatEllipticCurve, (U : Set RatEllipticCurve) = heightLE H →
      ∃ (F : Finset RatEllipticCurve) (s : RatEllipticCurve → ℕ), F ⊆ U ∧
        (∀ E ∈ F, s E = 0 →
          let Q := E.toWeierstrass.Point ⧸
            LinearMap.range ((5 : ℤ) • LinearMap.id : E.toWeierstrass.Point →ₗ[ℤ] E.toWeierstrass.Point)
          Finite Q ∧ Nat.card Q ≤ 1) ∧
        (0.5501 - δ) * (U.card : ℝ) ≤ (F.card : ℝ) ∧
        (0.5 - δ) * (F.card : ℝ) ≤ ((F.filter fun E => Even (s E)).card : ℝ) ∧
        (∑ E ∈ F, (5 : ℝ) ^ s E) ≤ (6 + δ) * (F.card : ℝ)

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1.H2 := by
  classical
  intro hmw hdata ε hε
  let δ : ℝ := min ε (1 / 4)
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ14 : δ ≤ 1 / 4 := min_le_right _ _
  filter_upwards [hdata δ hδpos, eventually_ge_atTop 27] with H hH h27
  have hfin : (heightLE H).Finite := heightLE_finite H
  have hne : (heightLE H).Nonempty := heightLE_nonempty H h27
  let U := hfin.toFinset
  have hU : (U : Set RatEllipticCurve) = heightLE H := Set.Finite.coe_toFinset hfin
  obtain ⟨F, s, hFU, hdiv0, hFdens, hFeven, hFmean⟩ := hH U hU
  let Z := F.filter fun E => s E = 0
  let R := {E ∈ heightLE H | E.rank = 0}
  have hsub : (Z : Set RatEllipticCurve) ⊆ R := by
    intro E hE
    obtain ⟨hEF, hs0⟩ := Finset.mem_filter.mp hE
    have hEU : E ∈ heightLE H := hU ▸ hFU hEF
    have : Module.Finite ℤ E.toWeierstrass.Point := hmw E
    exact ⟨hEU, rank_zero_of_card_quot_le_one E.toWeierstrass.Point (hdiv0 E hEF hs0).2⟩
  have hRU : R ⊆ (U : Set RatEllipticCurve) := fun E hE => hU ▸ hE.1
  have rf : R.Finite := U.finite_toSet.subset hRU
  have hZR : Z.card ≤ R.ncard := by simpa using Set.ncard_le_ncard hsub rf
  have htally : 5 * (F.card : ℝ) + 20 * ((F.filter fun E => Even (s E)).card : ℝ) ≤
      (∑ E ∈ F, (5 : ℝ) ^ s E) + 24 * (Z.card : ℝ) := by
    have htR : ((5 * F.card + 20 * (F.filter fun E => Even (s E)).card : ℕ) : ℝ) ≤
        (((∑ E ∈ F, 5 ^ s E) + 24 * Z.card : ℕ) : ℝ) := by
      exact_mod_cast (by convert tally_five_even F s)
    push_cast at htR
    exact htR
  have hFevenR : (0.5 - δ) * (F.card : ℝ) ≤ ((F.filter fun E => Even (s E)).card : ℝ) := by
    convert hFeven
  have hZRR : (Z.card : ℝ) ≤ (R.ncard : ℝ) := Nat.cast_le.mpr hZR
  have hlinF : (9 - 21 * δ) * (F.card : ℝ) ≤ 24 * (R.ncard : ℝ) := by
    linarith [htally, hFevenR, hFmean, hZRR]
  have h9pos : 0 ≤ 9 - 21 * δ := by linarith
  have hmul : (9 - 21 * δ) * ((0.5501 - δ) * (U.card : ℝ)) ≤ (9 - 21 * δ) * (F.card : ℝ) :=
    mul_le_mul_of_nonneg_left hFdens h9pos
  have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg U.card
  have h24 : 24 * ((16503 / 80000 : ℝ) - ε) * (U.card : ℝ) ≤
      (9 - 21 * δ) * ((0.5501 - δ) * (U.card : ℝ)) := by
    have hcoeff : 24 * ((16503 / 80000 : ℝ) - ε) ≤ (9 - 21 * δ) * (0.5501 - δ) := by
      nlinarith [sq_nonneg δ]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hU0
  have hbound : ((16503 / 80000 : ℝ) - ε) * (U.card : ℝ) ≤ (R.ncard : ℝ) := by
    linarith [h24, hmul, hlinF]
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by
    have : 0 < (heightLE H).ncard := (Set.ncard_pos hfin).mpr hne
    rw [Set.ncard_eq_toFinset_card _ hfin] at this
    exact_mod_cast this
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact (le_div_iff₀ hUpos).mpr hbound

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R2
