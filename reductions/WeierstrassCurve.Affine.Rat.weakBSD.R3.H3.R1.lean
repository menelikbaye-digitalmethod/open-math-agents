import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3
-- Credit: @KimChi-1226

/-!
# Splitting Gross-Zagier + Kolyvagin (analytic rank 1 implies rank 1) via single-modulus descent

Splits `WeierstrassCurve.Affine.Rat.weakBSD.R3.H3` (analytic rank `1` implies algebraic rank `1`
for every elliptic curve `E` over `ℚ`) into three genuine mathematical ingredients:

* `H1`: Hasse-Weil analytic continuation over `ℚ` (`HasAnalyticContinuation E L`, i.e. modularity).
* `H2`: Mordell-Weil finite generation over `ℚ` (`Module.Finite ℤ E.Point`, already proved upstream
  as `WeierstrassCurve.Affine.Rat.weakBSD.R1.H1`).
* `H3`: Gross-Zagier + Kolyvagin single-modulus rank-1 descent bounds: whenever an analytic
  continuation `L` of `E` satisfies `L 1 = 0` and `deriv L 1 ≠ 0`, there is an integer `m ≥ 2`
  with `m * |E(ℚ)[m]| ≤ |E(ℚ) / m E(ℚ)| < m ^ 2 * |E(ℚ)[m]|` (lower bound from an infinite-order
  Heegner point via Gross-Zagier; upper bound from Kolyvagin's Euler system at a good prime `m`).

Inside `main`, we prove without `sorry`:
1. The exact structure identity `|A / m A| = m ^ (Module.finrank ℤ A) * |A[m]|` for every finitely
   generated abelian group `A` and `m > 0`, splitting `A_tors ∩ m A = m A_tors` via projectivity
   of the free quotient `A ⧸ A_tors` and applying the first isomorphism theorem on finite `A_tors`.
2. Uniqueness of meromorphic continuation (`HasseWeil.HasMeromorphicContinuation.unique`) transfers
   `meromorphicOrderAt L 1 = 1` to `L_an 1 = 0` and `deriv L_an 1 ≠ 0` on the analytic continuation.
3. Combining the structure identity with `H3` forces `m ≤ m ^ (Module.finrank ℤ E.Point) < m ^ 2`,
   hence `Module.finrank ℤ E.Point = 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1

open Filter
open scoped Topology

/-- Hasse-Weil analytic continuation over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasAnalyticContinuation E L

/-- Mordell-Weil theorem over `ℚ`: `E(ℚ)` is finitely generated. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Single-modulus rank-1 descent bounds at simple central zero `L(E, 1) = 0`, `L'(E, 1) ≠ 0`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    ∃ m : ℕ, 2 ≤ m ∧
      m * Nat.card {P : E.Point // m • P = 0} ≤
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) ∧
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom m : E.Point →+ E.Point).range) <
        m ^ 2 * Nat.card {P : E.Point // m • P = 0}

lemma index_range_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A] (m : ℕ) :
    (nsmulAddMonoidHom (α := A) m).range.index =
      (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup *
        m ^ Module.finrank ℤ A := by
  set T := Submodule.torsion ℤ A
  have hr : Module.finrank ℤ (A ⧸ T) = Module.finrank ℤ A :=
    finrank_quotient_eq_of_le_torsion (le_refl T)
  have hsurj : Function.Surjective T.mkQ := T.mkQ_surjective
  set H := (nsmulAddMonoidHom (α := A) m).range
  set f : A →+ A ⧸ T := T.mkQ.toAddMonoidHom
  have hmap : H.map f = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨f z, (map_nsmul f m z).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul f m z⟩
  have hfree : (H.map f).index = m ^ Module.finrank ℤ A := by
    rw [hmap, AddSubgroup.index_range_nsmul (A ⧸ T) m, hr]
  have hker : f.ker = T.toAddSubgroup := by
    ext x
    simp [f, AddMonoidHom.mem_ker]
  have hrange : f.range = ⊤ := AddMonoidHom.range_eq_top.mpr hsurj
  have h1 : (H.map f).index = (H ⊔ f.ker).index := by
    rw [AddSubgroup.index_map, hrange, AddSubgroup.index_top, mul_one]
  have h2 : H.relIndex (H ⊔ f.ker) * (H ⊔ f.ker).index = H.index :=
    AddSubgroup.relIndex_mul_index le_sup_left
  have h3 : H.relIndex (H ⊔ f.ker) = H.relIndex f.ker := by
    rw [sup_comm]
    exact AddSubgroup.relIndex_sup_right (K := H) (H := f.ker)
  rw [← h2, h3, ← h1, hfree, hker]

lemma relIndex_torsion_eq_card_torsion {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m : ℕ} (hm : 0 < m) :
    (nsmulAddMonoidHom (α := A) m).range.relIndex (Submodule.torsion ℤ A).toAddSubgroup =
      Nat.card {a : A // m • a = 0} := by
  set T := Submodule.torsion ℤ A
  have hfinT : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have hproj : Module.Projective ℤ (A ⧸ T) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  set ψ : T →+ T := nsmulAddMonoidHom m
  have hsub : (nsmulAddMonoidHom (α := A) m).range.addSubgroupOf T.toAddSubgroup = ψ.range := by
    ext t
    constructor
    · rintro ⟨a, ha⟩
      have hma : m • a = (t : A) := ha
      have hb_mem : a - s (T.mkQ a) ∈ T := by
        have hker : a - s (T.mkQ a) ∈ LinearMap.ker T.mkQ := by
          rw [LinearMap.mem_ker, map_sub]
          have hcomp : T.mkQ (s (T.mkQ a)) = T.mkQ a :=
            congrFun (congrArg DFunLike.coe hs) (T.mkQ a)
          rw [hcomp, sub_self]
        exact (SetLike.ext_iff.mp (Submodule.ker_mkQ T) (a - s (T.mkQ a))).mp hker
      refine ⟨⟨a - s (T.mkQ a), hb_mem⟩, Subtype.ext ?_⟩
      change m • (a - s (T.mkQ a)) = (t : A)
      have hs0 : m • s (T.mkQ a) = 0 := by
        have h1 : m • s (T.mkQ a) = s (T.mkQ (m • a)) := by
          rw [← map_nsmul, ← map_nsmul]
        have ht0 : T.mkQ (t : A) = 0 := LinearMap.mem_ker.mp ((Submodule.ker_mkQ T).symm ▸ t.2)
        rw [h1, hma, ht0, map_zero]
      rw [smul_sub, hs0, sub_zero, hma]
    · rintro ⟨u, rfl⟩
      exact ⟨(u : A), rfl⟩
  have hrel : (nsmulAddMonoidHom (α := A) m).range.relIndex T.toAddSubgroup = ψ.range.index := by
    change ((nsmulAddMonoidHom (α := A) m).range.addSubgroupOf T.toAddSubgroup).index = ψ.range.index
    rw [hsub]
  rw [hrel]
  have h1 : ψ.range.index * Nat.card ψ.range = Nat.card T := AddSubgroup.index_mul_card ψ.range
  have h2 : ψ.ker.index * Nat.card ψ.ker = Nat.card T := AddSubgroup.index_mul_card ψ.ker
  have hiso : ψ.ker.index = Nat.card ψ.range := by
    change Nat.card (T ⧸ ψ.ker) = Nat.card ψ.range
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
  have hpos : 0 < Nat.card ψ.range := by
    have : Finite ψ.range := Subtype.finite
    have : Nonempty ψ.range := ⟨⟨0, ψ.range.zero_mem⟩⟩
    exact Nat.card_pos
  have hind : ψ.range.index = Nat.card ψ.ker := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, ← h2, hiso, mul_comm]
  rw [hind]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, by
        have hx : m • x.1 = 0 := x.2
        exact congrArg Subtype.val hx⟩
      invFun := fun y ↦ ⟨⟨y.1, by
        rw [Submodule.mem_torsion_iff]
        refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm.ne')⟩, ?_⟩
        change (m : ℤ) • y.1 = 0
        rw [natCast_zsmul]
        exact y.2⟩, Subtype.ext y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

lemma card_quotient_nsmul_eq {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {m : ℕ} (hm : 0 < m) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) m).range) =
      m ^ Module.finrank ℤ A * Nat.card {a : A // m • a = 0} := by
  change (nsmulAddMonoidHom (α := A) m).range.index = _
  rw [index_range_nsmul_eq m, relIndex_torsion_eq_card_torsion hm, mul_comm]

lemma analytic_simple_zero_of_meromorphicOrderAt_one
    {E : WeierstrassCurve ℚ} {L L_an : ℂ → ℂ}
    (hL : HasseWeil.HasMeromorphicContinuation E L)
    (hL_an : HasseWeil.HasAnalyticContinuation E L_an)
    (hord : meromorphicOrderAt L 1 = 1) : L_an 1 = 0 ∧ deriv L_an 1 ≠ 0 := by
  have heq : L =ᶠ[𝓝[≠] 1] L_an :=
    HasseWeil.HasMeromorphicContinuation.unique hL hL_an.hasMeromorphicContinuation 1
  have hord_an : meromorphicOrderAt L_an 1 = 1 :=
    (meromorphicOrderAt_congr heq).symm.trans hord
  have han1 : analyticOrderAt L_an 1 = (1 : ℕ) := by
    rw [(hL_an.1 1).meromorphicOrderAt_eq] at hord_an
    cases h : analyticOrderAt L_an 1 with
    | top => simp [h] at hord_an
    | coe n =>
      simp [h] at hord_an
      exact_mod_cast hord_an
  obtain ⟨hlow, hne1⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL_an.1 1)).mp han1
  exact ⟨by simpa using hlow 0 (by norm_num), by simpa using hne1⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3.H3 := by
  intro hcont hmw hgzk E _ L hL hord
  obtain ⟨L_an, hL_an⟩ := hcont E
  obtain ⟨hval0, hder_ne⟩ := analytic_simple_zero_of_meromorphicOrderAt_one hL hL_an hord
  obtain ⟨m, hm2, hge_card, hlt_card⟩ := hgzk E L_an hL_an hval0 hder_ne
  have hm0 : 0 < m := by omega
  have : Module.Finite ℤ E.Point := hmw E
  rw [card_quotient_nsmul_eq hm0] at hge_card hlt_card
  have hfin_tor : Finite {P : E.Point // m • P = 0} := by
    have : Finite (Submodule.torsion ℤ E.Point) :=
      Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    refine Finite.of_injective
      (f := fun P : {P : E.Point // m • P = 0} ↦
        (⟨P.1, by
          rw [Submodule.mem_torsion_iff]
          refine ⟨⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hm0.ne')⟩, ?_⟩
          change (m : ℤ) • P.1 = 0
          rw [natCast_zsmul]
          exact P.2⟩ : Submodule.torsion ℤ E.Point))
      fun a b hab ↦ Subtype.ext (by simpa using congrArg (fun x : Submodule.torsion ℤ E.Point ↦ (x : E.Point)) hab)
  have hpos_tor : 0 < Nat.card {P : E.Point // m • P = 0} := by
    have : Nonempty {P : E.Point // m • P = 0} := ⟨⟨0, nsmul_zero m⟩⟩
    exact Nat.card_pos
  have hpow_ge : m ≤ m ^ Module.finrank ℤ E.Point := Nat.le_of_mul_le_mul_right hge_card hpos_tor
  have hpow_lt : m ^ Module.finrank ℤ E.Point < m ^ 2 := Nat.lt_of_mul_lt_mul_right hlt_card
  have hrank_ge : 1 ≤ Module.finrank ℤ E.Point := by
    by_contra h0
    have hr0 : Module.finrank ℤ E.Point = 0 := by omega
    rw [hr0, pow_zero] at hpow_ge
    omega
  have hrank_lt : Module.finrank ℤ E.Point < 2 := by
    by_contra h2
    have hr2 : 2 ≤ Module.finrank ℤ E.Point := by omega
    have hle := Nat.pow_le_pow_right hm0 hr2
    omega
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1
