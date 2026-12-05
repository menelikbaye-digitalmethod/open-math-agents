import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib.Analysis.Analytic.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Injectivity

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3
-- Credit: @eoin-or
-- uses note #498133

/-! Reduce the Selmer-growth step `weakBSD.R1.H3` via the functional-equation
root-number sign, Dokchitser-Dokchitser 2-parity, and a coarse factor-4 bound:

1. **Unconditional Abelian Dyadic Stabilization** (`dyadic_product_stabilization`):
   From first-level finiteness `Finite (A ⧸ 2•A)` and `Finite {x : B // 2 • x = 0}`
   for arbitrary `AddCommGroup`s `A, B`, we prove that both `|A / 2^n A|` and
   `|B[2^n]|` are positive and their step ratios are cardinalities of finite
   2-elementary groups (`2^r_n`, `2^c_n`) with non-increasing exponents, hence
   stabilize to `D n * s n ≠ 0` and `D (n + 1) * s (n + 1) = 2 ^ b * (D n * s n)`
   for all `n ≥ N₀`.
2. **Automatic Finite Analytic Order** (`continuation_nat_order`, after @theopavlove #498133):
   From `LSeriesSummable` at `s = 2` (`H1`, already proved on `main` in `R1.H3.R1.H1`),
   `E.LFunction 1 = 1 ≠ 0` forces any continuation analytic at `1` to have a
   finite natural order `a : ℕ` (`analyticOrderAt L 1 = a` and `meromorphicOrderAt L 1 = a`).
3. **Functional-Equation Root-Number Sign** (`functional_eq_root_sign`):
   If `L z = w z * L (2 - z)` near `z = 1` with `AnalyticAt ℂ L 1`, `ContinuousAt w 1`,
   and `analyticOrderAt L 1 = a`, factoring `L z = (z - 1)^a * g z` with `g 1 ≠ 0`
   along `z_k = 1 + 2^(-k)` proves `w 1 = (-1)^a`.
4. **Parity + Coarse Factor-4 Gap** (`eq_of_mod_two_and_four_gap`):
   Combining `w 1 = (-1)^a` with Dokchitser-Dokchitser 2-parity `w 1 = (-1)^b` (`H3`)
   yields `a % 2 = b % 2`. A single strict factor-4 comparison (`H4`) at any `n ≥ N₀`
   gives `|a - b| ≤ 1`, forcing `a = b` and closing the exact recurrence. -/

open Filter ArithmeticFunction NumberField IsDedekindDomain
open scoped Classical Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5

/-- Convergence of the Hasse-Weil L-series at `s = 2` (proved on `main` in `R1.H3.R1.H1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- First-level 2-descent finiteness: `E(ℚ) / 2E(ℚ)` and `Sha(E)[2]` are finite. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range) ∧
      Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Analytic continuation at `s = 1`, local functional equation `L(z) = w(z) L(2 - z)`,
and Dokchitser-Dokchitser 2-parity `w(1) = (-1)^b` for the eventual 2-Selmer growth exponent `b`
([DD2010], Annals of Mathematics 172 (2010), Theorem 1.4). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ (L w : ℂ → ℂ), HasseWeil.HasMeromorphicContinuation E L ∧
      AnalyticAt ℂ L 1 ∧ ContinuousAt w 1 ∧
      (∀ᶠ z : ℂ in nhds 1, L z = w z * L (2 - z)) ∧
      ∀ b : ℕ, (∃ N, ∀ n, N ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ b * (D n * s n)) →
        w 1 = (-1 : ℂ) ^ b

/-- Coarse infinitely-often strict factor-4 comparison between the 2-descent step ratio
and `2 ^ a`, where `a` is the order of vanishing of `L(E, s)` at `s = 1`. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = a →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ᶠ n : ℕ in Filter.atTop,
      D (n + 1) * s (n + 1) < 4 * 2 ^ a * (D n * s n) ∧
        2 ^ a * (D n * s n) < 4 * (D (n + 1) * s (n + 1))

/- ### Part 1: Elementary 2-groups and dyadic stabilization of `|A / 2^n A| * |B[2^n]|` -/

lemma eq_two_pow_of_prime_dvd : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p = 2) →
    ∃ r : ℕ, m = 2 ^ r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm h
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hm1
      have hp2 : p = 2 := h p hp hdvd
      subst hp2
      obtain ⟨q, rfl⟩ := hdvd
      have hq_pos : 0 < q := by omega
      have hq_lt : q < 2 * q := by omega
      obtain ⟨r, rfl⟩ := ih q hq_lt hq_pos
        (fun p hp' hpq => h p hp' (dvd_mul_of_dvd_right hpq 2))
      exact ⟨r + 1, by rw [pow_succ, mul_comm]⟩

lemma card_eq_two_pow_of_two_nsmul_zero {G : Type*} [AddCommGroup G] [Finite G]
    (h2 : ∀ x : G, (2 : ℕ) • x = 0) : ∃ r : ℕ, Nat.card G = 2 ^ r := by
  apply eq_two_pow_of_prime_dvd (Nat.card G) Nat.card_pos
  intro p hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have hdvd2 : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (h2 x)
  rw [hx] at hdvd2
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd2 with hp1 | hp2
  · exact absurd hp1 hp.ne_one
  · exact hp2

lemma antitone_nat_eventually_const_aux :
    ∀ B : ℕ, ∀ (q : ℕ → ℕ) (N₀ : ℕ), (∀ n, q (n + 1) ≤ q n) → q N₀ ≤ B →
      ∃ N, ∀ n, N ≤ n → q n = q N := by
  intro B
  induction B with
  | zero =>
    intro q N₀ hq hB
    have hant : Antitone q := antitone_nat_of_succ_le hq
    refine ⟨N₀, fun n hn => ?_⟩
    have h1 : q n ≤ q N₀ := hant hn
    omega
  | succ B ih =>
    intro q N₀ hq hB
    have hant : Antitone q := antitone_nat_of_succ_le hq
    by_cases hall : ∀ n, N₀ ≤ n → q n = q N₀
    · exact ⟨N₀, hall⟩
    · push Not at hall
      obtain ⟨N₁, hN₁, hne⟩ := hall
      have hle : q N₁ ≤ q N₀ := hant hN₁
      exact ih q N₁ hq (by omega)

lemma antitone_nat_eventually_const (q : ℕ → ℕ) (hq : ∀ n, q (n + 1) ≤ q n) :
    ∃ N, ∀ n, N ≤ n → q n = q N :=
  antitone_nat_eventually_const_aux (q 0) q 0 hq le_rfl

lemma quotient_tower_stabilizes {A : Type*} [AddCommGroup A]
    (hfin1 : Finite (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range)) :
    ∃ (r : ℕ) (N₁ : ℕ), ∀ n, N₁ ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) ≠ 0 ∧
        Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
          2 ^ r * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  set H : ℕ → AddSubgroup A := fun n => (nsmulAddMonoidHom (2 ^ n) : A →+ A).range
  have hH1_fin : Finite (A ⧸ H 1) := hfin1
  have hH1_pos : 0 < (H 1).index := by
    change 0 < Nat.card (A ⧸ H 1)
    exact @Nat.card_pos (A ⧸ H 1) inferInstance hH1_fin
  -- Surjective map `π n : A →+ H n` sending `x ↦ 2^n • x`
  let π : ∀ n : ℕ, A →+ H n := fun n =>
    { toFun := fun x => ⟨(2 ^ n : ℕ) • x, ⟨x, rfl⟩⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [smul_add] }
  have hπ_surj : ∀ n : ℕ, Function.Surjective (π n) := by
    intro n ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  -- Ascending chain `K n := ((H (n + 1)).addSubgroupOf (H n)).comap (π n)`
  set K : ℕ → AddSubgroup A := fun n => ((H (n + 1)).addSubgroupOf (H n)).comap (π n)
  have hmem_K : ∀ n x, x ∈ K n ↔ (2 ^ n : ℕ) • x ∈ H (n + 1) := by
    intro n x; rfl
  have hH1_le_K : ∀ n, H 1 ≤ K n := by
    intro n x hx
    obtain ⟨y, rfl⟩ := hx
    rw [hmem_K]
    refine ⟨y, ?_⟩
    show (2 ^ (n + 1) : ℕ) • y = (2 ^ n : ℕ) • (2 ^ 1 : ℕ) • y
    rw [pow_one, pow_succ, mul_smul]
  have hK_mono : ∀ n, K n ≤ K (n + 1) := by
    intro n x hx
    rw [hmem_K] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, ?_⟩
    show (2 ^ (n + 2) : ℕ) • y = (2 ^ (n + 1) : ℕ) • x
    have hy' : (2 ^ (n + 1) : ℕ) • y = (2 ^ n : ℕ) • x := hy
    calc (2 ^ (n + 2) : ℕ) • y
        = (2 : ℕ) • (2 ^ (n + 1) : ℕ) • y := by rw [pow_succ', mul_smul]
      _ = (2 : ℕ) • (2 ^ n : ℕ) • x := by rw [hy']
      _ = (2 ^ (n + 1) : ℕ) • x := by rw [← mul_smul, ← pow_succ']
  have hrel_eq : ∀ n, (H (n + 1)).relIndex (H n) = (K n).index := by
    intro n
    dsimp [K, AddSubgroup.relIndex]
    exact (AddSubgroup.index_comap_of_surjective ((H (n + 1)).addSubgroupOf (H n)) (hπ_surj n)).symm
  have hK_pos : ∀ n, 0 < (K n).index := by
    intro n
    have hmul := AddSubgroup.relIndex_mul_index (hH1_le_K n)
    have hne : (K n).index ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hH1_pos.ne' hmul.symm
    exact Nat.pos_of_ne_zero hne
  have hK_anti : ∀ n, (K (n + 1)).index ≤ (K n).index := by
    intro n
    have hmul := AddSubgroup.relIndex_mul_index (hK_mono n)
    exact Nat.le_of_dvd (hK_pos n) ⟨(K n).relIndex (K (n + 1)), by linarith⟩
  have hK_pow2 : ∀ n, ∃ r : ℕ, (K n).index = 2 ^ r := by
    intro n
    have hfinK : Finite (A ⧸ K n) := Nat.finite_of_card_ne_zero (hK_pos n).ne'
    apply @card_eq_two_pow_of_two_nsmul_zero (A ⧸ K n) _ hfinK
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    apply hH1_le_K n
    exact ⟨x, by show (2 ^ 1 : ℕ) • x = (2 : ℕ) • x; rw [pow_one]⟩
  have hstep : ∀ n, (H (n + 1)).index = (K n).index * (H n).index := by
    intro n
    have hle := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A := A) 2 n
    have hmul := AddSubgroup.relIndex_mul_index hle
    rw [hrel_eq n] at hmul
    exact hmul.symm
  have hH_pos : ∀ n, 0 < (H n).index := by
    intro n
    induction n with
    | zero =>
      have htop : H 0 = ⊤ := by
        ext x
        simp only [H, AddSubgroup.mem_top, iff_true]
        exact ⟨x, by show (2 ^ 0 : ℕ) • x = x; simp⟩
      rw [htop, AddSubgroup.index_top]
      exact Nat.one_pos
    | succ n ih =>
      rw [hstep n]
      exact Nat.mul_pos (hK_pos n) ih
  obtain ⟨N₁, hN₁⟩ := antitone_nat_eventually_const (fun n => (K n).index) hK_anti
  obtain ⟨r, hr⟩ := hK_pow2 N₁
  refine ⟨r, N₁, fun n hn => ⟨(hH_pos n).ne', ?_⟩⟩
  change (H (n + 1)).index = 2 ^ r * (H n).index
  rw [hstep n, hN₁ n hn, hr]

lemma torsion_tower_stabilizes {B : Type*} [AddCommGroup B]
    (hfin1 : Finite {x : B // (2 : ℕ) • x = 0}) :
    ∃ (c : ℕ) (N₂ : ℕ), ∀ n, N₂ ≤ n →
      Nat.card {x : B // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
        Nat.card {x : B // (2 ^ (n + 1) : ℕ) • x = 0} =
          2 ^ c * Nat.card {x : B // (2 ^ n : ℕ) • x = 0} := by
  set T : ℕ → AddSubgroup B := fun n => (nsmulAddMonoidHom (2 ^ n) : B →+ B).ker
  have hcard_T : ∀ n, Nat.card {x : B // (2 ^ n : ℕ) • x = 0} = Nat.card (T n) := by
    intro n
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => Iff.rfl))
  have hT1_fin : Finite (T 1) := by
    have heq : {x : B // (2 : ℕ) • x = 0} ≃ T 1 :=
      Equiv.subtypeEquivRight (fun x => by simp [T])
    exact Finite.of_equiv _ heq
  -- Homomorphism `θ n : T (n + 1) →+ T 1` sending `x ↦ 2^n • x`
  let θ : ∀ n : ℕ, T (n + 1) →+ T 1 := fun n =>
    { toFun := fun x => ⟨(2 ^ n : ℕ) • (x : B), by
        show (2 ^ 1 : ℕ) • (2 ^ n : ℕ) • (x : B) = 0
        rw [pow_one, ← mul_smul, ← pow_succ']
        exact x.2⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [smul_add] }
  set I : ℕ → AddSubgroup (T 1) := fun n => (θ n).range
  have hI_fin : ∀ n, Finite (I n) := fun n => @Subtype.finite _ hT1_fin _
  have hI_pos : ∀ n, 0 < Nat.card (I n) := fun n => @Nat.card_pos (I n) inferInstance (hI_fin n)
  have hI_anti_le : ∀ n, I (n + 1) ≤ I n := by
    intro n y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy
    have hx' : (2 : ℕ) • x ∈ T (n + 1) := by
      show (2 ^ (n + 1) : ℕ) • (2 : ℕ) • x = 0
      rw [← mul_smul, ← pow_succ]
      exact hx
    refine ⟨⟨(2 : ℕ) • x, hx'⟩, ?_⟩
    ext
    show (2 ^ n : ℕ) • (2 : ℕ) • x = (2 ^ (n + 1) : ℕ) • x
    rw [← mul_smul, pow_succ]
  have hI_anti : ∀ n, Nat.card (I (n + 1)) ≤ Nat.card (I n) := by
    intro n
    refine @Nat.card_le_card_of_injective (I (n + 1)) (I n) (hI_fin n)
      (fun z => ⟨z.1, hI_anti_le n z.2⟩) ?_
    intro a b hab
    dsimp only at hab
    exact Subtype.ext (Subtype.mk.inj hab)
  have hI_pow2 : ∀ n, ∃ c : ℕ, Nat.card (I n) = 2 ^ c := by
    intro n
    apply @card_eq_two_pow_of_two_nsmul_zero (I n) _ (hI_fin n)
    intro z
    ext
    have hz : (2 ^ 1 : ℕ) • z.1.1 = 0 := z.1.2
    rw [pow_one] at hz
    exact hz
  have hker_card : ∀ n, Nat.card (θ n).ker = Nat.card (T n) := by
    intro n
    apply Nat.card_congr
    refine
      { toFun := fun z => ⟨z.1.1, by
          have hz : θ n z.1 = 0 := z.2
          exact congrArg Subtype.val hz⟩
        invFun := fun x => ⟨⟨x.1, by
          show (2 ^ (n + 1) : ℕ) • x.1 = 0
          have hx0 : (2 ^ n : ℕ) • x.1 = 0 := x.2
          rw [pow_succ', mul_smul, hx0, smul_zero]⟩, by
          ext
          exact x.2⟩
        left_inv := fun z => by ext; rfl
        right_inv := fun x => by ext; rfl }
  have hstep : ∀ n, Nat.card (T (n + 1)) = Nat.card (I n) * Nat.card (T n) := by
    intro n
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (θ n).ker]
    have hquot : Nat.card (T (n + 1) ⧸ (θ n).ker) = Nat.card (I n) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (θ n)).toEquiv
    rw [hquot, hker_card n]
  have hT_pos : ∀ n, 0 < Nat.card (T n) := by
    intro n
    induction n with
    | zero =>
      have h1 : Nat.card (T 0) = 1 :=
        Nat.card_eq_one_iff_exists.2 ⟨0, fun x => by
          ext
          have hx : (2 ^ 0 : ℕ) • x.1 = 0 := x.2
          simpa using hx⟩
      rw [h1]
      exact Nat.one_pos
    | succ n ih =>
      rw [hstep n]
      exact Nat.mul_pos (hI_pos n) ih
  obtain ⟨N₂, hN₂⟩ := antitone_nat_eventually_const (fun n => Nat.card (I n)) hI_anti
  obtain ⟨c, hc⟩ := hI_pow2 N₂
  refine ⟨c, N₂, fun n hn => ?_⟩
  rw [hcard_T n, hcard_T (n + 1)]
  refine ⟨(hT_pos n).ne', ?_⟩
  rw [hstep n, hN₂ n hn, hc]

lemma dyadic_product_stabilization {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range))
    (hB : Finite {x : B // (2 : ℕ) • x = 0}) :
    ∃ (b : ℕ) (N₀ : ℕ), ∀ n, N₀ ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
          Nat.card {x : B // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
        Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) *
            Nat.card {x : B // (2 ^ (n + 1) : ℕ) • x = 0} =
          2 ^ b * (Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) *
            Nat.card {x : B // (2 ^ n : ℕ) • x = 0}) := by
  obtain ⟨r, N₁, hN₁⟩ := quotient_tower_stabilizes hA
  obtain ⟨c, N₂, hN₂⟩ := torsion_tower_stabilizes hB
  refine ⟨r + c, max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨hD0, hDstep⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨hs0, hsstep⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
  refine ⟨mul_ne_zero hD0 hs0, ?_⟩
  rw [hDstep, hsstep, pow_add]
  ring

/- ### Part 2: Finite analytic order at `s = 1` (reusing @theopavlove #498133) -/

lemma lFunction_first_coeff {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) :
    E.LFunction 1 = 1 := by
  classical
  unfold WeierstrassCurve.LFunction
  refine (isMultiplicative_eulerProduct _ fun v ↦ ?_).1
  let F := IsLocalRing.ResidueField (v.adicCompletionIntegers K)
  let G := (E.baseChange (v.adicCompletion K)).localPowerSeries (v.adicCompletionIntegers K)
  change IsMultiplicative (ofPowerSeries (Nat.card F) G)
  have hG : G.constantCoeff = 1 := by simp [G, WeierstrassCurve.localPowerSeries]
  rcases finite_or_infinite F with hF | hF
  · let _ := Fintype.ofFinite F
    apply isMultiplicative_ofPowerSeries_of_isPrimePow _ _ G hG
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card F
  · have h0 : Nat.card F = 0 := Nat.card_eq_zero_of_infinite
    have h1 : ofPowerSeries 0 G = 1 := by simp [ofPowerSeries, hG]
    rw [h0, h1]
    exact isMultiplicative_one

lemma continuation_order_ne_top {c : ℕ → ℂ} {s : ℂ} (hs : LSeriesSummable c s)
    (hc : c 1 ≠ 0) {L : ℂ → ℂ} (hL : Meromorphic L)
    (heq : ∀ z : ℂ, 3 / 2 < z.re → L z = LSeries c z) (w : ℂ) :
    meromorphicOrderAt L w ≠ ⊤ := by
  have ht : Tendsto (fun x : ℝ ↦ L (x : ℂ)) atTop (nhds (c 1)) := by
    apply (LSeries.tendsto_atTop (hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))).congr'
    filter_upwards [eventually_gt_atTop (3 / 2 : ℝ)] with x hx
    exact (heq (x : ℂ) (by simpa only [Complex.ofReal_re] using hx)).symm
  obtain ⟨x, hbig, hx⟩ := ((eventually_gt_atTop (max (3 / 2) s.re)).and
    (ht.eventually_ne hc)).exists
  have hhalf : 3 / 2 < (x : ℂ).re := by
    simpa only [Complex.ofReal_re] using (le_max_left (3 / 2) s.re).trans_lt hbig
  have habs : LSeries.abscissaOfAbsConv c < ((x : ℂ).re : EReal) := by
    rw [Complex.ofReal_re]
    exact hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr
      ((le_max_right (3 / 2) s.re).trans_lt hbig))
  have hax : AnalyticAt ℂ L (x : ℂ) := by
    apply (LSeries_analyticOnNhd c (x : ℂ) habs).congr
    filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds hhalf] with z hz
    exact (heq z hz).symm
  apply (hL.exists_meromorphicOrderAt_ne_top_iff_forall).1
    ⟨(x : ℂ), ?_⟩ w
  rw [hax.meromorphicOrderAt_eq, hax.analyticOrderAt_eq_zero.mpr hx]
  simp

lemma continuation_nat_order {K : Type*} [Field K] [NumberField K]
    {E : WeierstrassCurve K} {s : ℂ} (hs : LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) s)
    {L : ℂ → ℂ} (hL : HasseWeil.HasMeromorphicContinuation E L)
    (ha : AnalyticAt ℂ L 1) :
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ meromorphicOrderAt L 1 = a := by
  have hf : meromorphicOrderAt L 1 ≠ ⊤ :=
    continuation_order_ne_top hs (by simp [lFunction_first_coeff]) hL.1 hL.2 1
  rw [ha.meromorphicOrderAt_eq] at hf
  have hf' : analyticOrderAt L 1 ≠ ⊤ := by
    intro h
    apply hf
    simp [h]
  obtain ⟨a, h⟩ := ENat.ne_top_iff_exists.mp hf'
  refine ⟨a, h.symm, ?_⟩
  rw [ha.meromorphicOrderAt_eq, ← h]
  rfl

/- ### Part 3: Functional-equation root-number sign and parity-gap elimination -/

lemma functional_eq_root_sign {L w : ℂ → ℂ} {a : ℕ}
    (hL : AnalyticAt ℂ L 1) (hw : ContinuousAt w 1)
    (ha : analyticOrderAt L 1 = a)
    (hfe : ∀ᶠ z : ℂ in nhds 1, L z = w z * L (2 - z)) :
    w 1 = (-1 : ℂ) ^ a := by
  obtain ⟨g, hg, hg1, hLg⟩ := (hL.analyticOrderAt_eq_natCast).1 ha
  set z : ℕ → ℂ := fun k => (1 : ℂ) + (2⁻¹ : ℂ) ^ k
  have hz_tendsto : Tendsto z atTop (nhds 1) := by
    have h0 : Tendsto (fun k : ℕ => (2⁻¹ : ℂ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    simpa [z] using tendsto_const_nhds.add h0
  have hz2_tendsto : Tendsto (fun k : ℕ => (2 : ℂ) - z k) atTop (nhds 1) := by
    have hsub := tendsto_const_nhds (x := (2 : ℂ)).sub hz_tendsto
    rw [show (2 : ℂ) - 1 = 1 by norm_num] at hsub
    exact hsub
  have ev1 : ∀ᶠ k : ℕ in atTop, L (z k) = (z k - 1) ^ a * g (z k) := by
    filter_upwards [hz_tendsto.eventually hLg] with k hk
    simpa [smul_eq_mul] using hk
  have ev2 : ∀ᶠ k : ℕ in atTop, L (2 - z k) = ((2 - z k) - 1) ^ a * g (2 - z k) := by
    filter_upwards [hz2_tendsto.eventually hLg] with k hk
    simpa [smul_eq_mul] using hk
  have ev3 : ∀ᶠ k : ℕ in atTop, L (z k) = w (z k) * L (2 - z k) :=
    hz_tendsto.eventually hfe
  have ev_eq : ∀ᶠ k : ℕ in atTop, g (z k) = w (z k) * (-1 : ℂ) ^ a * g (2 - z k) := by
    filter_upwards [ev1, ev2, ev3] with k hk1 hk2 hk3
    have hzk : z k - 1 ≠ 0 := by
      dsimp [z]
      rw [add_sub_cancel_left]
      exact pow_ne_zero k (by norm_num)
    have hpow_ne : (z k - 1) ^ a ≠ 0 := pow_ne_zero a hzk
    have hneg : ((2 - z k) - 1) ^ a = (-1 : ℂ) ^ a * (z k - 1) ^ a := by
      rw [show (2 - z k) - 1 = (-1 : ℂ) * (z k - 1) by ring, mul_pow]
    rw [hk1, hk2, hneg] at hk3
    apply mul_left_cancel₀ hpow_ne
    linear_combination hk3
  have ht_lhs : Tendsto (fun k : ℕ => g (z k)) atTop (nhds (g 1)) :=
    hg.continuousAt.tendsto.comp hz_tendsto
  have ht_rhs : Tendsto (fun k : ℕ => w (z k) * (-1 : ℂ) ^ a * g (2 - z k))
      atTop (nhds (w 1 * (-1 : ℂ) ^ a * g 1)) :=
    ((hw.tendsto.comp hz_tendsto).mul tendsto_const_nhds).mul
      (hg.continuousAt.tendsto.comp hz2_tendsto)
  have hlim_eq : g 1 = w 1 * (-1 : ℂ) ^ a * g 1 :=
    tendsto_nhds_unique ht_lhs (ht_rhs.congr' (ev_eq.mono fun _ hk => hk.symm))
  have hprod1 : w 1 * (-1 : ℂ) ^ a = 1 := by
    apply mul_right_cancel₀ hg1
    rw [one_mul]
    exact hlim_eq.symm
  calc w 1 = (w 1 * (-1 : ℂ) ^ a) * (-1 : ℂ) ^ a := by
        rw [mul_assoc, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, mul_one]
    _ = (-1 : ℂ) ^ a := by rw [hprod1, one_mul]

lemma mod_two_eq_of_neg_one_pow_eq {a b : ℕ} (h : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b) :
    a % 2 = b % 2 := by
  have hmod : ∀ n : ℕ, (-1 : ℂ) ^ n = if n % 2 = 0 then 1 else -1 := by
    intro n
    rw [← Nat.div_add_mod n 2]
    have h2 : (-1 : ℂ) ^ (2 * (n / 2) + n % 2) = ((-1 : ℂ) ^ 2) ^ (n / 2) * (-1 : ℂ) ^ (n % 2) := by
      rw [pow_add, pow_mul]
    rw [h2]
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with hm0 | hm1
    · simp [hm0]
    · simp [hm1]
  rw [hmod a, hmod b] at h
  have h1 : (1 : ℂ) ≠ -1 := by
    intro hc
    have := congrArg Complex.re hc
    norm_num at this
  split_ifs at h with ha hb
  · omega
  · exact absurd h h1
  · exact absurd h.symm h1
  · omega

lemma eq_of_mod_two_and_four_gap {a b X0 X1 : ℕ}
    (hpar : a % 2 = b % 2)
    (hX0 : X0 ≠ 0)
    (hstep : X1 = 2 ^ b * X0)
    (hupper : X1 < 4 * 2 ^ a * X0)
    (hlower : 2 ^ a * X0 < 4 * X1) : a = b := by
  have hX0_pos : 0 < X0 := Nat.pos_of_ne_zero hX0
  rw [hstep] at hupper hlower
  have hu : 2 ^ b < 2 ^ (a + 2) := by
    have : 2 ^ b * X0 < 2 ^ (a + 2) * X0 := by
      rw [pow_add]; norm_num; linarith
    exact (Nat.mul_lt_mul_right hX0_pos).1 this
  have hl : 2 ^ a < 2 ^ (b + 2) := by
    have : 2 ^ a * X0 < 2 ^ (b + 2) * X0 := by
      rw [pow_add]; norm_num; linarith
    exact (Nat.mul_lt_mul_right hX0_pos).1 this
  have hba : b < a + 2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hu
  have hab : a < b + 2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hl
  omega

/- ### Part 4: Proof of `main` -/

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
  intro hConv hFin hFE hCoarse E hE
  obtain ⟨hFinA, hFinB⟩ := hFin E
  obtain ⟨b, N₀, hStab⟩ := dyadic_product_stabilization hFinA hFinB
  obtain ⟨L, w, hMero, hAn, hwCont, hFuncEq, hParity⟩ := hFE E
  obtain ⟨a, ha_an, ha_mero⟩ := continuation_nat_order (hConv E) hMero hAn
  have hw_a : w 1 = (-1 : ℂ) ^ a := functional_eq_root_sign hAn hwCont ha_an hFuncEq
  have hw_b : w 1 = (-1 : ℂ) ^ b := hParity b ⟨N₀, hStab⟩
  have hpar : a % 2 = b % 2 := mod_two_eq_of_neg_one_pow_eq (hw_a.symm.trans hw_b)
  have hFreq := hCoarse E L a hMero ha_mero
  dsimp only at hFreq
  obtain ⟨n₀, ⟨hup, hlo⟩, hn₀⟩ := (hFreq.and_eventually (eventually_ge_atTop N₀)).exists
  obtain ⟨hX0, hXstep⟩ := hStab n₀ hn₀
  have hab : a = b := eq_of_mod_two_and_four_gap hpar hX0 hXstep hup hlo
  subst hab
  exact ⟨L, a, hMero, ha_mero, N₀, hStab⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5
