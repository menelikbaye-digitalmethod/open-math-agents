import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1
import Mathlib

/-!
A finite descent test for the upper factor-three estimate. For any two abelian groups,
successive Kummer count multipliers form a decreasing chain under divisibility. One
finite-level upper bound therefore persists at every later level. Conversely, when the
analytic dilation has limit 2^d, the dyadic gap forces a finite-level bound of 2^(d+1).
These statements include the convention that the natural cardinal of an infinite type is zero.

The reduction separates regularity of the central germ, the classical low analytic rank
arithmetic, and a vanishing criterion in analytic rank at least two.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1

open Filter
open scoped Topology

/-- The new layers on the quotient side are successive quotients of one another. -/
theorem point_factors (G : Type*) [AddCommGroup G] (p : ℕ) :
    let R := fun n : ℕ => (nsmulAddMonoidHom (α := G) (p ^ n)).range
    ∃ q : ℕ → ℕ, (∀ n, Nat.card (G ⧸ R (n+1)) = q n * Nat.card (G ⧸ R n)) ∧
      ∀ n, q (n+1) ∣ q n := by
  intro R
  let f := nsmulAddMonoidHom (α := G) p
  have hm (n : ℕ) : (R n).map f = R (n+1) := by
    ext x
    change (∃ y, (∃ a : G, (p^n) • a = y) ∧ p • y = x) ↔ ∃ a : G, (p^(n+1)) • a = x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,hx⟩
      exact ⟨a, by simpa [pow_succ', mul_smul] using hx⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,⟨a,rfl⟩,by rw [pow_succ', mul_smul]⟩
  have hs (n : ℕ) : R (n+1) ≤ R n := by
    rintro _ ⟨x,rfl⟩
    exact ⟨p • x, by change (p ^ n) • (p • x) = (p ^ (n+1)) • x; rw [pow_succ, mul_smul]⟩
  refine ⟨fun n => (R (n+1)).relIndex (R n), fun n => (AddSubgroup.relIndex_mul_index (hs n)).symm, ?_⟩
  intro n
  change (R (n+2)).relIndex (R (n+1)) ∣ (R (n+1)).relIndex (R n)
  calc
    (R (n+2)).relIndex (R (n+1))
        = ((R (n+1)).map f).relIndex ((R n).map f) := by rw [hm, hm]
    _ = (((R (n+1)).map f).comap f).relIndex (R n) := (AddSubgroup.relIndex_comap _ _ _).symm
    _ ∣ (R (n+1)).relIndex (R n) :=
      AddSubgroup.relIndex_dvd_of_le_left _ (AddSubgroup.le_comap_map _ _)

/-- Multiplication by p^n maps the next torsion layer onto the liftable p-torsion;
these images decrease as n increases. The kernel calculation is adapted from
`eventual_growth` in the merged R1.H3.R2 reduction. -/
theorem torsion_factors (S : Type*) [AddCommGroup S] (p : ℕ) :
    let K := fun n : ℕ => (nsmulAddMonoidHom (α := S) (p ^ n)).ker
    ∃ s : ℕ → ℕ, (∀ n, Nat.card (K (n+1)) = s n * Nat.card (K n)) ∧
      ∀ n, s (n+1) ∣ s n := by
  intro K
  let f (n : ℕ) := (nsmulAddMonoidHom (α := S) (p^n)).comp (K (n+1)).subtype
  have hs (n : ℕ) : K n ≤ K (n+1) := by
    intro x hx
    change (p ^ n) • x = 0 at hx
    change (p ^ (n+1)) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  refine ⟨fun n => Nat.card (f n).range, ?_, ?_⟩
  · intro n
    have hk : (f n).ker = (K n).addSubgroupOf (K (n+1)) := rfl
    have hc : Nat.card (f n).ker = Nat.card (K n) :=
      hk ▸ Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (hs n)).toEquiv
    have h := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hc, mul_comm] at h
    exact h.symm
  · intro n
    apply AddSubgroup.card_dvd_of_le
    rintro x ⟨y,rfl⟩
    refine ⟨⟨p • y.val, ?_⟩, ?_⟩
    · change (p ^ (n+1)) • (p • y.val) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.property
    · change (p ^ n) • (p • y.val) = (p ^ (n+1)) • y.val
      rw [← mul_smul, ← pow_succ]

theorem product_factors (G S : Type*) [AddCommGroup G] [AddCommGroup S] (p : ℕ) :
    let C (n : ℕ) := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (p^n)).range) *
      Nat.card {x : S // (p^n) • x = 0}
    ∃ c : ℕ → ℕ, (∀ n, C (n+1) = c n * C n) ∧ ∀ n, c (n+1) ∣ c n := by
  intro C
  obtain ⟨q,hq,hdq⟩ := point_factors G p
  obtain ⟨s,hs,hds⟩ := torsion_factors S p
  refine ⟨fun n => q n * s n, ?_, fun n => mul_dvd_mul (hdq n) (hds n)⟩
  intro n
  change Nat.card (G ⧸ _) * Nat.card (nsmulAddMonoidHom (α := S) (p^(n+1))).ker = _ * C n
  rw [hq n, hs n]
  dsimp only [C]
  ac_rfl

/-- A single finite-level certificate bounds all subsequent ratios, including the
zero convention for infinite cardinalities. -/
theorem propagates {C c : ℕ → ℕ} (hr : ∀ n, C (n+1) = c n * C n)
    (hd : ∀ n, c (n+1) ∣ c n) {B k : ℕ} (h : C (k+1) ≤ B * C k) :
    ∀ n ≥ k, C (n+1) ≤ B * C n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    by_cases hz : C (n+1) = 0
    · rw [hr (n+1), hz, mul_zero, mul_zero]
    · have hn0 : C n ≠ 0 := fun h0 => hz (by rw [hr n,h0,mul_zero])
      have hc0 : c n ≠ 0 := fun h0 => hz (by rw [hr n,h0,zero_mul])
      have hc : c n ≤ B := Nat.le_of_mul_le_mul_right (hr n ▸ ih) (Nat.pos_of_ne_zero hn0)
      rw [hr (n+1)]
      exact Nat.mul_le_mul_right _ ((Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) (hd n)).trans hc)

theorem power_card {G : Type*} [AddCommGroup G] (n : ℕ) (hp : Nat.card G ≠ 0)
    (hk : ∀ x : G, (2^n : ℕ) • x = 0) : ∃ e : ℕ, Nat.card G = 2^e := by
  have : Finite G := Nat.finite_of_card_ne_zero hp
  have hg : IsPGroup 2 (Multiplicative G) := fun x => ⟨n,hk x.toAdd⟩
  exact hg.exists_card_eq

/-- Each nonzero dyadic count is a power of two. -/
theorem descent_is_power (G S : Type*) [AddCommGroup G] [AddCommGroup S] (n : ℕ) :
    let R := (nsmulAddMonoidHom (α := G) (2^n)).range
    let K := (nsmulAddMonoidHom (α := S) (2^n)).ker
    Nat.card (G ⧸ R) * Nat.card K ≠ 0 →
      ∃ e : ℕ, Nat.card (G ⧸ R) * Nat.card K = 2^e := by
  intro R K h
  obtain ⟨hq,hk⟩ := Nat.mul_ne_zero_iff.mp h
  obtain ⟨a,ha⟩ := power_card n hq (fun x => by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective R x
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩)
  obtain ⟨b,hb⟩ := power_card n hk (fun x => Subtype.ext x.property)
  exact ⟨a+b, by rw [pow_add,ha,hb]⟩

/-- No pair of powers of two can realize a growth factor strictly between
2^(d+1) and 2^(d+2). -/
theorem frequent_forces_certificate {C : ℕ → ℕ} {Q : ℕ → ℝ} {d : ℕ}
    (hC : ∀ n, C n ≠ 0 → ∃ e : ℕ, C n = 2^e)
    (hQ : Tendsto Q atTop (𝓝 ((2:ℝ)^d)))
    (hf : ∃ᶠ n in atTop, (C (n+1) : ℝ) / C n ≤ 3 * Q n) :
    ∃ k, C (k+1) ≤ 2^(d+1) * C k ∨ C k = 0 := by
  by_contra! hn
  have hq : ∀ᶠ n in atTop, 3 * Q n < (2:ℝ)^(d+2) := by
    apply (hQ.const_mul 3).eventually_lt_const
    rw [pow_add]
    have hp : 0 < (2:ℝ)^d := by positivity
    norm_num
    linarith
  obtain ⟨n,hw,hsmall⟩ := (hf.and_eventually hq).exists
  obtain ⟨a,ha⟩ := hC n (hn n).2
  obtain ⟨b,hb⟩ := hC (n+1) (hn (n+1)).2
  have hab : d + 1 + a < b := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    simpa [pow_add,ha,hb] using (hn n).1
  have hbnd : 2^(d+2) * C n ≤ C (n+1) := by
    rw [hb,ha,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < (C n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn n).2)
  have hgt := (div_lt_iff₀ hpos).mp (hw.trans_lt hsmall)
  exact (not_lt_of_ge (by exact_mod_cast hbnd : (2:ℝ)^(d+2) * (C n : ℝ) ≤ (C (n+1) : ℝ))) hgt

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1

/-- A finite Sha contributes no growth once its increasing torsion filtration stabilizes. -/
theorem finite_sha_certificate (G S : Type*) [AddCommGroup G] [AddCommGroup S]
    [Module.Finite ℤ G] [Finite S] {d : ℕ} (hr : Module.finrank ℤ G ≤ d + 1) :
    let C (n : ℕ) := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (2^n)).range) *
      Nat.card {x : S // (2^n : ℕ) • x = 0}
    ∃ k, C (k+1) ≤ 2^(d+1) * C k := by
  intro C
  let K (n : ℕ) := (nsmulAddMonoidHom (α := S) (2^n)).ker
  have hm : Monotone K := monotone_nat_of_le_succ fun n x hx => by
    change (2^n : ℕ) • x = 0 at hx
    change (2^(n+1) : ℕ) • x = 0
    rw [pow_succ',mul_smul,hx,smul_zero]
  have hc : Monotone (fun n => Nat.card (K n)) := fun i j hij =>
    Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective (hm hij))
  obtain ⟨N,hN⟩ := eventually_const_of_monotone_of_le _ hc (Nat.card S)
    (fun n => Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ K n)))
  obtain ⟨M,hM⟩ := card_quotient_range_nsmul_pow_succ (A := G)
  let k := max M N
  have hs : Nat.card (K (k+1)) = Nat.card (K k) :=
    (hN _ ((le_max_right M N).trans (Nat.le_succ k))).trans (hN k (le_max_right M N)).symm
  refine ⟨k,?_⟩
  change Nat.card (G ⧸ _) * Nat.card (K (k+1)) ≤ 2^(d+1) * (Nat.card (G ⧸ _) * Nat.card (K k))
  rw [hM k (le_max_left M N),hs,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)

/- The following meromorphic germ calculation is from the merged parent reduction.
Its proof there is private. We use the same factorization on a punctured neighborhood. -/
open Set
private theorem h3_dilation_int {L : ℂ → ℂ} (hf : MeromorphicAt L (1 : ℂ)) {d : ℤ}
    (hd : meromorphicOrderAt L 1 = (d : WithTop ℤ)) :
    Tendsto (fun x : ℝ ↦ ‖L (1 + 2 * (x : ℂ))‖ / ‖L (1 + (x : ℂ))‖)
      (nhdsWithin 0 (Ioi 0)) (nhds ((2 : ℝ) ^ d)) := by
  obtain ⟨g, hg, hg0, hLg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hd
  have hpath (b : ℝ) (hb : 0 < b) :
      Tendsto (fun x : ℝ ↦ (1 : ℂ) + (b : ℂ) * (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Continuous (fun x : ℝ ↦ (1 : ℂ) + (b : ℂ) * (x : ℂ)) := by fun_prop
      simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 < x at hx
      simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') (Complex.ofReal_ne_zero.mpr hx.ne')
  have h1 : Tendsto (fun x : ℝ ↦ (1:ℂ) + (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by simpa using hpath 1 zero_lt_one
  have h2 : Tendsto (fun x : ℝ ↦ (1:ℂ) + 2 * (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by simpa using hpath 2 zero_lt_two
  have hratio := ((hg.continuousAt.tendsto.comp (h2.mono_right nhdsWithin_le_nhds)).norm.div
    (hg.continuousAt.tendsto.comp (h1.mono_right nhdsWithin_le_nhds)).norm (norm_ne_zero_iff.mpr hg0)).const_mul ((2:ℝ)^d)
  simp only [div_self (norm_ne_zero_iff.mpr hg0), mul_one] at hratio
  apply hratio.congr'
  filter_upwards [h2.eventually hLg, h1.eventually hLg, self_mem_nhdsWithin] with x hx2 hx1 hx
  change 0 < x at hx
  change (2:ℝ)^d * (‖g (1 + 2 * (x:ℂ))‖ / ‖g (1+(x:ℂ))‖) = _
  rw [hx2, hx1]
  simp only [add_sub_cancel_left, smul_eq_mul, norm_mul, norm_zpow, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, mul_zpow]
  have hxd : x ^ d ≠ 0 := zpow_ne_zero _ hx.ne'
  field_simp

private theorem h3_dilation {L : ℂ → ℂ} (hf : MeromorphicAt L (1 : ℂ)) {d : ℕ}
    (hd : meromorphicOrderAt L 1 = (d : WithTop ℤ)) :
    Tendsto (fun x : ℝ ↦ ‖L (1 + 2 * (x : ℂ))‖ / ‖L (1 + (x : ℂ))‖)
      (nhdsWithin 0 (Ioi 0)) (nhds ((2 : ℝ)^d)) := by
  simpa using h3_dilation_int hf (d := (d:ℤ)) (by exact_mod_cast hd)

/-- At finite nonnegative analytic order, the frequent inequality is equivalent to one
certificate for the integral counts. No finite generation or Sha finiteness is needed. -/
theorem finite_test_iff (G S : Type*) [AddCommGroup G] [AddCommGroup S]
    {Q : ℕ → ℝ} {d : ℕ} (hQ : Tendsto Q atTop (𝓝 ((2:ℝ)^d))) :
    let C (n : ℕ) := Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (2^n)).range) *
      Nat.card {x : S // (2^n : ℕ) • x = 0}
    (∃ᶠ n in atTop, (C (n+1) : ℝ) / C n ≤ 3 * Q n) ↔
      ∃ k, C (k+1) ≤ 2^(d+1) * C k := by
  intro C
  obtain ⟨c,hc,hdiv⟩ := product_factors G S 2
  change ∀ n, C (n+1) = c n * C n at hc
  constructor
  · intro hf
    obtain ⟨k,hk | hz⟩ := frequent_forces_certificate (C := C)
      (fun n => descent_is_power G S n) hQ hf
    · exact ⟨k,hk⟩
    · exact ⟨k,by rw [hc k,hz,mul_zero,mul_zero]⟩
  · rintro ⟨k,hk⟩
    have hsep : ∀ᶠ n in atTop, (2:ℝ)^(d+1) < 3 * Q n := by
      apply (hQ.const_mul 3).eventually_const_lt
      rw [pow_succ]
      have hp : 0 < (2:ℝ)^d := by positivity
      linarith
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop k,hsep] with n hn hsep
    apply le_trans _ hsep.le
    by_cases hz : C n = 0
    · simp [hz]
    · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr
      exact_mod_cast propagates hc hdiv hk n hn

open WeierstrassCurve WeierstrassCurve.Affine
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1

/-- The central meromorphic germ of the rational elliptic L-function has finite
nonnegative order. This is the analytic input from modularity. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ d : ℕ, meromorphicOrderAt L 1 = (d : WithTop ℤ)

/-- The low analytic rank arithmetic input of Gross–Zagier and Kolyvagin,
together with finite generation of rational points. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (d : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = (d : WithTop ℤ) →
    d ≤ 1 → Module.Finite ℤ E.Point ∧ Module.finrank ℤ E.Point = d ∧ Finite E.tateShafarevich

/-- In analytic rank at least two, persistent strict growth past 2^(k+1) forces
central vanishing to order at least k+1. This is the remaining high-rank comparison. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ meromorphicOrderAt L 1 →
    let C (n : ℕ) := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) (2^n)).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    ∀ k : ℕ, 2 ≤ k → (∀ n, 2^(k+1) * C n < C (n+1)) →
      ((k+1 : ℕ) : WithTop ℤ) ≤ meromorphicOrderAt L 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1.H4 := by
  intro hreg hlow hhigh E _ L hL C t Q
  obtain ⟨d,hd⟩ := hreg E L hL
  have hQ : Tendsto Q atTop (𝓝 ((2:ℝ)^d)) :=
    (h3_dilation (hL.1 1) hd).comp dyadic_tendsto_zero_right
  apply (finite_test_iff E.Point E.tateShafarevich hQ).mpr
  by_cases hsmall : d ≤ 1
  · obtain ⟨hmw,hr,hfin⟩ := hlow E L d hL hd hsmall
    let := hmw
    let := hfin
    exact finite_sha_certificate E.Point E.tateShafarevich (d := d) (hr.trans_le (Nat.le_succ d))
  · have htwo : 2 ≤ d := by omega
    by_contra! hf
    have ht : (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by rw [hd]; exact_mod_cast htwo
    have hb := hhigh E L hL ht d htwo hf
    rw [hd] at hb
    have : d+1 ≤ d := by exact_mod_cast hb
    omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1_H4_R1
