import OMAStatements.S_mo_193556

/-!
Proof of `OMA.S_mo_193556.main` (MathOverflow #193556).

We establish:
1. For any coprime `f, g` in `K[[x, y]] = PowerSeries (PowerSeries K)`, at least one of `f, g`
   is `y`-regular (`map (IsLocalRing.residue (PowerSeries K)) ≠ 0`).
2. For `y`-regular `f` with Weierstrass polynomial `P_f` and multiplication matrix `M_g` of `g %ʷ f`
   on `AdjoinRoot P_f`:
   - `M_g.det ≠ 0`, proved via `Matrix.exists_mulVec_eq_zero_iff`, Gauss/UFD in `(PowerSeries K)[X]`,
     and the distinguished reduction `P_f mod (x) = y^d`.
   - `idealXOrder f g hf ≤ M_g.det.order.toNat` and
     `(PowerSeries.C PowerSeries.X) ^ n ∈ Ideal.span {f, g} ↔ idealXOrder f g hf ≤ n`,
     proved via Cramer's rule (`Matrix.mul_adjugate` / `Matrix.adjugate_mul`) in the DVR
     `PowerSeries K`.
   - When `g` is also `y`-regular, `M_g.det.order = (Polynomial.resultant P_f P_g).order`, proved by
     showing `(M_Q).det = Polynomial.resultant P Q` over a splitting field of `P` via an inductive
     block-triangular decomposition of `AdjoinRoot P`.
3. Strict improvement over the resultant bound for every field `K` via `f = y^3 - x`, `g = y^2 - x`,
   which satisfies `idealXOrder f g hf ≤ 1 < 2 = (resultant P_f P_g).order.toNat`.
-/

namespace OMA.P_mo_193556

open OMA.S_mo_193556 Polynomial PowerSeries

/-! ### Section 1: Divisibility and order in the DVR `PowerSeries K` -/

private lemma dvd_iff_order_le {K : Type} [Field K] {a b : PowerSeries K} :
    a ∣ b ↔ a.order ≤ b.order := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [PowerSeries.order_mul]
    exact le_self_add
  · intro hle
    by_cases hb : b = 0
    · subst hb
      exact dvd_zero a
    have ha : a ≠ 0 := by
      intro ha0
      subst ha0
      rw [PowerSeries.order_zero, top_le_iff, PowerSeries.order_eq_top] at hle
      exact hb hle
    have hnat : a.order.toNat ≤ b.order.toNat :=
      ENat.toNat_le_toNat hle (PowerSeries.order_eq_top.not.mpr hb)
    obtain ⟨u, hu⟩ := PowerSeries.isUnit_divided_by_X_pow_order ha
    refine ⟨PowerSeries.X ^ (b.order.toNat - a.order.toNat) *
      (↑(u⁻¹) : PowerSeries K) * b.divXPowOrder, ?_⟩
    calc b
        = PowerSeries.X ^ b.order.toNat * b.divXPowOrder :=
          (PowerSeries.X_pow_order_mul_divXPowOrder (f := b)).symm
      _ = PowerSeries.X ^ (a.order.toNat + (b.order.toNat - a.order.toNat)) *
          b.divXPowOrder := by
          rw [Nat.add_sub_of_le hnat]
      _ = (PowerSeries.X ^ a.order.toNat * (u : PowerSeries K)) *
          (PowerSeries.X ^ (b.order.toNat - a.order.toNat) *
            (↑(u⁻¹) : PowerSeries K) * b.divXPowOrder) := by
          rw [pow_add]
          have hmul : (u : PowerSeries K) * (↑(u⁻¹) : PowerSeries K) = 1 := u.mul_inv
          calc PowerSeries.X ^ a.order.toNat *
                PowerSeries.X ^ (b.order.toNat - a.order.toNat) * b.divXPowOrder
              = PowerSeries.X ^ a.order.toNat *
                PowerSeries.X ^ (b.order.toNat - a.order.toNat) *
                ((u : PowerSeries K) * (↑(u⁻¹) : PowerSeries K)) * b.divXPowOrder := by
                  rw [hmul, mul_one]
            _ = _ := by ring
      _ = a * (PowerSeries.X ^ (b.order.toNat - a.order.toNat) *
          (↑(u⁻¹) : PowerSeries K) * b.divXPowOrder) := by
          rw [hu, PowerSeries.X_pow_order_mul_divXPowOrder]

private lemma dvd_X_pow_mul_iff {K : Type} [Field K] {a b : PowerSeries K} (n : ℕ) :
    a ∣ PowerSeries.X ^ n * b ↔ a.order ≤ (n : ℕ∞) + b.order := by
  rw [dvd_iff_order_le, PowerSeries.order_mul, PowerSeries.order_X_pow]

private lemma le_order_sum {K : Type} [Field K] {ι : Type*} (s : Finset ι)
    (φ : ι → PowerSeries K) (m : ℕ∞) (h : ∀ i ∈ s, m ≤ (φ i).order) :
    m ≤ (∑ i ∈ s, φ i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (le_min (h a (Finset.mem_insert_self a s)) ?_)
      (PowerSeries.min_order_le_order_add _ _)
    exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private lemma C_X_dvd_iff_map_residue_eq_zero {K : Type} [Field K]
    (f : PowerSeries (PowerSeries K)) :
    PowerSeries.C PowerSeries.X ∣ f ↔ f.map (IsLocalRing.residue (PowerSeries K)) = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul]
    have hC : (PowerSeries.C (PowerSeries.X : PowerSeries K)).map
        (IsLocalRing.residue (PowerSeries K)) = 0 := by
      ext n
      simp only [PowerSeries.coeff_map, PowerSeries.coeff_C, map_zero]
      split_ifs
      · rw [IsLocalRing.residue_eq_zero_iff, PowerSeries.maximalIdeal_eq_span_X]
        exact Ideal.subset_span (Set.mem_singleton _)
      · exact map_zero _
    rw [hC, zero_mul]
  · intro hf
    have hcoeff : ∀ n : ℕ, PowerSeries.X ∣ PowerSeries.coeff n f := by
      intro n
      have h0 := congrArg (PowerSeries.coeff n) hf
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff,
        PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton] at h0
      exact h0
    choose q hq using hcoeff
    refine ⟨PowerSeries.mk q, ?_⟩
    ext n
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hq n]

private lemma part_A {K : Type} [Field K] (f g : PowerSeries (PowerSeries K))
    (hfg : IsRelPrime f g) :
    f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0 ∨
    g.map (IsLocalRing.residue (PowerSeries K)) ≠ 0 := by
  by_contra h
  push Not at h
  have hf : PowerSeries.C PowerSeries.X ∣ f := (C_X_dvd_iff_map_residue_eq_zero f).mpr h.1
  have hg : PowerSeries.C PowerSeries.X ∣ g := (C_X_dvd_iff_map_residue_eq_zero g).mpr h.2
  have hu : IsUnit (PowerSeries.C (PowerSeries.X : PowerSeries K) :
      PowerSeries (PowerSeries K)) := hfg hf hg
  rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C] at hu
  exact PowerSeries.X_prime.not_isUnit hu

/-! ### Section 2: Linking `PowerSeries A` modulo `f` with `AdjoinRoot P_f` -/

private lemma coe_mem_span_singleton_iff_dvd {K : Type} [Field K]
    {f : PowerSeries (PowerSeries K)} (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
    (r : (PowerSeries K)[X]) :
    (r : PowerSeries (PowerSeries K)) ∈ Ideal.span {f} ↔ f.weierstrassDistinguished hf ∣ r := by
  set P := f.weierstrassDistinguished hf
  set u := f.weierstrassUnit hf
  have hfac := f.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hf
  have hPmonic : P.Monic := hfac.isDistinguishedAt.monic
  have hu : IsUnit u := hfac.isUnit
  have hfeq : f = (P : PowerSeries (PowerSeries K)) * u := hfac.eq_mul
  set uinv : PowerSeries (PowerSeries K) := ↑(hu.unit⁻¹)
  have hu_mul : u * uinv = 1 := hu.mul_val_inv
  constructor
  · intro hr
    rw [Ideal.mem_span_singleton] at hr
    obtain ⟨q, hq⟩ := hr
    have hrem_deg : (-(r %ₘ P)).degree <
        (f.map (IsLocalRing.residue (PowerSeries K))).order.toNat := by
      rw [Polynomial.degree_neg]
      have h1 : (r %ₘ P).degree < P.degree := Polynomial.degree_modByMonic_lt r hPmonic
      have h2 : P.degree = (f.map (IsLocalRing.residue (PowerSeries K))).order.toNat := by
        rw [Polynomial.degree_eq_natDegree hPmonic.ne_zero, hfac.natDegree_eq_toNat_order_map]
      exact h2 ▸ h1
    have hdiv : PowerSeries.IsWeierstrassDivision (0 : PowerSeries (PowerSeries K)) f
        (q - uinv * ((r /ₘ P : (PowerSeries K)[X]) : PowerSeries (PowerSeries K))) (-(r %ₘ P)) := by
      refine ⟨hrem_deg, ?_⟩
      have hpoly : r = r %ₘ P + P * (r /ₘ P) := (Polynomial.modByMonic_add_div r P).symm
      have hcoe : (r : PowerSeries (PowerSeries K)) =
          ((r %ₘ P : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) +
            (P : PowerSeries (PowerSeries K)) *
              ((r /ₘ P : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) := by
        exact_mod_cast hpoly
      have hmul_u : f * uinv = (P : PowerSeries (PowerSeries K)) := by
        rw [hfeq, mul_assoc, hu_mul, mul_one]
      rw [Polynomial.coe_neg, mul_sub, ← mul_assoc, hmul_u, ← hq, hcoe]
      ring
    have hzero := (hdiv.eq_zero hf).2
    rw [neg_eq_zero, Polynomial.modByMonic_eq_zero_iff_dvd hPmonic] at hzero
    exact hzero
  · rintro ⟨s, hs⟩
    rw [Ideal.mem_span_singleton]
    refine ⟨uinv * (s : PowerSeries (PowerSeries K)), ?_⟩
    have hcoe : (r : PowerSeries (PowerSeries K)) =
        (P : PowerSeries (PowerSeries K)) * (s : PowerSeries (PowerSeries K)) := by
      exact_mod_cast hs
    rw [hcoe, hfeq]
    calc (P : PowerSeries (PowerSeries K)) * (s : PowerSeries (PowerSeries K))
        = (P : PowerSeries (PowerSeries K)) * (u * uinv) *
            (s : PowerSeries (PowerSeries K)) := by
            rw [hu_mul, mul_one]
      _ = (P : PowerSeries (PowerSeries K)) * u *
            (uinv * (s : PowerSeries (PowerSeries K))) := by
            ring

private lemma sub_coe_weierstrassMod_mem {K : Type} [Field K]
    {f : PowerSeries (PowerSeries K)} (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
    (a : PowerSeries (PowerSeries K)) :
    a - ((a %ʷ f : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) ∈ Ideal.span {f} := by
  rw [Ideal.mem_span_singleton]
  refine ⟨a /ʷ f, ?_⟩
  have h := a.eq_mul_weierstrassDiv_add_weierstrassMod hf
  rw [sub_eq_iff_eq_add]
  exact h

private lemma C_X_pow_mem_span_pair_iff {K : Type} [Field K]
    {f g : PowerSeries (PowerSeries K)} (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
    (n : ℕ) :
    (PowerSeries.C PowerSeries.X) ^ n ∈ Ideal.span {f, g} ↔
      ∃ bbar : AdjoinRoot (f.weierstrassDistinguished hf),
        AdjoinRoot.mk (f.weierstrassDistinguished hf) (g %ʷ f) * bbar =
          algebraMap (PowerSeries K) (AdjoinRoot (f.weierstrassDistinguished hf))
            (PowerSeries.X ^ n) := by
  set P := f.weierstrassDistinguished hf
  constructor
  · intro hmem
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    refine ⟨AdjoinRoot.mk P (b %ʷ f), ?_⟩
    rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk,
      ← coe_mem_span_singleton_iff_dvd hf]
    have hg := sub_coe_weierstrassMod_mem hf g
    have hb := sub_coe_weierstrassMod_mem hf b
    have hdiff : (((g %ʷ f) * (b %ʷ f) - Polynomial.C (PowerSeries.X ^ n) : (PowerSeries K)[X]) :
        PowerSeries (PowerSeries K)) =
        -(a * f) - (g - (g %ʷ f : PowerSeries (PowerSeries K))) * b -
          (g %ʷ f : PowerSeries (PowerSeries K)) * (b - (b %ʷ f : PowerSeries (PowerSeries K))) := by
      have hC : ((Polynomial.C (PowerSeries.X ^ n) : (PowerSeries K)[X]) :
          PowerSeries (PowerSeries K)) = (PowerSeries.C PowerSeries.X) ^ n := by
        rw [Polynomial.coe_C, map_pow]
      rw [Polynomial.coe_sub, Polynomial.coe_mul, hC, ← hab]
      ring
    rw [hdiff]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ ?_ ?_) ?_
    · exact neg_mem (Ideal.mul_mem_left _ a (Ideal.subset_span (Set.mem_singleton f)))
    · exact Ideal.mul_mem_right b _ hg
    · exact Ideal.mul_mem_left _ _ hb
  · rintro ⟨bbar, hbar⟩
    induction bbar using AdjoinRoot.induction_on with
    | ih r =>
      rw [← map_mul, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_mk,
        ← coe_mem_span_singleton_iff_dvd hf] at hbar
      have hC : ((Polynomial.C (PowerSeries.X ^ n) : (PowerSeries K)[X]) :
          PowerSeries (PowerSeries K)) = (PowerSeries.C PowerSeries.X) ^ n := by
        rw [Polynomial.coe_C, map_pow]
      rw [Polynomial.coe_sub, Polynomial.coe_mul, hC] at hbar
      have hspan_le : Ideal.span {f} ≤ Ideal.span {f, g} :=
        Ideal.span_mono (Set.singleton_subset_iff.mpr (by simp))
      have hg_mod : ((g %ʷ f : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) ∈
          Ideal.span {f, g} := by
        have hsub : g - ((g %ʷ f : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) ∈
            Ideal.span {f, g} := hspan_le (sub_coe_weierstrassMod_mem hf g)
        have hg_mem : g ∈ Ideal.span {f, g} := Ideal.subset_span (by simp)
        simpa using Ideal.sub_mem _ hg_mem hsub
      have hprod : ((g %ʷ f : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) *
          (r : PowerSeries (PowerSeries K)) ∈ Ideal.span {f, g} :=
        Ideal.mul_mem_right _ _ hg_mod
      simpa using Ideal.sub_mem _ hprod (hspan_le hbar)

/-! ### Section 3: Nonvanishing of `det M_g` -/

private lemma not_isUnit_coe_of_dvd_distinguished {K : Type} [Field K]
    {P h : (PowerSeries K)[X]} (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal (PowerSeries K)))
    (hdvd : h ∣ P) (hnu : ¬ IsUnit h) :
    ¬ IsUnit (h : PowerSeries (PowerSeries K)) := by
  intro hu
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe] at hu
  obtain ⟨h', hEq⟩ := hdvd
  set res := IsLocalRing.residue (PowerSeries K)
  have hmapP : P.map res = Polynomial.X ^ P.natDegree := hP.map_eq_X_pow
  have hmul : h.map res * h'.map res = Polynomial.X ^ P.natDegree := by
    rw [← Polynomial.map_mul, ← hEq, hmapP]
  have hp0 : (h.map res).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu
  have hq_ne : h'.map res ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact (Polynomial.monic_X_pow P.natDegree).ne_zero hmul.symm
  set j := (h'.map res).natTrailingDegree
  have hqj : (h'.map res).coeff j ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq_ne
  have hprod_j : (h.map res * h'.map res).coeff j = (h.map res).coeff 0 * (h'.map res).coeff j := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, j)]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hlt : x.2 < j := by
        rcases eq_or_lt_of_le (Nat.zero_le x.1) with h1 | h1
        · exfalso
          apply hne
          ext
          · exact h1.symm
          · omega
        · omega
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt, mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add j))
  have hprod_ne : (h.map res * h'.map res).coeff j ≠ 0 := by
    rw [hprod_j]
    exact mul_ne_zero hp0 hqj
  rw [hmul, Polynomial.coeff_X_pow] at hprod_ne
  have hj_eq : j = P.natDegree := by
    by_contra hne
    exact hprod_ne (if_neg hne)
  have hh'_deg : P.natDegree ≤ h'.natDegree := by
    calc P.natDegree = j := hj_eq.symm
      _ ≤ (h'.map res).natDegree := Polynomial.natTrailingDegree_le_natDegree _
      _ ≤ h'.natDegree := Polynomial.natDegree_map_le
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hEq
    exact hP.monic.ne_zero hEq
  have hh'_ne : h' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hEq
    exact hP.monic.ne_zero hEq
  have hdeg_sum : h.natDegree + h'.natDegree = P.natDegree := by
    rw [hEq, Polynomial.natDegree_mul hh_ne hh'_ne]
  have hh_deg0 : h.natDegree = 0 := by omega
  have hh_C : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh_deg0
  exact hnu (hh_C ▸ Polynomial.isUnit_C.mpr hu)

private lemma det_weierstrassMulMatrix_ne_zero {K : Type} [Field K]
    (f g : PowerSeries (PowerSeries K)) (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
    (hfg : IsRelPrime f g) :
    (weierstrassMulMatrix f g hf).det ≠ 0 := by
  intro hdet
  set P := f.weierstrassDistinguished hf
  have hfac := f.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hf
  have hPdist := hfac.isDistinguishedAt
  set b : Module.Basis (Fin P.natDegree) (PowerSeries K) (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis' hPdist.monic).basis
  set gbar : AdjoinRoot P := AdjoinRoot.mk P (g %ʷ f)
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let rbar : AdjoinRoot P := b.equivFun.symm v
  have hrbar_ne : rbar ≠ 0 := by
    intro h0
    apply hv_ne
    have h1 := congrArg b.equivFun h0
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    exact h1
  have hmul_zero : gbar * rbar = 0 := by
    apply b.equivFun.injective
    rw [map_zero]
    have hrepr : b.equivFun (gbar * rbar) =
        (weierstrassMulMatrix f g hf).mulVec (b.equivFun rbar) := by
      exact (LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul (PowerSeries K) _ gbar) rbar).symm
    have hbb : b.equivFun rbar = v := b.equivFun.apply_symm_apply v
    rw [hrepr, hbb]
    exact hv_zero
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective rbar
  rw [← hr] at hrbar_ne hmul_zero
  have hnot_dvd : ¬ P ∣ r := by
    rwa [← AdjoinRoot.mk_eq_zero]
  have hdvd_mul : P ∣ (g %ʷ f) * r := by
    rw [← AdjoinRoot.mk_eq_zero, map_mul]
    exact hmul_zero
  have hnot_rel : ¬ IsRelPrime P (g %ʷ f) := by
    intro hrel
    exact hnot_dvd (hrel.dvd_of_dvd_mul_left hdvd_mul)
  unfold IsRelPrime at hnot_rel
  push Not at hnot_rel
  obtain ⟨h, hhP, hhg, hhnu⟩ := hnot_rel
  have hhnu_ps : ¬ IsUnit (h : PowerSeries (PowerSeries K)) :=
    not_isUnit_coe_of_dvd_distinguished hPdist hhP hhnu
  have hhf : (h : PowerSeries (PowerSeries K)) ∣ f := by
    obtain ⟨s, hs⟩ := hhP
    refine ⟨(s : PowerSeries (PowerSeries K)) * f.weierstrassUnit hf, ?_⟩
    have hcoe : (P : PowerSeries (PowerSeries K)) =
        (h : PowerSeries (PowerSeries K)) * (s : PowerSeries (PowerSeries K)) := by
      exact_mod_cast hs
    calc f = (P : PowerSeries (PowerSeries K)) * f.weierstrassUnit hf := hfac.eq_mul
      _ = (h : PowerSeries (PowerSeries K)) *
          ((s : PowerSeries (PowerSeries K)) * f.weierstrassUnit hf) := by
          rw [hcoe, mul_assoc]
  have hhg_ps : (h : PowerSeries (PowerSeries K)) ∣ g := by
    obtain ⟨t, ht⟩ := hhg
    have hcoe : ((g %ʷ f : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) =
        (h : PowerSeries (PowerSeries K)) * (t : PowerSeries (PowerSeries K)) := by
      exact_mod_cast ht
    rw [g.eq_mul_weierstrassDiv_add_weierstrassMod hf]
    exact dvd_add (dvd_mul_of_dvd_left hhf _) ⟨(t : PowerSeries (PowerSeries K)), hcoe⟩
  exact hhnu_ps (hfg hhf hhg_ps)

/-! ### Section 4: Cramer's rule and the exact ideal `x`-order formula -/

private lemma inf_adjugate_order_le_det_order {K : Type} [Field K]
    {d : ℕ} (hd : 0 < d) (M : Matrix (Fin d) (Fin d) (PowerSeries K)) :
    (Finset.univ.inf fun p : Fin d × Fin d => (M.adjugate p.1 p.2).order) ≤ M.det.order := by
  set m := Finset.univ.inf fun p : Fin d × Fin d => (M.adjugate p.1 p.2).order
  let i₀ : Fin d := ⟨0, hd⟩
  have hdiag : M.det = ∑ k : Fin d, M i₀ k * M.adjugate k i₀ := by
    have h := congrFun (congrFun (Matrix.mul_adjugate M) i₀) i₀
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h.symm
  rw [hdiag]
  refine le_order_sum Finset.univ _ m fun k _ => ?_
  calc m ≤ (M.adjugate k i₀).order :=
        Finset.inf_le (f := fun p : Fin d × Fin d => (M.adjugate p.1 p.2).order)
          (Finset.mem_univ (k, i₀))
    _ ≤ (M i₀ k).order + (M.adjugate k i₀).order := le_add_self
    _ ≤ (M i₀ k * M.adjugate k i₀).order := PowerSeries.le_order_mul _ _

private lemma C_X_pow_mem_span_pair_iff_idealXOrder_le {K : Type} [Field K]
    (f g : PowerSeries (PowerSeries K)) (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
    (hfg : IsRelPrime f g) (n : ℕ) :
    (PowerSeries.C PowerSeries.X) ^ n ∈ Ideal.span {f, g} ↔ idealXOrder f g hf ≤ n := by
  set P := f.weierstrassDistinguished hf
  set d := P.natDegree
  set M : Matrix (Fin d) (Fin d) (PowerSeries K) := weierstrassMulMatrix f g hf
  have hfac := f.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hf
  have hdet : M.det ≠ 0 := det_weierstrassMulMatrix_ne_zero f g hf hfg
  by_cases hd0 : d = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hfac.isDistinguishedAt.monic hd0
    have hf_unit : IsUnit f := by
      have heq : f = (P : PowerSeries (PowerSeries K)) * f.weierstrassUnit hf := hfac.eq_mul
      rw [heq, hP1, Polynomial.coe_one, one_mul]
      exact hfac.isUnit
    have htop : Ideal.span ({f, g} : Set (PowerSeries (PowerSeries K))) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) hf_unit
    have hdet1 : M.det = 1 := by
      have : IsEmpty (Fin d) := hd0 ▸ Fin.isEmpty
      exact Matrix.det_isEmpty
    have hn0 : idealXOrder f g hf = 0 := by
      unfold idealXOrder
      change M.det.order.toNat - _ = 0
      rw [hdet1, PowerSeries.order_one, ENat.toNat_zero, Nat.zero_sub]
    rw [htop, hn0]
    simp
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  set m_enat := Finset.univ.inf fun p : Fin d × Fin d => (M.adjugate p.1 p.2).order
  have hm_le : m_enat ≤ M.det.order := inf_adjugate_order_le_det_order hd M
  have hdet_ne_top : M.det.order ≠ ⊤ := PowerSeries.order_eq_top.not.mpr hdet
  have hm_ne_top : m_enat ≠ ⊤ := ne_top_of_le_ne_top hdet_ne_top hm_le
  have hm_toNat_le : m_enat.toNat ≤ M.det.order.toNat := ENat.toNat_le_toNat hm_le hdet_ne_top
  have hm_coe : (m_enat.toNat : ℕ∞) = m_enat := ENat.natCast_toNat_eq_self.mpr hm_ne_top
  have hdet_coe : (M.det.order.toNat : ℕ∞) = M.det.order := PowerSeries.coe_toNat_order hdet
  set b : Module.Basis (Fin d) (PowerSeries K) (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis' hfac.isDistinguishedAt.monic).basis
  set gbar : AdjoinRoot P := AdjoinRoot.mk P (g %ʷ f)
  rw [C_X_pow_mem_span_pair_iff hf n]
  constructor
  · rintro ⟨bbar, hbbar⟩
    set B : Matrix (Fin d) (Fin d) (PowerSeries K) :=
      LinearMap.toMatrix b b (Algebra.lmul (PowerSeries K) _ bbar)
    have hMB : M * B =
        ((PowerSeries.X : PowerSeries K) ^ n) • (1 : Matrix (Fin d) (Fin d) (PowerSeries K)) := by
      have hcomp : Algebra.lmul (PowerSeries K) _ gbar ∘ₗ Algebra.lmul (PowerSeries K) _ bbar =
          ((PowerSeries.X : PowerSeries K) ^ n) •
            (LinearMap.id : AdjoinRoot P →ₗ[PowerSeries K] AdjoinRoot P) := by
        ext x
        change gbar * (bbar * x) = ((PowerSeries.X : PowerSeries K) ^ n) • x
        rw [← mul_assoc, hbbar, Algebra.smul_def]
      calc M * B
          = LinearMap.toMatrix b b
              (Algebra.lmul (PowerSeries K) _ gbar ∘ₗ Algebra.lmul (PowerSeries K) _ bbar) :=
            (LinearMap.toMatrix_comp b b b _ _).symm
        _ = LinearMap.toMatrix b b (((PowerSeries.X : PowerSeries K) ^ n) • LinearMap.id) := by
            rw [hcomp]
        _ = ((PowerSeries.X : PowerSeries K) ^ n) •
            (1 : Matrix (Fin d) (Fin d) (PowerSeries K)) := by
            rw [map_smul, LinearMap.toMatrix_id]
    have hCramer : M.det • B = ((PowerSeries.X : PowerSeries K) ^ n) • M.adjugate := by
      calc M.det • B
          = (M.det • (1 : Matrix (Fin d) (Fin d) (PowerSeries K))) * B := by
            rw [Matrix.smul_mul, Matrix.one_mul]
        _ = (M.adjugate * M) * B := by rw [Matrix.adjugate_mul]
        _ = M.adjugate * (M * B) := Matrix.mul_assoc _ _ _
        _ = M.adjugate * (((PowerSeries.X : PowerSeries K) ^ n) • 1) := by rw [hMB]
        _ = ((PowerSeries.X : PowerSeries K) ^ n) • M.adjugate := by
            rw [Matrix.mul_smul, Matrix.mul_one]
    have hnonempty : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
      ⟨(⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
    obtain ⟨p₀, _, hp₀⟩ := Finset.exists_mem_eq_inf Finset.univ hnonempty
      (fun p : Fin d × Fin d => (M.adjugate p.1 p.2).order)
    have hdvd_p0 : M.det ∣ PowerSeries.X ^ n * M.adjugate p₀.1 p₀.2 := by
      refine ⟨B p₀.1 p₀.2, ?_⟩
      have h := congrFun (congrFun hCramer p₀.1) p₀.2
      simpa [Matrix.smul_apply, smul_eq_mul] using h.symm
    rw [dvd_X_pow_mul_iff] at hdvd_p0
    change M.det.order.toNat - m_enat.toNat ≤ n
    rw [← hp₀] at hdvd_p0
    change M.det.order ≤ (n : ℕ∞) + m_enat at hdvd_p0
    rw [← hm_coe, ← hdet_coe, ← Nat.cast_add, Nat.cast_le] at hdvd_p0
    omega
  · intro hn
    change M.det.order.toNat - m_enat.toNat ≤ n at hn
    have hle_nat : M.det.order.toNat ≤ n + m_enat.toNat := by omega
    have hdvd_all : ∀ i j : Fin d, M.det ∣ PowerSeries.X ^ n * M.adjugate i j := by
      intro i j
      rw [dvd_X_pow_mul_iff]
      calc M.det.order
          = (M.det.order.toNat : ℕ∞) := hdet_coe.symm
        _ ≤ ((n + m_enat.toNat : ℕ) : ℕ∞) := Nat.cast_le.mpr hle_nat
        _ = (n : ℕ∞) + m_enat := by rw [Nat.cast_add, hm_coe]
        _ ≤ (n : ℕ∞) + (M.adjugate i j).order :=
            add_le_add_right (Finset.inf_le (f := fun p : Fin d × Fin d =>
              (M.adjugate p.1 p.2).order) (Finset.mem_univ (i, j))) _
    let B : Matrix (Fin d) (Fin d) (PowerSeries K) :=
      Matrix.of fun i j => (hdvd_all i j).choose
    have hCramer : M.det • B = ((PowerSeries.X : PowerSeries K) ^ n) • M.adjugate := by
      refine Matrix.ext fun i j => ?_
      simpa [B, Matrix.smul_apply, smul_eq_mul] using (hdvd_all i j).choose_spec.symm
    have hMB_scaled : M.det • (M * B) =
        M.det • (((PowerSeries.X : PowerSeries K) ^ n) •
          (1 : Matrix (Fin d) (Fin d) (PowerSeries K))) := by
      calc M.det • (M * B)
          = M * (M.det • B) := (Matrix.mul_smul M M.det B).symm
        _ = M * (((PowerSeries.X : PowerSeries K) ^ n) • M.adjugate) := by rw [hCramer]
        _ = ((PowerSeries.X : PowerSeries K) ^ n) • (M * M.adjugate) := Matrix.mul_smul _ _ _
        _ = ((PowerSeries.X : PowerSeries K) ^ n) • (M.det • 1) := by rw [Matrix.mul_adjugate]
        _ = M.det • (((PowerSeries.X : PowerSeries K) ^ n) • 1) := smul_comm _ _ _
    have hMB : M * B =
        ((PowerSeries.X : PowerSeries K) ^ n) • (1 : Matrix (Fin d) (Fin d) (PowerSeries K)) := by
      refine Matrix.ext fun i j => ?_
      have h := congrFun (congrFun hMB_scaled i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hdet h
    let bbar : AdjoinRoot P := b.equivFun.symm (B.mulVec (b.equivFun (1 : AdjoinRoot P)))
    refine ⟨bbar, ?_⟩
    apply b.equivFun.injective
    have hrepr : b.equivFun (gbar * bbar) = M.mulVec (b.equivFun bbar) :=
      (LinearMap.toMatrix_mulVec_repr b b (Algebra.lmul (PowerSeries K) _ gbar) bbar).symm
    rw [hrepr]
    have hbb : b.equivFun bbar = B.mulVec (b.equivFun (1 : AdjoinRoot P)) :=
      b.equivFun.apply_symm_apply _
    rw [hbb, Matrix.mulVec_mulVec, hMB, Matrix.smul_mulVec, Matrix.one_mulVec,
      Algebra.algebraMap_eq_smul_one, map_smul]

/-! ### Section 5: Resultant identity `(M_g.det).order = (Polynomial.resultant P_f P_g).order` -/

private lemma mul_divByMonic_X_sub_C {E : Type*} [Field E] (s : E[X]) (α : E) :
    (Polynomial.X - Polynomial.C α) * (s /ₘ (Polynomial.X - Polynomial.C α)) =
      s - Polynomial.C (s.eval α) := by
  have h := Polynomial.modByMonic_add_div s (Polynomial.X - Polynomial.C α)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  exact eq_sub_of_add_eq' h

private noncomputable def adjoinRootSplitEquiv {E : Type*} [Field E] {P P₁ : E[X]} {α : E}
    (hP : P = (Polynomial.X - Polynomial.C α) * P₁) :
    (AdjoinRoot P₁ × E) ≃ₗ[E] AdjoinRoot P :=
  let toLeft : AdjoinRoot P₁ →ₗ[E] AdjoinRoot P :=
    { toFun := Quotient.lift (fun r : E[X] => AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * r))
        (fun r₁ r₂ hr => by
          have hdvd : P₁ ∣ r₁ - r₂ := by
            rw [← AdjoinRoot.mk_eq_mk]
            exact Quotient.sound' hr
          obtain ⟨t, ht⟩ := hdvd
          rw [AdjoinRoot.mk_eq_mk, ← mul_sub, ht, ← mul_assoc, ← hP]
          exact dvd_mul_right P t)
      map_add' := fun x y => by
        induction x using AdjoinRoot.induction_on with
        | ih r₁ =>
          induction y using AdjoinRoot.induction_on with
          | ih r₂ =>
            change AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * (r₁ + r₂)) =
              AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * r₁) +
                AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * r₂)
            rw [mul_add, map_add]
      map_smul' := fun c x => by
        induction x using AdjoinRoot.induction_on with
        | ih r =>
          have hsmul : c • AdjoinRoot.mk P₁ r = AdjoinRoot.mk P₁ (Polynomial.C c * r) := by
            rw [map_mul, AdjoinRoot.mk_C, Algebra.smul_def]; rfl
          rw [hsmul]
          change AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * (Polynomial.C c * r)) =
            c • AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * r)
          rw [mul_left_comm, map_mul, AdjoinRoot.mk_C, Algebra.smul_def]
          rfl }
  let toLin : (AdjoinRoot P₁ × E) →ₗ[E] AdjoinRoot P :=
    LinearMap.coprod toLeft (Algebra.linearMap E (AdjoinRoot P))
  let invLeft : AdjoinRoot P →ₗ[E] AdjoinRoot P₁ :=
    { toFun := Quotient.lift (fun s : E[X] => AdjoinRoot.mk P₁ (s /ₘ (Polynomial.X - Polynomial.C α)))
        (fun s₁ s₂ hs => by
          have hdvd : P ∣ s₁ - s₂ := by
            rw [← AdjoinRoot.mk_eq_mk]
            exact Quotient.sound' hs
          obtain ⟨t, ht⟩ := hdvd
          have hsub : s₁ = s₂ + (Polynomial.X - Polynomial.C α) * (P₁ * t) := by
            rw [hP, mul_assoc] at ht
            exact eq_add_of_sub_eq' ht
          have heval : s₁.eval α = s₂.eval α := by
            rw [hsub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
          have hdiv : s₁ /ₘ (Polynomial.X - Polynomial.C α) =
              s₂ /ₘ (Polynomial.X - Polynomial.C α) + P₁ * t := by
            apply mul_left_cancel₀ (Polynomial.monic_X_sub_C α).ne_zero
            rw [mul_add, mul_divByMonic_X_sub_C, mul_divByMonic_X_sub_C, heval, hsub]
            ring
          rw [hdiv, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero])
      map_add' := fun x y => by
        induction x using AdjoinRoot.induction_on with
        | ih s₁ =>
          induction y using AdjoinRoot.induction_on with
          | ih s₂ =>
            have hadd : (s₁ + s₂) /ₘ (Polynomial.X - Polynomial.C α) =
                s₁ /ₘ (Polynomial.X - Polynomial.C α) + s₂ /ₘ (Polynomial.X - Polynomial.C α) := by
              apply mul_left_cancel₀ (Polynomial.monic_X_sub_C α).ne_zero
              rw [mul_add, mul_divByMonic_X_sub_C, mul_divByMonic_X_sub_C,
                mul_divByMonic_X_sub_C, Polynomial.eval_add, map_add]
              ring
            change AdjoinRoot.mk P₁ ((s₁ + s₂) /ₘ (Polynomial.X - Polynomial.C α)) =
              AdjoinRoot.mk P₁ (s₁ /ₘ (Polynomial.X - Polynomial.C α)) +
                AdjoinRoot.mk P₁ (s₂ /ₘ (Polynomial.X - Polynomial.C α))
            rw [hadd, map_add]
      map_smul' := fun c x => by
        induction x using AdjoinRoot.induction_on with
        | ih s =>
          have hsmul : c • AdjoinRoot.mk P s = AdjoinRoot.mk P (Polynomial.C c * s) := by
            rw [map_mul, AdjoinRoot.mk_C, Algebra.smul_def]; rfl
          rw [hsmul]
          have hmul : (Polynomial.C c * s) /ₘ (Polynomial.X - Polynomial.C α) =
              Polynomial.C c * (s /ₘ (Polynomial.X - Polynomial.C α)) := by
            apply mul_left_cancel₀ (Polynomial.monic_X_sub_C α).ne_zero
            rw [mul_divByMonic_X_sub_C, mul_left_comm, mul_divByMonic_X_sub_C,
              Polynomial.eval_mul, Polynomial.eval_C, map_mul]
            ring
          change AdjoinRoot.mk P₁ ((Polynomial.C c * s) /ₘ (Polynomial.X - Polynomial.C α)) =
            c • AdjoinRoot.mk P₁ (s /ₘ (Polynomial.X - Polynomial.C α))
          rw [hmul, map_mul, AdjoinRoot.mk_C, Algebra.smul_def]
          rfl }
  let invRight : AdjoinRoot P →ₗ[E] E :=
    (AdjoinRoot.liftAlgHom P (AlgHom.id E E) α (by
      rw [hP, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C]
      simp)).toLinearMap
  let invLin : AdjoinRoot P →ₗ[E] (AdjoinRoot P₁ × E) := LinearMap.prod invLeft invRight
  LinearEquiv.ofLinearMap toLin invLin
    (LinearMap.ext fun x => by
      induction x using AdjoinRoot.induction_on with
      | ih s =>
        change AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) *
            (s /ₘ (Polynomial.X - Polynomial.C α))) +
          algebraMap E (AdjoinRoot P) (s.eval α) = AdjoinRoot.mk P s
        rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_add,
          mul_divByMonic_X_sub_C, sub_add_cancel])
    (LinearMap.ext fun x => by
      rcases x with ⟨y, c⟩
      induction y using AdjoinRoot.induction_on with
      | ih r =>
        have hdiv : ((Polynomial.X - Polynomial.C α) * r + Polynomial.C c) /ₘ
            (Polynomial.X - Polynomial.C α) = r := by
          apply mul_left_cancel₀ (Polynomial.monic_X_sub_C α).ne_zero
          rw [mul_divByMonic_X_sub_C]
          simp
        apply Prod.ext
        · change AdjoinRoot.mk P₁
            (((Polynomial.X - Polynomial.C α) * r + Polynomial.C c) /ₘ
              (Polynomial.X - Polynomial.C α)) = AdjoinRoot.mk P₁ r
          rw [hdiv]
        · change ((Polynomial.X - Polynomial.C α) * r + Polynomial.C c).eval α = c
          simp)

private lemma det_lmul_adjoinRoot_splitting {E : Type*} [Field E] :
    ∀ (d : ℕ) (P Q : E[X]) (hP : P.Monic), P.natDegree = d → P.Splits →
      (LinearMap.toMatrix (AdjoinRoot.powerBasis' hP).basis (AdjoinRoot.powerBasis' hP).basis
        (Algebra.lmul E (AdjoinRoot P) (AdjoinRoot.mk P Q))).det =
        (P.roots.map Q.eval).prod
  | 0, P, Q, hP, hdeg, _ => by
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP hdeg
    have : IsEmpty (Fin (AdjoinRoot.powerBasis' hP).dim) := by
      change IsEmpty (Fin P.natDegree)
      exact hdeg ▸ Fin.isEmpty
    rw [Matrix.det_isEmpty]
    simp [hP1]
  | d + 1, P, Q, hP, hdeg, hSplit => by
    have hcard : P.roots.card = d + 1 := by
      rw [← hSplit.natDegree_eq_card_roots, hdeg]
    have hne : P.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard
      omega
    obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
    have hroot : P.IsRoot α := (Polynomial.mem_roots hP.ne_zero).mp hα
    obtain ⟨P₁, hPeq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hP₁_monic : P₁.Monic :=
      Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C α) (hPeq ▸ hP)
    have hP₁_deg : P₁.natDegree = d := by
      have h1 : P.natDegree = (Polynomial.X - Polynomial.C α).natDegree + P₁.natDegree := by
        rw [hPeq, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C α).ne_zero hP₁_monic.ne_zero]
      rw [Polynomial.natDegree_X_sub_C, hdeg] at h1
      omega
    have hP₁_split : P₁.Splits := hSplit.of_dvd hP.ne_zero ⟨Polynomial.X - Polynomial.C α, by
      rw [hPeq, mul_comm]⟩
    have hroots : P.roots = α ::ₘ P₁.roots := by
      rw [hPeq, Polynomial.roots_mul (hPeq ▸ hP.ne_zero), Polynomial.roots_X_sub_C]
      rfl
    let e := adjoinRootSplitEquiv hPeq
    let b₁ : Module.Basis (Fin P₁.natDegree) E (AdjoinRoot P₁) :=
      (AdjoinRoot.powerBasis' hP₁_monic).basis
    let b₂ := Module.Basis.singleton Unit E
    let bProd : Module.Basis (Fin P₁.natDegree ⊕ Unit) E (AdjoinRoot P₁ × E) := b₁.prod b₂
    let f_op : AdjoinRoot P →ₗ[E] AdjoinRoot P :=
      Algebra.lmul E (AdjoinRoot P) (AdjoinRoot.mk P Q)
    let g_op : (AdjoinRoot P₁ × E) →ₗ[E] (AdjoinRoot P₁ × E) :=
      e.symm.toLinearMap ∘ₗ f_op ∘ₗ e.toLinearMap
    have hdet_eq : (LinearMap.toMatrix (AdjoinRoot.powerBasis' hP).basis
        (AdjoinRoot.powerBasis' hP).basis f_op).det =
        (LinearMap.toMatrix bProd bProd g_op).det := by
      rw [LinearMap.det_toMatrix, LinearMap.det_toMatrix]
      exact (LinearMap.det_conj f_op e.symm).symm
    have hgop_left : ∀ y : AdjoinRoot P₁,
        g_op (y, 0) = (AdjoinRoot.mk P₁ Q * y, 0) := by
      intro y
      induction y using AdjoinRoot.induction_on with
      | ih r =>
        have h1 : e (AdjoinRoot.mk P₁ r, 0) =
            AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * r) := by
          change AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * r) +
            algebraMap E (AdjoinRoot P) 0 = _
          rw [map_zero, add_zero]
        have h2 : f_op (e (AdjoinRoot.mk P₁ r, 0)) =
            AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * (Q * r)) := by
          rw [h1]
          change AdjoinRoot.mk P Q * AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * r) = _
          rw [← map_mul]
          congr 1
          ring
        have h3 : e.symm (AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * (Q * r))) =
            (AdjoinRoot.mk P₁ (Q * r), 0) := by
          apply e.injective
          rw [e.apply_symm_apply]
          change AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * (Q * r)) =
            AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * (Q * r)) +
              algebraMap E (AdjoinRoot P) 0
          rw [map_zero, add_zero]
        change e.symm (f_op (e (AdjoinRoot.mk P₁ r, 0))) = _
        rw [h2, h3, map_mul]
    have hgop_right_snd : (g_op (0, 1)).2 = Q.eval α := by
      have h1 : e (0, 1) = (1 : AdjoinRoot P) := by
        change AdjoinRoot.mk P ((Polynomial.X - Polynomial.C α) * 0) +
          algebraMap E (AdjoinRoot P) 1 = 1
        simp
      have h2 : f_op (e (0, 1)) = AdjoinRoot.mk P Q := by
        rw [h1]
        change AdjoinRoot.mk P Q * 1 = _
        rw [mul_one]
      change (e.symm (f_op (e (0, 1)))).2 = Q.eval α
      rw [h2]
      change Q.eval α = Q.eval α
      rfl
    let M₁ : Matrix (Fin P₁.natDegree) (Fin P₁.natDegree) E :=
      LinearMap.toMatrix b₁ b₁ (Algebra.lmul E (AdjoinRoot P₁) (AdjoinRoot.mk P₁ Q))
    let B : Matrix (Fin P₁.natDegree) Unit E :=
      Matrix.of fun i _ => b₁.repr (g_op (0, 1)).1 i
    let D : Matrix Unit Unit E := Matrix.of fun _ _ => Q.eval α
    have hmat : LinearMap.toMatrix bProd bProd g_op = Matrix.fromBlocks M₁ B 0 D := by
      ext u v
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          simp only [Matrix.fromBlocks_apply₁₁, M₁, LinearMap.toMatrix_apply, bProd,
            Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr, Function.comp_apply,
            Sum.elim_inl, Module.Basis.prod_repr_inl]
          rw [hgop_left]
          rfl
        | inr u' =>
          simp only [Matrix.fromBlocks_apply₁₂, B, Matrix.of_apply, LinearMap.toMatrix_apply,
            bProd, Module.Basis.prod_apply, LinearMap.coe_inr, Function.comp_apply, Sum.elim_inr,
            Module.Basis.prod_repr_inl, b₂, Module.Basis.singleton_apply]
      | inr u' =>
        cases v with
        | inl j =>
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, LinearMap.toMatrix_apply,
            bProd, Module.Basis.prod_apply, LinearMap.coe_inl, Function.comp_apply, Sum.elim_inl,
            Module.Basis.prod_repr_inr]
          rw [hgop_left]
          simp
        | inr v' =>
          simp only [Matrix.fromBlocks_apply₂₂, D, Matrix.of_apply, LinearMap.toMatrix_apply,
            bProd, Module.Basis.prod_apply, LinearMap.coe_inr, Function.comp_apply, Sum.elim_inr,
            Module.Basis.prod_repr_inr, b₂, Module.Basis.singleton_apply,
            Module.Basis.singleton_repr]
          exact hgop_right_snd
    rw [hdet_eq, hmat, Matrix.det_fromBlocks_zero₂₁, hroots, Multiset.map_cons,
      Multiset.prod_cons, mul_comm]
    have hD : D.det = Q.eval α := by
      rw [Matrix.det_unique]
      rfl
    have hM1 : M₁.det = (P₁.roots.map Q.eval).prod :=
      det_lmul_adjoinRoot_splitting d P₁ Q hP₁_monic hP₁_deg hP₁_split
    rw [hD, hM1]

private lemma toMatrix_lmul_adjoinRoot_apply {R : Type*} [CommRing R]
    {P : R[X]} (hP : P.Monic) (Q : R[X]) (i j : Fin P.natDegree) :
    LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hP) (AdjoinRoot.powerBasisAux' hP)
      (Algebra.lmul R (AdjoinRoot P) (AdjoinRoot.mk P Q)) i j =
      ((Q * Polynomial.X ^ (j : ℕ)) %ₘ P).coeff (i : ℕ) := by
  rw [LinearMap.toMatrix_apply, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have hbasis : AdjoinRoot.powerBasisAux' hP j = AdjoinRoot.root P ^ (j : ℕ) :=
    (AdjoinRoot.powerBasis' hP).basis_eq_pow j
  change (AdjoinRoot.modByMonicHom hP
    (AdjoinRoot.mk P Q * AdjoinRoot.powerBasisAux' hP j)).coeff (i : ℕ) = _
  rw [hbasis, ← AdjoinRoot.mk_X, ← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk]

private lemma det_lmul_adjoinRoot_eq_resultant {R : Type*} [CommRing R] [IsDomain R]
    (P Q : R[X]) (hP : P.Monic) :
    (LinearMap.toMatrix (AdjoinRoot.powerBasis' hP).basis (AdjoinRoot.powerBasis' hP).basis
      (Algebra.lmul R (AdjoinRoot P) (AdjoinRoot.mk P Q))).det =
      Polynomial.resultant P Q := by
  let L := FractionRing R
  let E := (P.map (algebraMap R L)).SplittingField
  let φ : R →+* E := (algebraMap L E).comp (algebraMap R L)
  have hφ : Function.Injective φ :=
    (algebraMap L E).injective.comp (IsFractionRing.injective R L)
  apply hφ
  have hP_deg : (P.map φ).natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective hφ P
  have hQ_deg : (Q.map φ).natDegree = Q.natDegree := Polynomial.natDegree_map_eq_of_injective hφ Q
  have hP_split : (P.map φ).Splits := by
    have : P.map φ = (P.map (algebraMap R L)).map (algebraMap L E) := by
      rw [Polynomial.map_map]
    rw [this]
    exact Polynomial.SplittingField.splits _
  have hP_monic : (P.map φ).Monic := hP.map φ
  have hres : φ (Polynomial.resultant P Q) = ((P.map φ).roots.map (Q.map φ).eval).prod := by
    rw [← Polynomial.resultant_map_map P Q P.natDegree Q.natDegree φ, ← hP_deg, ← hQ_deg,
      Polynomial.resultant_eq_prod_eval (P.map φ) (Q.map φ) (Q.map φ).natDegree le_rfl hP_split,
      hP_monic.leadingCoeff, one_pow, one_mul]
  rw [hres, ← det_lmul_adjoinRoot_splitting (P.map φ).natDegree (P.map φ) (Q.map φ)
    hP_monic rfl hP_split]
  set bR : Module.Basis (Fin P.natDegree) R (AdjoinRoot P) := AdjoinRoot.powerBasisAux' hP
  set bE : Module.Basis (Fin (P.map φ).natDegree) E (AdjoinRoot (P.map φ)) :=
    AdjoinRoot.powerBasisAux' hP_monic
  change φ (LinearMap.toMatrix bR bR (Algebra.lmul R (AdjoinRoot P) (AdjoinRoot.mk P Q))).det =
    (LinearMap.toMatrix bE bE
      (Algebra.lmul E (AdjoinRoot (P.map φ)) (AdjoinRoot.mk (P.map φ) (Q.map φ)))).det
  rw [RingHom.map_det]
  let e : Fin P.natDegree ≃ Fin (P.map φ).natDegree := finCongr hP_deg.symm
  rw [← Matrix.det_reindex_self e]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, bR, bE]
  rw [toMatrix_lmul_adjoinRoot_apply hP Q (e.symm i) (e.symm j),
    toMatrix_lmul_adjoinRoot_apply hP_monic (Q.map φ) i j]
  have hi : (e.symm i : ℕ) = (i : ℕ) := rfl
  have hj : (e.symm j : ℕ) = (j : ℕ) := rfl
  rw [hi, hj, ← Polynomial.coeff_map, Polynomial.map_modByMonic φ hP, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]

private lemma det_order_eq_resultant_order {K : Type} [Field K]
    (f g : PowerSeries (PowerSeries K))
    (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
    (hg : g.map (IsLocalRing.residue (PowerSeries K)) ≠ 0) :
    (weierstrassMulMatrix f g hf).det.order =
      (Polynomial.resultant (f.weierstrassDistinguished hf)
        (g.weierstrassDistinguished hg)).order := by
  set P := f.weierstrassDistinguished hf
  set Q := g.weierstrassDistinguished hg
  set ug := g.weierstrassUnit hg
  have hfac_f := f.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hf
  have hfac_g := g.isWeierstrassFactorization_weierstrassDistinguished_weierstrassUnit hg
  have hug : IsUnit ug := hfac_g.isUnit
  set uginv : PowerSeries (PowerSeries K) := ↑(hug.unit⁻¹)
  set b : Module.Basis (Fin P.natDegree) (PowerSeries K) (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis' hfac_f.isDistinguishedAt.monic).basis
  set r₁ : (PowerSeries K)[X] := ug %ʷ f
  set r₂ : (PowerSeries K)[X] := uginv %ʷ f
  have hmk_g : AdjoinRoot.mk P (g %ʷ f) = AdjoinRoot.mk P Q * AdjoinRoot.mk P r₁ := by
    rw [← map_mul, AdjoinRoot.mk_eq_mk, ← coe_mem_span_singleton_iff_dvd hf]
    have hdiff : ((g %ʷ f - Q * r₁ : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) =
        -(g - (g %ʷ f : PowerSeries (PowerSeries K))) +
          (Q : PowerSeries (PowerSeries K)) * (ug - (r₁ : PowerSeries (PowerSeries K))) := by
      rw [Polynomial.coe_sub, Polynomial.coe_mul, hfac_g.eq_mul]
      ring
    rw [hdiff]
    exact Ideal.add_mem _ (neg_mem (sub_coe_weierstrassMod_mem hf g))
      (Ideal.mul_mem_left _ _ (sub_coe_weierstrassMod_mem hf ug))
  have hmk_unit : AdjoinRoot.mk P r₁ * AdjoinRoot.mk P r₂ = 1 := by
    rw [← map_mul, ← map_one (AdjoinRoot.mk P), AdjoinRoot.mk_eq_mk,
      ← coe_mem_span_singleton_iff_dvd hf]
    have hinv : ug * uginv = 1 := hug.mul_val_inv
    have hdiff : ((r₁ * r₂ - 1 : (PowerSeries K)[X]) : PowerSeries (PowerSeries K)) =
        -(ug - (r₁ : PowerSeries (PowerSeries K))) * uginv -
          (r₁ : PowerSeries (PowerSeries K)) *
            (uginv - (r₂ : PowerSeries (PowerSeries K))) := by
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one, ← hinv]
      ring
    rw [hdiff]
    exact Ideal.sub_mem _
      (Ideal.mul_mem_right _ _ (neg_mem (sub_coe_weierstrassMod_mem hf ug)))
      (Ideal.mul_mem_left _ _ (sub_coe_weierstrassMod_mem hf uginv))
  set MQ : Matrix (Fin P.natDegree) (Fin P.natDegree) (PowerSeries K) :=
    LinearMap.toMatrix b b (Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P Q))
  set M₁ : Matrix (Fin P.natDegree) (Fin P.natDegree) (PowerSeries K) :=
    LinearMap.toMatrix b b (Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P r₁))
  set M₂ : Matrix (Fin P.natDegree) (Fin P.natDegree) (PowerSeries K) :=
    LinearMap.toMatrix b b (Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P r₂))
  have hMg_eq : weierstrassMulMatrix f g hf = MQ * M₁ := by
    have hcomp : Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P (g %ʷ f)) =
        Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P Q) ∘ₗ
          Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P r₁) := by
      ext x
      simp [hmk_g, mul_assoc]
    change LinearMap.toMatrix b b (Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P (g %ʷ f))) = _
    rw [hcomp, LinearMap.toMatrix_comp b b b]
  have hM12 : M₁ * M₂ = 1 := by
    have hcomp : Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P r₁) ∘ₗ
        Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk P r₂) = LinearMap.id := by
      ext x
      simp [← mul_assoc, hmk_unit]
    rw [← LinearMap.toMatrix_comp b b b, hcomp, LinearMap.toMatrix_id]
  have hdet_u : IsUnit M₁.det := by
    refine isUnit_iff_exists_inv.mpr ⟨M₂.det, ?_⟩
    rw [← Matrix.det_mul, hM12, Matrix.det_one]
  rw [hMg_eq, Matrix.det_mul, PowerSeries.order_mul, PowerSeries.order_zero_of_unit hdet_u,
    add_zero]
  exact congrArg PowerSeries.order
    (det_lmul_adjoinRoot_eq_resultant P Q hfac_f.isDistinguishedAt.monic)

/-! ### Section 6: Strict improvement witness `f = y^3 - x`, `g = y^2 - x` -/

private lemma isDistinguished_X_pow_sub_C_X {K : Type} [Field K] {k : ℕ} (hk : 1 ≤ k) :
    (Polynomial.X ^ k - Polynomial.C (PowerSeries.X : PowerSeries K)).IsDistinguishedAt
      (IsLocalRing.maximalIdeal (PowerSeries K)) := by
  have hdeg_lt : (Polynomial.C (PowerSeries.X : PowerSeries K)).degree <
      (Polynomial.X ^ k : (PowerSeries K)[X]).degree := by
    rw [Polynomial.degree_X_pow]
    calc (Polynomial.C (PowerSeries.X : PowerSeries K)).degree
        ≤ 0 := Polynomial.degree_C_le
      _ < (k : WithBot ℕ) := by exact_mod_cast hk
  have hmonic : (Polynomial.X ^ k - Polynomial.C (PowerSeries.X : PowerSeries K)).Monic :=
    (Polynomial.monic_X_pow k).sub_of_left hdeg_lt
  have hnatdeg : (Polynomial.X ^ k - Polynomial.C (PowerSeries.X : PowerSeries K)).natDegree = k := by
    have hd : (Polynomial.X ^ k - Polynomial.C (PowerSeries.X : PowerSeries K)).degree =
        (k : WithBot ℕ) := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt, Polynomial.degree_X_pow]
    exact Polynomial.natDegree_eq_of_degree_eq_some hd
  refine ⟨⟨fun {i} hi => ?_⟩, hmonic⟩
  rw [hnatdeg] at hi
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_neg hi.ne, zero_sub, neg_mem_iff,
    Polynomial.coeff_C, PowerSeries.maximalIdeal_eq_span_X]
  split_ifs
  · exact Ideal.subset_span (Set.mem_singleton _)
  · exact Ideal.zero_mem _

private lemma part_C (K : Type) [Field K] :
    ∃ (f g : PowerSeries (PowerSeries K))
      (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
      (hg : g.map (IsLocalRing.residue (PowerSeries K)) ≠ 0),
      IsRelPrime f g ∧
      idealXOrder f g hf <
        (Polynomial.resultant (f.weierstrassDistinguished hf)
          (g.weierstrassDistinguished hg)).order.toNat := by
  let Pf : (PowerSeries K)[X] := Polynomial.X ^ 3 - Polynomial.C PowerSeries.X
  let Pg : (PowerSeries K)[X] := Polynomial.X ^ 2 - Polynomial.C PowerSeries.X
  let f : PowerSeries (PowerSeries K) := PowerSeries.X ^ 3 - PowerSeries.C PowerSeries.X
  let g : PowerSeries (PowerSeries K) := PowerSeries.X ^ 2 - PowerSeries.C PowerSeries.X
  have hfac_f : f.IsWeierstrassFactorization Pf 1 := by
    refine ⟨isDistinguished_X_pow_sub_C_X (k := 3) (by omega), isUnit_one, ?_⟩
    simp [f, Pf]
  have hfac_g : g.IsWeierstrassFactorization Pg 1 := by
    refine ⟨isDistinguished_X_pow_sub_C_X (k := 2) (by omega), isUnit_one, ?_⟩
    simp [g, Pg]
  have hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0 := hfac_f.map_ne_zero
  have hg : g.map (IsLocalRing.residue (PowerSeries K)) ≠ 0 := hfac_g.map_ne_zero
  have hPf_eq : f.weierstrassDistinguished hf = Pf := (hfac_f.unique hf).1.symm
  have hPg_eq : g.weierstrassDistinguished hg = Pg := (hfac_g.unique hg).1.symm
  have hu1y : IsUnit (1 - PowerSeries.X : PowerSeries (PowerSeries K)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, PowerSeries.constantCoeff_X,
      sub_zero]
    exact isUnit_one
  have hkey : PowerSeries.X * g - f = PowerSeries.C PowerSeries.X * (1 - PowerSeries.X) := by
    simp only [f, g]
    ring
  have hrel : IsRelPrime f g := by
    intro h hhf hhg
    have hhx : h ∣ PowerSeries.C PowerSeries.X := by
      have h1 : h ∣ PowerSeries.X * g - f := dvd_sub (dvd_mul_of_dvd_right hhg _) hhf
      rw [hkey] at h1
      exact (hu1y.dvd_mul_right).mp h1
    obtain ⟨h', hh'⟩ := hhx
    have hconst : (PowerSeries.X : PowerSeries K) =
        PowerSeries.constantCoeff h * PowerSeries.constantCoeff h' := by
      have := congrArg PowerSeries.constantCoeff hh'
      simpa using this
    rcases PowerSeries.X_irreducible.isUnit_or_isUnit hconst with hu | hu'
    · exact PowerSeries.isUnit_iff_constantCoeff.mpr hu
    · exfalso
      have hhu' : IsUnit h' := PowerSeries.isUnit_iff_constantCoeff.mpr hu'
      have hxh : PowerSeries.C PowerSeries.X ∣ h :=
        ⟨(↑(hhu'.unit⁻¹) : PowerSeries (PowerSeries K)), by
          rw [hh', mul_assoc, hhu'.mul_val_inv, mul_one]⟩
      have hxf : PowerSeries.C PowerSeries.X ∣ f := hxh.trans hhf
      rw [C_X_dvd_iff_map_residue_eq_zero] at hxf
      exact hf hxf
  have hCx_mem : (PowerSeries.C PowerSeries.X) ^ 1 ∈ Ideal.span {f, g} := by
    rw [pow_one]
    have h1 : PowerSeries.X * g - f ∈ Ideal.span {f, g} :=
      Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.subset_span (by simp))
    have h2 : (↑(hu1y.unit⁻¹) : PowerSeries (PowerSeries K)) * (PowerSeries.X * g - f) ∈
        Ideal.span {f, g} := Ideal.mul_mem_left _ _ h1
    rw [hkey, mul_left_comm, hu1y.val_inv_mul, mul_one] at h2
    exact h2
  have hn0_le : idealXOrder f g hf ≤ 1 :=
    (C_X_pow_mem_span_pair_iff_idealXOrder_le f g hf hrel 1).mp hCx_mem
  have hres_eq : Polynomial.resultant Pf Pg =
      PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    have hPf_deg : Pf.natDegree = 3 := by
      have hlt : (Polynomial.C (PowerSeries.X : PowerSeries K)).degree <
          (Polynomial.X ^ 3 : (PowerSeries K)[X]).degree := by
        rw [Polynomial.degree_X_pow]
        calc (Polynomial.C (PowerSeries.X : PowerSeries K)).degree ≤ 0 := Polynomial.degree_C_le
          _ < ((3 : ℕ) : WithBot ℕ) := by decide
      have hd : Pf.degree = ((3 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      exact Polynomial.natDegree_eq_of_degree_eq_some hd
    rw [← det_lmul_adjoinRoot_eq_resultant Pf Pg hfac_f.isDistinguishedAt.monic]
    set b : Module.Basis (Fin Pf.natDegree) (PowerSeries K) (AdjoinRoot Pf) :=
      AdjoinRoot.powerBasisAux' hfac_f.isDistinguishedAt.monic
    change (LinearMap.toMatrix b b (Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk Pf Pg))).det = _
    let e : Fin Pf.natDegree ≃ Fin 3 := finCongr hPf_deg
    rw [← Matrix.det_reindex_self e]
    set M3 := (LinearMap.toMatrix b b
      (Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk Pf Pg))).reindex e e
    have hPf_d : Pf.degree = ((3 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hfac_f.isDistinguishedAt.monic.ne_zero, hPf_deg]
    have hmod0 : (Pg * Polynomial.X ^ 0) %ₘ Pf = Pg := by
      rw [pow_zero, mul_one]
      refine (Polynomial.modByMonic_eq_self_iff hfac_f.isDistinguishedAt.monic).mpr ?_
      have hPg_deg : Pg.degree ≤ ((2 : ℕ) : WithBot ℕ) := by
        refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
        · rw [Polynomial.degree_X_pow]
        · exact le_trans Polynomial.degree_C_le (by decide)
      rw [hPf_d]
      exact lt_of_le_of_lt hPg_deg (by decide)
    have hmod1 : (Pg * Polynomial.X ^ 1) %ₘ Pf =
        Polynomial.C PowerSeries.X - Polynomial.C PowerSeries.X * Polynomial.X := by
      have hsplit : Pg * Polynomial.X ^ 1 =
          Pf * 1 + (Polynomial.C PowerSeries.X - Polynomial.C PowerSeries.X * Polynomial.X) := by
        simp only [Pf, Pg]; ring
      have hzero : (Pf * 1) %ₘ Pf = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hfac_f.isDistinguishedAt.monic).mpr
          (dvd_mul_right Pf 1)
      rw [hsplit, Polynomial.add_modByMonic, hzero, zero_add]
      refine (Polynomial.modByMonic_eq_self_iff hfac_f.isDistinguishedAt.monic).mpr ?_
      have hr_deg : (Polynomial.C (PowerSeries.X : PowerSeries K) -
          Polynomial.C PowerSeries.X * Polynomial.X).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
        refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans Polynomial.degree_C_le (by decide)
        · exact le_trans (Polynomial.degree_mul_le _ _) (by
            rw [Polynomial.degree_X]
            exact add_le_add Polynomial.degree_C_le le_rfl)
      rw [hPf_d]
      exact lt_of_le_of_lt hr_deg (by decide)
    have hmod2 : (Pg * Polynomial.X ^ 2) %ₘ Pf =
        Polynomial.C PowerSeries.X * Polynomial.X -
          Polynomial.C PowerSeries.X * Polynomial.X ^ 2 := by
      have hsplit : Pg * Polynomial.X ^ 2 =
          Pf * Polynomial.X +
            (Polynomial.C PowerSeries.X * Polynomial.X -
              Polynomial.C PowerSeries.X * Polynomial.X ^ 2) := by
        simp only [Pf, Pg]; ring
      have hzero : (Pf * Polynomial.X) %ₘ Pf = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hfac_f.isDistinguishedAt.monic).mpr
          (dvd_mul_right Pf Polynomial.X)
      rw [hsplit, Polynomial.add_modByMonic, hzero, zero_add]
      refine (Polynomial.modByMonic_eq_self_iff hfac_f.isDistinguishedAt.monic).mpr ?_
      have hr_deg : (Polynomial.C (PowerSeries.X : PowerSeries K) * Polynomial.X -
          Polynomial.C PowerSeries.X * Polynomial.X ^ 2).degree ≤ ((2 : ℕ) : WithBot ℕ) := by
        refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.degree_mul_le _ _) (by
            rw [Polynomial.degree_X]
            exact le_trans (add_le_add Polynomial.degree_C_le le_rfl) (by decide))
        · exact le_trans (Polynomial.degree_mul_le _ _) (by
            rw [Polynomial.degree_X_pow]
            exact add_le_add Polynomial.degree_C_le le_rfl)
      rw [hPf_d]
      exact lt_of_le_of_lt hr_deg (by decide)
    have hM3 : M3 = !![-PowerSeries.X, PowerSeries.X, 0;
                       0, -PowerSeries.X, PowerSeries.X;
                       1, 0, -PowerSeries.X] := by
      refine Matrix.ext fun i j => ?_
      have hentry : M3 i j = ((Pg * Polynomial.X ^ (j : ℕ)) %ₘ Pf).coeff (i : ℕ) := by
        simp only [M3, Matrix.reindex_apply, Matrix.submatrix_apply, b]
        rw [toMatrix_lmul_adjoinRoot_apply hfac_f.isDistinguishedAt.monic Pg (e.symm i) (e.symm j)]
        rfl
      rw [hentry]
      fin_cases j
      · dsimp
        rw [hmod0]
        fin_cases i <;> simp [Pg, Polynomial.coeff_X_pow]
      · dsimp
        rw [hmod1]
        fin_cases i <;> simp [Polynomial.coeff_X]
      · dsimp
        rw [hmod2]
        fin_cases i <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [hM3, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val]
    ring
  have hord2 : (Polynomial.resultant Pf Pg).order = ((2 : ℕ) : ℕ∞) := by
    rw [hres_eq, PowerSeries.order_eq_nat]
    refine ⟨?_, ?_⟩
    · simp [PowerSeries.coeff_X_pow]
    · intro i hi
      interval_cases i <;> simp [PowerSeries.coeff_X_pow]
  refine ⟨f, g, hf, hg, hrel, ?_⟩
  rw [hPf_eq, hPg_eq, hord2]
  simpa using Nat.lt_of_le_of_lt hn0_le (by omega : 1 < 2)

end OMA.P_mo_193556

theorem OMA.solution : type_of% @OMA.S_mo_193556.main := by
  refine ⟨fun K _ f g hfg => OMA.P_mo_193556.part_A f g hfg, ?_,
    fun K _ => OMA.P_mo_193556.part_C K⟩
  intro K _ f g hf hfg
  refine ⟨OMA.P_mo_193556.det_weierstrassMulMatrix_ne_zero f g hf hfg,
    Nat.sub_le _ _,
    fun n => OMA.P_mo_193556.C_X_pow_mem_span_pair_iff_idealXOrder_le f g hf hfg n,
    fun hg => OMA.P_mo_193556.det_order_eq_resultant_order f g hf hg⟩
