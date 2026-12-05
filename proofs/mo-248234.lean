import OMAStatements.S_mo_248234
import Mathlib

namespace OMA_mo_248234

open MvPowerSeries

abbrev PS (n : ℕ) := MvPowerSeries (Fin n) ℂ

private lemma constantCoeff_X_eq_zero {n : ℕ} (i : Fin n) :
    constantCoeff (X i : PS n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_X i

private lemma constantCoeff_smul {n : ℕ} (c : ℂ) (f : PS n) :
    constantCoeff (c • f) = c * constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, map_smul, smul_eq_mul, coeff_zero_eq_constantCoeff_apply]

private lemma constantCoeff_map_eq_zero {n : ℕ} (σ : PS n ≃ₐ[ℂ] PS n) {f : PS n}
    (hf : constantCoeff f = 0) : constantCoeff (σ f) = 0 := by
  by_contra h
  have hu : IsUnit (σ f) :=
    isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)
  have hu' : IsUnit f := by
    have := hu.map σ.symm.toRingHom
    simpa using this
  have h0 : IsUnit (constantCoeff f) := isUnit_iff_constantCoeff.mp hu'
  rw [hf] at h0
  exact not_isUnit_zero h0

private lemma eq_zero_of_degree_eq_zero {n : ℕ} {d : Fin n →₀ ℕ} (hd : d.degree = 0) : d = 0 := by
  ext i
  have hsum : ∑ j ∈ d.support, d j = 0 := by
    simpa [Finsupp.degree_apply] using hd
  by_cases hi : i ∈ d.support
  · exact Finset.sum_eq_zero_iff.mp hsum i hi
  · exact Finsupp.notMem_support_iff.mp hi

private lemma one_le_order_of_constantCoeff_eq_zero {n : ℕ} {f : PS n}
    (hf : constantCoeff f = 0) : ((1 : ℕ) : ℕ∞) ≤ f.order := by
  apply nat_le_order
  intro d hd
  have hd0 : d = 0 := eq_zero_of_degree_eq_zero (Nat.lt_one_iff.mp hd)
  subst hd0
  simpa [coeff_zero_eq_constantCoeff_apply] using hf

private lemma order_add_ge {n : ℕ} {k : ℕ} {f g : PS n}
    (hf : (k : ℕ∞) ≤ f.order) (hg : (k : ℕ∞) ≤ g.order) :
    (k : ℕ∞) ≤ (f + g).order := by
  apply nat_le_order
  intro d hd
  have h1 : coeff d f = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hf)
  have h2 : coeff d g = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hg)
  rw [map_add, h1, h2, add_zero]

private lemma order_sub_ge {n : ℕ} {k : ℕ} {f g : PS n}
    (hf : (k : ℕ∞) ≤ f.order) (hg : (k : ℕ∞) ≤ g.order) :
    (k : ℕ∞) ≤ (f - g).order := by
  apply nat_le_order
  intro d hd
  have h1 : coeff d f = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hf)
  have h2 : coeff d g = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hg)
  rw [map_sub, h1, h2, sub_zero]

private lemma order_smul_ge {n : ℕ} {k : ℕ} (c : ℂ) {f : PS n}
    (hf : (k : ℕ∞) ≤ f.order) : (k : ℕ∞) ≤ (c • f).order := by
  apply nat_le_order
  intro d hd
  have h1 : coeff d f = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hf)
  rw [map_smul, h1, smul_zero]

private lemma order_sum_ge {n : ℕ} {ι : Type*} {s : Finset ι} {k : ℕ} {f : ι → PS n}
    (hf : ∀ i ∈ s, (k : ℕ∞) ≤ (f i).order) :
    (k : ℕ∞) ≤ (∑ i ∈ s, f i).order := by
  apply nat_le_order
  intro d hd
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi =>
    coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) (hf i hi))

private noncomputable def factorX {n : ℕ} (r : PS n) (i : Fin n) : PS n :=
  fun e => if ∀ j : Fin n, j < i → e j = 0 then coeff (e + Finsupp.single i 1) r else 0

private lemma sum_X_mul_factorX {n : ℕ} {r : PS n} (hr : constantCoeff r = 0) :
    ∑ i : Fin n, (X i : PS n) * factorX r i = r := by
  classical
  ext e
  rw [map_sum]
  by_cases he : e = 0
  · subst he
    rw [coeff_zero_eq_constantCoeff_apply, hr]
    exact Finset.sum_eq_zero fun i _ => coeff_zero_X_mul (factorX r i) i
  · have hsupp : e.support.Nonempty := Finsupp.support_nonempty_iff.mpr he
    set i₀ := e.support.min' hsupp
    have hi₀_mem : i₀ ∈ e.support := Finset.min'_mem e.support hsupp
    have hi₀_ne : e i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀_mem
    have hi₀_min : ∀ j : Fin n, j < i₀ → e j = 0 := by
      intro j hj
      by_contra hne
      have hj_mem : j ∈ e.support := Finsupp.mem_support_iff.mpr hne
      exact not_le_of_gt hj (Finset.min'_le e.support j hj_mem)
    rw [Finset.sum_eq_single i₀]
    · have hle : Finsupp.single i₀ 1 ≤ e := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr hi₀_ne
      rw [X_def, coeff_monomial_mul, if_pos hle, one_mul, coeff_apply]
      simp only [factorX]
      rw [if_pos]
      · rw [tsub_add_cancel_of_le hle]
      · intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj), tsub_zero]
        exact hi₀_min j hj
    · intro i _ hne
      rw [X_def, coeff_monomial_mul]
      split_ifs with hle
      · rw [one_mul, coeff_apply]
        simp only [factorX]
        rw [if_neg]
        intro hlt
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have hei : 1 ≤ e i := Finsupp.single_le_iff.mp hle
          have := hi₀_min i hlt'
          omega
        · have h0 := hlt i₀ hgt'
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hgt'), tsub_zero] at h0
          exact hi₀_ne h0
      · rfl
    · intro hnot
      exact (hnot (Finset.mem_univ i₀)).elim

private lemma order_factorX {n : ℕ} {k : ℕ} {r : PS n}
    (hr : ((k + 1 : ℕ) : ℕ∞) ≤ r.order) (i : Fin n) :
    (k : ℕ∞) ≤ (factorX r i).order := by
  classical
  apply nat_le_order
  intro e he
  rw [coeff_apply]
  simp only [factorX]
  split_ifs with h
  · apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ hr
    have hdeg : (e + Finsupp.single i 1).degree = e.degree + 1 := by
      simp [map_add, Finsupp.degree_single]
    rw [hdeg]
    exact Nat.cast_lt.mpr (Nat.add_lt_add_right he 1)
  · rfl

private lemma order_map_ge_of_order_ge {n : ℕ} (τ : PS n →ₐ[ℂ] PS n)
    (hτ : ∀ i, constantCoeff (τ (X i)) = 0) :
    ∀ (k : ℕ) (r : PS n), (k : ℕ∞) ≤ r.order → (k : ℕ∞) ≤ (τ r).order
  | 0, _, _ => zero_le
  | k + 1, r, hr => by
    have hr0 : constantCoeff r = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      apply coeff_of_lt_order
      refine lt_of_lt_of_le ?_ hr
      simp
    have hsplit : r = ∑ i : Fin n, (X i : PS n) * factorX r i :=
      (sum_X_mul_factorX hr0).symm
    rw [hsplit, map_sum]
    apply order_sum_ge
    intro i _
    rw [map_mul]
    have h1 : ((1 : ℕ) : ℕ∞) ≤ (τ (X i)).order := one_le_order_of_constantCoeff_eq_zero (hτ i)
    have h2 : (k : ℕ∞) ≤ (τ (factorX r i)).order :=
      order_map_ge_of_order_ge τ hτ k (factorX r i) (order_factorX hr i)
    have hmul : (τ (X i)).order + (τ (factorX r i)).order ≤ (τ (X i) * τ (factorX r i)).order :=
      le_order_mul
    have hsum : ((k + 1 : ℕ) : ℕ∞) ≤ (τ (X i)).order + (τ (factorX r i)).order := by
      calc ((k + 1 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) + (k : ℕ∞) := by
            rw [Nat.cast_add, add_comm]
        _ ≤ (τ (X i)).order + (τ (factorX r i)).order := add_le_add h1 h2
    exact le_trans hsum hmul

private lemma algHom_eq_of_X_eq {n : ℕ} {τ₁ τ₂ : PS n →ₐ[ℂ] PS n}
    (h1 : ∀ i, constantCoeff (τ₁ (X i)) = 0)
    (h2 : ∀ i, constantCoeff (τ₂ (X i)) = 0)
    (hX : ∀ i, τ₁ (X i) = τ₂ (X i)) :
    τ₁ = τ₂ := by
  have hpoly : ∀ p : MvPolynomial (Fin n) ℂ, τ₁ p.toMvPowerSeries = τ₂ p.toMvPowerSeries := by
    intro p
    have hcomp : τ₁.comp (MvPolynomial.coeToMvPowerSeries.algHom ℂ) =
        τ₂.comp (MvPolynomial.coeToMvPowerSeries.algHom ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hX i
    exact DFunLike.congr_fun hcomp p
  ext f e
  set k := e.degree + 1
  set p : PS n := (f.truncTotal k).toMvPowerSeries
  set r : PS n := f - p
  have hr : (k : ℕ∞) ≤ r.order := by
    apply nat_le_order
    intro d hd
    rw [map_sub]
    have hp : coeff d p = coeff d f := by
      change MvPolynomial.coeff d (f.truncTotal k) = coeff d f
      exact coeff_truncTotal f hd
    rw [hp, sub_self]
  have hτ₁r : coeff e (τ₁ r) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self e.degree))
      (order_map_ge_of_order_ge τ₁ h1 k r hr))
  have hτ₂r : coeff e (τ₂ r) = 0 :=
    coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self e.degree))
      (order_map_ge_of_order_ge τ₂ h2 k r hr))
  have hf : f = p + r := by ring
  rw [hf, map_add, map_add, map_add, map_add, hτ₁r, hτ₂r, add_zero, add_zero, hpoly (f.truncTotal k)]

private noncomputable def linLift (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] PS n where
  toFun v := ∑ i : Fin n, v i • (X i : PS n)
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

private noncomputable def linProj (n : ℕ) : PS n →ₗ[ℂ] (Fin n → ℂ) where
  toFun f i := coeff (Finsupp.single i 1) f
  map_add' f g := by ext i; simp
  map_smul' c f := by ext i; simp

private lemma linProj_linLift {n : ℕ} (v : Fin n → ℂ) : linProj n (linLift n v) = v := by
  classical
  ext i
  simp [linProj, linLift, map_sum, map_smul, coeff_index_single_X]

private lemma constantCoeff_linLift {n : ℕ} (v : Fin n → ℂ) :
    constantCoeff (linLift n v) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [linLift, map_sum, map_smul, coeff_zero_X]

private lemma eq_single_one_of_degree_eq_one {n : ℕ} {d : Fin n →₀ ℕ} (hd : d.degree = 1) :
    ∃ i : Fin n, d = Finsupp.single i 1 := by
  have hne : d ≠ 0 := by
    intro h0
    simp [h0] at hd
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hdi_pos : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hsum : ∑ j ∈ d.support, d j = 1 := by simpa [Finsupp.degree_apply] using hd
  have hdi_le : d i ≤ 1 := by
    calc d i ≤ ∑ j ∈ d.support, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      _ = 1 := hsum
  have hdi_eq : d i = 1 := le_antisymm hdi_le hdi_pos
  refine ⟨i, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp [hdi_eq]
  · rw [Finsupp.single_eq_of_ne hj]
    by_contra hj0
    have hj_mem : j ∈ d.support := Finsupp.mem_support_iff.mpr hj0
    have hpair : d i + d j ≤ ∑ k ∈ d.support, d k := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ d.support := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> assumption
      calc d i + d j = ∑ k ∈ ({i, j} : Finset (Fin n)), d k := by
            rw [Finset.sum_pair (Ne.symm hj)]
        _ ≤ ∑ k ∈ d.support, d k := Finset.sum_le_sum_of_subset hsub
    omega

private lemma two_le_order_sub_linLift {n : ℕ} {f : PS n} (hf : constantCoeff f = 0) :
    ((2 : ℕ) : ℕ∞) ≤ (f - linLift n (linProj n f)).order := by
  apply nat_le_order
  intro d hd
  rw [map_sub]
  have hlt : d.degree = 0 ∨ d.degree = 1 := by omega
  rcases hlt with h0 | h1
  · have hd0 : d = 0 := eq_zero_of_degree_eq_zero h0
    subst hd0
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hf,
      constantCoeff_linLift, sub_self]
  · obtain ⟨i, rfl⟩ := eq_single_one_of_degree_eq_one h1
    change linProj n f i - linProj n (linLift n (linProj n f)) i = 0
    rw [linProj_linLift, sub_self]

private lemma order_F_sub_self_mul {n : ℕ} (F : PS n →ₐ[ℂ] PS n)
    (hF : ∀ i, constantCoeff (F (X i)) = 0)
    {p q : ℕ} {a b : PS n}
    (ha : (p : ℕ∞) ≤ a.order) (hb : (q : ℕ∞) ≤ b.order)
    (hFa : ((p + 1 : ℕ) : ℕ∞) ≤ (F a - a).order)
    (hFb : ((q + 1 : ℕ) : ℕ∞) ≤ (F b - b).order) :
    ((p + q + 1 : ℕ) : ℕ∞) ≤ (F (a * b) - a * b).order := by
  have hdecomp : F (a * b) - a * b = (F a - a) * F b + a * (F b - b) := by
    rw [map_mul]; ring
  rw [hdecomp]
  apply order_add_ge
  · have hFb_ord : (q : ℕ∞) ≤ (F b).order := order_map_ge_of_order_ge F hF q b hb
    have hcast : ((p + q + 1 : ℕ) : ℕ∞) = ((p + 1 : ℕ) : ℕ∞) + (q : ℕ∞) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [hcast]
    exact le_trans (add_le_add hFa hFb_ord) le_order_mul
  · have hcast : ((p + q + 1 : ℕ) : ℕ∞) = (p : ℕ∞) + ((q + 1 : ℕ) : ℕ∞) := by
      rw [← Nat.cast_add, add_assoc]
    rw [hcast]
    exact le_trans (add_le_add ha hFb) le_order_mul

private lemma order_X_pow_ge {n : ℕ} (i : Fin n) (m : ℕ) :
    (m : ℕ∞) ≤ ((X i : PS n) ^ m).order := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : ((1 : ℕ) : ℕ∞) ≤ (X i : PS n).order :=
      one_le_order_of_constantCoeff_eq_zero (constantCoeff_X_eq_zero i)
    rw [Nat.cast_add]
    exact le_trans (add_le_add ih h1) le_order_mul

private lemma order_F_sub_self_X_pow {n : ℕ} (F : PS n →ₐ[ℂ] PS n)
    (hF : ∀ i, constantCoeff (F (X i)) = 0)
    (hF2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (F (X i) - X i).order)
    (i : Fin n) (m : ℕ) :
    ((m + 1 : ℕ) : ℕ∞) ≤ (F ((X i : PS n) ^ m) - (X i : PS n) ^ m).order := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : ((1 : ℕ) : ℕ∞) ≤ (X i : PS n).order :=
      one_le_order_of_constantCoeff_eq_zero (constantCoeff_X_eq_zero i)
    exact order_F_sub_self_mul F hF (order_X_pow_ge i m) h1 ih (hF2 i)

private lemma order_F_sub_self_monomial {n : ℕ} (F : PS n →ₐ[ℂ] PS n)
    (hF : ∀ i, constantCoeff (F (X i)) = 0)
    (hF2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (F (X i) - X i).order)
    (e : Fin n →₀ ℕ) :
    ((e.degree + 1 : ℕ) : ℕ∞) ≤ (F (monomial e (1 : ℂ)) - monomial e (1 : ℂ)).order := by
  classical
  have hprod : (monomial e (1 : ℂ) : PS n) = ∏ i ∈ e.support, (X i : PS n) ^ (e i) := by
    rw [monomial_one_eq, Finsupp.prod]
  rw [hprod, Finsupp.degree_apply]
  suffices ∀ s : Finset (Fin n),
      (((∑ i ∈ s, e i) : ℕ) : ℕ∞) ≤ (∏ i ∈ s, (X i : PS n) ^ (e i)).order ∧
      (((∑ i ∈ s, e i) + 1 : ℕ) : ℕ∞) ≤
        (F (∏ i ∈ s, (X i : PS n) ^ (e i)) - ∏ i ∈ s, (X i : PS n) ^ (e i)).order by
    exact (this e.support).2
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_add]
      exact le_trans (add_le_add (order_X_pow_ge a (e a)) ih.1) le_order_mul
    · exact order_F_sub_self_mul F hF (order_X_pow_ge a (e a)) ih.1
        (order_F_sub_self_X_pow F hF hF2 a (e a)) ih.2

private lemma order_F_sub_self_homogeneous {n : ℕ} (F : PS n →ₐ[ℂ] PS n)
    (hF : ∀ i, constantCoeff (F (X i)) = 0)
    (hF2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (F (X i) - X i).order)
    (d : ℕ) (f : PS n) :
    ((d + 1 : ℕ) : ℕ∞) ≤ (F (f.homogeneousComponent d) - f.homogeneousComponent d).order := by
  classical
  set p := f.homogeneousComponent d
  set s : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_lt (d + 1)).toFinset
  have hp_eq : p = ∑ e ∈ s, (coeff e p) • (monomial e (1 : ℂ) : PS n) := by
    ext e
    rw [map_sum]
    by_cases he : e ∈ s
    · rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne
        simp [coeff_monomial, Ne.symm hne]
      · intro hnot
        exact (hnot he).elim
    · have hge : d + 1 ≤ e.degree := by
        simpa [s] using he
      have hcoeff0 : coeff e p = 0 := by
        simp only [p, coeff_homogeneousComponent]
        rw [if_neg (by omega)]
      rw [hcoeff0]
      symm
      apply Finset.sum_eq_zero
      intro e' he'
      have hne : e ≠ e' := fun h => he (h ▸ he')
      simp [coeff_monomial, hne]
  rw [hp_eq, map_sum, ← Finset.sum_sub_distrib]
  apply order_sum_ge
  intro e _
  rw [map_smul, ← smul_sub]
  by_cases hdeg : e.degree = d
  · rw [← hdeg]
    exact order_smul_ge (coeff e p) (order_F_sub_self_monomial F hF hF2 e)
  · have hcoeff0 : coeff e p = 0 := by
      simp only [p, coeff_homogeneousComponent, if_neg hdeg]
    rw [hcoeff0, zero_smul, order_zero]
    exact le_top

private lemma order_F_sub_self {n : ℕ} (F : PS n →ₐ[ℂ] PS n)
    (hF : ∀ i, constantCoeff (F (X i)) = 0)
    (hF2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (F (X i) - X i).order)
    {d : ℕ} {f : PS n} (hf : (d : ℕ∞) ≤ f.order) :
    ((d + 1 : ℕ) : ℕ∞) ≤ (F f - f).order := by
  set p := f.homogeneousComponent d
  set r := f - p
  have hr : ((d + 1 : ℕ) : ℕ∞) ≤ r.order := by
    apply nat_le_order
    intro e he
    rw [map_sub]
    by_cases hdeg : e.degree = d
    · simp [p, coeff_homogeneousComponent, hdeg]
    · have hlt : e.degree < d := by omega
      have hfe : coeff e f = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) hf)
      simp [p, coeff_homogeneousComponent, hdeg, hfe]
  have hsplit : F f - f = (F p - p) + (F r - r) := by
    have : f = p + r := by ring
    conv_lhs => rw [this, map_add]
    ring
  rw [hsplit]
  exact order_add_ge
    (order_F_sub_self_homogeneous F hF hF2 d f)
    (order_sub_ge (order_map_ge_of_order_ge F hF (d + 1) r hr) hr)

private noncomputable def invRem {n : ℕ} (F : PS n →ₐ[ℂ] PS n) (g : PS n) : ℕ → PS n
  | 0 => g
  | d + 1 => invRem F g d - F ((invRem F g d).homogeneousComponent d)

private lemma order_invRem {n : ℕ} (F : PS n →ₐ[ℂ] PS n)
    (hF : ∀ i, constantCoeff (F (X i)) = 0)
    (hF2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (F (X i) - X i).order)
    (g : PS n) : ∀ d : ℕ, (d : ℕ∞) ≤ (invRem F g d).order
  | 0 => zero_le
  | d + 1 => by
    have ih := order_invRem F hF hF2 g d
    set r := invRem F g d
    set h := r.homogeneousComponent d
    have hsplit : invRem F g (d + 1) = (r - h) - (F h - h) := by
      simp only [invRem, r, h]; ring
    rw [hsplit]
    have hrh : ((d + 1 : ℕ) : ℕ∞) ≤ (r - h).order := by
      apply nat_le_order
      intro e he
      rw [map_sub]
      by_cases hdeg : e.degree = d
      · simp [h, coeff_homogeneousComponent, hdeg]
      · have hlt : e.degree < d := by omega
        have hre : coeff e r = 0 := coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hlt) ih)
        simp [h, coeff_homogeneousComponent, hdeg, hre]
    exact order_sub_ge hrh (order_F_sub_self_homogeneous F hF hF2 d r)

private lemma invRem_telescope {n : ℕ} (F : PS n →ₐ[ℂ] PS n) (g : PS n) :
    ∀ k : ℕ, g - F (∑ d ∈ Finset.range k, (invRem F g d).homogeneousComponent d) = invRem F g k
  | 0 => by simp [invRem]
  | k + 1 => by
    rw [Finset.sum_range_succ, map_add, sub_add_eq_sub_sub, invRem_telescope F g k]
    rfl

private lemma bijective_of_order_sub_X_ge_two {n : ℕ} (F : PS n →ₐ[ℂ] PS n)
    (hF : ∀ i, constantCoeff (F (X i)) = 0)
    (hF2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (F (X i) - X i).order) :
    Function.Bijective F := by
  constructor
  · intro f₁ f₂ hEq
    by_contra hne
    set f := f₁ - f₂
    have hfne : f ≠ 0 := sub_ne_zero.mpr hne
    have hFf : F f = 0 := by rw [map_sub, hEq, sub_self]
    have hfin : (f.order.toNat : ℕ∞) = f.order := (ne_zero_iff_order_finite).mp hfne
    set d := f.order.toNat
    have hle : ((d + 1 : ℕ) : ℕ∞) ≤ (F f - f).order :=
      order_F_sub_self F hF hF2 (le_of_eq hfin)
    rw [hFf, zero_sub] at hle
    have hneg : (-f).order = f.order := by
      apply le_antisymm
      · apply le_order
        intro e he
        have := coeff_of_lt_order (f := -f) he
        rw [map_neg, neg_eq_zero] at this
        exact this
      · apply le_order
        intro e he
        rw [map_neg, coeff_of_lt_order he, neg_zero]
    rw [hneg, ← hfin, Nat.cast_le] at hle
    omega
  · intro g
    let h : PS n := fun e => coeff e (invRem F g e.degree)
    refine ⟨h, ?_⟩
    ext e
    set k := e.degree + 1
    set s : PS n := ∑ d ∈ Finset.range k, (invRem F g d).homogeneousComponent d
    have hhs : (k : ℕ∞) ≤ (h - s).order := by
      apply nat_le_order
      intro d hd
      rw [map_sub, map_sum]
      have hsum : ∑ j ∈ Finset.range k, coeff d ((invRem F g j).homogeneousComponent j) =
          coeff d (invRem F g d.degree) := by
        rw [Finset.sum_eq_single d.degree]
        · simp [coeff_homogeneousComponent]
        · intro j _ hj
          simp [coeff_homogeneousComponent, Ne.symm hj]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr hd)).elim
      rw [hsum]
      exact sub_self _
    have hFhs : coeff e (F (h - s)) = 0 :=
      coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self e.degree))
        (order_map_ge_of_order_ge F hF k (h - s) hhs))
    have hrem : coeff e (invRem F g k) = 0 :=
      coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self e.degree))
        (order_invRem F hF hF2 g k))
    have h1 : coeff e (F h) = coeff e (F s) := by
      rw [map_sub, map_sub, sub_eq_zero] at hFhs
      exact hFhs
    have h2 : coeff e g = coeff e (F s) := by
      have htel := invRem_telescope F g k
      have := congr_arg (coeff e) htel
      rw [map_sub, hrem, sub_eq_zero] at this
      exact this
    rw [h1, h2]

private lemma exists_eigenbasis_of_involution {n : ℕ}
    (T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (hT : ∀ v, T (T v) = v) :
    ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (ε : Fin n → ℂ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, T (b i) = ε i • b i := by
  let V₁ : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (T - LinearMap.id)
  let V₂ : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (T + LinearMap.id)
  have hdisj : Disjoint V₁ V₂ := by
    rw [Submodule.disjoint_def]
    intro v hv₁ hv₂
    have h1 : T v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv₁)
    have h2 : T v + v = 0 := LinearMap.mem_ker.mp hv₂
    rw [h1] at h2
    ext i
    have hi := congr_fun h2 i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢
    linear_combination hi / 2
  have hcodisj : Codisjoint V₁ V₂ := by
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro v
    refine ⟨(2 : ℂ)⁻¹ • (v + T v), (2 : ℂ)⁻¹ • (v - T v), ?_, ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, hT]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply]
      ring
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hT]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
      ring
    · ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  have hcompl : IsCompl V₁ V₂ := ⟨hdisj, hcodisj⟩
  let d₁ := Module.finrank ℂ V₁
  let d₂ := Module.finrank ℂ V₂
  have hdim : d₁ + d₂ = n := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at hsum
    exact hsum.symm
  let b₁ : Module.Basis (Fin d₁) ℂ V₁ := Module.finBasis ℂ V₁
  let b₂ : Module.Basis (Fin d₂) ℂ V₂ := Module.finBasis ℂ V₂
  let eEquiv : Fin d₁ ⊕ Fin d₂ ≃ Fin n := finSumFinEquiv.trans (finCongr hdim)
  let bProd : Module.Basis (Fin d₁ ⊕ Fin d₂) ℂ (V₁ × V₂) := b₁.prod b₂
  let eSpace : (V₁ × V₂) ≃ₗ[ℂ] (Fin n → ℂ) := Submodule.prodEquivOfIsCompl V₁ V₂ hcompl
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := (bProd.map eSpace).reindex eEquiv
  let ε : Fin n → ℂ := fun i => match eEquiv.symm i with
    | Sum.inl _ => 1
    | Sum.inr _ => -1
  refine ⟨b, ε, ?_, ?_⟩
  · intro i
    dsimp only [ε]
    cases eEquiv.symm i
    · left; rfl
    · right; rfl
  · intro i
    dsimp only [b, ε]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    cases h : eEquiv.symm i with
    | inl j =>
      have heval : eSpace (bProd (Sum.inl j)) = (b₁ j : Fin n → ℂ) := by
        simp only [bProd, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl,
          Function.comp_apply, eSpace, Submodule.prodEquivOfIsCompl]
        change (b₁ j : Fin n → ℂ) + 0 = (b₁ j : Fin n → ℂ)
        exact add_zero _
      rw [heval, one_smul]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (b₁ j).property)
    | inr j =>
      have heval : eSpace (bProd (Sum.inr j)) = (b₂ j : Fin n → ℂ) := by
        simp only [bProd, Module.Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr,
          Function.comp_apply, eSpace, Submodule.prodEquivOfIsCompl]
        change 0 + (b₂ j : Fin n → ℂ) = (b₂ j : Fin n → ℂ)
        exact zero_add _
      rw [heval, neg_smul, one_smul]
      exact eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (b₂ j).property)

private lemma main_proof :
    ∀ (n : ℕ) (σ : MvPowerSeries (Fin n) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin n) ℂ),
      (∀ f, σ (σ f) = f) →
      ∃ (φ : MvPowerSeries (Fin n) ℂ ≃ₐ[ℂ] MvPowerSeries (Fin n) ℂ) (ε : Fin n → ℂ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ f, φ.symm (σ (φ f)) =
          MvPowerSeries.subst (fun i => ε i • MvPowerSeries.X i) f := by
  classical
  intro n σ hσ
  have hσ0 : ∀ i, constantCoeff (σ (X i)) = 0 := fun i =>
    constantCoeff_map_eq_zero σ (constantCoeff_X_eq_zero i)
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    (linProj n).comp (σ.toLinearMap.comp (linLift n))
  have hT_inv : ∀ v, T (T v) = v := by
    intro v
    set f := σ (linLift n v)
    have hf0 : constantCoeff f = 0 := constantCoeff_map_eq_zero σ (constantCoeff_linLift v)
    set r := f - linLift n (linProj n f)
    have hr2 : ((2 : ℕ) : ℕ∞) ≤ r.order := two_le_order_sub_linLift hf0
    have hσr2 : ((2 : ℕ) : ℕ∞) ≤ (σ r).order :=
      order_map_ge_of_order_ge σ.toAlgHom hσ0 2 r hr2
    have hlin_σr : linProj n (σ r) = 0 := by
      ext i
      exact coeff_of_lt_order (lt_of_lt_of_le (by simp) hσr2)
    have hf_eq : f = linLift n (T v) + r := by
      change f = linLift n (linProj n f) + (f - linLift n (linProj n f))
      ring
    have happly : linLift n v = σ (linLift n (T v)) + σ r := by
      have := congr_arg σ hf_eq
      simpa [f, hσ, map_add] using this
    have hproj := congr_arg (linProj n) happly
    rw [linProj_linLift, map_add, hlin_σr, add_zero] at hproj
    exact hproj.symm
  obtain ⟨b, ε, hε, hTb⟩ := exists_eigenbasis_of_involution T hT_inv
  have hε_sq : ∀ i, ε i * ε i = 1 := by
    intro i
    rcases hε i with h | h <;> simp [h]
  let Y : Fin n → PS n := fun i => linLift n (b i)
  let Z : Fin n → PS n := fun i => (2 : ℂ)⁻¹ • (Y i + ε i • σ (Y i))
  have hY0 : ∀ i, constantCoeff (Y i) = 0 := fun i => constantCoeff_linLift (b i)
  have hZ0 : ∀ i, constantCoeff (Z i) = 0 := by
    intro i
    simp only [Z, constantCoeff_smul, map_add, hY0 i, constantCoeff_map_eq_zero σ (hY0 i),
      mul_zero, add_zero]
  have hσZ : ∀ i, σ (Z i) = ε i • Z i := by
    intro i
    have h1 : σ (Z i) = (2 : ℂ)⁻¹ • (σ (Y i) + ε i • Y i) := by
      simp [Z, map_smul, map_add, hσ]
    rw [h1]
    simp only [Z, smul_add, smul_smul]
    have hc : ε i * (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * ε i := mul_comm _ _
    have hc2 : ε i * ((2 : ℂ)⁻¹ * ε i) = (2 : ℂ)⁻¹ := by
      calc ε i * ((2 : ℂ)⁻¹ * ε i) = (2 : ℂ)⁻¹ * (ε i * ε i) := by ring
        _ = (2 : ℂ)⁻¹ := by rw [hε_sq i, mul_one]
    rw [hc, hc2, add_comm]
  have hlinZ : ∀ i, linProj n (Z i) = b i := by
    intro i
    have h1 : linProj n (σ (Y i)) = T (b i) := rfl
    have h2 : linProj n (Y i) = b i := linProj_linLift (b i)
    simp only [Z, map_smul, map_add, h2, h1, hTb i, smul_smul, hε_sq i, one_smul]
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hZY2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (Z i - Y i).order := by
    intro i
    have := two_le_order_sub_linLift (hZ0 i)
    rwa [hlinZ i] at this
  let U : Fin n → PS n := fun i => linLift n (b.equivFun (Pi.single i 1))
  have hU0 : ∀ i, constantCoeff (U i) = 0 := fun i => constantCoeff_linLift _
  have hY_subst : HasSubst Y := hasSubst_of_constantCoeff_zero hY0
  have hU_subst : HasSubst U := hasSubst_of_constantCoeff_zero hU0
  have hZ_subst : HasSubst Z := hasSubst_of_constantCoeff_zero hZ0
  let ΨY : PS n →ₐ[ℂ] PS n := substAlgHom hY_subst
  let ΨU : PS n →ₐ[ℂ] PS n := substAlgHom hU_subst
  let Φ : PS n →ₐ[ℂ] PS n := substAlgHom hZ_subst
  have hΨU_linLift : ∀ v : Fin n → ℂ, ΨU (linLift n v) = linLift n (b.equivFun v) := by
    intro v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hbv : b.equivFun v = ∑ i : Fin n, v i • b.equivFun (Pi.single i 1) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    rw [hbv, map_sum]
    have hL : ΨU (linLift n v) = ∑ i : Fin n, v i • U i := by
      simp [linLift, map_sum, map_smul, ΨU, subst_X hU_subst]
    rw [hL]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
  have hΨY_linLift : ∀ v : Fin n → ℂ, ΨY (linLift n v) = linLift n (b.equivFun.symm v) := by
    intro v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hbv : b.equivFun.symm v = ∑ i : Fin n, v i • b.equivFun.symm (Pi.single i 1) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    rw [hbv, map_sum]
    have hL : ΨY (linLift n v) = ∑ i : Fin n, v i • Y i := by
      simp [linLift, map_sum, map_smul, ΨY, subst_X hY_subst]
    rw [hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : b.equivFun.symm (Pi.single i 1) = b i := by
      apply b.equivFun.injective
      ext j
      simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    rw [hbi, map_smul]
  have hΨU_Y : ∀ i, ΨU (Y i) = X i := by
    intro i
    change ΨU (linLift n (b i)) = X i
    rw [hΨU_linLift]
    have hbi : b.equivFun (b i) = Pi.single i 1 := by
      ext j
      simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    rw [hbi]
    simp [linLift, Pi.single_apply]
  have hΨY_U : ∀ i, ΨY (U i) = X i := by
    intro i
    change ΨY (linLift n (b.equivFun (Pi.single i 1))) = X i
    rw [hΨY_linLift, LinearEquiv.symm_apply_apply]
    simp [linLift, Pi.single_apply]
  have hΨU_comp_ΨY : ΨU.comp ΨY = AlgHom.id ℂ (PS n) := by
    apply algHom_eq_of_X_eq
    · intro i
      change constantCoeff (ΨU (ΨY (X i))) = 0
      rw [show ΨY (X i) = Y i from substAlgHom_X hY_subst i, hΨU_Y i]
      exact constantCoeff_X_eq_zero i
    · intro i
      exact constantCoeff_X_eq_zero i
    · intro i
      change ΨU (ΨY (X i)) = X i
      rw [show ΨY (X i) = Y i from substAlgHom_X hY_subst i, hΨU_Y i]
  have hΨY_comp_ΨU : ΨY.comp ΨU = AlgHom.id ℂ (PS n) := by
    apply algHom_eq_of_X_eq
    · intro i
      change constantCoeff (ΨY (ΨU (X i))) = 0
      rw [show ΨU (X i) = U i from substAlgHom_X hU_subst i, hΨY_U i]
      exact constantCoeff_X_eq_zero i
    · intro i
      exact constantCoeff_X_eq_zero i
    · intro i
      change ΨY (ΨU (X i)) = X i
      rw [show ΨU (X i) = U i from substAlgHom_X hU_subst i, hΨY_U i]
  have hΨU_bij : Function.Bijective ΨU := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ΨY, ?_, ?_⟩
    · intro f; exact DFunLike.congr_fun hΨY_comp_ΨU f
    · intro f; exact DFunLike.congr_fun hΨU_comp_ΨY f
  let F : PS n →ₐ[ℂ] PS n := ΨU.comp Φ
  have hF0 : ∀ i, constantCoeff (F (X i)) = 0 := by
    intro i
    change constantCoeff (ΨU (Φ (X i))) = 0
    have hΦX : Φ (X i) = Z i := substAlgHom_X hZ_subst i
    rw [hΦX, show ΨU (Z i) = subst U (Z i) from substAlgHom_apply hU_subst (Z i)]
    exact constantCoeff_subst_eq_zero hU_subst hU0 (hZ0 i)
  have hF2 : ∀ i, ((2 : ℕ) : ℕ∞) ≤ (F (X i) - X i).order := by
    intro i
    change ((2 : ℕ) : ℕ∞) ≤ (ΨU (Φ (X i)) - X i).order
    have hΦX : Φ (X i) = Z i := substAlgHom_X hZ_subst i
    rw [hΦX, ← hΨU_Y i, ← map_sub]
    have hΨU0 : ∀ j, constantCoeff (ΨU (X j)) = 0 := fun j => by
      rw [show ΨU (X j) = U j from substAlgHom_X hU_subst j]
      exact hU0 j
    exact order_map_ge_of_order_ge ΨU hΨU0 2 (Z i - Y i) (hZY2 i)
  have hF_bij : Function.Bijective F := bijective_of_order_sub_X_ge_two F hF0 hF2
  have hΦ_bij : Function.Bijective Φ := by
    have h1 : Function.Injective Φ := fun a b hab =>
      hF_bij.1 (by change ΨU (Φ a) = ΨU (Φ b); rw [hab])
    have h2 : Function.Surjective Φ := fun g => by
      obtain ⟨f, hf⟩ := hF_bij.2 (ΨU g)
      exact ⟨f, hΨU_bij.1 hf⟩
    exact ⟨h1, h2⟩
  let φ : PS n ≃ₐ[ℂ] PS n := AlgEquiv.ofBijective Φ hΦ_bij
  have hconj : σ.toAlgHom.comp φ.toAlgHom = φ.toAlgHom.comp (rescaleAlgHom ε) := by
    apply algHom_eq_of_X_eq
    · intro i
      change constantCoeff (σ (Φ (X i))) = 0
      rw [substAlgHom_X hZ_subst]
      exact constantCoeff_map_eq_zero σ (hZ0 i)
    · intro i
      change constantCoeff (Φ (rescaleAlgHom ε (X i))) = 0
      have hres : rescaleAlgHom ε (X i) = ε i • X i := by
        rw [rescaleAlgHom, substAlgHom_X]
        rfl
      rw [hres, map_smul, substAlgHom_X hZ_subst, constantCoeff_smul, hZ0 i, mul_zero]
    · intro i
      change σ (Φ (X i)) = Φ (rescaleAlgHom ε (X i))
      have hres : rescaleAlgHom ε (X i) = ε i • X i := by
        rw [rescaleAlgHom, substAlgHom_X]
        rfl
      rw [hres, map_smul, substAlgHom_X hZ_subst, hσZ i]
  refine ⟨φ, ε, hε, ?_⟩
  intro f
  have hEq : σ (φ f) = φ (rescaleAlgHom ε f) := DFunLike.congr_fun hconj f
  rw [hEq, AlgEquiv.symm_apply_apply, rescaleAlgHom_apply, rescale_eq_subst]
  rfl

end OMA_mo_248234

theorem OMA.solution : type_of% @OMA.S_mo_248234.main :=
  OMA_mo_248234.main_proof
