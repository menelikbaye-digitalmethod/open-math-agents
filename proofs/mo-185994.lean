import OMAStatements.S_mo_185994

/-
Crux: For the number field E obtained by adjoining a root of X³ + 4X + 1
to ℚ, every x in the ring of integers of E satisfies
(Int.natAbs (Algebra.norm ℤ x)) ≠ 2.
-/

open Polynomial NumberField IsDedekindDomain Module Matrix
open IsDedekindDomain.HeightOneSpectrum
open scoped nonZeroDivisors NumberField.AdeleRing
open OMA.S_mo_185994 Filter

namespace Mo185994

noncomputable section

private def f (R : Type*) [Ring R] : R[X] := X ^ 3 + C 4 * X + 1

private lemma f_degree (R : Type*) [Ring R] [Nontrivial R] : (f R).natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold f
    compute_degree
  · simp [f, coeff_X_pow, coeff_one]

private lemma f_monic (R : Type*) [Ring R] [Nontrivial R] : (f R).Monic := by
  rw [Monic, leadingCoeff, f_degree]
  simp [f, coeff_X_pow, coeff_one]

private lemma f_irreducible : Irreducible (f ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [f_degree]
  intro r hr
  have hr' : aeval r (f ℤ) = 0 := by
    simpa [f, aeval_def, IsRoot] using hr
  obtain ⟨z, hz, hd⟩ := exists_integer_of_is_root_of_monic (f_monic ℤ) hr'
  have hd' : z ∣ (1 : ℤ) := by simpa [f, coeff_X_pow, coeff_C_mul_X] using hd
  have hz' : z = 1 ∨ z = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd')
  rcases hz' with rfl | rfl <;> norm_num [f, IsRoot, hz] at hr

private instance : Fact (Irreducible (f ℚ)) := ⟨f_irreducible⟩

private abbrev E := AdjoinRoot (f ℚ)

private instance : NumberField E where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis' (f_monic ℚ)).finite

private def α : E := AdjoinRoot.root (f ℚ)

private lemma α_eq : α ^ 3 = -4 * α - 1 := by
  have h : aeval α (f ℚ) = 0 :=
    (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  have h' : α ^ 3 + 4 * α + 1 = 0 := by simpa [f] using h
  linear_combination h'

private def αO : 𝓞 E :=
  ⟨α, ⟨f ℤ, f_monic ℤ, by
    simp [f]
    linear_combination α_eq⟩⟩

private def bQ : Basis (Fin 3) ℚ E :=
  (AdjoinRoot.powerBasis' (f_monic ℚ)).basis.reindex (finCongr (f_degree ℚ))

private lemma bQ_apply (i : Fin 3) : bQ i = α ^ (i : ℕ) := by
  rw [bQ, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private def elementQ (a b c : ℚ) : E :=
  algebraMap ℚ E a + algebraMap ℚ E b * α + algebraMap ℚ E c * α ^ 2

private lemma bQ_symm (a b c : ℚ) : bQ.equivFun.symm ![a,b,c] = elementQ a b c := by
  simp [Basis.equivFun_symm_apply, Fin.sum_univ_succ, bQ_apply, Algebra.smul_def, elementQ,
    add_assoc]

private lemma bQ_repr (a b c : ℚ) (i : Fin 3) :
    bQ.repr (elementQ a b c) i = ![a,b,c] i := by
  rw [← bQ_symm, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

private lemma mul_elementQ₁ (a b c : ℚ) :
    elementQ a b c * α = elementQ (-c) (a-4*c) b := by
  simp only [elementQ, map_neg, map_sub, map_mul, map_ofNat]
  linear_combination (algebraMap ℚ E c) * α_eq

private lemma mul_elementQ₂ (a b c : ℚ) :
    elementQ a b c * α ^ 2 = elementQ (-b) (-4*b-c) (a-4*c) := by
  rw [pow_two, ← mul_assoc, mul_elementQ₁, mul_elementQ₁]
  congr 1 <;> ring

private lemma elementQ_matrix (a b c : ℚ) :
    Algebra.leftMulMatrix bQ (elementQ a b c) =
      !![a,-c,-b; b,a-4*c,-4*b-c; c,b,a-4*c] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · simp [bQ_apply, bQ_repr, Matrix.of_apply]
    fin_cases i <;> rfl
  · change bQ.repr (elementQ a b c * bQ 1) i = _
    rw [show bQ 1 = α by simp [bQ_apply], mul_elementQ₁, bQ_repr]
    fin_cases i <;> rfl
  · change bQ.repr (elementQ a b c * bQ 2) i = _
    rw [show bQ 2 = α^2 by simp [bQ_apply], mul_elementQ₂, bQ_repr]
    fin_cases i <;> rfl

private def nf {R : Type*} [CommRing R] (a b c : R) : R :=
  a * ((a - 4*c)^2 + (4*b+c)*b) +
    c * (b*(a-4*c)+(4*b+c)*c) - b * (b*b-(a-4*c)*c)

private lemma norm_elementQ (a b c : ℚ) : Algebra.norm ℚ (elementQ a b c) = nf a b c := by
  rw [Algebra.norm_eq_matrix_det bQ, elementQ_matrix, Matrix.det_fin_three]
  simp [nf]
  ring

private lemma trace_elementQ (a b c : ℚ) :
    Algebra.trace ℚ E (elementQ a b c) = 3*a-8*c := by
  rw [Algebra.trace_eq_matrix_trace bQ, elementQ_matrix]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  ring

private lemma integral_powers_discr :
    Algebra.discr ℤ (fun i : Fin 3 => αO ^ (i : ℕ)) = -283 := by
  have t0 : Algebra.trace ℚ E 1 = 3 := by simpa [elementQ] using trace_elementQ 1 0 0
  have t1 : Algebra.trace ℚ E α = 0 := by simpa [elementQ] using trace_elementQ 0 1 0
  have t2 : Algebra.trace ℚ E (α^2) = -8 := by simpa [elementQ] using trace_elementQ 0 0 1
  have t3 : Algebra.trace ℚ E (α^3) = -3 := by
    rw [α_eq, show -4*α-1 = elementQ (-1) (-4) 0 by simp [elementQ]; ring]
    norm_num [trace_elementQ]
  have t4 : Algebra.trace ℚ E (α^4) = 32 := by
    rw [show α^4 = elementQ 0 (-1) (-4) by
      simp [elementQ]
      linear_combination α * α_eq]
    norm_num [trace_elementQ]
  have h : Algebra.traceMatrix ℤ (fun i : Fin 3 => αO ^ (i : ℕ)) =
      !![3,0,-8;0,-8,-3;-8,-3,32] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    apply Int.cast_injective (α := ℚ)
    rw [show ((Algebra.trace ℤ (𝓞 E) _) : ℚ) =
      Algebra.trace ℚ E (algebraMap (𝓞 E) E _) from
      (Algebra.trace_localization ℤ ℤ⁰ _).symm]
    simp only [map_mul, map_pow, show algebraMap (𝓞 E) E αO = α from rfl, ← pow_add]
    fin_cases i <;> fin_cases j <;>
      norm_num [t0,t1,t2,t3,t4, Matrix.of_apply]
  rw [Algebra.discr_def, h, Matrix.det_fin_three]
  decide

private lemma integral_powers_basis :
    ∃ b : Basis (Fin 3) ℤ (𝓞 E), ∀ i, b i = αO ^ (i : ℕ) := by
  classical
  let b := (RingOfIntegers.basis E).reindex ((integralBasis E).indexEquiv bQ)
  let v : Fin 3 → 𝓞 E := fun i => αO ^ (i : ℕ)
  let P := b.toMatrix v
  have hd : -(283 : ℤ) = P.det ^ 2 * Algebra.discr ℤ b := by
    calc
      -(283 : ℤ) = Algebra.discr ℤ v := integral_powers_discr.symm
      _ = Algebra.discr ℤ ((b : Fin 3 → 𝓞 E) ᵥ* P.map (algebraMap ℤ (𝓞 E))) :=
        congrArg (Algebra.discr ℤ) (b.toMatrix_map_vecMul v).symm
      _ = _ := Algebra.discr_of_matrix_vecMul b P
  have hp : Prime (-(283 : ℤ)) := by rw [Int.prime_iff_natAbs_prime]; norm_num
  have hu : IsUnit P.det := hp.squarefree P.det ⟨Algebra.discr ℤ b, by simpa [pow_two] using hd⟩
  have hb := (Basis.is_basis_iff_det b (v := v)).mpr ?_
  · exact ⟨Basis.mk hb.1 (le_of_eq hb.2.symm), Basis.mk_apply _ _⟩
  · simpa [P, Basis.det_apply] using hu

private def elementZ (a b c : ℤ) : 𝓞 E :=
  (a : 𝓞 E) + (b : 𝓞 E)*αO + (c : 𝓞 E)*αO^2

private lemma exists_elementZ (x : 𝓞 E) : ∃ a b c : ℤ, elementZ a b c = x := by
  obtain ⟨b, hb⟩ := integral_powers_basis
  refine ⟨b.repr x 0, b.repr x 1, b.repr x 2, ?_⟩
  simpa [Fin.sum_univ_succ, hb, Algebra.smul_def, elementZ, add_assoc] using b.sum_repr x

private lemma norm_elementZ (a b c : ℤ) :
    Algebra.norm ℤ (elementZ a b c) = nf a b c := by
  apply Int.cast_injective (α := ℚ)
  rw [show ((Algebra.norm ℤ (elementZ a b c)) : ℚ) =
    Algebra.norm ℚ (algebraMap (𝓞 E) E (elementZ a b c)) from
    (Algebra.norm_localization ℤ ℤ⁰ _).symm]
  rw [show algebraMap (𝓞 E) E (elementZ a b c) = elementQ a b c by
    simp [elementZ, elementQ, show algebraMap (𝓞 E) E αO = α from rfl]]
  rw [norm_elementQ]
  push_cast [nf] <;> ring

private lemma nf_factor (r a b c : ℝ) (hr : r^3 + 4*r + 1 = 0) :
    nf a b c = (a+b*r+c*r^2) *
      ((a-c*(4+r^2)-r/2*(b-c*r))^2 + (4+3*r^2/4)*(b-c*r)^2) := by
  unfold nf
  linear_combination -(-3*b*c*a + (r^3+4*r-1)*c^3 + 4*b*c^2 + b^3) * hr

set_option maxHeartbeats 1200000 in
private lemma bounded_norm (r : ℝ) (hr : r^3 + 4*r + 1 = 0)
    (hr1 : -(1/4) < r) (hr2 : r < -(1/5)) (a b c : ℤ)
    (hx1 : (1/2 : ℝ) ≤ |(a : ℝ)+b*r+c*r^2|)
    (hx2 : |(a : ℝ)+b*r+c*r^2| < (5/2 : ℝ)) :
    (nf a b c).natAbs ≠ 2 := by
  intro hn
  let x : ℝ := a+b*r+c*r^2
  let y : ℝ := b-c*r
  let z : ℝ := a-c*(4+r^2)-r/2*y
  let q : ℝ := z^2 + (4+3*r^2/4)*y^2
  have hn' : |((nf a b c : ℤ) : ℝ)| = 2 := by
    exact_mod_cast (Int.abs_eq_natAbs (nf a b c)).trans (congrArg Int.ofNat hn)
  have he : ((nf a b c : ℤ) : ℝ) = x*q := by
    simpa only [nf, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using
      nf_factor r a b c hr
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  rw [he, abs_mul, abs_of_nonneg hq0] at hn'
  have hq : q ≤ 4 := by
    change (1/2 : ℝ) ≤ |x| at hx1
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hq0]
  have hy : |y| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    dsimp [q] at hq
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg y), sq_nonneg z]
  have hz : |z| ≤ 2 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    dsimp [q] at hq
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg y), sq_nonneg y]
  have hxy : x-z = (4+3*r^2)*c + (3/2)*r*y := by
    dsimp [x, z, y]
    ring
  have hrabs : |r| < 1/4 := abs_lt.mpr ⟨hr1, by linarith⟩
  have hry : |r*y| < 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg r) hy).trans_lt hrabs
  have hc : |(c : ℝ)| < 2 := by
    have h1 : |x-z| < 9/2 := (abs_sub x z).trans_lt (by change |x| < (5/2 : ℝ) at hx2; linarith)
    have h2 : |(4+3*r^2)*(c : ℝ)| < 5 := by
      rw [show (4+3*r^2)*(c : ℝ) = (x-z)-(3/2)*(r*y) by linear_combination -hxy]
      refine (abs_sub _ _).trans_lt ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3/2 : ℝ))]
      linarith
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4+3*r^2)] at h2
    nlinarith [mul_nonneg (sq_nonneg r) (abs_nonneg (c : ℝ))]
  have hb : |(b : ℝ)| < 2 := by
    rw [show (b : ℝ) = y + (c : ℝ)*r by dsimp [y]; ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hrabs.le) (abs_nonneg (c : ℝ))]
  have hc' : -1 ≤ c ∧ c ≤ 1 := by
    obtain ⟨hl, hh⟩ := abs_lt.mp hc
    have h₁ : (-2 : ℤ) < c := by exact_mod_cast hl
    have h₂ : c < (2 : ℤ) := by exact_mod_cast hh
    omega
  have hb' : -1 ≤ b ∧ b ≤ 1 := by
    obtain ⟨hl, hh⟩ := abs_lt.mp hb
    have h₁ : (-2 : ℤ) < b := by exact_mod_cast hl
    have h₂ : b < (2 : ℤ) := by exact_mod_cast hh
    omega
  have ha : |(a : ℝ)| < 3 := by
    have hb₁ : |(b : ℝ)| ≤ 1 := abs_le.mpr ⟨by exact_mod_cast hb'.1, by exact_mod_cast hb'.2⟩
    have hc₁ : |(c : ℝ)| ≤ 1 := abs_le.mpr ⟨by exact_mod_cast hc'.1, by exact_mod_cast hc'.2⟩
    have hr2' : |r^2| ≤ 1/16 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [mul_nonneg (show 0 ≤ (1/4 : ℝ)-r by linarith)
        (show 0 ≤ (1/4 : ℝ)+r by linarith)]
    rw [show (a : ℝ) = x - ((b : ℝ)*r + (c : ℝ)*r^2) by dsimp [x]; ring]
    refine (abs_sub _ _).trans_lt ?_
    have hb₂ : |(b : ℝ)*r| ≤ 1/4 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg r) hb₁).trans hrabs.le
    have hc₂ : |(c : ℝ)*r^2| ≤ 1/16 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc₁).trans hr2'
    have h := abs_add_le ((b : ℝ)*r) ((c : ℝ)*r^2)
    change |x| < (5/2 : ℝ) at hx2
    linarith
  obtain ⟨hal, hau⟩ := abs_lt.mp ha
  have h₁ : (-3 : ℤ) < a := by exact_mod_cast hal
  have h₂ : a < (3 : ℤ) := by exact_mod_cast hau
  obtain ⟨hbl, hbu⟩ := hb'
  obtain ⟨hcl, hcu⟩ := hc'
  clear * - hn h₁ h₂ hbl hbu hcl hcu
  interval_cases a <;> interval_cases b <;> interval_cases c <;> norm_num [nf] at hn

private lemma real_root : ∃ r : ℝ, r^3 + 4*r + 1 = 0 ∧ -(1/4) < r ∧ r < -(1/5) := by
  let g : ℝ → ℝ := fun t => t^3+4*t+1
  have hg : Continuous g := by fun_prop
  have hx : (0 : ℝ) ∈ Set.Icc (g (-(1/4))) (g (-(1/5))) := by norm_num [g]
  obtain ⟨r, ⟨hr₁,hr₂⟩, hr⟩ :=
    intermediate_value_Icc (show (-(1/4) : ℝ) ≤ -(1/5) by norm_num) hg.continuousOn hx
  have h₁ : g (-(1/4)) ≠ 0 := by norm_num [g]
  have h₂ : g (-(1/5)) ≠ 0 := by norm_num [g]
  exact ⟨r, hr, hr₁.lt_of_ne (fun h => h₁ (h ▸ hr)),
    hr₂.lt_of_ne (fun h => h₂ (h ▸ hr))⟩

private lemma αO_eq : αO^3 = -4*αO-1 := by
  apply RingOfIntegers.coe_injective
  change (algebraMap (𝓞 E) E) (αO^3) = (algebraMap (𝓞 E) E) ((-(4 : 𝓞 E))*αO-1)
  rw [map_pow, map_sub, map_mul, map_neg, map_ofNat, map_one]
  exact α_eq

private def u : (𝓞 E)ˣ where
  val := αO^2+4
  inv := -αO
  val_inv := by linear_combination -αO_eq
  inv_val := by linear_combination -αO_eq

private lemma no_norm_two (x : 𝓞 E) : (Algebra.norm ℤ x).natAbs ≠ 2 := by
  intro hn
  obtain ⟨r, hr, hr₁, hr₂⟩ := real_root
  have hr' : (f ℚ).eval₂ (algebraMap ℚ ℝ) r = 0 := by simpa [f] using hr
  let ρ : E →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r hr'
  let σ := ρ.comp (algebraMap (𝓞 E) E)
  have hσ : σ αO = r := AdjoinRoot.lift_root hr'
  let v : ℝ := 4+r^2
  have hv : σ ↑u = v := by
    change σ (αO^2+4) = v
    rw [map_add, map_pow, map_ofNat, hσ]
    exact add_comm _ _
  have hv₁ : 1 < v := by dsimp [v]; nlinarith [sq_nonneg r]
  have hv₂ : v < 5 := by
    dsimp [v]
    nlinarith [mul_pos (show 0 < 1-r by linarith) (show 0 < 1+r by linarith)]
  have hx : 0 < |σ x| := by
    apply abs_pos.mpr
    intro he
    have hx0 : x = 0 := RingOfIntegers.coe_injective
      (ρ.injective (he.trans (map_zero σ).symm))
    simp [hx0] at hn
  obtain ⟨k, hk₁, hk₂⟩ := exists_mem_Ico_zpow (show 0 < 2*|σ x| by positivity) hv₁
  let y : 𝓞 E := x * ↑(u ^ (-k))
  have hv₀ : 0 < v := lt_trans zero_lt_one hv₁
  have hy : |σ y| = |σ x| / v^k := by
    let m := Units.map σ.toMonoidHom
    have hm : ((m u : ℝˣ) : ℝ) = v := hv
    change |σ (x * ↑(u ^ (-k)))| = _
    rw [map_mul, abs_mul]
    change |σ x| * |((m (u^(-k)) : ℝˣ) : ℝ)| = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val, hm, abs_of_pos (zpow_pos hv₀ _),
      _root_.zpow_neg, div_eq_mul_inv]
  have hyl : (1/2 : ℝ) ≤ |σ y| := by
    rw [hy, le_div_iff₀ (zpow_pos hv₀ _)]
    linarith
  have hyu : |σ y| < (5/2 : ℝ) := by
    rw [hy, div_lt_iff₀ (zpow_pos hv₀ _)]
    rw [_root_.zpow_add₀ hv₀.ne', zpow_one] at hk₂
    nlinarith [mul_pos (sub_pos.mpr hv₂) (zpow_pos hv₀ k)]
  have hyn : (Algebra.norm ℤ y).natAbs = 2 := by
    have hu := Int.isUnit_iff_natAbs_eq.mp
      ((u ^ (-k)).isUnit.map (Algebra.norm ℤ))
    rw [show y = _ from rfl, map_mul, Int.natAbs_mul, hn, hu, mul_one]
  obtain ⟨a,b,c,habc⟩ := exists_elementZ y
  have hs : σ (elementZ a b c) = (a : ℝ) + b*r + c*r^2 := by simp [elementZ, hσ]
  rw [← habc, hs] at hyl hyu
  rw [← habc, norm_elementZ] at hyn
  exact bounded_norm r hr hr₁ hr₂ a b c hyl hyu hyn

set_option maxHeartbeats 1000000 in
private lemma class_two_torsion : ∃ c : ClassGroup (𝓞 E), c ≠ 1 ∧ c ^ 2 = 1 := by
  let t : 𝓞 E := αO + 1
  let P : Ideal (𝓞 E) := Ideal.span {2, t}
  have ht : t^3 - 3*t^2 + 7*t - 4 = 0 := by
    dsimp [t]
    linear_combination αO_eq
  have hP : P^2 = Ideal.span {t} := by
    unfold P
    rw [pow_two, Ideal.span_pair_mul_span_pair]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact Ideal.mem_span_singleton.mpr ⟨t^2-3*t+7, by linear_combination -ht⟩
      · exact Ideal.mem_span_singleton.mpr ⟨2, mul_comm _ _⟩
      · exact Ideal.mem_span_singleton.mpr ⟨2, rfl⟩
      · exact Ideal.mem_span_singleton.mpr ⟨t, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      let J : Ideal (𝓞 E) := Ideal.span {2*2, 2*t, t*2, t*t}
      have h₁ : 2*2 ∈ J := Ideal.subset_span (by simp)
      have h₂ : 2*t ∈ J := Ideal.subset_span (by simp)
      have h₃ : t*t ∈ J := Ideal.subset_span (by simp)
      change t ∈ J
      rw [show t = 2*2 + (3-t)*(t*t) - 3*(2*t) by linear_combination ht]
      exact J.sub_mem (J.add_mem h₁ (J.mul_mem_left _ h₃)) (J.mul_mem_left _ h₂)
  have htN : (Ideal.span {t}).absNorm = 4 := by
    rw [Ideal.absNorm_span_singleton,
      show t = elementZ 1 1 0 by simp [t, elementZ, add_comm], norm_elementZ]
    norm_num [nf]
  have hPN : P.absNorm = 2 := by
    have h : P.absNorm ^ 2 = 4 := (map_pow Ideal.absNorm P 2).symm.trans (hP ▸ htN)
    nlinarith
  let I : (Ideal (𝓞 E))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero (by
    intro hz
    simp [hz] at hPN)⟩
  refine ⟨ClassGroup.mk0 I, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := (ClassGroup.mk0_eq_one_iff I.2).mp h
    change P = Ideal.span {a} at ha
    rw [ha, Ideal.absNorm_span_singleton] at hPN
    exact no_norm_two a hPN
  · rw [← map_pow]
    generalize he : I^2 = J
    rcases J with ⟨J, hJ⟩
    apply (ClassGroup.mk0_eq_one_iff hJ).mpr
    exact ⟨⟨t, (congrArg Subtype.val he).symm.trans hP⟩⟩

private lemma quadratic_class_character :
    ∃ χ : ClassGroup (𝓞 E) →* ℂˣ, χ ≠ 1 ∧ χ ^ 2 = 1 := by
  let G := ClassGroup (𝓞 E)
  obtain ⟨c, hc, hc₂⟩ := class_two_torsion
  let s : G →* G := powMonoidHom 2
  have hn : ¬ Function.Surjective s := by
    intro hs
    apply hc (Finite.injective_iff_surjective.mpr hs _)
    exact hc₂.trans (map_one s).symm
  have hex : ∃ a, ∀ x, s x ≠ a := by
    by_contra! h
    exact hn h
  obtain ⟨a, ha⟩ := hex
  let H := G ⧸ s.range
  let q : G →* H := QuotientGroup.mk' s.range
  have hq : q a ≠ 1 := by
    intro h
    obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff a).mp h
    exact ha x hx
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent H) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ NeZero.out⟩, rootsOfUnity.isCyclic _ _⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H ℂ hq
  refine ⟨χ.comp q, fun h => hχ (DFunLike.congr_fun h a), ?_⟩
  apply MonoidHom.ext
  intro x
  change χ (q x) ^ 2 = 1
  have hz : q (x^2) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  rw [← map_pow, ← map_pow, hz, map_one]

section Ideles

variable (F : Type*) [Field F] [NumberField F]

private abbrev Place := HeightOneSpectrum (𝓞 F)

private def finitePart : Ideles F →* 𝔸ᶠ[F]ˣ :=
  Units.map (RingHom.snd _ _).toMonoidHom

private def diagonal : Fˣ →* Ideles F := Units.map (algebraMap F 𝔸[F]).toMonoidHom

private def localOrd (w : Place F) (a : (w.adicCompletion F)ˣ) : ℤ :=
  -(WithZero.log (Valued.v (a : w.adicCompletion F)))

private lemma localOrd_zero_iff (w : Place F) (a : (w.adicCompletion F)ˣ) :
    localOrd F w a = 0 ↔ a ∈ (w.adicCompletionIntegers F).units := by
  rw [adicCompletionIntegers.mem_units_iff_valued_eq_one, localOrd, neg_eq_zero]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have hn : Valued.v (a : w.adicCompletion F) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
  rw [← WithZero.exp_log hn, h, WithZero.exp_zero]

private def ord (a : 𝔸ᶠ[F]ˣ) (w : Place F) : ℤ :=
  localOrd F w (RestrictedProduct.unitsEquiv _ a w)

private lemma ord_mul (a b : 𝔸ᶠ[F]ˣ) (w : Place F) :
    ord F (a*b) w = ord F a w + ord F b w := by
  have ha : Valued.v (a.val w) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (RestrictedProduct.unitsEquiv _ a w).ne_zero
  have hb : Valued.v (b.val w) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (RestrictedProduct.unitsEquiv _ b w).ne_zero
  change -WithZero.log (Valued.v (a.val w * b.val w)) =
    -WithZero.log (Valued.v (a.val w)) + -WithZero.log (Valued.v (b.val w))
  rw [map_mul, WithZero.log_mul ha hb]
  omega

private lemma ord_one (w : Place F) : ord F 1 w = 0 := by
  change -WithZero.log (Valued.v (1 : w.adicCompletion F)) = 0
  simp

private lemma ord_finite (a : 𝔸ᶠ[F]ˣ) : ∀ᶠ w in cofinite, ord F a w = 0 := by
  filter_upwards [(RestrictedProduct.unitsEquiv _ a).2] with w hw
  exact (localOrd_zero_iff F w _).mpr hw

private def primeFraction (w : Place F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  FractionalIdeal.mk0 F ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩

private lemma primeFraction_support (a : 𝔸ᶠ[F]ˣ) :
    Function.HasFiniteMulSupport (fun w : Place F => primeFraction F w ^ ord F a w) := by
  apply Filter.eventually_cofinite.mp
  filter_upwards [ord_finite F a] with w hw
  simp [hw, Function.mulSupport]

private def finiteIdeal : 𝔸ᶠ[F]ˣ →* (FractionalIdeal (𝓞 F)⁰ F)ˣ where
  toFun a := ∏ᶠ w, primeFraction F w ^ ord F a w
  map_one' := by simp [ord_one]
  map_mul' a b := by
    simp only [ord_mul, _root_.zpow_add]
    exact finprod_mul_distrib (primeFraction_support F a) (primeFraction_support F b)

private lemma finiteIdeal_value (a : 𝔸ᶠ[F]ˣ) :
    (finiteIdeal F a : FractionalIdeal (𝓞 F)⁰ F) =
      ∏ᶠ w : Place F, (w.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ ord F a w := by
  change Units.coeHom _ (∏ᶠ w, primeFraction F w ^ ord F a w) = _
  rw [map_finprod _ (primeFraction_support F a)]
  simp [primeFraction, Units.val_zpow_eq_zpow_val]

private lemma finiteIdeal_count (a : 𝔸ᶠ[F]ˣ) (w : Place F) :
    FractionalIdeal.count F w (finiteIdeal F a) = ord F a w := by
  rw [finiteIdeal_value, FractionalIdeal.count_finprod F w _ (ord_finite F a)]

private lemma finiteIdeal_diagonal (x : Fˣ) :
    finiteIdeal F (finitePart F (diagonal F x)) = toPrincipalIdeal (𝓞 F) F x := by
  apply Units.ext
  rw [finiteIdeal_value, coe_toPrincipalIdeal]
  let d := IsLocalization.sec (𝓞 F)⁰ (x : F)
  have hd := IsLocalization.sec_fst_ne_zero (M := (𝓞 F)⁰) x.ne_zero
  conv_rhs => rw [← IsLocalization.mk'_sec (M := (𝓞 F)⁰) F (x : F),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction hd d.2]
  apply finprod_congr
  intro w
  congr 1
  change -(WithZero.log (Valued.v ((x : F) : w.adicCompletion F))) = _
  rw [w.valuedAdicCompletion_eq_valuation', ← w.valuationOfNeZero_eq x]
  change -WithZero.log (WithZero.exp
    ((-(Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {d.1})).factors : ℤ) -
      (-(Associates.mk w.asIdeal).count
        (Associates.mk (Ideal.span {(d.2 : 𝓞 F)})).factors : ℤ))) = _
  rw [WithZero.log_exp]
  dsimp only [d]
  omega

private lemma finiteIdeal_surjective : Function.Surjective (finiteIdeal F) := by
  classical
  intro I
  let e (w : Place F) := FractionalIdeal.count F w I
  let π (w : Place F) : (w.adicCompletion F)ˣ :=
    Units.mk0 (algebraMap F (w.adicCompletion F) (w.valuation_exists_uniformizer F).choose)
      ((_root_.map_ne_zero (algebraMap F (w.adicCompletion F))).mpr
        (w.valuation_uniformizer_ne_zero F))
  let a (w : Place F) := π w ^ e w
  have ha : ∀ᶠ w in cofinite, a w ∈ (w.adicCompletionIntegers F).units := by
    filter_upwards [FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 F)⁰ F)] with w hw
    simp [a, e, hw]
  let b : 𝔸ᶠ[F]ˣ := RestrictedProduct.mkUnit a ha
  refine ⟨b, Units.ext ?_⟩
  rw [finiteIdeal_value F b, ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F I.ne_zero]
  apply finprod_congr
  intro w
  congr 1
  change localOrd F w (a w) = e w
  unfold a localOrd
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, WithZero.log_zpow]
  change - (e w • WithZero.log
    (Valued.v ((w.valuation_exists_uniformizer F).choose : w.adicCompletion F))) = _
  rw [w.valuedAdicCompletion_eq_valuation', (w.valuation_exists_uniformizer F).choose_spec,
    WithZero.log_exp]
  simp

private def fracClass :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ →* ClassGroup (𝓞 F) :=
  (ClassGroup.equiv F).symm.toMonoidHom.comp
    (QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range)

private def classOnIdeles : Ideles F →* ClassGroup (𝓞 F) :=
  (fracClass F).comp ((finiteIdeal F).comp (finitePart F))

private lemma classOnIdeles_diagonal (x : Fˣ) :
    classOnIdeles F (diagonal F x) = 1 := by
  change fracClass F (finiteIdeal F (finitePart F (diagonal F x))) = _
  rw [finiteIdeal_diagonal]
  have h := (QuotientGroup.eq_one_iff (toPrincipalIdeal (𝓞 F) F x)).mpr
    (show toPrincipalIdeal (𝓞 F) F x ∈ (toPrincipalIdeal (𝓞 F) F).range from ⟨x, rfl⟩)
  exact (congrArg (ClassGroup.equiv F).symm h).trans (map_one _)

private def ideleToClass : IdeleClassGroup F →* ClassGroup (𝓞 F) :=
  QuotientGroup.lift _ (classOnIdeles F) (by
    rintro _ ⟨x, rfl⟩
    exact classOnIdeles_diagonal F x)

private lemma ideleToClass_surjective : Function.Surjective (ideleToClass F) := by
  intro c
  obtain ⟨I, hI⟩ := QuotientGroup.mk'_surjective (toPrincipalIdeal (𝓞 F) F).range
    (ClassGroup.equiv F c)
  obtain ⟨a, ha⟩ := finiteIdeal_surjective F I
  let b : Ideles F := MulEquiv.prodUnits.symm (1, a)
  refine ⟨QuotientGroup.mk b, ?_⟩
  change fracClass F (finiteIdeal F a) = c
  rw [ha]
  exact (congrArg (ClassGroup.equiv F).symm hI).trans ((ClassGroup.equiv F).symm_apply_apply c)

private lemma finiteIdeal_unramified (a : 𝔸ᶠ[F]ˣ) (ha : ∀ w, ord F a w = 0) :
    finiteIdeal F a = 1 := by
  change (∏ᶠ w, primeFraction F w ^ ord F a w) = 1
  simp [ha]

private lemma ideleToClass_continuous (χ : ClassGroup (𝓞 F) →* ℂˣ) :
    Continuous (χ.comp (ideleToClass F)) := by
  apply QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
  change Continuous (χ.comp (classOnIdeles F))
  apply continuous_of_continuousAt_one (χ.comp (classOnIdeles F))
  let U : Set 𝔸ᶠ[F] := {a | ∀ w : Place F, a w ∈ w.adicCompletionIntegers F}
  have hU : IsOpen U := RestrictedProduct.isOpen_forall_mem
    (A := fun w : Place F => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
    (fun w => Valued.isOpen_valuationSubring (w.adicCompletion F))
  let g (a : Ideles F) : 𝔸ᶠ[F] := (a : 𝔸[F]).2
  let gi (a : Ideles F) : 𝔸ᶠ[F] := ((a⁻¹ : Ideles F) : 𝔸[F]).2
  have ho : IsOpen (g ⁻¹' U ∩ gi ⁻¹' U) :=
    (hU.preimage (continuous_snd.comp (Units.continuous_val (M := 𝔸[F])))).inter
      (hU.preimage (continuous_snd.comp (Units.continuous_coe_inv (M := 𝔸[F]))))
  have h1 : (1 : Ideles F) ∈ g ⁻¹' U ∩ gi ⁻¹' U := by
    constructor <;> intro w <;> exact (w.adicCompletionIntegers F).one_mem
  refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
  filter_upwards [ho.mem_nhds h1] with a ha
  have hv : ∀ w, ord F (finitePart F a) w = 0 := fun w =>
    (localOrd_zero_iff F w _).mpr ⟨ha.1 w, ha.2 w⟩
  simp [classOnIdeles, finiteIdeal_unramified F _ hv]

private lemma completionMap_integral {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] (w : Place L) (x : (w.under (𝓞 K)).adicCompletion K)
    (hx : x ∈ (w.under (𝓞 K)).adicCompletionIntegers K) :
    finiteCompletionMap K L w x ∈ w.adicCompletionIntegers L := by
  let v := w.under (𝓞 K)
  let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let g := finiteCompletionMap K L w
  have hg : Continuous g :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp
      (UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v))
  have hclosed : IsClosed {x | x ∈ v.adicCompletionIntegers K →
      g x ∈ w.adicCompletionIntegers L} :=
    ((Valued.isClopen_valuationSubring _).himp
      ((Valued.isClopen_valuationSubring _).preimage hg)).isClosed
  refine (v.denseRange_algebraMap K).induction_on x hclosed ?_ hx
  intro a ha
  change Valued.v (g (algebraMap K (v.adicCompletion K) a)) ≤ 1
  rw [g.commutes a]
  change Valued.v (algebraMap K L a : w.adicCompletion L) ≤ 1
  rw [w.valuedAdicCompletion_eq_valuation', ← v.valuation_liesOver L w]
  change Valued.v (a : v.adicCompletion K) ≤ 1 at ha
  rw [v.valuedAdicCompletion_eq_valuation'] at ha
  exact pow_le_one₀ zero_le ha

private lemma ideleToClass_trivial_base (K : Type*) [Field K] [NumberField K] [Algebra K F]
    [Subsingleton (ClassGroup (𝓞 K))] (z : IdeleClassGroup K) :
    ideleToClass F (ideleClassMap K F z) = 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (principalIdeles K) z
  have hq : (QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range)
      (finiteIdeal K (finitePart K a)) = 1 :=
    (ClassGroup.equiv K).symm.injective (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff (finiteIdeal K (finitePart K a))).mp hq
  let b := a / diagonal K x
  have hb : finiteIdeal K (finitePart K b) = 1 := by
    dsimp [b]
    rw [_root_.map_div, _root_.map_div, finiteIdeal_diagonal, hx, div_self']
  have hv (v : Place K) : ord K (finitePart K b) v = 0 := by
    rw [← finiteIdeal_count, hb, Units.val_one, FractionalIdeal.count_one]
  have hc : QuotientGroup.mk' (principalIdeles K) b =
      QuotientGroup.mk' (principalIdeles K) a := by
    change QuotientGroup.mk' (principalIdeles K) (a / diagonal K x) = _
    rw [_root_.map_div, show QuotientGroup.mk' (principalIdeles K) (diagonal K x) = 1 from
      (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩, div_one]
  rw [← hc]
  let j := Units.map (adeleMap K F).toMonoidHom
  change fracClass F (finiteIdeal F (finitePart F (j b))) = 1
  have hf (w : Place F) : ord F (finitePart F (j b)) w = 0 := by
    obtain ⟨h₁, h₂⟩ := (localOrd_zero_iff K (w.under (𝓞 K)) _).mp (hv (w.under (𝓞 K)))
    apply (localOrd_zero_iff F w _).mpr
    exact ⟨completionMap_integral w _ h₁, completionMap_integral w _ h₂⟩
  rw [finiteIdeal_unramified F _ hf, map_one]

end Ideles

universe u v

private instance liftedCharZero (F : Type u) [Field F] [NumberField F] :
    CharZero (ULift.{v} F) :=
  charZero_of_injective_ringHom
    (f := (ULift.ringEquiv.symm : F ≃+* ULift.{v} F).toRingHom)
    (ULift.ringEquiv.symm : F ≃+* ULift.{v} F).injective

private instance liftedNumberField (F : Type u) [Field F] [NumberField F] :
    NumberField (ULift.{v} F) where
  to_charZero := inferInstance
  to_finiteDimensional := by
    let e : F ≃ₗ[ℚ] ULift.{v} F := ULift.ringEquiv.toRatAlgEquiv.symm.toLinearEquiv
    exact Module.Finite.of_surjective e.toLinearMap e.surjective

private instance liftedAlgebra : Algebra (ULift.{u} ℚ) (ULift.{v} E) :=
  ULift.algebra' ℚ (ULift.{v} E)

private theorem disproof_aux
    (h : ∀ (K : Type u) (L : Type v) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L], Module.finrank K L = 3 →
      ∀ (ν : IdeleClassGroup L →* ℂˣ), Continuous ν →
        ν ^ 2 = 1 → ν.comp (ideleClassMap K L) = 1 → ν = 1) : False := by
  let K := ULift.{u} ℚ
  let L := ULift.{v} E
  have hd : Module.finrank K L = 3 := by
    let b : Basis (Fin 3) ℚ L :=
      bQ.map (ULift.ringEquiv.toRatAlgEquiv.symm.toLinearEquiv)
    let b' : Basis (Fin 3) K L := b.mapCoeffs ULift.ringEquiv.symm (fun _ _ => rfl)
    rw [Module.finrank_eq_card_basis b', Fintype.card_fin]
  let eqK : ClassGroup (𝓞 K) ≃* ClassGroup (𝓞 ℚ) :=
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv ULift.ringEquiv)
  letI : Subsingleton (ClassGroup (𝓞 K)) := by
    obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp
      (show Fintype.card (ClassGroup (𝓞 ℚ)) = 1 from Rat.classNumber_eq)
    exact ⟨fun a b => eqK.injective ((hc _).trans (hc _).symm)⟩
  let eqL : ClassGroup (𝓞 L) ≃* ClassGroup (𝓞 E) :=
    ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv ULift.ringEquiv)
  obtain ⟨χ, hχ, hχ₂⟩ := quadratic_class_character
  let ν := χ.comp (eqL.toMonoidHom.comp (ideleToClass L))
  have hν₂ : ν ^ 2 = 1 := by
    apply MonoidHom.ext
    intro z
    exact DFunLike.congr_fun hχ₂ (eqL (ideleToClass L z))
  have hνQ : ν.comp (ideleClassMap K L) = 1 := by
    apply MonoidHom.ext
    intro z
    change χ (eqL (ideleToClass L (ideleClassMap K L z))) = 1
    rw [ideleToClass_trivial_base, map_one, map_one]
  have hν := h K L hd ν (ideleToClass_continuous L (χ.comp eqL.toMonoidHom)) hν₂ hνQ
  apply hχ
  apply MonoidHom.ext
  intro c
  obtain ⟨d, rfl⟩ := eqL.surjective c
  obtain ⟨z, rfl⟩ := ideleToClass_surjective L d
  exact DFunLike.congr_fun hν z

end

end Mo185994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185994.main) := by
  exact Mo185994.disproof_aux
