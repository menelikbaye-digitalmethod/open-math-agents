import OMAStatements.S_mo_421334
import Mathlib

/-!
# Reduction of the Toeplitz spectral comparison
Credit: @mwbimh

The sinc matrix has positive entries. Replacing it by the periodic matrix
strictly increases every off-diagonal entry. The absolute coordinates of a
top eigenvector then give a strictly larger Rayleigh quotient. At the opposite endpoint, the sinc matrix is
a Schur product with a positive definite correlation matrix. Positive
definiteness follows by integrating the squared modulus of a trigonometric
polynomial on an interval. This gives the strict minimum comparison. The remaining
individual eigenvalue comparisons split at the point where the Fourier grid
has as many frequencies as there are rows.
-/
namespace OMA.R_mo_421334_R1
open Matrix Finset OMA.S_mo_421334
open scoped RealInnerProductSpace

def H1 : Prop :=
  ∀ (j n : ℕ), 1 < j → j < n → n < 2*j →
    ∀ (h₁ : (M₁ j).IsHermitian) (h₂ : (M₂ j n).IsHermitian),
    ∀ k : Fin (Fintype.card (Fin (2^j))), 0 < k.val → k.val+1 < 2^j → h₂.eigenvalues₀ k < h₁.eigenvalues₀ k

def H2 : Prop :=
  ∀ (j n : ℕ), 1 < j → 2*j ≤ n →
    ∀ (h₁ : (M₁ j).IsHermitian) (h₂ : (M₂ j n).IsHermitian),
    ∀ k : Fin (Fintype.card (Fin (2^j))), 0 < k.val → k.val+1 < 2^j → h₂.eigenvalues₀ k < h₁.eigenvalues₀ k

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem strict_top [Nontrivial ι] {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpos : ∀ i j, 0 < A i j) (hle : ∀ i j, A i j ≤ B i j)
    (hlt : ∀ i j, i ≠ j → A i j < B i j) (k : Fin (Fintype.card ι)) (hk : k.val = 0) :
    hA.eigenvalues₀ k < hB.eigenvalues₀ k := by
  let q (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :=
    ⟪A.toEuclideanLin x,x⟫

  have ev {A : Matrix ι ι ℝ} (h : A.IsHermitian) (i : ι) :
      A.toEuclideanLin (h.eigenvectorBasis i) = h.eigenvalues i • h.eigenvectorBasis i := by
    apply PiLp.ext; intro j; exact congrFun (h.mulVec_eigenvectorBasis i) j

  have qcoords (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
      q A v = ∑ i, ∑ j, v i * A i j * v j := by
    dsimp only [q]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring

  have qmax {A : Matrix ι ι ℝ} (h : A.IsHermitian) (k : Fin (Fintype.card ι))
      (hk : k.val = 0) (v : EuclideanSpace ℝ ι) :
      q A v ≤ h.eigenvalues₀ k * ‖v‖^2 := by
    have hsum : q A v = ∑ i, h.eigenvalues i * ⟪h.eigenvectorBasis i,v⟫^2 := by
      unfold q
      nth_rw 1 [← h.eigenvectorBasis.sum_repr' v]
      simp only [map_sum, map_smul, ev h, sum_inner, real_inner_smul_left]
      apply sum_congr rfl; intro i _; ring
    rw [hsum, ← h.eigenvectorBasis.sum_sq_inner_right, mul_sum]
    apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact h.eigenvalues₀_antitone (show k ≤ _ from Fin.le_def.mpr (by rw [hk]; exact Nat.zero_le _))

  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let v := hA.eigenvectorBasis (e k)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => |v i|)
  have hw (i : ι) : w i = |v i| := rfl
  have hvnorm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 _
  have hwnorm : ‖w‖^2 = 1 := by
    have he : ‖w‖^2 = ‖v‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq, hw, Real.norm_eq_abs, abs_abs]
    rw [he,hvnorm]; norm_num
  have hq : q A v = hA.eigenvalues₀ k := by
    change ⟪A.toEuclideanLin (hA.eigenvectorBasis (e k)),v⟫ = _
    rw [ev, real_inner_smul_left]
    change hA.eigenvalues (e k) * ⟪v,v⟫ = _
    rw [real_inner_self_eq_norm_sq,hvnorm]
    simp [IsHermitian.eigenvalues,e]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    have : v = 0 := by ext i; exact hn _
    simp [this] at hvnorm
  obtain ⟨j,hij,hj⟩ : ∃ j, i ≠ j ∧ v j ≠ 0 := by
    by_contra! hn
    obtain ⟨j,hji⟩ := exists_ne i
    have hvj := hn j hji.symm
    have eqv : (v : ι → ℝ) = Pi.single i (v i) := by
      ext x; by_cases h : x=i
      · subst x; simp
      · simp [Pi.single_eq_of_ne h,hn x (Ne.symm h)]
    have hm := congrFun (hA.mulVec_eigenvectorBasis (e k)) j
    change (A *ᵥ (v : ι → ℝ)) j = hA.eigenvalues (e k) * v j at hm
    rw [hvj,mul_zero,eqv,Matrix.mulVec_single] at hm
    exact (mul_ne_zero (hpos j i).ne' hi) hm
  have hentry (i j : ι) : v i * A i j * v j ≤ w i * B i j * w j := by
    calc v i * A i j * v j ≤ |v i * A i j * v j| := le_abs_self _
         _ = |v i| * A i j * |v j| := by rw [abs_mul,abs_mul,abs_of_pos (hpos i j)]
         _ ≤ _ := by simp only [hw]; gcongr; exact hle i j
  have hstrict : v i * A i j * v j < w i * B i j * w j := by
    calc v i * A i j * v j ≤ |v i * A i j * v j| := le_abs_self _
         _ = |v i| * A i j * |v j| := by rw [abs_mul,abs_mul,abs_of_pos (hpos i j)]
         _ < _ := by simp only [hw]; gcongr <;> first | exact abs_pos.mpr hi | exact abs_pos.mpr hj | exact hlt i j hij
  have hltq : q A v < q B w := by
    rw [qcoords,qcoords]
    apply sum_lt_sum (fun x _ => sum_le_sum (fun y _ => hentry x y))
    exact ⟨i,mem_univ _,sum_lt_sum (fun y _ => hentry i y) ⟨j,mem_univ _,hstrict⟩⟩
  rw [hq] at hltq
  simpa [hwnorm] using hltq.trans_le (qmax hB k hk w)

lemma ordered_entries {j n : ℕ} (hjn : j < n) {x y : Fin (2^j)} (hyx : y < x) :
    0 < M₁ j x y ∧ M₁ j x y < M₂ j n x y := by
  let d : ℝ := (x.val:ℝ) - (y.val:ℝ)
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hyx)
  have hdm : d < (2:ℝ)^j := by
    have h : (x.val:ℝ) < (2:ℝ)^j := by exact_mod_cast x.isLt
    dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) y.val]
  have hdN : d < (2:ℝ)^n := hdm.trans (pow_lt_pow_right₀ (by norm_num) hjn)
  have ha : 0 < Real.pi*d / (2:ℝ)^j := by positivity
  have hb : 0 < Real.pi*d / (2:ℝ)^n := by positivity
  have ha' : Real.pi*d / (2:ℝ)^j < Real.pi := (div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left hdm Real.pi_pos)
  have hb' : Real.pi*d / (2:ℝ)^n < Real.pi := (div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left hdN Real.pi_pos)
  have hs := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have ht := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hden := (lt_div_iff₀ (by positivity)).mp (Real.sin_lt hb)
  simp only [M₁,M₂,Matrix.of_apply,if_neg (ne_of_gt hyx)]
  change 0 < Real.sin (Real.pi*d/2^j)/(Real.pi*d) ∧ _ < _
  constructor
  · exact div_pos hs (mul_pos Real.pi_pos hd)
  · change Real.sin (Real.pi*d/2^j)/(Real.pi*d) < 1/2^n * (Real.sin (Real.pi*d/2^j)/Real.sin (Real.pi*d/2^n))
    rw [show 1/(2:ℝ)^n * (Real.sin (Real.pi*d/2^j)/Real.sin (Real.pi*d/2^n)) =
      Real.sin (Real.pi*d/2^j)/(Real.sin (Real.pi*d/2^n)*2^n) by ring]
    exact div_lt_div_of_pos_left hs (mul_pos ht (by positivity)) hden

open Unitary Polynomial Set MeasureTheory
open scoped Interval Matrix

lemma shift_spectral {A : Matrix ι ι ℝ} (h : A.IsHermitian) (r : ℝ) :
    A - r • 1 = conjStarAlgAut ℝ _ h.eigenvectorUnitary
      (diagonal (fun i => h.eigenvalues i - r)) := by
  have d : diagonal (fun i => h.eigenvalues i - r) = diagonal h.eigenvalues - r • 1 := by
    ext i j; by_cases hij : i=j
    · subst j; simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  rw [d, map_sub, map_smul, map_one]
  congr 1
  simpa using h.spectral_theorem

lemma shift_psd {A : Matrix ι ι ℝ} (h : A.IsHermitian) (r : ℝ) :
    (A-r • 1).PosSemidef ↔ ∀ i, r ≤ h.eigenvalues i := by
  rw [shift_spectral h r,conjStarAlgAut_apply]
  simpa [isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff, Pi.le_def]

lemma shift_pd {A : Matrix ι ι ℝ} (h : A.IsHermitian) (r : ℝ) :
    (A-r • 1).PosDef ↔ ∀ i, r < h.eigenvalues i := by
  rw [shift_spectral h r,conjStarAlgAut_apply]
  simpa [isUnit_coe.posDef_star_right_conjugate_iff, posDef_diagonal_iff, Pi.lt_def]

lemma schur_gap {A B C : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : A = B ⊙ C) (hd : ∀ i, C i i = 1)
    (d : ℝ) (hbd : ∀ i, B i i = d)
    (hoff : ∃ i j, i ≠ j ∧ B i j ≠ 0)
    (eps : ℝ) (heps : 0 < eps) (hc : (C-eps • 1).PosSemidef)
    (k : Fin (Fintype.card ι)) (hk : ∀ j, j ≤ k) : hB.eigenvalues₀ k < hA.eigenvalues₀ k := by
  let m := hB.eigenvalues₀ k
  let D := B - m • 1
  have hD : D.PosSemidef := (shift_psd hB m).mpr (fun i => hB.eigenvalues₀_antitone (hk _))
  obtain ⟨i,j,hij,hne⟩ := hoff
  have hdiag (i : ι) : D i i = d-m := by simp [D,hbd]
  have hdm : 0 < d-m := by
    have hnn : 0 ≤ d-m := hdiag i ▸ hD.diag_nonneg (i := i)
    refine lt_of_le_of_ne hnn ?_
    intro he
    have ht : D.trace = 0 := by simp [Matrix.trace, Matrix.diag, hdiag, ← he]
    have hz := hD.trace_eq_zero_iff.mp ht
    have hh := congrFun (congrFun hz i) j
    exact hne (by simpa [D,one_apply_ne hij] using hh)
  have hsmall : ((eps*(d-m)) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (mul_pos heps hdm)
  have hbig := hD.hadamard hc
  have hEq : D ⊙ (C-eps • 1) + (eps*(d-m)) • 1 = A-m • 1 := by
    ext i j
    by_cases hij : i=j
    · subst j; simp [hadamard_apply,ha,D,hbd,hd]; ring
    · simp [hadamard_apply,ha,D,one_apply_ne hij]
  have hstrict := hsmall.add_posSemidef hbig
  rw [add_comm] at hstrict
  rw [hEq] at hstrict
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  simpa [IsHermitian.eigenvalues,e,m] using ((shift_pd hA m).mp hstrict (e k))

theorem nonzero_mode {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) {u : ℝ}
    (hu : 0 < u) (hπ : u ≤ Real.pi) :
    ∃ t ∈ Set.Icc 0 u, 0 < (∑ i, v i * Real.cos ((i.val : ℝ)*t))^2
                        + (∑ i, v i * Real.sin ((i.val : ℝ)*t))^2 := by
  let P : ℂ[X] := ∑ i, Polynomial.monomial i.val (v i : ℂ)
  have hp : P ≠ 0 := by
    intro hz
    apply hv
    funext j
    have h := congrArg (fun Q : ℂ[X] => Q.coeff j.val) hz
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using h
  let z := fun t : ℝ => Complex.exp (t * Complex.I)
  have hz (t : ℝ) (k : ℕ) : (z t)^k = (Real.cos ((k:ℝ)*t) : ℂ) +
      (Real.sin ((k:ℝ)*t) : ℂ)*Complex.I := by
    dsimp [z]
    rw [← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_mul_I]
    norm_cast
  have inj : Set.InjOn z (Set.Icc 0 u) := by
    intro x hx y hy h
    apply Real.strictAntiOn_cos.injOn (⟨hx.1,hx.2.trans hπ⟩ : x ∈ Set.Icc 0 Real.pi)
      (⟨hy.1,hy.2.trans hπ⟩ : y ∈ Set.Icc 0 Real.pi)
    simpa [z,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using congrArg Complex.re h
  have hinf := (Set.Icc_infinite hu).image inj
  by_contra! hn
  apply hp
  apply P.eq_zero_of_infinite_isRoot (hinf.mono ?_)
  rintro _ ⟨t,ht,rfl⟩
  have ht0 := hn t ht
  have hc : (∑ i, v i * Real.cos ((i.val:ℝ)*t)) = 0 := by
    nlinarith [sq_nonneg (∑ i, v i * Real.sin ((i.val:ℝ)*t))]
  have hs : (∑ i, v i * Real.sin ((i.val:ℝ)*t)) = 0 := by
    nlinarith [sq_nonneg (∑ i, v i * Real.cos ((i.val:ℝ)*t))]
  change P.eval (z t) = 0
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, hz, mul_add, sum_add_distrib]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, mul_one, sub_zero, zero_sub,
      neg_zero, add_zero, zero_add, sum_const_zero, hc, hs]

theorem integral_posDef (m : ℕ) {u : ℝ} (hu : 0 < u) (hπ : u ≤ Real.pi) :
    (Matrix.of fun i j : Fin m => ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-j.val)*t)).PosDef := by
  let K := Matrix.of fun i j : Fin m => ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-j.val)*t)
  change K.PosDef
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star (∫ t in (0:ℝ)..u, Real.cos (((j.val:ℝ)-i.val)*t)) = _
    simp only [star_trivial]
    change _ = ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-j.val)*t)
    apply intervalIntegral.integral_congr
    intro t _; dsimp only
    rw [show ((j.val:ℝ)-i.val)*t = -(((i.val:ℝ)-j.val)*t) by ring,Real.cos_neg]
  · intro v hv
    let f := fun t : ℝ => (∑ i, v i * Real.cos ((i.val:ℝ)*t))^2 +
                           (∑ i, v i * Real.sin ((i.val:ℝ)*t))^2
    have cont : Continuous f := by dsimp [f]; fun_prop
    have hpos : 0 < ∫ t in (0:ℝ)..u, f t := by
      simpa using (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hu
        (continuous_const (y := (0:ℝ))).continuousOn cont.continuousOn
        (fun t _ => by dsimp [f]; positivity) (nonzero_mode hv hu hπ))
    let term := fun (i j : Fin m) (t : ℝ) => v i * (Real.cos (((i.val:ℝ)-j.val)*t) * v j)
    have hsum (t : ℝ) : ∑ i, ∑ j, term i j t = f t := by
      simp only [term, f, sub_mul, Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; ring
    have hint : ∫ t in (0:ℝ)..u, f t = ∑ i, ∑ j, ∫ t in (0:ℝ)..u, term i j t := by
      simp_rw [← hsum]
      rw [intervalIntegral.integral_finsetSum (fun i _ => by dsimp [term]; apply Continuous.intervalIntegrable; fun_prop)]
      apply sum_congr rfl; intro i _
      exact intervalIntegral.integral_finsetSum (fun j _ => by dsimp [term]; apply Continuous.intervalIntegrable; fun_prop)
    rw [hint] at hpos
    simpa [K,term,dotProduct,Matrix.mulVec,Finset.mul_sum,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const] using hpos


theorem strict_bottom {j n : ℕ} (hn : j < n)
    (hA : (M₁ j).IsHermitian) (hB : (M₂ j n).IsHermitian)
    (hoff : ∀ i l : Fin (2^j), i ≠ l → 0 < M₂ j n i l)
    [Nontrivial (Fin (2^j))] (k : Fin (Fintype.card (Fin (2^j)))) (hk : ∀ l, l ≤ k) :
    hB.eigenvalues₀ k < hA.eigenvalues₀ k := by
  let u : ℝ := Real.pi / (2:ℝ)^n
  have hu : 0 < u := by dsimp [u]; positivity
  have hπ : u ≤ Real.pi := div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))
  let K := Matrix.of fun i l : Fin (2^j) => ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-l.val)*t)
  let C := u⁻¹ • K
  have hC : C.PosDef := (integral_posDef (2^j) hu hπ).smul (inv_pos.mpr hu)
  have hd (i : Fin (2^j)) : C i i = 1 := by simp [C,K,hu.ne']
  have he (r : ℝ) (hr : r ≠ 0) :
      (∫ t in (0:ℝ)..u, Real.cos (r*t)) = r⁻¹ * Real.sin (u*r) := by
    simp_rw [mul_comm r]
    rw [intervalIntegral.integral_comp_mul_right Real.cos hr]
    simp [integral_cos]
  have hfactor : M₁ j = M₂ j n ⊙ C := by
    ext i l
    rw [hadamard_apply]
    by_cases hil : i=l
    · subst l; simp [M₁,M₂,hd]
    let r := (i.val:ℝ)-l.val
    have hr : r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (fun h => hil (Fin.ext h) : i.val ≠ l.val))
    have hentry := hoff i l hil
    simp only [M₂,Matrix.of_apply,if_neg hil] at hentry
    have ht : Real.sin (Real.pi*r/(2:ℝ)^n) ≠ 0 := by
      intro h; change 0 < 1/(2:ℝ)^n * (Real.sin (Real.pi*r/2^j) / Real.sin (Real.pi*r/2^n)) at hentry
      simp [h] at hentry
    have hc : C i l = u⁻¹ * (r⁻¹ * Real.sin (u*r)) := by
      change u⁻¹ * (∫ t in (0:ℝ)..u, Real.cos (r*t)) = _
      rw [he r hr]
    rw [hc]
    simp only [M₁,M₂,Matrix.of_apply,if_neg hil]
    change Real.sin (Real.pi*r/2^j)/(Real.pi*r) =
      1/2^n*(Real.sin (Real.pi*r/2^j)/Real.sin (Real.pi*r/2^n)) * (u⁻¹*(r⁻¹*Real.sin (u*r)))
    rw [show u*r=Real.pi*r/2^n by dsimp [u]; ring]
    dsimp [u]
    field_simp [hr,ht,Real.pi_ne_zero]
  let e : Fin (Fintype.card (Fin (2^j))) ≃ Fin (2^j) := Fintype.equivOfCardEq (Fintype.card_fin _)
  let eps := hC.1.eigenvalues₀ k
  have hpos : 0 < eps := by simpa [eps,IsHermitian.eigenvalues,e] using hC.eigenvalues_pos (e k)
  have hcut : (C-eps • 1).PosSemidef := (shift_psd hC.1 eps).mpr
    (fun i => hC.1.eigenvalues₀_antitone (hk _))
  obtain ⟨i,l,hil⟩ := exists_pair_ne (Fin (2^j))
  exact schur_gap hA hB hfactor hd (1/(2:ℝ)^j) (by simp [M₂])
    ⟨i,l,hil,(hoff i l hil).ne'⟩ eps hpos hcut k hk


theorem main : H1 → H2 → type_of% @OMA.S_mo_421334.main := by
  intro low high j n hj hjn hA hB k
  have hdim : 2 ≤ 2^j := Nat.le_self_pow (by omega) 2
  let : Nontrivial (Fin (2^j)) := Fin.nontrivial_iff_two_le.mpr hdim
  have hentry (x y : Fin (2^j)) (hne : x ≠ y) : 0 < M₁ j x y ∧ M₁ j x y < M₂ j n x y := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hx : M₁ j y x = M₁ j x y := by simpa using hA.apply x y
      have hy : M₂ j n y x = M₂ j n x y := by simpa using hB.apply x y
      rw [←hx,←hy]; exact ordered_entries hjn h
    · exact ordered_entries hjn h
  constructor
  · intro hk
    apply strict_top hA hB _ _ (fun x y h => (hentry x y h).2) k hk
    · intro x y; by_cases h : x=y
      · subst y; simp [M₁]
      · exact (hentry x y h).1
    · intro x y; by_cases h : x=y
      · subst y; simp [M₁,M₂]
      · exact (hentry x y h).2.le
  · intro hk
    by_cases hlast : ∀ l, l ≤ k
    · exact strict_bottom hjn hA hB (fun x y h => (hentry x y h).1.trans (hentry x y h).2) k hlast
    push Not at hlast
    obtain ⟨l,hl⟩ := hlast
    have hint : k.val+1 < 2^j := by
      have hlk : k.val < l.val := hl
      have hlm := lt_of_lt_of_eq l.isLt (Fintype.card_fin _)
      omega
    by_cases h : n < 2*j
    · exact low j n hj hjn h hA hB k hk hint
    · exact high j n hj (by omega) hA hB k hk hint

end OMA.R_mo_421334_R1
