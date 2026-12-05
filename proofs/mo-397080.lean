import OMAStatements.S_mo_397080

namespace OMA.S_mo_397080

def Q2 (j : ℕ) := 2^(j+1)
noncomputable def mass (j : ℕ) : ℝ := ((Q2 j : ℝ)⁻¹)^2
noncomputable def Q0 (m : ℕ) : Fin (m+1) → ℝ :=
  Fin.cases (1-∑ j : Fin m, mass j.val) (fun j => mass j.val)
noncomputable def Q1 (m : ℕ) : Fin (m+1) → ℝ :=
  Fin.cases 0 (fun j => (Q2 j.val : ℝ)/(2:ℝ)^m)

lemma Q14 (m : ℕ) : (∑ j : Fin m, mass j.val) ≤ 1/2 - (1/2:ℝ)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hp : 0 < (1/2:ℝ)^(m+1) := by positivity
    have hle : (1/2:ℝ)^(m+1) ≤ 1/2 := by
      rw [pow_succ]
      have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := m)
      grind
    have hmass : mass m = ((1/2:ℝ)^(m+1))^2 := by simp [mass, Q2]
    simp only [Fin.val_castSucc,Fin.val_last,hmass,pow_succ (1/2:ℝ) (m+1)]
    nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hle)]

lemma wfirst (m : ℕ) : 1/2 ≤ Q0 m 0 := by
  simp only [Q0,Fin.cases_zero]
  have := Q14 m
  have hh : 0 ≤ (1/2:ℝ)^(m+1) := by positivity
  grind

lemma Q12 {m : ℕ} (i : Fin (m+1)) : 0≤Q0 m i := by
  refine Fin.cases (by linarith [wfirst m]) (fun j => ?_) i
  simp [Q0,mass]

lemma Q13 (m : ℕ) : (∑ i, Q0 m i) = 1 := by simp [Fin.sum_univ_succ, Q0]

lemma Q17 {m : ℕ} (i : Fin (m+1)) : Q1 m i ∈ Set.Icc (0:ℝ) 1 := by
  refine Fin.cases (by simp [Q1]) (fun j => ?_) i
  simp only [Q1,Fin.cases_succ,Set.mem_Icc,Q2,Nat.cast_pow,Nat.cast_ofNat]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) j.isLt)⟩

lemma Q19 (m : ℕ) : sd (Q0 m) (Q1 m) ≤ Real.sqrt m / 2^m := by
  have hsec : (∑ i, Q0 m i*(Q1 m i)^2) = (m:ℝ)/(2^m)^2 := by
    rw [Fin.sum_univ_succ]
    simp [Q0,Q1,mass,Q2,div_pow,inv_pow,←mul_div_assoc]
    ring
  unfold sd
  rw [hsec]
  calc
    Real.sqrt _ ≤ Real.sqrt ((m:ℝ)/(2^m)^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (∑ i,Q0 m i*Q1 m i)])
    _ = _ := by simp

lemma Q3 {k : ℕ} (w f : Fin k → ℝ) (hw : ∑ i,w i=1) (a : ℝ)
    (ha : a=∑ i,w i*f i) :
    (∑ i,w i*(f i)^2) - (∑ i,w i*f i)^2 = ∑ i,w i*(f i-a)^2 := by
  have H (i : Fin k) : w i*(f i-a)^2 = w i*(f i)^2-2*a*(w i*f i)+a^2*w i := by ring
  simp_rw [H]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hw,←ha]
  ring

lemma Q20 {m : ℕ} (j : Fin m) (f : Fin (m+1) → ℝ) (h0 : f 0=0)
    (h1 : f j.succ=1) : (Q2 j.val : ℝ)⁻¹/2 ≤ sd (Q0 m) f := by
  let t := ∑ i, Q0 m i * f i
  have hrest : Q0 m j.succ*(f j.succ-t)^2 ≤ ∑ i : Fin m, Q0 m i.succ*(f i.succ-t)^2 :=
    Finset.single_le_sum (fun (i : Fin m) _ => mul_nonneg (Q12 i.succ) (sq_nonneg (f i.succ-t))) (Finset.mem_univ j)
  have hj : mass j.val ≤ 1/2 := by
    have h := Q14 m
    have hj := Finset.single_le_sum (fun (i : Fin m) _ => sq_nonneg ((Q2 i.val:ℝ)⁻¹)) (Finset.mem_univ j)
    change mass j.val ≤ ∑ i : Fin m, mass i.val at hj
    linarith [show 0 ≤ (1/2:ℝ)^(m+1) by positivity]
  have hsec : mass j.val/4 ≤ ∑ i,Q0 m i*(f i-t)^2 := by
    rw [Fin.sum_univ_succ,h0,zero_sub,neg_sq]
    rw [h1] at hrest
    change mass j.val*(1-t)^2 ≤ _ at hrest
    have hmul := mul_le_mul_of_nonneg_right (hj.trans (wfirst m)) (sq_nonneg t)
    have hpos : 0 ≤ mass j.val := sq_nonneg _
    nlinarith [mul_nonneg hpos (sq_nonneg (t-1/2))]
  unfold sd
  rw [Q3 _ _ (Q13 m) t rfl]
  apply Real.le_sqrt_of_sq_le
  convert hsec using 1
  simp [mass,div_pow]
  ring

lemma Q18 {m q : ℕ} (f : ℕ → ℝ) (hnonneg : ∀ i,0≤f i)
    (hband : ∀ j : ℕ, j < m → ∀ i : ℕ, i < q*2^(j+1) → q*2^j ≤ i → (Q2 j : ℝ)⁻¹/2 ≤ f i) :
    (m:ℝ)*q/4 ≤ ∑ i ∈ Finset.range (q*2^m), f i := by
  induction m with
  | zero => simpa using Finset.sum_nonneg (s := Finset.range q) (fun i _ => hnonneg i)
  | succ m ih =>
    have hprev := ih (fun j hj i hi hl => hband j (by omega) i hi hl)
    have hlen : q*2^(m+1) = q*2^m + q*2^m := by rw [pow_succ]; ring
    rw [hlen,Finset.sum_range_add]
    have H : (∑ _i ∈ Finset.range (q*2^m), (Q2 m:ℝ)⁻¹/2) ≤
        ∑ i ∈ Finset.range (q*2^m), f (q*2^m+i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hu := Finset.mem_range.mp hi
      apply hband m (by omega) _ _ (by omega)
      omega
    have he : (∑ _i ∈ Finset.range (q*2^m), (Q2 m:ℝ)⁻¹/2) = q/4 := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Q2,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      field_simp
      ring
    rw [he] at H
    push_cast
    linarith

lemma Q15 (m b : ℕ) (hb : 0<b) :
    (m:ℝ)/(4*2^m) ≤ (∑ i : Fin (b*2^m),
      sd (Q0 m) (fun j => ramp (b*2^m) i.val (Q1 m j)))/(b*2^m:ℕ) := by
  let f (i : ℕ) := sd (Q0 m) (fun j => ramp (b*2^m) i (Q1 m j))
  have H := Q18 (m := m) (q := b) f (fun i => Real.sqrt_nonneg _) (by
    intro j hj i hi _
    apply Q20 ⟨j,hj⟩
    · simp [Q1,ramp]
    · simp only [Q1,Fin.cases_succ,ramp,Q2]
      have hcast : (i:ℝ)+1 ≤ (b:ℝ)*2^(j+1) := by exact_mod_cast hi
      have he : ((b*2^m:ℕ):ℝ)*(((2^(j+1):ℕ):ℝ)/(2:ℝ)^m) = (b:ℝ)*2^(j+1) := by
        push_cast
        field_simp
      rw [he,min_eq_left (by linarith : (1:ℝ) ≤ (b:ℝ)*2^(j+1)-i)]
      norm_num)
  rw [Finset.sum_range] at H
  have hn : (0:ℝ) < (b*2^m:ℕ) := by positivity
  apply (le_div_iff₀ hn).mpr
  calc
    (m:ℝ)/(4*2^m)*(b*2^m:ℕ) = m*b/4 := by push_cast;field_simp
    _ ≤ _ := H

lemma Q5 (C : ℝ) :
    ∃ (k : ℕ) (w a : Fin k → ℝ), 0<k ∧ (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      (∀ i, a i ∈ Set.Icc (0:ℝ) 1) ∧ ∃ δ>0, ∀ N : ℕ, ∃ n≥N, 0<n ∧
        C*sd w a + δ ≤ (∑ i : Fin n, sd w (fun j => ramp n i.val (a j)))/(n:ℝ) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4*(|C|+1))
  let m := L^2
  let D : ℝ := 2^m
  have hD : 0<D := by positivity
  have hLpos : (0:ℝ)<L := by grind
  have hm : (m:ℝ)=(L:ℝ)^2 := by simp [m]
  have hδ : 0 < ((m:ℝ)/4 - |C| * L)/D := by
    rw [hm]
    apply div_pos _ hD
    nlinarith
  refine ⟨m+1,Q0 m,Q1 m,by omega,Q12,Q13 m,Q17,
    ((m:ℝ)/4 - |C| * L)/D,hδ,?_⟩
  intro N
  let b := N+1
  have hb : 0<b := by omega
  refine ⟨b*2^m,le_trans (by dsimp [b]; omega : N≤b) (Nat.le_mul_of_pos_right b (by positivity)),
    Nat.mul_pos hb (by positivity),?_⟩
  apply le_trans _ (Q15 m b hb)
  have hbound := Q19 m
  rw [hm,Real.sqrt_sq (by positivity)] at hbound
  have hc := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg
    ((∑ i,Q0 m i*(Q1 m i)^2)-(∑ i,Q0 m i*Q1 m i)^2))
  change C*sd (Q0 m) (Q1 m) ≤ |C| * sd (Q0 m) (Q1 m) at hc
  change sd (Q0 m) (Q1 m) ≤ L/D at hbound
  have hs := hc.trans (mul_le_mul_of_nonneg_left hbound (abs_nonneg C))
  change C*sd (Q0 m) (Q1 m)+_ ≤ (m:ℝ)/(4*D)
  calc
    _ ≤ |C| * (L/D)+((m:ℝ)/4 - |C| * L)/D := by linarith
    _ = _ := by ring

end OMA.S_mo_397080

namespace OMA.S_mo_397080
open Matrix
open scoped MatrixOrder ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

def outer {d : ℕ} (u v : Fin d → ℂ) : Mat d := vecMulVec u (star v)

lemma Q7 {d : ℕ} (u v x y : Fin d → ℂ) :
    outer u v * outer x y = (star v ⬝ᵥ x) • outer u y := by
  rw [outer, outer, outer, vecMulVec_mul_vecMulVec, vecMulVec_smul]

lemma Q11 {d : ℕ} (u v : Fin d → ℂ) : (outer u v)ᴴ = outer v u := by
  simp [outer, conjTranspose_vecMulVec]

lemma Q16 {d : ℕ} (u : Fin d → ℂ) :
    star u ⬝ᵥ u = ((∑ i, ‖u i‖^2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul', RCLike.star_def]

noncomputable def householder {d : ℕ} (v : Fin d → ℂ) : Mat d := 1 - (2:ℂ) • outer v v

lemma Q4 {d : ℕ} (v : Fin d → ℂ) : (householder v)ᴴ = householder v := by
  simp [householder, Q11]

lemma Q8 {d : ℕ} (v : Fin d → ℂ) (hv : ∑ i, ‖v i‖^2 = 1) :
    householder v ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Q4]
  simp only [householder, sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
    Q7, Q16, hv, Complex.ofReal_one, one_smul]
  module

lemma Q9 {d : ℕ} (v z : Fin d → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hv : star v ⬝ᵥ v = 1) (hz : star z ⬝ᵥ z = 1) (hx : star v ⬝ᵥ z = 0) :
    traceNorm ((-(2*r) : ℂ) • (outer v z + outer z v)) = 4*r := by
  have hy : star z ⬝ᵥ v = 0 := by rw [star_dotProduct, hx, star_zero]
  let B := ((2*r:ℝ) : ℂ) • (outer v v + outer z z)
  have hB : 0 ≤ B := by
    change 0 ≤ ((2*r:ℝ) : ℂ) • (vecMulVec v (star v) + vecMulVec z (star z))
    apply Matrix.PosSemidef.nonneg
    apply ((posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)).smul
    positivity
  unfold traceNorm
  rw [CFC.sqrt_unique (b := B) _ hB]
  · simp [B, trace_smul, outer, dotProduct_comm v (star v), dotProduct_comm z (star z), hv, hz]
    ring
  · simp only [B, conjTranspose_smul, conjTranspose_add, Q11, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, Q7, hx, hy, hv, hz, zero_smul, one_smul,
      add_zero, zero_add]
    simp only [star_neg, star_mul', star_ofNat, Complex.star_def, Complex.conj_ofReal]
    module

lemma Q6 {d : ℕ} (v w : Fin d → ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = (r:ℂ)^2) (hx : star v ⬝ᵥ w = 0) :
    traceNorm ((-2:ℂ) • (outer v w + outer w v)) = 4*r := by
  by_cases he : r = 0
  · subst r
    have hzero : w = 0 := by aesop
    simp [hzero, outer, traceNorm]
  let z := (r:ℂ)⁻¹ • w
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast he
  have hz : star z ⬝ᵥ z = 1 := by
    simp [z, star_smul, smul_dotProduct, dotProduct_smul, hw, hn, smul_eq_mul, sq]
  have hxz : star v ⬝ᵥ z = 0 := by aesop
  have hwz : w = (r:ℂ) • z := by aesop
  convert Q9 v z r hr hv hz hxz using 2
  rw [hwz]
  simp only [outer, star_smul, vecMulVec_smul, smul_vecMulVec, Complex.star_def, Complex.conj_ofReal]
  module

lemma Q10 {d : ℕ} (v : Fin d → ℂ) (a : Fin d → ℝ) (hv : ∑ i, ‖v i‖^2 = 1) :
    traceNorm ((householder v)ᴴ * (Matrix.diagonal (fun i => (a i : ℂ))) * householder v -
      Matrix.diagonal (fun i => (a i : ℂ))) =
      4 * Real.sqrt ((∑ i, ‖v i‖^2 * a i^2) - (∑ i, ‖v i‖^2 * a i)^2) := by
  classical
  let p (i : Fin d) := ‖v i‖^2
  let μ := ∑ i, p i*a i
  let b (i : Fin d) := a i-μ
  let w (i : Fin d) := (b i : ℂ)*v i
  let D := Matrix.diagonal fun i => (a i : ℂ)
  let s := ∑ i, p i*b i^2
  have hp : ∑ i, p i = 1 := hv
  have hb : ∑ i, p i*b i = 0 := by
    simp [b, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, μ]
  have hs : s = (∑ i, p i*a i^2) - μ^2 := by exact Eq.symm (Q3 p a hv μ rfl)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hself : star v ⬝ᵥ v = 1 := by rw [Q16, hv, Complex.ofReal_one]
  have cross : star v ⬝ᵥ w = 0 := by
    have he (i) : star (v i)*w i = ((p i*b i:ℝ):ℂ) := by
      rw [Complex.ofReal_mul]; change star (v i)*((b i:ℂ)*v i) = _
      rw [mul_left_comm]
      simp only [p, Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
      ring
    change (∑ i, star (v i)*w i) = 0
    simp only [he, ← Complex.ofReal_sum, hb, Complex.ofReal_zero]
  have hww : star w ⬝ᵥ w = (Real.sqrt s : ℂ)^2 := by
    have he (i) : star (w i)*w i = ((p i*b i^2:ℝ):ℂ) := by
      simp only [w, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_pow, p]
      rw [← Complex.conj_mul']; ring
    change (∑ i, star (w i)*w i) = _
    simp only [he, ← Complex.ofReal_sum, ← Complex.ofReal_pow, Real.sq_sqrt hs0, s]
  have hd : D*outer v v = outer w v + (μ:ℂ) • outer v v := by
    unfold outer
    rw [mul_vecMulVec]
    ext i j
    simp [D, mulVec_diagonal, w, b, sub_mul, vecMulVec_apply]
    ring
  have hd' : outer v v*D = outer v w + (μ:ℂ) • outer v v := by
    have he := congrArg Matrix.conjTranspose hd
    have hsD : Dᴴ = D := by aesop
    simpa [Q11, hsD] using he
  have hdh : outer v v*D*outer v v = (μ:ℂ) • outer v v := by
    have hy : star w ⬝ᵥ v = 0 := by rw [star_dotProduct, cross, star_zero]
    rw [hd', add_mul, smul_mul_assoc, Q7, Q7, hy, hself, zero_smul, one_smul,
      zero_add]
  have hdelta : (householder v)ᴴ*D*householder v-D = (-2:ℂ) • (outer v w + outer w v) := by
    rw [Q4]
    calc
      _ = (-2:ℂ) • (outer v v*D + D*outer v v) + (4:ℂ) • (outer v v*D*outer v v) := by
        simp only [householder, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
      _ = _ := by rw [hdh,hd,hd']; module
  change traceNorm _ = 4*Real.sqrt ((∑ i, p i*a i^2)-μ^2)
  rw [← hs, ← show D=Matrix.diagonal (fun i => (a i:ℂ)) from rfl, hdelta]
  exact Q6 v w _ (Real.sqrt_nonneg _) hself hww cross

end OMA.S_mo_397080

open OMA.S_mo_397080

theorem OMA.solution : type_of% @OMA.S_mo_397080.main := by
  intro C
  obtain ⟨k,w,a,hk,hw,h1,ha,δ,hδ,hn⟩ := Q5 C
  let v (j : Fin k) : ℂ := (Real.sqrt (w j) : ℝ)
  have hvw (j : Fin k) : ‖v j‖^2 = w j := by aesop
  have hv : ∑ j, ‖v j‖^2 = 1 := by grind
  let r : ℝ := 4/(k:ℝ)
  have hr : 0<r := by positivity
  have he (g : Fin k → ℝ) : gap (householder v) g = r*sd w g := by
    dsimp only [gap]
    rw [Q10 v g hv]
    simp only [hvw,sd,r]
    ring
  refine ⟨k,a,householder v,hk,ha,Q8 v hv,r*δ,mul_pos hr hδ,?_⟩
  intro N
  obtain ⟨n,hnN,hn0,hb⟩ := hn N
  refine ⟨n,hnN,hn0,?_⟩
  simp_rw [he]
  rw [← Finset.mul_sum]
  calc
    _ = r*(C*sd w a+δ) := by ring
    _ ≤ r*((∑ i : Fin n, sd w (fun j => ramp n i.val (a j)))/(n:ℝ)) :=
      mul_le_mul_of_nonneg_left hb hr.le
    _ = _ := by ring
