import OMAStatements.S_mo_296557

open Finset MeasureTheory Set
open scoped Interval BigOperators Polynomial

open OMA.S_mo_296557

namespace SparseTrig

abbrev Mode (N : ℕ) := Fin N × Bool

def frequency {N : ℕ} (n : Fin N → ℕ) (z : Mode N) : ℤ :=
  if z.2 then n z.1 else -(n z.1 : ℤ)

noncomputable def coefficient {N : ℕ} (a b : Fin N → ℝ) (z : Mode N) : ℂ :=
  if z.2 then ((a z.1 : ℂ) - (b z.1 : ℂ)*Complex.I)/2
  else ((a z.1 : ℂ) + (b z.1 : ℂ)*Complex.I)/2

noncomputable def character (j : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((j:ℂ)*Complex.I*(x:ℂ))

private theorem continuous_wave {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) :
    Continuous (wave n a b) := by unfold wave; fun_prop

private theorem continuous_character (j : ℤ) : Continuous (character j) := by
  unfold character
  fun_prop

private theorem character_add (i j : ℤ) (x : ℝ) :
    character (i+j) x = character i x * character j x := by
  unfold character
  rw [Int.cast_add, add_mul, add_mul, Complex.exp_add]

private theorem integral_character (j : ℤ) :
    (∫ x in (0:ℝ)..2*Real.pi, character j x) =
      if j = 0 then (2:ℂ)*Real.pi else 0 := by
  by_cases h : j=0
  · subst j
    simp [character]
  · have hn : (j:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero
    unfold character
    rw [integral_exp_mul_complex hn, if_neg h]
    have he : Complex.exp ((j:ℂ)*Complex.I*(↑(2*Real.pi):ℂ)) = 1 := by
      push_cast
      rw [show (j:ℂ)*Complex.I*(2*(↑Real.pi:ℂ)) = j*(2*(↑Real.pi:ℂ)*Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [he]
    simp

private theorem complex_wave {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (x : ℝ) :
    (wave n a b x:ℂ) = ∑ z : Mode N, coefficient a b z * character (frequency n z) x := by
  rw [Fintype.sum_prod_type]
  simp only [wave, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_bool]
  simp only [coefficient, frequency, Bool.false_eq_true, if_false, if_true,
    Complex.ofReal_add, Complex.ofReal_mul]
  have he (m : ℝ) : Complex.exp ((m:ℂ)*Complex.I*(x:ℂ)) =
      (Real.cos (m*x):ℂ) + (Real.sin (m*x):ℂ)*Complex.I := by
    rw [show (m:ℂ)*Complex.I*(x:ℂ) = ((m*x:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  unfold character
  have ep := he (n i : ℝ)
  have en := he (-(n i : ℝ))
  push_cast at ep en ⊢
  rw [ep,en]
  simp only [neg_mul, Complex.cos_neg, Complex.sin_neg]
  linear_combination ((b i:ℂ) * Complex.sin ((n i:ℂ)*(x:ℂ))) * Complex.I_sq

abbrev Word (N d : ℕ) := Fin d → Mode N

def wordFrequency {N d : ℕ} (n : Fin N → ℕ) (w : Word N d) : ℤ :=
  ∑ j, frequency n (w j)

noncomputable def wordCoefficient {N d : ℕ} (a b : Fin N → ℝ) (w : Word N d) : ℂ :=
  ∏ j, coefficient a b (w j)

private theorem character_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (x : ℝ) :
    character (∑ j ∈ s, f j) x = ∏ j ∈ s, character (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, character_add, ih]

private theorem wave_power_expansion {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (d : ℕ) (x : ℝ) :
    (wave n a b x:ℂ)^d =
      ∑ w : Word N d, wordCoefficient a b w * character (wordFrequency n w) x := by
  rw [complex_wave]
  have h := Finset.prod_univ_sum (ι := Fin d) (fun _ => (univ : Finset (Mode N)))
    (fun _ z => coefficient a b z * character (frequency n z) x)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.piFinset_univ] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro w hw
  rw [Finset.prod_mul_distrib]
  unfold wordCoefficient wordFrequency
  rw [character_sum]

private theorem moment_formula {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (d : ℕ) :
    ((∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^d : ℝ):ℂ) =
      ∑ w : Word N d, (wordCoefficient a b w * (if wordFrequency n w = 0 then (2:ℂ)*Real.pi else 0)) := by
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_pow, wave_power_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, integral_character]
  · intro w hw
    exact ((continuous_character _).const_mul _).intervalIntegrable _ _

private theorem moment_eq {N : ℕ} (n m : Fin N → ℕ) (a b : Fin N → ℝ) (d : ℕ)
    (h : ∀ w : Word N d, wordFrequency n w = 0 ↔ wordFrequency m w = 0) :
    (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^d) = ∫ x in (0:ℝ)..2*Real.pi, (wave m a b x)^d := by
  apply Complex.ofReal_injective
  rw [moment_formula, moment_formula]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [h w]

end SparseTrig

namespace SparseTrig

private def opposite {N : ℕ} (z : Mode N) : Mode N := (z.1,!z.2)

private theorem pair_zero_iff {N : ℕ} {n : Fin N → ℕ} (hn : valid n) (z w : Mode N) :
    frequency n z + frequency n w = 0 ↔ w = opposite z := by
  rcases z with ⟨i,u⟩
  rcases w with ⟨j,v⟩
  have hi : (0:ℤ) < n i := by exact_mod_cast hn.2 i
  have hj : (0:ℤ) < n j := by exact_mod_cast hn.2 j
  have hh : (n i:ℤ) = n j ↔ i = j := by simpa using hn.1.eq_iff (a := i) (b := j)
  cases u <;> cases v
  · simp [frequency,opposite,show ¬ (-(n i:ℤ)+(-(n j:ℤ))=0) by omega]
  · simp only [frequency,opposite,Bool.false_eq_true,if_false,if_true,
      Bool.not_false,Prod.mk.injEq,and_true]
    exact ((show -(n i:ℤ)+(n j:ℤ)=0 ↔ (n i:ℤ)=n j by omega).trans hh).trans eq_comm
  · simp only [frequency,opposite,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Prod.mk.injEq,and_true]
    exact ((show (n i:ℤ)+(-(n j:ℤ))=0 ↔ (n i:ℤ)=n j by omega).trans hh).trans eq_comm
  · simp [frequency,opposite,show ¬ ((n i:ℤ)+(n j:ℤ)=0) by omega]

private def pairWord (N : ℕ) : Mode N × Mode N ≃ Word N 2 where
  toFun p := ![p.1,p.2]
  invFun w := (w 0, w 1)
  left_inv := by rintro ⟨u,v⟩; rfl
  right_inv := by intro w; funext j; fin_cases j <;> rfl

private theorem parseval {N : ℕ} {n : Fin N → ℕ} (hn : valid n) (a b : Fin N → ℝ) :
    (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2) = Real.pi * ∑ i, ((a i)^2+(b i)^2) := by
  apply Complex.ofReal_injective
  rw [moment_formula]
  push_cast
  let A : Word N 2 → ℂ := fun w =>
    wordCoefficient a b w * (if wordFrequency n w = 0 then (2:ℂ)*Real.pi else 0)
  change (∑ w, A w) = _
  rw [← (pairWord N).sum_comp A, Fintype.sum_prod_type]
  have hsum (z : Mode N) : ∑ y, A (pairWord N (z,y)) =
      coefficient a b z * coefficient a b (opposite z) * ((2:ℂ)*Real.pi) := by
    simp only [A, pairWord, wordCoefficient, wordFrequency, Equiv.coe_fn_mk, Fin.prod_univ_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, pair_zero_iff hn, mul_ite, mul_zero]
    rw [Finset.sum_eq_single (opposite z)]
    · simp
    · intro y _ hne
      exact if_neg hne
    · intro h
      exact (h (mem_univ _)).elim
  simp_rw [hsum]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_bool]
  simp only [coefficient,opposite,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_false,if_true]
  linear_combination (-((Real.pi:ℂ) * (b i:ℂ)^2)) * Complex.I_sq

end SparseTrig

namespace SparseTrig

abbrev Probe (N D : ℕ) := Σ d : Fin (D+1), Word N d.val

def pattern {N : ℕ} (D : ℕ) (n : Fin N → ℕ) : Probe N D → Bool :=
  fun p => decide (wordFrequency n p.2 = 0)

private theorem representative_bound (N D : ℕ) :
    ∃ B : ℕ, ∀ n : Fin N → ℕ, valid n →
      ∃ m : Fin N → ℕ, valid m ∧ (∀ i, m i ≤ B) ∧
        ∀ d ≤ D, ∀ w : Word N d, wordFrequency n w = 0 ↔ wordFrequency m w = 0 := by
  classical
  let rep : (Probe N D → Bool) → (Fin N → ℕ) := fun p =>
    if h : ∃ n : Fin N → ℕ, valid n ∧ pattern D n = p then Classical.choose h else 0
  let size : (Probe N D → Bool) → ℕ := fun p => (univ : Finset (Fin N)).sup (rep p)
  refine ⟨(univ : Finset (Probe N D → Bool)).sup size, ?_⟩
  intro n hn
  let p := pattern D n
  have hex : ∃ k : Fin N → ℕ, valid k ∧ pattern D k = p := ⟨n,hn,rfl⟩
  have he : rep p = Classical.choose hex := dif_pos hex
  have hs : valid (rep p) ∧ pattern D (rep p) = p := by
    rw [he]
    exact Classical.choose_spec hex
  refine ⟨rep p,hs.1,?_,?_⟩
  · intro i
    exact (Finset.le_sup (f := rep p) (mem_univ i)).trans
      (Finset.le_sup (f := size) (mem_univ p))
  · intro d hd w
    have H := congrFun hs.2 (⟨⟨d,Nat.lt_succ_of_le hd⟩,w⟩ : Probe N D)
    simp only [p, pattern] at H
    exact (decide_eq_decide.mp H).symm

private theorem wave_uniform_bound {N : ℕ} {n : Fin N → ℕ} (hn : valid n)
    (a b : Fin N → ℝ) (h : (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2)=1) (x : ℝ) :
    |wave n a b x| ≤ (N:ℝ)*(2*(1+Real.pi⁻¹)) := by
  have hπ := Real.pi_pos
  have hs := parseval hn a b
  rw [h] at hs
  have hsum : ∑ i, ((a i)^2+(b i)^2) = Real.pi⁻¹ := by
    rw [← one_div]
    refine (eq_div_iff hπ.ne').mpr ?_
    rw [mul_comm, ← hs]
  have hsingle (i : Fin N) : (a i)^2+(b i)^2 ≤ Real.pi⁻¹ := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => (a j)^2+(b j)^2) (fun j _ => by positivity) (mem_univ i)
  have hab (y : ℝ) : |y| ≤ 1+y^2 := by
    rw [← sq_abs]
    nlinarith only [sq_nonneg (|y|-1/2)]
  unfold wave
  calc
    _ ≤ ∑ i, |a i * Real.cos (n i*x) + b i * Real.sin (n i*x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin N, (2*(1+Real.pi⁻¹)) := by
      apply Finset.sum_le_sum
      intro i _
      have hc : |a i * Real.cos (n i*x)| ≤ |a i| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg (a i))
      have hd : |b i * Real.sin (n i*x)| ≤ |b i| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg (b i))
      have htri := abs_add_le (a i * Real.cos (n i*x)) (b i * Real.sin (n i*x))
      linarith only [hc,hd,htri,hab (a i),hab (b i),hsingle i,inv_nonneg.mpr hπ.le]
    _ = _ := by simp

private theorem polynomial_integral {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (P : ℝ[X]) :
    (∫ x in (0:ℝ)..2*Real.pi, P.eval (wave n a b x)) =
      ∑ j ∈ range (P.natDegree+1), P.coeff j * (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^j) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro j _
    exact (((continuous_wave n a b).pow j).const_mul _).intervalIntegrable _ _

private theorem approximate_integral {N : ℕ} (n : Fin N → ℕ) (a b : Fin N → ℝ) (P : ℝ[X]) (δ : ℝ)
    (h : ∀ x : ℝ, abs (P.eval (wave n a b x) - abs (wave n a b x)) ≤ δ) :
    |(∫ x in (0:ℝ)..2*Real.pi, |wave n a b x|)-(∫ x in (0:ℝ)..2*Real.pi, P.eval (wave n a b x))| ≤
      (2*Real.pi)*δ := by
  have hc := (continuous_wave n a b).abs
  have hp : Continuous (fun x : ℝ => P.eval (wave n a b x)) := P.continuous.comp (continuous_wave n a b)
  have hπ : (0:ℝ) ≤ 2*Real.pi := by positivity
  rw [← intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hπ).trans ?_
  calc
    _ ≤ ∫ x in (0:ℝ)..2*Real.pi, δ := by
      apply intervalIntegral.integral_mono_on hπ ((hc.sub hp).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x _
      exact (abs_sub_comm _ _).trans_le (h x)
    _ = _ := by simp [mul_comm]

private theorem finite_approximation (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (n : Fin N → ℕ) (a b : Fin N → ℝ), valid n →
      (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2)=1 →
      ∃ m : Fin N → ℕ, valid m ∧ (∀ i, m i ≤ B) ∧
        (∫ x in (0:ℝ)..2*Real.pi, (wave m a b x)^2)=1 ∧ |score n a b-score m a b| < ε := by
  let M := (N:ℝ)*(2*(1+Real.pi⁻¹))
  let δ := ε/(4*Real.pi)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨Q,hQ⟩ := exists_polynomial_near_of_continuousOn (-M) M abs continuous_abs.continuousOn δ hδ
  obtain ⟨B,hB⟩ := representative_bound N (max Q.natDegree 2)
  refine ⟨B,?_⟩
  intro n a b hn he
  obtain ⟨m,hm,hmB,hmMom⟩ := hB n hn
  have hme := (moment_eq n m a b 2 (hmMom 2 (le_max_right _ _))).symm.trans he
  refine ⟨m,hm,hmB,hme,?_⟩
  have hpoly : (∫ x in (0:ℝ)..2*Real.pi, Q.eval (wave n a b x)) =
      ∫ x in (0:ℝ)..2*Real.pi, Q.eval (wave m a b x) := by
    rw [polynomial_integral,polynomial_integral]
    apply Finset.sum_congr rfl
    intro j hj
    have hjd : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [moment_eq n m a b j (hmMom j (hjd.trans (le_max_left _ _)))]
  have H (k : Fin N → ℕ) (hk : valid k) (hk' : (∫ x in (0:ℝ)..2*Real.pi, (wave k a b x)^2)=1) :
      |(∫ x in (0:ℝ)..2*Real.pi, |wave k a b x|)-(∫ x in (0:ℝ)..2*Real.pi, Q.eval (wave k a b x))| ≤
        (2*Real.pi)*δ := by
    apply approximate_integral
    intro x
    exact (hQ _ (abs_le.mp (wave_uniform_bound hk a b hk' x))).le
  have Hn := H n hn he
  have Hm := H m hm hme
  rw [hpoly] at Hn
  let u := ∫ x in (0:ℝ)..2*Real.pi, |wave n a b x|
  let v := ∫ x in (0:ℝ)..2*Real.pi, |wave m a b x|
  let w := ∫ x in (0:ℝ)..2*Real.pi, Q.eval (wave m a b x)
  change |u-w| ≤ _ at Hn
  change |v-w| ≤ _ at Hm
  have hdist : |u-v| ≤ 2*((2*Real.pi)*δ) := by
    calc
      _ ≤ |u-w|+|w-v| := abs_sub_le _ _ _
      _ = |u-w|+|v-w| := by rw [abs_sub_comm w v]
      _ ≤ _ := by linarith only [Hn,Hm]
  have hsize : (2*Real.pi)*δ = ε/2 := by
    dsimp [δ]
    field_simp [Real.pi_ne_zero]; norm_num
  change |u/2-v/2| < ε
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [hsize] at hdist
  linarith only [hdist,hε]

end SparseTrig

namespace SparseTrig

noncomputable def pairWave (x : ℝ) : ℝ := Real.cos x+Real.cos (2*x)

private theorem continuous_pairWave : Continuous pairWave := by unfold pairWave; fun_prop

private theorem pairWave_sign_factor (x : ℝ) :
    pairWave x = (2*Real.cos x-1)*(Real.cos x+1) := by
  unfold pairWave
  rw [Real.cos_two_mul]
  ring

private theorem pairWave_nonneg {x : ℝ} (hx : x ∈ Icc (0:ℝ) (Real.pi/3)) : 0 ≤ pairWave x := by
  have hπ := Real.pi_pos
  have hc := Real.strictAntiOn_cos.antitoneOn (show x ∈ Icc (0:ℝ) Real.pi from ⟨hx.1,by linarith [hx.2]⟩)
    (show Real.pi/3 ∈ Icc (0:ℝ) Real.pi from ⟨by linarith, by linarith⟩) hx.2
  rw [Real.cos_pi_div_three] at hc
  rw [pairWave_sign_factor]
  exact mul_nonneg (by linarith) (by linarith [Real.neg_one_le_cos x])

private theorem pairWave_nonpos {x : ℝ} (hx : x ∈ Icc (Real.pi/3) Real.pi) : pairWave x ≤ 0 := by
  have hπ := Real.pi_pos
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi/3 ∈ Icc (0:ℝ) Real.pi from ⟨by linarith, by linarith⟩)
    (show x ∈ Icc (0:ℝ) Real.pi from ⟨by linarith [hx.1],hx.2⟩) hx.1
  rw [Real.cos_pi_div_three] at hc
  rw [pairWave_sign_factor]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [Real.neg_one_le_cos x])

private theorem pairWave_interval (a b : ℝ) :
    (∫ x in a..b, pairWave x) =
      Real.sin b-Real.sin a+(Real.sin (2*b)-Real.sin (2*a))/2 := by
  unfold pairWave
  have hc : Continuous (fun x : ℝ => Real.cos x) := Real.continuous_cos
  have hd : Continuous (fun x : ℝ => Real.cos (2*x)) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),integral_cos]
  have he := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := a) (b := b) (c := (2:ℝ)) (by norm_num)
  rw [he,integral_cos]
  ring

private theorem pairWave_abs_integral :
    (∫ x in (0:ℝ)..2*Real.pi, |pairWave x|) = 3*Real.sqrt 3 := by
  have hπ := Real.pi_pos
  have hsplit : 0 ≤ Real.pi/3 := by linarith
  have hπ3 : Real.pi/3 ≤ Real.pi := by linarith
  have hsym (x : ℝ) : pairWave (2*Real.pi-x) = pairWave x := by
    unfold pairWave
    have H (k : ℤ) (y : ℝ) : Real.cos (k*(2*Real.pi)-y) = Real.cos y := by
      exact Real.cos_int_mul_two_pi_sub y k
    have H₁ : Real.cos (2*Real.pi-x) = Real.cos x := by
      simpa only [Int.cast_one,one_mul] using H 1 x
    rw [H₁,show (2:ℝ)*(2*Real.pi-x) = (2:ℤ)*(2*Real.pi)-(2*x) by push_cast; ring, H 2 (2*x)]
  have hhalf : (∫ x in Real.pi..2*Real.pi, |pairWave x|) = ∫ x in (0:ℝ)..Real.pi, |pairWave x| := by
    have H := intervalIntegral.integral_comp_sub_left (f := fun x => |pairWave x|)
      (a := (0:ℝ)) (b := Real.pi) (2*Real.pi)
    rw [show (2:ℝ)*Real.pi-Real.pi=Real.pi by ring,sub_zero] at H
    simpa only [hsym] using H.symm
  have hc := continuous_pairWave.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0:ℝ) Real.pi) (hc.intervalIntegrable Real.pi (2*Real.pi)), hhalf,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (0:ℝ) (Real.pi/3))
      (hc.intervalIntegrable (Real.pi/3) Real.pi)]
  have hu : (∫ x in (0:ℝ)..Real.pi/3, |pairWave x|) = ∫ x in (0:ℝ)..Real.pi/3, pairWave x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hsplit] at hx
    exact abs_of_nonneg (pairWave_nonneg hx)
  have hv : (∫ x in Real.pi/3..Real.pi, |pairWave x|) = -(∫ x in Real.pi/3..Real.pi, pairWave x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hπ3] at hx
    exact abs_of_nonpos (pairWave_nonpos hx)
  rw [hu,hv,pairWave_interval,pairWave_interval]
  have hs : Real.sin (2*(Real.pi/3)) = Real.sin (Real.pi/3) := by
    rw [show 2*(Real.pi/3) = Real.pi-(Real.pi/3) by ring,Real.sin_pi_sub]
  rw [hs,Real.sin_pi_div_three,Real.sin_pi,Real.sin_two_pi]
  simp
  ring

private theorem two_frequency_counterexample :
    ∃ (n : Fin 2 → ℕ) (a b : Fin 2 → ℝ), valid n ∧ (∀ i, a i ≠ 0 ∨ b i ≠ 0) ∧
      (∫ x in (0:ℝ)..2*Real.pi, (wave n a b x)^2)=1 ∧ score n a b < 2/Real.sqrt Real.pi := by
  let n : Fin 2 → ℕ := ![1,2]
  let k := (Real.sqrt (2*Real.pi))⁻¹
  let a : Fin 2 → ℝ := fun _ => k
  let b : Fin 2 → ℝ := fun _ => 0
  have hπ := Real.pi_pos
  have h₂π : 0 < 2*Real.pi := by positivity
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr h₂π)
  have hn : valid n := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [n]
    · intro i
      fin_cases i <;> norm_num [n]
  refine ⟨n,a,b,hn,fun _ => Or.inl hk.ne',?_,?_⟩
  · rw [parseval hn a b]
    simp only [Fin.sum_univ_two,a,b,zero_pow (by decide : (2:ℕ)≠0),add_zero,k,inv_pow,Real.sq_sqrt h₂π.le]
    field_simp [Real.pi_ne_zero]; norm_num
  · have hw (x : ℝ) : wave n a b x = k*pairWave x := by
      simp [wave,n,a,b,pairWave,Fin.sum_univ_two]
      ring
    unfold score
    simp_rw [hw,abs_mul,abs_of_pos hk]
    rw [intervalIntegral.integral_const_mul, pairWave_abs_integral]
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : 3*Real.sqrt 3 < 4*Real.sqrt 2 := by
      by_contra! H
      have hh := mul_nonneg (sub_nonneg.mpr H) (show (0:ℝ) ≤ 3*Real.sqrt 3+4*Real.sqrt 2 by positivity)
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt (by norm_num : (0:ℝ)≤3),hh]
    dsimp [k]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    calc
      _ = (3*Real.sqrt 3)/(2*(Real.sqrt 2*Real.sqrt Real.pi)) := by
        rw [← div_div,div_eq_mul_inv]
        ring
      _ < _ := (div_lt_div_iff₀ (by positivity) hp).mpr
        (by nlinarith only [mul_lt_mul_of_pos_right hlt hp])

end SparseTrig


theorem OMA.solution : type_of% @OMA.S_mo_296557.main := by
  exact ⟨SparseTrig.finite_approximation,SparseTrig.two_frequency_counterexample⟩
