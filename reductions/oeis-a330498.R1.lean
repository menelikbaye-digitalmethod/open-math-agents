import OMAStatements.S_oeis_a330498

-- Credit: @minimumnz
/-
DONE: Proof of Kotesovec's log(2) constant for A330498, with normalized error O(n^(-1/6)*log(n+2)). Set rho=1-e^(-1), L(x)=-log(1-x), g(m)=sum_{j|m}(-1)^(j+1), m>=1. Expanding the outer logarithm and collecting m=k*j gives F(x)=sum_{m>=1}g(m)*L(x)^m/m. With D(X)=sum_{m<=X}tau(m), the signed divisor-sum prefix is D(X)-2D(X/2). Voronoi's classical divisor estimate D(X)=X*log X+(2*EulerGamma-1)X+O(X^(1/3)*log(X+2)) therefore gives sum_{m<=X}(g(m)-log 2)=O(X^(1/3)*log(X+2)). See G. Voronoi, Sur un probleme du calcul des fonctions asymptotiques, J. reine angew. Math. 126 (1903), 241-282. Even the weaker error o(sqrt X) suffices.
Define W(n,m)=n*rho^n*[x^n]L(x)^m/m, for 1<=m<=n, and zero outside. These nonnegative weights have variation O(1/sqrt n). First, [x^n]L(x)^m=m!*c(n,m)/n!, where c(n,m) is an unsigned Stirling number of the first kind: compare coefficients of t in exp(t*L(x))=(1-x)^(-t), whose x^n coefficient is t*(t+1)*...*(t+n-1)/n!. For a fixed n, W(n,m) is proportional to (m-1)!*[t^(m-1)]prod_{j=1}^{n-1}(t+j). All roots of that polynomial are negative real. Newton's inequalities imply this sequence is log-concave: for degree d the Newton ratio for its coefficients at index i is at least ((i+1)/i)*((d-i+1)/(d-i)), which remains >=1 after multiplication by i!. Its positive support is an interval, hence the sequence is unimodal. Its total variation with zero endpoints is at most twice its maximum.
To bound that maximum, take independent positive integer steps P(X=j)=rho^j/j, normalized since L(rho)=1. Then rho^n*[x^n]L(x)^m=P(S_m=n). The characteristic function phi obeys 1-|phi(t)|^2>=2*p1*p2*(1-cos t)>=4*p1*p2*t^2/pi^2 for |t|<=pi, using the (1,2) and (2,1) cross terms. Fourier inversion and the Gaussian integral bound P(S_m=n)<=C/sqrt(m) uniformly. For m>=delta*n this gives W(n,m)=O(n^-1/2). For m<delta*n evaluate at any rho<s<1: P(S_m=n)<=(rho/s)^n * L(s)^m. Choose delta>0 so (rho/s)*L(s)^delta<1; even after multiplication by n/m this is exponentially small. This proves the variation estimate.
Finally sum_m W(n,m)=n*rho^n*[x^n](-log(1-L(x)))=rho^n*[x^(n-1)] L'(x)/(1-L(x)). On |x|<1 the denominator vanishes only at rho, because exponentiating L(x)=1 gives 1-x=e^-1. Its zero is simple and L'(x)/(1-L(x))-1/(rho-x) is holomorphic throughout |x|<1. Thus sum_m W(n,m)=1+O(q^n) for some q<1. Summation by parts bounds |sum_m W(n,m)(g(m)-log 2)| by the largest prefix discrepancy up to n times total variation, which gives O(n^(-1/6)*log(n+2)). Undoing the normalization proves the conjecture.
-/
namespace OMA.R_oeis_a330498_R1

open OMA.S_oeis_a330498 PowerSeries Filter Finset Asymptotics
open scoped Topology Asymptotics

/-- A signed divisor summatory estimate below the square-root scale. -/
def H1 : Prop := let g := (fun i : ℕ => ((∑ j ∈ (i+1).divisors, (-1:ℚ)^(j+1):ℚ):ℝ))
  ∃ K : ℝ, 0≤K ∧ ∀ m : ℕ, |∑ i ∈ range m, (g i-Real.log 2)| ≤ K*(m:ℝ)^(2/5:ℝ)

/-- Normalization and a variation bound for the unsigned logarithm-composition weights. -/
def H2 : Prop := let w := (fun n i : ℕ => (n:ℝ)*(1-Real.exp (-1))^n*((coeff n (L^(i+1)):ℚ):ℝ)/(i+1:ℕ))
  Tendsto (fun n : ℕ => ∑ i ∈ range n, w n i) atTop (𝓝 1) ∧
  ∃ C : ℝ, ∀ n : ℕ, 0<n → |w n (n-1)|+∑ i ∈ range (n-1), |w n (i+1)-w n i| ≤ C*(n:ℝ)^(-(1/2:ℝ))

/-- Group a finite square of factor pairs by product when larger products contribute zero. -/
lemma group_products {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M)
    (vanish : ∀ k j, n<k*j → f k j=0) :
    ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 n, f k j =
    ∑ m ∈ Icc 1 n, ∑ p ∈ m.divisorsAntidiagonal, f p.1 p.2 := by
  rw [←sum_product',sum_sigma']
  let s := (Icc 1 n ×ˢ Icc 1 n).filter (fun p : ℕ × ℕ => p.1*p.2≤n)
  have cut : (∑ p ∈ Icc 1 n ×ˢ Icc 1 n, f p.1 p.2)=∑ p ∈ s, f p.1 p.2 := by
    dsimp [s]; rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    split_ifs with e
    · rfl
    · exact vanish _ _ (by omega)
  rw [cut]
  apply sum_bij (fun p _ => ⟨p.1*p.2,p⟩)
  · intro p hp
    obtain ⟨mem,hp⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp mem
    have hpos : 0<p.1*p.2 := Nat.mul_pos (mem_Icc.mp a).1 (mem_Icc.mp b).1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hpos,hp⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩⟩
  · intro a ha b hb e; exact congrArg Sigma.snd e
  · rintro ⟨m,k,j⟩ h
    obtain ⟨hm,hp⟩ := mem_sigma.mp h
    obtain ⟨he,hne⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    change k*j=m at he
    have hk : 0<k := by by_contra! h; simp_all
    have hj : 0<j := by by_contra! h; simp_all
    have kle : k ≤ m := he ▸ Nat.le_mul_of_pos_right _ hj
    have jle : j ≤ m := he ▸ Nat.le_mul_of_pos_left _ hk
    subst m
    exact ⟨(k,j), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,kle.trans (mem_Icc.mp hm).2⟩,
      mem_Icc.mpr ⟨hj,jle.trans (mem_Icc.mp hm).2⟩⟩,(mem_Icc.mp hm).2⟩,rfl⟩
  · intro a ha; rfl

/-- Exact divisor regrouping for the finite catalogue truncation. -/
lemma log_weights (n : ℕ) : coeff n (egfTrunc n) =
    ∑ m ∈ Icc 1 n, (∑ j ∈ m.divisors, (-1:ℚ)^(j+1))*(coeff n (L^m))/m := by
  obtain ⟨B,hB⟩ : X ∣ L := X_dvd_iff.mpr (by simp [L])
  let f := fun k j : ℕ => ((-1:ℚ)^(j+1) / ((j:ℚ)*k)) * coeff n (L^(k*j))
  have vanish : ∀ k j, n<k*j → f k j=0 := by
    intro k j h; dsimp [f]; rw [hB,mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero]
  calc coeff n (egfTrunc n) = ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 n, f k j := by
         simp [egfTrunc,f,map_sum,coeff_C_mul,pow_mul]
       _ = _ := group_products n f vanish
       _ = _ := by
         apply sum_congr rfl
         intro m hm
         rw [Finset.sum_mul,Finset.sum_div]
         rw [←Nat.sum_divisorsAntidiagonal' (fun _ j => (-1:ℚ)^(j+1)*coeff n (L^m)/m)]
         apply sum_congr rfl
         intro p hp
         have e := (Nat.mem_divisorsAntidiagonal.mp hp).1
         dsimp [f]; rw [e,←Nat.cast_mul,Nat.mul_comm p.2 p.1,e]; ring

/-- Finite summation by parts turns a uniform prefix bound into a variation bound. -/
lemma variation_bound (w g : ℕ → ℝ) (N : ℕ) {B : ℝ} (_hb : 0≤B)
    (hpref : ∀ m ≤ N, |∑ i ∈ range m, g i| ≤ B) :
    |∑ i ∈ range N, w i*g i| ≤
      (|w (N-1)|+∑ i ∈ range (N-1), |w (i+1)-w i|)*B := by
  have ab := Finset.sum_range_by_parts w g N
  simp only [smul_eq_mul] at ab
  rw [ab,add_mul,Finset.sum_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpref N le_rfl) (abs_nonneg _)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpref (i+1) (by have := mem_range.mp hi; omega)) (abs_nonneg _)

lemma weighted_limit (w : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (l K C : ℝ) (hK : 0≤K)
    (hg : ∀ m : ℕ, |∑ i ∈ range m, (g i-l)| ≤ K*(m:ℝ)^(2/5:ℝ))
    (hw : ∀ n : ℕ, 0<n →
      |w n (n-1)|+∑ i ∈ range (n-1), |w n (i+1)-w n i| ≤ C*(n:ℝ)^(-(1/2:ℝ)))
    (mass : Tendsto (fun n : ℕ => ∑ i ∈ range n, w n i) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ∑ i ∈ range n, w n i*g i) atTop (𝓝 l) := by
  have herr : Tendsto (fun n : ℕ => ∑ i ∈ range n, w n i*(g i-l)) atTop (𝓝 0) := by
    have hz := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp tendsto_natCast_atTop_atTop).const_mul (C*K)
    apply squeeze_zero_norm' _ (by simpa using hz)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hb : 0≤K*(n:ℝ)^(2/5:ℝ) := by positivity
    have e := variation_bound (w n) (fun i => g i-l) n hb (fun m hm =>
      (hg m).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)) hK))
    rw [Real.norm_eq_abs]
    apply e.trans
    calc _ ≤ (C*(n:ℝ)^(-(1/2:ℝ)))*(K*(n:ℝ)^(2/5:ℝ)) := mul_le_mul_of_nonneg_right (hw n hn) hb
         _ = (C*K)*(n:ℝ)^(-(1/10:ℝ)) := by
           rw [show (-(1/10):ℝ)= -(1/2)+2/5 by norm_num,Real.rpow_add hn']; ring
         _ = _ := by norm_num
  have ht := herr.add (mass.mul_const l)
  rw [one_mul,zero_add] at ht
  apply ht.congr' (Eventually.of_forall _)
  intro n
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  ring

lemma normalize (rho : ℝ) (hr : 0<rho) (l : ℝ) (hl : 0<l)
    (h : Tendsto (fun n : ℕ => (n:ℝ)*rho^n*((coeff n (egfTrunc n):ℚ):ℝ)) atTop (𝓝 l)) :
    (fun n : ℕ => ((a n : ℚ):ℝ)) ~[atTop] (fun n : ℕ => (n.factorial:ℝ)*l/((n:ℝ)*rho^n)) := by
  apply isEquivalent_of_tendsto_one
  have ht := h.div_const l
  rw [div_self hl.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnf : (0:ℝ)<n.factorial := by positivity
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  dsimp [a]
  push_cast
  field_simp

/-- The exact unsigned Stirling weights give positivity and supply the Newton-inequality proof in H2. -/
lemma logarithm_stirling (n m : ℕ) :
    (n.factorial:ℚ)*coeff n (L^m)=(m.factorial:ℚ)*(n.stirlingFirst m:ℚ) := by
  have derivL : (1-X)*derivative ℚ L=1 := by
    ext j
    rw [sub_mul,one_mul,map_sub]
    cases j with
    | zero => simp [coeff_derivative,L,coeff_mk]
    | succ j =>
      rw [coeff_succ_X_mul,coeff_derivative,coeff_derivative,coeff_one,if_neg (by omega)]
      simp only [L,coeff_mk,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
      field_simp
      <;> ring
  have recurrence (n m : ℕ) :
      ((n:ℚ)+1)*coeff (n+1) (L^(m+1)) =
        (n:ℚ)*coeff n (L^(m+1))+((m:ℚ)+1)*coeff n (L^m) := by
    have h : (1-X)*derivative ℚ (L^(m+1))=C ((m:ℚ)+1)*L^m := by
      rw [derivative_pow,Nat.add_sub_cancel,show C ((m:ℚ)+1)=(m+1:ℕ) by simp]
      linear_combination ((m+1:ℕ):PowerSeries ℚ)*L^m*derivL
    have e := congrArg (coeff n) h
    rw [sub_mul,one_mul,map_sub,coeff_derivative,coeff_C_mul] at e
    cases n with
    | zero => simp at e ⊢; linarith
    | succ j => rw [coeff_succ_X_mul,coeff_derivative] at e; push_cast at *; linarith
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp [coeff_zero_eq_constantCoeff_apply,L]
  | succ n ih =>
    cases m with
    | zero => simp [coeff_one]
    | succ m =>
      rw [Nat.factorial_succ n,Nat.factorial_succ m,Nat.stirlingFirst_succ_succ]
      push_cast
      have h := ih (m+1)
      rw [Nat.factorial_succ] at h
      push_cast at h
      linear_combination (n.factorial:ℚ)*(recurrence n m)+(n:ℚ)*h+
        ((m:ℚ)+1)*(ih m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330498.main := by
  intro arithmetic kernel
  let g := (fun i : ℕ => ((∑ j ∈ (i+1).divisors, (-1:ℚ)^(j+1):ℚ):ℝ))
  let w := (fun n i : ℕ => (n:ℝ)*(1-Real.exp (-1))^n*((coeff n (L^(i+1)):ℚ):ℝ)/(i+1:ℕ))
  obtain ⟨K,hK,hg⟩ := arithmetic
  obtain ⟨mass,C,hw⟩ := kernel
  have avg := weighted_limit w g (Real.log 2) K C hK hg hw mass
  apply normalize _ (by have := Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ)<0); linarith)
    _ (Real.log_pos (by norm_num))
  apply avg.congr' (Eventually.of_forall _)
  intro n
  rw [log_weights]
  push_cast
  rw [Finset.mul_sum,show Icc 1 n=Ico 1 (n+1) by ext; simp,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp [g,w]
  simp only [Nat.add_comm 1 i,Nat.cast_add,Nat.cast_one]
  push_cast
  ring

end OMA.R_oeis_a330498_R1
