import OMAStatements.S_oeis_a077602

/-!
The central-coefficient conjecture of Benoit Cloitre and Paul D. Hanna.
Successive rows of A074586 satisfy a binomial recurrence with positive corrections
from proper divisors. Their contribution is exponentially summable, so Wallis’
formula for binomial coefficients supplies the same limiting amplitude for the
normalized central coefficient and row sum.
-/

noncomputable section

namespace CloitreHanna
open OMA.S_oeis_a077602 Polynomial

theorem outside {n j : ℕ} (h : n ≤ j) : coef n j = 0 := by
  induction j generalizing n with
  | zero =>
    obtain rfl : n=0 := by omega
    rfl
  | succ j ih =>
    rw [coef]
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨_,lt⟩ := Finset.mem_Ico.mp hm
    rw [ih (by omega : m≤j),mul_zero]

def M (n : ℕ) : ℕ[X] := ∑ j ∈ Finset.range n, C (coef n j) * X^j
def E (n : ℕ) : ℕ[X] :=
  if n=1 then 1 else X * ∑ d ∈ Finset.Ico 1 n, if d∣n then M d else 0

@[simp] theorem coeff_M (n j : ℕ) : (M n).coeff j = coef n j := by
  unfold M
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  split <;> simp_all [outside]
@[simp] theorem mass (n : ℕ) : (M n).eval 1 = M1 n := by simp [M,M1,eval_finsetSum]

theorem step_coef (n j : ℕ) (hn : 0<n) :
    coef (n+1) (j+1)=coef n (j+1)+coef n j+
      ∑ m ∈ Finset.Ico 1 (n+1), if m∣n+1 then coef m j else 0 := by
  rw [coef,coef]
  simp_rw [Nat.succ_div,add_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_add_distrib,Finset.sum_Ico_succ_top (by omega : 1≤n) (fun i => n / i * coef i j)]
  simp [Nat.div_self hn]

theorem step (n : ℕ) (hn : 0<n) : M (n+1)=(1+X)*M n+E (n+1) := by
  ext j
  simp only [E,if_neg (by omega : n+1≠1),add_mul,one_mul,coeff_add,coeff_M]
  cases j with
  | zero => simp [coef,hn,Nat.succ_le_iff]
  | succ j =>
    rw [coeff_X_mul,coeff_X_mul,coeff_M,finsetSum_coeff,step_coef n j hn]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    split <;> simp

theorem init : M 1 = E 1 := by simp [M,E,coef]
theorem expand (n : ℕ) : M (n+1)=
    ∑ t ∈ Finset.range (n+1), (1+X)^(n-t)*E (t+1) := by
  induction n with
  | zero => simpa using init
  | succ n ih =>
    rw [step (n+1) (by omega),ih,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,pow_zero,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have lt := Finset.mem_range.mp hi
    rw [show n+1-i=n-i+1 by omega,pow_succ',mul_assoc]
end CloitreHanna

namespace CloitreHanna
open OMA.S_oeis_a077602 Polynomial

private theorem geometric (k : ℕ) : ∑ i ∈ Finset.range k, 3^i ≤ (3:ℕ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,pow_succ]; omega

private theorem half_dvd {d n : ℕ} (_lo : 0<d) (hd : d ∣ n) (lt : d<n) : d≤n/2 := by
  obtain ⟨q,rfl⟩ := hd
  have hq : 2≤q := by
    by_contra! bad
    interval_cases q <;> simp_all
  have := Nat.mul_le_mul_left d hq
  omega

private theorem error_aux {n : ℕ} (hn : 2≤n)
    (ih : ∀ d<n, M1 d ≤ 3^d) : (E n).eval 1 ≤ 3^(n/2+1) := by
  have hne : n≠1 := by omega
  simp only [E,if_neg hne,eval_mul,eval_X,one_mul,eval_finsetSum]
  let A := (Finset.Ico 1 n).filter (fun d => d∣n)
  have sub : A ⊆ Finset.range (n/2+1) := by
    intro d hd
    obtain ⟨i,dd⟩ := Finset.mem_filter.mp hd
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp i
    exact Finset.mem_range.mpr (by have := half_dvd lo dd hi; omega)
  calc ∑ d ∈ Finset.Ico 1 n, (if d ∣ n then M d else 0).eval 1
      = ∑ d ∈ A, M1 d := by
        rw [show A = (Finset.Ico 1 n).filter (fun d => d∣n) by rfl,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        split <;> simp [*]
    _ ≤ ∑ d ∈ A, 3^d := Finset.sum_le_sum (fun d hd => ih d ((Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2))
    _ ≤ ∑ d ∈ Finset.range (n/2+1), 3^d := Finset.sum_le_sum_of_subset_of_nonneg sub (by simp)
    _ ≤ _ := geometric _

theorem mass_bound (n : ℕ) : M1 n ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n≤3
    · interval_cases n <;> decide +kernel
    · have e := error_aux (by omega : 2≤n) ih
      obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
      have row_eq := congrArg (Polynomial.eval 1) (step j (by omega))
      simp only [mass,eval_add,eval_one,eval_X,eval_mul] at row_eq
      have lower := ih j (by omega)
      have p := Nat.pow_le_pow_right (n:=3) (by decide) (show (j+1)/2+1≤j by omega)
      rw [row_eq,pow_succ]
      omega

theorem error_bound (n : ℕ) : (E n).eval 1 ≤ 3^(n/2+1) := by
  by_cases h : 2≤n
  · exact error_aux h (fun d _ => mass_bound d)
  · interval_cases n <;> simp [E]
end CloitreHanna

namespace CloitreHanna
open OMA.S_oeis_a077602 Polynomial Filter Topology
def B (L j : ℕ) : ℝ := (L.choose j : ℝ)/2^L
def scale (n : ℕ) : ℝ := Real.sqrt (Real.pi*(n:ℝ)/2)
def center (n : ℕ) : ℕ := (n-1)/2
def piece (n t : ℕ) : ℝ :=
  if t<n then (∑ i ∈ (E (t+1)).support, ((E (t+1)).coeff i : ℝ) *
    (if i≤center n then scale n * B (n-(t+1)) (center n-i) else 0)) / (2:ℝ)^(t+1)
  else 0

theorem expand_at (n : ℕ) : M n =
    ∑ t ∈ Finset.range n, (1+X)^(n-(t+1))*E (t+1) := by
  cases n with
  | zero => simp [M]
  | succ k => simpa using expand k

theorem mass_sum (n : ℕ) : (M1 n : ℝ) / 2^n =
    ∑ t ∈ Finset.range n, (((E (t+1)).eval 1 : ℕ) : ℝ) / 2^(t+1) := by
  have e := congrArg (Polynomial.eval 1) (expand_at n)
  simp only [mass,eval_finsetSum,eval_mul,eval_pow,eval_add,eval_one,eval_X] at e
  rw [e,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have bound := Finset.mem_range.mp ht
  push_cast
  rw [show (2:ℝ)^n = 2^(n-(t+1))*2^(t+1) by rw [←pow_add];congr 1;omega]
  field_simp

private theorem pcoeff (P : ℕ[X]) (L j : ℕ) : (((1+X)^L)*P).coeff j =
    ∑ i ∈ P.support, P.coeff i * (if i≤j then L.choose (j-i) else 0) := by
  conv_lhs => rw [←P.sum_C_mul_X_pow_eq,Polynomial.sum_def,Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (1+X)^L * (C (P.coeff i)*X^i) = C (P.coeff i)*(X^i * (1+X)^L) by ring,
    coeff_C_mul,coeff_X_pow_mul',coeff_one_add_X_pow,Nat.cast_id]

theorem sum_piece (n : ℕ) : ∑' t, piece n t =
    scale n * (coef n (center n) : ℝ) / 2^n := by
  rw [tsum_eq_sum (s:=Finset.range n) (by intro b hb; simp_all [piece])]
  have e := congrArg (fun p : ℕ[X] => p.coeff (center n)) (expand_at n)
  simp only [coeff_M,finsetSum_coeff,pcoeff] at e
  rw [e,Nat.cast_sum,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have bound := Finset.mem_range.mp ht
  rw [piece,if_pos bound,Nat.cast_sum,Finset.mul_sum,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases fit : i≤center n
  · simp only [if_pos fit,Nat.cast_mul,B]
    rw [show (2:ℝ)^n = 2^(n-(t+1))*2^(t+1) by rw [←pow_add];congr 1;omega]
    ring
  · simp [fit]

theorem weight_sum (t : ℕ) : (∑ i ∈ (E (t+1)).support, ((E (t+1)).coeff i : ℝ)) =
    (((E (t+1)).eval 1 : ℕ) : ℝ) := by
  rw [Polynomial.eval_eq_sum,Polynomial.sum_def,Nat.cast_sum]; simp

theorem piece_lim (shift : ∀ m i : ℕ, Tendsto
    (fun n : ℕ => scale n * B (n-m) (center n-i)) atTop (𝓝 1)) (t : ℕ) :
    Tendsto (fun n => piece n t) atTop (𝓝 ((((E (t+1)).eval 1 : ℕ) : ℝ) / 2^(t+1))) := by
  have term (i : ℕ) : Tendsto (fun n : ℕ => ((E (t+1)).coeff i : ℝ) *
      (if i≤center n then scale n * B (n-(t+1)) (center n-i) else 0)) atTop
      (𝓝 ((E (t+1)).coeff i : ℝ)) := by
    apply Filter.Tendsto.congr' (f₁ := fun n => ((E (t+1)).coeff i : ℝ) *
      (scale n * B (n-(t+1)) (center n-i)))
    · filter_upwards [eventually_ge_atTop (2*i+1)] with n hn
      simp [center,show i≤(n-1)/2 by omega]
    · simpa using (shift (t+1) i).const_mul (((E (t+1)).coeff i : ℝ))
  apply Filter.Tendsto.congr' (f₁ := fun n => (∑ i ∈ (E (t+1)).support,
      ((E (t+1)).coeff i : ℝ) * (if i≤center n then scale n * B (n-(t+1)) (center n-i) else 0))
      / 2^(t+1))
  · filter_upwards [eventually_gt_atTop t] with n hn
    simp [piece,hn]
  · rw [←weight_sum]
    exact (tendsto_finsetSum _ (fun i _ => term i)).div_const _
end CloitreHanna

namespace CloitreHanna
open OMA.S_oeis_a077602 Polynomial Filter Topology

def weight (t : ℕ) : ℝ := (((E (t+1)).eval 1 : ℕ) : ℝ) / 2^(t+1)
theorem weight_nn (t : ℕ) : 0 ≤ weight t := by unfold weight; positivity

theorem sum_major : Summable (fun t : ℕ => ((t:ℝ)+1)*weight t) := by
  let r : ℝ := Real.sqrt 3 / 2
  have rt := Real.sq_sqrt (by norm_num : 0≤(3:ℝ))
  have root := Real.sqrt_nonneg (3:ℝ)
  have hroot : 1≤Real.sqrt 3 := by nlinarith
  have rr : 0≤r := by dsimp [r]; positivity
  have hr : r<1 := by dsimp [r]; nlinarith
  have geom := summable_geometric_of_lt_one rr hr
  have lin : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa using (summable_norm_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖<1 by simpa [Real.norm_eq_abs,abs_of_nonneg rr] using hr)).of_norm
  have total : Summable (fun n : ℕ => 3*r*(((n:ℝ)+1)*r^n)) := by
    simpa only [Pi.add_apply,add_mul,one_mul] using (lin.add geom).mul_left (3*r)
  apply total.of_nonneg_of_le (fun t => mul_nonneg (by positivity) (weight_nn t))
  intro t
  have major : (3:ℝ)^((t+1)/2) ≤ Real.sqrt 3 ^ (t+1) := by
    calc (3:ℝ)^((t+1)/2) = (Real.sqrt 3)^(2*((t+1)/2)) := by rw [pow_mul,rt]
         _ ≤ _ := pow_le_pow_right₀ hroot (by omega)
  have bound := error_bound (t+1)
  have eb : (((E (t+1)).eval 1 : ℕ):ℝ) ≤ (3:ℝ)^((t+1)/2+1) := by exact_mod_cast bound
  have w : weight t ≤ 3 * r^(t+1) := by
    dsimp [weight,r]
    rw [div_pow,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [pow_succ] at eb
    linarith
  calc ((t:ℝ)+1)*weight t ≤ ((t:ℝ)+1)*(3*r^(t+1)) := by gcongr
       _ = _ := by rw [pow_succ]; ring

theorem sum_weight : Summable weight := by
  apply sum_major.of_nonneg_of_le weight_nn
  intro t
  have := weight_nn t
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) this]

theorem weight_pos : 0 < ∑' m, weight m := by
  apply sum_weight.tsum_pos weight_nn 0
  norm_num [weight,E]
end CloitreHanna

namespace CloitreHanna
open OMA.S_oeis_a077602 Polynomial Filter Topology

private theorem geometry {n t : ℕ} (ht : t<n) :
    scale n ≤ Real.sqrt (Real.pi/2) * ((t:ℝ)+1) * Real.sqrt (((n-(t+1):ℕ):ℝ)+1) := by
  let L := n-(t+1)
  have hn : n≤(t+1)*(L+1) := by
    have h := Nat.mul_le_mul_right L (show 1 ≤ t+1 by omega)
    dsimp [L] at *
    rw [Nat.mul_add]; omega
  have qn : (n:ℝ) ≤ ((t:ℝ)+1)*((L:ℝ)+1) := by exact_mod_cast hn
  have growth : (n:ℝ) ≤ ((t:ℝ)+1)^2*((L:ℝ)+1) := by
    apply qn.trans
    gcongr
    nlinarith only [Nat.cast_nonneg (α:=ℝ) t,sq_nonneg (t:ℝ)]
  have sq := Real.sqrt_le_sqrt growth
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at sq
  rw [scale,show (Real.pi*(n:ℝ)/2)=(Real.pi/2)*(n:ℝ) by ring,Real.sqrt_mul (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left sq (Real.sqrt_nonneg _)

private theorem piece_bound {K : ℝ} (hK : 0<K)
    (hunif : ∀ L j, B L j ≤ K/Real.sqrt ((L:ℝ)+1)) (n t : ℕ) :
    ‖piece n t‖ ≤ (Real.sqrt (Real.pi/2)*K) * (((t:ℝ)+1)*weight t) := by
  by_cases ht : t<n
  · let U := Real.sqrt (Real.pi/2)*K*((t:ℝ)+1)
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have posb (L j:ℕ) : 0 ≤ B L j := by unfold B; positivity
    have ssc : 0 ≤ scale n := Real.sqrt_nonneg _
    have factor (i : ℕ) : 0 ≤ (if i≤center n then scale n * B (n-(t+1)) (center n-i) else 0) ∧
        (if i≤center n then scale n * B (n-(t+1)) (center n-i) else 0) ≤ U := by
      split
      · refine ⟨mul_nonneg ssc (posb _ _),?_⟩
        let L := n-(t+1)
        have hp : 0<Real.sqrt ((L:ℝ)+1) := by positivity
        calc scale n * B L (center n-i) ≤
            (Real.sqrt (Real.pi/2)*((t:ℝ)+1)*Real.sqrt ((L:ℝ)+1))*(K/Real.sqrt ((L:ℝ)+1)) :=
              mul_le_mul (geometry ht) (hunif _ _) (posb _ _) (by positivity)
             _ = U := by dsimp [U]; field_simp
      · exact ⟨le_rfl,hu⟩
    rw [piece,if_pos ht,Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (factor i).1)) (by positivity))]
    refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (factor i).2 (Nat.cast_nonneg _))) (by positivity)) ?_
    rw [←Finset.sum_mul,weight_sum]
    dsimp [weight,U]
    ring_nf
    rfl
  · rw [piece,if_neg ht,norm_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK.le) (mul_nonneg (by positivity) (weight_nn t))

theorem from_binomial
    (shift : ∀ m i : ℕ, Tendsto (fun n : ℕ => scale n * B (n-m) (center n-i)) atTop (𝓝 1))
    (unif : ∃ K : ℝ, 0<K ∧ ∀ L j, B L j≤K/Real.sqrt ((L:ℝ)+1)) :
    type_of% @OMA.S_oeis_a077602.main := by
  obtain ⟨K,hK,hu⟩ := unif
  let C := ∑' m, weight m
  have posC : 0 < C := weight_pos
  have full : Tendsto (fun n : ℕ => (M1 n : ℝ)/2^n) atTop (𝓝 C) := by
    simp_rw [mass_sum]
    exact sum_weight.hasSum_iff_tendsto_nat.mp sum_weight.hasSum
  have mid : Tendsto (fun n : ℕ => scale n*(coef n (center n):ℝ)/2^n) atTop (𝓝 C) := by
    simp_rw [←sum_piece]
    exact tendsto_tsum_of_dominated_convergence (sum_major.mul_left (Real.sqrt (Real.pi/2)*K))
      (piece_lim shift) (Filter.Eventually.of_forall (piece_bound hK hu))
  have actual : Tendsto (fun n : ℕ => (cen n : ℝ)*Real.sqrt (Real.pi*n/2)/2^n) atTop (𝓝 C) := by
    apply mid.congr'
    filter_upwards [eventually_gt_atTop 4] with n hn
    simp [cen,center,scale,show n≠2 by omega,show n≠4 by omega,mul_comm]
  have ratio := full.div actual (ne_of_gt posC)
  rw [div_self (ne_of_gt posC)] at ratio
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply ratio.congr'
  filter_upwards with n
  simp [Pi.div_apply,div_div_div_cancel_right₀,show (2:ℝ)^n≠0 by positivity]
end CloitreHanna

namespace CloitreLimit
open Filter Topology Real

def binMass (L j : ℕ) : ℝ := (L.choose j : ℝ) / (2:ℝ)^L

theorem mass_nonneg (L j : ℕ) : 0 ≤ binMass L j := by unfold binMass; positivity

theorem wallis_mass (k : ℕ) :
    Wallis.W k * (2*(k:ℝ)+1) * binMass (2*k) k ^ 2 = 1 := by
  have fn := Nat.add_choose_mul_factorial_mul_factorial k k
  rw [←two_mul] at fn
  have fac : ((2*k).choose k:ℝ) * (k.factorial:ℝ) * k.factorial = (2*k).factorial := by exact_mod_cast fn
  have ck : ((2*k).choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2*k)).ne'
  rw [Wallis.W_eq_factorial_ratio, ←fac, binMass, show 4*k=(2*k)*2 by omega,pow_mul]
  have fk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem even_mass : Tendsto (fun k:ℕ => sqrt (π*(k:ℝ))*binMass (2*k) k) atTop (𝓝 1) := by
  have limit := (Stirling.tendsto_self_div_two_mul_self_add_one.const_mul π).div
    Wallis.tendsto_W_nhds_pi_div_two (ne_of_gt Real.pi_div_two_pos)
  have target := limit.sqrt
  have one : sqrt (π*(1/2)/(π/2)) = 1 := by rw [show π*(1/2)/(π/2)=1 by field_simp]; simp
  rw [one] at target
  apply target.congr
  intro k
  change sqrt (π*((k:ℝ)/(2*(k:ℝ)+1))/Wallis.W k) = _
  have wp := Wallis.W_pos k
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mass_nonneg _ _))).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  have ww := wallis_mass k
  field_simp [ne_of_gt (Wallis.W_pos k)]
  nlinarith [congrArg (fun x : ℝ => π*(k:ℝ)*x) ww]

end CloitreLimit

namespace CloitreLimit
open Filter Topology

private theorem ratio (a b c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun n : ℕ => (a+c*n)/(b+c*n)) atTop (𝓝 1) := by
  simpa [hc] using tendsto_add_mul_div_add_mul_atTop_nhds a b c hc

private theorem row_col
    (even : Tendsto (fun k : ℕ => Real.sqrt (Real.pi*k)*binMass (2*k) k) atTop (𝓝 1))
    (A B : ℕ) : Tendsto
      (fun k : ℕ => Real.sqrt (Real.pi*k)*binMass (2*k+A) (k+B)) atTop (𝓝 1) := by
  have rows (u : ℕ) : Tendsto
      (fun k : ℕ => Real.sqrt (Real.pi*k)*binMass (2*k+u) k) atTop (𝓝 1) := by
    induction u with
    | zero => simpa using even
    | succ u ih =>
      have rat := ratio ((u:ℝ)+1) (2*((u:ℝ)+1)) 2 (by norm_num)
      have h := ih.mul rat
      rw [one_mul] at h
      apply h.congr'
      filter_upwards with k
      have choose := Nat.choose_mul_succ_eq (2*k+u) k
      rw [show 2*k+u+1-k=k+u+1 by omega] at choose
      have ce : ((2*k+u).choose k : ℝ)*((2*k+u:ℕ)+1:ℕ) =
          ((2*k+u+1).choose k : ℝ)*(k+u+1:ℕ) := by exact_mod_cast choose
      push_cast at ce
      unfold binMass
      rw [show 2*k+(u+1)=2*k+u+1 by omega,pow_succ]
      have hz : 0 < 2*((u:ℝ)+1)+2*k := by positivity
      field_simp
      linarith only [congrArg (fun z : ℝ => 2*Real.sqrt (Real.pi*k)*z) ce]
  induction B with
  | zero => simpa using rows A
  | succ B ih =>
    have rat := ratio ((A:ℝ)-B) ((B:ℝ)+1) 1 one_ne_zero
    have h := ih.mul rat
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop B] with k hk
    have choose := Nat.choose_succ_right_eq (2*k+A) (k+B)
    have ce : ((2*k+A).choose (k+B+1) : ℝ)*(k+B+1:ℕ) =
        ((2*k+A).choose (k+B):ℝ)*((2*k+A)-(k+B):ℕ) := by exact_mod_cast choose
    push_cast [Nat.cast_sub (by omega : k+B≤2*k+A)] at ce
    unfold binMass
    have hz : 0< (B:ℝ)+1+1*k := by positivity
    rw [show k+(B+1)=k+B+1 by omega]
    field_simp
    linarith only [congrArg (fun z : ℝ => Real.sqrt (Real.pi*k)*z) ce]

private theorem seq_shift
    (even : Tendsto (fun k : ℕ => Real.sqrt (Real.pi*k)*binMass (2*k) k) atTop (𝓝 1))
    (A B H : ℕ) : Tendsto (fun k : ℕ => Real.sqrt (Real.pi*(2*k+H)/2)*
      binMass (2*k+A) (k+B)) atTop (𝓝 1) := by
  have rat := (ratio (H:ℝ) 0 2 (by norm_num)).sqrt
  rw [Real.sqrt_one] at rat
  have h := rat.mul (row_col even A B)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [←mul_assoc,←Real.sqrt_mul (by positivity)]
  congr 2
  have kpos : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  field_simp
  ring

private theorem shifted_of
    (even : Tendsto (fun k : ℕ => Real.sqrt (Real.pi*k)*binMass (2*k) k) atTop (𝓝 1))
    (m i : ℕ) : Tendsto (fun n : ℕ => Real.sqrt (Real.pi*(n:ℝ)/2)*
      binMass (n-m) ((n-1)/2-i)) atTop (𝓝 1) := by
  let H := 2*(m+i+2)
  have phase (h : ℕ) (hk : H ≤ h) : Tendsto (fun k : ℕ => Real.sqrt (Real.pi*((2*k+h:ℕ):ℝ)/2)*
      binMass (2*k+h-m) ((2*k+h-1)/2-i)) atTop (𝓝 1) := by
    apply (seq_shift even (h-m) ((h-1)/2-i) h).congr
    intro k
    push_cast
    congr 2 <;> dsimp [H] at hk <;> omega
  intro s hs
  obtain ⟨K,hK⟩ := eventually_atTop.mp (phase H (by omega) hs)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (phase (H+1) (by omega) hs)
  apply eventually_atTop.mpr
  refine ⟨2*(K+J)+H,?_⟩
  intro n hn
  let k := (n-H)/2
  have split : n=2*k+H ∨ n=2*k+(H+1) := by dsimp [k]; omega
  rcases split with eq|eq
  · simpa only [←eq] using hK k (by dsimp [k]; omega)
  · simpa only [←eq] using hJ k (by dsimp [k]; omega)
/-- Removing finitely many trials and shifting the central coefficient by a fixed
number of places preserves the central binomial asymptotic. -/
theorem shifted_bin (m i : ℕ) : Tendsto (fun n : ℕ =>
    Real.sqrt (Real.pi*(n:ℝ)/2)*binMass (n-m) ((n-1)/2-i)) atTop (𝓝 1) :=
  shifted_of even_mass m i

end CloitreLimit

namespace CloitreLimit
open Real

private theorem one_le_wallis (k : ℕ) : 1 ≤ Wallis.W k := by
  induction k with
  | zero => simp [Wallis.W]
  | succ k ih =>
    rw [Wallis.W_succ]
    apply one_le_mul_of_one_le_of_one_le ih
    rw [div_mul_div_comm]
    apply (one_le_div (by positivity)).mpr
    nlinarith

private theorem even_bound (k : ℕ) :
    binMass (2*k) k ≤ 1 / sqrt ((2:ℝ)*k+1) := by
  have pos : 0 < (2:ℝ)*k+1 := by positivity
  apply (le_div_iff₀ (Real.sqrt_pos_of_pos pos)).mpr
  have b := wallis_mass k
  have h : ((2:ℝ)*k+1) * binMass (2*k) k ^ 2 ≤ 1 := by
    calc
      _ = 1 * (((2:ℝ)*k+1) * binMass (2*k) k ^ 2) := by ring
      _ ≤ Wallis.W k * (((2:ℝ)*k+1) * binMass (2*k) k ^ 2) :=
        mul_le_mul_of_nonneg_right (one_le_wallis k) (by positivity)
      _ = Wallis.W k * (2*(k:ℝ)+1)*binMass (2*k) k^2 := by ring
      _ = 1 := b
  have hh : (binMass (2*k) k * sqrt ((2:ℝ)*k+1))^2 ≤ 1^2 := by
    rw [mul_pow,sq_sqrt pos.le, mul_comm]
    simpa using h
  exact (sq_le_sq₀ (mul_nonneg (mass_nonneg _ _) (sqrt_nonneg _)) (by norm_num)).mp hh

private theorem odd_middle (k : ℕ) : binMass (2*k+1) k = binMass (2*(k+1)) (k+1) := by
  have eq := Nat.choose_symm_of_eq_add (n:=2*k+1) (a:=k+1) (b:=k) (by omega)
  have step : (2*(k+1)).choose (k+1) = 2*((2*k+1).choose k) := by
    rw [show 2*(k+1)=(2*k+1)+1 by omega, Nat.choose_succ_succ',eq]
    omega
  unfold binMass
  rw [step, show 2*(k+1)=(2*k+1)+1 by omega,pow_succ]
  push_cast
  field_simp
  simp only [pow_succ]
  ring

theorem uniform_bin : ∃ K : ℝ, 0<K ∧ ∀ L j, binMass L j ≤ K / sqrt ((L:ℝ)+1) := by
  refine ⟨1,zero_lt_one,fun L j => ?_⟩
  have central : binMass L j ≤ binMass L (L/2) := by
    unfold binMass
    gcongr
    exact_mod_cast Nat.choose_le_middle j L
  apply central.trans
  let k := L/2
  change binMass L k ≤ _
  rcases Nat.mod_two_eq_zero_or_one L with even | odd
  · have eq : L=2*k := by dsimp [k]; omega
    simpa only [eq,Nat.cast_mul,Nat.cast_ofNat] using even_bound k
  · have eq : L=2*k+1 := by dsimp [k]; omega
    conv_lhs => rw [eq,odd_middle]
    apply (even_bound (k+1)).trans
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.sqrt_le_sqrt
    rw [eq]
    push_cast
    linarith

end CloitreLimit

theorem OMA.solution : type_of% @OMA.S_oeis_a077602.main :=
  CloitreHanna.from_binomial CloitreLimit.shifted_bin CloitreLimit.uniform_bin
