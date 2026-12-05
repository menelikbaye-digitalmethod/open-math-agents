import OMAStatements.S_oeis_a180000

namespace OMA.R_oeis_a180000_R1
open OMA.S_oeis_a180000 Chebyshev Real Filter Asymptotics

/-- Upper prime-mass estimate, sampled only at perfect squares. -/
def H1 : Prop := ∀ s : ℝ, 1/2 < s → ∃ U : ℝ, 0 ≤ U ∧ ∀ k : ℕ, 1 ≤ k →
  theta ((k:ℝ)^2) - (k:ℝ)^2 ≤ U*((k:ℝ)^2)^s

/-- Lower prime-mass estimate on the same square mesh. -/
def H2 : Prop := ∀ s : ℝ, 1/2 < s → ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ, 1 ≤ k →
  (k:ℝ)^2 - theta ((k:ℝ)^2) ≤ L*((k:ℝ)^2)^s

lemma swing_pair (k : ℕ) :
    swing (2*k) = k.centralBinom ∧ swing (2*k+1) = (2*k+1)*k.centralBinom := by
  have fac : (2*k).factorial = k.centralBinom*k.factorial^2 := by
    simpa [Nat.centralBinom,two_mul,pow_two,Nat.mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial k k).symm
  have pos := Nat.pow_pos (n:=2) (Nat.factorial_pos k)
  constructor
  · rw [swing,show 2*k/2=k by omega,fac,Nat.mul_div_cancel _ pos]
  · rw [swing,show (2*k+1)/2=k by omega,Nat.factorial_succ,fac,← Nat.mul_assoc,
      Nat.mul_div_cancel _ pos]

lemma swing_bounds {n : ℕ} (hn : 2 ≤ n) :
    2^n ≤ n*swing n ∧ swing n ≤ n*2^n := by
  let k := n/2
  have hk : 0 < k := by dsimp [k]; omega
  have lo := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  have hi := Nat.centralBinom_le_four_pow k
  have e : (2:ℕ)^(2*k)=4^k := by rw [pow_mul]; rfl
  have parity : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
  rcases parity with he | he
  · rw [he,(swing_pair k).1,e]
    exact ⟨lo,hi.trans (by nlinarith [Nat.mul_le_mul_right (4^k) (show 1≤2*k by omega)])⟩
  · rw [he,(swing_pair k).2,pow_succ,e]
    constructor
    · have mult := Nat.mul_le_mul_right k.centralBinom (show 2*(2*k) ≤ (2*k+1)*(2*k+1) by nlinarith)
      nlinarith
    · apply Nat.mul_le_mul_left
      omega

lemma swing_error {n : ℕ} (hn : 2 ≤ n) :
    |log (swing n) - (n:ℝ)*log 2| ≤ log n := by
  obtain ⟨lo,hi⟩ := swing_bounds hn
  have hp : 0 < swing n := by
    by_contra! h
    have z : swing n=0 := by omega
    simp [z] at lo
  have hnr : (n:ℝ) ≠ 0 := by positivity
  have hs : (swing n:ℝ) ≠ 0 := by positivity
  have low := log_le_log (by positivity : 0 < (2:ℝ)^n)
    (show (2:ℝ)^n ≤ n*(swing n:ℝ) by exact_mod_cast lo)
  have high := log_le_log (by positivity : 0 < (swing n:ℝ))
    (show (swing n:ℝ) ≤ n*(2:ℝ)^n by exact_mod_cast hi)
  rw [log_mul hnr hs,log_pow] at low
  rw [log_mul hnr (by positivity),log_pow] at high
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma interpolate (upper : H1) (lower : H2) {s : ℝ} (hs : 1/2 < s) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |theta n - n| ≤ C*(n:ℝ)^s := by
  obtain ⟨U,u0,hu⟩ := upper s hs
  obtain ⟨L,l0,hl⟩ := lower s hs
  refine ⟨U*(4:ℝ)^s+L+3,?_⟩
  intro n hn
  let k := n.sqrt
  have k1 : 1 ≤ k := Nat.le_sqrt'.mpr (by omega)
  have x1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have left : (k:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have right : (n:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  have kr : (1:ℝ) ≤ k := by exact_mod_cast k1
  have near : (k:ℝ) ≤ sqrt n := le_sqrt_of_sq_le left
  have sm : sqrt n ≤ (n:ℝ)^s := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le x1 hs.le
  have s0 : 0 ≤ s := by linarith
  have bound : ((k:ℝ)+1)^2 ≤ 4*n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr kr) (show 0 ≤ 3*(k:ℝ)+1 by positivity)]
  have lpow := rpow_le_rpow (sq_nonneg (k:ℝ)) left s0
  have upow := rpow_le_rpow (sq_nonneg ((k:ℝ)+1)) bound s0
  rw [mul_rpow (by norm_num) (by positivity)] at upow
  have lh := hl k k1
  have uh := hu (k+1) (by omega)
  push_cast at uh
  have tlo := theta_mono left
  have thi := theta_mono right
  have vl := mul_le_mul_of_nonneg_left lpow l0
  have vu := mul_le_mul_of_nonneg_left upow u0
  have v1 : 1 ≤ (n:ℝ)^s := by exact kr.trans (near.trans sm)
  have signL := mul_nonneg l0 (rpow_nonneg (Nat.cast_nonneg n) s)
  have signU := mul_nonneg u0 (mul_nonneg (rpow_nonneg (by norm_num : (0:ℝ)≤4) s)
    (rpow_nonneg (Nat.cast_nonneg n) s))
  apply abs_le.mpr
  constructor <;> nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a180000.main := by
  intro upper lower ε hε
  let s : ℝ := 1/2+ε
  have hs : 1/2 < s := by dsimp [s]; linarith
  obtain ⟨C,hC⟩ := interpolate upper lower hs
  obtain ⟨B,hB⟩ := psi_sub_theta_le_mul_sqrt
  apply isBigO_iff.mpr
  refine ⟨C+|B|+2,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hr : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have sm : sqrt n ≤ (n:ℝ)^s := by rw [sqrt_eq_rpow]; exact rpow_le_rpow_of_exponent_le hr hs.le
  have hp : 0 < swing n := by
    obtain ⟨h,_⟩ := swing_bounds hn
    by_contra! bad
    simp [show swing n=0 by omega] at h
  have ea : log (a n) = psi n-log (swing n) := by
    rw [a,log_div _ (by positivity),psi_eq_log_lcmUpto]
    · rfl
    · exact_mod_cast Nat.lcmUpto_ne_zero n
  have err := abs_le.mp (swing_error hn)
  have th := abs_le.mp (hC n hn)
  have lo := theta_le_psi (n:ℝ)
  have ub := (hB (n:ℝ)).trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left sm (abs_nonneg B)))
  have lg := log_le_rpow_div (Nat.cast_nonneg n) (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at lg
  change ‖log (a n)-(n:ℝ)*(1-log 2)‖ ≤ (C+|B|+2)*‖(n:ℝ)^s‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg n) s),ea]
  have pos := mul_nonneg (abs_nonneg B) (rpow_nonneg (Nat.cast_nonneg n) s)
  apply abs_le.mpr
  constructor <;> nlinarith

end OMA.R_oeis_a180000_R1
