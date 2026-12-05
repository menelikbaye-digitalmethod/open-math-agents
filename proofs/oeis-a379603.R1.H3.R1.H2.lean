import OMAReductions.R_oeis_a379603_R1_H3_R1

/-!
The four digit and gap lemmas below are from Alex Sieke's even-length proof,
https://github.com/lefttosolve2/open-math-agents/pull/71374
at fac244a77d10798f8561639533737cf9070ba137. The odd quotient-27 estimates,
normalization and digit-scale argument are given below.
-/

namespace OddSquareGap

open OMA.R_oeis_a379603_R1

-- Subtract each digit from 3 to form the complement in a string of threes.
lemma smallComplement (m x : ℕ) (hx : x < 10 ^ m)
    (hd : ∀ i : ℕ, x / 10 ^ i % 10 ≤ 3) :
    ∃ d : ℕ, 3 * (x + d) + 1 = 10 ^ m ∧ ∀ i : ℕ, d / 10 ^ i % 10 ≤ 3 := by
  induction m generalizing x with
  | zero =>
    simp at hx
    subst x
    exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    have hx0 : x % 10 ≤ 3 := by simpa using hd 0
    have hx' : x / 10 < 10 ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hx)
    obtain ⟨d, he, hd'⟩ := ih (x / 10) hx' (by
      intro i
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hd (i + 1))
    let y := 10 * d + (3 - x % 10)
    have hy : y / 10 = d := by dsimp [y]; omega
    refine ⟨y, ?_, ?_⟩
    · dsimp [y]
      rw [pow_succ, ← he]
      omega
    · intro i
      cases i with
      | zero => simp [y]; omega
      | succ i =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hy]
        exact hd' i

lemma lowBlock (x d m : ℕ) (hm : m ≤ d)
    (hd : ∀ i : ℕ, i < d → 6 ≤ x % 10 ^ d / 10 ^ i % 10) :
    2 * 10 ^ m ≤ 3 * (x % 10 ^ m) + 2 := by
  let a := x % 10 ^ d
  have hv : (10 : ℕ) ^ m ∣ 10 ^ d := pow_dvd_pow _ hm
  have hr : a % 10 ^ m = x % 10 ^ m := Nat.mod_mod_of_dvd x hv
  rw [← hr]
  apply lower_bound_of_digits_ge_six
  intro i hi
  have h := hd i (lt_of_lt_of_le hi hm)
  change 6 ≤ a / 10 ^ i % 10 at h
  have hs : a = (a / 10 ^ m) * 10 ^ m + a % 10 ^ m := by
    rw [mul_comm, Nat.div_add_mod]
  calc
    6 ≤ a / 10 ^ i % 10 := h
    _ = a % 10 ^ m / 10 ^ i % 10 := by
      conv_lhs => rw [hs]
      exact div_ten_pow_add_of_lt (Nat.mod_lt _ (by positivity)) hi

lemma powTenNine (j : ℕ) : ∃ t : ℕ, 10 ^ j = 9 * t + 1 := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨10 * t + 1, by rw [pow_succ, ht]; ring⟩

lemma gapImpossible (x L Q : ℕ) (hL : 0 < L)
    (hd : 2 * L ≤ 3 * (x % L) + 2)
    (hlo : 9 * x + L + 7 ≤ (9 * Q + 7) * L)
    (hhi : (9 * Q + 7) * L ≤ 9 * x + 7 * L) : False := by
  have hsplit := Nat.div_add_mod x L
  have hr := Nat.mod_lt x hL
  by_cases hq : Q ≤ x / L
  · have hmul := Nat.mul_le_mul_left L hq
    nlinarith only [hlo, hsplit, hmul, hd]
  · have hmul := Nat.mul_le_mul_left L (show x / L + 1 ≤ Q by omega)
    nlinarith only [hhi, hsplit, hmul, hr]

end OddSquareGap

namespace OddSquareMaximum
open OMA.S_oeis_a379603 OMA.R_oeis_a379603_R1

private lemma headroom (n k : ℕ) (hn : 5≤n)
    (h : k < 10^(2*n+1)-(10*evenValue n+6)) : 3*k+11≤50*10^n := by
  let B := 10^n
  have M : 10^(2*n+1)=10*B^2 := by dsimp [B]; rw [pow_succ',mul_comm 2 n,pow_mul]
  have e : 100^n=B^2 := by dsimp [B]; rw [←pow_mul,mul_comm, pow_mul]; rfl
  obtain ⟨m,hm⟩ := three_dvd_five_pow_add_one n
  change 5*B+1=3*m at hm
  have hB : 100000≤B := Nat.pow_le_pow_right (by decide : 0<10) hn
  have pos : m≤B^2 := by nlinarith only [hm,hB,Nat.mul_le_mul hB hB]
  unfold evenValue at h
  rw [e,M,hm,Nat.mul_div_cancel_left _ (by decide)] at h
  change 3*k+11≤50*B
  omega

end OddSquareMaximum

open OMA.S_oeis_a379603 OMA.R_oeis_a379603_R1 OddSquareMaximum

theorem OMA.solution : OMA.R_oeis_a379603_R1_H3_R1.H2 := by
  intro n k hn hk bound low high q27
  rw [q27] at high
  let B := 10^n
  have hB : 100000≤B := Nat.pow_le_pow_right (by decide : 0<10) hn
  have upper := headroom n k hn bound
  change 3*k+11≤50*B at upper
  have M : 10^(2*n+1)=10*B^2 := by dsimp [B]; rw [pow_succ',mul_comm 2 n,pow_mul]
  have ksquare : 27*(10*B^2)≤k^2 := by rw [← q27,← M]; exact Nat.div_mul_le_self _ _
  have lower : 164*B≤10*k := by
    by_contra! fail
    have := Nat.mul_le_mul fail.le fail.le
    nlinarith only [this,ksquare,Nat.mul_le_mul hB hB]
  have cEq : 2*k-27-1+28=2*k := by omega
  obtain ⟨D,hD,small⟩ := OddSquareGap.smallComplement (n+2) (2*k-27-1)
    (by rw [pow_add]; change 2*k-27-1<B*100; omega) high
  rw [pow_add] at hD
  change 3*(2*k-27-1+D)+1=B*100 at hD
  have hdmin : 35≤D := by omega
  have hdmax : D<B := by omega
  let j := Nat.log 10 D
  let h := 10^j
  have hd : h≤D := Nat.pow_log_le_self 10 (by omega)
  have hd10 : D<h*10 := by simpa [h,j,pow_succ] using Nat.lt_pow_succ_log_self (b:=10) (by decide) D
  have dig := small j
  change D/h%10≤3 at dig
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hd10)] at dig
  have hp : 0<h := by dsimp [h]; positivity
  have upperDigit : D < 4*h := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hh : 100≤h := by
    by_cases hj : 2≤j
    · exact Nat.pow_le_pow_right (n:=10) (by decide) hj
    · have : j=0 ∨ j=1 := by omega
      rcases this with hh|hh
      · simp [h,hh] at upperDigit; omega
      · have units := small 0
        simp at units
        simp [h,hh] at upperDigit
        omega
  have jn : j<n := by
    by_contra! hj
    have := Nat.pow_le_pow_right (n:=10) (by decide) hj
    change B≤h at this; omega
  let m := n+j+2
  let L := 10^m
  have hL : L=100*B*h := by dsimp [L,m,B,h]; rw [pow_add,pow_add]; ring
  have hm : m≤2*n+1 := by dsimp [m]; omega
  have hdL := OddSquareGap.lowBlock (k^2) (2*n+1) m hm low
  obtain ⟨v,hv⟩ := OddSquareGap.powTenNine (2*n+2-m)
  have dcomp : 100*B^2=L*(9*v+1) := by
    rw [← hv]; change 100*(10^n)^2=10^m*10^(2*n+2-m)
    rw [←pow_add,show m+(2*n+2-m)=2*n+2 by omega,pow_add,mul_comm 2 n,pow_mul]; ring
  have anchor : 2500*B^2=(9*(25*v+2)+7)*L := by nlinarith only [congrArg (fun t : ℕ => 25*t) dcomp]
  let E := 50*B-3*k
  have ee : E+3*k=50*B := by dsimp [E]; omega
  have diff : 9*k^2+E*(50*B+3*k)=2500*B^2 := by
    nlinarith only [congrArg (fun t : ℕ => t*(50*B+3*k)) ee]
  have el : 108*h≤100*E := by omega
  have eu : E≤6*h := by omega
  have mulLo := Nat.mul_le_mul el (show 99*B ≤ 50*B+3*k by omega)
  have mulHi := Nat.mul_le_mul eu (show 50*B+3*k≤100*B by omega)
  have lo : 9*k^2+L+7≤2500*B^2 := by rw [hL]; nlinarith only [mulLo,diff,Nat.mul_le_mul hB hh]
  have hi : 2500*B^2≤9*k^2+7*L := by rw [hL]; nlinarith only [mulHi,diff,Nat.zero_le (B*h)]
  rw [anchor] at lo hi
  exact OddSquareGap.gapImpossible (k^2) L (25*v+2) (pow_pos (by decide : 0<10) m) hdL lo hi
