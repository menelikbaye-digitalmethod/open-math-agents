import OMAStatements.S_oeis_a180364

/-!
# Ratio and root-ratio monotonicity for Sun's weighted binomial sums

The sequence and monotonicity conjecture are due to Zhi-Wei Sun (OEIS
A180364). The three-term recurrence recorded in the sequence entry is
proved from the sum by a rational telescoping certificate. Explicit
two-sided estimates then control the quotient, its limit, and its strict
log convexity. An argument for the arithmetic means of the logarithms
transfers these properties to the successive root ratios.
-/


section A180364Part1

namespace OMA.A180364.Recurrence
open Finset

noncomputable def U (n k : ℕ) : ℝ := (n.choose k : ℝ) * ((n+k).choose k : ℝ)

private lemma shiftN (n k : ℕ) :
    (n.choose k : ℝ) * (n+1) = ((n+1).choose k : ℝ) * (n+1-(k:ℝ)) := by
  by_cases h : k ≤ n+1
  · have eq := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_mul_succ_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using eq
  · simp [Nat.choose_eq_zero_of_lt (show n<k by omega),Nat.choose_eq_zero_of_lt (show n+1<k by omega)]

private lemma shiftK (n k : ℕ) :
    ((n.choose (k+1) : ℕ) : ℝ) * (k+1) = (n.choose k : ℝ) * (n-(k:ℝ)) := by
  by_cases h : k ≤ n
  · have z := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at z
    linarith
  · simp [Nat.choose_eq_zero_of_lt (show n<k by omega),Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

lemma row_shift (n k : ℕ) :
    U n k = U (n+1) k * ((n:ℝ)+1-k)/(n+k+1) := by
  apply (eq_div_iff (by positivity)).mpr
  unfold U
  rw [show n+1+k=n+k+1 by omega]
  have h := shiftN (n+k) k
  push_cast at h
  linear_combination (n.choose k : ℝ)*h + (((n+k+1).choose k : ℕ):ℝ)*shiftN n k

lemma col_shift (n k : ℕ) :
    U n (k+1) = U n k * ((n:ℝ)-k)*(n+k+1)/(k+1)^2 := by
  apply (eq_div_iff (by positivity)).mpr
  unfold U
  rw [show n+(k+1)=n+k+1 by omega]
  have h := congrArg (fun a : ℕ => (a:ℝ)) (Nat.add_one_mul_choose_eq (n+k) k)
  push_cast at h
  linear_combination ((k:ℝ)+1)*(((n+k+1).choose (k+1):ℕ):ℝ)*shiftK n k -
    (n.choose k : ℝ)*((n:ℝ)-k)*h

noncomputable def A (n : ℝ) := (2*n+3)*(6*n^2+18*n-7)
noncomputable def B (n : ℝ) := (n+1)*(2*n^2+10*n+11)
noncomputable def C (n : ℝ) := (n+2)*(2*n^2+2*n-1)
noncomputable def R (n k : ℝ) : ℝ :=
  -2*k^2*(2*n+3)*(8*k^2*n^2+24*k^2*n-4*k^2-8*k*n^2-24*k*n-8*k+2*n^2+6*n+7) /
    ((k+n+1)*(k+n+2))
noncomputable def T (n k : ℕ) := U n k * (2*(k:ℝ)+1)^2
noncomputable def G (n k : ℕ) := U (n+2) k * R n k

private lemma certificate (n k : ℕ) :
    C n * T (n+2) k - A n * T (n+1) k + B n * T n k = G n (k+1) - G n k := by
  unfold T G
  rw [row_shift n k, row_shift (n+1) k, col_shift (n+2) k]
  unfold R A B C
  push_cast
  field_simp
  ring

noncomputable def seq (n : ℕ) := ∑ k ∈ range (n+1), T n k

theorem recurrence (n : ℕ) :
    C n * seq (n+2) = A n * seq (n+1) - B n * seq n := by
  have hz {m k : ℕ} (h : m<k) : T m k=0 := by simp [T,U,Nat.choose_eq_zero_of_lt h]
  have e₁ : (∑ k ∈ range (n+3), T n k) = seq n := by
    rw [sum_range_succ,sum_range_succ]; simp [hz (show n<n+1 by omega),hz (show n<n+2 by omega),seq]
  have e₂ : (∑ k ∈ range (n+3), T (n+1) k) = seq (n+1) := by
    rw [sum_range_succ]; simp [hz (show n+1<n+2 by omega),seq]
  have eq := sum_congr (s₁:=range (n+3)) rfl (fun k _ => certificate n k)
  have tel : (∑ k ∈ range (n+3), (G n (k+1)-G n k)) = G n (n+3)-G n 0 :=
    sum_range_sub _ _
  have hi : G n (n+3) = 0 := by simp [G,U]
  have lo : G n 0 = 0 := by simp [G,R]
  rw [tel,hi,lo,sub_zero] at eq
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,e₁,e₂] at eq
  change C n * (∑ k ∈ range (n+3), T (n+2) k) = _
  linarith only [eq]

end OMA.A180364.Recurrence

end A180364Part1

section A180364Part2

namespace OMA.A180364.Recurrence

open OMA.S_oeis_a180364
private lemma seq_eq (n : ℕ) : seq n = (a n : ℝ) := by
  simp [seq,T,U,a,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]

theorem registered (n : ℕ) :
    ((n:ℝ)+2)*(2*(n:ℝ)^2+2*n-1)*(a (n+2):ℝ) =
      (2*(n:ℝ)+3)*(6*(n:ℝ)^2+18*n-7)*(a (n+1):ℝ) -
      ((n:ℝ)+1)*(2*(n:ℝ)^2+10*n+11)*(a n:ℝ) := by
  simpa only [A,B,C,seq_eq] using recurrence n

end OMA.A180364.Recurrence

end A180364Part2

section A180364Part3

/- Algebraic certificates for the weighted Delannoy quotient recurrence.
The two bounds enclose the same cubic expansion in 1/n, with error 1/n³. -/
namespace OMA.A180364

noncomputable def loNum (x : ℝ) :=
  (192+128*Real.sqrt 2)*x^3 + (288+192*Real.sqrt 2)*x^2 -
    (224+162*Real.sqrt 2)*x + 141+143*Real.sqrt 2
noncomputable def hiNum (x : ℝ) := loNum x+128
def den (x : ℝ) := 64*x^3
private def cA (x : ℝ) := (2*x+3)*(6*x^2+18*x-7)
private def cB (x : ℝ) := (x+1)*(2*x^2+10*x+11)
private def cC (x : ℝ) := (x+2)*(2*x^2+2*x-1)

private theorem lo_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < loNum x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have hc0 : 0 < (192 + 128 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc1 : 0 < (3744 + 2496 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc2 : 0 < (23968 + 15966 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc3 : 0 < (50637 + 33731 * Real.sqrt 2) := by linarith only [lb,ub]
  have H : 0 < ((((192 + 128 * Real.sqrt 2)*y + (3744 + 2496 * Real.sqrt 2))*y + (23968 + 15966 * Real.sqrt 2))*y + (50637 + 33731 * Real.sqrt 2)) := by positivity
  calc
    0 < ((((192 + 128 * Real.sqrt 2)*y + (3744 + 2496 * Real.sqrt 2))*y + (23968 + 15966 * Real.sqrt 2))*y + (50637 + 33731 * Real.sqrt 2)) := H
    _ = loNum (y+6) := by
      unfold loNum
      ring

private theorem cA_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < cA x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have H : 0 < (((12*y + 270)*y + 1984)*y + 4755) := by positivity
  calc
    0 < (((12*y + 270)*y + 1984)*y + 4755) := H
    _ = cA (y+6) := by
      unfold cA
      ring

private theorem cB_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < cB x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have H : 0 < (((2*y + 48)*y + 381)*y + 1001) := by positivity
  calc
    0 < (((2*y + 48)*y + 381)*y + 1001) := H
    _ = cB (y+6) := by
      unfold cB
      ring

private theorem cC_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < cC x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have H : 0 < (((2*y + 42)*y + 291)*y + 664) := by positivity
  calc
    0 < (((2*y + 42)*y + 291)*y + 664) := H
    _ = cC (y+6) := by
      unfold cC
      ring

private theorem next_lo_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < cA x*loNum x*den (x+1) - cB x*den x*den (x+1) - cC x*loNum x*loNum (x+1) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have hc0 : 0 < (32768 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc1 : 0 < ((-212368) + 1277952 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc2 : 0 < ((-7076528) + 20805480 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc3 : 0 < ((-93892630) + 181233504 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc4 : 0 < ((-620288838) + 891890772 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc5 : 0 < ((-2041134829) + 2352982820 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc6 : 0 < ((-2677317544) + 2600901088 * Real.sqrt 2) := by linarith only [lb,ub]
  have H : 0 < (((((((32768 * Real.sqrt 2)*y + ((-212368) + 1277952 * Real.sqrt 2))*y + ((-7076528) + 20805480 * Real.sqrt 2))*y + ((-93892630) + 181233504 * Real.sqrt 2))*y + ((-620288838) + 891890772 * Real.sqrt 2))*y + ((-2041134829) + 2352982820 * Real.sqrt 2))*y + ((-2677317544) + 2600901088 * Real.sqrt 2)) := by positivity
  calc
    0 < (((((((32768 * Real.sqrt 2)*y + ((-212368) + 1277952 * Real.sqrt 2))*y + ((-7076528) + 20805480 * Real.sqrt 2))*y + ((-93892630) + 181233504 * Real.sqrt 2))*y + ((-620288838) + 891890772 * Real.sqrt 2))*y + ((-2041134829) + 2352982820 * Real.sqrt 2))*y + ((-2677317544) + 2600901088 * Real.sqrt 2)) := H
    _ = cA (y+6)*loNum (y+6)*den (y+6+1) - cB (y+6)*den (y+6)*den (y+6+1) - cC (y+6)*loNum (y+6)*loNum (y+6+1) := by
      unfold loNum den cA cB cC
      linear_combination -(((((((((((-32768)*y + (-2064384))*y + (-57596928))*y + (-934140928))*y + (-9706570248))*y + (-67018397976))*y + (-307495895938))*y + (-904173247302))*y + (-1546250412873))*y + (-1171853528264))) * sq

private theorem next_hi_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < cC x*hiNum x*hiNum (x+1) - cA x*hiNum x*den (x+1) + cB x*den x*den (x+1) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have hc0 : 0 < (32768 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc1 : 0 < (64912 + 1474560 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc2 : 0 < (1915568 + 27182232 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc3 : 0 < (21932566 + 263366816 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc4 : 0 < (120847686 + 1417290156 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc5 : 0 < (316237293 + 4023163612 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc6 : 0 < (306427816 + 4712830496 * Real.sqrt 2) := by linarith only [lb,ub]
  have H : 0 < (((((((32768 * Real.sqrt 2)*y + (64912 + 1474560 * Real.sqrt 2))*y + (1915568 + 27182232 * Real.sqrt 2))*y + (21932566 + 263366816 * Real.sqrt 2))*y + (120847686 + 1417290156 * Real.sqrt 2))*y + (316237293 + 4023163612 * Real.sqrt 2))*y + (306427816 + 4712830496 * Real.sqrt 2)) := by positivity
  calc
    0 < (((((((32768 * Real.sqrt 2)*y + (64912 + 1474560 * Real.sqrt 2))*y + (1915568 + 27182232 * Real.sqrt 2))*y + (21932566 + 263366816 * Real.sqrt 2))*y + (120847686 + 1417290156 * Real.sqrt 2))*y + (316237293 + 4023163612 * Real.sqrt 2))*y + (306427816 + 4712830496 * Real.sqrt 2)) := H
    _ = cC (y+6)*hiNum (y+6)*hiNum (y+6+1) - cA (y+6)*hiNum (y+6)*den (y+6+1) + cB (y+6)*den (y+6)*den (y+6+1) := by
      unfold hiNum loNum den cA cB cC
      linear_combination -((((((((((32768*y + 2064384)*y + 57596928)*y + 934140928)*y + 9706570248)*y + 67018397976)*y + 307495895938)*y + 904173247302)*y + 1546250412873)*y + 1171853528264)) * sq

private theorem drop_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < loNum x*den (x+1) - hiNum (x+1)*den x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have hc0 : 0 < (18432 + 12288 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc1 : 0 < (442368 + 298752 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc2 : 0 < (3983808 + 2731968 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc3 : 0 < (15967936 + 11152320 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc4 : 0 < (24063168 + 17177408 * Real.sqrt 2) := by linarith only [lb,ub]
  have H : 0 < (((((18432 + 12288 * Real.sqrt 2)*y + (442368 + 298752 * Real.sqrt 2))*y + (3983808 + 2731968 * Real.sqrt 2))*y + (15967936 + 11152320 * Real.sqrt 2))*y + (24063168 + 17177408 * Real.sqrt 2)) := by positivity
  calc
    0 < (((((18432 + 12288 * Real.sqrt 2)*y + (442368 + 298752 * Real.sqrt 2))*y + (3983808 + 2731968 * Real.sqrt 2))*y + (15967936 + 11152320 * Real.sqrt 2))*y + (24063168 + 17177408 * Real.sqrt 2)) := H
    _ = loNum (y+6)*den (y+6+1) - hiNum (y+6+1)*den (y+6) := by
      unfold hiNum loNum den
      ring

private theorem convex_pos (x : ℝ) (hx : 6 ≤ x) :
    0 < loNum x*loNum (x+2)*den (x+1)^2 - hiNum (x+1)^2*den x*den (x+2) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y+6 := ⟨x-6, by linarith, by ring⟩
  have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
  have hc0 : 0 < (654311424 + 469762048 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc1 : 0 < (39485177856 + 28377612288 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc2 : 0 < (1057146011648 + 760618156032 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc3 : 0 < (16484658118656 + 11875327672320 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc4 : 0 < (165036654821376 + 119049051586560 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc5 : 0 < (1100443580502016 + 794951001038848 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc6 : 0 < (4888841701113856 + 3537146181304320 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc7 : 0 < (13960302477856768 + 10117249795350528 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc8 : 0 < (23262909456146432 + 16888661186772992 * Real.sqrt 2) := by linarith only [lb,ub]
  have hc9 : 0 < (17245557660659712 + 12543223484096512 * Real.sqrt 2) := by linarith only [lb,ub]
  have H : 0 < ((((((((((654311424 + 469762048 * Real.sqrt 2)*y + (39485177856 + 28377612288 * Real.sqrt 2))*y + (1057146011648 + 760618156032 * Real.sqrt 2))*y + (16484658118656 + 11875327672320 * Real.sqrt 2))*y + (165036654821376 + 119049051586560 * Real.sqrt 2))*y + (1100443580502016 + 794951001038848 * Real.sqrt 2))*y + (4888841701113856 + 3537146181304320 * Real.sqrt 2))*y + (13960302477856768 + 10117249795350528 * Real.sqrt 2))*y + (23262909456146432 + 16888661186772992 * Real.sqrt 2))*y + (17245557660659712 + 12543223484096512 * Real.sqrt 2)) := by positivity
  calc
    0 < ((((((((((654311424 + 469762048 * Real.sqrt 2)*y + (39485177856 + 28377612288 * Real.sqrt 2))*y + (1057146011648 + 760618156032 * Real.sqrt 2))*y + (16484658118656 + 11875327672320 * Real.sqrt 2))*y + (165036654821376 + 119049051586560 * Real.sqrt 2))*y + (1100443580502016 + 794951001038848 * Real.sqrt 2))*y + (4888841701113856 + 3537146181304320 * Real.sqrt 2))*y + (13960302477856768 + 10117249795350528 * Real.sqrt 2))*y + (23262909456146432 + 16888661186772992 * Real.sqrt 2))*y + (17245557660659712 + 12543223484096512 * Real.sqrt 2)) := H
    _ = loNum (y+6)*loNum (y+6+2)*den (y+6+1)^2 - hiNum (y+6+1)^2*den (y+6)*den (y+6+2) := by
      unfold hiNum loNum den
      linear_combination -((((((((((201326592*y + 12324962304)*y + 335045197824)*y + 5309480337408)*y + 54067959545856)*y + 367016656711680)*y + 1661221244567552)*y + 4836407547850752)*y + 8221291818246144)*y + 6219537468936192)) * sq

end OMA.A180364

namespace OMA.A180364
open Filter Topology OMA.S_oeis_a180364

noncomputable def lo (x : ℝ) := loNum x / den x
noncomputable def hi (x : ℝ) := hiNum x / den x
private noncomputable def advance (x z : ℝ) := (cA x - cB x/z)/cC x

private theorem den_pos {x : ℝ} (h : 0<x) : 0<den x := by unfold den; positivity

private theorem envelope_step {x z : ℝ} (hx : 6≤x) (hz : lo x ≤ z ∧ z ≤ hi x) :
    lo (x+1) ≤ advance x z ∧ advance x z ≤ hi (x+1) := by
  have hd := den_pos (show 0<x by linarith)
  have hd1 := den_pos (show 0<x+1 by linarith)
  have hlp := lo_pos _ hx
  have hhp : 0<hiNum x := by unfold hiNum; linarith
  have hl : 0<lo x := div_pos hlp hd
  have hpositive : 0<z := hl.trans_le hz.1
  have mono (a b : ℝ) (ha : 0<a) (hab:a≤b) : advance x a ≤ advance x b := by
    apply div_le_div_of_nonneg_right _ (cC_pos _ hx).le
    linarith only [div_le_div_of_nonneg_left (cB_pos _ hx).le ha hab]
  refine ⟨le_trans ?_ (mono _ _ hl hz.1), le_trans (mono _ _ hpositive hz.2) ?_⟩
  · unfold lo advance
    rw [div_div_eq_mul_div]
    field_simp [hd,hd1,hlp,cC_pos _ hx]
    nlinarith only [next_lo_pos x hx]
  · unfold hi advance
    rw [div_div_eq_mul_div]
    field_simp [hd,hd1,hhp,cC_pos _ hx]
    nlinarith only [next_hi_pos x hx]

private theorem envelope_drop {x : ℝ} (hx : 6 ≤ x) : hi (x+1) < lo x := by
  unfold hi lo
  rw [div_lt_div_iff₀ (den_pos (by linarith)) (den_pos (by linarith))]
  linarith only [drop_pos x hx]

private theorem envelope_convex {x : ℝ} (hx : 6 ≤ x) : hi (x+1)^2 < lo x * lo (x+2) := by
  unfold hi lo
  rw [div_pow,div_mul_div_comm,
    div_lt_div_iff₀ (pow_pos (den_pos (by linarith)) _) (mul_pos (den_pos (by linarith)) (den_pos (by linarith)))]
  nlinarith only [convex_pos x hx]

theorem apos (n : ℕ) : 0 < a n := by
  unfold a
  apply Finset.sum_pos'
  · intro _ _; omega
  · exact ⟨0, by simp, by simp⟩

theorem rpos (n : ℕ) : 0 < r n :=
  div_pos (by exact_mod_cast apos (n+1)) (by exact_mod_cast apos n)

def RatRec : Prop := ∀ n : ℕ,
  ((n:ℝ)+2)*(2*(n:ℝ)^2+2*n-1)*(a (n+2):ℝ) =
    (2*(n:ℝ)+3)*(6*(n:ℝ)^2+18*n-7)*(a (n+1):ℝ) -
    ((n:ℝ)+1)*(2*(n:ℝ)^2+10*n+11)*(a n:ℝ)

private theorem ratio_step (rec : RatRec) {n : ℕ} (hn : 6 ≤ n) :
    r (n+1) = advance n (r n) := by
  have hx : (6:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < a n := by exact_mod_cast apos n
  have hq : (0:ℝ) < a (n+1) := by exact_mod_cast apos (n+1)
  have hr := rec n
  change cC n * (a (n+2):ℝ) = cA n * (a (n+1):ℝ) - cB n * (a n:ℝ) at hr
  unfold r advance
  rw [div_div_eq_mul_div]
  field_simp [hp.ne',hq.ne',(cC_pos _ hx).ne']
  linear_combination hr

private theorem first_vals : a 0 = 1 ∧ a 1 = 19 ∧ a 2 = 205 ∧ a 3 = 1839 ∧
    a 4 = 14961 ∧ a 5 = 114483 ∧ a 6 = 839917 ∧ a 7 = 5975455 ∧ a 8 = 41524897 := by
  decide +kernel

theorem envelope (rec : RatRec) {n : ℕ} (hn : 6 ≤ n) :
    lo n ≤ r n ∧ r n ≤ hi n := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨_,_,_,_,_,_,v6,v7,_⟩ := first_vals
    have sq := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
    have lb : 1414213/1000000 < Real.sqrt 2 := by nlinarith only [sq,Real.sqrt_nonneg 2]
    have ub : Real.sqrt 2 < 1414214/1000000 := by nlinarith only [sq,Real.sqrt_nonneg 2]
    constructor <;> norm_num [lo, hi, loNum, hiNum, den, r, v6, v7] <;> linarith only [lb,ub]
  | succ n hn ih =>
    rw [ratio_step rec hn]
    push_cast
    exact envelope_step (by exact_mod_cast hn) ih

theorem ratio_decreases (rec : RatRec) (n : ℕ) : r (n+1) < r n := by
  by_cases h : 6 ≤ n
  · have big : (6:ℝ) ≤ n := by exact_mod_cast h
    have h1 := (envelope rec (n:=n+1) (by omega)).2
    push_cast at h1
    exact (h1.trans_lt (envelope_drop big)).trans_le (envelope rec h).1
  · obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := first_vals
    have hn : n ≤ 5 := by omega
    interval_cases n <;> norm_num [r,v0,v1,v2,v3,v4,v5,v6,v7,v8]

theorem ratio_log_convex (rec : RatRec) (n : ℕ) : r (n+1)^2 < r n * r (n+2) := by
  by_cases h : 6 ≤ n
  · have big : (6:ℝ) ≤ n := by exact_mod_cast h
    have h1 := (envelope rec (n:=n+1) (by omega)).2
    have h2 := (envelope rec (n:=n+2) (by omega)).1
    push_cast at h1 h2
    exact ((pow_le_pow_left₀ (rpos _).le h1 2).trans_lt (envelope_convex big)).trans_le
      (mul_le_mul (envelope rec h).1 h2
        (div_pos (lo_pos _ (by linarith)) (den_pos (by linarith))).le (rpos n).le)
  · obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := first_vals
    have hn : n ≤ 5 := by omega
    interval_cases n <;> norm_num [r,v0,v1,v2,v3,v4,v5,v6,v7,v8]

end OMA.A180364

end A180364Part3

section A180364Part4

namespace OMA.A180364
open Filter Topology OMA.S_oeis_a180364

private noncomputable def envelopePoly (c t : ℝ) : ℝ :=
  (192+128*Real.sqrt 2 + (288+192*Real.sqrt 2)*t
    - (224+162*Real.sqrt 2)*t^2 + (141+143*Real.sqrt 2+c)*t^3)/64

private theorem bound_limit (c : ℝ) : Tendsto
    (fun n : ℕ => (loNum n + c)/den n) atTop (𝓝 (3+2*Real.sqrt 2)) := by
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have cont : Continuous (envelopePoly c) := by unfold envelopePoly; fun_prop
  have h := (cont.tendsto 0).comp inv
  have e : envelopePoly c 0 = 3+2*Real.sqrt 2 := by unfold envelopePoly; ring
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change envelopePoly c (1/(n:ℝ)) = _
  unfold envelopePoly loNum den
  have hpos : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem registered_ratio_limit (rec : RatRec) :
    Tendsto r atTop (𝓝 (3+2*Real.sqrt 2)) := by
  have hlow : Tendsto (fun n : ℕ => lo n) atTop (𝓝 (3+2*Real.sqrt 2)) := by
    simpa [lo] using bound_limit 0
  have hhigh : Tendsto (fun n : ℕ => hi n) atTop (𝓝 (3+2*Real.sqrt 2)) := by
    simpa [hi,hiNum] using bound_limit 128
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    ((eventually_ge_atTop 6).mono fun _ hn => (envelope rec hn).1)
    ((eventually_ge_atTop 6).mono fun _ hn => (envelope rec hn).2)

end OMA.A180364

end A180364Part4

section A180364Part5

open Filter Topology Finset

namespace OMA.A180364

private def curvature (b x : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * (b n - n * x n) - n * ((n : ℝ)+1) * (x n - x (n+1))

/-- Strictly convex first differences of b make its sequence of averages b(n)/n
strictly convex for n ≥ 1, provided b(0)=0. -/
theorem convex_averages (b x : ℕ → ℝ) (h₀ : b 0 = 0)
    (hb : ∀ n, b (n+1) = b n + x n)
    (hx : ∀ n, 2 * x (n+1) < x n + x (n+2))
    (n : ℕ) (hn : 1 ≤ n) :
    b (n+1) / ((n:ℝ)+1) - b n / n <
    b (n+2) / ((n:ℝ)+2) - b (n+1) / ((n:ℝ)+1) := by
  have step (j : ℕ) : curvature b x j < curvature b x (j+1) := by
    have hpos : 0 < ((j:ℝ)+1)*((j:ℝ)+2)*(x j+x (j+2)-2*x (j+1)) :=
      mul_pos (by positivity) (by linarith [hx j])
    simp only [curvature, Nat.cast_add, Nat.cast_one, hb j]
    linarith only [hpos]
  have hcurv := (strictMono_nat_of_lt_succ step) (show 0 < n by omega)
  simp only [curvature, h₀, Nat.cast_zero, zero_mul, sub_zero, mul_zero] at hcurv
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnext : b (n+2) = b n + x n + x (n+1) := by rw [hb (n+1), hb n]
  rw [hnext, hb n]
  field_simp [hn₀.ne']
  linarith only [hcurv]

noncomputable def rootRatio (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a (n+1) ^ ((1:ℝ)/((n:ℝ)+1)) / a n ^ ((1:ℝ)/n)

theorem root_conclusions (a r : ℕ → ℝ) (L : ℝ) (ha : ∀ n, 0 < a n) (a₀ : a 0 = 1)
    (hr : ∀ n, r n = a (n+1)/a n) (hL : 0 < L) (lim : Tendsto r atTop (𝓝 L))
    (convex : ∀ n, r (n+1)^2 < r n * r (n+2)) :
    (∀ n : ℕ, 1 ≤ n → rootRatio a n < rootRatio a (n+1)) ∧
      Tendsto (rootRatio a) atTop (𝓝 1) := by
  let b (n : ℕ) := Real.log (a n)
  let x (n : ℕ) := Real.log (r n)
  have rp (n) : 0 < r n := by rw [hr]; exact div_pos (ha _) (ha _)
  have hb₀ : b 0 = 0 := by simp [b, a₀]
  have hb (n) : b (n+1) = b n + x n := by
    simp [b, x, hr, Real.log_div (ha _).ne' (ha _).ne']
  have hx (n) : 2 * x (n+1) < x n + x (n+2) := by
    have h := Real.log_lt_log (sq_pos_of_pos (rp (n+1))) (convex n)
    simpa [Real.log_pow, Real.log_mul (rp _).ne' (rp _).ne', x] using h
  let avg (n : ℕ) := b n / (n : ℝ)
  have root (n) : rootRatio a n = Real.exp (avg (n+1) - avg n) := by
    simp only [rootRatio, avg, b, Real.rpow_def_of_pos (ha _), Nat.cast_add, Nat.cast_one,
      Real.exp_sub, mul_one_div]
  constructor
  · intro n hn
    rw [root n, root (n+1), Real.exp_lt_exp]
    simpa [avg, Nat.cast_add, add_assoc] using convex_averages b x hb₀ hb hx n hn
  · have hsum (n) : (∑ j ∈ range n, x j) = b n := by
      induction n with
      | zero => simp [hb₀]
      | succ n ih => rw [sum_range_succ, ih, hb n]
    have hlog : Tendsto x atTop (𝓝 (Real.log L)) := (Real.continuousAt_log hL.ne').tendsto.comp lim
    have havg : Tendsto avg atTop (𝓝 (Real.log L)) := by
      simpa only [avg, hsum, div_eq_inv_mul] using hlog.cesaro
    have hshift := havg.comp (tendsto_add_atTop_nat 1)
    have hd := (Real.continuous_exp.tendsto _).comp (hshift.sub havg)
    simpa [Function.comp_def, sub_self, ← root] using hd

end OMA.A180364

end A180364Part5

section A180364Part6

namespace OMA.A180364

open Filter Topology Finset OMA.S_oeis_a180364

theorem registered_root_conclusions
    (lim : Tendsto r atTop (𝓝 (3+2*Real.sqrt 2)))
    (convex : ∀ n, r (n+1)^2 < r n * r (n+2)) :
    (∀ n : ℕ, 1 ≤ n → s n < s (n+1)) ∧ Tendsto s atTop (𝓝 1) := by
  have hp (n : ℕ) : 0 < (a n : ℝ) := by
    have h := single_le_sum (f := fun k => n.choose k * (n+k).choose k * (2*k+1)^2)
      (fun i (_ : i ∈ range (n+1)) => Nat.zero_le _) (mem_range.mpr (Nat.zero_lt_succ n))
    have h₁ : 1 ≤ a n := by simpa [a] using h
    exact_mod_cast (show 0 < a n by omega)
  exact root_conclusions (fun n => a n) r _ hp (by norm_num [a]) (fun _ => rfl)
    (by positivity) lim convex

end OMA.A180364

end A180364Part6

theorem OMA.solution : type_of% @OMA.S_oeis_a180364.main := by
  have lim := OMA.A180364.registered_ratio_limit OMA.A180364.Recurrence.registered
  exact ⟨OMA.A180364.ratio_decreases OMA.A180364.Recurrence.registered, lim,
    OMA.A180364.registered_root_conclusions lim
      (OMA.A180364.ratio_log_convex OMA.A180364.Recurrence.registered)⟩
