import OMAStatements.S_oeis_a328685
import Mathlib
open OMA.S_oeis_a328685

/- Proves the generating function, recurrence, and asymptotic conjectures of
Colin Barker and Stefano Spezia for OEIS A328685, using the published
numerical table definition in A309038. This does not assert a separate
geometric extremality theorem. The argument sums the four linear pieces,
then computes the quartic expression in each residue class modulo four. -/

namespace A328685Proof

lemma sum_lin (n : ℕ) (a b : ℤ) :
    ∑ j ∈ Finset.range n, (a + 2*b*j) = n*a + b*n*((n : ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma area (n : ℕ) (hs : h1 n+h2 n+h3 n+h4 n = n^2) :
    a n = 4*n + (h1 n : ℤ)*(4*n+h1 n+1) +
      h2 n*(4*n+2*h1 n) + h3 n*(4*n+2*h1 n-h3 n-1) +
      h4 n*(4*n+2*h1 n-2*h3 n-2*h4 n-2) := by
  have e : n^2+1 = 1+h1 n+h2 n+h3 n+h4 n := by omega
  unfold a
  rw [e, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_add]
  have z : (∑ k ∈ Finset.range 1, T n k) = 4*(n : ℤ) := by simp [T]; ring
  have hA : (∑ j ∈ Finset.range (h1 n), T n (1+j)) =
      ∑ j ∈ Finset.range (h1 n), (4*(n : ℤ)+2 + 2*1*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp (disch := omega) only [T, if_pos]
    push_cast
    ring
  have hB : (∑ j ∈ Finset.range (h2 n), T n (1+h1 n+j)) =
      ∑ j ∈ Finset.range (h2 n), (4*(n : ℤ)+2*h1 n + 2*0*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp (disch := omega) only [T, if_pos, if_neg]
    ring
  have hC : (∑ j ∈ Finset.range (h3 n), T n (1+h1 n+h2 n+j)) =
      ∑ j ∈ Finset.range (h3 n), (4*(n : ℤ)+2*h1 n-2 + 2*(-1)*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp (disch := omega) only [T, if_pos, if_neg]
    push_cast
    ring
  have hD : (∑ j ∈ Finset.range (h4 n), T n (1+h1 n+h2 n+h3 n+j)) =
      ∑ j ∈ Finset.range (h4 n), (4*(n : ℤ)+2*h1 n-2*h3 n-4 + 2*(-2)*j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp (disch := omega) only [T, if_pos, if_neg]
    push_cast
    ring
  rw [z,hA,hB,hC,hD]
  simp only [sum_lin]
  ring

lemma dt (z : ℤ) (p : ℕ) (h : z = 8*(p : ℤ)) : (z/8).toNat = p := by
  rw [h]
  omega

lemma h4_0 (m : ℕ) : h4 (4*m+8) = 4*m^2+22*m+24 := by
  unfold h4 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h2_0 (m : ℕ) : h2 (4*m+8) = 4*m^2+6*m+8 := by
  unfold h2 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h3_0 (m : ℕ) : h3 (4*m+8) = 0 := by
  unfold h3 c s
  simp (disch := omega) only [if_neg, if_pos]
  norm_num <;> rfl

lemma h1_0 (m : ℕ) : h1 (4*m+8) = 8*m^2+36*m+32 := by
  rw [h1,h2_0,h3_0,h4_0]
  have h : (4*m+8)^2 = (4*m^2+6*m+8)+(4*m^2+22*m+24)+(8*m^2+36*m+32) := by ring
  omega


lemma h4_1 (m : ℕ) : h4 (4*m+9) = 4*m^2+24*m+29 := by
  unfold h4 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h2_1 (m : ℕ) : h2 (4*m+9) = 4*m^2+8*m+4 := by
  unfold h2 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h3_1 (m : ℕ) : h3 (4*m+9) = 4 := by
  unfold h3 c s
  simp (disch := omega) only [if_neg, if_pos]
  norm_num <;> rfl

lemma h1_1 (m : ℕ) : h1 (4*m+9) = 8*m^2+40*m+44 := by
  rw [h1,h2_1,h3_1,h4_1]
  have h : (4*m+9)^2 = (4*m^2+8*m+4)+(4)+(4*m^2+24*m+29)+(8*m^2+40*m+44) := by ring
  omega

lemma h4_2 (m : ℕ) : h4 (4*m+10) = 4*m^2+26*m+36 := by
  unfold h4 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h2_2 (m : ℕ) : h2 (4*m+10) = 4*m^2+10*m+12 := by
  unfold h2 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h3_2 (m : ℕ) : h3 (4*m+10) = 0 := by
  unfold h3 c s
  simp (disch := omega) only [if_neg, if_pos]
  norm_num <;> rfl

lemma h1_2 (m : ℕ) : h1 (4*m+10) = 8*m^2+44*m+52 := by
  rw [h1,h2_2,h3_2,h4_2]
  have h : (4*m+10)^2 = (4*m^2+10*m+12)+(0)+(4*m^2+26*m+36)+(8*m^2+44*m+52) := by ring
  omega

lemma h4_3 (m : ℕ) : h4 (4*m+11) = 4*m^2+28*m+45 := by
  unfold h4 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h2_3 (m : ℕ) : h2 (4*m+11) = 4*m^2+12*m+8 := by
  unfold h2 c s
  simp (disch := omega) only [if_neg, if_pos]
  apply dt
  push_cast
  ring

lemma h3_3 (m : ℕ) : h3 (4*m+11) = 0 := by
  unfold h3 c s
  simp (disch := omega) only [if_neg, if_pos]
  norm_num <;> rfl

lemma h1_3 (m : ℕ) : h1 (4*m+11) = 8*m^2+48*m+68 := by
  rw [h1,h2_3,h3_3,h4_3]
  have h : (4*m+11)^2 = (4*m^2+12*m+8)+(0)+(4*m^2+28*m+45)+(8*m^2+48*m+68) := by ring
  omega

lemma residue (n : ℕ) (hn : 8 ≤ n) :
    ∃ m, n = 4*m+8 ∨ n = 4*m+9 ∨ n = 4*m+10 ∨ n = 4*m+11 := by
  refine ⟨(n-8)/4, ?_⟩
  omega

lemma total (n : ℕ) : h1 n+h2 n+h3 n+h4 n = n^2 := by
  by_cases hn : 8 ≤ n
  · obtain ⟨m, rfl | rfl | rfl | rfl⟩ := residue n hn
    all_goals simp only [h1_0,h2_0,h3_0,h4_0,h1_1,h2_1,h3_1,h4_1,
      h1_2,h2_2,h3_2,h4_2,h1_3,h2_3,h3_3,h4_3]
    all_goals ring
  · interval_cases n <;> decide

def numerator (n : ℕ) : ℤ :=
  if n%2=0 then 5*(n:ℤ)^4+28*(n:ℤ)^3-76*(n:ℤ)^2+336*n-768
  else if n%4=1 then 5*(n:ℤ)^4+28*(n:ℤ)^3-66*(n:ℤ)^2+236*n-427
  else 5*(n:ℤ)^4+28*(n:ℤ)^3-58*(n:ℤ)^2+156*n-147

lemma scaled (n : ℕ) (hn : 5 ≤ n) : 8*a n = numerator n := by
  rw [area n (total n)]
  by_cases hn8 : 8 ≤ n
  · obtain ⟨m, rfl | rfl | rfl | rfl⟩ := residue n hn8
    all_goals simp only [h1_0,h2_0,h3_0,h4_0,h1_1,h2_1,h3_1,h4_1,
      h1_2,h2_2,h3_2,h4_2,h1_3,h2_3,h3_3,h4_3]
    all_goals unfold numerator
    all_goals simp (disch := omega) only [if_pos, if_neg]
    all_goals push_cast; ring
  · interval_cases n <;> norm_num [h1,h2,h3,h4,c,s,numerator] <;> decide

lemma scaled_recurrence (n : ℕ) (hn : 5 ≤ n) :
    8 * (a (n+14)-2*a (n+13)+a (n+12)-3*a (n+10)+6*a (n+9)-
      3*a (n+8)+3*a (n+6)-6*a (n+5)+3*a (n+4)-a (n+2)+2*a (n+1)-a n) =
    numerator (n+14)-2*numerator (n+13)+numerator (n+12)-3*numerator (n+10)+
      6*numerator (n+9)-3*numerator (n+8)+3*numerator (n+6)-6*numerator (n+5)+
      3*numerator (n+4)-numerator (n+2)+2*numerator (n+1)-numerator n := by
  linear_combination scaled (n+14) (by omega) - 2*scaled (n+13) (by omega) +
    scaled (n+12) (by omega) - 3*scaled (n+10) (by omega) + 6*scaled (n+9) (by omega) -
    3*scaled (n+8) (by omega) + 3*scaled (n+6) (by omega) - 6*scaled (n+5) (by omega) +
    3*scaled (n+4) (by omega) - scaled (n+2) (by omega) + 2*scaled (n+1) (by omega) - scaled n hn

set_option maxHeartbeats 1000000 in
lemma rec (n : ℕ) (hn : 5 ≤ n) :
    a (n+14)-2*a (n+13)+a (n+12)-3*a (n+10)+6*a (n+9)-
      3*a (n+8)+3*a (n+6)-6*a (n+5)+3*a (n+4)-a (n+2)+2*a (n+1)-a n = 0 := by
  have h := scaled_recurrence n hn
  have hnmod : n%4 < 4 := Nat.mod_lt n (by decide)
  have hn2 : n%2 = (n%4)%2 := (Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)).symm
  unfold numerator at h
  interval_cases e : n%4 <;>
    norm_num [Nat.add_mod, e, hn2, Nat.cast_add] at h <;>
    ring_nf at h ⊢ <;> linarith

open PowerSeries
set_option maxHeartbeats 2400000 in
lemma gf :
    (1-X)^5*(1+X)^3*(1+X^2)^3*G =
      (4*X*(1+5*X+17*X^2+27*X^3+46*X^4+52*X^5+54*X^6+
        28*X^7+29*X^8-7*X^9+5*X^10-17*X^11+4*X^12-
        6*X^13+12*X^14-14*X^15+8*X^16-4*X^17) : PowerSeries ℤ) := by
  have lhs : (1-X)^5*(1+X)^3*(1+X^2)^3*G =
    G-C 2*(G*X^1)+G*X^2-C 3*(G*X^4)+C 6*(G*X^5)-C 3*(G*X^6)+
    C 3*(G*X^8)-C 6*(G*X^9)+C 3*(G*X^10)-G*X^12+C 2*(G*X^13)-G*X^14 := by
    norm_num [map_ofNat]; ring
  have rhs : (4*X*(1+5*X+17*X^2+27*X^3+46*X^4+52*X^5+54*X^6+
        28*X^7+29*X^8-7*X^9+5*X^10-17*X^11+4*X^12-
        6*X^13+12*X^14-14*X^15+8*X^16-4*X^17) : PowerSeries ℤ) =
    C 4*X^1+C 20*X^2+C 68*X^3+C 108*X^4+C 184*X^5+C 208*X^6+
    C 216*X^7+C 112*X^8+C 116*X^9-C 28*X^10+C 20*X^11-C 68*X^12+
    C 16*X^13-C 24*X^14+C 48*X^15-C 56*X^16+C 32*X^17-C 16*X^18 := by
    norm_num [map_ofNat]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',G,coeff_mk,coeff_X_pow,coeff_C]
  by_cases hn : 19 ≤ n
  · simp (disch := omega) only [if_pos,if_neg]
    have h := rec (n-14) (by omega)
    have e1 : n-14+1=n-13 := by omega
    have e2 : n-14+2=n-12 := by omega
    have e3 : n-14+3=n-11 := by omega
    have e4 : n-14+4=n-10 := by omega
    have e5 : n-14+5=n-9 := by omega
    have e6 : n-14+6=n-8 := by omega
    have e7 : n-14+7=n-7 := by omega
    have e8 : n-14+8=n-6 := by omega
    have e9 : n-14+9=n-5 := by omega
    have e10 : n-14+10=n-4 := by omega
    have e11 : n-14+11=n-3 := by omega
    have e12 : n-14+12=n-2 := by omega
    have e13 : n-14+13=n-1 := by omega
    have e14 : n-14+14=n-0 := by omega
    simp only [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,Nat.sub_zero] at h
    simpa only [mul_zero,add_zero,zero_add,sub_zero] using h
  · interval_cases n <;>
      norm_num [area _ (total _),h1,h2,h3,h4,c,s] <;> decide +kernel

set_option maxHeartbeats 1000000 in
lemma recurrence (n : ℕ) (hn : 18 < n) : a n =
    2*a (n-1)-a (n-2)+3*a (n-4)-6*a (n-5)+3*a (n-6)-
    3*a (n-8)+6*a (n-9)-3*a (n-10)+a (n-12)-2*a (n-13)+a (n-14) := by
  have h := rec (n-14) (by omega)
  have e1 : n-14+1=n-13 := by omega
  have e2 : n-14+2=n-12 := by omega
  have e3 : n-14+3=n-11 := by omega
  have e4 : n-14+4=n-10 := by omega
  have e5 : n-14+5=n-9 := by omega
  have e6 : n-14+6=n-8 := by omega
  have e7 : n-14+7=n-7 := by omega
  have e8 : n-14+8=n-6 := by omega
  have e9 : n-14+9=n-5 := by omega
  have e10 : n-14+10=n-4 := by omega
  have e11 : n-14+11=n-3 := by omega
  have e12 : n-14+12=n-2 := by omega
  have e13 : n-14+13=n-1 := by omega
  have e14 : n-14+14=n-0 := by omega
  simp only [e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,Nat.sub_zero] at h
  linarith

lemma bounds (n : ℕ) (hn : 8 ≤ n) :
    5*(n : ℝ)^4 ≤ 8*(a n : ℝ) ∧
    8*(a n : ℝ) ≤ 5*(n : ℝ)^4 + 400*(n : ℝ)^3 := by
  have h := scaled n (by omega)
  have hnR : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) ≤ n := by positivity
  have hp2 : (n : ℝ)^2 ≥ 1 := by nlinarith
  have hp3 : (n : ℝ)^3 ≥ (n : ℝ) := by nlinarith
  have hp32 : (n : ℝ)^3 ≥ 8*(n : ℝ)^2 := by nlinarith
  unfold numerator at h
  split_ifs at h <;>
    have hh := congrArg (fun z : ℤ => (z : ℝ)) h
  all_goals push_cast at hh
  all_goals constructor <;> nlinarith only [hh,hnR,hp,hp2,hp3,hp32]

lemma asymptotic : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 5*(n : ℝ)^4/8) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have low : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (a n : ℝ)/(5*(n : ℝ)^4/8) := by
    filter_upwards [Filter.eventually_ge_atTop 8] with n hn
    have h := (bounds n hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 5*(n : ℝ)^4/8)).mpr
    nlinarith
  have upper : ∀ᶠ n : ℕ in Filter.atTop,
      (a n : ℝ)/(5*(n : ℝ)^4/8) ≤ 1+80/(n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 8] with n hn
    have h := (bounds n hn).2
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 5*(n : ℝ)^4/8)).mpr
    have e : (1+80/(n : ℝ))*(5*(n : ℝ)^4/8) =
        (5*(n : ℝ)^4+400*(n : ℝ)^3)/8 := by
      field_simp [ne_of_gt hnpos]
      <;> ring
    rw [e]
    linarith
  have lim : Filter.Tendsto (fun n : ℕ => (1 : ℝ)+80/(n : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (80 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim low upper

end A328685Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a328685.main :=
  ⟨A328685Proof.gf, A328685Proof.recurrence, A328685Proof.asymptotic⟩
