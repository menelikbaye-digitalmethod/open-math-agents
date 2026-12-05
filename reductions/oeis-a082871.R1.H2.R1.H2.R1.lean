import OMAReductions.R_oeis_a082871_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a082871_R1_H2_R1_H2_R1

def H1 : Prop := ∀ t : ℝ, 60184 ≤ t →
  t / (Real.log t - 1) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ)

def H2 : Prop := ∀ n : ℕ, 60184 ≤ n →
  (Nat.primeCounting n : ℝ) ≤ (n : ℝ) / (Real.log n - 11 / 10)

lemma segment {start prime x : ℕ} (hp : prime.Prime) (ple : prime ≤ 2 * start)
    (bits : (Nat.log 2 (2 * prime) + 1) * (2 * prime - 1 - 2 * start) + 2 ≤ start)
    (lo : 2 * start ≤ x) (hi : x < 2 * prime) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ 1 + (x+1).ascFactorial (2*p-1-x) < 2^(x/2) := by
  refine ⟨prime, hp, ple.trans lo, hi, ?_⟩
  let width := 2 * prime - 1 - x
  let digit := Nat.log 2 (2 * prime) + 1
  have end_le : x + width ≤ 2 * prime := by dsimp [width]; omega
  have width_le : width ≤ 2 * prime - 1 - 2 * start := by dsimp [width]; omega
  have index_le : digit * width + 2 ≤ x / 2 := by
    have := Nat.mul_le_mul_left digit width_le
    change digit * (2 * prime - 1 - 2 * start) + 2 ≤ start at bits
    omega
  have bound : (x+1).ascFactorial width ≤ 2^(digit * width) := by
    calc (x+1).ascFactorial width ≤ (x+width)^width := Nat.ascFactorial_le_pow_add x width
         _ ≤ (2^digit)^width := Nat.pow_le_pow_left (end_le.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le) _
         _ = _ := (pow_mul (2 : ℕ) digit width).symm
  have grow := Nat.pow_le_pow_right (by decide : 0 < 2) index_le
  rw [pow_add] at grow
  have pos : 0 < 2^(digit * width) := by positivity
  change 1 + (x+1).ascFactorial width < 2^(x/2)
  omega

lemma trial_prime {p : ℕ} (test : 2 ≤ p ∧
    (List.range (p.sqrt-1)).all (fun k => decide (p % (k+2) ≠ 0)) = true) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨test.1, ?_⟩
  intro divisor lo hi divides
  have check := List.all_eq_true.mp test.2 (divisor-2) (List.mem_range.mpr (by omega))
  have residue := of_decide_eq_true check
  change p % (divisor-2+2) ≠ 0 at residue
  rw [show divisor-2+2 = divisor by omega, Nat.mod_eq_zero_of_dvd divides] at residue
  exact residue rfl

private lemma chain_cover {x cap : ℕ} (tail : List ℕ) : ∀ start : ℕ,
    ((start :: (tail ++ [cap])).IsChain (fun a b =>
      (2 ≤ b ∧ (List.range (b.sqrt-1)).all (fun k => decide (b % (k+2) ≠ 0)) = true) ∧ b ≤ 2*a ∧
      (Nat.log 2 (2*b) + 1) * (2*b-1-2*a) + 2 ≤ a)) →
    2*start ≤ x → x < 2*cap →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ 1 + (x+1).ascFactorial (2*p-1-x) < 2^(x/2) := by
  induction tail with
  | nil =>
    intro start links lo hi
    have edge := (List.isChain_cons_cons.mp links).1
    exact segment (trial_prime edge.1) edge.2.1 edge.2.2 lo hi
  | cons next rest ih =>
    intro start links lo hi
    obtain ⟨edge, rest_links⟩ := List.isChain_cons_cons.mp links
    by_cases before : x < 2*next
    · exact segment (trial_prime edge.1) edge.2.1 edge.2.2 lo before
    · exact ih next rest_links (by omega) hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma initial {x : ℕ} (lo : 400 ≤ x) (hi : x / 2 < 60184) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ 1 + (x+1).ascFactorial (2*p-1-x) < 2^(x/2) := by
  apply chain_cover (cap := 60649)
    [211,223,233,241,251,263,271,283,293,307,317,331,347,359,373,389,401,421,439,
     461,479,503,523,547,571,593,619,647,673,701,733,761,787,823,859,887,919,953,
     991,1031,1069,1109,1153,1201,1249,1301,1327,1381,1433,1493,1553,1613,1669,
     1733,1801,1873,1951,2029,2099,2179,2251,2333,2423,2503,2593,2693,2797,2903,
     3011,3121,3229,3347,3469,3593,3727,3863,4007,4139,4283,4423,4567,4729,4889,
     5059,5237,5419,5591,5791,5987,6199,6397,6619,6841,7079,7331,7591,7853,8123,
     8389,8669,8951,9241,9547,9859,10181,10513,10861,11213,11587,11971,12347,
     12757,13177,13613,14057,14519,14983,15473,15973,16453,16963,17491,18013,
     18553,19121,19717,20333,20963,21617,22291,22973,23689,24421,25183,25969,
     26777,27611,28463,29347,30259,31193,32159,33091,34061,35059,36083,37139,
     38231,39343,40499,41687,42901,44159,45439,46771,48131,49547,51001,52501,
     54037,55621,57251,58921] 200
  · decide +kernel
  · exact lo
  · omega

private lemma scale_bounds {length : ℝ} (hl : 10 ≤ length) :
    0 < 1 / (4*length) ∧ 1 / (4*length) ≤ 1/40 ∧ 1 / (4*length) * length = 1/4 := by
  have positive : 0 < 4*length := by linarith
  refine ⟨div_pos one_pos positive, (div_le_iff₀ positive).2 (by linarith), ?_⟩
  field_simp

private lemma close_prime (lower : H1) (upper : H2) {n : ℕ} (hn : 60184 ≤ n)
    (hl : 10 ≤ Real.log (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ n*(1+1/(4*Real.log n)) := by
  let length := Real.log (n : ℝ)
  let scale := 1/(4*length)
  let endpoint := (n : ℝ)*(1+scale)
  have hnreal : 60184 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  change 10 ≤ length at hl
  obtain ⟨spos, small, identity⟩ := scale_bounds hl
  change 0 < scale at spos
  change scale ≤ 1/40 at small
  change scale * length = 1/4 at identity
  have nle : (n : ℝ) ≤ endpoint := by dsimp [endpoint]; nlinarith [mul_pos hpos spos]
  have endpos : 0 < endpoint := hpos.trans_le nle
  have loglo : length ≤ Real.log endpoint := Real.log_le_log hpos nle
  have loghi : Real.log endpoint ≤ length+scale := by
    dsimp only [endpoint]
    rw [Real.log_mul hpos.ne' (by linarith : 1+scale ≠ 0)]
    change length + Real.log (1+scale) ≤ length+scale
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+scale)]
  have compare : Real.log endpoint-1 < (1+scale)*(length-11/10) := by
    nlinarith only [loghi, small, identity]
  have ratio : (n : ℝ)/(length-11/10) < endpoint/(Real.log endpoint-1) := by
    apply (div_lt_div_iff₀ (by linarith : 0 < length-11/10) (by linarith : 0 < Real.log endpoint-1)).2
    calc (n : ℝ)*(Real.log endpoint-1) < n*((1+scale)*(length-11/10)) := mul_lt_mul_of_pos_left compare hpos
         _ = _ := (mul_assoc _ _ _).symm
  have strict := (upper n hn).trans_lt (ratio.trans_le (lower endpoint (hnreal.trans nle)))
  have more : Nat.primeCounting n < Nat.primeCounting ⌊endpoint⌋₊ := by exact_mod_cast strict
  simp only [← Nat.primesLE_card_eq_primeCounting] at more
  obtain ⟨p, member, absent⟩ := Finset.exists_mem_notMem_of_card_lt_card more
  obtain ⟨within, prime⟩ := Nat.mem_primesLE.mp member
  refine ⟨p, prime, ?_, ?_⟩
  · by_contra! h
    exact absent (Nat.mem_primesLE.mpr ⟨h,prime⟩)
  · exact (show (p : ℝ) ≤ (⌊endpoint⌋₊ : ℝ) by exact_mod_cast within).trans (Nat.floor_le endpos.le)

private lemma large (lower : H1) (upper : H2) {x : ℕ} (h : 60184 ≤ x/2) :
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x < 2*p ∧ 1 + (x+1).ascFactorial (2*p-1-x) < 2^(x/2) := by
  let n := x/2
  let length := Real.log (n : ℝ)
  let scale := 1/(4*length)
  have hn : 60184 ≤ n := h
  have hnreal : 60184 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have base_log := Real.log_le_log (by norm_num : 0 < (2:ℝ)^15)
    (show (2:ℝ)^15 ≤ n by norm_num; linarith)
  rw [Real.log_pow] at base_log
  change (15:ℝ) * Real.log 2 ≤ length at base_log
  have hl : 10 ≤ length := by linarith only [base_log, Real.log_two_gt_d9]
  obtain ⟨p, prime, nlt, tend⟩ := close_prime lower upper hn hl
  change (p : ℝ) ≤ (n : ℝ)*(1+scale) at tend
  obtain ⟨spos, small, identity⟩ := scale_bounds hl
  change 0 < scale at spos
  change scale ≤ 1/40 at small
  change scale * length = 1/4 at identity
  have ns := mul_le_mul_of_nonneg_left small hpos.le
  have close : 2*p ≤ 3*n := by
    have : 2*(p : ℝ) ≤ 3*n := by nlinarith only [tend, ns, hpos]
    exact_mod_cast this
  have xlo : 2*n ≤ x := by dsimp [n]; omega
  have xhi : x < 2*n+2 := by dsimp [n]; omega
  have past : x < 2*p := by omega
  refine ⟨p, prime, by omega, past, ?_⟩
  let width := 2*p-1-x
  have widthN : width + 2*n ≤ 2*p := by dsimp [width]; omega
  have widthR : (width : ℝ) + 2*(n : ℝ) ≤ 2*p := by exact_mod_cast widthN
  have widthL : (width : ℝ) ≤ 2*(n : ℝ)*scale := by nlinarith only [widthR, tend]
  have logbase : Real.log (3*(n : ℝ)) ≤ length+2 := by
    rw [Real.log_mul (by norm_num) hpos.ne']
    dsimp [length]; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (3:ℝ))]
  have widthlog := mul_le_mul widthL logbase (Real.log_nonneg (by linarith : 1 ≤ 3*(n : ℝ)))
    (show 0 ≤ 2*(n : ℝ)*scale by positivity)
  have budget : (2*(n : ℝ)*scale)*(length+2) ≤ 3*(n : ℝ)/5 := by
    have identityN := congrArg (fun v : ℝ => (n : ℝ)*v) identity
    nlinarith only [ns, identityN]
  have coeff := mul_lt_mul_of_pos_left (show (2:ℝ)/3 < Real.log 2 by linarith [Real.log_two_gt_d9]) hpos
  have real_pow : (2:ℝ)*(3*(n : ℝ))^width < (2:ℝ)^n := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    linarith only [widthlog, budget, coeff, hnreal, Real.log_two_lt_d9]
  have pow_bound : 2*(3*n)^width < 2^n := by exact_mod_cast real_pow
  have end_le : x + width ≤ 3*n := by dsimp [width]; omega
  have asc := (Nat.ascFactorial_le_pow_add x width).trans (Nat.pow_le_pow_left end_le width)
  have positive : 0 < (3*n)^width := by
    apply Nat.pow_pos
    omega
  change 1 + (x+1).ascFactorial width < 2^n
  omega

theorem main : H1 → H2 → OMA.R_oeis_a082871_R1_H2_R1.H2 := by
  intro lower upper x hx
  by_cases small : x/2 < 60184
  · exact initial hx small
  · exact large lower upper (by omega)

end OMA.R_oeis_a082871_R1_H2_R1_H2_R1
