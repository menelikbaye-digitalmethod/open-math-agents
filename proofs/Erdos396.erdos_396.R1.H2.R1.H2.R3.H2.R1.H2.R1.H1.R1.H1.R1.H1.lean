import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1

/-! The full first-moment limit in @CodeWhale44's reduction #87292.
Counting complete base-p residue blocks bounds the digit discrepancy by a
weighted prime count through the square root, which is negligible by
Chebyshev. A self-contained moving-window Mertens estimate follows from the
von Mangoldt divisor identity, Stirling, Chebyshev and discrete summation by
parts. It gives both harmonic bands. In the medium band we bound the two
transition intervals and the remaining rounding error uniformly. -/

namespace FirstMomentBlocks396

/-- Number of residues below the lower-half cutoff in a prefix of length `t`. -/
def blockCount (p h t : Nat) : Nat :=
  (t / p) * h + min (t % p) h

private theorem blockCount_succ (p h t : Nat) (hp : 0 < p) (hh : h ≤ p) :
    blockCount p h (t+1) = blockCount p h t + if t % p < h then 1 else 0 := by
  have hr := Nat.mod_lt t hp
  have hr' : (t+1) % p = (t%p+1) % p := by
    exact (Nat.mod_add_mod t p 1).symm
  unfold blockCount
  by_cases wrap : t%p+1 = p
  · rw [wrap, Nat.mod_self] at hr'
    rw [Nat.succ_div_of_mod_eq_zero hr', hr', Nat.add_mul]
    simp only [Nat.one_mul, Nat.zero_min]
    split <;> omega
  · have bound : t%p+1 < p := by omega
    rw [Nat.mod_eq_of_lt bound] at hr'
    rw [Nat.succ_div_of_mod_ne_zero (by omega), hr']
    split <;> omega

/-- Exact count of the good cofactor digits in an arbitrary translated interval. -/
theorem count_interval (p h a len : Nat) (hp : 0 < p) (hh : h ≤ p) :
    ((List.range' a len).filter (fun q => decide (q%p < h))).length +
        blockCount p h a = blockCount p h (a+len) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.filter_append, List.length_append]
    rw [show a+(n+1)=a+n+1 by omega, blockCount_succ p h (a+n) hp hh]
    simp only [Nat.one_mul]
    by_cases good : (a+n)%p<h
    · simp [good, List.filter]
      omega
    · simp [good, List.filter, ih]

/-- The upper-cube screen for a multiple is a single cutoff on its cofactor. -/
theorem cofactor_test (p q : Nat) (hp : 0 < p) :
    (2*(p*q)<p^3 ∧ 2*(((p*q)/p)%p)<p) ↔
      q < (p^2+1)/2 ∧ q%p < (p+1)/2 := by
  have cube : p^3 = p*(p^2) := by rw [Nat.pow_succ, Nat.mul_comm]
  have twice : 2*(p*q) = p*(2*q) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]
  rw [cube, twice, Nat.mul_lt_mul_left hp, Nat.mul_div_cancel_left _ hp]
  omega

/-- Number of multiples of `p`, including zero, strictly below the endpoint. -/
def quotientEnd (p : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => m/p+1

private theorem quotientEnd_step (p m : Nat) :
    quotientEnd p (m+1) = quotientEnd p m + if p ∣ m then 1 else 0 := by
  cases m with
  | zero => simp [quotientEnd]
  | succ t => simp only [quotientEnd, Nat.succ_div (a:=t) (b:=p)]; omega

private theorem quotientEnd_multiple (p m : Nat) (hit : p ∣ m) :
    quotientEnd p m = m/p := by
  cases m with
  | zero => simp [quotientEnd]
  | succ t => exact (Nat.succ_div_of_dvd hit).symm

def screened (p m : Nat) : Prop :=
  p ∣ m ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p

instance (p m : Nat) : Decidable (screened p m) := by unfold screened; infer_instance

def faultPrefix (p x : Nat) : Nat :=
  blockCount p ((p+1)/2) (min (quotientEnd p x) ((p^2+1)/2))

private theorem faultPrefix_step (p m : Nat) (hp : 0 < p) :
    faultPrefix p (m+1) = faultPrefix p m + if screened p m then 1 else 0 := by
  unfold faultPrefix
  rw [quotientEnd_step]
  by_cases hit : p ∣ m
  · have hm := Nat.mul_div_cancel_left' hit
    have test : screened p m ↔ m/p < (p^2+1)/2 ∧ m/p%p < (p+1)/2 := by
      unfold screened
      rw [and_iff_right hit]
      conv => lhs; rw [← hm]
      exact cofactor_test p (m/p) hp
    rw [if_pos hit, quotientEnd_multiple p m hit]
    simp only [test]
    by_cases below : m/p < (p^2+1)/2
    · rw [Nat.min_eq_left (show m/p+1 ≤ (p^2+1)/2 by omega),
          Nat.min_eq_left (Nat.le_of_lt below), blockCount_succ p _ _ hp (by omega)]
      simp [below]
    · rw [Nat.min_eq_right (show (p^2+1)/2 ≤ m/p+1 by omega),
          Nat.min_eq_right (by omega)]
      simp [below]
  · have miss : ¬screened p m := fun h => hit h.1
    simp [hit, miss]

/-- Exact contribution of a fixed prime in the original integer interval, with
both the cubic cutoff and the quotient-digit screen as in the first moment. -/
theorem count_faults (p a len : Nat) (hp : 0 < p) :
    ((List.range' a len).filter (fun m => decide (screened p m))).length +
        faultPrefix p a = faultPrefix p (a+len) := by
  induction len with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.filter_append, List.length_append]
    rw [show a+(n+1)=a+n+1 by omega, faultPrefix_step p (a+n) hp]
    simp only [Nat.one_mul]
    by_cases good : screened p (a+n)
    · simp [good, List.filter]
      omega
    · simp [good, List.filter, ih]

/-- The count lies on one side of its density, with sharp absolute numerator error
`h*(p-h)`; the bound is attained when the final residue equals `h`. -/
theorem block_discrepancy (p h t : Nat) (hp : 0 < p) (hh : h ≤ p) :
    h*t ≤ p*blockCount p h t ∧ p*blockCount p h t ≤ h*t+h*(p-h) := by
  let r := t%p
  have hr : r ≤ p := Nat.le_of_lt (Nat.mod_lt t hp)
  have rep : h*t = p*(t/p*h)+h*r := by
    conv => lhs; rw [← Nat.div_add_mod t p]
    simp [r, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  rw [rep]
  unfold blockCount
  rw [Nat.mul_add]
  change _ ≤ _ + p*min r h ∧ _ + p*min r h ≤ _
  by_cases small : r ≤ h
  · rw [Nat.min_eq_left small]
    have e : p*r = h*r+r*(p-h) := by
      conv => lhs; rw [← Nat.sub_add_cancel hh]
      rw [Nat.add_mul, Nat.mul_comm (p-h) r, Nat.add_comm]
    have b := Nat.mul_le_mul_right (p-h) small
    omega
  · have big : h ≤ r := by omega
    rw [Nat.min_eq_right big]
    have e : p*h = h*r+h*(p-r) := by
      conv => lhs; rw [← Nat.sub_add_cancel hr]
      rw [Nat.add_mul, Nat.mul_comm (p-r) h, Nat.mul_comm r h, Nat.add_comm]
    have b := Nat.mul_le_mul_left h (show p-r ≤ p-h by omega)
    omega

theorem interval_discrepancy (p h a len : Nat) (hp : 0 < p) (hh : h ≤ p) :
    let c := ((List.range' a len).filter (fun q => decide (q%p < h))).length
    p*c ≤ h*len+h*(p-h) ∧ h*len ≤ p*c+h*(p-h) := by
  dsimp only
  have start := block_discrepancy p h a hp hh
  have stop := block_discrepancy p h (a+len) hp hh
  rw [Nat.mul_add] at stop
  have size := congrArg (p * ·) (count_interval p h a len hp hh)
  simp only [Nat.mul_add] at size
  omega

/-- In the large-prime range, every multiple before the endpoint contributes. -/
theorem exact_large_prime_prefix (p x : Nat) (hp : 1 < p)
    (large : quotientEnd p x ≤ (p+1)/2) :
    faultPrefix p x = quotientEnd p x := by
  have sq : p ≤ p^2 := by
    rw [Nat.pow_two]
    simpa using (Nat.mul_le_mul_left p (show 1 ≤ p by omega))
  have cap : quotientEnd p x ≤ (p^2+1)/2 := by omega
  have short : quotientEnd p x < p := by omega
  unfold faultPrefix blockCount
  rw [Nat.min_eq_left cap, Nat.div_eq_of_lt short, Nat.mod_eq_of_lt short, Nat.min_eq_left large]
  simp

def cappedEnd (p x : Nat) := min (quotientEnd p x) ((p^2+1)/2)

private theorem quotientEnd_mono {p a b : Nat} (hab : a ≤ b) :
    quotientEnd p a ≤ quotientEnd p b := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

private theorem short_block (p h t : Nat) (hh : h < p) (ht : t ≤ h) :
    blockCount p h t = t := by
  have s : t < p := by omega
  simp [blockCount, Nat.div_eq_of_lt s, Nat.mod_eq_of_lt s, Nat.min_eq_left ht]

/-- Approximation by complete coverage or the ordinary density of digits, with
the cubic constraint enforced in the two endpoints. -/
def mainCount (p a b : Nat) : Nat :=
  let h := (p+1)/2
  let len := cappedEnd p b - cappedEnd p a
  if cappedEnd p b ≤ h then len else h*len/p

def errorCount (p b : Nat) : Nat :=
  if cappedEnd p b ≤ (p+1)/2 then 0 else p+1

/-- The discrepancy vanishes for primes whose quotient interval fits in the
first half-block. All other primes have additive error at most `p+1`. -/
theorem mainCount_error (p a b : Nat) (hp : 1 < p) (hab : a ≤ b) :
    let actual := faultPrefix p b - faultPrefix p a
    actual ≤ mainCount p a b + errorCount p b ∧
      mainCount p a b ≤ actual + errorCount p b := by
  let h := (p+1)/2
  let u := cappedEnd p a
  let v := cappedEnd p b
  have pos : 0 < p := by omega
  have hlt : h<p := by dsimp [h]; omega
  have uv : u ≤ v := by
    have mono := quotientEnd_mono (p:=p) hab
    dsimp [u,v,cappedEnd]
    omega
  change blockCount p h v - blockCount p h u ≤ _ ∧ _ ≤ blockCount p h v - blockCount p h u + _
  by_cases short : v ≤ h
  · rw [short_block p h v hlt short, short_block p h u hlt (Nat.le_trans uv short)]
    simp [mainCount, errorCount, short, u, v, h] at *
  · have hi : ¬cappedEnd p b ≤ (p+1)/2 := short
    simp only [mainCount, errorCount, if_neg hi]
    let len := v-u
    let c := ((List.range' u len).filter (fun q => decide (q%p<h))).length
    have ends : u+len = v := by dsimp [len]; omega
    have counted := count_interval p h u len pos (Nat.le_of_lt hlt)
    rw [ends] at counted
    have delta : blockCount p h v - blockCount p h u = c := by dsimp [c]; omega
    rw [delta]
    change c ≤ h*len/p+(p+1) ∧ h*len/p ≤ c+(p+1)
    have error := interval_discrepancy p h u len pos (Nat.le_of_lt hlt)
    change p*c ≤ h*len+h*(p-h) ∧ h*len ≤ p*c+h*(p-h) at error
    have coarse : h*(p-h) ≤ p*p :=
      Nat.mul_le_mul (Nat.le_of_lt hlt) (Nat.sub_le p h)
    have decomp := Nat.div_add_mod (h*len) p
    have rem := Nat.mod_lt (h*len) pos
    constructor
    · apply (Nat.mul_le_mul_left_iff pos).mp
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    · apply (Nat.mul_le_mul_left_iff pos).mp
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- The additive error is supported on primes in the square-root range. -/
theorem errorCount_support (p b : Nat) (large : 2*b < p^2) : errorCount p b = 0 := by
  have short : cappedEnd p b ≤ (p+1)/2 := by
    cases b with
    | zero => simp [cappedEnd, quotientEnd]
    | succ t =>
      apply Classical.byContradiction
      intro miss
      have long : (p+1)/2 ≤ t/p := by
        simp only [cappedEnd, quotientEnd] at miss
        omega
      have hl : p*((p+1)/2) ≤ t :=
        Nat.le_trans (Nat.mul_le_mul_left p long) (Nat.mul_div_le t p)
      have pp : p*p ≤ p*(2*((p+1)/2)) :=
        Nat.mul_le_mul_left p (by omega)
      have regroup : p*(2*((p+1)/2)) = 2*(p*((p+1)/2)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
      rw [regroup] at pp
      rw [Nat.pow_two] at large
      omega
  simp [errorCount, short]

/-- In the large-prime band the main term is exactly the ordinary multiple
count, with no cubic cutoff or digit-density weight. -/
theorem mainCount_large (p a b : Nat) (hp : 1<p) (hab : a≤b) (large : 2*b<p^2) :
    mainCount p a b = quotientEnd p b - quotientEnd p a := by
  have noError := errorCount_support p b large
  have short : cappedEnd p b ≤ (p+1)/2 := by
    unfold errorCount at noError
    split at noError <;> omega
  have growth := Nat.mul_le_mul_left p (show 2 ≤ p by omega)
  rw [Nat.mul_comm p 2, ← Nat.pow_two] at growth
  have cap : (p+1)/2 < (p^2+1)/2 := by omega
  have ub : quotientEnd p b ≤ (p+1)/2 := by
    unfold cappedEnd at short
    omega
  have ua := quotientEnd_mono (p:=p) hab
  unfold mainCount
  rw [if_pos short]
  unfold cappedEnd
  rw [Nat.min_eq_left (show quotientEnd p b ≤ (p^2+1)/2 by omega),
      Nat.min_eq_left (show quotientEnd p a ≤ (p^2+1)/2 by omega)]

end FirstMomentBlocks396

namespace FirstMomentBlocks396
open Finset

def momentPrimes (b : ℕ) : Finset ℕ := (Finset.range b).filter (fun p => Nat.Prime p ∧ 34 < p)

def momentFaults (m : ℕ) := m.primeFactors.filter
  (fun p => 34 < p ∧ 2*m < p^3 ∧ 2*((m/p)%p) < p)

private theorem row (m b : ℕ) (hm : 0 < m) (hb : m < b) :
    momentFaults m = (momentPrimes b).filter (fun p => screened p m) := by
  apply Finset.ext
  intro p
  constructor
  · intro found
    obtain ⟨factor, ht, hc, digit⟩ := Finset.mem_filter.mp found
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.le_of_dvd hm divides).trans_lt hb),
      prime, ht⟩, divides, hc, digit⟩
  · intro found
    obtain ⟨small, divides, hc, digit⟩ := Finset.mem_filter.mp found
    obtain ⟨_, prime, ht⟩ := Finset.mem_filter.mp small
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, divides, Nat.ne_of_gt hm⟩,
      ht, hc, digit⟩

private theorem column (p a b : ℕ) (hp : 0 < p) (hab : a ≤ b) :
    ((Ico a b).filter (fun m => screened p m)).card = faultPrefix p b - faultPrefix p a := by
  have c := count_faults p a (b-a) hp
  rw [show a+(b-a)=b by omega] at c
  exact Nat.eq_sub_of_add_eq c

/-- Exact reduction of the organizer's whole moment, for any positive integer
interval, to one explicit quotient/remainder expression at each prime. -/
theorem first_moment_formula (a b : ℕ) (ha : 0<a) (hab : a≤b) :
    (∑ m ∈ Ico a b, (momentFaults m).card) =
      ∑ p ∈ momentPrimes b, (faultPrefix p b - faultPrefix p a) := by
  calc
    _ = ∑ m ∈ Ico a b, ∑ p ∈ momentPrimes b, if screened p m then 1 else 0 := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨lo,hi⟩ := mem_Ico.mp hm
      rw [row m b (ha.trans_le lo) hi, card_filter]
    _ = ∑ p ∈ momentPrimes b, ∑ m ∈ Ico a b, if screened p m then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      rw [← card_filter, column p a b (mem_filter.mp hp).2.1.pos hab]

def totalFaults (a b : ℕ) := ∑ m ∈ Ico a b, (momentFaults m).card

def totalMain (a b : ℕ) := ∑ p ∈ momentPrimes b, mainCount p a b

def totalRootError (b : ℕ) :=
  ∑ p ∈ (momentPrimes b).filter (fun p => p^2 ≤ 2*b), (p+1)

def mediumBandMain (a b : ℕ) :=
  ∑ p ∈ (momentPrimes b).filter (fun p => p^2 ≤ 2*b), mainCount p a b

def largeBandMain (a b : ℕ) :=
  ∑ p ∈ (momentPrimes b).filter (fun p => 2*b < p^2), (quotientEnd p b - quotientEnd p a)

theorem totalMain_bands (a b : ℕ) (hab : a≤b) :
    totalMain a b = mediumBandMain a b + largeBandMain a b := by
  unfold totalMain mediumBandMain largeBandMain
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases low : p^2 ≤ 2*b
  · simp [low, Nat.not_lt.mpr low]
  · have high : 2*b < p^2 := by omega
    simp [low, high, mainCount_large p a b (mem_filter.mp hp).2.1.one_lt hab high]

private theorem sum_error_le (b : ℕ) :
    ∑ p ∈ momentPrimes b, errorCount p b ≤ totalRootError b := by
  unfold totalRootError
  rw [sum_filter]
  apply sum_le_sum
  intro p _
  by_cases small : p^2 ≤ 2*b
  · simp only [small, if_true, errorCount]
    split <;> omega
  · rw [if_neg small, errorCount_support p b (by omega)]

/-- All digit tests and all prime factorization calls disappear from the main
term. The residual is bounded by the weighted prime count through sqrt(2b). -/
theorem first_moment_main_error (a b : ℕ) (ha : 0<a) (hab : a≤b) :
    totalFaults a b ≤ totalMain a b + totalRootError b ∧
      totalMain a b ≤ totalFaults a b + totalRootError b := by
  unfold totalFaults totalMain
  rw [first_moment_formula a b ha hab]
  constructor
  · refine le_trans (sum_le_sum (f:=fun p => faultPrefix p b - faultPrefix p a)
      (g:=fun p => mainCount p a b + errorCount p b) (fun p hp => ?_)) ?_
    · exact (mainCount_error p a b (mem_filter.mp hp).2.1.one_lt hab).1
    · rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_error_le b) _
  · refine le_trans (sum_le_sum (f:=fun p => mainCount p a b)
      (g:=fun p => faultPrefix p b - faultPrefix p a + errorCount p b) (fun p hp => ?_)) ?_
    · exact (mainCount_error p a b (mem_filter.mp hp).2.1.one_lt hab).2
    · rw [sum_add_distrib]
      exact Nat.add_le_add_left (sum_error_le b) _

end FirstMomentBlocks396

namespace FirstMomentBlocks396
open Filter Finset Real
open scoped Topology

private theorem totalRootError_le (b : ℕ) (y : ℝ) (hy : 0 ≤ y) (hb : 2*(b:ℝ) ≤ y^2) :
    (totalRootError b : ℝ) ≤ (⌊y⌋₊.primeCounting : ℝ)*(y+1) := by
  let S := (momentPrimes b).filter (fun p => p^2 ≤ 2*b)
  have prime {p} (hp : p∈S) : p.Prime :=
    (mem_filter.mp (mem_filter.mp hp).1).2.1
  have upper {p} (hp : p∈S) : (p:ℝ) ≤ y := by
    have cast : (p:ℝ)^2 ≤ 2*(b:ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    exact (sq_le_sq₀ (by positivity) hy).mp (cast.trans hb)
  have sub : S ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (upper hp), prime hp⟩
  have count : S.card ≤ ⌊y⌋₊.primeCounting := by
    simpa only [Nat.primesLE_card_eq_primeCounting] using card_le_card sub
  change ((∑ p ∈ S, (p+1) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ ∑ _p ∈ S, (y+1) := sum_le_sum (fun p hp => by linarith [upper hp])
    _ = S.card*(y+1) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by linarith)

/-- The second residual estimate follows from Mathlib's Chebyshev bound. -/
theorem rootError_tendsto :
    Tendsto (fun k : ℕ => (totalRootError (2*2^k) : ℝ) / (2:ℝ)^k) atTop (𝓝 0) := by
  let n (k : ℕ) := (2:ℝ)^k
  let y (k : ℕ) := 2*√(n k)
  let C := log 4 + 1
  have hn : Tendsto n atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hy : Tendsto y atTop atTop := tendsto_atTop_mono
    (fun k => show √(n k) ≤ 2*√(n k) by linarith [sqrt_nonneg (n k)])
    (tendsto_sqrt_atTop.comp hn)
  have small : Tendsto (fun k => (8*C)/log (y k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hy)
  refine squeeze_zero' (Eventually.of_forall (fun k => by positivity)) ?_ small
  filter_upwards [hy.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
    hy.eventually (eventually_gt_atTop 1)] with k prime one
  have npos : 0 < n k := by dsimp [n]; positivity
  have ysq : (y k)^2 = 4*n k := by
    dsimp [y]
    nlinarith [sq_sqrt npos.le]
  have ly := log_pos one
  have cpos : 0 ≤ C := by dsimp [C]; positivity
  have hb : 2*((2*2^k : ℕ):ℝ) ≤ (y k)^2 := by
    push_cast
    rw [ysq]
    dsimp [n]
    ring_nf
    exact le_rfl
  have bound := totalRootError_le (2*2^k) (y k) (by linarith) hb
  change (⌊y k⌋₊.primeCounting : ℝ) ≤ C * y k / log (y k) at prime
  change (totalRootError (2*2^k) : ℝ) / n k ≤ 8*C/log (y k)
  apply (div_le_iff₀ npos).mpr
  calc
    _ ≤ (⌊y k⌋₊.primeCounting : ℝ) * (y k+1) := bound
    _ ≤ (C*y k/log (y k)) * (y k+1) :=
      mul_le_mul_of_nonneg_right prime (by linarith)
    _ ≤ (C*y k/log (y k)) * (2*y k) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (mul_nonneg cpos (by linarith)) ly.le)
    _ = (8*C/log (y k))*n k := by field_simp; nlinarith [congrArg (C * ·) ysq]

end FirstMomentBlocks396

namespace FirstMomentMertens396
open Finset Real ArithmeticFunction

noncomputable def mangoldtHarmonic (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, vonMangoldt d/(d:ℝ)

private theorem log_sum (n : ℕ) :
    (∑ i ∈ range n, Real.log (i+1:ℕ))= Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Real.log_mul]
    · exact add_comm ..
    · positivity
    · positivity

theorem sum_floor_mangoldt (n : ℕ) :
    (∑ d ∈ Ioc 0 n, vonMangoldt d * (n/d:ℕ))=Real.log n.factorial := by
  calc
    _ = ∑ d ∈ Ioc 0 n, ∑ i ∈ range n, if d∣i+1 then vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      simp [Nat.card_multiples,nsmul_eq_mul,mul_comm]
    _ = ∑ i ∈ range n, ∑ d ∈ Ioc 0 n, if d∣i+1 then vonMangoldt d else 0 := sum_comm
    _ = ∑ i ∈ range n, Real.log (i+1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter,←vonMangoldt_sum]
      congr 1
      apply Finset.ext
      intro d
      constructor
      · intro hit
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hit).2,by omega⟩
      · intro hit
        have div := (Nat.mem_divisors.mp hit).1
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos div (by omega),
          (Nat.le_of_dvd (by omega) div).trans (mem_range.mp hi)⟩,div⟩
    _ = _ := log_sum n

private theorem floor_bounds (n d : ℕ) (hd : 0<d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ ((n/d:ℕ):ℝ)+1 := by
  have pos : (0:ℝ)<d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self n d
  · apply (div_le_iff₀ pos).mpr
    have bound : n≤(n/d+1)*d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d) d]
      omega
    exact_mod_cast bound

private theorem scaled_between (n : ℕ) :
    Real.log n.factorial ≤ n*mangoldtHarmonic n ∧
      n*mangoldtHarmonic n ≤ Real.log n.factorial + Chebyshev.psi n := by
  have rewrite_sum : (n:ℝ)*mangoldtHarmonic n =
      ∑ d ∈ Ioc 0 n, vonMangoldt d*((n:ℝ)/d) := by
    rw [mangoldtHarmonic,mul_sum]
    apply sum_congr rfl
    intro d _
    ring
  rw [rewrite_sum,←sum_floor_mangoldt,Chebyshev.psi,Nat.floor_natCast,←sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro d hd
    exact mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).1 vonMangoldt_nonneg
  · apply sum_le_sum
    intro d hd
    have b := mul_le_mul_of_nonneg_left (floor_bounds n d (mem_Ioc.mp hd).1).2
      (vonMangoldt_nonneg (n:=d))
    simpa [mul_add] using b

/-- The harmonic von Mangoldt sum differs from log n by an absolute constant.
This is the weighted form needed for moving-window Mertens estimates. -/
theorem harmonic_log_bounds (n : ℕ) (hn : 0<n) :
    Real.log n-1 ≤ mangoldtHarmonic n ∧
      mangoldtHarmonic n ≤ Real.log n+(Real.log 4+4) := by
  have pos : (0:ℝ)<n := by exact_mod_cast hn
  have ln : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have lp : 0≤Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have stir := Stirling.le_log_factorial_stirling (Nat.ne_of_gt hn)
  have lower : (n:ℝ)*Real.log n-n≤Real.log n.factorial := by linarith
  have upper : Real.log n.factorial ≤ (n:ℝ)*Real.log n := by
    rw [←log_sum]
    calc
      _ ≤ ∑ _i ∈ range n, Real.log n := by
        apply sum_le_sum
        intro i hi
        exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_range.mp hi))
      _ = _ := by simp
  obtain ⟨lo,hi⟩ := scaled_between n
  have psi := Chebyshev.psi_le_const_mul_self (show (0:ℝ)≤n by positivity)
  constructor
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      (n:ℝ)*(Real.log n-1) = n*Real.log n-n := by ring
      _ ≤ _ := lower.trans lo
  · apply (mul_le_mul_iff_of_pos_left pos).mp
    calc
      _ ≤ _ := hi
      _ ≤ (n:ℝ)*Real.log n + (Real.log 4+4)*n := add_le_add upper psi
      _ = (n:ℝ)*(Real.log n+(Real.log 4+4)) := by ring

noncomputable def primeLogWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)

private theorem weighted_split (a b : ℕ) (hab : a≤b) :
    mangoldtHarmonic b - mangoldtHarmonic a =
      primeLogWindow a b + ∑ n ∈ (Ioc a b).filter (fun n => ¬n.Prime), vonMangoldt n/(n:ℝ) := by
  have split : mangoldtHarmonic a + (∑ d ∈ Ioc a b, vonMangoldt d/(d:ℝ)) =
      mangoldtHarmonic b := by
    rw [mangoldtHarmonic,mangoldtHarmonic,←sum_union (Ioc_disjoint_Ioc_of_le (le_refl a)),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab]
  rw [←split,add_sub_cancel_left]
  unfold primeLogWindow
  have prime : (∑ p ∈ (Ioc a b).filter Nat.Prime, Real.log p/(p:ℝ)) =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, vonMangoldt p/(p:ℝ) := by
    apply sum_congr rfl
    intro p hp
    rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [prime,sum_filter_add_sum_filter_not]

/-- Weighted Mertens interval estimate using only Chebyshev's elementary
square-root bound for the prime-power remainder. The constant is uniform in
both endpoints while the upper endpoint stays below the square of the lower. -/
theorem prime_log_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 0<a → a≤b → b≤a^2 →
      |primeLogWindow a b-(Real.log b-Real.log a)|≤C := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let K := max 0 c
  have Kpos : 0≤K := le_max_left _ _
  have logpos : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨K+Real.log 4+5,by linarith,?_⟩
  intro a b ha hab hsq
  let F := (Ioc a b).filter (fun n => ¬n.Prime)
  let G := (Ioc 0 b).filter (fun n => ¬n.Prime)
  have pos : 0<(a:ℝ) := by exact_mod_cast ha
  have sub : F⊆G := by
    intro n hn
    have h := mem_filter.mp hn
    exact mem_filter.mpr ⟨Ioc_subset_Ioc_left (Nat.zero_le _) h.1,h.2⟩
  have hb : Real.sqrt (b:ℝ) ≤ a := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨pos.le,by exact_mod_cast hsq⟩
  have bound : ∑ n ∈ F, vonMangoldt n/(n:ℝ) ≤ K := by
    calc
      _ ≤ ∑ n ∈ F, vonMangoldt n/(a:ℝ) := by
        apply sum_le_sum
        intro n hn
        have more := (mem_Ioc.mp (mem_filter.mp hn).1).1
        exact div_le_div_of_nonneg_left vonMangoldt_nonneg pos (by exact_mod_cast more.le)
      _ ≤ ∑ n ∈ G, vonMangoldt n/(a:ℝ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => div_nonneg vonMangoldt_nonneg pos.le)
      _ = (Chebyshev.psi b-Chebyshev.theta b)/(a:ℝ) := by
        rw [←Finset.sum_div,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      _ ≤ (K*a)/(a:ℝ) := by
        apply (div_le_div_iff_of_pos_right pos).mpr
        calc
          _ ≤ c*Real.sqrt b := hc b
          _ ≤ K*Real.sqrt b := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hb Kpos
      _ = _ := mul_div_cancel_right₀ _ pos.ne'
  have nonneg : 0≤∑ n ∈ F, vonMangoldt n/(n:ℝ) :=
    sum_nonneg (fun _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have eq := weighted_split a b hab
  change mangoldtHarmonic b - mangoldtHarmonic a =
    primeLogWindow a b + ∑ n ∈ F, vonMangoldt n/(n:ℝ) at eq
  obtain ⟨loa,hia⟩ := harmonic_log_bounds a ha
  obtain ⟨lob,hib⟩ := harmonic_log_bounds b (ha.trans_le hab)
  rw [abs_le]
  constructor <;> linarith

end FirstMomentMertens396

namespace FirstMomentMertens396
open Finset Real

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; ring

private theorem abel_identity (E w : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (E (i+1)-E i)*w (i+1)) =
      E n*w n-E 0*w 0+∑ i ∈ range n, E i*(w i-w (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; ring

private theorem abel_bound (E w : ℕ → ℝ) (n : ℕ) (C : ℝ) (e0 : E 0=0)
    (bounded : ∀ i≤n, |E i|≤C) (positive : ∀ i, 0≤w i)
    (decreases : ∀ i, w (i+1)≤w i) :
    |∑ i ∈ range n, (E (i+1)-E i)*w (i+1)| ≤ C*w 0 := by
  rw [abel_identity,e0,zero_mul,sub_zero]
  have second : |∑ i ∈ range n, E i*(w i-w (i+1))|≤C*(w 0-w n) := by
    calc
      _ ≤ ∑ i ∈ range n, |E i*(w i-w (i+1))| := abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ range n, C*(w i-w (i+1)) := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (decreases i))]
        exact mul_le_mul_of_nonneg_right (bounded i (mem_range.mp hi).le) (sub_nonneg.mpr (decreases i))
      _ = _ := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
  calc
    _ ≤ |E n*w n| + |∑ i ∈ range n,E i*(w i-w (i+1))| := abs_add_le ..
    _ ≤ C*w n + C*(w 0-w n) := by
      rw [abs_mul,abs_of_nonneg (positive n)]
      exact add_le_add (mul_le_mul_of_nonneg_right (bounded n le_rfl) (positive n)) second
    _ = _ := by ring

noncomputable def primeRecipWindow (a b : ℕ) : ℝ :=
  ∑ p ∈ (Ioc a b).filter Nat.Prime, (p:ℝ)⁻¹

private theorem window_step {a x : ℕ} (h : a≤x) (f : ℕ → ℝ) :
    (∑ p ∈ (Ioc a (x+1)).filter Nat.Prime, f p) =
      (∑ p ∈ (Ioc a x).filter Nat.Prime, f p) + if (x+1).Prime then f (x+1) else 0 := by
  have split := Ioc_union_Ioc_eq_Ioc h (Nat.le_succ x)
  rw [←split,filter_union,sum_union, Nat.Ioc_succ_singleton]
  · by_cases prime : (x+1).Prime <;> simp [sum_filter,prime]
  · apply Disjoint.mono (filter_subset ..) (filter_subset ..)
    exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem log_step {y z : ℝ} (hy : 0<y) (hz : 0<z) :
    (z-y)*z⁻¹ ≤ Real.log z-Real.log y ∧
      Real.log z-Real.log y ≤ (z-y)*y⁻¹ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hz hy)
  have l := Real.one_sub_inv_le_log_of_pos (div_pos hz hy)
  rw [Real.log_div hz.ne' hy.ne'] at h l
  constructor
  · calc
      _ = 1-(z/y)⁻¹ := by field_simp
      _ ≤ _ := l
  · calc
      _ ≤ _ := h
      _ = _ := by field_simp

/-- A discrete Abel estimate on the integer log grid. It converts the
uniformly bounded weighted Mertens error into a reciprocal-prime estimate
with an explicit vanishing factor 1/log a. -/
theorem reciprocal_window_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ a b : ℕ, 1<a → a≤b → b≤a^2 →
      |primeRecipWindow a b-(Real.log (Real.log b)-Real.log (Real.log a))|≤C/Real.log a := by
  obtain ⟨C,hC,uniform⟩ := prime_log_window_bound
  refine ⟨C+Real.log 2,by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)],?_⟩
  intro a b ha hab hsq
  let n := b-a
  let y (i : ℕ) := Real.log (a+i:ℕ)
  let w (i : ℕ) := (y i)⁻¹
  let E (i : ℕ) := primeLogWindow a (a+i)-(y i-y 0)
  let A (i : ℕ) := primeRecipWindow a (a+i)
  let L (i : ℕ) := Real.log (y i)
  have endpt : a+n=b := by dsimp [n]; omega
  have ypos (i : ℕ) : 0<y i := Real.log_pos (by exact_mod_cast (show 1<a+i by omega))
  have increasing (i : ℕ) : y i≤y (i+1) :=
    Real.log_le_log (by exact_mod_cast (show 0<a+i by omega)) (by exact_mod_cast (show a+i≤a+(i+1) by omega))
  have decreasing (i : ℕ) : w (i+1)≤w i := inv_anti₀ (ypos i) (increasing i)
  have ydiff (i : ℕ) : y (i+1)-y i≤Real.log 2 := by
    have lower : (0:ℝ)<(a+i:ℕ) := by exact_mod_cast (show 0<a+i by omega)
    have cmp : (a+(i+1):ℕ)≤2*(a+i) := by omega
    have bound : ((a+(i+1):ℕ):ℝ)≤2*(a+i:ℕ) := by exact_mod_cast cmp
    have logbound := Real.log_le_log (by positivity) bound
    rw [Real.log_mul (by norm_num) lower.ne'] at logbound
    change Real.log (a+(i+1):ℕ)-Real.log (a+i:ℕ)≤Real.log 2
    linarith
  have Ezero : E 0 = 0 := by simp [E,primeLogWindow]
  have Ebound (i : ℕ) (hi : i≤n) : |E i|≤C := by
    simpa [E,y] using uniform a (a+i) (by omega) (by omega) (by omega)
  have abel := abel_bound E w n C Ezero Ebound (fun i => (inv_pos.mpr (ypos i)).le) decreasing
  have relation (i : ℕ) : A (i+1)-A i =
      (E (i+1)-E i)*w (i+1)+(y (i+1)-y i)*w (i+1) := by
    have w1 := window_step (a:=a) (x:=a+i) (by omega) (fun d => Real.log d/(d:ℝ))
    have w2 := window_step (a:=a) (x:=a+i) (by omega) (fun d => (d:ℝ)⁻¹)
    change primeLogWindow a (a+i+1) = primeLogWindow a (a+i) + _ at w1
    change primeRecipWindow a (a+i+1) = primeRecipWindow a (a+i) + _ at w2
    change primeRecipWindow a (a+i+1)-primeRecipWindow a (a+i) = _
    rw [w2]
    dsimp only [E]
    rw [show a+(i+1)=a+i+1 by omega,w1]
    by_cases prime : (a+i+1).Prime
    · rw [if_pos prime,if_pos prime]
      have nz := (ypos (i+1)).ne'
      change _ = (_+y (i+1)/(_ : ℝ)-_-_)* (y (i+1))⁻¹+_* (y (i+1))⁻¹
      field_simp
      ring
    · rw [if_neg prime,if_neg prime]
      ring
  let W := ∑ i ∈ range n, (y (i+1)-y i)*w (i+1)
  have actual : A n-A 0 = (∑ i ∈ range n, (E (i+1)-E i)*w (i+1))+W := by
    rw [←telescope A n,←sum_add_distrib]
    exact sum_congr rfl (fun i _ => relation i)
  have gap (i : ℕ) : 0≤L (i+1)-L i-(y (i+1)-y i)*w (i+1) ∧
      L (i+1)-L i-(y (i+1)-y i)*w (i+1) ≤ Real.log 2*(w i-w (i+1)) := by
    obtain ⟨lo,hi⟩ := log_step (ypos i) (ypos (i+1))
    change (y (i+1)-y i)*w (i+1) ≤ L (i+1)-L i at lo
    change L (i+1)-L i≤(y (i+1)-y i)*w i at hi
    refine ⟨sub_nonneg.mpr lo,?_⟩
    calc
      _ ≤ (y (i+1)-y i)*(w i-w (i+1)) := by linarith only [hi]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ydiff i) (sub_nonneg.mpr (decreasing i))
  have err0 : 0≤L n-L 0-W := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    exact sum_nonneg (fun i _ => (gap i).1)
  have err1 : L n-L 0-W≤Real.log 2*w 0 := by
    dsimp only [W]
    rw [←telescope L n,←sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ range n, Real.log 2*(w i-w (i+1)) :=
        sum_le_sum (fun i _ => (gap i).2)
      _ = Real.log 2*(w 0-w n) := by
        have tel := telescope (fun i => -w i) n
        simp only [neg_sub_neg] at tel
        rw [←mul_sum,tel]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [(inv_pos.mpr (ypos n)).le] :
        w 0-w n≤w 0) (Real.log_nonneg (by norm_num))
  have A0 : A 0=0 := by simp [A,primeRecipWindow]
  have wanted : |A n-(L n-L 0)| ≤ (C+Real.log 2)*w 0 := by
    rw [abs_le] at abel ⊢
    rw [A0,sub_zero] at actual
    constructor <;> linarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (inv_pos.mpr (ypos 0)).le]
  simpa only [A,L,w,y,endpt,Nat.add_zero,div_eq_mul_inv] using wanted

end FirstMomentMertens396

namespace FirstMomentMertens396
open Finset Filter Real FirstMomentBlocks396
open scoped Topology

def highRoot (b : ℕ) := Nat.sqrt (2*b)

private theorem root_bounds (b : ℕ) (hb : 64≤b) :
    1<highRoot b ∧ highRoot b≤b ∧ b≤(highRoot b)^2 ∧ (highRoot b)^2≤2*b := by
  have h3 : 3≤highRoot b := Nat.le_sqrt'.mpr (by omega)
  have upper := Nat.sqrt_le' (2*b)
  have lower := Nat.lt_succ_sqrt' (2*b)
  change (highRoot b)^2≤2*b at upper
  change 2*b<(highRoot b+1)^2 at lower
  refine ⟨by omega,?_,?_,upper⟩
  · by_contra! fail
    have s := Nat.pow_le_pow_left (show b+1≤highRoot b by omega) 2
    nlinarith
  · nlinarith [Nat.mul_le_mul (show 2≤highRoot b-1 by omega) (show 2≤highRoot b-1 by omega)]

private theorem root_grows : Tendsto highRoot atTop atTop := by
  apply tendsto_atTop.mpr
  intro t
  filter_upwards [eventually_ge_atTop (t^2)] with b hb
  exact Nat.le_sqrt'.mpr (by omega)

private theorem log_root_grows :
    Tendsto (fun b : ℕ => Real.log (highRoot b)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp root_grows)

private theorem high_log_div :
    Tendsto (fun b : ℕ => Real.log b / Real.log (highRoot b)) atTop (𝓝 2) := by
  have err : Tendsto (fun b : ℕ => Real.log 2/Real.log (highRoot b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_root_grows
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun b : ℕ => 2-Real.log 2/Real.log (highRoot b)) atTop (𝓝 2)
     by simpa using (tendsto_const_nhds (x:= (2:ℝ))).sub err) tendsto_const_nhds
  all_goals
    filter_upwards [eventually_ge_atTop 64] with b hb
    obtain ⟨big,_,lower,upper⟩ := root_bounds b hb
    have pos : (0:ℝ)<Real.log (highRoot b) := Real.log_pos (by exact_mod_cast big)
    have rpos : (0:ℝ)<highRoot b := by exact_mod_cast (show 0<highRoot b by omega)
    have bpos : (0:ℝ)<b := by exact_mod_cast (show 0<b by omega)
  · have cast : (highRoot b:ℝ)^2 ≤ 2*b := by exact_mod_cast upper
    have l := Real.log_le_log (pow_pos rpos _) cast
    rw [Real.log_pow,Real.log_mul (by norm_num) bpos.ne'] at l
    norm_num at l
    apply (le_div_iff₀ pos).mpr
    calc
      _ = 2*Real.log (highRoot b)-Real.log 2 := by field_simp
      _ ≤ _ := by linarith
  · have cast : (b:ℝ)≤(highRoot b:ℝ)^2 := by exact_mod_cast lower
    have l := Real.log_le_log bpos cast
    rw [Real.log_pow] at l
    exact (div_le_iff₀ pos).mpr (by norm_num at l; exact l)

theorem high_reciprocal_tendsto :
    Tendsto (fun b : ℕ => primeRecipWindow (highRoot b) b) atTop (𝓝 (Real.log 2)) := by
  have logr := high_log_div.log (by norm_num : (2:ℝ)≠0)
  have main : Tendsto (fun b : ℕ => Real.log (Real.log b)-Real.log (Real.log (highRoot b)))
        atTop (𝓝 (Real.log 2)) := by
    apply logr.congr'
    filter_upwards [eventually_ge_atTop 64] with b hb
    have more := (root_bounds b hb).1
    exact Real.log_div (Real.log_pos (by exact_mod_cast (show 1<b by omega))).ne'
      (Real.log_pos (by exact_mod_cast more)).ne'
  obtain ⟨C,_,uniform⟩ := reciprocal_window_bound
  have small : Tendsto (fun b : ℕ => C/Real.log (highRoot b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_root_grows
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using main.sub small) (by simpa only [add_zero] using main.add small)
  all_goals
    filter_upwards [eventually_ge_atTop 64] with b hb
    obtain ⟨big,le,square,_⟩ := root_bounds b hb
    obtain ⟨lo,hi⟩ := abs_le.mp (uniform _ _ big le square)
    linarith

private theorem rounded_multiple_error {a b p : ℕ} (ha : a≤b) (hp : 0<p) :
    |((quotientEnd p b-quotientEnd p a:ℕ):ℝ)-((b:ℝ)-a)/p|≤1 := by
  have mono : quotientEnd p a≤quotientEnd p b := by
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))
  have bound (n : ℕ) : (n:ℝ)/p ≤ quotientEnd p n ∧ (quotientEnd p n:ℝ)≤n/p+1 := by
    have rates : n≤quotientEnd p n*p ∧ quotientEnd p n*p≤n+p := by
      cases n with
      | zero => simp [quotientEnd]
      | succ n =>
        change n+1≤(n/p+1)*p ∧ (n/p+1)*p≤n+1+p
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/p) p]
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hp
        omega
    have pos : (0:ℝ)<p := by exact_mod_cast hp
    constructor
    · exact (div_le_iff₀ pos).mpr (by exact_mod_cast rates.1)
    · apply (mul_le_mul_iff_of_pos_right pos).mp
      rw [add_mul,one_mul,div_mul_cancel₀ _ pos.ne']
      exact_mod_cast rates.2
  obtain ⟨a1,a2⟩ := bound a
  obtain ⟨b1,b2⟩ := bound b
  rw [Nat.cast_sub mono,sub_div,abs_le]
  constructor <;> linarith

private theorem rounded_sum_error {a b : ℕ} (hab : a≤b) (hb : 700≤b) (hbp : ¬b.Prime) :
    |(largeBandMain a b:ℝ)-((b:ℝ)-a)*primeRecipWindow (highRoot b) b|≤b.primeCounting := by
  let S := (Ioc (highRoot b) b).filter Nat.Prime
  have cutoff : 34≤highRoot b := Nat.le_sqrt'.mpr (by omega)
  have same : (momentPrimes b).filter (fun p => 2*b<p^2)=S := by
    apply Finset.ext
    intro p
    constructor
    · intro h
      obtain ⟨mem,high⟩ := mem_filter.mp h
      obtain ⟨bound,prime,_⟩ := mem_filter.mp mem
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sqrt_lt'.mpr high,(mem_range.mp bound).le⟩,prime⟩
    · intro h
      obtain ⟨mem,prime⟩ := mem_filter.mp h
      obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne hi ?_),prime,
        cutoff.trans_lt lo⟩,Nat.sqrt_lt'.mp lo⟩
      exact fun equal => hbp (equal ▸ prime)
  have card : S.card≤b.primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p h
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  rw [largeBandMain,same]
  change |((∑ p∈S,(quotientEnd p b-quotientEnd p a) : ℕ):ℝ) -
    ((b:ℝ)-a)*(∑ p∈S,(p:ℝ)⁻¹)| ≤ _
  rw [Nat.cast_sum,mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, |((quotientEnd p b-quotientEnd p a:ℕ):ℝ)-((b:ℝ)-a)*(p:ℝ)⁻¹| :=
      abs_sum_le_sum_abs ..
    _ ≤ ∑ _p∈S,(1:ℝ) := by
      apply sum_le_sum
      intro p h
      simpa [div_eq_mul_inv] using rounded_multiple_error hab (mem_filter.mp h).2.pos
    _ = (S.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card

/-- Every digit and integrality error has now been removed. This is the full
large-prime harmonic limit posed in the second child of reduction 112471. -/
theorem large_prime_limit :
    Tendsto (fun k : ℕ => (largeBandMain (2^k-17) (2*2^k):ℝ)/(2:ℝ)^k)
      atTop (𝓝 (Real.log 2)) := by
  let n (k : ℕ) := (2:ℕ)^k
  let a (k : ℕ) := n k-17
  let b (k : ℕ) := 2*n k
  have hn : Tendsto n atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (fun k => by dsimp [b]; omega) hn
  have bn : Tendsto (fun k => (b k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  have denom : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have bn_eq (k : ℕ) : (b k:ℝ)=2*(2:ℝ)^k := by simp [b,n]
  have ratio : Tendsto (fun k : ℕ => ((b k:ℝ)-a k)/(2:ℝ)^k) atTop (𝓝 1) := by
    have tiny : Tendsto (fun k : ℕ => 17/(2:ℝ)^k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop denom
    apply (show Tendsto (fun k : ℕ => 1+17/(2:ℝ)^k) atTop (𝓝 1)
      by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add tiny).congr'
    filter_upwards [hn.eventually (eventually_ge_atTop 17)] with k hk
    rw [bn_eq]
    dsimp only [a]
    rw [Nat.cast_sub hk]
    simp only [n,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  have main : Tendsto (fun k : ℕ => (((b k:ℝ)-a k)*primeRecipWindow (highRoot (b k)) (b k))/(2:ℝ)^k)
      atTop (𝓝 (Real.log 2)) := by
    have t := ratio.mul (high_reciprocal_tendsto.comp hb)
    rw [one_mul] at t
    apply t.congr'
    filter_upwards [] with k
    dsimp only [Function.comp_apply]
    ring
  let C := Real.log 4+1
  have small : Tendsto (fun k : ℕ => 2*C/Real.log (b k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp bn)
  have error : Tendsto (fun k : ℕ => ((largeBandMain (a k) (b k):ℝ) -
      ((b k:ℝ)-a k)*primeRecipWindow (highRoot (b k)) (b k))/(2:ℝ)^k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    have ev := (Metric.tendsto_nhds.mp small) e he
    filter_upwards [ev,hn.eventually (eventually_ge_atTop 700),
      bn.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))] with k close large bound
    have hb' : 700≤b k := by dsimp [b]; omega
    have rem := rounded_sum_error (show a k≤b k by dsimp [a,b]; omega) hb'
      (Nat.not_prime_mul (by decide) (by omega))
    have pos : 0<(2:ℝ)^k := by positivity
    have logpos : 0<Real.log (b k) := Real.log_pos (by exact_mod_cast (show 1<b k by omega))
    change (⌊(b k:ℝ)⌋₊.primeCounting:ℝ)≤C*(b k:ℝ)/Real.log (b k) at bound
    rw [Nat.floor_natCast] at bound
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos]
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (by dsimp [C]; positivity) logpos.le)] at close
    apply lt_of_le_of_lt _ close
    apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ _ := rem.trans bound
      _ = (2*C/Real.log (b k))*(2:ℝ)^k := by rw [bn_eq]; ring
  have final := error.add main
  rw [zero_add] at final
  apply final.congr'
  filter_upwards [] with k
  rw [←add_div,sub_add_cancel]

end FirstMomentMertens396

namespace FirstMomentMedium396
open Finset FirstMomentBlocks396

private theorem ceil_spec {p x : ℕ} (hp : 0<p) :
    x≤quotientEnd p x*p ∧ (∀ t, x≤t*p → quotientEnd p x≤t) := by
  cases x with
  | zero => simp [quotientEnd]
  | succ x =>
    change x+1≤(x/p+1)*p ∧ ∀ t,x+1≤t*p → x/p+1≤t
    constructor
    · rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/p) p]
      have := Nat.div_add_mod x p
      have := Nat.mod_lt x hp
      omega
    · intro t multiple
      exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)

private theorem ceil_mono {p a b : ℕ} (hp : 0<p) (hab : a≤b) :
    quotientEnd p a≤quotientEnd p b :=
  (ceil_spec hp).2 _ (hab.trans (ceil_spec hp).1)

theorem below_cube_zero {a b p : ℕ} (hp : 0<p) (hab : a≤b) (small : p^3≤2*a) :
    mainCount p a b=0 := by
  have force (x : ℕ) (hx : p^3≤2*x) : (p^2+1)/2≤quotientEnd p x := by
    have upper := (Nat.mul_le_mul_left 2 (ceil_spec (x:=x) hp).1)
    have lhs : p^2*p≤(2*quotientEnd p x)*p := by
      rw [←Nat.pow_succ, Nat.mul_assoc]
      exact hx.trans upper
    have := (Nat.mul_le_mul_right_iff hp).mp lhs
    omega
  have ea := force a small
  have eb := force b (small.trans (Nat.mul_le_mul_left _ hab))
  simp [mainCount,cappedEnd,min_eq_right ea,min_eq_right eb]

private theorem unclip {b p : ℕ} (hp : 0<p) (cube : 2*b≤p^3) :
    cappedEnd p b=quotientEnd p b := by
  apply min_eq_left
  apply (ceil_spec hp).2
  have threshold : p^2≤2*((p^2+1)/2) := by omega
  have endp := Nat.mul_le_mul_right p threshold
  rw [←Nat.pow_succ,Nat.mul_assoc] at endp
  change p^3≤2*(((p^2+1)/2)*p) at endp
  omega

/-- A medium-band term is never larger than the number of multiples in the
original interval, including intervals which straddle the cubic cutoff. -/
theorem main_le_interval {a b p : ℕ} (hp : 0<p) (hab : a≤b) :
    mainCount p a b ≤ quotientEnd p b-quotientEnd p a := by
  have le := ceil_mono hp hab
  have clip : cappedEnd p b-cappedEnd p a ≤ quotientEnd p b-quotientEnd p a := by
    unfold cappedEnd
    omega
  simp only [mainCount]
  split
  · exact clip
  · apply le_trans _ clip
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ (show (p+1)/2≤p by omega)

private theorem ceil_error {p : ℕ} (hp : 0<p) (x : ℕ) :
    (x:ℝ)/p ≤ quotientEnd p x ∧ (quotientEnd p x:ℝ) ≤ x/p+1 := by
  have pos : (0:ℝ)<p := by exact_mod_cast hp
  constructor
  · exact (div_le_iff₀ pos).mpr (by exact_mod_cast (ceil_spec (x:=x) hp).1)
  · have bound : quotientEnd p x*p≤x+p := by
      cases x with
      | zero => simp [quotientEnd]
      | succ x =>
        change (x/p+1)*p≤x+1+p
        rw [Nat.add_mul,Nat.one_mul]
        have := Nat.div_mul_le_self x p
        omega
    apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [add_mul,one_mul,div_mul_cancel₀ _ pos.ne']
    exact_mod_cast bound

theorem crude_estimate {a b p : ℕ} (hp : 0<p) (hab : a≤b) :
    (mainCount p a b:ℝ)≤((b:ℝ)-a)/p+1 := by
  have cmp : ((mainCount p a b:ℕ):ℝ)≤(quotientEnd p b-quotientEnd p a:ℕ) := by
    exact_mod_cast main_le_interval hp hab
  rw [Nat.cast_sub (ceil_mono hp hab)] at cmp
  rw [sub_div]
  linarith [(ceil_error hp a).1,(ceil_error hp b).2]

theorem medium_point_error {a b p : ℕ} (hp : 2≤p) (hab : a≤b) (cube : 2*b≤p^3)
    (square : p^2≤b) :
    |(mainCount p a b:ℝ)-((b:ℝ)-a)/(2*p)|≤2+(b:ℝ)/(p:ℝ)^2 := by
  have pp : 0<p := by omega
  have ppos : (0:ℝ)<p := by exact_mod_cast pp
  have ca := unclip pp ((Nat.mul_le_mul_left 2 hab).trans cube)
  have cb := unclip pp cube
  have len := ceil_mono pp hab
  have top : p≤quotientEnd p b := by
    apply (Nat.mul_le_mul_right_iff pp).mp
    rw [←Nat.pow_two]
    exact square.trans (ceil_spec pp).1
  have long : ¬cappedEnd p b≤(p+1)/2 := by rw [cb]; omega
  rw [mainCount,if_neg long,ca,cb]
  let L := quotientEnd p b-quotientEnd p a
  let h := (p+1)/2
  change |((h*L/p:ℕ):ℝ)-((b:ℝ)-a)/(2*p)|≤_
  have hh : (p:ℝ)≤2*h ∧ 2*(h:ℝ)≤p+1 := by
    dsimp [h]
    constructor <;> exact_mod_cast (by omega : _)
  have Lr : (L:ℝ)=(quotientEnd p b:ℝ)-(quotientEnd p a:ℝ) := Nat.cast_sub len
  obtain ⟨a1,a2⟩ := ceil_error pp a
  obtain ⟨b1,b2⟩ := ceil_error pp b
  have ep : (0:ℝ)≤(a:ℝ)/p := div_nonneg (by positivity) ppos.le
  have LL : 0≤(L:ℝ) := by positivity
  have lower : (p:ℝ)*L≤(2*h:ℝ)*L := mul_le_mul_of_nonneg_right hh.1 LL
  have upper : (2*h:ℝ)*L≤(p+1:ℝ)*L := mul_le_mul_of_nonneg_right hh.2 LL
  have divup : ((h*L/p:ℕ):ℝ)*p≤(h:ℝ)*L := by exact_mod_cast Nat.div_mul_le_self (h*L) p
  have divlo : (h:ℝ)*L≤(((h*L/p:ℕ):ℝ)+1)*p := by
    have decomp := Nat.div_add_mod (h*L) p
    have rem := Nat.mod_lt (h*L) pp
    have nbound : h*L≤(h*L/p+1)*p := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (h*L/p) p]
      omega
    exact_mod_cast nbound
  have floorlo : (L:ℝ)/2-1 ≤ (h*L/p:ℕ) := by
    apply (mul_le_mul_iff_of_pos_right ppos).mp
    nlinarith [lower,divlo]
  have floorhi : ((h*L/p:ℕ):ℝ) ≤ (L:ℝ)/2+L/(2*p) := by
    apply (mul_le_mul_iff_of_pos_right ppos).mp
    have cancel : ((L:ℝ)/(2*p))*p=L/2 := by field_simp
    rw [add_mul,cancel]
    nlinarith [upper,divup]
  have z : (0:ℝ)≤(b:ℝ)/(p:ℝ)^2 := by positivity
  have p1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have Lbound : (L:ℝ)/(2*p)≤1+(b:ℝ)/(p:ℝ)^2 := by
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)*p)).mpr
    have cancel : ((b:ℝ)/(p:ℝ)^2)*(2*p)=2*((b:ℝ)/p) := by field_simp
    rw [add_mul,one_mul,cancel]
    linarith [div_nonneg (by positivity : (0:ℝ)≤b) ppos.le]
  have ident : ((b:ℝ)-a)/(2*p)=((b:ℝ)/p-(a:ℝ)/p)/2 := by field_simp
  rw [ident,abs_le]
  constructor <;> linarith

end FirstMomentMedium396

namespace FirstMomentMedium396
open Filter Real FirstMomentMertens396
open scoped Topology

private theorem log_poly_ratio (c j : ℕ) (hc : 0<c) :
    Tendsto (fun r : ℕ => Real.log (c*r^j:ℕ)/Real.log r) atTop (𝓝 (j:ℝ)) := by
  have loggrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Tendsto (fun r : ℕ => Real.log c/Real.log r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop loggrow
  apply (show Tendsto (fun r : ℕ => Real.log c/Real.log r+j) atTop (𝓝 (j:ℝ))
    by simpa using small.add (tendsto_const_nhds (x:=(j:ℝ)))).congr'
  filter_upwards [eventually_ge_atTop 2] with r hr
  have rpos : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have cpos : 0<(c:ℝ) := by exact_mod_cast hc
  have lr : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul cpos.ne' (pow_pos rpos _).ne',Real.log_pow,add_div]
  field_simp

theorem poly_window (c d u v : ℕ) (hc : 0<c) (hd : 0<d) (hu : 0<u) (hv : 0<v)
    (bounds : ∀ᶠ r : ℕ in atTop, c*r^u≤d*r^v ∧ d*r^v≤(c*r^u)^2) :
    Tendsto (fun r : ℕ => primeRecipWindow (c*r^u) (d*r^v)) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
  let A (r : ℕ) := c*r^u
  let B (r : ℕ) := d*r^v
  have a_grow : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (max t 1)] with r hr
    have rr : 0<r := by omega
    calc
      _ ≤ r := by omega
      _ ≤ r^u := by simpa using Nat.pow_le_pow_right rr (show 1≤u by omega)
      _ ≤ A r := Nat.le_mul_of_pos_left _ hc
  have lga := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp a_grow)
  have ratio0 := (log_poly_ratio d v hd).div (log_poly_ratio c u hc)
    (show (u:ℝ)≠0 by exact_mod_cast hu.ne')
  have ratio : Tendsto (fun r : ℕ => Real.log (B r)/Real.log (A r)) atTop (𝓝 ((v:ℝ)/u)) := by
    apply ratio0.congr'
    filter_upwards [eventually_ge_atTop 2] with r hr
    have nz : Real.log r≠0 := (Real.log_pos (by exact_mod_cast (show 1<r by omega))).ne'
    change (_ / Real.log r)/(_/Real.log r)=_
    field_simp
    rfl
  have val : (v:ℝ)/u≠0 := div_ne_zero (by exact_mod_cast hv.ne') (by exact_mod_cast hu.ne')
  have main : Tendsto (fun r : ℕ => Real.log (Real.log (B r))-Real.log (Real.log (A r))) atTop
      (𝓝 (Real.log ((v:ℝ)/u))) := by
    apply (ratio.log val).congr'
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    change A r≤B r ∧ _ at h
    exact Real.log_div (Real.log_pos (by exact_mod_cast (show 1<B r by omega))).ne'
      (Real.log_pos (by exact_mod_cast (show 1<A r by omega))).ne'
  obtain ⟨C,_,hC⟩ := reciprocal_window_bound
  have small : Tendsto (fun r : ℕ => C/Real.log (A r)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lga
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using main.sub small) (by simpa only [add_zero] using main.add small)
  all_goals
    filter_upwards [a_grow.eventually (eventually_ge_atTop 2),bounds] with r ha h
    obtain ⟨lo,hi⟩ := abs_le.mp (hC (A r) (B r) (by omega) h.1 h.2)
    linarith

theorem medium_windows :
    Tendsto (fun r : ℕ => primeRecipWindow (8*r^2) (r^3)) atTop (𝓝 (Real.log (3/2))) ∧
    Tendsto (fun r : ℕ => primeRecipWindow (r^2) (8*r^2)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℕ => primeRecipWindow (r^3) (16*r^3)) atTop (𝓝 0) := by
  constructor
  · have h := poly_window 8 1 2 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      constructor
      · calc
          8*r^2 ≤ r*r^2 := Nat.mul_le_mul_right _ (show 8≤r by omega)
          _ = 1*r^3 := by ring
      · simp only [one_mul]
        calc
          r^3 ≤ r^4 := Nat.pow_le_pow_right (by omega) (by decide)
          _ ≤ _ := by nlinarith [Nat.zero_le (r^4)])
    simpa using h
  constructor
  · have h := poly_window 1 8 2 2 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · omega
      · have big : 8≤r^2 := by nlinarith
        calc
          8*r^2 ≤ r^2*r^2 := Nat.mul_le_mul_right _ big
          _ = (r^2)^2 := by ring)
    simpa using h
  · have h := poly_window 1 16 3 3 (by decide) (by decide) (by decide) (by decide) (by
      filter_upwards [eventually_ge_atTop 16] with r hr
      simp only [one_mul]
      constructor
      · omega
      · have big : 16≤r^3 := hr.trans (by simpa using Nat.pow_le_pow_right (show 0<r by omega) (show 1≤3 by decide))
        simpa [pow_two] using Nat.mul_le_mul_right (r^3) big)
    simpa using h

end FirstMomentMedium396

namespace FirstMomentMedium396
open Finset FirstMomentBlocks396 FirstMomentMertens396

private def primes (u v : ℕ) := (Ioc u v).filter Nat.Prime
private def contribution (a b p : ℕ) : ℝ := if p^2≤2*b then (mainCount p a b:ℝ) else 0
private noncomputable def slice (a b u v : ℕ) := ∑ p ∈ primes u v, contribution a b p

private theorem primes_count (u v : ℕ) : (primes u v).card≤v := by
  have sub : primes u v⊆Ioc u v := filter_subset ..
  simpa only [Nat.card_Ioc] using (card_le_card sub).trans (by rw [Nat.card_Ioc]; omega)

private theorem slice_add (a b : ℕ) {u v w : ℕ} (uv : u≤v) (vw : v≤w) :
    slice a b u w = slice a b u v+slice a b v w := by
  unfold slice primes
  rw [←Ioc_union_Ioc_eq_Ioc uv vw,filter_union,sum_union]
  apply Disjoint.mono (filter_subset ..) (filter_subset ..)
  exact Ioc_disjoint_Ioc_of_le le_rfl

private theorem all_slice {a b u v : ℕ} (hab : a≤b) (big : 34≤u) (vb : v<b)
    (bottom : u^3≤2*a) (top : 2*b≤v^2) : (mediumBandMain a b:ℝ)=slice a b u v := by
  rw [mediumBandMain,Nat.cast_sum,sum_filter]
  change (∑ p∈momentPrimes b,contribution a b p) = ∑ p∈primes u v,contribution a b p
  symm
  apply sum_subset
  · intro p hp
    obtain ⟨range,prime⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp range
    exact mem_filter.mpr ⟨mem_range.mpr (hi.trans_lt vb),prime,big.trans_lt lo⟩
  · intro p hp notmem
    obtain ⟨_,prime,_⟩ := mem_filter.mp hp
    by_cases low : p≤u
    · have small := (Nat.pow_le_pow_left low 3).trans bottom
      simp [contribution,below_cube_zero prime.pos hab small]
    · have high : v<p := by
        by_contra! fail
        exact notmem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,fail⟩,prime⟩)
      have large := top.trans_lt (Nat.pow_lt_pow_left high (show 2≠0 by decide))
      simp [contribution,Nat.not_le.mpr large]

private theorem side_bound (a b u v : ℕ) (hab : a≤b) :
    0 ≤ slice a b u v ∧ slice a b u v ≤ ((b:ℝ)-a)*primeRecipWindow u v+v := by
  constructor
  · apply sum_nonneg
    intro p _
    by_cases low : p^2≤2*b <;> simp [contribution,low]
  · have span : 0≤(b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
    calc
      _ ≤ ∑ p∈primes u v, (((b:ℝ)-a)*(p:ℝ)⁻¹+1) := by
        apply sum_le_sum
        intro p hp
        have prime := (mem_filter.mp hp).2
        by_cases low : p^2≤2*b
        · simpa [contribution,low,div_eq_mul_inv] using crude_estimate prime.pos hab
        · simp only [contribution,if_neg low]
          positivity
      _ = ((b:ℝ)-a)*primeRecipWindow u v + (primes u v).card := by
        rw [sum_add_distrib,←mul_sum]
        simp [primes,primeRecipWindow]
      _ ≤ _ := add_le_add_right (by exact_mod_cast primes_count u v) _

private theorem core_error {a b r : ℕ} (hr : 16≤r) (hab : a≤b)
    (scale : r^6≤b) (cap : b≤64*r^6) :
    |slice a b (8*r^2) (r^3)-(((b:ℝ)-a)/2)*primeRecipWindow (8*r^2) (r^3)|
      ≤ (r:ℝ)^3*(2+64*(r:ℝ)^2) := by
  let F := primes (8*r^2) (r^3)
  change |(∑ p∈F,contribution a b p)-(((b:ℝ)-a)/2)*(∑ p∈F,(p:ℝ)⁻¹)|≤_
  rw [mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ p∈F, |contribution a b p-((b:ℝ)-a)/2*(p:ℝ)⁻¹| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _p∈F, (2+64*(r:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      have rp : r^2≤p := by omega
      have ppos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      have square : p^2≤b := by
        calc
          p^2 ≤ (r^3)^2 := Nat.pow_le_pow_left hi _
          _ = r^6 := by ring
          _ ≤ _ := scale
      have cube : 2*b≤p^3 := by
        apply le_trans _ (Nat.pow_le_pow_left lo.le 3)
        nlinarith [Nat.zero_le (r^6)]
      have pp := (mem_filter.mp hp).2.two_le
      have estimate := medium_point_error pp hab cube square
      have comp : (b:ℝ)/(p:ℝ)^2≤64*(r:ℝ)^2 := by
        apply (div_le_iff₀ (pow_pos ppos _)).mpr
        have q : (r:ℝ)^2≤p := by exact_mod_cast rp
        have sq := pow_le_pow_left₀ (by positivity : (0:ℝ)≤r^2) q 2
        have capr : (b:ℝ)≤64*(r:ℝ)^6 := by exact_mod_cast cap
        calc
          _ ≤ _ := capr
          _ = (64*(r:ℝ)^2)*((r:ℝ)^2)^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)
      rw [contribution,if_pos (square.trans (by omega))]
      rw [show ((b:ℝ)-a)/2*(p:ℝ)⁻¹=((b:ℝ)-a)/(2*p) by ring]
      exact estimate.trans (add_le_add_right comp _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast primes_count (8*r^2) (r^3)

/-- Only two prime intervals with fixed endpoint ratios are discarded.
All errors in the interior after division by N are at most O(1/r). -/
theorem medium_sum_error {a b r : ℕ} (hr : 16≤r) (hab : a≤b)
    (bottom : r^6≤2*a) (scale : r^6≤b) (cap : b≤64*r^6) :
    |(mediumBandMain a b:ℝ)-(((b:ℝ)-a)/2)*primeRecipWindow (8*r^2) (r^3)|
      ≤ ((b:ℝ)-a)*(primeRecipWindow (r^2) (8*r^2) + primeRecipWindow (r^3) (16*r^3))
        + 100*(r:ℝ)^5 := by
  have big : 34≤r^2 := by nlinarith
  have mid : 8*r^2≤r^3 := by
    calc _ ≤ r*r^2 := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring
  have high : r^3≤16*r^3 := by omega
  have vlt : 16*r^3<b := by
    have rbig : 16<r^3 := by nlinarith [mid]
    apply lt_of_lt_of_le _ scale
    calc
      _ < r^3*r^3 := (Nat.mul_lt_mul_right (by positivity)).mpr rbig
      _ = r^6 := by ring
  have cube : (r^2)^3≤2*a := by simpa [←pow_mul] using bottom
  have sq : 2*b≤(16*r^3)^2 := by nlinarith [Nat.zero_le (r^6)]
  rw [all_slice hab big vlt cube sq,slice_add (u:=r^2) (v:=8*r^2) a b (by omega) (mid.trans high),
    slice_add a b mid high]
  let target := (((b:ℝ)-a)/2)*primeRecipWindow (8*r^2) (r^3)
  let edge1 := slice a b (r^2) (8*r^2)
  let inner := slice a b (8*r^2) (r^3)
  let edge2 := slice a b (r^3) (16*r^3)
  change |edge1+(inner+edge2)-target|≤_
  obtain ⟨e1pos,e1⟩ := side_bound a b (r^2) (8*r^2) hab
  obtain ⟨e2pos,e2⟩ := side_bound a b (r^3) (16*r^3) hab
  change 0≤edge1 at e1pos
  change 0≤edge2 at e2pos
  change edge1≤_ at e1
  change edge2≤_ at e2
  have c := core_error hr hab scale cap
  change |inner-target|≤_ at c
  have rpos : (1:ℝ)≤r := by exact_mod_cast (show 1≤r by omega)
  have r2 := pow_le_pow_right₀ rpos (show 2≤5 by decide)
  have r3 := pow_le_pow_right₀ rpos (show 3≤5 by decide)
  rw [show edge1+(inner+edge2)-target=(inner-target)+(edge1+edge2) by ring]
  calc
    _ ≤ |inner-target|+|edge1+edge2| := abs_add_le ..
    _ ≤ _ := by
      rw [abs_of_nonneg (add_nonneg e1pos e2pos)]
      push_cast at e1 e2
      linarith only [c,e1,e2,r2,r3,show 0≤(r:ℝ)^5 by positivity]

end FirstMomentMedium396

namespace FirstMomentMedium396
open Finset Filter FirstMomentBlocks396 FirstMomentMertens396
open scoped Topology

theorem medium_prime_limit :
    Tendsto (fun k : ℕ => (mediumBandMain (2^k-17) (2*2^k):ℝ)/(2:ℝ)^k)
      atTop (𝓝 (Real.log (3/2)/2)) := by
  let r (k : ℕ) := (2:ℕ)^(k/6)
  let n (k : ℕ) := (2:ℕ)^k
  let a (k : ℕ) := n k-17
  let b (k : ℕ) := 2*n k
  have growN : Tendsto n atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have div_grows : Tendsto (fun k : ℕ => k/6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [eventually_ge_atTop (t*6)] with k hk
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hk
  have growR : Tendsto r atTop atTop := growN.comp div_grows
  have growR' : Tendsto (fun k => (r k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp growR
  have denom : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have nn (k : ℕ) : (n k:ℝ)=(2:ℝ)^k := by simp [n]
  have bn (k : ℕ) : (b k:ℝ)=2*(2:ℝ)^k := by simp [b,n]
  have ratio : Tendsto (fun k : ℕ => ((b k:ℝ)-a k)/(2:ℝ)^k) atTop (𝓝 1) := by
    have tiny : Tendsto (fun k : ℕ => 17/(2:ℝ)^k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop denom
    apply (show Tendsto (fun k : ℕ => 1+17/(2:ℝ)^k) atTop (𝓝 1)
      by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add tiny).congr'
    filter_upwards [growN.eventually (eventually_ge_atTop 17)] with k hk
    rw [bn]
    dsimp only [a]
    rw [Nat.cast_sub hk]
    simp only [n,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring
  let core (k : ℕ) := primeRecipWindow (8*(r k)^2) ((r k)^3)
  let edge (k : ℕ) := primeRecipWindow ((r k)^2) (8*(r k)^2) +
    primeRecipWindow ((r k)^3) (16*(r k)^3)
  have main : Tendsto (fun k : ℕ => ((((b k:ℝ)-a k)/2)*core k)/(2:ℝ)^k)
      atTop (𝓝 (Real.log (3/2)/2)) := by
    have h := (ratio.div_const 2).mul (medium_windows.1.comp growR)
    rw [show (1:ℝ)/2*Real.log (3/2)=Real.log (3/2)/2 by ring] at h
    apply h.congr'
    filter_upwards [] with k
    change (((b k:ℝ)-a k)/(2:ℝ)^k/2)*core k = ((((b k:ℝ)-a k)/2)*core k)/(2:ℝ)^k
    ring
  have ed : Tendsto edge atTop (𝓝 0) := by
    simpa [edge,Function.comp_def] using
      ((medium_windows.2.1.comp growR).add (medium_windows.2.2.comp growR))
  have powerr : Tendsto (fun k : ℕ => 100/(r k:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop growR'
  have small : Tendsto (fun k : ℕ => (((b k:ℝ)-a k)/(2:ℝ)^k)*edge k+100/(r k:ℝ))
      atTop (𝓝 0) := by simpa using (ratio.mul ed).add powerr
  have power (k : ℕ) : (r k)^6≤n k ∧ n k≤32*(r k)^6 := by
    have split : n k = (r k)^6*2^(k%6) := by
      dsimp [r,n]
      rw [←pow_mul,←pow_add,Nat.mul_comm (k/6) 6,Nat.div_add_mod]
    rw [split]
    constructor
    · exact Nat.le_mul_of_pos_right _ (by positivity)
    · rw [Nat.mul_comm]
      apply Nat.mul_le_mul_right
      exact Nat.pow_le_pow_right (by decide) (show k%6≤5 by omega)
  have residual : Tendsto (fun k : ℕ => ((mediumBandMain (a k) (b k):ℝ) -
        (((b k:ℝ)-a k)/2)*core k)/(2:ℝ)^k) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [(Metric.tendsto_nhds.mp small) e he,growR.eventually (eventually_ge_atTop 16),
      growN.eventually (eventually_ge_atTop 34)] with k close hr hn
    obtain ⟨lower,upper⟩ := power k
    have hab : a k≤b k := by dsimp [a,b]; omega
    have bottom : (r k)^6≤2*a k := by dsimp [a]; omega
    have scale : (r k)^6≤b k := by dsimp [b]; omega
    have top : b k≤64*(r k)^6 := by dsimp [b]; omega
    have estimate := medium_sum_error hr hab bottom scale top
    have pos : 0<(2:ℝ)^k := by positivity
    have rpos : 0<(r k:ℝ) := by exact_mod_cast (show 0<r k by omega)
    have bound : 100*(r k:ℝ)^5≤(100/(r k:ℝ))*(2:ℝ)^k := by
      have comp : (r k:ℝ)^6≤(2:ℝ)^k := by simpa only [←nn k] using (show (r k:ℝ)^6≤(n k:ℝ) by exact_mod_cast lower)
      calc
        _ = (100/(r k:ℝ))*(r k:ℝ)^6 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left comp (by positivity)
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos pos]
    rw [Real.dist_eq,sub_zero] at close
    apply lt_of_le_of_lt _ close
    apply le_trans _ (le_abs_self _)
    apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ _ := estimate
      _ ≤ ((b k:ℝ)-a k)*edge k + (100/(r k:ℝ))*(2:ℝ)^k := add_le_add_right bound _
      _ = _ := by field_simp
  have final := residual.add main
  rw [zero_add] at final
  apply final.congr'
  filter_upwards [] with k
  rw [←add_div,sub_add_cancel]

end FirstMomentMedium396

open Filter Topology FirstMomentBlocks396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  have mid := FirstMomentMedium396.medium_prime_limit
  have big := FirstMomentMertens396.large_prime_limit
  have density : Tendsto (fun k : ℕ => (totalMain (2^k-17) (2*2^k) : ℝ) / (2:ℝ)^k)
      atTop (𝓝 (Real.log (3/2)/2+Real.log 2)) := by
    apply (mid.add big).congr'
    filter_upwards [] with k
    rw [← add_div, totalMain_bands _ _ (by omega), Nat.cast_add]
  have error := rootError_tendsto
  change Tendsto (fun k : ℕ => (totalFaults (2^k-17) (2*2^k) : ℝ) / (2:ℝ)^k)
    atTop (𝓝 (Real.log (3/2)/2+Real.log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using density.sub error)
      (by simpa only [add_zero] using density.add error)
  all_goals
    filter_upwards [eventually_ge_atTop 5] with k hk
    have large : 17 < 2^k := lt_of_lt_of_le (by decide : 17 < (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) hk)
    have bounds := first_moment_main_error (2^k-17) (2*2^k) (by omega) (by omega)
    obtain ⟨above, below⟩ := bounds
    have pos : (0:ℝ) < (2:ℝ)^k := by positivity
  · change _ / _ - _ / _ ≤ _ / _
    rw [← sub_div]
    apply (div_le_div_iff_of_pos_right pos).mpr
    have cast : (totalMain (2^k-17) (2*2^k) : ℝ) ≤
        (totalFaults (2^k-17) (2*2^k) : ℝ) + (totalRootError (2*2^k) : ℝ) := by
      exact_mod_cast below
    linarith
  · change _ / _ ≤ _ / _ + _ / _
    rw [← add_div]
    apply (div_le_div_iff_of_pos_right pos).mpr
    exact_mod_cast above
