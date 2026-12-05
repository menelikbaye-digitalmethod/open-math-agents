import FormalConjectures.ErdosProblems.«321»

/-!
Adapted from @Salofe's formalization of the Bleicher–Erdős upper bound.
For an admissible set of denominators, count the subsets of its smooth part by
clearing denominators, and bound the multiples of each large prime by scaling.
The factorial estimate for the large primes then gives a recurrence via Abel summation.
-/

section

open Filter Real Finset
open scoped Finset

namespace OMA.Helpers

private abbrev Valid (N : ℕ) (A : Finset ℕ) :=
  A ⊆ Icc 1 N ∧ Set.InjOn (fun S : Finset ℕ => ∑ n ∈ S, (1 : ℚ) / n) A.powerset

private theorem r_eq (N : ℕ) : Erdos321.R N = sSup {n | ∃ A, Valid N A ∧ #A = n} := by
  unfold Erdos321.R
  congr 1
  ext n
  constructor
  · rintro ⟨A, hA, hS, h⟩
    exact ⟨A, ⟨hA, hS⟩, h⟩
  · rintro ⟨A, ⟨hA, hS⟩, h⟩
    exact ⟨A, hA, hS, h⟩

private theorem bounded (N : ℕ) : BddAbove {n | ∃ A, Valid N A ∧ #A = n} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨A, ⟨h, _⟩, rfl⟩
  simpa using card_le_card h

private theorem card_le_R {N A} (h : Valid N A) : #A ≤ Erdos321.R N := by
  rw [r_eq]
  exact le_csSup (bounded N) ⟨A, h, rfl⟩

private theorem exists_valid (N : ℕ) : ∃ A, Valid N A ∧ #A = Erdos321.R N := by
  rw [r_eq]
  have hn : {n | ∃ A, Valid N A ∧ #A = n}.Nonempty := ⟨0, ∅, by simp [Valid, Set.InjOn]⟩
  exact Nat.sSup_mem hn (bounded N)

private theorem R_le (N : ℕ) : Erdos321.R N ≤ N := by
  obtain ⟨A, hA, h⟩ := exists_valid N
  rw [← h]
  simpa using card_le_card hA.1

private abbrev primes (y N : ℕ) := (Ioc y N).filter Nat.Prime

@[local simp] private theorem mem_primes {p y N} : p ∈ primes y N ↔ y < p ∧ p ≤ N ∧ p.Prime := by
  simp [and_assoc]

private noncomputable abbrev T (N : ℕ) : ℝ := Erdos321.R N * log 2

private theorem log2_pos : 0 < log 2 := Real.log_pos (by norm_num)

private theorem trivial_bound (N : ℕ) : T N ≤ N * log 2 :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast R_le N) log2_pos.le

private theorem card_multiples {N p A} (hp : 0 < p) (hA : Valid N A) :
    #(A.filter (p ∣ ·)) ≤ Erdos321.R (N / p) := by
  let B := A.filter (p ∣ ·)
  have hcancel {a} (ha : a ∈ B) : a / p * p = a := Nat.div_mul_cancel (mem_filter.mp ha).2
  rw [← card_image_of_injOn (f := (· / p)) (s := B)
    (fun a ha b hb e => by
      change a / p = b / p at e
      rw [← hcancel ha, ← hcancel hb, e])]
  apply card_le_R
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    obtain ⟨haA, hpa⟩ := mem_filter.mp ha
    obtain ⟨ha1, haN⟩ := mem_Icc.mp (hA.1 haA)
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp, Nat.div_le_div_right haN⟩
  · let f (a : ℕ) := a * p
    have hf : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_right hp e
    have hsub {S : Finset ℕ} (hS : S ∈ (B.image (· / p)).powerset) : S.image f ∈ A.powerset := by
      rw [mem_powerset]
      intro a ha
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_powerset.mp hS hk)
      simpa [f, hcancel hb] using (mem_filter.mp hb).1
    have hsum (S : Finset ℕ) : ∑ a ∈ S.image f, (1 : ℚ) / a = (∑ k ∈ S, (1 : ℚ) / k) / p := by
      rw [sum_image (fun _ _ _ _ e => hf e), sum_div]
      apply sum_congr rfl
      intro k _
      simp [f, div_eq_mul_inv, mul_comm]
    intro S hS U hU e
    apply image_injective hf (hA.2 (hsub hS) (hsub hU) ?_)
    dsimp only at e ⊢
    rw [hsum, hsum, e]

private theorem cleared_count {N L A} (hA : Valid N A) (hL : 0 < L)
    (hdvd : ∀ a ∈ A, a ∣ L) : 2 ^ #A ≤ N * L + 1 := by
  let f (S : Finset ℕ) := ∑ a ∈ S, L / a
  have hsum {S} (hS : S ∈ A.powerset) : ∑ a ∈ S, (1 : ℚ) / a = (f S : ℚ) / L := by
    rw [show f S = _ from rfl, Nat.cast_sum, sum_div]
    apply sum_congr rfl
    intro a ha
    have haA := mem_powerset.mp hS ha
    have ha1 := (mem_Icc.mp (hA.1 haA)).1
    rw [Nat.cast_div (hdvd a haA) (by positivity)]
    field_simp
  rw [← card_powerset]
  refine (show #A.powerset ≤ #(range (N * L + 1)) from ?_).trans_eq (card_range _)
  refine card_le_card_of_injOn f (fun S hS => ?_) (fun S hS U hU e => ?_)
  · change f S ∈ range (N * L + 1)
    simp only [mem_range, Nat.lt_succ_iff]
    calc f S ≤ ∑ _ ∈ S, L := sum_le_sum (fun _ _ => Nat.div_le_self _ _)
      _ = #S * L := by simp
      _ ≤ N * L := by
        gcongr
        simpa using card_le_card ((mem_powerset.mp hS).trans hA.1)
  · exact hA.2 hS hU (by dsimp only; rw [hsum hS, hsum hU, e])

private abbrev smooth (y a : ℕ) := ∀ p, p.Prime → p ∣ a → p ≤ y
private abbrev modulus (N y : ℕ) := ∏ p ∈ Nat.primesLE y, p ^ p.log N

private theorem smooth_dvd {N y a} (ha : a ∈ Icc 1 N) (hs : smooth y a) : a ∣ modulus N y := by
  obtain ⟨ha1, haN⟩ := mem_Icc.mp ha
  calc a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
        Nat.prod_primeFactors_pow_factorization (show a ≠ 0 by omega)
    _ ∣ ∏ p ∈ a.primeFactors, p ^ p.log N := by
        refine prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow _ ?_
        exact Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors hp).one_lt
          ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)).trans haN)
    _ ∣ modulus N y := prod_dvd_prod_of_subset _ _ _ fun p hp =>
      Nat.mem_primesLE.mpr ⟨hs p (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩

private theorem modulus_le {N : ℕ} (hN : 1 ≤ N) (y : ℕ) :
    modulus N y ≤ N ^ N.sqrt * 4 ^ y := by
  calc
    modulus N y ≤ ∏ p ∈ Nat.primesLE y, (if p ≤ N.sqrt then N else 1) * p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE hp
      split_ifs with h
      · exact (Nat.pow_log_le_self p (by omega)).trans (Nat.le_mul_of_pos_right N hpp.pos)
      · have := Nat.log_lt_of_lt_pow (by omega) (Nat.sqrt_lt'.mp (not_le.mp h))
        simpa using Nat.pow_le_pow_right hpp.pos (show p.log N ≤ 1 by omega)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const]
      refine Nat.mul_le_mul (Nat.pow_le_pow_right hN ?_) (primorial_le_four_pow y)
      have h := card_le_card (s := (Nat.primesLE y).filter (· ≤ N.sqrt)) (t := Icc 1 N.sqrt)
        fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le, (mem_filter.mp hp).2⟩
      simpa using h

private theorem core {N} (hN : 1 ≤ N) (y : ℕ) :
    T N ≤ log 2 + (N.sqrt + 1) * log N + y * log 4 + ∑ p ∈ primes y N, T (N / p) := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_valid N
  let B := A.filter (smooth y)
  have hsub : A ⊆ B ∪ (primes y N).biUnion (fun p => A.filter (p ∣ ·)) := by
    intro a ha
    by_cases h : smooth y a
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h⟩)
    · obtain ⟨p, hpp, hpa, hpy⟩ : ∃ p, p.Prime ∧ p ∣ a ∧ y < p := by simpa [smooth, not_le] using h
      obtain ⟨ha1, haN⟩ := mem_Icc.mp (hA.1 ha)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨p, mem_primes.mpr ⟨hpy, (Nat.le_of_dvd (by omega) hpa).trans haN, hpp⟩, mem_filter.mpr ⟨ha, hpa⟩⟩)
  have hc : Erdos321.R N ≤ #B + ∑ p ∈ primes y N, Erdos321.R (N / p) := by
    rw [← hcard]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun p hp =>
        card_multiples (mem_primes.mp hp).2.2.pos hA)) _))
  have hB : Valid N B := ⟨(filter_subset _ _).trans hA.1,
    hA.2.mono (coe_subset.mpr (powerset_mono.mpr (filter_subset _ _)))⟩
  have hm : 0 < modulus N y := prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have hcB := cleared_count hB hm fun a h => smooth_dvd (hA.1 (mem_filter.mp h).1) (mem_filter.mp h).2
  have hu : 2 ^ #B ≤ 2 * (N ^ (N.sqrt + 1) * 4 ^ y) := by
    have h := Nat.add_le_add_right (Nat.mul_le_mul_left N (modulus_le hN y)) 1
    have hpos : 1 ≤ N ^ N.sqrt * N * 4 ^ y := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_succ]
    nlinarith [hcB.trans h]
  have hu' : (2 : ℝ) ^ #B ≤ 2 * ((N : ℝ) ^ (N.sqrt + 1) * 4 ^ y) := by exact_mod_cast hu
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := Real.log_le_log (by positivity) hu'
  rw [log_pow, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow] at hlog
  push_cast at hlog
  have h := mul_le_mul_of_nonneg_right (show (Erdos321.R N : ℝ) ≤ #B + ∑ p ∈ primes y N,
    (Erdos321.R (N / p) : ℝ) by exact_mod_cast hc) log2_pos.le
  rw [add_mul, sum_mul] at h
  linarith only [h, hlog]

private theorem log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b - a := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne', ← div_self ha.ne', ← sub_div] at h
  simpa [mul_comm] using (le_div_iff₀ ha).mp h

private theorem factorial_blocks (z q r : ℕ) : z.factorial ^ q * r.factorial ∣ (q * z + r).factorial := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_assoc, show (q + 1) * z + r = z + (q * z + r) by ring]
    exact (Nat.mul_dvd_mul_left _ ih).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem log_factorial_ge (n : ℕ) : (n : ℝ) * log n - n ≤ log (n.factorial) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Stirling.le_log_factorial_stirling hn.ne'
  have hl := log_natCast_nonneg n
  have hp : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
  linarith

/-- The weighted prime product divides the factorial along with all the block factorials. -/
private theorem prime_weight {N z : ℕ} (hz : 1 ≤ z) :
    ∑ p ∈ primes z N, ((N / p : ℕ) : ℝ) * log p ≤ N * (log N - log z + 1) + z := by
  let q := N / z
  let r := N % z
  let P := ∏ p ∈ primes z N, p ^ (N / p)
  have hr := Nat.mod_lt N hz
  have hN : q * z + r = N := Nat.div_add_mod' N z
  have hp {p} (hp : p ∈ primes z N) := (mem_primes.mp hp).2.2
  have hP : P ∣ N.factorial := by
    have hd : ∏ p ∈ primes z N, (p : ℤ) ^ (N / p) ∣ (N.factorial : ℤ) := by
      apply prod_dvd_of_coprime
      · intro p hp' t ht hpt
        exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hp hp') (hp ht)).mpr hpt)).pow
      · intro p hp'
        have hpdiv : p ^ (N / p) ∣ N.factorial := by
          rw [(hp hp').pow_dvd_factorial_iff (Nat.lt_succ_self _)]
          simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
            (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos (hp hp').one_lt (mem_primes.mp hp').2.1)⟩)
        exact_mod_cast hpdiv
    exact_mod_cast hd
  have hcop : Nat.Coprime P (z.factorial ^ q * r.factorial) := by
    refine Nat.Coprime.prod_left fun p hp' => Nat.Coprime.pow_left _ ?_
    have hzp := (mem_primes.mp hp').1
    have c {a : ℕ} (ha : a < p) : p.Coprime a.factorial := by
      simpa [(hp hp').coprime_iff_not_dvd, (hp hp').dvd_factorial] using not_le.mpr ha
    exact (c hzp).pow_right q |>.mul_right (c (hr.trans hzp))
  have hdiv : P * (z.factorial ^ q * r.factorial) ∣ N.factorial :=
    hcop.mul_dvd_of_dvd_of_dvd hP (hN ▸ factorial_blocks z q r)
  have hPpos : 0 < P := prod_pos fun p hp' => pow_pos (hp hp').pos _
  have hlog := log_le_log (by positivity : 0 < (P : ℝ) * ((z.factorial : ℝ)^q * r.factorial))
    (show (P : ℝ) * ((z.factorial : ℝ)^q * r.factorial) ≤ N.factorial by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos N) hdiv)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow] at hlog
  have hlogP : log (P : ℝ) = ∑ p ∈ primes z N, ((N / p : ℕ) : ℝ) * log p := by
    rw [show P = _ from rfl, Nat.cast_prod, log_prod]
    · simp only [Nat.cast_pow, log_pow]
    · intro p hp'
      have := (hp hp').pos
      positivity
  rw [← hlogP]
  have htop : log (N.factorial : ℝ) ≤ N * log N := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have hrem : (r : ℝ) * (log z - log r) ≤ z - r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · simp [h]
    · exact log_gap (by positivity) (by exact_mod_cast hz)
  have hq := mul_le_mul_of_nonneg_left (log_factorial_ge z) (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
  have hN' : (q : ℝ) * z + r = N := by exact_mod_cast hN
  have hrewrite : (q : ℝ) * (z * log z - z) = (N - r) * (log z - 1) := by rw [← hN']; ring
  rw [hrewrite] at hq
  linarith [log_factorial_ge r, Nat.cast_nonneg z (α := ℝ)]

private noncomputable def meshSum (h : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, h (j + 1) * (log (↑(j + 2) : ℝ) - log ↑(j + 1))

private theorem abel {ι : Type*} (s : Finset ι) (l : ι → ℕ) (w : ι → ℝ) (h B : ℕ → ℝ)
    (m : ℕ) (hh : Antitone h) (hm : 0 ≤ h m) (hl : ∀ p ∈ s, l p ≤ m)
    (hB : ∀ j ≤ m, ∑ p ∈ s.filter (fun p => l p ≤ j), w p ≤ B j) :
    ∑ p ∈ s, w p * h (l p) ≤ B 0 * h 0 + ∑ j ∈ range m, (B (j + 1) - B j) * h (j + 1) := by
  classical
  let s' := fun j => s.filter (fun p => l p ≤ j)
  have aux : ∀ j ≤ m, ∑ p ∈ s' j, w p * h (l p) + (B j - ∑ p ∈ s' j, w p) * h j
      ≤ B 0 * h 0 + ∑ i ∈ range j, (B (i + 1) - B i) * h (i + 1) := by
    intro j
    induction j with
    | zero =>
      have he : ∑ p ∈ s' 0, w p * h (l p) = (∑ p ∈ s' 0, w p) * h 0 := by
        rw [sum_mul]
        exact sum_congr rfl fun p hp => by rw [show l p = 0 by simpa [s'] using (mem_filter.mp hp).2]
      intro _
      simp only [he, range_zero, sum_empty, add_zero]
      ring_nf
      rfl
    | succ j ih =>
      intro hj
      let u := s.filter (fun p => l p = j + 1)
      have hs : s' (j + 1) = s' j ∪ u := by
        ext p
        simp only [s', u, mem_union, mem_filter, ← and_or_left]
        exact and_congr_right fun _ => by omega
      have hd : Disjoint (s' j) u := disjoint_filter.mpr fun _ _ => by omega
      have he : ∑ p ∈ u, w p * h (l p) = (∑ p ∈ u, w p) * h (j + 1) := by
        rw [sum_mul]
        exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      rw [hs, sum_union hd, sum_union hd, he, sum_range_succ]
      have hle : j ≤ m := by omega
      nlinarith [ih hle, mul_le_mul_of_nonneg_left (hh (Nat.le_succ j)) (sub_nonneg.mpr (hB j hle))]
  have he : s' m = s := filter_true_of_mem hl
  have h := aux m le_rfl
  have hbm := hB m le_rfl
  change ∑ p ∈ s' m, w p ≤ B m at hbm
  rw [he] at h hbm
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hbm) hm)) h

private theorem weighted_sum {N y : ℕ} (hy : 2 ≤ y) (hN2 : 2 ≤ N)
    (h : ℕ → ℝ) (hh : Antitone h) (hh0 : ∀ k, 0 ≤ h k)
    (hT : ∀ k, 1 ≤ k → k ≤ N / y → T k ≤ k * h k) :
    ∑ p ∈ primes y N, T (N / p) ≤ N / log y * (3 * h 0 + meshSum h (N / y)) := by
  let s := primes y N
  let w (p : ℕ) := ((N / p : ℕ) : ℝ)
  let B (j : ℕ) : ℝ := N / log y * (log (↑(j + 1) : ℝ) + 3)
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hy' : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
  have hlogy := log_pos hy'
  have hp {p} (hp : p ∈ s) := mem_primes.mp hp
  have hlo {p} (hp' : p ∈ s) : 1 ≤ N / p := Nat.div_pos (hp hp').2.1 (hp hp').2.2.pos
  have hhi {p} (hp' : p ∈ s) : N / p ≤ N / y := Nat.div_le_div_left (hp hp').1.le (by omega)
  have hB (j : ℕ) (hj : j ≤ N / y) : ∑ p ∈ s.filter (fun p => N / p ≤ j), w p ≤ B j := by
    let z := N / (j + 1)
    have hhalf : N / y ≤ N / 2 := Nat.div_le_div_left hy (by decide)
    have hz : 1 ≤ z := Nat.div_pos (by omega) (by omega)
    have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
    have hzN : (z : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N (j + 1)
    have hNz : (N : ℝ) ≤ (2 * z) * (↑(j + 1) : ℝ) := by
      have h := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self z)
      exact_mod_cast h.le.trans (Nat.mul_le_mul_right (j + 1) (by omega : z + 1 ≤ 2 * z))
    have hn := log_le_log hN hNz
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity)] at hn
    have hf : s.filter (fun p => N / p ≤ j) ⊆ primes z N := by
      intro p h
      obtain ⟨hp', hdiv⟩ := mem_filter.mp h
      refine mem_primes.mpr ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr ?_, (hp hp').2⟩
      simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (hp hp').2.2.pos).mp (by omega : N / p < j + 1)
    rw [show B j = (N * (log ↑(j + 1) + 3)) / log y by dsimp [B]; ring, le_div_iff₀ hlogy, sum_mul]
    calc ∑ p ∈ s.filter (fun p => N / p ≤ j), w p * log y
        ≤ ∑ p ∈ s.filter (fun p => N / p ≤ j), w p * log p := by
          refine sum_le_sum fun p h => mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by positivity)
          exact_mod_cast (hp (mem_filter.mp h).1).1.le
      _ ≤ ∑ p ∈ primes z N, w p * log p :=
        sum_le_sum_of_subset_of_nonneg hf fun p _ _ => mul_nonneg (by positivity) (log_natCast_nonneg p)
      _ ≤ _ := (prime_weight hz).trans (by nlinarith [log_two_lt_d9])
  have hA := abel s (fun p => N / p) w h B (N / y) hh (hh0 _) (fun _ hp => hhi hp) hB
  have hdiff (j : ℕ) : (B (j + 1) - B j) * h (j + 1) =
      N / log y * (h (j + 1) * (log ↑(j + 2) - log ↑(j + 1))) := by dsimp [B]; ring
  rw [sum_congr rfl (fun j _ => hdiff j), ← mul_sum] at hA
  simp only [B, Nat.cast_one, log_one, zero_add] at hA
  exact (sum_le_sum fun p hp' => hT (N / p) (hlo hp') (hhi hp')).trans (by unfold meshSum; linarith)


private theorem mesh_nonneg {h : ℕ → ℝ} (hh : ∀ k, 0 ≤ h k) (m : ℕ) : 0 ≤ meshSum h m :=
  sum_nonneg fun j _ => mul_nonneg (hh _) (sub_nonneg.mpr
    (log_le_log (by positivity) (by exact_mod_cast (show j + 1 ≤ j + 2 by omega))))

private theorem exp_cube (x : ℝ) (hx : 0 ≤ x) : x ^ 3 / 6 ≤ exp x := by
  simpa [Nat.factorial] using pow_div_factorial_le_exp x hx 3

private theorem exp_four (x : ℝ) (hx : 0 ≤ x) : x ^ 4 / 24 ≤ exp x := by
  simpa [Nat.factorial] using pow_div_factorial_le_exp x hx 4

private theorem exp_exp_one : (4 : ℝ) ≤ exp (exp 1) := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  calc (4 : ℝ) ≤ exp 1 * exp 1 := by nlinarith
    _ = exp (1 + 1) := (exp_add _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith)

set_option maxHeartbeats 400000 in
/-- Use the prime cutoff ceiling of N divided by log N minus one. -/
private theorem recurrence {N : ℕ} {x u : ℝ} (hx : x = log N) (hu : u = log x)
    (hx40 : 40 ≤ x) (hu0 : 0 ≤ u) (h : ℕ → ℝ) (ha : Antitone h)
    (h0 : ∀ k, 0 ≤ h k) (hc : h 0 ≤ 1)
    (hT : ∀ k : ℕ, 1 ≤ k → (k : ℝ) + 1 ≤ x → T k ≤ k * h k)
    {S : ℝ} (hS : ∀ m : ℕ, (m : ℝ) + 1 ≤ x → meshSum h m ≤ S) :
    T N ≤ N / (x - u) * (10 + S) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hN : 1 ≤ N := by
    by_contra! h
    have : N = 0 := by omega
    simp [this] at hx
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNe : (N : ℝ) = exp x := by rw [hx, exp_log hN0]
  have hN4 : 4 * x ≤ N := by
    rw [hNe]
    nlinarith [quadratic_le_exp_of_nonneg hx0.le, mul_nonneg (show 0 ≤ x - 8 by linarith) hx0.le]
  have hux : 2 * u ≤ x := by rw [hu]; simpa [exp_log hx0] using (two_mul_le_exp (x := log x))
  let y := ⌈(N : ℝ) / (x - 1)⌉₊
  have hceil : (N : ℝ) / (x - 1) ≤ y := Nat.le_ceil _
  have hy1 : (1 : ℝ) < y := ((lt_div_iff₀ hx1).mpr (by linarith)).trans_le hceil
  have hy : 2 ≤ y := by
    have : 1 < y := by exact_mod_cast hy1
    omega
  have hm : ((N / y : ℕ) : ℝ) + 1 ≤ x := by
    have hdiv := (div_le_iff₀ hx1).mp hceil
    have h := (div_le_iff₀ (by linarith : (0 : ℝ) < y)).mpr (by linarith : (N : ℝ) ≤ (x - 1) * y)
    linarith [(Nat.cast_div_le (m := N) (n := y)).trans h]
  have hlog : x - u ≤ log (y : ℝ) := by
    have hh := log_le_log (div_pos hN0 hx1) hceil
    rw [log_div hN0.ne' hx1.ne', ← hx] at hh
    rw [hu]
    linarith [log_le_log hx1 (show x - 1 ≤ x by linarith)]
  let a := (N : ℝ) / x
  have ha4 : 4 ≤ a := (le_div_iff₀ hx0).mpr hN4
  have hax : a * x = N := div_mul_cancel₀ _ hx0.ne'
  have hxu : 0 < x - u := by linarith
  have hsq : 2 * x ^ 2 ≤ √(N : ℝ) := by
    rw [hNe, ← exp_half]
    have h := exp_four (x / 2) (by positivity)
    nlinarith [mul_nonneg (show 0 ≤ x ^ 2 - 768 by nlinarith) (sq_nonneg x)]
  have hsqa : 2 * x * √(N : ℝ) ≤ a := by
    apply (le_div_iff₀ hx0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsq (sqrt_nonneg (N : ℝ)), mul_self_sqrt hN0.le]
  have hsmall : log 2 + (N.sqrt + 1) * x ≤ 2 * a := by
    have h : (N.sqrt : ℝ) + 1 ≤ 2 * √(N : ℝ) := by
      nlinarith [nat_sqrt_le_real_sqrt (a := N)]
    nlinarith [mul_le_mul_of_nonneg_right h hx0.le, log_two_lt_d9]
  have hyupper : (y : ℝ) ≤ 2 * a + 1 := by
    refine (Nat.ceil_lt_add_one (div_nonneg hN0.le hx1.le)).le.trans ?_
    gcongr
    apply (div_le_iff₀ hx1).mpr
    nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ x - 2 by linarith)]
  have hcleared : log 2 + (N.sqrt + 1) * x + y * log 4 ≤ 7 * a := by
    have h4 : log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      norm_num
      linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
  have hN2 : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ N by linarith)
  have hw := weighted_sum hy hN2 h ha h0 (fun k hk hkm => hT k hk (by
    have : (k : ℝ) ≤ ((N / y : ℕ) : ℝ) := by exact_mod_cast hkm
    linarith))
  have hmain : ∑ p ∈ primes y N, T (N / p) ≤ N / (x - u) * (3 + S) := by
    refine hw.trans (mul_le_mul (div_le_div_of_nonneg_left hN0.le hxu hlog) ?_ ?_ (by positivity))
    · linarith [hS _ hm]
    · linarith [mesh_nonneg h0 (N / y), h0 0]
  have hcore := core hN y
  rw [← hx] at hcore
  have hd : a ≤ N / (x - u) := div_le_div_of_nonneg_left hN0.le hxu (by linarith)
  linarith only [hcore, hcleared, hmain, hd]

private theorem rescale {a x u B C : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hxu : 0 < x - u)
    (h : B * x ≤ C * (x - u)) : a / (x - u) * B ≤ a / x * C := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hxu hx]
  nlinarith only [mul_le_mul_of_nonneg_left h ha]

private noncomputable abbrev L (r : ℕ) := log^[r]

private noncomputable def Q (r : ℕ) (a : ℝ) := L r a * ∏ i ∈ Icc 3 r, L i a

private theorem Q_one (a : ℝ) : Q 1 a = log a := by simp [Q, L]
private theorem Q_two (a : ℝ) : Q 2 a = log (log a) := by simp [Q, L]

private theorem Q_shift {r : ℕ} (hr : 2 ≤ r) (a : ℝ) :
    Q (r + 1) a = L 3 a * Q r (log a) := by
  unfold Q
  have h : ∏ i ∈ Icc 3 (r + 1), L i a = L 3 a * ∏ i ∈ Icc 3 r, L i (log a) := by
    rw [← Ico_add_one_right_eq_Icc, prod_eq_prod_Ico_succ_bot (by omega),
      ← Ico_add_one_right_eq_Icc, ← prod_Ico_add' (fun i => L i a) 3 (r + 1) 1]
    rfl
  rw [h]
  simp only [L, Function.iterate_succ_apply]
  ring

private theorem Q_pred {r : ℕ} (hr : 3 ≤ r) (a : ℝ) :
    Q r a = L 3 a * Q (r - 1) (log a) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simpa using Q_shift (by omega : 2 ≤ k) a

private theorem iter_mono (i : ℕ) {a b : ℝ} (ha : ∀ j < i, 0 < L j a) (hab : a ≤ b) :
    L i a ≤ L i b := by
  induction i with
  | zero => exact hab
  | succ i ih =>
    simpa only [L, Function.iterate_succ_apply'] using
      log_le_log (ha i (by omega)) (ih fun j hj => ha j (by omega))

private theorem Q_ge_one {r a} (h : ∀ i ≤ r, 1 ≤ L i a) : 1 ≤ Q r a :=
  one_le_mul_of_one_le_of_one_le (h r le_rfl) (one_le_prod fun i hi => h i (mem_Icc.mp hi).2)

private theorem Q_mono {r a b} (h : ∀ i ≤ r, 1 ≤ L i a) (hab : a ≤ b) : Q r a ≤ Q r b := by
  have hL (i) (hi : i ≤ r) : L i a ≤ L i b :=
    iter_mono i (fun j hj => lt_of_lt_of_le zero_lt_one (h j (hj.le.trans hi))) hab
  unfold Q
  refine mul_le_mul (hL r le_rfl) (prod_le_prod ?_ ?_) ?_ ((zero_le_one.trans (h r le_rfl)).trans (hL r le_rfl))
  · exact fun i hi => zero_le_one.trans (h i (mem_Icc.mp hi).2)
  · exact fun i hi => hL i (mem_Icc.mp hi).2
  · exact prod_nonneg fun i hi => zero_le_one.trans (h i (mem_Icc.mp hi).2)

private theorem Q_ratio {r : ℕ} {a b : ℝ} (hr : 2 ≤ r) (hab : a ≤ b)
    (ha : ∀ i ≤ r + 1, 1 ≤ L i a) (he : exp 1 ≤ L 2 a) :
    Q r a / L 3 a ≤ Q r b / L 3 b := by
  have hpos (i) (hi : i ≤ r + 1) : 0 < L i a := zero_lt_one.trans_le (ha i hi)
  have hm (i) (hi : i ≤ r + 1) : L i a ≤ L i b :=
    iter_mono i (fun j hj => hpos j (hj.le.trans hi)) hab
  have ha3 : 0 < L 3 a := hpos 3 (by omega)
  have hb3 : 0 < L 3 b := ha3.trans_le (hm 3 (by omega))
  rcases Nat.eq_or_lt_of_le hr with h | h
  · subst r
    rw [Q_two, Q_two, div_le_div_iff₀ ha3 hb3]
    have h2 := hm 2 (by omega)
    have hlog := log_div_self_antitoneOn (Set.mem_Ici.mpr he) (Set.mem_Ici.mpr (he.trans h2)) h2
    have hl := (div_le_div_iff₀ ((hpos 2 (by omega)).trans_le h2) (hpos 2 (by omega))).mp hlog
    change L 3 b * L 2 a ≤ L 3 a * L 2 b at hl
    simpa [mul_comm] using hl
  · rw [Q_pred h, Q_pred h, mul_div_cancel_left₀ _ ha3.ne', mul_div_cancel_left₀ _ hb3.ne']
    exact Q_mono (fun i hi => ha (i + 1) (by omega)) (hm 1 (by omega))

private noncomputable def g (k : ℝ) := L 3 k / log k

private theorem g_nonneg {k : ℝ} (h1 : 0 < log k) (h2 : 1 ≤ L 2 k) : 0 ≤ g k :=
  div_nonneg (log_nonneg h2) h1.le

private theorem g_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h1 : exp 1 ≤ log a)
    (h2 : exp 1 ≤ L 2 a) : g b ≤ g a := by
  have ha1 := (exp_pos 1).trans_le h1
  have ha2 := (exp_pos 1).trans_le h2
  have hm1 := log_le_log ha hab
  have hm2 := log_le_log ha1 hm1
  have bound {u v : ℝ} (hu : exp 1 ≤ u) (huv : u ≤ v) : log v / v ≤ log u / u :=
    log_div_self_antitoneOn (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr (hu.trans huv)) huv
  have eq (k : ℝ) (hk : L 2 k ≠ 0) : g k = L 3 k / L 2 k * (L 2 k / log k) := by
    unfold g
    rw [div_mul_div_comm, mul_comm (L 3 k), mul_div_mul_left _ _ hk]
  have hL : 1 ≤ L 2 a := by linarith [add_one_le_exp (1 : ℝ)]
  rw [eq a ha2.ne', eq b (ha2.trans_le hm2).ne']
  exact mul_le_mul (bound h2 hm2) (bound h1 hm1) (div_nonneg (ha2.trans_le hm2).le (ha1.trans_le hm1).le) (div_nonneg (log_nonneg hL) ha2.le)

private noncomputable def phi (v : ℝ) := v * log v - v

private theorem phi_convex {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    (w - v) * log v ≤ phi w - phi v := by
  unfold phi
  linarith [log_gap hw hv]

private theorem phi_mono {v w : ℝ} (hv : 1 ≤ v) (hvw : v ≤ w) : phi v ≤ phi w := by
  have h := phi_convex (zero_lt_one.trans_le hv) (zero_lt_one.trans_le (hv.trans hvw))
  linarith [mul_nonneg (sub_nonneg.mpr hvw) (log_nonneg hv)]

/-- The left-endpoint log mesh costs a factor of at most one plus the reciprocal cutoff. -/
private theorem mesh_step {u k : ℝ} (hu : 1 ≤ u) (huk : u ≤ k) (hk1 : 1 ≤ log k)
    (hk2 : 1 ≤ L 2 k) :
    g k * (log (k + 1) - log k) ≤ (1 + 1 / u) * (phi (L 2 (k + 1)) - phi (L 2 k)) := by
  have hu0 : 0 < u := by linarith
  have hk0 : 0 < k := by linarith
  let a := log k
  let b := log (k + 1)
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one hk1
  have hab : a ≤ b := log_le_log hk0 (by linarith)
  have hb := ha.trans_le hab
  have wv : log a ≤ log b := log_le_log ha hab
  have hgap : b - a ≤ 1 / k := (le_div_iff₀ hk0).mpr (by linarith [log_gap hk0 (by positivity : 0 < k + 1)])
  have hb' : b ≤ (1 + 1 / u) * a := by
    have d : b - a ≤ a / u := hgap.trans ((by gcongr : 1 / k ≤ 1 / u).trans (by gcongr))
    linarith only [d, show (1 + 1 / u) * a = a + a / u by ring]
  have hd : (b - a) / a ≤ (1 + 1 / u) * (log b - log a) := by
    apply (div_le_iff₀ ha).mpr
    nlinarith only [log_gap hb ha, mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr wv)]
  have hv : 0 < log a := lt_of_lt_of_le zero_lt_one hk2
  change log (log a) / a * (b - a) ≤ _
  calc
    _ = log (log a) * ((b - a) / a) := by ring
    _ ≤ log (log a) * ((1 + 1 / u) * (log b - log a)) := mul_le_mul_of_nonneg_left hd (log_nonneg hk2)
    _ = (1 + 1 / u) * ((log b - log a) * log (log a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (phi_convex hv (hv.trans_le wv)) (by positivity)

private theorem mesh_const (c : ℝ) (m : ℕ) :
    meshSum (fun _ => c) m = c * log (↑(m + 1) : ℝ) := by
  rw [meshSum, ← mul_sum, sum_range_sub (fun j => log (↑(j + 1) : ℝ))]
  simp

private theorem case_two {N : ℕ} (hN : ∀ i ≤ 4, 1 ≤ L i (N : ℝ)) :
    T N ≤ 10 * (N / log N) * Q 2 N := by
  let x := log (N : ℝ)
  let u := log x
  have hx : 0 < x := zero_lt_one.trans_le (hN 1 (by omega))
  have hu : 0 < u := zero_lt_one.trans_le (hN 2 (by omega))
  have hv : 0 < log u := zero_lt_one.trans_le (hN 3 (by omega))
  have h4 : 1 ≤ log (log u) := hN 4 le_rfl
  have hu4 : 4 ≤ u := exp_exp_one.trans ((le_log_iff_exp_le hu).mp ((le_log_iff_exp_le hv).mp h4))
  have hxu : x = exp u := (exp_log hx).symm
  have hx40 : 40 ≤ x := by
    rw [hxu]
    have h : exp (4 : ℝ) ≤ exp u := exp_le_exp.mpr hu4
    have he : exp (4 : ℝ) = exp 1 ^ 4 := by exact_mod_cast (exp_one_pow 4).symm
    rw [he] at h
    have hn : (40 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
    exact hn.trans ((pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4).trans h)
  have hl : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have h := recurrence (N := N) (x := x) (u := u) rfl rfl hx40 hu.le (fun _ => log 2)
    antitone_const (fun _ => log2_pos.le) hl (fun i _ _ => trivial_bound i) (S := u) fun m hm => by
      rw [mesh_const]
      exact (mul_le_of_le_one_left (log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))) hl).trans
        (log_le_log (by positivity) (by exact_mod_cast hm))
  have hux : 2 * u ≤ x := by rw [hxu]; exact two_mul_le_exp
  have hb : (10 + u) * x ≤ 10 * u * (x - u) := by
    nlinarith only [mul_nonneg (show 0 ≤ x - 2 * u by linarith) hu.le,
      mul_le_mul_of_nonneg_right (show 10 + u ≤ 5 * u by linarith) hx.le]
  rw [Q_two]
  change T N ≤ 10 * (N / x) * u
  exact h.trans ((rescale (Nat.cast_nonneg N) hx (by linarith) hb).trans_eq (by ring))


set_option maxHeartbeats 600000 in
private theorem step {N : ℕ} {x u v w c : ℝ}
    (hx : x = log N) (hu : u = log x) (hv : v = log u) (hw : w = log v)
    (hx1 : 1 ≤ x) (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (hw4 : 4 ≤ w) (hc : 10 ≤ c)
    (hk : ∀ k : ℕ, u ≤ k → (k : ℝ) ≤ x → T k ≤ k * (c * g k)) :
    T N ≤ N / x * (c * v * w) := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hw0 : 0 < w := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hv_exp : v = exp w := by rw [hw, exp_log hv0]
  have hu_exp : u = exp v := by rw [hv, exp_log hu0]
  have hx_exp : x = exp u := by rw [hu, exp_log hx0]
  have hv12 : 12 ≤ v := by
    rw [hv_exp]
    nlinarith [quadratic_le_exp_of_nonneg hw0.le, mul_nonneg (show 0 ≤ w - 4 by linarith) hw0.le]
  have hwv : w ≤ v := by rw [hw]; exact log_le_self hv0.le
  have hvu : 2 * v ≤ u := by rw [hu_exp]; exact two_mul_le_exp
  have hux : 2 * u ≤ x := by rw [hx_exp]; exact two_mul_le_exp
  have hx40 : 40 ≤ x := by linarith
  have hx3 : u ^ 3 ≤ x := by
    rw [hx_exp]
    nlinarith only [exp_four u hu0.le, mul_nonneg (show 0 ≤ u - 24 by linarith) (pow_nonneg hu0.le 3)]
  have hvu2 : v ^ 2 ≤ u := by
    rw [hu_exp]
    nlinarith [exp_cube v hv0.le, mul_nonneg (show 0 ≤ v - 6 by linarith) (sq_nonneg v)]
  let K := ⌈u⌉₊
  have hlo : u ≤ (K : ℝ) := Nat.le_ceil _
  have hhi : (K : ℝ) < u + 1 := Nat.ceil_lt_add_one hu0.le
  have hK1 : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by linarith)
  have hlog {t : ℝ} (ht : u ≤ t) : v ≤ log t ∧ w ≤ L 2 t := by
    have h := log_le_log hu0 ht
    rw [← hv] at h
    exact ⟨h, by rw [hw]; exact log_le_log hv0 h⟩
  have he : exp 1 ≤ 4 := by linarith [exp_one_lt_d9]
  let h (k : ℕ) := if k < K then log 2 else min (log 2) (c * g k)
  have htop (k : ℕ) : h k ≤ log 2 := by
    dsimp [h]
    split_ifs <;> simp
  have habove {k : ℕ} (hk' : K ≤ k) : u ≤ (k : ℝ) := hlo.trans (by exact_mod_cast hk')
  have ha : Antitone h := by
    intro i j hij
    by_cases hi : i < K
    · simpa [h, hi] using htop j
    · have hj : ¬ j < K := by omega
      have hi' := habove (not_lt.mp hi)
      obtain ⟨h1, h2⟩ := hlog hi'
      simp only [h, if_neg hi, if_neg hj]
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
        (g_anti (by linarith) (by exact_mod_cast hij) (by linarith) (by linarith)) hc0)
  have hnonneg (k : ℕ) : 0 ≤ h k := by
    dsimp [h]
    split_ifs with hk'
    · exact log2_pos.le
    · obtain ⟨h1, h2⟩ := hlog (habove (not_lt.mp hk'))
      exact le_min log2_pos.le (mul_nonneg hc0 (g_nonneg (by linarith) (by linarith)))
  have hT (k : ℕ) (_ : 1 ≤ k) (hkx : (k : ℝ) + 1 ≤ x) : T k ≤ k * h k := by
    by_cases h' : k < K
    · simpa [h, h'] using trivial_bound k
    · simp only [h, if_neg h', mul_min_of_nonneg _ _ (Nat.cast_nonneg k)]
      exact le_min (trivial_bound k) (hk k (habove (not_lt.mp h')) (by linarith))
  let D (k : ℕ) := log (↑(min k K) : ℝ) + c * (1 + 1 / u) *
    (phi (L 2 (↑(max k K))) - phi (L 2 K))
  have hD (k : ℕ) (hk' : 1 ≤ k) :
      h k * (log (↑(k + 1) : ℝ) - log k) ≤ D (k + 1) - D k := by
    have hd : 0 ≤ log (↑(k + 1) : ℝ) - log k := sub_nonneg.mpr
      (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k))
    by_cases h' : k < K
    · have hle : k + 1 ≤ K := by omega
      simp only [D, min_eq_left hle, min_eq_left h'.le, max_eq_right hle, max_eq_right h'.le,
        sub_self, mul_zero, add_zero]
      exact mul_le_of_le_one_left hd ((htop k).trans (by linarith [log_two_lt_d9]))
    · have hle : K ≤ k := not_lt.mp h'
      obtain ⟨h1, h2⟩ := hlog (habove hle)
      have hstep := mesh_step hu1 (habove hle) (by linarith : 1 ≤ log (k : ℝ))
        (by linarith : 1 ≤ L 2 (k : ℝ))
      have hstep' := mul_le_mul_of_nonneg_left hstep hc0
      have hle1 := hle.trans (Nat.le_succ k)
      have hle' : h k ≤ c * g k := by simp [h, h']
      simp only [D, min_eq_right hle, min_eq_right hle1, max_eq_left hle, max_eq_left hle1]
      have hmul := mul_le_mul_of_nonneg_right hle' hd
      push_cast at hmul ⊢
      nlinarith only [hmul, hstep']
  have hD1 : D 1 = 0 := by
    simp only [D, min_eq_left hK1, max_eq_right hK1, Nat.cast_one, log_one, sub_self, mul_zero, add_zero]
  let S := v + 1 + c * (v * w - v + 1)
  have hS (m : ℕ) (hm : (m : ℝ) + 1 ≤ x) : meshSum h m ≤ S := by
    have hs := sum_le_sum (s := range m) fun j _ => hD (j + 1) (by omega)
    change meshSum h m ≤ ∑ j ∈ range m, (D (j + 1 + 1) - D (j + 1)) at hs
    rw [sum_range_sub (fun j => D (j + 1)), hD1, sub_zero] at hs
    refine hs.trans ?_
    have hKlog : log (K : ℝ) ≤ v + 1 := by
      have hh := log_gap hu0 (show 0 < (K : ℝ) by linarith)
      rw [← hv] at hh
      by_contra! hh'
      linarith [mul_lt_mul_of_pos_left hh' hu0]
    have hmK : (↑(max (m + 1) K) : ℝ) ≤ x := by
      rw [Nat.cast_max]
      exact max_le (by push_cast; exact hm) (by rw [hx_exp]; linarith [add_one_le_exp u])
    have hmax : u ≤ (↑(max (m + 1) K) : ℝ) := habove (le_max_right _ _)
    have h2lo := (hlog hmax).2
    have h2hi : L 2 (↑(max (m + 1) K)) ≤ v := by
      rw [hv, hu]
      exact log_le_log (hv0.trans_le (hlog hmax).1) (log_le_log (by linarith) hmK)
    have hPhi := phi_mono (show 1 ≤ L 2 (↑(max (m + 1) K)) by linarith) h2hi
    have hPhiK : 0 ≤ phi (L 2 K) := by
      have hlo' := hw4.trans (hlog hlo).2
      have hpos : 0 < L 2 K := lt_of_lt_of_le (by norm_num) hlo'
      have hlog' := (le_log_iff_exp_le hpos).mpr (he.trans hlo')
      exact sub_nonneg.mpr (le_mul_of_one_le_right hpos.le hlog')
    have hPhiV : (1 + 1 / u) * phi v ≤ v * w - v + 1 := by
      have hmul : v * w ≤ v ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hwv hv0.le]
      have hdiv : phi v / u ≤ 1 := (div_le_one hu0).mpr (by unfold phi; rw [← hw]; linarith)
      unfold phi at hdiv ⊢
      rw [← hw] at hdiv ⊢
      linarith only [hdiv, show (1 + 1 / u) * (v * w - v) = v * w - v + (v * w - v) / u by ring]
    have hlogmin : log (↑(min (m + 1) K) : ℝ) ≤ v + 1 :=
      (log_le_log (by exact_mod_cast (show 0 < min (m + 1) K by omega))
        (by exact_mod_cast min_le_right (m + 1) K)).trans hKlog
    have hprod : c * (1 + 1 / u) * (phi (L 2 (↑(max (m + 1) K))) - phi (L 2 K)) ≤
        c * (v * w - v + 1) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hPhiV) hc0
      linarith
    exact add_le_add hlogmin hprod
  have hrec := recurrence hx hu hx40 hu0.le h ha hnonneg ((htop 0).trans (by linarith [log_two_lt_d9])) hT hS
  have hcap : v * w * u ≤ x := by
    calc v * w * u ≤ u * u * u := by gcongr <;> linarith
      _ ≤ x := by nlinarith only [hx3]
  have hslack : 10 + S + c ≤ c * v * w := by
    dsimp [S]
    nlinarith only [mul_nonneg (show 0 ≤ c - 1 by linarith) (show 0 ≤ v - 12 by linarith), hc]
  refine hrec.trans (rescale (Nat.cast_nonneg N) hx0 (by linarith) ?_)
  nlinarith only [mul_le_mul_of_nonneg_right hslack hx0.le, mul_le_mul_of_nonneg_left hcap hc0]

set_option maxHeartbeats 500000 in
/-- A uniform constant works at every admissible depth. -/
private theorem uniform : ∀ r : ℕ, 1 ≤ r → ∀ N : ℕ, (∀ i ≤ 2 * r, 1 ≤ L i (N : ℝ)) →
    T N ≤ 10 * (N / log N) * Q r N := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro N hN
    have h : 0 < log (N : ℝ) := zero_lt_one.trans_le (hN 1 (by omega))
    rw [Q_one, mul_assoc, div_mul_cancel₀ _ h.ne']
    exact (trivial_bound N).trans (by nlinarith [Nat.cast_nonneg N (α := ℝ), log_two_lt_d9])
  | succ r hr ih =>
    intro N hN
    rcases Nat.eq_or_lt_of_le hr with h | hr2
    · subst r
      exact case_two hN
    let x := log (N : ℝ)
    let u := log x
    let v := log u
    let w := log v
    have hx : 1 ≤ x := hN 1 (by omega)
    have hu : 1 ≤ u := hN 2 (by omega)
    have hv : 1 ≤ v := hN 3 (by omega)
    have hw : 1 ≤ w := hN 4 (by omega)
    have h5 : 1 ≤ log w := hN 5 (by omega)
    have h6 : 1 ≤ log (log w) := hN 6 (by omega)
    have hw4 := exp_exp_one.trans ((le_log_iff_exp_le (by linarith : 0 < w)).mp
      ((le_log_iff_exp_le (by linarith : 0 < log w)).mp h6))
    have hvalid (i : ℕ) (hi : i ≤ 2 * r) : 1 ≤ L i u := by
      change 1 ≤ log^[i] (log^[2] (N : ℝ))
      rw [← Function.iterate_add_apply]
      exact hN (i + 2) (by omega)
    let c := 10 * Q r x / w
    have hw0 : 0 < w := by linarith
    have hcw : c * w = 10 * Q r x := div_mul_cancel₀ _ hw0.ne'
    have hQ : w ≤ Q r x := by
      rcases Nat.eq_or_lt_of_le hr2 with h | h
      · rw [← h, Q_two]
        exact log_le_self (by linarith : 0 ≤ v)
      · rw [Q_pred h]
        exact le_mul_of_one_le_right hw0.le (Q_ge_one (fun i hi => hvalid i (by omega)))
    have hc : 10 ≤ c := (le_div_iff₀ hw0).mpr (by gcongr)
    have hk (k : ℕ) (hku : u ≤ k) (hkx : (k : ℝ) ≤ x) : T k ≤ k * (c * g k) := by
      have hki (i) (hi : i ≤ 2 * r) : 1 ≤ L i (k : ℝ) :=
        (hvalid i hi).trans (iter_mono i (fun j hj => zero_lt_one.trans_le (hvalid j (by omega))) hku)
      have hke : exp 1 ≤ L 2 (k : ℝ) := by
        have hh : w ≤ L 2 (k : ℝ) := iter_mono 2 (fun i hi => zero_lt_one.trans_le (hvalid i (by omega))) hku
        linarith [exp_one_lt_d9]
      have h3 : 0 < L 3 (k : ℝ) := zero_lt_one.trans_le (hki 3 (by omega))
      have hratio := (div_le_div_iff₀ h3 hw0).mp (Q_ratio hr2 hkx (fun i hi => hki i (by omega)) hke)
      have hQk : 10 * Q r (k : ℝ) ≤ c * L 3 (k : ℝ) := by
        apply le_of_mul_le_mul_right _ hw0
        calc 10 * Q r (k : ℝ) * w ≤ 10 * Q r x * L 3 (k : ℝ) := by nlinarith only [hratio]
          _ = c * L 3 (k : ℝ) * w := by rw [← hcw]; ring
      have hk1 : 0 < log (k : ℝ) := zero_lt_one.trans_le (hki 1 (by omega))
      calc T k ≤ 10 * (k / log k) * Q r k := ih k hki
        _ = (k / log k) * (10 * Q r k) := by ring
        _ ≤ (k / log k) * (c * L 3 k) := mul_le_mul_of_nonneg_left hQk (by positivity)
        _ = k * (c * g k) := by unfold g; ring
    rw [Q_shift hr2]
    change T N ≤ 10 * (N / x) * (v * Q r x)
    exact (step rfl rfl rfl rfl hx hu hv hw4 hc hk).trans_eq (by
      rw [show c * v * w = v * (c * w) by ring, hcw]
      ring)

end OMA.Helpers

/-- Minimize the explicit Bleicher–Erdős estimates over the available depths and the bound N. -/
noncomputable def OMA.answer (n : ℕ) : ℝ := by
  classical
  let depths := (Finset.Icc 1 n).filter (fun r => ∀ i ≤ 2 * r, 1 ≤ Real.log^[i] (n : ℝ))
  let bounds := depths.image (fun r =>
    1 / Real.log 2 * Real.log^[r] (n : ℝ) * n / Real.log n *
      ∏ i ∈ Finset.Icc 3 r, Real.log^[i] (n : ℝ))
  exact (insert (n : ℝ) bounds).min' (Finset.insert_nonempty _ _)

open OMA.Helpers in
private theorem answer_bound (n : ℕ) : (Erdos321.R n : ℝ) ≤ 10 * OMA.answer n := by
  classical
  have h : (Erdos321.R n : ℝ) / 10 ≤ OMA.answer n := by
    unfold OMA.answer
    apply le_min'
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · rw [div_le_iff₀ (by norm_num : 0 < (10 : ℝ))]
      nlinarith [show (Erdos321.R n : ℝ) ≤ n by exact_mod_cast R_le n, Nat.cast_nonneg n (α := ℝ)]
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
      have h := uniform r (mem_Icc.mp (mem_filter.mp hr).1).1 n (mem_filter.mp hr).2
      have h' := (le_div_iff₀ log2_pos).mpr h
      rw [div_le_iff₀ (by norm_num : 0 < (10 : ℝ))]
      convert h' using 1
      unfold Q L
      ring
  simpa [mul_comm] using (div_le_iff₀ (by norm_num : 0 < (10 : ℝ))).mp h

theorem OMA.solution : Erdos321.erdos_321.variants.isBigO.answer = OMA.answer →
    type_of% @Erdos321.erdos_321.variants.isBigO := by
  intro h
  rw [h]
  refine Asymptotics.IsBigO.of_bound 10 (Eventually.of_forall fun n => ?_)
  have hn := answer_bound n
  have hR : 0 ≤ (Erdos321.R n : ℝ) := by positivity
  have hA : 0 ≤ OMA.answer n := by linarith
  simpa only [Real.norm_of_nonneg hR, Real.norm_of_nonneg hA] using hn

end
