import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-!
# Common terminal counts for the two exceptional cores

Write the even binary exponent as 2^t u with u odd. Expanding an ordinary
prime p into the prime factors of p+1 leaves two and three as terminals.
Both exceptional cores leave precisely five threes to the binary seed,
and its required number of twos is the binary exponent minus seven.
Each ordinary prime can be visited at most once over the two seeds.

If the Fermat divisor at level t is prime, its own successor forces
additional divisors. Four explicit counts exclude every positive level
divisible by 5, 6, 8 or 11 from this prime case, including level 20.
A composite Fermat divisor instead splits off a prime 2 modulo 3 with
a coprime cofactor greater than one. Both remaining bounds concern
ordinary integers and additive functions of their prime factors.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H3_R2

/-- A completely additive count with three as the sole terminal of weight one. -/
theorem ternary_count_exists : ∃ w : ℕ → ℕ, w 2 = 0 ∧ w 3 = 1 ∧
    (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) ∧
    (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) := by
  let expand (p : ℕ) (smaller : ∀ j, j < p → ℕ) : ℕ :=
    if h : 3 < p then
      (((p+1)/2).primeFactorsList.attach.map (fun r => smaller r.val (by
        have := Nat.le_of_mem_primeFactorsList r.property
        omega))).sum
    else if p = 3 then 1 else 0
  let count (p : ℕ) : ℕ := Nat.strongRecOn p expand
  have rule (p : ℕ) : count p = expand p (fun j _ => count j) := Nat.strongRecOn_eq expand p
  let w (x : ℕ) := (x.primeFactorsList.map count).sum
  have pr {p : ℕ} (h : p.Prime) : w p = count p := by
    simp [w,Nat.primeFactorsList_prime h]
  have two : w 2 = 0 := by rw [pr Nat.prime_two,rule]; rfl
  have three : w 3 = 1 := by rw [pr Nat.prime_three,rule]; rfl
  have add (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : w (x*y) = w x + w y := by
    simpa [w] using ((Nat.perm_primeFactorsList_mul hx hy).map count).sum_eq
  refine ⟨w,two,three,add,fun p hp h => ?_⟩
  have := hp.eq_two_or_odd
  have he : p+1 = 2*((p+1)/2) := by omega
  conv_rhs => rw [he,add _ _ (by decide) (by omega),two,zero_add]
  rw [pr hp,rule]
  simp [expand,h,w,List.map_subtype]

theorem marked_signature {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5 ∨ n.factorization 3 = 7)
    (w g : ℕ → ℕ)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + g p) :
    w (2^(padicValNat 2 n)+1) + 7*w 2 +
        (if n.factorization 3 = 5 then g 61 + g 31 else g 547 + g 137 + g 23) =
      padicValNat 2 n*w 2 + 5*w 3 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, g p := by
  have one : w 1 = 0 := by have := mul 1 1 (by decide) (by decide); simp at this; omega
  have power (x : ℕ) (pos : x ≠ 0) (k : ℕ) : w (x^k) = k*w x := by
    induction k with
    | zero => simp [one]
    | succ k ih => rw [pow_succ,mul _ _ (pow_ne_zero _ pos) pos,ih,Nat.succ_mul]
  have prod (P : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ p ∈ P, f p ≠ 0) :
      w (∏ p ∈ P, f p) = ∑ p ∈ P, w (f p) := by
    induction P using Finset.induction_on with
    | empty => simp [one]
    | insert p P h ih =>
      have h' : ∀ q ∈ P, f q ≠ 0 := fun q hq => hf q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert h,Finset.sum_insert h,mul _ _ (hf p (Finset.mem_insert_self ..))
        (Finset.prod_ne_zero_iff.mpr h'),ih h']
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 h3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun h =>
      h3 ((hs r).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have mem3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0),hn.2.ne'⟩
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn mem3 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have hp : ∀ p ∈ P, p ≠ 0 := fun p h => (hP p h).1.ne_zero
  have hsp : ∀ p ∈ P, p+1 ≠ 0 := fun _ _ => by omega
  have eqn := congrArg w E
  rw [mul _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr hsp),
    mul _ _ (by positivity) (by positivity),
    mul _ _ (by positivity) (Finset.prod_ne_zero_iff.mpr hp),
    mul _ _ (by positivity) (by positivity),
    power 2 (by decide),power 3 (by decide),prod P _ hsp,prod P _ hp] at eqn
  have cancel : (∑ p ∈ P, w (p+1)) + (∑ p ∈ P, g p) = ∑ p ∈ P, w p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p h
    obtain ⟨pr,two⟩ := hP p h
    have t := (Finset.mem_filter.mp h).2
    simp only [Finset.mem_singleton] at t
    have := pr.two_le
    exact (step p pr (by omega)).symm
  have setEq : (n.primeFactors.erase 2).erase 3 = P := by
    ext x
    simp [P,Finset.mem_erase,and_comm]
  rw [setEq]
  rw [← cancel,Nat.succ_mul] at eqn
  rcases he with e | e <;> rw [e] at eqn ⊢
  · have a := step 61 (by norm_num) (by decide)
    have b := step 31 (by norm_num) (by decide)
    rw [show 61+1 = 2*31 by decide,mul _ _ (by decide) (by decide)] at a
    rw [show 31+1 = 2^5 by decide,power 2 (by decide)] at b
    rw [show 1+3^5 = 2^2*61 by decide,mul _ _ (by decide) (by decide),power 2 (by decide)] at eqn
    simp only [if_true]
    omega
  · have a := step 547 (by norm_num) (by decide)
    have b := step 137 (by norm_num) (by decide)
    have c := step 23 (by norm_num) (by decide)
    rw [show 547+1 = 2^2*137 by decide,mul _ _ (by decide) (by decide),power 2 (by decide)] at a
    rw [show 137+1 = (2*3)*23 by decide,mul _ _ (by decide) (by decide),mul 2 3 (by decide) (by decide)] at b
    rw [show 23+1 = 2^3*3 by decide,mul _ _ (by decide) (by decide),power 2 (by decide)] at c
    rw [show 1+3^7 = 2^2*547 by decide,mul _ _ (by decide) (by decide),power 2 (by decide)] at eqn
    simp only [show (7:ℕ) ≠ 5 by decide,if_false]
    omega

theorem signature {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5 ∨ n.factorization 3 = 7)
    (w : ℕ → ℕ) (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) :
    w (2^(padicValNat 2 n)+1) + 7*w 2 = padicValNat 2 n*w 2 + 5*w 3 := by
  simpa using marked_signature hn hs he w (fun _ => 0) mul (by simpa using step)

/-- The binary tree can use each ordinary prime once. Its expansion is
disjoint from the fixed chain for the exponent of three. -/
theorem ordinary_visits {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5 ∨ n.factorization 3 = 7) (r : ℕ)
    (w : ℕ → ℕ) (two : w 2 = 0) (three : w 3 = 0)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + (if r=p then 1 else 0)) :
    w (2^(padicValNat 2 n)+1) +
      (if r ∈ (if n.factorization 3 = 5 then ({61,31} : Finset ℕ) else {547,137,23})
        then 1 else 0) ≤ 1 := by
  have h := marked_signature hn hs he w (fun p => if r=p then 1 else 0) mul step
  simp [two,three] at h
  by_cases h5 : n.factorization 3 = 5 <;> simp [h5] at h ⊢ <;> split_ifs at * <;> omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zmod_ne_one)
-- The Lucas certificate for this prime is from the sibling exponent sieve by @adammcarter.
theorem prime_715827883 : Nat.Prime 715827883 := by
  refine lucas_primality 715827883 (5 : ZMod 715827883) ?_ (fun q hq hd => ?_)
  · rw [show 715827883 - 1 = 715827882 from by norm_num]
    reduce_mod_char
  · have e : 715827883 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 11 ^ 1, 31 ^ 1, 151 ^ 1, 331 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 2 = 357913941 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 357913941 = ((715827882 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 3 = 238609294 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 238609294 = ((151888732 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 7 = 102261126 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 102261126 = ((131416656 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 11 = 65075262 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 65075262 = ((423957234 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 31 = 23091222 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 23091222 = ((4096 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 151 = 4740582 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 4740582 = ((451339760 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 331 = 2162622 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 2162622 = ((446444286 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)


/-- Four odd exponents whose shifted powers contain too many terminal threes. -/
theorem small_obstructions (w : ℕ → ℕ) (two : w 2 = 0) (three : w 3 = 1)
    (mul : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (step : ∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) :
    w (2^31+1) = 7 ∧ w (2^21+1) = 6 ∧ w (2^51+1) = 12 ∧ w (2^23+1) = 6 := by
  have val5 : w 5 = 1 := by
    rw [step 5 (by norm_num) (by decide), show 5+1 = 2*3 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val59 : w 59 = 2 := by
    rw [step 59 (by norm_num) (by decide), show 59+1 = 2*2*3*5 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val7 : w 7 = 0 := by
    rw [step 7 (by norm_num) (by decide), show 7+1 = 2*2*2 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val23 : w 23 = 1 := by
    rw [step 23 (by norm_num) (by decide), show 23+1 = 2*2*2*3 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val79 : w 79 = 1 := by
    rw [step 79 (by norm_num) (by decide), show 79+1 = 2*2*2*2*5 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val157 : w 157 = 1 := by
    rw [step 157 (by norm_num) (by decide), show 157+1 = 2*79 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val43331 : w 43331 = 3 := by
    rw [step 43331 (by norm_num) (by decide), show 43331+1 = 2*2*3*23*157 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val3033169 : w 3033169 = 4 := by
    rw [step 3033169 (by norm_num) (by decide), show 3033169+1 = 2*5*7*43331 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val715827883 : w 715827883 = 6 := by
    rw [step 715827883 prime_715827883 (by decide), show 715827883+1 = 2*2*59*3033169 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val11 : w 11 = 1 := by
    rw [step 11 (by norm_num) (by decide), show 11+1 = 2*2*3 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val43 : w 43 = 1 := by
    rw [step 43 (by norm_num) (by decide), show 43+1 = 2*2*11 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val17 : w 17 = 2 := by
    rw [step 17 (by norm_num) (by decide), show 17+1 = 2*3*3 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val271 : w 271 = 2 := by
    rw [step 271 (by norm_num) (by decide), show 271+1 = 2*2*2*2*17 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val5419 : w 5419 = 3 := by
    rw [step 5419 (by norm_num) (by decide), show 5419+1 = 2*2*5*271 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val307 : w 307 = 1 := by
    rw [step 307 (by norm_num) (by decide), show 307+1 = 2*2*7*11 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val13 : w 13 = 0 := by
    rw [step 13 (by norm_num) (by decide), show 13+1 = 2*7 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val1429 : w 1429 = 2 := by
    rw [step 1429 (by norm_num) (by decide), show 1429+1 = 2*5*11*13 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val2857 : w 2857 = 2 := by
    rw [step 2857 (by norm_num) (by decide), show 2857+1 = 2*1429 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val109 : w 109 = 2 := by
    rw [step 109 (by norm_num) (by decide), show 109+1 = 2*5*11 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val653 : w 653 = 3 := by
    rw [step 653 (by norm_num) (by decide), show 653+1 = 2*3*109 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val6529 : w 6529 = 4 := by
    rw [step 6529 (by norm_num) (by decide), show 6529+1 = 2*5*653 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val83 : w 83 = 1 := by
    rw [step 83 (by norm_num) (by decide), show 83+1 = 2*2*3*7 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val331 : w 331 = 1 := by
    rw [step 331 (by norm_num) (by decide), show 331+1 = 2*2*83 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val43691 : w 43691 = 3 := by
    rw [step 43691 (by norm_num) (by decide), show 43691+1 = 2*2*3*11*331 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  have val2796203 : w 2796203 = 5 := by
    rw [step 2796203 (by norm_num) (by decide), show 2796203+1 = 2*2*3*43*5419 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 2^31+1 = 3*715827883 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  · rw [show 2^21+1 = 3*3*43*5419 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  · rw [show 2^51+1 = 3*3*307*2857*6529*43691 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega
  · rw [show 2^23+1 = 3*2796203 by decide]
    repeat rw [mul _ _ (by decide) (by decide)]
    omega

/-- For a prime Fermat factor F_t, every odd d dividing 2^t-1 supplies
the ternary count of 2^d+1 through the successor of F_t. -/
theorem prime_level_sieve {t u : ℕ} (ht : 0 < t) (hu : Odd u)
    (prime : Nat.Prime (2^2^t+1))
    (sig : ∀ w : ℕ → ℕ,
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) →
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) →
      w (2^(2^t*u)+1) + 7*w 2 = (2^t*u)*w 2 + 5*w 3) :
    ¬ 5 ∣ t ∧ ¬ 6 ∣ t ∧ ¬ 8 ∣ t ∧ ¬ 11 ∣ t := by
  obtain ⟨w,two,three,mul,step⟩ := ternary_count_exists
  have mono {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) : w a ≤ w b := by
    obtain ⟨x,rfl⟩ := hab
    rw [mul _ _ (left_ne_zero_of_mul hb.ne') (right_ne_zero_of_mul hb.ne')]
    omega
  have budget := sig w mul step
  simp only [two,three,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add] at budget
  have root : 2^2^t+1 ∣ 2^(2^t*u)+1 := by
    rw [pow_mul]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2^2^t) 1
  have le := mono (by positivity) root
  have pos : 1 < 2^t := Nat.one_lt_pow ht.ne' (by decide)
  have big : 3 < 2^2^t+1 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ 2^t by omega)
    omega
  rw [step _ prime big] at le
  have split : 2^2^t+1+1 = 2*(2^(2^t-1)+1) := by
    have e : 2^t = (2^t-1)+1 := by omega
    calc
      2^2^t+1+1 = 2^((2^t-1)+1)+1+1 := congrArg (fun x : ℕ => 2^x+1+1) e
      _ = _ := by rw [pow_succ]; ring
  rw [split,mul _ _ (by decide) (by positivity),two,zero_add] at le
  have exclude {k d : ℕ} (res : 1 ≡ 2^k [MOD d]) (cost : 5 < w (2^d+1)) : ¬ k ∣ t := by
    rintro ⟨j,rfl⟩
    have modEq : 1 ≡ 2^(k*j) [MOD d] := by simpa only [one_pow,← pow_mul] using res.pow j
    obtain ⟨v,eqn⟩ := modEq.dvd'
    have evenPow : 2 ∣ 2^(k*j) := dvd_pow_self 2 ht.ne'
    have oddProd : Odd (d*v) := Nat.odd_iff.mpr (by omega)
    have div : 2^d+1 ∣ 2^(2^(k*j)-1)+1 := by
      rw [eqn,pow_mul]
      simpa only [one_pow] using (Nat.odd_mul.mp oddProd).2.nat_add_dvd_pow_add_pow (2^d) 1
    have := mono (by positivity) div
    omega
  obtain ⟨a,b,c,e⟩ := small_obstructions w two three mul step
  exact ⟨exclude (d:=31) (by decide) (by omega), exclude (d:=21) (by decide) (by omega),
    exclude (d:=51) (by decide) (by omega), exclude (d:=23) (by decide) (by omega)⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect prod_eq_two_mul exists_prime_mod3)

/-- A composite Fermat factor supplies a prime 2 mod 3 and a coprime
nontrivial cofactor, both independent of the unknown ordinary support. -/
theorem composite_factor {n t u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (ht : 0 < t) (hu : Odd u) (hm : padicValNat 2 n = 2^t*u)
    (hc : ¬Nat.Prime (2^2^t+1)) :
    ∃ q v : ℕ, q.Prime ∧ q % 3 = 2 ∧ 1 < v ∧ q.Coprime v ∧ 2^2^t+1 = q*v := by
  obtain ⟨k,hk⟩ := dvd_pow_self 2 ht.ne'
  have res : (2^2^t+1)%3 = 2 := by
    have modEq : (2:ℕ)^(2^t) ≡ 1 [MOD 3] := by
      rw [hk,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
    exact modEq.add_right 1
  obtain ⟨q,hq,div,h3⟩ := exists_prime_mod3 _ res
  obtain ⟨v,hv⟩ := div
  have evenF : 2 ∣ 2^(2^t) := dvd_pow_self 2 (by positivity)
  have oddF : Odd (2^2^t+1) := Nat.odd_iff.mpr (by omega)
  have root : 2^2^t+1 ∣ 2^(padicValNat 2 n)+1 := by
    rw [hm,pow_mul]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2^2^t) 1
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have dprod := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  rw [prod_eq_two_mul hn,Nat.factorization_def n Nat.prime_two,add_comm 1] at dprod
  have dn : 2^2^t+1 ∣ n := oddF.coprime_two_right.dvd_of_dvd_mul_left (root.trans dprod)
  have vpos : v ≠ 0 := by rintro rfl; simp at hv
  have vone : v ≠ 1 := by rintro rfl; rw [mul_one] at hv; exact hc (hv ▸ hq)
  refine ⟨q,v,hq,h3,by omega,hq.coprime_iff_not_dvd.mpr ?_,hv⟩
  intro bad
  have square : q^2 ∣ n := by
    apply dvd_trans _ dn
    rw [hv,pow_two]
    exact mul_dvd_mul (dvd_refl q) bad
  have qo := (Nat.odd_mul.mp (hv ▸ oddF)).1
  have q2 : q ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) qo
  have := (hs q).mp ⟨hq,q2,square⟩
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ t u : ℕ, 0 < t → Odd u →
    let m := 2^t*u
    Nat.Prime (2^2^t+1) → (¬5 ∣ t ∧ ¬6 ∣ t ∧ ¬8 ∣ t ∧ ¬11 ∣ t) →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ), m % (2*d) ≠ d) →
    (∀ w : ℕ → ℕ,
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) →
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) →
      w (2^m+1) + 7*w 2 = m*w 2 + 5*w 3) →
    (∃ C ∈ ({({61,31} : Finset ℕ), {547,137,23}} : Finset (Finset ℕ)),
      ∀ (r : ℕ) (w : ℕ → ℕ), w 2 = 0 → w 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) →
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + (if r=p then 1 else 0)) →
      w (2^m+1) + (if r ∈ C then 1 else 0) ≤ 1) → m ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ t u : ℕ, 0 < t → Odd u →
    let m := 2^t*u
    (∃ q v : ℕ, q.Prime ∧ q % 3 = 2 ∧ 1 < v ∧ q.Coprime v ∧ 2^2^t+1 = q*v) →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ), m % (2*d) ≠ d) →
    (∀ w : ℕ → ℕ,
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) →
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1)) →
      w (2^m+1) + 7*w 2 = m*w 2 + 5*w 3) →
    (∃ C ∈ ({({61,31} : Finset ℕ), {547,137,23}} : Finset (Finset ℕ)),
      ∀ (r : ℕ) (w : ℕ → ℕ), w 2 = 0 → w 3 = 0 →
      (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) →
      (∀ p : ℕ, p.Prime → 3 < p → w p = w (p+1) + (if r=p then 1 else 0)) →
      w (2^m+1) + (if r ∈ C then 1 else 0) ≤ 1) → m ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,fun n hn hs he sieve evenM => ?_⟩
  by_cases zero : padicValNat 2 n = 0
  · simp [zero]
  obtain ⟨t,u,hu,hm⟩ := Nat.exists_eq_two_pow_mul_odd zero
  have ht : 0 < t := by
    by_contra! hz
    have z : t = 0 := by omega
    rw [hm,z,pow_zero,one_mul,Nat.odd_iff.mp hu] at evenM
    contradiction
  have sig := signature hn hs he
  rw [hm] at sig sieve ⊢
  let C : Finset ℕ := if n.factorization 3 = 5 then {61,31} else {547,137,23}
  have memC : C ∈ ({({61,31} : Finset ℕ), {547,137,23}} : Finset (Finset ℕ)) := by
    unfold C
    split <;> simp
  have vis := ordinary_visits hn hs he
  rw [hm] at vis
  by_cases prime : Nat.Prime (2^2^t+1)
  · exact (hA t u ht hu prime (prime_level_sieve ht hu prime sig) sieve sig ⟨C,memC,vis⟩).trans
      (le_max_left _ _)
  · exact (hB t u ht hu (composite_factor hn hs ht hu hm prime) sieve sig ⟨C,memC,vis⟩).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H3_R2
