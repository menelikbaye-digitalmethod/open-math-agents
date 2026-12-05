import OMAStatements.S_oeis_a135833

open Finset Function Filter
namespace A135833

/-- The prime two has height one. Each odd prime inherits the height of its predecessor. -/
def primeHeight (p : ℕ) : ℕ :=
  if _h : p ≤ 2 then 1 else
    ((p-1).primeFactorsList.attach.map fun q => primeHeight q.1).sum
termination_by p
decreasing_by
  have hq := Nat.le_of_mem_primeFactorsList q.2
  omega

def height (m : ℕ) := (m.primeFactorsList.map primeHeight).sum

lemma height_prime {p : ℕ} (hp : p.Prime) : height p = primeHeight p := by
  simp [height, Nat.primeFactorsList_prime hp]

lemma height_two : height 2 = 1 := by
  rw [height_prime Nat.prime_two, primeHeight]
  simp

lemma height_prime_pred {p : ℕ} (hp : p.Prime) (h : 2 < p) : height p = height (p-1) := by
  rw [height_prime hp, primeHeight, dif_neg (by omega)]
  simp [height]

lemma height_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    height (a*b) = height a + height b := by
  simpa [height] using ((Nat.perm_primeFactorsList_mul ha hb).map primeHeight).sum_eq

lemma height_one : height 1 = 0 := by simp [height]

/-- For a positive input, a totient step decreases the height by one precisely when the input is even. -/
lemma height_phi (m : ℕ) (hm : m ≠ 0) :
    height m = height m.totient + (if Even m then 1 else 0) := by
  induction m using induction_on_primes with
  | zero => contradiction
  | one => simp
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := right_ne_zero_of_mul hm
    have hf : a.totient ≠ 0 := Nat.totient_eq_zero.not.mpr ha
    specialize ih ha
    rw [height_mul hp.ne_zero ha]
    rcases eq_or_ne p 2 with rfl | hn
    · rw [height_two, if_pos (even_two.mul_right a)]
      rcases Nat.even_or_odd a with he | ho
      · rw [Nat.totient_two_mul_of_even he, height_mul (by decide) hf, height_two]
        simp [he] at ih
        omega
      · rw [Nat.totient_two_mul_of_odd ho]
        simp [Nat.not_even_iff_odd.mpr ho] at ih
        omega
    · have he := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hn)
      simp only [Nat.even_mul, he, false_or]
      by_cases hd : p ∣ a
      · rw [Nat.totient_mul_of_prime_of_dvd hp hd, height_mul hp.ne_zero hf]
        omega
      · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, height_mul (by have := hp.two_le; omega) hf,
            height_prime_pred hp (by have := hp.two_le; omega)]
        omega

lemma height_even_iter {n m : ℕ} (hm : Even m) (h : Nat.totient^[n] m = 2) :
    height m = n+1 := by
  induction n generalizing m with
  | zero => simpa using (show height m = 1 from (by simpa using h : m = 2) ▸ height_two)
  | succ n ih =>
    rw [iterate_succ_apply] at h
    have hn : 2 < m := by
      by_contra! hl
      interval_cases m <;> simp [iterate_fixed Nat.totient_one, iterate_fixed Nat.totient_zero] at h
    rw [height_phi m (by omega), if_pos hm, ih (Nat.totient_even hn) h]

lemma height_section {n p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (h : Nat.totient^[n] p = 2) :
    height p = n := by
  cases n with
  | zero => simp_all
  | succ n =>
    rw [iterate_succ_apply] at h
    rw [height_prime_pred hp hp2, ← Nat.totient_prime hp, height_even_iter (Nat.totient_even hp2) h]

abbrev rate : ℚ := 51/100

/-- This multiplicative weight rewards long totient chains. The denominator makes the weight of
a small odd prime much smaller than the weight of its predecessor. -/
def weight (m : ℕ) : ℚ := (2 ^ 1024 * rate) ^ height m / (m : ℚ) ^ 1024

lemma weight_nonneg (m : ℕ) : 0 ≤ weight m := by unfold weight rate; positivity
lemma weight_one : weight 1 = 1 := by simp [weight, height_one]
lemma weight_two : weight 2 = rate := by simp [weight, height_two]
lemma weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : weight (a*b) = weight a * weight b := by
  simp only [weight, height_mul ha hb, pow_add, Nat.cast_mul, mul_pow, mul_div_mul_comm]

lemma weight_two_pow (k : ℕ) : weight (2^k) = rate^k := by
  induction k with
  | zero => simp [weight_one]
  | succ k ih => rw [pow_succ, weight_mul (by positivity) (by decide), ih, weight_two, pow_succ]

lemma weight_prime_step {m : ℕ} (hm : 1 < m) (hp : (m+1).Prime) :
    weight (m+1) = ((m:ℚ)/(m+1))^1024 * weight m := by
  have hh := height_prime_pred hp (by omega)
  simp only [Nat.add_sub_cancel] at hh
  simp only [weight, hh, Nat.cast_add_one, div_pow]
  have h : (m:ℚ) ≠ 0 := by positivity
  field_simp

lemma weight_step_le {m : ℕ} (hm : 1 < m) (hp : (m+1).Prime) : weight (m+1) ≤ weight m := by
  rw [weight_prime_step hm hp]
  apply mul_le_of_le_one_left (weight_nonneg _)
  apply pow_le_one₀ (by positivity)
  exact (div_le_one (by positivity)).mpr (by linarith)

lemma sum_le_of_cover {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : α → ℚ) (g : β → α) (v : β → ℚ) (hv : ∀ b ∈ t, 0 ≤ v b)
    (h : ∀ a ∈ s, ∃ b ∈ t, g b = a ∧ f a ≤ v b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, v b := by
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, if g b = a then v b else 0 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨b, hb, he, hl⟩ := h a ha
      apply hl.trans
      simpa only [he, if_true] using single_le_sum
        (f := fun i => if g i = a then v i else 0)
        (fun i hi => by split <;> simp_all) hb
    _ = ∑ b ∈ t, if g b ∈ s then v b else 0 := by rw [sum_comm]; simp
    _ ≤ _ := sum_le_sum fun b hb => by split <;> simp_all

def oddsUpTo (N : ℕ) := (range (N+1)).filter (fun m => m % 2 = 1)
def oddPrimesUpTo (N : ℕ) := (Nat.primesLE N).filter (2 < ·)

lemma mem_oddsUpTo {m N : ℕ} : m ∈ oddsUpTo N ↔ m ≤ N ∧ Odd m := by
  simp [oddsUpTo, Nat.odd_iff]
lemma mem_oddPrimesUpTo {p N : ℕ} : p ∈ oddPrimesUpTo N ↔ p ≤ N ∧ p.Prime ∧ 2 < p := by
  simp [oddPrimesUpTo, Nat.mem_primesLE, and_assoc]

/-- Factor off the least prime divisor of each odd integer greater than one. -/
lemma odd_sum_erase_one_le (N : ℕ) : ∑ m ∈ (oddsUpTo N).erase 1, weight m ≤
    (∑ p ∈ oddPrimesUpTo N, weight p) * (∑ m ∈ oddsUpTo N, weight m) := by
  rw [sum_mul_sum]
  rw [← sum_product']
  apply sum_le_of_cover _ _ weight (fun (z : ℕ × ℕ) => z.1*z.2) _
      (fun b _ => mul_nonneg (weight_nonneg _) (weight_nonneg _))
  intro m hm
  obtain ⟨h1, hm⟩ := mem_erase.mp hm
  obtain ⟨hl, ho⟩ := mem_oddsUpTo.mp hm
  have h0 : m ≠ 0 := by rintro rfl; simp at ho
  have hp := Nat.minFac_prime h1
  obtain ⟨k, hk⟩ := Nat.minFac_dvd m
  obtain ⟨ho1, ho2⟩ := Nat.odd_mul.mp (hk ▸ ho : Odd (m.minFac*k))
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; contradiction
  have hp2 : 2 < m.minFac := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho1
    omega
  refine ⟨⟨m.minFac, k⟩, mem_product.mpr ⟨mem_oddPrimesUpTo.mpr ⟨(Nat.minFac_le (by omega)).trans hl, hp, hp2⟩,
    mem_oddsUpTo.mpr ⟨?_, ho2⟩⟩, hk.symm, ?_⟩
  · have : k ≤ m.minFac*k := Nat.le_mul_of_pos_left _ hp.pos
    omega
  · conv_lhs => rw [hk, weight_mul hp.ne_zero hk0]

lemma sum_multiples_three_le (N : ℕ) : ∑ m ∈ (oddsUpTo N).filter (3 ∣ ·), weight m ≤
    weight 3 * (∑ m ∈ oddsUpTo N, weight m) := by
  rw [mul_sum]
  apply sum_le_of_cover _ _ weight (3*·) _ (fun i _ => mul_nonneg (weight_nonneg _) (weight_nonneg _))
  intro m hm
  obtain ⟨hm, k, rfl⟩ := mem_filter.mp hm
  obtain ⟨hl, ho⟩ := mem_oddsUpTo.mp hm
  have ho2 := (Nat.odd_mul.mp ho).2
  have hk : k ≠ 0 := by rintro rfl; simp at ho2
  refine ⟨k, mem_oddsUpTo.mpr ⟨by omega, ho2⟩, rfl, (weight_mul (by decide) hk).le⟩

def candidate (m j : ℕ) := 2^(j+1)*m+1

def candidateWeight (m j : ℕ) : ℚ := if (candidate m j).Prime then weight (candidate m j) else 0

lemma candidateWeight_nonneg (m j : ℕ) : 0 ≤ candidateWeight m j := by unfold candidateWeight; split <;> simp [weight_nonneg]

lemma candidateWeight_le {m : ℕ} (hm : 0 < m) (j : ℕ) : candidateWeight m j ≤ rate^(j+1)*weight m := by
  unfold candidateWeight candidate
  split
  next hp =>
    have h₁ : 1 < 2^(j+1)*m := by rw [pow_succ]; have := Nat.two_pow_pos j; nlinarith
    simpa only [weight_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hm.ne', weight_two_pow] using weight_step_le h₁ hp
  next => exact mul_nonneg (by positivity) (weight_nonneg _)

lemma geom_sum_bound {x : ℚ} (hx : 0 ≤ x) (hl : x < 1) (N : ℕ) :
    ∑ j ∈ range N, x^j ≤ 1/(1-x) := by
  rw [le_div_iff₀ (by linarith)]
  have hh := geom_sum_mul x N
  have hn := pow_nonneg hx N
  linarith

lemma sum_candidates_le {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∑ j ∈ range N, candidateWeight m j ≤ 11/10*weight m := by
  calc
    _ ≤ ∑ j ∈ range N, rate^j * (rate*weight m) := sum_le_sum fun j _ => by simpa [pow_succ, mul_assoc] using candidateWeight_le hm j
    _ = (∑ j ∈ range N, rate^j) * (rate*weight m) := (sum_mul ..).symm
    _ ≤ (1/(1-rate)) * (rate*weight m) := mul_le_mul_of_nonneg_right (geom_sum_bound (x := rate) (by norm_num [rate]) (by norm_num [rate]) _) (mul_nonneg (by norm_num [rate]) (weight_nonneg _))
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num [rate]) (weight_nonneg _)

lemma adjacent_prime_exclusion {x : ℕ} (hx : 2 < x) (h3 : ¬3 ∣ x) (hp : (x+1).Prime) :
    ¬(2*x+1).Prime := by
  intro hq
  have h1 : ¬3 ∣ x+1 := by rw [Nat.dvd_prime hp]; omega
  have h2 : ¬3 ∣ 2*x+1 := by rw [Nat.dvd_prime hq]; omega
  have hh := Nat.mod_add_div x 3
  by_cases h : x % 3 = 1
  · exact h2 ⟨2*(x/3)+1, by omega⟩
  · exact h1 ⟨x/3+1, by omega⟩

/-- For an odd part coprime to three and greater than one, at most one exponent in each
pair can give a prime. Its weight is bounded using the smaller exponent. -/
lemma pair_weight_le {m : ℕ} (hm : 1 < m) (h3 : ¬3 ∣ m) (k : ℕ) :
    candidateWeight m (2*k) + candidateWeight m (2*k+1) ≤ (rate^2)^k * (rate*weight m) := by
  have hnext : candidate m (2*k+1) = 2*(2^(2*k+1)*m)+1 := by
    unfold candidate
    rw [pow_succ 2 (2*k+1)]
    ring
  have hx : 2 < 2^(2*k+1)*m := by
    rw [pow_succ]
    have := Nat.two_pow_pos (2*k)
    nlinarith
  have hd : ¬3 ∣ 2^(2*k+1)*m := by
    rw [Nat.Prime.dvd_mul Nat.prime_three]
    exact not_or.mpr ⟨fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h), h3⟩
  have hpow : rate^(2*k+1)*weight m = (rate^2)^k*(rate*weight m) := by rw [pow_succ, pow_mul]; ring
  by_cases hp : (candidate m (2*k)).Prime
  · have hq : ¬(candidate m (2*k+1)).Prime := hnext ▸ adjacent_prime_exclusion hx hd hp
    rw [show candidateWeight m (2*k+1) = 0 by simp [candidateWeight, hq], add_zero, ← hpow]
    exact candidateWeight_le (by omega) _
  · rw [show candidateWeight m (2*k) = 0 by simp [candidateWeight, hp], zero_add, ← hpow]
    apply (candidateWeight_le (by omega) _).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num [rate]) (by norm_num [rate])
        (by omega)) (weight_nonneg _)

lemma sum_candidates_regular {m : ℕ} (hm : 1 < m) (h3 : ¬3 ∣ m) (N : ℕ) :
    ∑ j ∈ range N, candidateWeight m j ≤ 7/10*weight m := by
  have hpair (k : ℕ) : ∑ j ∈ range (2*k), candidateWeight m j ≤
      ∑ j ∈ range k, (rate^2)^j*(rate*weight m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ]
      linarith [pair_weight_le hm h3 k]
  calc
    _ ≤ ∑ j ∈ range (2*N), candidateWeight m j := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun j _ _ => candidateWeight_nonneg _ _)
    _ ≤ _ := hpair N
    _ = (∑ j ∈ range N, (rate^2)^j)*(rate*weight m) := (sum_mul ..).symm
    _ ≤ (1/(1-rate^2))*(rate*weight m) := mul_le_mul_of_nonneg_right
      (geom_sum_bound (x := rate^2) (by norm_num [rate]) (by norm_num [rate]) _)
      (mul_nonneg (by norm_num [rate]) (weight_nonneg _))
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num [rate]) (weight_nonneg _)

lemma weight_small_prime {m : ℕ} (hm : 1 < m) (hl : m ≤ 128) (hp : (m+1).Prime) :
    weight (m+1) ≤ 1/1000 * weight m := by
  rw [weight_prime_step hm hp]
  apply mul_le_mul_of_nonneg_right _ (weight_nonneg _)
  calc
    _ ≤ ((128:ℚ)/129)^1024 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h : (m:ℚ) ≤ 128 := by exact_mod_cast hl
      linarith
    _ ≤ _ := by decide +kernel

lemma weight_three : weight 3 ≤ 1/1000 := by
  have h := weight_small_prime (m := 2) (by decide) (by decide) (by decide)
  rw [weight_two] at h
  norm_num [rate] at h ⊢
  linarith

/-- The first seven exponents are controlled by the small-prime penalty. The remaining
exponents form a geometric tail. -/
lemma sum_candidates_one (N : ℕ) : ∑ j ∈ range N, candidateWeight 1 j ≤ 12/1000 := by
  have hs (j : ℕ) (hj : j < 7) : candidateWeight 1 j ≤ rate^j * (rate/1000) := by
    unfold candidateWeight candidate
    simp only [mul_one]
    split
    next hp =>
      have h₂ : 1 < 2^(j+1) := one_lt_pow₀ (by decide) (by omega)
      have hl : 2^(j+1) ≤ 2^7 := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := weight_small_prime h₂ hl hp
      rw [weight_two_pow, pow_succ rate] at hh
      linarith
    next => positivity
  calc
    _ ≤ ∑ j ∈ range (7+N), candidateWeight 1 j := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun j _ _ => candidateWeight_nonneg _ _)
    _ = (∑ j ∈ range 7, candidateWeight 1 j) + ∑ j ∈ range N, candidateWeight 1 (7+j) := sum_range_add _ _ _
    _ ≤ (∑ j ∈ range 7, rate^j*(rate/1000)) + ∑ j ∈ range N, rate^j * rate^8 := by
      apply add_le_add (sum_le_sum fun j hj => hs j (mem_range.mp hj))
      apply sum_le_sum
      intro j _
      have h := candidateWeight_le (m := 1) (by decide) (7+j)
      simpa [weight_one, show 7+j+1 = j+8 by omega, pow_add] using h
    _ = (∑ j ∈ range 7, rate^j)*(rate/1000) + (∑ j ∈ range N, rate^j)*rate^8 := by rw [sum_mul, sum_mul]
    _ ≤ (1/(1-rate))*(rate/1000) + (1/(1-rate))*rate^8 := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_right (geom_sum_bound (x := rate) (by norm_num [rate]) (by norm_num [rate]) _) <;> positivity
    _ ≤ _ := by norm_num [rate]

lemma row_bound {m : ℕ} (ho : Odd m) (N : ℕ) :
    ∑ j ∈ range N, candidateWeight m j ≤ (if m = 1 then 12/1000 else 0) +
      (if m ≠ 1 then 7/10*weight m else 0) + (if 3 ∣ m then 11/10*weight m else 0) := by
  have hm : 0 < m := by obtain ⟨k,h⟩ := ho; omega
  by_cases h : m = 1
  · subst m
    simpa using sum_candidates_one N
  by_cases h3 : 3 ∣ m
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, h3, zero_add]
    exact (sum_candidates_le hm N).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (weight_nonneg _)))
  · simpa [h, h3] using sum_candidates_regular (by omega) h3 N

lemma sum_primes_step (N : ℕ) : ∑ p ∈ oddPrimesUpTo (N+1), weight p ≤ ∑ m ∈ oddsUpTo N, ∑ j ∈ range N, candidateWeight m j := by
  rw [← sum_product']
  apply sum_le_of_cover _ _ weight (fun (z : ℕ × ℕ) => candidate z.1 z.2) _ (fun b _ => candidateWeight_nonneg _ _)
  intro p hp
  obtain ⟨hl, hp, h2⟩ := mem_oddPrimesUpTo.mp hp
  obtain ⟨a,m,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (n := p-1) (by omega)
  obtain _ | j := a
  · simp only [pow_zero, one_mul] at he
    have hh := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have := Nat.odd_iff.mp ho
    omega
  have hm : 0 < m := by obtain ⟨k,h⟩ := ho; omega
  have hpos := Nat.two_pow_pos (j+1)
  have hle := Nat.le_mul_of_pos_right (2^(j+1)) hm
  have hj := (j+1).lt_two_pow_self
  have hf : candidate m j = p := by unfold candidate; omega
  refine ⟨(m,j), mem_product.mpr ⟨mem_oddsUpTo.mpr ⟨?_,ho⟩, mem_range.mpr (by omega)⟩,
    hf, by simp [candidateWeight, hf, hp]⟩
  have := Nat.le_mul_of_pos_left m hpos
  omega

/-- Induct on the cutoff. Regular odd parts contribute at most seven tenths of their weight.
Multiples of three contribute little because their weights contain the factor from three. -/
lemma sum_prime_weights_le (N : ℕ) : (∑ p ∈ oddPrimesUpTo N, weight p) ≤ 1/16 := by
  induction N with
  | zero => simp [oddPrimesUpTo]
  | succ N ih =>
    have he := odd_sum_erase_one_le N
    have htot : ∑ m ∈ oddsUpTo N, weight m ≤ (∑ m ∈ (oddsUpTo N).erase 1, weight m) + 1 := by
      by_cases h : 1 ∈ oddsUpTo N
      · rw [← weight_one, sum_erase_add _ _ h]
      · rw [erase_eq_of_notMem h]; linarith
    have hnn : 0 ≤ ∑ m ∈ oddsUpTo N, weight m := sum_nonneg fun i _ => weight_nonneg i
    have hOddBound := he.trans (mul_le_mul_of_nonneg_right ih hnn)
    have htotal : ∑ m ∈ oddsUpTo N, weight m ≤ 16/15 := by linarith
    have herase : ∑ m ∈ (oddsUpTo N).erase 1, weight m ≤ 1/15 := by linarith
    have hthree := (sum_multiples_three_le N).trans (mul_le_mul_of_nonneg_right weight_three hnn)
    apply (sum_primes_step N).trans
    apply (sum_le_sum fun m hm => row_bound (mem_oddsUpTo.mp hm).2 N).trans
    simp only [sum_add_distrib]
    rw [← sum_filter, ← sum_filter, ← sum_filter]
    rw [filter_ne', ← mul_sum, ← mul_sum]
    have hone : (∑ m ∈ (oddsUpTo N).filter (· = 1), (12/1000 : ℚ)) ≤ 12/1000 := by
      rw [sum_filter]
      simp only [sum_ite_eq']
      split <;> norm_num
    linarith

open OMA.S_oeis_a135833

lemma section_weight_lower {n p : ℕ} (hp : p.Prime) (h₂ : 2 < p) (hu : p < 2^(n+1))
    (hs : Nat.totient^[n] p = 2) : rate^n/2^1024 ≤ weight p := by
  rw [weight, height_section hp h₂ hs]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hh : (p:ℚ) ≤ 2^n*2 := by exact_mod_cast (pow_succ 2 n ▸ hu.le : p ≤ 2^n*2)
  calc
    _ ≤ rate^n * ((2:ℚ)^n*2)^1024 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, pow_right_comm (2:ℚ) n 1024, ← mul_assoc, mul_comm (rate^n)]

/-- Summing the lower bound on each Section I prime gives exponential growth strictly below two. -/
lemma numerator {n : ℕ} (hn : 1 ≤ n) : (a n : ℝ) * (51/100 : ℝ)^n ≤ 2^1024 := by
  let s := (Ioo (2^n) (2^(n+1))).filter (fun p => Nat.Prime p ∧ Nat.totient^[n] p = 2)
  have h₂ : 2 ≤ 2^n := (Nat.pow_le_pow_right (by decide : 0 < 2) hn : 2^1 ≤ 2^n)
  have hh : (s.card : ℚ) * (rate^n/2^1024) ≤ 1/16 := calc
    _ = ∑ p ∈ s, rate^n/2^1024 := by simp
    _ ≤ ∑ p ∈ s, weight p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpI, hpr, hi⟩ := mem_filter.mp hp
      obtain ⟨hl, hu⟩ := mem_Ioo.mp hpI
      exact section_weight_lower hpr (by omega) hu hi
    _ ≤ ∑ p ∈ oddPrimesUpTo (2^(n+1)), weight p := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => weight_nonneg i)
      intro p hp
      obtain ⟨hpI, hpr, _⟩ := mem_filter.mp hp
      obtain ⟨hl, hu⟩ := mem_Ioo.mp hpI
      exact mem_oddPrimesUpTo.mpr ⟨hu.le, hpr, by omega⟩
    _ ≤ _ := sum_prime_weights_le _
  change (a n : ℚ) * (rate^n/2^1024) ≤ 1/16 at hh
  rw [← mul_div_assoc] at hh
  have hh' : (a n : ℚ)*rate^n ≤ 2^1024 := (div_le_one (by positivity)).mp (hh.trans (by norm_num))
  simpa only [rate, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh'

def block (k : ℕ) := (Ioc k (2*k)).filter Nat.Prime

lemma prod_restrict {s t : Finset ℕ} (hst : t ⊆ s) (f : ℕ → ℕ) :
    ∏ i ∈ s, (if i ∈ t then f i else 1) = ∏ i ∈ t, f i := by
  rw [← prod_filter]
  congr 1
  ext i
  simp only [mem_filter]
  exact and_iff_right_of_imp (fun h => hst h)

/-- Bound the prime factors of the central binomial coefficient in three groups. The small
prime powers are bounded individually, the middle primes by a primorial, and the primes in
the dyadic block by its upper endpoint. -/
lemma binom_bound {k : ℕ} (hk : 2 < k) : k.centralBinom ≤
    (2*k)^(2*k).sqrt * 4^(2*k/3) * (2*k)^(block k).card := by
  let S := range (2*k+1)
  let L := Icc 1 (2*k).sqrt
  let M := Nat.primesLE (2*k/3)
  let H := block k
  let F := fun p : ℕ => if p ∈ L then 2*k else 1
  let G := fun p : ℕ => if p ∈ M then p else 1
  let J := fun p : ℕ => if p ∈ H then 2*k else 1
  have hl : L ⊆ S := by
    intro p hp
    have h := (mem_Icc.mp hp).2.trans (Nat.sqrt_le_self _)
    exact mem_range.mpr (by omega)
  have hm : M ⊆ S := by
    intro p hp
    have h := (Nat.mem_primesLE.mp hp).1
    exact mem_range.mpr (by omega)
  have hj : H ⊆ S := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
    exact mem_range.mpr (by omega)
  have point (p : ℕ) (hps : p ∈ S) :
      p^(k.centralBinom.factorization p) ≤ F p * G p * J p := by
    have hpp : p ≤ 2*k := by have := mem_range.mp hps; omega
    have hf : 0 < F p := by dsimp [F]; split <;> omega
    have hg : 0 < G p := by
      dsimp [G]; split
      next h => exact (Nat.mem_primesLE.mp h).2.pos
      next => decide
    have hJ : 0 < J p := by dsimp [J]; split <;> omega
    have hprod := Nat.le_mul_of_pos_right (F p * G p) hJ
    have hF := (Nat.le_mul_of_pos_right (F p) hg).trans hprod
    have hG := (Nat.le_mul_of_pos_left (G p) hf).trans hprod
    have hbig := Nat.le_mul_of_pos_left (J p) (Nat.mul_pos hf hg)
    have hone : 1 ≤ F p * G p * J p := Nat.mul_pos (Nat.mul_pos hf hg) hJ
    by_cases hp : p.Prime
    · have hcap : p^(k.centralBinom.factorization p) ≤ 2*k :=
        Nat.pow_factorization_choose_le (by omega)
      by_cases hs : p ≤ (2*k).sqrt
      · have hL : p ∈ L := mem_Icc.mpr ⟨hp.pos, hs⟩
        exact hcap.trans (by simpa [F, hL] using hF)
      by_cases hB : k < p
      · have hH : p ∈ H := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hB, hpp⟩,hp⟩
        exact hcap.trans (by simpa [J, hH] using hbig)
      by_cases hM : p ≤ 2*k/3
      · have hM' : p ∈ M := Nat.mem_primesLE.mpr ⟨hM, hp⟩
        have he : k.centralBinom.factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (by omega))
        have hp' := Nat.pow_le_pow_right hp.pos he
        exact (hp'.trans_eq (pow_one p)).trans (by simpa [G, hM'] using hG)
      · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hk (by omega) (by omega), pow_zero]
        exact hone
    · rwa [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
  calc
    k.centralBinom = ∏ p ∈ S, p ^ k.centralBinom.factorization p := (Nat.prod_pow_factorization_centralBinom k).symm
    _ ≤ ∏ p ∈ S, (F p * G p * J p) := prod_le_prod' point
    _ = (2*k)^L.card * primorial (2*k/3) * (2*k)^H.card := by
      rw [prod_mul_distrib, prod_mul_distrib]
      simp only [F, G, J, prod_restrict hl, prod_restrict hm, prod_restrict hj, prod_const]
      rfl
    _ ≤ _ := by
      have hL : L.card = (2*k).sqrt := by simp [L, Nat.card_Icc]
      rw [hL]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow _))

lemma poly_bound {n : ℕ} (hn : 16 ≤ n) : 32*(n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    have h : 2*2 ≤ n*n := Nat.mul_self_le_mul_self (by omega)
    nlinarith

/-- On a dyadic block the binomial estimates are powers of two, so it suffices to compare
their integer exponents. -/
lemma denominator {n : ℕ} (hn : 16 ≤ n) : 2^n ≤ 6*(n+1)*A036378 n := by
  let k : ℕ := 2^n
  have hk : 4 ≤ k := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n) : 2^2 ≤ 2^n)
  have heq : 2*k = 2^(n+1) := by rw [pow_succ, mul_comm]
  have hcount : (block k).card = A036378 n := by simp only [block, heq, A036378, k]
  have hbig : 2*k < n + ((n+1)*(2*k).sqrt + 2*(2*k/3) + (n+1)*(block k).card) := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
    calc
      2^(2*k) = 4^k := pow_mul 2 2 k
      _ < k * k.centralBinom := Nat.four_pow_lt_mul_centralBinom k hk
      _ ≤ k * ((2*k)^(2*k).sqrt * 4^(2*k/3) * (2*k)^(block k).card) :=
        Nat.mul_le_mul_left _ (binom_bound (by omega))
      _ = 2^n * ((2^(n+1))^(2*k).sqrt * (2^2)^(2*k/3) * (2^(n+1))^(block k).card) := by rw [← heq]; rfl
      _ = _ := by simp only [← pow_mul, ← pow_add]
  have hp : 32*(n+1)^2 ≤ k := poly_bound hn
  have hs : (4*(n+1)*(2*k).sqrt)^2 ≤ k^2 := calc
    _ = (16*(n+1)^2)*((2*k).sqrt)^2 := by ring
    _ ≤ (16*(n+1)^2)*(2*k) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = (32*(n+1)^2)*k := by ring
    _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right k hp
  have hs' : 4*((n+1)*(2*k).sqrt) ≤ k := by
    rw [← Nat.mul_assoc]
    exact (pow_le_pow_iff_left₀ (by omega) (by omega) (by decide : 2 ≠ 0)).mp hs
  have hn' : 4*n ≤ k := by nlinarith
  rw [hcount] at hbig
  change k ≤ _
  rw [Nat.mul_assoc]
  omega

lemma ratio_bound {n : ℕ} (hn : 16 ≤ n) :
    (a n : ℝ) / A036378 n ≤ (6*2^1024)*(((n:ℝ)+1)*(50/51)^n) := by
  have hd : (2:ℝ)^n ≤ 6*((n:ℝ)+1)*(A036378 n:ℝ) := by exact_mod_cast denominator hn
  have hpos : 0 < (A036378 n : ℝ) := by
    by_contra! h
    have he : (A036378 n : ℝ) = 0 := le_antisymm h (by positivity)
    rw [he, mul_zero] at hd
    exact (not_le_of_gt (by positivity)) hd
  apply (div_le_iff₀ hpos).mpr
  have hrec : (((51/100 : ℝ)^n)⁻¹) = (50/51)^n*2^n := by
    rw [← inv_pow, ← mul_pow]
    congr 1
    norm_num
  calc
    _ ≤ 2^1024 / (51/100 : ℝ)^n := (le_div_iff₀ (by positivity)).mpr (numerator (by omega))
    _ = 2^1024 * (50/51)^n * (2:ℝ)^n := by rw [div_eq_mul_inv, hrec, mul_assoc]
    _ ≤ 2^1024 * (50/51)^n * (6*((n:ℝ)+1)*A036378 n) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by
      generalize (2:ℝ)^1024 = C
      ring

end A135833

theorem OMA.solution : type_of% @OMA.S_oeis_a135833.main := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity))
    ((eventually_ge_atTop 16).mono fun _ hn => A135833.ratio_bound hn)
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (r := (50/51 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (50/51 : ℝ)) (by norm_num) (by norm_num)
  simpa only [add_mul, one_mul, add_zero, mul_zero] using (h₁.add h₂).const_mul (6*2^1024)
