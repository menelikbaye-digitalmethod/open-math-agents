import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3

/-!
# Square-root smooth windows and finite digit tests

Group the possible small prime divisors by the number of available digits.
A shell contributes a summable geometric bound, uniformly in the scale.
-/
-- Credit: @yuka30240

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2

open Finset
open scoped Classical

/-- Square-root smooth windows in the progression have positive upper density,
with a density bound depending only on the window length. -/
def H1 : Prop := by
  classical
  exact ∀ k : ℕ, ∃ A : ℕ, 0 < A ∧ ∀ M : ℕ, k + 1 < M → ∀ L : ℕ, ∃ T ≥ L,
    let smooth := (range T).filter fun t => ∀ i ≤ k,
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
    T ≤ A * smooth.card

/-- On scales where at least 1/A of the windows are smooth, a positive fraction
of those windows passes a finite digit test. A prime needs testing only when
p² ≤ m and p^D > MT. There are fewer than D such primes per term and at most D
digit positions to check. The fraction is uniform in M and D. -/
def H2 : Prop := by
  classical
  exact ∀ k A : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, k + 1 < M → ∀ D : ℕ, ∃ L : ℕ, ∀ T ≥ L,
    let smooth := (range T).filter fun t => ∀ i ≤ k,
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
    T ≤ A * smooth.card → smooth.card ≤ C * (smooth.filter fun t => ∀ i ≤ k,
      let m := M * (t + 1) - 1 - i
      ∀ p ∈ m.primeFactors, M * T < p ^ D → p ^ 2 ≤ m →
        ∃ j < D, p ≤ 2 * ((m / p / p ^ j) % p)).card

/-- There are at most b choices for each of the d low digits. The prefix has
A choices. Division and remainder recover the number at every induction step. -/
lemma count_digit_box (p b A d : ℕ) (hp : 0 < p) :
    ((range (A * p ^ d)).filter fun q => ∀ j < d, q / p ^ j % p < b).card ≤
      A * b ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let tails := (range (A * p ^ d)).filter fun q => ∀ j < d, q / p ^ j % p < b
    calc
      _ ≤ (tails ×ˢ range b).card := by
        apply card_le_card_of_injOn (fun q => (q / p, q % p))
        · intro q hq
          obtain ⟨hq, hd⟩ := mem_filter.mp hq
          refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, ?_⟩
          · apply (Nat.div_lt_iff_lt_mul hp).mpr
            simpa [pow_succ, mul_assoc] using mem_range.mp hq
          · intro j hj
            simpa [Nat.div_div_eq_div_mul, pow_succ'] using hd (j + 1) (by omega)
          · exact mem_range.mpr (by simpa using hd 0 (by omega))
        · intro a _ b _ h
          have hq := congrArg Prod.fst h
          have hr := congrArg Prod.snd h
          dsimp at hq hr
          calc a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
               _ = b := by rw [hq, hr, Nat.div_add_mod]
      _ ≤ _ := by
        rw [card_product, card_range, pow_succ, ← mul_assoc]
        exact Nat.mul_le_mul_right _ ih

/-- Count low-digit cofactors q ≤ Y by completing the final block of length p^d. -/
private lemma count_low_cofactors (p Y d : ℕ) (hp : 2 ≤ p) (hY : p ^ d ≤ Y) :
    (((range (Y + 1)).filter fun q => ∀ j < d, 2 * (q / p ^ j % p) < p).card : ℝ) ≤
      2 * Y * (2 / 3 : ℝ) ^ d := by
  let A := Y / p ^ d + 1
  let b := (p + 1) / 2
  have hpos : 0 < p ^ d := pow_pos (by omega) _
  have cover : (range (Y + 1)).filter (fun q => ∀ j < d, 2 * (q / p ^ j % p) < p) ⊆
      (range (A * p ^ d)).filter (fun q => ∀ j < d, q / p ^ j % p < b) := by
    intro q hq
    obtain ⟨hq, hd⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_range.mpr ?_, fun j hj => ?_⟩
    · have hq' := mem_range.mp hq
      have h := Nat.lt_mul_div_succ Y hpos
      rw [mul_comm] at h
      exact (by omega : q ≤ Y) |>.trans_lt h
    · have h := hd j hj
      dsimp [b]
      omega
  have hcount := (card_le_card cover).trans (count_digit_box p b A d (by omega))
  have ha : A * p ^ d ≤ 2 * Y := by
    dsimp [A]
    have h := Nat.div_mul_le_self Y (p ^ d)
    rw [Nat.add_mul, one_mul]
    omega
  have hb : 3 * b ≤ 2 * p := by dsimp [b]; omega
  have hb' : (b : ℝ) ≤ (p : ℝ) * (2 / 3 : ℝ) := by
    have hr : 3 * (b : ℝ) ≤ 2 * p := by exact_mod_cast hb
    linarith
  have ha' : (A : ℝ) * (p : ℝ) ^ d ≤ 2 * Y := by exact_mod_cast ha
  calc
    _ ≤ (A : ℝ) * (b : ℝ) ^ d := by exact_mod_cast hcount
    _ ≤ (A : ℝ) * ((p : ℝ) * (2/3 : ℝ)) ^ d := by gcongr
    _ = ((A : ℝ) * (p : ℝ) ^ d) * (2/3 : ℝ) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by gcongr

/-- Every prime above the e-th root of X consumes one of fewer than e
distinct prime factors of a positive integer m ≤ X. -/
lemma large_prime_divisor_count {X m e : ℕ} (he : 0 < e) (hm : 0 < m) (hmX : m ≤ X)
    (s : Finset ℕ) (hsub : s ⊆ m.primeFactors) (hlarge : ∀ p ∈ s, X < p ^ e) :
    s.card < e := by
  by_contra! h
  have hs : s.Nonempty := card_pos.mp (by omega)
  let p := s.min' hs
  have hpm : p ∈ s := s.min'_mem hs
  have hdvd := (prod_dvd_prod_of_subset _ _ id hsub).trans m.prod_primeFactors_dvd
  have hprod : p ^ s.card ≤ ∏ q ∈ s, q := by
    simpa using (prod_le_prod' (s := s) (f := fun _ => p) (g := id)
      (fun q hq => s.min'_le q hq))
  have hpow : p ^ e ≤ p ^ s.card := Nat.pow_le_pow_right
    (Nat.prime_of_mem_primeFactors (hsub hpm)).pos h
  exact (not_lt_of_ge (hpow.trans (hprod.trans ((Nat.le_of_dvd hm hdvd).trans hmX))))
    (hlarge p hpm)

/-- Sum the number of large prime divisors over m in [1,X] to bound the total
number of multiples in a shell. -/
private lemma shell_multiples (X j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ X < p ^ (j + 2)) :
    ∑ p ∈ s, X / p ≤ X * (j + 1) := by
  classical
  have count (a : ℕ) (ha : a < X) : (s.filter (fun p => p ∣ a + 1)).card ≤ j + 1 := by
    apply Nat.le_of_lt_succ
    apply large_prime_divisor_count (X := X) (m := a + 1) (by omega) (by omega) ha
    · intro p hp
      obtain ⟨hp, hd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, hd, by omega⟩
    · intro p hp
      exact (hs p (mem_filter.mp hp).1).2
  calc
    _ = ∑ a ∈ range X, (s.filter (fun p => p ∣ a + 1)).card := by
      simp_rw [← Nat.card_multiples X, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _a ∈ range X, (j + 1) := sum_le_sum fun a ha => count a (mem_range.mp ha)
    _ = _ := by simp

/-- The mass of the j-th shell is at most 2(j+1)(2/3)^j times the length.
The factor 2 accounts for the partial last block of cofactors. -/
private lemma shell_image (X j : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ (j + 1) ≤ X ∧ X < p ^ (j + 2)) :
    ((s.biUnion fun p => ((range (X / p + 1)).filter fun q =>
      ∀ r < j, 2 * (q / p ^ r % p) < p).image (p * ·)).card : ℝ) ≤
      (2 * ((j : ℝ) + 1) * (2/3 : ℝ) ^ j) * X := by
  classical
  let Q := fun p : ℕ => (range (X / p + 1)).filter fun q =>
    ∀ r < j, 2 * (q / p ^ r % p) < p
  have bound (p : ℕ) (h : p ∈ s) :
      (((Q p).image (p * ·)).card : ℝ) ≤ 2 * (X / p : ℕ) * (2/3 : ℝ) ^ j := by
    have hp := hs p h
    have hY : p ^ j ≤ X / p :=
      (Nat.le_div_iff_mul_le hp.1.pos).mpr (by simpa [pow_succ] using hp.2.1)
    exact (by exact_mod_cast (card_image_le : ((Q p).image (p * ·)).card ≤ (Q p).card)
      : (((Q p).image (p * ·)).card : ℝ) ≤ ((Q p).card : ℝ)).trans
      (count_low_cofactors p _ j hp.1.two_le hY)
  have hmass := shell_multiples X j s fun p h => ⟨(hs p h).1, (hs p h).2.2⟩
  have hmass' : (∑ p ∈ s, (↑(X / p) : ℝ)) ≤ (X : ℝ) * (j + 1) := by exact_mod_cast hmass
  change ((s.biUnion fun p => (Q p).image (p * ·)).card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ s, (((Q p).image (p * ·)).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ s, 2 * (X / p : ℕ) * (2/3 : ℝ) ^ j := sum_le_sum bound
    _ = 2 * (∑ p ∈ s, (↑(X / p) : ℝ)) * (2/3 : ℝ) ^ j := by rw [mul_sum, sum_mul]
    _ ≤ 2 * ((X : ℝ) * (j + 1)) * (2/3 : ℝ) ^ j := by gcongr
    _ = _ := by ring

/-- At most X/K integers m in [1,X] have a prime divisor p with p^D ≤ X
such that every base-p digit of m/p is strictly below p/2. -/
lemma small_prime_exceptions (K : ℕ) (hK : 0 < K) : ∃ D : ℕ, ∀ X : ℕ,
    let bad := (range (X + 1)).filter fun m => ∃ p ∈ m.primeFactors, p ^ D ≤ X ∧
      ∀ r : ℕ, 2 * ((m / p / p ^ r) % p) < p
    K * bad.card ≤ X := by
  classical
  let w := fun j : ℕ => 2 * ((j : ℝ) + 1) * (2/3 : ℝ) ^ j
  have hw : Summable w := by
    have hlin := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2/3 : ℝ)) (by norm_num)
    have hgeom := summable_geometric_of_lt_one (r := (2/3 : ℝ)) (by norm_num) (by norm_num)
    apply ((hlin.add hgeom).mul_left (2 : ℝ)).congr
    intro j
    dsimp [w]
    ring
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨v, hv⟩ := summable_iff_vanishing_norm.mp hw (1 / K) (by positivity)
  obtain ⟨d, hd⟩ := exists_nat_subset_range v
  refine ⟨d + 1, ?_⟩
  intro X
  let J := (range (X + 1)).filter (d ≤ ·)
  let primes := fun j : ℕ => (range (X + 1)).filter fun p =>
    p.Prime ∧ p ^ (j + 1) ≤ X ∧ X < p ^ (j + 2)
  let shell := fun j : ℕ => (primes j).biUnion fun p =>
    ((range (X / p + 1)).filter fun q => ∀ r < j, 2 * (q / p ^ r % p) < p).image (p * ·)
  let bad := (range (X + 1)).filter fun m => ∃ p ∈ m.primeFactors, p ^ (d + 1) ≤ X ∧
    ∀ r : ℕ, 2 * ((m / p / p ^ r) % p) < p
  change K * bad.card ≤ X
  have cover : bad ⊆ J.biUnion shell := by
    intro m hm
    obtain ⟨hm, p, hpf, hpow, hlow⟩ := mem_filter.mp hm
    obtain ⟨hp, hpm, hm0⟩ := Nat.mem_primeFactors.mp hpf
    have hmx : m ≤ X := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hpx := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm).trans hmx
    have hlog := Nat.le_log_of_pow_le hp.one_lt hpow
    let j := Nat.log p X - 1
    have hj : j + 1 = Nat.log p X := by dsimp [j]; omega
    have hjX := Nat.log_le_self p X
    have hjJ : j ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    have hps : p ∈ primes j := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ?_, ?_⟩
      · rw [hj]
        exact Nat.pow_log_le_self _ (by omega)
      · simpa only [show j + 2 = (Nat.log p X).succ by omega] using
          Nat.lt_pow_succ_log_self hp.one_lt X
    refine mem_biUnion.mpr ⟨j, hjJ, mem_biUnion.mpr ⟨p, hps, ?_⟩⟩
    refine mem_image.mpr ⟨m / p, mem_filter.mpr ⟨?_, fun r _ => hlow r⟩, Nat.mul_div_cancel' hpm⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmx))
  have hlevel (j : ℕ) : ((shell j).card : ℝ) ≤ w j * X := by
    exact shell_image X j (primes j) fun p h => (mem_filter.mp h).2
  have hsum : ∑ j ∈ J, w j ≤ 1 / (K : ℝ) := by
    have h := hv J (disjoint_left.mpr fun j hj hjv =>
      (not_lt_of_ge (mem_filter.mp hj).2) (mem_range.mp (hd hjv)))
    exact (Real.le_norm_self _).trans h.le
  have htotal : (bad.card : ℝ) ≤ (1 / (K : ℝ)) * X := calc
    _ ≤ ((J.biUnion shell).card : ℝ) := by exact_mod_cast card_le_card cover
    _ ≤ ∑ j ∈ J, ((shell j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ j ∈ J, w j * X := sum_le_sum fun j _ => hlevel j
    _ = (∑ j ∈ J, w j) * X := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  have h := mul_le_mul_of_nonneg_left htotal hKr.le
  have heq : (K : ℝ) * ((1 / (K : ℝ)) * X) = X := by field_simp
  rw [heq] at h
  exact_mod_cast h

/-- If m = n-i is divisible by p and i < p, dropping the units digit of n
gives exactly m/p. -/
private lemma lift_cofactor_digit {n i p j : ℕ} (hi : i ≤ n) (hip : i < p)
    (hd : p ∣ n - i) (hj : p ≤ 2 * (((n - i) / p / p ^ j) % p)) :
    p ≤ 2 * ((n / p ^ (j + 1)) % p) := by
  have he : (n - i) / p * p + i = n := by rw [Nat.div_mul_cancel hd, Nat.sub_add_cancel hi]
  have hq : n / p = (n - i) / p := by
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
  simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hq] using hj

/-- In the band m < p² ≤ 2m the cofactor itself is a high base-p digit. -/
private lemma two_digit_band {m p : ℕ} (hp : 0 < p) (hd : p ∣ m)
    (hlo : m < p ^ 2) (hhi : p ^ 2 ≤ 2 * m) : p ≤ 2 * ((m / p) % p) := by
  have hq : m / p < p := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_two] using hlo)
  rw [Nat.mod_eq_of_lt hq]
  apply Nat.le_of_mul_le_mul_left (c := p) _ hp
  calc
    p * p ≤ 2 * m := by simpa [pow_two] using hhi
    _ = p * (2 * (m / p)) := by rw [mul_left_comm, Nat.mul_div_cancel' hd]

/-- At this scale each of the three error terms costs at most T/(4U). -/
private lemma room_for_error (U M T : ℕ) (hU : 0 < U)
    (hT : (4 * U) ^ 2 * (M + 1) + (4 * U + 1) ≤ T) :
    U * (T / (4 * U) + Nat.sqrt (M * T) + 1) < T := by
  have hc : (4 * U) ^ 2 * M ≤ T := by
    rw [Nat.mul_add, mul_one] at hT
    omega
  have hs : 4 * U * Nat.sqrt (M * T) ≤ T := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = (4 * U) ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
      _ ≤ (4 * U) ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
      _ = ((4 * U) ^ 2 * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  have hdiv := Nat.mul_div_le T (4 * U)
  have hconst : 4 * U < T := by omega
  nlinarith only [hs, hdiv, hconst]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H3 := by
  classical
  intro hsmooth hdigits _ _ _ _ k
  obtain ⟨A, hA, hscales⟩ := hsmooth k
  obtain ⟨C, hC, hmedium⟩ := hdigits k A
  let F := 2 * (A * C)
  let U := F * (k + 1)
  let B := 4 * U
  have hF : 0 < F := by dsimp [F]; positivity
  have hUk : k + 1 ≤ U := by
    simpa [U] using Nat.mul_le_mul_right (k + 1) (show 1 ≤ F by omega)
  have hU : 0 < U := by omega
  have hkB : k < B := by dsimp [B]; omega
  refine ⟨B, by dsimp [B]; omega, hkB, ?_⟩
  intro M hM _
  have hMpos : 0 < M := by omega
  let K := 4 * (A * C) * (k + 1) * M
  obtain ⟨D, hD⟩ := small_prime_exceptions K (by dsimp [K]; positivity)
  obtain ⟨L, hL⟩ := hmedium M hM D
  obtain ⟨T, hT, hfirst⟩ := hscales M hM (max L (B ^ 2 * (M + 1) + (B + 1)))
  let S := (range T).filter fun t => ∀ i ≤ k,
    ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
  let V := S.filter fun t => ∀ i ≤ k,
    let m := M * (t + 1) - 1 - i
    ∀ p ∈ m.primeFactors, M * T < p ^ D → p ^ 2 ≤ m →
      ∃ j < D, p ≤ 2 * ((m / p / p ^ j) % p)
  change T ≤ A * S.card at hfirst
  have hsecond : S.card ≤ C * V.card := hL T ((le_max_left ..).trans hT) hfirst
  let bad := (range (M * T + 1)).filter fun m => ∃ p ∈ m.primeFactors, p ^ D ≤ M * T ∧
    ∀ r : ℕ, 2 * ((m / p / p ^ r) % p) < p
  let excluded := (range (k + 1)).biUnion fun i => bad.image fun m => (m + (i + 1)) / M - 1
  let G := V \ excluded
  have hex : excluded.card ≤ (k + 1) * bad.card := calc
    _ ≤ ∑ i ∈ range (k + 1), (bad.image (fun m => (m + (i + 1)) / M - 1)).card :=
      card_biUnion_le
    _ ≤ ∑ _i ∈ range (k + 1), bad.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp
  have hbad : K * bad.card ≤ M * T := hD (M * T)
  have hbudget : 4 * (A * C) * excluded.card ≤ T := by
    apply Nat.le_of_mul_le_mul_right (c := M) _ hMpos
    calc
      _ ≤ 4 * (A * C) * ((k + 1) * bad.card) * M := by gcongr
      _ = K * bad.card := by dsimp [K]; ring
      _ ≤ M * T := hbad
      _ = T * M := Nat.mul_comm ..
  have hcount : T ≤ F * G.card := by
    have hV : T ≤ (A * C) * V.card := by
      rw [mul_assoc]
      exact hfirst.trans (Nat.mul_le_mul_left _ hsecond)
    have split : V.card ≤ G.card + excluded.card := card_le_card_sdiff_add_card
    have h := hV.trans (Nat.mul_le_mul_left _ split)
    dsimp only [F]
    nlinarith only [h, hbudget]
  refine ⟨T, G, ?_, ?_, ?_⟩
  · intro t ht
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp ht).1).1).1
  · have hroom := room_for_error U M T hU ((le_max_right ..).trans hT)
    have hscaled : F * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < F * G.card := by
      rw [← mul_assoc]
      exact hroom.trans_le hcount
    exact Nat.lt_of_mul_lt_mul_left hscaled
  · intro t ht p hp hBp i hi hd
    obtain ⟨htV, htE⟩ := mem_sdiff.mp ht
    obtain ⟨htS, htDigits⟩ := mem_filter.mp htV
    obtain ⟨htT, htSmooth⟩ := mem_filter.mp htS
    let n := M * (t + 1) - 1
    let m := n - i
    have hkN : k < n := by
      have h := Nat.le_mul_of_pos_right M (by omega : 0 < t + 1)
      dsimp [n]
      omega
    have hmx : m ≤ M * T := by
      have h := Nat.mul_le_mul_left M (show t + 1 ≤ T from mem_range.mp htT)
      dsimp [m, n]
      omega
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hpf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hm0⟩
    have hco : ∃ j : ℕ, p ≤ 2 * (m / p / p ^ j % p) := by
      by_cases hsmall : p ^ D ≤ M * T
      · by_contra! hlow
        have hb : m ∈ bad := mem_filter.mpr
          ⟨mem_range.mpr (by omega), p, hpf, hsmall, hlow⟩
        apply htE
        refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_image.mpr ⟨m, hb, ?_⟩⟩
        have he : m + (i + 1) = M * (t + 1) := by dsimp [m, n]; omega
        simp [he, Nat.mul_div_cancel_left _ hMpos]
      · by_cases htwo : p ^ 2 ≤ m
        · obtain ⟨j, _, hj⟩ := htDigits i hi p hpf (lt_of_not_ge hsmall) htwo
          exact ⟨j, hj⟩
        · exact ⟨0, by simpa using two_digit_band hp.pos hd (lt_of_not_ge htwo) (htSmooth i hi p hpf)⟩
    obtain ⟨j, hj⟩ := hco
    exact ⟨j + 1, lift_cofactor_digit (hi.trans hkN.le) (by omega) hd hj⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2
