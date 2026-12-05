import OMAReductions.R_oeis_a002385_R1
import Mathlib

-- Step oeis-a002385.R1.H1: hypothesis H1 of reduction oeis-a002385.R1
-- Credit: @7fff-zip
-- If p has d decimal digits and pi(p) has d digits too, then 10^(d-1) <= pi(p) <= pi(10^d).
-- d = 3 is a finite kernel check with a trial-division prime test isPr, proved equivalent to
-- Nat.Prime below 317^2. d = 5 uses pi(99999) < 10^4: below 5000 by isPr, and above 5000 every
-- prime is coprime to 316!, counted by kernel gcd evaluation in blocks of 5000.
-- d = 7, 9, 11 use Chebyshev doubling: the primes in (m, 2m] divide choose(2m, m) <= 4^m.
-- d >= 13 uses Mathlib's explicit bound Chebyshev.pi_le_log4_mul_div.

namespace OMA_a002385_H1

def sp : List (ℕ × ℕ) := [(2, 4), (3, 9), (5, 25), (7, 49), (11, 121), (13, 169), (17, 289), (19, 361), (23, 529), (29, 841), (31, 961), (37, 1369), (41, 1681), (43, 1849), (47, 2209), (53, 2809), (59, 3481), (61, 3721), (67, 4489), (71, 5041), (73, 5329), (79, 6241), (83, 6889), (89, 7921), (97, 9409), (101, 10201), (103, 10609), (107, 11449), (109, 11881), (113, 12769), (127, 16129), (131, 17161), (137, 18769), (139, 19321), (149, 22201), (151, 22801), (157, 24649), (163, 26569), (167, 27889), (173, 29929), (179, 32041), (181, 32761), (191, 36481), (193, 37249), (197, 38809), (199, 39601), (211, 44521), (223, 49729), (227, 51529), (229, 52441), (233, 54289), (239, 57121), (241, 58081), (251, 63001), (257, 66049), (263, 69169), (269, 72361), (271, 73441), (277, 76729), (281, 78961), (283, 80089), (293, 85849), (307, 94249), (311, 96721), (313, 97969), (317, 100489)]

def chk (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: xs => Nat.blt n x.2 || (!(Nat.beq (n % x.1) 0) && chk n xs)

def isPr (n : ℕ) : Bool := Nat.ble 2 n && chk n sp

def cntFrom (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (isPr a).toNat + cntFrom (a + 1) len

/-- Every prime above 316 is coprime to 316!. -/
def F : ℕ := Nat.factorial 316

def cop (n : ℕ) : Bool := Nat.beq (Nat.gcd n F) 1

def cnt2 (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => (cop a).toNat + cnt2 (a + 1) len

def cnt2B : ℕ → ℕ
  | 0 => 0
  | b + 1 => cnt2B b + cnt2 (5000 * (b + 1)) 5000

open Finset

lemma sp_sq : ∀ x ∈ sp, x.2 = x.1 * x.1 ∧ 2 ≤ x.1 := by decide

lemma chk_prime (n : ℕ) (hn : n.Prime) :
    ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.2 = x.1 * x.1 ∧ 2 ≤ x.1) → chk n L = true
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hsq, hq⟩ := h x (by simp)
    have ih := chk_prime n hn xs (fun y hy => h y (by simp [hy]))
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, ih,
      and_true]
    by_cases h1 : n < x.2
    · exact Or.inl h1
    · right
      cases hb : Nat.beq (n % x.1) 0
      · rfl
      · exfalso
        have hd : x.1 ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
        rcases hn.eq_one_or_self_of_dvd x.1 hd with h3 | h3
        · omega
        · rw [hsq, h3] at h1; nlinarith [hn.two_le]

lemma isPr_prime (n : ℕ) (hn : n.Prime) : isPr n = true := by
  simp only [isPr, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hn.two_le, chk_prime n hn sp sp_sq⟩

lemma chk_sound (n : ℕ) : ∀ L : List (ℕ × ℕ), L.Pairwise (fun x y => x.1 < y.1) →
    (∀ x ∈ L, x.2 = x.1 * x.1) → chk n L = true → ∀ x ∈ L, x.1 * x.1 ≤ n → ¬ x.1 ∣ n
  | [], _, _, _ => by simp
  | y :: ys, hL, hsq, h => by
    rw [List.pairwise_cons] at hL
    have hy := hsq y (by simp)
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    intro x hx hxx hdx
    rcases h with h1 | ⟨h2, h3⟩
    · rcases List.mem_cons.1 hx with rfl | hx'
      · omega
      · have := hL.1 x hx'
        have : y.1 * y.1 < x.1 * x.1 := Nat.mul_lt_mul'' this this
        omega
    · rcases List.mem_cons.1 hx with rfl | hx'
      · rw [Nat.mod_eq_zero_of_dvd hdx] at h2; exact absurd h2 (by decide)
      · exact chk_sound n ys hL.2 (fun z hz => hsq z (by simp [hz])) h3 x hx' hxx hdx

lemma sp_sorted : sp.Pairwise (fun x y => x.1 < y.1) := by decide

lemma sp_complete : ∀ q < 317, q.Prime → ∃ x ∈ sp, x.1 = q := by decide +kernel

lemma isPr_sound (n : ℕ) (hn : n < 100489) (h : isPr n = true) : n.Prime := by
  simp only [isPr, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : n.minFac < 317 := by nlinarith
  obtain ⟨x, hx, hx1⟩ := sp_complete _ hlt hq
  exact chk_sound n sp sp_sorted (fun y hy => (sp_sq y hy).1) h x hx (by rw [hx1]; nlinarith)
    (by rw [hx1]; exact Nat.minFac_dvd n)

lemma isPr_iff (n : ℕ) (hn : n < 100489) : isPr n = true ↔ n.Prime :=
  ⟨isPr_sound n hn, isPr_prime n⟩

lemma cntFrom_eq (len : ℕ) : ∀ a : ℕ, a + len ≤ 100489 →
    #{n ∈ Ico a (a + len) | n.Prime} = cntFrom a len := by
  induction len with
  | zero => intro a _; simp [cntFrom]
  | succ len ih =>
    intro a hal
    rw [← Ico_union_Ico_eq_Ico (by omega : a ≤ a + 1) (by omega : a + 1 ≤ a + (len + 1)),
      filter_union, card_union_of_disjoint
        (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), cntFrom]
    have h2 := ih (a + 1) (by omega)
    rw [show a + 1 + len = a + (len + 1) by omega] at h2
    rw [h2, Nat.Ico_succ_singleton, filter_singleton]
    by_cases ha : a.Prime
    · rw [if_pos ha, (isPr_iff a (by omega)).2 ha]; rfl
    · have : isPr a = false := by
        cases h : isPr a
        · rfl
        · exact absurd ((isPr_iff a (by omega)).1 h) ha
      rw [if_neg ha, this]; rfl

lemma pi_eq_cnt (p : ℕ) (hp : p < 100488) : Nat.primeCounting p = cntFrom 0 (p + 1) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, range_eq_Ico,
    ← cntFrom_eq (p + 1) 0 (by omega), Nat.zero_add]

lemma cop_prime (n : ℕ) (hn : n.Prime) (h : 317 ≤ n) : cop n = true := by
  have hc : Nat.Coprime n F :=
    (Nat.Prime.coprime_iff_not_dvd hn).2 (fun hd => by rw [F, hn.dvd_factorial] at hd; omega)
  unfold cop
  rw [show Nat.gcd n F = 1 from hc]
  rfl

lemma cnt2_ge (len : ℕ) : ∀ a : ℕ, 317 ≤ a → #{n ∈ Ico a (a + len) | n.Prime} ≤ cnt2 a len := by
  induction len with
  | zero => intro a _; simp
  | succ len ih =>
    intro a ha
    rw [← Ico_union_Ico_eq_Ico (by omega : a ≤ a + 1) (by omega : a + 1 ≤ a + (len + 1)),
      filter_union, cnt2]
    refine (card_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [Nat.Ico_succ_singleton, filter_singleton]
      by_cases hp : a.Prime
      · rw [if_pos hp, cop_prime a hp ha]; rfl
      · rw [if_neg hp]; simp
    · have := ih (a + 1) (by omega)
      rwa [show a + 1 + len = a + (len + 1) by omega] at this

lemma cnt2B_ge (b : ℕ) :
    #{n ∈ Ico 5000 (5000 * (b + 1)) | n.Prime} ≤ cnt2B b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Ico_union_Ico_eq_Ico (by omega : 5000 ≤ 5000 * (b + 1))
        (by omega : 5000 * (b + 1) ≤ 5000 * (b + 1 + 1)),
      filter_union, cnt2B]
    refine (card_union_le _ _).trans (add_le_add ih ?_)
    have := cnt2_ge 5000 (5000 * (b + 1)) (by omega)
    rwa [show 5000 * (b + 1) + 5000 = 5000 * (b + 1 + 1) by ring] at this

lemma cb_step (b v w : ℕ) (h1 : cnt2B b = v) (h2 : cnt2 (5000 * (b + 1)) 5000 = w) :
    cnt2B (b + 1) = v + w := by
  rw [cnt2B, h1, h2]

theorem blk1 : cnt2 (5000 * 1) 5000 = 560 := by decide +kernel
theorem blk2 : cnt2 (5000 * 2) 5000 = 525 := by decide +kernel
theorem blk3 : cnt2 (5000 * 3) 5000 = 508 := by decide +kernel
theorem blk4 : cnt2 (5000 * 4) 5000 = 500 := by decide +kernel
theorem blk5 : cnt2 (5000 * 5) 5000 = 483 := by decide +kernel
theorem blk6 : cnt2 (5000 * 6) 5000 = 487 := by decide +kernel
theorem blk7 : cnt2 (5000 * 7) 5000 = 471 := by decide +kernel
theorem blk8 : cnt2 (5000 * 8) 5000 = 472 := by decide +kernel
theorem blk9 : cnt2 (5000 * 9) 5000 = 458 := by decide +kernel
theorem blk10 : cnt2 (5000 * 10) 5000 = 457 := by decide +kernel
theorem blk11 : cnt2 (5000 * 11) 5000 = 467 := by decide +kernel
theorem blk12 : cnt2 (5000 * 12) 5000 = 436 := by decide +kernel
theorem blk13 : cnt2 (5000 * 13) 5000 = 442 := by decide +kernel
theorem blk14 : cnt2 (5000 * 14) 5000 = 458 := by decide +kernel
theorem blk15 : cnt2 (5000 * 15) 5000 = 444 := by decide +kernel
theorem blk16 : cnt2 (5000 * 16) 5000 = 440 := by decide +kernel
theorem blk17 : cnt2 (5000 * 17) 5000 = 436 := by decide +kernel
theorem blk18 : cnt2 (5000 * 18) 5000 = 444 := by decide +kernel
theorem blk19 : cnt2 (5000 * 19) 5000 = 435 := by decide +kernel

lemma cntB19 : cnt2B 19 = 8923 :=
  (cb_step 18 8488 435 (cb_step 17 8044 444 (cb_step 16 7608 436 (cb_step 15 7168 440 (cb_step 14 6724 444 (cb_step 13 6266 458 (cb_step 12 5824 442 (cb_step 11 5388 436 (cb_step 10 4921 467 (cb_step 9 4464 457 (cb_step 8 4006 458 (cb_step 7 3534 472 (cb_step 6 3063 471 (cb_step 5 2576 487 (cb_step 4 2093 483 (cb_step 3 1593 500 (cb_step 2 1085 508 (cb_step 1 560 525 (cb_step 0 0 560 rfl blk1) blk2) blk3) blk4) blk5) blk6) blk7) blk8) blk9) blk10) blk11) blk12) blk13) blk14) blk15) blk16) blk17) blk18) blk19)

lemma low5000 : cntFrom 0 5000 = 669 := by decide +kernel

theorem pi5 : Nat.primeCounting 99999 < 10000 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, range_eq_Ico,
    ← Ico_union_Ico_eq_Ico (Nat.zero_le 5000) (by norm_num : 5000 ≤ 99999 + 1), filter_union]
  refine (card_union_le _ _).trans_lt ?_
  have h1 := cntFrom_eq 5000 0 (by norm_num)
  rw [Nat.zero_add, low5000] at h1
  have h2 := cnt2B_ge 19
  rw [show 5000 * (19 + 1) = 99999 + 1 by norm_num, cntB19] at h2
  omega

set_option synthInstance.maxSize 2000 in
theorem d3core : ∀ p < 1000, (Nat.digits 10 p).Palindrome → isPr p = true →
    100 ≤ cntFrom 0 (p + 1) → isPr (cntFrom 0 (p + 1)) = true →
    (Nat.digits 10 (cntFrom 0 (p + 1))).Palindrome → False := by
  decide +kernel

theorem d3 (p : ℕ) (hp : p < 1000) (h1 : OMA.S_oeis_a002385.IsPalindromicPrime p)
    (h2 : OMA.S_oeis_a002385.IsPalindromicPrime p.primeCounting) (h3 : 100 ≤ p.primeCounting) :
    False := by
  rw [pi_eq_cnt p (by omega)] at h2 h3
  exact d3core p hp h1.2 (isPr_prime p h1.1) h3 (isPr_prime _ h2.1) h2.2


lemma pi_eq_card (n : ℕ) : Nat.primeCounting n = #{p ∈ range (n + 1) | p.Prime} := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma pi_succ_le (n : ℕ) : Nat.primeCounting (n + 1) ≤ Nat.primeCounting n + 1 := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  split_ifs <;> omega

lemma pi_le_succ (n : ℕ) : Nat.primeCounting n ≤ n + 1 := by
  rw [pi_eq_card]
  exact (card_filter_le _ _).trans (by simp)

lemma pi_two_mul (m : ℕ) : Nat.primeCounting (2 * m) =
    Nat.primeCounting m + #{p ∈ Ico (m + 1) (2 * m + 1) | p.Prime} := by
  rw [pi_eq_card, pi_eq_card, range_eq_Ico, range_eq_Ico,
    ← Ico_union_Ico_eq_Ico (Nat.zero_le (m + 1)) (by omega : m + 1 ≤ 2 * m + 1), filter_union,
    card_union_of_disjoint]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)

lemma mid_bound (m k : ℕ) (h2k : 2 ^ k ≤ m + 1) :
    k * #{p ∈ Ico (m + 1) (2 * m + 1) | p.Prime} ≤ 2 * m := by
  set S := ({p ∈ Ico (m + 1) (2 * m + 1) | p.Prime} : Finset ℕ)
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (m + m) m := by
    refine prod_primes_dvd _ (fun p hp => (mem_filter.1 hp).2.prime) fun p hp => ?_
    rw [mem_filter, mem_Ico] at hp
    exact hp.2.dvd_choose_add (by omega) (by omega) (by omega)
  have hle : (∏ p ∈ S, p) ≤ 2 ^ (2 * m) := by
    refine (Nat.le_of_dvd (Nat.choose_pos (by omega)) hdvd).trans ?_
    rw [two_mul]; exact Nat.choose_le_two_pow _ _
  have hlow : (m + 1) ^ #S ≤ ∏ p ∈ S, p :=
    pow_card_le_prod S (fun p => p) (m + 1) (fun p hp => by
      rw [mem_filter, mem_Ico] at hp; exact hp.1.1)
  have h2 : 2 ^ (k * #S) ≤ 2 ^ (2 * m) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h2k _).trans (hlow.trans hle)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

def lg2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n < 2 then 0 else lg2 f (n / 2) + 1

lemma lg2_spec (f n : ℕ) (hn : 1 ≤ n) : 2 ^ lg2 f n ≤ n := by
  induction f generalizing n with
  | zero => simp [lg2]; omega
  | succ f ih =>
    simp only [lg2]
    split_ifs with h
    · simp; omega
    · have := ih (n / 2) (by omega)
      rw [pow_succ]; omega

lemma lg2_pos (f n : ℕ) (hn : 2 ≤ n) : 1 ≤ lg2 (f + 1) n := by
  simp only [lg2]; split_ifs <;> omega

def Bf : ℕ → ℕ → ℕ
  | 0, n => n + 1
  | f + 1, n => if n < 16 then n + 1 else
      Bf f (n / 2) + 2 * (n / 2) / lg2 64 (n / 2 + 1) + n % 2

lemma pi_le_Bf (f n : ℕ) : Nat.primeCounting n ≤ Bf f n := by
  induction f generalizing n with
  | zero => exact pi_le_succ n
  | succ f ih =>
    simp only [Bf]
    split_ifs with h
    · exact pi_le_succ n
    · set m := n / 2 with hm
      have hk := lg2_spec 64 (m + 1) (by omega)
      have hk1 : 1 ≤ lg2 64 (m + 1) := lg2_pos 63 (m + 1) (by omega)
      have hS := mid_bound m _ hk
      have hS' : #{p ∈ Ico (m + 1) (2 * m + 1) | p.Prime} ≤ 2 * m / lg2 64 (m + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hS)
      have h2m := pi_two_mul m
      have ihm := ih m
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have : n = 2 * m := by omega
        rw [this, h2m]; omega
      · have : n = 2 * m + 1 := by omega
        have := pi_succ_le (2 * m)
        rw [‹n = 2 * m + 1›]; omega

theorem b7 : Bf 40 (10 ^ 7) < 10 ^ 6 := by decide +kernel
theorem b9 : Bf 40 (10 ^ 9) < 10 ^ 8 := by decide +kernel
theorem b11 : Bf 50 (10 ^ 11) < 10 ^ 10 := by decide +kernel


lemma big (d : ℕ) (hd : 13 ≤ d) : Nat.primeCounting (10 ^ d) < 10 ^ (d - 1) := by
  set X : ℝ := (10 : ℝ) ^ d with hX
  have hx : (1 : ℝ) < X := one_lt_pow₀ (by norm_num) (by omega)
  have h := Chebyshev.pi_le_log4_mul_div hx
  have hfl : ⌊X⌋₊ = 10 ^ d := by
    rw [hX]; exact_mod_cast Nat.floor_natCast (10 ^ d)
  rw [hfl] at h
  have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlsqrt : Real.log √X = d * Real.log 10 / 2 := by
    rw [Real.log_sqrt (by positivity), hX, Real.log_pow]
  have h4 : Real.log 4 ≤ 5 / 8 * Real.log 10 := by
    have h48 : (4 : ℝ) ^ 8 ≤ 10 ^ 5 := by norm_num
    have := Real.log_le_log (by positivity) h48
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hX6 : (10 : ℝ) ^ 6 ≤ X := by
    rw [hX]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hXpos : 0 < X := by positivity
  have hsq : √X ≤ X / 1000 := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_pow, le_div_iff₀ (by norm_num)]
    nlinarith
  have hd' : (13 : ℝ) ≤ d := by exact_mod_cast hd
  have t1 : Real.log 4 * X / Real.log √X ≤ 5 * X / 52 := by
    rw [hlsqrt, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : Real.log 4 * X * 52 ≤ 5 / 8 * Real.log 10 * X * 52 := by gcongr
    nlinarith [mul_pos hl10 hXpos]
  have hfin : (Nat.primeCounting (10 ^ d) : ℝ) < ((10 ^ (d - 1) : ℕ) : ℝ) := by
    have e : ((10 ^ (d - 1) : ℕ) : ℝ) = X / 10 := by
      rw [hX]; push_cast
      rw [eq_div_iff (by norm_num), ← pow_succ]; congr 1; omega
    rw [e]; linarith
  exact_mod_cast hfin


end OMA_a002385_H1

open OMA_a002385_H1

theorem OMA.solution : OMA.R_oeis_a002385_R1.H1 := by
  intro p hp100 hpp hpi hodd _ hlen
  have hplt : p < 10 ^ (Nat.digits 10 p).length := Nat.lt_base_pow_length_digits (by norm_num)
  have hpige : 10 ^ (Nat.digits 10 p).length ≤ 10 * p.primeCounting := by
    have := Nat.base_pow_length_digits_le 10 p.primeCounting (by norm_num) hpi.1.ne_zero
    rwa [← hlen] at this
  set d := (Nat.digits 10 p).length with hd
  have hd3 : 3 ≤ d := by
    by_contra hc
    have : 10 ^ d ≤ 10 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmono : p.primeCounting ≤ Nat.primeCounting (10 ^ d) :=
    Nat.monotone_primeCounting hplt.le
  have hcases : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 ∨ 13 ≤ d := by
    rcases hodd with ⟨k, hk⟩; omega
  rcases hcases with h | h | h | h | h | h
  · rw [h] at hplt hpige
    exact d3 p (by norm_num at hplt; exact hplt) hpp hpi (by norm_num at hpige; omega)
  · rw [h] at hplt hpige
    have := Nat.monotone_primeCounting (show p ≤ 99999 by norm_num at hplt; omega)
    have := pi5
    norm_num at hpige; omega
  · rw [h] at hmono hpige
    have h1 := pi_le_Bf 40 (10 ^ 7)
    have h2 : Bf 40 (10 ^ 7) < 1000000 := b7
    norm_num at hpige
    omega
  · rw [h] at hmono hpige
    have h1 := pi_le_Bf 40 (10 ^ 9)
    have h2 : Bf 40 (10 ^ 9) < 100000000 := b9
    norm_num at hpige
    omega
  · rw [h] at hmono hpige
    have h1 := pi_le_Bf 50 (10 ^ 11)
    have h2 : Bf 50 (10 ^ 11) < 10000000000 := b11
    norm_num at hpige
    omega
  · have hb := big d h
    have e : 10 ^ d = 10 * 10 ^ (d - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
