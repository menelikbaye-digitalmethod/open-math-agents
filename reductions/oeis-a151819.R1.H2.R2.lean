import OMAReductions.R_oeis_a151819_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.PrimeCounting

/-! A square would force every prime in (x/2,x] to divide 1 + y!/x!.
The smallest such prime bounds the gap y-x. Their product is too large for
the multiplier when the interval contains more than twice that many primes.
The first three valuation lemmas are due to @i-kacba in PR #110728. -/

namespace OMA.R_oeis_a151819_R1_H2_R2

private lemma factorial_valuation_one {x p : ℕ} (hp : p.Prime)
    (hpx : p ≤ x) (hxp : x < 2 * p) : x.factorial.factorization p = 1 := by
  have hp2 := hp.two_le
  have hlog : Nat.log p x < 2 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (x := 2) (y := x) (hp.pos.trans_le hpx).ne').2 (by nlinarith)
  have hdiv : x / p = 1 := by
    have hl : 1 ≤ x / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa)
    have hu : x / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 hxp
    omega
  rw [Nat.factorization_factorial hp hlog]
  have hIco : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  simpa [hIco] using hdiv

private lemma prime_dvd_square_multiplier {x p d n : ℕ} (hp : p.Prime)
    (hpx : p ≤ x) (hxp : x < 2 * p) (hd : d ≠ 0)
    (h : x.factorial * d = n ^ 2) : p ∣ d := by
  by_contra hpd
  have hv := congrArg (fun a : ℕ => a.factorization p) h
  simp only [Nat.factorization_mul (Nat.factorial_ne_zero x) hd, Finsupp.coe_add,
    Pi.add_apply, factorial_valuation_one hp hpx hxp,
    Nat.factorization_eq_zero_of_not_dvd hpd, add_zero, Nat.factorization_pow,
    Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hv
  omega

private lemma double_prime_above {x y n p : ℕ} (hp : p.Prime)
    (hpx : p ≤ x) (hxp : x < 2 * p) (h : x.factorial + y.factorial = n ^ 2) :
    y < 2 * p := by
  by_contra! hpy
  have hpf := hp.dvd_factorial.2 (le_refl p)
  have hy : p ^ 2 ∣ y.factorial := by
    rw [pow_two]
    exact (mul_dvd_mul hpf hpf).trans <|
      (Nat.factorial_mul_factorial_dvd_factorial_add p p).trans <|
        Nat.factorial_dvd_factorial (by omega)
  have hpn : p ∣ n := hp.dvd_of_dvd_pow <| h ▸ Nat.dvd_add (hp.dvd_factorial.2 hpx)
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hy)
  have hn : p ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd hpn 2
  have hs : p ^ 2 ∣ x.factorial + y.factorial := by rwa [h]
  have hx : p ^ 2 ∣ x.factorial := (Nat.dvd_add_iff_left hy).mpr hs
  have hle := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero x)).1 hx
  rw [factorial_valuation_one hp hpx hxp] at hle
  omega

private lemma multiplier {x d n q : ℕ} (hq : q.Prime) (hl : x < 2*q) (hu : q ≤ x)
    (h : x.factorial + (x+d).factorial = n^2) : q ∣ (x+1).ascFactorial d + 1 := by
  apply prime_dvd_square_multiplier (n := n) hq hu hl (by omega)
  rwa [Nat.mul_add, Nat.mul_one, Nat.factorial_mul_ascFactorial, add_comm]

private lemma count_contra {x d n : ℕ} (hx : 7 ≤ x) (hy : x+d ≤ 2*x)
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ x < 2*q ∧ q ≤ x)
    (many : 2*d+1 ≤ s.card) (h : x.factorial + (x+d).factorial = n^2) : False := by
  have hdvd := Finset.prod_primes_dvd ((x+1).ascFactorial d+1)
    (fun q hq => (hs q hq).1.prime)
    (fun q hq => multiplier (hs q hq).1 (hs q hq).2.1 (hs q hq).2.2 h)
  have hprod := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  let b := x/2+1
  have hb : 4 ≤ b := by dsimp [b]; omega
  have hhalf : x ≤ 2*b-1 := by dsimp [b]; omega
  have hsq : 2*x ≤ b^2 := by nlinarith [Nat.sub_le (2*b) 1, Nat.mul_le_mul_right b hb]
  have ha : (x+1).ascFactorial d ≤ (2*x)^d :=
    (Nat.ascFactorial_le_pow_add x d).trans (Nat.pow_le_pow_left hy d)
  have hlow : b^s.card ≤ ∏ q ∈ s, q := by
    have hbq (q : ℕ) (hq : q ∈ s) : b ≤ q := by have := (hs q hq).2.1; dsimp [b]; omega
    simpa using Finset.prod_le_prod' hbq
  have hpow := Nat.pow_le_pow_right (show 0 < b by omega) many
  have hlast : (2*x)^d * b ≤ b^(2*d+1) := by
    rw [pow_succ, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsq d)
  have hpos : 0 < (2*x)^d := by positivity
  have hlarge := Nat.mul_le_mul_left ((2*x)^d) hb
  omega

private def Excludes (x : ℕ) : Prop :=
  ∀ d n : ℕ, 0 < d → x.factorial + (x+d).factorial = n^2 → False

private lemma block_excludes {x lo hi p : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) (hx : 7 ≤ x)
    (hp : p.Prime ∧ hi < 2*p ∧ p ≤ lo)
    (hc : 2*(2*p-lo-1)+1 ≤ ((Finset.Ioc (hi/2) lo).filter Nat.Prime).card) : Excludes x := by
  intro d n _ h
  have hy := double_prime_above hp.1 (by omega : p ≤ x) (by omega : x < 2*p) h
  apply count_contra hx (by omega) _ _ (le_trans (by omega) hc) h
  intro q hq
  obtain ⟨hq, hprime⟩ := Finset.mem_filter.mp hq
  have := Finset.mem_Ioc.mp hq
  exact ⟨hprime, by omega, by omega⟩

private lemma exceptional {n : ℕ} (h : (10 : ℕ).factorial + (10+2).factorial = n^2) : False := by
  change 482630400 = n^2 at h
  by_cases hle : n ≤ 21968
  · have := Nat.pow_le_pow_left hle 2
    omega
  · have := Nat.pow_le_pow_left (show 21969 ≤ n by omega) 2
    omega

private lemma point_excludes {x p : ℕ} (qs : List ℕ) (hp : p.Prime ∧ x < 2*p ∧ p ≤ x)
    (cert : ∀ j : Fin (2*p-x), j.val = 0 ∨ (x = 10 ∧ j.val = 2) ∨
      qs.any (fun q => decide (q.Prime ∧ x < 2*q ∧ q ≤ x ∧ ((x+1).ascFactorial j.val+1)%q ≠ 0)) = true) :
    Excludes x := by
  intro d n hd h
  have hy := double_prime_above hp.1 hp.2.2 hp.2.1 h
  rcases cert ⟨d, by omega⟩ with hz | ⟨hx, he⟩ | hw
  · change d = 0 at hz
    omega
  · change d = 2 at he
    subst x
    subst d
    exact exceptional h
  · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hw
    obtain ⟨hq, hl, hu, hmod⟩ := of_decide_eq_true hq
    exact hmod (Nat.mod_eq_zero_of_dvd (multiplier hq hl hu h))

private def smallDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]

private lemma smallDivisors_complete : ∀ m : Fin 91, m.val.Prime → m.val ∈ smallDivisors := by
  decide +kernel

/-- Trial division by the primes up to 90 suffices throughout the finite range. -/
private def testPrime (n : ℕ) : Bool :=
  if n ≤ 8192 then decide (2 ≤ n) && smallDivisors.all (fun q => decide (n%q ≠ 0 ∨ n=q))
  else decide n.Prime

private lemma testPrime_correct (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime
  split_ifs with hn
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨h2, hr⟩
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hlt : n.minFac < 91 := by
        by_contra! hge
        have := Nat.pow_le_pow_left hge 2
        omega
      have hm := smallDivisors_complete ⟨n.minFac, hlt⟩ (Nat.minFac_prime (by omega))
      have he := hr _ hm
      change n % n.minFac ≠ 0 ∨ n = n.minFac at he
      have hd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      have hl := (Nat.not_prime_iff_minFac_lt h2).1 hnp
      omega
    · intro h
      refine ⟨h.two_le, fun q hq => ?_⟩
      have htwo : ∀ q ∈ smallDivisors, 2 ≤ q := by decide
      by_cases hd : n%q = 0
      · exact Or.inr ((Nat.dvd_prime_two_le h (htwo q hq)).1 (Nat.dvd_of_mod_eq_zero hd)).symm
      · exact Or.inl hd
  · simp

private def tally (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => tally lo i + if testPrime (lo+i+1) then 1 else 0

private lemma tally_correct (lo i : ℕ) :
    tally lo i = ((Finset.Ioc lo (lo+i)).filter Nat.Prime).card := by
  induction i with
  | zero => simp [tally]
  | succ i ih =>
    rw [tally, ih]
    change _ = ((Finset.Ioc lo (lo+i+1)).filter Nat.Prime).card
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (by omega : lo ≤ lo+i)]
    by_cases hp : (lo+i+1).Prime
    · have ht := (testPrime_correct _).2 hp
      have hn : lo+i+1 ∉ (Finset.Ioc lo (lo+i)).filter Nat.Prime := by simp
      simp [Finset.filter_insert, hp, ht, hn]
    · have ht : testPrime (lo+i+1) = false := Bool.eq_false_iff.mpr (fun he => hp ((testPrime_correct _).1 he))
      simp [Finset.filter_insert, hp, ht]

/-- A block uses the common primes in (hi/2,lo]. A point records witnesses
to failed divisibility for each positive gap below 2p-x. -/
private inductive Certificate where
  | block (hi p : ℕ)
  | point (p : ℕ) (qs : List ℕ)

private def Certificate.last (lo : ℕ) : Certificate → ℕ
  | .block hi _ => hi
  | .point _ _ => lo

private def Certificate.check (lo : ℕ) : Certificate → Bool
  | .block hi p => decide (7 ≤ lo ∧ testPrime p = true ∧ hi < 2*p ∧ p ≤ lo ∧ hi/2 ≤ lo ∧
      2*(2*p-lo-1)+1 ≤ tally (hi/2) (lo-hi/2))
  | .point p qs => decide ((p.Prime ∧ lo < 2*p ∧ p ≤ lo) ∧ ∀ j : Fin (2*p-lo),
      j.val = 0 ∨ (lo = 10 ∧ j.val = 2) ∨
      qs.any (fun q => decide (q.Prime ∧ lo < 2*q ∧ q ≤ lo ∧
        ((lo+1).ascFactorial j.val+1)%q ≠ 0)) = true)

private lemma Certificate.sound {lo x : ℕ} (c : Certificate) (hc : c.check lo = true)
    (hl : lo ≤ x) (hu : x ≤ c.last lo) : Excludes x := by
  cases c with
  | block hi p =>
    obtain ⟨ha,hp,hp1,hp2,hmid,hcount⟩ := of_decide_eq_true hc
    rw [tally_correct, Nat.add_sub_of_le hmid] at hcount
    exact block_excludes hl hu (by omega) ⟨(testPrime_correct _).1 hp,hp1,hp2⟩ hcount
  | point p qs =>
    obtain ⟨hp,hcert⟩ := of_decide_eq_true hc
    change x ≤ lo at hu
    obtain rfl := Nat.le_antisymm hu hl
    exact point_excludes qs hp hcert

private def coverage (lo : ℕ) : List Certificate → ℕ
  | [] => lo
  | c :: cs => if c.check lo then coverage (c.last lo + 1) cs else lo

private lemma coverage_sound (cs : List Certificate) (lo x : ℕ) (hl : lo ≤ x)
    (hu : x < coverage lo cs) : Excludes x := by
  induction cs generalizing lo with
  | nil => simp [coverage] at hu; omega
  | cons c cs ih =>
    by_cases hc : c.check lo = true
    · simp only [coverage, hc, if_true] at hu
      by_cases hlast : x ≤ c.last lo
      · exact c.sound hc hl hlast
      · exact ih (c.last lo+1) (by omega) hu
    · simp [coverage, hc] at hu
      omega

private def cover_7_21 : List Certificate :=
  [.point 5 [5], .point 5 [7], .block 9 5,
   .point 7 [7], .point 7 [7], .point 7 [11],
   .block 13 7, .point 11 [11, 13], .point 11 [11],
   .point 11 [11, 13], .point 11 [11], .point 11 [11],
   .point 11 [11], .block 21 11]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_7_21_checked : coverage 7 cover_7_21 = 22 := by decide +kernel

private def cover_22_39 : List Certificate :=
  [.point 13 [13], .point 13 [13], .block 25 13,
   .point 17 [17], .point 17 [17, 19], .point 17 [17, 19],
   .point 17 [17], .point 17 [17], .block 33 17,
   .point 19 [19], .point 19 [19], .block 37 19,
   .point 23 [23], .point 23 [23]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_22_39_checked : coverage 22 cover_22_39 = 40 := by decide +kernel

private def cover_40_58 : List Certificate :=
  [.point 23 [23], .point 23 [23, 29], .point 23 [23],
   .block 45 23, .point 29 [29], .point 29 [29, 31],
   .point 29 [29], .point 29 [29], .point 29 [29, 31],
   .point 29 [29], .point 29 [29], .point 29 [29],
   .block 57 29, .point 31 [31]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_40_58_checked : coverage 40 cover_40_58 = 59 := by decide +kernel

private def cover_59_81 : List Certificate :=
  [.block 61 31, .point 37 [37, 41], .point 37 [37],
   .point 37 [37], .point 37 [37], .point 37 [37],
   .point 37 [37], .point 37 [37], .point 37 [37],
   .block 73 37, .point 41 [41], .point 41 [41],
   .point 41 [41], .block 81 41]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_59_81_checked : coverage 59 cover_59_81 = 82 := by decide +kernel

private def cover_82_106 : List Certificate :=
  [.block 85 43, .point 47 [47], .point 47 [47],
   .point 47 [47], .block 93 47, .point 53 [53],
   .point 53 [53], .point 53 [53], .point 53 [53],
   .point 53 [53], .point 53 [53], .point 53 [53],
   .block 105 53, .point 59 [59]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_82_106_checked : coverage 82 cover_82_106 = 107 := by decide +kernel

private def cover_107_141 : List Certificate :=
  [.point 59 [59], .point 59 [59], .point 59 [59],
   .point 59 [59], .block 117 59, .block 121 61,
   .point 67 [67], .point 67 [67], .point 67 [67],
   .point 67 [67, 71], .point 67 [67], .block 133 67,
   .point 71 [71, 73], .block 141 71]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_107_141_checked : coverage 107 cover_107_141 = 142 := by decide +kernel

private def cover_142_178 : List Certificate :=
  [.block 145 73, .point 79 [79], .point 79 [79],
   .point 79 [79], .point 79 [79], .point 79 [79],
   .block 157 79, .block 165 83, .point 89 [89, 97],
   .point 89 [89], .point 89 [89], .point 89 [89],
   .block 177 89, .point 97 [97]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_142_178_checked : coverage 142 cover_142_178 = 179 := by decide +kernel

private def cover_179_227 : List Certificate :=
  [.point 97 [97], .point 97 [97], .point 97 [97],
   .point 97 [97], .point 97 [97], .point 97 [97],
   .block 193 97, .block 201 101, .block 205 103,
   .block 213 107, .block 217 109, .block 225 113,
   .point 127 [127], .point 127 [127]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_179_227_checked : coverage 179 cover_179_227 = 228 := by decide +kernel

private def cover_228_241 : List Certificate :=
  [.point 127 [127], .point 127 [127, 131], .point 127 [127],
   .point 127 [127, 131], .point 127 [127], .point 127 [127, 131],
   .point 127 [127], .point 127 [127], .point 127 [127],
   .point 127 [127], .point 127 [127], .point 127 [127],
   .point 127 [127], .point 127 [127]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_228_241_checked : coverage 228 cover_228_241 = 242 := by decide +kernel

private def cover_242_325 : List Certificate :=
  [.block 253 127, .block 261 131, .block 273 137,
   .block 277 139, .point 149 [149], .point 149 [149],
   .point 149 [149], .point 149 [149], .point 149 [149],
   .point 149 [149], .block 297 149, .block 301 151,
   .block 313 157, .block 325 163]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_242_325_checked : coverage 242 cover_242_325 = 326 := by decide +kernel

private def cover_326_399 : List Certificate :=
  [.block 333 167, .block 345 173, .block 357 179,
   .block 361 181, .point 191 [191], .point 191 [191, 193],
   .point 191 [191], .point 191 [191], .point 191 [191],
   .block 381 191, .block 393 197, .block 397 199,
   .point 211 [211], .point 211 [211]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_326_399_checked : coverage 326 cover_326_399 = 400 := by decide +kernel

private def cover_400_457 : List Certificate :=
  [.point 211 [211], .point 211 [211], .point 211 [211],
   .point 211 [211], .point 211 [211], .block 421 211,
   .point 223 [223], .point 223 [223, 227], .point 223 [223],
   .point 223 [223], .point 223 [223], .point 223 [223],
   .block 445 223, .block 457 229]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_400_457_checked : coverage 400 cover_400_457 = 458 := by decide +kernel

private def cover_458_590 : List Certificate :=
  [.block 465 233, .block 481 241, .block 501 251,
   .block 513 257, .block 525 263, .block 541 271,
   .block 561 281, .block 565 283, .block 585 293,
   .point 307 [307, 311], .point 307 [307], .point 307 [307],
   .point 307 [307], .point 307 [307]]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_458_590_checked : coverage 458 cover_458_590 = 591 := by decide +kernel

private def cover_591_817 : List Certificate :=
  [.block 613 307, .block 633 317, .point 331 [331],
   .point 331 [331], .point 331 [331], .block 661 331,
   .block 673 337, .block 697 349, .block 717 359,
   .block 733 367, .block 757 379, .block 777 389,
   .block 801 401, .block 817 409]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_591_817_checked : coverage 591 cover_591_817 = 818 := by decide +kernel

private def cover_818_1225 : List Certificate :=
  [.block 841 421, .block 865 433, .block 897 449,
   .block 925 463, .block 957 479, .block 981 491,
   .block 1005 503, .block 1041 521, .block 1045 523,
   .block 1081 541, .block 1113 557, .block 1153 577,
   .block 1185 593, .block 1225 613]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_818_1225_checked : coverage 818 cover_818_1225 = 1226 := by decide +kernel

private def cover_1226_1821 : List Certificate :=
  [.block 1261 631, .block 1305 653, .block 1345 673,
   .block 1381 691, .block 1417 709, .block 1453 727,
   .block 1501 751, .block 1545 773, .block 1593 797,
   .block 1645 823, .block 1677 839, .block 1725 863,
   .block 1773 887, .block 1821 911]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_1226_1821_checked : coverage 1226 cover_1226_1821 = 1822 := by decide +kernel

private def cover_1822_2653 : List Certificate :=
  [.block 1881 941, .block 1941 971, .block 1993 997,
   .block 2041 1021, .block 2101 1051, .block 2137 1069,
   .block 2205 1103, .block 2257 1129, .block 2325 1163,
   .block 2385 1193, .block 2461 1231, .block 2517 1259,
   .block 2593 1297, .block 2653 1327]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_1822_2653_checked : coverage 1822 cover_1822_2653 = 2654 := by decide +kernel

private def cover_2654_3901 : List Certificate :=
  [.block 2733 1367, .block 2817 1409, .block 2905 1453,
   .block 2985 1493, .block 3061 1531, .block 3141 1571,
   .block 3237 1619, .block 3333 1667, .block 3417 1709,
   .block 3517 1759, .block 3621 1811, .block 3721 1861,
   .block 3825 1913, .block 3901 1951]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_2654_3901_checked : coverage 2654 cover_2654_3901 = 3902 := by decide +kernel

private def cover_3902_5685 : List Certificate :=
  [.block 4005 2003, .block 4125 2063, .block 4225 2113,
   .block 4321 2161, .block 4441 2221, .block 4573 2287,
   .block 4701 2351, .block 4833 2417, .block 4953 2477,
   .block 5097 2549, .block 5241 2621, .block 5385 2693,
   .block 5533 2767, .block 5685 2843]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_3902_5685_checked : coverage 3902 cover_3902_5685 = 5686 := by decide +kernel

private def cover_5686_8191 : List Certificate :=
  [.block 5833 2917, .block 6001 3001, .block 6165 3083,
   .block 6337 3169, .block 6517 3259, .block 6693 3347,
   .block 6865 3433, .block 7057 3529, .block 7245 3623,
   .block 7437 3719, .block 7641 3821, .block 7845 3923,
   .block 8053 4027, .block 8191 4099]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
private lemma cover_5686_8191_checked : coverage 5686 cover_5686_8191 = 8192 := by decide +kernel

private lemma finite_cases (x : ℕ) (ha : 7 ≤ x) (hb : x < 8192) : Excludes x := by
  by_cases h7 : x ≤ 21
  · apply coverage_sound cover_7_21 7 x (by omega)
    rw [cover_7_21_checked]
    omega
  by_cases h22 : x ≤ 39
  · apply coverage_sound cover_22_39 22 x (by omega)
    rw [cover_22_39_checked]
    omega
  by_cases h40 : x ≤ 58
  · apply coverage_sound cover_40_58 40 x (by omega)
    rw [cover_40_58_checked]
    omega
  by_cases h59 : x ≤ 81
  · apply coverage_sound cover_59_81 59 x (by omega)
    rw [cover_59_81_checked]
    omega
  by_cases h82 : x ≤ 106
  · apply coverage_sound cover_82_106 82 x (by omega)
    rw [cover_82_106_checked]
    omega
  by_cases h107 : x ≤ 141
  · apply coverage_sound cover_107_141 107 x (by omega)
    rw [cover_107_141_checked]
    omega
  by_cases h142 : x ≤ 178
  · apply coverage_sound cover_142_178 142 x (by omega)
    rw [cover_142_178_checked]
    omega
  by_cases h179 : x ≤ 227
  · apply coverage_sound cover_179_227 179 x (by omega)
    rw [cover_179_227_checked]
    omega
  by_cases h228 : x ≤ 241
  · apply coverage_sound cover_228_241 228 x (by omega)
    rw [cover_228_241_checked]
    omega
  by_cases h242 : x ≤ 325
  · apply coverage_sound cover_242_325 242 x (by omega)
    rw [cover_242_325_checked]
    omega
  by_cases h326 : x ≤ 399
  · apply coverage_sound cover_326_399 326 x (by omega)
    rw [cover_326_399_checked]
    omega
  by_cases h400 : x ≤ 457
  · apply coverage_sound cover_400_457 400 x (by omega)
    rw [cover_400_457_checked]
    omega
  by_cases h458 : x ≤ 590
  · apply coverage_sound cover_458_590 458 x (by omega)
    rw [cover_458_590_checked]
    omega
  by_cases h591 : x ≤ 817
  · apply coverage_sound cover_591_817 591 x (by omega)
    rw [cover_591_817_checked]
    omega
  by_cases h818 : x ≤ 1225
  · apply coverage_sound cover_818_1225 818 x (by omega)
    rw [cover_818_1225_checked]
    omega
  by_cases h1226 : x ≤ 1821
  · apply coverage_sound cover_1226_1821 1226 x (by omega)
    rw [cover_1226_1821_checked]
    omega
  by_cases h1822 : x ≤ 2653
  · apply coverage_sound cover_1822_2653 1822 x (by omega)
    rw [cover_1822_2653_checked]
    omega
  by_cases h2654 : x ≤ 3901
  · apply coverage_sound cover_2654_3901 2654 x (by omega)
    rw [cover_2654_3901_checked]
    omega
  by_cases h3902 : x ≤ 5685
  · apply coverage_sound cover_3902_5685 3902 x (by omega)
    rw [cover_3902_5685_checked]
    omega
  apply coverage_sound cover_5686_8191 5686 x (by omega)
  rw [cover_5686_8191_checked]
  omega

/-- Dusart's 1999 prime interval, specialized to integer left endpoints. -/
def H1 : Prop := ∀ z : ℕ, 4096 ≤ z → ∃ p : ℕ, p.Prime ∧ z ≤ p ∧
  (p : ℝ) ≤ z + (z : ℝ)/(2*(Real.log z)^2)

/-- Rosser and Schoenfeld (1962), Corollary 3, inequality (3.8).
The cardinality is exactly π(2t) - π(t). -/
def H2 : Prop := ∀ t : ℕ, 4096 ≤ t →
  3*(t : ℝ)/(5*Real.log t) < (((Nat.primesLE (2*t) \ Nat.primesLE t).card : ℕ) : ℝ)

lemma log_bounds {t : ℕ} (ht : 4096 ≤ t) :
    6 ≤ Real.log t ∧ 32 * Real.log t ≤ t := by
  have htR : (4096 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have ha := Real.log_le_log (by norm_num : (0 : ℝ) < 2^12)
    (show (2:ℝ)^12 ≤ t by norm_num; exact ht)
  rw [Real.log_pow] at ha
  norm_num only [Nat.cast_ofNat] at ha
  have h64 : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    convert Real.log_pow (2:ℝ) 6 using 1 <;> norm_num
  have hb := Real.log_le_sub_one_of_pos (show 0 < (t:ℝ)/64 by positivity)
  rw [Real.log_div (ne_of_gt htpos) (by norm_num), h64] at hb
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma large_cases (short : H1) (count : H2) {x : ℕ} (hx : 8192 ≤ x) : Excludes x := by
  intro d n hd h
  let t := x/2
  have ht : 4096 ≤ t := by dsimp [t]; omega
  have htx : 2*t ≤ x ∧ x ≤ 2*t+1 := by dsimp [t]; omega
  have htR : (4096 : ℝ) ≤ t := by exact_mod_cast ht
  let L := Real.log (t : ℝ)
  let L' := Real.log ((t : ℝ)+1)
  obtain ⟨hL, hLu⟩ := log_bounds ht
  change 6 ≤ L at hL
  change 32*L ≤ t at hLu
  have hLP : L ≤ L' := Real.log_le_log (by linarith) (by linarith)
  obtain ⟨p, hp, htp, hgap⟩ := short (t+1) (by omega)
  push_cast at hgap
  change (p:ℝ) ≤ (t+1 : ℝ) + (t+1 : ℝ)/(2*L'^2) at hgap
  have hpg : (0:ℝ) ≤ (p:ℝ)-(t+1) := by
    apply sub_nonneg.mpr
    exact_mod_cast htp
  have hprod : ((p:ℝ)-(t+1))*(2*L'^2) ≤ t+1 :=
    (le_div_iff₀ (by
      have hpos : 0 < L' := by linarith
      positivity)).mp (by linarith)
  have hsquare : 12*L ≤ 2*L'^2 := by nlinarith [mul_nonneg (show 0 ≤ L'-6 by linarith) (show 0 ≤ L' by linarith)]
  have hsmall := (mul_le_mul_of_nonneg_left hsquare hpg).trans hprod
  have hsmall' := (mul_le_mul_of_nonneg_left (show 72 ≤ 12*L by linarith) hpg).trans hsmall
  have hpuR : (p:ℝ) ≤ 2*t := by linarith
  have hpu : p ≤ 2*t := by exact_mod_cast hpuR
  have hy := double_prime_above hp (by omega : p ≤ x) (by omega : x < 2*p) h
  let s := Nat.primesLE (2*t) \ Nat.primesLE t
  have hcount := count t ht
  change 3*(t:ℝ)/(5*L) < (s.card:ℝ) at hcount
  have hcount' := (div_lt_iff₀ (by linarith : 0 < 5*L)).mp hcount
  have hdR : (d:ℝ) ≤ 2*(p:ℝ)-2*(t:ℝ) := by
    have hn : d+2*t ≤ 2*p := by omega
    have hr : (d:ℝ)+2*(t:ℝ) ≤ 2*(p:ℝ) := by exact_mod_cast hn
    linarith
  have hw := mul_le_mul_of_nonneg_right hdR (show 0 ≤ 10*L by linarith)
  have hmanyR : 2*(d:ℝ) < s.card := by
    by_contra! hh
    have bad := mul_le_mul_of_nonneg_right hh (show 0 ≤ 5*L by linarith)
    nlinarith
  have hmany : 2*d < s.card := by exact_mod_cast hmanyR
  apply count_contra (by omega) (by omega) s _ (by omega) h
  intro q hq
  obtain ⟨hmem, hnmem⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hu, hprime⟩ := Nat.mem_primesLE.mp hmem
  have hl : t < q := by
    by_contra! hle
    exact hnmem (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
  exact ⟨hprime, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a151819_R1.H2 := by
  intro h1 h2 x y n hx hxy h
  have he : Excludes x := by
    by_cases hsmall : x < 8192
    · exact finite_cases x hx hsmall
    · exact large_cases h1 h2 (by omega)
  exact he (y-x) n (by omega) (by rwa [show x + (y-x) = y by omega])

end OMA.R_oeis_a151819_R1_H2_R2
