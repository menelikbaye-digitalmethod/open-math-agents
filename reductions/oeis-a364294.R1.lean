import OMAStatements.S_oeis_a364294
import Mathlib

/-!
A reduction of Antti Karttunen's conjecture about odd fixed points of A163511.
The binary-runs product formula is already recorded at OEIS A163511 and A364294.
Reading the binary digits classifies the images with one or two distinct prime factors.
Bertrand's postulate excludes other fixed prime powers. A binomial-coefficient bound
for the prime-counting function excludes all odd semiprimes. The finite enumeration
then excludes all two-prime images with i+j below 14. See `proper_product_of_fixed`.
Source: https://oeis.org/A364294
Credit: @vick33
-/

namespace OMA.R_oeis_a364294_R1

open OMA.S_oeis_a364294

private noncomputable abbrev P (i : ℕ) := Nat.nth Nat.Prime i

private lemma prime_P (i : ℕ) : (P i).Prime := Nat.prime_nth_prime i

private lemma P_mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma shifted_P (i : ℕ) : (P i).primeCounting = i + 1 :=
  Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i

private lemma shift_pow (i e : ℕ) : primeShift (P i ^ e) = P (i + 1) ^ e := by
  unfold primeShift
  rw [(prime_P i).factorization_pow, Finsupp.prod_single_index (by simp), shifted_P]

private lemma shift_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeShift (x*y) = primeShift x * primeShift y := by
  unfold primeShift
  rw [Nat.factorization_mul hx hy]
  exact Finsupp.prod_add_index' (by simp) (by simp [pow_add])

private lemma shift_pos (n : ℕ) : 0 < primeShift n := by
  unfold primeShift
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  exact Finset.prod_pos fun p _ => pow_pos (prime_P _).pos _

private lemma shift_dvd {i n : ℕ} (hn : n ≠ 0) (h : P i ∣ n) : P (i+1) ∣ primeShift n := by
  obtain ⟨q,rfl⟩ := h
  rw [shift_mul (prime_P i).ne_zero (by rintro rfl; simp at hn)]
  have he : primeShift (P i) = P (i+1) := by simpa using shift_pow i 1
  rw [he]
  exact dvd_mul_right _ _

/-- Append exactly t one-bits to the right of n. -/
private def ones (n : ℕ) : ℕ → ℕ
  | 0 => n
  | t+1 => 2 * ones n t + 1

private lemma ones_add (n t : ℕ) : ones n t + 1 = 2^t * (n+1) := by
  induction t with
  | zero => simp [ones]
  | succ t ih => simp only [ones, pow_succ]; nlinarith

private inductive Shape : ℕ → ℕ → Prop
  | one (a i : ℕ) : Shape (ones (2^a) i) (P i ^ (a+1))
  | two (a i b j : ℕ) (hi : 0 < i) (hb : 0 < b) :
      Shape (ones (2^b * ones (2^a) i) j) (P (i+j) ^ (a+1) * P j ^ b)
  | three {n s i j k : ℕ} (hij : i < j) (hjk : j < k)
      (hi : P i ∣ s) (hj : P j ∣ s) (hk : P k ∣ s) : Shape n s

private lemma zero_step {n s : ℕ} (hs : Shape n s) : Shape (2*n) (2*s) := by
  cases hs with
  | one a i =>
    cases i with
    | zero =>
      simpa [ones, P, pow_succ, mul_comm, mul_left_comm, mul_assoc]
        using Shape.one (a+1) 0
    | succ i =>
      simpa [ones, P, mul_comm] using Shape.two a (i+1) 1 0 (by omega) (by omega)
  | two a i b j hi hb =>
    cases j with
    | zero =>
      simpa [ones, P, pow_succ, mul_comm, mul_left_comm, mul_assoc]
        using Shape.two a i (b+1) 0 hi (by omega)
    | succ j =>
      apply Shape.three (i := 0) (j := j+1) (k := i+(j+1)) (by omega) (by omega)
      · simp [P]
      · exact dvd_trans (dvd_pow_self _ (by omega : b ≠ 0))
          (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))
      · exact dvd_trans (dvd_pow_self _ (by omega : a+1 ≠ 0))
          (dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _))
  | three hij hjk hi hj hk =>
    exact Shape.three hij hjk (dvd_trans hi (dvd_mul_left _ _))
      (dvd_trans hj (dvd_mul_left _ _)) (dvd_trans hk (dvd_mul_left _ _))

private lemma one_step {n s : ℕ} (hs : Shape n s) (hpos : s ≠ 0) :
    Shape (2*n+1) (primeShift s) := by
  cases hs with
  | one a i => simpa only [ones, shift_pow] using Shape.one a (i+1)
  | two a i b j hi hb =>
    rw [shift_mul (pow_ne_zero _ (prime_P _).ne_zero) (pow_ne_zero _ (prime_P _).ne_zero)]
    simpa only [ones, shift_pow, Nat.add_assoc] using Shape.two a i b (j+1) hi hb
  | three hij hjk hi hj hk =>
    exact Shape.three (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hjk)
      (shift_dvd hpos hi) (shift_dvd hpos hj) (shift_dvd hpos hk)

private lemma classify (n : ℕ) (hn : 0 < n) : 0 < A163511 n ∧ Shape n (A163511 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      constructor
      · simp [A163511]
      · simpa [ones, P, A163511] using Shape.one 0 0
    | m+2 =>
      obtain ⟨hpos,hs⟩ := ih ((m+2)/2) (by omega) (by omega)
      rw [A163511]
      split
      next he =>
        constructor
        · positivity
        · convert zero_step hs using 1; omega
      next he =>
        constructor
        · exact shift_pos _
        · convert one_step hs hpos.ne' using 1; omega

private lemma odd_quotient {x : ℕ} (hx : Odd x) (t : ℕ) :
    ∃ c : ℕ, Odd c ∧ x^(2*t+1)+1 = (x+1)*c := by
  obtain ⟨d,rfl⟩ := hx
  induction t with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ t ih =>
    obtain ⟨c, ⟨r,hr⟩, he⟩ := ih
    let u := (2*d+1)^(2*t+1)
    refine ⟨2*(u*d)+c, ⟨u*d+r, by omega⟩, ?_⟩
    rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add]
    dsimp [u]
    linear_combination he

private lemma two_power_dvd {x e i : ℕ} (hi : 2 ≤ i) (hx : Odd x)
    (h : 2^i ∣ x^e+1) : 2^i ∣ x+1 := by
  rcases Nat.even_or_odd e with ⟨t,ht⟩ | ⟨t,rfl⟩
  · have hfour : 4 ∣ (x^t)^2 + 1 := by
      have htwo : (2:ℕ)^2 ∣ 2^i := pow_dvd_pow 2 hi
      have he : e = t*2 := by omega
      simpa [he, pow_mul] using dvd_trans htwo h
    obtain ⟨a,ha⟩ := hfour
    rcases Nat.even_or_odd (x^t) with ⟨b,hb⟩ | ⟨b,hb⟩ <;>
      rw [hb] at ha <;> ring_nf at ha <;> omega
  · obtain ⟨c,hc,he⟩ := odd_quotient hx t
    rw [he] at h
    exact ((Nat.coprime_two_left.mpr hc).pow_left i).dvd_of_dvd_mul_right h

private lemma next_P_le (i : ℕ) : P (i+1) ≤ 2 * P i := by
  obtain ⟨q,hq,hi,h2⟩ := Nat.exists_prime_lt_and_le_two_mul (P i) (prime_P i).ne_zero
  have he : P (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hij : i < Nat.count Nat.Prime q := P_mono.lt_iff_lt.mp (by rw [he]; exact hi)
  exact (P_mono.monotone hij).trans (by rw [he]; exact h2)

private lemma P_bound (i : ℕ) (hi : 4 ≤ i) : P i + 1 < 2^i := by
  induction i, hi using Nat.le_induction with
  | base => norm_num [P]
  | succ i hi ih =>
    have := next_P_le i
    rw [pow_succ]
    omega

private lemma fixed_one (a i : ℕ) (h : P i^(a+1) = ones (2^a) i) :
    ones (2^a) i = 3 := by
  have he := ones_add (2^a) i
  rw [← h] at he
  by_cases hi : 4 ≤ i
  · have hodd : Odd (P i) := (prime_P i).odd_of_ne_two (by
      have := Nat.add_two_le_nth_prime i
      change i + 2 ≤ P i at this
      omega)
    have hd := two_power_dvd (by omega : 2 ≤ i) hodd (Dvd.intro _ he.symm)
    have := Nat.le_of_dvd (by positivity) hd
    have := P_bound i hi
    omega
  · have hlt : i < 4 := by omega
    interval_cases i
    · simp [ones, P, pow_succ] at h ⊢
    · cases a with
      | zero => decide
      | succ a =>
        have hle : (2:ℕ)^a ≤ 3^a := Nat.pow_le_pow_left (by decide) _
        have hp : 0 < (2:ℕ)^a := by positivity
        simp [P, pow_succ] at he
        nlinarith
    · have hmod := two_power_dvd (i:=2) (by decide) (show Odd (P 2) by simp [P]; decide)
          (Dvd.intro _ he.symm)
      norm_num [P] at hmod
    · cases a with
      | zero => norm_num [P] at he
      | succ a =>
        have hle : (2:ℕ)^a ≤ 7^a := Nat.pow_le_pow_left (by decide) _
        have hp : 0 < (2:ℕ)^a := by positivity
        simp [P, pow_succ] at he
        nlinarith

private lemma count_bound (t : ℕ) :
    2^t ≤ t + 1 + t * Nat.primeCounting (2^t) := by
  have hpos : 0 < (2:ℕ)^t := by positivity
  have hlcm : Nat.lcmUpto (2^t) ≤ (2^t)^Nat.primeCounting (2^t) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => Nat.pow_log_le_self p hpos.ne'
  have he : (2:ℕ)^(2^t) ≤ 2^(t+1 + t*Nat.primeCounting (2^t)) := by
    rw [pow_add, pow_mul]
    exact (Chebyshev.two_pow_le_mul_lcmUpto _).trans <| Nat.mul_le_mul
      (by rw [pow_succ]; omega) hlcm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp he

private lemma quadratic_bound {t : ℕ} (h : 7 ≤ t) : t+1+t*(2*t+1) < 2^t := by
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [pow_succ]; nlinarith

private lemma square_P {s : ℕ} (hs : 14 ≤ s) : P s ^ 2 ≤ 2^s := by
  let t := s/2
  have ht : 7 ≤ t := by dsimp [t]; omega
  have hk : 2*t+1 < Nat.primeCounting (2^t) := by
    by_contra! hn
    have := count_bound t
    have := quadratic_bound ht
    nlinarith [Nat.mul_le_mul_left t hn]
  have hprime : P (2*t+1) < 2^t+1 := Nat.nth_lt_of_lt_count hk
  have hst : s ≤ 2*t+1 := by dsimp [t]; omega
  have hts : t*2 ≤ s := by dsimp [t]; omega
  calc
    P s ^ 2 ≤ (2^t)^2 := Nat.pow_le_pow_left ((P_mono.monotone hst).trans (by omega)) _
    _ = 2^(t*2) := (pow_mul _ _ _).symm
    _ ≤ 2^s := Nat.pow_le_pow_right (by decide) hts

private def primesTo43 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]

private lemma P_small (s : Fin 14) : P s = primesTo43[s.val]! := by
  have table : ∀ k : Fin 14, Nat.Prime primesTo43[k.val]! ∧
      Nat.count Nat.Prime primesTo43[k.val]! = k.val := by decide
  obtain ⟨hp,he⟩ := table s
  exact (congrArg P he).symm.trans (Nat.nth_count hp)

private lemma one_zero_not_fixed (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    P (i+j) * P j ≠ ones (2 * ones 1 i) j := by
  by_cases h : i+j < 14
  · have table : ∀ u v : Fin 14, 0 < u.val → 0 < v.val → u.val+v.val < 14 →
        primesTo43[u.val+v.val]! * primesTo43[v.val]! ≠ ones (2*ones 1 u.val) v.val := by
      decide
    rw [P_small ⟨i+j,h⟩, P_small ⟨j,by omega⟩]
    exact table ⟨i,by omega⟩ ⟨j,by omega⟩ hi hj h
  · intro he
    have hsq := square_P (by omega : 14 ≤ i+j)
    have hlt : P (i+j) * P j ≤ 2^(i+j) := by
      exact (Nat.mul_le_mul_left _ (P_mono.monotone (by omega : j ≤ i+j))).trans
        (by simpa [pow_two] using hsq)
    have h1 := ones_add 1 i
    have h2 := ones_add (2*ones 1 i) j
    have hjpos : 0 < (2:ℕ)^j := by positivity
    have hipos : 0 < (2:ℕ)^i := by positivity
    rw [pow_add, he] at hlt
    nlinarith [Nat.mul_le_mul_left (2^j) (show 2^i ≤ ones 1 i by omega)]

private def testedBinaryRun (i j a b : ℕ) : Bool :=
  primesTo43[i+j]!^(a+1) * primesTo43[j]!^b !=
    ones (2^b*ones (2^a) i) j

private def testRuns (i : ℕ) : Bool :=
  (List.range (14-i)).all fun j =>
    i == 0 || j == 0 || (List.range (2*(i+j))).all fun a =>
      (List.range (2*(i+j)-a)).all fun b => b == 0 || testedBinaryRun i j a b

set_option maxRecDepth 4096 in
private lemma checkedRuns : ∀ i : Fin 14, testRuns i = true := by decide +kernel

private lemma two_prime_prefix {a i b j : ℕ} (hi : 0 < i) (hb : 0 < b) (hj : 0 < j)
    (hs : i+j < 14) (hbound : a+b+1 < 2*(i+j)) :
    P (i+j)^(a+1)*P j^b ≠ ones (2^b*ones (2^a) i) j := by
  have h := checkedRuns ⟨i,by omega⟩
  simp only [testRuns, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Nat.ne_of_gt hi, false_or] at h
  have hto := h j (by omega)
  have hd := (hto.resolve_left (by omega)) a (by omega) b (by omega)
  rw [P_small ⟨i+j,hs⟩, P_small ⟨j,by omega⟩]
  simpa [testedBinaryRun, Nat.ne_of_gt hb] using hd

private lemma ends_one {b m j : ℕ} (hb : 0 < b) (ho : Odd (ones (2^b*m) j)) :
    0 < j := by
  cases j with
  | succ => omega
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨t,ht⟩ := ho
      simp only [ones, pow_succ] at ht
      ring_nf at ht
      omega

private lemma input_bound (a i b j : ℕ) :
    ones (2^b*ones (2^a) i) j < 2^(a+b+1) * 2^(i+j) := by
  have ha : 0 < (2:ℕ)^a := by positivity
  have hb : 0 < (2:ℕ)^b := by positivity
  have hm : ones (2^a) i + 1 ≤ 2^i * (2^a * 2) := by
    rw [ones_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have hmid : 2^b * ones (2^a) i + 1 ≤ 2^b * (2^i * (2^a * 2)) := by
    nlinarith [Nat.mul_le_mul_left (2^b) hm]
  have hs := Nat.mul_le_mul_left (2^j) hmid
  rw [← ones_add] at hs
  simpa only [pow_add, pow_one, mul_comm, mul_left_comm, mul_assoc]
    using (Nat.lt_of_succ_le hs)

private lemma base_three_bound {z r : ℕ} (h : 2*r ≤ z) : 2^z * 2^r ≤ 3^z := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  calc
    (2:ℕ)^(2*r+w) * 2^r = 2^(3*r+w) := by rw [← pow_add]; congr 1; omega
    _ ≤ 3^(2*r+w) := by
      simp only [pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

private lemma two_bound {a i b j : ℕ} (hj : 0 < j)
    (he : P (i+j)^(a+1) * P j^b = ones (2^b*ones (2^a) i) j) :
    a+b+1 < 2*(i+j) := by
  by_contra! hh
  have hp : 3 ≤ P j := by simpa [P] using P_mono.monotone (show 1 ≤ j by omega)
  have hq : 3 ≤ P (i+j) := hp.trans (P_mono.monotone (by omega))
  have hlow : (3:ℕ)^(a+b+1) ≤ P (i+j)^(a+1)*P j^b := by
    rw [show a+b+1 = (a+1)+b by omega, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.pow_le_pow_left hp _)
  exact (input_bound a i b j).not_ge ((base_three_bound hh).trans (hlow.trans he.le))

private lemma alternatives {n s : ℕ} (shape : Shape n s) (ho : Odd n) (he : s = n) :
    n = 3 ∨
    (∃ a i b j : ℕ, 0 < i ∧ 0 < b ∧ 0 < j ∧ 14 ≤ i+j ∧ 2 ≤ a+b ∧ a+b+1 < 2*(i+j) ∧
      n = ones (2^b*ones (2^a) i) j ∧ n = P (i+j)^(a+1) * P j^b) ∨
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p ∣ n ∧ q ∣ n ∧ r ∣ n := by
  cases shape with
  | one a i => exact Or.inl (fixed_one a i he)
  | two a i b j hi hb =>
    have hj := ends_one hb ho
    have hab : 2 ≤ a+b := by
      by_contra! h
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 1 := by omega
      exact one_zero_not_fixed i j hi hj (by simpa using he)
    have hbound := two_bound hj he
    have hsum : 14 ≤ i+j := by
      by_contra! hs
      exact two_prime_prefix hi hb hj hs hbound he
    exact Or.inr (Or.inl ⟨a,i,b,j,hi,hb,hj,hsum,hab,hbound,rfl,he.symm⟩)
  | three hij hjk hi hj hk =>
    exact Or.inr (Or.inr ⟨_,_,_,prime_P _, prime_P _, prime_P _,P_mono hij,P_mono hjk,
      he ▸ hi,he ▸ hj,he ▸ hk⟩)

/-- Every further odd fixed point has a proper divisor which is a product of two distinct primes.
In particular no prime power and no semiprime can be a further odd fixed point. -/
theorem proper_product_of_fixed {n : ℕ} (ho : Odd n) (hf : A163511 n = n) (hn : n ≠ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p*q ∣ n ∧ p*q < n := by
  have hpos : 0 < n := by obtain ⟨t,ht⟩ := ho; omega
  rcases alternatives (classify n hpos).2 ho hf with h | h | h
  · exact (hn h).elim
  · obtain ⟨a,i,b,j,hi,hb,hj,_,hab,_,_,hs⟩ := h
    let p := P j
    let q := P (i+j)
    have hp : p.Prime := prime_P _
    have hq : q.Prime := prime_P _
    have hpq : p < q := P_mono (by omega : j < i+j)
    have hpd : p ∣ p^b := dvd_pow_self p (by omega)
    have hqd : q ∣ q^(a+1) := dvd_pow_self q (by omega)
    refine ⟨p,q,hp,hq,hpq,?_,?_⟩
    · rw [hs, mul_comm p q]
      exact Nat.mul_dvd_mul hqd hpd
    · rw [hs, mul_comm p q]
      have hpl : p ≤ p^b := Nat.le_of_dvd (pow_pos hp.pos b) hpd
      have hql : q ≤ q^(a+1) := Nat.le_of_dvd (pow_pos hq.pos _) hqd
      by_cases ha : a = 0
      · have hlt : p < p^b := by
          simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < b by omega)
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hq.pos) (Nat.mul_le_mul_right _ hql)
      · have hlt : q < q^(a+1) := by
          simpa using Nat.pow_lt_pow_right hq.one_lt (show 1 < a+1 by omega)
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt hp.pos) (Nat.mul_le_mul_left _ hpl)
  · obtain ⟨p,q,r,hp,hq,hr,hpq,hqr,hpdiv,hqdiv,hrdiv⟩ := h
    have hco : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hd =>
      hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    have hd := hco.mul_dvd_of_dvd_of_dvd hpdiv hqdiv
    refine ⟨p,q,hp,hq,hpq,hd,lt_of_le_of_ne (Nat.le_of_dvd hpos hd) ?_⟩
    intro he
    rw [← he] at hrdiv
    rcases hr.dvd_mul.mp hrdiv with h | h
    · exact (hpq.trans hqr).ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h).symm
    · exact hqr.ne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm

/-- Exclude the remaining two-prime products by an explicit equation for binary runs.
For fixed i and j only finitely many exponent pairs require examination. -/
def H1 : Prop := ∀ a i b j : ℕ, 0 < i → 0 < b → 0 < j → 14 ≤ i+j → 2 ≤ a+b →
  a+b+1 < 2*(i+j) → Nat.nth Nat.Prime (i+j)^(a+1) * Nat.nth Nat.Prime j^b ≠
    2^j * (2^b * (2^i * (2^a+1) - 1) + 1) - 1

/-- Exclude the odd fixed points having at least three distinct prime factors. -/
def H2 : Prop := ∀ n p q r : ℕ, Odd n → p.Prime → q.Prime → r.Prime → p < q → q < r →
  p ∣ n → q ∣ n → r ∣ n → A163511 n ≠ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364294.main := by
  intro h1 h2 n ho hle hsub
  have hf : A163511 n = n := by omega
  have hpos : 0 < n := by obtain ⟨t,ht⟩ := ho; omega
  rcases alternatives (classify n hpos).2 ho hf with h | h | h
  · exact h
  · obtain ⟨a,i,b,j,hi,hb,hj,hsum,hab,hbound,hin,hout⟩ := h
    have first : ones (2^a) i = 2^i * (2^a+1) - 1 := by
      have := ones_add (2^a) i
      omega
    have outer : ones (2^b*ones (2^a) i) j = 2^j*(2^b*ones (2^a) i+1)-1 := by
      have := ones_add (2^b*ones (2^a) i) j
      omega
    apply (h1 a i b j hi hb hj hsum hab hbound ?_).elim
    change P (i+j)^(a+1)*P j^b = _
    rw [← hout, hin, outer, first]
  · obtain ⟨p,q,r,hp,hq,hr,hpq,hqr,hpdiv,hqdiv,hrdiv⟩ := h
    exact (h2 n p q r ho hp hq hr hpq hqr hpdiv hqdiv hrdiv hf).elim

end OMA.R_oeis_a364294_R1
