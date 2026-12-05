import OMAStatements.S_oeis_a018188

open OMA.S_oeis_a018188

namespace OMA.A018188

/-- Binary modular exponentiation with a bound on the number of digits. -/
private def modPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | t + 1, a, k =>
    let b := modPow p t (a * a % p) (k / 2)
    if k == 0 then 1 % p else if k % 2 == 0 then b else a * b % p

-- adapted from `cast_modPow` in oeis-a341541.lean
private lemma cast_modPow (p t a k : ℕ) (hk : k < 2 ^ t) :
    (modPow p t a k : ZMod p) = (a : ZMod p) ^ k := by
  induction t generalizing a k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, modPow, ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at hk
    by_cases h0 : k = 0
    · simp [h0, modPow, ZMod.natCast_mod]
    have hhalf := ih (a * a % p) (k / 2) (by omega)
    have hpow : k = 2 * (k / 2) + k % 2 := by omega
    have hrec : (modPow p t (a * a % p) (k / 2) : ZMod p) =
        (a : ZMod p) ^ (2 * (k / 2)) := by
      rw [hhalf, pow_mul]
      simp [ZMod.natCast_mod, pow_two]
    conv_rhs => rw [hpow, pow_add]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;>
      simp [modPow, h0, h, hrec, ZMod.natCast_mod, mul_comm]

private def powerIsOne (p a k : ℕ) : Bool :=
  modPow p 74 a k % p == 1 % p

-- adapted from `test_iff` in oeis-a341541.lean
private lemma powerIsOne_iff (p a k : ℕ) (hk : k < 2 ^ 74) :
    powerIsOne p a k = true ↔ (a : ZMod p) ^ k = 1 := by
  rw [← cast_modPow p 74 a k hk]
  simpa only [powerIsOne, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (modPow p 74 a k) 1 p).symm

/-- The primes needed to factor the predecessors of the listed numbers. -/
private def smallPrimes : List ℕ :=
  [2, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157,
   173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337,
   349, 353, 373, 389, 397, 401, 409, 421, 433, 449, 457, 461, 509, 521, 541,
   557, 569, 577, 593, 601, 613, 617, 641, 653, 661, 673, 677, 701, 709, 733,
   757, 761, 769, 773, 797, 809, 821, 829, 853, 857, 877, 881, 929, 937, 941,
   953, 977, 997, 1009, 1013, 1021, 1033, 1049, 1061, 1069, 1093, 1097, 1109,
   1117, 1129, 1153, 1181, 1193, 1201, 1213, 1217, 1229, 1237, 1249]

set_option maxRecDepth 4096 in
private lemma smallPrimes_prime {q : ℕ} (hq : q ∈ smallPrimes) : q.Prime := by
  have h : smallPrimes.all (fun q => decide q.Prime) = true := by
    norm_num [smallPrimes, List.all_cons, Bool.and_eq_true]
  simpa using List.all_eq_true.mp h q hq

private def predecessorFactors (p : ℕ) : List ℕ :=
  let fs := smallPrimes.filter (fun q => (p - 1) % q == 0)
  fs ++ fs.filter (fun q => (p - 1) % (q * q) == 0)

private def validCertificate (p a : ℕ) : Bool :=
  let fs := predecessorFactors p
  ((p - 1) < 2 ^ 74 : Bool) && (fs.prod == p - 1) &&
    powerIsOne p a (p - 1) && fs.all (fun q => !(powerIsOne p a ((p - 1) / q)))

-- adapted from `certificate` in oeis-a341541.lean
private lemma prime_of_certificate {p a : ℕ} (h : validCertificate p a = true) : p.Prime := by
  simp only [validCertificate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hsize, hprod⟩, hfull⟩, hproper⟩ := h
  apply lucas_primality p (a : ZMod p) ((powerIsOne_iff _ _ _ hsize).mp hfull)
  intro q hq hqd he
  have hmem : q ∈ predecessorFactors p := by
    apply mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    · intro b hb
      apply Nat.prime_iff.mp (smallPrimes_prime ?_)
      rcases List.mem_append.mp hb with hb | hb
      · exact (List.mem_filter.mp hb).1
      · exact (List.mem_filter.mp (List.mem_filter.mp hb).1).1
    · rwa [hprod]
  have hbad := List.all_eq_true.mp hproper q hmem
  have hgood := (powerIsOne_iff p a ((p - 1) / q)
    ((Nat.div_le_self _ _).trans_lt hsize)).mpr he
  simp [hgood] at hbad

private def hasCertificate (p : ℕ) : Bool :=
  validCertificate p 2 || validCertificate p 5 || validCertificate p 6

private lemma all_of_take_drop {α : Type} (f : α → Bool) (l : List α) (k : ℕ)
    (h₁ : (l.take k).all f = true) (h₂ : (l.drop k).all f = true) : l.all f = true := by
  rw [← List.take_append_drop k l, List.all_append, h₁, h₂, Bool.and_self]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private lemma allCertificates : primeList.all hasCertificate = true := by
  have hslice (j : ℕ) (hj : j < 64) :
      ((primeList.drop (32 * j)).take 32).all hasCertificate = true := by
    interval_cases j <;> decide +kernel
  have h (k : ℕ) (hk : k ≤ 64) :
      (primeList.drop (32 * (64 - k))).all hasCertificate = true := by
    induction k with
    | zero =>
      decide +kernel
    | succ k ih =>
      apply all_of_take_drop hasCertificate _ 32
      · exact hslice _ (by omega)
      · rw [List.drop_drop, show 32 * (64 - (k + 1)) + 32 = 32 * (64 - k) by omega]
        exact ih (by omega)
  simpa using h 64 (by decide)

private lemma primeList_prime {p : ℕ} (hp : p ∈ primeList) : p.Prime := by
  have hp' := List.all_eq_true.mp allCertificates p hp
  simp only [hasCertificate, Bool.or_eq_true] at hp'
  rcases hp' with (h | h) | h <;> exact prime_of_certificate h

private lemma jacobi_five {n : ℕ} (hn : Odd n) (h5 : n % 5 = 2 ∨ n % 5 = 3) :
    jacobiSym 5 n = -1 := by
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl,
    jacobiSym.quadratic_reciprocity_one_mod_four (by decide : 5 % 4 = 1) hn]
  rcases h5 with h | h
  · rw [jacobiSym.mod_left' (a₂ := 2) (by omega : (n : ℤ) % 5 = 2 % 5)]
    norm_num [jacobiSym]
  · rw [jacobiSym.mod_left' (a₂ := 3) (by omega : (n : ℤ) % 5 = 3 % 5)]
    norm_num [jacobiSym]

private lemma product_jacobi {l : List ℕ}
    (hl : ∀ p ∈ l, p % 8 = 3 ∧ (p % 5 = 2 ∨ p % 5 = 3)) :
    jacobiSym 5 l.prod = (-1) ^ l.length := by
  rw [jacobiSym.list_prod_right (fun p hp => by have := (hl p hp).1; omega)]
  have h : (l.map (jacobiSym 5)).prod = (-1 : ℤ) ^ l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp := hl p List.mem_cons_self
      have hodd : Odd p := Nat.odd_iff.mpr (by omega)
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      rw [jacobi_five hodd hp.2, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
  exact h

private lemma product_mod_eight {l : List ℕ} (h : ∀ p ∈ l, p % 8 = 3) :
    (l.prod : ZMod 8) = 3 ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : (p : ZMod 8) = 3 :=
      (ZMod.natCast_eq_natCast_iff' p 3 8).mpr (h p List.mem_cons_self)
    simp only [List.prod_cons, List.length_cons, Nat.cast_mul, pow_succ']
    rw [hp, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private lemma prod_dvd_of_prime_dvd {l : List ℕ} {m : ℕ} (hn : l.Nodup)
    (hp : ∀ p ∈ l, p.Prime) (hd : ∀ p ∈ l, p ∣ m) : l.prod ∣ m := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    have hprime := hp p List.mem_cons_self
    have hprime' : ∀ q ∈ l, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hc : p.Coprime l.prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro q hq
      apply (hprime.coprime_iff_not_dvd).mpr
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hprime (hprime' q hq)).mp hdiv
      exact hnot (he ▸ hq)
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd (hd p List.mem_cons_self)
      (ih hnd hprime' (fun q hq => hd q (List.mem_cons_of_mem _ hq)))

private lemma proper_sublist_prod {l L : List ℕ} (h : l.Sublist L)
    (hlt : l.length < L.length) (hmin : ∀ a ∈ L, 5000 ≤ a) :
    5000 * l.prod ≤ L.prod := by
  induction h with
  | slnil => simp at hlt
  | @cons l L a h ih =>
    rw [List.prod_cons]
    apply Nat.mul_le_mul (hmin a List.mem_cons_self)
    exact h.prod_le_prod' (fun b hb => (by decide : 1 ≤ 5000).trans
      (hmin b (List.mem_cons_of_mem _ hb)))
  | @cons_cons l L a h ih =>
    rw [List.prod_cons, List.prod_cons, mul_left_comm]
    exact Nat.mul_le_mul_left _ (ih (by simpa using hlt)
      (fun b hb => hmin b (List.mem_cons_of_mem _ hb)))

private lemma lucas_eq (k : ℕ) :
    lucas (-1) 2 1 k = 2 * (Nat.fib (k + 1) : ℤ) - Nat.fib k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih₀ ih₁ =>
    rw [lucas, ih₀, ih₁]
    rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1), Nat.fib_add_two (n := k)]
    push_cast
    ring

private lemma lucas_cassini (k : ℕ) :
    lucas (-1) 2 1 k ^ 2 - 5 * (Nat.fib k : ℤ) ^ 2 = 4 * (-1) ^ k := by
  simp only [lucas_eq]
  induction k with
  | zero => norm_num
  | succ k ih =>
    change (2 * (Nat.fib (k + 2) : ℤ) - Nat.fib (k + 1)) ^ 2 -
      5 * (Nat.fib (k + 1) : ℤ) ^ 2 = 4 * (-1) ^ (k + 1)
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ]
    linear_combination -ih

private lemma fib_double (k : ℕ) :
    (Nat.fib (2 * k) : ℤ) = (Nat.fib k : ℤ) * lucas (-1) 2 1 k := by
  rw [Nat.fib_two_mul, Nat.cast_mul, lucas_eq, Nat.cast_sub]
  · push_cast
    rfl
  · exact Nat.fib_le_fib_succ.trans (by omega)

/-- On a prime congruent to 3 modulo 8, an odd power of 2 cannot be 1. -/
private lemma base_two_prime {p d : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hd : Odd d)
    (h : 2 ^ (2 * d) ≡ 1 [MOD p]) : p ∣ 2 ^ d + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ZMod p) ^ (2 * d) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  have hsq : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
    rwa [← pow_mul, mul_comm d 2]
  have hnot : (2 : ZMod p) ^ d ≠ 1 := by
    intro he
    apply (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).not.mpr
      (show ¬ (p % 8 = 1 ∨ p % 8 = 7) by omega)
    obtain ⟨k, hk⟩ := hd
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    calc
      (2 : ZMod p) = (2 : ZMod p) ^ d * 2 := by rw [he, one_mul]
      _ = (2 : ZMod p) ^ (d + 1) := (pow_succ _ _).symm
      _ = (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) := by
        rw [← pow_add]
        congr 1
        omega
  have hminus := (sq_eq_one_iff.mp hsq).resolve_left hnot
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hminus, neg_add_cancel]

/-- At an odd index, the Lucas discriminant identity excludes the first two
factors in the twice-doubled Fibonacci number modulo each listed prime. -/
private lemma lucas_prime {p d : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3)
    (hp5 : p % 5 = 2 ∨ p % 5 = 3) (hd : Odd d) (h : p ∣ Nat.fib (4 * d)) :
    (p : ℤ) ∣ lucas (-1) 2 1 (2 * d) := by
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hm : legendreSym p (-1) = -1 := by
    apply (legendreSym.eq_neg_one_iff p).mpr
    push_cast
    exact (ZMod.exists_sq_eq_neg_one_iff).not.mpr (by omega)
  have hfive : legendreSym p 5 = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact jacobi_five hpodd hp5
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hcas := lucas_cassini d
  rw [hd.neg_one_pow] at hcas
  have hc := congrArg (Int.castRingHom (ZMod p)) hcas
  simp only [map_sub, map_mul, map_ofNat, map_pow, map_neg, mul_neg, mul_one,
    Int.coe_castRingHom, Int.cast_natCast] at hc
  have hF : (Nat.fib d : ZMod p) ≠ 0 := by
    intro hF
    have hform : (lucas (-1) 2 1 d : ZMod p) ^ 2 - ((-1 : ℤ) : ZMod p) * 2 ^ 2 = 0 := by
      push_cast
      simp [hF] at hc
      linear_combination hc
    exact htwo (legendreSym.eq_zero_mod_of_eq_neg_one hm hform).2
  have hV : (lucas (-1) 2 1 d : ZMod p) ≠ 0 := by
    intro hV
    have hform : (2 : ZMod p) ^ 2 - ((5 : ℤ) : ZMod p) * (Nat.fib d : ZMod p) ^ 2 = 0 := by
      push_cast
      simp [hV] at hc
      linear_combination -hc
    exact htwo (legendreSym.eq_zero_mod_of_eq_neg_one hfive hform).1
  have hzero : (Nat.fib (4 * d) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hdouble : (Nat.fib (4 * d) : ℤ) =
      Nat.fib d * lucas (-1) 2 1 d * lucas (-1) 2 1 (2 * d) := by
    rw [show 4 * d = 2 * (2 * d) by omega, fib_double (2 * d), fib_double d]
  have hdouble' := congrArg (Int.castRingHom (ZMod p)) hdouble
  simp only [map_mul, Int.coe_castRingHom, Int.cast_natCast] at hdouble'
  rw [hzero] at hdouble'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    ((mul_eq_zero.mp hdouble'.symm).resolve_left (mul_ne_zero hF hV))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private lemma listEntryFacts {p : ℕ} (hp : p ∈ primeList) :
    5000 ≤ p ∧ p % 8 = 3 ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  have h : primeList.all (fun p => decide
      (5000 ≤ p ∧ p % 8 = 3 ∧ (p % 5 = 2 ∨ p % 5 = 3))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private lemma primeList_nodup : primeList.Nodup := by
  have h : primeList.IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp h).imp (fun hp => ne_of_lt hp)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private lemma primeList_length : primeList.length = 2030 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private lemma primeList_prod_bound : primeList.prod < 5000 * 10 ^ 25286 := by
  decide +kernel

private lemma nonsquare_mod_eight {n : ℕ} (h8 : n % 8 = 3) : ¬ IsSquare n := by
  rintro ⟨x, rfl⟩
  have h4 : x * x % 4 = 3 := by omega
  rw [Nat.mul_mod] at h4
  have hx : x % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h : x % 4 <;> simp_all

end OMA.A018188

open OMA.A018188

theorem OMA.solution : type_of% @OMA.S_oeis_a018188.main := by
  rintro ⟨l, hl, hn, hcomp, hfermat, h5, hfib⟩
  set n := l.prod
  have hres (p : ℕ) (hp : p ∈ l) := listEntryFacts (hl.subset hp)
  have hprime (p : ℕ) (hp : p ∈ l) := primeList_prime (hl.subset hp)
  have hnd := hl.nodup primeList_nodup
  have h8cast : (n : ZMod 8) = 3 ^ l.length := product_mod_eight (fun p hp => (hres p hp).2.1)
  have hnodd : Odd n := by
    apply Nat.coprime_two_right.mp
    apply Nat.coprime_list_prod_left_iff.mpr
    intro p hp
    have hp8 := (hres p hp).2.1
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hj : jacobiSym 5 n = -1 := jacobi_five hnodd h5
  have hlenodd : Odd l.length := by
    apply (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤ) ≠ 1)).mp
    exact (product_jacobi (fun p hp => (hres p hp).2)).symm.trans hj
  have h8 : n % 8 = 3 := by
    obtain ⟨k, hk⟩ := hlenodd
    rw [hk, pow_succ, pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide,
      one_pow, one_mul] at h8cast
    exact (ZMod.natCast_eq_natCast_iff' n 3 8).mp h8cast
  have hltlen : l.length < primeList.length := by
    have hle := hl.length_le
    rw [primeList_length] at hle ⊢
    rw [Nat.odd_iff] at hlenodd
    omega
  have hprod : 5000 * n ≤ primeList.prod :=
    proper_sublist_prod hl hltlen (fun _ hp => (listEntryFacts hp).1)
  have hbnd : n < 10 ^ 25286 := by
    exact Nat.lt_of_mul_lt_mul_left (hprod.trans_lt primeList_prod_bound)
  refine ⟨n, hbnd, hn, hcomp, hnodd, nonsquare_mod_eight h8, ?_, ?_⟩
  · have hd : Odd ((n - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hsplit : n - 1 = 2 * ((n - 1) / 2) := by omega
    refine ⟨1, (n - 1) / 2, hd, hsplit, Or.inr ⟨0, by decide, ?_⟩⟩
    simp only [pow_zero, one_mul]
    apply prod_dvd_of_prime_dvd hnd hprime
    intro p hp
    apply base_two_prime (hprime p hp) (hres p hp).2.1 hd
    rw [← hsplit]
    exact (hfermat 2 (Nat.coprime_two_left.mpr hnodd)).of_dvd (List.dvd_prod hp)
  · let d := (n + 1) / 4
    have hd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
    have hsplit : n + 1 = 4 * d := by dsimp [d]; omega
    refine ⟨0, ?_, (fun j hj => (Nat.not_lt_zero _ hj).elim), ?_⟩
    · simpa [discriminant] using hj
    · change (1 : ℕ).Coprime n ∧ ∃ s d : ℕ, Odd d ∧ n + 1 = 2 ^ s * d ∧
        ((n : ℤ) ∣ lucas (-1) 0 1 d ∨ ∃ r < s, (n : ℤ) ∣ lucas (-1) 2 1 (2 ^ r * d))
      refine ⟨Nat.coprime_one_left n, 2, d, hd, hsplit, Or.inr ⟨1, by decide, ?_⟩⟩
      rw [show (2 : ℕ) ^ 1 = 2 by rfl, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
      apply prod_dvd_of_prime_dvd hnd hprime
      intro p hp
      rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
      apply lucas_prime (hprime p hp) (hres p hp).2.1 (hres p hp).2.2 hd
      rw [← hsplit]
      exact (List.dvd_prod hp).trans hfib
