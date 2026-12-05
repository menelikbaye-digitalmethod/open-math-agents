import OMAStatements.S_oeis_a004277

-- Reduction oeis-a004277.R2 of A004277: 1 together with the positive even numbers.
-- Credit: @hafidh561
-- R1 (reductions/oeis-a004277.R1.lean) split the target at gap 100 and left the tail open.
-- This reduction moves the finite frontier to 252, and it does not just state it: `H1_holds`
-- proves below that every positive even number up to 252 really is a difference of two
-- consecutive primes, with an explicit witness pair for each one (a sieve finds the pairs; the
-- proof checks the two endpoint primalities by trial division, and every interior number by an
-- explicit small divisor). Hence only H2, the tail k > 252, remains open.

namespace OMA.R_oeis_a004277_R2

open OMA.S_oeis_a004277

/-- Every positive even number up to 252 is a gap between consecutive primes. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → Even k → k ≤ 252 → ∃ n : ℕ, primeGap n = k

/-- Every even number above 252 is a gap between consecutive primes. -/
def H2 : Prop := ∀ k : ℕ, 252 < k → Even k → ∃ n : ℕ, primeGap n = k

lemma nth_odd (m : ℕ) : Odd (Nat.nth Nat.Prime (m + 1)) := by
  have hp := Nat.prime_nth_prime (m + 1)
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (m + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at hlt
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · exact h

lemma gap_of_consecutive_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p < q) (hnone : ∀ t : ℕ, p < t → t < q → ¬ Nat.Prime t) :
    ∃ n : ℕ, Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = q - p := by
  have hleast : IsLeast {t : ℕ | Nat.Prime t ∧ p + 1 ≤ t} q := by
    refine ⟨⟨hq, Nat.succ_le_of_lt hpq⟩, ?_⟩
    intro t ht
    exact le_of_not_gt fun hlt => hnone t (Nat.lt_of_succ_le ht.2) hlt ht.1
  refine ⟨Nat.count Nat.Prime p, ?_⟩
  rw [Nat.nth_count hp, ← Nat.count_succ_eq_succ_count hp, Nat.nth_count_eq_sInf,
    hleast.csInf_eq]

/-- Trial division to the integer square root. -/
lemma prime_of_test {n : ℕ}
    (h : (List.range (n.sqrt + 1)).all (fun d => decide (d < 2) || decide (n % d ≠ 0)) = true)
    (h2 : 2 ≤ n) : Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm1 hm2 => ?_⟩
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have h' : n % m ≠ 0 := (h m (by omega)).resolve_left (by omega)
  rw [Nat.dvd_iff_mod_eq_zero]
  exact h'

/-- An explicit divisor for every number strictly between `p` and `p + 1 + k` makes them all composite. -/
lemma composite_of_list {p k : ℕ} {Dl : List ℕ}
    (h : (List.range k).all (fun j => match Dl[j]? with
        | some d => decide (2 ≤ d) && decide (d < p + 1 + j) && decide ((p + 1 + j) % d = 0)
        | none => false) = true) :
    ∀ t, p < t → t < p + 1 + k → ¬ Nat.Prime t := by
  intro t h1 h2 hp
  have hh := h
  simp only [List.all_eq_true, List.mem_range] at hh
  have hmem := hh (t - p - 1) (by omega)
  cases hg : Dl[t - p - 1]? with
  | none => rw [hg] at hmem; exact Bool.noConfusion hmem
  | some d =>
    rw [hg] at hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    obtain ⟨⟨hd2, hdlt⟩, hdvd⟩ := hmem
    have ht : t = p + 1 + (t - p - 1) := by omega
    have hdvd' : d ∣ t := by
      rw [ht, Nat.dvd_iff_mod_eq_zero]
      exact hdvd
    rcases hp.eq_one_or_self_of_dvd d hdvd' with h | h
    · omega
    · rw [h] at hdlt; omega

/-- A certificate: `Dl` lists a divisor of each interior number, and both endpoints are prime. -/
lemma cert {p m : ℕ} {Dl : List ℕ} (hm : 0 < m) (hp2 : 2 ≤ p) (hq2 : 2 ≤ p + 2*m)
    (hp : (List.range (p.sqrt + 1)).all (fun d => decide (d < 2) || decide (p % d ≠ 0)) = true)
    (hq : (List.range ((p + 2*m).sqrt + 1)).all (fun d => decide (d < 2) || decide ((p + 2*m) % d ≠ 0)) = true)
    (hc : (List.range (2*m - 1)).all (fun j => match Dl[j]? with
        | some d => decide (2 ≤ d) && decide (d < p + 1 + j) && decide ((p + 1 + j) % d = 0)
        | none => false) = true) :
    ∃ n : ℕ, primeGap n = 2*m := by
  have hp' : Nat.Prime p := prime_of_test hp hp2
  have hq' : Nat.Prime (p + 2*m) := prime_of_test hq hq2
  have hlt : p < p + 2*m := by omega
  have hnone : ∀ t, p < t → t < p + 2*m → ¬ Nat.Prime t := by
    intro t ht1 ht2
    exact composite_of_list (p := p) (k := 2*m - 1) hc t ht1 (by omega)
  obtain ⟨n, hn⟩ := gap_of_consecutive_primes hp' hq' hlt hnone
  refine ⟨n, ?_⟩
  show Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n = 2*m
  rw [hn, Nat.add_sub_cancel_left]

set_option maxHeartbeats 40000000 in
/-- Every even `2*m` with `1 ≤ m ≤ 126` occurs as a gap between consecutive primes. -/
lemma even_gaps_upto_252 : ∀ m : ℕ, 1 ≤ m → m ≤ 126 → ∃ n : ℕ, primeGap n = 2*m := by
  intro m hm1 hm126
  have h1 : ∃ n : ℕ, primeGap n = 2 :=
    cert (p := 3) (m := 1) (Dl := [2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 : ∃ n : ℕ, primeGap n = 4 :=
    cert (p := 7) (m := 2) (Dl := [2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 : ∃ n : ℕ, primeGap n = 6 :=
    cert (p := 23) (m := 3) (Dl := [2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 : ∃ n : ℕ, primeGap n = 8 :=
    cert (p := 89) (m := 4) (Dl := [2, 7, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 : ∃ n : ℕ, primeGap n = 10 :=
    cert (p := 139) (m := 5) (Dl := [2, 3, 2, 11, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 : ∃ n : ℕ, primeGap n = 12 :=
    cert (p := 199) (m := 6) (Dl := [2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h7 : ∃ n : ℕ, primeGap n = 14 :=
    cert (p := 113) (m := 7) (Dl := [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h8 : ∃ n : ℕ, primeGap n = 16 :=
    cert (p := 1831) (m := 8) (Dl := [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h9 : ∃ n : ℕ, primeGap n = 18 :=
    cert (p := 523) (m := 9) (Dl := [2, 3, 2, 17, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h10 : ∃ n : ℕ, primeGap n = 20 :=
    cert (p := 887) (m := 10) (Dl := [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h11 : ∃ n : ℕ, primeGap n = 22 :=
    cert (p := 1129) (m := 11) (Dl := [2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h12 : ∃ n : ℕ, primeGap n = 24 :=
    cert (p := 1669) (m := 12) (Dl := [2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 : ∃ n : ℕ, primeGap n = 26 :=
    cert (p := 2477) (m := 13) (Dl := [2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 : ∃ n : ℕ, primeGap n = 28 :=
    cert (p := 2971) (m := 14) (Dl := [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 29, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h15 : ∃ n : ℕ, primeGap n = 30 :=
    cert (p := 4297) (m := 15) (Dl := [2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 31, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h16 : ∃ n : ℕ, primeGap n = 32 :=
    cert (p := 5591) (m := 16) (Dl := [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 71, 2, 31, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h17 : ∃ n : ℕ, primeGap n = 34 :=
    cert (p := 1327) (m := 17) (Dl := [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h18 : ∃ n : ℕ, primeGap n = 36 :=
    cert (p := 9551) (m := 18) (Dl := [2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 11, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h19 : ∃ n : ℕ, primeGap n = 38 :=
    cert (p := 30593) (m := 19) (Dl := [2, 5, 2, 3, 2, 37, 2, 71, 2, 3, 2, 5, 2, 127, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 67, 2, 3, 2, 113, 2, 5, 2, 3, 2, 109, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h20 : ∃ n : ℕ, primeGap n = 40 :=
    cert (p := 19333) (m := 20) (Dl := [2, 3, 2, 61, 2, 83, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 37, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 17, 2, 3, 2, 107, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h21 : ∃ n : ℕ, primeGap n = 42 :=
    cert (p := 16141) (m := 21) (Dl := [2, 3, 2, 5, 2, 67, 2, 3, 2, 31, 2, 29, 2, 3, 2, 107, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h22 : ∃ n : ℕ, primeGap n = 44 :=
    cert (p := 15683) (m := 22) (Dl := [2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 41, 2, 3, 2, 113, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 79, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h23 : ∃ n : ℕ, primeGap n = 46 :=
    cert (p := 81463) (m := 23) (Dl := [2, 3, 2, 41, 2, 257, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 227, 2, 3, 2, 13, 2, 11, 2, 3, 2, 149, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h24 : ∃ n : ℕ, primeGap n = 48 :=
    cert (p := 28229) (m := 24) (Dl := [2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 31, 2, 61, 2, 3, 2, 47, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 59, 2, 3, 2, 5, 2, 23, 2, 3, 2, 17, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h25 : ∃ n : ℕ, primeGap n = 50 :=
    cert (p := 31907) (m := 25) (Dl := [2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 137, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, 11, 2, 3, 2, 109, 2, 19, 2, 3, 2, 17, 2, 5, 2, 3, 2, 43, 2, 89, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h26 : ∃ n : ℕ, primeGap n = 52 :=
    cert (p := 19609) (m := 26) (Dl := [2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 67, 2, 29, 2, 3, 2, 73, 2, 41, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 11, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h27 : ∃ n : ℕ, primeGap n = 54 :=
    cert (p := 35617) (m := 27) (Dl := [2, 3, 2, 179, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 157, 2, 29, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 101, 2, 3, 2, 181, 2, 13, 2, 3, 2, 19, 2, 5, 2, 3, 2, 53, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h28 : ∃ n : ℕ, primeGap n = 56 :=
    cert (p := 82073) (m := 28) (Dl := [2, 5, 2, 3, 2, 211, 2, 79, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 11, 2, 3, 2, 53, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 47, 2, 157, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 41, 2, 3, 2, 17, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h29 : ∃ n : ℕ, primeGap n = 58 :=
    cert (p := 44293) (m := 29) (Dl := [2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 127, 2, 3, 2, 19, 2, 97, 2, 3, 2, 43, 2, 5, 2, 3, 2, 101, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h30 : ∃ n : ℕ, primeGap n = 60 :=
    cert (p := 43331) (m := 30) (Dl := [2, 17, 2, 3, 2, 7, 2, 19, 2, 3, 2, 89, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 191, 2, 3, 2, 131, 2, 103, 2, 3, 2, 17, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 43, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h31 : ∃ n : ℕ, primeGap n = 62 :=
    cert (p := 34061) (m := 31) (Dl := [2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 53, 2, 173, 2, 3, 2, 5, 2, 89, 2, 3, 2, 73, 2, 103, 2, 3, 2, 7, 2, 13, 2, 3, 2, 67, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 109, 2, 3, 2, 149, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h32 : ∃ n : ℕ, primeGap n = 64 :=
    cert (p := 89689) (m := 32) (Dl := [2, 3, 2, 257, 2, 5, 2, 3, 2, 19, 2, 271, 2, 3, 2, 5, 2, 109, 2, 3, 2, 283, 2, 13, 2, 3, 2, 73, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 53, 2, 61, 2, 3, 2, 5, 2, 19, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h33 : ∃ n : ℕ, primeGap n = 66 :=
    cert (p := 162143) (m := 33) (Dl := [2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 167, 2, 3, 2, 31, 2, 17, 2, 3, 2, 257, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 127, 2, 157, 2, 3, 2, 5, 2, 79, 2, 3, 2, 59, 2, 241, 2, 3, 2, 7, 2, 61, 2, 3, 2, 19, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h34 : ∃ n : ℕ, primeGap n = 68 :=
    cert (p := 134513) (m := 34) (Dl := [2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 19, 2, 3, 2, 83, 2, 5, 2, 3, 2, 157, 2, 197, 2, 3, 2, 5, 2, 239, 2, 3, 2, 7, 2, 11, 2, 3, 2, 53, 2, 37, 2, 3, 2, 23, 2, 5, 2, 3, 2, 59, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h35 : ∃ n : ℕ, primeGap n = 70 :=
    cert (p := 173359) (m := 35) (Dl := [2, 3, 2, 53, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 281, 2, 3, 2, 13, 2, 7, 2, 3, 2, 83, 2, 41, 2, 3, 2, 11, 2, 5, 2, 3, 2, 317, 2, 59, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 19, 2, 3, 2, 17, 2, 37, 2, 3, 2, 61, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h36 : ∃ n : ℕ, primeGap n = 72 :=
    cert (p := 31397) (m := 36) (Dl := [2, 17, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 89, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3, 2, 149, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 71, 2, 3, 2, 83, 2, 163, 2, 3, 2, 73, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h37 : ∃ n : ℕ, primeGap n = 74 :=
    cert (p := 404597) (m := 37) (Dl := [2, 13, 2, 3, 2, 271, 2, 5, 2, 3, 2, 401, 2, 311, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 47, 2, 3, 2, 239, 2, 41, 2, 3, 2, 293, 2, 5, 2, 3, 2, 23, 2, 167, 2, 3, 2, 5, 2, 173, 2, 3, 2, 13, 2, 113, 2, 3, 2, 11, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h38 : ∃ n : ℕ, primeGap n = 76 :=
    cert (p := 212701) (m := 38) (Dl := [2, 3, 2, 5, 2, 11, 2, 3, 2, 347, 2, 37, 2, 3, 2, 281, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 199, 2, 3, 2, 5, 2, 7, 2, 3, 2, 229, 2, 19, 2, 3, 2, 79, 2, 41, 2, 3, 2, 31, 2, 5, 2, 3, 2, 151, 2, 137, 2, 3, 2, 5, 2, 263, 2, 3, 2, 13, 2, 11, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h39 : ∃ n : ℕ, primeGap n = 78 :=
    cert (p := 188029) (m := 39) (Dl := [2, 3, 2, 59, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 173, 2, 383, 2, 3, 2, 89, 2, 181, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 19, 2, 7, 2, 3, 2, 127, 2, 11, 2, 3, 2, 239, 2, 5, 2, 3, 2, 79, 2, 137, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h40 : ∃ n : ℕ, primeGap n = 80 :=
    cert (p := 542603) (m := 40) (Dl := [2, 5, 2, 3, 2, 73, 2, 281, 2, 3, 2, 5, 2, 43, 2, 3, 2, 19, 2, 17, 2, 3, 2, 163, 2, 431, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 79, 2, 71, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 421, 2, 127, 2, 3, 2, 5, 2, 29, 2, 3, 2, 661, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h41 : ∃ n : ℕ, primeGap n = 82 :=
    cert (p := 265621) (m := 41) (Dl := [2, 3, 2, 5, 2, 23, 2, 3, 2, 491, 2, 109, 2, 3, 2, 103, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 211, 2, 421, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 113, 2, 3, 2, 149, 2, 29, 2, 3, 2, 23, 2, 5, 2, 3, 2, 379, 2, 13, 2, 3, 2, 5, 2, 389, 2, 3, 2, 47, 2, 17, 2, 3, 2, 37, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h42 : ∃ n : ℕ, primeGap n = 84 :=
    cert (p := 461717) (m := 42) (Dl := [2, 19, 2, 3, 2, 37, 2, 5, 2, 3, 2, 83, 2, 181, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 389, 2, 3, 2, 11, 2, 103, 2, 3, 2, 557, 2, 5, 2, 3, 2, 277, 2, 409, 2, 3, 2, 5, 2, 29, 2, 3, 2, 17, 2, 13, 2, 3, 2, 43, 2, 163, 2, 3, 2, 7, 2, 5, 2, 3, 2, 53, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h43 : ∃ n : ℕ, primeGap n = 86 :=
    cert (p := 155921) (m := 43) (Dl := [2, 41, 2, 3, 2, 241, 2, 211, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 11, 2, 3, 2, 277, 2, 7, 2, 3, 2, 83, 2, 263, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 61, 2, 3, 2, 7, 2, 151, 2, 3, 2, 13, 2, 389, 2, 3, 2, 47, 2, 5, 2, 3, 2, 257, 2, 73, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h44 : ∃ n : ℕ, primeGap n = 88 :=
    cert (p := 544279) (m := 44) (Dl := [2, 3, 2, 719, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 29, 2, 61, 2, 3, 2, 37, 2, 107, 2, 3, 2, 7, 2, 5, 2, 3, 2, 157, 2, 113, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 229, 2, 3, 2, 43, 2, 179, 2, 3, 2, 223, 2, 5, 2, 3, 2, 13, 2, 683, 2, 3, 2, 5, 2, 11, 2, 3, 2, 73, 2, 53, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h45 : ∃ n : ℕ, primeGap n = 90 :=
    cert (p := 404851) (m := 45) (Dl := [2, 3, 2, 5, 2, 61, 2, 3, 2, 89, 2, 251, 2, 3, 2, 53, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 113, 2, 67, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 103, 2, 3, 2, 181, 2, 11, 2, 3, 2, 157, 2, 5, 2, 3, 2, 19, 2, 13, 2, 3, 2, 5, 2, 59, 2, 3, 2, 11, 2, 17, 2, 3, 2, 29, 2, 7, 2, 3, 2, 307, 2, 5, 2, 3, 2, 557, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h46 : ∃ n : ℕ, primeGap n = 92 :=
    cert (p := 927869) (m := 46) (Dl := [2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 619, 2, 11, 2, 3, 2, 101, 2, 23, 2, 3, 2, 59, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 509, 2, 3, 2, 17, 2, 7, 2, 3, 2, 109, 2, 433, 2, 3, 2, 31, 2, 5, 2, 3, 2, 467, 2, 293, 2, 3, 2, 5, 2, 199, 2, 3, 2, 7, 2, 431, 2, 3, 2, 251, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 163, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h47 : ∃ n : ℕ, primeGap n = 94 :=
    cert (p := 1100977) (m := 47) (Dl := [2, 3, 2, 7, 2, 13, 2, 3, 2, 23, 2, 61, 2, 3, 2, 19, 2, 5, 2, 3, 2, 59, 2, 11, 2, 3, 2, 5, 2, 353, 2, 3, 2, 67, 2, 787, 2, 3, 2, 269, 2, 89, 2, 3, 2, 7, 2, 5, 2, 3, 2, 179, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 157, 2, 29, 2, 3, 2, 97, 2, 809, 2, 3, 2, 359, 2, 5, 2, 3, 2, 73, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h48 : ∃ n : ℕ, primeGap n = 96 :=
    cert (p := 360653) (m := 48) (Dl := [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 59, 2, 3, 2, 101, 2, 29, 2, 3, 2, 19, 2, 11, 2, 3, 2, 293, 2, 5, 2, 3, 2, 7, 2, 373, 2, 3, 2, 5, 2, 107, 2, 3, 2, 11, 2, 7, 2, 3, 2, 197, 2, 23, 2, 3, 2, 37, 2, 5, 2, 3, 2, 163, 2, 137, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 181, 2, 3, 2, 13, 2, 151, 2, 3, 2, 97, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h49 : ∃ n : ℕ, primeGap n = 98 :=
    cert (p := 604073) (m := 49) (Dl := [2, 5, 2, 3, 2, 7, 2, 101, 2, 3, 2, 5, 2, 11, 2, 3, 2, 47, 2, 7, 2, 3, 2, 13, 2, 29, 2, 3, 2, 503, 2, 5, 2, 3, 2, 11, 2, 263, 2, 3, 2, 5, 2, 389, 2, 3, 2, 7, 2, 13, 2, 3, 2, 347, 2, 17, 2, 3, 2, 191, 2, 5, 2, 3, 2, 67, 2, 23, 2, 3, 2, 5, 2, 53, 2, 3, 2, 151, 2, 11, 2, 3, 2, 29, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 233, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h50 : ∃ n : ℕ, primeGap n = 100 :=
    cert (p := 396733) (m := 50) (Dl := [2, 3, 2, 11, 2, 7, 2, 3, 2, 113, 2, 5, 2, 3, 2, 29, 2, 37, 2, 3, 2, 5, 2, 41, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 31, 2, 3, 2, 13, 2, 5, 2, 3, 2, 619, 2, 7, 2, 3, 2, 5, 2, 149, 2, 3, 2, 463, 2, 419, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3, 2, 5, 2, 79, 2, 3, 2, 47, 2, 7, 2, 3, 2, 97, 2, 101, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h51 : ∃ n : ℕ, primeGap n = 102 :=
    cert (p := 1444309) (m := 51) (Dl := [2, 3, 2, 13, 2, 5, 2, 3, 2, 67, 2, 31, 2, 3, 2, 5, 2, 43, 2, 3, 2, 7, 2, 11, 2, 3, 2, 17, 2, 13, 2, 3, 2, 163, 2, 5, 2, 3, 2, 139, 2, 179, 2, 3, 2, 5, 2, 47, 2, 3, 2, 19, 2, 1181, 2, 3, 2, 233, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 89, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 107, 2, 3, 2, 617, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 53, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h52 : ∃ n : ℕ, primeGap n = 104 :=
    cert (p := 1388483) (m := 52) (Dl := [2, 5, 2, 3, 2, 89, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 179, 2, 3, 2, 83, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 149, 2, 23, 2, 3, 2, 463, 2, 19, 2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 109, 2, 3, 2, 5, 2, 439, 2, 3, 2, 307, 2, 11, 2, 3, 2, 863, 2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2, 23, 2, 739, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h53 : ∃ n : ℕ, primeGap n = 106 :=
    cert (p := 1098847) (m := 53) (Dl := [2, 3, 2, 13, 2, 7, 2, 3, 2, 31, 2, 277, 2, 3, 2, 17, 2, 5, 2, 3, 2, 73, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 89, 2, 3, 2, 643, 2, 11, 2, 3, 2, 739, 2, 5, 2, 3, 2, 359, 2, 769, 2, 3, 2, 5, 2, 47, 2, 3, 2, 11, 2, 97, 2, 3, 2, 23, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 313, 2, 3, 2, 683, 2, 347, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h54 : ∃ n : ℕ, primeGap n = 108 :=
    cert (p := 2238823) (m := 54) (Dl := [2, 3, 2, 19, 2, 29, 2, 3, 2, 37, 2, 5, 2, 3, 2, 677, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2, 503, 2, 3, 2, 97, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 113, 2, 547, 2, 3, 2, 5, 2, 151, 2, 3, 2, 43, 2, 17, 2, 3, 2, 7, 2, 23, 2, 3, 2, 1451, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 103, 2, 31, 2, 3, 2, 17, 2, 263, 2, 3, 2, 619, 2, 5, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h55 : ∃ n : ℕ, primeGap n = 110 :=
    cert (p := 1468277) (m := 55) (Dl := [2, 937, 2, 3, 2, 313, 2, 5, 2, 3, 2, 97, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 19, 2, 433, 2, 3, 2, 17, 2, 337, 2, 3, 2, 7, 2, 5, 2, 3, 2, 1187, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 61, 2, 41, 2, 3, 2, 13, 2, 19, 2, 3, 2, 23, 2, 5, 2, 3, 2, 211, 2, 71, 2, 3, 2, 5, 2, 11, 2, 3, 2, 107, 2, 13, 2, 3, 2, 367, 2, 7, 2, 3, 2, 79, 2, 5, 2, 3, 2, 11, 2, 307, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h56 : ∃ n : ℕ, primeGap n = 112 :=
    cert (p := 370261) (m := 56) (Dl := [2, 3, 2, 5, 2, 479, 2, 3, 2, 11, 2, 43, 2, 3, 2, 17, 2, 7, 2, 3, 2, 379, 2, 5, 2, 3, 2, 349, 2, 19, 2, 3, 2, 5, 2, 353, 2, 3, 2, 29, 2, 367, 2, 3, 2, 7, 2, 67, 2, 3, 2, 47, 2, 5, 2, 3, 2, 547, 2, 7, 2, 3, 2, 5, 2, 107, 2, 3, 2, 13, 2, 37, 2, 3, 2, 11, 2, 199, 2, 3, 2, 59, 2, 5, 2, 3, 2, 7, 2, 179, 2, 3, 2, 5, 2, 13, 2, 3, 2, 383, 2, 7, 2, 3, 2, 19, 2, 23, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h57 : ∃ n : ℕ, primeGap n = 114 :=
    cert (p := 492113) (m := 57) (Dl := [2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 199, 2, 3, 2, 23, 2, 17, 2, 3, 2, 37, 2, 181, 2, 3, 2, 523, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 223, 2, 7, 2, 3, 2, 13, 2, 463, 2, 3, 2, 11, 2, 5, 2, 3, 2, 677, 2, 577, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 331, 2, 139, 2, 3, 2, 509, 2, 5, 2, 3, 2, 61, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2, 43, 2, 23, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h58 : ∃ n : ℕ, primeGap n = 116 :=
    cert (p := 5845193) (m := 58) (Dl := [2, 5, 2, 3, 2, 271, 2, 593, 2, 3, 2, 5, 2, 1433, 2, 3, 2, 29, 2, 11, 2, 3, 2, 7, 2, 1997, 2, 3, 2, 37, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 479, 2, 3, 2, 761, 2, 23, 2, 3, 2, 41, 2, 47, 2, 3, 2, 89, 2, 5, 2, 3, 2, 7, 2, 1117, 2, 3, 2, 5, 2, 31, 2, 3, 2, 233, 2, 7, 2, 3, 2, 1787, 2, 11, 2, 3, 2, 373, 2, 5, 2, 3, 2, 23, 2, 43, 2, 3, 2, 5, 2, 17, 2, 3, 2, 7, 2, 107, 2, 3, 2, 13, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h59 : ∃ n : ℕ, primeGap n = 118 :=
    cert (p := 1349533) (m := 59) (Dl := [2, 3, 2, 7, 2, 53, 2, 3, 2, 13, 2, 5, 2, 3, 2, 503, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 97, 2, 719, 2, 3, 2, 1091, 2, 13, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 137, 2, 3, 2, 107, 2, 7, 2, 3, 2, 41, 2, 419, 2, 3, 2, 577, 2, 5, 2, 3, 2, 103, 2, 557, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 19, 2, 127, 2, 3, 2, 239, 2, 5, 2, 3, 2, 71, 2, 43, 2, 3, 2, 5, 2, 13, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h60 : ∃ n : ℕ, primeGap n = 120 :=
    cert (p := 1895359) (m := 60) (Dl := [2, 3, 2, 67, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 13, 2, 41, 2, 3, 2, 743, 2, 5, 2, 3, 2, 11, 2, 109, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 13, 2, 3, 2, 293, 2, 349, 2, 3, 2, 587, 2, 5, 2, 3, 2, 149, 2, 179, 2, 3, 2, 5, 2, 641, 2, 3, 2, 263, 2, 11, 2, 3, 2, 79, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 157, 2, 3, 2, 5, 2, 7, 2, 3, 2, 41, 2, 37, 2, 3, 2, 97, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h61 : ∃ n : ℕ, primeGap n = 122 :=
    cert (p := 3117299) (m := 61) (Dl := [2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 19, 2, 271, 2, 3, 2, 7, 2, 73, 2, 3, 2, 11, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 821, 2, 3, 2, 17, 2, 353, 2, 3, 2, 701, 2, 19, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 43, 2, 7, 2, 3, 2, 229, 2, 463, 2, 3, 2, 59, 2, 5, 2, 3, 2, 11, 2, 31, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 89, 2, 3, 2, 53, 2, 17, 2, 3, 2, 13, 2, 5, 2, 3, 2, 79, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h62 : ∃ n : ℕ, primeGap n = 124 :=
    cert (p := 6752623) (m := 62) (Dl := [2, 3, 2, 7, 2, 13, 2, 3, 2, 211, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 389, 2, 251, 2, 3, 2, 19, 2, 41, 2, 3, 2, 107, 2, 5, 2, 3, 2, 7, 2, 619, 2, 3, 2, 5, 2, 43, 2, 3, 2, 13, 2, 7, 2, 3, 2, 1907, 2, 17, 2, 3, 2, 2339, 2, 5, 2, 3, 2, 31, 2, 1109, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 127, 2, 73, 2, 3, 2, 17, 2, 5, 2, 3, 2, 67, 2, 23, 2, 3, 2, 5, 2, 29, 2, 3, 2, 41, 2, 311, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h63 : ∃ n : ℕ, primeGap n = 126 :=
    cert (p := 1671781) (m := 63) (Dl := [2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 103, 2, 3, 2, 17, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 599, 2, 137, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2, 191, 2, 3, 2, 61, 2, 19, 2, 3, 2, 1289, 2, 5, 2, 3, 2, 13, 2, 1223, 2, 3, 2, 5, 2, 23, 2, 3, 2, 67, 2, 101, 2, 3, 2, 11, 2, 7, 2, 3, 2, 359, 2, 5, 2, 3, 2, 83, 2, 487, 2, 3, 2, 5, 2, 79, 2, 3, 2, 331, 2, 43, 2, 3, 2, 7, 2, 521, 2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h64 : ∃ n : ℕ, primeGap n = 128 :=
    cert (p := 3851459) (m := 64) (Dl := [2, 29, 2, 3, 2, 5, 2, 43, 2, 3, 2, 13, 2, 1427, 2, 3, 2, 7, 2, 61, 2, 3, 2, 563, 2, 5, 2, 3, 2, 389, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 149, 2, 17, 2, 3, 2, 11, 2, 19, 2, 3, 2, 941, 2, 5, 2, 3, 2, 7, 2, 167, 2, 3, 2, 5, 2, 163, 2, 3, 2, 131, 2, 7, 2, 3, 2, 17, 2, 1511, 2, 3, 2, 179, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 7, 2, 53, 2, 3, 2, 1097, 2, 863, 2, 3, 2, 11, 2, 5, 2, 3, 2, 59, 2, 41, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h65 : ∃ n : ℕ, primeGap n = 130 :=
    cert (p := 5518687) (m := 65) (Dl := [2, 3, 2, 163, 2, 17, 2, 3, 2, 397, 2, 1087, 2, 3, 2, 79, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 139, 2, 3, 2, 13, 2, 7, 2, 3, 2, 17, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 107, 2, 101, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 83, 2, 3, 2, 733, 2, 19, 2, 3, 2, 331, 2, 5, 2, 3, 2, 1723, 2, 137, 2, 3, 2, 5, 2, 11, 2, 3, 2, 23, 2, 283, 2, 3, 2, 29, 2, 1049, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 149, 2, 1181, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h66 : ∃ n : ℕ, primeGap n = 132 :=
    cert (p := 1357201) (m := 66) (Dl := [2, 3, 2, 5, 2, 23, 2, 3, 2, 31, 2, 11, 2, 3, 2, 257, 2, 47, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 149, 2, 113, 2, 3, 2, 307, 2, 127, 2, 3, 2, 23, 2, 5, 2, 3, 2, 137, 2, 349, 2, 3, 2, 5, 2, 571, 2, 3, 2, 37, 2, 31, 2, 3, 2, 53, 2, 7, 2, 3, 2, 229, 2, 5, 2, 3, 2, 73, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 19, 2, 3, 2, 7, 2, 727, 2, 3, 2, 47, 2, 5, 2, 3, 2, 181, 2, 7, 2, 3, 2, 5, 2, 449, 2, 3, 2, 17, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h67 : ∃ n : ℕ, primeGap n = 134 :=
    cert (p := 6958667) (m := 67) (Dl := [2, 109, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 769, 2, 3, 2, 5, 2, 67, 2, 3, 2, 2027, 2, 7, 2, 3, 2, 61, 2, 11, 2, 3, 2, 191, 2, 5, 2, 3, 2, 421, 2, 127, 2, 3, 2, 5, 2, 263, 2, 3, 2, 7, 2, 167, 2, 3, 2, 383, 2, 17, 2, 3, 2, 43, 2, 5, 2, 3, 2, 457, 2, 53, 2, 3, 2, 5, 2, 149, 2, 3, 2, 1019, 2, 29, 2, 3, 2, 13, 2, 859, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 1973, 2, 3, 2, 5, 2, 7, 2, 3, 2, 71, 2, 13, 2, 3, 2, 11, 2, 257, 2, 3, 2, 1361, 2, 5, 2, 3, 2, 101, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h68 : ∃ n : ℕ, primeGap n = 136 :=
    cert (p := 6371401) (m := 68) (Dl := [2, 3, 2, 5, 2, 7, 2, 3, 2, 1171, 2, 17, 2, 3, 2, 13, 2, 331, 2, 3, 2, 2333, 2, 5, 2, 3, 2, 79, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 19, 2, 13, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 137, 2, 31, 2, 3, 2, 5, 2, 229, 2, 3, 2, 563, 2, 431, 2, 3, 2, 7, 2, 19, 2, 3, 2, 23, 2, 5, 2, 3, 2, 401, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 29, 2, 3, 2, 163, 2, 193, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 1289, 2, 3, 2, 157, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h69 : ∃ n : ℕ, primeGap n = 138 :=
    cert (p := 3826019) (m := 69) (Dl := [2, 89, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 557, 2, 3, 2, 17, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 31, 2, 3, 2, 5, 2, 29, 2, 3, 2, 1123, 2, 211, 2, 3, 2, 7, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 59, 2, 233, 2, 3, 2, 11, 2, 163, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 1583, 2, 3, 2, 5, 2, 131, 2, 3, 2, 13, 2, 7, 2, 3, 2, 823, 2, 47, 2, 3, 2, 37, 2, 5, 2, 3, 2, 17, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 509, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h70 : ∃ n : ℕ, primeGap n = 140 :=
    cert (p := 7621259) (m := 70) (Dl := [2, 19, 2, 3, 2, 5, 2, 919, 2, 3, 2, 7, 2, 11, 2, 3, 2, 43, 2, 61, 2, 3, 2, 179, 2, 5, 2, 3, 2, 13, 2, 1117, 2, 3, 2, 5, 2, 37, 2, 3, 2, 857, 2, 23, 2, 3, 2, 739, 2, 83, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 563, 2, 271, 2, 3, 2, 19, 2, 11, 2, 3, 2, 821, 2, 5, 2, 3, 2, 23, 2, 547, 2, 3, 2, 5, 2, 2719, 2, 3, 2, 11, 2, 43, 2, 3, 2, 13, 2, 7, 2, 3, 2, 431, 2, 5, 2, 3, 2, 47, 2, 31, 2, 3, 2, 5, 2, 97, 2, 3, 2, 163, 2, 13, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h71 : ∃ n : ℕ, primeGap n = 142 :=
    cert (p := 10343761) (m := 71) (Dl := [2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 71, 2, 43, 2, 3, 2, 739, 2, 5, 2, 3, 2, 97, 2, 1619, 2, 3, 2, 5, 2, 107, 2, 3, 2, 13, 2, 17, 2, 3, 2, 29, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 769, 2, 59, 2, 3, 2, 5, 2, 13, 2, 3, 2, 37, 2, 2963, 2, 3, 2, 7, 2, 11, 2, 3, 2, 173, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 269, 2, 3, 2, 11, 2, 31, 2, 3, 2, 359, 2, 1019, 2, 3, 2, 179, 2, 5, 2, 3, 2, 7, 2, 73, 2, 3, 2, 5, 2, 607, 2, 3, 2, 131, 2, 7, 2, 3, 2, 491, 2, 389, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h72 : ∃ n : ℕ, primeGap n = 144 :=
    cert (p := 11981443) (m := 72) (Dl := [2, 3, 2, 17, 2, 367, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 173, 2, 3, 2, 5, 2, 2087, 2, 3, 2, 41, 2, 7, 2, 3, 2, 43, 2, 401, 2, 3, 2, 1327, 2, 5, 2, 3, 2, 13, 2, 263, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 113, 2, 3, 2, 1499, 2, 229, 2, 3, 2, 2143, 2, 5, 2, 3, 2, 11, 2, 1229, 2, 3, 2, 5, 2, 541, 2, 3, 2, 31, 2, 19, 2, 3, 2, 97, 2, 107, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 127, 2, 11, 2, 3, 2, 13, 2, 47, 2, 3, 2, 607, 2, 5, 2, 3, 2, 2069, 2, 1873, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h73 : ∃ n : ℕ, primeGap n = 146 :=
    cert (p := 6034247) (m := 73) (Dl := [2, 13, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 887, 2, 3, 2, 5, 2, 19, 2, 3, 2, 907, 2, 7, 2, 3, 2, 199, 2, 463, 2, 3, 2, 47, 2, 5, 2, 3, 2, 89, 2, 29, 2, 3, 2, 5, 2, 1789, 2, 3, 2, 7, 2, 11, 2, 3, 2, 197, 2, 1453, 2, 3, 2, 113, 2, 5, 2, 3, 2, 43, 2, 1091, 2, 3, 2, 5, 2, 13, 2, 3, 2, 809, 2, 311, 2, 3, 2, 17, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 149, 2, 3, 2, 5, 2, 7, 2, 3, 2, 71, 2, 1433, 2, 3, 2, 31, 2, 11, 2, 3, 2, 653, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 1259, 2, 3, 2, 11, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h74 : ∃ n : ℕ, primeGap n = 148 :=
    cert (p := 2010733) (m := 74) (Dl := [2, 3, 2, 67, 2, 991, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 251, 2, 41, 2, 3, 2, 11, 2, 1103, 2, 3, 2, 29, 2, 5, 2, 3, 2, 59, 2, 419, 2, 3, 2, 5, 2, 79, 2, 3, 2, 71, 2, 367, 2, 3, 2, 1151, 2, 7, 2, 3, 2, 617, 2, 5, 2, 3, 2, 43, 2, 11, 2, 3, 2, 5, 2, 641, 2, 3, 2, 23, 2, 487, 2, 3, 2, 7, 2, 887, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 167, 2, 3, 2, 107, 2, 13, 2, 3, 2, 1367, 2, 293, 2, 3, 2, 593, 2, 5, 2, 3, 2, 7, 2, 67, 2, 3, 2, 5, 2, 11, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h75 : ∃ n : ℕ, primeGap n = 150 :=
    cert (p := 13626257) (m := 75) (Dl := [2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 97, 2, 709, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 11, 2, 3, 2, 19, 2, 563, 2, 3, 2, 197, 2, 5, 2, 3, 2, 17, 2, 13, 2, 3, 2, 5, 2, 2879, 2, 3, 2, 163, 2, 43, 2, 3, 2, 29, 2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2, 31, 2, 113, 2, 3, 2, 5, 2, 2153, 2, 3, 2, 1451, 2, 107, 2, 3, 2, 7, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 83, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 23, 2, 3, 2, 613, 2, 13, 2, 3, 2, 947, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 37, 2, 3, 2, 17, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h76 : ∃ n : ℕ, primeGap n = 152 :=
    cert (p := 8421251) (m := 76) (Dl := [2, 137, 2, 3, 2, 13, 2, 7, 2, 3, 2, 83, 2, 5, 2, 3, 2, 89, 2, 1231, 2, 3, 2, 5, 2, 41, 2, 3, 2, 11, 2, 13, 2, 3, 2, 7, 2, 23, 2, 3, 2, 337, 2, 5, 2, 3, 2, 479, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 37, 2, 19, 2, 3, 2, 307, 2, 47, 2, 3, 2, 157, 2, 5, 2, 3, 2, 7, 2, 149, 2, 3, 2, 5, 2, 439, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, 1997, 2, 3, 2, 73, 2, 5, 2, 3, 2, 41, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 1301, 2, 3, 2, 1123, 2, 2887, 2, 3, 2, 103, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 29, 2, 3, 2, 401, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h77 : ∃ n : ℕ, primeGap n = 154 :=
    cert (p := 4652353) (m := 77) (Dl := [2, 3, 2, 1237, 2, 19, 2, 3, 2, 73, 2, 5, 2, 3, 2, 1511, 2, 23, 2, 3, 2, 5, 2, 1097, 2, 3, 2, 157, 2, 29, 2, 3, 2, 31, 2, 7, 2, 3, 2, 41, 2, 5, 2, 3, 2, 83, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 97, 2, 67, 2, 3, 2, 7, 2, 823, 2, 3, 2, 1567, 2, 5, 2, 3, 2, 373, 2, 7, 2, 3, 2, 5, 2, 1583, 2, 3, 2, 17, 2, 397, 2, 3, 2, 109, 2, 31, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 107, 2, 3, 2, 43, 2, 7, 2, 3, 2, 911, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 173, 2, 37, 2, 3, 2, 5, 2, 2029, 2, 3, 2, 7, 2, 691, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h78 : ∃ n : ℕ, primeGap n = 156 :=
    cert (p := 17983717) (m := 78) (Dl := [2, 3, 2, 7, 2, 23, 2, 3, 2, 317, 2, 167, 2, 3, 2, 1031, 2, 5, 2, 3, 2, 17, 2, 29, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 307, 2, 3, 2, 11, 2, 503, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1453, 2, 1481, 2, 3, 2, 1069, 2, 41, 2, 3, 2, 1609, 2, 5, 2, 3, 2, 29, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 107, 2, 31, 2, 3, 2, 1597, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 199, 2, 271, 2, 3, 2, 5, 2, 61, 2, 3, 2, 17, 2, 2671, 2, 3, 2, 7, 2, 13, 2, 3, 2, 137, 2, 5, 2, 3, 2, 83, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h79 : ∃ n : ℕ, primeGap n = 158 :=
    cert (p := 49269581) (m := 79) (Dl := [2, 11, 2, 3, 2, 17, 2, 67, 2, 3, 2, 2593, 2, 5, 2, 3, 2, 89, 2, 5059, 2, 3, 2, 5, 2, 37, 2, 3, 2, 23, 2, 911, 2, 3, 2, 967, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 6793, 2, 263, 2, 3, 2, 5, 2, 29, 2, 3, 2, 19, 2, 313, 2, 3, 2, 7, 2, 11, 2, 3, 2, 3517, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 401, 2, 3, 2, 11, 2, 509, 2, 3, 2, 47, 2, 19, 2, 3, 2, 4783, 2, 5, 2, 3, 2, 7, 2, 2293, 2, 3, 2, 5, 2, 271, 2, 3, 2, 13, 2, 7, 2, 3, 2, 1193, 2, 1483, 2, 3, 2, 83, 2, 5, 2, 3, 2, 101, 2, 137, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 2909, 2, 3, 2, 11, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h80 : ∃ n : ℕ, primeGap n = 160 :=
    cert (p := 33803689) (m := 80) (Dl := [2, 3, 2, 7, 2, 5, 2, 3, 2, 61, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 67, 2, 89, 2, 3, 2, 19, 2, 43, 2, 3, 2, 3169, 2, 5, 2, 3, 2, 1303, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 181, 2, 3019, 2, 3, 2, 461, 2, 7, 2, 3, 2, 191, 2, 5, 2, 3, 2, 11, 2, 107, 2, 3, 2, 5, 2, 23, 2, 3, 2, 53, 2, 557, 2, 3, 2, 7, 2, 149, 2, 3, 2, 13, 2, 5, 2, 3, 2, 2617, 2, 7, 2, 3, 2, 5, 2, 1559, 2, 3, 2, 1663, 2, 11, 2, 3, 2, 4133, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 139, 2, 3, 2, 19, 2, 7, 2, 3, 2, 17, 2, 3499, 2, 3, 2, 109, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h81 : ∃ n : ℕ, primeGap n = 162 :=
    cert (p := 39175217) (m := 81) (Dl := [2, 89, 2, 3, 2, 197, 2, 5, 2, 3, 2, 149, 2, 73, 2, 3, 2, 5, 2, 61, 2, 3, 2, 7, 2, 419, 2, 3, 2, 409, 2, 4153, 2, 3, 2, 13, 2, 5, 2, 3, 2, 17, 2, 1867, 2, 3, 2, 5, 2, 37, 2, 3, 2, 1879, 2, 241, 2, 3, 2, 269, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 1663, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 1061, 2, 3, 2, 2039, 2, 127, 2, 3, 2, 421, 2, 5, 2, 3, 2, 461, 2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 193, 2, 3, 2, 2377, 2, 7, 2, 3, 2, 139, 2, 5, 2, 3, 2, 307, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, 109, 2, 3, 2, 7, 2, 67, 2, 3, 2, 4651, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h82 : ∃ n : ℕ, primeGap n = 164 :=
    cert (p := 20285099) (m := 82) (Dl := [2, 2713, 2, 3, 2, 5, 2, 3011, 2, 3, 2, 7, 2, 937, 2, 3, 2, 83, 2, 41, 2, 3, 2, 29, 2, 5, 2, 3, 2, 31, 2, 17, 2, 3, 2, 5, 2, 941, 2, 3, 2, 19, 2, 101, 2, 3, 2, 89, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 883, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 479, 2, 409, 2, 3, 2, 11, 2, 19, 2, 3, 2, 389, 2, 5, 2, 3, 2, 151, 2, 31, 2, 3, 2, 5, 2, 71, 2, 3, 2, 41, 2, 59, 2, 3, 2, 43, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 131, 2, 11, 2, 3, 2, 5, 2, 109, 2, 3, 2, 3847, 2, 17, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 5, 2, 3, 2, 619, 2, 7, 2, 3, 2, 5, 2, 1481, 2, 3, 2, 751, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h83 : ∃ n : ℕ, primeGap n = 166 :=
    cert (p := 83751121) (m := 83) (Dl := [2, 3, 2, 5, 2, 727, 2, 3, 2, 109, 2, 47, 2, 3, 2, 641, 2, 67, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 2137, 2, 593, 2, 3, 2, 11, 2, 5, 2, 3, 2, 157, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, 457, 2, 113, 2, 3, 2, 17, 2, 7, 2, 3, 2, 173, 2, 5, 2, 3, 2, 8669, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 1031, 2, 3, 2, 7, 2, 43, 2, 3, 2, 41, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 6691, 2, 3, 2, 137, 2, 139, 2, 3, 2, 23, 2, 19, 2, 3, 2, 6011, 2, 5, 2, 3, 2, 7, 2, 521, 2, 3, 2, 5, 2, 719, 2, 3, 2, 2357, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h84 : ∃ n : ℕ, primeGap n = 168 :=
    cert (p := 37305713) (m := 84) (Dl := [2, 5, 2, 3, 2, 11, 2, 19, 2, 3, 2, 5, 2, 269, 2, 3, 2, 37, 2, 47, 2, 3, 2, 7, 2, 499, 2, 3, 2, 71, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 1009, 2, 3, 2, 83, 2, 11, 2, 3, 2, 823, 2, 17, 2, 3, 2, 3259, 2, 5, 2, 3, 2, 7, 2, 439, 2, 3, 2, 5, 2, 131, 2, 3, 2, 1283, 2, 7, 2, 3, 2, 19, 2, 53, 2, 3, 2, 17, 2, 5, 2, 3, 2, 1949, 2, 43, 2, 3, 2, 5, 2, 907, 2, 3, 2, 7, 2, 2251, 2, 3, 2, 13, 2, 11, 2, 3, 2, 983, 2, 5, 2, 3, 2, 23, 2, 281, 2, 3, 2, 5, 2, 73, 2, 3, 2, 11, 2, 13, 2, 3, 2, 2671, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 127, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h85 : ∃ n : ℕ, primeGap n = 170 :=
    cert (p := 27915737) (m := 85) (Dl := [2, 3833, 2, 3, 2, 127, 2, 5, 2, 3, 2, 2221, 2, 17, 2, 3, 2, 5, 2, 2699, 2, 3, 2, 1637, 2, 761, 2, 3, 2, 11, 2, 7, 2, 3, 2, 911, 2, 5, 2, 3, 2, 31, 2, 103, 2, 3, 2, 5, 2, 139, 2, 3, 2, 47, 2, 41, 2, 3, 2, 7, 2, 173, 2, 3, 2, 347, 2, 5, 2, 3, 2, 223, 2, 7, 2, 3, 2, 5, 2, 307, 2, 3, 2, 977, 2, 13, 2, 3, 2, 1103, 2, 89, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 4933, 2, 3, 2, 71, 2, 7, 2, 3, 2, 61, 2, 23, 2, 3, 2, 4993, 2, 5, 2, 3, 2, 163, 2, 37, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 17, 2, 757, 2, 3, 2, 29, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h86 : ∃ n : ℕ, primeGap n = 172 :=
    cert (p := 38394127) (m := 86) (Dl := [2, 3, 2, 73, 2, 223, 2, 3, 2, 773, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 67, 2, 31, 2, 3, 2, 5, 2, 577, 2, 3, 2, 13, 2, 41, 2, 3, 2, 7, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 6053, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 19, 2, 3, 2, 37, 2, 23, 2, 3, 2, 1823, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 907, 2, 3, 2, 947, 2, 7, 2, 3, 2, 43, 2, 541, 2, 3, 2, 2971, 2, 5, 2, 3, 2, 13, 2, 101, 2, 3, 2, 5, 2, 179, 2, 3, 2, 7, 2, 47, 2, 3, 2, 11, 2, 127, 2, 3, 2, 181, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 73, 2, 3, 2, 3463, 2, 67, 2, 3, 2, 3911, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h87 : ∃ n : ℕ, primeGap n = 174 :=
    cert (p := 52721113) (m := 87) (Dl := [2, 3, 2, 149, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 23, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 19, 2, 3, 2, 107, 2, 13, 2, 3, 2, 271, 2, 5, 2, 3, 2, 29, 2, 59, 2, 3, 2, 5, 2, 53, 2, 3, 2, 139, 2, 31, 2, 3, 2, 4001, 2, 7, 2, 3, 2, 6871, 2, 5, 2, 3, 2, 37, 2, 5683, 2, 3, 2, 5, 2, 89, 2, 3, 2, 13, 2, 41, 2, 3, 2, 7, 2, 163, 2, 3, 2, 431, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 173, 2, 17, 2, 3, 2, 257, 2, 983, 2, 3, 2, 263, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 653, 2, 7, 2, 3, 2, 17, 2, 199, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 883, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h88 : ∃ n : ℕ, primeGap n = 176 :=
    cert (p := 38089277) (m := 88) (Dl := [2, 59, 2, 3, 2, 73, 2, 5, 2, 3, 2, 7, 2, 1051, 2, 3, 2, 5, 2, 31, 2, 3, 2, 2969, 2, 7, 2, 3, 2, 1949, 2, 2053, 2, 3, 2, 4583, 2, 5, 2, 3, 2, 19, 2, 271, 2, 3, 2, 5, 2, 241, 2, 3, 2, 7, 2, 17, 2, 3, 2, 11, 2, 769, 2, 3, 2, 3907, 2, 5, 2, 3, 2, 1801, 2, 53, 2, 3, 2, 5, 2, 19, 2, 3, 2, 1381, 2, 13, 2, 3, 2, 17, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 5521, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 37, 2, 3593, 2, 3, 2, 59, 2, 2237, 2, 3, 2, 11, 2, 5, 2, 3, 2, 5023, 2, 47, 2, 3, 2, 5, 2, 971, 2, 3, 2, 31, 2, 101, 2, 3, 2, 797, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 277, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h89 : ∃ n : ℕ, primeGap n = 178 :=
    cert (p := 39389989) (m := 89) (Dl := [2, 3, 2, 59, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 151, 2, 13, 2, 3, 2, 107, 2, 71, 2, 3, 2, 421, 2, 5, 2, 3, 2, 7, 2, 3049, 2, 3, 2, 5, 2, 17, 2, 3, 2, 293, 2, 7, 2, 3, 2, 2713, 2, 467, 2, 3, 2, 23, 2, 5, 2, 3, 2, 19, 2, 229, 2, 3, 2, 5, 2, 2953, 2, 3, 2, 7, 2, 3041, 2, 3, 2, 53, 2, 61, 2, 3, 2, 6011, 2, 5, 2, 3, 2, 37, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 101, 2, 137, 2, 3, 2, 43, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 191, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 257, 2, 3, 2, 787, 2, 17, 2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 2797, 2, 3, 2, 5, 2, 1481, 2, 3, 2, 71, 2, 37, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h90 : ∃ n : ℕ, primeGap n = 180 :=
    cert (p := 17051707) (m := 90) (Dl := [2, 3, 2, 3433, 2, 7, 2, 3, 2, 23, 2, 179, 2, 3, 2, 13, 2, 5, 2, 3, 2, 101, 2, 17, 2, 3, 2, 5, 2, 823, 2, 3, 2, 7, 2, 53, 2, 3, 2, 317, 2, 11, 2, 3, 2, 103, 2, 5, 2, 3, 2, 19, 2, 2741, 2, 3, 2, 5, 2, 31, 2, 3, 2, 11, 2, 571, 2, 3, 2, 41, 2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 653, 2, 349, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 2351, 2, 3, 2, 691, 2, 23, 2, 3, 2, 113, 2, 5, 2, 3, 2, 311, 2, 613, 2, 3, 2, 5, 2, 13, 2, 3, 2, 2851, 2, 17, 2, 3, 2, 11, 2, 7, 2, 3, 2, 277, 2, 5, 2, 3, 2, 53, 2, 73, 2, 3, 2, 5, 2, 37, 2, 3, 2, 941, 2, 337, 2, 3, 2, 7, 2, 167, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h91 : ∃ n : ℕ, primeGap n = 182 :=
    cert (p := 36271601) (m := 91) (Dl := [2, 109, 2, 3, 2, 59, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 223, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 139, 2, 3, 2, 61, 2, 47, 2, 3, 2, 31, 2, 5, 2, 3, 2, 227, 2, 13, 2, 3, 2, 5, 2, 3943, 2, 3, 2, 43, 2, 29, 2, 3, 2, 23, 2, 7, 2, 3, 2, 131, 2, 5, 2, 3, 2, 3833, 2, 3221, 2, 3, 2, 5, 2, 1609, 2, 3, 2, 269, 2, 17, 2, 3, 2, 7, 2, 71, 2, 3, 2, 13, 2, 5, 2, 3, 2, 137, 2, 7, 2, 3, 2, 5, 2, 983, 2, 3, 2, 29, 2, 67, 2, 3, 2, 17, 2, 13, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 43, 2, 3, 2, 2131, 2, 7, 2, 3, 2, 41, 2, 23, 2, 3, 2, 11, 2, 5, 2, 3, 2, 53, 2, 2039, 2, 3, 2, 5, 2, 1123, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h92 : ∃ n : ℕ, primeGap n = 184 :=
    cert (p := 79167733) (m := 92) (Dl := [2, 3, 2, 11, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 1471, 2, 13, 2, 3, 2, 5, 2, 103, 2, 3, 2, 41, 2, 8623, 2, 3, 2, 7, 2, 31, 2, 3, 2, 43, 2, 5, 2, 3, 2, 137, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 2447, 2, 17, 2, 3, 2, 1171, 2, 197, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 97, 2, 3, 2, 5, 2, 23, 2, 3, 2, 4649, 2, 7, 2, 3, 2, 17, 2, 13, 2, 3, 2, 211, 2, 5, 2, 3, 2, 227, 2, 1549, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 167, 2, 3, 2, 547, 2, 43, 2, 3, 2, 23, 2, 5, 2, 3, 2, 11, 2, 983, 2, 3, 2, 5, 2, 3331, 2, 3, 2, 13, 2, 29, 2, 3, 2, 617, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 109, 2, 37, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 11, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h93 : ∃ n : ℕ, primeGap n = 186 :=
    cert (p := 147684137) (m := 93) (Dl := [2, 59, 2, 3, 2, 769, 2, 5, 2, 3, 2, 97, 2, 17, 2, 3, 2, 5, 2, 227, 2, 3, 2, 229, 2, 11, 2, 3, 2, 1217, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 193, 2, 103, 2, 3, 2, 5, 2, 7, 2, 3, 2, 151, 2, 1237, 2, 3, 2, 89, 2, 13, 2, 3, 2, 223, 2, 5, 2, 3, 2, 109, 2, 29, 2, 3, 2, 5, 2, 31, 2, 3, 2, 6581, 2, 521, 2, 3, 2, 3433, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2, 389, 2, 347, 2, 3, 2, 5, 2, 5449, 2, 3, 2, 11, 2, 17, 2, 3, 2, 7, 2, 79, 2, 3, 2, 8123, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 67, 2, 19, 2, 3, 2, 17, 2, 107, 2, 3, 2, 47, 2, 5, 2, 3, 2, 7, 2, 1231, 2, 3, 2, 5, 2, 83, 2, 3, 2, 23, 2, 7, 2, 3, 2, 11, 2, 2903, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h94 : ∃ n : ℕ, primeGap n = 188 :=
    cert (p := 134065829) (m := 94) (Dl := [2, 173, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 19, 2, 3, 2, 967, 2, 257, 2, 3, 2, 1583, 2, 5, 2, 3, 2, 17, 2, 61, 2, 3, 2, 5, 2, 13, 2, 3, 2, 137, 2, 23, 2, 3, 2, 11, 2, 149, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3253, 2, 9187, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1109, 2, 10733, 2, 3, 2, 349, 2, 5531, 2, 3, 2, 4663, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 17, 2, 3, 2, 97, 2, 103, 2, 3, 2, 1217, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 47, 2, 89, 2, 3, 2, 5, 2, 19, 2, 3, 2, 17, 2, 71, 2, 3, 2, 7, 2, 3137, 2, 3, 2, 227, 2, 5, 2, 3, 2, 31, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 53, 2, 4099, 2, 3, 2, 13, 2, 83, 2, 3, 2, 661, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h95 : ∃ n : ℕ, primeGap n = 190 :=
    cert (p := 142414669) (m := 95) (Dl := [2, 3, 2, 353, 2, 5, 2, 3, 2, 11, 2, 1223, 2, 3, 2, 5, 2, 61, 2, 3, 2, 113, 2, 2339, 2, 3, 2, 7873, 2, 7, 2, 3, 2, 709, 2, 5, 2, 3, 2, 19, 2, 71, 2, 3, 2, 5, 2, 367, 2, 3, 2, 97, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 787, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 73, 2, 13, 2, 3, 2, 191, 2, 1553, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 41, 2, 3, 2, 5, 2, 1979, 2, 3, 2, 23, 2, 7, 2, 3, 2, 269, 2, 11, 2, 3, 2, 2087, 2, 5, 2, 3, 2, 2243, 2, 79, 2, 3, 2, 5, 2, 631, 2, 3, 2, 7, 2, 37, 2, 3, 2, 4273, 2, 5101, 2, 3, 2, 19, 2, 5, 2, 3, 2, 521, 2, 13, 2, 3, 2, 5, 2, 31, 2, 3, 2, 47, 2, 479, 2, 3, 2, 1061, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h96 : ∃ n : ℕ, primeGap n = 192 :=
    cert (p := 123454691) (m := 96) (Dl := [2, 397, 2, 3, 2, 17, 2, 317, 2, 3, 2, 173, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 647, 2, 3, 2, 13, 2, 7, 2, 3, 2, 11, 2, 71, 2, 3, 2, 163, 2, 5, 2, 3, 2, 863, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 73, 2, 3, 2, 8221, 2, 47, 2, 3, 2, 43, 2, 5, 2, 3, 2, 29, 2, 11, 2, 3, 2, 5, 2, 23, 2, 3, 2, 83, 2, 463, 2, 3, 2, 4201, 2, 61, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 79, 2, 3, 2, 5, 2, 7, 2, 3, 2, 503, 2, 41, 2, 3, 2, 109, 2, 3187, 2, 3, 2, 23, 2, 5, 2, 3, 2, 37, 2, 307, 2, 3, 2, 5, 2, 11, 2, 3, 2, 2749, 2, 5849, 2, 3, 2, 8581, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 17, 2, 3, 2, 71, 2, 103, 2, 3, 2, 7, 2, 883, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h97 : ∃ n : ℕ, primeGap n = 194 :=
    cert (p := 166726367) (m := 97) (Dl := [2, 337, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 149, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 53, 2, 3, 2, 137, 2, 7, 2, 3, 2, 37, 2, 5, 2, 3, 2, 103, 2, 383, 2, 3, 2, 5, 2, 11, 2, 3, 2, 359, 2, 29, 2, 3, 2, 7, 2, 17, 2, 3, 2, 4241, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 683, 2, 3, 2, 131, 2, 2617, 2, 3, 2, 101, 2, 41, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 37, 2, 3, 2, 29, 2, 7, 2, 3, 2, 11621, 2, 127, 2, 3, 2, 439, 2, 5, 2, 3, 2, 53, 2, 19, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 509, 2, 3, 2, 23, 2, 5399, 2, 3, 2, 43, 2, 5, 2, 3, 2, 739, 2, 17, 2, 3, 2, 5, 2, 1481, 2, 3, 2, 41, 2, 3331, 2, 3, 2, 13, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 3191, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h98 : ∃ n : ℕ, primeGap n = 196 :=
    cert (p := 70396393) (m := 98) (Dl := [2, 3, 2, 1453, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 1013, 2, 139, 2, 3, 2, 5, 2, 7, 2, 3, 2, 263, 2, 8221, 2, 3, 2, 29, 2, 71, 2, 3, 2, 1237, 2, 5, 2, 3, 2, 17, 2, 349, 2, 3, 2, 5, 2, 11, 2, 3, 2, 109, 2, 1663, 2, 3, 2, 1831, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 11, 2, 5861, 2, 3, 2, 5, 2, 107, 2, 3, 2, 127, 2, 103, 2, 3, 2, 7, 2, 97, 2, 3, 2, 269, 2, 5, 2, 3, 2, 59, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 181, 2, 11, 2, 3, 2, 313, 2, 2357, 2, 3, 2, 233, 2, 5, 2, 3, 2, 7, 2, 4799, 2, 3, 2, 5, 2, 23, 2, 3, 2, 17, 2, 7, 2, 3, 2, 13, 2, 41, 2, 3, 2, 47, 2, 5, 2, 3, 2, 227, 2, 53, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 13, 2, 3, 2, 19, 2, 11, 2, 3, 2, 23, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h99 : ∃ n : ℕ, primeGap n = 198 :=
    cert (p := 46006769) (m := 99) (Dl := [2, 19, 2, 3, 2, 5, 2, 17, 2, 3, 2, 2579, 2, 239, 2, 3, 2, 229, 2, 29, 2, 3, 2, 7, 2, 5, 2, 3, 2, 37, 2, 269, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 101, 2, 3, 2, 83, 2, 2027, 2, 3, 2, 67, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 827, 2, 3, 2, 631, 2, 47, 2, 3, 2, 19, 2, 7, 2, 3, 2, 263, 2, 5, 2, 3, 2, 89, 2, 43, 2, 3, 2, 5, 2, 929, 2, 3, 2, 61, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 13, 2, 5, 2, 3, 2, 677, 2, 7, 2, 3, 2, 5, 2, 107, 2, 3, 2, 2549, 2, 337, 2, 3, 2, 103, 2, 13, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 463, 2, 3, 2, 5, 2, 359, 2, 3, 2, 313, 2, 7, 2, 3, 2, 47, 2, 11, 2, 3, 2, 5689, 2, 5, 2, 3, 2, 883, 2, 971, 2, 3, 2, 5, 2, 67, 2, 3, 2, 7, 2, 29, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h100 : ∃ n : ℕ, primeGap n = 200 :=
    cert (p := 378043979) (m := 100) (Dl := [2, 7, 2, 3, 2, 5, 2, 1031, 2, 3, 2, 13, 2, 79, 2, 3, 2, 7699, 2, 139, 2, 3, 2, 43, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 13, 2, 3, 2, 181, 2, 7, 2, 3, 2, 691, 2, 11, 2, 3, 2, 7753, 2, 5, 2, 3, 2, 31, 2, 647, 2, 3, 2, 5, 2, 911, 2, 3, 2, 7, 2, 151, 2, 3, 2, 3319, 2, 37, 2, 3, 2, 12799, 2, 5, 2, 3, 2, 13, 2, 53, 2, 3, 2, 5, 2, 23, 2, 3, 2, 199, 2, 19, 2, 3, 2, 29, 2, 43, 2, 3, 2, 7, 2, 5, 2, 3, 2, 113, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 101, 2, 17, 2, 3, 2, 11, 2, 17599, 2, 3, 2, 23, 2, 5, 2, 3, 2, 293, 2, 233, 2, 3, 2, 5, 2, 2731, 2, 3, 2, 149, 2, 89, 2, 3, 2, 13, 2, 7, 2, 3, 2, 773, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 83, 2, 3, 2, 47, 2, 13, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h101 : ∃ n : ℕ, primeGap n = 202 :=
    cert (p := 107534587) (m := 101) (Dl := [2, 3, 2, 23, 2, 313, 2, 3, 2, 2531, 2, 101, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 6073, 2, 3, 2, 5, 2, 37, 2, 3, 2, 73, 2, 7, 2, 3, 2, 761, 2, 31, 2, 3, 2, 269, 2, 5, 2, 3, 2, 17, 2, 149, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 769, 2, 3, 2, 941, 2, 3217, 2, 3, 2, 2549, 2, 5, 2, 3, 2, 11, 2, 5741, 2, 3, 2, 5, 2, 41, 2, 3, 2, 4987, 2, 23, 2, 3, 2, 13, 2, 409, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 43, 2, 3, 2, 5, 2, 7, 2, 3, 2, 257, 2, 11, 2, 3, 2, 83, 2, 191, 2, 3, 2, 1933, 2, 5, 2, 3, 2, 23, 2, 47, 2, 3, 2, 5, 2, 19, 2, 3, 2, 17, 2, 353, 2, 3, 2, 2417, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 41, 2, 9901, 2, 3, 2, 5, 2, 73, 2, 3, 2, 389, 2, 1583, 2, 3, 2, 7, 2, 11, 2, 3, 2, 1021, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h102 : ∃ n : ℕ, primeGap n = 204 :=
    cert (p := 112098817) (m := 102) (Dl := [2, 3, 2, 31, 2, 9227, 2, 3, 2, 359, 2, 1109, 2, 3, 2, 7, 2, 5, 2, 3, 2, 67, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 907, 2, 277, 2, 3, 2, 13, 2, 251, 2, 3, 2, 37, 2, 5, 2, 3, 2, 53, 2, 107, 2, 3, 2, 5, 2, 11, 2, 3, 2, 521, 2, 13, 2, 3, 2, 83, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 61, 2, 3, 2, 181, 2, 139, 2, 3, 2, 7, 2, 1493, 2, 3, 2, 97, 2, 5, 2, 3, 2, 179, 2, 7, 2, 3, 2, 5, 2, 37, 2, 3, 2, 23, 2, 11, 2, 3, 2, 991, 2, 29, 2, 3, 2, 2687, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 4057, 2, 3, 2, 89, 2, 7, 2, 3, 2, 2833, 2, 43, 2, 3, 2, 173, 2, 5, 2, 3, 2, 71, 2, 101, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 17, 2, 3, 2, 29, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 73, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h103 : ∃ n : ℕ, primeGap n = 206 :=
    cert (p := 232423823) (m := 103) (Dl := [2, 5, 2, 3, 2, 11, 2, 521, 2, 3, 2, 5, 2, 571, 2, 3, 2, 13, 2, 127, 2, 3, 2, 17, 2, 7, 2, 3, 2, 563, 2, 5, 2, 3, 2, 761, 2, 109, 2, 3, 2, 5, 2, 13, 2, 3, 2, 67, 2, 11, 2, 3, 2, 7, 2, 349, 2, 3, 2, 47, 2, 5, 2, 3, 2, 191, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 23, 2, 19, 2, 3, 2, 12101, 2, 419, 2, 3, 2, 10243, 2, 5, 2, 3, 2, 7, 2, 53, 2, 3, 2, 5, 2, 101, 2, 3, 2, 97, 2, 7, 2, 3, 2, 113, 2, 11, 2, 3, 2, 173, 2, 5, 2, 3, 2, 17, 2, 29, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 271, 2, 3, 2, 71, 2, 61, 2, 3, 2, 37, 2, 5, 2, 3, 2, 19, 2, 757, 2, 3, 2, 5, 2, 43, 2, 3, 2, 3121, 2, 23, 2, 3, 2, 13, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 29, 2, 401, 2, 3, 2, 5, 2, 7, 2, 3, 2, 6763, 2, 13, 2, 3, 2, 11, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h104 : ∃ n : ℕ, primeGap n = 208 :=
    cert (p := 192983851) (m := 104) (Dl := [2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 6607, 2, 3, 2, 59, 2, 13, 2, 3, 2, 2339, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 6379, 2, 3, 2, 3863, 2, 19, 2, 3, 2, 31, 2, 1523, 2, 3, 2, 7, 2, 5, 2, 3, 2, 2089, 2, 2309, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 11, 2, 3, 2, 47, 2, 157, 2, 3, 2, 1559, 2, 5, 2, 3, 2, 3469, 2, 7517, 2, 3, 2, 5, 2, 13, 2, 3, 2, 29, 2, 3203, 2, 3, 2, 43, 2, 7, 2, 3, 2, 3583, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 223, 2, 3, 2, 193, 2, 17, 2, 3, 2, 7, 2, 11, 2, 3, 2, 103, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 11, 2, 163, 2, 3, 2, 17, 2, 3631, 2, 3, 2, 107, 2, 5, 2, 3, 2, 7, 2, 167, 2, 3, 2, 5, 2, 7151, 2, 3, 2, 73, 2, 7, 2, 3, 2, 83, 2, 6637, 2, 3, 2, 23, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h105 : ∃ n : ℕ, primeGap n = 210 :=
    cert (p := 20831323) (m := 105) (Dl := [2, 3, 2, 11, 2, 71, 2, 3, 2, 37, 2, 5, 2, 3, 2, 389, 2, 17, 2, 3, 2, 5, 2, 283, 2, 3, 2, 101, 2, 19, 2, 3, 2, 2333, 2, 1223, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 877, 2, 1487, 2, 3, 2, 47, 2, 1217, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 547, 2, 3, 2, 5, 2, 37, 2, 3, 2, 31, 2, 167, 2, 3, 2, 1019, 2, 7, 2, 3, 2, 83, 2, 5, 2, 3, 2, 19, 2, 79, 2, 3, 2, 5, 2, 11, 2, 3, 2, 103, 2, 17, 2, 3, 2, 7, 2, 173, 2, 3, 2, 4079, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 71, 2, 13, 2, 3, 2, 17, 2, 43, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 593, 2, 3, 2, 421, 2, 7, 2, 3, 2, 151, 2, 107, 2, 3, 2, 139, 2, 5, 2, 3, 2, 199, 2, 1433, 2, 3, 2, 5, 2, 3823, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h106 : ∃ n : ℕ, primeGap n = 212 :=
    cert (p := 215949407) (m := 106) (Dl := [2, 13, 2, 3, 2, 101, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 37, 2, 3, 2, 857, 2, 7, 2, 3, 2, 11, 2, 131, 2, 3, 2, 47, 2, 5, 2, 3, 2, 5903, 2, 97, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2, 3203, 2, 3, 2, 14143, 2, 373, 2, 3, 2, 967, 2, 5, 2, 3, 2, 151, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 103, 2, 719, 2, 3, 2, 19, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2, 67, 2, 89, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 1931, 2, 3, 2, 6037, 2, 13789, 2, 3, 2, 431, 2, 5, 2, 3, 2, 13, 2, 797, 2, 3, 2, 5, 2, 11, 2, 3, 2, 347, 2, 23, 2, 3, 2, 2381, 2, 7, 2, 3, 2, 263, 2, 5, 2, 3, 2, 11, 2, 383, 2, 3, 2, 5, 2, 61, 2, 3, 2, 79, 2, 41, 2, 3, 2, 7, 2, 17, 2, 3, 2, 317, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 251, 2, 3, 2, 19, 2, 11, 2, 3, 2, 13, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h107 : ∃ n : ℕ, primeGap n = 214 :=
    cert (p := 253878403) (m := 107) (Dl := [2, 3, 2, 43, 2, 11159, 2, 3, 2, 5051, 2, 5, 2, 3, 2, 1471, 2, 13883, 2, 3, 2, 5, 2, 11, 2, 3, 2, 197, 2, 631, 2, 3, 2, 19, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 73, 2, 3, 2, 5, 2, 7, 2, 3, 2, 127, 2, 71, 2, 3, 2, 239, 2, 13, 2, 3, 2, 1559, 2, 5, 2, 3, 2, 467, 2, 9239, 2, 3, 2, 5, 2, 3011, 2, 3, 2, 83, 2, 11, 2, 3, 2, 37, 2, 7, 2, 3, 2, 3313, 2, 5, 2, 3, 2, 1051, 2, 509, 2, 3, 2, 5, 2, 619, 2, 3, 2, 13, 2, 61, 2, 3, 2, 7, 2, 439, 2, 3, 2, 53, 2, 5, 2, 3, 2, 5417, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 19, 2, 4639, 2, 3, 2, 29, 2, 11, 2, 3, 2, 547, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 79, 2, 19, 2, 3, 2, 59, 2, 5, 2, 3, 2, 13, 2, 41, 2, 3, 2, 5, 2, 4363, 2, 3, 2, 7, 2, 337, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h108 : ∃ n : ℕ, primeGap n = 216 :=
    cert (p := 202551667) (m := 108) (Dl := [2, 3, 2, 7, 2, 1033, 2, 3, 2, 2741, 2, 11, 2, 3, 2, 6263, 2, 5, 2, 3, 2, 29, 2, 9949, 2, 3, 2, 5, 2, 1259, 2, 3, 2, 11, 2, 7369, 2, 3, 2, 1823, 2, 113, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 2477, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 2251, 2, 3, 2, 31, 2, 13, 2, 3, 2, 53, 2, 5, 2, 3, 2, 107, 2, 613, 2, 3, 2, 5, 2, 109, 2, 3, 2, 19, 2, 101, 2, 3, 2, 11, 2, 7, 2, 3, 2, 139, 2, 5, 2, 3, 2, 59, 2, 61, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 233, 2, 3, 2, 7, 2, 19, 2, 3, 2, 1889, 2, 5, 2, 3, 2, 331, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 17, 2, 23, 2, 3, 2, 12241, 2, 1151, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 10477, 2, 3, 2, 5, 2, 701, 2, 3, 2, 181, 2, 7, 2, 3, 2, 11491, 2, 73, 2, 3, 2, 29, 2, 5, 2, 3, 2, 13, 2, 191, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h109 : ∃ n : ℕ, primeGap n = 218 :=
    cert (p := 327966101) (m := 109) (Dl := [2, 5851, 2, 3, 2, 7, 2, 9749, 2, 3, 2, 37, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 179, 2, 3, 2, 23, 2, 11, 2, 3, 2, 1033, 2, 67, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 73, 2, 3, 2, 5, 2, 89, 2, 3, 2, 467, 2, 7, 2, 3, 2, 1249, 2, 1019, 2, 3, 2, 53, 2, 5, 2, 3, 2, 10771, 2, 257, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 17, 2, 3, 2, 13, 2, 11, 2, 3, 2, 43, 2, 5, 2, 3, 2, 79, 2, 14533, 2, 3, 2, 5, 2, 2017, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, 131, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 647, 2, 3, 2, 5, 2, 7, 2, 3, 2, 193, 2, 71, 2, 3, 2, 41, 2, 7433, 2, 3, 2, 4159, 2, 5, 2, 3, 2, 23, 2, 401, 2, 3, 2, 5, 2, 19, 2, 3, 2, 4751, 2, 83, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13901, 2, 5, 2, 3, 2, 353, 2, 13, 2, 3, 2, 5, 2, 29, 2, 3, 2, 1933, 2, 7151, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h110 : ∃ n : ℕ, primeGap n = 220 :=
    cert (p := 47326693) (m := 110) (Dl := [2, 3, 2, 11, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 23, 2, 331, 2, 3, 2, 5, 2, 2939, 2, 3, 2, 13, 2, 67, 2, 3, 2, 7, 2, 89, 2, 3, 2, 2521, 2, 5, 2, 3, 2, 19, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 41, 2, 29, 2, 3, 2, 5477, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 1399, 2, 3, 2, 5, 2, 19, 2, 3, 2, 829, 2, 7, 2, 3, 2, 137, 2, 43, 2, 3, 2, 17, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 307, 2, 3, 2, 431, 2, 109, 2, 3, 2, 2753, 2, 5, 2, 3, 2, 11, 2, 6793, 2, 3, 2, 5, 2, 1279, 2, 3, 2, 1777, 2, 349, 2, 3, 2, 23, 2, 73, 2, 3, 2, 7, 2, 5, 2, 3, 2, 139, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 743, 2, 11, 2, 3, 2, 13, 2, 1931, 2, 3, 2, 101, 2, 5, 2, 3, 2, 6073, 2, 19, 2, 3, 2, 5, 2, 1277, 2, 3, 2, 1409, 2, 13, 2, 3, 2, 89, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h111 : ∃ n : ℕ, primeGap n = 222 :=
    cert (p := 122164747) (m := 111) (Dl := [2, 3, 2, 59, 2, 23, 2, 3, 2, 11, 2, 1321, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 443, 2, 13, 2, 3, 2, 37, 2, 41, 2, 3, 2, 8923, 2, 5, 2, 3, 2, 23, 2, 11, 2, 3, 2, 5, 2, 97, 2, 3, 2, 10139, 2, 19, 2, 3, 2, 227, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 739, 2, 31, 2, 3, 2, 5, 2, 2699, 2, 3, 2, 53, 2, 73, 2, 3, 2, 7, 2, 29, 2, 3, 2, 101, 2, 5, 2, 3, 2, 229, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2, 17, 2, 3, 2, 1399, 2, 571, 2, 3, 2, 61, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 419, 2, 3, 2, 103, 2, 7, 2, 3, 2, 17, 2, 5113, 2, 3, 2, 13, 2, 5, 2, 3, 2, 67, 2, 1993, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 11, 2, 3, 2, 23, 2, 13, 2, 3, 2, 71, 2, 5, 2, 3, 2, 9941, 2, 149, 2, 3, 2, 5, 2, 797, 2, 3, 2, 83, 2, 251, 2, 3, 2, 131, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h112 : ∃ n : ℕ, primeGap n = 224 :=
    cert (p := 409866323) (m := 112) (Dl := [2, 5, 2, 3, 2, 1049, 2, 7, 2, 3, 2, 5, 2, 347, 2, 3, 2, 461, 2, 1237, 2, 3, 2, 11, 2, 389, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 6869, 2, 3, 2, 5, 2, 29, 2, 3, 2, 23, 2, 7, 2, 3, 2, 331, 2, 13, 2, 3, 2, 101, 2, 5, 2, 3, 2, 107, 2, 11, 2, 3, 2, 5, 2, 151, 2, 3, 2, 7, 2, 67, 2, 3, 2, 31, 2, 479, 2, 3, 2, 11, 2, 5, 2, 3, 2, 97, 2, 4327, 2, 3, 2, 5, 2, 37, 2, 3, 2, 13, 2, 227, 2, 3, 2, 53, 2, 929, 2, 3, 2, 7, 2, 5, 2, 3, 2, 89, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 19, 2, 23, 2, 3, 2, 9631, 2, 31, 2, 3, 2, 3967, 2, 5, 2, 3, 2, 11, 2, 17, 2, 3, 2, 5, 2, 109, 2, 3, 2, 3547, 2, 15919, 2, 3, 2, 43, 2, 7, 2, 3, 2, 61, 2, 5, 2, 3, 2, 13, 2, 401, 2, 3, 2, 5, 2, 619, 2, 3, 2, 2693, 2, 11, 2, 3, 2, 7, 2, 14669, 2, 3, 2, 83, 2, 5, 2, 3, 2, 4057, 2, 7, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h113 : ∃ n : ℕ, primeGap n = 226 :=
    cert (p := 519653371) (m := 113) (Dl := [2, 3, 2, 5, 2, 6899, 2, 3, 2, 13, 2, 101, 2, 3, 2, 11, 2, 79, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1871, 2, 5413, 2, 3, 2, 13399, 2, 37, 2, 3, 2, 2039, 2, 5, 2, 3, 2, 14627, 2, 11, 2, 3, 2, 5, 2, 103, 2, 3, 2, 229, 2, 149, 2, 3, 2, 883, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 13, 2, 3137, 2, 3, 2, 5, 2, 17, 2, 3, 2, 3119, 2, 71, 2, 3, 2, 7, 2, 47, 2, 3, 2, 5839, 2, 5, 2, 3, 2, 1459, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 17, 2, 10007, 2, 3, 2, 7951, 2, 191, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 21673, 2, 3, 2, 5, 2, 31, 2, 3, 2, 911, 2, 7, 2, 3, 2, 13, 2, 7537, 2, 3, 2, 211, 2, 5, 2, 3, 2, 21187, 2, 131, 2, 3, 2, 5, 2, 41, 2, 3, 2, 7, 2, 11, 2, 3, 2, 37, 2, 17, 2, 3, 2, 47, 2, 5, 2, 3, 2, 15187, 2, 29, 2, 3, 2, 5, 2, 5441, 2, 3, 2, 19, 2, 3221, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h114 : ∃ n : ℕ, primeGap n = 228 :=
    cert (p := 895858039) (m := 114) (Dl := [2, 3, 2, 5417, 2, 5, 2, 3, 2, 71, 2, 11, 2, 3, 2, 5, 2, 31, 2, 3, 2, 7, 2, 20347, 2, 3, 2, 13, 2, 89, 2, 3, 2, 11, 2, 5, 2, 3, 2, 443, 2, 439, 2, 3, 2, 5, 2, 43, 2, 3, 2, 197, 2, 13, 2, 3, 2, 37, 2, 53, 2, 3, 2, 7, 2, 5, 2, 3, 2, 421, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 8039, 2, 223, 2, 3, 2, 127, 2, 17, 2, 3, 2, 743, 2, 5, 2, 3, 2, 11, 2, 20921, 2, 3, 2, 5, 2, 97, 2, 3, 2, 19, 2, 4567, 2, 3, 2, 16829, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 4421, 2, 3, 2, 31, 2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 499, 2, 5, 2, 3, 2, 16103, 2, 7, 2, 3, 2, 5, 2, 137, 2, 3, 2, 23, 2, 2423, 2, 3, 2, 23981, 2, 28597, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 113, 2, 3, 2, 41, 2, 7, 2, 3, 2, 89, 2, 11, 2, 3, 2, 6781, 2, 5, 2, 3, 2, 43, 2, 61, 2, 3, 2, 5, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h115 : ∃ n : ℕ, primeGap n = 230 :=
    cert (p := 607010093) (m := 115) (Dl := [2, 5, 2, 3, 2, 257, 2, 31, 2, 3, 2, 5, 2, 11, 2, 3, 2, 73, 2, 53, 2, 3, 2, 7, 2, 19, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13147, 2, 3, 2, 401, 2, 17, 2, 3, 2, 137, 2, 1087, 2, 3, 2, 617, 2, 5, 2, 3, 2, 7, 2, 2447, 2, 3, 2, 5, 2, 79, 2, 3, 2, 89, 2, 7, 2, 3, 2, 17, 2, 15413, 2, 3, 2, 13, 2, 5, 2, 3, 2, 97, 2, 3677, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 1949, 2, 3, 2, 41, 2, 13, 2, 3, 2, 16661, 2, 5, 2, 3, 2, 53, 2, 397, 2, 3, 2, 5, 2, 23, 2, 3, 2, 43, 2, 19, 2, 3, 2, 223, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 2657, 2, 107, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 2339, 2, 3, 2, 1297, 2, 6661, 2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 29, 2, 3, 2, 5, 2, 13, 2, 3, 2, 83, 2, 367, 2, 3, 2, 199, 2, 7, 2, 3, 2, 101, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 43, 2, 3, 2, 277, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h116 : ∃ n : ℕ, primeGap n = 232 :=
    cert (p := 525436489) (m := 116) (Dl := [2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 14591, 2, 3, 2, 5, 2, 19, 2, 3, 2, 137, 2, 7, 2, 3, 2, 193, 2, 37, 2, 3, 2, 1523, 2, 5, 2, 3, 2, 29, 2, 163, 2, 3, 2, 5, 2, 9949, 2, 3, 2, 7, 2, 313, 2, 3, 2, 47, 2, 11, 2, 3, 2, 73, 2, 5, 2, 3, 2, 911, 2, 13, 2, 3, 2, 5, 2, 15107, 2, 3, 2, 11, 2, 7561, 2, 3, 2, 31, 2, 67, 2, 3, 2, 7, 2, 5, 2, 3, 2, 5591, 2, 277, 2, 3, 2, 5, 2, 7, 2, 3, 2, 349, 2, 14057, 2, 3, 2, 41, 2, 167, 2, 3, 2, 13, 2, 5, 2, 3, 2, 8467, 2, 19, 2, 3, 2, 5, 2, 197, 2, 3, 2, 211, 2, 23, 2, 3, 2, 11, 2, 7, 2, 3, 2, 101, 2, 5, 2, 3, 2, 1609, 2, 43, 2, 3, 2, 5, 2, 523, 2, 3, 2, 107, 2, 17, 2, 3, 2, 7, 2, 233, 2, 3, 2, 227, 2, 5, 2, 3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 89, 2, 3, 2, 13, 2, 317, 2, 3, 2, 17, 2, 73, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 19949, 2, 3, 2, 5, 2, 13, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h117 : ∃ n : ℕ, primeGap n = 234 :=
    cert (p := 189695659) (m := 117) (Dl := [2, 3, 2, 139, 2, 5, 2, 3, 2, 79, 2, 11, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 73, 2, 3, 2, 383, 2, 4241, 2, 3, 2, 11, 2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 17, 2, 3, 2, 173, 2, 47, 2, 3, 2, 7481, 2, 2659, 2, 3, 2, 7, 2, 5, 2, 3, 2, 131, 2, 397, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 23, 2, 3, 2, 43, 2, 283, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 523, 2, 3, 2, 5, 2, 1163, 2, 3, 2, 547, 2, 883, 2, 3, 2, 5717, 2, 7, 2, 3, 2, 181, 2, 5, 2, 3, 2, 23, 2, 19, 2, 3, 2, 5, 2, 59, 2, 3, 2, 167, 2, 11, 2, 3, 2, 7, 2, 17, 2, 3, 2, 6043, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 67, 2, 3, 2, 13, 2, 43, 2, 3, 2, 1759, 2, 5009, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 31, 2, 3, 2, 5, 2, 13, 2, 3, 2, 109, 2, 7, 2, 3, 2, 19, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 5309, 2, 23, 2, 3, 2, 5, 2, 503, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h118 : ∃ n : ℕ, primeGap n = 236 :=
    cert (p := 216668603) (m := 118) (Dl := [2, 5, 2, 3, 2, 19, 2, 53, 2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 349, 2, 3, 2, 7, 2, 131, 2, 3, 2, 37, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 137, 2, 3709, 2, 3, 2, 29, 2, 11657, 2, 3, 2, 3163, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 197, 2, 3, 2, 191, 2, 7, 2, 3, 2, 67, 2, 17, 2, 3, 2, 577, 2, 5, 2, 3, 2, 13, 2, 43, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 2969, 2, 3, 2, 23, 2, 10037, 2, 3, 2, 17, 2, 5, 2, 3, 2, 1709, 2, 47, 2, 3, 2, 5, 2, 1721, 2, 3, 2, 823, 2, 13331, 2, 3, 2, 6803, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 503, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 29, 2, 3, 2, 13, 2, 7793, 2, 3, 2, 71, 2, 5, 2, 3, 2, 4421, 2, 17, 2, 3, 2, 5, 2, 79, 2, 3, 2, 1579, 2, 13, 2, 3, 2, 223, 2, 7, 2, 3, 2, 3851, 2, 5, 2, 3, 2, 1481, 2, 67, 2, 3, 2, 5, 2, 31, 2, 3, 2, 29, 2, 173, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h119 : ∃ n : ℕ, primeGap n = 238 :=
    cert (p := 673919143) (m := 119) (Dl := [2, 3, 2, 11, 2, 71, 2, 3, 2, 2539, 2, 5, 2, 3, 2, 23, 2, 3469, 2, 3, 2, 5, 2, 101, 2, 3, 2, 691, 2, 41, 2, 3, 2, 43, 2, 773, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1373, 2, 157, 2, 3, 2, 13, 2, 281, 2, 3, 2, 11, 2, 5, 2, 3, 2, 17, 2, 37, 2, 3, 2, 5, 2, 19, 2, 3, 2, 113, 2, 13, 2, 3, 2, 97, 2, 7, 2, 3, 2, 191, 2, 5, 2, 3, 2, 877, 2, 23, 2, 3, 2, 5, 2, 11, 2, 3, 2, 31, 2, 43, 2, 3, 2, 7, 2, 11981, 2, 3, 2, 311, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 71, 2, 1129, 2, 3, 2, 23, 2, 59, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 8537, 2, 3, 2, 17, 2, 7, 2, 3, 2, 53, 2, 20441, 2, 3, 2, 14593, 2, 5, 2, 3, 2, 307, 2, 19, 2, 3, 2, 5, 2, 1087, 2, 3, 2, 7, 2, 263, 2, 3, 2, 2711, 2, 3547, 2, 3, 2, 13, 2, 5, 2, 3, 2, 37, 2, 29, 2, 3, 2, 5, 2, 5399, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h120 : ∃ n : ℕ, primeGap n = 240 :=
    cert (p := 391995431) (m := 120) (Dl := [2, 3023, 2, 3, 2, 4993, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 2027, 2, 263, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 6689, 2, 17, 2, 3, 2, 53, 2, 5, 2, 3, 2, 19, 2, 821, 2, 3, 2, 5, 2, 13, 2, 3, 2, 1009, 2, 67, 2, 3, 2, 137, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 23, 2, 2719, 2, 3, 2, 5, 2, 19, 2, 3, 2, 383, 2, 29, 2, 3, 2, 7, 2, 4091, 2, 3, 2, 127, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, 79, 2, 487, 2, 3, 2, 47, 2, 157, 2, 3, 2, 2179, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 61, 2, 3, 2, 29, 2, 7, 2, 3, 2, 59, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 9839, 2, 23, 2, 3, 2, 5, 2, 149, 2, 3, 2, 7, 2, 971, 2, 3, 2, 13, 2, 73, 2, 3, 2, 131, 2, 5, 2, 3, 2, 41, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 14153, 2, 13, 2, 3, 2, 23, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 509, 2, 3, 2, 5, 2, 7, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h121 : ∃ n : ℕ, primeGap n = 242 :=
    cert (p := 367876529) (m := 121) (Dl := [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 8863, 2, 61, 2, 3, 2, 2083, 2, 17, 2, 3, 2, 11, 2, 5, 2, 3, 2, 23, 2, 13, 2, 3, 2, 5, 2, 43, 2, 3, 2, 29, 2, 2467, 2, 3, 2, 4561, 2, 7, 2, 3, 2, 17, 2, 5, 2, 3, 2, 4057, 2, 157, 2, 3, 2, 5, 2, 11, 2, 3, 2, 211, 2, 9341, 2, 3, 2, 7, 2, 2477, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 2837, 2, 3, 2, 71, 2, 223, 2, 3, 2, 1459, 2, 13, 2, 3, 2, 101, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 53, 2, 3, 2, 47, 2, 7, 2, 3, 2, 83, 2, 6037, 2, 3, 2, 2243, 2, 5, 2, 3, 2, 149, 2, 37, 2, 3, 2, 5, 2, 29, 2, 3, 2, 7, 2, 79, 2, 3, 2, 23, 2, 67, 2, 3, 2, 709, 2, 5, 2, 3, 2, 127, 2, 73, 2, 3, 2, 5, 2, 13, 2, 3, 2, 31, 2, 41, 2, 3, 2, 19, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 43, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 17, 2, 3, 2, 103, 2, 7687, 2, 3, 2, 53, 2, 5, 2, 3, 2, 13, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h122 : ∃ n : ℕ, primeGap n = 244 :=
    cert (p := 693103639) (m := 122) (Dl := [2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 17, 2, 3, 2, 5, 2, 4663, 2, 3, 2, 157, 2, 7, 2, 3, 2, 199, 2, 2083, 2, 3, 2, 31, 2, 5, 2, 3, 2, 19, 2, 15361, 2, 3, 2, 5, 2, 137, 2, 3, 2, 7, 2, 113, 2, 3, 2, 11, 2, 317, 2, 3, 2, 97, 2, 5, 2, 3, 2, 241, 2, 7759, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 13, 2, 3, 2, 2017, 2, 41, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 373, 2, 17, 2, 3, 2, 313, 2, 2851, 2, 3, 2, 11, 2, 5, 2, 3, 2, 307, 2, 4049, 2, 3, 2, 5, 2, 61, 2, 3, 2, 23, 2, 47, 2, 3, 2, 17, 2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 13, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2, 23029, 2, 3, 2, 7, 2, 461, 2, 3, 2, 1249, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 2539, 2, 3, 2, 12517, 2, 53, 2, 3, 2, 223, 2, 25097, 2, 3, 2, 13, 2, 5, 2, 3, 2, 7, 2, 5021, 2, 3, 2, 5, 2, 83, 2, 3, 2, 3923, 2, 7, 2, 3, 2, 47, 2, 13, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h123 : ∃ n : ℕ, primeGap n = 246 :=
    cert (p := 555142061) (m := 123) (Dl := [2, 7, 2, 3, 2, 7013, 2, 23293, 2, 3, 2, 191, 2, 5, 2, 3, 2, 31, 2, 13, 2, 3, 2, 5, 2, 53, 2, 3, 2, 7, 2, 11, 2, 3, 2, 83, 2, 23, 2, 3, 2, 619, 2, 5, 2, 3, 2, 157, 2, 1109, 2, 3, 2, 5, 2, 37, 2, 3, 2, 313, 2, 17, 2, 3, 2, 2081, 2, 317, 2, 3, 2, 7, 2, 5, 2, 3, 2, 283, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 311, 2, 3, 2, 17, 2, 11, 2, 3, 2, 359, 2, 5, 2, 3, 2, 43, 2, 19, 2, 3, 2, 5, 2, 16823, 2, 3, 2, 11, 2, 367, 2, 3, 2, 179, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 2713, 2, 1259, 2, 3, 2, 5, 2, 1429, 2, 3, 2, 13, 2, 2683, 2, 3, 2, 7, 2, 113, 2, 3, 2, 431, 2, 5, 2, 3, 2, 701, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 263, 2, 79, 2, 3, 2, 11, 2, 1621, 2, 3, 2, 449, 2, 5, 2, 3, 2, 7, 2, 2687, 2, 3, 2, 5, 2, 307, 2, 3, 2, 12107, 2, 7, 2, 3, 2, 331, 2, 439, 2, 3, 2, 23, 2, 5, 2, 3, 2, 13, 2, 11, 2, 3, 2, 5, 2, 73, 2, 3, 2, 7, 2, 163, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h124 : ∃ n : ℕ, primeGap n = 248 :=
    cert (p := 191912783) (m := 124) (Dl := [2, 5, 2, 3, 2, 191, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 439, 2, 2399, 2, 3, 2, 29, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 37, 2, 3, 2, 5, 2, 43, 2, 3, 2, 11, 2, 7, 2, 3, 2, 227, 2, 73, 2, 3, 2, 251, 2, 5, 2, 3, 2, 83, 2, 13, 2, 3, 2, 5, 2, 67, 2, 3, 2, 7, 2, 19, 2, 3, 2, 13711, 2, 197, 2, 3, 2, 6073, 2, 5, 2, 3, 2, 173, 2, 17, 2, 3, 2, 5, 2, 1117, 2, 3, 2, 47, 2, 61, 2, 3, 2, 11, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 3181, 2, 3, 2, 5, 2, 7, 2, 3, 2, 109, 2, 29, 2, 3, 2, 449, 2, 13, 2, 3, 2, 5479, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 53, 2, 3, 2, 257, 2, 107, 2, 3, 2, 1063, 2, 7, 2, 3, 2, 11, 2, 5, 2, 3, 2, 37, 2, 31, 2, 3, 2, 5, 2, 19, 2, 3, 2, 13, 2, 17, 2, 3, 2, 7, 2, 23, 2, 3, 2, 10627, 2, 5, 2, 3, 2, 43, 2, 7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 599, 2, 199, 2, 3, 2, 17, 2, 2861, 2, 3, 2, 11527, 2, 5, 2, 3, 2, 7, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h125 : ∃ n : ℕ, primeGap n = 250 :=
    cert (p := 387096133) (m := 125) (Dl := [2, 3, 2, 17, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 2861, 2, 31, 2, 3, 2, 1031, 2, 109, 2, 3, 2, 283, 2, 5, 2, 3, 2, 61, 2, 233, 2, 3, 2, 5, 2, 23, 2, 3, 2, 43, 2, 11, 2, 3, 2, 347, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 1907, 2, 41, 2, 3, 2, 5, 2, 157, 2, 3, 2, 2441, 2, 131, 2, 3, 2, 7, 2, 13, 2, 3, 2, 23, 2, 5, 2, 3, 2, 17, 2, 7, 2, 3, 2, 5, 2, 19081, 2, 3, 2, 97, 2, 19, 2, 3, 2, 37, 2, 11, 2, 3, 2, 29, 2, 5, 2, 3, 2, 7, 2, 179, 2, 3, 2, 5, 2, 43, 2, 3, 2, 11, 2, 7, 2, 3, 2, 31, 2, 1193, 2, 3, 2, 41, 2, 5, 2, 3, 2, 1171, 2, 61, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 83, 2, 3, 2, 571, 2, 67, 2, 3, 2, 173, 2, 5, 2, 3, 2, 19, 2, 37, 2, 3, 2, 5, 2, 101, 2, 3, 2, 17, 2, 2663, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 107, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 15131, 2, 3, 2, 137, 2, 29, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h126 : ∃ n : ℕ, primeGap n = 252 :=
    cert (p := 630045137) (m := 126) (Dl := [2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 19, 2, 89, 2, 3, 2, 5, 2, 7, 2, 3, 2, 139, 2, 11, 2, 3, 2, 97, 2, 13, 2, 3, 2, 113, 2, 5, 2, 3, 2, 109, 2, 229, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7951, 2, 10607, 2, 3, 2, 6581, 2, 7, 2, 3, 2, 197, 2, 5, 2, 3, 2, 31, 2, 17, 2, 3, 2, 5, 2, 13669, 2, 3, 2, 13, 2, 3889, 2, 3, 2, 7, 2, 11, 2, 3, 2, 23, 2, 5, 2, 3, 2, 157, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2, 11, 2, 181, 2, 3, 2, 1567, 2, 311, 2, 3, 2, 19, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 409, 2, 3, 2, 83, 2, 7, 2, 3, 2, 37, 2, 17971, 2, 3, 2, 47, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 463, 2, 3, 2, 7, 2, 17, 2, 3, 2, 11, 2, 41, 2, 3, 2, 15901, 2, 5, 2, 3, 2, 29, 2, 43, 2, 3, 2, 5, 2, 439, 2, 3, 2, 383, 2, 199, 2, 3, 2, 17, 2, 127, 2, 3, 2, 7, 2, 5, 2, 3, 2, 359, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 101, 2, 3, 2, 13, 2, 24847, 2, 3, 2, 11, 2, 5, 2, 3, 2]) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  interval_cases m <;> (first
    | exact h1
    | exact h2
    | exact h3
    | exact h4
    | exact h5
    | exact h6
    | exact h7
    | exact h8
    | exact h9
    | exact h10
    | exact h11
    | exact h12
    | exact h13
    | exact h14
    | exact h15
    | exact h16
    | exact h17
    | exact h18
    | exact h19
    | exact h20
    | exact h21
    | exact h22
    | exact h23
    | exact h24
    | exact h25
    | exact h26
    | exact h27
    | exact h28
    | exact h29
    | exact h30
    | exact h31
    | exact h32
    | exact h33
    | exact h34
    | exact h35
    | exact h36
    | exact h37
    | exact h38
    | exact h39
    | exact h40
    | exact h41
    | exact h42
    | exact h43
    | exact h44
    | exact h45
    | exact h46
    | exact h47
    | exact h48
    | exact h49
    | exact h50
    | exact h51
    | exact h52
    | exact h53
    | exact h54
    | exact h55
    | exact h56
    | exact h57
    | exact h58
    | exact h59
    | exact h60
    | exact h61
    | exact h62
    | exact h63
    | exact h64
    | exact h65
    | exact h66
    | exact h67
    | exact h68
    | exact h69
    | exact h70
    | exact h71
    | exact h72
    | exact h73
    | exact h74
    | exact h75
    | exact h76
    | exact h77
    | exact h78
    | exact h79
    | exact h80
    | exact h81
    | exact h82
    | exact h83
    | exact h84
    | exact h85
    | exact h86
    | exact h87
    | exact h88
    | exact h89
    | exact h90
    | exact h91
    | exact h92
    | exact h93
    | exact h94
    | exact h95
    | exact h96
    | exact h97
    | exact h98
    | exact h99
    | exact h100
    | exact h101
    | exact h102
    | exact h103
    | exact h104
    | exact h105
    | exact h106
    | exact h107
    | exact h108
    | exact h109
    | exact h110
    | exact h111
    | exact h112
    | exact h113
    | exact h114
    | exact h115
    | exact h116
    | exact h117
    | exact h118
    | exact h119
    | exact h120
    | exact h121
    | exact h122
    | exact h123
    | exact h124
    | exact h125
    | exact h126
    )

lemma H1_holds : H1 := by
  intro k hpos heven hle
  obtain ⟨m, hm⟩ := heven
  have hm1 : 1 ≤ m := by omega
  have hm126 : m ≤ 126 := by omega
  obtain ⟨n, hn⟩ := even_gaps_upto_252 m hm1 hm126
  refine ⟨n, ?_⟩
  rw [hm]
  exact hn.trans (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004277.main := by
  intro h1 h2
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero =>
      left
      show Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
      rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    | succ m =>
      right
      have hlt : Nat.nth Nat.Prime (m + 1) < Nat.nth Nat.Prime (m + 1 + 1) :=
        Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
      refine ⟨Nat.sub_pos_of_lt hlt, ?_⟩
      exact Nat.Odd.sub_odd (nth_odd (m + 1)) (nth_odd m)
  · intro hk
    rcases hk with h | ⟨hpos, hev⟩
    · rw [Set.mem_singleton_iff] at h
      subst h
      refine ⟨0, ?_⟩
      show Nat.nth Nat.Prime 1 - Nat.nth Nat.Prime 0 = 1
      rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    · by_cases hle : k ≤ 252
      · exact h1 k hpos hev hle
      · exact h2 k (by omega) hev

end OMA.R_oeis_a004277_R2
