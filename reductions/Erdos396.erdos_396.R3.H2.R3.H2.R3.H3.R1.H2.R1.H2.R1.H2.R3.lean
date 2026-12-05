import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2.R3 of step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R1.H2.R1.H2
-- Credit: @ritikx01

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R3

private theorem higher_from_factors {n w : ℕ} {qs fs : List ℕ}
    (hprod : fs.prod = w) (hpos : w ≠ 0)
    (hprime : ∀ q ∈ qs, q.Prime)
    (hlisted : fs.all (fun q => decide (q ∈ qs)) = true)
    (hcheck : qs.all (fun q => decide (¬ q^(((Finset.Ico 2 55).filter fun j => q^j ≤ n % q^j + n % q^j).card + 1) ∣ w)) = true)
    {p : ℕ} (hp : p.Prime) : w.factorization p ≤ ((Finset.Ico 2 55).filter fun j => p^j ≤ n % p^j + n % p^j).card := by
  by_cases hd : p ∣ w
  · rw [← hprod] at hd
    obtain ⟨q, hq, hdq⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
    have hm : q ∈ qs := of_decide_eq_true (List.all_eq_true.mp hlisted q hq)
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (hprime q hm)).mp hdq
    have hn : ¬ p^(((Finset.Ico 2 55).filter fun j => p^j ≤ n % p^j + n % p^j).card + 1) ∣ w :=
      of_decide_eq_true (List.all_eq_true.mp hcheck p hm)
    rw [hp.pow_dvd_iff_le_factorization hpos] at hn
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

private theorem window_dvd {n w : ℕ} (hw : w ≠ 0)
    (h : ∀ {p : ℕ}, p.Prime → w.factorization p ≤ ((Finset.Ico 2 55).filter fun j => p^j ≤ n % p^j + n % p^j).card) :
    w ∣ n.centralBinom := by
  apply (Nat.factorization_le_iff_dvd hw (Nat.centralBinom_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  · apply (h hp).trans
    let b := (n+n) + 55
    have hb : Nat.log p (n+n) < b := by
      have := Nat.log_le_self p (n+n)
      dsimp [b]
      omega
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, hcarry⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, hcarry⟩
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

/-- Certified endpoint 5501371362278399; the prime-power check discards the units digit. -/
theorem aligned_first : Nat.factorial 10 ∣ 5501371362278399+1 ∧
    Nat.descFactorial 5501371362278399 10 ∣ Nat.centralBinom 5501371362278399 := by
  refine ⟨by decide +kernel, window_dvd (by decide +kernel) ?_⟩
  intro p hp
  let primes : List ℕ := [2, 3, 5, 7, 11, 17, 19, 31, 53, 83, 101, 107, 151, 167, 193, 227, 269, 311, 547, 1759, 1951, 4517, 4673, 7643, 12491, 18307, 19423, 21493, 28871, 43543, 69073, 97151, 104113, 109013, 561907, 565241, 706337, 1461667, 1464899, 3250229, 4186201, 10639949, 10730911]
  let factors : List ℕ := [83, 167, 561907, 706337, 2, 311, 1951, 43543, 104113, 3, 1759, 97151, 10730911, 2, 2, 11, 151, 565241, 1464899, 5, 101, 227, 547, 4517, 19423, 2, 3, 193, 1461667, 3250229, 7, 7, 19, 4673, 18307, 69073, 2, 2, 2, 7643, 21493, 4186201, 3, 3, 17, 31, 109013, 10639949, 2, 5, 53, 107, 269, 12491, 28871]
  apply higher_from_factors (qs := primes) (fs := factors) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) hp
  intro q hq
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num1

/-- Certified endpoint 10506321574559999; the prime-power check discards the units digit. -/
theorem aligned_second : Nat.factorial 10 ∣ 10506321574559999+1 ∧
    Nat.descFactorial 10506321574559999 10 ∣ Nat.centralBinom 10506321574559999 := by
  refine ⟨by decide +kernel, window_dvd (by decide +kernel) ?_⟩
  intro p hp
  let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 37, 89, 107, 151, 191, 199, 223, 607, 991, 1559, 2381, 2657, 3061, 3271, 4157, 11833, 22727, 34631, 73561, 76157, 78577, 253823, 425563, 617857, 1483987, 2699429, 2861743, 5592049, 11062151, 21542803, 23111287, 59985139, 77799929]
  let factors : List ℕ := [2381, 73561, 59985139, 2, 11, 607, 3061, 3271, 78577, 3, 4157, 76157, 11062151, 2, 2, 17, 1559, 34631, 2861743, 5, 151, 991, 22727, 617857, 2, 3, 191, 425563, 21542803, 7, 13, 1483987, 77799929, 2, 2, 2, 89, 223, 11833, 5592049, 3, 3, 199, 253823, 23111287, 2, 5, 37, 37, 107, 2657, 2699429]
  apply higher_from_factors (qs := primes) (fs := factors) (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel) (by decide +kernel) hp
  intro q hq
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num1

open Finset
open scoped Classical

private theorem assemble {r c : ℕ} (hr : r ≠ 0)
    (first : ∀ p ∈ r.primeFactors, p ∣ c)
    (higher : ∀ p ∈ r.primeFactors, p^2 ∣ r → p^(r.factorization p) ∣ c) :
    r ∣ c := by
  by_cases hc : c = 0
  · simp [hc]
  apply (Nat.factorization_le_iff_dvd hr hc).mp
  intro p
  by_cases hp : p ∈ r.primeFactors
  · have prime := (Nat.mem_primeFactors.mp hp).1
    by_cases he : 2 ≤ r.factorization p
    · exact (prime.pow_dvd_iff_le_factorization hc).mp
        (higher p hp ((prime.pow_dvd_iff_le_factorization hr).mpr he))
    · have := prime.factorization_pos_of_dvd hc (first p hp)
      omega
  · by_cases prime : p.Prime
    · have hnd : ¬ p ∣ r := fun h => hp (Nat.mem_primeFactors.mpr ⟨prime, h, hr⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- An individual row test is exactly a test on its smaller cofactor:
if n+1 = j*a, the row is j*(a-1) and the central coefficient is
j*a*Catalan(n). The consecutive integers a-1 and a are coprime. -/
private theorem row_iff {n j a : ℕ} (hj : 0 < j) (ha : 0 < a) (hn : n+1 = j*a) :
    j*(a-1) ∣ n.centralBinom ↔ a-1 ∣ catalan n := by
  rw [← succ_mul_catalan_eq_centralBinom, hn, Nat.mul_assoc,
    Nat.mul_dvd_mul_iff_left hj]
  have hcop : (a-1).Coprime a := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    simp
  exact ⟨hcop.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- Positive upper density of multipliers passing every first-power test, for
cofinally many lengths. Removing i+1 from its row replaces the central
binomial coefficient by the Catalan number. -/
def H1 : Prop :=
  ∀ K : ℕ, 10 ≤ K → ∃ k ≥ K, ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ T > N,
    let F := (k+1).factorial
    let n := fun t : ℕ => F * (t+2) - 1
    let r := fun t i : ℕ => F / (i+1) * (t+2) - 1
    T ≤ d * ((range T).filter (fun t =>
      ∀ i ≤ k, ∀ p ∈ (r t i).primeFactors, p ∣ catalan (n t))).card

/-- Zero upper density of multipliers with an unpaid repeated prime power.
This imposes no first-power test on the other primes at the endpoint. -/
def H2 : Prop :=
  ∀ k d : ℕ, 0 < d → ∃ N : ℕ, ∀ T > N,
    let F := (k+1).factorial
    let n := fun t : ℕ => F * (t+2) - 1
    let r := fun t i : ℕ => F / (i+1) * (t+2) - 1
    d * ((range T).filter (fun t =>
      ∃ i ≤ k, ∃ p ∈ (r t i).primeFactors, p^2 ∣ r t i ∧
        ¬ p^((r t i).factorization p) ∣ catalan (n t))).card < T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro first sparse K
  by_cases hsmall : K ≤ 9
  · refine ⟨9, hsmall, 5501371362278399, by decide, aligned_first.1, ?_⟩
    intro i hi
    refine dvd_trans ?_ aligned_first.2
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega : i < 10))
  obtain ⟨k, hk, d, hd, many⟩ := first K (by omega)
  obtain ⟨N, cutoff⟩ := sparse k d hd
  obtain ⟨T, hT, hg⟩ := many N
  have hb := cutoff T hT
  dsimp only at hg hb
  obtain ⟨t, hgood, hbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.lt_of_mul_lt_mul_left (hb.trans_le hg))
  obtain ⟨ht, allFirst⟩ := Finset.mem_filter.mp hgood
  let F := (k+1).factorial
  let n := F*(t+2)-1
  have hf : k+1 ≤ F := Nat.self_le_factorial _
  have hbig : k+1 < F*(t+2) := by nlinarith
  have hn : n+1 = F*(t+2) := by dsimp [n]; omega
  refine ⟨k, hk, n, by omega, hn ▸ dvd_mul_right _ _, ?_⟩
  intro i hi
  let j := i+1
  let a := F/j*(t+2)
  have hj : 0 < j := Nat.succ_pos _
  have hjF : j ∣ F := Nat.dvd_factorial hj (by dsimp [j]; omega)
  have hq : 0 < F/j := Nat.div_pos (by dsimp [j]; omega) hj
  have ha : 1 < a := by dsimp [a]; nlinarith
  have hjA : n+1 = j*a := by
    rw [hn]
    dsimp [a]
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hjF]
  have heq : n-i = j*(a-1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← hjA]
    dsimp [j]
    omega
  rw [heq, row_iff hj (by omega) hjA]
  apply assemble (r := a-1) (c := catalan n) (by omega) (allFirst i hi)
  intro p hp hsq
  by_contra hmiss
  exact hbad (Finset.mem_filter.mpr ⟨ht, i, hi, p, hp, hsq, hmiss⟩)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R3
