import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R3.H3.R1.H1
-- Credit: @yuka30240

/-!
Give an exceptional prime a mark of one. For each prime `q > 3`, add its mark to the weights
of the prime factors of `(q + 1) / 2`, counted with multiplicity. The weights of 2 and 3 vanish.
Applying the resulting completely additive function to the unitary product cancels every shift
and leaves the exceptional count as the sum of the weights of the two exponential seeds.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R2

open Finset

/-- The half-shift recurrence defines a weight for every choice of marks. -/
theorem exists_unique_weight (mark : ℕ → ℕ) :
    ∃! w : ℕ → ℕ, ∀ q, w q = if 3 < q then
      mark q + (((q + 1) / 2).primeFactorsList.map w).sum else 0 := by
  have smaller {q p : ℕ} (h : 3 < q) (hp : p ∈ ((q + 1) / 2).primeFactorsList) : p < q := by
    have := Nat.le_of_dvd (by omega : 0 < (q + 1) / 2) (Nat.dvd_of_mem_primeFactorsList hp)
    omega
  let step (q : ℕ) (earlier : ∀ p, p < q → ℕ) : ℕ :=
    if h : 3 < q then
      mark q + (((q + 1) / 2).primeFactorsList.attach.map
        (fun p => earlier p.val (smaller h p.property))).sum
    else 0
  let w : ℕ → ℕ := Nat.lt_wfRel.wf.fix step
  have rule (q : ℕ) : w q = if 3 < q then
      mark q + (((q + 1) / 2).primeFactorsList.map w).sum else 0 := by
    have eqn : w q = step q (fun p _ => w p) := WellFounded.fix_eq _ _ _
    rw [eqn]
    by_cases h : 3 < q <;> simp [step, h]
  refine ⟨w, rule, ?_⟩
  intro v hv
  funext q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rw [hv q, rule q]
    by_cases h : 3 < q
    · simp only [if_pos h]
      rw [List.map_congr_left (fun p hp => ih p (smaller h hp))]
    · simp only [if_neg h]

/-- Summing over prime factors with multiplicity gives a completely additive function. -/
theorem factor_sum_mul (w : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * b).primeFactorsList.map w).sum =
      (a.primeFactorsList.map w).sum + (b.primeFactorsList.map w).sum := by
  simpa using ((Nat.perm_primeFactorsList_mul ha hb).map w).sum_eq

private theorem factor_sum_pow (w : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p ^ k).primeFactorsList.map w).sum = k * w p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, factor_sum_mul w (pow_ne_zero _ hp.ne_zero) hp.ne_zero, ih,
      Nat.primeFactorsList_prime hp, Nat.succ_mul]
    simp

private theorem factor_sum_prod (w : ℕ → ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ q ∈ s, f q ≠ 0) :
    ((∏ q ∈ s, f q).primeFactorsList.map w).sum =
      ∑ q ∈ s, ((f q).primeFactorsList.map w).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      factor_sum_mul w (hf a (mem_insert_self ..))
        (Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (mem_insert_of_mem hq))),
      ih (fun q hq => hf q (mem_insert_of_mem hq))]

/-- Applying the weight to the unitary product cancels all the internal shifts. -/
theorem sum_marks_of_balance (mark w : ℕ → ℕ)
    (recurrence : ∀ q, w q = if 3 < q then
      mark q + (((q + 1) / 2).primeFactorsList.map w).sum else 0)
    {a e : ℕ} {P : Finset ℕ} (primes : ∀ q ∈ P, q.Prime ∧ 3 < q)
    (balance : (2 ^ a + 1) * (3 ^ e + 1) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ q ∈ P, q)) :
    ((2 ^ a + 1).primeFactorsList.map w).sum + ((3 ^ e + 1).primeFactorsList.map w).sum =
      ∑ q ∈ P, mark q := by
  let W (m : ℕ) := (m.primeFactorsList.map w).sum
  have w2 : w 2 = 0 := by simpa only [if_neg (by decide : ¬ 3 < 2)] using recurrence 2
  have w3 : w 3 = 0 := by simpa only [if_neg (by decide : ¬ 3 < 3)] using recurrence 3
  have Wprime {q : ℕ} (hq : q.Prime) : W q = w q := by
    simp [W, Nat.primeFactorsList_prime hq]
  have Wmul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : W (x * y) = W x + W y :=
    factor_sum_mul w hx hy
  have shift (q : ℕ) (hq : q ∈ P) : W q = mark q + W (q + 1) := by
    obtain ⟨prime, large⟩ := primes q hq
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two (by omega)
    have half : q + 1 = 2 * ((q + 1) / 2) := by omega
    have strip : W (q + 1) = W ((q + 1) / 2) := by
      conv_lhs => rw [half, Wmul (by decide) (by omega), Wprime Nat.prime_two, w2, zero_add]
    rw [strip, Wprime prime]
    simpa only [if_pos large] using recurrence q
  have sumPrimes : (∑ q ∈ P, W q) =
      (∑ q ∈ P, mark q) + ∑ q ∈ P, W (q + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl shift
  have nonzero (q : ℕ) (hq : q ∈ P) : q ≠ 0 := (primes q hq).1.ne_zero
  have nonzeroShift (q : ℕ) (_ : q ∈ P) : q + 1 ≠ 0 := Nat.succ_ne_zero q
  have Wprod (f : ℕ → ℕ) (hf : ∀ q ∈ P, f q ≠ 0) :
      W (∏ q ∈ P, f q) = ∑ q ∈ P, W (f q) := factor_sum_prod w P f hf
  have Wpow {p : ℕ} (hp : p.Prime) (k : ℕ) : W (p ^ k) = k * w p :=
    factor_sum_pow w hp k
  have equation := congrArg W balance
  rw [Wmul (by positivity) (Finset.prod_ne_zero_iff.mpr nonzeroShift),
    Wmul (Nat.succ_ne_zero _) (Nat.succ_ne_zero _),
    Wmul (by positivity) (Finset.prod_ne_zero_iff.mpr nonzero),
    Wmul (pow_ne_zero _ Nat.prime_two.ne_zero) (pow_ne_zero _ Nat.prime_three.ne_zero),
    Wprod _ nonzeroShift, Wprod _ nonzero, Wpow Nat.prime_two, Wpow Nat.prime_three,
    w2, w3, sumPrimes] at equation
  simp only [Nat.mul_zero, Nat.zero_add] at equation
  exact Nat.add_right_cancel equation

/-- For these primes every prime factor of a shift above three belongs to the same set. -/
private theorem sum_marks_eq_card (P : Finset ℕ) (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (closed : ∀ p, p.Prime → p ≠ 2 → p ≠ 3 → ∀ q ∈ P, p ∣ q + 1 → p ∈ P) :
    (∑ q ∈ P, (if (∃ p ∈ (q + 1).primeFactors, 3 < p) ∧
      (4 ∣ q + 1 ∨ 3 ≤ (q + 1).primeFactors.card) then 1 else 0)) =
      (P.filter (fun q => (∃ p ∈ P, p ∣ q + 1) ∧
        (4 ∣ q + 1 ∨ 3 ≤ (q + 1).primeFactors.card))).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro q hq
  have same : (∃ p ∈ (q + 1).primeFactors, 3 < p) ↔ ∃ p ∈ P, p ∣ q + 1 := by
    constructor
    · rintro ⟨p, hp, hbig⟩
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact ⟨p, closed p hprime (by omega) (by omega) q hq hd, hd⟩
    · rintro ⟨p, hp, hd⟩
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨(primes p hp).1, hd, Nat.succ_ne_zero _⟩,
        (primes p hp).2⟩
  simp only [same]

/-- The exceptional count is exactly the sum of the weights of the two exponential seeds. -/
theorem seed_weights (w : ℕ → ℕ)
    (recurrence : ∀ q, w q = if 3 < q then
      (if (∃ p ∈ (q + 1).primeFactors, 3 < p) ∧
      (4 ∣ q + 1 ∨ 3 ≤ (q + 1).primeFactors.card) then 1 else 0) +
      (((q + 1) / 2).primeFactorsList.map w).sum else 0)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    ((2 ^ n.factorization 2 + 1).primeFactorsList.map w).sum +
      ((3 ^ n.factorization 3 + 1).primeFactorsList.map w).sum =
      (P.filter (fun q => (∃ p ∈ P, p ∣ q + 1) ∧
        (4 ∣ q + 1 ∨ 3 ≤ (q + 1).primeFactors.card))).card := by
  let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
  have three : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
      (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans (((rep 3).mpr rfl).2.2), hn.2.ne'⟩
  have simple (q : ℕ) (hq : q ∈ n.primeFactors) (h2 : q ≠ 2) (h3 : q ≠ 3) :
      n.factorization q = 1 := by
    obtain ⟨prime, hd, hn0⟩ := Nat.mem_primeFactors.mp hq
    have pos := prime.factorization_pos_of_dvd hn0 hd
    have lt : ¬ 2 ≤ n.factorization q := fun h =>
      h3 ((rep q).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn three (by decide) simple
  simp only [Finset.mem_singleton] at hP balance
  rw [Nat.add_comm 1 (3 ^ n.factorization 3)] at balance
  have primes (q : ℕ) (hq : q ∈ P) : q.Prime ∧ 3 < q := by
    obtain ⟨prime, h2⟩ := hP q hq
    have h3 := (Finset.mem_filter.mp hq).2
    have lo := prime.two_le
    exact ⟨prime, by omega⟩
  have closed := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3.closure_and_uniqueness hn rep).1
  exact (sum_marks_of_balance _ w recurrence primes balance).trans (sum_marks_eq_card P primes closed)

/-- Bound the contribution from the binary seed. -/
def H1 : Prop := ∃ B : ℕ, ∀ w : ℕ → ℕ,
    (∀ q, w q = if 3 < q then
      (if (∃ p ∈ (q + 1).primeFactors, 3 < p) ∧
      (4 ∣ q + 1 ∨ 3 ≤ (q + 1).primeFactors.card) then 1 else 0) +
      (((q + 1) / 2).primeFactorsList.map w).sum else 0) →
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35 ∣ n →
    ((2 ^ n.factorization 2 + 1).primeFactorsList.map w).sum ≤ B

/-- Bound the contribution from the ternary seed. -/
def H2 : Prop := ∃ C : ℕ, ∀ w : ℕ → ℕ,
    (∀ q, w q = if 3 < q then
      (if (∃ p ∈ (q + 1).primeFactors, 3 < p) ∧
      (4 ∣ q + 1 ∨ 3 ≤ (q + 1).primeFactors.card) then 1 else 0) +
      (((q + 1) / 2).primeFactorsList.map w).sum else 0) →
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35 ∣ n →
    ((3 ^ n.factorization 3 + 1).primeFactorsList.map w).sum ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  let mark (q : ℕ) : ℕ := (if (∃ p ∈ (q + 1).primeFactors, 3 < p) ∧
      (4 ∣ q + 1 ∨ 3 ≤ (q + 1).primeFactors.card) then 1 else 0)
  obtain ⟨w, hw⟩ := (exists_unique_weight mark).exists
  refine ⟨B + C, ?_⟩
  intro n hn rep he hres3 hres2 h35
  exact (seed_weights w hw hn rep).symm.le.trans (Nat.add_le_add
    (hB w hw n hn rep he hres3 hres2 h35) (hC w hw n hn rep he hres3 hres2 h35))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R2
