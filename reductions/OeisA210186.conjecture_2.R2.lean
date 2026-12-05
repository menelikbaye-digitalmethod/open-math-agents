import FormalConjectures.OEIS.«210186»

-- Reduction OeisA210186.conjecture_2.R2 of Least integer $m > 1$ dividing no sum of two distinct primorials up to $P_n$ — conjecture 2
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA210186_conjecture_2_R2

/-- Fewer than half the candidate primes divide a sum crossing the midpoint. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n →
    let candidates := (Finset.Ioo (3 * n ^ 2 / 4) (n ^ 2)).filter Nat.Prime
    let pairs := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
    2 * (candidates.filter fun q =>
      (pairs.filter fun ij => ij.1 ≤ n / 2 ∧ n / 2 < ij.2 ∧
        q ∣ Nat.kthPrimorial ij.1 + Nat.kthPrimorial ij.2).Nonempty).card < candidates.card

/-- At most half the candidate primes divide a sum wholly within either half. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n →
    let candidates := (Finset.Ioo (3 * n ^ 2 / 4) (n ^ 2)).filter Nat.Prime
    let pairs := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
    2 * (candidates.filter fun q =>
      (pairs.filter fun ij => ij.1 < ij.2 ∧ (ij.2 ≤ n / 2 ∨ n / 2 < ij.1) ∧
        q ∣ Nat.kthPrimorial ij.1 + Nat.kthPrimorial ij.2).Nonempty).card ≤ candidates.card

lemma avoid_both (crossing : H1) (within : H2) {n : ℕ} (hn : 14 ≤ n) :
    OeisA210186.a n < n ^ 2 := by
  let candidates := (Finset.Ioo (3 * n ^ 2 / 4) (n ^ 2)).filter Nat.Prime
  let pairs := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  let cross := candidates.filter fun q =>
    (pairs.filter fun ij => ij.1 ≤ n / 2 ∧ n / 2 < ij.2 ∧
      q ∣ Nat.kthPrimorial ij.1 + Nat.kthPrimorial ij.2).Nonempty
  let stay := candidates.filter fun q =>
    (pairs.filter fun ij => ij.1 < ij.2 ∧ (ij.2 ≤ n / 2 ∨ n / 2 < ij.1) ∧
      q ∣ Nat.kthPrimorial ij.1 + Nat.kthPrimorial ij.2).Nonempty
  have hcross : 2 * cross.card < candidates.card := crossing n hn
  have hstay : 2 * stay.card ≤ candidates.card := within n hn
  have hcard : (cross ∪ stay).card < candidates.card := by
    have := Finset.card_union_le cross stay
    omega
  obtain ⟨q, hq, clean⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have coprimeSums : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n →
      ¬ q ∣ Nat.kthPrimorial i + Nat.kthPrimorial j := by
    intro i j hi hij hj divides
    have pair : (i, j) ∈ pairs := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hj⟩⟩
    by_cases h : i ≤ n / 2 ∧ n / 2 < j
    · have hit : q ∈ cross := Finset.mem_filter.mpr
        ⟨hq, ⟨(i, j), Finset.mem_filter.mpr ⟨pair, h.1, h.2, divides⟩⟩⟩
      exact clean (Finset.mem_union_left stay hit)
    · have sameHalf : j ≤ n / 2 ∨ n / 2 < i := by omega
      have hit : q ∈ stay := Finset.mem_filter.mpr
        ⟨hq, ⟨(i, j), Finset.mem_filter.mpr ⟨pair, hij, sameHalf, divides⟩⟩⟩
      exact clean (Finset.mem_union_right cross hit)
  obtain ⟨inRange, prime⟩ := Finset.mem_filter.mp hq
  have least : OeisA210186.a n ≤ q := Nat.sInf_le ⟨prime.one_lt, coprimeSums⟩
  exact least.trans_lt (Finset.mem_Ioo.mp inRange).2

open OeisA210186

set_option maxHeartbeats 0 in
lemma small_cert_7 (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 4) :
    ¬ 7 ∣ (Nat.kthPrimorial i + Nat.kthPrimorial j) := by
  have j' : 2 ≤ j := by omega
  interval_cases j <;> interval_cases i <;> norm_num

set_option maxHeartbeats 0 in
lemma small_cert_23 (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 9) :
    ¬ 23 ∣ (Nat.kthPrimorial i + Nat.kthPrimorial j) := by
  have j' : 2 ≤ j := by omega
  interval_cases j <;> interval_cases i <;> norm_num [Nat.kthPrimorial_succ,
    Nat.nth_prime_five_eq_thirteen, Nat.nth_prime_six_eq_seventeen,
    Nat.nth_prime_seven_eq_nineteen, Nat.nth_prime_eight_eq_twentyThree]

set_option maxHeartbeats 0 in
lemma small_cert_71 (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 15) :
    ¬ 71 ∣ (Nat.kthPrimorial i + Nat.kthPrimorial j) := by
  have j' : 2 ≤ j := by omega
  interval_cases j <;> interval_cases i <;> norm_num [Nat.kthPrimorial_succ,
    Nat.nth_prime_five_eq_thirteen, Nat.nth_prime_six_eq_seventeen,
    Nat.nth_prime_seven_eq_nineteen, Nat.nth_prime_eight_eq_twentyThree,
    Nat.nth_prime_nine_eq_twentyNine, Nat.nth_prime_ten_eq_thirtyOne,
    Nat.nth_prime_eleven_eq_thirtySeven, Nat.nth_prime_twelve_eq_fortyOne,
    Nat.nth_prime_thirteen_eq_fortyThree, Nat.nth_prime_fourteen_eq_fortySeven]

lemma bound_of_small_cert {n q : ℕ} (hq : 1 < q) (hqn : q < n ^ 2)
    (h : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → ¬ q ∣ (Nat.kthPrimorial i + Nat.kthPrimorial j)) :
    a n < n ^ 2 := by
  exact lt_of_le_of_lt (Nat.sInf_le ⟨hq, h⟩) hqn

lemma small_bound (n : ℕ) (hn : 1 < n) (hle : n ≤ 15) : a n < n ^ 2 := by
  by_cases h2 : n = 2
  · subst n
    norm_num [a_2]
  by_cases h4 : n ≤ 4
  · apply bound_of_small_cert (q := 7) (by decide)
    · have hpow : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · intro i j hi hij hj
      exact small_cert_7 i j hi hij (hj.trans h4)
  by_cases h9 : n ≤ 9
  · apply bound_of_small_cert (q := 23) (by decide)
    · have hpow : 5 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · intro i j hi hij hj
      exact small_cert_23 i j hi hij (hj.trans h9)
  · apply bound_of_small_cert (q := 71) (by decide)
    · have hpow : 10 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · intro i j hi hij hj
      exact small_cert_71 i j hi hij (hj.trans hle)

theorem main : H1 → H2 → type_of% @OeisA210186.conjecture_2 := by
  intro crossing within n hn
  by_cases large : 14 ≤ n
  · exact avoid_both crossing within large
  · exact small_bound n hn (by omega)

end OMA.R_OeisA210186_conjecture_2_R2
