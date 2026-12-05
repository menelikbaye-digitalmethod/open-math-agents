import OMAStatements.S_oeis_a112730

/-! A shorter proof of Luke Pebody’s bound for Farideh Firoozbakht’s sequence.
The original Lean statement and proof were contributed by xor2k. -/

namespace OMA.P_oeis_a112730
open OMA.S_oeis_a112730 Finset

/-- Removing x from both divisor sums expresses the difference using only proper divisors. -/
private theorem proper_sum {n x : ℕ} (h : Sol n x) :
    n = (∑ d ∈ x.properDivisors, d) + ∑ d ∈ x.properDivisors, d.totient := by
  obtain ⟨hx, he⟩ := h
  rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self] at he
  have ht := Nat.sum_totient x
  rw [← Nat.insert_self_properDivisors hx.ne', sum_insert Nat.self_notMem_properDivisors] at ht
  omega

private theorem sol_prime {p : ℕ} (hp : p.Prime) : Sol 2 p := by
  refine ⟨hp.pos, ?_⟩
  rw [sigma, hp.sum_divisors, Nat.totient_prime hp]
  have := hp.two_le
  omega

private theorem bound {n x : ℕ} (h : Sol n x) :
    (x = 1 ∧ n = 0) ∨ n = 2 ∨ 4 * x ≤ (n - 1) ^ 2 := by
  have hx := h.1
  by_cases one : x = 1
  · subst x
    have he := h.2
    simp [sigma] at he
    exact Or.inl ⟨rfl, by omega⟩
  by_cases prime : x.Prime
  · have hp := (sol_prime prime).2
    have he := h.2
    exact Or.inr (Or.inl (by omega))
  obtain ⟨p, ⟨q, rfl⟩, hp, hlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) prime
  -- In the first sum, 1 and p are distinct proper divisors.
  have hpq := Nat.mem_properDivisors.mpr ⟨dvd_mul_right p q, hlt⟩
  have hone := Nat.one_mem_properDivisors_iff_one_lt.mpr (show 1 < p * q by omega)
  have sub : ({1, p} : Finset ℕ) ⊆ (p * q).properDivisors :=
    insert_subset_iff.mpr ⟨hone, singleton_subset_iff.mpr hpq⟩
  have sum := sum_le_sum_of_subset (f := fun d => d) sub
  simp [show (1 : ℕ) ≠ p by omega] at sum
  -- In the second sum, all divisors of q occur and their totients sum to q.
  have divs := Nat.divisors_subset_properDivisors hx.ne' (dvd_mul_left q p)
    (show q ≠ p * q by nlinarith)
  have tot := sum_le_sum_of_subset (f := Nat.totient) divs
  rw [Nat.sum_totient] at tot
  have formula := proper_sum h
  have pq : p + q ≤ n - 1 := by omega
  exact Or.inr (Or.inr (by
    simpa only [mul_assoc] using (four_mul_le_sq_add p q).trans (Nat.pow_le_pow_left pq 2)))

private theorem sol_sq {p : ℕ} (hp : p.Prime) : Sol (2 * p + 1) (p ^ 2) := by
  refine ⟨pow_pos hp.pos _, ?_⟩
  rw [sigma, Nat.sum_divisors_prime_pow hp, Nat.totient_prime_pow_succ hp 1]
  simp [Finset.sum_range_succ, Nat.cast_sub hp.one_le]
  ring

private theorem sol_pow (n : ℕ) : Sol (3*2 ^ n - 1) (2 ^ (n + 1)) := by
  refine ⟨by positivity, ?_⟩
  have geo : sigma (2 ^ (n + 1)) + 1 = 2 ^ (n + 2) := by
    rw [sigma, Nat.sum_divisors_prime_pow Nat.prime_two]
    simpa using geom_sum_mul_add (1 : ℕ) (n + 2)
  rw [show (2 : ℕ)^(n + 2) = 4 * 2 ^ n by ring] at geo
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  simp only [Nat.reduceSub, mul_one]
  have := Nat.one_le_two_pow (n := n)
  omega

end OMA.P_oeis_a112730

open OMA.S_oeis_a112730 OMA.P_oeis_a112730 in
theorem OMA.solution : type_of% @OMA.S_oeis_a112730.main := by
  refine ⟨?_, Nat.infinite_setOfPred_prime.mono (fun _ hp => sol_prime hp), ?_,
    fun _ hp => sol_prime hp, ?_, ?_⟩
  · intro n x hn hx
    obtain h | h | h := bound hx
    · omega
    · omega
    rw [le_div_iff₀ (by norm_num)]
    have h' : 4 * (x : ℚ) ≤ ((n - 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast h
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h'
    simpa only [Nat.cast_one, mul_comm] using h'
  · intro n hn
    apply (Set.finite_Iic ((n - 1) ^ 2 + 1)).subset
    intro x hx
    change x ≤ _
    rcases bound hx with ⟨rfl, _⟩ | h | h <;> omega
  · intro p hp
    exact ⟨sol_sq hp, by omega, _, sol_sq hp⟩
  · intro n
    have := Nat.one_le_two_pow (n := n)
    exact ⟨sol_pow n, by omega, _, sol_pow n⟩
