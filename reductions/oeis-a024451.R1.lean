import OMAStatements.S_oeis_a024451

/-!
Separate the finite range of candidate primes, the first omitted prime (the
divisibility test behind OEIS A369972), and primes beyond the first omitted prime.
The coprimality argument follows @samyycX's note in the live A024451 brief.
-/

namespace OMA.R_oeis_a024451_R1

open OMA.S_oeis_a024451 (a)

private theorem previous_prime_avoided {i n : ℕ} (hi : i < n) :
    ¬ Nat.nth Nat.Prime i ∣ a n := by
  let prime : ℕ → ℕ := Nat.nth Nat.Prime
  let denominator : ℕ → ℕ := fun k => Nat.rec 1 (fun j d => prime j * d) k
  let numerator : ℕ → ℕ := fun k => Nat.rec 0 (fun j b => prime j * b + denominator j) k
  have prime_prime (j : ℕ) : (prime j).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have prime_strictMono : StrictMono prime :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have denominator_succ (k : ℕ) : denominator (k + 1) = prime k * denominator k := rfl
  have numerator_succ (k : ℕ) :
      numerator (k + 1) = prime k * numerator k + denominator k := rfl

  have denominator_pos (n : ℕ) : 0 < denominator n := by
    induction n with
    | zero => decide
    | succ n ih => exact mul_pos (prime_prime n).pos ih

  have prime_not_dvd_denominator {i n : ℕ} (hi : n ≤ i) :
      ¬ prime i ∣ denominator n := by
    induction n with
    | zero => exact (prime_prime i).not_dvd_one
    | succ n ih =>
      rw [denominator_succ, (prime_prime i).dvd_mul]
      push Not
      refine ⟨?_, ih (by omega)⟩
      rw [Nat.prime_dvd_prime_iff_eq (prime_prime i) (prime_prime n)]
      exact (prime_strictMono (show n < i by omega)).ne'

  have reduced (n : ℕ) : (numerator n).Coprime (denominator n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [numerator_succ, denominator_succ, Nat.coprime_mul_iff_right]
      have hp : (prime n).Coprime (denominator n) :=
        (prime_prime n).coprime_iff_not_dvd.mpr (prime_not_dvd_denominator le_rfl)
      constructor
      · rw [add_comm, mul_comm (prime n), Nat.coprime_add_mul_right_left]
        exact hp.symm
      · rw [Nat.coprime_add_self_left, Nat.coprime_mul_iff_left]
        exact ⟨hp, ih⟩

  have reciprocal_sum (n : ℕ) :
      (∑ i ∈ Finset.range n, (1 : ℚ) / (prime i : ℚ)) =
        (Nat.cast (numerator n) : ℚ) / (Nat.cast (denominator n) : ℚ) := by
    induction n with
    | zero => simp [numerator, denominator]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, numerator_succ, denominator_succ]
      push_cast
      have hp : (prime n : ℚ) ≠ 0 := by exact_mod_cast (prime_prime n).ne_zero
      have hd : (Nat.cast (denominator n) : ℚ) ≠ 0 := by
        exact_mod_cast (denominator_pos n).ne'
      field_simp

  have exact_numerator (n : ℕ) : a n = numerator n := by
    unfold OMA.S_oeis_a024451.a
    rw [reciprocal_sum]
    have hcop : Nat.Coprime (Int.ofNat (numerator n)).natAbs (Int.ofNat (denominator n)).natAbs := by
      simpa using reduced n
    have hpos : 0 < Int.ofNat (denominator n) := Int.natCast_pos.mpr (denominator_pos n)
    have hnum := Rat.num_div_eq_of_coprime hpos hcop
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast] using
      congrArg Int.natAbs hnum

  rw [exact_numerator]
  have hden : prime i ∣ denominator n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [denominator_succ]
      by_cases heq : i = n
      · simp [heq]
      · exact dvd_mul_of_dvd_right (ih (by omega)) _
  intro hnum
  exact (prime_prime i).not_dvd_one ((reduced n).gcd_eq_one ▸ Nat.dvd_gcd hnum hden)

/-- The finite certificate, tested by the numerator recurrence modulo each square. -/
def H1 : Prop :=
  ∀ r n : ℕ, r.Prime → r ≤ 1000 → 1 ≤ n → n ≤ Nat.count Nat.Prime r → ¬ r * r ∣ a n

/-- The first omitted prime never lifts an ordinary prime divisor to a square divisor. -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 1000 < r → r ∣ a (Nat.count Nat.Prime r) →
    ¬ r ∣ a (Nat.count Nat.Prime r) / r

/-- Larger gaps between a candidate prime and the last prime in the sum. -/
def H3 : Prop :=
  ∀ r n : ℕ, r.Prime → 1000 < r → 1 ≤ n → n < Nat.count Nat.Prime r → ¬ r * r ∣ a n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a024451.main := by
  intro h1 h2 h3 n hn
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hdvd
  have hs : r ∣ a n := (dvd_mul_right r r).trans hdvd
  have hncount : n ≤ Nat.count Nat.Prime r := by
    by_contra! h
    exact previous_prime_avoided h (by simpa only [Nat.nth_count hr] using hs)
  by_cases hb : r ≤ 1000
  · exact h1 r n hr hb hn hncount hdvd
  · have hlarge : 1000 < r := by omega
    rcases lt_or_eq_of_le hncount with hlt | heq
    · exact h3 r n hr hlarge hn hlt hdvd
    · subst n
      exact h2 r hr hlarge hs ((Nat.dvd_div_iff_mul_dvd hs).mpr hdvd)

end OMA.R_oeis_a024451_R1
