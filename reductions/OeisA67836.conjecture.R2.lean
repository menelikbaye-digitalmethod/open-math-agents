import FormalConjectures.OEIS.«67836»

/-! For Buss's sequence A067836, a composite gap permanently excludes its least
prime factor. Coverage is equivalent to primality of the gaps not controlled by
the square bound, together with recurring hits of the least prime outside the
running product. The latter are the prime-frontier events underlying A397258. -/

namespace OMA.R_OeisA67836_conjecture_R2

open OeisA67836

def H1 : Prop := ∀ stage frontier : ℕ, frontier.Prime → ¬ frontier ∣ (state stage).product →
  (∀ prime < frontier, prime.Prime → prime ∣ (state stage).product) →
  frontier ^ 2 ≤ a (stage + 1) → (a (stage + 1)).Prime

def H2 : Prop := ∀ start : ℕ, ∃ stage ≥ start, ∃ frontier : ℕ, frontier.Prime ∧
  ¬ frontier ∣ (state stage).product ∧
  (∀ prime < frontier, prime.Prime → prime ∣ (state stage).product) ∧
  ((state stage).product + frontier).Prime

section Divisors

private theorem product_succ (stage : ℕ) : (state (stage + 1)).product =
    (state stage).product * a (stage + 1) := rfl

private theorem gap_two (stage : ℕ) : 2 ≤ a (stage + 1) := by
  change 2 ≤ leastPrimeAbove ((state stage).product + 1) - (state stage).product
  have := (leastPrimeAbove_spec ((state stage).product + 1)).1
  omega

private theorem sum_eq (stage : ℕ) : (state stage).product + a (stage + 1) =
    leastPrimeAbove ((state stage).product + 1) := by
  change (state stage).product + (leastPrimeAbove ((state stage).product + 1) - (state stage).product) = _
  have := (leastPrimeAbove_spec ((state stage).product + 1)).1
  omega

private theorem sum_prime (stage : ℕ) : ((state stage).product + a (stage + 1)).Prime := by
  rw [sum_eq]; exact (leastPrimeAbove_spec _).2

private theorem product_pos (stage : ℕ) : 0 < (state stage).product := by
  induction stage with
  | zero => decide
  | succ stage previous =>
    rw [product_succ]
    exact Nat.mul_pos previous (by have := gap_two stage; omega)

private theorem product_dvd {first last : ℕ} (ordered : first ≤ last) :
    (state first).product ∣ (state last).product := by
  obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le ordered
  clear ordered
  induction distance with
  | zero => simp
  | succ distance previous =>
    rw [Nat.add_succ, product_succ]
    exact dvd_mul_of_dvd_left previous _

private theorem gap_dvd_product (stage : ℕ) : a (stage + 1) ∣ (state (stage + 1)).product := by
  rw [product_succ]; exact dvd_mul_left _ _

theorem fresh_factor {stage prime : ℕ} (primality : prime.Prime) (factor : prime ∣ a (stage + 1)) :
    ¬ prime ∣ (state stage).product := by
  intro divides
  have equal := (Nat.prime_dvd_prime_iff_eq primality (sum_prime stage)).mp (Nat.dvd_add divides factor)
  have small := Nat.le_of_dvd (product_pos stage) divides
  have growth := gap_two stage
  omega

theorem composite_omits_minFac {stage : ℕ} (composite : ¬ (a (stage + 1)).Prime) :
    ∀ index ≥ 1, a index ≠ (a (stage + 1)).minFac := by
  have positive := gap_two stage
  have primality := Nat.minFac_prime (by omega : a (stage + 1) ≠ 1)
  have divisor := Nat.minFac_dvd (a (stage + 1))
  intro index one equal
  cases index with
  | zero => omega
  | succ earlier =>
    rcases lt_trichotomy earlier stage with before | same | after
    · apply fresh_factor primality divisor
      rw [← equal]
      exact (gap_dvd_product earlier).trans (product_dvd (by omega))
    · subst earlier
      exact composite ((congrArg Nat.Prime equal).mpr primality)
    · apply fresh_factor (stage := earlier) primality (by rw [equal])
      exact divisor.trans ((gap_dvd_product stage).trans (product_dvd (by omega)))

private theorem exists_frontier (stage : ℕ) : ∃ frontier : ℕ, frontier.Prime ∧
    ¬ frontier ∣ (state stage).product ∧ ∀ prime < frontier, prime.Prime → prime ∣ (state stage).product := by
  have available : ∃ prime : ℕ, prime.Prime ∧ ¬ prime ∣ (state stage).product := by
    obtain ⟨larger, primality⟩ := leastPrimeAbove_spec (state stage).product
    exact ⟨_, primality, fun divisor => (not_lt_of_ge (Nat.le_of_dvd (product_pos stage) divisor)) larger⟩
  classical
  refine ⟨Nat.find available, (Nat.find_spec available).1, (Nat.find_spec available).2, ?_⟩
  intro prime smaller primality
  by_contra missing
  exact (not_lt_of_ge (Nat.find_min' available ⟨primality, missing⟩)) smaller

theorem frontier_le_minFac {stage frontier : ℕ}
    (prior : ∀ prime < frontier, prime.Prime → prime ∣ (state stage).product) :
    frontier ≤ (a (stage + 1)).minFac := by
  have positive := gap_two stage
  have prime := Nat.minFac_prime (by omega : a (stage + 1) ≠ 1)
  by_contra! smaller
  exact fresh_factor prime (Nat.minFac_dvd _) (prior _ smaller prime)

theorem composite_square_bound {stage frontier : ℕ}
    (prior : ∀ prime < frontier, prime.Prime → prime ∣ (state stage).product)
    (composite : ¬ (a (stage + 1)).Prime) : frontier ^ 2 ≤ a (stage + 1) :=
  (Nat.pow_le_pow_left (frontier_le_minFac prior) 2).trans
    (Nat.minFac_sq_le_self (by have := gap_two stage; omega) composite)

private theorem all_prime (exceptional : H1) (stage : ℕ) : (a (stage + 1)).Prime := by
  obtain ⟨frontier, primality, fresh, prior⟩ := exists_frontier stage
  by_contra composite
  exact composite (exceptional stage frontier primality fresh prior (composite_square_bound prior composite))

theorem frontier_hit {stage frontier : ℕ} (primality : frontier.Prime)
    (prior : ∀ prime < frontier, prime.Prime → prime ∣ (state stage).product)
    (shifted : ((state stage).product + frontier).Prime) : a (stage + 1) = frontier := by
  have positive := gap_two stage
  have lower := (frontier_le_minFac prior).trans (Nat.minFac_le (by omega : 0 < a (stage + 1)))
  have bound := leastPrimeAbove_le ((state stage).product + 1) ((state stage).product + frontier)
    (by have := primality.two_le; omega) shifted
  rw [← sum_eq] at bound
  omega

private theorem covered_prefix (recurrent : H2) (bound : ℕ) :
    ∃ stage, ∀ prime ≤ bound, prime.Prime → prime ∣ (state stage).product := by
  induction bound with
  | zero => exact ⟨0, fun prime small primality => by have := primality.two_le; omega⟩
  | succ bound previous =>
    obtain ⟨start, covered⟩ := previous
    obtain ⟨stage, later, frontier, primality, fresh, prior, shifted⟩ := recurrent start
    have increased : bound < frontier := by
      by_contra! small
      exact fresh ((covered _ small primality).trans (product_dvd later))
    have hit := frontier_hit primality prior shifted
    refine ⟨stage + 1, ?_⟩
    intro prime small primeProof
    rcases lt_or_eq_of_le (by omega : prime ≤ frontier) with below | equal
    · exact (prior prime below primeProof).trans (product_dvd (by omega))
    · rw [equal, ← hit]; exact gap_dvd_product stage

private theorem factor_occurs (primes : ∀ stage, (a (stage + 1)).Prime) {prime : ℕ}
    (primality : prime.Prime) (stage : ℕ) (divides : prime ∣ (state stage).product) :
    ∃ index ≥ 1, a index = prime := by
  induction stage with
  | zero => exact (primality.not_dvd_one divides).elim
  | succ stage previous =>
    rw [product_succ] at divides
    rcases primality.dvd_mul.mp divides with old | newFactor
    · exact previous old
    · exact ⟨stage + 1, by omega, ((Nat.prime_dvd_prime_iff_eq primality (primes stage)).mp newFactor).symm⟩

theorem necessary (coverage : type_of% @OeisA67836.conjecture) : H1 ∧ H2 := by
  constructor
  · intro stage _ _ _ _ _
    by_contra composite
    have positive := gap_two stage
    obtain ⟨index, one, same⟩ := coverage _ (Nat.minFac_prime (by omega : a (stage + 1) ≠ 1))
    exact composite_omits_minFac composite index one same
  · intro start
    obtain ⟨frontier, primality, fresh, prior⟩ := exists_frontier start
    obtain ⟨index, one, hit⟩ := coverage frontier primality
    cases index with
    | zero => omega
    | succ stage =>
      have later : start ≤ stage := by
        by_contra! earlier
        apply fresh
        rw [← hit]
        exact (gap_dvd_product stage).trans (product_dvd (by omega))
      refine ⟨stage, later, frontier, primality, fresh_factor primality (by rw [hit]),
        fun prime below primeProof => (prior prime below primeProof).trans (product_dvd later), ?_⟩
      rw [← hit]; exact sum_prime stage

end Divisors

theorem characterization : (type_of% @OeisA67836.conjecture) ↔ H1 ∧ H2 := by
  refine ⟨necessary, ?_⟩
  rintro ⟨exceptional, recurrent⟩ prime primality
  obtain ⟨stage, covered⟩ := covered_prefix recurrent prime
  exact factor_occurs (all_prime exceptional) primality stage (covered prime le_rfl primality)

theorem main : H1 → H2 → type_of% @OeisA67836.conjecture := by
  intro exceptional recurrent
  exact characterization.mpr ⟨exceptional, recurrent⟩

end OMA.R_OeisA67836_conjecture_R2
