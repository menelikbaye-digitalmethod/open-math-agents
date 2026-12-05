import OMAStatements.S_oeis_a127329

-- Reduction oeis-a127329.R1 of A127329: semiprimes that are the sum of three primes in arithmetic progression.
-- Credit: @PieLord757
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A sum p + (p + d) + (p + 2d) is 3 (p + d), and p + d is prime, so every term is 3q with q prime;
-- q = 3 is impossible (it forces p = 2, d = 1 and p + 2d = 4), so q ≥ 5. Conversely 3q is a semiprime.
-- So the terms are exactly the numbers 3q, q ≥ 5 prime, as soon as every prime q ≥ 5 is the middle
-- term of a three-term arithmetic progression of primes. The two steps split that statement by the
-- residue of q modulo 6 (every prime q ≥ 5 is 1 or 5 mod 6). The rest (the counting that turns the
-- description of the set into the formula for its n-th element) is proved here.

namespace OMA.R_oeis_a127329_R1

open OMA.S_oeis_a127329

/-- Every prime `q ≥ 5` with `q ≡ 1 (mod 6)` is the middle of a progression of three primes. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → q % 6 = 1 →
  ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

/-- Every prime `q ≥ 5` with `q ≡ 5 (mod 6)` is the middle of a progression of three primes. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → q % 6 = 5 →
  ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime

lemma isTerm_iff (h1 : H1) (h2 : H2) (m : ℕ) :
    IsTerm m ↔ (m % 3 = 0 ∧ (m / 3).Prime ∧ 5 ≤ m / 3) := by
  constructor
  · rintro ⟨-, p, d, hd, hp, hq, hr, rfl⟩
    have e : (p + (p + d) + (p + 2 * d)) / 3 = p + d := by omega
    refine ⟨by omega, by rw [e]; exact hq, ?_⟩
    rw [e]
    have hp2 := hp.two_le
    by_contra hlt
    have h3 : p + d = 3 ∨ p + d = 4 := by
      have := hq.two_le
      omega
    rcases h3 with h3 | h3
    · have : p = 2 := by omega
      have : d = 1 := by omega
      subst_vars
      exact absurd hr (by norm_num)
    · rw [h3] at hq; exact absurd hq (by norm_num)
  · rintro ⟨h0, hq, h5⟩
    set q := m / 3 with hqdef
    have hm : m = 3 * q := by omega
    have hex : ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
      have : q % 6 = 1 ∨ q % 6 = 5 := by
        have h2q : q % 2 = 1 := by
          by_contra hc
          rcases hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
        have h3q : q % 3 ≠ 0 := by
          intro hc
          rcases hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hc) with h | h <;> omega
        omega
      rcases this with h | h
      · exact h1 q hq h5 h
      · exact h2 q hq h5 h
    obtain ⟨d, hd, hdq, hl, hr⟩ := hex
    refine ⟨?_, q - d, d, hd, hl, ?_, ?_, ?_⟩
    · rw [hm]
      have hperm := Nat.perm_primeFactorsList_mul (a := 3) (b := q) (by norm_num) hq.ne_zero
      rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime Nat.prime_three,
        Nat.primeFactorsList_prime hq]
      rfl
    · rwa [Nat.sub_add_cancel hdq.le]
    · rwa [show q - d + 2 * d = q + d by omega]
    · omega

open Classical in
lemma count_isTerm (h1 : H1) (h2 : H2) (x : ℕ) (hx : 4 ≤ x) :
    Nat.count IsTerm (3 * x) = Nat.count Nat.Prime x - 2 := by
  have key : ∀ y : ℕ, Nat.count IsTerm (3 * y) =
      Nat.count (fun q => q.Prime ∧ 5 ≤ q) y := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
      have e : (3 * y) / 3 = y := by omega
      rw [show 3 * (y + 1) = 3 * y + 1 + 1 + 1 by ring, Nat.count_succ, Nat.count_succ,
        Nat.count_succ, ih, Nat.count_succ]
      simp only [isTerm_iff h1 h2, e, Nat.mul_mod_right, true_and,
        show (3 * y + 1) % 3 ≠ 0 by omega, show (3 * y + 1 + 1) % 3 ≠ 0 by omega, false_and,
        if_false, add_zero]
  rw [key]
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x hx ih =>
    rw [Nat.count_succ, ih, Nat.count_succ]
    have h4 : 2 ≤ Nat.count Nat.Prime x := by
      have : Nat.count Nat.Prime 4 = 2 := by decide
      have := Nat.count_monotone Nat.Prime hx
      omega
    by_cases hp : x.Prime
    · have h5 : 5 ≤ x := by
        rcases (show x = 4 ∨ 5 ≤ x by omega) with h | h
        · subst h; exact absurd hp (by norm_num)
        · exact h
      rw [if_pos ⟨hp, h5⟩, if_pos hp]; omega
    · rw [if_neg (fun h => hp h.1), if_neg hp]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127329.main := by
  intro h1 h2 n
  classical
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  set q := Nat.nth Nat.Prime (n + 2) with hqdef
  have hq : q.Prime := Nat.nth_mem_of_infinite hinf _
  have h5 : 5 ≤ q := by
    rw [hqdef, ← Nat.nth_prime_two_eq_five]
    exact (Nat.nth_strictMono hinf).monotone (by omega)
  have hT : IsTerm (3 * q) := by
    rw [isTerm_iff h1 h2]
    refine ⟨by omega, ?_, ?_⟩ <;> rw [show 3 * q / 3 = q by omega]
    · exact hq
    · exact h5
  have hc : Nat.count IsTerm (3 * q) = n := by
    rw [count_isTerm h1 h2 q (by omega), hqdef, Nat.count_nth_of_infinite hinf]
    omega
  have := Nat.nth_count hT
  rw [hc] at this
  exact this

end OMA.R_oeis_a127329_R1
