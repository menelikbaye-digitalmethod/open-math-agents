import OMAStatements.S_oeis_a073272

-- Reduction oeis-a073272.R1 of A073272 (zeros of prime(n+1) - floor(prime(n) prime(n+2) / prime(n+1))).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A073272 to a bound on products of consecutive prime gaps.

Write `p < p' < p''` for `prime(n), prime(n+1), prime(n+2)`, `g = p' - p` and `h = p'' - p'`.
The floor `b` equals `p'` exactly when `p'^2 <= p p'' < p'^2 + p'`. For odd primes the gaps are
even, so this forces `h >= g + 2` and then `p (h - g - 1) < g^2 + g`, which contradicts the gap bounds.
Proved here: that argument, the bound `b >= p`, and the cases `n <= 9` by direct evaluation
(the zeros are at `n = 1, 3, 8`, with `b = 3, 7, 23`).

Remaining hypotheses, two prime-gap bounds of size `sqrt p'`, split by the gap difference:
`H1`: if `h = g + 2` then `g * h <= p'` (for `n >= 1` other than `n = 3, 8`);
`H2`: if `h >= g + 4` then `g * h <= 3 p'`.
Both are checked for all primes below `2 * 10^7`. -/

namespace OMA.R_oeis_a073272_R1

open OMA.S_oeis_a073272

/-- Gaps `g, g + 2`: their product is at most the middle prime (except `n = 3, 8`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≥ 1 → n ≠ 3 → n ≠ 8 →
    prime1 (n + 2) - prime1 (n + 1) = prime1 (n + 1) - prime1 n + 2 →
    (prime1 (n + 1) - prime1 n) * (prime1 (n + 2) - prime1 (n + 1)) ≤ prime1 (n + 1)

/-- Gaps `g, h` with `h >= g + 4`: their product is at most three times the middle prime. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≥ 1 →
    prime1 (n + 1) - prime1 n + 4 ≤ prime1 (n + 2) - prime1 (n + 1) →
    (prime1 (n + 1) - prime1 n) * (prime1 (n + 2) - prime1 (n + 1)) ≤ 3 * prime1 (n + 1)

lemma nth_vals : Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
    Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 ∧ Nat.nth Nat.Prime 5 = 13 ∧
    Nat.nth Nat.Prime 6 = 17 ∧ Nat.nth Nat.Prime 7 = 19 ∧ Nat.nth Nat.Prime 8 = 23 ∧
    Nat.nth Nat.Prime 9 = 29 ∧ Nat.nth Nat.Prime 10 = 31 := by
  have e : ∀ m : ℕ, m.Prime → Nat.nth Nat.Prime (Nat.count Nat.Prime m) = m :=
    fun m hm => Nat.nth_count hm
  have c2 : Nat.count Nat.Prime 2 = 0 := by decide
  have c3 : Nat.count Nat.Prime 3 = 1 := by decide
  have c5 : Nat.count Nat.Prime 5 = 2 := by decide
  have c7 : Nat.count Nat.Prime 7 = 3 := by decide
  have c11 : Nat.count Nat.Prime 11 = 4 := by decide
  have c13 : Nat.count Nat.Prime 13 = 5 := by decide
  have c17 : Nat.count Nat.Prime 17 = 6 := by decide
  have c19 : Nat.count Nat.Prime 19 = 7 := by decide
  have c23 : Nat.count Nat.Prime 23 = 8 := by decide
  have c29 : Nat.count Nat.Prime 29 = 9 := by decide
  have c31 : Nat.count Nat.Prime 31 = 10 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := e 2 (by norm_num); rwa [c2] at this
  · have := e 3 (by norm_num); rwa [c3] at this
  · have := e 5 (by norm_num); rwa [c5] at this
  · have := e 7 (by norm_num); rwa [c7] at this
  · have := e 11 (by norm_num); rwa [c11] at this
  · have := e 13 (by norm_num); rwa [c13] at this
  · have := e 17 (by norm_num); rwa [c17] at this
  · have := e 19 (by norm_num); rwa [c19] at this
  · have := e 23 (by norm_num); rwa [c23] at this
  · have := e 29 (by norm_num); rwa [c29] at this
  · have := e 31 (by norm_num); rwa [c31] at this

lemma prime1_lt (n : ℕ) (hn : n ≥ 1) : prime1 n < prime1 (n + 1) := by
  unfold prime1
  rw [show n + 1 - 1 = (n - 1) + 1 by omega]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)

lemma prime1_mono (m n : ℕ) (hm : 1 ≤ m) (h : m ≤ n) : prime1 m ≤ prime1 n := by
  unfold prime1
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)

lemma prime1_prime (n : ℕ) : (prime1 n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

lemma prime1_odd (n : ℕ) (hn : 2 ≤ n) : Odd (prime1 n) := by
  rcases (prime1_prime n).eq_two_or_odd' with h | h
  · exfalso
    have := prime1_mono 2 n (by omega) hn
    have h2 : prime1 2 = 3 := by
      unfold prime1; exact nth_vals.2.1
    omega
  · exact h

/-- The core inequality: with even gaps and the gap bounds, the floor is never `p'`. -/
lemma core (p g h : ℕ) (hg : 0 < g)
    (hb1 : h = g + 2 → g * h ≤ p + g) (hb2 : g + 4 ≤ h → g * h ≤ 3 * (p + g))
    (ge : Even g) (he : Even h)
    (h1 : (p + g) * (p + g) ≤ p * (p + g + h)) (h2 : p * (p + g + h) < (p + g) * (p + g + 1)) :
    False := by
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · nlinarith
    · exact hp
  have hhg : g < h := by
    by_contra hc
    push Not at hc
    nlinarith
  have hhg2 : h = g + 2 ∨ g + 4 ≤ h := by
    obtain ⟨a, rfl⟩ := ge
    obtain ⟨c, rfl⟩ := he
    omega
  rcases hhg2 with e | e
  · have := hb1 e
    subst e
    nlinarith
  · have := hb2 e
    obtain ⟨d, rfl⟩ : ∃ d, h = g + 4 + d := ⟨h - (g + 4), by omega⟩
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073272.main := by
  intro hH hH2 n hn
  rcases Nat.lt_or_ge n 10 with hlt | hge
  · obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := nth_vals
    interval_cases n <;>
      simp only [b, prime1, Nat.add_sub_cancel, show (1 : ℕ) - 1 = 0 from rfl,
        v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] <;> decide
  · have l1 := prime1_lt n hn
    have l2 := prime1_lt (n + 1) (by omega)
    have h29 : 29 ≤ prime1 n := by
      have := prime1_mono 10 n (by omega) hge
      have h10 : prime1 10 = 29 := by unfold prime1; exact nth_vals.2.2.2.2.2.2.2.2.2.1
      omega
    set p := prime1 n with hp
    set p' := prime1 (n + 1) with hp'
    set p'' := prime1 (n + 2) with hp''
    have hbp : p ≤ b n := by
      unfold b
      rw [← hp, ← hp', ← hp'', Nat.le_div_iff_mul_le (by omega)]
      exact Nat.mul_le_mul_left _ l2.le
    have hne : b n ≠ p' := by
      intro hb
      unfold b at hb
      rw [← hp, ← hp', ← hp''] at hb
      have d1 := Nat.div_mul_le_self (p * p'') p'
      have d2 := Nat.lt_div_mul_add (a := p * p'') (show 0 < p' by omega)
      rw [hb] at d1 d2
      obtain ⟨g, hg⟩ : ∃ g, p' = p + g := ⟨p' - p, by omega⟩
      obtain ⟨h, hh⟩ : ∃ h, p'' = p + g + h := ⟨p'' - p', by omega⟩
      have hb1 : h = g + 2 → g * h ≤ p + g := by
        intro e
        have := hH n hn (by omega) (by omega) (by rw [← hp, ← hp', ← hp'']; omega)
        rw [← hp, ← hp', ← hp'', hg, hh, show p + g + h - (p + g) = h by omega,
          show p + g - p = g by omega] at this
        exact this
      have hb2 : g + 4 ≤ h → g * h ≤ 3 * (p + g) := by
        intro e
        have := hH2 n hn (by rw [← hp, ← hp', ← hp'']; omega)
        rw [← hp, ← hp', ← hp'', hg, hh, show p + g + h - (p + g) = h by omega,
          show p + g - p = g by omega] at this
        exact this
      have o1 := prime1_odd n (by omega)
      have o2 := prime1_odd (n + 1) (by omega)
      have o3 := prime1_odd (n + 2) (by omega)
      rw [← hp] at o1
      rw [← hp', hg] at o2
      rw [← hp'', hh] at o3
      have ge : Even g := by
        rcases o1 with ⟨a, ha⟩
        rcases o2 with ⟨c, hc⟩
        exact ⟨c - a, by omega⟩
      have he : Even h := by
        rcases o2 with ⟨a, ha⟩
        rcases o3 with ⟨c, hc⟩
        exact ⟨c - a, by omega⟩
      rw [hg, hh] at d1 d2
      exact core p g h (by omega) hb1 hb2 ge he (by linarith) (by nlinarith)
    constructor
    · intro hz
      exfalso
      apply hne
      omega
    · intro hb
      omega

end OMA.R_oeis_a073272_R1
