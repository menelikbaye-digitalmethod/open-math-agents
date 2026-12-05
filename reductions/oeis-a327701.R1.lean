import OMAStatements.S_oeis_a327701
import Mathlib

/-!
# The first crossing in the prime/composite digit-reversal sequence

In base `n`, the terms with indices 1 through `n-1` equal their indices.
An odd prime predecessor is therefore attained. Once attained, it is
followed by a composite index and the reversal sends the base back to 1.
In a prime base greater than 2, a long block of composite indices forces
a crossing. For composite bases the remaining question is whether a prime
index arrives when the previous value is at least the last one-digit prime.

Source: OEIS A327701. Credit: @neurofoo.
-/

namespace OMA.R_oeis_a327701_R1

open OMA.S_oeis_a327701

private theorem prime_bounds {x p : ℕ} (hp : p.Prime) (hx : x < p) :
    x < nextPrime x ∧ (nextPrime x).Prime ∧ nextPrime x ≤ p := by
  let S := {k : ℕ | k.Prime ∧ x < k}
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨p, hp, hx⟩
  exact ⟨hm.2, hm.1, Nat.sInf_le (s := S) ⟨hp, hx⟩⟩

private theorem composite_bounds {x c : ℕ} (hc : 1 < c) (hn : ¬c.Prime) (hx : x < c) :
    x < nextCompo x ∧ ¬(nextCompo x).Prime ∧ nextCompo x ≤ c := by
  let S := {k : ℕ | 1 < k ∧ ¬k.Prime ∧ x < k}
  have hm : sInf S ∈ S := Nat.sInf_mem ⟨c, hc, hn, hx⟩
  exact ⟨hm.2.2, hm.2.1, Nat.sInf_le (s := S) ⟨hc, hn, hx⟩⟩

private theorem rev_one_digit {n x : ℕ} (hx : 0 < x) (hn : x < n) : rev n x = x := by
  simp [rev, Nat.digits_of_lt n x (by omega) hn]

private theorem rev_two_digits {n t : ℕ} (hn : 1 < n) (ht : t < n) :
    rev n (n + t) = 1 + n * t := by
  have hd : Nat.digits n (n + t) = [t, 1] := by
    simpa only [Nat.mul_one, Nat.add_comm t n, Nat.digits_of_lt n 1 (by decide) hn] using
      Nat.digits_add n hn t 1 ht (Or.inr (by decide))
  simp [rev, hd, Nat.ofDigits_cons]

theorem initial_run (n j : ℕ) (h : j + 1 < n) : b n j = j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have prev := ih (by omega)
    by_cases hp : (j + 2).Prime
    · obtain ⟨hlt, _, hle⟩ := prime_bounds hp (show j + 1 < j + 2 by omega)
      have he : nextPrime (j + 1) = j + 2 := by omega
      rw [b, if_pos hp, prev, he]
      exact rev_one_digit (by omega) (by omega)
    · obtain ⟨hlt, _, hle⟩ := composite_bounds (show 1 < j + 2 by omega) hp
          (show j + 1 < j + 2 by omega)
      have he : nextCompo (j + 1) = j + 2 := by omega
      rw [b, if_neg hp, prev, he]
      exact rev_one_digit (by omega) (by omega)

theorem predecessor_mem (n : ℕ) (hn : 2 ≤ n) : n - 1 ∈ Set.range (b n) := by
  refine ⟨n - 2, ?_⟩
  rw [initial_run n (n - 2) (by omega)]
  omega

theorem binary_max : IsGreatest (Set.range (b 2)) 1 := by
  obtain ⟨pgt, _, ple⟩ := prime_bounds Nat.prime_two (by decide : 1 < 2)
  obtain ⟨cgt, cnp, cle⟩ := composite_bounds (by decide : 1 < 4)
    (by decide : ¬Nat.Prime 4) (by decide : 1 < 4)
  have hp : nextPrime 1 = 2 := by omega
  have hc : nextCompo 1 = 4 := by
    by_contra h
    have hh : nextCompo 1 = 2 ∨ nextCompo 1 = 3 := by omega
    rcases hh with e | e <;> rw [e] at cnp <;> exact cnp (by decide)
  have all (j : ℕ) : b 2 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hk : (j + 2).Prime
      · rw [b, if_pos hk, ih, hp]
        decide
      · rw [b, if_neg hk, ih, hc]
        decide
  refine ⟨⟨0, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (all j).le

theorem prime_predecessor_max (q : ℕ) (hp : q.Prime) (ho : Odd q) :
    IsGreatest (Set.range (b (q + 1))) q := by
  obtain ⟨z, hz⟩ := ho
  have qge : 3 ≤ q := by have := hp.two_le; omega
  have base_composite : ¬(q + 1).Prime := by
    intro h
    rcases h.eq_two_or_odd with h | h <;> omega
  have inv (j : ℕ) : b (q + 1) j ≤ q ∧
      (b (q + 1) j = q → 3 ≤ j + 1 ∧ (j + 1) % 2 = 1) := by
    induction j with
    | zero => change 1 ≤ q ∧ (1 = q → _); exact ⟨by omega, by omega⟩
    | succ j ih =>
      obtain ⟨bound, top⟩ := ih
      by_cases two : j + 2 = 2
      · have he := initial_run (q + 1) (j + 1) (by omega)
        change b (q + 1) (j + 1) ≤ q ∧ (b (q + 1) (j + 1) = q → _)
        rw [he]
        exact ⟨by omega, by omega⟩
      by_cases step : (j + 2).Prime
      · have oddk := step.eq_two_or_odd.resolve_left two
        have below : b (q + 1) j < q := by
          by_contra h
          have ht := (top (by omega)).2
          omega
        obtain ⟨ltp, _, lep⟩ := prime_bounds hp below
        rw [b, if_pos step, rev_one_digit (by omega) (by omega)]
        exact ⟨lep, fun _ => ⟨by omega, oddk⟩⟩
      · obtain ⟨ltc, nonprime, lec⟩ :=
          composite_bounds (show 1 < q + 1 by omega) base_composite (show b (q + 1) j < q + 1 by omega)
        rw [b, if_neg step]
        by_cases wrap : nextCompo (b (q + 1) j) = q + 1
        · have base_rev : rev (q + 1) (q + 1) = 1 := by
            simpa using (rev_two_digits (n := q + 1) (t := 0) (by omega) (by omega))
          rw [wrap, base_rev]
          exact ⟨by omega, by omega⟩
        · have ne : nextCompo (b (q + 1) j) ≠ q := by
            intro e
            apply nonprime
            rw [e]
            exact hp
          rw [rev_one_digit (by omega) (by omega)]
          exact ⟨by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · simpa using predecessor_mem (q + 1) (by omega)
  · rintro _ ⟨j, rfl⟩
    exact (inv j).1

theorem prime_base_escape (n : ℕ) (hp : n.Prime) (hn : 2 < n) : ∃ j, n ≤ b n j := by
  by_contra none
  have bound (j : ℕ) : b n j < n := by
    by_contra! h
    exact none ⟨j, h⟩
  have oddn := hp.eq_two_or_odd.resolve_left (by omega)
  have hc : ¬(n + 1).Prime := by
    intro h
    rcases h.eq_two_or_odd with h | h <;> omega
  have rise (j : ℕ) (step : ¬(j + 2).Prime) : b n j < b n (j + 1) := by
    have old := bound j
    obtain ⟨ltc, nonprime, lec⟩ :=
      composite_bounds (show 1 < n + 1 by omega) hc (show b n j < n + 1 by omega)
    have ne : nextCompo (b n j) ≠ n := by
      intro e
      apply nonprime
      rw [e]
      exact hp
    rw [b, if_neg step]
    by_cases above : nextCompo (b n j) = n + 1
    · rw [above, rev_two_digits (by omega) (by omega), Nat.mul_one]
      omega
    · rw [rev_one_digit (by omega) (by omega)]
      exact ltc
  let F := (n + 1).factorial
  have pos : 0 < F := Nat.factorial_pos _
  have grows (i : ℕ) (hi : i ≤ n) : i ≤ b n (F + i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have prev := ih (by omega)
      have hd : i + 2 ∣ F := Nat.dvd_factorial (by omega) (by omega : i + 2 ≤ n + 1)
      have hd' : i + 2 ∣ F + i + 2 := by
        rw [show F + i + 2 = F + (i + 2) by omega]
        exact dvd_add hd (dvd_refl _)
      have step : ¬(F + i + 2).Prime := by
        intro h
        have eq := (h.dvd_iff_eq (by omega : i + 2 ≠ 1)).mp hd'
        omega
      have next := rise (F + i) step
      change i + 1 ≤ b n (F + i + 1)
      omega
  have h₁ := grows n le_rfl
  have h₂ := bound (F + n)
  omega

/-- In a composite base, a prime-index visit to the last one-digit prime or
above it forces a crossing by the next term. -/
theorem window_escape {n j : ℕ} (hn : 2 < n) (nc : ¬n.Prime) (step : (j + 2).Prime)
    (window : ∀ p : ℕ, p.Prime → p < n → p ≤ b n j) : ∃ i, n ≤ b n i := by
  by_cases already : n ≤ b n j
  · exact ⟨j, already⟩
  obtain ⟨w, wp, wgt, wle⟩ := Nat.exists_prime_lt_and_le_two_mul (n - 1) (by omega)
  have wn : w ≠ n := fun e => nc (e ▸ wp)
  obtain ⟨gt, prime, lew⟩ := prime_bounds wp (show b n j < w by omega)
  have ne : nextPrime (b n j) ≠ n := fun e => nc (e ▸ prime)
  have past : n < nextPrime (b n j) := by
    by_contra h
    have hh := window _ prime (by omega)
    omega
  let t := nextPrime (b n j) - n
  have tpos : 1 ≤ t := by dsimp [t]; omega
  have tlt : t < n := by dsimp [t]; omega
  have rep : nextPrime (b n j) = n + t := by dsimp [t]; omega
  have mul : n ≤ n * t := by
    simpa using Nat.mul_le_mul_left n tpos
  refine ⟨j + 1, ?_⟩
  rw [b, if_pos step, rep, rev_two_digits (by omega) tlt]
  omega

/-- For odd composite bases, it remains to force a prime index after
the sequence has reached the last one-digit prime. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → ¬n.Prime → Odd n →
  ∃ j : ℕ, (j + 2).Prime ∧ ∀ p : ℕ, p.Prime → p < n → p ≤ b n j

/-- The corresponding scheduling question when the base is even and its
predecessor is composite. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → ¬n.Prime → Even n → ¬(n - 1).Prime →
  ∃ j : ℕ, (j + 2).Prime ∧ ∀ p : ℕ, p.Prime → p < n → p ≤ b n j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327701.main := by
  intro oddCase evenCase n hn
  constructor
  · intro maximum
    by_cases two : n = 2
    · exact Or.inl (by omega)
    have gt : 2 < n := by omega
    by_contra h
    have none (w : ∃ i, n ≤ b n i) : False := by
      obtain ⟨i, hi⟩ := w
      have bound := maximum.2 (show b n i ∈ Set.range (b n) from ⟨i, rfl⟩)
      omega
    by_cases hp : n.Prime
    · exact none (prime_base_escape n hp gt)
    have visit : ∃ j : ℕ, (j + 2).Prime ∧ ∀ p : ℕ, p.Prime → p < n → p ≤ b n j := by
      rcases Nat.even_or_odd n with he | ho
      · apply evenCase n gt hp he
        intro predPrime
        apply h
        right
        refine ⟨predPrime, ?_⟩
        obtain ⟨k, hk⟩ := he
        exact ⟨k - 1, by omega⟩
      · exact oddCase n gt hp ho
    obtain ⟨j, hj, hw⟩ := visit
    exact none (window_escape gt hp hj hw)
  · rintro (one | ⟨prime, odd⟩)
    · have e : n = 2 := by omega
      subst n
      exact binary_max
    · have e : n - 1 + 1 = n := by omega
      simpa only [e] using prime_predecessor_max (n - 1) prime odd

end OMA.R_oeis_a327701_R1
