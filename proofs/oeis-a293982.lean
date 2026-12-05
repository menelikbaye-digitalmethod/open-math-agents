import OMAStatements.S_oeis_a293982
import Mathlib

/-!
# OEIS A293982: every positive starting value of the halve-or-add-next-prime map ends in the cycle 1, 3, 8, 4, 2

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. f(1) = 3, f(3) = 8, f(8) = 4, f(4) = 2, f(2) = 1, so it suffices that every positive x reaches 1;
strong induction on x. If x is even, f(x) = x/2 < x. If x >= 3 is odd, let q be the next prime after
x; q is odd and x < q < 2x by Bertrand's postulate. Write q - x = 2^t * d with t >= 1 and d odd, and
y_j = q - 2^(t-j) * d for j = 0..t. For j < t the number y_j is odd with x <= y_j < q, so its next
prime is still q, and two steps give y_j -> y_j + q -> (y_j + q)/2 = y_(j+1). Then y_t = q - d is
even, and one more step gives z = (q - d)/2 with 0 < z < q/2 < x. So after 2t + 1 steps the
trajectory is at a smaller positive number, and the induction hypothesis applies.
-/

open OMA.S_oeis_a293982

namespace OMA.A293982Proof

lemma nextPrime_spec (x : ℕ) : x + 1 ≤ nextPrime x ∧ (nextPrime x).Prime := by
  exact Nat.find_spec (Nat.exists_infinite_primes (x + 1))

lemma nextPrime_le {x p : ℕ} (hp : p.Prime) (hxp : x + 1 ≤ p) :
    nextPrime x ≤ p := by
  exact Nat.find_min' (Nat.exists_infinite_primes (x + 1)) ⟨hxp, hp⟩

lemma nextPrime_constant {x y : ℕ} (hxy : x ≤ y) (hyq : y < nextPrime x) :
    nextPrime y = nextPrime x := by
  apply le_antisymm
  · exact nextPrime_le (nextPrime_spec x).2 (by omega)
  · exact nextPrime_le (nextPrime_spec y).2 (by have := (nextPrime_spec y).1; omega)

lemma nextPrime_bound {x : ℕ} (hx : 1 ≤ x) : nextPrime x ≤ 2 * x := by
  obtain ⟨p, hp, hxp, hpbound⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  exact le_trans (nextPrime_le hp (by omega)) hpbound

lemma nextPrime_odd {x : ℕ} (hx : 3 ≤ x) : nextPrime x % 2 = 1 := by
  have hq := nextPrime_spec x
  rcases hq.2.eq_two_or_odd with h | h
  · omega
  · exact h

lemma orbit_add (x a b : ℕ) : orbit x (a + b) = orbit (orbit x a) b := by
  induction b with
  | zero => simp [orbit]
  | succ b ih =>
    change f (orbit x (a + b)) = f (orbit (orbit x a) b)
    rw [ih]

-- Within a prime gap, each odd value takes two steps to its midpoint with
-- the same next prime. The distance to that prime strictly decreases.
lemma gap_descent {x : ℕ} (hx : 3 ≤ x) :
    ∀ y, x ≤ y → y < nextPrime x →
      ∃ T z, orbit y T = z ∧ 0 < z ∧ z < x := by
  let q := nextPrime x
  have hqbound : q ≤ 2 * x := nextPrime_bound (by omega)
  have hqodd : q % 2 = 1 := nextPrime_odd hx
  suffices h : ∀ d y, q - y = d → x ≤ y → y < q →
      ∃ T z, orbit y T = z ∧ 0 < z ∧ z < x by
    intro y hxy hyq
    exact h (q - y) y rfl hxy hyq
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro y hd hxy hyq
    by_cases he : y % 2 = 0
    · refine ⟨1, y / 2, ?_, ?_, ?_⟩
      · simp [orbit, f, he]
      · omega
      · omega
    · let m := (y + q) / 2
      have hsum : (y + q) % 2 = 0 := by omega
      have hmlo : x ≤ m := by dsimp [m]; omega
      have hmhi : m < q := by dsimp [m]; omega
      have hdist : q - m < d := by dsimp [m]; omega
      have hprime : nextPrime y = q := nextPrime_constant hxy hyq
      have hsteps : orbit y 2 = m := by
        simp [orbit, f, he, hprime, hsum, m]
      obtain ⟨T, z, hT, hz, hzx⟩ := ih (q - m) hdist m rfl hmlo hmhi
      refine ⟨2 + T, z, ?_, hz, hzx⟩
      rw [orbit_add, hsteps]
      exact hT

lemma reach (x : ℕ) (hx : 1 ≤ x) : ∃ T, orbit x T = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : x = 1
    · subst x
      exact ⟨0, rfl⟩
    · by_cases he : x % 2 = 0
      · have hsmall : x / 2 < x := by omega
        have hpos : 1 ≤ x / 2 := by omega
        obtain ⟨T, hT⟩ := ih (x / 2) hsmall hpos
        refine ⟨1 + T, ?_⟩
        rw [orbit_add]
        simpa [orbit, f, he] using hT
      · have hx3 : 3 ≤ x := by omega
        obtain ⟨T, z, hT, hz, hzx⟩ := gap_descent hx3 x le_rfl
          (by have := (nextPrime_spec x).1; omega)
        obtain ⟨U, hU⟩ := ih z hzx (by omega)
        refine ⟨T + U, ?_⟩
        rw [orbit_add, hT]
        exact hU

lemma nextPrime_one : nextPrime 1 = 2 := by
  have hlo := (nextPrime_spec 1).1
  have hhi : nextPrime 1 ≤ 2 := nextPrime_le (by norm_num) (by norm_num)
  omega

lemma nextPrime_three : nextPrime 3 = 5 := by
  have hlo := (nextPrime_spec 3).1
  have hhi : nextPrime 3 ≤ 5 := nextPrime_le (by norm_num) (by norm_num)
  have hne : nextPrime 3 ≠ 4 := by
    intro h
    have hp := (nextPrime_spec 3).2
    norm_num [h] at hp
  omega

lemma f_one : f 1 = 3 := by norm_num [f, nextPrime_one]

lemma f_three : f 3 = 8 := by norm_num [f, nextPrime_three]

lemma f_eight : f 8 = 4 := by norm_num [f]

lemma f_four : f 4 = 2 := by norm_num [f]

lemma f_two : f 2 = 1 := by norm_num [f]

lemma cycle_step (j : ℕ) : f (cycle j) = cycle (j + 1) := by
  have hr : j % 5 < 5 := Nat.mod_lt j (by omega)
  have hs : (j + 1) % 5 = (j % 5 + 1) % 5 := by omega
  interval_cases h : j % 5 <;>
    simp [cycle, h, hs, f_one, f_three, f_eight, f_four, f_two]

lemma orbit_one (j : ℕ) : orbit 1 j = cycle j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [orbit, ih]
    exact cycle_step j

end OMA.A293982Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a293982.main := by
  intro x hx
  obtain ⟨T, hT⟩ := OMA.A293982Proof.reach x hx
  refine ⟨T, ?_⟩
  intro j
  rw [OMA.A293982Proof.orbit_add, hT]
  exact OMA.A293982Proof.orbit_one j
