import OMAStatements.S_oeis_a242030
import Mathlib.Algebra.Ring.Parity

/-!
The affine map n ↦ 3n + 2 intertwines the standard Collatz step with the A242030 step.
Every orbit starting above 2 reaches this progression. Thus hitting 8 is equivalent to the
ordinary Collatz conjecture. For its forward direction it suffices to cover the residues that
are left after the standard short descent steps.
-/

namespace OMA.R_oeis_a242030_R2

open OMA.S_oeis_a242030
/-- The standard Collatz step. -/
private def collatzStep (n : ℕ) : ℕ := if Even n then n / 2 else 3 * n + 1

private lemma g_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  unfold collatzStep
  have he : Even n := Nat.even_iff.mpr h
  rw [if_pos he]

private lemma g_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  unfold collatzStep
  have he : ¬ Even n := by rw [Nat.even_iff]; omega
  rw [if_neg he]

private lemma f_even {n : ℕ} (h : n % 2 = 0) : f n = n / 2 + 1 := by
  unfold f
  rw [if_pos h]

private lemma f_odd {n : ℕ} (h : n % 2 = 1) : f n = 3 * n - 1 := by
  unfold f
  rw [if_neg (by omega : n % 2 ≠ 0)]

private lemma conjugates (n : ℕ) :
    f (3 * n + 2) = 3 * collatzStep n + 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [f_even (by omega), g_even he]
    omega
  · rw [f_odd (by omega), g_odd ho]
    omega

private lemma conjugates_iterate (k n : ℕ) :
    f^[k] (3 * n + 2) = 3 * collatzStep^[k] n + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conjugates]

private lemma enters_progression (x : ℕ) (h : 2 < x) :
    ∃ (n k : ℕ), 0 < n ∧ f^[k] x = 3 * n + 2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · have hf := f_even he
      obtain ⟨n, k, hn, hk⟩ := ih (f x) (by omega) (by omega)
      exact ⟨n, k + 1, hn, by rw [Function.iterate_succ_apply, hk]⟩
    · refine ⟨x - 1, 1, by omega, ?_⟩
      rw [Function.iterate_one, f_odd ho]
      omega

/-- The two conjectures have the same truth value on positive starting values. -/
theorem equivalent_to_collatz :
    (∀ x : ℕ, 2 < x → ∃ k : ℕ, f^[k] x = 8) ↔
    (∀ n : ℕ, 0 < n → ∃ k : ℕ, collatzStep^[k] n = 1) := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h (3 * n + 2) (by omega)
    rw [conjugates_iterate] at hk
    have htwo : collatzStep^[k] n = 2 := by omega
    exact ⟨k + 1, by rw [Function.iterate_succ_apply', htwo]; decide⟩
  · intro h x hx
    obtain ⟨n, j, hn, hj⟩ := enters_progression x hx
    obtain ⟨k, hk⟩ := h n hn
    refine ⟨(2 + k) + j, ?_⟩
    rw [Function.iterate_add_apply f, hj, conjugates_iterate, Function.iterate_add_apply, hk]
    decide

private lemma three_steps {n : ℕ} (h : n % 4 = 1) :
    collatzStep^[3] n = (3 * n + 1) / 4 := by
  have e1 : collatzStep n = 3 * n + 1 := g_odd (by omega)
  have e2 : collatzStep (3 * n + 1) = (3 * n + 1) / 2 := g_even (by omega)
  have e3 : collatzStep ((3 * n + 1) / 2) = ((3 * n + 1) / 2) / 2 := g_even (by omega)
  change collatzStep (collatzStep (collatzStep n)) = _
  rw [e1, e2, e3]
  omega

private lemma six_steps {n : ℕ} (h : n % 16 = 3) :
    collatzStep^[6] n = (9 * n + 5) / 16 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 16 * t + 3 := ⟨n / 16, by omega⟩
  have e1 : collatzStep (16 * t + 3) = 48 * t + 10 := by
    rw [g_odd (by omega)]
    omega
  have e2 : collatzStep (48 * t + 10) = 24 * t + 5 := by
    rw [g_even (by omega)]
    omega
  have e3 : collatzStep (24 * t + 5) = 72 * t + 16 := by
    rw [g_odd (by omega)]
    omega
  have e4 : collatzStep (72 * t + 16) = 36 * t + 8 := by
    rw [g_even (by omega)]
    omega
  have e5 : collatzStep (36 * t + 8) = 18 * t + 4 := by
    rw [g_even (by omega)]
    omega
  have e6 : collatzStep (18 * t + 4) = 9 * t + 2 := by
    rw [g_even (by omega)]
    omega
  change collatzStep (collatzStep (collatzStep (collatzStep (collatzStep (collatzStep _))))) = _
  rw [e1, e2, e3, e4, e5, e6]
  omega

/-- The ordinary Collatz conjecture restricted to starting values congruent to 7 modulo 8. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 7 → ∃ k : ℕ, collatzStep^[k] n = 1

/-- The ordinary Collatz conjecture restricted to starting values congruent to 11 modulo 16. -/
def H2 : Prop := ∀ n : ℕ, n % 16 = 11 → ∃ k : ℕ, collatzStep^[k] n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242030.main := by
  intro h1 h2
  apply equivalent_to_collatz.mpr
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have descent {j m : ℕ} (he : collatzStep^[j] n = m) (hm : 0 < m) (hlt : m < n) :
        ∃ k : ℕ, collatzStep^[k] n = 1 := by
      obtain ⟨k, hk⟩ := ih m hlt hm
      exact ⟨k + j, by rw [Function.iterate_add_apply, he, hk]⟩
    by_cases hbase : n = 1
    · exact ⟨0, hbase⟩
    rcases (by omega : n % 2 = 0 ∨ n % 4 = 1 ∨ n % 16 = 3 ∨ n % 8 = 7 ∨ n % 16 = 11) with
      he | ho | hs | hseven | heleven
    · exact descent (j := 1) (by rw [Function.iterate_one, g_even he]) (m := n / 2)
        (by omega) (by omega)
    · exact descent (three_steps ho) (by omega) (by omega)
    · exact descent (six_steps hs) (by omega) (by omega)
    · exact h1 n hseven
    · exact h2 n heleven

end OMA.R_oeis_a242030_R2
