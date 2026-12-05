import OMAStatements.S_oeis_a073341

/-!
Reduction oeis-a073341.R1 of A073341 (iterate x -> x * ceiling(x) from (2n+1)/4).

Write every state as N/4.  If 4 does not divide N, one step gives N' / 4 with
N' = N * (floor(N/4) + 1), and N' mod 4^j depends only on N mod 4^(j+1).  Starting from
N = 2n+1, the residue n mod 32 therefore decides the first two steps.  This settles 16 of
the 32 classes: n = 6, 7, 14, 15, 22, 23, 30, 31 (one step) and
n = 3, 9, 10, 12, 13, 19, 24, 26 (two steps), mod 32.  The other 16 classes are grouped by
n mod 4 into H1 to H4.
-/

namespace OMA.R_oeis_a073341_R1

open OMA.S_oeis_a073341

/-- The classes n = 0, 4, 8, 16, 20, 28 (mod 32). -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 0 ∨ n % 32 = 4 ∨ n % 32 = 8 ∨ n % 32 = 16 ∨ n % 32 = 20 ∨ n % 32 = 28) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

/-- The classes n = 1, 5, 17, 21, 25, 29 (mod 32). -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 1 ∨ n % 32 = 5 ∨ n % 32 = 17 ∨ n % 32 = 21 ∨ n % 32 = 25 ∨ n % 32 = 29) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

/-- The classes n = 2, 18 (mod 32). -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 2 ∨ n % 32 = 18) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

/-- The classes n = 11, 27 (mod 32). -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 32 = 11 ∨ n % 32 = 27) →
  ∃ k : ℕ, ∃ m : ℤ, step^[k] ((2 * (n : ℚ) + 1) / 4) = (m : ℚ)

lemma step_quarter (N : ℕ) (h : N % 4 ≠ 0) :
    step ((N : ℚ) / 4) = ((N * (N / 4 + 1) : ℕ) : ℚ) / 4 := by
  generalize hq : N / 4 = q
  have hn : N = 4 * q + N % 4 := by rw [← hq]; exact (Nat.div_add_mod N 4).symm
  have hs1 : 1 ≤ N % 4 := by omega
  have hs2 : N % 4 ≤ 3 := by omega
  generalize N % 4 = r at hn hs1 hs2
  subst hn
  have h1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hs1
  have h2 : (r : ℚ) ≤ 3 := by exact_mod_cast hs2
  have hc : ⌈((4 * q + r : ℕ) : ℚ) / 4⌉ = ((q : ℤ) + 1) := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  unfold step
  rw [hc]
  push_cast
  ring

lemma int_quarter (N : ℕ) (h : N % 4 = 0) : ∃ m : ℤ, ((N : ℕ) : ℚ) / 4 = (m : ℚ) := by
  obtain ⟨k, hk⟩ : 4 ∣ N := Nat.dvd_of_mod_eq_zero h
  subst hk
  exact ⟨k, by push_cast; ring⟩

lemma mod16 (N : ℕ) : N * (N / 4 + 1) % 16 = N % 64 * (N % 64 / 4 + 1) % 16 := by
  rw [Nat.mul_mod, Nat.mul_mod (N % 64)]
  have e1 : N % 16 = N % 64 % 16 := by omega
  have e2 : (N / 4 + 1) % 16 = (N % 64 / 4 + 1) % 16 := by omega
  rw [e1, e2]

lemma mod4 (N : ℕ) : N * (N / 4 + 1) % 4 = N % 16 * (N % 16 / 4 + 1) % 4 := by
  rw [Nat.mul_mod, Nat.mul_mod (N % 16)]
  have e1 : N % 4 = N % 16 % 4 := by omega
  have e2 : (N / 4 + 1) % 4 = (N % 16 / 4 + 1) % 4 := by omega
  rw [e1, e2]

lemma one_step (N : ℕ) (h1 : N % 4 ≠ 0) (h2 : N * (N / 4 + 1) % 4 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((N : ℚ) / 4) = (m : ℚ) := by
  refine ⟨1, ?_⟩
  rw [show (step^[1]) ((N : ℚ) / 4) = step ((N : ℚ) / 4) from rfl, step_quarter N h1]
  exact int_quarter _ h2

lemma two_steps (N : ℕ) (h1 : N % 4 ≠ 0) (h2 : N * (N / 4 + 1) % 4 ≠ 0)
    (h3 : N * (N / 4 + 1) * (N * (N / 4 + 1) / 4 + 1) % 4 = 0) :
    ∃ k : ℕ, ∃ m : ℤ, step^[k] ((N : ℚ) / 4) = (m : ℚ) := by
  refine ⟨2, ?_⟩
  rw [show (step^[2]) ((N : ℚ) / 4) = step (step ((N : ℚ) / 4)) from rfl, step_quarter N h1,
    step_quarter _ h2]
  exact int_quarter _ h3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a073341.main := by
  intro h1 h2 h3 h4 n hn
  have hx : (2 * (n : ℚ) + 1) / 4 = ((2 * n + 1 : ℕ) : ℚ) / 4 := by push_cast; ring
  have m1 := mod16 (2 * n + 1)
  have m2 := mod4 ((2 * n + 1) * ((2 * n + 1) / 4 + 1))
  have hr : n % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have h64 : (2 * n + 1) % 64 = 2 * (n % 32) + 1 := by omega
  rw [h64] at m1
  generalize hs : n % 32 = s at m1 hr
  interval_cases s
  · exact h1 n hn (by omega)
  · exact h2 n hn (by omega)
  · exact h3 n hn (by omega)
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · exact h1 n hn (by omega)
  · exact h2 n hn (by omega)
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)
  · exact h1 n hn (by omega)
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · exact h4 n hn (by omega)
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)
  · exact h1 n hn (by omega)
  · exact h2 n hn (by omega)
  · exact h3 n hn (by omega)
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · exact h1 n hn (by omega)
  · exact h2 n hn (by omega)
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · exact h2 n hn (by omega)
  · norm_num at m1
    rw [m1] at m2
    norm_num at m2
    rw [hx]
    exact two_steps _ (by omega) (by omega) m2
  · exact h4 n hn (by omega)
  · exact h1 n hn (by omega)
  · exact h2 n hn (by omega)
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)
  · norm_num at m1
    rw [hx]
    exact one_step _ (by omega) (by omega)

end OMA.R_oeis_a073341_R1

