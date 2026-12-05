import OMAStatements.S_oeis_a355339
import Mathlib

-- Problem: oeis-a355339, the central run of even entries of the knight-walk triangle has length one exactly at n = 2^r - 2
-- Upstream: formal-conjectures statements/oeis-a355339.lean:0 (declaration OMA.S_oeis_a355339.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the OEIS entry A355339 lists the statement as a conjecture
-- (R. Sigrist, formula section). The entry records no proof and I did not find one in a quick
-- check; I do not claim that this is the first proof. The argument below is elementary.
--
-- Proof idea. Work modulo 2. Let R n be the generating Laurent polynomial of row n and
-- u = x + 1/x, so R 0 = 1, R 1 = u^2, R (n + 2) = u^2 R (n + 1) + u R n. Over the field with two
-- elements one gets by induction the doubling identities
--   R (2 n) = (R n)^2 + u (R (n - 1))^2,    R (2 n + 1) = u^2 (R n)^2,
-- and squaring is the substitution x -> x^2. Read coefficientwise (lemma dbl):
--   row (2 n) (2 k) = row n k,              row (2 n) (2 k + 1) = row (n-1) k + row (n-1) (k+1),
--   row (2 n + 1) (2 k) = row n (k-1) + row n (k+1),     row (2 n + 1) (2 k + 1) = 0   (mod 2).
-- Hence, with p n, q n, q' n the parities of row n 0, row n 1, row n (-1):
--   p (2 n + 1) = q n + q' n,  q (2 n + 1) = q' (2 n + 1) = 0,
--   p (2 n + 2) = p (n + 1),   q (2 n + 2) = p n + q n,   q' (2 n + 2) = q' n + p n,
-- and strong induction gives p n = [n = 0], q n = q' n, and q n = 1 iff n > 0 and n + 2 is a
-- power of 2 (lemma T).

namespace OMA.A355339

/-- The entry of the triangle modulo 2. -/
def c (n : ℕ) (k : ℤ) : ZMod 2 := (OMA.S_oeis_a355339.row n k : ZMod 2)

/-- The previous row modulo 2, with the convention that the row before row 0 is zero. -/
def cp : ℕ → ℤ → ZMod 2
  | 0, _ => 0
  | n + 1, k => c n k

theorem two (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

theorem c_zero (k : ℤ) : c 0 k = if k = 0 then 1 else 0 := by
  unfold c
  rw [OMA.S_oeis_a355339.row]
  split_ifs <;> simp

theorem c_one (k : ℤ) : c 1 k = if k = -2 ∨ k = 2 then 1 else 0 := by
  unfold c
  rw [OMA.S_oeis_a355339.row]
  split_ifs <;> simp

theorem c_rec (n : ℕ) (k : ℤ) :
    c (n + 2) k = c (n + 1) (k - 2) + c (n + 1) (k + 2) + c n (k - 1) + c n (k + 1) := by
  unfold c
  rw [OMA.S_oeis_a355339.row]
  push_cast
  rfl

theorem c_rec' (n : ℕ) (k : ℤ) :
    c (n + 1) k = c n (k - 2) + c n (k + 2) + cp n (k - 1) + cp n (k + 1) := by
  cases n with
  | zero =>
    show c 1 k = c 0 (k - 2) + c 0 (k + 2) + 0 + 0
    rw [c_one, c_zero, c_zero]
    by_cases h1 : k = 2
    · subst h1
      decide
    · by_cases h2 : k = -2
      · subst h2
        decide
      · have h3 : ¬ (k - 2 = 0) := by omega
        have h4 : ¬ (k + 2 = 0) := by omega
        have h5 : ¬ (k = -2 ∨ k = 2) := by omega
        rw [if_neg h3, if_neg h4, if_neg h5]
        simp
  | succ n => exact c_rec n k

/-- The doubling identities. In the ring of Laurent polynomials over the field with two elements,
with R n the generating polynomial of row n and u = x + 1/x, they say
R (2 n) = (R n) ^ 2 + u * (R (n - 1)) ^ 2 and R (2 n + 1) = u ^ 2 * (R n) ^ 2. -/
theorem dbl (n : ℕ) :
    (∀ j k : ℤ, j = 2 * k → c (2 * n) j = c n k) ∧
    (∀ j k k' : ℤ, j = 2 * k + 1 → k' = k + 1 → c (2 * n) j = cp n k + cp n k') ∧
    (∀ j k1 k2 : ℤ, j = 2 * k1 + 2 → k2 = k1 + 2 → c (2 * n + 1) j = c n k1 + c n k2) ∧
    (∀ j k : ℤ, j = 2 * k + 1 → c (2 * n + 1) j = 0) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j k h
      show c 0 j = c 0 k
      rw [c_zero, c_zero]
      by_cases hk : k = 0
      · have hj : j = 0 := by omega
        rw [if_pos hk, if_pos hj]
      · have hj : ¬ j = 0 := by omega
        rw [if_neg hk, if_neg hj]
    · intro j k k' h _
      show c 0 j = 0 + 0
      have hj : ¬ j = 0 := by omega
      rw [c_zero, if_neg hj]
      simp
    · intro j k1 k2 h h'
      show c 1 j = c 0 k1 + c 0 k2
      rw [c_one, c_zero, c_zero]
      by_cases h1 : k1 = 0
      · have e1 : j = -2 ∨ j = 2 := by omega
        have e2 : ¬ k2 = 0 := by omega
        rw [if_pos e1, if_pos h1, if_neg e2]
        simp
      · by_cases h2 : k2 = 0
        · have e1 : j = -2 ∨ j = 2 := by omega
          rw [if_pos e1, if_neg h1, if_pos h2]
          simp
        · have e1 : ¬ (j = -2 ∨ j = 2) := by omega
          rw [if_neg e1, if_neg h1, if_neg h2]
          simp
    · intro j k h
      show c 1 j = 0
      have e1 : ¬ (j = -2 ∨ j = 2) := by omega
      rw [c_one, if_neg e1]
  | succ n ih =>
    obtain ⟨d1, d2, d3, d4⟩ := ih
    have e1 : ∀ j k : ℤ, j = 2 * k → c (2 * n + 2) j = c (n + 1) k := by
      intro j k h
      rw [c_rec (2 * n) j, d3 (j - 2) (k - 2) k (by omega) (by omega),
        d3 (j + 2) k (k + 2) (by omega) (by omega),
        d2 (j - 1) (k - 1) k (by omega) (by omega),
        d2 (j + 1) k (k + 1) (by omega) (by omega), c_rec' n k]
      linear_combination two (c n k) + two (cp n k)
    have e2 : ∀ j k k' : ℤ, j = 2 * k + 1 → k' = k + 1 →
        c (2 * n + 2) j = c n k + c n k' := by
      intro j k k' h h'
      rw [c_rec (2 * n) j, d4 (j - 2) (k - 1) (by omega), d4 (j + 2) (k + 1) (by omega),
        d1 (j - 1) k (by omega), d1 (j + 1) k' (by omega)]
      simp
    have r : ∀ j : ℤ, c (2 * n + 3) j =
        c (2 * n + 2) (j - 2) + c (2 * n + 2) (j + 2) + c (2 * n + 1) (j - 1)
          + c (2 * n + 1) (j + 1) := fun j => c_rec (2 * n + 1) j
    have e3 : ∀ j k1 k2 : ℤ, j = 2 * k1 + 2 → k2 = k1 + 2 →
        c (2 * n + 3) j = c (n + 1) k1 + c (n + 1) k2 := by
      intro j k1 k2 h h'
      rw [r j, e1 (j - 2) k1 (by omega), e1 (j + 2) k2 (by omega),
        d4 (j - 1) k1 (by omega), d4 (j + 1) (k1 + 1) (by omega)]
      simp
    have e4 : ∀ j k : ℤ, j = 2 * k + 1 → c (2 * n + 3) j = 0 := by
      intro j k h
      rw [r j, e2 (j - 2) (k - 1) k (by omega) (by omega),
        e2 (j + 2) (k + 1) (k + 2) (by omega) (by omega),
        d3 (j - 1) (k - 1) (k + 1) (by omega) (by omega),
        d3 (j + 1) k (k + 2) (by omega) (by omega)]
      linear_combination two (c n (k - 1)) + two (c n k) + two (c n (k + 1)) + two (c n (k + 2))
    exact ⟨e1, e2, e3, e4⟩

theorem T (n : ℕ) :
    c n 0 = (if n = 0 then 1 else 0) ∧ c n (-1) = c n 1 ∧
      (c n 1 = 1 ↔ 0 < n ∧ ∃ r : ℕ, n + 2 = 2 ^ r) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
    · cases m with
      | zero =>
        subst hm
        refine ⟨?_, ?_, ?_⟩
        · show c 0 0 = 1
          rw [c_zero]
          simp
        · show c 0 (-1) = c 0 1
          rw [c_zero, c_zero]
          simp
        · show c 0 1 = 1 ↔ 0 < 0 ∧ ∃ r : ℕ, 0 + 2 = 2 ^ r
          rw [c_zero]
          simp
      | succ m =>
        obtain ⟨a0, a1, a2⟩ := ih m (by omega)
        obtain ⟨b0, _, _⟩ := ih (m + 1) (by omega)
        obtain ⟨d1, d2, d3, d4⟩ := dbl (m + 1)
        subst hm
        have hm1 : ¬ (m + 1 = 0) := by omega
        have f0 : c (2 * (m + 1)) 0 = 0 := by
          rw [d1 0 0 (by norm_num), b0, if_neg hm1]
        have f1 : c (2 * (m + 1)) 1 = c m 0 + c m 1 := d2 1 0 1 (by norm_num) (by norm_num)
        have fm : c (2 * (m + 1)) (-1) = c m (-1) + c m 0 :=
          d2 (-1) (-1) 0 (by norm_num) (by norm_num)
        have hn : ¬ (2 * (m + 1) = 0) := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [f0, if_neg hn]
        · rw [f1, fm, a1, add_comm]
        · rw [f1]
          by_cases hm0 : m = 0
          · subst hm0
            rw [c_zero, c_zero]
            constructor
            · intro _
              exact ⟨by norm_num, 2, by norm_num⟩
            · intro _
              simp
          · rw [a0, if_neg hm0, zero_add, a2]
            constructor
            · rintro ⟨_, r, hr⟩
              refine ⟨by omega, r + 1, ?_⟩
              rw [pow_succ]
              omega
            · rintro ⟨_, r, hr⟩
              refine ⟨by omega, ?_⟩
              cases r with
              | zero =>
                rw [pow_zero] at hr
                omega
              | succ r =>
                rw [pow_succ] at hr
                exact ⟨r, by omega⟩
    · obtain ⟨a0, a1, a2⟩ := ih m (by omega)
      obtain ⟨d1, d2, d3, d4⟩ := dbl m
      subst hm
      have f1 : c (2 * m + 1) 1 = 0 := d4 1 0 (by norm_num)
      have fm : c (2 * m + 1) (-1) = 0 := d4 (-1) (-1) (by norm_num)
      have f0 : c (2 * m + 1) 0 = 0 := by
        rw [d3 0 (-1) 1 (by norm_num) (by norm_num), a1]
        exact two _
      have hn : ¬ (2 * m + 1 = 0) := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [f0, if_neg hn]
      · rw [f1, fm]
      · rw [f1]
        constructor
        · intro h
          exact absurd h (by decide)
        · rintro ⟨_, r, hr⟩
          exfalso
          cases r with
          | zero =>
            rw [pow_zero] at hr
            omega
          | succ r =>
            rw [pow_succ] at hr
            omega

end OMA.A355339

theorem OMA.solution : type_of% @OMA.S_oeis_a355339.main := by
  intro n
  obtain ⟨t0, tm, t1⟩ := OMA.A355339.T n
  have e0 : Even (OMA.S_oeis_a355339.row n 0) ↔ OMA.A355339.c n 0 = 0 :=
    ZMod.natCast_eq_zero_iff_even.symm
  have o1 : Odd (OMA.S_oeis_a355339.row n 1) ↔ OMA.A355339.c n 1 = 1 :=
    ZMod.natCast_eq_one_iff_odd.symm
  have om : Odd (OMA.S_oeis_a355339.row n (-1)) ↔ OMA.A355339.c n (-1) = 1 :=
    ZMod.natCast_eq_one_iff_odd.symm
  rw [e0, o1, om, tm]
  constructor
  · rintro ⟨_, _, h⟩
    exact t1.mp h
  · intro h
    have hn : ¬ (n = 0) := by omega
    exact ⟨by rw [t0, if_neg hn], t1.mpr h, t1.mpr h⟩
