import OMAStatements.S_oeis_a256661
import Mathlib
open Nat

-- Problem: oeis-a256661, the first two entries of every row of Kimberling's alternating Fibonacci array
-- Upstream: formal-conjectures statements/oeis-a256661.lean:0 (declaration OMA.S_oeis_a256661.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: the OEIS entry A256661 lists the second column as A127546
-- (conjectured). The description of the statement pull request already sketches an inductive
-- proof along the same lines as the one formalized here, so no new result is claimed: this is a
-- formalization of an elementary argument (induction on the row with the doubling identities of
-- the Fibonacci numbers). I did not find a published proof (quick check only).
--
-- Proof idea. Write M L = F(L+1)^2 for the least and S L = F(L-1)^2 + F(L)^2 + F(L+1)^2 for the
-- second entry of row L. An entry x of row L + 1 with F(j+2) < x <= F(j+3) is F(j+3) - r with r in
-- row L, and then r < F(j+1). Since F(2L) <= M L < F(2L+1) <= S L, the least admissible j is 2 L,
-- where only r = M L is small enough, which gives x = F(2L+3) - F(L+1)^2 = F(L+2)^2. For
-- j = 2 L + 1 the largest admissible r is F(2L+2) - F(L)^2 (the entry of row L that comes from
-- the least entry of row L - 1), which gives x = S (L + 1); larger j give larger x and smaller j
-- give nothing. The induction carries three statements (lemma all): the claim for row t + 1, the
-- bound r + F(t+1)^2 <= F(2t+4) for the entries r < F(2t+4) of row t + 1, and the membership of
-- F(2t+4) - F(t+1)^2 in row t + 1. All Fibonacci values are expressed through a = F(t) and
-- b = F(t+1) (lemma fibs).

namespace OMA.A256661

open OMA.S_oeis_a256661

theorem row_zero (x : ℕ) : inRow 0 x ↔ x = 0 := by
  rw [inRow]

theorem row_succ (L x : ℕ) : inRow (L + 1) x ↔
    ((L = 0 ∧ x = 1) ∨ ∃ j r : ℕ, fib (j + 2) < x ∧ x + r = fib (j + 3) ∧ inRow L r) := by
  rw [inRow]

/-- All Fibonacci numbers that occur, expressed through `a = fib t` and `b = fib (t + 1)`. -/
theorem fibs (t : ℕ) : ∃ a b : ℕ, 1 ≤ b ∧ fib t = a ∧ fib (t + 1) = b ∧
    fib (t + 2) = a + b ∧ fib (t + 3) = a + 2 * b ∧
    fib (2 * t + 2) = 2 * a * b + b ^ 2 ∧
    fib (2 * t + 4) = (a + b) * (a + 3 * b) ∧
    fib (2 * t + 5) = (a + b) ^ 2 + (a + 2 * b) ^ 2 ∧
    fib (2 * t + 6) = (a + b) * (a + 3 * b) + ((a + b) ^ 2 + (a + 2 * b) ^ 2) := by
  have hb : 1 ≤ fib (t + 1) := fib_pos.mpr (by omega)
  have f2 : fib (t + 2) = fib t + fib (t + 1) := fib_add_two
  have f3 : fib (t + 3) = fib (t + 1) + fib (t + 2) := fib_add_two (n := t + 1)
  have o1 : fib (2 * t + 1) = fib (t + 1) ^ 2 + fib t ^ 2 :=
    fib_two_mul_add_one t
  have o3 : fib (2 * t + 3) = fib (t + 2) ^ 2 + fib (t + 1) ^ 2 := by
    have h := fib_two_mul_add_one (t + 1)
    have e : 2 * (t + 1) + 1 = 2 * t + 3 := by ring
    rw [e] at h
    exact h
  have o5 : fib (2 * t + 5) = fib (t + 3) ^ 2 + fib (t + 2) ^ 2 := by
    have h := fib_two_mul_add_one (t + 2)
    have e : 2 * (t + 2) + 1 = 2 * t + 5 := by ring
    rw [e] at h
    exact h
  have e3 : fib (2 * t + 3) = fib (2 * t + 1) + fib (2 * t + 2) :=
    fib_add_two (n := 2 * t + 1)
  have e5 : fib (2 * t + 5) = fib (2 * t + 3) + fib (2 * t + 4) :=
    fib_add_two (n := 2 * t + 3)
  have e6 : fib (2 * t + 6) = fib (2 * t + 4) + fib (2 * t + 5) :=
    fib_add_two (n := 2 * t + 4)
  obtain ⟨a, ha⟩ : ∃ a, fib t = a := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, fib (t + 1) = b := ⟨_, rfl⟩
  rw [ha, hb'] at f2
  rw [hb', f2] at f3
  rw [ha, hb'] at o1
  rw [hb', f2] at o3
  rw [f3, f2] at o5
  rw [hb'] at hb
  have g2 : fib (2 * t + 2) = 2 * a * b + b ^ 2 := by nlinarith
  have g4 : fib (2 * t + 4) = (a + b) * (a + 3 * b) := by nlinarith
  have g5 : fib (2 * t + 5) = (a + b) ^ 2 + (a + 2 * b) ^ 2 := by nlinarith
  refine ⟨a, b, hb, ha, hb', f2, ?_, g2, g4, g5, ?_⟩
  · rw [f3]
    ring
  · rw [e6, g4, g5]

theorem step (t : ℕ)
    (h1 : inRow (t + 1) (fib (t + 2) ^ 2))
    (h4 : ∀ x : ℕ, inRow (t + 1) x → x = fib (t + 2) ^ 2 ∨ threeSquares t ≤ x)
    (hQ : ∀ r : ℕ, inRow (t + 1) r → r < fib (2 * t + 4) →
      r + fib (t + 1) ^ 2 ≤ fib (2 * t + 4))
    (hR : inRow (t + 1) (fib (2 * t + 4) - fib (t + 1) ^ 2)) :
    inRow (t + 2) (fib (t + 3) ^ 2) ∧
    inRow (t + 2) (threeSquares (t + 1)) ∧
    fib (t + 3) ^ 2 < threeSquares (t + 1) ∧
    (∀ x : ℕ, inRow (t + 2) x → x = fib (t + 3) ^ 2 ∨ threeSquares (t + 1) ≤ x) := by
  obtain ⟨a, b, hb, f0, f1, f2, f3, g2, g4, g5, g6⟩ := fibs t
  have hS : threeSquares t = a ^ 2 + b ^ 2 + (a + b) ^ 2 := by
    unfold threeSquares
    rw [f0, f1, f2]
  have hS' : threeSquares (t + 1) = b ^ 2 + (a + b) ^ 2 + (a + 2 * b) ^ 2 := by
    show fib (t + 1) ^ 2 + fib (t + 2) ^ 2 + fib (t + 3) ^ 2 = _
    rw [f1, f2, f3]
  rw [f2] at h1 h4
  rw [hS] at h4
  rw [g4, f1] at hQ hR
  rw [f3, hS']
  have hb2 : 0 < b ^ 2 := by positivity
  have i1 : (a + b) * (a + 3 * b) = b ^ 2 + (a ^ 2 + 4 * a * b + 2 * b ^ 2) := by ring
  have i2 : (a + 2 * b) ^ 2 = (a + b) * (a + 3 * b) + b ^ 2 := by ring
  have i3 : (a + b) ^ 2 = 2 * a * b + b ^ 2 + a ^ 2 := by ring
  have hsub : b ^ 2 ≤ (a + b) * (a + 3 * b) := by omega
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = (a + b) * (a + 3 * b) - b ^ 2 := ⟨_, rfl⟩
  have hrs' : rs + b ^ 2 = (a + b) * (a + 3 * b) := by omega
  rw [← hrs] at hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [row_succ]
    right
    refine ⟨2 * t + 2, (a + b) ^ 2, ?_, ?_, h1⟩
    · show fib (2 * t + 4) < (a + 2 * b) ^ 2
      rw [g4]
      omega
    · show (a + 2 * b) ^ 2 + (a + b) ^ 2 = fib (2 * t + 5)
      rw [g5]
      ring
  · rw [row_succ]
    right
    refine ⟨2 * t + 3, rs, ?_, ?_, hR⟩
    · show fib (2 * t + 5) < b ^ 2 + (a + b) ^ 2 + (a + 2 * b) ^ 2
      rw [g5]
      omega
    · show b ^ 2 + (a + b) ^ 2 + (a + 2 * b) ^ 2 + rs = fib (2 * t + 6)
      rw [g6]
      omega
  · omega
  · intro x hx
    rw [row_succ] at hx
    rcases hx with ⟨h0, _⟩ | ⟨j, r, k1, k2, k3⟩
    · omega
    · have hr := h4 r k3
      have hrmin : (a + b) ^ 2 ≤ r := by
        rcases hr with hr | hr
        · omega
        · omega
      have hj : j ≤ 2 * t + 1 ∨ j = 2 * t + 2 ∨ j = 2 * t + 3 ∨ 2 * t + 4 ≤ j := by omega
      rcases hj with hj | hj | hj | hj
      · exfalso
        have e := fib_add_two (n := j + 1)
        have e' : j + 1 + 2 = j + 3 := by omega
        have e'' : j + 1 + 1 = j + 2 := by omega
        rw [e', e''] at e
        have m : fib (j + 1) ≤ fib (2 * t + 2) := fib_mono (by omega)
        rw [g2] at m
        omega
      · subst hj
        have z1 : 2 * t + 2 + 2 = 2 * t + 4 := by omega
        have z2 : 2 * t + 2 + 3 = 2 * t + 5 := by omega
        rw [z1, g4] at k1
        rw [z2, g5] at k2
        rcases hr with hr | hr
        · left
          omega
        · exfalso
          omega
      · subst hj
        have z1 : 2 * t + 3 + 2 = 2 * t + 5 := by omega
        have z2 : 2 * t + 3 + 3 = 2 * t + 6 := by omega
        rw [z1, g5] at k1
        rw [z2, g6] at k2
        have h6 : r < (a + b) * (a + 3 * b) := by omega
        have h7 := hQ r k3 h6
        right
        omega
      · right
        have m : fib (2 * t + 6) ≤ fib (j + 2) := fib_mono (by omega)
        rw [g6] at m
        omega

theorem Q_of (t : ℕ) (hmin : ∀ r : ℕ, inRow (t + 1) r → fib (t + 2) ^ 2 ≤ r) :
    ∀ r : ℕ, inRow (t + 2) r → r < fib (2 * t + 6) →
      r + fib (t + 2) ^ 2 ≤ fib (2 * t + 6) := by
  obtain ⟨a, b, hb, f0, f1, f2, f3, g2, g4, g5, g6⟩ := fibs t
  intro r hr hlt
  rw [row_succ] at hr
  rcases hr with ⟨h0, _⟩ | ⟨j, r', k1, k2, k3⟩
  · omega
  · have h1 := hmin r' k3
    rw [f2] at h1 ⊢
    have hj : j + 2 < 2 * t + 6 := by
      by_contra hcon
      have m : fib (2 * t + 6) ≤ fib (j + 2) := fib_mono (by omega)
      omega
    have hj' : j ≤ 2 * t + 2 ∨ j = 2 * t + 3 := by omega
    rcases hj' with hj' | hj'
    · have m : fib (j + 3) ≤ fib (2 * t + 5) := fib_mono (by omega)
      rw [g6]
      rw [g5] at m
      have h2 : (a + b) * (a + 3 * b) = (a + b) ^ 2 + 2 * b * (a + b) := by ring
      omega
    · subst hj'
      have z2 : 2 * t + 3 + 3 = 2 * t + 6 := by omega
      rw [z2] at k2
      omega

theorem R_of (t : ℕ) (h : inRow (t + 1) (fib (t + 2) ^ 2)) :
    inRow (t + 2) (fib (2 * t + 6) - fib (t + 2) ^ 2) := by
  obtain ⟨a, b, hb, f0, f1, f2, f3, g2, g4, g5, g6⟩ := fibs t
  rw [f2] at h ⊢
  have h2 : (a + b) * (a + 3 * b) = (a + b) ^ 2 + 2 * b * (a + b) := by ring
  have h3 : 0 < 2 * b * (a + b) := mul_pos (by omega) (by omega)
  rw [row_succ]
  right
  refine ⟨2 * t + 3, (a + b) ^ 2, ?_, ?_, h⟩
  · show fib (2 * t + 5) < fib (2 * t + 6) - (a + b) ^ 2
    rw [g6, g5]
    omega
  · show fib (2 * t + 6) - (a + b) ^ 2 + (a + b) ^ 2 = fib (2 * t + 6)
    rw [g6]
    omega

theorem all (t : ℕ) :
    (inRow (t + 1) (fib (t + 2) ^ 2) ∧
      inRow (t + 1) (threeSquares t) ∧
      fib (t + 2) ^ 2 < threeSquares t ∧
      (∀ x : ℕ, inRow (t + 1) x → x = fib (t + 2) ^ 2 ∨ threeSquares t ≤ x)) ∧
    (∀ r : ℕ, inRow (t + 1) r → r < fib (2 * t + 4) →
      r + fib (t + 1) ^ 2 ≤ fib (2 * t + 4)) ∧
    inRow (t + 1) (fib (2 * t + 4) - fib (t + 1) ^ 2) := by
  induction t with
  | zero =>
    have e2 : fib 2 = 1 := by decide
    have e4 : fib 4 = 3 := by decide
    have e3 : fib 3 = 2 := by decide
    have e1 : fib 1 = 1 := by decide
    have eS : threeSquares 0 = 2 := by decide
    have r2 : inRow 1 2 := by
      rw [row_succ]
      right
      exact ⟨0, 0, by decide, by decide, by rw [row_zero]⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · show inRow 1 (fib 2 ^ 2)
      rw [e2, row_succ]
      left
      exact ⟨rfl, by norm_num⟩
    · show inRow 1 (threeSquares 0)
      rw [eS]
      exact r2
    · show fib 2 ^ 2 < threeSquares 0
      rw [e2, eS]
      norm_num
    · intro x hx
      have hx' : inRow 1 x := hx
      rw [row_succ] at hx'
      show x = fib 2 ^ 2 ∨ threeSquares 0 ≤ x
      rw [e2, eS]
      rcases hx' with ⟨_, h⟩ | ⟨j, r, k1, _, _⟩
      · left
        rw [h]
        norm_num
      · right
        have m : fib 2 ≤ fib (j + 2) := fib_mono (by omega)
        omega
    · intro r _ hlt
      have hlt' : r < fib 4 := hlt
      show r + fib 1 ^ 2 ≤ fib 4
      rw [e1, e4]
      omega
    · show inRow 1 (fib 4 - fib 1 ^ 2)
      rw [e1, e4]
      exact r2
  | succ t ih =>
    obtain ⟨⟨p1, p2, p3, p4⟩, hQ, hR⟩ := ih
    have hmin : ∀ r : ℕ, inRow (t + 1) r → fib (t + 2) ^ 2 ≤ r := by
      intro r hr
      rcases p4 r hr with h | h
      · omega
      · omega
    exact ⟨step t p1 p4 hQ hR, Q_of t hmin, R_of t p1⟩

end OMA.A256661

theorem OMA.solution : type_of% @OMA.S_oeis_a256661.main := by
  intro t
  exact (OMA.A256661.all t).1
