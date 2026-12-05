import OMAStatements.S_arxiv_2508_07367
import Mathlib

/-!
Same decompositions as the first proof of this problem (explicit `b, c, d` for each residue class,
from the paper); each is the identity `5 b c d = a (c d + b d + b c)`, checked by `ring`. The
statement and the positivity side conditions are factored out into `E` and `go`.
-/

namespace OMA.Proof_arxiv_2508_07367

/-- `5 / a` is a sum of three unit fractions. -/
def E (a : ℕ) : Prop := ∃ b c d : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ (5 : ℚ) / a = 1 / b + 1 / c + 1 / d

theorem go (a b c d : ℕ) (hp : 0 < a * b * c * d)
    (h : 5 * (b * c * d) = a * (c * d + b * d + b * c)) : E a := by
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ : ((a ≠ 0 ∧ b ≠ 0) ∧ c ≠ 0) ∧ d ≠ 0 := by
    simpa [mul_ne_zero_iff] using hp.ne'
  refine ⟨b, c, d, by omega, by omega, by omega, ?_⟩
  have h' : (5 : ℚ) * (b * c * d) = a * (c * d + b * d + b * c) := by exact_mod_cast h
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  field_simp
  linear_combination h'

theorem case0 (a x : ℕ) (h : a = 5 * (x + 1)) : E a := by
  subst h
  exact go _ ((x + 2) ^ 2) ((x + 1) * (x + 2) ^ 2) (x + 2) (by positivity) (by ring)
theorem case1 (a x : ℕ) (h : a = 5 * (2 * x) + 2) : E a := by
  subst h
  exact go _ (10 * x ^ 2 + 7 * x + 1) (20 * x ^ 2 + 14 * x + 2) (2 * x + 1) (by positivity) (by ring)
theorem case2 (a x : ℕ) (h : a = 5 * (2 * x + 1) + 2) : E a := by
  subst h
  exact go _ (10 * x ^ 2 + 17 * x + 7) (20 * x ^ 2 + 34 * x + 14) (2 * x + 2) (by positivity) (by ring)
theorem case3 (a x : ℕ) (h : a = 5 * x + 3) : E a := by
  subst h
  exact go _ (5 * x ^ 2 + 8 * x + 3) (5 * x ^ 2 + 8 * x + 3) (x + 1) (by positivity) (by ring)
theorem case4 (a x : ℕ) (h : a = 5 * x + 4) : E a := by
  subst h
  exact go _ (5 * (x + 1) ^ 2 * (5 * x + 4)) (5 * (x + 1) ^ 2) (x + 1) (by positivity) (by ring)
theorem case5 (a x : ℕ) (h : a = 5 * (1 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (6 + 60 * x) (3 + 30 * x) (3 + 30 * x) (by positivity) (by ring)
theorem case6 (a x : ℕ) (h : a = 5 * (2 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (3 * (1 + 4 * x) * (3 + 16 * x)) (3 * (3 + 16 * x) * (11 + 60 * x)) (3 * (1 + 4 * x)) (by positivity) (by ring)
theorem case7 (a x : ℕ) (h : a = 5 * (3 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (16 + 60 * x) (8 + 30 * x) (8 + 30 * x) (by positivity) (by ring)
theorem case8 (a x : ℕ) (h : a = 5 * (4 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (6 * (7 + 20 * x)) (14 + 40 * x) (7 + 20 * x) (by positivity) (by ring)
theorem case9 (a x : ℕ) (h : a = 5 * (5 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (6 * (1 + 2 * x) * (7 + 16 * x)) (6 * (7 + 16 * x) * (13 + 30 * x)) (3 * (2 + 4 * x)) (by positivity) (by ring)
theorem case10 (a x : ℕ) (h : a = 5 * (6 + 12 * x) + 1) : E a := by
  subst h
  exact go _ ((7 + 12 * x) * (8 + 15 * x)) ((7 + 12 * x) * (8 + 15 * x) * (31 + 60 * x)) (7 + 12 * x) (by positivity) (by ring)
theorem case11 (a x : ℕ) (h : a = 5 * (7 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (8 * (3 + 5 * x)) (24 * (3 + 5 * x)) (4 * (3 + 5 * x)) (by positivity) (by ring)
theorem case12 (a x : ℕ) (h : a = 5 * (8 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (3 * (3 + 4 * x) * (11 + 16 * x)) (3 * (11 + 16 * x) * (41 + 60 * x)) (3 * (3 + 4 * x)) (by positivity) (by ring)
theorem case13 (a x : ℕ) (h : a = 5 * (9 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (46 + 60 * x) (23 + 30 * x) (23 + 30 * x) (by positivity) (by ring)
theorem case14 (a x : ℕ) (h : a = 5 * (10 + 12 * x) + 1) : E a := by
  subst h
  exact go _ ((11 + 12 * x) * (13 + 15 * x)) (3 * (11 + 12 * x) * (13 + 15 * x) * (17 + 20 * x)) (11 + 12 * x) (by positivity) (by ring)
theorem case15 (a x : ℕ) (h : a = 5 * (11 + 12 * x) + 1) : E a := by
  subst h
  exact go _ (56 + 60 * x) (28 + 30 * x) (28 + 30 * x) (by positivity) (by ring)
theorem case16 (a x : ℕ) (h : a = 5 * (12 * (7 * x + 1)) + 1) : E a := by
  subst h
  exact go _ (84 * x + 14) (7 * (48 * x + 7) * (420 * x + 61)) (14 * (6 * x + 1) * (48 * x + 7)) (by positivity) (by ring)
theorem case17 (a x : ℕ) (h : a = 5 * (12 * (7 * x + 2)) + 1) : E a := by
  subst h
  exact go _ (2 * (3 * x + 1) * (420 * x + 121)) (6 * (3 * x + 1) * (28 * x + 9) * (420 * x + 121)) (3 * (28 * x + 9)) (by positivity) (by ring)
theorem case18 (a x : ℕ) (h : a = 5 * (12 * (7 * x + 3)) + 1) : E a := by
  subst h
  exact go _ (84 * x + 39) (3 * (28 * x + 13) * (30 * x + 13) * (420 * x + 181)) (3 * (28 * x + 13) * (30 * x + 13)) (by positivity) (by ring)
theorem case19 (a x : ℕ) (h : a = 5 * (12 * (7 * x + 4)) + 1) : E a := by
  subst h
  exact go _ (8820 * x ^ 2 + 10353 * x + 3038) ((12 * x + 7) * (105 * x + 62) * (420 * x + 241)) (84 * x + 49) (by positivity) (by ring)
theorem case20 (a x : ℕ) (h : a = 5 * (12 * (7 * x + 5)) + 1) : E a := by
  subst h
  exact go _ (2520 * x ^ 2 + 3714 * x + 1368) (14 * (4 * x + 3) * (60 * x + 43) * (105 * x + 76)) (84 * x + 63) (by positivity) (by ring)
theorem case21 (a x : ℕ) (h : a = 5 * (12 * (7 * x + 6)) + 1) : E a := by
  subst h
  exact go _ (2520 * x ^ 2 + 4434 * x + 1950) (2 * (15 * x + 13) * (28 * x + 25) * (420 * x + 361)) (84 * x + 75) (by positivity) (by ring)
theorem case22 (a x : ℕ) (h : a = 5 * (84 * (3 * x + 1)) + 1) : E a := by
  subst h
  exact go _ ((126 * x + 43) * (140 * x + 47) * (1260 * x + 421)) (35280 * x ^ 2 + 23884 * x + 4042) (252 * x + 86) (by positivity) (by ring)
theorem case23 (a x : ℕ) (h : a = 5 * (84 * (3 * x + 2)) + 1) : E a := by
  subst h
  exact go _ ((28 * x + 19) * (1260 * x + 841)) (2 * (28 * x + 19) * (126 * x + 85) * (1260 * x + 841)) (252 * x + 170) (by positivity) (by ring)

theorem main_proof : ∀ a : ℕ, 2 ≤ a → ¬ (a % 5 = 1 ∧ a / 5 % 252 = 0) → E a := by
  intro a ha hex
  rcases (by omega : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4) with
    h | h | h | h | h
  · exact case0 a (a / 5 - 1) (by omega)
  · rcases (by omega : a / 5 % 12 = 0 ∨ a / 5 % 12 = 1 ∨ a / 5 % 12 = 2 ∨ a / 5 % 12 = 3 ∨ a / 5 % 12 = 4 ∨ a / 5 % 12 = 5 ∨ a / 5 % 12 = 6 ∨ a / 5 % 12 = 7 ∨ a / 5 % 12 = 8 ∨ a / 5 % 12 = 9 ∨ a / 5 % 12 = 10 ∨ a / 5 % 12 = 11) with
      h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · rcases (by omega : a / 5 / 12 % 7 = 0 ∨ a / 5 / 12 % 7 = 1 ∨ a / 5 / 12 % 7 = 2 ∨ a / 5 / 12 % 7 = 3 ∨ a / 5 / 12 % 7 = 4 ∨ a / 5 / 12 % 7 = 5 ∨ a / 5 / 12 % 7 = 6) with
        g0 | g1 | g2 | g3 | g4 | g5 | g6
      · rcases (by omega : a / 5 / 84 % 3 = 0 ∨ a / 5 / 84 % 3 = 1 ∨ a / 5 / 84 % 3 = 2) with
          f | f | f
        · exfalso; omega
        · exact case22 a (a / 5 / 84 / 3) (by omega)
        · exact case23 a (a / 5 / 84 / 3) (by omega)
      · exact case16 a (a / 5 / 12 / 7) (by omega)
      · exact case17 a (a / 5 / 12 / 7) (by omega)
      · exact case18 a (a / 5 / 12 / 7) (by omega)
      · exact case19 a (a / 5 / 12 / 7) (by omega)
      · exact case20 a (a / 5 / 12 / 7) (by omega)
      · exact case21 a (a / 5 / 12 / 7) (by omega)
    · exact case5 a (a / 5 / 12) (by omega)
    · exact case6 a (a / 5 / 12) (by omega)
    · exact case7 a (a / 5 / 12) (by omega)
    · exact case8 a (a / 5 / 12) (by omega)
    · exact case9 a (a / 5 / 12) (by omega)
    · exact case10 a (a / 5 / 12) (by omega)
    · exact case11 a (a / 5 / 12) (by omega)
    · exact case12 a (a / 5 / 12) (by omega)
    · exact case13 a (a / 5 / 12) (by omega)
    · exact case14 a (a / 5 / 12) (by omega)
    · exact case15 a (a / 5 / 12) (by omega)
  · rcases (by omega : a / 5 % 2 = 0 ∨ a / 5 % 2 = 1) with e | e
    · exact case1 a (a / 5 / 2) (by omega)
    · exact case2 a (a / 5 / 2) (by omega)
  · exact case3 a (a / 5) (by omega)
  · exact case4 a (a / 5) (by omega)

end OMA.Proof_arxiv_2508_07367

open OMA.Proof_arxiv_2508_07367 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_07367.main := main_proof
