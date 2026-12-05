import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-! Reduction of the branch a = v2(n) = 2 mod 4 (5 the only repeated odd prime).

Write a = 2c with c odd. If an odd d divides c then 4^d + 1 divides 2^a + 1,
so every prime p != 5 of 4^d + 1 is a simple prime of n, and every odd prime
l != 5 of p + 1 is again a simple prime of n (forced-prime rules `facts` of
adammcarter). A contradiction arises as soon as some odd l != 5 divides the
left side of the balance equation twice. This file checks such a chain for
every prime d from 7 to 97 except 11, and for d = 15, 25, 27, 33, 55, 121.
The chains for d = 3, 5, 9, 11 do not close by this rule, so the remaining
cases are: 3 | a, 5 | a, 11 | a, or a coprime to 3 * 5 * 11, each with no
divisor from the excluded list. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2
-- Credit: @survexman

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem top_dvd {a c p : ℕ} (cls : a % (4 * c) = 2 * c) (hd : p ∣ 2 ^ (2 * c) + 1) :
    p ∣ 2 ^ a + 1 := by
  have h := Nat.div_add_mod a (4 * c)
  rw [cls] at h
  generalize a / (4 * c) = t at h
  have ha : a = 2 * c * (2 * t + 1) := by rw [← h]; ring
  subst ha
  have hodd : Odd (2 * t + 1) := ⟨_, rfl⟩
  have := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 * c)) 1 hodd
  rw [one_pow, ← pow_mul] at this
  exact hd.trans this

theorem ex15 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 60 ≠ 30 := by
  intro cls
  have cls' : a % (4 * 15) = 2 * 15 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m13 : 13 ∈ P := seed 13 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m41 : 41 ∈ P := seed 41 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact absurd (unique 7 (by norm_num) (by decide) (by decide) 13 m13 41 m41 (by decide) (by decide)) (by decide)

theorem ex25 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 100 ≠ 50 := by
  intro cls
  have cls' : a % (4 * 25) = 2 * 25 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m101 : 101 ∈ P := seed 101 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m17 : 17 ∈ P := next 17 (by norm_num) (by decide) (by decide) 101 m101 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 17 m17 (by decide)

theorem ex27 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 108 ≠ 54 := by
  intro cls
  have cls' : a % (4 * 27) = 2 * 27 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m246241 : 246241 ∈ P := seed 246241 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m123121 : 123121 ∈ P := next 123121 (by norm_num) (by decide) (by decide) 246241 m246241 (by decide)
  have m61561 : 61561 ∈ P := next 61561 (by norm_num) (by decide) (by decide) 123121 m123121 (by decide)
  have m30781 : 30781 ∈ P := next 30781 (by norm_num) (by decide) (by decide) 61561 m61561 (by decide)
  have m15391 : 15391 ∈ P := next 15391 (by norm_num) (by decide) (by decide) 30781 m30781 (by decide)
  exact overlap 13 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num)) 15391 m15391 (by decide)

theorem ex33 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 132 ≠ 66 := by
  intro cls
  have cls' : a % (4 * 33) = 2 * 33 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m13 : 13 ∈ P := seed 13 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m2113 : 2113 ∈ P := seed 2113 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact absurd (unique 7 (by norm_num) (by decide) (by decide) 13 m13 2113 m2113 (by decide) (by decide)) (by decide)

theorem ex55 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 220 ≠ 110 := by
  intro cls
  have cls' : a % (4 * 55) = 2 * 55 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m41 : 41 ∈ P := seed 41 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m2113 : 2113 ∈ P := seed 2113 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact absurd (unique 7 (by norm_num) (by decide) (by decide) 41 m41 2113 m2113 (by decide) (by decide)) (by decide)

theorem ex121 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 484 ≠ 242 := by
  intro cls
  have cls' : a % (4 * 121) = 2 * 121 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m3389 : 3389 ∈ P := seed 3389 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m113 : 113 ∈ P := next 113 (by norm_num) (by decide) (by decide) 3389 m3389 (by decide)
  exact absurd (unique 3 (by norm_num) (by decide) (by decide) 3389 m3389 113 m113 (by decide) (by decide)) (by decide)

theorem ex7 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 28 ≠ 14 := by
  intro cls
  have cls' : a % (4 * 7) = 2 * 7 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m29 : 29 ∈ P := seed 29 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m113 : 113 ∈ P := seed 113 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact absurd (unique 3 (by norm_num) (by decide) (by decide) 29 m29 113 m113 (by decide) (by decide)) (by decide)

theorem ex13 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 52 ≠ 26 := by
  intro cls
  have cls' : a % (4 * 13) = 2 * 13 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m53 : 53 ∈ P := seed 53 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 53 m53 (by decide)

theorem ex17 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 68 ≠ 34 := by
  intro cls
  have cls' : a % (4 * 17) = 2 * 17 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m137 : 137 ∈ P := seed 137 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m23 : 23 ∈ P := next 23 (by norm_num) (by decide) (by decide) 137 m137 (by decide)
  exact absurd (unique 3 (by norm_num) (by decide) (by decide) 137 m137 23 m23 (by decide) (by decide)) (by decide)

theorem ex19 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 76 ≠ 38 := by
  intro cls
  have cls' : a % (4 * 19) = 2 * 19 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m457 : 457 ∈ P := seed 457 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact overlap 229 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num)) 457 m457 (by decide)

theorem ex23 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 92 ≠ 46 := by
  intro cls
  have cls' : a % (4 * 23) = 2 * 23 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m1013 : 1013 ∈ P := seed 1013 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 13 (by norm_num) (by decide) (by decide) 1013 m1013 (by decide)

theorem ex29 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 116 ≠ 58 := by
  intro cls
  have cls' : a % (4 * 29) = 2 * 29 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m107367629 : 107367629 ∈ P := seed 107367629 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m8501 : 8501 ∈ P := next 8501 (by norm_num) (by decide) (by decide) 107367629 m107367629 (by decide)
  exact absurd (unique 3 (by norm_num) (by decide) (by decide) 107367629 m107367629 8501 m8501 (by decide) (by decide)) (by decide)

theorem ex31 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 124 ≠ 62 := by
  intro cls
  have cls' : a % (4 * 31) = 2 * 31 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m5581 : 5581 ∈ P := seed 5581 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m2791 : 2791 ∈ P := next 2791 (by norm_num) (by decide) (by decide) 5581 m5581 (by decide)
  have m349 : 349 ∈ P := next 349 (by norm_num) (by decide) (by decide) 2791 m2791 (by decide)
  have m8681 : 8681 ∈ P := seed 8681 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m1447 : 1447 ∈ P := next 1447 (by norm_num) (by decide) (by decide) 8681 m8681 (by decide)
  have m181 : 181 ∈ P := next 181 (by norm_num) (by decide) (by decide) 1447 m1447 (by decide)
  exact absurd (unique 7 (by norm_num) (by decide) (by decide) 349 m349 181 m181 (by decide) (by decide)) (by decide)

theorem ex37 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 148 ≠ 74 := by
  intro cls
  have cls' : a % (4 * 37) = 2 * 37 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m593 : 593 ∈ P := seed 593 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 593 m593 (by decide)

theorem ex41 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 164 ≠ 82 := by
  intro cls
  have cls' : a % (4 * 41) = 2 * 41 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m10169 : 10169 ∈ P := seed 10169 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 10169 m10169 (by decide)

theorem ex43 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 172 ≠ 86 := by
  intro cls
  have cls' : a % (4 * 43) = 2 * 43 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m173 : 173 ∈ P := seed 173 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m29 : 29 ∈ P := next 29 (by norm_num) (by decide) (by decide) 173 m173 (by decide)
  exact absurd (unique 3 (by norm_num) (by decide) (by decide) 173 m173 29 m29 (by decide) (by decide)) (by decide)

theorem ex47 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 188 ≠ 94 := by
  intro cls
  have cls' : a % (4 * 47) = 2 * 47 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m3761 : 3761 ∈ P := seed 3761 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 3761 m3761 (by decide)

theorem ex53 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 212 ≠ 106 := by
  intro cls
  have cls' : a % (4 * 53) = 2 * 53 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m15358129 : 15358129 ∈ P := seed 15358129 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m1535813 : 1535813 ∈ P := next 1535813 (by norm_num) (by decide) (by decide) 15358129 m15358129 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 1535813 m1535813 (by decide)

theorem ex59 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 236 ≠ 118 := by
  intro cls
  have cls' : a % (4 * 59) = 2 * 59 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m1181 : 1181 ∈ P := seed 1181 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m197 : 197 ∈ P := next 197 (by norm_num) (by decide) (by decide) 1181 m1181 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 197 m197 (by decide)

theorem ex61 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 244 ≠ 122 := by
  intro cls
  have cls' : a % (4 * 61) = 2 * 61 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m1709 : 1709 ∈ P := seed 1709 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 1709 m1709 (by decide)

theorem ex67 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 268 ≠ 134 := by
  intro cls
  have cls' : a % (4 * 67) = 2 * 67 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m269 : 269 ∈ P := seed 269 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 3 (by norm_num) (by decide) (by decide) 269 m269 (by decide)

theorem ex71 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 284 ≠ 142 := by
  intro cls
  have cls' : a % (4 * 71) = 2 * 71 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m569 : 569 ∈ P := seed 569 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m148587949 : 148587949 ∈ P := seed 148587949 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m424537 : 424537 ∈ P := next 424537 (by norm_num) (by decide) (by decide) 148587949 m148587949 (by decide)
  have m37 : 37 ∈ P := next 37 (by norm_num) (by decide) (by decide) 424537 m424537 (by decide)
  exact absurd (unique 19 (by norm_num) (by decide) (by decide) 569 m569 37 m37 (by decide) (by decide)) (by decide)

theorem ex73 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 292 ≠ 146 := by
  intro cls
  have cls' : a % (4 * 73) = 2 * 73 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m293 : 293 ∈ P := seed 293 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  exact square 7 (by norm_num) (by decide) (by decide) 293 m293 (by decide)

theorem ex79 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 316 ≠ 158 := by
  intro cls
  have cls' : a % (4 * 79) = 2 * 79 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m317 : 317 ∈ P := seed 317 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m53 : 53 ∈ P := next 53 (by norm_num) (by decide) (by decide) 317 m317 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 53 m53 (by decide)

theorem ex83 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 332 ≠ 166 := by
  intro cls
  have cls' : a % (4 * 83) = 2 * 83 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m13063537 : 13063537 ∈ P := seed 13063537 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m6531769 : 6531769 ∈ P := next 6531769 (by norm_num) (by decide) (by decide) 13063537 m13063537 (by decide)
  have m4057 : 4057 ∈ P := next 4057 (by norm_num) (by decide) (by decide) 6531769 m6531769 (by decide)
  have m2029 : 2029 ∈ P := next 2029 (by norm_num) (by decide) (by decide) 4057 m4057 (by decide)
  exact absurd (unique 7 (by norm_num) (by decide) (by decide) 6531769 m6531769 2029 m2029 (by decide) (by decide)) (by decide)

theorem ex89 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 356 ≠ 178 := by
  intro cls
  have cls' : a % (4 * 89) = 2 * 89 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m1069 : 1069 ∈ P := seed 1069 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m107 : 107 ∈ P := next 107 (by norm_num) (by decide) (by decide) 1069 m1069 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 107 m107 (by decide)

theorem ex97 {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p) :
    a % 388 ≠ 194 := by
  intro cls
  have cls' : a % (4 * 97) = 2 * 97 := cls
  obtain ⟨next, seed, unique, overlap, _, square, _, _⟩ := facts hP (hK5 e) E
  have m3881 : 3881 ∈ P := seed 3881 (by norm_num) (by decide) (by decide) (top_dvd cls' (by norm_num))
  have m647 : 647 ∈ P := next 647 (by norm_num) (by decide) (by decide) 3881 m3881 (by decide)
  exact square 3 (by norm_num) (by decide) (by decide) 647 m647 (by decide)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    3 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    5 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    11 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    1024 ∣ n.factorization 5 → n.factorization 5 % 4096 ≠ 2048 →
    n.factorization 5 % 16384 ≠ 8192 → n.factorization 5 % 65536 ≠ 32768 →
    padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ), ¬ c ∣ padicValNat 2 n) →
    (¬ 3 ∣ padicValNat 2 n ∧ ¬ 5 ∣ padicValNat 2 n ∧ ¬ 11 ∣ padicValNat 2 n) →
    padicValNat 2 n ≤ A

theorem sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (h4 : padicValNat 2 n % 4 = 2) :
    ∀ c ∈ ({7, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 41, 43, 47, 53, 55, 59, 61, 67, 71, 73, 79, 83, 89, 97, 121} : Finset ℕ), ¬ c ∣ padicValNat 2 n := by
  obtain ⟨hP, _, E⟩ := setup hn hs
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rintro ⟨k, hk⟩; exact ex7 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex13 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex15 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex17 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex19 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex23 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex25 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex27 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex29 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex31 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex33 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex37 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex41 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex43 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex47 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex53 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex55 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex59 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex61 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex67 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex71 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex73 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex79 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex83 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex89 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex97 hP E (by omega)
  · rintro ⟨k, hk⟩; exact ex121 hP E (by omega)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hs h283 heven _ _ hres h1024 h4096 h16384 h65536 hmod4
  have hsv := sieve hn hs hmod4
  by_cases c3 : 3 ∣ padicValNat 2 n
  · exact (h1 n hn hs h283 heven hres h1024 h4096 h16384 h65536 hmod4 hsv c3).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  by_cases c5 : 5 ∣ padicValNat 2 n
  · exact (h2 n hn hs h283 heven hres h1024 h4096 h16384 h65536 hmod4 hsv c5).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  by_cases c11 : 11 ∣ padicValNat 2 n
  · exact (h3 n hn hs h283 heven hres h1024 h4096 h16384 h65536 hmod4 hsv c11).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h4 n hn hs h283 heven hres h1024 h4096 h16384 h65536 hmod4 hsv ⟨c3, c5, c11⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
