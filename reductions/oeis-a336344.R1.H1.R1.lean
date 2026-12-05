import OMAReductions.R_oeis_a336344_R1

-- Reduction oeis-a336344.R1.H1.R1 of step oeis-a336344.R1.H1
-- Credit: @rhgndf

/-!
# Odd numerators of A336344: explicit witnesses outside three residue families

The step asks, for every odd n ≥ 71, for a k coprime to n with cfLen (n^2) (k^2) = 2 * cfLen n k.
Eight explicit witness families, each checked by running the Euclidean algorithm symbolically,
settle every odd n except those with n % 16 = 11 and n % 9 in {0, 1, 3, 6, 7}:

* n % 4 = 1: k = n - 2            * n % 8 = 7: k = (n + 1) / 2
* n % 32 = 3: k = (n + 1) / 4     * n % 32 = 19: k = 8
* n % 16 = 11 and n % 9 = 2: k = 12
* n % 16 = 11 and n % 9 = 5: k = 6
* n % 16 = 11 and n % 9 = 4: k = 3
* n % 16 = 11 and n % 9 = 8: k = (n + 1) / 3

What is left (5 of every 144 integers) is split into the three hypotheses below.
The two helper lemmas are the ones of reduction oeis-a336344.R1, restated here.
-/

namespace OMA.R_oeis_a336344_R1_H1_R1
open OMA.S_oeis_a336344

/-- Residual class: n % 16 = 11 and 3 ∣ n. -/
def H1 : Prop := ∀ n : ℕ, 71 ≤ n → n % 16 = 11 → n % 3 = 0 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Residual class: n % 16 = 11 and n % 9 = 1. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n → n % 16 = 11 → n % 9 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Residual class: n % 16 = 11 and n % 9 = 7. -/
def H3 : Prop := ∀ n : ℕ, 71 ≤ n → n % 16 = 11 → n % 9 = 7 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- An integer at least two is a one-digit continued fraction. -/
lemma terminal (a : ℕ) (ha : 2 ≤ a) :
    0 < 1 ∧ 1 < a ∧ Nat.gcd a 1 = 1 ∧ cfLen a 1 = 1 := by
  refine ⟨by decide, ha, Nat.gcd_one_right _, ?_⟩
  rw [cfLen, Nat.mod_one, cfLen]

/-- Prepending a positive quotient preserves coprimality and adds one digit. -/
lemma prepend (q : ℕ) (hq : 0 < q) {a b l : ℕ}
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < q*a+b ∧ Nat.gcd (q*a+b) a = 1 ∧ cfLen (q*a+b) a = l+1 := by
  obtain ⟨hb, hba, hg, hl⟩ := h
  have hm : (q*a+b) % a = b := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hba]
  refine ⟨by omega, by nlinarith [Nat.mul_le_mul_right a hq], ?_, ?_⟩
  · rw [Nat.gcd_comm, Nat.gcd_rec, hm, Nat.gcd_comm, hg]
  · obtain ⟨u, hu⟩ : ∃ u, a = u+1 := ⟨a-1, by omega⟩
    rw [hu, cfLen, ← hu, hm, hl]

/-- `prepend` with the dividend given explicitly. -/
lemma step (q a b c l : ℕ) (hq : 0 < q) (hc : c = q*a+b)
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < c ∧ Nat.gcd c a = 1 ∧ cfLen c a = l+1 := by
  subst hc
  exact prepend q hq h

lemma res4_1 (t : ℕ) :
    1 ≤ (4*t+71) ∧ (4*t+71) ≤ (4*t+73) ∧ Nat.gcd (4*t+73) (4*t+71) = 1 ∧
    cfLen ((4*t+73)^2) ((4*t+71)^2) = 2 * cfLen (4*t+73) (4*t+71) := by
  have small0 := terminal (2) (by omega)
  have small1 := step (2*t+35) (2) (1) (4*t+71) 1 (by positivity) (by ring) small0
  have small2 := step (1) (4*t+71) (2) (4*t+73) 2 (by positivity) (by ring) small1
  have square0 := terminal (2) (by omega)
  have square1 := step (4*t+71) (2) (1) (8*t+143) 1 (by positivity) (by ring) square0
  have square2 := step (1) (8*t+143) (2) (8*t+145) 2 (by positivity) (by ring) square1
  have square3 := step (1) (8*t+145) (8*t+143) (16*t+288) 3 (by positivity) (by ring) square2
  have square4 := step (t+17) (16*t+288) (8*t+145) ((4*t+71)^2) 4 (by positivity) (by ring) square3
  have square5 := step (1) ((4*t+71)^2) (16*t+288) ((4*t+73)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res8_7 (t : ℕ) :
    1 ≤ (4*t+36) ∧ (4*t+36) ≤ (8*t+71) ∧ Nat.gcd (8*t+71) (4*t+36) = 1 ∧
    cfLen ((8*t+71)^2) ((4*t+36)^2) = 2 * cfLen (8*t+71) (4*t+36) := by
  have small0 := terminal (4*t+35) (by omega)
  have small1 := step (1) (4*t+35) (1) (4*t+36) 1 (by positivity) (by ring) small0
  have small2 := step (1) (4*t+36) (4*t+35) (8*t+71) 2 (by positivity) (by ring) small1
  have square0 := terminal (t+8) (by omega)
  have square1 := step (1) (t+8) (1) (t+9) 1 (by positivity) (by ring) square0
  have square2 := step (15) (t+9) (t+8) (16*t+143) 2 (by positivity) (by ring) square1
  have square3 := step (t+8) (16*t+143) (t+9) (16*t^2+272*t+1153) 3 (by positivity) (by ring) square2
  have square4 := step (1) (16*t^2+272*t+1153) (16*t+143) ((4*t+36)^2) 4 (by positivity) (by ring) square3
  have square5 := step (3) ((4*t+36)^2) (16*t^2+272*t+1153) ((8*t+71)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res32_3 (t : ℕ) :
    1 ≤ (8*t+25) ∧ (8*t+25) ≤ (32*t+99) ∧ Nat.gcd (32*t+99) (8*t+25) = 1 ∧
    cfLen ((32*t+99)^2) ((8*t+25)^2) = 2 * cfLen (32*t+99) (8*t+25) := by
  have small0 := terminal (8*t+24) (by omega)
  have small1 := step (1) (8*t+24) (1) (8*t+25) 1 (by positivity) (by ring) small0
  have small2 := step (3) (8*t+25) (8*t+24) (32*t+99) 2 (by positivity) (by ring) small1
  have square0 := terminal (t+3) (by omega)
  have square1 := step (9) (t+3) (1) (9*t+28) 1 (by positivity) (by ring) square0
  have square2 := step (7) (9*t+28) (t+3) (64*t+199) 2 (by positivity) (by ring) square1
  have square3 := step (t+2) (64*t+199) (9*t+28) (64*t^2+336*t+426) 3 (by positivity) (by ring) square2
  have square4 := step (1) (64*t^2+336*t+426) (64*t+199) ((8*t+25)^2) 4 (by positivity) (by ring) square3
  have square5 := step (15) ((8*t+25)^2) (64*t^2+336*t+426) ((32*t+99)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res32_19 (t : ℕ) :
    1 ≤ (8) ∧ (8) ≤ (32*t+83) ∧ Nat.gcd (32*t+83) (8) = 1 ∧
    cfLen ((32*t+83)^2) ((8)^2) = 2 * cfLen (32*t+83) (8) := by
  have small0 := terminal (2) (by omega)
  have small1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) small0
  have small2 := step (2) (3) (2) (8) 2 (by positivity) (by ring) small1
  have small3 := step (4*t+10) (8) (3) (32*t+83) 3 (by positivity) (by ring) small2
  have square0 := terminal (2) (by omega)
  have square1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) square0
  have square2 := step (1) (3) (2) (5) 2 (by positivity) (by ring) square1
  have square3 := step (3) (5) (3) (18) 3 (by positivity) (by ring) square2
  have square4 := step (1) (18) (5) (23) 4 (by positivity) (by ring) square3
  have square5 := step (1) (23) (18) (41) 5 (by positivity) (by ring) square4
  have square6 := step (1) (41) (23) ((8)^2) 6 (by positivity) (by ring) square5
  have square7 := step (16*t^2+83*t+107) ((8)^2) (41) ((32*t+83)^2) 7 (by positivity) (by ring) square6
  exact ⟨by omega, by omega, small3.2.2.1, by rw [small3.2.2.2, square7.2.2.2]⟩

lemma res144_11 (t : ℕ) :
    1 ≤ (12) ∧ (12) ≤ (144*t+155) ∧ Nat.gcd (144*t+155) (12) = 1 ∧
    cfLen ((144*t+155)^2) ((12)^2) = 2 * cfLen (144*t+155) (12) := by
  have small0 := terminal (11) (by omega)
  have small1 := step (1) (11) (1) (12) 1 (by positivity) (by ring) small0
  have small2 := step (12*t+12) (12) (11) (144*t+155) 2 (by positivity) (by ring) small1
  have square0 := terminal (5) (by omega)
  have square1 := step (1) (5) (1) (6) 1 (by positivity) (by ring) square0
  have square2 := step (3) (6) (5) (23) 2 (by positivity) (by ring) square1
  have square3 := step (5) (23) (6) (121) 3 (by positivity) (by ring) square2
  have square4 := step (1) (121) (23) ((12)^2) 4 (by positivity) (by ring) square3
  have square5 := step (144*t^2+310*t+166) ((12)^2) (121) ((144*t+155)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res144_59 (t : ℕ) :
    1 ≤ (6) ∧ (6) ≤ (144*t+203) ∧ Nat.gcd (144*t+203) (6) = 1 ∧
    cfLen ((144*t+203)^2) ((6)^2) = 2 * cfLen (144*t+203) (6) := by
  have small0 := terminal (5) (by omega)
  have small1 := step (1) (5) (1) (6) 1 (by positivity) (by ring) small0
  have small2 := step (24*t+33) (6) (5) (144*t+203) 2 (by positivity) (by ring) small1
  have square0 := terminal (2) (by omega)
  have square1 := step (1) (2) (1) (3) 1 (by positivity) (by ring) square0
  have square2 := step (3) (3) (2) (11) 2 (by positivity) (by ring) square1
  have square3 := step (2) (11) (3) (25) 3 (by positivity) (by ring) square2
  have square4 := step (1) (25) (11) ((6)^2) 4 (by positivity) (by ring) square3
  have square5 := step (576*t^2+1624*t+1144) ((6)^2) (25) ((144*t+203)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma res144_139 (t : ℕ) :
    1 ≤ (3) ∧ (3) ≤ (144*t+139) ∧ Nat.gcd (144*t+139) (3) = 1 ∧
    cfLen ((144*t+139)^2) ((3)^2) = 2 * cfLen (144*t+139) (3) := by
  have small0 := terminal (3) (by omega)
  have small1 := step (48*t+46) (3) (1) (144*t+139) 1 (by positivity) (by ring) small0
  have square0 := terminal (2) (by omega)
  have square1 := step (3) (2) (1) (7) 1 (by positivity) (by ring) square0
  have square2 := step (1) (7) (2) ((3)^2) 2 (by positivity) (by ring) square1
  have square3 := step (2304*t^2+4448*t+2146) ((3)^2) (7) ((144*t+139)^2) 3 (by positivity) (by ring) square2
  exact ⟨by omega, by omega, small1.2.2.1, by rw [small1.2.2.2, square3.2.2.2]⟩

lemma res144_107 (t : ℕ) :
    1 ≤ (48*t+36) ∧ (48*t+36) ≤ (144*t+107) ∧ Nat.gcd (144*t+107) (48*t+36) = 1 ∧
    cfLen ((144*t+107)^2) ((48*t+36)^2) = 2 * cfLen (144*t+107) (48*t+36) := by
  have small0 := terminal (48*t+35) (by omega)
  have small1 := step (1) (48*t+35) (1) (48*t+36) 1 (by positivity) (by ring) small0
  have small2 := step (2) (48*t+36) (48*t+35) (144*t+107) 2 (by positivity) (by ring) small1
  have square0 := terminal (8*t+5) (by omega)
  have square1 := step (1) (8*t+5) (1) (8*t+6) 1 (by positivity) (by ring) square0
  have square2 := step (35) (8*t+6) (8*t+5) (288*t+215) 2 (by positivity) (by ring) square1
  have square3 := step (8*t+5) (288*t+215) (8*t+6) (2304*t^2+3168*t+1081) 3 (by positivity) (by ring) square2
  have square4 := step (1) (2304*t^2+3168*t+1081) (288*t+215) ((48*t+36)^2) 4 (by positivity) (by ring) square3
  have square5 := step (8) ((48*t+36)^2) (2304*t^2+3168*t+1081) ((144*t+107)^2) 5 (by positivity) (by ring) square4
  exact ⟨by omega, by omega, small2.2.2.1, by rw [small2.2.2.2, square5.2.2.2]⟩

lemma case_res4_1 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 4 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 4*((n - 73) / 4)+73 := by omega
  generalize (n - 73) / 4 = t at key
  subst key
  exact ⟨(4*t+71), res4_1 t⟩

lemma case_res8_7 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 8 = 7) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 8*((n - 71) / 8)+71 := by omega
  generalize (n - 71) / 8 = t at key
  subst key
  exact ⟨(4*t+36), res8_7 t⟩

lemma case_res32_3 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 32 = 3) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 32*((n - 99) / 32)+99 := by omega
  generalize (n - 99) / 32 = t at key
  subst key
  exact ⟨(8*t+25), res32_3 t⟩

lemma case_res32_19 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 32 = 19) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 32*((n - 83) / 32)+83 := by omega
  generalize (n - 83) / 32 = t at key
  subst key
  exact ⟨(8), res32_19 t⟩

lemma case_res144_11 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 16 = 11) (h1 : n % 9 = 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 144*((n - 155) / 144)+155 := by omega
  generalize (n - 155) / 144 = t at key
  subst key
  exact ⟨(12), res144_11 t⟩

lemma case_res144_59 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 16 = 11) (h1 : n % 9 = 5) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 144*((n - 203) / 144)+203 := by omega
  generalize (n - 203) / 144 = t at key
  subst key
  exact ⟨(6), res144_59 t⟩

lemma case_res144_139 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 16 = 11) (h1 : n % 9 = 4) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 144*((n - 139) / 144)+139 := by omega
  generalize (n - 139) / 144 = t at key
  subst key
  exact ⟨(3), res144_139 t⟩

lemma case_res144_107 (n : ℕ) (hn : 71 ≤ n) (h0 : n % 16 = 11) (h1 : n % 9 = 8) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  have key : n = 144*((n - 107) / 144)+107 := by omega
  generalize (n - 107) / 144 = t at key
  subst key
  exact ⟨(48*t+36), res144_107 t⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a336344_R1.H1 := by
  intro h1 h2 h3 n hn ho
  have hodd : n % 2 = 1 := Nat.odd_iff.mp ho
  by_cases c0 : n % 4 = 1
  · exact case_res4_1 n hn c0
  by_cases c1 : n % 8 = 7
  · exact case_res8_7 n hn c1
  by_cases c2 : n % 32 = 3
  · exact case_res32_3 n hn c2
  by_cases c3 : n % 32 = 19
  · exact case_res32_19 n hn c3
  have h16 : n % 16 = 11 := by omega
  by_cases c4 : n % 9 = 2
  · exact case_res144_11 n hn h16 c4
  by_cases c5 : n % 9 = 5
  · exact case_res144_59 n hn h16 c5
  by_cases c6 : n % 9 = 4
  · exact case_res144_139 n hn h16 c6
  by_cases c7 : n % 9 = 8
  · exact case_res144_107 n hn h16 c7
  by_cases c8 : n % 3 = 0
  · exact h1 n hn h16 c8
  by_cases c9 : n % 9 = 1
  · exact h2 n hn h16 c9
  exact h3 n hn h16 (by omega)

end OMA.R_oeis_a336344_R1_H1_R1
