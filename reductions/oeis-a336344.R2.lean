import OMAStatements.S_oeis_a336344

/-!
# Seven affine families and a direct progression for OEIS A336344

For n = 18s + 2, the witness k = 6s + 1 gives quotient chains of
lengths three and six. Seven more progressions of moduli 54 and 108
have affine witnesses. Together these eight disjoint families cover
17 residues modulo 108, including 10 of the 27 residues equal to 2 modulo 4.
The second hypothesis concerns all numerators outside these progressions.

The terminal and prepend lemmas below are from chuyeow's first reduction,
reproduced to make this reduction independent. Source: https://oeis.org/A336344.
-/
namespace OMA.R_oeis_a336344_R2
open OMA.S_oeis_a336344

/-- The seven additional affine families. -/
def H1 : Prop := ∀ n : ℕ, 71 ≤ n →
    (n % 108 = 18 ∨
    n % 54 = 26 ∨
    n % 54 = 12 ∨
    n % 54 = 36 ∨
    n % 54 = 6 ∨
    n % 108 = 30 ∨
    n % 108 = 102) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Numerators outside the eight residue families. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n → n % 18 ≠ 2 →
    ¬ (n % 108 = 18 ∨
    n % 54 = 26 ∨
    n % 54 = 12 ∨
    n % 54 = 36 ∨
    n % 54 = 6 ∨
    n % 108 = 30 ∨
    n % 108 = 102) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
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

lemma oneThirdWitness (t : ℕ) :
    1 ≤ (6*t+25) ∧ (6*t+25) ≤ (18*t+74) ∧ Nat.gcd (18*t+74) (6*t+25) = 1 ∧
    cfLen ((18*t+74) ^ 2) ((6*t+25) ^ 2) = 2 * cfLen (18*t+74) (6*t+25) := by
  have a0 := terminal (6*t+24) (by omega)
  have a1 := prepend (1) (by omega) a0
  have a2 := prepend (2) (by omega) a1
  have ha : cfLen (18*t+74) (6*t+25) = 3 := by
    convert a2.2.2.2 using 1
    congr 1 <;> ring
  have b0 := terminal (t+4) (by omega)
  have b1 := prepend (7) (by omega) b0
  have b2 := prepend (5) (by omega) b1
  have b3 := prepend (t+3) (by omega) b2
  have b4 := prepend (1) (by omega) b3
  have b5 := prepend (8) (by omega) b4
  have hb : cfLen ((18*t+74)^2) ((6*t+25)^2) = 6 := by
    convert b5.2.2.2 using 1
    congr 1 <;> ring
  have hg : Nat.gcd (18*t+74) (6*t+25) = 1 := by
    convert a2.2.2.1 using 1
    congr 1 <;> ring
  exact ⟨by omega, by omega, hg, by rw [ha, hb]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336344.main := by
  intro h1 h2 n hn
  by_cases h18 : n % 18 = 2
  · obtain ⟨t, rfl⟩ : ∃ t, n = 18*t+74 := ⟨(n-74)/18, by omega⟩
    exact ⟨6*t+25, oneThirdWitness t⟩
  by_cases hs : n % 108 = 18 ∨
    n % 54 = 26 ∨
    n % 54 = 12 ∨
    n % 54 = 36 ∨
    n % 54 = 6 ∨
    n % 108 = 30 ∨
    n % 108 = 102
  · exact h1 n hn hs
  · exact h2 n hn h18 hs

end OMA.R_oeis_a336344_R2
