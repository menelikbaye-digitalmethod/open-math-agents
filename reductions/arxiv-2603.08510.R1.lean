import OMAStatements.S_arxiv_2603_08510
import Mathlib

/-!
# Reduction of arxiv-2603.08510: explicit CRT residue-class reduction and 4-way split

Reduces the `jacobiSym` conditions in `OMA.S_arxiv_2603_08510.main` to explicit modular
residue classes (`n % 56 ∈ {11, 43, 51}`, `n % 88 ∈ {19, 35, 43, 51, 83}`, and
`n % 104 ∈ {29, 53, 61, 69, 77, 101}`) via `jacobiSym` and `legendreSym`,
and splits the 4 overpartition congruences (`mod 7, 19, 17, 23`) into `H1..H4`.
-/

namespace OMA.R_arxiv_2603_08510_R1

open OMA.S_arxiv_2603_08510

private lemma jacobiSym_eq_legendreSym (p : ℕ) [Fact p.Prime] (a : ℤ) :
    jacobiSym a p = legendreSym p a := by
  simp [jacobiSym, Nat.primeFactorsList_prime (Fact.out : p.Prime)]

private lemma isSquare_of_jacobiSym_eq_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    (h : jacobiSym (n : ℤ) p = 1) : ((n : ℤ) : ZMod p) ≠ 0 ∧ IsSquare ((n : ℤ) : ZMod p) := by
  rw [jacobiSym_eq_legendreSym] at h
  have hne : ((n : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hl0 : legendreSym p (n : ℤ) = 0 := by simp [legendreSym, quadraticCharFun]; intro hne; exact absurd (by simpa using h0) hne
    omega
  exact ⟨hne, (legendreSym.eq_one_iff p hne).mp h⟩

private lemma not_isSquare_of_jacobiSym_eq_neg_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    (h : jacobiSym (n : ℤ) p = -1) : ¬ IsSquare ((n : ℤ) : ZMod p) := by
  rw [jacobiSym_eq_legendreSym] at h
  exact (legendreSym.eq_neg_one_iff p).mp h

private lemma dec_zmod7 : ∀ r < 7, (((r : ℕ) : ZMod 7) ≠ 0 ∧ IsSquare ((r : ℕ) : ZMod 7)) →
    r ∈ ({1, 2, 4} : Finset ℕ) := by decide

private lemma dec_zmod11 : ∀ r < 11, ¬ IsSquare ((r : ℕ) : ZMod 11) →
    r ∈ ({2, 6, 7, 8, 10} : Finset ℕ) := by decide

private lemma dec_zmod13 : ∀ r < 13, (((r : ℕ) : ZMod 13) ≠ 0 ∧ IsSquare ((r : ℕ) : ZMod 13)) →
    r ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ) := by decide

private lemma mod56_of_mod8_jacobi7 {n : ℕ} (h8 : n % 8 = 3) (hj : jacobiSym n 7 = 1) :
    n % 56 ∈ ({11, 43, 51} : Finset ℕ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsq := isSquare_of_jacobiSym_eq_one (p := 7) hj
  have h7 : ((n % 7 : ℕ) : ZMod 7) ≠ 0 ∧ IsSquare ((n % 7 : ℕ) : ZMod 7) := by
    simpa [ZMod.natCast_mod] using hsq
  have hn7 : n % 7 ∈ ({1, 2, 4} : Finset ℕ) := dec_zmod7 (n % 7) (Nat.mod_lt n (by omega)) h7
  have h56 : n % 56 < 56 := Nat.mod_lt n (by omega)
  have h8' : (n % 56) % 8 = 3 := by omega
  have h7' : (n % 56) % 7 ∈ ({1, 2, 4} : Finset ℕ) := by
    have : (n % 56) % 7 = n % 7 := by omega
    rwa [this]
  have hdec2 : ∀ m < 56, m % 8 = 3 → m % 7 ∈ ({1, 2, 4} : Finset ℕ) →
      m ∈ ({11, 43, 51} : Finset ℕ) := by decide
  exact hdec2 (n % 56) h56 h8' h7'

private lemma mod88_of_mod8_jacobi11 {n : ℕ} (h8 : n % 8 = 3) (hj : jacobiSym n 11 = -1) :
    n % 88 ∈ ({19, 35, 43, 51, 83} : Finset ℕ) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hnsq := not_isSquare_of_jacobiSym_eq_neg_one (p := 11) hj
  have h11 : ¬ IsSquare ((n % 11 : ℕ) : ZMod 11) := by
    simpa [ZMod.natCast_mod] using hnsq
  have hn11 : n % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℕ) := dec_zmod11 (n % 11) (Nat.mod_lt n (by omega)) h11
  have h88 : n % 88 < 88 := Nat.mod_lt n (by omega)
  have h8' : (n % 88) % 8 = 3 := by omega
  have h11' : (n % 88) % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℕ) := by
    have : (n % 88) % 11 = n % 11 := by omega
    rwa [this]
  have hdec2 : ∀ m < 88, m % 8 = 3 → m % 11 ∈ ({2, 6, 7, 8, 10} : Finset ℕ) →
      m ∈ ({19, 35, 43, 51, 83} : Finset ℕ) := by decide
  exact hdec2 (n % 88) h88 h8' h11'

private lemma mod104_of_mod8_jacobi13 {n : ℕ} (h8 : n % 8 = 5) (hj : jacobiSym n 13 = 1) :
    n % 104 ∈ ({29, 53, 61, 69, 77, 101} : Finset ℕ) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hsq := isSquare_of_jacobiSym_eq_one (p := 13) hj
  have h13 : ((n % 13 : ℕ) : ZMod 13) ≠ 0 ∧ IsSquare ((n % 13 : ℕ) : ZMod 13) := by
    simpa [ZMod.natCast_mod] using hsq
  have hn13 : n % 13 ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ) := dec_zmod13 (n % 13) (Nat.mod_lt n (by omega)) h13
  have h104 : n % 104 < 104 := Nat.mod_lt n (by omega)
  have h8' : (n % 104) % 8 = 5 := by omega
  have h13' : (n % 104) % 13 ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ) := by
    have : (n % 104) % 13 = n % 13 := by omega
    rwa [this]
  have hdec2 : ∀ m < 104, m % 8 = 5 → m % 13 ∈ ({1, 3, 4, 9, 10, 12} : Finset ℕ) →
      m ∈ ({29, 53, 61, 69, 77, 101} : Finset ℕ) := by decide
  exact hdec2 (n % 104) h104 h8' h13'

def H1 : Prop :=
  ∀ n : ℕ, n % 56 ∈ ({11, 43, 51} : Finset ℕ) → 7 ∣ overpartitionCount (2 ^ 4 * n)

def H2 : Prop :=
  ∀ n : ℕ, n % 8 = 3 → jacobiSym n 17 = -1 → jacobiSym n 19 = 1 →
    19 ∣ overpartitionCount (17 ^ 2 * 4 * n)

def H3 : Prop :=
  ∀ n : ℕ, n % 88 ∈ ({19, 35, 43, 51, 83} : Finset ℕ) →
    17 ∣ overpartitionCount (17 * 11 ^ 2 * n)

def H4 : Prop :=
  ∀ n : ℕ, n % 104 ∈ ({29, 53, 61, 69, 77, 101} : Finset ℕ) →
    23 ∣ overpartitionCount (23 * 13 ^ 2 * n)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2603_08510.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n h8 hj
    exact h1 n (mod56_of_mod8_jacobi7 h8 hj)
  · exact h2
  · intro n h8 hj
    exact h3 n (mod88_of_mod8_jacobi11 h8 hj)
  · intro n h8 hj
    exact h4 n (mod104_of_mod8_jacobi13 h8 hj)

end OMA.R_arxiv_2603_08510_R1
