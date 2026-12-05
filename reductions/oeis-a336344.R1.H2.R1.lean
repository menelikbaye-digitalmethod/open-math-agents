import OMAReductions.R_oeis_a336344_R1

/-!
# A336344, numerators n ≡ 2 (mod 4): explicit witnesses for n ≡ 14, 22 (mod 32)

Step `H2` of `oeis-a336344.R1`: every `n ≥ 71` with `n ≡ 2 (mod 4)` has some `k ≤ n` coprime to
`n` with `cfLen (n^2) (k^2) = 2 * cfLen n k`.

Here `k` must be odd. Explicit affine witnesses settle two of the eight classes modulo 32
(continued fractions built with the parent's `terminal` / `prepend` lemmas, so each family holds
for every `t`):
- `n = 32t+78`: `k = 16t+37`, `n/k = [2; 4t+9, 4]`, `n²/k² = [4; t+2, 3, 1, 16t+37, 4]`.
- `n = 32t+86`: `k = 16t+41`, `n/k = [2; 4t+10, 4]`, `n²/k² = [4; t+2, 1, 1, 64t+167, 2]`.
The hypotheses are the remaining classes: `n ≡ 2 (mod 8)` and `n ≡ 6, 30 (mod 32)`.

Source: https://oeis.org/A336344
-/

-- Credit: @muhuuh

namespace OMA.R_oeis_a336344_R1_H2_R1
open OMA.S_oeis_a336344
open OMA.R_oeis_a336344_R1 (terminal prepend)

/-- Numerators congruent to 2 modulo 8. -/
def H1 : Prop := ∀ n : ℕ, 71 ≤ n → n % 8 = 2 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Numerators congruent to 6 or 30 modulo 32. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n → (n % 32 = 6 ∨ n % 32 = 30) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
    Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

lemma even14 (t : ℕ) :
    1 ≤ (16*t+37) ∧ (16*t+37) ≤ (32*t+78) ∧ Nat.gcd (32*t+78) (16*t+37) = 1 ∧
    cfLen ((32*t+78)^2) ((16*t+37)^2) = 2 * cfLen (32*t+78) (16*t+37) := by
  have small0 := terminal (4) (by omega)
  have small1 := prepend (9+4*t) (by omega) small0
  have small2 := prepend (2) (by omega) small1
  have small : cfLen (32*t+78) (16*t+37) = 3 := by
    convert small2.2.2.2 using 1
    congr 1 <;> ring
  have square0 := terminal (4) (by omega)
  have square1 := prepend (37+16*t) (by omega) square0
  have square2 := prepend (1) (by omega) square1
  have square3 := prepend (3) (by omega) square2
  have square4 := prepend (2+1*t) (by omega) square3
  have square5 := prepend (4) (by omega) square4
  have square : cfLen ((32*t+78)^2) ((16*t+37)^2) = 6 := by
    convert square5.2.2.2 using 1
    congr 1 <;> ring
  have coprime : Nat.gcd (32*t+78) (16*t+37) = 1 := by
    convert small2.2.2.1 using 1
    congr 1 <;> ring
  exact ⟨by omega, by omega, coprime, by rw [small, square]⟩

lemma even22 (t : ℕ) :
    1 ≤ (16*t+41) ∧ (16*t+41) ≤ (32*t+86) ∧ Nat.gcd (32*t+86) (16*t+41) = 1 ∧
    cfLen ((32*t+86)^2) ((16*t+41)^2) = 2 * cfLen (32*t+86) (16*t+41) := by
  have small0 := terminal (4) (by omega)
  have small1 := prepend (10+4*t) (by omega) small0
  have small2 := prepend (2) (by omega) small1
  have small : cfLen (32*t+86) (16*t+41) = 3 := by
    convert small2.2.2.2 using 1
    congr 1 <;> ring
  have square0 := terminal (2) (by omega)
  have square1 := prepend (167+64*t) (by omega) square0
  have square2 := prepend (1) (by omega) square1
  have square3 := prepend (1) (by omega) square2
  have square4 := prepend (2+1*t) (by omega) square3
  have square5 := prepend (4) (by omega) square4
  have square : cfLen ((32*t+86)^2) ((16*t+41)^2) = 6 := by
    convert square5.2.2.2 using 1
    congr 1 <;> ring
  have coprime : Nat.gcd (32*t+86) (16*t+41) = 1 := by
    convert small2.2.2.1 using 1
    congr 1 <;> ring
  exact ⟨by omega, by omega, coprime, by rw [small, square]⟩
theorem main : H1 → H2 → OMA.R_oeis_a336344_R1.H2 := by
  intro h1 h2 n hn h4
  have h32 : n % 8 = 2 ∨ n % 32 = 6 ∨ n % 32 = 30 ∨ n % 32 = 14 ∨ n % 32 = 22 := by omega
  rcases h32 with h | h | h | h | h
  · exact h1 n hn h
  · exact h2 n hn (Or.inl h)
  · exact h2 n hn (Or.inr h)
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32*t+78 := ⟨(n-78)/32, by omega⟩
    exact ⟨16*t+37, even14 t⟩
  · obtain ⟨t, rfl⟩ : ∃ t, n = 32*t+86 := ⟨(n-86)/32, by omega⟩
    exact ⟨16*t+41, even22 t⟩

end OMA.R_oeis_a336344_R1_H2_R1
