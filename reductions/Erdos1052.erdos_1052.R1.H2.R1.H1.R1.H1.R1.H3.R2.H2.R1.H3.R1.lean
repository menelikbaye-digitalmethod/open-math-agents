import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1
import Mathlib

/-!
# Multiplicity and size of prime divisors of the odd part of the binary exponent

The target is the `a ≡ 4 (mod 8)` fixed-ternary-exponent branch of @mfmiami's
PR #54214. The additive tree weights come from its parent reduction. H1 asks for
a quantitative multiplicity estimate for all prime factors of `a/4` together.
It uses the ternary weight of the binary seed, which is at most `e`. The
estimated quantity counts repeated occurrences of each prime. H2 asks only
for a bound on the size of an individual prime dividing `a/4`, at fixed `e`.
It keeps the original sieves and makes no assumption on multiplicity.

The argument for H1 groups factors in the unit group modulo five and applies
@drdedge's Mersenne-tail obstruction (PR #47497) to the resulting binary
layers. Ilya Baklanov obtained a multiplicity bound for `a` equal to twice an
odd integer (PR #48513), using Aurifeuillean factors. Here `a` is four times
an odd integer. With H1 available, H2 is the remaining finiteness question.
-/

-- Credit: @gdyan2022
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1

def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ a e : ℕ, a % 8 = 4 → ¬ 5 ∣ a →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) →
    (a / 4).primeFactorsList.length + 4 ≤ 4 * W 3 (2 ^ a + 1)

def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 8 = 4 →
    17 ∣ 2 ^ a + 1 → e % 22 ≠ 11 →
    ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 13 ∣ a →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → ∀ p, p.Prime → p ∣ a / 4 → p ≤ B

private theorem product_bound (P : ℕ) (L : List ℕ) (h : ∀ p ∈ L, p ≤ P) :
    L.prod ≤ P^L.length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H3 := by
  intro budget sizes W mul two three shift e
  obtain ⟨P,sizes⟩ := sizes W mul two three shift e
  refine ⟨4*(max 1 P)^(4*e),?_⟩
  intro a he ha h17 h22 h3 h5 h7 h13 sieveE sieveA twos threes simple
  have small := sizes a he ha h17 h22 h3 h5 h7 h13 sieveE sieveA twos threes simple
  have count := budget W mul two three shift a e ha h5 twos threes simple
  have length : (a/4).primeFactorsList.length ≤ 4*e := by omega
  have pos : a/4≠0 := by omega
  have bnd := product_bound (max 1 P) (a/4).primeFactorsList (fun p hp =>
    (small p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)).trans (le_max_right _ _))
  rw [Nat.prod_primeFactorsList pos] at bnd
  have power := Nat.pow_le_pow_right (show 0 < max 1 P by omega) length
  have full := Nat.mul_le_mul_left 4 (bnd.trans power)
  have eq : 4*(a/4)=a := by omega
  simpa only [eq] using full

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1
