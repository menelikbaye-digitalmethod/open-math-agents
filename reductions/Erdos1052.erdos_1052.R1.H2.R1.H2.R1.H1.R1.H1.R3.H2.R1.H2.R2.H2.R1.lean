import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2.R2.H2.R1

In this step `137089 ∈ S` is a repeated prime of `n`, and the only primes below 152 dividing `n` are
2, 3, 5, 7, 19, 31. Write `e = n.factorization 137089`. If `e % (2 * d) = d`, then `137089 ^ d + 1` divides the
unitary factor `137089 ^ e + 1`, which divides `2 * n`, so every odd prime factor of `137089 ^ d + 1` divides `n`.
For each of the following 18 values `d ≤ 256`, a computer search found a prime below 152 outside the list that
divides `137089 ^ d + 1` (checked here by `decide`), so `e % (2 * d) ≠ d` (d: prime):
48: 97; 60: 41; 68: 137; 80: 97; 100: 41; 108: 73; 112: 97; 132: 89; 140: 41; 144: 97; 168: 113; 176: 97; 180: 41; 204: 137; 208: 97; 220: 41; 240: 97; 252: 73.

The step's hypotheses `e % 4 ≠ 2`, `4 ∣ e` give `4 ∣ e`. `H1` is the case `e % 8 = 4` (2-adic valuation of `e` exactly 2), with the new exclusions for the `d` of 2-adic valuation 2; `H2` is the case `8 ∣ e`, with the new exclusions for the `d` of 2-adic valuation above 2. Since `e % (2 * d) = d` forces the 2-adic valuations of `e` and `d` to agree, the exclusions left out of
each case hold automatically there. The two helper lemmas are adapted from `ufactor_dvd` and `pow_layer` of reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1

/-- The unitary factor of a prime of `n` divides `2 * n`. -/
theorem ufac {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzn : z ∣ n) :
    z ^ n.factorization z + 1 ∣ 2 * n := by
  have hn : n ≠ 0 := h.2.ne'
  have hmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have hd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have e : z ^ n.factorization z + 1 = 1 + z ^ n.factorization z := add_comm _ _
  rw [e]
  exact hd

/-- If `e % (2 * d) = d` then `e / d` is odd and `z ^ d + 1 ∣ z ^ e + 1`. -/
theorem layer {z e d : ℕ} (hl : e % (2 * d) = d) : z ^ d + 1 ∣ z ^ e + 1 := by
  have hdm := Nat.div_add_mod e (2 * d)
  rw [hl] at hdm
  obtain ⟨j, hj⟩ : ∃ j, 2 * d * j + d = e := ⟨_, hdm⟩
  have e2 : e = d * (2 * j + 1) := by rw [← hj]; ring
  rw [e2, pow_mul]
  simpa using (show Odd (2 * j + 1) from ⟨j, rfl⟩).nat_add_dvd_pow_add_pow (z ^ d) 1

/-- A prime below 152 outside the list that divides `137089 ^ d + 1` excludes `e % (2 * d) = d`. -/
theorem exz {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hlow : (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31))
    (hzp : Nat.Prime 137089) (hzn : 137089 ∣ n) (hc : c.Prime) (hclt : c < 152)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31)
    (hcd : c ∣ 137089 ^ d + 1) : n.factorization 137089 % (2 * d) ≠ d := by
  intro hl
  have h2n : c ∣ 2 * n := (hcd.trans (layer hl)).trans (ufac h hzp hzn)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr (by omega)
  have hcn : c ∣ n := hcop.dvd_of_dvd_mul_left h2n
  rcases hlow c hc hcn hclt with e | e | e | e | e | e <;> omega

/-- The case where the 2-adic valuation of the exponent of 137089 is exactly 2. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    (∀ d ∈ ({2, 3, 5, 7, 16, 20, 36, 44, 56} : Finset ℕ), n.factorization 137089 % (2 * d) ≠ d) →
    4 ∣ n.factorization 137089 →
    (∀ d ∈ ({60, 68, 100, 108, 132, 140, 180, 204, 220, 252} : Finset ℕ),
      n.factorization 137089 % (2 * d) ≠ d) →
    n.factorization 137089 % 8 = 4 →
    padicValNat 2 n ≤ A

/-- The case where 8 divides the exponent of 137089. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    137089 ∈ S →
    (∀ d ∈ ({2, 3, 5, 7, 16, 20, 36, 44, 56} : Finset ℕ), n.factorization 137089 % (2 * d) ≠ d) →
    4 ∣ n.factorization 137089 →
    (∀ d ∈ ({48, 80, 112, 144, 168, 176, 208, 240} : Finset ℕ),
      n.factorization 137089 % (2 * d) ≠ d) →
    8 ∣ n.factorization 137089 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
  have hzp : Nat.Prime 137089 := ((x3 137089).mp x18).1
  have hzn : 137089 ∣ n := dvd_trans (dvd_pow_self 137089 two_ne_zero) ((x3 137089).mp x18).2.2
  have s2_x19 := x19 2 (by decide)
  have h1x : ∀ d ∈ ({60, 68, 100, 108, 132, 140, 180, 204, 220, 252} : Finset ℕ), n.factorization 137089 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x15 hzp hzn (d := 60) (c := 41) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 68) (c := 137) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 100) (c := 41) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 108) (c := 73) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 132) (c := 89) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 140) (c := 41) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 180) (c := 41) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 204) (c := 137) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 220) (c := 41) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 252) (c := 73) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h2x : ∀ d ∈ ({48, 80, 112, 144, 168, 176, 208, 240} : Finset ℕ), n.factorization 137089 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exz x1 x15 hzp hzn (d := 48) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 80) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 112) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 144) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 168) (c := 113) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 176) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 208) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact exz x1 x15 hzp hzn (d := 240) (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hcase : n.factorization 137089 % 8 = 4 ∨ 8 ∣ n.factorization 137089 := by
    clear * - s2_x19 x20
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 h1x hc) (le_max_left _ _)
  · exact le_trans (hA2 n x1 x2 S x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 h2x hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H2_R2_H2_R1
