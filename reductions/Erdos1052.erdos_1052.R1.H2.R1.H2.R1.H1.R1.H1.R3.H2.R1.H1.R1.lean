import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R1.H1.R1

In this branch `274177 ∈ S` is a repeated prime of `n`, and the only primes below 152 dividing `n` are
2, 3, 5, 7, 19 and 31. Write `e = n.factorization 274177`. If `e % (2 * d) = d`, then `274177 ^ d + 1` divides
the unitary factor `274177 ^ e + 1`, which divides `2 * n`, so every odd prime factor of `274177 ^ d + 1`
divides `n`. A computer search finds a prime factor below 152 outside the allowed list for thirteen `d`
(checked here by `decide`):
d = 5: 11; d = 6: 13; d = 7: 127; d = 11: 23; d = 14: 29; d = 16: 97; d = 17: 103; d = 23: 47; d = 26: 53; d = 36: 73; d = 53: 107; d = 56: 113; d = 68: 137.
So `e % (2 * d) ≠ d` for these `d`: the 2-adic valuation of `e` is not 4, an odd `e` is prime to 5, 7, 11, 17, 23
and 53, and so on.

`H1` and `H2` are the step with these thirteen exclusions added, split on the parity of `e`: `H1` is
`e` odd, `H2` is `e` even. This mirrors the reduction of the sibling step `..R3.H2.R1.H2` (137089 repeated). The two small lemmas below are adapted from the tools of reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R2 (`ufactor_dvd`, `pow_layer`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1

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

/-- A prime below 152 outside the list that divides `274177 ^ d + 1` excludes `e % (2 * d) = d`. -/
theorem ex274 {n d c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hlow : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (hzn : 274177 ∣ n) (hc : c.Prime) (hclt : c < 152)
    (hne : c ≠ 2 ∧ c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31)
    (hcd : c ∣ 274177 ^ d + 1) : n.factorization 274177 % (2 * d) ≠ d := by
  intro hl
  have h2n : c ∣ 2 * n := (hcd.trans (layer hl)).trans (ufac h (by norm_num) hzn)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hne.1
  have hcn : c ∣ n := hcop.dvd_of_dvd_mul_left h2n
  rcases hlow c hc hcn hclt with e | e | e | e | e | e <;> omega

/-- The case where the exponent of 274177 is odd, with thirteen exclusions added. -/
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
    274177 ∈ S →
    (∀ d ∈ ({5, 6, 7, 11, 14, 16, 17, 23, 26, 36, 53, 56, 68} : Finset ℕ), n.factorization 274177 % (2 * d) ≠ d) →
    n.factorization 274177 % 2 = 1 →
    padicValNat 2 n ≤ A

/-- The case where the exponent of 274177 is even, with the same thirteen exclusions. -/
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
    274177 ∈ S →
    (∀ d ∈ ({5, 6, 7, 11, 14, 16, 17, 23, 26, 36, 53, 56, 68} : Finset ℕ), n.factorization 274177 % (2 * d) ≠ d) →
    n.factorization 274177 % 2 = 0 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h64 h31 hlow h223 h128 hz
  have hzn : 274177 ∣ n := dvd_trans (dvd_pow_self 274177 two_ne_zero) ((hS 274177).mp hz).2.2
  have hex : ∀ d ∈ ({5, 6, 7, 11, 14, 16, 17, 23, 26, 36, 53, 56, 68} : Finset ℕ),
      n.factorization 274177 % (2 * d) ≠ d := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ex274 hn hlow hzn (c := 11) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 13) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 127) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 23) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 29) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 97) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 103) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 47) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 53) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 73) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 107) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 113) (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact ex274 hn hlow hzn (c := 137) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hcase : n.factorization 274177 % 2 = 1 ∨ n.factorization 274177 % 2 = 0 := by
    clear * -
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h64 h31 hlow h223 h128 hz hex hc)
      (le_max_left _ _)
  · exact le_trans (hA2 n hn hns S hS hsize hupper h4 h3 h5 h7 h19 hres h16 h64 h31 hlow h223 h128 hz hex hc)
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1
