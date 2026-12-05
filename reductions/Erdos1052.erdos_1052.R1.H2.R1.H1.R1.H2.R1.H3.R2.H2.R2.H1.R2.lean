import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H2.R2.H1.R2

In this branch 5 is the only repeated odd prime of `n`; write `e = n.factorization 5` (`4 ∣ e`). The step
already assumes that every odd prime factor `r` of `1 + 5 ^ e` satisfies `r % 24 = 1`. If `e % (2 * d) = d`
then `1 + 5 ^ d` divides `1 + 5 ^ e`, so a single odd prime `r ∣ 1 + 5 ^ d` with `r % 24 ≠ 1` rules the case
out. A computer search gives such a prime (here always `r % 24 = 17`) for nineteen new `d`, all multiples of 4:
68: 137; 116: 233; 128: 257; 148: 3257; 172: 18233; 188: 90617; 236: 1889; 320: 17921; 428: 857; 436: 464777; 448: 2195201; 512: 19457; 548: 1097; 596: 1193; 692: 13841; 704: 14081; 716: 1433; 724: 333041; 772: 3089.
For `d = 4 * p` with `p` an odd prime this excludes `p ∣ e / 4` when `e % 8 = 4`; `d = 128` and `d = 512` exclude
the 2-adic valuations 7 and 9 of `e`; `d = 320, 448, 704` exclude `5, 7, 11 ∣ e / 64` when the valuation is 6.
Each divisibility is checked by `decide` on `(5 ^ 4) ^ (d / 4)`.

The step's own list already excludes the valuations 3, 4 and 5 (`d = 8, 16, 32`), so `e % 8 = 4` or `64 ∣ e`:
`H1` is the first case and `H2` the second, both with the nineteen new exclusions added.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

theorem x5 {n a b r : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr24 : r % 24 ≠ 1) (hrd : r ∣ 1 + (5 ^ a) ^ b)
    (hl : n.factorization 5 % (2 * (a * b)) = a * b) : False := by
  have hlift : 1 + 5 ^ (a * b) ∣ 1 + 5 ^ n.factorization 5 := one_add_pow_dvd_of_odd_mul hl
  rw [pow_mul] at hlift
  exact hr24 (hlast r hr hr2 (hrd.trans hlift))

theorem ex_68 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 68) ≠ 68 := fun hl =>
  x5 hlast (a := 4) (b := 17) (r := 137) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_116 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 116) ≠ 116 := fun hl =>
  x5 hlast (a := 4) (b := 29) (r := 233) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_128 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 128) ≠ 128 := fun hl =>
  x5 hlast (a := 4) (b := 32) (r := 257) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_148 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 148) ≠ 148 := fun hl =>
  x5 hlast (a := 4) (b := 37) (r := 3257) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_172 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 172) ≠ 172 := fun hl =>
  x5 hlast (a := 4) (b := 43) (r := 18233) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_188 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 188) ≠ 188 := fun hl =>
  x5 hlast (a := 4) (b := 47) (r := 90617) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_236 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 236) ≠ 236 := fun hl =>
  x5 hlast (a := 4) (b := 59) (r := 1889) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_320 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 320) ≠ 320 := fun hl =>
  x5 hlast (a := 4) (b := 80) (r := 17921) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_428 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 428) ≠ 428 := fun hl =>
  x5 hlast (a := 4) (b := 107) (r := 857) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_436 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 436) ≠ 436 := fun hl =>
  x5 hlast (a := 4) (b := 109) (r := 464777) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_448 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 448) ≠ 448 := fun hl =>
  x5 hlast (a := 4) (b := 112) (r := 2195201) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_512 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 512) ≠ 512 := fun hl =>
  x5 hlast (a := 4) (b := 128) (r := 19457) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_548 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 548) ≠ 548 := fun hl =>
  x5 hlast (a := 4) (b := 137) (r := 1097) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_596 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 596) ≠ 596 := fun hl =>
  x5 hlast (a := 4) (b := 149) (r := 1193) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_692 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 692) ≠ 692 := fun hl =>
  x5 hlast (a := 4) (b := 173) (r := 13841) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_704 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 704) ≠ 704 := fun hl =>
  x5 hlast (a := 4) (b := 176) (r := 14081) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_716 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 716) ≠ 716 := fun hl =>
  x5 hlast (a := 4) (b := 179) (r := 1433) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_724 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 724) ≠ 724 := fun hl =>
  x5 hlast (a := 4) (b := 181) (r := 333041) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

theorem ex_772 {n : ℕ}
    (hlast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) :
    n.factorization 5 % (2 * 772) ≠ 772 := fun hl =>
  x5 hlast (a := 4) (b := 193) (r := 3089) (by norm_num) (by norm_num) (by norm_num) (by decide) (by omega)

/-- The case where the 2-adic valuation of the exponent of 5 is 2. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    (∀ d ∈ ({68, 116, 128, 148, 172, 188, 236, 320, 428, 436, 448, 512, 548, 596, 692, 704, 716, 724, 772} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    n.factorization 5 % 8 = 4 →
    padicValNat 2 n ≤ A

/-- The case where the 2-adic valuation of the exponent of 5 is at least 6. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    (∀ d ∈ ({68, 116, 128, 148, 172, 188, 236, 320, 428, 436, 448, 512, 548, 596, 692, 704, 716, 724, 772} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    64 ∣ n.factorization 5 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hs h41 hd hr hea he5 h3 h7 h13 huq h4 hlast
  have hex : ∀ d ∈ ({68, 116, 128, 148, 172, 188, 236, 320, 428, 436, 448, 512, 548, 596, 692, 704, 716, 724, 772} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d := by
    intro d hdm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdm
    rcases hdm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ex_68 hlast
    · exact ex_116 hlast
    · exact ex_128 hlast
    · exact ex_148 hlast
    · exact ex_172 hlast
    · exact ex_188 hlast
    · exact ex_236 hlast
    · exact ex_320 hlast
    · exact ex_428 hlast
    · exact ex_436 hlast
    · exact ex_448 hlast
    · exact ex_512 hlast
    · exact ex_548 hlast
    · exact ex_596 hlast
    · exact ex_692 hlast
    · exact ex_704 hlast
    · exact ex_716 hlast
    · exact ex_724 hlast
    · exact ex_772 hlast
  have h8 := hd 8 (by decide)
  have h16 := hd 16 (by decide)
  have h32 := hd 32 (by decide)
  have hcase : n.factorization 5 % 8 = 4 ∨ 64 ∣ n.factorization 5 := by
    clear * - h4 h8 h16 h32
    omega
  rcases hcase with hc | hc
  · exact le_trans (hA1 n hn hs h41 hd hr hea he5 h3 h7 h13 huq h4 hlast hex hc) (le_max_left _ _)
  · exact le_trans (hA2 n hn hs h41 hd hr hea he5 h3 h7 h13 huq h4 hlast hex hc) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2
