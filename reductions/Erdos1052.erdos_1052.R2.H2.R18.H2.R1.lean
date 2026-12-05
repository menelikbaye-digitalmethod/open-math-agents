import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R18.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R18.H2

/-!
# Prime-Propagation Cascade `7^3 → 43 → 11 → 3` and Sharp 2-Adic Bounds for `R2.H2.R18.H2`

Reduces `Erdos1052.erdos_1052.R2.H2.R18.H2` (finiteness of admissible binary exponents `a ≥ 5`
for odd powerful cores `c = 7^3 * C` with `Nat.Coprime (7 * 43 * 601 * 1201) C`) by proving
unconditionally for every admissible pair `(a, S)`:

1. **Forced prime `43 ∈ S` and exclusion `601 ∉ S ∧ 1201 ∉ S`**: since `b = 2^a * 7^3 * C` has
   `b.factorization 7 = 3`, `1 + 7^3 = 344 = 8 * 43 ∣ u`, while `43 ∤ 2 * b`, forcing `43 ∈ S`.
   Squarefree capacity of `∏ p ∈ S, p` then rules out `601 ∈ S` (as `1 + 601 = 14 * 43` would force
   `43^2 ∣ ∏ p ∈ S, p`) and hence `1201 ∈ S` (as `1 + 1201 = 2 * 601`).
2. **Sharp 2-adic lower bound via `T ⊆ S` (`v2_prod_one_add_ge`)**: whenever `T ⊆ S` consists of
   primes with `4 ∣ 1 + p`, `S.card + T.card ≤ (∏ p ∈ S, (1 + p)).factorization 2`, while
   `((2 * b) * ∏ p ∈ S, p).factorization 2 = a + 1`.
3. **Three-way `11`/`3` cascade split on `C`**:
   - **`H1` (`11 ∣ C`)**: powerfulness forces `121 ∣ C`, `11 ∉ S`, `16 ∣ u`, and with `T = {43}`
     we get `S.card + 4 ≤ a` and `8 ≤ a`.
   - **`H2` (`¬ 11 ∣ C ∧ 3 ∣ C`)**: `1 + 43 = 4 * 11` forces `11 ∈ S`, powerfulness forces `9 ∣ C`,
     `3 ∉ S`, `16 ∣ u`, and with `T = {11, 43}` we get `S.card + 5 ≤ a` and `9 ≤ a`.
   - **`H3` (`¬ 11 ∣ C ∧ ¬ 3 ∣ C`)**: `1 + 43 = 4 * 11` forces `11 ∈ S`, `1 + 11 = 4 * 3` forces
     `3 ∈ S`, `8 ∣ u`, and with `T = {3, 11, 43}` we get `S.card + 5 ≤ a` and `9 ≤ a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1

open Finset
open scoped BigOperators

/-- Branch `121 ∣ C`: forces `43 ∈ S`, `11 ∉ S`, `601 ∉ S`, `1201 ∉ S`, `S.card + 4 ≤ a`,
and `8 ≤ a`. -/
def H1 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7 * 43 * 601 * 1201).Coprime C → 121 ∣ C →
    let c := 7 ^ 3 * C
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             8 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card + 4 ≤ a ∧
               43 ∈ S ∧ 11 ∉ S ∧ 601 ∉ S ∧ 1201 ∉ S ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Branch `¬ 11 ∣ C ∧ 9 ∣ C`: forces `11 ∈ S`, `43 ∈ S`, `3 ∉ S`, `601 ∉ S`, `1201 ∉ S`,
`S.card + 5 ≤ a`, and `9 ≤ a`. -/
def H2 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7 * 43 * 601 * 1201).Coprime C → ¬ 11 ∣ C → 9 ∣ C →
    let c := 7 ^ 3 * C
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             9 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card + 5 ≤ a ∧
               11 ∈ S ∧ 43 ∈ S ∧ 3 ∉ S ∧ 601 ∉ S ∧ 1201 ∉ S ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Branch `¬ 11 ∣ C ∧ ¬ 3 ∣ C`: forces `3 ∈ S`, `11 ∈ S`, `43 ∈ S`, `601 ∉ S`, `1201 ∉ S`,
`S.card + 5 ≤ a`, and `9 ≤ a`. -/
def H3 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7 * 43 * 601 * 1201).Coprime C → ¬ 11 ∣ C → ¬ 3 ∣ C →
    let c := 7 ^ 3 * C
    {a : ℕ | let b := 2 ^ a * c
             let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
             9 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S.card + 5 ≤ a ∧
               3 ∈ S ∧ 11 ∈ S ∧ 43 ∈ S ∧ 601 ∉ S ∧ 1201 ∉ S ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/- ### Section 1: Divisibility and factorization structure of `b = 2 ^ a * (7 ^ 3 * C)` -/

lemma not_dvd_two_mul_b {a C p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp7 : p ≠ 7) (hpC : ¬ p ∣ C) :
    ¬ p ∣ 2 * (2 ^ a * (7 ^ 3 * C)) := by
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | hrest
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  · rcases hp.dvd_mul.mp hrest with h2a | h7C
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2a))
    · rcases hp.dvd_mul.mp h7C with h7 | hC
      · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp (hp.dvd_of_dvd_pow h7))
      · exact hpC hC

lemma prime_mem_of_dvd_prod {S : Finset ℕ} {q : ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime) (hdvd : q ∣ ∏ p ∈ S, p) : q ∈ S := by
  obtain ⟨p, hpS, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp
  exact heq ▸ hpS

lemma b_ne_zero {a C : ℕ} (hCodd : Odd C) : 2 ^ a * (7 ^ 3 * C) ≠ 0 := by
  have hC0 : C ≠ 0 := by rintro rfl; simp at hCodd
  positivity

lemma b_seven_mem_and_fact {a C : ℕ} (hCodd : Odd C) (hnot7 : ¬ 7 ∣ C) :
    7 ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors ∧ (2 ^ a * (7 ^ 3 * C)).factorization 7 = 3 := by
  have hC0 : C ≠ 0 := by rintro rfl; simp at hCodd
  have hb0 : 2 ^ a * (7 ^ 3 * C) ≠ 0 := b_ne_zero hCodd
  have h7p : Nat.Prime 7 := by decide
  have h7mem : 7 ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h7p, ⟨2 ^ a * 7 ^ 2 * C, by ring⟩, hb0⟩
  have h7fact : (2 ^ a * (7 ^ 3 * C)).factorization 7 = 3 := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hC0,
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, h7p.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot7]
    norm_num
  exact ⟨h7mem, h7fact⟩

lemma b_two_fact {a C : ℕ} (hCodd : Odd C) :
    (2 ^ a * (7 ^ 3 * C)).factorization 2 = a := by
  have hC0 : C ≠ 0 := by rintro rfl; simp at hCodd
  have h7p : Nat.Prime 7 := by decide
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) hC0,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, h7p.factorization_pow,
    Finsupp.single_apply, Finsupp.single_apply,
    Nat.factorization_eq_zero_of_not_dvd hCodd.not_two_dvd_nat]
  norm_num

lemma u_ne_zero (b : ℕ) : (∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity

lemma dvd_u_of_seven {a C : ℕ} (hCodd : Odd C) (hnot7 : ¬ 7 ∣ C) :
    344 ∣ ∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q) := by
  obtain ⟨h7mem, h7fact⟩ := b_seven_mem_and_fact (a := a) hCodd hnot7
  have hdvd := Finset.dvd_prod_of_mem
    (fun q => 1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q) h7mem
  rw [h7fact] at hdvd
  simpa using hdvd

/- ### Section 2: Forced prime `43 ∈ S`, exclusions `601, 1201 ∉ S`, and `11`/`3` cascade -/

lemma fortythree_mem_and_absent_601_1201 {a C : ℕ} {S : Finset ℕ}
    (hCodd : Odd C) (hcop : (7 * 43 * 601 * 1201).Coprime C)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (7 ^ 3 * C))
    (hbal : (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * (7 ^ 3 * C))) * ∏ p ∈ S, p) :
    43 ∈ S ∧ 601 ∉ S ∧ 1201 ∉ S := by
  set b := 2 ^ a * (7 ^ 3 * C)
  set u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  have hnot7 : ¬ 7 ∣ C := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (by decide : 7 ∣ 7 * 43 * 601 * 1201))
  have hnot43 : ¬ 43 ∣ C := (by decide : Nat.Prime 43).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (by decide : 43 ∣ 7 * 43 * 601 * 1201))
  have hnot601 : ¬ 601 ∣ C := (by norm_num : Nat.Prime 601).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (by decide : 601 ∣ 7 * 43 * 601 * 1201))
  have h344 : 344 ∣ u := dvd_u_of_seven hCodd hnot7
  have hnot43_2b : ¬ 43 ∣ 2 * b :=
    not_dvd_two_mul_b (by decide) (by decide) (by decide) hnot43
  have hnot601_2b : ¬ 601 ∣ 2 * b :=
    not_dvd_two_mul_b (by norm_num) (by decide) (by decide) hnot601
  have h43_rhs : 43 ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_trans (by decide : 43 ∣ 344) (dvd_trans h344 (dvd_mul_right u _))
  have h43_prod : 43 ∣ ∏ p ∈ S, p :=
    ((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr hnot43_2b).dvd_of_dvd_mul_left h43_rhs
  have h43S : 43 ∈ S := prime_mem_of_dvd_prod (by decide) (fun p hp => (hS p hp).1) h43_prod
  have hnot601S : 601 ∉ S := by
    intro h601S
    have h602 : 602 ∣ ∏ p ∈ S, (1 + p) := by
      simpa using Finset.dvd_prod_of_mem (fun p => 1 + p) h601S
    have h43sq_lhs : 43 ^ 2 ∣ u * ∏ p ∈ S, (1 + p) :=
      dvd_trans (by decide : 43 ^ 2 ∣ 344 * 602) (mul_dvd_mul h344 h602)
    rw [hbal] at h43sq_lhs
    have hcop43sq : Nat.Coprime (43 ^ 2) (2 * b) :=
      ((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr hnot43_2b).pow_left 2
    have h43sq_prod : 43 ^ 2 ∣ ∏ p ∈ S, p := hcop43sq.dvd_of_dvd_mul_left h43sq_lhs
    have hsplit : 43 * ∏ p ∈ S.erase 43, p = ∏ p ∈ S, p :=
      Finset.mul_prod_erase S id h43S
    rw [sq, ← hsplit] at h43sq_prod
    have h43_erase : 43 ∣ ∏ p ∈ S.erase 43, p :=
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 43) h43sq_prod
    have h43_mem_erase : 43 ∈ S.erase 43 :=
      prime_mem_of_dvd_prod (by decide)
        (fun p hp => (hS p (Finset.mem_of_mem_erase hp)).1) h43_erase
    exact Finset.notMem_erase 43 S h43_mem_erase
  have hnot1201S : 1201 ∉ S := by
    intro h1201S
    have h1202 : 1202 ∣ ∏ p ∈ S, (1 + p) := by
      simpa using Finset.dvd_prod_of_mem (fun p => 1 + p) h1201S
    have h601_rhs : 601 ∣ (2 * b) * ∏ p ∈ S, p := by
      rw [← hbal]
      exact dvd_trans (by decide : 601 ∣ 1202) (dvd_trans h1202 (dvd_mul_left _ u))
    have h601_prod : 601 ∣ ∏ p ∈ S, p :=
      ((by norm_num : Nat.Prime 601).coprime_iff_not_dvd.mpr hnot601_2b).dvd_of_dvd_mul_left h601_rhs
    exact hnot601S (prime_mem_of_dvd_prod (by norm_num) (fun p hp => (hS p hp).1) h601_prod)
  exact ⟨h43S, hnot601S, hnot1201S⟩

lemma eleven_mem_of_not_dvd_C {a C : ℕ} {S : Finset ℕ}
    (hnot11 : ¬ 11 ∣ C) (h43S : 43 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (7 ^ 3 * C))
    (hbal : (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * (7 ^ 3 * C))) * ∏ p ∈ S, p) : 11 ∈ S := by
  set b := 2 ^ a * (7 ^ 3 * C)
  have h44 : 44 ∣ ∏ p ∈ S, (1 + p) := by
    simpa using Finset.dvd_prod_of_mem (fun p => 1 + p) h43S
  have h11_rhs : 11 ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_trans (by decide : 11 ∣ 44) (dvd_trans h44 (dvd_mul_left _ _))
  have hnot11_2b : ¬ 11 ∣ 2 * b :=
    not_dvd_two_mul_b (by decide) (by decide) (by decide) hnot11
  have h11_prod : 11 ∣ ∏ p ∈ S, p :=
    ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr hnot11_2b).dvd_of_dvd_mul_left h11_rhs
  exact prime_mem_of_dvd_prod (by decide) (fun p hp => (hS p hp).1) h11_prod

lemma three_mem_of_not_dvd_C {a C : ℕ} {S : Finset ℕ}
    (hnot3 : ¬ 3 ∣ C) (h11S : 11 ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (7 ^ 3 * C))
    (hbal : (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * (7 ^ 3 * C))) * ∏ p ∈ S, p) : 3 ∈ S := by
  set b := 2 ^ a * (7 ^ 3 * C)
  have h12 : 12 ∣ ∏ p ∈ S, (1 + p) := by
    simpa using Finset.dvd_prod_of_mem (fun p => 1 + p) h11S
  have h3_rhs : 3 ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact dvd_trans (by decide : 3 ∣ 12) (dvd_trans h12 (dvd_mul_left _ _))
  have hnot3_2b : ¬ 3 ∣ 2 * b :=
    not_dvd_two_mul_b Nat.prime_three (by decide) (by decide) hnot3
  have h3_prod : 3 ∣ ∏ p ∈ S, p :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hnot3_2b).dvd_of_dvd_mul_left h3_rhs
  exact prime_mem_of_dvd_prod Nat.prime_three (fun p hp => (hS p hp).1) h3_prod

/- ### Section 3: Sharp 2-adic lower bounds -/

lemma v2_rhs_eq {a C : ℕ} {S : Finset ℕ}
    (hCodd : Odd C) (hSIcc : S ⊆ Finset.Icc 3 (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)))
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (7 ^ 3 * C)) :
    ((2 * (2 ^ a * (7 ^ 3 * C))) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
  set b := 2 ^ a * (7 ^ 3 * C)
  have hb0 : b ≠ 0 := b_ne_zero hCodd
  have hprod0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hnot2_prod : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h2
    have h2S : 2 ∈ S := prime_mem_of_dvd_prod Nat.prime_two (fun p hp => (hS p hp).1) h2
    have h3le : 3 ≤ 2 := (Finset.mem_Icc.mp (hSIcc h2S)).1
    omega
  rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) hb0) hprod0,
    Nat.factorization_mul (by decide) hb0,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_self, b_two_fact hCodd,
    Nat.factorization_eq_zero_of_not_dvd hnot2_prod]
  omega

lemma v2_u_ge_three {a C : ℕ} (hCodd : Odd C) (hnot7 : ¬ 7 ∣ C) :
    3 ≤ (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)).factorization 2 := by
  have h8 : 2 ^ 3 ∣ ∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q) :=
    dvd_trans (by decide : 2 ^ 3 ∣ 344) (dvd_u_of_seven hCodd hnot7)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (u_ne_zero _)).mp h8

lemma v2_u_ge_four_of_prime_dvd_C {a C r : ℕ}
    (hCodd : Odd C) (hnot7 : ¬ 7 ∣ C) (hr : r.Prime) (hrC : r ∣ C) (hr7 : r ≠ 7) :
    4 ≤ (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)).factorization 2 := by
  set b := 2 ^ a * (7 ^ 3 * C)
  have hb0 : b ≠ 0 := b_ne_zero hCodd
  obtain ⟨h7mem, h7fact⟩ := b_seven_mem_and_fact (a := a) hCodd hnot7
  have hrmem : r ∈ b.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, dvd_trans hrC (dvd_trans (dvd_mul_left C (7 ^ 3))
      (dvd_mul_left (7 ^ 3 * C) (2 ^ a))), hb0⟩
  have hsub : ({7, r} : Finset ℕ) ⊆ b.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h7mem
    · exact hrmem
  have hpair_dvd := Finset.prod_dvd_prod_of_subset ({7, r} : Finset ℕ) b.primeFactors
    (fun q => 1 + q ^ b.factorization q) hsub
  rw [Finset.prod_pair (Ne.symm hr7), h7fact] at hpair_dvd
  have hr2 : r ≠ 2 := fun h2 => hCodd.not_two_dvd_nat (h2 ▸ hrC)
  have h2r : 2 ∣ 1 + r ^ b.factorization r := by
    obtain ⟨k, hk⟩ := (hr.odd_of_ne_two hr2).pow (n := b.factorization r)
    exact ⟨k + 1, by omega⟩
  have h16 : 2 ^ 4 ∣ (1 + 7 ^ 3) * (1 + r ^ b.factorization r) := by
    have h8 : 8 ∣ 1 + 7 ^ 3 := by decide
    have hmul := mul_dvd_mul h8 h2r
    simpa using hmul
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (u_ne_zero b)).mp (dvd_trans h16 hpair_dvd)

lemma v2_prod_one_add_ge {S T : Finset ℕ} (hTS : T ⊆ S)
    (hSodd : ∀ p ∈ S, Odd p) (hT4 : ∀ p ∈ T, 4 ∣ 1 + p) :
    S.card + T.card ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    ← Finset.sum_sdiff hTS]
  have h1 : (S \ T).card ≤ ∑ p ∈ S \ T, (1 + p).factorization 2 := by
    have hsum : ∑ _p ∈ S \ T, 1 ≤ ∑ p ∈ S \ T, (1 + p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨k, hk⟩ := hSodd p (Finset.sdiff_subset hp)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    simpa using hsum
  have h2 : 2 * T.card ≤ ∑ p ∈ T, (1 + p).factorization 2 := by
    have hsum : ∑ _p ∈ T, 2 ≤ ∑ p ∈ T, (1 + p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have h2sq : 2 ^ 2 ∣ 1 + p := by simpa using hT4 p hp
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2sq
    simpa [mul_comm] using hsum
  have hcard : (S \ T).card + T.card = S.card := by
    rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hTS]
  omega

lemma v2_lhs_eq_add {a C : ℕ} {S : Finset ℕ}
    (hCodd : Odd C)
    (hSIcc : S ⊆ Finset.Icc 3 (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)))
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (7 ^ 3 * C))
    (hbal : (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * (7 ^ 3 * C))) * ∏ p ∈ S, p) :
    (∏ q ∈ (2 ^ a * (7 ^ 3 * C)).primeFactors,
      (1 + q ^ (2 ^ a * (7 ^ 3 * C)).factorization q)).factorization 2 +
      (∏ p ∈ S, (1 + p)).factorization 2 = a + 1 := by
  have hprod0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfac := congrArg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_mul (u_ne_zero _) hprod0, Finsupp.add_apply,
    v2_rhs_eq hCodd hSIcc hS] at hfac
  exact hfac

/- ### Section 4: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18.H2 := by
  intro hH1 hH2 hH3 C hCodd hCpow hcop
  have hC0 : C ≠ 0 := by rintro rfl; simp at hCodd
  have hnot7 : ¬ 7 ∣ C := (by decide : Nat.Prime 7).coprime_iff_not_dvd.mp
    (hcop.coprime_dvd_left (by decide : 7 ∣ 7 * 43 * 601 * 1201))
  by_cases h11 : 11 ∣ C
  · have h11p : Nat.Prime 11 := by decide
    have h11mem : 11 ∈ C.primeFactors := Nat.mem_primeFactors.mpr ⟨h11p, h11, hC0⟩
    have h121 : 121 ∣ C := by
      have := (h11p.pow_dvd_iff_le_factorization hC0).mpr (hCpow 11 h11mem)
      simpa using this
    refine (hH1 C hCodd hCpow hcop h121).subset ?_
    rintro a ⟨ha5, S, hScard, hSIcc, hS, hbal⟩
    obtain ⟨h43S, hnot601S, hnot1201S⟩ := fortythree_mem_and_absent_601_1201 hCodd hcop hS hbal
    have hnot11S : 11 ∉ S := fun h11S =>
      (hS 11 h11S).2 (dvd_trans h11 (dvd_trans (dvd_mul_left C (7 ^ 3))
        (dvd_mul_left (7 ^ 3 * C) (2 ^ a))))
    have hSodd : ∀ p ∈ S, Odd p := fun p hp =>
      (hS p hp).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hSIcc hp)).1; omega)
    have hv_u := v2_u_ge_four_of_prime_dvd_C (a := a) hCodd hnot7 h11p h11 (by decide)
    have hv_S : S.card + 1 ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
      have hsub : ({43} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h43S
      have h := v2_prod_one_add_ge hsub hSodd (by intro p hp; rw [Finset.mem_singleton.mp hp]; decide)
      simpa using h
    have hv_eq := v2_lhs_eq_add hCodd hSIcc hS hbal
    exact ⟨by omega, S, hScard, by omega, h43S, hnot11S, hnot601S, hnot1201S, hSIcc, hS, hbal⟩
  · by_cases h3 : 3 ∣ C
    · have h3mem : 3 ∈ C.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hC0⟩
      have h9 : 9 ∣ C := by
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hC0).mpr (hCpow 3 h3mem)
        simpa using this
      refine (hH2 C hCodd hCpow hcop h11 h9).subset ?_
      rintro a ⟨ha5, S, hScard, hSIcc, hS, hbal⟩
      obtain ⟨h43S, hnot601S, hnot1201S⟩ := fortythree_mem_and_absent_601_1201 hCodd hcop hS hbal
      have h11S : 11 ∈ S := eleven_mem_of_not_dvd_C h11 h43S hS hbal
      have hnot3S : 3 ∉ S := fun h3S =>
        (hS 3 h3S).2 (dvd_trans h3 (dvd_trans (dvd_mul_left C (7 ^ 3))
          (dvd_mul_left (7 ^ 3 * C) (2 ^ a))))
      have hSodd : ∀ p ∈ S, Odd p := fun p hp =>
        (hS p hp).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hSIcc hp)).1; omega)
      have hv_u := v2_u_ge_four_of_prime_dvd_C (a := a) hCodd hnot7 Nat.prime_three h3 (by decide)
      have hv_S : S.card + 2 ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
        have hsub : ({11, 43} : Finset ℕ) ⊆ S := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · exact h11S
          · exact h43S
        have h := v2_prod_one_add_ge hsub hSodd (by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> decide)
        have hcard2 : ({11, 43} : Finset ℕ).card = 2 := by decide
        omega
      have hv_eq := v2_lhs_eq_add hCodd hSIcc hS hbal
      exact ⟨by omega, S, hScard, by omega, h11S, h43S, hnot3S, hnot601S, hnot1201S, hSIcc, hS, hbal⟩
    · refine (hH3 C hCodd hCpow hcop h11 h3).subset ?_
      rintro a ⟨ha5, S, hScard, hSIcc, hS, hbal⟩
      obtain ⟨h43S, hnot601S, hnot1201S⟩ := fortythree_mem_and_absent_601_1201 hCodd hcop hS hbal
      have h11S : 11 ∈ S := eleven_mem_of_not_dvd_C h11 h43S hS hbal
      have h3S : 3 ∈ S := three_mem_of_not_dvd_C h3 h11S hS hbal
      have hSodd : ∀ p ∈ S, Odd p := fun p hp =>
        (hS p hp).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hSIcc hp)).1; omega)
      have hv_u := v2_u_ge_three (a := a) hCodd hnot7
      have hv_S : S.card + 3 ≤ (∏ p ∈ S, (1 + p)).factorization 2 := by
        have hsub : ({3, 11, 43} : Finset ℕ) ⊆ S := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact h3S
          · exact h11S
          · exact h43S
        have h := v2_prod_one_add_ge hsub hSodd (by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> decide)
        have hcard3 : ({3, 11, 43} : Finset ℕ).card = 3 := by decide
        omega
      have hv_eq := v2_lhs_eq_add hCodd hSIcc hS hbal
      exact ⟨by omega, S, hScard, by omega, h3S, h11S, h43S, hnot601S, hnot1201S, hSIcc, hS, hbal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1
