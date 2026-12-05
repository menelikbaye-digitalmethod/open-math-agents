import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A bound on each class of simple odd prime factors yields finiteness. -/

namespace BoundedComponents

open scoped BigOperators

theorem repeated_card_le {S : Finset ℕ} (h65537 : 65537 ∈ S)
    (hden : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      2101 / 2097) : S.card ≤ 121 := by
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hz' : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hden z hz
    linarith
  have hf (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (hpos z hz)).mpr
    have hc : 0 ≤ (S.card : ℚ) := by positivity
    linarith
  have hsub : ({65537} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h65537
  have hle := Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
    (fun z hz => zero_le_one.trans (hf z (hsub hz))) (fun z hz _ => hf z hz)
  rw [Finset.prod_singleton] at hle
  have hlim : f 65537 ≤ (2101 : ℚ) / 2097 := hle.trans hprod
  have hcross := (div_le_iff₀ (hpos 65537 h65537)).mp hlim
  by_contra! hbig
  have hbig' : (122 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast (show 122 ≤ S.card by omega)
  norm_num at hcross
  linarith

theorem primeFactors_card_le {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    n.primeFactors.card ≤ S.card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card + 1 := by
  let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  change n.primeFactors.card ≤ S.card + U.card + 1
  have hs : n.primeFactors ⊆ insert 2 (S ∪ U) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl hp2)
    refine Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr ?_))
    by_cases hrep : p ^ 2 ∣ n
    · exact Or.inl ((hS p).mpr ⟨hpp, hp2, hrep⟩)
    · have hpos := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
      have hlt := mt (hpp.pow_dvd_iff_le_factorization hn).mpr hrep
      exact Or.inr (Finset.mem_filter.mpr ⟨hp, hp2, by omega⟩)
  exact (Finset.card_le_card hs).trans
    (by have hi := Finset.card_insert_le 2 (S ∪ U)
        have hu := Finset.card_union_le S U
        omega)

end BoundedComponents

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1

open scoped BigOperators

/-- Bound the number of simple odd primes supplied by the 2-component. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    512 ∣ n.factorization 65537 → 512 ≤ n.factorization 65537 →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ B

/-- Bound the number of simple odd primes supplied by the odd components. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    512 ∣ n.factorization 65537 → 512 ≤ n.factorization 65537 →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  let K := 121 + (B + C) + 1
  let T (k : Fin (K + 1)) := {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k.val}
  have hfinite : (⋃ k, T k).Finite := Set.finite_iUnion (fun k =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k.val)
  obtain ⟨A, hA⟩ := hfinite.bddAbove
  refine ⟨A, ?_⟩
  intro n h hsq S hS hmin hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 h80 hthin hlarge h8191 hn7933 hn16381 h19423 hall hsimp hfour ha h65
    havoid h512 h512le
  let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hseed := hB n h hsq S hS hmin hprod h4 h3 h5 h7 h19 hres h16 h64 h31
    h223 h607 h3967 h80 hthin hlarge h8191 hn7933 hn16381 h19423 hall hsimp hfour ha h65
    havoid h512 h512le
  have hodd := hC n h hsq S hS hmin hprod h4 h3 h5 h7 h19 hres h16 h64 h31
    h223 h607 h3967 h80 hthin hlarge h8191 hn7933 hn16381 h19423 hall hsimp hfour ha h65
    havoid h512 h512le
  change (U.filter (fun p => p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ B at hseed
  change (U.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1)).card ≤ C at hodd
  have hus := Finset.card_filter_add_card_filter_not (s := U)
    (fun p => p ∣ 2 ^ padicValNat 2 n + 1)
  have hrep := BoundedComponents.repeated_card_le h65 (fun z hz => (hmin z hz).2) hprod
  have htotal := BoundedComponents.primeFactors_card_le h.2.ne' hS
  change n.primeFactors.card ≤ S.card + U.card + 1 at htotal
  have hU : U.card ≤ B + C := by
    rw [← hus]
    exact Nat.add_le_add hseed hodd
  have hcard : n.primeFactors.card ≤ K :=
    htotal.trans (Nat.add_le_add_right (Nat.add_le_add hrep hU) 1)
  let k : Fin (K + 1) := ⟨n.primeFactors.card, Nat.lt_succ_of_le hcard⟩
  have hnA : n ≤ A := hA (a := n) (Set.mem_iUnion.mpr ⟨k, h, rfl⟩)
  exact (Nat.padicValNat_le_self n).trans hnA

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
