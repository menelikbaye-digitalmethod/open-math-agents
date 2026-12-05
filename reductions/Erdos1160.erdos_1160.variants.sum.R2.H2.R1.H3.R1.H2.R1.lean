import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-!
Split the non-solvable mixed-order bound `R2.H2.R1.H3.R1.H2` by the 2-adic deficit
of `n = 2^a * q < 2^m` (`Odd q`, `3 ≤ q`):
* `H1` (large 2-adic deficit): for some fixed `r ≥ 3`, non-solvable groups at orders
  `n < 2^m` not divisible by `2^(m - r)` fit inside `2^(m - 3) * g (2^(m - 2))`.
* `H2` (bounded odd cofactor `3 ≤ q < 2^s`, `2 ≤ s`): non-solvable groups of order
  `2^a * q` eventually fit inside `2^(a + s - 3) * g (2^(a + s - 2))`.
-/

open Filter Finset CategoryTheory Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1

/-- Non-solvable groups at orders with large 2-adic deficit below `2^m`. -/
def H1 : Prop :=
  ∃ r : ℕ, 3 ≤ r ∧ ∀ᶠ m : ℕ in atTop, ∀ n ∈ Finset.Ico 1 (2 ^ m),
    ¬ 2 ^ (m - r) ∣ n →
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬Group.IsSolvable G}).ncard ≤
      2 ^ (m - 3) * g (2 ^ (m - 2))

/-- Non-solvable groups at a fixed odd cofactor `3 ≤ q < 2^s` (`2 ≤ s`). -/
def H2 : Prop :=
  ∀ s q : ℕ, 2 ≤ s → Odd q → 3 ≤ q → q < 2 ^ s → ∀ᶠ a : ℕ in atTop,
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * q ∧ ¬Group.IsSolvable G}).ncard ≤
      2 ^ (a + s - 3) * g (2 ^ (a + s - 2))

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1.H2 := by
  classical
  rintro ⟨r, hr, hfar⟩ hfixed
  let P := (Finset.range r ×ˢ Finset.range (2 ^ r)).filter
    (fun p : ℕ × ℕ => 2 ≤ r - p.1 ∧ Odd p.2 ∧ 3 ≤ p.2 ∧ p.2 < 2 ^ (r - p.1))
  have hnear : ∀ᶠ a : ℕ in atTop, ∀ p ∈ P,
      (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * p.2 ∧ ¬Group.IsSolvable G}).ncard ≤
        2 ^ (a + (r - p.1) - 3) * g (2 ^ (a + (r - p.1) - 2)) := by
    refine (eventually_all_finset P).mpr (fun p hp => ?_)
    obtain ⟨_, hs, ho, hq3, hqs⟩ := Finset.mem_filter.mp hp
    exact hfixed (r - p.1) p.2 hs ho hq3 hqs
  obtain ⟨K, hK⟩ := eventually_atTop.mp hfar
  obtain ⟨A, hA⟩ := eventually_atTop.mp hnear
  refine eventually_atTop.mpr ⟨K + A + r + 3, fun m hm n hn hnp => ?_⟩
  by_cases hdvd : 2 ^ (m - r) ∣ n
  · obtain ⟨u, rfl⟩ := hdvd
    obtain ⟨hnpos, hnlt⟩ := Finset.mem_Ico.mp hn
    have hu0 : u ≠ 0 := fun hu => by simp [hu] at hnpos
    have hult : u < 2 ^ r := by
      have hm_eq : 2 ^ m = 2 ^ (m - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
      rw [hm_eq] at hnlt
      exact Nat.lt_of_mul_lt_mul_left hnlt
    obtain ⟨c, q, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hu0
    have hq3 : 3 ≤ q := by
      obtain ⟨t, rfl⟩ := hodd
      by_cases ht : t = 0
      · exfalso; apply hnp; refine ⟨m - r + c, ?_⟩; simp [ht, pow_add]
      · omega
    have hclt : c < r := by
      by_contra! hcr
      have hpow : 2 ^ r ≤ 2 ^ c * q :=
        (Nat.pow_le_pow_right (by decide) hcr).trans (Nat.le_mul_of_pos_right _ (by omega))
      omega
    have hqlt : q < 2 ^ (r - c) := by
      have hr_eq : 2 ^ r = 2 ^ c * 2 ^ (r - c) := by rw [← pow_add]; congr 1; omega
      rw [hr_eq] at hult
      exact Nat.lt_of_mul_lt_mul_left hult
    have hrc2 : 2 ≤ r - c := by
      by_contra! hrc
      have hle2 : 2 ^ (r - c) ≤ 2 := by
        rcases (by omega : r - c = 0 ∨ r - c = 1) with h0 | h1
        · simp [h0]
        · simp [h1]
      omega
    have hqltr : q < 2 ^ r :=
      lt_of_lt_of_le hqlt (Nat.pow_le_pow_right (by decide) (Nat.sub_le r c))
    have hmemP : (c, q) ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hclt, hqltr⟩, hrc2, hodd, hq3, hqlt⟩
    let a := m - r + c
    have haA : A ≤ a := by dsimp [a]; omega
    have hstep := hA a haA (c, q) hmemP
    have hmul_eq : 2 ^ (m - r) * (2 ^ c * q) = 2 ^ a * q := by
      dsimp [a]; rw [pow_add, mul_assoc]
    have hm3 : a + (r - c) - 3 = m - 3 := by dsimp [a]; omega
    have hm2 : a + (r - c) - 2 = m - 2 := by dsimp [a]; omega
    rw [hmul_eq]
    simpa only [hm3, hm2] using hstep
  · exact hK m (by omega) n hn hdvd

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1
