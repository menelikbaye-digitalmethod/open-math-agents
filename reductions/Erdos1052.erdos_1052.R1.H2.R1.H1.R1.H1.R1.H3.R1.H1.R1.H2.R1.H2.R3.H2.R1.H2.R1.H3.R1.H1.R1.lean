import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1
import Mathlib.Tactic

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H3.R1.H1.R1

Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1.H3.R1
(counting exits from stretches divisible by three containing exponent 3 in a 13 mod 15 prime chain)
into three hypotheses:
1. H1: self-contained modular structure theorem for exits in any 13 mod 15 prime chain, forcing
   e j = 7 or 11 mod 12, f j = 223 mod 480, stretch length j - i <= 4, start residue f i = 103
   mod 240, interior exponents e t = 3 mod 12, exact mod-7 advance from f i to f j in {2, 3, 4, 5},
   and non-final mod-7 exclusions (f j != 4 mod 7 when e j = 7 mod 12, f j != 2 mod 7 when
   e j = 11 mod 12).
2. H2: count of non-final exits in the e j = 7 mod 12 class with f j = 223 mod 480 and
   f j mod 7 in {2, 3, 5}, stretch length at most 4 from a 103 mod 240 start.
3. H3: count of non-final exits in the e j = 11 mod 12 class with f j = 223 mod 480 and
   f j mod 7 in {3, 4, 5}, stretch length at most 4 from a 103 mod 240 start.

Unconditionally proved in main:
- Any two exits j1 < j2 have strictly separated witnesses j1 < i2.
- Every exit j < L is either L - 1 (at most one index) or falls into the disjoint mod-12 exit
  classes H2 and H3, yielding total exit count at most K2 + K3 + 1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators Classical

theorem exit_witness_separated {e : ℕ → ℕ} {j1 j2 i2 : ℕ}
    (hlt : j1 < j2) (hnd1 : ¬ 3 ∣ e j1)
    (hall2 : ∀ t : ℕ, i2 ≤ t → t < j2 → 3 ∣ e t) : j1 < i2 := by
  by_contra hle
  push_neg at hle
  exact hnd1 (hall2 j1 hle hlt)

private theorem mod7_branch_7 {a b c : ℕ} (ha : 1 ≤ a) (hab : 1 ≤ b)
    (hsum : a + b = c) (hc : c ≤ 5) (hne4 : c ≠ 4) :
    c = 2 ∨ c = 3 ∨ c = 5 := by
  omega

private theorem mod7_branch_11 {a b c : ℕ} (ha : 1 ≤ a) (hab : 1 ≤ b)
    (hsum : a + b = c) (hc : c ≤ 5) (hne2 : c ≠ 2) :
    c = 3 ∨ c = 4 ∨ c = 5 := by
  omega

/-- Modular structure of every exit from a 3-divisible stretch containing exponent 3. -/
def H1 : Prop :=
  ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, (f i).Prime ∧ f i % 15 = 13) →
    (∀ i < L, 1 + f i = 2 ^ (e i) * f (i + 1)) →
    ∀ j < L, ¬ 3 ∣ e j → (∃ i < j, e i = 3 ∧ ∀ t : ℕ, i ≤ t → t < j → 3 ∣ e t) →
    (e j % 12 = 7 ∨ e j % 12 = 11) ∧ f j % 480 = 223 ∧
    (∃ i < j, j - i ≤ 4 ∧ e i = 3 ∧ f i % 240 = 103 ∧
      (∀ t : ℕ, i ≤ t → t < j → e t % 12 = 3) ∧
      1 ≤ f i % 7 ∧ f i % 7 + (j - i) = f j % 7 ∧ f j % 7 ≤ 5) ∧
    (j + 1 < L → (e j % 12 = 7 → f j % 7 ≠ 4) ∧ (e j % 12 = 11 → f j % 7 ≠ 2))

/-- Count non-final exits in the e j = 7 mod 12 class with refined mod-7 and stretch bounds. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i % 15 = 13) →
    (∀ i < L, 1 + f i = 2 ^ (e i) * f (i + 1)) →
    ((range L).filter (fun j => j + 1 < L ∧ e j % 12 = 7 ∧ f j % 480 = 223 ∧
      (f j % 7 = 2 ∨ f j % 7 = 3 ∨ f j % 7 = 5) ∧
      ∃ i < j, j - i ≤ 4 ∧ e i = 3 ∧ f i % 240 = 103 ∧
        ∀ t : ℕ, i ≤ t → t < j → e t % 12 = 3)).card ≤ K

/-- Count non-final exits in the e j = 11 mod 12 class with refined mod-7 and stretch bounds. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2 ^ m + 1) * (1 + 3 ^ 764) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 764 * ∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i % 15 = 13) →
    (∀ i < L, 1 + f i = 2 ^ (e i) * f (i + 1)) →
    ((range L).filter (fun j => j + 1 < L ∧ e j % 12 = 11 ∧ f j % 480 = 223 ∧
      (f j % 7 = 3 ∨ f j % 7 = 4 ∨ f j % 7 = 5) ∧
      ∃ i < j, j - i ≤ 4 ∧ e i = 3 ∧ f i % 240 = 103 ∧
        ∀ t : ℕ, i ≤ t → t < j → e t % 12 = 3)).card ≤ K

theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨K2 + K3 + 1, ?_⟩
  intro m hm heven P hP hnot3 h41 h7 hbal L f e hnodes hedges
  let S := (range L).filter (fun j => ¬ 3 ∣ e j ∧ ∃ i < j, e i = 3 ∧
    ∀ t : ℕ, i ≤ t → t < j → 3 ∣ e t)
  let S7 := (range L).filter (fun j => j + 1 < L ∧ e j % 12 = 7 ∧ f j % 480 = 223 ∧
    (f j % 7 = 2 ∨ f j % 7 = 3 ∨ f j % 7 = 5) ∧
    ∃ i < j, j - i ≤ 4 ∧ e i = 3 ∧ f i % 240 = 103 ∧
      ∀ t : ℕ, i ≤ t → t < j → e t % 12 = 3)
  let S11 := (range L).filter (fun j => j + 1 < L ∧ e j % 12 = 11 ∧ f j % 480 = 223 ∧
    (f j % 7 = 3 ∨ f j % 7 = 4 ∨ f j % 7 = 5) ∧
    ∃ i < j, j - i ≤ 4 ∧ e i = 3 ∧ f i % 240 = 103 ∧
      ∀ t : ℕ, i ≤ t → t < j → e t % 12 = 3)
  have hprimeNodes : ∀ i ≤ L, (f i).Prime ∧ f i % 15 = 13 := fun i hi =>
    ⟨(hP (f i) (hnodes i hi).1).1, (hnodes i hi).2⟩
  have hsub : S ⊆ insert (L - 1) (S7 ∪ S11) := by
    intro j hj
    obtain ⟨hjR, hnd3, hex⟩ := mem_filter.mp hj
    have hjL : j < L := mem_range.mp hjR
    by_cases hnext : j + 1 < L
    · obtain ⟨hmod12, h480, ⟨i, hij, hdiff, hei3, hfi240, hint, hfi7, hsum7, hfj5⟩, hnf⟩ :=
        h1 L f e hprimeNodes hedges j hjL hnd3 hex
      obtain ⟨hne4, hne2⟩ := hnf hnext
      have hsub1 : 1 ≤ j - i := Nat.le_sub_of_add_le' hij
      apply mem_insert_of_mem
      apply mem_union.mpr
      rcases hmod12 with h7m | h11m
      · left
        refine mem_filter.mpr ⟨hjR, hnext, h7m, h480,
          mod7_branch_7 hfi7 hsub1 hsum7 hfj5 (hne4 h7m),
          i, hij, hdiff, hei3, hfi240, hint⟩
      · right
        refine mem_filter.mpr ⟨hjR, hnext, h11m, h480,
          mod7_branch_11 hfi7 hsub1 hsum7 hfj5 (hne2 h11m),
          i, hij, hdiff, hei3, hfi240, hint⟩
    · have hjeq : j = L - 1 := Nat.eq_sub_of_add_eq (Nat.le_antisymm hjL (Nat.not_lt.mp hnext))
      exact mem_insert.mpr (Or.inl hjeq)
  have hc1 : S.card ≤ (insert (L - 1) (S7 ∪ S11)).card := card_le_card hsub
  have hc2 : (insert (L - 1) (S7 ∪ S11)).card ≤ (S7 ∪ S11).card + 1 := card_insert_le _ _
  have hc3 : (S7 ∪ S11).card ≤ S7.card + S11.card := card_union_le S7 S11
  have h7le : S7.card ≤ K2 := hK2 m hm heven P hP hnot3 h41 h7 hbal L f e hnodes hedges
  have h11le : S11.card ≤ K3 := hK3 m hm heven P hP hnot3 h41 h7 hbal L f e hnodes hedges
  exact (hc1.trans hc2).trans (Nat.add_le_add_right (hc3.trans (Nat.add_le_add h7le h11le)) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1_H1_R1
