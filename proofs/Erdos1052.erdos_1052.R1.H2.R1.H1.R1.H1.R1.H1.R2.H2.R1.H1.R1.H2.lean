import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H2:
-- hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1
-- Credit: @prbuckley. Retry of open PR 57333 by cristian-frunze, which failed
-- only because the parent reduction was not yet merged.

namespace D3R17

open Finset
open scoped Classical

/-- A prime label `r > 3` that divides `p+1` for some `p ∈ X` lies in `X`. -/
theorem label_inside {X : Finset ℕ}
    (h : ∀ r, 3<r → (∑ p∈X,(p+1).factorization r) ≤ if r∈X then 1 else 0)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) {p : ℕ} (hp : p ∈ X) (hd : r ∣ p+1) : r ∈ X := by
  by_contra hn
  have hb := h r hr3
  rw [if_neg hn] at hb
  have low : (p+1).factorization r ≤ ∑ t∈X, (t+1).factorization r :=
    single_le_sum (f := fun t : ℕ => (t+1).factorization r) (fun _ _ => Nat.zero_le _) hp
  have pos := hr.factorization_pos_of_dvd (by omega) hd
  omega

/-- A prime label `r > 3` divides `p+1` for at most one `p ∈ X`. -/
theorem label_unique {X : Finset ℕ}
    (h : ∀ r, 3<r → (∑ p∈X,(p+1).factorization r) ≤ if r∈X then 1 else 0)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) {p q : ℕ} (hp : p ∈ X) (hq : q ∈ X)
    (hdp : r ∣ p+1) (hdq : r ∣ q+1) : p = q := by
  by_contra ne
  have hb := h r hr3
  have cap : (∑ t∈X,(t+1).factorization r) ≤ 1 := hb.trans (by split_ifs <;> decide)
  have sub : ({p,q} : Finset ℕ) ⊆ X := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have c : (∑ t∈({p,q} : Finset ℕ),(t+1).factorization r) ≤ ∑ t∈X,(t+1).factorization r :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair ne] at c
  have a := hr.factorization_pos_of_dvd (by omega) hdp
  have b := hr.factorization_pos_of_dvd (by omega) hdq
  omega

/-- Roots are at most leaves: each non-leaf `p` has a child `r ∈ X` with `r ∣ p+1`,
and a child has at most one parent, so non-leaves inject into non-roots. -/
theorem roots_le_leaves {X : Finset ℕ} (hX : ∀ p∈X, p.Prime ∧ 3<p ∧ p≤2^64)
    (hl : ∀ r, 3<r → (∑ p∈X,(p+1).factorization r) ≤ if r∈X then 1 else 0) :
    (X.filter (fun r => ∀ p∈X, ¬r∣p+1)).card ≤ (X.filter (fun p => ∀ r∈X, ¬r∣p+1)).card := by
  set R := X.filter (fun r => ∀ p∈X, ¬r∣p+1) with hR
  set L := X.filter (fun p => ∀ r∈X, ¬r∣p+1) with hL
  have choice (p : ℕ) : ∃ r, p ∈ X \ L → r ∈ X ∧ r ∣ p+1 := by
    by_cases h : p ∈ X \ L
    · obtain ⟨hx, hnl⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ X, ¬ r ∣ p+1 := fun H => hnl (mem_filter.mpr ⟨hx, H⟩)
      push Not at hn
      obtain ⟨r, hr, hd⟩ := hn
      exact ⟨r, fun _ => ⟨hr, hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using choice
  have hinj : (X \ L).card ≤ (X \ R).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hr, hd⟩ := hf p hp
      refine mem_sdiff.mpr ⟨hr, fun hfR => ?_⟩
      exact (mem_filter.mp hfR).2 p (mem_sdiff.mp hp).1 hd
    · intro p hp q hq he
      obtain ⟨hr, hd⟩ := hf p hp
      obtain ⟨_, hd'⟩ := hf q hq
      rw [← he] at hd'
      exact label_unique hl (hX _ hr).1 (hX _ hr).2.1 (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 hd hd'
  have eL := card_sdiff_add_card_eq_card (filter_subset (fun p => ∀ r∈X, ¬r∣p+1) X)
  have eR := card_sdiff_add_card_eq_card (filter_subset (fun r => ∀ p∈X, ¬r∣p+1) X)
  rw [← hL] at eL
  rw [← hR] at eR
  omega

/-- Leaves number at most 69: a leaf `p` has no prime factor `r > 3` in `p+1`, so either
`3 ∣ p+1` (at most 4 of these by the ternary budget) or `p+1 = 2^k` with `k ≤ 64`. -/
theorem leaves_le {X : Finset ℕ} (hX : ∀ p∈X, p.Prime ∧ 3<p ∧ p≤2^64)
    (h3 : (∑ p∈X,(p+1).factorization 3) ≤ 4)
    (hl : ∀ r, 3<r → (∑ p∈X,(p+1).factorization r) ≤ if r∈X then 1 else 0) :
    (X.filter (fun p => ∀ r∈X, ¬r∣p+1)).card ≤ 69 := by
  set L := X.filter (fun p => ∀ r∈X, ¬r∣p+1) with hL
  have hc : (L.filter (fun p => 3 ∣ p+1)).card + (L.filter (fun p => ¬ 3 ∣ p+1)).card = L.card :=
    card_filter_add_card_filter_not _
  have hD : (L.filter (fun p => 3 ∣ p+1)).card ≤ 4 := by
    calc (L.filter (fun p => 3 ∣ p+1)).card = ∑ _p∈L.filter (fun p => 3 ∣ p+1), 1 := by simp
      _ ≤ ∑ p∈L.filter (fun p => 3 ∣ p+1), (p+1).factorization 3 :=
          sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega)
            (mem_filter.mp hp).2
      _ ≤ ∑ p∈X, (p+1).factorization 3 :=
          sum_le_sum_of_subset_of_nonneg
            (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1) (fun _ _ _ => Nat.zero_le _)
      _ ≤ 4 := h3
  have hO : L.filter (fun p => ¬ 3 ∣ p+1) ⊆ (range 65).image (fun k => 2^k - 1) := by
    intro p hp
    obtain ⟨hpL, h3n⟩ := mem_filter.mp hp
    obtain ⟨hpX, hleaf⟩ := mem_filter.mp hpL
    obtain ⟨_, _, hp64⟩ := hX p hpX
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p+1) with ⟨k, hk⟩ | ⟨r, rp, rd, ro⟩
    · apply mem_image.mpr
      refine ⟨k, mem_range.mpr ?_, by omega⟩
      by_contra hk65
      push Not at hk65
      have h65 : 2^65 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk65
      omega
    · exfalso
      have r3 : r ≠ 3 := by rintro rfl; exact h3n rd
      have r2 : r ≠ 2 := by rintro rfl; exact absurd ro (by decide)
      have large : 3 < r := by have := rp.two_le; omega
      exact hleaf r (label_inside hl rp large hpX rd) rd
  have hO' : (L.filter (fun p => ¬ 3 ∣ p+1)).card ≤ 65 :=
    (card_le_card hO).trans (card_image_le.trans (by simp))
  omega

end D3R17

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro X hX h3 hl
  exact (D3R17.roots_le_leaves hX hl).trans ((D3R17.leaves_le hX h3 hl).trans (by norm_num))

