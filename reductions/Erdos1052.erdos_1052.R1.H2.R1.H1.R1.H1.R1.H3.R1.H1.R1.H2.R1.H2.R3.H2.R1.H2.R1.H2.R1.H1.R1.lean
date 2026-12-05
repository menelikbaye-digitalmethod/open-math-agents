import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Classify transitions from a doubling link to a deep link in the 1 modulo 15
chain for the fixed 3^764 unitary balance with 41 and 7 in the simple prime
support. Since 7 divides 41 + 1 and 41 divides 1 + 3^764, squarefree support
excludes residue 6 modulo 7 away from 41 and residue 40 modulo 41 throughout
the support. Combining this with the modulo 480 and modulo 960 congruences on
a doubling-to-deep transition splits the count into three sharper exponent
regimes: exponent 5, exponent 9, and exponent at least 13.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Nat Finset
open scoped BigOperators Classical

/-- Local congruence and support exclusions for doubling-to-deep transitions
in the 3^764 unitary balance with 41 and 7 in P. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    (∀ p ∈ P, p ≠ 41 → p % 7 ≠ 6) ∧
    (∀ p ∈ P, p % 41 ≠ 40) ∧
    ∀ x y z e : ℕ, x ∈ P → y ∈ P → z ∈ P →
      x % 15 = 1 → y % 15 = 1 → z % 15 = 1 →
      1 + x = 2 * y → 1 + y = 2^e * z → e ≠ 1 →
      5 ≤ e ∧ e % 4 = 1 ∧ x % 960 = 61 ∧ y % 480 = 31 ∧
      x % 7 ≠ 4 ∧ y % 7 ≠ 4 ∧
      (e % 3 = 0 → y % 7 ≠ 5) ∧ (e % 3 = 2 → y % 7 ≠ 2)

/-- Bound transitions into an exponent-5 deep link with sharpened residues. -/
def H2 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i % 15 = 1) →
    (∀ i < L, 1 + f i = 2^(e i) * f (i+1)) →
    ((range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ e (i+1) = 5 ∧
      f i % 960 = 61 ∧ f (i+1) % 480 = 31 ∧
      (f (i+1) % 7 = 1 ∨ f (i+1) % 7 = 3 ∨ f (i+1) % 7 = 5) ∧
      f i % 41 ≠ 40 ∧ f (i+1) % 41 ≠ 40)).card ≤ K

/-- Bound transitions into an exponent-9 deep link with sharpened residues. -/
def H3 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i % 15 = 1) →
    (∀ i < L, 1 + f i = 2^(e i) * f (i+1)) →
    ((range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ e (i+1) = 9 ∧
      f i % 960 = 61 ∧ f (i+1) % 480 = 31 ∧
      (f (i+1) % 7 = 1 ∨ f (i+1) % 7 = 2 ∨ f (i+1) % 7 = 3) ∧
      f i % 41 ≠ 40 ∧ f (i+1) % 41 ≠ 40)).card ≤ K

/-- Bound transitions into a high deep link of exponent at least 13. -/
def H4 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i % 15 = 1) →
    (∀ i < L, 1 + f i = 2^(e i) * f (i+1)) →
    ((range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ 13 ≤ e (i+1) ∧ e (i+1) % 4 = 1 ∧
      f i % 960 = 61 ∧ f (i+1) % 480 = 31 ∧
      f (i+1) % 7 ≠ 4 ∧ f (i+1) % 7 ≠ 6 ∧
      f i % 41 ≠ 40 ∧ f (i+1) % 41 ≠ 40)).card ≤ K

theorem prime_mod_seven_ne_zero_of_mod_fifteen {p : ℕ} (hp : p.Prime) (h15 : p % 15 = 1) :
    p % 7 ≠ 0 := by
  intro h0
  have hd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h0
  rcases (Nat.dvd_prime hp).mp hd with h1 | h7 <;> omega

theorem ne_41_of_mod_15 {x : ℕ} (h : x % 15 = 1) : x ≠ 41 := by
  omega

theorem exp_split {k : ℕ} (h5 : 5 ≤ k) (h4 : k % 4 = 1) : k = 5 ∨ k = 9 ∨ 13 ≤ k := by
  omega

theorem mod_seven_five_cases {x : ℕ} (h0 : x % 7 ≠ 0) (h2 : x % 7 ≠ 2)
    (h4 : x % 7 ≠ 4) (h6 : x % 7 ≠ 6) : x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
  omega

theorem mod_seven_nine_cases {x : ℕ} (h0 : x % 7 ≠ 0) (h4 : x % 7 ≠ 4)
    (h5 : x % 7 ≠ 5) (h6 : x % 7 ≠ 6) : x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 := by
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  rintro hLocal ⟨K2, hK2⟩ ⟨K3, hK3⟩ ⟨K4, hK4⟩
  refine ⟨K2 + K3 + K4, ?_⟩
  intro m hm heven P hP h3 h41 h7 hbal L f e hmem hedge
  obtain ⟨hno6, hno40, htrans⟩ := hLocal m hm heven P hP h3 h41 h7 hbal
  let A := (range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ e (i+1) = 5 ∧
      f i % 960 = 61 ∧ f (i+1) % 480 = 31 ∧
      (f (i+1) % 7 = 1 ∨ f (i+1) % 7 = 3 ∨ f (i+1) % 7 = 5) ∧
      f i % 41 ≠ 40 ∧ f (i+1) % 41 ≠ 40)
  let B := (range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ e (i+1) = 9 ∧
      f i % 960 = 61 ∧ f (i+1) % 480 = 31 ∧
      (f (i+1) % 7 = 1 ∨ f (i+1) % 7 = 2 ∨ f (i+1) % 7 = 3) ∧
      f i % 41 ≠ 40 ∧ f (i+1) % 41 ≠ 40)
  let C := (range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ 13 ≤ e (i+1) ∧ e (i+1) % 4 = 1 ∧
      f i % 960 = 61 ∧ f (i+1) % 480 = 31 ∧
      f (i+1) % 7 ≠ 4 ∧ f (i+1) % 7 ≠ 6 ∧
      f i % 41 ≠ 40 ∧ f (i+1) % 41 ≠ 40)
  have hA : A.card ≤ K2 := hK2 m hm heven P hP h3 h41 h7 hbal L f e hmem hedge
  have hB : B.card ≤ K3 := hK3 m hm heven P hP h3 h41 h7 hbal L f e hmem hedge
  have hC : C.card ≤ K4 := hK4 m hm heven P hP h3 h41 h7 hbal L f e hmem hedge
  clear hbal hLocal hK2 hK3 hK4
  have hsub : (range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ e (i+1) ≠ 1) ⊆ A ∪ (B ∪ C) := by
    intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hiL, hi1L, hei, hei1⟩ := hi
    obtain ⟨hfiP, hfi15⟩ := hmem i hiL.le
    obtain ⟨hfi1P, hfi115⟩ := hmem (i+1) hi1L.le
    obtain ⟨hfi2P, hfi215⟩ := hmem (i+2) hi1L
    have hlink0 : 1 + f i = 2 * f (i+1) := by
      have h0 := hedge i hiL
      rw [hei, pow_one] at h0
      exact h0
    have hlink1 : 1 + f (i+1) = 2^(e (i+1)) * f (i+2) := hedge (i+1) hi1L
    obtain ⟨hge5, hmod4, h960, h480, _, hne4, hmod3_0, hmod3_2⟩ :=
      htrans (f i) (f (i+1)) (f (i+2)) (e (i+1)) hfiP hfi1P hfi2P
        hfi15 hfi115 hfi215 hlink0 hlink1 hei1
    have hne0 : f (i+1) % 7 ≠ 0 :=
      prime_mod_seven_ne_zero_of_mod_fifteen (hP _ hfi1P).1 hfi115
    have hne6 : f (i+1) % 7 ≠ 6 := hno6 _ hfi1P (ne_41_of_mod_15 hfi115)
    have hfi40 : f i % 41 ≠ 40 := hno40 _ hfiP
    have hfi140 : f (i+1) % 41 ≠ 40 := hno40 _ hfi1P
    rcases exp_split hge5 hmod4 with he5 | he9 | he13
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr hiL, hi1L, hei, he5, h960, h480, ?_, hfi40, hfi140⟩
      exact mod_seven_five_cases hne0 (hmod3_2 (by rw [he5])) hne4 hne6
    · apply mem_union_right
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr hiL, hi1L, hei, he9, h960, h480, ?_, hfi40, hfi140⟩
      exact mod_seven_nine_cases hne0 hne4 (hmod3_0 (by rw [he9])) hne6
    · apply mem_union_right
      apply mem_union_right
      exact mem_filter.mpr ⟨mem_range.mpr hiL, hi1L, hei, he13, hmod4, h960, h480,
        hne4, hne6, hfi40, hfi140⟩
  calc ((range L).filter (fun i => i+1 < L ∧ e i = 1 ∧ e (i+1) ≠ 1)).card
      ≤ (A ∪ (B ∪ C)).card := card_le_card hsub
    _ ≤ A.card + (B ∪ C).card := card_union_le A (B ∪ C)
    _ ≤ A.card + (B.card + C.card) := Nat.add_le_add_left (card_union_le B C) A.card
    _ ≤ K2 + K3 + K4 := by omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
