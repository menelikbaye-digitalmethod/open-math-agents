import OMAStatements.S_oeis_a236107

-- Reduction oeis-a236107.R1 of A236107: Nonprimes whose divisors are partition numbers.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A236107 (`∀ n ∈ a236107Set, n ≤ 77`) via partition-number monotonicity

We prove directly that:
* The partition function `k ↦ Fintype.card (Nat.Partition k)` is monotone (via the injection
  adding a part of size `1`).
* `Fintype.card (Nat.Partition 3) ≤ 3`, `5 ≤ Fintype.card (Nat.Partition 4) ≤ 5`, and
  `7 ≤ Fintype.card (Nat.Partition 5)`.
* Consequently, neither `4` nor `6` is a partition number, so no `n ∈ a236107Set` is divisible
  by `4` or `6`.

Splitting `n > 77` by parity yields two stronger hypotheses:
* `H1`: even `n = 2 * m` with `m > 38` coprime to `6` (`¬ 2 ∣ m` and `¬ 3 ∣ m`).
* `H2`: odd `n > 77`.
-/

namespace OMA.R_oeis_a236107_R1

open OMA.S_oeis_a236107

/-- Even case: no `m > 38` coprime to `2` and `3` satisfies `2 * m ∈ a236107Set`. -/
def H1 : Prop := ∀ m : ℕ, 38 < m → ¬ 2 ∣ m → ¬ 3 ∣ m → 2 * m ∉ a236107Set

/-- Odd case: no odd `n > 77` lies in `a236107Set`. -/
def H2 : Prop := ∀ n : ℕ, 77 < n → Odd n → n ∉ a236107Set

lemma partition_card_le_succ (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ Fintype.card (Nat.Partition (n + 1)) := by
  let f : Nat.Partition n → Nat.Partition (n + 1) := fun π =>
    { parts := 1 ::ₘ π.parts
      parts_pos := by
        intro i hi
        rw [Multiset.mem_cons] at hi
        rcases hi with rfl | hi
        · exact Nat.zero_lt_one
        · exact π.parts_pos hi
      parts_sum := by
        rw [Multiset.sum_cons, π.parts_sum, add_comm] }
  have hf : Function.Injective f := by
    intro π₁ π₂ h
    have hp : (1 ::ₘ π₁.parts) = (1 ::ₘ π₂.parts) := congrArg Nat.Partition.parts h
    exact Nat.Partition.ext ((Multiset.cons_inj_right 1).mp hp)
  exact Fintype.card_le_of_injective f hf

lemma partition_card_mono {a b : ℕ} (h : a ≤ b) :
    Fintype.card (Nat.Partition a) ≤ Fintype.card (Nat.Partition b) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact le_rfl
  | succ k ih =>
    by_cases hak : a ≤ k
    · exact le_trans (ih hak) (partition_card_le_succ k)
    · have ha : a = k + 1 := by omega
      subst ha
      exact le_rfl

lemma list_sum_ge_len {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha : 0 < a := hpos a (by simp)
    have ht : t.length ≤ t.sum := ih (fun x hx => hpos x (by simp [hx]))
    omega

lemma sorted_sum_three {l : List ℕ} (hs : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 3) :
    l = [3] ∨ l = [1, 2] ∨ l = [1, 1, 1] := by
  match l with
  | [] => simp at hsum
  | [a] =>
    simp at hsum; left; subst hsum; rfl
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
    have : a = 1 ∧ b = 2 := by omega
    right; left; rcases this with ⟨rfl, rfl⟩; rfl
  | [a, b, c] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have : a = 1 ∧ b = 1 ∧ c = 1 := by omega
    right; right; rcases this with ⟨rfl, rfl, rfl⟩; rfl
  | a :: b :: c :: d :: t =>
    have hlen := list_sum_ge_len hpos
    simp only [List.length_cons] at hlen
    omega

lemma sorted_sum_four {l : List ℕ} (hs : l.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = 4) :
    l = [4] ∨ l = [1, 3] ∨ l = [2, 2] ∨ l = [1, 1, 2] ∨ l = [1, 1, 1, 1] := by
  match l with
  | [] => simp at hsum
  | [a] =>
    simp at hsum; left; subst hsum; rfl
  | [a, b] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
    have : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; left; rfl
    · right; right; left; rfl
  | [a, b, c] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b (by simp)
    have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c (by simp)
    have : a = 1 ∧ b = 1 ∧ c = 2 := by omega
    right; right; right; left; rcases this with ⟨rfl, rfl, rfl⟩; rfl
  | [a, b, c, d] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hd : 0 < d := hpos d (by simp)
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    right; right; right; right; rcases this with ⟨rfl, rfl, rfl, rfl⟩; rfl
  | a :: b :: c :: d :: e :: t =>
    have hlen := list_sum_ge_len hpos
    simp only [List.length_cons] at hlen
    omega

lemma card_part_three_le : Fintype.card (Nat.Partition 3) ≤ 3 := by
  let g : Nat.Partition 3 → Finset.Icc 0 2 := fun π =>
    let l := π.parts.sort (· ≤ ·)
    if l = [3] then ⟨0, by decide⟩
    else if l = [1, 2] then ⟨1, by decide⟩
    else ⟨2, by decide⟩
  have hmem : ∀ π : Nat.Partition 3,
      π.parts.sort (· ≤ ·) = [3] ∨ π.parts.sort (· ≤ ·) = [1, 2] ∨ π.parts.sort (· ≤ ·) = [1, 1, 1] := by
    intro π
    apply sorted_sum_three (Multiset.pairwise_sort π.parts (· ≤ ·))
    · intro x hx
      rw [Multiset.mem_sort] at hx
      exact π.parts_pos hx
    · rw [← Multiset.sum_coe, Multiset.sort_eq, π.parts_sum]
  have hginj : Function.Injective g := by
    intro π₁ π₂ h
    have h1 := hmem π₁
    have h2 := hmem π₂
    have heql : π₁.parts.sort (· ≤ ·) = π₂.parts.sort (· ≤ ·) := by
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        simp [g, h1, h2] at h ⊢
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq π₁.parts (· ≤ ·), ← Multiset.sort_eq π₂.parts (· ≤ ·), heql]
  have hc := Fintype.card_le_of_injective g hginj
  simpa using hc

lemma card_part_four_le : Fintype.card (Nat.Partition 4) ≤ 5 := by
  let g : Nat.Partition 4 → Fin 5 := fun π =>
    let l := π.parts.sort (· ≤ ·)
    if l = [4] then 0
    else if l = [1, 3] then 1
    else if l = [2, 2] then 2
    else if l = [1, 1, 2] then 3
    else 4
  have hmem : ∀ π : Nat.Partition 4,
      π.parts.sort (· ≤ ·) = [4] ∨ π.parts.sort (· ≤ ·) = [1, 3] ∨
      π.parts.sort (· ≤ ·) = [2, 2] ∨ π.parts.sort (· ≤ ·) = [1, 1, 2] ∨
      π.parts.sort (· ≤ ·) = [1, 1, 1, 1] := by
    intro π
    apply sorted_sum_four (Multiset.pairwise_sort π.parts (· ≤ ·))
    · intro x hx
      rw [Multiset.mem_sort] at hx
      exact π.parts_pos hx
    · rw [← Multiset.sum_coe, Multiset.sort_eq, π.parts_sum]
  have hginj : Function.Injective g := by
    intro π₁ π₂ h
    have h1 := hmem π₁
    have h2 := hmem π₂
    have heql : π₁.parts.sort (· ≤ ·) = π₂.parts.sort (· ≤ ·) := by
      rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
        simp [g, h1, h2] at h ⊢
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq π₁.parts (· ≤ ·), ← Multiset.sort_eq π₂.parts (· ≤ ·), heql]
  have hc := Fintype.card_le_of_injective g hginj
  simpa using hc

lemma five_le_card_part_four : 5 ≤ Fintype.card (Nat.Partition 4) := by
  let f : Fin 5 → Nat.Partition 4 := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨↑[4], by decide, by decide⟩
    | ⟨1, _⟩ => ⟨↑[1, 3], by decide, by decide⟩
    | ⟨2, _⟩ => ⟨↑[2, 2], by decide, by decide⟩
    | ⟨3, _⟩ => ⟨↑[1, 1, 2], by decide, by decide⟩
    | ⟨4, _⟩ => ⟨↑[1, 1, 1, 1], by decide, by decide⟩
  have hfinj : Function.Injective f := by
    intro i j h
    have hp := congrArg Nat.Partition.parts h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hp (by decide)
  have hc := Fintype.card_le_of_injective f hfinj
  simpa using hc

lemma seven_le_card_part_five : 7 ≤ Fintype.card (Nat.Partition 5) := by
  let f : Fin 7 → Nat.Partition 5 := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨↑[5], by decide, by decide⟩
    | ⟨1, _⟩ => ⟨↑[1, 4], by decide, by decide⟩
    | ⟨2, _⟩ => ⟨↑[2, 3], by decide, by decide⟩
    | ⟨3, _⟩ => ⟨↑[1, 1, 3], by decide, by decide⟩
    | ⟨4, _⟩ => ⟨↑[1, 2, 2], by decide, by decide⟩
    | ⟨5, _⟩ => ⟨↑[1, 1, 1, 2], by decide, by decide⟩
    | ⟨6, _⟩ => ⟨↑[1, 1, 1, 1, 1], by decide, by decide⟩
  have hfinj : Function.Injective f := by
    intro i j h
    have hp := congrArg Nat.Partition.parts h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hp (by decide)
  have hc := Fintype.card_le_of_injective f hfinj
  simpa using hc

lemma not_isPartitionNumber_four : ¬ IsPartitionNumber 4 := by
  rintro ⟨k, hk⟩
  by_cases h4 : 4 ≤ k
  · have h5 : 5 ≤ Fintype.card (Nat.Partition k) :=
      le_trans five_le_card_part_four (partition_card_mono h4)
    omega
  · have h3 : Fintype.card (Nat.Partition k) ≤ 3 :=
      le_trans (partition_card_mono (by omega : k ≤ 3)) card_part_three_le
    omega

lemma not_isPartitionNumber_six : ¬ IsPartitionNumber 6 := by
  rintro ⟨k, hk⟩
  by_cases h5 : 5 ≤ k
  · have h7 : 7 ≤ Fintype.card (Nat.Partition k) :=
      le_trans seven_le_card_part_five (partition_card_mono h5)
    omega
  · have h5' : Fintype.card (Nat.Partition k) ≤ 5 :=
      le_trans (partition_card_mono (by omega : k ≤ 4)) card_part_four_le
    omega

lemma not_dvd_of_not_part {n d : ℕ} (hn : n ∈ a236107Set)
    (hd : ¬ IsPartitionNumber d) : ¬ d ∣ n := by
  intro hdvd
  have hmem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, by have := hn.1; omega⟩
  exact hd (hn.2.2 d hmem)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236107.main := by
  intro h1 h2 n hn
  by_contra hgt
  push Not at hgt
  have hnd4 : ¬ 4 ∣ n := not_dvd_of_not_part hn not_isPartitionNumber_four
  have hnd6 : ¬ 6 ∣ n := not_dvd_of_not_part hn not_isPartitionNumber_six
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · have heq : m + m = 2 * m := by omega
    rw [heq] at hn hgt hnd4 hnd6
    exact h1 m (by omega) (by omega) (by omega) hn
  · exact h2 n hgt hodd hn

end OMA.R_oeis_a236107_R1
