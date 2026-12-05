import OMAStatements.S_oeis_a212294
import Mathlib

/-!
The identity a(n) = n + 4 for n > 5 is equivalent to a finite list of small
non-sums together with the claim that every integer at least 10 is a sum of
distinct twin primes. This file proves the list: the only twin primes below 11
are 3, 5 and 7, and their distinct subset sums are 0, 3, 5, 7, 8, 10, 12 and 15.
In particular 1, 2, 4, 6 and 9 are not representable, while 0, 3, 5, 7 and 8
are. The mid-range 10 through 65 (a finite subset-sum check) and the infinite
tail n > 65 are left as hypotheses. The bridge from those two statements plus
the small list to the original enumeration is proved below.
-/

namespace OMA.R_oeis_a212294_R1

open OMA.S_oeis_a212294
open Classical

/-- Every integer from 10 through 65 is a sum of distinct twin primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 65 → isSum n

/-- Every integer greater than 65 is a sum of distinct twin primes. -/
def H2 : Prop :=
  ∀ n : ℕ, 65 < n → isSum n

lemma twin_three : isTwinPrime 3 := by
  unfold isTwinPrime
  decide

lemma twin_five : isTwinPrime 5 := by
  unfold isTwinPrime
  decide

lemma twin_seven : isTwinPrime 7 := by
  unfold isTwinPrime
  decide

lemma isSum_of_set (s : Finset ℕ) (hs : ∀ p ∈ s, isTwinPrime p) :
    isSum (∑ p ∈ s, p) :=
  ⟨s, hs, rfl⟩

lemma isSum_zero : isSum 0 :=
  isSum_of_set ∅ (by intro p hp; cases hp)

lemma isSum_three : isSum 3 := by
  convert isSum_of_set {3} (by intro p hp; simp at hp; subst hp; exact twin_three)
  simp

lemma isSum_five : isSum 5 := by
  convert isSum_of_set {5} (by intro p hp; simp at hp; subst hp; exact twin_five)
  simp

lemma isSum_seven : isSum 7 := by
  convert isSum_of_set {7} (by intro p hp; simp at hp; subst hp; exact twin_seven)
  simp

lemma isSum_eight : isSum 8 := by
  convert isSum_of_set {3, 5} (by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl
    · exact twin_three
    · exact twin_five)
  decide

lemma lt_eleven_of_mem {s : Finset ℕ} {p : ℕ} (hp : p ∈ s)
    (hsum : (∑ q ∈ s, q) < 11) : p < 11 := by
  have : p ≤ ∑ q ∈ s, q :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hp
  omega

lemma twin_lt_eleven {p : ℕ} (ht : isTwinPrime p) (hp : p < 11) :
    p = 3 ∨ p = 5 ∨ p = 7 := by
  unfold isTwinPrime at ht
  interval_cases p <;> simp [Nat.Prime] at ht <;> tauto

lemma subset_in_357 {s : Finset ℕ} (hs : ∀ p ∈ s, isTwinPrime p)
    (hsum : (∑ q ∈ s, q) < 11) :
    s ⊆ ({3, 5, 7} : Finset ℕ) := by
  intro p hp
  have hp11 := lt_eleven_of_mem hp hsum
  have := twin_lt_eleven (hs p hp) hp11
  simp
  tauto

lemma sums_of_357 :
    (({3, 5, 7} : Finset ℕ).powerset.image fun t => ∑ p ∈ t, p) =
      ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) := by
  decide

lemma isSum_small_iff {m : ℕ} (hm : m < 11) :
    isSum m ↔ m ∈ ({0, 3, 5, 7, 8, 10} : Finset ℕ) := by
  constructor
  · intro h
    obtain ⟨s, hs, hsum⟩ := h
    have hsub := subset_in_357 hs (hsum.symm ▸ hm)
    have him : (∑ p ∈ s, p) ∈ (({3, 5, 7} : Finset ℕ).powerset.image fun t => ∑ p ∈ t, p) := by
      exact Finset.mem_image.2 ⟨s, Finset.mem_powerset.2 hsub, rfl⟩
    rw [sums_of_357] at him
    have hmem : m ∈ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) := by rwa [← hsum]
    have : m ≠ 12 ∧ m ≠ 15 := by omega
    simp [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    tauto
  · intro h
    simp at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isSum_zero
    · exact isSum_three
    · exact isSum_five
    · exact isSum_seven
    · exact isSum_eight
    · exact isSum_of_set {3, 7} (by
        intro p hp
        simp at hp
        rcases hp with rfl | rfl
        · exact twin_three
        · exact twin_seven)

lemma not_isSum_small :
    ¬ isSum 1 ∧ ¬ isSum 2 ∧ ¬ isSum 4 ∧ ¬ isSum 6 ∧ ¬ isSum 9 := by
  constructor
  · intro h; have := (isSum_small_iff (by decide : 1 < 11)).1 h; simp at this
  constructor
  · intro h; have := (isSum_small_iff (by decide : 2 < 11)).1 h; simp at this
  constructor
  · intro h; have := (isSum_small_iff (by decide : 4 < 11)).1 h; simp at this
  constructor
  · intro h; have := (isSum_small_iff (by decide : 6 < 11)).1 h; simp at this
  · intro h; have := (isSum_small_iff (by decide : 9 < 11)).1 h; simp at this

lemma count_below_ten :
    Nat.count isSum 10 = 5 := by
  rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
    Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ,
    Nat.count_zero]
  have h0 : isSum 0 := isSum_zero
  have h3 : isSum 3 := isSum_three
  have h5 : isSum 5 := isSum_five
  have h7 : isSum 7 := isSum_seven
  have h8 : isSum 8 := isSum_eight
  have ⟨n1, n2, n4, n6, n9⟩ := not_isSum_small
  simp [h0, h3, h5, h7, h8, n1, n2, n4, n6, n9]

lemma all_ge_ten (h1 : H1) (h2 : H2) : ∀ n : ℕ, 10 ≤ n → isSum n := by
  intro n hn
  by_cases hle : n ≤ 65
  · exact h1 n hn hle
  · exact h2 n (by omega)

lemma count_ge_ten (h1 : H1) (h2 : H2) (t : ℕ) (ht : 10 ≤ t) :
    Nat.count isSum t = t - 5 := by
  induction t, ht using Nat.le_induction with
  | base =>
    exact count_below_ten
  | succ t ht ih =>
    rw [Nat.count_succ]
    have his : isSum t := all_ge_ten h1 h2 t ht
    simp [his, ih]
    omega

lemma nth_formula (h1 : H1) (h2 : H2) {t : ℕ} (ht : 10 ≤ t) :
    Nat.nth isSum (t - 5) = t := by
  have hcnt := count_ge_ten h1 h2 t ht
  have : isSum t := all_ge_ten h1 h2 t ht
  have := Nat.nth_count this
  rw [hcnt] at this
  exact this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212294.main := by
  intro h1 h2 n hn
  unfold a
  have hn6 : 6 ≤ n := Nat.succ_le_of_lt hn
  have ht : 10 ≤ n + 4 := by omega
  have hnth := nth_formula h1 h2 ht
  have : n - 1 = (n + 4) - 5 := by omega
  rw [this]
  exact hnth

end OMA.R_oeis_a212294_R1
