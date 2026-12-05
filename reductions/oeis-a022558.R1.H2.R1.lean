import OMAReductions.R_oeis_a022558_R1
import Mathlib

/-!
Reduction oeis-a022558.R1.H2.R1 of step oeis-a022558.R1.H2. Credit: @markgoho

Write C for the permutations avoiding 2143 and 415263.
* h n w counts the p in C of length n whose first w entries increase (0 if w > n).
* u l m w counts the p in C of length l + 1 + m with last value l, values below l in
  increasing order of position, first entry nonzero when 0 < l, and first w entries increasing.
H1 (gluing along the last value), H2 (the values u 0 and u 1), H3 (a linear law in l),
H4 (algebra: these relations determine h and force the recurrence).
H1, H2, H3 were checked by brute force for every case with total length at most 10, and the
recursion of H4 reproduces the recurrence through length 22 by computation (an equivalent form
through 45). None of the four is proved in this file.
-/

namespace OMA.R_oeis_a022558_R1_H2_R1

def H1 : Prop :=
  ∀ (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ),
    (∀ n w : ℕ, h n w = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ l m w : ℕ, u l m w = (Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j))

def H2 : Prop :=
  ∀ (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ),
    (∀ n w : ℕ, h n w = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ l m w : ℕ, u l m w = (Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1))

def H3 : Prop :=
  ∀ (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ),
    (∀ n w : ℕ, h n w = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ l m w : ℕ, u l m w = (Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) →
    (∀ l m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w))

def H4 : Prop :=
  ∀ (h : ℕ → ℕ → ℤ) (u : ℕ → ℕ → ℕ → ℤ),
    h 0 0 = 1 → (∀ n w : ℕ, n < w → h n w = 0) →
    (∀ n w : ℕ, h (n + 1) w = (if w = n + 1 then 1 else h n w) +
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (k + 1), (h k l - h k (l + 1)) *
        ∑ j ∈ Finset.range (l + 1), u (l - j) (n - k) (w - j)) →
    (∀ m w : ℕ, 1 ≤ m → u 0 m w = h m w ∧ u 1 m w = h (m + 1) w - h m (w - 1)) →
    (∀ l m w : ℕ,
      ∑ j ∈ Finset.range m, h (j + 1) 0 * (u (l + 1) (m - j) w - u 1 (m - j) w) =
        ∑ j ∈ Finset.range m, (h (j + 2) 0 - h (j + 1) 0) * (u l (m - j) w - u 0 (m - j) w)) →
    ∀ k : ℕ, ((k : ℤ) + 4) * h (k + 4) 0 = (7 * k + 6) * h (k + 3) 0 + (8 * k + 28) * h (k + 2) 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a022558_R1.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ → ℤ, (∀ n w : ℕ, h n w = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} : ℤ)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℕ → ℕ → ℤ, (∀ l m w : ℕ, u l m w = (Nat.card {p : Equiv.Perm (Fin (l + 1 + m)) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          (∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
          (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
          (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧
          w ≤ l + 1 + m ∧ ∀ i j : Fin (l + 1 + m), i < j → j.val < w → p i < p j} : ℤ)) := ⟨_, fun _ _ _ => rfl⟩
  have key : ∀ n : ℕ, h n 0 = (Nat.card {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3]} : ℤ) := by
    intro n
    rw [hh n 0]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight ?_))
    intro p
    constructor
    · rintro ⟨a, b, _⟩
      exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      exact ⟨a, b, Nat.zero_le _, fun i j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have h00 : h 0 0 = 1 := by
    rw [key 0]
    have hall : ∀ p : Equiv.Perm (Fin 0), OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] := by
      intro p
      constructor <;> · rintro ⟨f, _⟩; exact (f 0).elim0
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
    simp
  have hbig : ∀ n w : ℕ, n < w → h n w = 0 := by
    intro n w hnw
    rw [hh n w]
    have : IsEmpty {p : Equiv.Perm (Fin n) //
        OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
          OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
          w ≤ n ∧ ∀ i j : Fin (n), i < j → j.val < w → p i < p j} :=
      ⟨fun p => absurd p.2.2.2.1 (by omega)⟩
    simp
  have hk := h4 h u h00 hbig (h1 h u hh hu) (h2 h u hh hu) (h3 h u hh hu) k
  rw [key, key, key] at hk
  exact_mod_cast hk

end OMA.R_oeis_a022558_R1_H2_R1
