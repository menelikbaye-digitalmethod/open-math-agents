import OMAReductions.R_oeis_a217157_R1
import Mathlib

/-!
# Step oeis-a217157.R1.H3: 11 of its 26 residue classes modulo 1000

For the classes 541, 589, 595, 605, 645, 675, 682, 696, 702, 709, 795 a finite digit tree closes the claim: lift the residue one decimal
digit at a time until some power `r ^ k` with `k ≤ 15` shows two equal adjacent digits inside the
digits already fixed. Every branch of these classes closes within six lifts, and the lemma
`chk_sound` transfers this to every integer in the class.

The other 15 classes are left as the hypotheses `H1` and `H2`. In a numerical test the same tree
closes the class 695 too, but its single kernel check exceeded the time limit; for the other 14
classes the tree did not close within the limits of the test.
-/

namespace OMA.R_oeis_a217157_R1_H3_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)

/-- First half of the residue classes that the digit tree does not close. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([525, 545, 547, 568, 575, 581, 624, 625] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

/-- Second half of the residue classes that the digit tree does not close. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([626, 681, 695, 705, 725, 745, 746] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

theorem low_digit (N M d i : ℕ) (h : N % 10 ^ d = M % 10 ^ d) (hi : i < d) :
    N / 10 ^ i % 10 = M / 10 ^ i % 10 := by
  have key : ∀ X : ℕ, X % 10 ^ d / 10 ^ i % 10 = X / 10 ^ i % 10 := by
    intro X
    have hd : 10 ^ d = 10 ^ i * 10 ^ (d - i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hd, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))
  rw [← key N, ← key M, h]

theorem digit_eq (m i : ℕ) (h : i < (Nat.digits 10 m).length) :
    (Nat.digits 10 m)[i] = m / 10 ^ i % 10 := by
  rw [← List.getD_eq_getElem _ 0 h]
  exact Nat.getD_digits m i (by norm_num)

theorem settled_sound (d r n : ℕ) (h : ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) = true)
    (hle : r ≤ n)
    (hmod : n % 10 ^ d = r % 10 ^ d) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k) := by
  rw [List.any_eq_true] at h
  obtain ⟨j, hj, h⟩ := h
  rw [List.any_eq_true] at h
  obtain ⟨i, hi, h⟩ := h
  rw [List.mem_range] at hj hi
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨hlong, heq⟩ := h
  have hpow : n ^ (j + 1) % 10 ^ d = r ^ (j + 1) % 10 ^ d := Nat.ModEq.pow (j + 1) hmod
  have hlen : i + 1 < (Nat.digits 10 (n ^ (j + 1))).length := by
    rw [Nat.lt_digits_length_iff (by norm_num)]
    exact hlong.trans (Nat.pow_le_pow_left hle (j + 1))
  refine ⟨j + 1, by omega, by omega, i, hlen, ?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hlen,
    low_digit _ _ d i hpow (by omega), low_digit _ _ d (i + 1) hpow (by omega)]
  exact heq

/-- Soundness of the digit tree: the residue `r` modulo `10 ^ d` is settled, or all ten lifts are. -/
theorem chk_sound (f : ℕ) : ∀ d r : ℕ, (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    f : ℕ → ℕ → Bool) d r = true → r < 10 ^ d → ∀ n : ℕ, n % 10 ^ d = r →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k) := by
  induction f with
  | zero =>
    intro d r h hr n hn
    refine settled_sound d r n h (hn ▸ Nat.mod_le _ _) ?_
    rw [hn, Nat.mod_eq_of_lt hr]
  | succ f ih =>
    intro d r h hr n hn
    simp only [Bool.or_eq_true (a := _)] at h
    rcases h with h | h
    · refine settled_sound d r n h (hn ▸ Nat.mod_le _ _) ?_
      rw [hn, Nat.mod_eq_of_lt hr]
    · rw [List.all_eq_true] at h
      have ht : n / 10 ^ d % 10 < 10 := Nat.mod_lt _ (by norm_num)
      have hstep : n % 10 ^ (d + 1) = r + n / 10 ^ d % 10 * 10 ^ d := by
        rw [Nat.mod_pow_succ, hn, Nat.mul_comm]
      refine ih (d + 1) _ (h _ (List.mem_range.mpr ht)) ?_ n hstep
      rw [← hstep]
      exact Nat.mod_lt _ (by positivity)

theorem tree_541 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 541 = true := by
  decide +kernel

theorem tree_589 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 589 = true := by
  decide +kernel

theorem tree_595 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 595 = true := by
  decide +kernel

theorem tree_605 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 605 = true := by
  decide +kernel

theorem tree_645 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 645 = true := by
  decide +kernel

theorem tree_675 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 675 = true := by
  decide +kernel

theorem tree_682 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 682 = true := by
  decide +kernel

theorem tree_696 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 696 = true := by
  decide +kernel

theorem tree_702 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 702 = true := by
  decide +kernel

theorem tree_709 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 709 = true := by
  decide +kernel

theorem tree_795 : (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 795 = true := by
  decide +kernel

theorem closed (r : ℕ) (hr : r ∈ ([541, 589, 595, 605, 645, 675, 682, 696, 702, 709, 795] : List ℕ)) :
    (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)))
    (fun _ ih d r => ((List.range 15).any fun j => (List.range (d - 1)).any fun i =>
        decide (10 ^ (i + 1) ≤ r ^ (j + 1)) &&
          decide (r ^ (j + 1) / 10 ^ i % 10 = r ^ (j + 1) / 10 ^ (i + 1) % 10)) ||
      (List.range 10).all fun t => ih (d + 1) (r + t * 10 ^ d))
    6 : ℕ → ℕ → Bool) 3 r = true ∧ r < 10 ^ 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨tree_541, by norm_num⟩
  · exact ⟨tree_589, by norm_num⟩
  · exact ⟨tree_595, by norm_num⟩
  · exact ⟨tree_605, by norm_num⟩
  · exact ⟨tree_645, by norm_num⟩
  · exact ⟨tree_675, by norm_num⟩
  · exact ⟨tree_682, by norm_num⟩
  · exact ⟨tree_696, by norm_num⟩
  · exact ⟨tree_702, by norm_num⟩
  · exact ⟨tree_709, by norm_num⟩
  · exact ⟨tree_795, by norm_num⟩

theorem split : ∀ r ∈ ([525, 541, 545, 547, 568, 575, 581, 589, 595, 605, 624, 625, 626, 645, 675, 681, 682, 695, 696, 702, 705, 709, 725, 745, 746, 795] : List ℕ),
    r ∈ ([541, 589, 595, 605, 645, 675, 682, 696, 702, 709, 795] : List ℕ) ∨ r ∈ ([525, 545, 547, 568, 575, 581, 624, 625] : List ℕ) ∨ r ∈ ([626, 681, 695, 705, 725, 745, 746] : List ℕ) := by
  decide

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1.H3 := by
  intro h1 h2 n hn hm
  rcases split _ hm with hc | ha | hb
  · obtain ⟨hk, hlt⟩ := closed _ hc
    exact chk_sound 6 3 _ hk hlt n (by norm_num)
  · exact h1 n hn ha
  · exact h2 n hn hb

end OMA.R_oeis_a217157_R1_H3_R1
