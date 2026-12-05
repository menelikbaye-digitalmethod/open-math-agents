import FormalConjectures.OEIS.«182510»
import Mathlib.Data.Int.Bitwise

-- Reduction OeisA182510.conjecture2.R2
-- Credit: @perturbedmuffin

/-!
# Positive sign balance and six-step crossings

The signed excess of the positive terms changes over six steps by a sum of
three pairs of signs, with the indices in each pair three apart. The earlier
term of any negatively contributing pair has magnitude at most twice its
index plus five. A tail estimate is therefore needed only after these
crossings, together with arbitrarily late runs of six positive prefixes.
-/

namespace OMA.R_OeisA182510_conjecture2_R2

open OeisA182510

/-- Arbitrarily late runs have a positive balance in all six residue classes. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ M ≥ K, ∀ i < 6,
    ((Finset.range (M + i)).filter (fun j => OeisA182510.a j < 0)).card <
      ((Finset.range (M + i)).filter (fun j => 0 < OeisA182510.a j)).card

/-- After a downward pair crossing, the balance is positive beyond some threshold. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n ≥ K,
    (∃ i < 3,
      OeisA182510.a (n + i) ≤ 0 ∧ OeisA182510.a (n + i + 3) ≤ 0 ∧
      OeisA182510.a (n + i) + OeisA182510.a (n + i + 3) < 0 ∧
      -(2 * ((n + i : ℕ) : ℤ) + 5) ≤ OeisA182510.a (n + i)) →
    ((Finset.range (n + 6)).filter (fun j => OeisA182510.a j < 0)).card <
      ((Finset.range (n + 6)).filter (fun j => 0 < OeisA182510.a j)).card

private def balance (n : ℕ) : ℤ :=
  (((Finset.range n).filter (fun j => 0 < a j)).card : ℤ) -
    (((Finset.range n).filter (fun j => a j < 0)).card : ℤ)

private def signScore (x : ℤ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem balance_pos (n : ℕ) : 0 < balance n ↔
    ((Finset.range n).filter (fun j => a j < 0)).card <
      ((Finset.range n).filter (fun j => 0 < a j)).card := by
  unfold balance
  omega

theorem balance_succ (n : ℕ) : balance (n + 1) = balance n + signScore (a n) := by
  unfold balance signScore
  rw [Finset.range_add_one]
  by_cases hp : 0 < a n <;> by_cases hn : a n < 0 <;>
    simp [Finset.filter_insert, hp, hn] <;> omega

theorem balance_six (n : ℕ) : balance (n + 6) =
    balance n + ((signScore (a n) + signScore (a (n + 3))) +
      (signScore (a (n + 1)) + signScore (a (n + 1 + 3))) +
      (signScore (a (n + 2)) + signScore (a (n + 2 + 3)))) := by
  rw [show n + 6 = n + 5 + 1 by omega, balance_succ,
    show n + 5 = n + 4 + 1 by omega, balance_succ,
    show n + 4 = n + 3 + 1 by omega, balance_succ,
    show n + 3 = n + 2 + 1 by omega, balance_succ,
    show n + 2 = n + 1 + 1 by omega, balance_succ, balance_succ]
  ring

theorem pair_score_nonneg (x y : ℤ) (h : ¬ (x ≤ 0 ∧ y ≤ 0 ∧ x + y < 0)) :
    0 ≤ signScore x + signScore y := by
  unfold signScore
  split_ifs <;> omega

private theorem xor_displacement_bound (m : ℕ) (z : ℤ) :
    |Int.xor z (m : ℤ) - z| ≤ (m : ℤ) := by
  induction m using Nat.binaryRec generalizing z with
  | zero => cases z <;> simp [Int.xor]
  | bit b m ih =>
    refine Int.bitCasesOn
      (C := fun x => |Int.xor x (Nat.bit b m : ℤ) - x| ≤ (Nat.bit b m : ℤ)) z ?_
    intro c w
    have hw := abs_le.mp (ih w)
    rw [← Int.bit_coe_nat, Int.lxor_bit, abs_le]
    simp only [Int.bit_val]
    cases b <;> cases c <;> simp_all <;> omega

theorem pair_abs_bound (n : ℕ) :
    |OeisA182510.a n + OeisA182510.a (n + 3)| ≤ (2 * (n : ℤ) + 5) := by
  have step (k : ℕ) :
      OeisA182510.a (k + 2) =
        Int.xor (OeisA182510.a (k + 1)) ((k : ℤ) + 2) - OeisA182510.a k := rfl
  have h₂ := abs_le.mp (xor_displacement_bound (n + 2) (OeisA182510.a (n + 1)))
  have h₃ := abs_le.mp (xor_displacement_bound (n + 3) (OeisA182510.a (n + 2)))
  have e₂ := step n
  have e₃ : OeisA182510.a (n + 3) =
      Int.xor (OeisA182510.a (n + 2)) ((n : ℤ) + 3) - OeisA182510.a (n + 1) := by
    have h := step (n + 1)
    have hc : ((n + 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 3 := by push_cast; omega
    rw [hc] at h
    exact h
  push_cast at h₂ h₃
  rw [abs_le]
  omega

theorem main : H1 → H2 → type_of% @OeisA182510.conjecture2 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  obtain ⟨M, hMK, hseed⟩ := h1 K
  refine Filter.eventually_atTop.mpr ⟨M, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hfirst : n < M + 6
    · have hi : n - M < 6 := by omega
      have hindex : M + (n - M) = n := by omega
      simpa only [hindex] using hseed (n - M) hi
    · let k := n - 6
      have hkn : k + 6 = n := by dsimp [k]; omega
      have hMk : M ≤ k := by omega
      have hk := (balance_pos k).mpr (ih k (by omega) hMk)
      by_cases hevent : ∃ i < 3,
          a (k + i) ≤ 0 ∧ a (k + i + 3) ≤ 0 ∧
          a (k + i) + a (k + i + 3) < 0 ∧
          -(2 * ((k + i : ℕ) : ℤ) + 5) ≤ a (k + i)
      · simpa only [hkn] using hK k (hMK.trans hMk) hevent
      · have hpairs (i : ℕ) (hi : i < 3) :
            0 ≤ signScore (a (k + i)) + signScore (a (k + i + 3)) := by
          apply pair_score_nonneg
          intro ⟨hx, hy, hsum⟩
          apply hevent
          have hb := (abs_le.mp (pair_abs_bound (k + i))).1
          exact ⟨i, hi, hx, hy, hsum, by omega⟩
        apply (balance_pos n).mp
        rw [← hkn, balance_six]
        have hp0 := hpairs 0 (by decide)
        have hp1 := hpairs 1 (by decide)
        have hp2 := hpairs 2 (by decide)
        simp only [Nat.add_zero] at hp0
        omega

end OMA.R_OeisA182510_conjecture2_R2
