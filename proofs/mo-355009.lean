import OMAStatements.S_mo_355009

-- Problem: mo-355009: About semiprimal representations of 1 (Conjecture A_1).
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! An explicit construction, with P(n) the n-th prime (P(0), P(1), P(2) = 2, 3, 5). For m = 2:
2*5 - 3*3 = 1; for m = 3: 2*3 - 3*5 + 5*2 = 1. Longer sums append cancelling pairs
q*r - r*q = 0 with fresh primes q = P(j), r = P(j+1), placed so that the b's and the p's stay
mutually different: b_k = P(beta k) and p_k = P(pi k) with injective index maps beta and pi. -/

namespace OMA.P_mo_355009

open Finset

/-- P(n), the n-th prime (P(0) = 2). -/
noncomputable abbrev P (n : ℕ) : ℕ := Nat.nth Nat.Prime n

theorem P_inj : Function.Injective P := Nat.nth_injective Nat.infinite_setOf_prime

theorem P0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
theorem P1 : P 1 = 3 := Nat.nth_prime_one_eq_three
theorem P2 : P 2 = 5 := Nat.nth_prime_two_eq_five

theorem assemble (m : ℕ) (β π I : ℕ → ℕ) (hβ : Function.Injective β)
    (hπ : Function.Injective π) (hI : ∀ k, I k = 1 ∨ I k = 2)
    (hsum : ∑ k ∈ range m, (-1 : ℤ) ^ (I k) * (P (β k) : ℤ) * (P (π k) : ℤ) = 1) :
    ∃ p b i : Fin m → ℕ, (∀ k, (p k).Prime) ∧ Function.Injective p ∧
      (∀ k, (b k).Prime) ∧ Function.Injective b ∧ (∀ k, i k = 1 ∨ i k = 2) ∧
      ∑ k, (-1 : ℤ) ^ (i k) * (b k : ℤ) * (p k : ℤ) = 1 :=
  ⟨fun k => P (π k), fun k => P (β k), fun k => I k, fun _ => Nat.prime_nth_prime _,
    (P_inj.comp hπ).comp Fin.val_injective, fun _ => Nat.prime_nth_prime _,
    (P_inj.comp hβ).comp Fin.val_injective, fun k => hI k,
    (Fin.sum_univ_eq_sum_range
      (fun n => (-1 : ℤ) ^ (I n) * (P (β n) : ℤ) * (P (π n) : ℤ)) m).trans hsum⟩

/-! Even length m = 2 + 2t. -/

def βe (k : ℕ) : ℕ := if k = 0 then 0 else if k = 1 then 1 else k + 1
def πe (k : ℕ) : ℕ := if k = 0 then 2 else if k = 1 then 1 else if k % 2 = 0 then k + 2 else k
def Ie (k : ℕ) : ℕ := if k = 0 then 2 else if k = 1 then 1 else if k % 2 = 0 then 2 else 1

theorem βe_inj : Function.Injective βe := by
  intro x y h
  simp only [βe] at h
  split_ifs at h <;> omega

theorem πe_inj : Function.Injective πe := by
  intro x y h
  simp only [πe] at h
  split_ifs at h <;> omega

theorem Ie_val (k : ℕ) : Ie k = 1 ∨ Ie k = 2 := by
  simp only [Ie]
  split_ifs <;> simp

theorem even_sum (t : ℕ) :
    ∑ k ∈ range (2 + 2 * t), (-1 : ℤ) ^ (Ie k) * (P (βe k) : ℤ) * (P (πe k) : ℤ) = 1 := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Finset.sum_range_succ, Finset.sum_range_zero,
      βe, πe, Ie, if_pos, if_neg, one_ne_zero, ↓reduceIte]
    rw [P0, P1, P2]
    norm_num
  | succ t ih =>
    rw [show 2 + 2 * (t + 1) = (2 + 2 * t) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : βe (2 + 2 * t) = 2 + 2 * t + 1 := by
      rw [βe, if_neg (by omega), if_neg (by omega)]
    have h2 : πe (2 + 2 * t) = 2 + 2 * t + 2 := by
      rw [πe, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h3 : Ie (2 + 2 * t) = 2 := by
      rw [Ie, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h4 : βe (2 + 2 * t + 1) = 2 + 2 * t + 2 := by
      rw [βe, if_neg (by omega), if_neg (by omega)]
    have h5 : πe (2 + 2 * t + 1) = 2 + 2 * t + 1 := by
      rw [πe, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h6 : Ie (2 + 2 * t + 1) = 1 := by
      rw [Ie, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [h1, h2, h3, h4, h5, h6]
    ring

/-! Odd length m = 3 + 2t. -/

def πo (k : ℕ) : ℕ :=
  if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 0 else if k % 2 = 1 then k + 1 else k - 1
def Io (k : ℕ) : ℕ :=
  if k = 0 then 2 else if k = 1 then 1 else if k = 2 then 2 else if k % 2 = 1 then 2 else 1

theorem πo_inj : Function.Injective πo := by
  intro x y h
  simp only [πo] at h
  split_ifs at h <;> omega

theorem Io_val (k : ℕ) : Io k = 1 ∨ Io k = 2 := by
  simp only [Io]
  split_ifs <;> simp

theorem odd_sum (t : ℕ) :
    ∑ k ∈ range (3 + 2 * t), (-1 : ℤ) ^ (Io k) * (P (id k) : ℤ) * (P (πo k) : ℤ) = 1 := by
  induction t with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, Finset.sum_range_succ, Finset.sum_range_zero, id,
      πo, Io, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero]
    rw [P0, P1, P2]
    norm_num
  | succ t ih =>
    rw [show 3 + 2 * (t + 1) = (3 + 2 * t) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h2 : πo (3 + 2 * t) = 3 + 2 * t + 1 := by
      rw [πo, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h3 : Io (3 + 2 * t) = 2 := by
      rw [Io, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h5 : πo (3 + 2 * t + 1) = 3 + 2 * t := by
      rw [πo, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      omega
    have h6 : Io (3 + 2 * t + 1) = 1 := by
      rw [Io, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [id]
    rw [h2, h3, h5, h6]
    ring

end OMA.P_mo_355009

open OMA.P_mo_355009 in
theorem OMA.solution : type_of% @OMA.S_mo_355009.main := by
  intro m hm
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · obtain ⟨t, rfl⟩ : ∃ t, m = 2 + 2 * t := ⟨r - 1, by omega⟩
    exact assemble _ βe πe Ie βe_inj πe_inj Ie_val (even_sum t)
  · obtain ⟨t, rfl⟩ : ∃ t, m = 3 + 2 * t := ⟨r - 1, by omega⟩
    exact assemble _ id πo Io Function.injective_id πo_inj Io_val (odd_sum t)
