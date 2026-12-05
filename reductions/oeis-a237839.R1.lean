import OMAStatements.S_oeis_a237839
import Mathlib

/-! Separate the supply of good twin-prime counting values from their
distribution among multiples of the sampling step. -/

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a237839_R1

open OMA.S_oeis_a237839

private theorem count_multiples {n : ℕ} (hn : 0 < n) :
    ((Finset.Icc n (n ^ 2)).filter
      (fun x => n ∣ x ∧ (T x).Prime ∧ (T x + 2).Prime)).card = a n := by
  symm
  unfold a
  refine Finset.card_bij (fun k _ => k * n) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hmem, hgood⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_left n k, hgood⟩
    · simpa using Nat.mul_le_mul_right n hlo
    · simpa only [pow_two] using Nat.mul_le_mul_right n hhi
  · intro k _ l _ he
    exact Nat.eq_of_mul_eq_mul_right hn he
  · intro x hx
    obtain ⟨hmem, ⟨k, rfl⟩, hgood⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    have hk1 : 1 ≤ k := Nat.le_of_mul_le_mul_left (by simpa using hlo) hn
    have hkn : k ≤ n := Nat.le_of_mul_le_mul_left (by simpa only [pow_two] using hhi) hn
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩, Nat.mul_comm k n⟩
    simpa only [Nat.mul_comm k n] using hgood

/-- The initial range through the last possible singleton sample. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 104 →
    0 < a n ∧ (a n = 1 → n ∈ ({5, 9, 25, 77, 104} : Finset ℕ))

/-- There are enough unrestricted good points in the interval of sampling. -/
def H2 : Prop :=
  ∀ n : ℕ, 104 < n →
    4 * n < ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card

/-- The zero residue class receives at least a quarter of the average number
of good points per residue class. -/
def H3 : Prop :=
  ∀ n : ℕ, 104 < n →
    ((Finset.Icc n (n ^ 2)).filter (fun x => (T x).Prime ∧ (T x + 2).Prime)).card ≤
      (4 * n) * ((Finset.Icc n (n ^ 2)).filter
        (fun x => n ∣ x ∧ (T x).Prime ∧ (T x + 2).Prime)).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237839.main := by
  intro finite supply transport
  have htail (n : ℕ) (hn : 104 < n) : 2 ≤ a n := by
    have hpos : 0 < n := by omega
    have h := (supply n hn).trans_le (transport n hn)
    rw [count_multiples hpos] at h
    have h' : (4 * n) * 1 < (4 * n) * a n := by simpa only [mul_one] using h
    exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h')
  constructor
  · intro n hn
    by_cases h : n ≤ 104
    · exact (finite n hn h).1
    · exact (by decide : 0 < 2).trans_le (htail n (by omega))
  · intro n hn hsingle
    by_cases h : n ≤ 104
    · exact (finite n hn h).2 hsingle
    · have := htail n (by omega)
      omega

end OMA.R_oeis_a237839_R1
