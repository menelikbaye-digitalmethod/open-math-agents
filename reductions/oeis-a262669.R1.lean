import OMAStatements.S_oeis_a262669

namespace OMA.R_oeis_a262669_R1

open Finset OMA.S_oeis_a262669

/-- Farey determinant and adjacent-denominator correspondence, in counting form.
The two gap classes use strict and weak reciprocal thresholds, respectively. -/
def H1 : Prop :=
  let tot (n : ℕ) := ∑ k ∈ Icc 1 n, Nat.totient k
  let pairs (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) =>
    b.Coprime d ∧ n < b+d
  let long (n : ℕ) := (pairs n).filter fun (b,d) => b*d < tot n
  let atLeastAverage (n : ℕ) := (pairs n).filter fun (b,d) => b*d ≤ tot n
  ∀ n, a n = (long n).card ∧
  a n + e n = (atLeastAverage n).card ∧ a n + e n + c n = tot n

/-- At order n+1 a mediant splits each old pair on the diagonal b+d=n+1.
Bound the lost long gaps by the long children on the new edges together with
surviving pairs whose product has just crossed the threshold. -/
def H2 : Prop :=
  let tot (n : ℕ) := ∑ k ∈ Icc 1 n, Nat.totient k
  let pairs (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) =>
    b.Coprime d ∧ n < b+d
  let long (n : ℕ) := (pairs n).filter fun (b,d) => b*d < tot n
  ∀ n,
  ((long n).filter (fun (b,d) => b+d = n+1)).card ≤
    ((long (n+1)).filter (fun (b,d) => b = n+1 ∨ d = n+1 ∨ tot n ≤ b*d)).card

/-- A weighted count of primitive lattice points below the hyperbola.
Points on the hyperbola contribute weight two, those strictly below weight three. -/
def H3 : Prop :=
  let tot (n : ℕ) := ∑ k ∈ Icc 1 n, Nat.totient k
  let pairs (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) =>
    b.Coprime d ∧ n < b+d
  let long (n : ℕ) := (pairs n).filter fun (b,d) => b*d < tot n
  let atLeastAverage (n : ℕ) := (pairs n).filter fun (b,d) => b*d ≤ tot n
  ∀ n, 245 < n → (long n).card + 2 * (atLeastAverage n).card ≤ tot n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262669.main := by
  intro counts balance bound
  let tot (n : ℕ) := ∑ k ∈ Icc 1 n, Nat.totient k
  let pairs (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun (b,d) =>
    b.Coprime d ∧ n < b+d
  let long (n : ℕ) := (pairs n).filter fun (b,d) => b*d < tot n
  let atLeastAverage (n : ℕ) := (pairs n).filter fun (b,d) => b*d ≤ tot n
  have step (n : ℕ) : (long n).card ≤ (long (n+1)).card := by
    have ht : tot n ≤ tot (n+1) := Finset.sum_le_sum_of_subset (by
      intro i hi
      simp only [mem_Icc] at hi ⊢
      omega)
    have lost : long n \ long (n+1) = (long n).filter (fun (b,d) => b+d = n+1) := by
      ext ⟨b,d⟩
      simp only [mem_sdiff, mem_filter, long, pairs, mem_product, mem_Icc]
      omega
    have gained : long (n+1) \ long n =
        (long (n+1)).filter (fun (b,d) => b = n+1 ∨ d = n+1 ∨ tot n ≤ b*d) := by
      ext ⟨b,d⟩
      simp only [mem_sdiff, mem_filter, long, pairs, mem_product, mem_Icc]
      omega
    have balance := balance n
    rw [← lost, ← gained] at balance
    have h₀ := card_sdiff_add_card_inter (long n) (long (n+1))
    have h₁ := card_sdiff_add_card_inter (long (n+1)) (long n)
    rw [inter_comm] at h₁
    omega
  constructor
  · apply monotone_nat_of_le_succ
    intro n
    rw [(counts n).1, (counts (n+1)).1]
    exact step n
  · intro n hn
    obtain ⟨ha, he, hc⟩ := counts n
    have := bound n hn
    change (long n).card + 2 * (atLeastAverage n).card ≤ tot n at this
    change a n = (long n).card at ha
    change a n + e n = (atLeastAverage n).card at he
    change a n + e n + c n = tot n at hc
    omega

end OMA.R_oeis_a262669_R1
