import OMAStatements.S_mo_413272
import Mathlib

open Finset OMA.S_mo_413272

private lemma pstar_eq (N m : ℕ) (hm : m ≤ N) :
    piStar m = ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N, (m + 1 - (p + q)) := by
  classical
  have hpc (k : ℕ) (hk : k ≤ N) : Nat.primeCounting k = ∑ p ∈ Nat.primesLE N, if p ≤ k then 1 else 0 := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← sum_filter, card_eq_sum_ones]
    refine congrArg (fun s => ∑ _ ∈ s, 1) (by ext p; simp only [mem_filter, Nat.mem_primesLE]; exact
      ⟨fun ⟨h1, h2⟩ => ⟨⟨h1.trans hk, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩⟩)
  unfold piStar
  have h1 : ∑ k ∈ range (m + 1), Nat.primeCounting k * Nat.primeCounting (m - k) =
      ∑ k ∈ range (m + 1), ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N, if p ≤ k ∧ q ≤ m - k then 1 else 0 :=
    sum_congr rfl fun k hk => by
      have := mem_range.mp hk
      rw [hpc k (by omega), hpc (m - k) (by omega), sum_mul]
      exact sum_congr rfl fun p _ => by rw [mul_sum]; exact sum_congr rfl fun q _ => by split_ifs <;> simp_all
  rw [h1, sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones,
    show (range (m + 1)).filter (fun k => p ≤ k ∧ q ≤ m - k) = Ico p (m + 1 - q) by ext; simp; omega, Nat.card_Ico]
  omega

theorem OMA.solution : type_of% @OMA.S_mo_413272.main := by
  intro n x μ _ hx
  let N := max μ (univ.sup x)
  rw [pstar_eq N μ (le_max_left _ _)]
  calc n * ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N, (μ + 1 - (p + q))
      ≤ ∑ p ∈ Nat.primesLE N, ∑ q ∈ Nat.primesLE N, ∑ i, (x i + 1 - (p + q)) := by
        simp_rw [mul_sum]
        refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
        by_cases hs : p + q ≤ μ + 1
        · have hsum : ∑ i, (x i + 1) ≤ ∑ i, (x i + 1 - (p + q) + (p + q)) := sum_le_sum fun _ _ => by omega
          simp only [sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, hx] at hsum
          have := Nat.sub_add_cancel hs; nlinarith
        · simp [show μ + 1 - (p + q) = 0 by omega]
    _ = _ := by
      simp_rw [sum_comm (s := Nat.primesLE N) (t := (univ : Finset (Fin n))),
        pstar_eq N _ ((le_sup (f := x) (mem_univ _)).trans (le_max_right _ _))]
