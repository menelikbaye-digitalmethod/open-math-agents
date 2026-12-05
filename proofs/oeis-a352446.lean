import OMAStatements.S_oeis_a352446
import Mathlib

open Finset OMA.S_oeis_a352446

lemma cs_formula (m L : ℕ) : consecSum m L * 2 + L = L * (2 * m + L) := by
  induction L with
  | zero => simp [consecSum]
  | succ L ih =>
    unfold consecSum at *
    rw [sum_range_succ]
    nlinarith [ih]

theorem OMA.solution : type_of% @OMA.S_oeis_a352446.main := by
  intro n hn
  have hL : a n = ∑ p ∈ ((Icc 1 n) ×ˢ (Icc 1 n)).filter
      (fun p : ℕ × ℕ => Even p.2 ∧ consecSum p.1 p.2 = n), p.2 := by
    rw [a, sum_filter, sum_product]
    simp only [sum_filter]
  have hR : (∑ k ∈ Icc 1 n, ∑ j ∈ range (n + 1),
      if k * (2 * k + 1) + 2 * k * j = n then 2 * k else 0) =
      ∑ p ∈ ((Icc 1 n) ×ˢ (range (n + 1))).filter
      (fun p : ℕ × ℕ => p.1 * (2 * p.1 + 1) + 2 * p.1 * p.2 = n), 2 * p.1 := by
    rw [sum_filter, sum_product]
  rw [hL, hR]
  apply sum_nbij' (fun p => (p.2 / 2, p.1 - 1)) (fun q => (q.2 + 1, 2 * q.1)) <;>
    rintro ⟨m, L⟩ hp <;> simp only [mem_filter, mem_product, mem_Icc, mem_range] at hp
  · obtain ⟨⟨⟨hm1, hmn⟩, hL1, hLn⟩, ⟨k, rfl⟩, hcs⟩ := hp
    have hf := cs_formula m (k + k)
    rw [hcs] at hf
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_range]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩
    have hk : (k + k) / 2 = k := by omega
    rw [hk, show m' + 1 - 1 = m' by omega]
    nlinarith [hf]
  · obtain ⟨⟨⟨hm1, hmn⟩, hLn⟩, he⟩ := hp
    have hf := cs_formula (L + 1) (2 * m)
    simp only [mem_filter, mem_product, mem_Icc, mem_range]
    have hcs : consecSum (L + 1) (2 * m) = n := by nlinarith [hf, he]
    refine ⟨⟨⟨by omega, ?_⟩, by omega, ?_⟩, ⟨m, by ring⟩, hcs⟩
    · nlinarith [he]
    · nlinarith [he]
  · obtain ⟨⟨⟨hm1, hmn⟩, hL1, hLn⟩, ⟨k, rfl⟩, hcs⟩ := hp
    simp only [Prod.mk.injEq]
    omega
  · simp only [Prod.mk.injEq]
    omega
  · obtain ⟨⟨⟨hm1, hmn⟩, hL1, hLn⟩, ⟨k, rfl⟩, hcs⟩ := hp
    simp only
    omega

