import OMAStatements.S_mo_278934
import Mathlib

open OMA.S_mo_278934

private theorem card_bound (s : Multiset ℕ) (h : ∀ t ∈ s, 0 < t) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih (fun t ht => h t (by simp [ht]))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_278934.main := by
  intro k κ c hc he m n hm hn hnk
  rw [← he k le_rfl, Finset.mul_sum]
  unfold tail
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · obtain ⟨a,ha,han⟩ : ∃ a ∈ p.parts.toFinset, n ≤ a := by
      by_contra! H
      have : p.parts.toFinset.sup id ≤ n-1 := Finset.sup_le (fun a ha => by specialize H a ha; simp only [id_eq]; omega)
      omega
    have hap : a ∈ p.parts := Multiset.mem_toFinset.mp ha
    have hh := card_bound (p.parts.erase a) (fun t ht => p.parts_pos (Multiset.mem_of_mem_erase ht))
    have hsum := congrArg Multiset.sum (Multiset.cons_erase hap)
    rw [Multiset.sum_cons, p.parts_sum] at hsum
    have hcard := Multiset.card_erase_add_one hap
    have hL : p.parts.card ≤ k+1-n := by omega
    have hK : p.parts.card ≤ k := by omega
    have hb : m.choose p.parts.card ≤ m ^ p.parts.card := Nat.choose_le_pow _ _
    have hb' : m ^ p.parts.card ≤ m ^ (k+1-n) := Nat.pow_le_pow_right (by omega) hL
    have hcK := Nat.choose_pos hK
    have hcomp : (m.choose p.parts.card : ℝ) ≤ (m : ℝ)^(k+1-n) * (k.choose p.parts.card : ℝ) := by
      exact_mod_cast (le_trans (hb.trans hb') (Nat.le_mul_of_pos_right _ hcK))
    unfold mon
    calc
      _ ≤ c p * (((m : ℝ)^(k+1-n) * (k.choose p.parts.card : ℝ)) * _) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomp (by positivity)) (hc p)
      _ = _ := by ring
  · unfold mon
    have hcp := hc p
    positivity
