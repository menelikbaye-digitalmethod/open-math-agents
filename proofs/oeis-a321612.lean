import OMAStatements.S_oeis_a321612
import Mathlib.Tactic

open OMA.S_oeis_a321612

namespace TriangularComplements

private lemma succ_tri (r : ℕ) : tri (r+1) = tri r + (r+1) := by
  simpa [tri, Nat.mul_comm] using Nat.triangle_succ (r+1)

private lemma increasing : StrictMono tri :=
  strictMono_nat_of_lt_succ fun i => by rw [succ_tri]; omega

private lemma index_le (i : ℕ) : i ≤ tri i := by
  induction i with
  | zero => decide
  | succ i ih => rw [succ_tri]; omega

private lemma central_bound {u : ℕ} (hu : 5 ≤ u) : 2*u+5 ≤ tri (u+1) := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [succ_tri (u+1)]; omega

private lemma bound {k : ℕ} (h : inTerms k) : k ≤ 42 := by
  by_contra! hk
  have ex : ∃ s : ℕ, k ≤ 2*tri s := ⟨k, by have := index_le k; omega⟩
  have hs := Nat.find_spec ex
  have hs7 : 7 ≤ Nat.find ex := by
    by_contra! hsmall
    have hle : tri (Nat.find ex) ≤ tri 6 := increasing.monotone (by omega)
    have h6 : tri 6 = 21 := by decide
    omega
  obtain ⟨u, hsu⟩ : ∃ u, Nat.find ex = u+2 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have hprev : 2*tri (u+1) < k :=
    Nat.lt_of_not_ge (Nat.find_min ex (show u+1 < Nat.find ex by omega))
  rw [hsu] at hs
  have hc := central_bound (u := u) (by omega)
  have h1 := succ_tri u
  have h2 : tri (u+2) = _ := succ_tri (u+1)
  have h3 : tri (u+3) = _ := succ_tri (u+2)
  obtain ⟨⟨b, _⟩, hb⟩ := h.2 ⟨tri (u+2), by omega⟩ hs ⟨⟨_, Nat.lt_succ_of_le (index_le _)⟩, rfl⟩
  obtain ⟨⟨c, _⟩, hd⟩ := h.2 ⟨tri (u+3), by omega⟩ (by dsimp; omega) ⟨⟨_, Nat.lt_succ_of_le (index_le _)⟩, rfl⟩
  change tri b = k - tri (u+2) at hb
  change tri c = k - tri (u+3) at hd
  have hub : u ≤ b := increasing.le_iff_le.mp (by omega)
  have hbu : b ≤ u+2 := increasing.le_iff_le.mp (by omega)
  have hcb : c < b := increasing.lt_iff_lt.mp (by omega)
  obtain rfl | hcv : b = c+1 ∨ c+2 ≤ b := by omega
  · rw [succ_tri] at hb; omega
  · obtain ⟨v, rfl⟩ : ∃ v, b = v+2 := ⟨b-2, by omega⟩
    have := increasing.monotone (show c ≤ v by omega)
    rw [succ_tri (v+1), succ_tri v] at hb
    omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
private lemma checked : ∀ k : Fin 43,
    inTerms k ↔ k.val ∈ ({2, 4, 6, 7, 9, 13, 16, 21, 31} : Set ℕ) := by
  simp only [inTerms, triangular, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

end TriangularComplements

theorem OMA.solution : type_of% @OMA.S_oeis_a321612.main := by
  ext k
  by_cases h : k < 43
  · exact TriangularComplements.checked ⟨k, h⟩
  · exact iff_of_false (fun ht => by have := TriangularComplements.bound (k := k) ht; omega) fun m => by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m; omega
