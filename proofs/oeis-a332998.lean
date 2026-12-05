import OMAStatements.S_oeis_a332998
import Mathlib

/-!
# A332998: first occurrence of each value n >= 2 is at 7*2^(n-1) - 1

The node of 2j and 2j+1 depends on the node of j only through the parities of its two
counters. For each parity pair and each n we give an explicit lower bound B for the least
positive index with that parity pair and at least n hits, and check that B is preserved by
the two transitions; strong induction on j then bounds every index with n hits from below
by 7*2^(n-1) - 1. The index 7*2^(n-1) - 1 itself has node (1, 1, n).
-/

namespace A332998Proof
open OMA.S_oeis_a332998

/-- Lower bound for the least positive index whose node has the given parities and at least
`n` hits. -/
def B : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0 => 2
  | 0, 0, 1 => 14
  | 0, 0, 2 => 62
  | 0, 0, m + 3 => 224 * 2 ^ m - 6
  | 0, _, 0 => 3
  | 0, _, 1 => 3
  | 0, _, 2 => 15
  | 0, _, m + 3 => 56 * 2 ^ m - 2
  | _, 0, 0 => 1
  | _, 0, 1 => 7
  | _, 0, 2 => 31
  | _, 0, m + 3 => 112 * 2 ^ m - 3
  | _, _, 0 => 6
  | _, _, 1 => 6
  | _, _, 2 => 13
  | _, _, m + 3 => 28 * 2 ^ m - 1

lemma node_even (j : ℕ) (hj : 2 ≤ j) (h0 : j % 2 = 0) : node j = twice (node (j / 2)) := by
  rw [node]; simp [show ¬ j < 2 by omega, h0]

lemma node_odd (j : ℕ) (hj : 2 ≤ j) (h1 : j % 2 = 1) : node j = shifted (node (j / 2)) := by
  rw [node]; simp [show ¬ j < 2 by omega, h1]

lemma pow_pos' (m : ℕ) : 1 ≤ 2 ^ m := Nat.one_le_two_pow

lemma step0 (p q n : ℕ) (hp : p < 2) (hq : q < 2) :
    B (1 - p) q n ≤ 2 * B p q n := by
  have := pow_pos' n
  interval_cases p <;> interval_cases q <;>
    rcases n with _ | _ | _ | m <;> simp [B] <;> have := pow_pos' m <;> omega

lemma step1 (p q n : ℕ) (hp : p < 2) (hq : q < 2) :
    B q p n ≤ 2 * B p q (n - p) + 1 := by
  interval_cases p <;> interval_cases q <;>
    rcases n with _ | _ | _ | _ | m <;> simp [B, pow_succ] <;> have := pow_pos' m <;> omega

theorem lower (j : ℕ) (hj : 1 ≤ j) (n : ℕ) (hn : n ≤ (node j).hits) :
    B ((node j).other % 2) ((node j).threes % 2) n ≤ j := by
  induction j using Nat.strong_induction_on generalizing n with
  | _ j ih =>
    by_cases h1 : j = 1
    · subst h1
      have e : node 1 = ⟨1, 0, 0⟩ := by rw [node]; simp
      rw [e] at hn ⊢
      simp at hn; subst hn; simp [B]
    have hj2 : 2 ≤ j := by omega
    have hlt : j / 2 < j := by omega
    have hpos : 1 ≤ j / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one j with h0 | h0
    · rw [node_even j hj2 h0] at hn ⊢
      simp only [twice] at hn ⊢
      have := ih (j / 2) hlt hpos n hn
      have hs := step0 ((node (j / 2)).other % 2) ((node (j / 2)).threes % 2) n
        (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      have e : (1 - (node (j / 2)).other % 2) = ((node (j / 2)).other + 1) % 2 := by omega
      rw [e] at hs
      omega
    · rw [node_odd j hj2 h0] at hn ⊢
      simp only [shifted] at hn ⊢
      have := ih (j / 2) hlt hpos (n - (node (j / 2)).other % 2) (by omega)
      have hs := step1 ((node (j / 2)).other % 2) ((node (j / 2)).threes % 2) n
        (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      omega

lemma node_x (n : ℕ) : node (7 * 2 ^ (n + 1) - 1) = ⟨1, 1, n + 2⟩ := by
  induction n with
  | zero =>
    have e1 : node 1 = ⟨1, 0, 0⟩ := by rw [node]; simp
    have e3 : node 3 = ⟨0, 1, 1⟩ := by rw [node_odd 3 (by norm_num) (by norm_num)]; rw [e1]; rfl
    have e6 : node 6 = ⟨1, 1, 1⟩ := by rw [node_even 6 (by norm_num) (by norm_num)]; rw [e3]; rfl
    have e13 : node 13 = ⟨1, 1, 2⟩ := by rw [node_odd 13 (by norm_num) (by norm_num)]; rw [e6]; rfl
    simpa using e13
  | succ k ih =>
    have h2 : 2 ≤ 7 * 2 ^ (k + 1 + 1) - 1 := by
      have := pow_pos' (k + 1); rw [pow_succ]; omega
    have hodd : (7 * 2 ^ (k + 1 + 1) - 1) % 2 = 1 := by
      have := pow_pos' (k + 1); rw [pow_succ]; omega
    rw [node_odd _ h2 hodd]
    have hd : (7 * 2 ^ (k + 1 + 1) - 1) / 2 = 7 * 2 ^ (k + 1) - 1 := by
      have := pow_pos' (k + 1); rw [pow_succ]; omega
    rw [hd, ih]; rfl

theorem result : type_of% @OMA.S_oeis_a332998.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have ex : 7 * 2 ^ (k + 2 - 1) - 1 = 7 * 2 ^ (k + 1) - 1 := by congr 2
  rw [ex]
  refine ⟨by simp [a, node_x], ?_⟩
  intro j hj ha
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp [a] at ha
      rw [node] at ha; simp at ha
    · exact h
  have hb := lower j hj1 (k + 2) (by simp [a] at ha; omega)
  have hlo : ∀ p q : ℕ, 7 * 2 ^ (k + 1) - 1 ≤ B p q (k + 2) := by
    intro p q
    rcases k with _ | _ | m
    · rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> simp [B]
    · rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> simp [B]
    · have := pow_pos' m
      rcases p with _ | _ | p <;> rcases q with _ | _ | q <;> simp [B, pow_succ] <;> omega
  have := hlo ((node j).other % 2) ((node j).threes % 2)
  omega

end A332998Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a332998.main := A332998Proof.result
