import OMAReductions.R_Erdos812_erdos_812_parts_i_R1
import Mathlib

namespace OMA.Aux_Erdos812_erdos_812_parts_i_R1_H1

open Combinatorics

/-- The set whose infimum is `hypergraphRamsey 2 n`. -/
def HS (n : ℕ) : Set ℕ :=
  { m | ∀ (c : Finset (Fin m) → Bool),
    ∃ (S : Finset (Fin m)), S.card = n ∧
      ∃ (color : Bool), ∀ (e : Finset (Fin m)), e ⊆ S → e.card = 2 → c e = color }

lemma hR_eq (n : ℕ) : hypergraphRamsey 2 n = sInf (HS n) := rfl

lemma mem_of_graph {m n : ℕ}
    (h : ∀ G : SimpleGraph (Fin m), ∃ S : Finset (Fin m), S.card = n ∧
      ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v))) :
    m ∈ HS n := by
  intro c
  obtain ⟨S, hS, hcl⟩ := h (SimpleGraph.fromRel (fun u v => c {u, v} = true))
  refine ⟨S, hS, ?_⟩
  rcases hcl with hcl | hcl
  · refine ⟨true, fun e he he2 => ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
    have hu : u ∈ S := he (by simp)
    have hv : v ∈ S := he (by simp)
    have hadj := hcl u hu v hv huv
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h1 | h1
    · exact h1
    · rw [Finset.pair_comm]
      exact h1
  · refine ⟨false, fun e he he2 => ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he2
    have hu : u ∈ S := he (by simp)
    have hv : v ∈ S := he (by simp)
    have hadj := hcl u hu v hv huv
    rw [SimpleGraph.fromRel_adj] at hadj
    by_contra hne
    exact hadj ⟨huv, Or.inl (by simpa using hne)⟩

lemma not_mem_of_graph {M n : ℕ} (H : SimpleGraph (Fin M))
    (hH : ∀ T : Finset (Fin M), T.card = n + 1 →
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ H.Adj u v) ∧ (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ H.Adj u v)) :
    M ∉ HS (n + 1) := by
  classical
  intro hM
  obtain ⟨S, hS, color, hcol⟩ :=
    hM (fun e => decide (∀ u ∈ e, ∀ v ∈ e, u ≠ v → H.Adj u v))
  obtain ⟨⟨u, hu, v, hv, huv, hnadj⟩, ⟨u', hu', v', hv', huv', hadj⟩⟩ := hH S hS
  have s1 : ({u, v} : Finset (Fin M)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have s2 : ({u', v'} : Finset (Fin M)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 := hcol {u, v} s1 (Finset.card_pair huv)
  have h2 := hcol {u', v'} s2 (Finset.card_pair huv')
  have h1' : color = false := by
    rw [← h1]
    simp only [decide_eq_false_iff_not]
    intro hall
    exact hnadj (hall u (by simp) v (by simp) huv)
  have h2' : color = true := by
    rw [← h2]
    simp only [decide_eq_true_eq]
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl hab
  rw [h1'] at h2'
  exact Bool.false_ne_true h2'

end OMA.Aux_Erdos812_erdos_812_parts_i_R1_H1

open OMA.Aux_Erdos812_erdos_812_parts_i_R1_H1 Combinatorics in
theorem OMA.solution : OMA.R_Erdos812_erdos_812_parts_i_R1.H1 := by
  rintro ⟨k, N, hk, h⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨m, hm, hM⟩ := h n hnN
  obtain ⟨m', hm', -⟩ := h (n + 1) (by omega)
  have hmem : m ∈ HS n := mem_of_graph hm
  have hmem' : m' ∈ HS (n + 1) := mem_of_graph hm'
  have hr' : sInf (HS (n + 1)) ∈ HS (n + 1) := Nat.sInf_mem ⟨m', hmem'⟩
  have hA : hypergraphRamsey 2 n ≤ m := by
    rw [hR_eq]
    exact Nat.sInf_le hmem
  have hpos : n ≤ hypergraphRamsey 2 n := le_hypergraphRamsey 2 n ⟨m, hmem⟩
  have hB : (k + 1) * m ≤ k * hypergraphRamsey 2 (n + 1) := by
    rw [hR_eq (n + 1)]
    by_contra hlt
    push_neg at hlt
    obtain ⟨H, hH⟩ := hM _ hlt
    exact not_mem_of_graph H hH hr'
  have hAB : (k + 1) * hypergraphRamsey 2 n ≤ k * hypergraphRamsey 2 (n + 1) :=
    le_trans (Nat.mul_le_mul_left _ hA) hB
  have hABr : ((k : ℝ) + 1) * (hypergraphRamsey 2 n : ℝ) ≤
      (k : ℝ) * (hypergraphRamsey 2 (n + 1) : ℝ) := by
    exact_mod_cast hAB
  have hApos : (0 : ℝ) < (hypergraphRamsey 2 n : ℝ) := by
    have : 0 < hypergraphRamsey 2 n := by omega
    exact_mod_cast this
  rw [ge_iff_le, le_div_iff₀ hApos]
  have e : (1 + 1 / (k : ℝ)) * (hypergraphRamsey 2 n : ℝ) =
      (((k : ℝ) + 1) * (hypergraphRamsey 2 n : ℝ)) / k := by
    field_simp
  rw [e, div_le_iff₀ hk0]
  linarith
