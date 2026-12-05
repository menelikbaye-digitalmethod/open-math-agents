import OMAStatements.S_arxiv_2506_02770
import Mathlib

open OMA.S_arxiv_2506_02770 in
theorem OMA.sum_incoming {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    (endpoint : A → V) (weight : A → ℕ) :
    ∑ v : V, incoming endpoint weight v = ∑ a : A, (weight a : ℤ) := by
  unfold incoming
  rw [Finset.sum_comm]
  simp

open OMA.S_arxiv_2506_02770 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_02770.main := by
  intro V E L _ _ _ _ G d hG
  obtain ⟨_, _, _, _, hleg, h24, _⟩ := hG
  have hsum : ∑ v : V, divergence G v = 2 * (d : ℤ) := by
    unfold divergence
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, OMA.sum_incoming, OMA.sum_incoming,
      OMA.sum_incoming]
    have : (∑ l : L, (G.legWeight l : ℤ)) = ((∑ l : L, G.legWeight l : ℕ) : ℤ) := by push_cast; rfl
    rw [this, hleg]
    push_cast
    ring
  have key : ∀ v, divergence G v = (if divergence G v = 2 then 2 else 0) +
      (if divergence G v = 4 then 4 else 0) := by
    intro v
    rcases h24 v with h | h <;> simp [h]
  have hsum2 : ∑ v : V, divergence G v =
      ((Finset.univ.filter (fun v => divergence G v = 2)).card : ℤ) * 2 +
      ((Finset.univ.filter (fun v => divergence G v = 4)).card : ℤ) * 4 := by
    rw [Finset.sum_congr rfl (fun v _ => key v), Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
    simp
  have : ((Finset.univ.filter (fun v => divergence G v = 2)).card : ℤ) * 2 +
      ((Finset.univ.filter (fun v => divergence G v = 4)).card : ℤ) * 4 = 2 * (d : ℤ) := by
    rw [← hsum2, hsum]
  omega
