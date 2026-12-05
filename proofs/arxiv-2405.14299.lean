import OMAStatements.S_arxiv_2405_14299
import Mathlib

-- Lemma 4 and Corollary 5 of arXiv:2405.14299. Walk down the model: start in T_t and repeatedly
-- pick a neighbour in the previous part. The vertex in T_i has neighbours in all earlier parts and
-- the next path vertex, all in distinct parts, which bounds its degree from below.

namespace OMA.Proof_arxiv_2405_14299

theorem deg_ge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ℕ → Set V) (hP : ∀ j k, j ≠ k → Disjoint (P j) (P k)) (w : V) (I : Finset ℕ)
    (hex : ∀ j ∈ I, ∃ u ∈ P j, G.Adj w u) : I.card ≤ G.degree w := by
  classical
  let f : ℕ → V := fun j => if h : ∃ u ∈ P j, G.Adj w u then h.choose else w
  have hf : ∀ j ∈ I, f j ∈ P j ∧ G.Adj w (f j) := by
    intro j hj
    have h := hex j hj
    simp only [f, dif_pos h]
    exact h.choose_spec
  rw [← G.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact (hf j hj).2
  · intro j hj k hk hjk
    by_contra hne
    exact Set.disjoint_left.mp (hP j k hne) (hf j hj).1 (hjk ▸ (hf k hk).1)

theorem part1 (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (T : Fin t → Set V) (ht : 1 ≤ t)
    (hne : ∀ i, (T i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hdom : ∀ i j : Fin t, i < j → ∀ w ∈ T j, ∃ u ∈ T i, G.Adj w u) :
    ∃ v : Fin t → V, Function.Injective v ∧
        (∀ i j : Fin t, j.val = i.val + 1 → G.Adj (v i) (v j)) ∧
        (∀ i : Fin t, i.val + 1 = t → t - 1 ≤ G.degree (v i)) ∧
        (∀ i : Fin t, i.val + 1 < t → i.val + 1 ≤ G.degree (v i)) := by
  classical
  let P : ℕ → Set V := fun n => if h : n < t then T ⟨n, h⟩ else ∅
  have hPT : ∀ (n : ℕ) (h : n < t), P n = T ⟨n, h⟩ := fun n h => by simp only [P, dif_pos h]
  have hPdisj : ∀ j k, j ≠ k → Disjoint (P j) (P k) := by
    intro j k hjk
    by_cases hj : j < t
    · by_cases hk : k < t
      · rw [hPT j hj, hPT k hk]; exact hdisj _ _ (fun h => hjk (by simpa using congrArg Fin.val h))
      · simp only [P, dif_neg hk]; exact Set.disjoint_empty _
    · simp only [P, dif_neg hj]; exact Set.empty_disjoint _
  have hPdom : ∀ i j, i < j → j < t → ∀ w ∈ P j, ∃ u ∈ P i, G.Adj w u := by
    intro i j hij hj w hw
    rw [hPT j hj] at hw
    obtain ⟨u, hu, hadj⟩ := hdom ⟨i, by omega⟩ ⟨j, hj⟩ (by simpa using hij) w hw
    exact ⟨u, by rw [hPT i (by omega)]; exact hu, hadj⟩
  obtain ⟨x0, hx0⟩ := hne ⟨t - 1, by omega⟩
  let step : ℕ → V → V := fun k y => if h : ∃ u ∈ P (t - 2 - k), G.Adj y u then h.choose else y
  let g : ℕ → V := fun k => Nat.rec (motive := fun _ => V) x0 step k
  have hgs : ∀ k, g (k + 1) = step k (g k) := fun k => rfl
  have hinv : ∀ k, k < t → g k ∈ P (t - 1 - k) ∧ (0 < k → G.Adj (g (k - 1)) (g k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
      rw [hPT _ (by omega)]
      exact hx0
    | succ k ih =>
      intro hk
      have hmem := (ih (by omega)).1
      have hex : ∃ u ∈ P (t - 2 - k), G.Adj (g k) u :=
        hPdom (t - 2 - k) (t - 1 - k) (by omega) (by omega) (g k) hmem
      have hst : step k (g k) = hex.choose := dif_pos hex
      rw [hgs k, hst]
      refine ⟨?_, fun _ => ?_⟩
      · rw [show t - 1 - (k + 1) = t - 2 - k by omega]; exact hex.choose_spec.1
      · simp only [Nat.add_sub_cancel]; exact hex.choose_spec.2
  let v : Fin t → V := fun i => g (t - 1 - i.val)
  have hvmem : ∀ i : Fin t, v i ∈ T i := by
    intro i
    have := (hinv (t - 1 - i.val) (by omega)).1
    rw [show t - 1 - (t - 1 - i.val) = i.val by omega, hPT i.val i.isLt] at this
    exact this
  have hvP : ∀ i : Fin t, v i ∈ P i.val := fun i => by rw [hPT i.val i.isLt]; exact hvmem i
  have hpath : ∀ i j : Fin t, j.val = i.val + 1 → G.Adj (v i) (v j) := by
    intro i j hij
    have h := (hinv (t - 1 - i.val) (by omega)).2 (by omega)
    rw [show t - 1 - i.val - 1 = t - 1 - j.val by omega] at h
    exact h.symm
  refine ⟨v, ?_, hpath, ?_, ?_⟩
  · intro i j hij
    by_contra hne'
    exact Set.disjoint_left.mp (hdisj i j hne') (hvmem i) (hij ▸ hvmem j)
  · intro i hi
    have := deg_ge G P hPdisj (v i) (Finset.range (t - 1)) (by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact hPdom j i.val (by omega) i.isLt (v i) (hvP i))
    simpa using this
  · intro i hi
    have := deg_ge G P hPdisj (v i) (insert (i.val + 1) (Finset.range i.val)) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨v ⟨i.val + 1, hi⟩, hvP ⟨i.val + 1, hi⟩, hpath i ⟨i.val + 1, hi⟩ rfl⟩
      · have hj' := Finset.mem_range.mp hj
        exact hPdom j i.val hj' i.isLt (v i) (hvP i))
    rw [Finset.card_insert_of_notMem (by simp)] at this
    simpa using this

end OMA.Proof_arxiv_2405_14299

open OMA.Proof_arxiv_2405_14299 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_14299.main := by
  intro V _ _ G _
  refine ⟨fun t T ht hne hdisj _ hdom => part1 V G t T ht hne hdisj hdom, ?_⟩
  rintro Δ hΔ ⟨T, hne, hdisj, _, hdom⟩
  obtain ⟨v, _, _, hlast, _⟩ := part1 V G (Δ + 2) T (by omega) hne hdisj hdom
  have := hlast ⟨Δ + 1, by omega⟩ rfl
  have := hΔ (v ⟨Δ + 1, by omega⟩)
  omega
