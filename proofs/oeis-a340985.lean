import OMAStatements.S_oeis_a340985
import Mathlib

/-!
Proof of the note on OEIS A340985: if every `m ≥ 1` reaches 1 under the Collatz function `T`,
the Collatz digraph of order `n > 1` has `A008615(n+7)` weakly connected components.

For a vertex `v` follow `v, T v, T (T v), ...` until reaching 1 or a vertex `r` with `T r > n`
(this happens since the orbit reaches 1). Call the stopping vertex `root v`. Along every arrow
`u -> T u` inside `{1..n}` the root does not change, and every vertex is joined to its root, so
the components correspond to the possible roots: 1 and the odd `r ≤ n` with `(3r+1)/2 > n`.
These are `1` and `2t+1` for `(n+1)/3 ≤ t ≤ (n-1)/2`.
-/

namespace OMA.A340985Proof

open OMA.S_oeis_a340985

theorem T_pos {m : ℕ} (h : 1 ≤ m) : 1 ≤ T m := by unfold T; split_ifs <;> omega

theorem T_ne {m : ℕ} (h : 1 ≤ m) : T m ≠ m := by unfold T; split_ifs <;> omega

theorem adj_iff {n : ℕ} (u v : V n) :
    (G n).Adj u v ↔ u ≠ v ∧ (T u.1 = v.1 ∨ T v.1 = u.1) := SimpleGraph.fromRel_adj _ _ _

theorem adj_of {n : ℕ} (u v : V n) (h : T u.1 = v.1) : (G n).Adj u v := by
  rw [adj_iff]
  refine ⟨?_, Or.inl h⟩
  rintro rfl
  exact T_ne u.2.1 h

/-- The stopping condition at step `j` of the orbit of `v`. -/
def P (n v j : ℕ) : Prop := T^[j] v = 1 ∨ n < T (T^[j] v)

/-- The Collatz conjecture for the starting values `1, ..., n`. -/
def Hyp (n : ℕ) : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ k : ℕ, T^[k] m = 1

section

variable {n : ℕ} (hC : Hyp n)

theorem hex {n : ℕ} (hC : Hyp n) (v : V n) : ∃ j, P n v.1 j := by
  obtain ⟨k, hk⟩ := hC v.1 v.2.1 v.2.2
  exact ⟨k, Or.inl hk⟩

open Classical in
/-- The stopping time. -/
noncomputable def jj (v : V n) : ℕ := Nat.find (hex hC v)

/-- The stopping vertex. -/
noncomputable def root (v : V n) : ℕ := T^[jj hC v] v.1

theorem iter_range (v : V n) : ∀ i, i ≤ jj hC v → 1 ≤ T^[i] v.1 ∧ T^[i] v.1 ≤ n := by
  intro i
  induction i with
  | zero => intro _; exact v.2
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hmin : ¬ P n v.1 i := by
      classical
      exact Nat.find_min (hex hC v) (show i < Nat.find (hex hC v) from hi)
    simp only [P, not_or, not_lt] at hmin
    rw [Function.iterate_succ_apply']
    exact ⟨T_pos h1.1, hmin.2⟩

theorem reach (v : V n) : ∀ i (hi : i ≤ jj hC v),
    (G n).Reachable v ⟨T^[i] v.1, iter_range hC v i hi⟩ := by
  intro i
  induction i with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable (adj_of _ _ ?_))
    simp only [Function.iterate_succ_apply']

theorem root_mem (v : V n) : 1 ≤ root hC v ∧ root hC v ≤ n := iter_range hC v _ le_rfl

theorem root_prop (v : V n) : root hC v = 1 ∨ n < T (root hC v) := by
  classical
  exact Nat.find_spec (hex hC v)

theorem root_reach (v : V n) : (G n).Reachable v ⟨root hC v, root_mem hC v⟩ :=
  reach hC v _ le_rfl

theorem root_self (v : V n) (h : P n v.1 0) : root hC v = v.1 := by
  classical
  have : jj hC v = 0 := Nat.find_eq_zero (hex hC v) |>.mpr h
  simp [root, this]

theorem root_step (v w : V n) (h : T v.1 = w.1) (h0 : ¬ P n v.1 0) :
    root hC v = root hC w := by
  classical
  have e : ∀ j, P n v.1 (j + 1) ↔ P n w.1 j := by
    intro j
    simp only [P, Function.iterate_succ_apply, h]
  have h₂ : ∃ j, P n v.1 (j + 1) := ⟨_, (e _).mpr (Nat.find_spec (hex hC w))⟩
  have hj : jj hC v = Nat.find h₂ + 1 := Nat.find_comp_succ (hex hC v) h₂ h0
  have hf : Nat.find h₂ = jj hC w := by
    apply le_antisymm
    · exact Nat.find_min' _ ((e _).mpr (Nat.find_spec (hex hC w)))
    · exact Nat.find_min' _ ((e _).mp (Nat.find_spec h₂))
  simp only [root]
  rw [hj, hf, Function.iterate_succ_apply, h]

theorem root_edge (u w : V n) (h : T u.1 = w.1) : root hC u = root hC w := by
  by_cases h0 : P n u.1 0
  · have hu : u.1 = 1 := by
      rcases h0 with h0 | h0
      · simpa using h0
      · simp only [Function.iterate_zero, id] at h0; have := w.2.2; omega
    have hw : w.1 = 2 := by rw [← h, hu]; decide
    have hw0 : ¬ P n w.1 0 := by
      simp only [P, Function.iterate_zero, id, hw, not_or]
      refine ⟨by omega, ?_⟩
      have := w.2.2
      have h2 : T 2 = 1 := by decide
      rw [h2]; omega
    rw [root_step hC w u (by rw [hw, hu]; decide) hw0]
  · exact root_step hC u w h h0

theorem root_adj (u w : V n) (h : (G n).Adj u w) : root hC u = root hC w := by
  rw [adj_iff] at h
  rcases h.2 with h | h
  · exact root_edge hC u w h
  · exact (root_edge hC w u h).symm

theorem root_walk {u w : V n} (p : (G n).Walk u w) : root hC u = root hC w := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (root_adj hC _ _ h).trans ih

/-- The root of a component. -/
noncomputable def phi : (G n).ConnectedComponent → ℕ :=
  SimpleGraph.ConnectedComponent.lift (root hC) fun _ _ p _ => root_walk hC p

theorem phi_mk (v : V n) : phi hC ((G n).connectedComponentMk v) = root hC v := rfl

theorem phi_inj : Function.Injective (phi hC) := by
  intro c₁ c₂ h
  induction c₁ using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with
    | h w =>
      rw [phi_mk, phi_mk] at h
      apply SimpleGraph.ConnectedComponent.eq.mpr
      have h1 := root_reach hC v
      have h2 := root_reach hC w
      have e : (⟨root hC v, root_mem hC v⟩ : V n) = ⟨root hC w, root_mem hC w⟩ := Subtype.ext h
      rw [e] at h1
      exact h1.trans h2.symm

theorem phi_range :
    Set.range (phi hC) = ↑((Finset.Icc 1 n).filter (fun r => r = 1 ∨ n < T r)) := by
  ext r
  simp only [Set.mem_range, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, rfl⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      rw [phi_mk]
      exact ⟨root_mem hC v, root_prop hC v⟩
  · rintro ⟨hr, hp⟩
    refine ⟨(G n).connectedComponentMk ⟨r, hr⟩, ?_⟩
    rw [phi_mk]
    exact root_self hC ⟨r, hr⟩ (by simpa [P] using hp)

theorem card_eq {n : ℕ} (hC : Hyp n) :
    Nat.card (G n).ConnectedComponent = ((Finset.Icc 1 n).filter (fun r => r = 1 ∨ n < T r)).card := by
  rw [← Set.ncard_range_of_injective (phi_inj hC), phi_range hC, Set.ncard_coe_finset]

end

theorem filter_eq (n : ℕ) (hn : 1 < n) :
    (Finset.Icc 1 n).filter (fun r => r = 1 ∨ n < T r) =
      insert 1 ((Finset.Icc ((n + 1) / 3) ((n - 1) / 2)).image fun t => 2 * t + 1) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact Or.inl h3
    · unfold T at h3
      split_ifs at h3 with hr
      · omega
      · exact Or.inr ⟨r / 2, ⟨by omega, by omega⟩, by omega⟩
  · rintro (rfl | ⟨t, ⟨h1, h2⟩, rfl⟩)
    · exact ⟨⟨le_rfl, by omega⟩, Or.inl rfl⟩
    · refine ⟨⟨by omega, by omega⟩, Or.inr ?_⟩
      unfold T
      rw [if_neg (by omega)]
      omega

theorem count (n : ℕ) (hn : 1 < n) :
    ((Finset.Icc 1 n).filter (fun r => r = 1 ∨ n < T r)).card = A008615 (n + 7) := by
  rw [filter_eq n hn, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    (fun a b h => by simpa using h), Nat.card_Icc]
  · unfold A008615; omega
  · simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro t h1 h3
    omega

theorem main_aux (n : ℕ) (hn : 1 < n) (hC : Hyp n) :
    Nat.card (G n).ConnectedComponent = A008615 (n + 7) := by
  rw [card_eq hC, count n hn]

end OMA.A340985Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340985.main := by
  intro hC n hn
  exact OMA.A340985Proof.main_aux n hn fun m h1 _ => hC m h1
