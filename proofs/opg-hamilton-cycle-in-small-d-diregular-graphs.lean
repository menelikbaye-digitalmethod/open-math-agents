import OMAStatements.S_opg_hamilton_cycle_in_small_d_diregular_graphs

open OMA.S_opg_hamilton_cycle_in_small_d_diregular_graphs

abbrev V := Fin 12

def nb (u : V) : List V := [u + 2, u + 3, u + 8]

def graph : Digraph V := ⟨fun u v => v ∈ nb u⟩

instance : DecidableRel graph.Adj := fun u v => inferInstanceAs (Decidable (v ∈ nb u))

def closes (s : V) : Nat → V → List V → Bool
  | 0, u, _ => (nb u).contains s
  | k + 1, u, used => (nb u).any fun v => !(used.contains v) && closes s k v (v :: used)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem nc : closes 0 11 0 [0] = false := by decide +kernel

theorem fl (a : V → V) (hinj : Function.Injective a) (edge : ∀ i, a (finRotate 12 i) ∈ nb (a i))
    (k : ℕ) (i : V) (hi : i.val + k = 11) (used : List V) (pb : ∀ v ∈ used, ∃ j : V, j.val ≤ i.val ∧ a j = v) :
    closes (a 0) k (a i) used := by
  induction k generalizing i used with
  | zero =>
    obtain rfl : i = Fin.last 11 := Fin.ext (by simp; omega)
    simpa [closes, finRotate_last] using edge (Fin.last 11)
  | succ k ih =>
    have hj : finRotate 12 i = ⟨i.val + 1, by omega⟩ := finRotate_of_lt (show i.val < 11 by omega)
    refine List.any_eq_true.mpr ⟨_, hj ▸ edge i, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ih _ (by simp; omega) _ fun v hv => ?_⟩
    · simpa using fun hm => by obtain ⟨t, ht, he⟩ := pb _ hm; have := congrArg Fin.val (hinj he); simp at this; omega
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨_, le_rfl, rfl⟩
      · obtain ⟨t, ht, he⟩ := pb _ hv
        exact ⟨t, by simp; omega, he⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_hamilton_cycle_in_small_d_diregular_graphs.main) := by
  intro claim
  have h := claim V graph 3 (by decide) (by unfold IsOriented; decide +kernel) (by decide +kernel) (by decide)
  rw [HasHamiltonCycle, Fintype.card_fin] at h
  obtain ⟨c, hc⟩ := h
  have := fl (fun i => c i - c 0) (fun i j h => c.injective (sub_left_inj.mp h)) (fun i => by
      have h := hc i
      simp only [graph, nb, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h <;> rw [h] <;> simp [sub_add_eq_add_sub]) 11 0 rfl [c 0 - c 0] (by simp)
  simp [nc] at this
