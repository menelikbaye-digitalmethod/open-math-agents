import OMAStatements.S_oeis_a191107

open OMA.S_oeis_a191107

def g (m : ℕ) : ℕ := Nat.ofDigits 3 (Nat.digits 2 m)

theorem OMA.solution : type_of% @OMA.S_oeis_a191107.main := by
  have ge (m) : g (2 * m) = 3 * g m := by
    rcases m with _ | n <;> simp [g, Nat.ofDigits_cons]
  have go (m) : g (2 * m + 1) = 3 * g m + 1 := by
    rw [add_comm, g, Nat.digits_add 2 (by simp) 1 m (by simp) (by simp), Nat.ofDigits_cons, ← g]
    ring
  have mono : StrictMono (fun m => 3 * g m + 1) := strictMono_nat_of_lt_succ fun m => by
    induction m using Nat.evenOddRec with
    | h0 => decide
    | h_even n _ => rw [ge, go]; omega
    | h_odd n _ => rw [go, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, ge]; omega
  have mem (x) : InA191107 x ↔ ∃ m, 3 * g m + 1 = x := ⟨
    fun h => h.rec ⟨0, rfl⟩ (fun _ ⟨m, _⟩ => ⟨2*m, by rw [ge]; omega⟩)
      fun _ ⟨m, e⟩ => ⟨2*m+1, by rw [go, ← e]⟩,
    fun ⟨m, e⟩ => e ▸ m.evenOddRec .base
      (fun n ih => by rw [ge]; convert ih.step1; omega) fun n ih => by rw [go]; exact ih.step2⟩
  have nth : ∀ j, Nat.nth InA191107 j = 3 * g j + 1 := fun j => by
    rw [← Nat.nth_comp_of_strictMono mono (fun k => (mem k).1) fun hf => absurd hf
      (Set.infinite_of_injective_forall_mem mono.injective fun i => (mem _).2 ⟨i, rfl⟩)]
    simp [fun i => (mem _).2 ⟨i, rfl⟩]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [nth, A003278, g]; omega
  · have := ge (n - 1)
    simp only [nth, A003278, show 2 * n - 1 - 1 = 2 * (n - 1) by omega, g] at this ⊢; omega
