import FormalConjectures.ErdosProblems.«1114»

/-! Shorter proof of `Erdos1114.erdos_1114.variants.rolle` via direct `StrictMono` root counting. -/

open Finset Polynomial

theorem OMA.solution : type_of% @Erdos1114.erdos_1114.variants.rolle := by
  intro N a d hd f hdeg hr
  choose c hI hc using fun k : Fin N =>
    exists_hasDerivAt_eq_zero (a := a + d * k) (b := a + d * (k + 1))
      (by linarith) f.continuous.continuousOn
      (by rw [hr k k.2.le, ← Nat.cast_succ, hr (k + 1) k.2]) fun x _ => f.hasDerivAt x
  have hlt {i j : ℕ} (h : i < j) : a + d * (i + 1) ≤ a + d * j := by
    have : (i + 1 : ℝ) ≤ j := by exact_mod_cast h
    nlinarith
  have hmono : StrictMono c := fun i j h => (hI i).2.trans_le (hlt h) |>.trans (hI j).1
  have hf' : f.derivative ≠ 0 := by simp [hdeg]
  have heq : univ.image c = f.derivative.roots.toFinset :=
    eq_of_subset_of_card_le (by simpa [subset_iff, mem_roots hf'] using hc) <| by
      rw [card_image_of_injective _ hmono.injective, card_fin]
      exact (Multiset.toFinset_card_le _).trans <|
        (card_roots' _).trans ((natDegree_derivative_le _).trans (by omega))
  have hall {x} (hx : f.derivative.eval x = 0) : ∃ k : Fin N, c k = x := by
    simpa [← heq] using Multiset.mem_toFinset.mpr ((mem_roots hf').mpr hx)
  refine ⟨fun k hk => ⟨c ⟨k, hk⟩, ⟨hI ⟨k, hk⟩, hc _⟩, fun y ⟨hy, hy0⟩ => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨j, rfl⟩ := hall hy0
    rcases lt_trichotomy j.1 k with h | h | h
    · linarith [(hI j).2, hlt h, hy.1]
    · exact congrArg c (Fin.ext h)
    · linarith [hy.2, hlt h, (hI j).1]
  · obtain ⟨k, rfl⟩ := hall hx
    exact ⟨k, k.2, hI k⟩
