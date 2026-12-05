import OMAStatements.S_mo_466776

open OMA.S_mo_466776

theorem OMA.solution : type_of% @OMA.S_mo_466776.main := by
  let T : Fin 3 → Fin 4 → ℕ := ![![1, 2, 1, 2], ![1, 3, 1, 3], ![2, 3, 2, 3]]
  have lr : ∀ t r, side (T t) r 1 = side (T t) r 3 ∧ side (T t) r 0 = side (T t) r 2 := by decide
  have two : ∀ x y : Fin 3 × Fin 4, side (T x.1) x.2 1 = side (T y.1) y.2 1 → Tiles T {x.1, y.1} :=
    fun x y h => ⟨fun c => if c.1 % 2 = 0 then x else y, fun c => by dsimp only; split_ifs <;> simp,
      fun i j => by simp only [← (lr _ _).1]; split_ifs <;> omega,
      fun i j => by dsimp only; split_ifs <;> exact (lr _ _).2, fun t ht => by
        rcases Finset.mem_insert.1 ht with rfl | ht
        exacts [⟨(0, 0), by simp⟩, ⟨(1, 0), by simp [Finset.mem_singleton.1 ht]⟩]⟩
  refine ⟨3, T, le_rfl, ?_, fun k => ?_⟩
  · rintro ⟨g, -, hE, hN, hu⟩
    have hH (i j : ℤ) := by
      simpa using (show Function.Periodic (fun i => side (T (g (i, j)).1) (g (i, j)).2 1) 1 from
        fun i => ((hE i j).trans (lr _ _).1.symm).symm).int_mul_eq i
    have hV (i j : ℤ) := by
      simpa using (show Function.Periodic (fun j => side (T (g (i, j)).1) (g (i, j)).2 0) 1 from
        fun j => ((hN i j).trans (lr _ _).2.symm).symm).int_mul_eq j
    choose c hc using fun t => hu t (Finset.mem_univ t)
    have key : ∀ r : Fin 3 → Fin 4, ¬ ∀ a b : Fin 3, ∃ t s,
        side (T t) s 0 = side (T a) (r a) 0 ∧ side (T t) s 1 = side (T b) (r b) 1 := by decide +kernel
    refine key (fun t => (g (c t)).2) fun a b => ⟨(g ((c a).1, (c b).2)).1, (g ((c a).1, (c b).2)).2, ?_, ?_⟩
    · have := (hV (c a).1 (c b).2).trans (hV (c a).1 (c a).2).symm
      simpa [hc] using this
    · have := (hH (c a).1 (c b).2).trans (hH (c b).1 (c b).2).symm
      simpa [hc] using this
  · fin_cases k
    exacts [(by decide : Finset.univ.erase (0 : Fin 3) = {1, 2}) ▸ two (1, 0) (2, 0) (by decide),
      (by decide : Finset.univ.erase (1 : Fin 3) = {0, 2}) ▸ two (0, 0) (2, 1) (by decide),
      (by decide : Finset.univ.erase (2 : Fin 3) = {0, 1}) ▸ two (0, 1) (1, 1) (by decide)]
