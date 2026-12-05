import FormalConjectures.ErdosProblems.«1182»

/-! Credit: adapted from the linear-bound proof by @steveDOTdigital. Reused from it: the triangle-free
blow-up of the five-cycle on `2n-1` vertices with classes of size at most `(2n+4)/5`; the graph formed by a
star together with linearly many listed random edges; the count of all lists against the structures they
can avoid; the passage from `sInf` to a copy; and the bound on `F` through `csSup_le'` and `log n → ∞`.
Changed here: vertex `a` simply lies in class `a % 5`, so `omega` handles the five-cycle; only pairs of
sets `A, B` of size at least `n/20` are counted (at most `4^n` pairs, each avoided by a proportion at
most `(399/400)^(C n)` of the lists), by one pigeonhole step; the capacity bound gives two consecutive
classes of that size; and the constant `C` is left unspecified since `log n` exceeds it eventually. -/

open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.befrs_upper := by
  intro ε hε
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/4) (by norm_num : (399/400:ℝ) < 1)
  filter_upwards [Filter.eventually_ge_atTop 200,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C+1:ℝ)] with n _ l
  have : (Erdos1182.F n:ℝ) ≤ (C+1)*n := by
    norm_cast
    apply csSup_le'
    rintro q ⟨_, hq⟩
    by_contra! u
    obtain ⟨L, hL⟩ : ∃ L : Fin (C*n) → Fin n × Fin n, ∀ A B : Finset (Fin n),
        n ≤ 20*#A → n ≤ 20*#B → ∃ t, L t ∈ A ×ˢ B := by
      by_contra! h
      choose A B a b h using h
      obtain ⟨p, hp⟩ := Fintype.exists_lt_card_fiber_of_nsmul_lt_card (fun L => (A L, B L))
        (b := (399/400*n^2:ℝ)^(C*n)) (by
          have e := pow_lt_one₀ (by positivity) (by linarith : 2*2*(399/400:ℝ)^C < 1) (by omega : n ≠ 0)
          rw [mul_pow, mul_pow, ← pow_mul] at e
          have := mul_lt_mul_of_pos_right e (by positivity : 0 < (n^2:ℝ)^(C*n))
          simpa [mul_pow, pow_two, mul_assoc] using this)
      obtain ⟨L, hl⟩ := card_pos.1 (Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) hp))
      obtain rfl := (mem_filter.1 hl).2
      refine hp.not_ge ((Nat.cast_le.2 (card_le_card (t := Fintype.piFinset fun _ => (A L ×ˢ B L)ᶜ) ?_)).trans ?_)
      · intro M hM
        have := h M
        grind [mem_compl]
      · have c := card_compl_add_card (A L ×ˢ B L)
        have := Nat.mul_le_mul (a L) (b L)
        simp only [card_product, Fintype.card_prod, Fintype.card_fin] at c
        have : (400*#(A L ×ˢ B L)ᶜ:ℝ) ≤ 399*n^2 := by exact_mod_cast (by nlinarith)
        simpa using pow_le_pow_left₀ (by positivity) (by linarith) (C*n)
    have : NeZero n := ⟨by omega⟩
    let r := Sum.elim (fun t => s((L t).1, (L t).2)) fun v => s(0, v)
    have g : sInf _ = _ := hq (fromEdgeSet (Set.range r)) (.of_isUniversal (v := 0) fun w h => by simp [r, h]) (by
      rw [edgeSet_fromEdgeSet]
      refine (Set.ncard_le_ncard Set.sdiff_subset).trans ((Finite.card_range_le r).trans ?_)
      simp
      linarith)
    have m := Nat.sInf_mem (Nat.nonempty_of_pos_sInf ((by omega : 0 < 2*n-1).trans_eq g.symm))
    rw [g] at m
    obtain ⟨⟨T⟩⟩ | ⟨⟨f⟩⟩ := m (.fromRel fun a b => (a.1+1)%5 = b.1%5)
    · have t i j h := ((fromRel_adj ..).1 (T.toHom.map_adj (v := i) (w := j) h)).2
      have := t 0 1 (by decide)
      have := t 1 2 (by decide)
      have := t 0 2 (by decide)
      omega
    · have k j : #{x | (f x).1%5 = j} ≤ (2*n+4)/5 := by
        simpa using card_le_card_of_injOn (t := range ((2*n+4)/5)) (fun x => (f x).1/5)
          (fun x _ => by simp; omega)
          (fun x _ y _ _ => f.injective (Fin.ext (by simp at *; omega)))
      have s := card_eq_sum_card_fiberwise (s := univ) (t := range 5) (f := fun x => (f x).1%5)
        (fun _ _ => by simp; omega)
      have e i j (_ : (i+1)%5 = j%5) (v : n ≤ 20*#{x | (f x).1%5 = i}) : 20*#{x | (f x).1%5 = j} < n := by
        by_contra! w
        obtain ⟨t, z⟩ := hL _ _ v w
        simp at z
        have := f.toHom.map_adj ((fromEdgeSet_adj _).2 ⟨⟨.inl t, rfl⟩, fun h => by rw [h] at z; omega⟩)
        exact this.2 ⟨this.1, .inl (by simp; omega)⟩
      simp [sum_range_succ] at s
      have := fun i : Fin 5 => And.intro (k i) (e i ((i+1)%5) (by simp))
      simp [Fin.forall_fin_succ] at this
      omega
  change _ ≤ Real.log n at l
  have p : (0:ℝ) < n := by simp; omega
  apply this.trans_lt
  rw [mul_right_comm]
  gcongr
  nlinarith [C.cast_nonneg (α := ℝ), mul_nonneg hε.le (sq_nonneg (Real.log n))]
