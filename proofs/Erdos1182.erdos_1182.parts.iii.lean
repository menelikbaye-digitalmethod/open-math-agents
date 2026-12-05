import FormalConjectures.ErdosProblems.«1182»

/-! Credit: shortened from the proof by @steveDOTdigital, and adapted from our own published proof of the
sibling `befrs_upper` (itself adapted from @steveDOTdigital's linear bound). Reused: the triangle-free blow-up
of the five-cycle on `2n-1` vertices; the graph formed by a star together with linearly many listed random
edges; counting all edge lists against the pairs of sets they can avoid; the passage from `sInf` to a copy;
the capacity bound giving two consecutive large classes; the linear bound on `F n` through `csSup`
contradicting the divergence of `F n / n`; and, from `befrs_upper`, vertex `a` lying in class `a % 5`, the
single pigeonhole step on lists, and the unspecified constant `C`.
Changed here: a single `n` is taken with `F n > (C+1) n`, so every listed graph is good. Hence every list
directly gives a copy in the blow-up complement and so a pair of sets of size at least `n/30` whose product
it avoids; no good list is extracted first. One pigeonhole step over the at most `4^n` pairs is then a
contradiction. Class capacity is simply bounded by `4n/9`. -/

open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.parts.iii := by
  intro h
  obtain ⟨C, _⟩ : ∃ C, (899/900:ℝ)^C < 1/4 := exists_pow_lt_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, l, _⟩ := ((h.eventually_gt_atTop (C+1:ℝ)).and (Filter.eventually_ge_atTop 99)).exists
  rw [lt_div_iff₀ (by simp; omega)] at l
  norm_cast at l
  obtain ⟨q, ⟨_, hq⟩, u⟩ := exists_lt_of_lt_csSup' l
  have (L : Fin (C*n) → Fin n × Fin n) : ∃ p : Finset (Fin n) × Finset (Fin n),
      900*#(p.1 ×ˢ p.2)ᶜ ≤ 899*(n*n) ∧ ∀ t, L t ∉ p.1 ×ˢ p.2 := by
    have : NeZero n := ⟨by omega⟩
    have g : sInf _ = _ := hq (fromEdgeSet (.range (Sum.elim (Quot.mk _ ∘ L) fun v => s(0, v)))) (.of_isUniversal (v := 0) fun w h => by simp [h]) (by
      grw [edgeSet_fromEdgeSet, Set.sdiff_subset]
      apply (Finite.card_range_le _).trans
      simp
      linarith
      exact Set.toFinite _)
    have m := Nat.sInf_mem (Nat.nonempty_of_pos_sInf (by rw [g]; omega))
    rw [g] at m
    obtain ⟨⟨T⟩⟩ | ⟨⟨f⟩⟩ := m (.fromRel fun a b => (a.1+1)%5 = b.1%5)
    · have t i j h := (T.toHom.map_adj (v := i) (w := j) h).2
      grind [t 0 1 (by simp), t 1 2 (by simp), t 0 2 (by simp)]
    · let S i : Finset (Fin n) := {x | Fin.ofNat 5 (f x) = i}
      have s : #univ = ∑ i, #(S i) := card_eq_sum_card_fiberwise (by simp)
      have k j : #(S j) ≤ 4*n/9 := by
        simpa using card_le_card_of_injOn (t := range (4*n/9)) (fun x => (f x).1/5)
          (fun x _ => by simp; omega)
          (fun x _ y _ _ => f.injective (Fin.ext (by simp [S, Fin.ext_iff] at *; omega)))
      obtain ⟨i, v, w⟩ : ∃ i, n ≤ 30*#(S i) ∧ n ≤ 30*#(S (i+1)) := by
        by_contra! e
        simp [Fin.sum_univ_five, Fin.forall_fin_succ] at s k e
        omega
      refine ⟨(S i, S (i+1)), by have := Nat.mul_le_mul v w; simp [card_compl]; grind, fun t z => ?_⟩
      simp [S, Fin.ext_iff, Fin.val_add] at z
      have := f.toHom.map_adj ((fromEdgeSet_adj _).2 ⟨⟨.inl t, rfl⟩, by grind⟩)
      exact this.2 ⟨this.1, .inl (by simp; omega)⟩
  choose p a h using this
  obtain ⟨y, hp⟩ := Fintype.exists_lt_card_fiber_of_nsmul_lt_card p
    (b := (899/900*(n*n):ℝ)^(C*n)) (by
      simpa [mul_pow, pow_mul, mul_assoc] using mul_lt_of_lt_one_left (by positivity : 0 < (n*n:ℝ)^(C*n))
        (pow_lt_one₀ (by positivity) (by linarith : 2*2*(899/900:ℝ)^C < 1) (by omega : n ≠ 0)))
  obtain ⟨L, l⟩ := card_pos.1 (Nat.cast_pos.1 (hp.trans_le' (by positivity)))
  cases (mem_filter.1 l).2
  rify at a
  refine hp.not_ge ((Nat.cast_le.2 (card_le_card (t := Fintype.piFinset fun _ => ((p L).1 ×ˢ (p L).2)ᶜ) fun M _ => by have := h M; grind [mem_compl])).trans ?_)
  simpa using pow_le_pow_left₀ (by positivity) (by linarith [a L]) (C*n)
