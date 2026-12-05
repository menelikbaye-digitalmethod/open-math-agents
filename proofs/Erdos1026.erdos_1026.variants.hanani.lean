import FormalConjectures.ErdosProblems.«1026»

/-!
Every sequence of length `n` is a disjoint union of `Nat.sqrt (2n)` monotone subsequences, so the
bound holds for every `n`, without using `ε` to absorb a rounding error. By induction on `k`, a set
`U` of indices with `2|U| < (k+1)^2` is covered by `k` monotone sets. Order `U` by position and
value together, and use Mathlib's `Order.height`. If some height is at least `k`, a chain of
`k+1` elements is increasing and is removed; otherwise the `k` level sets of the height are
decreasing. The cover is made disjoint at the end by choosing one set for each index.

Reused from the previous proof (the incumbent): the overall induction on `k` over index sets `U`
with a quadratic bound on `2|U|`, the case split on a long increasing subset, removing that
subset and applying the induction hypothesis to the rest (with `Fin` cases to add it as a new part),
otherwise splitting by the length of the longest increasing subset ending at an index into
decreasing level sets, and the final choice of `k` close to `√(2n)` with `√(2n) = √2 √n`.
New here: covers in place of partitions, `Order.height` in place of the explicit chain families,
and `k = Nat.sqrt (2n)`.
-/
open Finset Order

theorem OMA.solution : type_of% @Erdos1026.erdos_1026.variants.hanani :=
  fun ε _ => .of_forall fun n x _ => by
  have f k : ∀ U : Finset (Fin n), 2 * #U < (k + 1) ^ 2 → ∃ W : Fin k → Set _,
      (∀ j, MonotoneOn x (W j) ∨ AntitoneOn x (W j)) ∧ ∀ a ∈ U, ∃ j, a ∈ W j := by
    induction k with
    | zero => simp_all
    | succ k v =>
      intro U h
      let : Preorder U := .lift fun a => (a.1, x a)
      by_cases! l : ∃ a : U, (k + 1 : ℕ) ≤ height a
      · have ⟨p, _, l⟩ := exists_series_of_le_height _ l.choose_spec
        let S := univ.map ⟨_, Subtype.val_injective.comp p.strictMono.injective⟩
        have := card_sdiff_add_card_eq_card (by simp [S, subset_iff] : S ⊆ U)
        have ⟨W, w, c⟩ := v (U \ S) (by simp_all [S]; linarith)
        use Fin.cons S W, Fin.cases (.inl ?_) w, fun a m => Fin.exists_fin_succ.2 <| (em _).imp_right fun q => c a (mem_sdiff.2 ⟨m, q⟩)
        simp [MonotoneOn, S]
        exact fun i j t => (le_total i j).elim (p.monotone · |>.2) fun q => t.antisymm (p.monotone q).1 ▸ le_rfl
      · exact ⟨({a | ∃ h : a ∈ U, height (⟨a, h⟩ : U) = ·.1}), fun j => .inr fun a ⟨m, r⟩ b ⟨o, s⟩ t =>
          le_of_not_gt fun q => (r.trans s.symm).not_lt <|
            height_strictMono (Prod.mk_lt_mk.2 (.inr ⟨t, q⟩)) (by simp [r]),
          fun a m =>
            have ⟨i, e, q⟩ := WithTop.lt_iff_exists_coe.1 (l ⟨a, m⟩)
            ⟨⟨i, Nat.cast_lt.1 q⟩, m, e⟩⟩
  obtain ⟨W, w, c⟩ := f _ univ (by simpa using Nat.lt_succ_sqrt' (2 * n))
  simp at c
  choose c h using c
  exact ⟨_, ({a | c a = ·}), by grind [MonotoneOn, AntitoneOn], fun i j e => disjoint_left.2 (by grind), by ext; simp, Real.nat_sqrt_le_real_sqrt.trans (by simp; bound)⟩
