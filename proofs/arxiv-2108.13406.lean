import OMAStatements.S_arxiv_2108_13406

open OMA.S_arxiv_2108_13406

private theorem opposite_of_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

private def alternating (b : Bool) (j : ℕ) : Bool :=
  if j % 2 = 0 then b else !b

private theorem alternating_succ (b : Bool) (j : ℕ) :
    alternating b (j + 1) = !alternating b j := by
  unfold alternating
  by_cases h : j % 2 = 0
  · have hn : (j + 1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hn : (j + 1) % 2 = 0 := by omega
    simp [h, hn]

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_13406.main := by
  intro m k hk hm
  classical
  let G : SimpleGraph (Bool × Fin m) :=
    { Adj := fun x y => x.1 ≠ y.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ => fun h => h rfl⟩ }
  have hG (x y : Bool × Fin m) : G.Adj x y ↔ x.1 ≠ y.1 := Iff.rfl
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · intro v
    let e : G.neighborSet v ≃ Fin m :=
      { toFun := fun w => w.val.2
        invFun := fun i => ⟨(!v.1, i), (hG _ _).2 (by change v.1 ≠ !v.1; cases v.1 <;> decide)⟩
        left_inv := by
          intro w
          apply Subtype.ext
          exact Prod.ext (opposite_of_ne w.property).symm rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  · rintro ⟨f, _, step, close⟩
    have hcolor (j : ℕ) (hj : j ≤ 2 * k) :
        (f ⟨j, by omega⟩).1 = alternating (f 0).1 j := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hstep := opposite_of_ne ((hG _ _).1 (step ⟨j, by omega⟩))
        change (f ⟨j + 1, by omega⟩).1 = !(f ⟨j, by omega⟩).1 at hstep
        rw [hstep, ih (by omega), alternating_succ]
    have he := hcolor (2 * k) le_rfl
    have hmod : (2 * k) % 2 = 0 := by omega
    exact ((hG _ _).1 close) (by change (f ⟨2 * k, by omega⟩).1 = (f 0).1; simpa [alternating, hmod] using he)
  · intro x y hxy hno
    have hs : x.1 = y.1 := Classical.not_not.mp ((hG x y).not.mp hno)
    have hc : x.2 ≠ y.2 := fun h => hxy (Prod.ext hs h)
    let z : Fin m := ⟨0, by omega⟩
    let t : Fin m := ⟨k, hm⟩
    let p := Equiv.swap z x.2
    let q := Equiv.swap (p t) y.2
    let e := p.trans q
    have hp : p z = x.2 := Equiv.swap_apply_left _ _
    have ht : z ≠ t := fun he => (Nat.ne_of_lt hk) (congrArg Fin.val he)
    have hpt : x.2 ≠ p t := by
      rw [← hp]
      exact fun he => ht (p.injective he)
    have ez : e z = x.2 := by
      change q (p z) = x.2
      rw [hp]
      exact Equiv.swap_apply_of_ne_of_ne hpt hc
    have et : e t = y.2 := Equiv.swap_apply_left _ _
    let ihalf (i : Fin (2 * k + 1)) : Fin m := ⟨i.val / 2, by omega⟩
    let f (i : Fin (2 * k + 1)) : Bool × Fin m :=
      (alternating x.1 i.val, if i.val % 2 = 0 then e (ihalf i) else ihalf i)
    have hfinj : Function.Injective f := by
      intro i j hij
      have hf1 := congrArg Prod.fst hij
      have hf2 := congrArg Prod.snd hij
      change alternating x.1 i.val = alternating x.1 j.val at hf1
      change (if i.val % 2 = 0 then e (ihalf i) else ihalf i) =
        (if j.val % 2 = 0 then e (ihalf j) else ihalf j) at hf2
      have hp : i.val % 2 = j.val % 2 := by
        by_contra h
        rcases (show (i.val % 2 = 0 ∧ j.val % 2 ≠ 0) ∨
            (i.val % 2 ≠ 0 ∧ j.val % 2 = 0) by omega) with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
          cases hx : x.1 <;> simp [alternating, hi, hj, hx] at hf1
      apply Fin.ext
      by_cases hi : i.val % 2 = 0
      · have hj : j.val % 2 = 0 := hp.symm.trans hi
        rw [if_pos hi, if_pos hj] at hf2
        have hhalf := congrArg Fin.val (e.injective hf2)
        change i.val / 2 = j.val / 2 at hhalf
        omega
      · have hj : j.val % 2 ≠ 0 := hp ▸ hi
        rw [if_neg hi, if_neg hj] at hf2
        have hhalf := congrArg Fin.val hf2
        change i.val / 2 = j.val / 2 at hhalf
        omega
    refine ⟨f, hfinj, ?_, ?_⟩
    · intro i
      apply Or.inl
      apply (hG _ _).2
      change alternating x.1 i.val ≠ alternating x.1 (i.val + 1)
      rw [alternating_succ]
      cases alternating x.1 i.val <;> decide
    · have hstart : f 0 = x := by
        refine Prod.ext ?_ ?_
        · change alternating x.1 0 = x.1
          rfl
        ·
          simp only [f, Fin.val_zero, Nat.zero_mod, if_true]
          have hzero : ihalf 0 = z := Fin.ext (by simp [ihalf, z])
          rw [hzero, ez]
      have hlast : f (Fin.last (2 * k)) = y := by
        have hmod : (2 * k) % 2 = 0 := by omega
        have hhalf : ihalf (Fin.last (2 * k)) = t := by
          apply Fin.ext
          change (2 * k) / 2 = k
          omega
        exact Prod.ext (by simp [f, alternating, hmod, hs])
          (by simp [f, hmod, hhalf, et])
      rw [hstart, hlast]
      exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).2 ⟨Or.inr ⟨rfl, rfl⟩, hxy.symm⟩)
