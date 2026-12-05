import OMAStatements.S_mo_453958

open OMA.S_mo_453958 Polynomial Function

private lemma firstHit {K : Type} [Field K] [Fintype K] (f : Polynomial K) (x : K)
    (h : succeeds f x) :
    ∃ t < Fintype.card K, f.eval ((step f)^[t] x) = 0 := by
  classical
  let t := Nat.find h
  have ht : f.eval ((step f)^[t] x) = 0 := Nat.find_spec h
  let g : Fin (t+1) → K := fun i => (step f)^[i.val] x
  have noEarlier (i j : Fin (t+1)) (hlt : i < j) (he : g i = g j) : False := by
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at hlt
    have e := congrArg ((step f)^[t-j.val]) he
    change (step f)^[t-j.val] ((step f)^[i.val] x) = (step f)^[t-j.val] ((step f)^[j.val] x) at e
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega : j.val ≤ t)] at e
    exact (Nat.find_min h (show t-j.val+i.val < t by omega)) (e.symm ▸ ht)
  have hg : Injective g := by
    intro i j he
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (noEarlier i j hlt he).elim
    · rfl
    · exact (noEarlier j i hgt he.symm).elim
  have hc := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at hc
  exact ⟨t, by omega, ht⟩

private lemma goodStarts {K : Type} [Field K] (f : Polynomial K) (a : K)
    (ha : f.eval a = 0) : succeeds f a ∧ succeeds f (a-1) := by
  refine ⟨⟨0,ha⟩, ?_⟩
  by_cases h : f.eval (a-1) = 0
  · exact ⟨0,h⟩
  · refine ⟨1, ?_⟩
    simpa [step, ha, div_neg, div_self h] using ha

theorem OMA.solution : type_of% @OMA.S_mo_453958.main := by
  intro K _ _
  classical
  refine ⟨fun f x => ⟨firstHit f x, fun ⟨t,_,ht⟩ => ⟨t,ht⟩⟩, goodStarts, ?_⟩
  intro N a
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  let d := (q-1)*(N+1)
  have hd : 0 < d := Nat.mul_pos (by omega) (by omega)
  let f : Polynomial K := (X-C a)^d
  have hfa : f.eval a = 0 := by simp [f,hd.ne']
  have off (x : K) (hx : x ≠ a) : f.eval x = 1 := by
    simp [f,d,pow_mul,FiniteField.pow_card_sub_one_eq_one (x-a) (sub_ne_zero.mpr hx),q]
  refine ⟨f, ?_, hfa, ?_⟩
  · simp [f]
    dsimp [d]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ q),
      Nat.mul_le_mul_right (N+1) (by omega : 1 ≤ q-1)]
  · intro x
    constructor
    · contrapose!
      rintro ⟨hx,hy⟩
      have h1 := off x hx
      have h2 := off (x+1) (by intro h; apply hy; linear_combination h)
      have fixed : step f x = x := by simp [step,h1,h2]
      rintro ⟨t,ht⟩
      rw [Function.iterate_fixed fixed t, h1] at ht
      exact one_ne_zero ht
    · rintro (h | h)
      · rw [h]; exact (goodStarts f a hfa).1
      · rw [h]; exact (goodStarts f a hfa).2
