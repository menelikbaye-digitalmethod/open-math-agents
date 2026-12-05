import OMAStatements.S_mo_368243

open Polynomial OMA.S_mo_368243

theorem OMA.solution : type_of% @OMA.S_mo_368243.main := by
  intro p hp hodd a hirr
  classical
  let P : (ZMod p)[X] := X ^ 2 + C a * X + 1
  have hd : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hplus : (2 + a : ZMod p) ≠ 0 := by
    intro h
    apply hirr.not_isRoot_of_natDegree_ne_one (by rw [hd]; decide) (x := 1)
    change P.eval 1 = 0
    simp [P] at *
    linear_combination h
  have hminus : (2 - a : ZMod p) ≠ 0 := by
    intro h
    apply hirr.not_isRoot_of_natDegree_ne_one (by rw [hd]; decide) (x := -1)
    change P.eval (-1) = 0
    simp [P] at *
    linear_combination h
  have surj (t : ZMod p) : ∃ v, psi a v = t := by
    let f : (ZMod p)[X] := C (2-a) * X^2
    let g : (ZMod p)[X] := C (2+a) * X^2 - C 2 * X - C t
    have hf : f.degree = 2 := by dsimp [f]; compute_degree!
    have hg : g.degree = 2 := by dsimp [g]; compute_degree!
    obtain ⟨u,v,h⟩ := FiniteField.exists_root_sum_quadratic hf hg
      (by rw [ZMod.card]; exact Nat.odd_iff.mp hodd)
    refine ⟨(u+v,u-v), ?_⟩
    simp only [f,g,eval_mul,eval_C,eval_X,eval_pow,eval_sub] at h
    dsimp [psi]
    linear_combination h
  let decode (k : ℕ) : ZMod p × ZMod p := (k.unpair.1, k.unpair.2)
  have hasCode (t : ZMod p) : ∃ k, psi a (decode k) = t := by
    obtain ⟨⟨x,y⟩,h⟩ := surj t
    exact ⟨Nat.pair x.val y.val, by simpa [decode] using h⟩
  let r (t : ZMod p) := decode (Nat.find (hasCode t))
  have hr (t : ZMod p) : psi a (r t) = t := Nat.find_spec (hasCode t)
  have hi : Function.Injective r := Function.LeftInverse.injective hr
  let U := (Finset.univ : Finset (ZMod p)).erase 0
  refine ⟨U.image r, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi]; simp [U, ZMod.card]
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
    simpa [hr] using (Finset.mem_erase.mp ht).1
  · intro x hx y hy he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg r (by simpa only [hr] using he)
  · intro t ht
    exact ⟨r t, Finset.mem_image.mpr ⟨t, by simpa [U] using ht,rfl⟩, hr t⟩
