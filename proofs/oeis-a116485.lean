import OMAStatements.S_oeis_a116485

/-! Irwin's permutation identity. The reverse-complement and inverse symmetries
used in @bnb9001's proof combine into reflection across the antidiagonal. -/

open Equiv Finset OMA.S_oeis_a116485

private def reflect {n : ℕ} (π : Perm (Fin n)) : Perm (Fin n) :=
  Fin.revPerm * π⁻¹ * Fin.revPerm

private theorem reflect_twice {n : ℕ} (π : Perm (Fin n)) : reflect (reflect π) = π := by
  ext i
  simp [reflect]

private theorem transport {n k : ℕ} {π : Perm (Fin n)} {σ : Perm (Fin k)}
    (h : Contains π σ) : Contains (reflect π) (reflect σ) := by
  obtain ⟨f, hf⟩ := h
  let g (i : Fin k) := (π (f (σ⁻¹ i.rev))).rev
  have hg : StrictMono g := by
    intro i j hij
    apply Fin.rev_lt_rev.mpr
    apply (hf _ _).mpr
    simpa using Fin.rev_lt_rev.mpr hij
  refine ⟨OrderEmbedding.ofStrictMono g hg, fun i j => ?_⟩
  simp [reflect, g]

theorem OMA.solution : type_of% @OMA.S_oeis_a116485.main := by
  intro n _
  classical
  have pat : reflect pat12453 = pat23145 := by decide
  have same : a n = (univ.filter fun π : Perm (Fin n) => ¬ Contains π pat23145).card := by
    apply Finset.card_equiv ⟨reflect, reflect, reflect_twice, reflect_twice⟩
    intro π
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_fn_mk, ← pat]
    apply not_congr
    exact ⟨transport, fun h => by simpa only [reflect_twice] using transport h⟩
  rw [same, b, add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_perm,
    Fintype.card_fin]
