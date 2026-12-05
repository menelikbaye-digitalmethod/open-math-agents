import OMAStatements.S_mo_385079

-- Problem: a strengthening of Freiman's theorem with structured covers (MathOverflow 385079)
-- The formal statement is false: with G = (ZMod 2)^(2d+1) and A = B = G the doubling
-- constant is 1, but a union of d generalized progressions of dimension d in a group of
-- exponent 2 has at most d * 2^d < 2^(2d+1) elements, so it cannot contain A.

open OMA.S_mo_385079 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385079.main) := by
  intro h
  obtain ⟨d, hd⟩ := h 1 1 one_pos one_pos
  obtain ⟨A', B', hA, -, ⟨P, hP, hU⟩, -, -⟩ := hd (Fin (2 * d + 1) → ZMod 2) Finset.univ
    Finset.univ rfl (by
      rw [one_mul]
      exact_mod_cast Finset.card_le_univ _)
  choose a v N hPe using hP
  have hsurj : Function.Surjective (fun p : Fin d × (Fin d → ZMod 2) =>
      a p.1 + ∑ i, p.2 i • v p.1 i) := by
    intro x
    have hx : x ∈ (A' : Set (Fin (2 * d + 1) → ZMod 2)) := hA (Finset.mem_univ x)
    rw [hU, Set.mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    rw [hPe j] at hj
    obtain ⟨k, -, rfl⟩ := hj
    refine ⟨(j, fun i => (k i : ZMod 2)), ?_⟩
    simp only [Nat.cast_smul_eq_nsmul]
  have hcard := Fintype.card_le_of_surjective _ hsurj
  simp at hcard
  have h1 : d < 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * d + 1) = 2 * (2 ^ d * 2 ^ d) := by ring
  have h3 : d * 2 ^ d ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ h1.le
  have h4 : 0 < 2 ^ d * 2 ^ d := by positivity
  omega
