import OMAStatements.S_mo_336037

open MvPolynomial OMA.S_mo_336037

/-- The edgeless one-vertex graph has both roots of X² - 1 as colorings. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336037.main) := by
  classical
  intro h
  let G : SimpleGraph Unit := ⊥
  have eval_zero (c : ℂ) (hc : c^2 = 1) :
      colorIdeal G ≤ RingHom.ker (eval fun _ => c) := by
    rw [colorIdeal, Ideal.span_le]
    rintro p ⟨u, rfl⟩
    simp [G, RingHom.mem_ker, hc]
  have gen : X () ^ (G.maxDegree+2) - 1 ∈ colorIdeal G := Ideal.subset_span ⟨(), rfl⟩
  have fac : (X () - 1) * (X () + 1) ∈ colorIdeal G := by
    convert gen using 1
    simp [G]
    ring
  rcases (h Unit G).mem_or_mem fac with a | a
  · have bad := RingHom.mem_ker.mp (eval_zero (-1) (by norm_num) a)
    norm_num at bad
  · have bad := RingHom.mem_ker.mp (eval_zero 1 (by norm_num) a)
    norm_num at bad
