import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2

-- Step EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R2.H2: hypothesis H2 of reduction EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R2
-- Credit: @brunopjacob
-- H2 := ∀ H : ℕ, (RatEllipticCurve.heightLE H).Finite

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R2.H2 := by
  intro H
  have hinj : Function.Injective
      (fun E : EllipticCurveRank.RatEllipticCurve => (E.A, E.B)) := by
    rintro ⟨A, B, h1, h2⟩ ⟨A', B', h1', h2'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hfin : (Set.Icc (-(H : ℤ)) H ×ˢ Set.Icc (-(H : ℤ)) H).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn
  rintro _ ⟨E, hE, rfl⟩
  have hE' : max (4 * E.A.natAbs ^ 3) (27 * E.B.natAbs ^ 2) ≤ H := hE
  have hA : E.A.natAbs ≤ H := by
    have h3 : E.A.natAbs ≤ E.A.natAbs ^ 3 := Nat.le_self_pow (by norm_num) _
    have := le_trans (le_max_left _ _) hE'
    linarith
  have hB : E.B.natAbs ≤ H := by
    have h2 : E.B.natAbs ≤ E.B.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
    have := le_trans (le_max_right _ _) hE'
    linarith
  show (E.A, E.B) ∈ _
  simp only [Set.mem_prod, Set.mem_Icc]
  omega
