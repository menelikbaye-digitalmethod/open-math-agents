import OMAStatements.S_mo_448379
open OMA.S_mo_448379

/-! Geometric intersection is an unsigned (absolute) determinant, so the two
opposite orientations `(1,0)` and `(-1,0)` are indistinguishable by it; their
difference is therefore invisible to every `pairWith`.  The signed first
coordinate still detects that difference but kills all `n`-fold relations. -/
private noncomputable def z : Chains := e (1, 0) - e (-1, 0)

private noncomputable def test : Chains →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ Prod.fst

private theorem test_e (x : Curve) : test (e x) = x.1 := by simp [test, e]

private theorem ker_z (y : Curve) : pairWith y z = 0 := by simp [pairWith, z, e, geom]

private theorem test_z : test z ≠ 0 := by
  rw [z, map_sub, test_e, test_e]
  norm_num

private theorem not_mem : z ∉ Submodule.span ℤ relations := by
  intro h
  apply test_z
  refine (Submodule.mem_span.mp h) (LinearMap.ker test) ?_
  rintro r ⟨x, n, rfl⟩
  simp [LinearMap.mem_ker, test_e, nsmul_eq_mul]

private theorem p_unit (x : Curve) (h : x.1 = 1 ∨ x.1 = -1) : prim x := by
  rintro ⟨y,n,hn,rfl⟩
  simp [nsmul_eq_mul] at h
  have hd : (n : ℤ) ∣ (1 : ℤ) := by
    rcases h with h|h
    · exact ⟨y.1,h.symm⟩
    · exact ⟨-y.1,by rw [mul_neg,h]; norm_num⟩
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hd
  omega
private theorem badPrimitive : ¬ (∀ w : Chains, (∀ x ∈ w.support, prim x) → (∀ y, prim y → pairWith y w = 0) → w = 0) := by
  intro H
  have hz := H z (by
    intro x hx
    by_cases ha : x = (1, 0)
    · subst x; exact p_unit _ (Or.inl rfl)
    by_cases hb : x = (-1, 0)
    · subst x; exact p_unit _ (Or.inr rfl)
    exfalso
    simpa [Finsupp.mem_support_iff,z,e,Finsupp.single_apply, Ne.symm ha, Ne.symm hb] using hx) (fun y _ => ker_z y)
  exact test_z (by rw [hz,map_zero])
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448379.main) := by
  rintro ⟨H, _⟩
  exact not_mem ((H z).mp ker_z)
