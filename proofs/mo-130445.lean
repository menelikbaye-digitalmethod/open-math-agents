import OMAStatements.S_mo_130445
noncomputable section

open OMA.S_mo_130445

open MvPolynomial

abbrev x : S := X (0, 0)
abbrev y : S := X (0, 1)
abbrev z : S := X (1, 0)
abbrev w : S := X (1, 1)

theorem act_X (A : Mat) (i j : Fin 2) :
    act A (X (i, j)) = C (A 0 j) * X (i, 0) + C (A 1 j) * X (i, 1) := by
  simp [act]

theorem principal_radical : (Ideal.span ({x * z} : Set S)).IsRadical := by
  have hx : Prime x := X_prime ..
  have hz : Prime z := X_prime ..
  apply isRadical_iff_span_singleton.mp
  apply Squarefree.isRadical
  exact squarefree_mul_iff.mpr ⟨hx.irreducible.isRelPrime_iff_not_dvd.mpr (by simp [x, z]),
    hx.irreducible.squarefree, hz.irreducible.squarefree⟩

/-- Three determinant-one matrices give the quadrics xz, yw and (x+y)(z+w). -/
theorem square_mem (G : Set Mat) (hG : ∀ A : Mat, A.det = 1 → A ∈ G) :
    (x * w) ^ 2 ∈ orbitIdeal G (x * z) := by
  let I := orbitIdeal G (x * z)
  have h (A : Mat) (hA : A.det = 1) : act A (x * z) ∈ I :=
    Ideal.subset_span ⟨A, hG A hA, rfl⟩
  have hxz : x * z ∈ I := by
    simpa [x, y, z, w, act_X] using h (!![1, 0; 0, 1]) (by norm_num [Matrix.det_fin_two])
  have hyw : y * w ∈ I := by
    simpa [x, y, z, w, act_X] using h (!![0, -1; 1, 0]) (by norm_num [Matrix.det_fin_two])
  have hsum : (x + y) * (z + w) ∈ I := by
    simpa [x, y, z, w, act_X] using h (!![1, 0; 1, 1]) (by norm_num [Matrix.det_fin_two])
  have hmix : x * w + y * z ∈ I := by
    convert I.sub_mem (I.sub_mem hsum hxz) hyw using 1
    ring
  convert I.sub_mem (I.mul_mem_left (x * w) hmix) (I.mul_mem_left (y * w) hxz) using 1
  ring

/-- Use two independent square-zero elements whose product survives. -/
abbrev D := DualNumber (DualNumber ℂ)
def e : D := TrivSqZeroExt.inl DualNumber.eps
def t : D := DualNumber.eps

theorem e_sq : e ^ 2 = 0 := by
  simp [e, pow_two, TrivSqZeroExt.inl_mul_inl]

def test : S →ₐ[ℂ] D :=
  aeval fun i ↦ if i.2 = 0 then e else if i.1 = 0 then t else -t

theorem test_orbit (A : Mat) : test (act A (x * z)) = 0 := by
  let a := algebraMap ℂ D (A 0 0)
  let b := algebraMap ℂ D (A 1 0)
  calc
    test (act A (x * z)) = (a * e + b * t) * (a * e + b * (-t)) := by
      simp [x, z, act_X, test, a, b]
    _ = a ^ 2 * e ^ 2 - b ^ 2 * t ^ 2 := by ring
    _ = 0 := by simp [e_sq, t]

theorem mixed_not_mem (G : Set Mat) : x * w ∉ orbitIdeal G (x * z) := by
  have hker : orbitIdeal G (x * z) ≤ RingHom.ker test.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨A, _, rfl⟩
    exact test_orbit A
  intro h
  have heq : test (x * w) = 0 := hker h
  have hneg : e * (-t) = 0 := by simpa [x, w, test] using heq
  have hcomponent := congrArg (fun q : D ↦ q.snd.snd) hneg
  simp [e, t, DualNumber.snd_mul] at hcomponent

theorem nonradical (G : Set Mat) (hG : ∀ A : Mat, A.det = 1 → A ∈ G) :
    ¬(orbitIdeal G (x * z)).IsRadical := by
  intro hr
  exact mixed_not_mem G (hr ⟨2, square_mem G hG⟩)


open OMA.S_mo_130445 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_130445.main := by
  refine ⟨mul_ne_zero (X_ne_zero _) (X_ne_zero _), ?_, principal_radical,
    nonradical _ (fun _ h ↦ h), nonradical _ (fun A h ↦ show A.det ≠ 0 from h.trans_ne one_ne_zero)⟩
  intro A _ hA
  simp [act_X, hA]
  ring
