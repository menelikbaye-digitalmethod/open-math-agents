import OMAStatements.S_mo_221795

-- Credit: @marcusbuffett

private abbrev R := DualNumber ℤ

private instance : Module.Finite ℤ R := inferInstanceAs (Module.Finite ℤ (ℤ × ℤ))
private instance : Module.Free ℤ R := inferInstanceAs (Module.Free ℤ (ℤ × ℤ))

private def D0 : R →ₗ[ℤ] R :=
  (TrivSqZeroExt.inrHom ℤ ℤ).comp (TrivSqZeroExt.sndHom ℤ ℤ)

private lemma D0_mul (x y : R) : D0 (x * y) = x * D0 y + y * D0 x := by
  ext <;> simp [D0, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221795.main) := by
  intro h
  obtain ⟨N, hN⟩ := h R
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  set I : Ideal R := Ideal.span {(p : R)}
  let Iz : Submodule ℤ R := I.restrictScalars ℤ
  have hmem : Iz ≤ Iz.comap D0 := fun x hx => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    change D0 ((b : R) * p) ∈ I
    rw [D0_mul, show D0 (p : R) = 0 by ext <;> simp [D0], mul_zero, zero_add]
    exact Ideal.mem_span_singleton'.2 ⟨D0 b, mul_comm _ _⟩
  let L : (R ⧸ I) →ₗ[ℤ] (R ⧸ I) := Submodule.mapQ Iz Iz D0 hmem
  have hL (x : R) : L (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (D0 x) := rfl
  let D : Derivation ℤ (R ⧸ I) (R ⧸ I) := Derivation.mk' L fun a b => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hL, hL, hL, D0_mul, map_add, map_mul, map_mul]
    simp
  have hD0 := hN p hp hpN D
  have heq : D (Ideal.Quotient.mk I DualNumber.eps) = 0 := by rw [hD0]; rfl
  have heps : D (Ideal.Quotient.mk I DualNumber.eps) = Ideal.Quotient.mk I DualNumber.eps := rfl
  rw [heps, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at heq
  obtain ⟨b, hb⟩ := heq
  have h2 := congrArg TrivSqZeroExt.snd hb
  simp [TrivSqZeroExt.snd_mul] at h2
  have hdvd : (p : ℤ) ∣ 1 := ⟨b.snd, by linarith⟩
  have hp1 := Int.eq_one_of_dvd_one (by positivity) hdvd
  exact hp.one_lt.ne' (by exact_mod_cast hp1)
