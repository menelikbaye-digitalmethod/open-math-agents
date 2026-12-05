import OMAStatements.S_mo_431315

open OMA.S_mo_431315
open Matrix

private def alternating : Triple :=
  ![!![0,0,0; 0,0,1; 0,-1,0], !![0,0,-1; 0,0,0; 1,0,0], !![0,1,0; -1,0,0; 0,0,0]]

private def monomials (h : Vec) : Fin 6 → ℤ :=
  ![h 0 * h 0, h 1 * h 1, h 2 * h 2, h 0 * h 1, h 0 * h 2, h 1 * h 2]

private lemma expand_minor (A : Triple) (h : Vec) (k : Fin 6) :
    (coeff A *ᵥ monomials h) k = cofactor (pencil A h) k := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coeff, monomials, indices, cofactor,
    minor, pencil, Matrix.add_apply]
  ring

private lemma zero_for_large_prime (A : Triple) (h : Vec) (p : ℕ)
    (hD : (coeff A).det ≠ 0) (hp : p.Prime) (hpD : (coeff A).det.natAbs < p)
    (hh : ∀ i, (h i).natAbs < p)
    (hm : ∀ i j k l, (p : ℤ) ∣ minor (pencil A h) i j k l) : h = 0 := by
  let B := coeff A
  have hall (k : Fin 6) : (p : ℤ) ∣ (B *ᵥ monomials h) k := by
    rw [show B = coeff A from rfl, expand_minor]
    exact hm _ _ _ _
  have scal (k : Fin 6) : (p : ℤ) ∣ B.det * monomials h k := by
    have hd : (p : ℤ) ∣ (B.adjugate *ᵥ (B *ᵥ monomials h)) k := by
      change (p : ℤ) ∣ ∑ i, B.adjugate k i * (B *ᵥ monomials h) i
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hall i) _
    simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec] using hd
  have bad : ¬ (p : ℤ) ∣ B.det := by
    intro hd
    have hn := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hd)
    exact (Nat.not_le_of_lt hpD) hn
  have primeInt := Nat.prime_iff_prime_int.mp hp
  have factor (i : Fin 6) := (primeInt.dvd_mul.mp (scal i)).resolve_left bad
  funext i
  have sq : (p : ℤ) ∣ h i * h i := by
    fin_cases i
    · exact factor 0
    · exact factor 1
    · exact factor 2
  have hd := (primeInt.dvd_mul.mp sq).elim id id
  by_contra hn
  have hn' : h i ≠ 0 := hn
  exact (Nat.not_le_of_lt (hh i)) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn') (Int.natCast_dvd.mp hd))

theorem OMA.solution : type_of% @OMA.S_mo_431315.main := by
  classical
  constructor
  · refine ⟨alternating, ?_⟩
    have h : coeff alternating = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    simp [h]
  intro A hD ε hε
  refine ⟨3, (coeff A).det.natAbs + 1, by norm_num, ?_⟩
  intro H R hH hHR hR
  let bound := (Finset.range (⌊2 * R⌋₊ + 1)).image (fun p : ℕ => ((0 : Vec), p))
  have sub : pairs A H R ⊆ (bound : Set (Vec × ℕ)) := by
    rintro ⟨h,p⟩ ⟨hbox,hp,hpR,hpmax,hm⟩
    have hless : ((coeff A).det.natAbs : ℝ) < p := by linarith
    have hz := zero_for_large_prime A h p hD hp (by exact_mod_cast hless)
      (fun i => by exact_mod_cast lt_of_le_of_lt (hbox i) (lt_of_lt_of_le hHR hpR)) hm
    subst h
    exact Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hpmax)), rfl⟩
  have hcard : (pairs A H R).ncard ≤ ⌊2 * R⌋₊ + 1 := calc
    _ ≤ (bound : Set (Vec × ℕ)).ncard := Set.ncard_le_ncard sub bound.finite_toSet
    _ = bound.card := Set.ncard_coe_finset _
    _ ≤ _ := (Finset.card_image_le.trans_eq (Finset.card_range _))
  have hc : ((pairs A H R).ncard : ℝ) ≤ (⌊2 * R⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have hf : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by linarith)
  have hpow : R ≤ R ^ (1 + ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := R) (y := 1) (z := 1+ε)
      (by linarith) (by linarith)
  have hmul : R ^ (1 + ε) ≤ H * R ^ (1 + ε) :=
    le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hH
  linarith
