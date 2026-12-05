import OMAReductions.R_oeis_a074270_R1

/-! The degree - two case has an explicit bounded factorization. The remaining
hypotheses separate cubics from polynomials of degree at least four. -/

namespace OMA.R_oeis_a074270_R1_H2_R1

open Polynomial

/- A positive quadratic value splits into four positive factors each bounded
by its input. -/
set_option maxHeartbeats 650000 in
private theorem positive_quadratic_factorization (a b c : ℤ) (ha : 0 < a) :
    ∃ x D E U V : ℤ, 0 < x ∧ (0 < D ∧ D ≤ x) ∧ (0 < E ∧ E ≤ x) ∧
      (0 < U ∧ U ≤ x) ∧ (0 < V ∧ V ≤ x) ∧
      a * x ^ 2 + b * x + c = (D * U) * (E * V) := by
  let B : ℤ := b.natAbs
  let C : ℤ := c.natAbs
  let start := B + C + 5
  let F (s : ℤ) := a * s ^ 2 - b * s + c
  let G (s : ℤ) := a * F s - 2 * a * s + b + 1
  have hB : 0 ≤ B := Int.natCast_nonneg _
  have hC : 0 ≤ C := Int.natCast_nonneg _
  have hbhi : b ≤ B := Int.le_natAbs
  have hblo : -B ≤ b := by
    have h := Int.le_natAbs (a := -b)
    simp only [Int.natAbs_neg] at h
    exact neg_le.mp h
  have hclo : -C ≤ c := by
    have h := Int.le_natAbs (a := -c)
    simp only [Int.natAbs_neg] at h
    exact neg_le.mp h
  have hstart : 5 ≤ start := by dsimp [start]; omega
  have hF (s : ℤ) (hs : start ≤ s) : 5 * s ≤ F s := by
    have hs0 : 0 ≤ s := by omega
    have hs1 : (1 : ℤ) ≤ s := by omega
    have has : s ≤ a * s := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) hs0
    have hcs : C ≤ s * C := by
      simpa using mul_le_mul_of_nonneg_right hs1 hC
    have hsb : C + 5 ≤ a * s - b := by
      dsimp only [start] at hs
      omega
    have hmul := mul_le_mul_of_nonneg_left hsb hs0
    dsimp only [F]
    nlinarith only [hmul, hcs, hclo]
  have hG (s : ℤ) (hs : start ≤ s) : a + 1 ≤ G s := by
    have hFs := hF s hs
    have htail : s + 1 ≤ F s - 2 * s := by omega
    have hs0 : 0 ≤ s := by omega
    have has : s ≤ a * s := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) hs0
    have hbs : -s ≤ b := by
      dsimp only [start] at hs
      omega
    have hmul := mul_le_mul_of_nonneg_left htail ha.le
    dsimp only [G]
    nlinarith only [hmul, has, hbs]
  obtain ⟨D, hD_def⟩ : ∃ D : ℤ, D = F start := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E : ℤ, E = G start := ⟨_, rfl⟩
  have hD : 2 ≤ D := by
    rw [hD_def]
    have h := hF start le_rfl
    omega
  have hE : a + 1 ≤ E := by
    rw [hE_def]
    exact hG start le_rfl
  obtain ⟨s, hs_def⟩ : ∃ s : ℤ, s = start + D * E := ⟨_, rfl⟩
  have hsDE : s - start = D * E := by rw [hs_def]; ring
  have hDE : 0 ≤ D * E := mul_nonneg (by omega) (by omega)
  have hs : start ≤ s := by linarith
  have hDs : D ≤ s := by
    have h : D ≤ D * E := by
      simpa using mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ E by omega) (show 0 ≤ D by omega)
    linarith
  have hEs : E ≤ s := by
    have h : E ≤ D * E := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ D by omega) (show 0 ≤ E by omega)
    linarith
  obtain ⟨x, hx_def⟩ : ∃ x : ℤ, x = F s - s := ⟨_, rfl⟩
  have hFs := hF s hs
  have hGs := hG s hs
  have hsx : s ≤ x := by rw [hx_def]; omega
  have hx : 0 < x := by omega
  have hFx : F s ≤ 2 * x := by rw [hx_def]; omega
  have hGx : G s ≤ a * x := by
    have hbs : b + 1 ≤ s := by
      dsimp only [start] at hs
      omega
    have has : s ≤ a * s := by
      simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) (show 0 ≤ s by omega)
    rw [hx_def]
    dsimp only [G]
    nlinarith only [hbs, has]
  have hFd (s t : ℤ) : F s - F t = (s - t) * (a * (s + t) - b) := by
    dsimp only [F]
    ring
  have hGd (s t : ℤ) : G s - G t = (s - t) * (a * (a * (s + t) - b) - 2 * a) := by
    dsimp only [G, F]
    ring
  have hdivF : D ∣ F s := by
    refine ⟨1 + E * (a * (s + start) - b), ?_⟩
    calc
      F s = D + (F s - F start) := by rw [hD_def]; ring
      _ = _ := by rw [hFd, hsDE]; ring
  have hdivG : E ∣ G s := by
    refine ⟨1 + D * (a * (a * (s + start) - b) - 2 * a), ?_⟩
    calc
      G s = E + (G s - G start) := by rw [hE_def]; ring
      _ = _ := by rw [hGd, hsDE]; ring
  obtain ⟨U, hU⟩ := hdivF
  obtain ⟨V, hV⟩ := hdivG
  have hUpos : 0 < U := by
    by_contra! hu
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ D by omega) hu
    rw [← hU] at h
    omega
  have hVpos : 0 < V := by
    by_contra! hv
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ E by omega) hv
    rw [← hV] at h
    omega
  have hUx : U ≤ x := by
    have hm := mul_le_mul_of_nonneg_right hD hUpos.le
    rw [← hU] at hm
    omega
  have hVx : V ≤ x := by
    have hm := mul_le_mul_of_nonneg_right (show a ≤ E by omega) hVpos.le
    rw [← hV] at hm
    exact (mul_le_mul_iff_right₀ ha).mp (hm.trans hGx)
  have hfactorization (z : ℤ) :
      a * (F z - z) ^ 2 + b * (F z - z) + c = F z * G z := by
    dsimp only [F, G]
    ring
  have hf : a * x ^ 2 + b * x + c = F s * G s := by rw [hx_def]; exact hfactorization s
  refine ⟨x, D, E, U, V, hx, ⟨by omega, hDs.trans hsx⟩, ⟨by omega, hEs.trans hsx⟩,
    ⟨hUpos, hUx⟩, ⟨hVpos, hVx⟩, ?_⟩
  rw [hf, hU, hV]

private theorem quadratic_positive_lead (a b c : ℤ) (ha : 0 < a) :
    ∃ x : ℕ, 0 < x ∧ a * (x : ℤ) ^ 2 + b * x + c ≠ 0 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a * (x : ℤ) ^ 2 + b * x + c → p ≤ x := by
  obtain ⟨x, D, E, U, V, hx, hD, hE, hU, hV, hf⟩ := positive_quadratic_factorization a b c ha
  have hcast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
  refine ⟨x.toNat, by omega, ?_, ?_⟩
  · rw [hcast, hf]
    exact mul_ne_zero (mul_ne_zero hD.1.ne' hU.1.ne') (mul_ne_zero hE.1.ne' hV.1.ne')
  · intro p hp hdiv
    rw [hcast, hf] at hdiv
    have hpz := Nat.prime_iff_prime_int.mp hp
    have le_of_factor (r : ℤ) (h : 0 < r ∧ r ≤ x) (hd : (p : ℤ) ∣ r) : p ≤ x.toNat := by
      have h1 := Int.natAbs_le_of_dvd_ne_zero hd h.1.ne'
      have h2 : (p : ℤ) ≤ (r.natAbs : ℤ) := by exact_mod_cast h1
      rw [Int.natAbs_of_nonneg h.1.le] at h2
      omega
    rcases hpz.dvd_mul.mp hdiv with hDU | hEV
    · rcases hpz.dvd_mul.mp hDU with hd | hu
      · exact le_of_factor D hD hd
      · exact le_of_factor U hU hu
    · rcases hpz.dvd_mul.mp hEV with he | hv
      · exact le_of_factor E hE he
      · exact le_of_factor V hV hv

private theorem quadratic_polynomial
    (P : Polynomial ℤ) (hP : P ≠ 0) (hdeg : P.natDegree = 2) :
    ∃ x : ℕ, 0 < x ∧ P.eval (x : ℤ) ≠ 0 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P.eval (x : ℤ) → p ≤ x := by
  let a := P.coeff 2
  let b := P.coeff 1
  let c := P.coeff 0
  have ha : a ≠ 0 := by
    simpa [a, Polynomial.leadingCoeff, hdeg] using
      (Polynomial.leadingCoeff_ne_zero (p := P)).mpr hP
  have hform : P = C a * X ^ 2 + C b * X + C c := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    by_cases h0 : i = 0
    · subst i
      simp [a, b, c]
    by_cases h1 : i = 1
    · subst i
      simp [a, b, c]
    by_cases h2 : i = 2
    · subst i
      simp [a, b, c]
    have hz : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h1' : (1 : ℕ) ≠ i := fun he => h1 he.symm
    simp_all
  have heval (x : ℕ) : P.eval (x : ℤ) = a * (x : ℤ) ^ 2 + b * x + c := by
    simpa using congrArg (Polynomial.eval (x : ℤ)) hform
  rcases lt_or_gt_of_ne ha with han | hap
  · obtain ⟨x, hx, hne, hb⟩ := quadratic_positive_lead (-a) (-b) (-c) (by omega)
    have hneg : (-a) * (x : ℤ) ^ 2 + (-b) * x + (-c) = -(a * (x : ℤ) ^ 2 + b * x + c) := by ring
    rw [hneg, ← heval] at hne hb
    exact ⟨x, hx, fun h => hne (by simp [h]), fun p hp hd => hb p hp (dvd_neg.mpr hd)⟩
  · obtain ⟨x, hx, hne, hb⟩ := quadratic_positive_lead a b c hap
    rw [← heval] at hne hb
    exact ⟨x, hx, hne, hb⟩

/-- The cubic case. -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → P.natDegree = 3 →
    ∃ X : ℕ, 0 < X ∧ P.eval (X : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ P.eval (X : ℤ) → p ≤ X

/-- The cases of degree at least four. -/
def H2 : Prop :=
  ∀ P : Polynomial ℤ, P ≠ 0 → 4 ≤ P.natDegree →
    ∃ X : ℕ, 0 < X ∧ P.eval (X : ℤ) ≠ 0 ∧
      ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ P.eval (X : ℤ) → p ≤ X

theorem main : H1 → H2 → OMA.R_oeis_a074270_R1.H2 := by
  intro cubic higher P hP hdeg
  by_cases htwo : P.natDegree = 2
  · exact quadratic_polynomial P hP htwo
  by_cases hthree : P.natDegree = 3
  · exact cubic P hP hthree
  · exact higher P hP (by omega)

end OMA.R_oeis_a074270_R1_H2_R1
