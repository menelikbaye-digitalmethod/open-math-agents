import OMAReductions.R_Erdos782_erdos_782_parts_ii_R2

-- Credit: @Oceanswave
/-! Homogeneous square-denominator clearing lifting rational Hilbert cubes of squares (`ℚ`)
to integer Hilbert cubes of squares (`ℤ`) (`Erdos782.erdos_782.parts.ii.R1.H1`). -/

open scoped Classical

private lemma exists_int_of_den_dvd (x : ℚ) {D : ℕ} (hdvd : x.den ∣ D) :
    ∃ z : ℤ, (z : ℚ) = x * (D : ℚ) := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨x.num * (k : ℤ), ?_⟩
  have hden0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  conv_rhs => rw [hx, hk]
  push_cast
  field_simp

theorem OMA.solution : OMA.R_Erdos782_erdos_782_parts_ii_R2.H1 := by
  intro h2 d
  obtain ⟨a, b, hb_ne, hsq⟩ := h2 d
  let q : Finset (Fin d) → ℚ := fun ε => Classical.choose (hsq ε)
  have hq_spec : ∀ ε : Finset (Fin d), (q ε) ^ 2 = a + ∑ i ∈ ε, b i :=
    fun ε => Classical.choose_spec (hsq ε)
  let D : ℕ := a.den * (∏ i : Fin d, (b i).den) * (∏ ε : Finset (Fin d), (q ε).den)
  have hD_pos : 0 < D := by
    apply Nat.mul_pos (Nat.mul_pos a.den_pos _) _
    · exact Finset.prod_pos fun i _ => (b i).den_pos
    · exact Finset.prod_pos fun ε _ => (q ε).den_pos
  have hD_ne0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have ha_dvd : a.den ∣ D := by
    dsimp only [D]
    exact dvd_mul_of_dvd_left (dvd_mul_right a.den _) _
  have hb_dvd : ∀ i : Fin d, (b i).den ∣ D := by
    intro i
    dsimp only [D]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
  have hq_dvd : ∀ ε : Finset (Fin d), (q ε).den ∣ D := by
    intro ε
    dsimp only [D]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ ε)) _
  obtain ⟨A₁, hA₁⟩ := exists_int_of_den_dvd a ha_dvd
  let A : ℤ := A₁ * (D : ℤ)
  have hA_eq : (A : ℚ) = a * (D : ℚ) ^ 2 := by
    dsimp only [A]; push_cast; rw [hA₁]; ring
  have hB_ex : ∀ i : Fin d, ∃ z : ℤ, (z : ℚ) = b i * (D : ℚ) ^ 2 := by
    intro i
    obtain ⟨z₁, hz₁⟩ := exists_int_of_den_dvd (b i) (hb_dvd i)
    refine ⟨z₁ * (D : ℤ), ?_⟩
    push_cast; rw [hz₁]; ring
  let B : Fin d → ℤ := fun i => Classical.choose (hB_ex i)
  have hB_eq : ∀ i : Fin d, (B i : ℚ) = b i * (D : ℚ) ^ 2 :=
    fun i => Classical.choose_spec (hB_ex i)
  refine ⟨A, B, ?_, ?_⟩
  · intro i h0
    have hq0 : (B i : ℚ) = 0 := by exact_mod_cast h0
    rw [hB_eq i] at hq0
    rcases mul_eq_zero.mp hq0 with hbi | hD2
    · exact hb_ne i hbi
    · exact hD_ne0 (by
        have hsq' : (D : ℚ) * (D : ℚ) = 0 := by simpa [sq] using hD2
        rcases mul_eq_zero.mp hsq' with h | h <;> exact h)
  · rintro x ⟨ε, rfl⟩
    obtain ⟨r, hr⟩ := exists_int_of_den_dvd (q ε) (hq_dvd ε)
    refine ⟨r, ?_⟩
    have hq_cast : ((A + ∑ i ∈ ε, B i : ℤ) : ℚ) = ((r * r : ℤ) : ℚ) := by
      push_cast
      rw [hA_eq, hr]
      simp_rw [hB_eq]
      rw [← Finset.sum_mul, ← add_mul, ← hq_spec ε]
      ring
    exact_mod_cast hq_cast
