import OMAStatements.S_mo_392583

/-!
Proof: lift the entries, adjust the lift of `d` by a multiple of `N` so that the
bottom row becomes coprime over `ℤ`, then correct the top row using Bezout.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392583.main := by
  intro N hN M
  haveI : NeZero N := ⟨hN.ne'⟩
  -- coprime adjustment lemma
  have key : ∀ c0 d0 : ℕ, c0 ≠ 0 →
      (∀ p : ℕ, p.Prime → p ∣ c0 → p ∣ d0 → p ∣ N → False) →
      ∃ k : ℕ, Nat.Coprime (d0 + k * N) c0 := by
    intro c0 d0 hc0 h
    let ps : Finset ℕ := {p ∈ c0.primeFactors | ¬p ∣ d0}
    refine ⟨ps.prod id, ?_⟩
    apply Nat.coprime_of_dvd
    intro p pp hp hpc
    by_cases hpd : p ∣ d0
    · have h1 : p ∣ ps.prod id * N := (Nat.dvd_add_right hpd).mp hp
      rcases pp.dvd_mul.mp h1 with h2 | h2
      · obtain ⟨q, hq, hq'⟩ := (pp.prime.dvd_finsetProd_iff id).mp h2
        rw [Finset.mem_filter, Nat.mem_primeFactors] at hq
        have hpq : p = q := (Nat.prime_dvd_prime_iff_eq pp hq.1.1).mp hq'
        exact hq.2 (hpq ▸ hpd)
      · exact h p pp hpc hpd h2
    · have pps : p ∈ ps :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp, hpc, hc0⟩, hpd⟩
      exact hpd ((Nat.dvd_add_left ((Finset.dvd_prod_of_mem id pps).mul_right N)).mp hp)
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have := M.2
    rwa [Matrix.det_fin_two] at this
  set A : ℕ := (M 0 0).val with hA
  set B : ℕ := (M 0 1).val with hB
  set c0 : ℕ := (M 1 0).val + N with hc0
  set d0 : ℕ := (M 1 1).val with hd0
  have cA : ((A : ℤ) : ZMod N) = M 0 0 := by simp [hA]
  have cB : ((B : ℤ) : ZMod N) = M 0 1 := by simp [hB]
  have cC : ((c0 : ℤ) : ZMod N) = M 1 0 := by simp [hc0]
  have cD : ((d0 : ℤ) : ZMod N) = M 1 1 := by simp [hd0]
  have hdiv : (N : ℤ) ∣ (A : ℤ) * d0 - B * c0 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [cA, cB, cC, cD] at *
    rw [hdet]; ring
  obtain ⟨k, hk⟩ := key c0 d0 (by omega) (by
    intro p pp hpc hpd hpN
    have h1 : (p : ℤ) ∣ (A : ℤ) * d0 - B * c0 - 1 :=
      (Int.natCast_dvd_natCast.mpr hpN).trans hdiv
    have h2 : (p : ℤ) ∣ (A : ℤ) * d0 - B * c0 :=
      dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) _)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpc) _)
    have h3 : (p : ℤ) ∣ 1 := by
      have := dvd_sub h2 h1
      simpa using this
    have : p ∣ 1 := by exact_mod_cast h3
    exact pp.one_lt.ne' (Nat.dvd_one.mp this))
  set D : ℤ := ((d0 + k * N : ℕ) : ℤ) with hD
  have cop : IsCoprime D (c0 : ℤ) := Nat.isCoprime_iff_coprime.mpr hk
  obtain ⟨u, v, huv⟩ := cop
  set e : ℤ := (A : ℤ) * D - B * c0 - 1 with he
  have cD' : ((D : ℤ) : ZMod N) = M 1 1 := by
    simp [hD, hd0]
  have ce : ((e : ℤ) : ZMod N) = 0 := by
    rw [he]; push_cast [cA, cB, cC, cD']
    rw [hdet]; ring
  have hg : Matrix.det !![(A : ℤ) - e * u, B + e * v; (c0 : ℤ), D] = 1 := by
    rw [Matrix.det_fin_two_of]
    linear_combination (-e) * huv + he
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![(A : ℤ) - e * u, B + e * v; (c0 : ℤ), D], hg⟩
  refine ⟨g, ?_⟩
  ext i j
  show (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod N) = M i j
  fin_cases i <;> fin_cases j <;> simp [g, cA, cB, cC, cD', ce, hA, hB, hc0]
