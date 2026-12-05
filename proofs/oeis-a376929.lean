import OMAStatements.S_oeis_a376929

-- Credit: @BulletproofXXII

open OMA.S_oeis_a376929

private theorem extend {k a p : ℕ} (ha : DistinctPrimeProduct k a) (hp : p.Prime)
    (hnd : ¬ p ∣ a) : DistinctPrimeProduct (k + 1) (a * p) := by
  refine ⟨Nat.squarefree_mul_iff.mpr ⟨(hp.coprime_iff_not_dvd.mpr hnd).symm, ha.1, hp.squarefree⟩, ?_⟩
  have hd : Disjoint a.primeFactors {p} := Finset.disjoint_singleton_right.mpr fun h =>
    hnd (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul ha.1.ne_zero hp.ne_zero, hp.primeFactors,
    Finset.card_union_of_disjoint hd, ha.2, Finset.card_singleton]

private def slopes : Fin 3 → ℕ := ![104533, 99330, 46410]
private def offsets : Fin 3 → ℕ := ![241, 229, 107]

private theorem admissible (p : ℕ) (hp : p.Prime) : ∃ n : ℤ,
    ¬ (p : ℤ) ∣ ∏ i : Fin 3, ((slopes i : ℤ) * n + offsets i) := by
  simp only [Fin.prod_univ_three, slopes, offsets, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  by_cases h : p = 241 ∨ p = 229 ∨ p = 107
  · rcases h with rfl | rfl | rfl <;> exact ⟨1, by decide +kernel⟩
  have hn : ¬ p ∣ 241 * 229 * 107 := by
    simpa only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 241 by norm_num),
      Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 229 by norm_num),
      Nat.prime_dvd_prime_iff_eq hp (show Nat.Prime 107 by norm_num), or_assoc] using h
  refine ⟨0, ?_⟩
  simp only [mul_zero, zero_add]
  exact_mod_cast hn

private theorem from_forms (n : ℕ) (hp : (104533 * n + 241).Prime)
    (hq : (99330 * n + 229).Prime) (hr : (46410 * n + 107).Prime) :
    IsTerm (210 * (104533 * n + 241)) := by
  have h₁ : 210 * (104533 * n + 241) - 1 = 221 * (99330 * n + 229) := by omega
  have h₂ : 210 * (104533 * n + 241) + 1 = 473 * (46410 * n + 107) := by omega
  unfold IsTerm
  rw [h₁, h₂]
  refine ⟨extend (by unfold DistinctPrimeProduct; decide +kernel) hp ?_,
    extend (by unfold DistinctPrimeProduct; decide +kernel) hq ?_,
    extend (by unfold DistinctPrimeProduct; decide +kernel) hr ?_⟩
  · intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  · intro h
    have := Nat.le_of_dvd (by decide) h
    omega
  · intro h
    have := Nat.le_of_dvd (by decide) h
    have hn : n = 0 := by omega
    subst n
    norm_num at h

theorem OMA.solution : type_of% @OMA.S_oeis_a376929.main := by
  intro dickson
  have hs := dickson 3 (fun i => (slopes i : ℤ)) (fun i => (offsets i : ℤ))
    (by intro i; fin_cases i <;> norm_num [slopes]) admissible
  have hinj : Function.Injective (fun n : ℕ => 210 * (104533 * n + 241)) := by
    intro m n h
    simp only at h
    omega
  refine (hs.image hinj.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  have hp (i : Fin 3) : (slopes i * n + offsets i).Prime := by
    simpa only [← Int.natCast_mul, ← Int.natCast_add, Int.natAbs_natCast] using (hn i).2
  exact from_forms n (hp 0) (hp 1) (hp 2)
