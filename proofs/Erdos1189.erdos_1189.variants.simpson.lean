import FormalConjectures.ErdosProblems.«1189»

/-! Shorter proof of Simpson's bound (Erdős 1189) through the Crittenden--Vanden Eynden theorem:
residue classes with moduli in `N` covering `2 ^ N.card` consecutive integers cover every integer. -/

open Polynomial Finset

theorem ev {ι : Type*} (s : Finset ι) (b ω : ι → ℂ) (hω : ∀ i ∈ s, ω i ≠ 0) (x : ℤ)
    (h : ∀ z : ℤ, x ≤ z → z < x + s.card → ∑ i ∈ s, b i * ω i ^ z = 0) :
    ∀ z : ℤ, ∑ i ∈ s, b i * ω i ^ z = 0 := by
  classical
  set P := ∏ i ∈ s, (X - C (ω i)) with hP
  have d : P.natDegree = s.card := natDegree_finsetProd_X_sub_C_eq_card s ω
  have c : P.coeff 0 ≠ 0 := by
    rw [hP, coeff_zero_eq_eval_zero, eval_prod]
    exact prod_ne_zero_iff.2 fun i hi => by simpa using hω i hi
  have r : ∀ i ∈ s, P.eval (ω i) = 0 := fun i hi => by
    rw [hP, eval_prod]; exact prod_eq_zero hi (by simp)
  have l : P.coeff s.card = 1 := by
    rw [← d]; exact (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).coeff_natDegree
  have e : ∀ z : ℤ, ∑ t ∈ range (s.card + 1),
      P.coeff t * ∑ i ∈ s, b i * ω i ^ (z + (t : ℤ)) = 0 := by
    intro z
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have := r i hi
    rw [eval_eq_sum_range, d] at this
    calc _ = b i * ω i ^ z * ∑ t ∈ range (s.card + 1), P.coeff t * ω i ^ t := by
          rw [mul_sum]
          exact sum_congr rfl fun t _ => by rw [zpow_add₀ (hω i hi), zpow_natCast]; ring
      _ = 0 := by rw [this, mul_zero]
  have f : ∀ j : ℕ, ∑ i ∈ s, b i * ω i ^ (x + (j : ℤ)) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < s.card
      · exact h _ (by omega) (by omega)
      · rw [not_lt] at hj
        have hr := e (x + ((j - s.card : ℕ) : ℤ))
        rw [sum_range_succ, sum_eq_zero, zero_add, l, one_mul] at hr
        · rwa [show x + ((j - s.card : ℕ) : ℤ) + (s.card : ℤ) = x + (j : ℤ) by
            rw [Nat.cast_sub hj]; ring] at hr
        · intro t ht
          rw [mem_range] at ht
          rw [show x + ((j - s.card : ℕ) : ℤ) + (t : ℤ) = x + ((j - s.card + t : ℕ) : ℤ) by
            push_cast; ring, ih _ (by omega), mul_zero]
  have g : ∀ j : ℕ, ∀ z : ℤ, x - j ≤ z → ∑ i ∈ s, b i * ω i ^ z = 0 := by
    intro j
    induction j with
    | zero =>
      intro z hz
      rw [show z = x + ((z - x).toNat : ℤ) by rw [Int.toNat_of_nonneg (by simpa using hz)]; ring]
      exact f _
    | succ j ih =>
      intro z hz
      by_cases hz' : x - j ≤ z
      · exact ih z hz'
      · have hr := e z
        rw [sum_range_succ', sum_eq_zero, zero_add] at hr
        · simpa [c] using hr
        · intro t _
          rw [ih _ (by push_cast at hz ⊢; omega), mul_zero]
  intro z
  refine g (x - z).toNat z ?_
  have := Int.self_le_toNat (x - z)
  omega

/-- Crittenden--Vanden Eynden: residue classes with moduli in `N` that cover `2 ^ N.card`
consecutive integers cover all the integers. -/
theorem cw (N : Finset ℕ) (p : ∀ m ∈ N, 0 < m) (a : ℕ → ℤ) (x : ℤ)
    (w : ∀ z : ℤ, x ≤ z → z < x + 2 ^ N.card → ∃ m ∈ N, z ≡ a m [ZMOD m]) :
    ∀ z : ℤ, ∃ m ∈ N, z ≡ a m [ZMOD m] := by
  classical
  let ζ : ℕ → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I / m)
  have q : ∀ m, ζ m ≠ 0 := fun m => Complex.exp_ne_zero _
  have u : ∀ z : ℤ, (∃ m ∈ N, z ≡ a m [ZMOD m]) ↔ ∏ m ∈ N, (1 - ζ m ^ (z - a m)) = 0 := by
    intro z
    rw [prod_eq_zero_iff]
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [sub_eq_zero, eq_comm, (Complex.isPrimitiveRoot_exp m (p m hm).ne').zpow_eq_one_iff_dvd, Int.modEq_iff_dvd, dvd_sub_comm]
  have v : ∀ z : ℤ, ∏ m ∈ N, (1 - ζ m ^ (z - a m))
      = ∑ t ∈ N.powerset, (∏ m ∈ t, (-(ζ m ^ (-a m)))) * (∏ m ∈ t, ζ m) ^ z := by
    intro z
    rw [prod_congr rfl fun m _ => show 1 - ζ m ^ (z - a m) = -(ζ m ^ (-a m)) * ζ m ^ z + 1 by
      rw [sub_eq_add_neg z, zpow_add₀ (q m)]; ring, prod_add]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_const_one, mul_one, prod_mul_distrib, prod_zpow]
  have k := ev N.powerset (fun t => ∏ m ∈ t, (-(ζ m ^ (-a m)))) (fun t => ∏ m ∈ t, ζ m)
    (fun t _ => prod_ne_zero_iff.2 fun m _ => q m) x (by
      intro z hz1 hz2
      rw [← v, ← u]
      apply w z hz1
      simpa [card_powerset] using hz2)
  intro z
  rw [u, v]
  exact k z

theorem OMA.solution : type_of% @Erdos1189.erdos_1189.variants.simpson := by
  intro M hM n hn
  obtain ⟨⟨hgt, a, ha⟩, hirr⟩ := hM
  by_contra! hlt
  apply hirr (M.erase n) (Finset.erase_ssubset hn)
  refine ⟨fun m hm => hgt m (Finset.mem_of_mem_erase hm), a, ?_⟩
  apply cw (M.erase n)
    (fun m hm => by have := hgt m (Finset.mem_of_mem_erase hm); omega) a (a n + 1)
  intro z hz1 hz2
  obtain ⟨m, hm, hmz⟩ := ha z
  refine ⟨m, Finset.mem_erase.mpr ⟨?_, hm⟩, hmz⟩
  rintro rfl
  rw [Finset.card_erase_of_mem hn] at hz2
  have hd : (m : ℤ) ∣ z - a m := Int.modEq_iff_dvd.mp hmz.symm
  have h1 := Int.le_of_dvd (by omega) hd
  have h2 : ((2 : ℤ) ^ (M.card - 1)) < m := by exact_mod_cast hlt
  omega

