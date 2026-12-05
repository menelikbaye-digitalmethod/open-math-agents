import OMAStatements.S_mo_173718

open OMA.S_mo_173718 Polynomial
open scoped BigOperators

section

variable {K : Type*} [Field K] [CharP K 2]

private theorem neg_self_char_two (a : K) : -a = a := by
  have ht : (2 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
  exact (neg_eq_iff_add_eq_zero).mpr (by rw [← two_mul, ht, zero_mul])

omit [CharP K 2] in
private theorem mixed_sum {m : ℕ} (a b : Fin m → K) :
    (∑ i, ∑ j ∈ Finset.Ioi i, (a i*b j + b i*a j)) =
      (∑ i, a i) * (∑ i, b i) - dot a b := by
  classical
  have hswap : (∑ i, ∑ j : Fin m, if i < j then b i*a j else 0) =
      ∑ i, ∑ j : Fin m, if j < i then a i*b j else 0 := by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hparts (i j : Fin m) :
      (if i < j then a i*b j else 0) + (if j < i then a i*b j else 0) +
        (if i = j then a i*b j else 0) = a i*b j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.ne, hij.asymm]
    · subst j
      simp
    · simp [hij, hij.ne', hij.asymm]
  have hsum : (∑ i, ∑ j : Fin m,
      ((if i < j then a i*b j else 0) + (if j < i then a i*b j else 0) +
        (if i = j then a i*b j else 0))) = (∑ i, a i) * (∑ i, b i) := by
    simp_rw [hparts, Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at hsum
  rw [eq_sub_iff_add_eq]
  simp only [Finset.sum_add_distrib]
  simp_rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, hswap]
  simpa [dot] using hsum

private theorem polar {m : ℕ} (a b : Fin m → K) (ha : (∑ i, a i) = 0)
    (hb : (∑ i, b i) = 0) : second (a+b) - second a - second b = dot a b := by
  have hex : second (a+b) = second a + second b +
      ∑ i, ∑ j ∈ Finset.Ioi i, (a i*b j + b i*a j) := by
    simp only [second, Pi.add_apply]
    have h (i j : Fin m) : (a i+b i)*(a j+b j) =
        a i*a j+b i*b j+(a i*b j+b i*a j) := by ring
    simp_rw [h, Finset.sum_add_distrib]
  rw [hex, mixed_sum a b, ha, hb, zero_mul, zero_sub, neg_self_char_two]
  ring

private theorem radical {m : ℕ} (a : Fin (m+1) → K) :
    ((∀ b : Fin (m+1) → K, (∑ i, b i) = 0 → dot a b = 0) ↔
      ∃ c : K, ∀ i, a i = c) := by
  classical
  constructor
  · intro h
    refine ⟨a 0, fun i => ?_⟩
    let b : Fin (m+1) → K := Pi.single i 1 + Pi.single 0 1
    have hz : (∑ j, b j) = 0 := by
      have ht : (2 : K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 2)
      simpa [b, Pi.single_apply, Finset.sum_add_distrib, one_add_one_eq_two] using ht
    have hb := h b hz
    have hsum : a i + a 0 = 0 := by
      simpa [dot, b, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite] using hb
    exact (eq_neg_of_add_eq_zero_left hsum).trans (neg_self_char_two _)
  · rintro ⟨c,hc⟩ b hb
    simp only [dot, hc, ← Finset.mul_sum, hb, mul_zero]

end

section

variable {K : Type*} [Field K] {m : ℕ}

private theorem factor_degree (p : Fin (m+1) → K) (i : Fin (m+1)) :
    (poleFactor p i).natDegree = m := by
  rw [poleFactor, natDegree_prod_of_monic (Finset.univ.erase i)
    (f := fun j : Fin (m+1) => X - C (p j)) (fun j _ => monic_X_sub_C (p j))]
  simp [Finset.card_erase_of_mem]

private theorem coeff_numerator (p a : Fin (m+1) → K) :
    (numerator p a).coeff m = ∑ i, a i := by
  rw [numerator, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_C_mul]
  have hmonic : (poleFactor p i).Monic := by
    simpa only [poleFactor] using monic_prod_X_sub_C p (Finset.univ.erase i)
  have hcoef : (poleFactor p i).coeff m = 1 := by
    simpa only [leadingCoeff, factor_degree p i] using hmonic.leadingCoeff
  rw [hcoef, mul_one]

private theorem no_pole_at_infty (p a : Fin (m+1) → K) :
    (numerator p a).degree < (m : WithBot ℕ) ↔ (∑ i, a i) = 0 := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro h
    rw [← coeff_numerator p a]
    exact h m le_rfl
  · intro h j hj
    rcases eq_or_lt_of_le hj with he | hlt
    · subst j
      exact (coeff_numerator p a).trans h
    · simp only [numerator, finsetSum_coeff, coeff_C_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [coeff_eq_zero_of_natDegree_lt (by rwa [factor_degree p i]), mul_zero]

private theorem residue_eq (p a : Fin (m+1) → K) (hp : Function.Injective p)
    (i : Fin (m+1)) : simpleResidue p a i = a i := by
  classical
  have hnon : (poleFactor p i).eval (p i) ≠ 0 := by
    simp only [poleFactor, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr
      (fun he => (Finset.mem_erase.mp hj).1 ((hp he).symm)))
  rw [simpleResidue, div_eq_iff hnon, numerator, eval_finsetSum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [eval_mul, eval_C]
    have hz : (poleFactor p j).eval (p i) = 0 := by
      simp only [poleFactor, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero (f := fun k : Fin (m+1) => p i - p k)
        (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩) (sub_self _)
    rw [hz, mul_zero]
  · simp

end

theorem OMA.solution : type_of% @OMA.S_mo_173718.main := by
  intro K _ _ _
  refine ⟨fun _ a b => polar a b, ?_, fun _ a _ => radical a, ?_, ?_⟩
  · intro m a t
    simp only [second, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro m p a hp
    exact ⟨residue_eq p a hp, no_pole_at_infty p a⟩
  · intro P hP hc
    have hs := IsAlgClosed.splits P
    have hh := hs.nextCoeff_eq_neg_sum_roots_of_monic hP
    rw [hc, eq_comm, neg_eq_zero] at hh
    exact ⟨P.roots, hs.natDegree_eq_card_roots.symm, hh, hs.eq_prod_roots_of_monic hP⟩
