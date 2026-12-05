import OMAStatements.S_mo_440660

open scoped BigOperators
open MvPolynomial

open OMA.S_mo_440660

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

private theorem zero_eq (q t : ℕ) (g : MvPolynomial (Fin (q+1)) k) :
    zeroLocus K (shiftIdeal q t g) = (solutions q t g : Set (Vars q t → K)) := by
  rw [shiftIdeal,zeroLocus_span]
  ext z
  change (∀ p ∈ Set.range _, aeval z p = 0) ↔ _
  constructor
  · intro h i
    change aeval (z ∘ window i) g = 0
    rw [← aeval_rename]
    exact h _ ⟨i,rfl⟩
  · rintro h _ ⟨i,rfl⟩
    exact (aeval_rename _ _ _).trans (h i)

private theorem affine_eval (q t : ℕ) (c : k) (a : Vars q t → k) (z : Vars q t → K) :
    aeval z (affineForm c a) = algebraMap k K c + ∑ i, algebraMap k K (a i)*z i := by
  simp [affineForm,Algebra.smul_def,map_sum,aeval_X]

private theorem vanishes_iff (q t : ℕ) (g : MvPolynomial (Fin (q+1)) k)
    (c : k) (a : Vars q t → k) :
    vanishes (K := K) q t g c a ↔ affineForm c a ∈ (shiftIdeal q t g).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) (shiftIdeal q t g),zero_eq,mem_vanishingIdeal_iff]
  simp only [vanishes,affine_eval]

private theorem finite_test (q t : ℕ) (g : MvPolynomial (Fin (q+1)) k) :
    ∃ (N : MvPolynomial (Vars q t) k →ₗ[k] MvPolynomial (Vars q t) k)
      (S : Finset ((Vars q t) →₀ ℕ)),
      (∀ p, N p = 0 ↔ p ∈ (shiftIdeal q t g).radical) ∧
      ∀ c (a : Vars q t → k), vanishes (K := K) q t g c a ↔
        ∀ d ∈ S, c * coeff d (N 1) + ∑ i, a i * coeff d (N (X i)) = 0 := by
  classical
  let I := (shiftIdeal q t g).radical
  let π := (Ideal.Quotient.mkₐ k I).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k I
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  let N := s.comp π
  let S := (N 1).support ∪ (Finset.univ : Finset (Vars q t)).biUnion (fun i ↦ (N (X i)).support)
  have hc (p : MvPolynomial (Vars q t) k) : N p = 0 ↔ p ∈ I := by
    have H : π (N p) = π p := LinearMap.congr_fun hs (π p)
    constructor
    · intro h
      rw [h,map_zero] at H
      exact Ideal.Quotient.eq_zero_iff_mem.mp H.symm
    · intro h
      change s (π p) = 0
      have E : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [E,map_zero]
  refine ⟨N,S,hc,?_⟩
  intro c a
  rw [vanishes_iff, ← hc]
  have E (d : Vars q t →₀ ℕ) :
      coeff d (N (affineForm c a)) = c*coeff d (N 1) + ∑ i, a i*coeff d (N (X i)) := by
    simp [affineForm,map_sum,coeff_sum]
  constructor
  · intro h d hd
    rw [← E,h]
    simp
  · intro h
    ext d
    rw [coeff_zero,E]
    by_cases hd : d ∈ S
    · exact h d hd
    · have h1 : d ∉ (N 1).support := fun m ↦ hd (Finset.mem_union.mpr (Or.inl m))
      have h2 (i : Vars q t) : d ∉ (N (X i)).support := fun m ↦
        hd (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,m⟩)))
      rw [notMem_support_iff.mp h1]
      simp only [fun i ↦ notMem_support_iff.mp (h2 i), mul_zero,Finset.sum_const_zero,add_zero]

private theorem next_value {q : ℕ} (F : MvPolynomial (Fin q) k) (j : ℕ) :
    rolling F (j+q) = aeval (fun i : Fin q ↦ rolling F (j+i.val)) F := by
  rw [rolling,dif_neg (by omega)]
  apply congrArg (fun x : Fin q → MvPolynomial (Fin q) k ↦ aeval x F)
  funext i
  congr 1
  omega

private theorem substitute_kernel (q t : ℕ) (F : MvPolynomial (Fin q) k) :
    shiftIdeal q t (monicEquation F) = RingHom.ker (substitute (t := t) F).toRingHom := by
  let I := shiftIdeal q t (monicEquation F)
  let A := MvPolynomial (Vars q t) k
  let B := MvPolynomial (Fin q) k
  let π := Ideal.Quotient.mkₐ k I
  let ψ : B →ₐ[k] A ⧸ I := aeval (fun i : Fin q ↦ π (X (initial (t := t) i)))
  have hI : I ≤ RingHom.ker (substitute (t := t) F).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change aeval (fun p : Vars q t ↦ rolling F p.val) (rename (window i) (monicEquation F)) = 0
    rw [aeval_rename,monicEquation,map_sub,aeval_X,aeval_rename]
    change rolling F (i.val+q) - aeval (fun j : Fin q ↦ rolling F (i.val+j.val)) F = 0
    rw [next_value,sub_self]
  have H (j : ℕ) (hj : j < q+t+1) : ψ (rolling F j) = π (X (⟨j,hj⟩ : Vars q t)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hjq : j < q
      · rw [rolling,dif_pos hjq]
        exact aeval_X _ _
      · let i : Fin (t+1) := ⟨j-q,by omega⟩
        have hI' : i.val+q = j := by dsimp [i]; omega
        have hGen : rename (window i) (monicEquation F) ∈ I :=
          Ideal.subset_span (Set.mem_range_self i)
        have hπ : π (rename (window i) (monicEquation F)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hGen
        rw [monicEquation,map_sub,rename_X,rename_rename,map_sub] at hπ
        have hJ : window i (Fin.last q) = (⟨j,hj⟩ : Vars q t) := Fin.ext hI'
        rw [hJ] at hπ
        have eq : π (X (⟨j,hj⟩ : Vars q t)) =
            aeval (fun v : Fin q ↦ π (X (window i v.castSucc))) F := by
          have hp := sub_eq_zero.mp hπ
          simp only [rename_eq_aeval,comp_aeval_apply] at hp
          exact hp
        rw [congrArg (fun j ↦ ψ (rolling F j)) hI'.symm,next_value, comp_aeval_apply, eq]
        apply congrArg (fun x : Fin q → A ⧸ I ↦ aeval x F)
        funext v
        have H' : i.val+v.val < j := by have := v.isLt; omega
        exact ih (i.val+v.val) H' (H'.trans hj)
  have HE : ψ.comp (substitute (t := t) F) = π := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply,substitute,aeval_X] using H i.val i.isLt
  apply le_antisymm hI
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π p = 0
  rw [← HE,AlgHom.comp_apply]
  have H0 : substitute (t := t) F p = 0 := hp
  rw [H0,map_zero]

private theorem monic_data (q t : ℕ) (F : MvPolynomial (Fin q) k) :
    shiftIdeal q t (monicEquation F) = RingHom.ker (substitute (t := t) F).toRingHom ∧
    Function.Surjective (substitute (t := t) F) ∧ (shiftIdeal q t (monicEquation F)).IsPrime ∧
    ∀ c (a : Vars q t → k), vanishes (K := K) q t (monicEquation F) c a ↔
      c • 1 + ∑ i, a i • rolling F i.val = 0 := by
  have hK := substitute_kernel q t F
  have hP : (shiftIdeal q t (monicEquation F)).IsPrime := hK ▸ RingHom.ker_isPrime _
  refine ⟨hK,?_,hP,?_⟩
  · intro p
    have H : (substitute (t := t) F).comp (rename (initial (t := t))) = AlgHom.id k _ := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,rename_X,substitute, aeval_X, AlgHom.id_apply]
      change rolling F i.val = X i
      rw [rolling,dif_pos i.isLt]
    exact ⟨rename initial p, AlgHom.congr_fun H p⟩
  · intro c a
    rw [vanishes_iff, hP.radical, hK, RingHom.mem_ker]
    simp [substitute,affineForm,map_sum,aeval_X]

private theorem square_orbit (j : ℕ) :
    rolling ((X (0:Fin 1) : MvPolynomial (Fin 1) k)^2) j =
      (X (0:Fin 1) : MvPolynomial (Fin 1) k)^((2:ℕ)^j) := by
  induction j with
  | zero =>
    rw [rolling,dif_pos (by decide : (0:ℕ)<1)]
    simp
  | succ j ih =>
    rw [next_value,map_pow,aeval_X]
    change rolling ((X (0:Fin 1) : MvPolynomial (Fin 1) k)^2) (j+0)^2 = _
    rw [add_zero,ih,Nat.pow_succ,pow_mul]

private theorem no_affine (t : ℕ) (c : k) (a : Vars 1 t → k)
    (h : vanishes (K := K) 1 t (monicEquation ((X (0:Fin 1) : MvPolynomial (Fin 1) k)^2)) c a) :
    c = 0 ∧ a = 0 := by
  have H := ((monic_data (K := K) 1 t ((X (0:Fin 1) : MvPolynomial (Fin 1) k)^2)).2.2.2 c a).mp h
  simp_rw [square_orbit] at H
  let e : MvPolynomial (Fin 1) k →ₐ[k] Polynomial k :=
    aeval (fun _ : Fin 1 ↦ Polynomial.X)
  have he := congrArg e H
  have hp : c • (1:Polynomial k) + ∑ i : Vars 1 t, a i • Polynomial.X^((2:ℕ)^i.val) = 0 := by
    simpa [e,map_sum] using he
  have C (m : ℕ) : (if m=0 then c else 0) +
      (∑ i : Vars 1 t, if m=(2:ℕ)^i.val then a i else 0) = 0 := by
    have E := congrArg (fun p : Polynomial k ↦ p.coeff m) hp
    simpa only [Polynomial.coeff_add,Polynomial.coeff_smul,Polynomial.coeff_one,
      Polynomial.finsetSum_coeff,Polynomial.coeff_X_pow,Polynomial.coeff_zero,smul_eq_mul,
      mul_ite,mul_one,mul_zero] using E
  constructor
  · have H0 : ∀ i : Vars 1 t, 0 ≠ (2:ℕ)^i.val := fun i ↦ (by positivity : 0 < (2:ℕ)^i.val).ne
    simpa [H0] using C 0
  · funext i
    have H := C ((2:ℕ)^i.val)
    have h0 : (2:ℕ)^i.val ≠ 0 := by positivity
    rw [if_neg h0,zero_add,Finset.sum_eq_single i,if_pos rfl] at H
    · exact H
    · intro j _ hj
      have HP : (2:ℕ)^i.val ≠ (2:ℕ)^j.val := by
        intro h
        exact hj (Fin.ext ((Nat.pow_right_injective (by decide : 2 ≤ 2)) h).symm)
      rw [if_neg HP]
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_440660.main := by
  intro k K _ _ _ _ _
  refine ⟨?_,monic_data,no_affine⟩
  intro q t g
  exact ⟨vanishes_iff q t g,finite_test q t g⟩
