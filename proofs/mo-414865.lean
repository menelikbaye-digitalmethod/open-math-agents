import OMAStatements.S_mo_414865
import Mathlib

/-!
Disproof of `OMA.S_mo_414865.main`. Counterexample: `B = ℚ[t², t³]` (the cusp),
`A = ℚ[t, 1/(t - 1)]` (a localization of a PID, hence Dedekind), both of Krull dimension 1,
and `p` the maximal ideal of `B` at `t = 1`. No prime of `A` contracts to `p`, since `pA = A`;
yet no element of `p` is a unit of `A`, since the coefficient of `t` separates `B` from
the units `c (t - 1)ʲ` of `A`.
-/

open Polynomial

namespace Mo414865


/-- `B = ℚ[t², t³]`, the cusp. -/
noncomputable abbrev Bs : Subalgebra ℚ ℚ[X] := Algebra.adjoin ℚ {X ^ 2, X ^ 3}

/-- `A = ℚ[t, 1/(t - 1)]`. -/
abbrev Ar := Localization.Away (X - C 1 : ℚ[X])

lemma coeff_one_of_mem {f : ℚ[X]} (hf : f ∈ Bs) : f.coeff 1 = 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy =>
    rw [coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [hx, hy]

lemma X_pow_mem (i : ℕ) (hi : 2 ≤ i) : (X : ℚ[X]) ^ i ∈ Bs := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases (show i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with h | h | h
    · subst h; exact Algebra.subset_adjoin (by simp)
    · subst h; exact Algebra.subset_adjoin (by simp)
    · have e : (X : ℚ[X]) ^ i = X ^ (i - 2) * X ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [e]
      exact Subalgebra.mul_mem _ (ih (i - 2) (by omega) (by omega))
        (Algebra.subset_adjoin (by simp))

lemma mem_of_coeff_one {g : ℚ[X]} (hg : g.coeff 1 = 0) : g ∈ Bs := by
  rw [g.as_sum_support_C_mul_X_pow]
  refine Subalgebra.sum_mem _ (fun i _ => ?_)
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with h | h | h
  · subst h; simpa using Subalgebra.algebraMap_mem Bs (g.coeff 0)
  · subst h; simp [hg]
  · exact Subalgebra.mul_mem _ (by simpa using Subalgebra.algebraMap_mem Bs (g.coeff i))
      (X_pow_mem i h)

instance : Algebra.IsIntegral Bs ℚ[X] := by
  constructor
  intro f
  have hX : IsIntegral Bs (X : ℚ[X]) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩,
      monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  have hmem : f - C (f.coeff 1) * X ∈ Bs := mem_of_coeff_one (by simp)
  have hc : C (f.coeff 1) ∈ Bs := by simpa using Subalgebra.algebraMap_mem Bs (f.coeff 1)
  have e : f = algebraMap Bs ℚ[X] ⟨_, hmem⟩ + algebraMap Bs ℚ[X] ⟨_, hc⟩ * X := by
    simp
  rw [e]
  exact (isIntegral_algebraMap).add ((isIntegral_algebraMap).mul hX)

lemma Bs_injective : Function.Injective (algebraMap Bs ℚ[X]) := Subtype.val_injective

instance : Ring.DimensionLEOne Bs where
  maximalOfPrime := by
    intro q hq hprime
    obtain ⟨Q, -, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q (⊥ : Ideal ℚ[X])
      (by
        intro b hb
        rw [Ideal.mem_comap, Ideal.mem_bot] at hb
        have : b = 0 := Bs_injective (by rw [hb, map_zero])
        rw [this]; exact q.zero_mem)
    have hQne : Q ≠ ⊥ := by
      rintro rfl
      apply hq
      rw [← hQq]
      ext b
      simp only [Ideal.mem_comap, Ideal.mem_bot]
      constructor
      · intro h; exact Bs_injective (by simpa using h)
      · intro h; simp [h]
    have hQmax : Q.IsMaximal := hQ.isMaximal hQne
    rw [← hQq]
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q

lemma Bs_not_field : ¬ IsField Bs := by
  intro hF
  have hx : (⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩ : Bs) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp at this
  obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx
  have hu : IsUnit ((X : ℚ[X]) ^ 2) := by
    refine IsUnit.of_mul_eq_one (y : ℚ[X]) ?_
    simpa using congrArg Subtype.val hy
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  simp at this

lemma krull_eq_one (R : Type) [CommRing R] [IsDomain R] [Ring.DimensionLEOne R]
    (h : ¬ IsField R) : ringKrullDim R = 1 := by
  apply eq_of_le_of_not_lt ?_ fun h' => h ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim R ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

lemma hM : Submonoid.powers (X - C 1 : ℚ[X]) ≤ nonZeroDivisors ℚ[X] :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (X_sub_C_ne_zero 1)

instance : IsDomain Ar := IsLocalization.isDomain_localization hM

instance : IsDedekindDomain Ar := IsLocalization.isDedekindDomain ℚ[X] hM Ar

lemma Ar_not_field : ¬ IsField Ar := by
  intro hF
  have hprime : (Ideal.span {(X : ℚ[X])}).IsPrime :=
    (Ideal.span_singleton_prime X_ne_zero).mpr prime_X
  have hdisj : Disjoint (Submonoid.powers (X - C 1 : ℚ[X]) : Set ℚ[X])
      (Ideal.span {(X : ℚ[X])} : Set ℚ[X]) := by
    rw [Set.disjoint_left]
    rintro f ⟨k, rfl⟩ hf
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff] at hf
    have : ((X - C 1 : ℚ[X]) ^ k).coeff 0 = (-1) ^ k := by
      rw [coeff_zero_eq_eval_zero]; simp
    rw [this] at hf
    exact pow_ne_zero k (by norm_num : (-1 : ℚ) ≠ 0) hf
  have hP := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (X - C 1 : ℚ[X])) Ar
    _ hprime hdisj
  have hbot : Ideal.map (algebraMap ℚ[X] Ar) (Ideal.span {(X : ℚ[X])}) = ⊥ := by
    let _ := hF.toField
    exact (Ideal.eq_bot_or_top _).resolve_right hP.ne_top
  have hX0 : algebraMap ℚ[X] Ar X = 0 := by
    have : algebraMap ℚ[X] Ar X ∈ Ideal.map (algebraMap ℚ[X] Ar) (Ideal.span {(X : ℚ[X])}) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    rw [hbot] at this
    simpa using this
  have hinj : Function.Injective (algebraMap ℚ[X] Ar) := IsLocalization.injective Ar hM
  exact X_ne_zero (hinj (by rw [hX0, map_zero]))

/-- `ι : B → A`. -/
noncomputable def ι : Bs →+* Ar := (algebraMap ℚ[X] Ar).comp (algebraMap Bs ℚ[X])

lemma ι_injective : Function.Injective ι :=
  (IsLocalization.injective Ar hM).comp Bs_injective

/-- `p` = the maximal ideal of `B` at `t = 1`. -/
noncomputable def p : Ideal Bs := (Ideal.span {(X - C 1 : ℚ[X])}).comap (algebraMap Bs ℚ[X])

lemma p_prime : p.IsPrime := by
  have : (Ideal.span {(X - C 1 : ℚ[X])}).IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero 1)).mpr (prime_X_sub_C 1)
  exact Ideal.comap_isPrime _ _

lemma mem_p {b : Bs} : b ∈ p ↔ (X - C 1 : ℚ[X]) ∣ (b : ℚ[X]) := by
  simp [p, Ideal.mem_span_singleton]

/-- No prime of `A` contracts to `p`: `pA = A`. -/
lemma no_prime_over : ¬ ∃ P : Ideal Ar, P.IsPrime ∧ P.comap ι = p := by
  rintro ⟨P, hP, hPp⟩
  have hu : IsUnit (algebraMap ℚ[X] Ar (X - C 1)) :=
    IsLocalization.map_units Ar (⟨X - C 1, Submonoid.mem_powers _⟩ : Submonoid.powers _)
  have hb1 : (X ^ 2 - 1 : ℚ[X]) ∈ Bs :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin (by simp)) (Subalgebra.one_mem _)
  have hb2 : (X ^ 3 - 1 : ℚ[X]) ∈ Bs :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin (by simp)) (Subalgebra.one_mem _)
  have in1 : (⟨_, hb1⟩ : Bs) ∈ p := mem_p.mpr ⟨X + 1, by simp; ring⟩
  have in2 : (⟨_, hb2⟩ : Bs) ∈ p := mem_p.mpr ⟨X ^ 2 + X + 1, by simp; ring⟩
  rw [← hPp, Ideal.mem_comap] at in1 in2
  have e1 : ι ⟨_, hb1⟩ = algebraMap ℚ[X] Ar (X - C 1) * algebraMap ℚ[X] Ar (X + 1) := by
    simp only [ι, RingHom.comp_apply, ← map_mul]; congr 1; simp; ring
  have e2 : ι ⟨_, hb2⟩ = algebraMap ℚ[X] Ar (X - C 1) * algebraMap ℚ[X] Ar (X ^ 2 + X + 1) := by
    simp only [ι, RingHom.comp_apply, ← map_mul]; congr 1; simp; ring
  rw [e1] at in1; rw [e2] at in2
  have hnot : algebraMap ℚ[X] Ar (X - C 1) ∉ P := fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu)
  have h1 := (hP.mem_or_mem in1).resolve_left hnot
  have h2 := (hP.mem_or_mem in2).resolve_left hnot
  have h3 : algebraMap ℚ[X] Ar X * algebraMap ℚ[X] Ar (X + 1) ∈ P := P.mul_mem_left _ h1
  have hone : (1 : Ar) ∈ P := by
    have h4 : algebraMap ℚ[X] Ar (X ^ 2 + X + 1 - X * (X + 1)) ∈ P := by
      rw [map_sub, map_mul]; exact P.sub_mem h2 h3
    have e : (X ^ 2 + X + 1 - X * (X + 1) : ℚ[X]) = 1 := by ring
    rw [e] at h4
    simpa using h4
  exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr hone)

lemma coeff_one_pow (i : ℕ) (hi : 1 ≤ i) : ((X - C 1 : ℚ[X]) ^ i).coeff 1 ≠ 0 := by
  have e : (X - C 1 : ℚ[X]) = X + C (-1) := by simp [sub_eq_add_neg]
  rw [e, coeff_X_add_C_pow]
  apply mul_ne_zero (pow_ne_zero _ (by norm_num))
  rw [Nat.choose_one_right]; exact_mod_cast (show i ≠ 0 by omega)

/-- No element of `p` becomes a unit in `A`. -/
lemma no_unit : ∀ b ∈ p, ¬ IsUnit (ι b) := by
  intro b hb hunit
  obtain ⟨y, hy⟩ := hunit.exists_right_inv
  obtain ⟨⟨g, ⟨_, ⟨m, rfl⟩⟩⟩, hg⟩ := IsLocalization.surj (Submonoid.powers (X - C 1 : ℚ[X])) y
  simp only at hg
  have hinj : Function.Injective (algebraMap ℚ[X] Ar) := IsLocalization.injective Ar hM
  set f : ℚ[X] := (b : ℚ[X]) with hf
  have hfg : f * g = (X - C 1) ^ m := by
    apply hinj
    rw [map_mul, ← hg, ← mul_assoc]
    have : algebraMap ℚ[X] Ar f = ι b := rfl
    rw [this, hy, one_mul]
  have hdvd : f ∣ (X - C 1) ^ m := ⟨g, hfg.symm⟩
  obtain ⟨i, _, hassoc⟩ := (dvd_prime_pow (prime_X_sub_C (1 : ℚ)) m).mp hdvd
  obtain ⟨u, hu⟩ := hassoc
  have hroot : f.eval 1 = 0 := by
    obtain ⟨c, hc⟩ := mem_p.mp hb
    rw [← hf] at hc; rw [hc]; simp
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    have := congrArg (Polynomial.eval 1) hu
    simp [hroot] at this
  · have hc1 : f.coeff 1 = 0 := coeff_one_of_mem b.2
    obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have this : (f * ↑u).coeff 1 = ((X - C 1 : ℚ[X]) ^ i).coeff 1 := by rw [hu]
    rw [← hr, coeff_mul_C, hc1, zero_mul] at this
    exact coeff_one_pow i hi this.symm

end Mo414865

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414865.main) := by
  intro h
  have hB : ringKrullDim Mo414865.Bs = 1 := Mo414865.krull_eq_one _ Mo414865.Bs_not_field
  have hA : ringKrullDim Mo414865.Ar = 1 := Mo414865.krull_eq_one _ Mo414865.Ar_not_field
  exact Mo414865.no_prime_over
    ((h Mo414865.Bs Mo414865.Ar Mo414865.ι Mo414865.ι_injective hB hA Mo414865.p
      Mo414865.p_prime).mpr Mo414865.no_unit)
