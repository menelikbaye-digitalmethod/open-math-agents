import OMAStatements.S_mo_361459

/-!
Counterexample. Let `A = ℚ[t², t³]` (the cuspidal cubic) and `A' = A[ε] / (t² ε)`, the trivial
square-zero extension of `A` by `A / t²`.
* `A` is a domain of finite type over `ℚ` and of Krull dimension one (`ℚ[t]` is integral over it).
* `A'` is module-finite over `A`, and `A' → A` is a retraction, so `Spec A' → Spec A` is onto.
* The only minimal prime of `A'` is the kernel `(ε)` of `A' → A`; it is killed by `t²`, which is
  invertible in the localization, so `A'` is generically reduced.
* `t = t³ / t²` lies in the normalization `B`, hence in `A' ⊗ B`
  `t³ ε ⊗ 1 = ε ⊗ t² t = t² ε ⊗ t = 0`, while `t³ ε ≠ 0` in `A'` because `t ∉ A`.
-/

open Polynomial
open scoped TensorProduct
namespace MO361459

/-- If `t₃² = t₂³` with `t₂ ≠ 0`, then `t₃ / t₂` lies in the normalization, so `t₃ • w`
dies in `A' ⊗ B` as soon as `t₂ • w = 0`. -/
lemma tmul_eq_zero {A : Type} [CommRing A] [IsDomain A] {A' : Type} [CommRing A'] [Algebra A A']
    (t2 t3 : A) (w : A') (h2 : t2 ≠ 0) (hsq : t3 ^ 2 = t2 ^ 3) (hw : t2 • w = 0) :
    algebraMap A' (A' ⊗[A] integralClosure A (FractionRing A)) (t3 • w) = 0 := by
  have a2 : algebraMap A (FractionRing A) t2 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).2 h2
  have hτ : (algebraMap A (FractionRing A) t3 / algebraMap A (FractionRing A) t2) ^ 2
      = algebraMap A (FractionRing A) t2 := by
    rw [div_pow, ← map_pow, hsq, map_pow, div_eq_iff (pow_ne_zero 2 a2)]
    ring
  let τ : integralClosure A (FractionRing A) :=
    ⟨algebraMap A (FractionRing A) t3 / algebraMap A (FractionRing A) t2,
      X ^ 2 - C t2, monic_X_pow_sub_C _ two_ne_zero, by simp [hτ]⟩
  have key : t3 • (1 : integralClosure A (FractionRing A)) = t2 • τ := by
    apply Subtype.ext
    show t3 • (1 : FractionRing A)
      = t2 • (algebraMap A (FractionRing A) t3 / algebraMap A (FractionRing A) t2)
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_div_cancel₀ _ a2]
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    TensorProduct.smul_tmul, key, ← TensorProduct.smul_tmul, hw, TensorProduct.zero_tmul]

/-- The coordinate ring `ℚ[t², t³]` of the cuspidal cubic. -/
noncomputable def A : Subalgebra ℚ ℚ[X] := Algebra.adjoin ℚ {X ^ 2, X ^ 3}

noncomputable def t2 : A := ⟨X ^ 2, Algebra.subset_adjoin (by simp)⟩
noncomputable def t3 : A := ⟨X ^ 3, Algebra.subset_adjoin (by simp)⟩

lemma coeff_one_eq_zero (p : ℚ[X]) (hp : p ∈ A) : p.coeff 1 = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [mul_coeff_one, hx, hy]

lemma t2_ne_zero : t2 ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp [t2] at this

lemma t3_sq : t3 ^ 2 = t2 ^ 3 := by
  apply Subtype.ext
  simp [t2, t3]
  ring

/-- `t³` is not a multiple of `t²` in `A`, since `t ∉ A`. -/
lemma t3_ne_mul (c : A) : t3 ≠ c * t2 := by
  intro h
  have h1 : (X : ℚ[X]) ^ 3 = (c : ℚ[X]) * X ^ 2 := congrArg Subtype.val h
  have h2 : (c : ℚ[X]) = X := by
    have h3 : (X : ℚ[X]) * X ^ 2 = (c : ℚ[X]) * X ^ 2 := by rw [← h1]; ring
    exact (mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero) h3).symm
  have := coeff_one_eq_zero c c.2
  rw [h2, coeff_X_one] at this
  exact one_ne_zero this

instance : Algebra.IsIntegral A ℚ[X] := by
  have hX : IsIntegral A (X : ℚ[X]) := by
    refine ⟨X ^ 2 - C t2, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [t2]
  refine ⟨fun p => ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    refine IsIntegral.mul ?_ (hX.pow n)
    exact isIntegral_algebraMap (x := (⟨C a, Subalgebra.algebraMap_mem A a⟩ : A))

instance : Ring.KrullDimLE 1 A := by
  refine Ring.krullDimLE_one_iff_of_noZeroDivisors.2 (fun I hI hprime => ?_)
  have hinj : Function.Injective (algebraMap A ℚ[X]) := Subtype.val_injective
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral I (⊥ : Ideal ℚ[X])
    (by rw [Ideal.comap_bot_of_injective _ hinj]; exact bot_le)
  have hQne : Q ≠ ⊥ := by
    rintro rfl
    exact hI (hQ ▸ Ideal.comap_bot_of_injective _ hinj)
  have := hQp.isMaximal_of_ne_bot hQne
  exact hQ ▸ Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q

lemma dim_A : ringKrullDim A = 1 := by
  apply le_antisymm (Ring.krullDimLE_iff.1 inferInstance)
  by_contra h
  have h0 : ringKrullDim A ≤ 0 := by
    have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim A := ringKrullDim_nonneg_of_nontrivial
    have hlt : ringKrullDim A < 1 := lt_of_not_ge h
    have hnb : ringKrullDim A ≠ ⊥ := fun hb => by rw [hb] at hnn; simp at hnn
    obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.1 hnb
    rw [← he] at hlt ⊢
    have h1 : e < 1 := by exact_mod_cast hlt
    rw [Order.lt_one_iff.1 h1]
    rfl
  have : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.2 h0
  have hf : IsField A := Ring.KrullDimLE.isField_of_isDomain
  obtain ⟨c, hc⟩ := hf.mul_inv_cancel t2_ne_zero
  have h1 : (X : ℚ[X]) ^ 2 * (c : ℚ[X]) = 1 := congrArg Subtype.val hc
  have := congrArg (fun p : ℚ[X] => p.coeff 0) h1
  simp [mul_comm] at this

instance : Algebra.FiniteType ℚ A := by
  classical
  refine (Subalgebra.fg_iff_finiteType A).1 ?_
  have := Subalgebra.fg_adjoin_finset (R := ℚ) ({X ^ 2, X ^ 3} : Finset ℚ[X])
  simpa [A] using this

/-- `ε t²` in the dual numbers `A[ε]`. -/
noncomputable def e2 : DualNumber A := TrivSqZeroExt.inr t2

lemma mem_span {x : DualNumber A} :
    x ∈ Ideal.span {e2} ↔ x.fst = 0 ∧ ∃ c, x.snd = c * t2 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨by simp [e2], y.fst, by simp [e2, mul_comm]⟩
  · rintro ⟨h0, c, hc⟩
    exact ⟨TrivSqZeroExt.inl c, TrivSqZeroExt.ext (by simp [e2, h0]) (by simp [e2, hc, mul_comm])⟩

/-- `A' = A[ε] / (t² ε)`, the trivial extension of `A` by `A / t²`. -/
def Q : Type := DualNumber A ⧸ Ideal.span {e2}

set_option synthInstance.maxHeartbeats 400000 in
noncomputable instance : CommRing Q := inferInstanceAs (CommRing (DualNumber A ⧸ Ideal.span {e2}))

set_option synthInstance.maxHeartbeats 400000 in
noncomputable instance : Algebra A Q :=
  inferInstanceAs (Algebra A (DualNumber A ⧸ Ideal.span {e2}))

instance : Module.Finite A (DualNumber A) := inferInstanceAs (Module.Finite A (A × A))

set_option synthInstance.maxHeartbeats 400000 in
instance : Module.Finite A Q :=
  inferInstanceAs (Module.Finite A (DualNumber A ⧸ Ideal.span {e2}))

noncomputable def mkQ : DualNumber A →+* Q := Ideal.Quotient.mk (Ideal.span {e2})

lemma mkQ_surj : Function.Surjective mkQ := Ideal.Quotient.mk_surjective

lemma mkQ_eq_zero {x : DualNumber A} : mkQ x = 0 ↔ x ∈ Ideal.span {e2} :=
  Ideal.Quotient.eq_zero_iff_mem

lemma algebraMap_Q (a : A) : algebraMap A Q a = mkQ (TrivSqZeroExt.inl a) := rfl

/-- The projection `A' → A`. -/
noncomputable def π : Q →+* A :=
  Ideal.Quotient.lift (Ideal.span {e2}) (TrivSqZeroExt.fstHom A A A : DualNumber A →+* A)
    (fun _ hx => (mem_span.1 hx).1)

lemma π_mk (x : DualNumber A) : π (mkQ x) = x.fst := rfl

lemma π_algebraMap (a : A) : π (algebraMap A Q a) = a := by
  rw [algebraMap_Q, π_mk, TrivSqZeroExt.fst_inl]

noncomputable def w : Q := mkQ (TrivSqZeroExt.inr 1)

lemma ker_π (q : Q) (hq : π q = 0) : algebraMap A Q t2 * q = 0 ∧ q ^ 2 = 0 := by
  obtain ⟨x, rfl⟩ := mkQ_surj q
  rw [π_mk] at hq
  constructor
  · rw [algebraMap_Q, ← map_mul, mkQ_eq_zero, mem_span]
    exact ⟨by simp [hq], x.snd, by simp [mul_comm]⟩
  · rw [← map_pow]
    have : x ^ 2 = 0 := by
      rw [pow_two]
      exact TrivSqZeroExt.ext (by simp [hq]) (by simp [hq])
    rw [this, map_zero]

lemma t2_smul_w : t2 • w = 0 := by
  rw [Algebra.smul_def]
  exact (ker_π w (by rw [w, π_mk, TrivSqZeroExt.fst_inr])).1

lemma t3_smul_w : t3 • w = mkQ (TrivSqZeroExt.inr t3) := by
  rw [Algebra.smul_def, algebraMap_Q, w, ← map_mul]
  congr 1
  exact TrivSqZeroExt.ext (by simp) (by simp)

lemma t3_smul_w_ne : t3 • w ≠ 0 := by
  rw [t3_smul_w]
  intro h
  rw [mkQ_eq_zero, mem_span] at h
  obtain ⟨-, c, hc⟩ := h
  exact t3_ne_mul c (by simpa using hc)

lemma surj : Function.Surjective (PrimeSpectrum.comap (algebraMap A Q)) := by
  intro p
  refine ⟨PrimeSpectrum.comap π p, ?_⟩
  ext a
  show π (algebraMap A Q a) ∈ p.asIdeal ↔ a ∈ p.asIdeal
  rw [π_algebraMap]

lemma genred (P : Ideal Q) [hPp : P.IsPrime] (hP : P ∈ minimalPrimes Q) :
    IsReduced (Localization.AtPrime P) := by
  have hK : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  have hKP : RingHom.ker π ≤ P := fun q hq =>
    hPp.mem_of_pow_mem 2 (by rw [(ker_π q hq).2]; exact P.zero_mem)
  have hPK : P ≤ RingHom.ker π := hP.2 ⟨hK, bot_le⟩ hKP
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hx
  obtain ⟨⟨q, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff] at hn
  obtain ⟨m, hm⟩ := hn
  have hπm : π m ≠ 0 := fun h => m.2 (hKP h)
  have hq : π q = 0 := by
    have h := congrArg π hm
    rw [map_mul, map_pow, map_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hπm
    · exact (pow_eq_zero_iff (fun h0 => by subst h0; simp at h)).1 h
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨algebraMap A Q t2, fun h => t2_ne_zero ?_⟩, (ker_π q hq).1⟩
  have := hPK h
  rwa [RingHom.mem_ker, π_algebraMap] at this

end MO361459

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361459.main) := fun h =>
  MO361459.t3_smul_w_ne (h ℚ MO361459.A MO361459.Q MO361459.dim_A MO361459.surj
    (fun P _ hP => MO361459.genred P hP)
    ((MO361459.tmul_eq_zero MO361459.t2 MO361459.t3 MO361459.w MO361459.t2_ne_zero
      MO361459.t3_sq MO361459.t2_smul_w).trans (map_zero _).symm))
