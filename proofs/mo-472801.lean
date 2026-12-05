import OMAStatements.S_mo_472801
import Mathlib

namespace MO472801

/-- The open-sided region `P ⊂ ℚ × ℚ` satisfying `P + P = P`. -/
def inP (x : Lex (ℚ × ℚ)) : Prop :=
  0 < (ofLex x).1 ∧ (0 < (ofLex x).2 ∨ 1 < (ofLex x).1)

/-- The additive submonoid carrier `S = {(0, 0), (1, 0)} ∪ P` inside `Lex (ℚ × ℚ)`. -/
def inS (x : Lex (ℚ × ℚ)) : Prop :=
  x = 0 ∨ x = toLex ((1 : ℚ), (0 : ℚ)) ∨ inP x

/-- The distinguished generator `(1, 0)` of `S`. -/
def e10Lex : Lex (ℚ × ℚ) := toLex ((1 : ℚ), (0 : ℚ))

lemma not_inP_zero : ¬ inP 0 := by
  intro ⟨h, _⟩
  exact lt_irrefl 0 h

lemma not_inP_e10 : ¬ inP e10Lex := by
  rintro ⟨_, h1 | h2⟩
  · exact lt_irrefl (0 : ℚ) h1
  · exact lt_irrefl (1 : ℚ) h2

lemma e10Lex_ne_zero : e10Lex ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : Lex (ℚ × ℚ) => (ofLex z).1) h
  norm_num [e10Lex] at h1

lemma inP_add_of_ne_zero {x y : Lex (ℚ × ℚ)}
    (hx : inS x) (hy : inS y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : inP (x + y) := by
  rcases hx with rfl | rfl | ⟨hx1, hx2⟩
  · exact absurd rfl hx0
  · rcases hy with rfl | rfl | ⟨hy1, hy2⟩
    · exact absurd rfl hy0
    · refine ⟨by norm_num, Or.inr (by norm_num)⟩
    · refine ⟨by simp; linarith, Or.inr (by simp; linarith)⟩
  · rcases hy with rfl | rfl | ⟨hy1, hy2⟩
    · exact absurd rfl hy0
    · refine ⟨by simp; linarith, Or.inr (by simp; linarith)⟩
    · refine ⟨by simp; linarith, ?_⟩
      rcases hx2 with hx2 | hx2
      · rcases hy2 with hy2 | hy2
        · exact Or.inl (by simp; linarith)
        · exact Or.inr (by simp; linarith)
      · exact Or.inr (by simp; linarith)

/-- The additive submonoid `S ≤ Lex (ℚ × ℚ)`. -/
def S : AddSubmonoid (Lex (ℚ × ℚ)) where
  carrier := {x | inS x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hx0 : x = 0
    · subst hx0; simpa using hy
    · by_cases hy0 : y = 0
      · subst hy0; simpa using hx
      · exact Or.inr (Or.inr (inP_add_of_ne_zero hx hy hx0 hy0))

/-- The element `(1, 0)` as a member of `S`. -/
def e10 : S := ⟨e10Lex, Or.inr (Or.inl rfl)⟩

lemma e10_ne_zero : e10 ≠ 0 := fun h => e10Lex_ne_zero (congrArg Subtype.val h)

lemma inP_of_ne_zero_of_ne_e10 {s : S} (h0 : s ≠ 0) (h1 : s ≠ e10) : inP s.1 := by
  rcases s.2 with h | h | h
  · exact absurd (Subtype.ext h) h0
  · exact absurd (Subtype.ext h) h1
  · exact h

lemma inP_split {s : S} (hs : inP s.1) : ∃ y z : S, inP y.1 ∧ inP z.1 ∧ y + z = s := by
  rcases hs with ⟨h1, h2 | h3⟩
  · let yL : Lex (ℚ × ℚ) := toLex ((ofLex s.1).1 / 2, (ofLex s.1).2 / 2)
    have hyP : inP yL := ⟨by dsimp [yL]; linarith, Or.inl (by dsimp [yL]; linarith)⟩
    let y : S := ⟨yL, Or.inr (Or.inr hyP)⟩
    refine ⟨y, y, hyP, hyP, ?_⟩
    apply Subtype.ext
    apply ofLex.injective
    apply Prod.ext <;> simp [y, yL]
  · let yL : Lex (ℚ × ℚ) := toLex (((ofLex s.1).1 + 1) / 2, (ofLex s.1).2 - 1)
    let zL : Lex (ℚ × ℚ) := toLex (((ofLex s.1).1 - 1) / 2, 1)
    have hyP : inP yL := ⟨by dsimp [yL]; linarith, Or.inr (by dsimp [yL]; linarith)⟩
    have hzP : inP zL := ⟨by dsimp [zL]; linarith, Or.inl (by dsimp [zL]; norm_num)⟩
    refine ⟨⟨yL, Or.inr (Or.inr hyP)⟩, ⟨zL, Or.inr (Or.inr hzP)⟩, hyP, hzP, ?_⟩
    apply Subtype.ext
    apply ofLex.injective
    apply Prod.ext
    · simp [yL, zL]; ring
    · simp [yL, zL]

/-- Our base domain `R = ℚ[S]`. -/
abbrev R : Type := AddMonoidAlgebra ℚ S

instance : IsDomain R := by
  have : UniqueSums S := inferInstance
  infer_instance

lemma coeff_finset_sum {ι : Type*} (t : Finset ι) (f : ι → R) :
    (∑ i ∈ t, f i).coeff = ∑ i ∈ t, (f i).coeff := by
  induction t using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    rfl

lemma eq_sum_single (r : R) :
    r = ∑ s ∈ r.coeff.support, AddMonoidAlgebra.single s (r.coeff s) := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  change r.coeff = (∑ s ∈ r.coeff.support, AddMonoidAlgebra.single s (r.coeff s)).coeff
  rw [coeff_finset_sum]
  simp only [AddMonoidAlgebra.coeff_single]
  exact (Finsupp.sum_single r.coeff).symm

/-- Monoid homomorphism `Multiplicative S →* DualNumber ℚ` sending `0 ↦ 1`, `e10 ↦ ε`, `P ↦ 0`. -/
noncomputable def monHom : Multiplicative S →* DualNumber ℚ where
  toFun s :=
    letI := Classical.decEq S
    if Multiplicative.toAdd s = 0 then 1
    else if Multiplicative.toAdd s = e10 then DualNumber.eps
    else 0
  map_one' := by
    simp
  map_mul' a b := by
    let _ := Classical.decEq S
    change (if Multiplicative.toAdd a + Multiplicative.toAdd b = 0 then (1 : DualNumber ℚ)
      else if Multiplicative.toAdd a + Multiplicative.toAdd b = e10 then DualNumber.eps else 0) =
      (if Multiplicative.toAdd a = 0 then 1
        else if Multiplicative.toAdd a = e10 then DualNumber.eps else 0) *
      (if Multiplicative.toAdd b = 0 then 1
        else if Multiplicative.toAdd b = e10 then DualNumber.eps else 0)
    set u : S := Multiplicative.toAdd a
    set v : S := Multiplicative.toAdd b
    by_cases hu : u = 0
    · rw [hu]; simp
    · by_cases hv : v = 0
      · rw [hv]; simp
      · have huvP : inP (u + v).1 :=
          inP_add_of_ne_zero u.2 v.2 (fun h => hu (Subtype.ext h)) (fun h => hv (Subtype.ext h))
        have huv0 : u + v ≠ 0 := by
          intro h; rw [h] at huvP; exact not_inP_zero huvP
        have huv1 : u + v ≠ e10 := by
          intro h; rw [h] at huvP; exact not_inP_e10 huvP
        rw [if_neg huv0, if_neg huv1, if_neg hu, if_neg hv]
        by_cases hu1 : u = e10 <;> by_cases hv1 : v = e10
        · simp [hu1, hv1, DualNumber.eps_mul_eps]
        · simp [hu1, hv1]
        · simp [hu1, hv1]
        · simp [hu1, hv1]

/-- Algebra homomorphism `φ : ℚ[S] →ₐ[ℚ] DualNumber ℚ`. -/
noncomputable def φ : R →ₐ[ℚ] DualNumber ℚ :=
  AddMonoidAlgebra.lift ℚ (DualNumber ℚ) S monHom

lemma φ_single_zero (c : ℚ) : φ (AddMonoidAlgebra.single 0 c) = TrivSqZeroExt.inl c := by
  simp only [φ, AddMonoidAlgebra.lift_single]
  have hmon : monHom (Multiplicative.ofAdd (0 : S)) = 1 := by
    simp [monHom]
  rw [hmon]
  ext <;> simp

lemma φ_single_e10 (c : ℚ) : φ (AddMonoidAlgebra.single e10 c) = TrivSqZeroExt.inr c := by
  rw [φ, AddMonoidAlgebra.lift_single]
  have hmon : monHom (Multiplicative.ofAdd e10) = DualNumber.eps := by
    simp [monHom, e10_ne_zero]
  rw [hmon]
  ext
  · simp [DualNumber.fst_eps]
  · simp [DualNumber.snd_eps]

lemma φ_single_inP {s : S} (hs : inP s.1) (c : ℚ) : φ (AddMonoidAlgebra.single s c) = 0 := by
  have h0 : s ≠ 0 := by
    intro h; rw [h] at hs; exact not_inP_zero hs
  have h1 : s ≠ e10 := by
    intro h; rw [h] at hs; exact not_inP_e10 hs
  simp [φ, AddMonoidAlgebra.lift_single, monHom, h0, h1]

lemma φ_apply (r : R) :
    φ r = TrivSqZeroExt.inl (r.coeff 0) + TrivSqZeroExt.inr (r.coeff e10) := by
  conv_lhs => rw [eq_sum_single r]
  rw [map_sum]
  have hterm : ∀ s ∈ r.coeff.support,
      φ (AddMonoidAlgebra.single s (r.coeff s)) =
        (if s = 0 then TrivSqZeroExt.inl (r.coeff 0) else 0) +
        (if s = e10 then TrivSqZeroExt.inr (r.coeff e10) else 0) := by
    intro s _
    by_cases h0 : s = 0
    · subst h0
      simp [φ_single_zero, e10_ne_zero.symm]
    · by_cases h1 : s = e10
      · subst h1
        simp [φ_single_e10, e10_ne_zero]
      · have hsP := inP_of_ne_zero_of_ne_e10 h0 h1
        simp [φ_single_inP hsP, h0, h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases h0 : (0 : S) ∈ r.coeff.support
    · simp [h0]
    · simp [Finsupp.notMem_support_iff.mp h0]
  · by_cases h1 : e10 ∈ r.coeff.support
    · simp [h1]
    · simp [Finsupp.notMem_support_iff.mp h1]

lemma φ_surjective : Function.Surjective φ := by
  intro x
  refine ⟨AddMonoidAlgebra.single 0 x.fst + AddMonoidAlgebra.single e10 x.snd, ?_⟩
  rw [map_add, φ_single_zero, φ_single_e10]
  ext <;> simp

/-- Augmentation homomorphism `ε₀ : ℚ[S] →ₐ[ℚ] ℚ`. -/
noncomputable def ε₀ : R →ₐ[ℚ] ℚ :=
  (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp φ

lemma ε₀_apply (r : R) : ε₀ r = r.coeff 0 := by
  simp [ε₀, φ_apply]

lemma ε₀_surjective : Function.Surjective ε₀ := by
  intro q
  refine ⟨AddMonoidAlgebra.single 0 q, ?_⟩
  simp [ε₀_apply, AddMonoidAlgebra.coeff_single]

/-- The maximal ideal `M = ker ε₀` of `R`. -/
noncomputable def M : Ideal R := RingHom.ker ε₀.toRingHom

instance M_isMaximal : M.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ε₀.toRingHom ε₀_surjective

instance M_isPrime : M.IsPrime := M_isMaximal.isPrime

lemma ker_φ_le_M : RingHom.ker φ.toRingHom ≤ M := by
  intro r hr
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr
  show ε₀ r = 0
  simp [ε₀, hr]

lemma M_pow_two_le_ker_φ : M ^ 2 ≤ RingHom.ker φ.toRingHom := by
  rw [sq, Ideal.mul_le]
  intro x hx y hy
  have hx0 : (φ x).fst = 0 := by
    change ε₀ x = 0
    exact hx
  have hy0 : (φ y).fst = 0 := by
    change ε₀ y = 0
    exact hy
  show φ (x * y) = 0
  rw [map_mul]
  ext
  · simp [hx0]
  · simp [hx0, hy0]

lemma ker_φ_le_ker_φ_sq : RingHom.ker φ.toRingHom ≤ RingHom.ker φ.toRingHom ^ 2 := by
  intro r hr
  have hr0 : r.coeff 0 = 0 := by
    have := congrArg TrivSqZeroExt.fst (show φ r = 0 from hr)
    simpa [φ_apply] using this
  have hr1 : r.coeff e10 = 0 := by
    have := congrArg TrivSqZeroExt.snd (show φ r = 0 from hr)
    simpa [φ_apply] using this
  rw [eq_sum_single r]
  refine Ideal.sum_mem _ fun s hs => ?_
  have hs0 : s ≠ 0 := by
    intro h; subst h; exact Finsupp.mem_support_iff.mp hs hr0
  have hs1 : s ≠ e10 := by
    intro h; subst h; exact Finsupp.mem_support_iff.mp hs hr1
  obtain ⟨y, z, hyP, hzP, hyz⟩ := inP_split (inP_of_ne_zero_of_ne_e10 hs0 hs1)
  have hmul : AddMonoidAlgebra.single s (r.coeff s) =
      AddMonoidAlgebra.single y (r.coeff s) * AddMonoidAlgebra.single z 1 := by
    rw [AddMonoidAlgebra.single_mul_single, hyz, mul_one]
  rw [hmul, sq]
  exact Ideal.mul_mem_mul (φ_single_inP hyP (r.coeff s)) (φ_single_inP hzP 1)

lemma M_pow_two_eq_ker_φ : M ^ 2 = RingHom.ker φ.toRingHom :=
  le_antisymm M_pow_two_le_ker_φ
    (ker_φ_le_ker_φ_sq.trans (Ideal.pow_right_mono ker_φ_le_M 2))

lemma M_pow_eq_M_pow_two {n : ℕ} (hn : 2 ≤ n) : M ^ n = M ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [pow_succ, ih]
    refine le_antisymm Ideal.mul_le_left ?_
    calc M ^ 2 = RingHom.ker φ.toRingHom := M_pow_two_eq_ker_φ
      _ ≤ RingHom.ker φ.toRingHom ^ 2 := ker_φ_le_ker_φ_sq
      _ = RingHom.ker φ.toRingHom * RingHom.ker φ.toRingHom := sq _
      _ ≤ M ^ 2 * M :=
        Ideal.mul_mono (le_of_eq M_pow_two_eq_ker_φ.symm) ker_φ_le_M

/-- Our counterexample local domain `A = R_M`. -/
abbrev A : Type := Localization.AtPrime M

/-- The maximal ideal of `A`. -/
noncomputable abbrev m : Ideal A := IsLocalRing.maximalIdeal A

lemma m_eq_map_M : m = Ideal.map (algebraMap R A) M :=
  (Localization.AtPrime.map_eq_maximalIdeal (I := M)).symm

lemma m_pow_eq_m_pow_two {n : ℕ} (hn : 2 ≤ n) : m ^ n = m ^ 2 := by
  rw [m_eq_map_M, ← Ideal.map_pow, ← Ideal.map_pow, M_pow_eq_M_pow_two hn]

lemma isUnit_dualNumber_of_fst_ne_zero {x : DualNumber ℚ} (hx : x.fst ≠ 0) : IsUnit x := by
  refine isUnit_iff_exists_inv.mpr
    ⟨TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ * x.fst⁻¹ * x.snd)), ?_⟩
  ext
  · simp [hx]
  · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_one, op_smul_eq_smul, smul_eq_mul]
    field_simp [hx]
    ring

/-- The lifted ring homomorphism `ψ : A →+* DualNumber ℚ`. -/
noncomputable def ψ : A →+* DualNumber ℚ :=
  IsLocalization.lift (M := M.primeCompl) (g := φ.toRingHom) fun y =>
    isUnit_dualNumber_of_fst_ne_zero (by
      change ε₀ y.1 ≠ 0
      exact y.2)

lemma ψ_algebraMap (r : R) : ψ (algebraMap R A r) = φ r :=
  IsLocalization.lift_eq _ r

lemma ψ_surjective : Function.Surjective ψ := by
  intro x
  obtain ⟨r, hr⟩ := φ_surjective x
  exact ⟨algebraMap R A r, by rw [ψ_algebraMap, hr]⟩

lemma ker_ψ_eq_m_pow_two : RingHom.ker ψ = m ^ 2 := by
  apply le_antisymm
  · intro a ha
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl a
    have hmul : ψ (IsLocalization.mk' A r s) = 0 := ha
    have h0 : φ r = 0 := by
      have h1 : ψ (algebraMap R A r) =
          ψ (IsLocalization.mk' A r s) * ψ (algebraMap R A s.1) := by
        rw [← map_mul, IsLocalization.mk'_spec]
      rw [ψ_algebraMap, hmul, zero_mul] at h1
      exact h1
    have hrM2 : r ∈ M ^ 2 := by
      rw [M_pow_two_eq_ker_φ]
      exact h0
    have ha_eq : IsLocalization.mk' A r s =
        algebraMap R A r * IsLocalization.mk' A 1 s := by
      rw [← IsLocalization.mk'_one (M := M.primeCompl) A r, ← IsLocalization.mk'_mul,
        mul_one, one_mul]
    dsimp only
    rw [ha_eq, m_eq_map_M, ← Ideal.map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hrM2)
  · rw [m_eq_map_M, ← Ideal.map_pow, M_pow_two_eq_ker_φ, Ideal.map_le_iff_le_comap]
    intro r hr
    show ψ (algebraMap R A r) = 0
    rw [ψ_algebraMap]
    exact hr

/-- Ring equivalence `A ⧸ m^2 ≃+* DualNumber ℚ`. -/
noncomputable def quotEquivDual : A ⧸ m ^ 2 ≃+* DualNumber ℚ :=
  (Ideal.quotientEquivAlgOfEq ℤ ker_ψ_eq_m_pow_two.symm).toRingEquiv.trans
    (RingHom.quotientKerEquivOfSurjective ψ_surjective)

/-- Ring equivalence `AdicCompletion m A ≃+* A ⧸ m^2`. -/
noncomputable def completionEquivQuot : AdicCompletion m A ≃+* A ⧸ m ^ 2 :=
  RingEquiv.ofBijective (AdicCompletion.evalₐ m 2).toRingHom <| by
    refine ⟨?_, AdicCompletion.surjective_evalₐ m 2⟩
    intro x y hxy
    have hval2 : x.val 2 = y.val 2 := by
      have h2 : (m ^ 2 • ⊤ : Ideal A) = m ^ 2 := by ext a; simp
      exact (Ideal.quotientEquivAlgOfEq A h2).injective hxy
    apply AdicCompletion.ext
    intro n
    by_cases hn : n ≤ 2
    · rw [← x.property hn, ← y.property hn, hval2]
    · have h2n : 2 ≤ n := by omega
      have htr : AdicCompletion.transitionMap m A h2n (x.val n) =
          AdicCompletion.transitionMap m A h2n (y.val n) := by
        rw [x.property h2n, y.property h2n, hval2]
      have heq : (m ^ n • ⊤ : Ideal A) = (m ^ 2 • ⊤ : Ideal A) := by
        rw [m_pow_eq_m_pow_two h2n]
      have hfactor : ∀ z : A ⧸ (m ^ n • ⊤ : Ideal A),
          AdicCompletion.transitionMap m A h2n z =
            Ideal.Quotient.factor (le_of_eq heq) z := fun _ => rfl
      rw [hfactor, hfactor] at htr
      have hinj : Function.Injective (Ideal.Quotient.factor (le_of_eq heq)) := by
        intro u v huv
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at huv
        rw [Ideal.Quotient.eq, heq]
        exact huv
      exact hinj htr

/-- Ring equivalence `AdicCompletion m A ≃+* DualNumber ℚ`. -/
noncomputable def completionEquivDual : AdicCompletion m A ≃+* DualNumber ℚ :=
  completionEquivQuot.trans quotEquivDual

/-- Linear equivalence `DualNumber ℚ ≃ₗ[ℚ] ℚ × ℚ`. -/
def dualLinearEquiv : DualNumber ℚ ≃ₗ[ℚ] ℚ × ℚ where
  toFun x := (x.fst, x.snd)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  left_inv x := by ext <;> simp
  right_inv p := by ext <;> simp

lemma isNoetherianRing_dualNumber : IsNoetherianRing (DualNumber ℚ) := by
  have : Module.Finite ℚ (DualNumber ℚ) := Module.Finite.equiv dualLinearEquiv.symm
  exact isNoetherian_of_tower ℚ inferInstance

lemma isNoetherianRing_completion : IsNoetherianRing (AdicCompletion m A) :=
  isNoetherianRing_of_ringEquiv (DualNumber ℚ) completionEquivDual.symm

lemma primeSpectrum_dualNumber_subsingleton : Subsingleton (PrimeSpectrum (DualNumber ℚ)) := by
  constructor
  intro P Q
  ext x
  have hmem : ∀ (P : PrimeSpectrum (DualNumber ℚ)) (z : DualNumber ℚ),
      z ∈ P.asIdeal ↔ z.fst = 0 := by
    intro P z
    constructor
    · intro hz
      by_contra hne
      exact P.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem P.asIdeal hz (isUnit_dualNumber_of_fst_ne_zero hne))
    · intro hz
      have hsq : z * z = 0 := by
        ext <;> simp [hz]
      exact P.isPrime.mem_of_pow_mem 2 (by rw [sq, hsq]; exact P.asIdeal.zero_mem)
  rw [hmem P x, hmem Q x]

lemma ringKrullDim_dualNumber : ringKrullDim (DualNumber ℚ) = 0 := by
  have : Subsingleton (PrimeSpectrum (DualNumber ℚ)) := primeSpectrum_dualNumber_subsingleton
  have : Nonempty (PrimeSpectrum (DualNumber ℚ)) :=
    ⟨⟨RingHom.ker (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom, RingHom.ker_isPrime _⟩⟩
  let _ : Unique (PrimeSpectrum (DualNumber ℚ)) := uniqueOfSubsingleton (Classical.arbitrary _)
  exact Order.krullDim_eq_zero_of_unique

lemma ringKrullDim_completion : ringKrullDim (AdicCompletion m A) = 0 := by
  rw [ringKrullDim_eq_of_ringEquiv completionEquivDual, ringKrullDim_dualNumber]

lemma eq_ringChar : ringChar A = ringChar (IsLocalRing.ResidueField A) := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ A).injective
  let _ : Algebra ℚ (IsLocalRing.ResidueField A) :=
    ((Ideal.Quotient.mk m).comp (algebraMap ℚ A)).toAlgebra
  have : CharZero (IsLocalRing.ResidueField A) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (IsLocalRing.ResidueField A)).injective
  rw [ringChar.eq_zero, ringChar.eq_zero]

lemma m_pow_two_ne_m : m ^ 2 ≠ m := by
  intro heq
  let x : A := algebraMap R A (AddMonoidAlgebra.single e10 1)
  have hx_m : x ∈ m := by
    rw [m_eq_map_M]
    refine Ideal.mem_map_of_mem _ ?_
    show ε₀ (AddMonoidAlgebra.single e10 1) = 0
    simp [ε₀_apply, AddMonoidAlgebra.coeff_single, e10_ne_zero]
  have hx_m2 : x ∈ m ^ 2 := heq.symm ▸ hx_m
  rw [← ker_ψ_eq_m_pow_two] at hx_m2
  have h0 : ψ x = 0 := hx_m2
  rw [ψ_algebraMap, φ_single_e10] at h0
  have h1 := congrArg TrivSqZeroExt.snd h0
  simp at h1

lemma one_le_ringKrullDim_A : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by
  let p0 : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
  let p1 : PrimeSpectrum A := ⟨m, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
  have hlt : p0 < p1 := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    have hmbot : m = ⊥ := congrArg PrimeSpectrum.asIdeal heq.symm
    have : m ^ 2 = m := by rw [hmbot, sq, Ideal.mul_bot]
    exact m_pow_two_ne_m this
  exact Order.one_le_krullDim_iff.mpr ⟨p0, p1, hlt⟩

end MO472801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472801.main) := by
  intro hmain
  have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion MO472801.m MO472801.A) :=
    hmain MO472801.A inferInstance MO472801.eq_ringChar MO472801.isNoetherianRing_completion
      MO472801.one_le_ringKrullDim_A MO472801.m_pow_two_ne_m
  rw [MO472801.ringKrullDim_completion] at h1
  exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h1
