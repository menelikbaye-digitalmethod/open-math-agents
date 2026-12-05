import OMAStatements.S_mo_448819
import Mathlib

namespace MO448819Disproof

open Polynomial DirectSum

/-! ### Part 1: Krull dimension of a finite product of commutative rings -/

private lemma ringKrullDim_prod (A B : Type*) [CommRing A] [CommRing B] :
    ringKrullDim (A × B) = max (ringKrullDim A) (ringKrullDim B) := by
  refine le_antisymm ?_ ?_
  · unfold ringKrullDim Order.krullDim
    refine iSup_le fun l => ?_
    have h01 : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) ∈ (l 0).asIdeal := by
      have : ((1 : A), (0 : B)) * ((0 : A), (1 : B)) = 0 := by ext <;> simp
      rw [this]
      exact (l 0).asIdeal.zero_mem
    rcases (l 0).isPrime.mem_or_mem h01 with h10 | h01'
    · have h10_all : ∀ i : Fin (l.length + 1), ((1 : A), (0 : B)) ∈ (l i).asIdeal := fun i =>
        l.strictMono.monotone (Fin.zero_le i) h10
      let mkB : Fin (l.length + 1) → PrimeSpectrum B := fun i =>
        { asIdeal :=
            { carrier := {b : B | ((0 : A), b) ∈ (l i).asIdeal}
              add_mem' := fun {b₁ b₂} h₁ h₂ => by
                have := (l i).asIdeal.add_mem h₁ h₂
                simpa using this
              zero_mem' := (l i).asIdeal.zero_mem
              smul_mem' := fun c {b} hb => by
                have := (l i).asIdeal.mul_mem_left ((0 : A), c) hb
                simpa [smul_eq_mul] using this }
          isPrime :=
            { ne_top' := by
                intro htop
                have h01_mem : ((0 : A), (1 : B)) ∈ (l i).asIdeal := by
                  have h1 : (1 : B) ∈ (⊤ : Ideal B) := Submodule.mem_top
                  rw [← htop] at h1
                  exact h1
                have h11 : ((1 : A), (1 : B)) ∈ (l i).asIdeal := by
                  have := (l i).asIdeal.add_mem (h10_all i) h01_mem
                  simpa using this
                exact (l i).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
              mem_or_mem' := fun {b₁ b₂} hb => by
                have hmul : ((0 : A), b₁) * ((0 : A), b₂) ∈ (l i).asIdeal := by
                  simpa using hb
                exact (l i).isPrime.mem_or_mem hmul } }
      have hstrict : StrictMono mkB := by
        intro i j hij
        refine lt_of_le_of_ne (fun b hb => (l.strictMono hij).le hb) ?_
        intro heq
        have hle : (l j).asIdeal ≤ (l i).asIdeal := by
          intro x hx
          have ha0 : (x.1, (0 : B)) ∈ (l j).asIdeal := by
            have := (l j).asIdeal.mul_mem_left (x.1, (0 : B)) (h10_all j)
            simpa using this
          have h0b : ((0 : A), x.2) ∈ (l j).asIdeal := by
            have hsub : ((0 : A), x.2) = x - (x.1, (0 : B)) := by ext <;> simp
            rw [hsub]
            exact (l j).asIdeal.sub_mem hx ha0
          have h0b_i : ((0 : A), x.2) ∈ (l i).asIdeal := by
            have hmem : x.2 ∈ (mkB j).asIdeal := h0b
            rw [← heq] at hmem
            exact hmem
          have ha0_i : (x.1, (0 : B)) ∈ (l i).asIdeal := by
            have := (l i).asIdeal.mul_mem_left (x.1, (0 : B)) (h10_all i)
            simpa using this
          have hadd : x = (x.1, (0 : B)) + ((0 : A), x.2) := by ext <;> simp
          rw [hadd]
          exact (l i).asIdeal.add_mem ha0_i h0b_i
        exact not_le_of_gt (l.strictMono hij) hle
      let lB : LTSeries (PrimeSpectrum B) :=
        ⟨l.length, mkB, fun i => hstrict i.castSucc_lt_succ⟩
      exact le_trans (le_iSup (fun s : LTSeries (PrimeSpectrum B) => (s.length : WithBot ℕ∞)) lB)
        (le_max_right _ _)
    · have h01_all : ∀ i : Fin (l.length + 1), ((0 : A), (1 : B)) ∈ (l i).asIdeal := fun i =>
        l.strictMono.monotone (Fin.zero_le i) h01'
      let mkA : Fin (l.length + 1) → PrimeSpectrum A := fun i =>
        { asIdeal :=
            { carrier := {a : A | (a, (0 : B)) ∈ (l i).asIdeal}
              add_mem' := fun {a₁ a₂} h₁ h₂ => by
                have := (l i).asIdeal.add_mem h₁ h₂
                simpa using this
              zero_mem' := (l i).asIdeal.zero_mem
              smul_mem' := fun c {a} ha => by
                have := (l i).asIdeal.mul_mem_left (c, (0 : B)) ha
                simpa [smul_eq_mul] using this }
          isPrime :=
            { ne_top' := by
                intro htop
                have h10_mem : ((1 : A), (0 : B)) ∈ (l i).asIdeal := by
                  have h1 : (1 : A) ∈ (⊤ : Ideal A) := Submodule.mem_top
                  rw [← htop] at h1
                  exact h1
                have h11 : ((1 : A), (1 : B)) ∈ (l i).asIdeal := by
                  have := (l i).asIdeal.add_mem h10_mem (h01_all i)
                  simpa using this
                exact (l i).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h11 isUnit_one)
              mem_or_mem' := fun {a₁ a₂} ha => by
                have hmul : (a₁, (0 : B)) * (a₂, (0 : B)) ∈ (l i).asIdeal := by
                  simpa using ha
                exact (l i).isPrime.mem_or_mem hmul } }
      have hstrict : StrictMono mkA := by
        intro i j hij
        refine lt_of_le_of_ne (fun a ha => (l.strictMono hij).le ha) ?_
        intro heq
        have hle : (l j).asIdeal ≤ (l i).asIdeal := by
          intro x hx
          have h0b : ((0 : A), x.2) ∈ (l j).asIdeal := by
            have := (l j).asIdeal.mul_mem_left ((0 : A), x.2) (h01_all j)
            simpa using this
          have ha0 : (x.1, (0 : B)) ∈ (l j).asIdeal := by
            have hsub : (x.1, (0 : B)) = x - ((0 : A), x.2) := by ext <;> simp
            rw [hsub]
            exact (l j).asIdeal.sub_mem hx h0b
          have ha0_i : (x.1, (0 : B)) ∈ (l i).asIdeal := by
            have hmem : x.1 ∈ (mkA j).asIdeal := ha0
            rw [← heq] at hmem
            exact hmem
          have h0b_i : ((0 : A), x.2) ∈ (l i).asIdeal := by
            have := (l i).asIdeal.mul_mem_left ((0 : A), x.2) (h01_all i)
            simpa using this
          have hadd : x = (x.1, (0 : B)) + ((0 : A), x.2) := by ext <;> simp
          rw [hadd]
          exact (l i).asIdeal.add_mem ha0_i h0b_i
        exact not_le_of_gt (l.strictMono hij) hle
      let lA : LTSeries (PrimeSpectrum A) :=
        ⟨l.length, mkA, fun i => hstrict i.castSucc_lt_succ⟩
      exact le_trans (le_iSup (fun s : LTSeries (PrimeSpectrum A) => (s.length : WithBot ℕ∞)) lA)
        (le_max_left _ _)
  · exact max_le
      (ringKrullDim_le_of_surjective (RingHom.fst A B) Prod.fst_surjective)
      (ringKrullDim_le_of_surjective (RingHom.snd A B) Prod.snd_surjective)

/-! ### Part 2: The counterexample ring `R = ℚ[X] × ℚ[T]` and its positive grading -/

private abbrev R : Type := Polynomial ℚ × Polynomial ℚ

private def A0 : AddSubgroup R where
  carrier := {x : R | x.2 = Polynomial.C (x.2.coeff 0)}
  add_mem' {x y} hx hy := by
    change (x.2 + y.2) = Polynomial.C ((x.2 + y.2).coeff 0)
    rw [Polynomial.coeff_add, map_add]
    exact congrArg₂ (· + ·) hx hy
  zero_mem' := by
    change (0 : Polynomial ℚ) = Polynomial.C ((0 : Polynomial ℚ).coeff 0)
    simp
  neg_mem' {x} hx := by
    change -x.2 = Polynomial.C ((-x.2).coeff 0)
    rw [Polynomial.coeff_neg, map_neg]
    exact congrArg Neg.neg hx

private def Apos (n : ℕ) : AddSubgroup R where
  carrier := {x : R | x.1 = 0 ∧ x.2 = Polynomial.monomial (n + 1) (x.2.coeff (n + 1))}
  add_mem' {x y} hx hy := by
    refine ⟨by simp [hx.1, hy.1], ?_⟩
    change x.2 + y.2 = Polynomial.monomial (n + 1) ((x.2 + y.2).coeff (n + 1))
    rw [Polynomial.coeff_add, map_add]
    exact congrArg₂ (· + ·) hx.2 hy.2
  zero_mem' := ⟨rfl, by simp⟩
  neg_mem' {x} hx := by
    refine ⟨by simp [hx.1], ?_⟩
    change -x.2 = Polynomial.monomial (n + 1) ((-x.2).coeff (n + 1))
    rw [Polynomial.coeff_neg, map_neg]
    exact congrArg Neg.neg hx.2

private def 𝒜 : ℕ → AddSubgroup R
  | 0 => A0
  | n + 1 => Apos n

private instance instGradedMonoid : SetLike.GradedMonoid 𝒜 where
  one_mem := by
    change (1 : Polynomial ℚ) = Polynomial.C ((1 : Polynomial ℚ).coeff 0)
    simp
  mul_mem i j x y hx hy := by
    cases i with
    | zero =>
      cases j with
      | zero =>
        change x.2 = Polynomial.C (x.2.coeff 0) at hx
        change y.2 = Polynomial.C (y.2.coeff 0) at hy
        change x.2 * y.2 = Polynomial.C ((x.2 * y.2).coeff 0)
        rw [hx, hy, ← map_mul, Polynomial.coeff_C_zero]
      | succ m =>
        rw [zero_add]
        change x.2 = Polynomial.C (x.2.coeff 0) at hx
        change y.1 = 0 ∧ y.2 = Polynomial.monomial (m + 1) (y.2.coeff (m + 1)) at hy
        change x.1 * y.1 = 0 ∧
          x.2 * y.2 = Polynomial.monomial (m + 1) ((x.2 * y.2).coeff (m + 1))
        refine ⟨by simp [hy.1], ?_⟩
        rw [hx, hy.2, Polynomial.C_mul_monomial, Polynomial.coeff_monomial_same]
    | succ n =>
      cases j with
      | zero =>
        rw [add_zero]
        change x.1 = 0 ∧ x.2 = Polynomial.monomial (n + 1) (x.2.coeff (n + 1)) at hx
        change y.2 = Polynomial.C (y.2.coeff 0) at hy
        change x.1 * y.1 = 0 ∧
          x.2 * y.2 = Polynomial.monomial (n + 1) ((x.2 * y.2).coeff (n + 1))
        refine ⟨by simp [hx.1], ?_⟩
        rw [hx.2, hy, mul_comm, Polynomial.C_mul_monomial, Polynomial.coeff_monomial_same]
      | succ m =>
        change x.1 = 0 ∧ x.2 = Polynomial.monomial (n + 1) (x.2.coeff (n + 1)) at hx
        change y.1 = 0 ∧ y.2 = Polynomial.monomial (m + 1) (y.2.coeff (m + 1)) at hy
        have hidx : n + 1 + (m + 1) = (n + 1 + m) + 1 := by omega
        change x.1 * y.1 = 0 ∧
          x.2 * y.2 = Polynomial.monomial (n + 1 + m + 1) ((x.2 * y.2).coeff (n + 1 + m + 1))
        refine ⟨by simp [hx.1], ?_⟩
        rw [hx.2, hy.2, Polynomial.monomial_mul_monomial, hidx, Polynomial.coeff_monomial_same]

private noncomputable def gradeTerm (x : R) : ∀ i : ℕ, 𝒜 i
  | 0 => ⟨(x.1, Polynomial.C (x.2.coeff 0)), by
      change Polynomial.C (x.2.coeff 0) = Polynomial.C ((Polynomial.C (x.2.coeff 0)).coeff 0)
      simp⟩
  | n + 1 => ⟨(0, Polynomial.monomial (n + 1) (x.2.coeff (n + 1))), by
      refine ⟨rfl, ?_⟩
      simp⟩

private lemma gradeTerm_add (x y : R) (i : ℕ) :
    gradeTerm (x + y) i = gradeTerm x i + gradeTerm y i := by
  cases i with
  | zero =>
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change Polynomial.C ((x.2 + y.2).coeff 0) =
        Polynomial.C (x.2.coeff 0) + Polynomial.C (y.2.coeff 0)
      rw [Polynomial.coeff_add, map_add]
  | succ n =>
    apply Subtype.ext
    apply Prod.ext
    · simp [gradeTerm]
    · change Polynomial.monomial (n + 1) ((x.2 + y.2).coeff (n + 1)) =
        Polynomial.monomial (n + 1) (x.2.coeff (n + 1)) +
        Polynomial.monomial (n + 1) (y.2.coeff (n + 1))
      rw [Polynomial.coeff_add, map_add]

private lemma gradeTerm_zero (i : ℕ) : gradeTerm 0 i = 0 := by
  cases i <;> apply Subtype.ext <;> apply Prod.ext <;> simp [gradeTerm]

private noncomputable def decomposeFun (x : R) : ⨁ i, 𝒜 i :=
  ∑ k ∈ insert 0 x.2.support, DirectSum.of (fun i => ↥(𝒜 i)) k (gradeTerm x k)

private lemma decomposeFun_apply (x : R) (i : ℕ) : decomposeFun x i = gradeTerm x i := by
  classical
  unfold decomposeFun
  rw [DFinsupp.finsetSum_apply]
  by_cases hi : i ∈ insert 0 x.2.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      exact DirectSum.of_eq_of_ne _ _ _ hki.symm
    · intro h
      exact absurd hi h
  · rw [Finset.sum_eq_zero]
    · cases i with
      | zero => exact absurd (Finset.mem_insert_self 0 _) hi
      | succ n =>
        have hnot : n + 1 ∉ x.2.support := fun h => hi (Finset.mem_insert_of_mem h)
        have hc : x.2.coeff (n + 1) = 0 := Polynomial.notMem_support_iff.mp hnot
        symm
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · simp [gradeTerm, hc]
    · intro k hk
      have hki : k ≠ i := fun h => hi (h ▸ hk)
      exact DirectSum.of_eq_of_ne _ _ _ hki.symm

private lemma gradeTerm_of_mem {j : ℕ} (a : 𝒜 j) (i : ℕ) :
    gradeTerm (a : R) i = (DirectSum.of (fun k => ↥(𝒜 k)) j a) i := by
  classical
  by_cases hij : j = i
  · subst hij
    simp only [DirectSum.of_eq_same]
    cases j with
    | zero =>
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · exact a.2.symm
    | succ n =>
      apply Subtype.ext
      apply Prod.ext
      · exact a.2.1.symm
      · exact a.2.2.symm
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
    cases j with
    | zero =>
      cases i with
      | zero => exact absurd rfl hij
      | succ n =>
        have ha : (a : R).2 = Polynomial.C ((a : R).2.coeff 0) := a.2
        have hc : (a : R).2.coeff (n + 1) = 0 := by
          rw [ha, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · simp [gradeTerm, hc]
    | succ m =>
      have ha : (a : R).1 = 0 ∧
          (a : R).2 = Polynomial.monomial (m + 1) ((a : R).2.coeff (m + 1)) := a.2
      cases i with
      | zero =>
        have hc : (a : R).2.coeff 0 = 0 := by
          rw [ha.2, Polynomial.coeff_monomial, if_neg (Nat.succ_ne_zero m)]
        apply Subtype.ext
        apply Prod.ext
        · exact ha.1
        · simp [gradeTerm, hc]
      | succ n =>
        have hc : (a : R).2.coeff (n + 1) = 0 := by
          rw [ha.2, Polynomial.coeff_monomial, if_neg hij]
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · simp [gradeTerm, hc]

private noncomputable instance instGradedRing : GradedRing 𝒜 where
  toGradedMonoid := instGradedMonoid
  decompose' := decomposeFun
  left_inv x := by
    classical
    unfold decomposeFun
    rw [map_sum]
    apply Prod.ext
    · rw [Prod.fst_sum]
      rw [Finset.sum_eq_single 0]
      · simp [gradeTerm]
      · intro k _ hk
        cases k with
        | zero => exact absurd rfl hk
        | succ n => simp [gradeTerm]
      · intro h
        exact absurd (Finset.mem_insert_self 0 _) h
    · rw [Prod.snd_sum]
      ext m
      rw [Polynomial.finsetSum_coeff]
      by_cases hm : m ∈ insert 0 x.2.support
      · rw [Finset.sum_eq_single m]
        · cases m <;> simp [gradeTerm]
        · intro k _ hkm
          cases k with
          | zero =>
            simp [gradeTerm, Polynomial.coeff_C_of_ne_zero hkm.symm]
          | succ n =>
            simp [gradeTerm, Polynomial.coeff_monomial, hkm]
        · intro h
          exact absurd hm h
      · rw [Finset.sum_eq_zero]
        · cases m with
          | zero => exact absurd (Finset.mem_insert_self 0 _) hm
          | succ n =>
            have hnot : n + 1 ∉ x.2.support := fun h => hm (Finset.mem_insert_of_mem h)
            exact (Polynomial.notMem_support_iff.mp hnot).symm
        · intro k hk
          have hkm : k ≠ m := fun h => hm (h ▸ hk)
          cases k with
          | zero =>
            simp [gradeTerm, Polynomial.coeff_C_of_ne_zero hkm.symm]
          | succ n =>
            simp [gradeTerm, Polynomial.coeff_monomial, hkm]
  right_inv y := by
    refine DirectSum.induction_on y ?_ ?_ ?_
    · apply DFinsupp.ext
      intro i
      rw [map_zero, decomposeFun_apply, gradeTerm_zero]
      rfl
    · intro j a
      apply DFinsupp.ext
      intro i
      rw [DirectSum.coeAddMonoidHom_of, decomposeFun_apply, gradeTerm_of_mem]
    · intro y₁ y₂ hy₁ hy₂
      apply DFinsupp.ext
      intro i
      rw [map_add, decomposeFun_apply, gradeTerm_add, DFinsupp.add_apply]
      rw [← decomposeFun_apply (DirectSum.coeAddMonoidHom 𝒜 y₁) i,
          ← decomposeFun_apply (DirectSum.coeAddMonoidHom 𝒜 y₂) i, hy₁, hy₂]

private lemma nontrivial_pos_grading : ∃ i > 0, ∃ x ∈ 𝒜 i, x ≠ 0 := by
  refine ⟨1, Nat.one_pos, ((0 : Polynomial ℚ), Polynomial.X), ?_, ?_⟩
  · change (0 : Polynomial ℚ) = 0 ∧
      Polynomial.X = Polynomial.monomial 1 ((Polynomial.X : Polynomial ℚ).coeff 1)
    refine ⟨rfl, ?_⟩
    ext n
    simp [Polynomial.coeff_X, Polynomial.coeff_monomial]
  · intro h
    have hX : (Polynomial.X : Polynomial ℚ) = 0 := congrArg Prod.snd h
    exact Polynomial.X_ne_zero hX

/-! ### Part 3: Degree-zero subring `R₀ ≃+* ℚ[X] × ℚ` and multiplicative subset `S` -/

private abbrev R0 : Type := ↥(SetLike.GradeZero.subring 𝒜)

private noncomputable def eR0 : R0 ≃+* (Polynomial ℚ × ℚ) where
  toFun x := (x.1.1, x.1.2.coeff 0)
  invFun y := ⟨(y.1, Polynomial.C y.2), by
    change Polynomial.C y.2 = Polynomial.C ((Polynomial.C y.2).coeff 0)
    simp⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact x.2.symm
  right_inv y := by
    apply Prod.ext <;> simp
  map_mul' x y := by
    have hx : x.1.2 = Polynomial.C (x.1.2.coeff 0) := x.2
    have hy : y.1.2 = Polynomial.C (y.1.2.coeff 0) := y.2
    apply Prod.ext
    · rfl
    · change (x.1.2 * y.1.2).coeff 0 = x.1.2.coeff 0 * y.1.2.coeff 0
      have hmul : x.1.2 * y.1.2 = Polynomial.C (x.1.2.coeff 0 * y.1.2.coeff 0) := by
        rw [map_mul, ← hx, ← hy]
      rw [hmul, Polynomial.coeff_C_zero]
  map_add' x y := by
    apply Prod.ext
    · rfl
    · exact Polynomial.coeff_add _ _ 0

private def S : Submonoid R0 where
  carrier := {x : R0 | x.1.1 ≠ 0 ∧ x.1.2 = 1}
  mul_mem' {x y} hx hy := by
    refine ⟨mul_ne_zero hx.1 hy.1, ?_⟩
    change x.1.2 * y.1.2 = 1
    rw [hx.2, hy.2, mul_one]
  one_mem' := ⟨one_ne_zero, rfl⟩

private lemma zero_not_mem_S : (0 : R0) ∉ S := by
  intro h
  exact h.1 rfl

/-! ### Part 4: Identifications of `S⁻¹ R₀` and `S⁻¹ R` via `RatFunc ℚ` -/

private noncomputable def fR0 : R0 →+* (RatFunc ℚ × ℚ) :=
  (RingHom.prod
    ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (RingHom.fst _ _))
    (RingHom.snd _ _)).comp eR0.toRingHom

private lemma isLocalization_R0 :
    @IsLocalization R0 _ S (RatFunc ℚ × ℚ) _ fR0.toAlgebra := by
  let : Algebra R0 (RatFunc ℚ × ℚ) := fR0.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · intro s
    change IsUnit (fR0 s.1)
    have hs1 : s.1.1.1 ≠ 0 := s.2.1
    have hs2 : s.1.1.2 = 1 := s.2.2
    have hcoeff : s.1.1.2.coeff 0 = 1 := by rw [hs2, Polynomial.coeff_one_zero]
    have h1 : IsUnit (algebraMap (Polynomial ℚ) (RatFunc ℚ) s.1.1.1) := by
      refine isUnit_iff_ne_zero.mpr ?_
      intro h0
      exact hs1 (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa using h0))
    have hprod : IsUnit (algebraMap (Polynomial ℚ) (RatFunc ℚ) s.1.1.1, (1 : ℚ)) :=
      isUnit_iff_exists_inv.mpr ⟨((h1.unit⁻¹ : RatFunc ℚ), (1 : ℚ)), by
        ext
        · simpa using h1.mul_val_inv
        · simp⟩
    simpa [fR0, eR0, hcoeff] using hprod
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) z.1
    have hb_ne : (b : Polynomial ℚ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    let x : R0 := eR0.symm (a, z.2)
    let s : S := ⟨eR0.symm ((b : Polynomial ℚ), 1), ⟨hb_ne, by simp [eR0]⟩⟩
    refine ⟨(x, s), ?_⟩
    change z * fR0 s.1 = fR0 x
    ext
    · simpa [fR0, eR0, x, s] using hab
    · simp [fR0, eR0, x, s]
  · intro x y hxy
    have hxy' : fR0 x = fR0 y := hxy
    have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) x.1.1 =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) y.1.1 := congrArg Prod.fst hxy'
    have h2 : x.1.2.coeff 0 = y.1.2.coeff 0 := congrArg Prod.snd hxy'
    have hx1 : x.1.1 = y.1.1 := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) h1
    have hx2 : x.1.2 = y.1.2 := by
      rw [x.2, y.2, h2]
    have heq : x = y := Subtype.ext (Prod.ext hx1 hx2)
    exact ⟨1, by rw [heq]⟩

private noncomputable def fR : R →+* (RatFunc ℚ × Polynomial ℚ) :=
  RingHom.prod
    ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (RingHom.fst _ _))
    (RingHom.snd _ _)

private lemma isLocalization_R :
    @IsLocalization R _ (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom)
      (RatFunc ℚ × Polynomial ℚ) _ fR.toAlgebra := by
  let : Algebra R (RatFunc ℚ × Polynomial ℚ) := fR.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · intro s
    change IsUnit (fR s.1)
    rcases s.2 with ⟨s₀, hs₀, hseq⟩
    have hs1 : s₀.1.1 ≠ 0 := hs₀.1
    have hs2 : s₀.1.2 = 1 := hs₀.2
    have h1 : IsUnit (algebraMap (Polynomial ℚ) (RatFunc ℚ) s₀.1.1) := by
      refine isUnit_iff_ne_zero.mpr ?_
      intro h0
      exact hs1 (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa using h0))
    have hprod : IsUnit (algebraMap (Polynomial ℚ) (RatFunc ℚ) s₀.1.1, (1 : Polynomial ℚ)) :=
      isUnit_iff_exists_inv.mpr ⟨((h1.unit⁻¹ : RatFunc ℚ), (1 : Polynomial ℚ)), by
        ext
        · simpa using h1.mul_val_inv
        · simp⟩
    have hval : fR s.1 = (algebraMap (Polynomial ℚ) (RatFunc ℚ) s₀.1.1, (1 : Polynomial ℚ)) := by
      rw [← hseq]
      change (algebraMap (Polynomial ℚ) (RatFunc ℚ) s₀.1.1, s₀.1.2) = _
      rw [hs2]
    rw [hval]
    exact hprod
  · intro z
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℚ)) z.1
    have hb_ne : (b : Polynomial ℚ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    let x : R := (a, z.2)
    let s₀ : R0 := eR0.symm ((b : Polynomial ℚ), 1)
    have hs₀ : s₀ ∈ S := ⟨hb_ne, by simp [s₀, eR0]⟩
    let s : S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom :=
      ⟨((b : Polynomial ℚ), 1), ⟨s₀, hs₀, by simp [s₀, eR0]⟩⟩
    refine ⟨(x, s), ?_⟩
    change z * fR s.1 = fR x
    ext
    · simpa [fR, x, s] using hab
    · simp [fR, x, s]
  · intro x y hxy
    have hxy' : fR x = fR y := hxy
    have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) x.1 =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) y.1 := congrArg Prod.fst hxy'
    have h2 : x.2 = y.2 := congrArg (Prod.snd : RatFunc ℚ × Polynomial ℚ → Polynomial ℚ) hxy'
    have hx1 : x.1 = y.1 := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) h1
    have heq : x = y := Prod.ext hx1 h2
    exact ⟨1, by rw [heq]⟩

/-! ### Part 5: Explicit Krull dimension computations -/

private lemma dim_rat : ringKrullDim ℚ = 0 :=
  ringKrullDim_eq_zero_of_field ℚ

private lemma dim_ratFunc : ringKrullDim (RatFunc ℚ) = 0 :=
  ringKrullDim_eq_zero_of_field (RatFunc ℚ)

private lemma dim_poly : ringKrullDim (Polynomial ℚ) = 1 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, dim_rat, zero_add]

private lemma dim_R : ringKrullDim R = (1 : ℕ) := by
  rw [ringKrullDim_prod, dim_poly, max_self]
  rfl

private lemma dim_R0 : ringKrullDim R0 = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv eR0, ringKrullDim_prod, dim_poly, dim_rat]
  simp

private lemma dim_loc_R0 : ringKrullDim (Localization S) = 0 := by
  let : Algebra R0 (RatFunc ℚ × ℚ) := fR0.toAlgebra
  have : IsLocalization S (RatFunc ℚ × ℚ) := isLocalization_R0
  let e : Localization S ≃+* (RatFunc ℚ × ℚ) :=
    (IsLocalization.algEquiv S (Localization S) (RatFunc ℚ × ℚ)).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_prod, dim_ratFunc, dim_rat, max_self]

private lemma dim_loc_R :
    ringKrullDim (Localization (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom)) =
      (1 : ℕ) := by
  let : Algebra R (RatFunc ℚ × Polynomial ℚ) := fR.toAlgebra
  have : IsLocalization (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom)
      (RatFunc ℚ × Polynomial ℚ) := isLocalization_R
  let e : Localization (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom) ≃+*
      (RatFunc ℚ × Polynomial ℚ) :=
    (IsLocalization.algEquiv (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom)
      (Localization (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom))
      (RatFunc ℚ × Polynomial ℚ)).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_prod, dim_ratFunc, dim_poly]
  simp

end MO448819Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448819.main) := by
  intro hmain
  have hlt := hmain MO448819Disproof.R MO448819Disproof.𝒜
    MO448819Disproof.nontrivial_pos_grading
    1 MO448819Disproof.dim_R
    MO448819Disproof.S MO448819Disproof.zero_not_mem_S
    (by rw [MO448819Disproof.dim_loc_R0, MO448819Disproof.dim_R0]; decide)
  rw [MO448819Disproof.dim_loc_R] at hlt
  exact lt_irrefl _ hlt
