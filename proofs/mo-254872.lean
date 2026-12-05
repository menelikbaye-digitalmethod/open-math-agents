import OMAStatements.S_mo_254872
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Invariant.Basic

namespace Proof_S_mo_254872

open OMA.S_mo_254872 MvPolynomial

noncomputable section

private abbrev Exponent (s : ℕ) := Fin s →₀ ℕ

private def constantTerm (K : Type*) [CommRing K] (s : ℕ) :
    MvPolynomial (Fin s) K →ₐ[K] K :=
  { toRingHom := constantCoeff
    commutes' := constantCoeff_C _ }

private lemma ker_constantTerm (K : Type*) [CommRing K] (s : ℕ) :
    RingHom.ker (constantTerm K s).toRingHom = idealOfVars (Fin s) K := by
  apply le_antisymm
  · intro f hf
    rw [← pow_one (idealOfVars (Fin s) K), mem_pow_idealOfVars_iff']
    intro a ha
    have hzero : a = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    subst a
    exact hf
  · rw [Ideal.span_le, Set.range_subset_iff]
    intro i
    exact constantCoeff_X K i

set_option maxHeartbeats 600000 in
private lemma presentation {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    [Algebra.FiniteType K R] (ε : R →ₐ[K] K) :
    ∃ (s : ℕ) (φ : MvPolynomial (Fin s) K →ₐ[K] R),
      Function.Surjective φ ∧
        Ideal.map φ.toRingHom (idealOfVars (Fin s) K) = RingHom.ker ε.toRingHom := by
  obtain ⟨s, ψ, hψ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType K R)
  let y (i : Fin s) := ψ (X i) - algebraMap K R (ε (ψ (X i)))
  let φ : MvPolynomial (Fin s) K →ₐ[K] R := aeval y
  have hψ' : ψ = aeval (fun i : Fin s => ψ (X i)) := by
    ext i
    simp
  have hgen : ψ.range ≤ φ.range := by
    rw [hψ', aeval_range, Algebra.adjoin_le_iff, Set.range_subset_iff]
    intro i
    have hi : y i ∈ φ.range := ⟨X i, aeval_X y i⟩
    have hsum := φ.range.add_mem hi (φ.range.algebraMap_mem (ε (ψ (X i))))
    simpa [y] using hsum
  have hφ : Function.Surjective φ := by
    apply (AlgHom.range_eq_top φ).mp
    apply top_unique
    rw [← (AlgHom.range_eq_top ψ).mpr hψ]
    exact hgen
  have hcomp : ε.comp φ = constantTerm K s := by
    ext i
    change ε (aeval y (X i)) = constantCoeff (X i)
    simp [y]
  refine ⟨s, φ, hφ, ?_⟩
  rw [← ker_constantTerm, ← hcomp]
  change Ideal.map φ.toRingHom (RingHom.ker (ε.toRingHom.comp φ.toRingHom)) = _
  rw [← RingHom.comap_ker, Ideal.map_comap_of_surjective φ.toRingHom hφ]

/-- Orbit polynomials give integrality. Artin–Tate then gives finite generation. -/
private lemma invariant_finiteType (p r : ℕ) [Fact p.Prime] (G : Type*) [Group G]
    [Fintype G] [MulSemiringAction G (MvPolynomial (Fin r) (ZMod p))]
    [SMulCommClass G (ZMod p) (MvPolynomial (Fin r) (ZMod p))] :
    Algebra.FiniteType (ZMod p) (Invariants p r G) := by
  let A := MvPolynomial (Fin r) (ZMod p)
  let R := Invariants p r G
  let : Algebra.IsInvariant R A G :=
    ⟨fun f hf => ⟨⟨f, hf⟩, rfl⟩⟩
  let : Algebra.IsIntegral R A := Algebra.IsInvariant.isIntegral R A G
  let : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType (ZMod p) R A
  let : Module.Finite R A := Algebra.IsIntegral.finite
  exact ⟨fg_of_fg_of_fg (ZMod p) R A
    (Algebra.FiniteType.out) (Module.Finite.fg_top) Subtype.val_injective⟩

private lemma initial_upper {K : Type*} [Field K] {s : ℕ}
    {J : Ideal (MvPolynomial (Fin s) K)} {a b : Exponent s}
    (hab : a ≤ b) (ha : IsInitial J a) : IsInitial J b := by
  classical
  obtain ⟨c, rfl⟩ := le_iff_exists_add.mp hab
  obtain ⟨f, hf, haf, hmin⟩ := ha
  refine ⟨f * monomial c 1, Ideal.mul_mem_right _ _ hf, ?_, ?_⟩
  · simpa [mem_support_iff, coeff_mul_monomial] using haf
  · intro d hd
    have hcd : c ≤ d := by
      by_contra h
      simp [mem_support_iff, coeff_mul_monomial', h] at hd
    obtain ⟨e, rfl⟩ := le_iff_exists_add.mp hcd
    have hef : e ∈ f.support := by
      rw [add_comm c e, mem_support_iff, coeff_mul_monomial, mul_one] at hd
      exact mem_support_iff.mpr hd
    simpa [toDegLex_add, add_comm] using add_le_add_left (hmin e hef) (toDegLex c)

private lemma initial_generators {K : Type*} [Field K] {s : ℕ}
    (J : Ideal (MvPolynomial (Fin s) K)) :
    ∃ B : Finset (Exponent s), ∀ a, IsInitial J a ↔ ∃ b ∈ B, b ≤ a := by
  classical
  let S : Set (Exponent s) := {a | Minimal (IsInitial J) a}
  have hs : IsAntichain (· ≤ ·) S := by
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  let hfin := WellQuasiOrderedLE.finite_of_isAntichain hs
  refine ⟨hfin.toFinset, fun a => ⟨?_, ?_⟩⟩
  · intro ha
    obtain ⟨b, hb⟩ := WellFoundedLT.exists_minimal inferInstance
      {b : Exponent s | IsInitial J b ∧ b ≤ a} ⟨a, ha, le_rfl⟩
    refine ⟨b, hfin.mem_toFinset.mpr ⟨hb.1.1, ?_⟩, hb.1.2⟩
    intro c hc hcb
    exact hb.2 ⟨hc, hcb.trans hb.1.2⟩ hcb
  · rintro ⟨b, hb, hba⟩
    exact initial_upper hba (hfin.mem_toFinset.mp hb).1

private abbrev Bounded (s n : ℕ) := {a : Exponent s // a.degree ≤ n}

private instance boundedFintype (s n : ℕ) : Fintype (Bounded s n) :=
  Fintype.ofInjective
    (fun a i => (⟨a.1 i, Nat.lt_succ_of_le ((Finsupp.le_degree i a.1).trans a.2)⟩ :
      Fin (n + 1)))
    (fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))

private abbrev Standard {K : Type*} [Field K] {s : ℕ}
    (J : Ideal (MvPolynomial (Fin s) K)) (n : ℕ) :=
  {a : Bounded s n // ¬ IsInitial J a.1}

private lemma monomial_expansion {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {s : ℕ} (π : MvPolynomial (Fin s) K →ₐ[K] R) (f : MvPolynomial (Fin s) K) :
    π f = ∑ a ∈ f.support, f.coeff a • π (monomial a 1) := by
  conv_lhs => rw [← support_sum_monomial_coeff f]
  simp only [map_sum, ← map_smul, smul_eq_mul, mul_one]

/-- In the quotient by the next power of the augmentation ideal, the standard monomials
of degree at most `n` form a basis. -/
private lemma standard_basis {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {s : ℕ} (φ : MvPolynomial (Fin s) K →ₐ[K] R) (hφ : Function.Surjective φ)
    (n : ℕ) :
    Nonempty (Module.Basis (Standard (RingHom.ker φ.toRingHom) n) K
      (R ⧸ (Ideal.map φ.toRingHom (idealOfVars (Fin s) K)) ^ (n + 1))) := by
  classical
  let J := RingHom.ker φ.toRingHom
  let I := (Ideal.map φ.toRingHom (idealOfVars (Fin s) K)) ^ (n + 1)
  let Q := R ⧸ I
  let π : MvPolynomial (Fin s) K →ₐ[K] Q := (Ideal.Quotient.mkₐ K I).comp φ
  let v : Standard J n → Q := fun a => π (monomial a.1.1 1)
  have hπ : Function.Surjective π := (Ideal.Quotient.mkₐ_surjective K I).comp hφ
  have hI : Ideal.map φ.toRingHom (idealOfVars (Fin s) K ^ (n + 1)) = I := by
    rw [Ideal.map_pow]
  have hhigh (a : Exponent s) (ha : n < a.degree) : π (monomial a 1) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← hI]
    exact Ideal.mem_map_of_mem _ ((monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero).mpr ha)
  have hzero {f : MvPolynomial (Fin s) K} (hf : f ∈ J) : π f = 0 := by
    change φ f = 0 at hf
    change Ideal.Quotient.mkₐ K I (φ f) = 0
    rw [hf, map_zero]
  refine ⟨Module.Basis.mk (v := v) ?_ ?_⟩
  · rw [linearIndependent_iff']
    intro U c hc i hi
    let f : MvPolynomial (Fin s) K := ∑ a ∈ U, c a • monomial a.1.1 1
    have hf : π f = 0 := by simpa only [f, v, map_sum, map_smul] using hc
    have hcoeff (a : Exponent s) :
        f.coeff a = ∑ j ∈ U, if j.1.1 = a then c j else 0 := by
      simp only [f, coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    have hsupp (a : Exponent s) (ha : a ∈ f.support) : a.degree ≤ n ∧ ¬IsInitial J a := by
      have : ∃ j ∈ U, j.1.1 = a := by
        by_contra! h
        apply mem_support_iff.mp ha
        rw [hcoeff]
        exact Finset.sum_eq_zero (fun j hj => if_neg (h j hj))
      obtain ⟨j, _, rfl⟩ := this
      exact ⟨j.1.2, j.2⟩
    have hf0 : f = 0 := by
      by_contra hf0
      have hfI : φ f ∈ Ideal.map φ.toRingHom (idealOfVars (Fin s) K ^ (n + 1)) := by
        rw [hI]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hf
      obtain ⟨q, hq, heq⟩ := Ideal.mem_image_of_mem_map_of_surjective φ.toRingHom hφ hfI
      have hJ : f - q ∈ J := by
        change φ (f - q) = 0
        change φ q = φ f at heq
        rw [map_sub, heq, sub_self]
      have hqcoeff (a : Exponent s) (ha : a.degree ≤ n) : q.coeff a = 0 :=
        (mem_pow_idealOfVars_iff' _ _).mp hq a (Nat.lt_succ_of_le ha)
      let S := f.support.image toDegLex
      have hS : S.Nonempty := (support_nonempty.mpr hf0).image _
      obtain ⟨a, ha, heqmin⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      have ham : ∀ b ∈ f.support, toDegLex a ≤ toDegLex b := by
        intro b hb
        rw [heqmin]
        exact Finset.min'_le S _ (Finset.mem_image_of_mem _ hb)
      have hamin : IsInitial J a := by
        refine ⟨f - q, hJ, ?_, ?_⟩
        · rw [mem_support_iff, coeff_sub, hqcoeff a (hsupp a ha).1, sub_zero]
          exact mem_support_iff.mp ha
        · intro b hb
          by_cases hbn : b.degree ≤ n
          · apply ham
            simpa [mem_support_iff, coeff_sub, hqcoeff b hbn] using hb
          · apply le_of_lt
            exact Finsupp.DegLex.lt_iff.mpr (Or.inl (lt_of_le_of_lt (hsupp a ha).1 (lt_of_not_ge hbn)))
      exact (hsupp a ha).2 hamin
    have hci : f.coeff i.1.1 = c i := by
      rw [hcoeff]
      have hcoe (j : Standard J n) : j.1.1 = i.1.1 ↔ j = i := by
        constructor
        · intro h
          exact Subtype.ext (Subtype.ext h)
        · rintro rfl
          rfl
      simp_rw [hcoe]
      rw [Finset.sum_ite_eq', if_pos hi]
    simpa [hf0] using hci.symm
  · let W : Submodule K Q := Submodule.span K (Set.range v)
    have hmon : ∀ a : Bounded s n, π (monomial a.1 1) ∈ W := by
      let rel (a b : Bounded s n) := toDegLex b.1 < toDegLex a.1
      let : IsTrans (Bounded s n) rel := ⟨fun _ _ _ hab hbc => lt_trans hbc hab⟩
      let : Std.Irrefl rel := ⟨fun _ => lt_irrefl _⟩
      intro a
      refine (Finite.wellFounded_of_trans_of_irrefl rel).induction
        (C := fun x : Bounded s n => π (monomial x.1 1) ∈ W) a ?_
      intro b ih
      by_cases hb : IsInitial J b.1
      · obtain ⟨f, hf, hbf, hmin⟩ := hb
        have hrest : (∑ d ∈ f.support.erase b.1, f.coeff d • π (monomial d 1)) ∈ W := by
          refine Submodule.sum_mem W fun d hd => W.smul_mem _ ?_
          obtain ⟨hne, hdm⟩ := Finset.mem_erase.mp hd
          by_cases hdn : d.degree ≤ n
          · exact ih ⟨d, hdn⟩ (lt_of_le_of_ne (hmin d hdm)
              (fun heq => hne (toDegLex.injective heq).symm))
          · rw [hhigh d (lt_of_not_ge hdn)]
            exact W.zero_mem
        have heq := monomial_expansion π f
        rw [hzero hf, ← Finset.sum_erase_add _ _ hbf] at heq
        have hsmul : f.coeff b.1 • π (monomial b.1 1) ∈ W := by
          have hh : f.coeff b.1 • π (monomial b.1 1) =
              -(∑ d ∈ f.support.erase b.1, f.coeff d • π (monomial d 1)) := by
            exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using heq.symm)
          rw [hh]
          exact W.neg_mem hrest
        exact (W.smul_mem_iff (mem_support_iff.mp hbf)).mp hsmul
      · exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    intro x _
    obtain ⟨f, rfl⟩ := hπ x
    rw [monomial_expansion π f]
    refine Submodule.sum_mem W fun a _ => W.smul_mem _ ?_
    by_cases ha : a.degree ≤ n
    · exact hmon ⟨a, ha⟩
    · rw [hhigh a (lt_of_not_ge ha)]
      exact W.zero_mem

/-- An extra coordinate records the amount by which the degree falls short of the bound. -/
private def slackEquiv (s n : ℕ) :
    Bounded s n ≃ {d : Option (Fin s) → ℕ // ∑ i, d i = n} where
  toFun a := ⟨fun i => i.elim (n - a.1.degree) a.1, by
    rw [Fintype.sum_option]
    change n - a.1.degree + (∑ i : Fin s, a.1 i) = n
    rw [← Finsupp.degree_eq_sum]
    exact Nat.sub_add_cancel a.2⟩
  invFun d := ⟨Finsupp.equivFunOnFinite.symm (fun i => d.1 (some i)), by
    rw [Finsupp.degree_eq_sum]
    have hd := d.2
    rw [Fintype.sum_option] at hd
    simpa using (show (∑ i : Fin s, d.1 (some i)) ≤ n by omega)⟩
  left_inv a := by
    apply Subtype.ext
    ext i
    simp
  right_inv d := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have hd := d.2
      rw [Fintype.sum_option] at hd
      change n - (Finsupp.equivFunOnFinite.symm (fun i : Fin s => d.1 (some i))).degree = d.1 none
      rw [Finsupp.degree_eq_sum]
      change n - (∑ i : Fin s, d.1 (some i)) = d.1 none
      omega
    | some i => simp

private lemma bounded_card (s n : ℕ) : Fintype.card (Bounded s n) = (n + s).choose s := by
  classical
  let e := (slackEquiv s n).trans (Sym.equivNatSumOfFintype (Option (Fin s)) n).symm
  rw [Fintype.card_congr e, Sym.card_sym_eq_choose]
  simp only [Fintype.card_option, Fintype.card_fin, Nat.succ_add, Nat.add_one_sub_one]
  rw [Nat.add_comm s n, Nat.choose_symm_add]

private def subtractExponent {s n : ℕ} (a : Exponent s) (ha : a.degree ≤ n) :
    {x : Bounded s n // a ≤ x.1} ≃ Bounded s (n - a.degree) where
  toFun x := ⟨x.1.1 - a, by
    have heq := congrArg (fun d : Exponent s => d.degree) (tsub_add_cancel_of_le x.2)
    change (Finsupp.degree (x.1.1 - a + a)) = _ at heq
    rw [map_add] at heq
    have hx := x.1.2
    omega⟩
  invFun x := ⟨⟨x.1 + a, by rw [map_add]; have := x.2; omega⟩,
    le_iff_exists_add.mpr ⟨x.1, add_comm _ _⟩⟩
  left_inv x := Subtype.ext (Subtype.ext (tsub_add_cancel_of_le x.2))
  right_inv x := Subtype.ext (add_tsub_cancel_right x.1 a)

private lemma hilbert_polynomial_count {K : Type*} [Field K] {s : ℕ}
    {J : Ideal (MvPolynomial (Fin s) K)} (B : Finset (Exponent s))
    (hB : ∀ a, IsInitial J a ↔ ∃ b ∈ B, b ≤ a) (n : ℕ)
    (hn : B.powerset.sup (fun T => (T.sup id).degree) ≤ n) :
    (samuelFormula B).eval (n : ℚ) = (Nat.card (Standard J n) : ℚ) := by
  classical
  let S (a : Exponent s) := Finset.univ.filter (fun x : Bounded s n => a ≤ x.1)
  have hS (T : Finset (Exponent s)) : T.inf S = S (T.sup id) := by
    ext x
    simp only [Finset.mem_inf, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sup_le_iff, id_eq]
  have hcard (a : Exponent s) (ha : a.degree ≤ n) :
      (S a).card = (n - a.degree + s).choose s := by
    let e : (S a : Type) ≃ Bounded s (n - a.degree) :=
      (Equiv.subtypeEquivRight fun x => by simp [S]).trans (subtractExponent a ha)
    rw [← Fintype.card_coe, Fintype.card_congr e, bounded_card]
  have hstd (x : Bounded s n) : x ∈ B.inf (fun a => (S a)ᶜ) ↔ ¬ IsInitial J x.1 := by
    simp [Finset.mem_inf, S, hB x.1]
  have hstdCard : (B.inf fun a => (S a)ᶜ).card = Nat.card (Standard J n) := by
    let good : Finset (Bounded s n) := B.inf (fun a => (S a)ᶜ)
    let e : (↑good : Type) ≃ Standard J n := Equiv.subtypeEquivRight hstd
    change good.card = _
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  have hIE := Finset.inclusion_exclusion_sum_inf_compl B S (fun _ => (1 : ℚ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← Int.cast_smul_eq_zsmul ℚ,
    Int.cast_pow, Int.cast_neg, Int.cast_one, smul_eq_mul] at hIE
  calc
    (samuelFormula B).eval (n : ℚ) =
        ∑ T ∈ B.powerset, (-1 : ℚ) ^ T.card * ((T.inf S).card : ℚ) := by
      simp only [samuelFormula, Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro T hT
      have hdeg : (T.sup id).degree ≤ n :=
        (Finset.le_sup (f := fun T => (T.sup id).degree) hT).trans hn
      rw [hS, hcard _ hdeg, Polynomial.preHilbertPoly_eq_choose_sub_add _ s hdeg]
    _ = (Nat.card (Standard J n) : ℚ) := by rw [← hIE, hstdCard]

end

private theorem solution_aux : type_of% @OMA.S_mo_254872.main := by
  classical
  intro p r _ G _ _ _ _ _ _
  let := invariant_finiteType p r G
  obtain ⟨s, φ, hφ, hm⟩ := presentation (augmentation p r G)
  change _ = homogeneousMaximal p r G at hm
  obtain ⟨B, hB⟩ := initial_generators (RingHom.ker φ.toRingHom)
  refine ⟨s, φ, B, hφ, hm, hB, samuelFormula B, ⟨?_, ?_⟩, rfl⟩
  · intro n
    obtain ⟨b⟩ := standard_basis φ hφ n
    rw [← hm]
    exact Module.Finite.of_basis b
  · refine ⟨B.powerset.sup (fun T => (T.sup id).degree), fun n hn => ?_⟩
    obtain ⟨b⟩ := standard_basis φ hφ n
    rw [← hm, Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card]
    exact hilbert_polynomial_count B hB n hn

end Proof_S_mo_254872

theorem OMA.solution : type_of% @OMA.S_mo_254872.main :=
  Proof_S_mo_254872.solution_aux
