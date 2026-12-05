import OMAStatements.S_mo_279919
import Mathlib.RingTheory.AdjoinRoot

namespace OMA.Mo279919

open scoped NumberField
open Polynomial

private lemma irreducible_of_natDegree_two {k : Type} [Field k] (f : k[X])
    (hm : f.Monic) (hd : f.natDegree = 2) (hroot : ∀ x : k, f.eval x ≠ 0) :
    Irreducible f := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have hdeg0 : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · by_contra hnot
    push Not at hnot
    obtain ⟨ha_nu, hb_nu⟩ := hnot
    have ha0 : a ≠ 0 := fun ha => by subst ha; simp at hab; exact hm.ne_zero hab
    have hb0 : b ≠ 0 := fun hb => by subst hb; simp at hab; exact hm.ne_zero hab
    have ha_pos : 0 < a.natDegree := by
      by_contra h0
      have h0' : a.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0'] at ha_nu ha0
      exact ha_nu (isUnit_C.mpr (Ne.isUnit (by simpa using ha0)))
    have hb_pos : 0 < b.natDegree := by
      by_contra h0
      have h0' : b.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0'] at hb_nu hb0
      exact hb_nu (isUnit_C.mpr (Ne.isUnit (by simpa using hb0)))
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hd]
    have ha1 : a.natDegree = 1 := by omega
    let r : k := -a.coeff 0 / a.coeff 1
    have hlead : a.coeff 1 ≠ 0 := by
      rw [← ha1]
      exact Polynomial.leadingCoeff_ne_zero.mpr ha0
    have ha_eval : a.eval r = 0 := by
      have ha_eq := Polynomial.eq_X_add_C_of_natDegree_le_one (ha1.le)
      have h1 : a.coeff 1 * r + a.coeff 0 = 0 := by
        dsimp [r]
        field_simp [hlead]
        ring
      conv_lhs => rw [ha_eq]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h1]
    have hf_eval : f.eval r = 0 := by
      rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
    exact hroot r hf_eval

private noncomputable def pL : ℚ[X] := X ^ 2 - C 15

private lemma pL_monic : pL.Monic := Polynomial.monic_X_pow_sub_C 15 (by decide)

private lemma pL_natDegree : pL.natDegree = 2 := by
  dsimp [pL]
  compute_degree!

private lemma pL_no_root (r : ℚ) : pL.eval r ≠ 0 := by
  dsimp [pL]
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  intro hr
  have hr2 : r ^ 2 = 15 := sub_eq_zero.mp hr
  have hnum_eq : (r.num : ℤ) ^ 2 = 15 * (r.den : ℤ) ^ 2 := by
    have hq : ((r.num : ℤ) : ℚ) / (r.den : ℕ) = r := by simpa using Rat.num_div_den r
    have hden0q : ((r.den : ℕ) : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
    have hq2 : ((r.num : ℤ) : ℚ) ^ 2 = 15 * ((r.den : ℕ) : ℚ) ^ 2 := by
      rw [← hq, div_pow] at hr2
      field_simp [hden0q] at hr2
      rw [hr2]; ring
    exact_mod_cast hq2
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have hmod : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
    intro z
    have hzm := Int.emod_nonneg z (by decide : (4 : ℤ) ≠ 0)
    have hzl := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 4)
    have hsq : z ^ 2 % 4 = (z % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
    rw [hsq]
    interval_cases (z % 4) <;> decide
  have h15_mod : (r.num : ℤ) ^ 2 % 4 = 15 * (r.den : ℤ) ^ 2 % 4 := congrArg (· % 4) hnum_eq
  rw [Int.mul_emod, show (15 : ℤ) % 4 = 3 from rfl] at h15_mod
  rcases hmod (r.den : ℤ) with hd0 | hd1
  · have h2d : 2 ∣ r.den := by
      have h2z : (2 : ℤ) ∣ (r.den : ℤ) ^ 2 := by omega
      have h2n : 2 ∣ r.den ^ 2 := by exact_mod_cast h2z
      exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2n
    have h2n : ¬ 2 ∣ r.num.natAbs := fun h =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide) h h2d) hcop
    have hnum_odd : (r.num : ℤ) % 2 = 1 := by
      have : r.num.natAbs % 2 = 1 :=
        Nat.mod_two_ne_zero.mp (fun hm => h2n (Nat.dvd_of_mod_eq_zero hm))
      omega
    have hnum_sq4 : (r.num : ℤ) ^ 2 % 4 = 1 := by
      have h1 : (r.num : ℤ) % 4 = 1 ∨ (r.num : ℤ) % 4 = 3 := by omega
      have hsq : (r.num : ℤ) ^ 2 % 4 = ((r.num : ℤ) % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
      rw [hsq]
      rcases h1 with h | h <;> simp [h]
    omega
  · rcases hmod (r.num : ℤ) with hn0 | hn1 <;> omega

private local instance pL_irred : Fact (Irreducible pL) :=
  ⟨irreducible_of_natDegree_two pL pL_monic pL_natDegree pL_no_root⟩

private abbrev L0 : Type := AdjoinRoot pL

private noncomputable def s0 : L0 := AdjoinRoot.root pL

private lemma s0_sq : s0 ^ 2 = 15 := by
  have h : AdjoinRoot.mk pL pL = 0 := @AdjoinRoot.mk_self ℚ _ pL
  change AdjoinRoot.mk pL (X ^ 2 - C 15) = 0 at h
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  change s0 ^ 2 - algebraMap ℚ L0 15 = 0 at h
  rw [map_ofNat] at h
  exact sub_eq_zero.mp h

private noncomputable def pbL0 : PowerBasis ℚ L0 :=
  AdjoinRoot.powerBasis pL_monic.ne_zero

private lemma pbL0_dim : pbL0.dim = 2 := by
  dsimp [pbL0]
  rw [AdjoinRoot.powerBasis_dim, pL_natDegree]

private lemma L0_decomp (x : L0) : ∃ u v : ℚ, x = algebraMap ℚ L0 u + algebraMap ℚ L0 v * s0 := by
  have hrepr := pbL0.basis.sum_repr x
  let e : Fin 2 ≃ Fin pbL0.dim := finCongr pbL0_dim.symm
  rw [← e.sum_comp, Fin.sum_univ_two] at hrepr
  have h0 : pbL0.basis (e 0) = 1 := by
    rw [PowerBasis.basis_eq_pow]
    change pbL0.gen ^ (0 : ℕ) = 1
    exact pow_zero _
  have h1 : pbL0.basis (e 1) = s0 := by
    rw [PowerBasis.basis_eq_pow]
    change pbL0.gen ^ (1 : ℕ) = s0
    rw [pow_one]
    rfl
  refine ⟨pbL0.basis.repr x (e 0), pbL0.basis.repr x (e 1), ?_⟩
  conv_lhs => rw [← hrepr]
  rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

private lemma L0_unique {u₁ v₁ u₂ v₂ : ℚ}
    (h : algebraMap ℚ L0 u₁ + algebraMap ℚ L0 v₁ * s0 =
      algebraMap ℚ L0 u₂ + algebraMap ℚ L0 v₂ * s0) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h0 : algebraMap ℚ L0 (u₁ - u₂) + algebraMap ℚ L0 (v₁ - v₂) * s0 = 0 := by
    simp only [map_sub]
    linear_combination h
  by_cases hv : v₁ - v₂ = 0
  · have hu0 : algebraMap ℚ L0 (u₁ - u₂) = 0 := by simpa [hv] using h0
    have hu : u₁ - u₂ = 0 := (algebraMap ℚ L0).injective (by simpa using hu0)
    exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩
  · exfalso
    have hs : s0 = algebraMap ℚ L0 (-(u₁ - u₂) / (v₁ - v₂)) := by
      have hvL : algebraMap ℚ L0 (v₁ - v₂) ≠ 0 := by
        simpa using (algebraMap ℚ L0).injective.ne hv
      rw [map_div₀, map_neg]
      field_simp [hvL]
      linear_combination h0
    have hrt : pL.eval (-(u₁ - u₂) / (v₁ - v₂)) = 0 := by
      apply (algebraMap ℚ L0).injective
      rw [map_zero]
      dsimp [pL]
      simp only [eval_sub, eval_pow, eval_X]
      rw [eval_C, map_sub, map_pow, map_ofNat, ← hs, s0_sq, sub_self]
    exact pL_no_root _ hrt

private local instance : NumberField L0 where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L0).injective
  to_finiteDimensional := pbL0.finite

private lemma L0_totally_real : ∀ w : NumberField.InfinitePlace L0, w.IsReal := by
  intro w
  refine ⟨w.embedding, ?_, NumberField.InfinitePlace.mk_embedding w⟩
  rw [NumberField.ComplexEmbedding.isReal_iff]
  apply RingHom.ext
  intro x
  obtain ⟨u, v, rfl⟩ := L0_decomp x
  have hs_sq : (w.embedding s0) ^ 2 = 15 := by
    have h := congrArg w.embedding s0_sq
    simpa [map_pow, map_ofNat] using h
  have hs_im : (w.embedding s0).im = 0 := by
    have him : (w.embedding s0 ^ 2).im = 0 := by rw [hs_sq]; simp
    have hre : (w.embedding s0 ^ 2).re = 15 := by rw [hs_sq]; simp
    rw [sq, Complex.mul_im] at him
    rw [sq, Complex.mul_re] at hre
    have hmul : (w.embedding s0).re * (w.embedding s0).im = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hre0 | him0
    · exfalso
      rw [hre0] at hre
      nlinarith
    · exact him0
  have hs_conj : starRingEnd ℂ (w.embedding s0) = w.embedding s0 := by
    apply Complex.ext <;> simp [hs_im]
  simp only [NumberField.ComplexEmbedding.conjugate_coe_eq, map_add, map_mul]
  have hrat : ∀ q : ℚ, starRingEnd ℂ (w.embedding (algebraMap ℚ L0 q)) =
      w.embedding (algebraMap ℚ L0 q) := by
    intro q
    have hq : w.embedding (algebraMap ℚ L0 q) = (q : ℂ) := by
      have heq : (w.embedding.comp (algebraMap ℚ L0)) q = q :=
        map_ratCast (w.embedding.comp (algebraMap ℚ L0)) q
      exact heq
    rw [hq]
    simp
  rw [hrat u, hrat v, hs_conj]

private noncomputable def pF : L0[X] := X ^ 2 + X + 1

private lemma pF_monic : pF.Monic := by
  dsimp [pF]
  monicity!

private lemma pF_natDegree : pF.natDegree = 2 := by
  dsimp [pF]
  compute_degree!

private lemma pF_no_root (r : L0) : pF.eval r ≠ 0 := by
  dsimp [pF]
  simp only [eval_add, eval_pow, eval_X, eval_one]
  intro hr
  let w : NumberField.InfinitePlace L0 := Nonempty.some inferInstance
  let φ : L0 →+* ℂ := (L0_totally_real w).choose
  have hconj : NumberField.ComplexEmbedding.conjugate φ = φ :=
    NumberField.ComplexEmbedding.isReal_iff.mp (L0_totally_real w).choose_spec.1
  have him : (φ r).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrArg DFunLike.coe hconj) r)
    simp only [NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.conj_im] at h
    linarith
  have hre : (φ r).re ^ 2 + (φ r).re + 1 = 0 := by
    have h := congrArg (fun z : L0 => (φ z).re) hr
    simp only [map_add, map_pow, map_one, Complex.add_re, Complex.one_re, map_zero,
      Complex.zero_re] at h
    rw [sq, Complex.mul_re, him, mul_zero, sub_zero, ← sq] at h
    exact h
  nlinarith

private local instance pF_irred : Fact (Irreducible pF) :=
  ⟨irreducible_of_natDegree_two pF pF_monic pF_natDegree pF_no_root⟩

private abbrev F0 : Type := AdjoinRoot pF

private noncomputable def ω0 : F0 := AdjoinRoot.root pF

private lemma ω0_sq : ω0 ^ 2 + ω0 + 1 = 0 := by
  have h : AdjoinRoot.mk pF pF = 0 := @AdjoinRoot.mk_self L0 _ pF
  change AdjoinRoot.mk pF (X ^ 2 + X + 1) = 0 at h
  simp only [map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact h

private lemma ω0_cube : ω0 ^ 3 = 1 := by
  have h : ω0 ^ 3 - 1 = (ω0 - 1) * (ω0 ^ 2 + ω0 + 1) := by ring
  rw [ω0_sq, mul_zero] at h
  exact sub_eq_zero.mp h

private noncomputable def pbF0 : PowerBasis L0 F0 :=
  AdjoinRoot.powerBasis pF_monic.ne_zero

private local instance : NumberField F0 where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F0).injective
  to_finiteDimensional :=
    letI : Module.Finite L0 F0 := pbF0.finite
    Module.Finite.trans L0 F0

private lemma ω0_prim : IsPrimitiveRoot ω0 3 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨ω0_cube, fun l hl => ?_⟩
  have hmod : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · exfalso
    have hl1 : ω0 ^ (l % 3) = 1 := by
      have heq := congrArg (fun z : ℕ => ω0 ^ z) (Nat.div_add_mod l 3)
      rw [pow_add, pow_mul, ω0_cube, one_pow, one_mul] at heq
      rw [heq, hl]
    rw [h1, pow_one] at hl1
    have h3 : (3 : F0) = 0 := by
      have hsq := ω0_sq
      rw [hl1] at hsq
      linear_combination hsq
    exact (by norm_num : (3 : F0) ≠ 0) h3
  · exfalso
    have hl2 : ω0 ^ (l % 3) = 1 := by
      have heq := congrArg (fun z : ℕ => ω0 ^ z) (Nat.div_add_mod l 3)
      rw [pow_add, pow_mul, ω0_cube, one_pow, one_mul] at heq
      rw [heq, hl]
    rw [h2] at hl2
    have hω : ω0 = -2 := by
      have hsq := ω0_sq
      rw [hl2] at hsq
      linear_combination hsq
    have h3 : (3 : F0) = 0 := by
      have hsq := ω0_sq
      rw [hω] at hsq
      linear_combination hsq
    exact (by norm_num : (3 : F0) ≠ 0) h3

private lemma pbF0_dim : pbF0.dim = 2 := by
  dsimp [pbF0]
  rw [AdjoinRoot.powerBasis_dim, pF_natDegree]

private lemma F0_adjoin : IntermediateField.adjoin L0 ({ω0} : Set F0) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hrepr := pbF0.basis.sum_repr y
  let e : Fin 2 ≃ Fin pbF0.dim := finCongr pbF0_dim.symm
  rw [← e.sum_comp, Fin.sum_univ_two] at hrepr
  have h0 : pbF0.basis (e 0) = 1 := by
    rw [PowerBasis.basis_eq_pow]
    change pbF0.gen ^ (0 : ℕ) = 1
    exact pow_zero _
  have h1 : pbF0.basis (e 1) = ω0 := by
    rw [PowerBasis.basis_eq_pow]
    change pbF0.gen ^ (1 : ℕ) = ω0
    rw [pow_one]
    rfl
  rw [← hrepr, Algebra.smul_def, Algebra.smul_def]
  refine add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) ?_)
    (mul_mem (IntermediateField.algebraMap_mem _ _) ?_)
  · rw [h0]; exact one_mem _
  · rw [h1]; exact IntermediateField.subset_adjoin L0 {ω0} (Set.mem_singleton ω0)

private lemma F0_decomp (y : F0) :
    ∃ a b : L0, y = algebraMap L0 F0 a + algebraMap L0 F0 b * ω0 := by
  have hrepr := pbF0.basis.sum_repr y
  let e : Fin 2 ≃ Fin pbF0.dim := finCongr pbF0_dim.symm
  rw [← e.sum_comp, Fin.sum_univ_two] at hrepr
  have h0 : pbF0.basis (e 0) = 1 := by
    rw [PowerBasis.basis_eq_pow]
    change pbF0.gen ^ (0 : ℕ) = 1
    exact pow_zero _
  have h1 : pbF0.basis (e 1) = ω0 := by
    rw [PowerBasis.basis_eq_pow]
    change pbF0.gen ^ (1 : ℕ) = ω0
    rw [pow_one]
    rfl
  refine ⟨pbF0.basis.repr y (e 0), pbF0.basis.repr y (e 1), ?_⟩
  conv_lhs => rw [← hrepr]
  rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one]

private lemma F0_unique {a₁ b₁ a₂ b₂ : L0}
    (h : algebraMap L0 F0 a₁ + algebraMap L0 F0 b₁ * ω0 =
      algebraMap L0 F0 a₂ + algebraMap L0 F0 b₂ * ω0) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 : algebraMap L0 F0 (a₁ - a₂) + algebraMap L0 F0 (b₁ - b₂) * ω0 = 0 := by
    simp only [map_sub]
    linear_combination h
  by_cases hb : b₁ - b₂ = 0
  · have ha0 : algebraMap L0 F0 (a₁ - a₂) = 0 := by simpa [hb] using h0
    have ha : a₁ - a₂ = 0 := (algebraMap L0 F0).injective (by simpa using ha0)
    exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  · exfalso
    have hω : ω0 = algebraMap L0 F0 (-(a₁ - a₂) / (b₁ - b₂)) := by
      have hbF : algebraMap L0 F0 (b₁ - b₂) ≠ 0 := by
        simpa using (algebraMap L0 F0).injective.ne hb
      rw [map_div₀, map_neg]
      field_simp [hbF]
      linear_combination h0
    have hrt : pF.eval (-(a₁ - a₂) / (b₁ - b₂)) = 0 := by
      apply (algebraMap L0 F0).injective
      rw [map_zero]
      dsimp [pF]
      simp only [eval_add, eval_pow, eval_X, eval_one]
      change algebraMap L0 F0 _ = 0
      simp only [map_add, map_pow, map_one, ← hω, ω0_sq]
    exact pF_no_root _ hrt

private lemma ω0_real_sum : ∃ c : L0, algebraMap L0 F0 c = ω0 + ω0⁻¹ := by
  refine ⟨-1, ?_⟩
  have hinv : ω0⁻¹ = ω0 ^ 2 := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [← pow_succ', ω0_cube]
  rw [hinv, map_neg, map_one]
  linear_combination -ω0_sq

private noncomputable def conjL0 : L0 →ₐ[ℚ] L0 :=
  AdjoinRoot.liftAlgHom pL (Algebra.ofId ℚ L0) (-s0) (by
    dsimp [pL]
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    change (-s0) ^ 2 - algebraMap ℚ L0 15 = 0
    rw [neg_sq, s0_sq, map_ofNat, sub_self])

private lemma conjL0_s0 : conjL0 s0 = -s0 := AdjoinRoot.liftAlgHom_root ..

private lemma conjL0_apply (u v : ℚ) :
    conjL0 (algebraMap ℚ L0 u + algebraMap ℚ L0 v * s0) =
      algebraMap ℚ L0 u - algebraMap ℚ L0 v * s0 := by
  simp only [map_add, map_mul, AlgHom.commutes, conjL0_s0]
  ring

private lemma rat_isIntegral_int_iff (q : ℚ) : IsIntegral ℤ q ↔ ∃ m : ℤ, q = m := by
  constructor
  · intro hq
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
    exact ⟨m, hm.symm⟩
  · rintro ⟨m, rfl⟩
    exact isIntegral_intCast m

private lemma OL0_mem_iff (z : L0) :
    IsIntegral ℤ z ↔ ∃ a b : ℤ, z = algebraMap ℚ L0 a + algebraMap ℚ L0 b * s0 := by
  constructor
  · intro hz
    obtain ⟨u, v, rfl⟩ := L0_decomp z
    have hconj : IsIntegral ℤ (conjL0 (algebraMap ℚ L0 u + algebraMap ℚ L0 v * s0)) :=
      IsIntegral.map conjL0 hz
    have htr : IsIntegral ℤ (algebraMap ℚ L0 (2 * u)) := by
      have heq : algebraMap ℚ L0 (2 * u) =
          (algebraMap ℚ L0 u + algebraMap ℚ L0 v * s0) +
            conjL0 (algebraMap ℚ L0 u + algebraMap ℚ L0 v * s0) := by
        rw [conjL0_apply, map_mul, map_ofNat]; ring
      rw [heq]
      exact hz.add hconj
    have hnm : IsIntegral ℤ (algebraMap ℚ L0 (u ^ 2 - 15 * v ^ 2)) := by
      have heq : algebraMap ℚ L0 (u ^ 2 - 15 * v ^ 2) =
          (algebraMap ℚ L0 u + algebraMap ℚ L0 v * s0) *
            conjL0 (algebraMap ℚ L0 u + algebraMap ℚ L0 v * s0) := by
        rw [conjL0_apply, map_sub, map_pow, map_mul, map_pow, map_ofNat]
        calc algebraMap ℚ L0 u ^ 2 - 15 * algebraMap ℚ L0 v ^ 2
            = algebraMap ℚ L0 u ^ 2 - algebraMap ℚ L0 v ^ 2 * s0 ^ 2 := by rw [s0_sq]; ring
          _ = _ := by ring
      rw [heq]
      exact hz.mul hconj
    have htr_q : IsIntegral ℤ (2 * u) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ L0).injective).mp htr
    have hnm_q : IsIntegral ℤ (u ^ 2 - 15 * v ^ 2) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ L0).injective).mp hnm
    obtain ⟨a, ha⟩ := (rat_isIntegral_int_iff _).mp htr_q
    obtain ⟨N, hN⟩ := (rat_isIntegral_int_iff _).mp hnm_q
    have h15v : IsIntegral ℤ (15 * (2 * v) ^ 2) := by
      have heq : 15 * (2 * v) ^ 2 = (2 * u) ^ 2 - 4 * (u ^ 2 - 15 * v ^ 2) := by ring
      rw [heq, ha, hN]
      exact (rat_isIntegral_int_iff _).mpr ⟨a ^ 2 - 4 * N, by push_cast; ring⟩
    obtain ⟨M, hM⟩ := (rat_isIntegral_int_iff _).mp h15v
    have h2v_int : ∃ b : ℤ, 2 * v = b := by
      let r : ℚ := 2 * v
      have hr : 15 * r ^ 2 = (M : ℚ) := hM
      have hnum_eq : 15 * (r.num : ℤ) ^ 2 = M * (r.den : ℤ) ^ 2 := by
        have hq : ((r.num : ℤ) : ℚ) / (r.den : ℕ) = r := by simpa using Rat.num_div_den r
        have hden0q : ((r.den : ℕ) : ℚ) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
        have hq2 : 15 * ((r.num : ℤ) : ℚ) ^ 2 = (M : ℚ) * ((r.den : ℕ) : ℚ) ^ 2 := by
          rw [← hq, div_pow] at hr
          field_simp [hden0q] at hr
          rw [hr]; ring
        exact_mod_cast hq2
      have hcop : Nat.Coprime r.den r.num.natAbs := r.reduced.symm
      have hdvd : r.den ^ 2 ∣ 15 := by
        have hd1 : (r.den : ℤ) ^ 2 ∣ 15 * (r.num : ℤ) ^ 2 := ⟨M, by linarith⟩
        rw [← Int.natAbs_sq r.num] at hd1
        have hd2 : r.den ^ 2 ∣ 15 * r.num.natAbs ^ 2 := by exact_mod_cast hd1
        exact (hcop.pow 2 2).dvd_of_dvd_mul_right hd2
      have hden_le : r.den ≤ 3 := by
        have : r.den ^ 2 ≤ 15 := Nat.le_of_dvd (by decide) hdvd
        nlinarith
      have hden1 : r.den = 1 := by
        interval_cases h : r.den
        · exact absurd h r.den_nz
        · rfl
        · norm_num at hdvd
        · norm_num at hdvd
      refine ⟨r.num, ?_⟩
      change r = (r.num : ℚ)
      rw [← Rat.num_div_den r, hden1]
      simp
    obtain ⟨b, hb⟩ := h2v_int
    have hab_mod : a ^ 2 - 15 * b ^ 2 = 4 * N := by
      have hq : ((a ^ 2 - 15 * b ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
        push_cast
        rw [← ha, ← hb, ← hN]
        ring
      exact_mod_cast hq
    have hmod4 : (a ^ 2 - 15 * b ^ 2) % 4 = 0 := by
      rw [hab_mod, Int.mul_emod_right]
    rw [Int.sub_emod, Int.mul_emod, show (15 : ℤ) % 4 = 3 from rfl] at hmod4
    have hsq4 : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
      intro z
      have hsq : z ^ 2 % 4 = (z % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
      rw [hsq]
      have hz1 := Int.emod_nonneg z (by decide : (4 : ℤ) ≠ 0)
      have hz2 := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 4)
      interval_cases (z % 4) <;> decide
    rcases hsq4 a with ha0 | ha1 <;> rcases hsq4 b with hb0 | hb1
    · have ha2 : 2 ∣ a := by
        have h0 : a % 2 = 0 := by
          have : a ^ 2 % 4 = (a % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
          rw [this] at ha0
          have hz1 := Int.emod_nonneg a (by decide : (4 : ℤ) ≠ 0)
          have hz2 := Int.emod_lt_of_pos a (by decide : (0 : ℤ) < 4)
          interval_cases hm : (a % 4) <;> simp_all <;> omega
        exact Int.dvd_of_emod_eq_zero h0
      have hb2 : 2 ∣ b := by
        have h0 : b % 2 = 0 := by
          have : b ^ 2 % 4 = (b % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
          rw [this] at hb0
          have hz1 := Int.emod_nonneg b (by decide : (4 : ℤ) ≠ 0)
          have hz2 := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 4)
          interval_cases hm : (b % 4) <;> simp_all <;> omega
        exact Int.dvd_of_emod_eq_zero h0
      obtain ⟨a', rfl⟩ := ha2
      obtain ⟨b', rfl⟩ := hb2
      refine ⟨a', b', ?_⟩
      have hu' : u = a' := by
        have haq : (2 : ℚ) * u = 2 * (a' : ℚ) := by push_cast at ha ⊢; exact ha
        linarith
      have hv' : v = b' := by
        have hbq : (2 : ℚ) * v = 2 * (b' : ℚ) := by push_cast at hb ⊢; exact hb
        linarith
      rw [hu', hv']
    · rw [ha0, hb1] at hmod4; contradiction
    · rw [ha1, hb0] at hmod4; contradiction
    · rw [ha1, hb1] at hmod4; contradiction
  · rintro ⟨a, b, rfl⟩
    refine (isIntegral_intCast a).add ((isIntegral_intCast b).mul ?_)
    refine ⟨X ^ 2 - C 15, monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [s0_sq]

private lemma conjF0_root_eq : eval₂ (Algebra.ofId L0 F0) (-1 - ω0) pF = 0 := by
  change eval₂ (algebraMap L0 F0) (-1 - ω0) (X ^ 2 + X + 1) = 0
  rw [eval₂_add, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one]
  linear_combination ω0_sq

private noncomputable def conjF0 : F0 →ₐ[L0] F0 :=
  AdjoinRoot.liftAlgHom pF (Algebra.ofId L0 F0) (-1 - ω0) conjF0_root_eq

private lemma conjF0_ω0 : conjF0 ω0 = -1 - ω0 := AdjoinRoot.liftAlgHom_root ..

private lemma conjF0_apply (a b : L0) :
    conjF0 (algebraMap L0 F0 a + algebraMap L0 F0 b * ω0) =
      algebraMap L0 F0 (a - b) - algebraMap L0 F0 b * ω0 := by
  simp only [map_add, map_mul, AlgHom.commutes, conjF0_ω0, map_sub]
  ring

private lemma sub_conjF0_ω0 : ω0 - conjF0 ω0 = 2 * ω0 + 1 := by
  rw [conjF0_ω0]; ring

private lemma two_ω0_add_one_sq : (2 * ω0 + 1) ^ 2 = -3 := by
  linear_combination 4 * ω0_sq

private lemma two_ω0_add_one_ne_zero : (2 * ω0 + 1) ≠ 0 := by
  intro h
  have h2 : (2 * ω0 + 1) ^ 2 = 0 := by rw [h, zero_pow (by decide)]
  rw [two_ω0_add_one_sq] at h2
  exact (by norm_num : (-3 : F0) ≠ 0) h2

private noncomputable def α0_F : F0 := (algebraMap L0 F0 s0 * (2 * ω0 + 1)) / 3

private lemma α0_F_sq : α0_F ^ 2 = -5 := by
  dsimp [α0_F]
  rw [div_pow, mul_pow, ← map_pow, s0_sq, two_ω0_add_one_sq, map_ofNat]
  norm_num

private lemma α0_F_mem : IsIntegral ℤ α0_F := by
  refine ⟨X ^ 2 + C 5, ?_, ?_⟩
  · monicity!
  · simp [α0_F_sq]

private lemma α0_F_sub_conj :
    α0_F - conjF0 α0_F = algebraMap L0 F0 (2 * s0 / 3) * (2 * ω0 + 1) := by
  have hdecomp : α0_F = algebraMap L0 F0 (s0 / 3) + algebraMap L0 F0 (2 * s0 / 3) * ω0 := by
    dsimp [α0_F]
    simp only [map_div₀, map_mul, map_ofNat]
    ring
  rw [hdecomp, conjF0_apply]
  simp only [map_sub, map_div₀, map_mul, map_ofNat]
  ring

private lemma ω0_mem : IsIntegral ℤ ω0 := by
  refine ⟨X ^ 2 + X + 1, ?_, ?_⟩
  · monicity!
  · simp [ω0_sq]

private lemma adjoin_sub_conj_dvd (α y : 𝓞 F0)
    (hy : y ∈ Algebra.adjoin (𝓞 L0) ({α} : Set (𝓞 F0))) :
    ∃ q : 𝓞 F0, (y : F0) - conjF0 (y : F0) = ((α : F0) - conjF0 (α : F0)) * (q : F0) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P, rfl⟩ := hy
  have h_eq : ∀ n : ℕ, ∃ q : 𝓞 F0,
      ((α : F0) ^ n - conjF0 (α : F0) ^ n) = ((α : F0) - conjF0 (α : F0)) * (q : F0) := by
    intro n
    have hgeom := geom_sum₂_mul (α : F0) (conjF0 (α : F0)) n
    have hconj_mem : IsIntegral ℤ (conjF0 (α : F0)) := IsIntegral.map conjF0 α.2
    let αc : 𝓞 F0 := ⟨conjF0 (α : F0), hconj_mem⟩
    refine ⟨∑ i ∈ Finset.range n, α ^ i * αc ^ (n - 1 - i), ?_⟩
    have hcoe_sum :
        ((∑ i ∈ Finset.range n, α ^ i * αc ^ (n - 1 - i) : 𝓞 F0) : F0) =
          ∑ i ∈ Finset.range n, (α : F0) ^ i * conjF0 (α : F0) ^ (n - 1 - i) := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, map_pow]
      rfl
    rw [hcoe_sum]
    linear_combination -hgeom
  choose qn hqn using h_eq
  refine ⟨∑ i ∈ P.support, algebraMap (𝓞 L0) (𝓞 F0) (P.coeff i) * qn i, ?_⟩
  have hP : ((Polynomial.aeval α P : 𝓞 F0) : F0) =
      ∑ i ∈ P.support, algebraMap L0 F0 (P.coeff i : L0) * (α : F0) ^ i := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    change ∑ i ∈ P.support,
        (algebraMap (𝓞 F0) F0 ((algebraMap (𝓞 L0) (𝓞 F0) (P.coeff i) * α ^ i : 𝓞 F0))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    rfl
  change ((Polynomial.aeval α P : 𝓞 F0) : F0) -
      conjF0 ((Polynomial.aeval α P : 𝓞 F0) : F0) = _
  rw [hP, map_sum]
  simp only [map_mul, map_pow, AlgHom.commutes]
  rw [← Finset.sum_sub_distrib]
  have hrhs :
      ((∑ i ∈ P.support, algebraMap (𝓞 L0) (𝓞 F0) (P.coeff i) * qn i : 𝓞 F0) : F0) =
        ∑ i ∈ P.support, algebraMap L0 F0 (P.coeff i : L0) * (qn i : F0) := by
    change algebraMap (𝓞 F0) F0 (∑ i ∈ P.support, algebraMap (𝓞 L0) (𝓞 F0) (P.coeff i) * qn i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    rfl
  rw [hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, hqn i]
  ring

private noncomputable def normL0 (u v : ℤ) : ℤ := u ^ 2 - 15 * v ^ 2

private lemma normL0_mul (u₁ v₁ u₂ v₂ : ℤ) :
    normL0 (u₁ * u₂ + 15 * v₁ * v₂) (u₁ * v₂ + v₁ * u₂) = normL0 u₁ v₁ * normL0 u₂ v₂ := by
  dsimp [normL0]; ring

private lemma L0_mul_coords (u₁ v₁ u₂ v₂ : ℤ) :
    (algebraMap ℚ L0 u₁ + algebraMap ℚ L0 v₁ * s0) *
        (algebraMap ℚ L0 u₂ + algebraMap ℚ L0 v₂ * s0) =
      algebraMap ℚ L0 ((u₁ * u₂ + 15 * v₁ * v₂ : ℤ) : ℚ) +
        algebraMap ℚ L0 ((u₁ * v₂ + v₁ * u₂ : ℤ) : ℚ) * s0 := by
  push_cast
  simp only [map_ofNat]
  calc (algebraMap ℚ L0 u₁ + algebraMap ℚ L0 v₁ * s0) *
        (algebraMap ℚ L0 u₂ + algebraMap ℚ L0 v₂ * s0)
      = algebraMap ℚ L0 u₁ * algebraMap ℚ L0 u₂ +
          algebraMap ℚ L0 v₁ * algebraMap ℚ L0 v₂ * s0 ^ 2 +
          (algebraMap ℚ L0 u₁ * algebraMap ℚ L0 v₂ +
            algebraMap ℚ L0 v₁ * algebraMap ℚ L0 u₂) * s0 := by ring
    _ = _ := by rw [s0_sq]; ring

private lemma normB_eq_nine {n : ℤ} (hn9 : n ∣ 9) (h3 : 3 ∣ n)
    (hmod5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) : n = 9 ∨ n = -9 := by
  have hle : n.natAbs ∣ 9 := Int.natAbs_dvd_natAbs.mpr hn9
  have h3nat : 3 ∣ n.natAbs := Int.natAbs_dvd_natAbs.mpr h3
  have hle9 : n.natAbs ≤ 9 := Nat.le_of_dvd (by decide) hle
  have h9 : n.natAbs = 9 := by
    interval_cases h : n.natAbs
    · simp_all
    · omega
    · omega
    · have h3abs : n = 3 ∨ n = -3 := by omega
      rcases h3abs with rfl | rfl <;> omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rfl
  omega

private theorem disproof_aux : ¬ (type_of% @OMA.S_mo_279919.main) := by
  intro hmain
  obtain ⟨α, hα⟩ := hmain 3 (by decide) (by decide) L0 L0_totally_real F0 ω0 ω0_prim
    F0_adjoin ω0_real_sum
  obtain ⟨a₀, b₀, hα_eq⟩ := F0_decomp (α : F0)
  have hconj_mem : IsIntegral ℤ (conjF0 (α : F0)) := IsIntegral.map conjF0 α.2
  have hα_sub : (α : F0) - conjF0 (α : F0) = algebraMap L0 F0 b₀ * (2 * ω0 + 1) := by
    rw [hα_eq, conjF0_apply, map_sub]
    ring
  have ht_mem : IsIntegral ℤ (2 * a₀ - b₀) := by
    have heq : algebraMap L0 F0 (2 * a₀ - b₀) = (α : F0) + conjF0 (α : F0) := by
      rw [hα_eq, conjF0_apply, map_sub, map_sub, map_mul, map_ofNat]
      ring
    have hint : IsIntegral ℤ (algebraMap L0 F0 (2 * a₀ - b₀)) := by
      rw [heq]; exact α.2.add hconj_mem
    exact (isIntegral_algebraMap_iff (algebraMap L0 F0).injective).mp hint
  have hn_mem : IsIntegral ℤ (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2) := by
    have heq : algebraMap L0 F0 (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2) = (α : F0) * conjF0 (α : F0) := by
      rw [hα_eq, conjF0_apply, map_add, map_sub, map_sub, map_pow, map_pow, map_mul]
      have hω2 : ω0 ^ 2 = -ω0 - 1 := by linear_combination ω0_sq
      calc algebraMap L0 F0 a₀ ^ 2 - algebraMap L0 F0 a₀ * algebraMap L0 F0 b₀ +
            algebraMap L0 F0 b₀ ^ 2
          = algebraMap L0 F0 a₀ ^ 2 +
              algebraMap L0 F0 a₀ * algebraMap L0 F0 b₀ * (-1) +
              algebraMap L0 F0 b₀ ^ 2 * (-ω0 - ω0 ^ 2) := by
            rw [hω2]; ring
        _ = _ := by ring
    have hint : IsIntegral ℤ (algebraMap L0 F0 (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2)) := by
      rw [heq]; exact α.2.mul hconj_mem
    exact (isIntegral_algebraMap_iff (algebraMap L0 F0).injective).mp hint
  have hB_mem : IsIntegral ℤ (3 * b₀) := by
    have heq : algebraMap L0 F0 (-3 * b₀) =
        ((α : F0) - conjF0 (α : F0)) * (2 * ω0 + 1) := by
      rw [hα_sub, mul_assoc, ← sq, two_ω0_add_one_sq, map_mul, map_neg, map_ofNat]
      ring
    have h2ω1 : IsIntegral ℤ (2 * ω0 + 1) :=
      ((isIntegral_natCast 2).mul ω0_mem).add (isIntegral_natCast 1)
    have hint : IsIntegral ℤ (algebraMap L0 F0 (-3 * b₀)) := by
      rw [heq]; exact (α.2.sub hconj_mem).mul h2ω1
    have hint' : IsIntegral ℤ (-3 * b₀) :=
      (isIntegral_algebraMap_iff (algebraMap L0 F0).injective).mp hint
    have hneg : 3 * b₀ = -(-3 * b₀) := by ring
    rw [hneg]
    exact hint'.neg
  let k_elem : L0 := 4 * (a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2) - (2 * a₀ - b₀) ^ 2
  have hk_mem : IsIntegral ℤ k_elem :=
    ((isIntegral_natCast 4).mul hn_mem).sub (ht_mem.pow 2)
  have hB_sq : (3 * b₀) ^ 2 = 3 * k_elem := by
    dsimp [k_elem]; ring
  let ω_int : 𝓞 F0 := ⟨ω0, ω0_mem⟩
  let α₀_int : 𝓞 F0 := ⟨α0_F, α0_F_mem⟩
  have hω_adj : ω_int ∈ Algebra.adjoin (𝓞 L0) ({α} : Set (𝓞 F0)) := by rw [hα]; trivial
  have hα₀_adj : α₀_int ∈ Algebra.adjoin (𝓞 L0) ({α} : Set (𝓞 F0)) := by rw [hα]; trivial
  obtain ⟨q₁, hq₁⟩ := adjoin_sub_conj_dvd α ω_int hω_adj
  obtain ⟨q₂, hq₂⟩ := adjoin_sub_conj_dvd α α₀_int hα₀_adj
  have hq₁_L : (q₁ : F0) ∈ Set.range (algebraMap L0 F0) := by
    change ω0 - conjF0 ω0 = ((α : F0) - conjF0 (α : F0)) * (q₁ : F0) at hq₁
    rw [sub_conjF0_ω0, hα_sub] at hq₁
    have hb0 : algebraMap L0 F0 b₀ ≠ 0 := by
      intro hb
      rw [hb, zero_mul, zero_mul] at hq₁
      exact two_ω0_add_one_ne_zero hq₁
    have hmul : algebraMap L0 F0 b₀ * (q₁ : F0) = 1 := by
      apply mul_right_cancel₀ two_ω0_add_one_ne_zero
      linear_combination -hq₁
    refine ⟨b₀⁻¹, ?_⟩
    have hinv : algebraMap L0 F0 b₀⁻¹ = (algebraMap L0 F0 b₀)⁻¹ := map_inv₀ _ _
    rw [hinv]
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  obtain ⟨q₁_L, hq₁_eq⟩ := hq₁_L
  have hq₁_mem : IsIntegral ℤ q₁_L := by
    have hint : IsIntegral ℤ (algebraMap L0 F0 q₁_L) := by rw [hq₁_eq]; exact q₁.2
    exact (isIntegral_algebraMap_iff (algebraMap L0 F0).injective).mp hint
  have hBq₁ : (3 * b₀) * q₁_L = 3 := by
    apply (algebraMap L0 F0).injective
    apply mul_right_cancel₀ two_ω0_add_one_ne_zero
    change ω0 - conjF0 ω0 = ((α : F0) - conjF0 (α : F0)) * (q₁ : F0) at hq₁
    rw [sub_conjF0_ω0, hα_sub, ← hq₁_eq] at hq₁
    simp only [map_mul, map_ofNat]
    linear_combination -3 * hq₁
  have hq₂_L : ∃ q₂_L : L0, algebraMap L0 F0 q₂_L = (q₂ : F0) := by
    change α0_F - conjF0 α0_F = ((α : F0) - conjF0 (α : F0)) * (q₂ : F0) at hq₂
    rw [α0_F_sub_conj, hα_sub] at hq₂
    have hb0 : algebraMap L0 F0 b₀ ≠ 0 := by
      intro hb
      rw [hb, zero_mul, zero_mul] at hq₂
      have hs0F : algebraMap L0 F0 (2 * s0 / 3) ≠ 0 := by
        intro h
        have hz : 2 * s0 / 3 = 0 := (algebraMap L0 F0).injective (by simpa using h)
        have hs0z : s0 = 0 := by linear_combination (3 / 2) * hz
        have h15 : (15 : L0) = 0 := by rw [← s0_sq, hs0z]; ring
        exact (by norm_num : (15 : L0) ≠ 0) h15
      exact mul_ne_zero hs0F two_ω0_add_one_ne_zero hq₂
    have hmul : algebraMap L0 F0 b₀ * (q₂ : F0) = algebraMap L0 F0 (2 * s0 / 3) := by
      apply mul_right_cancel₀ two_ω0_add_one_ne_zero
      linear_combination -hq₂
    refine ⟨(2 * s0 / 3) / b₀, ?_⟩
    rw [map_div₀, div_eq_iff hb0]
    linear_combination -hmul
  obtain ⟨q₂_L, hq₂_eq⟩ := hq₂_L
  have hq₂_mem : IsIntegral ℤ q₂_L := by
    have hint : IsIntegral ℤ (algebraMap L0 F0 q₂_L) := by rw [hq₂_eq]; exact q₂.2
    exact (isIntegral_algebraMap_iff (algebraMap L0 F0).injective).mp hint
  have hBq₂ : (3 * b₀) * q₂_L = 2 * s0 := by
    apply (algebraMap L0 F0).injective
    apply mul_right_cancel₀ two_ω0_add_one_ne_zero
    change α0_F - conjF0 α0_F = ((α : F0) - conjF0 (α : F0)) * (q₂ : F0) at hq₂
    rw [α0_F_sub_conj, hα_sub, ← hq₂_eq] at hq₂
    simp only [map_mul, map_ofNat]
    have h3 : (3 : F0) * ((algebraMap L0 F0 (2 * s0 / 3)) * (2 * ω0 + 1)) =
        (algebraMap L0 F0 (2 * s0)) * (2 * ω0 + 1) := by
      simp only [map_div₀, map_mul, map_ofNat]
      ring
    simp only [map_mul, map_ofNat] at h3 ⊢
    linear_combination -3 * hq₂ + h3
  obtain ⟨uB, vB, huB⟩ := (OL0_mem_iff _).mp hB_mem
  obtain ⟨uq1, vq1, huq1⟩ := (OL0_mem_iff _).mp hq₁_mem
  obtain ⟨uq2, vq2, huq2⟩ := (OL0_mem_iff _).mp hq₂_mem
  obtain ⟨uk, vk, huk⟩ := (OL0_mem_iff _).mp hk_mem
  have hnorm_B_q1 : normL0 uB vB * normL0 uq1 vq1 = 9 := by
    have hmulL := hBq₁
    rw [huB, huq1, L0_mul_coords] at hmulL
    have h3L : (3 : L0) = algebraMap ℚ L0 ((3 : ℤ) : ℚ) + algebraMap ℚ L0 ((0 : ℤ) : ℚ) * s0 := by
      simp
    rw [h3L] at hmulL
    obtain ⟨hc1, hc2⟩ := L0_unique hmulL
    have hc1z : uB * uq1 + 15 * vB * vq1 = 3 := by exact_mod_cast hc1
    have hc2z : uB * vq1 + vB * uq1 = 0 := by exact_mod_cast hc2
    rw [← normL0_mul, hc1z, hc2z]
    dsimp [normL0]
  have hnorm_B_sq : normL0 uB vB ^ 2 = 9 * normL0 uk vk := by
    have hsqL := hB_sq
    rw [sq, huB, huk, L0_mul_coords] at hsqL
    have h3k : 3 * (algebraMap ℚ L0 (uk : ℚ) + algebraMap ℚ L0 (vk : ℚ) * s0) =
        algebraMap ℚ L0 ((3 * uk : ℤ) : ℚ) + algebraMap ℚ L0 ((3 * vk : ℤ) : ℚ) * s0 := by
      push_cast; simp only [map_ofNat]; ring
    rw [h3k] at hsqL
    obtain ⟨hc1, hc2⟩ := L0_unique hsqL
    have hc1z : uB * uB + 15 * vB * vB = 3 * uk := by exact_mod_cast hc1
    have hc2z : uB * vB + vB * uB = 3 * vk := by exact_mod_cast hc2
    rw [sq, ← normL0_mul, hc1z, hc2z]
    dsimp [normL0]; ring
  have hmod5 : normL0 uB vB % 5 = 0 ∨ normL0 uB vB % 5 = 1 ∨ normL0 uB vB % 5 = 4 := by
    dsimp [normL0]
    have hsq5 : (uB ^ 2 - 15 * vB ^ 2) % 5 = (uB % 5) ^ 2 % 5 := by
      rw [Int.sub_emod, Int.mul_emod, show (15 : ℤ) % 5 = 0 from rfl, zero_mul,
        Int.zero_emod, sub_zero, Int.emod_emod, sq, sq, Int.mul_emod]
    rw [hsq5]
    have h1 := Int.emod_nonneg uB (by decide : (5 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos uB (by decide : (0 : ℤ) < 5)
    interval_cases (uB % 5) <;> decide
  have h3_dvd_normB : 3 ∣ normL0 uB vB := by
    have h3sq : (3 : ℤ) ∣ normL0 uB vB ^ 2 := ⟨3 * normL0 uk vk, by rw [hnorm_B_sq]; ring⟩
    have h3nat_sq : 3 ∣ (normL0 uB vB).natAbs ^ 2 := by
      have h1 := Int.natAbs_dvd_natAbs.mpr h3sq
      simpa [Int.natAbs_pow] using h1
    exact Int.natCast_dvd.mpr (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3nat_sq)
  have hdvd9 : normL0 uB vB ∣ 9 := ⟨normL0 uq1 vq1, hnorm_B_q1.symm⟩
  have hB_abs9 : normL0 uB vB = 9 ∨ normL0 uB vB = -9 :=
    normB_eq_nine hdvd9 h3_dvd_normB hmod5
  have hq1_unit : normL0 uq1 vq1 = 1 ∨ normL0 uq1 vq1 = -1 := by
    rcases hB_abs9 with h9 | hm9
    · left; rw [h9] at hnorm_B_q1; linarith
    · right; rw [hm9] at hnorm_B_q1; linarith
  have h3q2 : (3 : L0) * q₂_L = 2 * s0 * q₁_L := by
    calc (3 : L0) * q₂_L = ((3 * b₀) * q₁_L) * q₂_L := by rw [hBq₁]
      _ = ((3 * b₀) * q₂_L) * q₁_L := by ring
      _ = 2 * s0 * q₁_L := by rw [hBq₂]
  let q1_conj : L0 := algebraMap ℚ L0 uq1 - algebraMap ℚ L0 vq1 * s0
  have hq1_prod : q₁_L * q1_conj = algebraMap ℚ L0 (normL0 uq1 vq1 : ℚ) := by
    rw [huq1]
    dsimp [q1_conj, normL0]
    push_cast
    calc (algebraMap ℚ L0 uq1 + algebraMap ℚ L0 vq1 * s0) *
          (algebraMap ℚ L0 uq1 - algebraMap ℚ L0 vq1 * s0)
        = algebraMap ℚ L0 uq1 ^ 2 - algebraMap ℚ L0 vq1 ^ 2 * s0 ^ 2 := by ring
      _ = _ := by rw [s0_sq]; norm_num; ring
  have h3_eq : (3 : L0) * (q₂_L * q1_conj) = algebraMap ℚ L0 (normL0 uq1 vq1 : ℚ) * (2 * s0) := by
    calc (3 : L0) * (q₂_L * q1_conj) = ((3 : L0) * q₂_L) * q1_conj := by ring
      _ = (2 * s0 * q₁_L) * q1_conj := by rw [h3q2]
      _ = (q₁_L * q1_conj) * (2 * s0) := by ring
      _ = algebraMap ℚ L0 (normL0 uq1 vq1 : ℚ) * (2 * s0) := by rw [hq1_prod]
  have hprod_coords : q₂_L * q1_conj =
      algebraMap ℚ L0 ((uq2 * uq1 - 15 * vq2 * vq1 : ℤ) : ℚ) +
        algebraMap ℚ L0 ((vq2 * uq1 - uq2 * vq1 : ℤ) : ℚ) * s0 := by
    rw [huq2]
    dsimp [q1_conj]
    have hq1c : algebraMap ℚ L0 uq1 - algebraMap ℚ L0 vq1 * s0 =
        algebraMap ℚ L0 (uq1 : ℚ) + algebraMap ℚ L0 ((-vq1 : ℤ) : ℚ) * s0 := by
      simp; ring
    rw [hq1c, L0_mul_coords]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hprod_coords] at h3_eq
  have h_lhs : (3 : L0) * (algebraMap ℚ L0 ((uq2 * uq1 - 15 * vq2 * vq1 : ℤ) : ℚ) +
        algebraMap ℚ L0 ((vq2 * uq1 - uq2 * vq1 : ℤ) : ℚ) * s0) =
      algebraMap ℚ L0 ((3 * (uq2 * uq1 - 15 * vq2 * vq1) : ℤ) : ℚ) +
        algebraMap ℚ L0 ((3 * (vq2 * uq1 - uq2 * vq1) : ℤ) : ℚ) * s0 := by
    push_cast; simp only [map_ofNat]; ring
  have h_rhs : algebraMap ℚ L0 (normL0 uq1 vq1 : ℚ) * (2 * s0) =
      algebraMap ℚ L0 ((0 : ℤ) : ℚ) +
        algebraMap ℚ L0 ((2 * normL0 uq1 vq1 : ℤ) : ℚ) * s0 := by
    push_cast; simp only [map_ofNat]; ring
  rw [h_lhs, h_rhs] at h3_eq
  obtain ⟨_, hcoeff⟩ := L0_unique h3_eq
  have hcz : 3 * (vq2 * uq1 - uq2 * vq1) = 2 * normL0 uq1 vq1 := by exact_mod_cast hcoeff
  rcases hq1_unit with hu | hu <;> omega

end OMA.Mo279919

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279919.main) :=
  OMA.Mo279919.disproof_aux
