import OMAStatements.S_arxiv_2412_03507
import Mathlib

/-!
Proof of Conjectures 4.1 to 4.4, 5.1 and 5.2 of arXiv:2412.03507.

Write `γ = τ(ζ) - σ(ζ) = ζ^u (ζ^w - 1)` with `w = v - u`. The matrix `A` is the matrix of
multiplication by `γ` in the basis `1, ζ, …, ζ^(φ(n)-1)`, so `det A = N(γ) = ± N(η - 1)` where
`η = ζ^w` is a primitive `d`-th root of unity. Through the tower `ℚ ⊆ ℚ(η) ⊆ K`,
`|N(η - 1)| = Φ_d(1)^[K : ℚ(η)]` with `[K : ℚ(η)] = φ(n)/φ(d)`. The cases of the conjectures are
exactly `d = 2^(r-e₁)` (giving `2^(2^e₁ (p-1))`), `d = p` (giving `p^(2^(r-1))`),
`d = 2^(r-e₁) p` (not a prime power, `Φ_d(1) = 1`, so `γ` is a unit) and, for `n = p^k`,
`d = p^(k-e₁)` (giving `p^(p^e₁)`).

A `(σ, τ)`-derivation is determined by its value at `ζ`, so `D` is inner iff `D ζ = γ β` for some
`β ∈ O_K`, i.e. iff `A X = C` has an integer solution, i.e. iff `det A` (equivalently `|det A|`)
divides every entry of `Adj(A) C`. Since `η - 1` divides `Φ_d(1) = ∏ (1 - μ)` (product over the
primitive `d`-th roots `μ`), `γ` divides `2`, resp. `p`, so `D` is inner as soon as `2`, resp. `p`,
divides every `c_i`. Finally `x ↦ (τ x - σ x) / γ` is a `(σ, τ)`-derivation with value `1` at
`ζ`; it is not inner when `γ` is not a unit, i.e. when `|det A| ≠ 1`.
-/

open NumberField Polynomial Matrix

namespace OMA.P_arxiv_2412_03507

open OMA.S_arxiv_2412_03507

section core

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma map_expand (b : Module.Basis (Fin N) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    (φ : 𝓞 K →+* 𝓞 K) (x : 𝓞 K) :
    φ x = ∑ i, b.repr x i • (φ ζ) ^ (i : ℕ) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_zsmul, hb, map_pow]

lemma ne_at_zeta (b : Module.Basis (Fin N) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    {σ τ : 𝓞 K →+* 𝓞 K} (hστ : σ ≠ τ) : τ ζ - σ ζ ≠ 0 := by
  intro h
  apply hστ
  ext x
  rw [map_expand b hb σ x, map_expand b hb τ x, sub_eq_zero.mp h]

lemma gamma_dvd (b : Module.Basis (Fin N) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    (σ τ : 𝓞 K →+* 𝓞 K) (x : 𝓞 K) : τ ζ - σ ζ ∣ τ x - σ x := by
  rw [map_expand b hb σ x, map_expand b hb τ x, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← smul_sub, zsmul_eq_mul]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _

/-- Everything about `A` that only depends on `Q = |N(τ ζ - σ ζ)|`. -/
theorem core (b : Module.Basis (Fin N) ℤ (𝓞 K)) {ζ : 𝓞 K} (hb : ∀ i, b i = ζ ^ (i : ℕ))
    (σ τ : 𝓞 K →+* 𝓞 K) (hστ : σ ≠ τ) (Q : ℕ)
    (hQ : (Algebra.norm ℤ (τ ζ - σ ζ)).natAbs = Q)
    (A : Matrix (Fin N) (Fin N) ℤ) (hA : ∀ i j, A i j = b.repr ((τ ζ - σ ζ) * ζ ^ (j : ℕ)) i) :
    A.det.natAbs = Q ∧
    (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      (IsInnerSigmaTau σ τ D ↔ ∀ i, (Q : ℤ) ∣ (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
    (∀ q : ℤ, (τ ζ - σ ζ) ∣ (q : 𝓞 K) → ∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      (∀ i, q ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
    (Q ≠ 1 → ∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D) := by
  set γ := τ ζ - σ ζ with hγdef
  have hA' : A = Algebra.leftMulMatrix b γ := by
    ext i j
    rw [hA, Algebra.leftMulMatrix_eq_repr_mul, hb]
  have hdet : A.det = Algebra.norm ℤ γ := by rw [hA', ← Algebra.norm_eq_matrix_det]
  have hdetQ : A.det.natAbs = Q := by rw [hdet, hQ]
  have hγ0 : γ ≠ 0 := ne_at_zeta b hb hστ
  have hd0 : A.det ≠ 0 := by
    rw [hdet]
    intro h
    exact hγ0 ((Algebra.norm_eq_zero_iff (R := ℤ)).mp h)
  -- uniqueness of a (σ,τ)-derivation with given value at ζ
  have uniq : ∀ D E : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      IsSigmaTauDerivation σ τ E → D ζ = E ζ → D = E := by
    intro D E hD hE hDE
    have one : ∀ F : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ F → F 1 = 0 := by
      intro F hF
      have h := hF 1 1
      rw [mul_one, τ.map_one, σ.map_one, mul_one, one_mul] at h
      have : F 1 + F 1 = F 1 + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel this
    have hpow : ∀ n : ℕ, D (ζ ^ n) = E (ζ ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero, one D hD, one E hE]
      | succ n ih => rw [pow_succ, hD, hE, ih, hDE]
    apply b.ext
    intro i
    rw [hb]
    exact hpow _
  have innerD : ∀ β : 𝓞 K, ∃ E : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ E ∧
      ∀ a, E a = β * τ a - σ a * β := by
    intro β
    refine ⟨LinearMap.mulLeft ℤ β ∘ₗ
      (τ.toIntAlgHom.toLinearMap - σ.toIntAlgHom.toLinearMap), ?_, ?_⟩
    · intro a c
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
        AlgHom.toLinearMap_apply, RingHom.toIntAlgHom_apply, LinearMap.mulLeft_apply, map_mul]
      ring
    · intro a
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
        AlgHom.toLinearMap_apply, RingHom.toIntAlgHom_apply, LinearMap.mulLeft_apply]
      ring
  have innerIff : ∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      (IsInnerSigmaTau σ τ D ↔ ∃ β : 𝓞 K, D ζ = γ * β) := by
    intro D hD
    constructor
    · rintro ⟨β, hβ⟩
      exact ⟨β, by rw [hβ ζ, hγdef]; ring⟩
    · rintro ⟨β, hβ⟩
      obtain ⟨E, hE, hEa⟩ := innerD β
      refine ⟨β, fun a => ?_⟩
      rw [uniq D E hD hE (by rw [hβ, hEa, hγdef]; ring), hEa]
  have mulRepr : ∀ β : 𝓞 K, A *ᵥ (b.repr β) = b.repr (γ * β) := by
    intro β
    rw [hA']
    exact Algebra.leftMulMatrix_mulVec_repr b γ β
  have adjA : A.adjugate * A = A.det • (1 : Matrix _ _ ℤ) := Matrix.adjugate_mul A
  have Aadj : A * A.adjugate = A.det • (1 : Matrix _ _ ℤ) := Matrix.mul_adjugate A
  have solveIff : ∀ C : Fin N → ℤ,
      (∃ X, A *ᵥ X = C) ↔ ∀ i, A.det ∣ (A.adjugate *ᵥ C) i := by
    intro C
    constructor
    · rintro ⟨X, rfl⟩ i
      rw [Matrix.mulVec_mulVec, adjA, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact ⟨X i, rfl⟩
    · intro h
      refine ⟨fun i => (A.adjugate *ᵥ C) i / A.det, ?_⟩
      have hX : A.det • (fun i => (A.adjugate *ᵥ C) i / A.det) = A.adjugate *ᵥ C := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul]
        exact Int.mul_ediv_cancel' (h i)
      have h2 : A.det • (A *ᵥ (fun i => (A.adjugate *ᵥ C) i / A.det)) = A.det • C := by
        rw [← Matrix.mulVec_smul, hX, Matrix.mulVec_mulVec, Aadj, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      exact smul_right_injective _ hd0 h2
  have mainIff : ∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
      (IsInnerSigmaTau σ τ D ↔
        ∀ i, (Q : ℤ) ∣ (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i) := by
    intro D hD
    have hQdvd : ∀ x : ℤ, (Q : ℤ) ∣ x ↔ A.det ∣ x := by
      intro x
      rw [← hdetQ]
      exact Int.natAbs_dvd
    simp only [hQdvd]
    rw [innerIff D hD, ← solveIff]
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨b.repr β, ?_⟩
      rw [mulRepr, ← hβ]
    · rintro ⟨X, hX⟩
      refine ⟨b.equivFun.symm X, ?_⟩
      have : (b.repr (b.equivFun.symm X) : Fin N → ℤ) = X :=
        (b.equivFun_apply _).symm.trans (b.equivFun.apply_symm_apply X)
      apply b.repr.injective
      apply DFunLike.coe_injective
      rw [← mulRepr, this, hX]
  refine ⟨hdetQ, mainIff, ?_, ?_⟩
  · intro q hq D hD hdiv
    rw [innerIff D hD]
    have : γ ∣ D ζ := by
      rw [← b.sum_repr (D ζ)]
      apply Finset.dvd_sum
      intro i _
      obtain ⟨c, hc⟩ := hdiv i
      rw [hc, zsmul_eq_mul]
      push_cast
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hq _) _
    exact this
  · intro hQ1
    have hdiv : ∀ x, γ ∣ τ x - σ x := gamma_dvd b hb σ τ
    let q : 𝓞 K → 𝓞 K := fun x => Classical.choose (hdiv x)
    have hq : ∀ x, τ x - σ x = γ * q x := fun x => Classical.choose_spec (hdiv x)
    have qeq : ∀ x y, γ * x = γ * y → x = y := fun x y h => mul_left_cancel₀ hγ0 h
    let Dadd : 𝓞 K →+ 𝓞 K :=
      { toFun := q
        map_zero' := qeq _ _ (by rw [← hq, map_zero, map_zero, sub_zero, mul_zero])
        map_add' := fun x y => qeq _ _ (by rw [← hq, mul_add, ← hq, ← hq, map_add, map_add]; ring) }
    let D : 𝓞 K →ₗ[ℤ] 𝓞 K := Dadd.toIntLinearMap
    have hDx : ∀ x, D x = q x := fun x => rfl
    refine ⟨D, ?_, ?_⟩
    · intro a c
      rw [hDx, hDx, hDx]
      apply qeq
      rw [← hq, map_mul, map_mul]
      have ha := hq a
      have hc := hq c
      calc τ a * τ c - σ a * σ c = (τ a - σ a) * τ c + σ a * (τ c - σ c) := by ring
        _ = γ * (q a * τ c + σ a * q c) := by rw [ha, hc]; ring
    · rintro ⟨β, hβ⟩
      have hζ1 : q ζ = 1 := qeq _ _ (by rw [← hq, mul_one])
      have h := hβ ζ
      rw [hDx, hζ1] at h
      have hu : IsUnit γ := by
        refine IsUnit.of_mul_eq_one β ?_
        rw [h, hγdef]; ring
      have hun : IsUnit (Algebra.norm ℤ γ) := hu.map _
      rw [Int.isUnit_iff_natAbs_eq, hQ] at hun
      exact hQ1 hun

end core

/-- `η - 1` divides `Φ_d(1)` for a primitive `d`-th root of unity `η` in a domain. -/
lemma sub_one_dvd_eval {R : Type} [CommRing R] [IsDomain R] {η : R} {d : ℕ} (hd : 0 < d)
    (hη : IsPrimitiveRoot η d) : η - 1 ∣ ((eval 1 (cyclotomic d ℤ) : ℤ) : R) := by
  have h1 : ((eval 1 (cyclotomic d ℤ) : ℤ) : R) = eval 1 (cyclotomic d R) := by
    rw [← map_cyclotomic_int d R, eval_map, eval₂_at_one]
    rfl
  rw [h1, cyclotomic_eq_prod_X_sub_primitiveRoots hη, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hm : η ∈ primitiveRoots d R := (mem_primitiveRoots hd).2 hη
  exact dvd_trans ⟨-1, by ring⟩ (Finset.dvd_prod_of_mem _ hm)

/-- `|N_{K/ℚ}(η - 1)| = Φ_d(1)^[K : ℚ(η)]` for a primitive `d`-th root of unity `η` in the
`n`-th cyclotomic field. -/
lemma abs_norm_sub_one {K : Type} [Field K] [NumberField K] {n d t q : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] {η : K} (hη : IsPrimitiveRoot η d) (hd : 2 ≤ d)
    (hq : eval 1 (cyclotomic d ℤ) = q) (ht : d.totient * t = n.totient) :
    |Algebra.norm ℚ (η - 1)| = (q : ℚ) ^ t := by
  have hK : Module.finrank ℚ K = n.totient :=
    IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (NeZero.pos n))
  rcases (show d = 2 ∨ 2 < d by omega) with h2 | h2
  · subst h2
    have hη1 : η = -1 := hη.eq_neg_one_of_two_right
    have ht' : t = n.totient := by simpa using ht
    have hq2 : q = 2 := by
      have : eval 1 (cyclotomic 2 ℤ) = 2 := by simp [cyclotomic_two]
      omega
    rw [hη1, show (-1 : K) - 1 = algebraMap ℚ K (-2) by simp; norm_num, Algebra.norm_algebraMap,
      hK, ← ht', hq2, abs_pow]
    norm_num
  · haveI : NeZero d := ⟨by omega⟩
    set F := IntermediateField.adjoin ℚ {η} with hF
    have : IsCyclotomicExtension {d} ℚ F := hη.intermediateField_adjoin_isCyclotomicExtension ℚ
    set g : F := IntermediateField.AdjoinSimple.gen ℚ η with hg
    have hgη : algebraMap F K g = η := IntermediateField.AdjoinSimple.algebraMap_gen ℚ η
    have hgp : IsPrimitiveRoot g d := by
      rw [← hgη] at hη
      exact hη.of_map_of_injective (algebraMap F K).injective
    have hFr : Module.finrank ℚ F = d.totient :=
      IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat (by omega))
    have htow : Module.finrank ℚ F * Module.finrank F K = Module.finrank ℚ K :=
      Module.finrank_mul_finrank ℚ F K
    have hFK : Module.finrank F K = t := by
      rw [hFr, hK, ← ht] at htow
      exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 (by omega)) htow
    have hng : Algebra.norm ℚ (g - 1) = (q : ℚ) := by
      rw [hgp.sub_one_norm_eq_eval_cyclotomic h2 (cyclotomic.irreducible_rat (by omega)), hq]
      simp
    have : η - 1 = algebraMap F K (g - 1) := by rw [map_sub, hgη, map_one]
    rw [this, ← Algebra.norm_norm (S := F), Algebra.norm_algebraMap, map_pow, hng, hFK]
    rw [abs_of_nonneg (by positivity)]

/-- `|N(ζ^v - ζ^u)| = Φ_d(1)^t` in `𝓞 K` when `v = u + w` and `ζ^w` is a primitive `d`-th root. -/
lemma natAbs_norm_gamma {K : Type} [Field K] [NumberField K] {n d t q : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ n) (u w : ℕ)
    (hη : IsPrimitiveRoot (ζ ^ w) d) (hd : 2 ≤ d)
    (hq : eval 1 (cyclotomic d ℤ) = q) (ht : d.totient * t = n.totient) :
    (Algebra.norm ℤ (ζ ^ (u + w) - ζ ^ u)).natAbs = q ^ t := by
  have hfac : ζ ^ (u + w) - ζ ^ u = ζ ^ u * (ζ ^ w - 1) := by ring
  have hunit : IsUnit (ζ ^ u) := (hζ.isUnit (NeZero.ne n)).pow u
  have hu1 : (Algebra.norm ℤ (ζ ^ u)).natAbs = 1 :=
    Int.isUnit_iff_natAbs_eq.mp (hunit.map _)
  rw [hfac, map_mul, Int.natAbs_mul, hu1, one_mul]
  have hηK : IsPrimitiveRoot (((ζ : 𝓞 K) : K) ^ w) d := by
    have := hη.map_of_injective (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
    simpa using this
  have key := abs_norm_sub_one (n := n) hηK hd hq ht
  have hx : ((Algebra.norm ℤ (ζ ^ w - 1) : ℤ) : ℚ) = Algebra.norm ℚ (((ζ : 𝓞 K) : K) ^ w - 1) := by
    rw [Algebra.coe_norm_int]
    push_cast
    rfl
  have hc : (((Algebra.norm ℤ (ζ ^ w - 1)).natAbs : ℕ) : ℚ) = (q : ℚ) ^ t := by
    have e : (((Algebra.norm ℤ (ζ ^ w - 1)).natAbs : ℕ) : ℚ) =
        |((Algebra.norm ℤ (ζ ^ w - 1) : ℤ) : ℚ)| := by simp
    rw [e, hx, key]
  exact_mod_cast hc

lemma exists_basis {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] (ζ : 𝓞 K) (hζ : IsPrimitiveRoot ζ n) :
    ∃ b : Module.Basis (Fin n.totient) ℤ (𝓞 K), ∀ i, b i = ζ ^ (i : ℕ) := by
  have hζK : IsPrimitiveRoot (ζ : K) n :=
    hζ.map_of_injective (f := algebraMap (𝓞 K) K) RingOfIntegers.coe_injective
  let pb := hζK.integralPowerBasis
  have hdim : pb.dim = n.totient := by
    simp only [pb, IsPrimitiveRoot.integralPowerBasis_dim]
  refine ⟨pb.basis.reindex (finCongr hdim), fun i => ?_⟩
  rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
  simp only [pb, IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

end OMA.P_arxiv_2412_03507

namespace OMA.P_arxiv_2412_03507

open OMA.S_arxiv_2412_03507 NumberField Polynomial Matrix

/-- `γ = ζ^(u+w) - ζ^u` divides `Φ_d(1)` when `ζ^w` is a primitive `d`-th root of unity. -/
lemma gamma_dvd_eval {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : 𝓞 K}
    (hζ : IsPrimitiveRoot ζ n) (u w d : ℕ) (hd : 0 < d) (hη : IsPrimitiveRoot (ζ ^ w) d) :
    ζ ^ (u + w) - ζ ^ u ∣ ((eval 1 (cyclotomic d ℤ) : ℤ) : 𝓞 K) := by
  have hunit : IsUnit (ζ ^ u) := (hζ.isUnit (NeZero.ne n)).pow u
  rw [show ζ ^ (u + w) - ζ ^ u = ζ ^ u * (ζ ^ w - 1) by ring, hunit.mul_left_dvd]
  exact sub_one_dvd_eval hd hη

lemma coprime_two_of_odd {x : ℕ} (h : ¬ 2 ∣ x) : x.Coprime 2 :=
  ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h).symm

theorem part1 : ∀ (r p : ℕ), 1 ≤ r → p.Prime → p ≠ 2 →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {2 ^ r * p} ℚ K]
        (ζ : 𝓞 K), IsPrimitiveRoot ζ (2 ^ r * p) →
        (∃ b : Module.Basis (Fin (Nat.totient (2 ^ r * p))) ℤ (𝓞 K),
          ∀ i, b i = ζ ^ (i : ℕ)) ∧
        ∀ (b : Module.Basis (Fin (Nat.totient (2 ^ r * p))) ℤ (𝓞 K)),
          (∀ i, b i = ζ ^ (i : ℕ)) →
        ∀ (σ τ : 𝓞 K →+* 𝓞 K) (u v : ℕ), σ ≠ τ →
          u < 2 ^ r * p → v < 2 ^ r * p → u.Coprime (2 ^ r * p) → v.Coprime (2 ^ r * p) →
          σ ζ = ζ ^ u → τ ζ = ζ ^ v →
        ∀ e₁ e₂ m : ℕ, 0 < m → ¬ 2 ∣ m → ¬ p ∣ m → (v : ℤ) - u = 2 ^ e₁ * p ^ e₂ * m →
          let A : Matrix (Fin (Nat.totient (2 ^ r * p))) (Fin (Nat.totient (2 ^ r * p))) ℤ :=
            fun i j => b.repr ((τ ζ - σ ζ) * ζ ^ (j : ℕ)) i
          ((1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂) →
            A.det.natAbs = 2 ^ (2 ^ e₁ * (p - 1)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (IsInnerSigmaTau σ τ D ↔
                ∀ i, (2 ^ (2 ^ e₁ * (p - 1)) : ℤ) ∣
                  (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, (2 ^ (2 ^ e₁ * (p - 1)) : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, (2 : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D)) ∧
          ((r ≤ e₁ ∧ e₂ = 0) →
            A.det.natAbs = p ^ (2 ^ (r - 1)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (IsInnerSigmaTau σ τ D ↔
                ∀ i, ((p : ℤ) ^ (2 ^ (r - 1))) ∣
                  (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, ((p : ℤ) ^ (2 ^ (r - 1))) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
              (∀ i, (p : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
            (∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D)) ∧
          (¬ (1 ≤ e₁ ∧ e₁ ≤ r - 1 ∧ 1 ≤ e₂) → ¬ (r ≤ e₁ ∧ e₂ = 0) →
            A.det.natAbs = 1 ∧
            ∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D → IsInnerSigmaTau σ τ D) := by
  intro r p hr hp hp2 K _ _ _ ζ hζ
  have hp0 : 0 < p := hp.pos
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  haveI : NeZero (2 ^ r * p) := ⟨by positivity⟩
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨exists_basis ζ hζ, ?_⟩
  intro b hb σ τ u v hστ hu hv hcu hcv hσ hτ e₁ e₂ m hm hm2 hmp hvu A
  have hpos : (0 : ℤ) < 2 ^ e₁ * p ^ e₂ * m := by positivity
  obtain ⟨w, rfl⟩ : ∃ w, v = u + w := ⟨v - u, by omega⟩
  have hw : w = 2 ^ e₁ * p ^ e₂ * m := by
    have : (w : ℤ) = 2 ^ e₁ * p ^ e₂ * m := by push_cast at hvu ⊢; linarith
    exact_mod_cast this
  have hw0 : 0 < w := by rw [hw]; positivity
  have hwn : w < 2 ^ r * p := by omega
  have hγ : τ ζ - σ ζ = ζ ^ (u + w) - ζ ^ u := by rw [hσ, hτ]
  have hcore := fun Q (hQ : (Algebra.norm ℤ (ζ ^ (u + w) - ζ ^ u)).natAbs = Q) =>
    core b hb σ τ hστ Q (by rw [hγ]; exact hQ) A (fun i j => rfl)
  have hgd := fun d (hd : 0 < d) (hη : IsPrimitiveRoot (ζ ^ w) d) => by
    have := gamma_dvd_eval hζ u w d hd hη
    rw [← hγ] at this
    exact this
  -- parity: u, u + w odd, so w even, so e₁ ≥ 1
  have h2n : 2 ∣ 2 ^ r * p := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) p
  have hu2 : ¬ 2 ∣ u := fun h => by
    have := Nat.Coprime.coprime_dvd_right h2n hcu
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
    exact this h
  have hv2 : ¬ 2 ∣ u + w := fun h => by
    have := Nat.Coprime.coprime_dvd_right h2n hcv
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
    exact this h
  have hw2 : 2 ∣ w := by omega
  have hp2' : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
  have hm2' : m.Coprime 2 := coprime_two_of_odd hm2
  have hmp' : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hmp).symm
  have he1 : 1 ≤ e₁ := by
    by_contra h0
    have h0 : e₁ = 0 := by omega
    rw [hw, h0, pow_zero, one_mul] at hw2
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 hw2 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow h)
      omega
    · exact hm2 h
  have htot : (2 ^ r * p).totient = 2 ^ (r - 1) * (p - 1) := by
    rw [Nat.totient_mul (Nat.Coprime.pow_left _ hp2'.symm), Nat.totient_prime_pow Nat.prime_two
      (by omega), Nat.totient_prime hp]
    simp
  refine ⟨?_, ?_, ?_⟩
  · -- case (i)
    rintro ⟨h1, h2, h3⟩
    have hsplit : 2 ^ r * p = (2 ^ e₁ * p) * 2 ^ (r - e₁) := by
      rw [show 2 ^ r = 2 ^ e₁ * 2 ^ (r - e₁) by rw [← pow_add]; congr 1; omega]; ring
    have hη0 : IsPrimitiveRoot (ζ ^ (2 ^ e₁ * p)) (2 ^ (r - e₁)) := hζ.pow (by positivity) hsplit
    have hcop : (p ^ (e₂ - 1) * m).Coprime (2 ^ (r - e₁)) :=
      Nat.Coprime.pow_right _ (Nat.Coprime.mul (Nat.Coprime.pow_left _ hp2') hm2')
    have hη : IsPrimitiveRoot (ζ ^ w) (2 ^ (r - e₁)) := by
      have := hη0.pow_of_coprime _ hcop
      rw [← pow_mul] at this
      convert this using 2
      rw [hw, show p ^ e₂ = p * p ^ (e₂ - 1) by rw [← pow_succ']; congr 1; omega]
      ring
    have hq : eval 1 (cyclotomic (2 ^ (r - e₁)) ℤ) = ((2 : ℕ) : ℤ) := by
      rw [show r - e₁ = (r - e₁ - 1) + 1 by omega, eval_one_cyclotomic_prime_pow]
    have ht : (2 ^ (r - e₁)).totient * (2 ^ e₁ * (p - 1)) = (2 ^ r * p).totient := by
      rw [htot, Nat.totient_prime_pow Nat.prime_two (by omega)]
      rw [show 2 ^ (r - 1) = 2 ^ (r - e₁ - 1) * 2 ^ e₁ by rw [← pow_add]; congr 1; omega]
      ring
    have hd2 : 2 ≤ 2 ^ (r - e₁) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r - e₁) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hQ := natAbs_norm_gamma hζ u w hη hd2 hq ht
    obtain ⟨c1, c2, c3, c4⟩ := hcore _ hQ
    have hdv := hgd _ (by positivity) hη
    rw [hq] at hdv
    have hex : 2 ^ e₁ * (p - 1) ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
    refine ⟨c1, ?_, ?_, ?_, c4 ?_⟩
    · intro D hD
      rw [c2 D hD]
      push_cast
      rfl
    · intro D hD hdiv
      exact c3 2 (by exact_mod_cast hdv) D hD
        (fun i => dvd_trans (dvd_pow_self 2 hex) (hdiv i))
    · intro D hD hdiv
      exact c3 2 (by exact_mod_cast hdv) D hD hdiv
    · exact (Nat.one_lt_two_pow hex).ne'
  · -- case (ii)
    rintro ⟨h1, h2⟩
    have hη0 : IsPrimitiveRoot (ζ ^ (2 ^ r)) p := hζ.pow (by positivity) rfl
    have hcop : (2 ^ (e₁ - r) * m).Coprime p :=
      Nat.Coprime.mul (Nat.Coprime.pow_left _ hp2'.symm) hmp'
    have hη : IsPrimitiveRoot (ζ ^ w) p := by
      have := hη0.pow_of_coprime _ hcop
      rw [← pow_mul] at this
      convert this using 2
      rw [hw, h2, pow_zero, mul_one, ← mul_assoc, ← pow_add]
      congr 2
      omega
    have hq : eval 1 (cyclotomic p ℤ) = (p : ℤ) := eval_one_cyclotomic_prime
    have ht : p.totient * 2 ^ (r - 1) = (2 ^ r * p).totient := by
      rw [htot, Nat.totient_prime hp]; ring
    have hQ := natAbs_norm_gamma hζ u w hη hp.two_le hq ht
    obtain ⟨c1, c2, c3, c4⟩ := hcore _ hQ
    have hdv := hgd _ hp0 hη
    rw [hq] at hdv
    have hex : 2 ^ (r - 1) ≠ 0 := by positivity
    refine ⟨c1, ?_, ?_, ?_, c4 ?_⟩
    · intro D hD
      rw [c2 D hD]
      push_cast
      rfl
    · intro D hD hdiv
      exact c3 p hdv D hD (fun i => dvd_trans (dvd_pow_self (p : ℤ) hex) (hdiv i))
    · intro D hD hdiv
      exact c3 p hdv D hD hdiv
    · exact (Nat.one_lt_pow hex hp.one_lt).ne'
  · -- case (iii)
    intro hn1 hn2
    have hlt : e₁ < r := by
      by_contra hge
      have he2 : 1 ≤ e₂ := by
        by_contra h0
        exact hn2 ⟨by omega, by omega⟩
      have : 2 ^ r * p ∣ w := by
        rw [hw]
        refine Dvd.intro (2 ^ (e₁ - r) * p ^ (e₂ - 1) * m) ?_
        rw [show 2 ^ e₁ = 2 ^ r * 2 ^ (e₁ - r) by rw [← pow_add]; congr 1; omega,
          show p ^ e₂ = p * p ^ (e₂ - 1) by rw [← pow_succ']; congr 1; omega]
        ring
      have := Nat.le_of_dvd hw0 this
      omega
    have he2 : e₂ = 0 := by
      by_contra h0
      exact hn1 ⟨he1, by omega, by omega⟩
    have hsplit : 2 ^ r * p = 2 ^ e₁ * (2 ^ (r - e₁) * p) := by
      rw [show 2 ^ r = 2 ^ e₁ * 2 ^ (r - e₁) by rw [← pow_add]; congr 1; omega]; ring
    have hη0 : IsPrimitiveRoot (ζ ^ (2 ^ e₁)) (2 ^ (r - e₁) * p) := hζ.pow (by positivity) hsplit
    have hcop : m.Coprime (2 ^ (r - e₁) * p) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hm2') hmp'
    have hη : IsPrimitiveRoot (ζ ^ w) (2 ^ (r - e₁) * p) := by
      have := hη0.pow_of_coprime _ hcop
      rw [← pow_mul] at this
      convert this using 2
      rw [hw, he2, pow_zero, mul_one]
    have hq : eval 1 (cyclotomic (2 ^ (r - e₁) * p) ℤ) = 1 := by
      apply eval_one_cyclotomic_not_prime_pow
      intro q hq k hk
      have h2q : 2 ∣ q ^ k := by
        rw [hk]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) p
      have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
        (Nat.prime_two.dvd_of_dvd_pow h2q)).symm
      subst hq2
      have hpk : p ∣ 2 ^ k := by rw [hk]; exact dvd_mul_left p _
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpk)
      exact hp2 this
    have hdv := hgd _ (by positivity) hη
    rw [hq] at hdv
    have hunit : IsUnit (ζ ^ (u + w) - ζ ^ u) := by
      rw [← hγ]; exact isUnit_of_dvd_one (by exact_mod_cast hdv)
    have hQ : (Algebra.norm ℤ (ζ ^ (u + w) - ζ ^ u)).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.mp (hunit.map _)
    obtain ⟨c1, c2, _, _⟩ := hcore _ hQ
    refine ⟨c1, fun D hD => (c2 D hD).2 (fun i => ?_)⟩
    push_cast
    exact one_dvd _

end OMA.P_arxiv_2412_03507

namespace OMA.P_arxiv_2412_03507

open OMA.S_arxiv_2412_03507 NumberField Polynomial Matrix

theorem part2 : ∀ (k p : ℕ), 2 ≤ k → p.Prime →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p ^ k} ℚ K]
        (ζ : 𝓞 K), IsPrimitiveRoot ζ (p ^ k) →
        (∃ b : Module.Basis (Fin (Nat.totient (p ^ k))) ℤ (𝓞 K), ∀ i, b i = ζ ^ (i : ℕ)) ∧
        ∀ (b : Module.Basis (Fin (Nat.totient (p ^ k))) ℤ (𝓞 K)), (∀ i, b i = ζ ^ (i : ℕ)) →
        ∀ (σ τ : 𝓞 K →+* 𝓞 K) (u v : ℕ), σ ≠ τ →
          u < p ^ k → v < p ^ k → u.Coprime (p ^ k) → v.Coprime (p ^ k) →
          σ ζ = ζ ^ u → τ ζ = ζ ^ v →
        ∀ e₁ m : ℕ, 0 < m → ¬ p ∣ m → (v : ℤ) - u = p ^ e₁ * m →
          let A : Matrix (Fin (Nat.totient (p ^ k))) (Fin (Nat.totient (p ^ k))) ℤ :=
            fun i j => b.repr ((τ ζ - σ ζ) * ζ ^ (j : ℕ)) i
          A.det.natAbs = p ^ (p ^ e₁) ∧
          (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
            (IsInnerSigmaTau σ τ D ↔
              ∀ i, ((p : ℤ) ^ (p ^ e₁)) ∣ (A.adjugate *ᵥ (fun j => b.repr (D ζ) j)) i)) ∧
          (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
            (∀ i, ((p : ℤ) ^ (p ^ e₁)) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
          (∀ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D →
            (∀ i, (p : ℤ) ∣ b.repr (D ζ) i) → IsInnerSigmaTau σ τ D) ∧
          (∃ D : 𝓞 K →ₗ[ℤ] 𝓞 K, IsSigmaTauDerivation σ τ D ∧ ¬ IsInnerSigmaTau σ τ D) := by
  intro k p hk hp K _ _ _ ζ hζ
  have hp0 : 0 < p := hp.pos
  haveI : NeZero (p ^ k) := ⟨by positivity⟩
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨exists_basis ζ hζ, ?_⟩
  intro b hb σ τ u v hστ hu hv hcu hcv hσ hτ e₁ m hm hmp hvu A
  have hpos : (0 : ℤ) < p ^ e₁ * m := by positivity
  obtain ⟨w, rfl⟩ : ∃ w, v = u + w := ⟨v - u, by omega⟩
  have hw : w = p ^ e₁ * m := by
    have : (w : ℤ) = p ^ e₁ * m := by push_cast at hvu ⊢; linarith
    exact_mod_cast this
  have hw0 : 0 < w := by rw [hw]; positivity
  have hwn : w < p ^ k := by omega
  have hγ : τ ζ - σ ζ = ζ ^ (u + w) - ζ ^ u := by rw [hσ, hτ]
  have hmp' : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hmp).symm
  have hlt : e₁ < k := by
    by_contra hge
    have : p ^ k ∣ w := by
      rw [hw]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) m
    have := Nat.le_of_dvd hw0 this
    omega
  have hsplit : p ^ k = p ^ e₁ * p ^ (k - e₁) := by rw [← pow_add]; congr 1; omega
  have hη0 : IsPrimitiveRoot (ζ ^ (p ^ e₁)) (p ^ (k - e₁)) := hζ.pow (by positivity) hsplit
  have hη : IsPrimitiveRoot (ζ ^ w) (p ^ (k - e₁)) := by
    have := hη0.pow_of_coprime _ (Nat.Coprime.pow_right _ hmp')
    rw [← pow_mul, ← hw] at this
    exact this
  have hq : eval 1 (cyclotomic (p ^ (k - e₁)) ℤ) = (p : ℤ) := by
    rw [show k - e₁ = (k - e₁ - 1) + 1 by omega, eval_one_cyclotomic_prime_pow]
  have ht : (p ^ (k - e₁)).totient * p ^ e₁ = (p ^ k).totient := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp (by omega)]
    rw [show k - 1 = (k - e₁ - 1) + e₁ by omega, pow_add]
    ring
  have hd2 : 2 ≤ p ^ (k - e₁) :=
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (k - e₁) := Nat.pow_le_pow_right hp0 (by omega)
  have hQ := natAbs_norm_gamma hζ u w hη hd2 hq ht
  obtain ⟨c1, c2, c3, c4⟩ := core b hb σ τ hστ (p ^ (p ^ e₁)) (by rw [hγ, hQ]) A (fun i j => rfl)
  have hdv : τ ζ - σ ζ ∣ ((p : ℤ) : 𝓞 K) := by
    rw [hγ, ← hq]; exact gamma_dvd_eval hζ u w _ (by positivity) hη
  have hex : p ^ e₁ ≠ 0 := by positivity
  refine ⟨c1, ?_, ?_, ?_, c4 ?_⟩
  · intro D hD
    rw [c2 D hD]
    push_cast
    rfl
  · intro D hD hdiv
    exact c3 p hdv D hD (fun i => dvd_trans (dvd_pow_self (p : ℤ) hex) (hdiv i))
  · intro D hD hdiv
    exact c3 p hdv D hD hdiv
  · exact (Nat.one_lt_pow hex hp.one_lt).ne'

theorem main_proof : type_of% @OMA.S_arxiv_2412_03507.main := ⟨part1, part2⟩

end OMA.P_arxiv_2412_03507

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_03507.main :=
  OMA.P_arxiv_2412_03507.main_proof
