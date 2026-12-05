import OMAStatements.S_arxiv_2607_26534

/-!
# Proof of Somlai square-free cyclic case of Fuglede conjecture (arXiv:2607.26534)

We prove that for any rapidly growing sequence of primes p_0, ..., p_{k-1} with
p_i > prod_{j < i} p_j, a subset A of ZMod (prod_i p_i) is spectral if and only if
it tiles ZMod (prod_i p_i) by translation.

Proof outline:
1. Symmetry of spectral pairs via matrix invertibility over C.
2. Cyclotomic field-extension splitting lemma: if p is prime and coprime to d,
   then a vanishing sum sum_j c_j * xi_p^j = 0 with c_j in Q(xi_d) forces c_j to be constant.
3. Tijdeman dilation lemma via Frobenius in the group algebra (ZMod q)[ZMod N], giving
   the canonical subgroup complement |A| * ZMod N and tile-to-spectral for all square-free N.
4. Inductive step S-T(ZMod n) -> S-T(ZMod (n * p)) for square-free n and prime p > n,
   splitting on whether p divides |A|.
5. Prime-modulus base case and induction on k.
-/

namespace OMA.Fuglede

open scoped BigOperators
open Polynomial

/-- The primitive N-th root of unity used in Spectral. -/
noncomputable def ζ (N : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

lemma isPrimitiveRoot_ζ {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (ζ N) N :=
  Complex.isPrimitiveRoot_exp N hN

/-- Character value on ZMod N. -/
noncomputable def χ (N : ℕ) (x a : ZMod N) : ℂ :=
  (ζ N) ^ ((x * a).val)

lemma ζ_pow_mod {N : ℕ} (hN : N ≠ 0) (k : ℕ) : (ζ N) ^ (k % N) = (ζ N) ^ k := by
  have h1 : (ζ N) ^ N = 1 := (isPrimitiveRoot_ζ hN).pow_eq_one
  conv_rhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, h1, one_pow, one_mul]

lemma χ_eq_pow_mul {N : ℕ} (hN : N ≠ 0) (x a : ZMod N) :
    χ N x a = (ζ N) ^ (x.val * a.val) := by
  have : NeZero N := ⟨hN⟩
  rw [χ, ZMod.val_mul, ζ_pow_mod hN]

lemma χ_comm (N : ℕ) (x a : ZMod N) : χ N x a = χ N a x := by
  simp only [χ, mul_comm]

lemma χ_zero_left {N : ℕ} (a : ZMod N) : χ N 0 a = 1 := by
  simp [χ]

lemma χ_add_left {N : ℕ} (hN : N ≠ 0) (x y a : ZMod N) :
    χ N (x + y) a = χ N x a * χ N y a := by
  have : NeZero N := ⟨hN⟩
  rw [χ, add_mul, ZMod.val_add, ζ_pow_mod hN, pow_add, χ, χ]

lemma χ_add_right {N : ℕ} (hN : N ≠ 0) (x a b : ZMod N) :
    χ N x (a + b) = χ N x a * χ N x b := by
  rw [χ_comm, χ_add_left hN, χ_comm N a x, χ_comm N b x]

lemma star_ζ {N : ℕ} : star (ζ N) = (ζ N)⁻¹ := by
  rw [ζ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

lemma star_χ {N : ℕ} (hN : N ≠ 0) (x a : ZMod N) : star (χ N x a) = χ N (-x) a := by
  have hne : χ N x a ≠ 0 := by
    rw [χ]
    exact pow_ne_zero _ ((isPrimitiveRoot_ζ hN).ne_zero hN)
  have h1 : χ N (-x) a * χ N x a = 1 := by
    rw [← χ_add_left hN, neg_add_cancel, χ_zero_left]
  have h2 : star (χ N x a) * χ N x a = 1 := by
    rw [χ, star_pow, star_ζ, inv_pow, inv_mul_cancel₀]
    exact pow_ne_zero _ ((isPrimitiveRoot_ζ hN).ne_zero hN)
  exact mul_right_cancel₀ hne (h2.trans h1.symm)

/-- Symmetry of spectral pairs: if S is a spectrum of A, then A is a spectrum of S. -/
lemma spectral_symm {N : ℕ} (hN : N ≠ 0) {A S : Finset (ZMod N)}
    (hAne : A.Nonempty) (hcard : S.card = A.card)
    (horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ a ∈ A, χ N (x - y) a = 0) :
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∑ s ∈ S, χ N (a - b) s = 0 := by
  have hcard_pos : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAne.card_pos.ne'
  let eA : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eS : Fin A.card ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let M : Matrix (Fin A.card) (Fin A.card) ℂ := Matrix.of fun i j => χ N (eS j).1 (eA i).1
  let M' : Matrix (Fin A.card) (Fin A.card) ℂ :=
    Matrix.of fun j i => (A.card : ℂ)⁻¹ * star (χ N (eS j).1 (eA i).1)
  have hM'M : M' * M = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, M', M, Matrix.of_apply, Matrix.one_apply, mul_assoc, ← Finset.mul_sum]
    have hsum : ∑ i : Fin A.card, star (χ N (eS j₁).1 (eA i).1) * χ N (eS j₂).1 (eA i).1 =
        ∑ a ∈ A, χ N ((eS j₂).1 - (eS j₁).1) a := by
      rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp eA]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_χ hN, ← χ_add_left hN, sub_eq_neg_add]
    rw [hsum]
    by_cases h : j₁ = j₂
    · subst h
      simp only [sub_self, χ_zero_left, Finset.sum_const, nsmul_eq_mul, mul_one, ↓reduceIte]
      exact inv_mul_cancel₀ hcard_pos
    · simp only [h, ↓reduceIte]
      have hne : (eS j₂).1 ≠ (eS j₁).1 := fun heq => h (eS.injective (Subtype.ext heq)).symm
      rw [horth _ (eS j₂).2 _ (eS j₁).2 hne, mul_zero]
  have hMM' : M * M' = 1 := mul_eq_one_comm.mp hM'M
  intro a ha b hb hab
  let i₁ := eA.symm ⟨a, ha⟩
  let i₂ := eA.symm ⟨b, hb⟩
  have hi : i₁ ≠ i₂ := fun h => hab (by
    have := congrArg (fun k => (eA k).1) h
    simpa [i₁, i₂] using this)
  have h0 : (M * M') i₁ i₂ = 0 := by rw [hMM', Matrix.one_apply_ne hi]
  simp only [Matrix.mul_apply, M, M', Matrix.of_apply] at h0
  have hsum : ∑ j : Fin A.card, χ N (eS j).1 (eA i₁).1 *
      ((A.card : ℂ)⁻¹ * star (χ N (eS j).1 (eA i₂).1)) =
      (A.card : ℂ)⁻¹ * ∑ s ∈ S, χ N (a - b) s := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ha1 : (eA i₁).1 = a := by simp [i₁]
    have hb2 : (eA i₂).1 = b := by simp [i₂]
    rw [ha1, hb2]
    have hmul : χ N (eS j).1 a * star (χ N (eS j).1 b) = χ N (a - b) (eS j).1 := by
      rw [χ_comm N (eS j).1 b, star_χ hN, χ_comm N (eS j).1 a,
        ← χ_add_left hN, sub_eq_add_neg]
    calc χ N (eS j).1 a * ((A.card : ℂ)⁻¹ * star (χ N (eS j).1 b))
        = (A.card : ℂ)⁻¹ * (χ N (eS j).1 a * star (χ N (eS j).1 b)) := by ring
      _ = (A.card : ℂ)⁻¹ * χ N (a - b) (eS j).1 := by rw [hmul]
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hcard_pos)

/-- Mask polynomial of a Finset in ZMod N over ℚ. -/
noncomputable def maskPoly {N : ℕ} (A : Finset (ZMod N)) : Polynomial ℚ :=
  ∑ a ∈ A, Polynomial.X ^ a.val

lemma aeval_maskPoly {N : ℕ} (hN : N ≠ 0) (A : Finset (ZMod N)) (d : ZMod N) :
    Polynomial.aeval ((ζ N) ^ d.val) (maskPoly A) = ∑ a ∈ A, χ N d a := by
  simp only [maskPoly, map_sum, map_pow, aeval_X]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pow_mul, χ_eq_pow_mul hN]

lemma cyclotomic_dvd_iff_aeval_eq_zero {r : ℕ} (hr : 0 < r) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ r) (f : Polynomial ℚ) :
    Polynomial.cyclotomic r ℚ ∣ f ↔ Polynomial.aeval ξ f = 0 := by
  have : NeZero (r : ℚ) := ⟨Nat.cast_ne_zero.mpr hr.ne'⟩
  have hirr : Irreducible (Polynomial.cyclotomic r ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hr
  have hmin : minpoly ℚ ξ = Polynomial.cyclotomic r ℚ :=
    (hξ.minpoly_eq_cyclotomic_of_irreducible hirr).symm
  rw [← hmin]
  exact minpoly.dvd_iff

/-- Product of primitive roots of coprime orders is a primitive root of the product order. -/
lemma isPrimitiveRoot_mul_coprime {d p : ℕ} (hcop : Nat.Coprime d p) {ξd ξp : ℂ}
    (hξd : IsPrimitiveRoot ξd d) (hξp : IsPrimitiveRoot ξp p) :
    IsPrimitiveRoot (ξd * ξp) (d * p) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [mul_pow, pow_mul, hξd.pow_eq_one, one_pow, one_mul, mul_comm, pow_mul,
    hξp.pow_eq_one, one_pow], fun l hl => ?_⟩
  have hd : d ∣ l := by
    have h1 : ξd ^ (l * p) = 1 := by
      have : (ξd * ξp) ^ (l * p) = 1 := by rw [pow_mul, hl, one_pow]
      rw [mul_pow, mul_comm l p, pow_mul ξp, hξp.pow_eq_one, one_pow, mul_one, mul_comm p l] at this
      exact this
    exact hcop.dvd_of_dvd_mul_right (hξd.dvd_of_pow_eq_one (l * p) h1)
  have hp : p ∣ l := by
    have h1 : ξp ^ (l * d) = 1 := by
      have : (ξd * ξp) ^ (l * d) = 1 := by rw [pow_mul, hl, one_pow]
      rw [mul_pow, mul_comm l d, pow_mul ξd, hξd.pow_eq_one, one_pow, one_mul, mul_comm d l] at this
      exact this
    exact hcop.symm.dvd_of_dvd_mul_right (hξp.dvd_of_pow_eq_one (l * d) h1)
  exact hcop.mul_dvd_of_dvd_of_dvd hd hp

/-- Key Splitting Lemma: if p is prime, gcd(d, p) = 1, ξd is a primitive d-th root of unity,
ξp is a primitive p-th root of unity, and c : Fin p → ℂ takes values in ℚ(ξd) with
∑ j, c j * ξp^j = 0, then c is constant. -/
lemma const_of_sum_mul_primRoot_eq_zero {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hcop : Nat.Coprime d p) {ξd ξp : ℂ}
    (hξd : IsPrimitiveRoot ξd d) (hξp : IsPrimitiveRoot ξp p)
    (f : Fin p → Polynomial ℚ)
    (hsum : ∑ j : Fin p, Polynomial.aeval ξd (f j) * ξp ^ (j : ℕ) = 0) :
    ∀ j₁ j₂ : Fin p, Polynomial.aeval ξd (f j₁) = Polynomial.aeval ξd (f j₂) := by
  have hdp : 0 < d * p := Nat.mul_pos hd hp.pos
  have : NeZero (d : ℚ) := ⟨Nat.cast_ne_zero.mpr hd.ne'⟩
  have : NeZero ((d * p : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hdp.ne'⟩
  have hξdp : IsPrimitiveRoot (ξd * ξp) (d * p) := isPrimitiveRoot_mul_coprime hcop hξd hξp
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ξd} : Set ℂ)
  let M : IntermediateField K ℂ := IntermediateField.adjoin K ({ξp} : Set ℂ)
  have hint_d : IsIntegral ℚ ξd :=
    ⟨Polynomial.X ^ d - 1, Polynomial.monic_X_pow_sub_C 1 hd.ne', by
      simp [hξd.pow_eq_one]⟩
  have hint_p : IsIntegral ℚ ξp :=
    ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.ne_zero, by
      simp [hξp.pow_eq_one]⟩
  have hint_dp : IsIntegral ℚ (ξd * ξp) := hint_d.mul hint_p
  have hint_pK : IsIntegral K ξp := hint_p.tower_top
  have hfinK : Module.finrank ℚ K = d.totient := by
    rw [IntermediateField.adjoin.finrank hint_d,
      ← hξd.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hd),
      Polynomial.natDegree_cyclotomic]
  have hfinMK : Module.finrank K M = (minpoly K ξp).natDegree :=
    IntermediateField.adjoin.finrank hint_pK
  have hmem_dp : ξd * ξp ∈ M.restrictScalars ℚ := by
    change ξd * ξp ∈ M
    have h1 : ξd ∈ M := by
      have : ξd ∈ K := IntermediateField.subset_adjoin ℚ {ξd} (Set.mem_singleton ξd)
      exact M.algebraMap_mem ⟨ξd, this⟩
    have h2 : ξp ∈ M := IntermediateField.subset_adjoin K {ξp} (Set.mem_singleton ξp)
    exact M.mul_mem h1 h2
  have hle : IntermediateField.adjoin ℚ ({ξd * ξp} : Set ℂ) ≤ M.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem_dp)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint_d
  have : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional hint_pK
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have hfin_dp : Module.finrank ℚ (IntermediateField.adjoin ℚ ({ξd * ξp} : Set ℂ)) =
      d.totient * (p - 1) := by
    rw [IntermediateField.adjoin.finrank hint_dp,
      ← hξdp.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hdp),
      Polynomial.natDegree_cyclotomic, Nat.totient_mul hcop, Nat.totient_prime hp]
  have hfin_le : d.totient * (p - 1) ≤ Module.finrank ℚ M := by
    rw [← hfin_dp]
    have hsub : (IntermediateField.adjoin ℚ ({ξd * ξp} : Set ℂ)).toSubmodule ≤
        (M.restrictScalars ℚ).toSubmodule := hle
    have : Module.Finite ℚ (M.restrictScalars ℚ).toSubmodule := ‹FiniteDimensional ℚ M›
    exact Submodule.finrank_mono hsub
  have htower : Module.finrank ℚ K * Module.finrank K M = Module.finrank ℚ M :=
    Module.finrank_mul_finrank ℚ K M
  have hdeg_ge : p - 1 ≤ (minpoly K ξp).natDegree := by
    rw [hfinK, hfinMK] at htower
    have hpos : 0 < d.totient := Nat.totient_pos.mpr hd
    nlinarith
  have hp_pos : 0 < p := hp.pos
  let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt hp_pos zero_lt_one⟩
  have hmemK : ∀ j : Fin p, Polynomial.aeval ξd (f j) ∈ K := fun j => by
    have : Polynomial.aeval ξd (f j) = (Polynomial.aeval (⟨ξd, IntermediateField.subset_adjoin ℚ {ξd} (Set.mem_singleton ξd)⟩ : K) (f j) : ℂ) := by
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    rw [this]
    exact SetLike.coe_mem _
  let c : Fin p → K := fun j => ⟨Polynomial.aeval ξd (f j), hmemK j⟩
  let P : Polynomial K := ∑ j ∈ Finset.univ.erase lastIdx,
    Polynomial.C (c j - c lastIdx) * Polynomial.X ^ (j : ℕ)
  have hsum_geom : ∑ j : Fin p, ξp ^ (j : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ξp ^ j)]
    exact hξp.geom_sum_eq_zero hp.one_lt
  have hP_zero : Polynomial.aeval ξp P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, aeval_C, aeval_X, map_sub]
    have hsplit : ∑ j : Fin p, (c j : ℂ) * ξp ^ (j : ℕ) =
        (∑ j ∈ Finset.univ.erase lastIdx, (c j : ℂ) * ξp ^ (j : ℕ)) +
        (c lastIdx : ℂ) * ξp ^ (lastIdx : ℕ) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastIdx)]
    have hsplit2 : ∑ j : Fin p, (c lastIdx : ℂ) * ξp ^ (j : ℕ) =
        (∑ j ∈ Finset.univ.erase lastIdx, (c lastIdx : ℂ) * ξp ^ (j : ℕ)) +
        (c lastIdx : ℂ) * ξp ^ (lastIdx : ℕ) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastIdx)]
    have h1 : ∑ j : Fin p, (c j : ℂ) * ξp ^ (j : ℕ) = 0 := hsum
    have h2 : ∑ j : Fin p, (c lastIdx : ℂ) * ξp ^ (j : ℕ) = 0 := by
      rw [← Finset.mul_sum, hsum_geom, mul_zero]
    have hsub : ∑ j ∈ Finset.univ.erase lastIdx, ((c j : ℂ) - (c lastIdx : ℂ)) * ξp ^ (j : ℕ) =
        (∑ j ∈ Finset.univ.erase lastIdx, (c j : ℂ) * ξp ^ (j : ℕ)) -
        (∑ j ∈ Finset.univ.erase lastIdx, (c lastIdx : ℂ) * ξp ^ (j : ℕ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    change ∑ j ∈ Finset.univ.erase lastIdx, ((c j : ℂ) - (c lastIdx : ℂ)) * ξp ^ (j : ℕ) = 0
    rw [hsub]
    linear_combination h1 - h2 - hsplit + hsplit2
  have hP_eq_zero : P = 0 := by
    by_contra hPne
    have hdvd : minpoly K ξp ∣ P := minpoly.dvd K ξp hP_zero
    have hdeg_le : (minpoly K ξp).natDegree ≤ P.natDegree := Polynomial.natDegree_le_of_dvd hdvd hPne
    have hdeg_lt : P.natDegree < p - 1 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨Nat.sub_pos_of_lt hp.one_lt, fun j hj => ?_⟩
      have hne : j ≠ lastIdx := Finset.ne_of_mem_erase hj
      have hj_lt : (j : ℕ) < p - 1 := by
        have h1 : (j : ℕ) < p := j.isLt
        have h2 : (j : ℕ) ≠ p - 1 := fun h => hne (Fin.ext h)
        omega
      calc (Polynomial.C (c j - c lastIdx) * Polynomial.X ^ (j : ℕ)).natDegree
          ≤ (Polynomial.C (c j - c lastIdx)).natDegree + (Polynomial.X ^ (j : ℕ)).natDegree :=
            Polynomial.natDegree_mul_le
        _ = (j : ℕ) := by simp
        _ < p - 1 := hj_lt
    omega
  have hall : ∀ j : Fin p, c j = c lastIdx := fun j => by
    by_cases hj : j = lastIdx
    · rw [hj]
    · have hcoeff : P.coeff (j : ℕ) = 0 := by rw [hP_eq_zero, Polynomial.coeff_zero]
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
      rw [Finset.sum_eq_single j] at hcoeff
      · simp only [↓reduceIte, mul_one] at hcoeff
        exact sub_eq_zero.mp hcoeff
      · intro k _ hkj
        have : (j : ℕ) ≠ (k : ℕ) := fun h => hkj (Fin.ext h.symm)
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hnot
  intro j₁ j₂
  have h1 := congrArg Subtype.val (hall j₁)
  have h2 := congrArg Subtype.val (hall j₂)
  exact h1.trans h2.symm

/-! ### Part 3: Tijdeman's Dilation Lemma and Square-Free Tiles -> Spectral -/

/-- Explicit tiling relation A ⊕ B = ZMod N. -/
def IsTiling {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∀ x : ZMod N, ∃! ab : ↥A × ↥B, (ab.1 : ZMod N) + (ab.2 : ZMod N) = x

lemma isTiling_iff_bijective {N : ℕ} (A B : Finset (ZMod N)) :
    IsTiling A B ↔ Function.Bijective (fun ab : ↥A × ↥B => (ab.1 : ZMod N) + (ab.2 : ZMod N)) := by
  constructor
  · intro h
    refine ⟨fun ab₁ ab₂ heq => ?_, fun x => ?_⟩
    · obtain ⟨ab, _, huniq⟩ := h ((ab₁.1 : ZMod N) + (ab₁.2 : ZMod N))
      exact (huniq ab₁ rfl).trans (huniq ab₂ heq.symm).symm
    · obtain ⟨ab, hab, _⟩ := h x
      exact ⟨ab, hab⟩
  · intro h x
    obtain ⟨ab, hab⟩ := h.surjective x
    exact ⟨ab, hab, fun ab' hab' => h.injective (hab'.trans hab.symm)⟩

lemma isTiling_card_mul {N : ℕ} (hN : N ≠ 0) {A B : Finset (ZMod N)} (h : IsTiling A B) :
    A.card * B.card = N := by
  have : NeZero N := ⟨hN⟩
  have hbij := (isTiling_iff_bijective A B).mp h
  have hcard := Fintype.card_of_bijective hbij
  simpa [Fintype.card_prod, Fintype.card_coe, ZMod.card] using hcard

lemma isTiling_nonempty_left {N : ℕ} (hN : N ≠ 0) {A B : Finset (ZMod N)} (h : IsTiling A B) :
    A.Nonempty := by
  have hmul := isTiling_card_mul hN h
  exact Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => hN (by rw [← hmul, h0, zero_mul]))

lemma isTiling_nonempty_right {N : ℕ} (hN : N ≠ 0) {A B : Finset (ZMod N)} (h : IsTiling A B) :
    B.Nonempty := by
  have hmul := isTiling_card_mul hN h
  exact Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => hN (by rw [← hmul, h0, mul_zero]))

lemma addMonoidAlgebra_single_pow {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    (m : M) (r : R) (k : ℕ) :
    (AddMonoidAlgebra.single m r) ^ k = AddMonoidAlgebra.single (k • m) (r ^ k) := by
  induction k with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, succ_nsmul, pow_succ, add_comm]

lemma finset_sum_pow_char {R ι : Type*} [CommSemiring R] {q : ℕ} [Fact q.Prime] [CharP R q]
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (Fact.out : q.Prime).ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

/-- Tijdeman's dilation lemma for a prime q not dividing |B|. -/
lemma tijdeman_prime_step {N : ℕ} (hN : N ≠ 0) {A B : Finset (ZMod N)}
    (hT : IsTiling A B) {q : ℕ} (hq : q.Prime) (hqB : ¬ q ∣ B.card) :
    IsTiling A (B.image (fun b => (q : ZMod N) * b)) := by
  have : NeZero N := ⟨hN⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcast_nat : ∀ n : ℕ, (n : AddMonoidAlgebra (ZMod q) (ZMod N)) =
      AddMonoidAlgebra.single (0 : ZMod N) (n : ZMod q) := fun n => by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]
  have hchar : CharP (AddMonoidAlgebra (ZMod q) (ZMod N)) q := by
    refine ⟨fun n => ?_⟩
    rw [hcast_nat n, AddMonoidAlgebra.single_eq_zero, ZMod.natCast_eq_zero_iff]
  let fA : AddMonoidAlgebra (ZMod q) (ZMod N) := ∑ a ∈ A, AddMonoidAlgebra.single a (1 : ZMod q)
  let fB : AddMonoidAlgebra (ZMod q) (ZMod N) := ∑ b ∈ B, AddMonoidAlgebra.single b (1 : ZMod q)
  let J : AddMonoidAlgebra (ZMod q) (ZMod N) := ∑ x : ZMod N, AddMonoidAlgebra.single x (1 : ZMod q)
  have hsingle_J : ∀ b : ZMod N, AddMonoidAlgebra.single b (1 : ZMod q) * J = J := fun b => by
    simp only [J, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.addLeft b) _ _ (fun _ => rfl)
  have hfB_J : fB * J = (B.card : ZMod q) • J := by
    simp only [fB, Finset.sum_mul, hsingle_J, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (ZMod q)]
  have hfB_pow_J : ∀ k : ℕ, fB ^ k * J = ((B.card : ZMod q) ^ k) • J := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hfB_J, mul_smul_comm, ih, smul_smul, mul_comm, pow_succ]
  have hfAfB : fA * fB = J := by
    dsimp only [fA, fB]
    rw [Finset.sum_mul_sum]
    simp only [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [← Finset.sum_product']
    have hbij := (isTiling_iff_bijective A B).mp hT
    let e : ↥A × ↥B ≃ ZMod N := Equiv.ofBijective _ hbij
    let e' : ↥(A ×ˢ B) ≃ ↥A × ↥B :=
      { toFun := fun x => ⟨⟨x.1.1, (Finset.mem_product.mp x.2).1⟩, ⟨x.1.2, (Finset.mem_product.mp x.2).2⟩⟩
        invFun := fun ab => ⟨(ab.1.1, ab.2.1), Finset.mem_product.mpr ⟨ab.1.2, ab.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.sum_coe_sort (A ×ˢ B)]
    exact Fintype.sum_equiv (e'.trans e) _ _ (fun _ => rfl)
  have hBne0 : (B.card : ZMod q) ≠ 0 := fun h => hqB ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hfermat : (B.card : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hBne0
  have hprod_eq_J : fA * fB ^ q = J := by
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.pos).symm
    calc fA * fB ^ q = fA * (fB ^ (q - 1) * fB) := by rw [← pow_succ, ← hq1]
      _ = fB ^ (q - 1) * (fA * fB) := by ring
      _ = fB ^ (q - 1) * J := by rw [hfAfB]
      _ = ((B.card : ZMod q) ^ (q - 1)) • J := hfB_pow_J (q - 1)
      _ = J := by rw [hfermat, one_smul]
  have hfBq : fB ^ q = ∑ b ∈ B, AddMonoidAlgebra.single ((q : ZMod N) * b) (1 : ZMod q) := by
    rw [finset_sum_pow_char (R := AddMonoidAlgebra (ZMod q) (ZMod N)) B]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [addMonoidAlgebra_single_pow, one_pow, nsmul_eq_mul]
  let cnt (x : ZMod N) : ℕ := ((A ×ˢ B).filter (fun ab => ab.1 + (q : ZMod N) * ab.2 = x)).card
  have hcnt_mod : ∀ x : ZMod N, (cnt x : ZMod q) = 1 := fun x => by
    have hx : (fA * fB ^ q).coeff x = J.coeff x := by rw [hprod_eq_J]
    have hJx : J.coeff x = 1 := by
      simp only [J, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single,
        Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · intro h; exact absurd (Finset.mem_univ x) h
    have hLHS : (fA * fB ^ q).coeff x = (cnt x : ZMod q) := by
      rw [hfBq]
      dsimp only [fA]
      rw [Finset.sum_mul_sum]
      simp only [AddMonoidAlgebra.single_mul_single, one_mul,
        AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
      rw [← Finset.sum_product', Finsupp.finsetSum_apply]
      simp only [cnt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finsupp.single_apply]
    rw [hLHS, hJx] at hx
    exact hx
  have hcnt_pos : ∀ x : ZMod N, 1 ≤ cnt x := fun x => by
    have hne : cnt x ≠ 0 := fun h0 => by
      have := hcnt_mod x
      rw [h0, Nat.cast_zero] at this
      exact zero_ne_one this
    omega
  have hcnt_sum : ∑ x : ZMod N, cnt x = N := by
    have hpart : ∑ x : ZMod N, cnt x = (A ×ˢ B).card := by
      simp only [cnt]
      rw [← Finset.card_biUnion]
      · congr 1
        ext ab
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨ab.1 + (q : ZMod N) * ab.2, h, rfl⟩⟩
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ab h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hxy (h1.2.symm.trans h2.2)
    rw [hpart, Finset.card_product, isTiling_card_mul hN hT]
  have hcnt_eq_one : ∀ x : ZMod N, cnt x = 1 := fun x => by
    have hsum_ge : ∑ y : ZMod N, 1 ≤ ∑ y : ZMod N, cnt y :=
      Finset.sum_le_sum fun y _ => hcnt_pos y
    have hsum_one : ∑ _y : ZMod N, (1 : ℕ) = N := by simp [ZMod.card]
    have hle : ∀ y ∈ (Finset.univ : Finset (ZMod N)), 1 ≤ cnt y := fun y _ => hcnt_pos y
    by_contra hne
    have hgt : 1 < cnt x := by have := hcnt_pos x; omega
    have hlt : ∑ y : ZMod N, 1 < ∑ y : ZMod N, cnt y :=
      Finset.sum_lt_sum hle ⟨x, Finset.mem_univ x, hgt⟩
    omega
  -- Conclude IsTiling A (B.image (q * ·))
  intro x
  have hcard1 : ((A ×ˢ B).filter (fun ab => ab.1 + (q : ZMod N) * ab.2 = x)).card = 1 :=
    hcnt_eq_one x
  obtain ⟨⟨a0, b0⟩, hmem0⟩ := Finset.card_eq_one.mp hcard1
  have hab0 : ⟨a0, b0⟩ ∈ (A ×ˢ B).filter (fun ab => ab.1 + (q : ZMod N) * ab.2 = x) := by
    rw [hmem0]; exact Finset.mem_singleton_self _
  simp only [Finset.mem_filter, Finset.mem_product] at hab0
  refine ⟨⟨⟨a0, hab0.1.1⟩, ⟨(q : ZMod N) * b0, Finset.mem_image_of_mem _ hab0.1.2⟩⟩, hab0.2, ?_⟩
  rintro ⟨⟨a1, ha1⟩, ⟨b1', hb1'⟩⟩ heq
  obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp hb1'
  have hab1 : (a1, b1) ∈ (A ×ˢ B).filter (fun ab => ab.1 + (q : ZMod N) * ab.2 = x) := by
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha1, hb1⟩, heq⟩
  rw [hmem0, Finset.mem_singleton] at hab1
  have hpa : a1 = a0 := congrArg Prod.fst hab1
  have hpb : b1 = b0 := congrArg Prod.snd hab1
  subst hpa; subst hpb
  rfl

/-- Tijdeman's dilation lemma for any m > 0 coprime to |B|. -/
lemma tijdeman_coprime {N : ℕ} (hN : N ≠ 0) {A B : Finset (ZMod N)}
    (hT : IsTiling A B) (m : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m B.card) :
    IsTiling A (B.image (fun b => (m : ZMod N) * b)) := by
  induction m using Nat.strong_induction_on generalizing B with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simpa using hT
    · let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqdvd : q ∣ m := Nat.minFac_dvd m
      let m' := m / q
      have hm_eq : m = q * m' := (Nat.mul_div_cancel' hqdvd).symm
      have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm hqdvd) hq.pos
      have hm'_lt : m' < m := Nat.div_lt_self hm hq.one_lt
      have hcop_q : ¬ q ∣ B.card := fun h => by
        have hd : q ∣ Nat.gcd m B.card := Nat.dvd_gcd hqdvd h
        rw [hcop.gcd_eq_one] at hd
        exact hq.not_dvd_one hd
      have hcop_m' : Nat.Coprime m' B.card :=
        Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hqdvd) hcop
      have hT1 : IsTiling A (B.image (fun b => (m' : ZMod N) * b)) :=
        ih m' hm'_lt hT hm'_pos hcop_m'
      have hcard1 : (B.image (fun b => (m' : ZMod N) * b)).card = B.card := by
        have h1 := isTiling_card_mul hN hT
        have h2 := isTiling_card_mul hN hT1
        have hApos : 0 < A.card := (isTiling_nonempty_left hN hT).card_pos
        exact Nat.eq_of_mul_eq_mul_left hApos (h2.trans h1.symm)
      have hT2 := tijdeman_prime_step hN hT1 hq (by rwa [hcard1])
      have himg : (B.image (fun b => (m' : ZMod N) * b)).image (fun b => (q : ZMod N) * b) =
          B.image (fun b => (m : ZMod N) * b) := by
        rw [Finset.image_image]
        refine Finset.image_congr fun b _ => ?_
        dsimp only [Function.comp_apply]
        rw [hm_eq, Nat.cast_mul, mul_assoc]
      rwa [himg] at hT2

/-- For square-free N, every tile A of size ℓ has canonical subgroup complement ℓ · ZMod N. -/
lemma tiles_canonical_complement {N : ℕ} [NeZero N] (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hT : OMA.S_arxiv_2607_26534.Tiles A) :
    IsTiling A (Finset.univ.image (fun y : ZMod N => (A.card : ZMod N) * y)) := by
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨B, hB⟩ := hT
  have hmul : A.card * B.card = N := isTiling_card_mul hN hB
  have hApos : 0 < A.card := (isTiling_nonempty_left hN hB).card_pos
  have hcop : Nat.Coprime A.card B.card := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    let q := (Nat.gcd A.card B.card).minFac
    have hq : q.Prime := Nat.minFac_prime hne
    have hqA : q ∣ A.card := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hqB : q ∣ B.card := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hq2 : q * q ∣ N := by rw [← hmul]; exact mul_dvd_mul hqA hqB
    exact hq.not_isUnit (hsq q hq2)
  have hT' : IsTiling A (B.image (fun b => (A.card : ZMod N) * b)) :=
    tijdeman_coprime hN hB A.card hApos hcop
  have hsub : B.image (fun b => (A.card : ZMod N) * b) ⊆
      Finset.univ.image (fun y : ZMod N => (A.card : ZMod N) * y) := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have hcard_lhs : (B.image (fun b => (A.card : ZMod N) * b)).card = B.card := by
    have h1 := isTiling_card_mul hN hT'
    exact Nat.eq_of_mul_eq_mul_left hApos (h1.trans hmul.symm)
  have hcard_rhs : (Finset.univ.image (fun y : ZMod N => (A.card : ZMod N) * y)).card ≤ B.card := by
    have himg_eq : Finset.univ.image (fun y : ZMod N => (A.card : ZMod N) * y) ⊆
        (Finset.range B.card).image (fun k : ℕ => ((A.card * k : ℕ) : ZMod N)) := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨y.val % B.card, Finset.mem_range.mpr
        (Nat.mod_lt _ (isTiling_nonempty_right hN hB).card_pos), ?_⟩
      have hdiv : A.card * y.val = A.card * (y.val % B.card) + N * (y.val / B.card) := by
        have := Nat.div_add_mod y.val B.card
        calc A.card * y.val = A.card * (B.card * (y.val / B.card) + y.val % B.card) := by rw [this]
          _ = A.card * (y.val % B.card) + (A.card * B.card) * (y.val / B.card) := by ring
          _ = A.card * (y.val % B.card) + N * (y.val / B.card) := by rw [hmul]
      calc ((A.card * (y.val % B.card) : ℕ) : ZMod N)
          = ((A.card * (y.val % B.card) + N * (y.val / B.card) : ℕ) : ZMod N) := by
              simp [Nat.cast_add, Nat.cast_mul]
        _ = ((A.card * y.val : ℕ) : ZMod N) := by rw [← hdiv]
        _ = (A.card : ZMod N) * y := by simp [Nat.cast_mul]
    calc (Finset.univ.image (fun y : ZMod N => (A.card : ZMod N) * y)).card
        ≤ ((Finset.range B.card).image (fun k : ℕ => ((A.card * k : ℕ) : ZMod N))).card :=
          Finset.card_le_card himg_eq
      _ ≤ (Finset.range B.card).card := Finset.card_image_le
      _ = B.card := Finset.card_range _
  have heq : B.image (fun b => (A.card : ZMod N) * b) =
      Finset.univ.image (fun y : ZMod N => (A.card : ZMod N) * y) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lhs]; exact hcard_rhs)
  rw [heq] at hT'
  exact hT'

/-- For square-free N, every translational tile is spectral. -/
lemma tiles_imp_spectral {N : ℕ} (hN : N ≠ 0) (hsq : Squarefree N)
    {A : Finset (ZMod N)} (hT : OMA.S_arxiv_2607_26534.Tiles A) :
    OMA.S_arxiv_2607_26534.Spectral A := by
  have : NeZero N := ⟨hN⟩
  have hcan := tiles_canonical_complement hsq hT
  have hAne := isTiling_nonempty_left hN hcan
  let ℓ := A.card
  let H := Finset.univ.image (fun y : ZMod N => (ℓ : ZMod N) * y)
  have hmul : ℓ * H.card = N := isTiling_card_mul hN hcan
  let q := H.card
  have hℓpos : 0 < ℓ := hAne.card_pos
  have hqpos : 0 < q := (isTiling_nonempty_right hN hcan).card_pos
  -- Show a ↦ (a.val % ℓ) is a bijection A → Fin ℓ
  have hmod_inj : Set.InjOn (fun a : ZMod N => (⟨a.val % ℓ, Nat.mod_lt _ hℓpos⟩ : Fin ℓ)) (A : Set (ZMod N)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hval : a₁.val % ℓ = a₂.val % ℓ := congrArg Fin.val heq
    have hdvd : (ℓ : ℤ) ∣ (a₁.val : ℤ) - (a₂.val : ℤ) := by
      have h1 : (a₁.val : ℤ) = (ℓ : ℤ) * (a₁.val / ℓ : ℕ) + (a₁.val % ℓ : ℕ) := by
        exact_mod_cast (Nat.div_add_mod a₁.val ℓ).symm
      have h2 : (a₂.val : ℤ) = (ℓ : ℤ) * (a₂.val / ℓ : ℕ) + (a₂.val % ℓ : ℕ) := by
        exact_mod_cast (Nat.div_add_mod a₂.val ℓ).symm
      refine ⟨(a₁.val / ℓ : ℕ) - (a₂.val / ℓ : ℕ), ?_⟩
      rw [h1, h2, hval]; ring
    obtain ⟨k, hk⟩ := hdvd
    have hdiff : a₁ - a₂ = (ℓ : ZMod N) * (k : ZMod N) := by
      have : (((a₁.val : ℤ) - (a₂.val : ℤ) : ℤ) : ZMod N) = (((ℓ : ℤ) * k : ℤ) : ZMod N) := by
        rw [hk]
      simpa using this
    have hmemH : (ℓ : ZMod N) * (k : ZMod N) ∈ H := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h0H : (0 : ZMod N) ∈ H := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
    obtain ⟨ab, _, huniq⟩ := hcan a₁
    have h1 : (⟨⟨a₁, ha₁⟩, ⟨0, h0H⟩⟩ : ↥A × ↥H) = ab :=
      huniq ⟨⟨a₁, ha₁⟩, ⟨0, h0H⟩⟩ (by simp)
    have h2 : (⟨⟨a₂, ha₂⟩, ⟨(ℓ : ZMod N) * (k : ZMod N), hmemH⟩⟩ : ↥A × ↥H) = ab :=
      huniq ⟨⟨a₂, ha₂⟩, ⟨(ℓ : ZMod N) * (k : ZMod N), hmemH⟩⟩ (by dsimp; rw [← hdiff]; ring)
    have heq' := h1.trans h2.symm
    exact congrArg (fun p => (p.1 : ZMod N)) heq'
  have hmod_bij : Function.Bijective (fun a : ↥A => (⟨a.1.val % ℓ, Nat.mod_lt _ hℓpos⟩ : Fin ℓ)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a₁ a₂ h => Subtype.ext (hmod_inj a₁.2 a₂.2 h), ?_⟩
    simp [Fintype.card_coe, ℓ]
  -- Spectrum S = {q * r | r < ℓ}
  let S : Finset (ZMod N) := (Finset.range ℓ).image (fun r : ℕ => ((q * r : ℕ) : ZMod N))
  have hS_inj : Set.InjOn (fun r : ℕ => ((q * r : ℕ) : ZMod N)) (Finset.range ℓ : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
    have hdvd : N ∣ q * r₁ - q * r₂ ∨ N ∣ q * r₂ - q * r₁ := by
      rcases le_total r₁ r₂ with hle | hle
      · right
        have hsub : ((q * r₂ - q * r₁ : ℕ) : ZMod N) = 0 := by
          rw [Nat.cast_sub (Nat.mul_le_mul_left q hle), heq, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
      · left
        have hsub : ((q * r₁ - q * r₂ : ℕ) : ZMod N) = 0 := by
          rw [Nat.cast_sub (Nat.mul_le_mul_left q hle), heq, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hsub
    rcases hdvd with h | h
    · rw [← Nat.mul_sub_left_distrib, ← hmul, mul_comm ℓ q] at h
      have hℓd := Nat.dvd_of_mul_dvd_mul_left hqpos h
      have hlt : r₁ - r₂ < ℓ := by omega
      have h0 : r₁ - r₂ = 0 := Nat.eq_zero_of_dvd_of_lt hℓd hlt
      have hle : r₁ ≤ r₂ := Nat.sub_eq_zero_iff_le.mp h0
      have hsub2 : ((q * r₂ - q * r₁ : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_sub (Nat.mul_le_mul_left q hle), heq, sub_self]
      have h2 := (ZMod.natCast_eq_zero_iff _ _).mp hsub2
      rw [← Nat.mul_sub_left_distrib, ← hmul, mul_comm ℓ q] at h2
      have hℓd2 := Nat.dvd_of_mul_dvd_mul_left hqpos h2
      have h02 : r₂ - r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hℓd2 (by omega)
      omega
    · rw [← Nat.mul_sub_left_distrib, ← hmul, mul_comm ℓ q] at h
      have hℓd := Nat.dvd_of_mul_dvd_mul_left hqpos h
      have h0 : r₂ - r₁ = 0 := Nat.eq_zero_of_dvd_of_lt hℓd (by omega)
      have hle : r₂ ≤ r₁ := Nat.sub_eq_zero_iff_le.mp h0
      have hsub2 : ((q * r₁ - q * r₂ : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_sub (Nat.mul_le_mul_left q hle), heq, sub_self]
      have h2 := (ZMod.natCast_eq_zero_iff _ _).mp hsub2
      rw [← Nat.mul_sub_left_distrib, ← hmul, mul_comm ℓ q] at h2
      have hℓd2 := Nat.dvd_of_mul_dvd_mul_left hqpos h2
      have h02 : r₁ - r₂ = 0 := Nat.eq_zero_of_dvd_of_lt hℓd2 (by omega)
      omega
  refine ⟨hAne, S, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
  · intro x hx y hy hxy
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_range] at hr₁ hr₂
    -- Express the character sum as a geometric sum over Fin ℓ
    let ω : ℂ := (ζ N) ^ (((((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N)).val))
    have hω_pow_ℓ : ω ^ ℓ = 1 := by
      dsimp only [ω]
      rw [← pow_mul]
      have hmul_zero : ((((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N)) * (ℓ : ZMod N)) = 0 := by
        have hqℓ : ((q : ZMod N) * (ℓ : ZMod N)) = 0 := by
          rw [← Nat.cast_mul, mul_comm q ℓ, hmul, ZMod.natCast_self]
        push_cast
        linear_combination ((r₁ : ZMod N) - (r₂ : ZMod N)) * hqℓ
      have hN_dvd : N ∣ (((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N)).val * ℓ := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
        exact hmul_zero
      obtain ⟨t, ht⟩ := hN_dvd
      rw [ht, pow_mul, (isPrimitiveRoot_ζ hN).pow_eq_one, one_pow]
    have hω_ne_one : ω ≠ 1 := by
      intro h1
      have hN_dvd := (isPrimitiveRoot_ζ hN).dvd_of_pow_eq_one _ h1
      have hlt := ZMod.val_lt (((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N))
      have h0 : (((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N)).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hN_dvd hlt
      exact hxy (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))
    have hterm : ∀ a : ↥A, (ζ N) ^ (((((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N)) * a.1).val) =
        ω ^ (a.1.val % ℓ) := fun a => by
      change χ N _ a.1 = _
      rw [χ_eq_pow_mul hN, pow_mul]
      have hdiv := (Nat.div_add_mod a.1.val ℓ).symm
      dsimp only [ω]
      conv_lhs => rw [hdiv, pow_add, pow_mul, hω_pow_ℓ, one_pow, one_mul]
    rw [← Finset.sum_coe_sort A]
    have hrew : ∑ a : ↥A, (ζ N) ^ (((((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N)) * a.1).val) =
        ∑ r : Fin ℓ, ω ^ (r : ℕ) := by
      rw [← Equiv.sum_comp (Equiv.ofBijective _ hmod_bij)]
      refine Finset.sum_congr rfl fun a _ => ?_
      exact hterm a
    change ∑ a : ↥A, (ζ N) ^ (((((q * r₁ : ℕ) : ZMod N) - ((q * r₂ : ℕ) : ZMod N)) * a.1).val) = 0
    rw [hrew, Fin.sum_univ_eq_sum_range (fun r => ω ^ r)]
    have hgeom := geom_sum_mul ω ℓ
    rw [hω_pow_ℓ, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne_one)

/-! ### Part 4: CRT Level Decomposition and Inductive Step -/

/-- The j-th p-level of a subset A ⊆ ZMod (n * p) under the CRT isomorphism ZMod (n * p) ≃ ZMod n × ZMod p. -/
def level {n p : ℕ} [NeZero n] (hcop : Nat.Coprime n p)
    (A : Finset (ZMod (n * p))) (j : ZMod p) : Finset (ZMod n) :=
  Finset.univ.filter (fun x : ZMod n => (ZMod.chineseRemainder hcop).symm (x, j) ∈ A)

lemma mem_level {n p : ℕ} [NeZero n] (hcop : Nat.Coprime n p)
    (A : Finset (ZMod (n * p))) (j : ZMod p) (x : ZMod n) :
    x ∈ level hcop A j ↔ (ZMod.chineseRemainder hcop).symm (x, j) ∈ A := by
  simp [level]

lemma card_eq_sum_level_card {n p : ℕ} [NeZero n] [NeZero p] (hcop : Nat.Coprime n p)
    (A : Finset (ZMod (n * p))) :
    A.card = ∑ j : ZMod p, (level hcop A j).card := by
  have : NeZero (n * p) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne p)⟩
  let e := (ZMod.chineseRemainder hcop).toEquiv
  have h1 : A.card = ∑ a : ZMod (n * p), if a ∈ A then 1 else 0 := by
    simp
  rw [h1, ← Fintype.sum_equiv e.symm (fun xy => if e.symm xy ∈ A then 1 else 0)
    (fun a => if a ∈ A then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [level, Finset.card_filter, e]
  rfl

/-- Primitive root order of ζ N ^ z.val equals addOrderOf z. -/
lemma isPrimitiveRoot_ζ_pow_addOrderOf {N : ℕ} (hN : N ≠ 0) (z : ZMod N) :
    IsPrimitiveRoot ((ζ N) ^ z.val) (addOrderOf z) := by
  have : NeZero N := ⟨hN⟩
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · rw [← pow_mul]
    have hdvd : N ∣ z.val * addOrderOf z := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
        mul_comm, ← nsmul_eq_mul, addOrderOf_nsmul_eq_zero]
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_mul, (isPrimitiveRoot_ζ hN).pow_eq_one, one_pow]
  · intro l hl
    rw [← pow_mul] at hl
    have hdvd : N ∣ z.val * l := (isPrimitiveRoot_ζ hN).dvd_of_pow_eq_one _ hl
    have hzero : l • z = 0 := by
      rw [nsmul_eq_mul, mul_comm, ← ZMod.natCast_zmod_val z, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff]
      exact hdvd
    exact addOrderOf_dvd_of_nsmul_eq_zero hzero

lemma addOrderOf_crt_fst {n p : ℕ} (hcop : Nat.Coprime n p) (u₁ : ZMod n) :
    addOrderOf ((ZMod.chineseRemainder hcop).symm (u₁, (0 : ZMod p))) = addOrderOf u₁ := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_nsmul, RingEquiv.apply_symm_apply, map_zero]
    ext
    · exact addOrderOf_nsmul_eq_zero u₁
    · simp
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    have h := addOrderOf_nsmul_eq_zero ((ZMod.chineseRemainder hcop).symm (u₁, (0 : ZMod p)))
    have h2 := congrArg (fun x => (ZMod.chineseRemainder hcop x).1) h
    simpa [map_nsmul] using h2

lemma addOrderOf_crt_snd {n p : ℕ} (hcop : Nat.Coprime n p) (u₂ : ZMod p) :
    addOrderOf ((ZMod.chineseRemainder hcop).symm ((0 : ZMod n), u₂)) = addOrderOf u₂ := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    apply (ZMod.chineseRemainder hcop).injective
    rw [map_nsmul, RingEquiv.apply_symm_apply, map_zero]
    ext
    · simp
    · exact addOrderOf_nsmul_eq_zero u₂
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    have h := addOrderOf_nsmul_eq_zero ((ZMod.chineseRemainder hcop).symm ((0 : ZMod n), u₂))
    have h2 := congrArg (fun x => (ZMod.chineseRemainder hcop x).2) h
    simpa [map_nsmul] using h2

lemma addOrderOf_zmod_prime {p : ℕ} (hp : p.Prime) {u : ZMod p} (hu : u ≠ 0) :
    addOrderOf u = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : addOrderOf u ∣ p := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exfalso
    have h0 := addOrderOf_nsmul_eq_zero u
    rw [h1, one_nsmul] at h0
    exact hu h0
  · exact hp'

/-- Character sum over A ⊆ ZMod (n * p) splits by p-levels under CRT. -/
lemma sum_χ_crt_split {n p : ℕ} [NeZero n] [NeZero p] (hcop : Nat.Coprime n p)
    (A : Finset (ZMod (n * p))) (u₁ : ZMod n) (u₂ : ZMod p) :
    ∑ a ∈ A, χ (n * p) ((ZMod.chineseRemainder hcop).symm (u₁, u₂)) a =
      ∑ j : ZMod p,
        (Polynomial.aeval ((ζ (n * p)) ^ ((ZMod.chineseRemainder hcop).symm (u₁, 0)).val)
          (maskPoly (level hcop A j))) *
        ((ζ (n * p)) ^ ((ZMod.chineseRemainder hcop).symm (0, u₂)).val) ^ j.val := by
  have hN : n * p ≠ 0 := mul_ne_zero (NeZero.ne n) (NeZero.ne p)
  have : NeZero (n * p) := ⟨hN⟩
  let e := ZMod.chineseRemainder hcop
  let ξ₁ : ℂ := (ζ (n * p)) ^ (e.symm (u₁, 0)).val
  let ξ₂ : ℂ := (ζ (n * p)) ^ (e.symm (0, u₂)).val
  have hterm : ∀ x : ZMod n, ∀ j : ZMod p,
      χ (n * p) (e.symm (u₁, u₂)) (e.symm (x, j)) = ξ₁ ^ x.val * ξ₂ ^ j.val := fun x j => by
    have hmul : e.symm (u₁, u₂) * e.symm (x, j) =
        x.val • e.symm (u₁, 0) + j.val • e.symm (0, u₂) := by
      apply e.injective
      simp only [map_mul, map_add, map_nsmul, RingEquiv.apply_symm_apply]
      ext <;> simp [nsmul_eq_mul, mul_comm]
    rw [χ, hmul, ZMod.val_add, ζ_pow_mod hN, pow_add]
    congr 1
    · rw [nsmul_eq_mul, ZMod.val_mul, ζ_pow_mod hN, ZMod.val_natCast]
      calc (ζ (n * p)) ^ (x.val % (n * p) * (e.symm (u₁, 0)).val)
          = (ζ (n * p)) ^ ((x.val % (n * p) * (e.symm (u₁, 0)).val) % (n * p)) := (ζ_pow_mod hN _).symm
        _ = (ζ (n * p)) ^ ((x.val * (e.symm (u₁, 0)).val) % (n * p)) := by rw [Nat.mod_mul_mod]
        _ = (ζ (n * p)) ^ (x.val * (e.symm (u₁, 0)).val) := ζ_pow_mod hN _
        _ = ξ₁ ^ x.val := by rw [mul_comm x.val, pow_mul]
    · rw [nsmul_eq_mul, ZMod.val_mul, ζ_pow_mod hN, ZMod.val_natCast]
      calc (ζ (n * p)) ^ (j.val % (n * p) * (e.symm (0, u₂)).val)
          = (ζ (n * p)) ^ ((j.val % (n * p) * (e.symm (0, u₂)).val) % (n * p)) := (ζ_pow_mod hN _).symm
        _ = (ζ (n * p)) ^ ((j.val * (e.symm (0, u₂)).val) % (n * p)) := by rw [Nat.mod_mul_mod]
        _ = (ζ (n * p)) ^ (j.val * (e.symm (0, u₂)).val) := ζ_pow_mod hN _
        _ = ξ₂ ^ j.val := by rw [mul_comm j.val, pow_mul]
  have hsumA : ∑ a ∈ A, χ (n * p) (e.symm (u₁, u₂)) a =
      ∑ a : ZMod (n * p), if a ∈ A then χ (n * p) (e.symm (u₁, u₂)) a else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change ∑ a ∈ A, χ (n * p) (e.symm (u₁, u₂)) a =
      ∑ j : ZMod p, (Polynomial.aeval ξ₁ (maskPoly (level hcop A j))) * ξ₂ ^ j.val
  rw [hsumA]
  rw [← Fintype.sum_equiv e.symm.toEquiv
    (fun xy => if e.symm xy ∈ A then χ (n * p) (e.symm (u₁, u₂)) (e.symm xy) else 0)
    (fun a => if a ∈ A then χ (n * p) (e.symm (u₁, u₂)) a else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun x : ZMod n => e.symm (x, j) ∈ A) = level hcop A j := rfl
  rw [hfilt]
  simp only [maskPoly, map_sum, map_pow, aeval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => hterm x j

/-- Main CRT Splitting Corollary: if u₂ ≠ 0 and ∑ a ∈ A, χ_{np} (crt⁻¹(u₁, u₂)) a = 0,
then the level evaluations aeval ξ₁ (maskPoly (level A j)) are constant in j : ZMod p. -/
lemma level_eval_const_of_sum_zero {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hcop : Nat.Coprime n p) (A : Finset (ZMod (n * p)))
    (u₁ : ZMod n) {u₂ : ZMod p} (hu₂ : u₂ ≠ 0)
    (hzero : ∑ a ∈ A, χ (n * p) ((ZMod.chineseRemainder hcop).symm (u₁, u₂)) a = 0) :
    ∀ j₁ j₂ : ZMod p,
      Polynomial.aeval ((ζ (n * p)) ^ ((ZMod.chineseRemainder hcop).symm (u₁, 0)).val)
        (maskPoly (level hcop A j₁)) =
      Polynomial.aeval ((ζ (n * p)) ^ ((ZMod.chineseRemainder hcop).symm (u₁, 0)).val)
        (maskPoly (level hcop A j₂)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN : n * p ≠ 0 := mul_ne_zero (NeZero.ne n) hp.ne_zero
  let e := ZMod.chineseRemainder hcop
  let ξ₁ : ℂ := (ζ (n * p)) ^ (e.symm (u₁, 0)).val
  let ξ₂ : ℂ := (ζ (n * p)) ^ (e.symm (0, u₂)).val
  have hsplit := sum_χ_crt_split hcop A u₁ u₂
  rw [hzero] at hsplit
  let d := addOrderOf u₁
  have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite u₁)
  have hd_dvd_n : d ∣ n := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hcop_dp : Nat.Coprime d p := Nat.Coprime.coprime_dvd_left hd_dvd_n hcop
  have hξ₁ : IsPrimitiveRoot ξ₁ d := by
    have h := isPrimitiveRoot_ζ_pow_addOrderOf hN (e.symm (u₁, 0))
    rwa [addOrderOf_crt_fst hcop u₁] at h
  have hξ₂ : IsPrimitiveRoot ξ₂ p := by
    have h := isPrimitiveRoot_ζ_pow_addOrderOf hN (e.symm (0, u₂))
    rwa [addOrderOf_crt_snd hcop u₂, addOrderOf_zmod_prime hp hu₂] at h
  let eFin : Fin p ≃ ZMod p :=
    { toFun := fun j => (j : ZMod p)
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  have hfin_sum : ∑ j : Fin p,
      Polynomial.aeval ξ₁ (maskPoly (level hcop A (j : ZMod p))) * ξ₂ ^ (j : ℕ) = 0 := by
    have hrew : ∑ j : Fin p,
        Polynomial.aeval ξ₁ (maskPoly (level hcop A (j : ZMod p))) * ξ₂ ^ (j : ℕ) =
        ∑ j : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) * ξ₂ ^ j.val := by
      refine Fintype.sum_equiv eFin _ _ fun j => ?_
      simp [eFin, ZMod.val_natCast_of_lt j.isLt]
    rw [hrew, ← hsplit]
  have hconst := const_of_sum_mul_primRoot_eq_zero hd_pos hp hcop_dp hξ₁ hξ₂
    (fun j : Fin p => maskPoly (level hcop A (j : ZMod p))) hfin_sum
  intro j₁ j₂
  have h1 := hconst ⟨j₁.val, ZMod.val_lt j₁⟩ ⟨j₂.val, ZMod.val_lt j₂⟩
  simpa [ZMod.natCast_zmod_val] using h1

/-- Corollary 1: If ∑ a ∈ A, χ_{np} (crt⁻¹(0, u₂)) a = 0 with u₂ ≠ 0, then all p-levels
have equal cardinality (and hence p ∣ A.card). -/
lemma level_card_const_of_sum_zero {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hcop : Nat.Coprime n p) (A : Finset (ZMod (n * p)))
    {u₂ : ZMod p} (hu₂ : u₂ ≠ 0)
    (hzero : ∑ a ∈ A, χ (n * p) ((ZMod.chineseRemainder hcop).symm (0, u₂)) a = 0) :
    ∀ j₁ j₂ : ZMod p, (level hcop A j₁).card = (level hcop A j₂).card := by
  have hconst := level_eval_const_of_sum_zero hp hcop A 0 hu₂ hzero
  intro j₁ j₂
  have h := hconst j₁ j₂
  have hval0 : (ZMod.chineseRemainder hcop).symm ((0 : ZMod n), (0 : ZMod p)) = 0 :=
    map_zero (ZMod.chineseRemainder hcop).symm
  have hval : (ζ (n * p)) ^ ((ZMod.chineseRemainder hcop).symm ((0 : ZMod n), (0 : ZMod p))).val = 1 := by
    rw [hval0]; simp
  rw [hval] at h
  simp only [maskPoly, map_sum, map_pow, aeval_X, one_pow, Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  exact Nat.cast_injective h

/-- Corollary 2 (Levelwise descent): If both (u₁, u₂) (with u₂ ≠ 0) and (u₁, 0) annihilate A,
then u₁ annihilates every level A_j in ZMod n. -/
lemma level_sum_zero_of_both_zero {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hcop : Nat.Coprime n p) (A : Finset (ZMod (n * p)))
    (u₁ : ZMod n) {u₂ : ZMod p} (hu₂ : u₂ ≠ 0)
    (hzero1 : ∑ a ∈ A, χ (n * p) ((ZMod.chineseRemainder hcop).symm (u₁, 0)) a = 0)
    (hzero2 : ∑ a ∈ A, χ (n * p) ((ZMod.chineseRemainder hcop).symm (u₁, u₂)) a = 0) :
    ∀ j : ZMod p, ∑ x ∈ level hcop A j, χ n u₁ x = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN : n * p ≠ 0 := mul_ne_zero (NeZero.ne n) hp.ne_zero
  let e := ZMod.chineseRemainder hcop
  let ξ₁ : ℂ := (ζ (n * p)) ^ (e.symm (u₁, 0)).val
  have hconst := level_eval_const_of_sum_zero hp hcop A u₁ hu₂ hzero2
  have hsplit0 := sum_χ_crt_split hcop A u₁ 0
  rw [hzero1] at hsplit0
  have hval0 : e.symm ((0 : ZMod n), (0 : ZMod p)) = 0 := map_zero e.symm
  have hξ0 : (ζ (n * p)) ^ (e.symm ((0 : ZMod n), (0 : ZMod p))).val = 1 := by rw [hval0]; simp
  change 0 = ∑ j : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) *
    ((ζ (n * p)) ^ (e.symm ((0 : ZMod n), (0 : ZMod p))).val) ^ j.val at hsplit0
  simp only [hξ0, one_pow, mul_one] at hsplit0
  intro j
  have hsum_eq : ∑ j' : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j')) =
      (p : ℂ) * Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) := by
    calc ∑ j' : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j'))
        = ∑ _j' : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) :=
          Finset.sum_congr rfl fun j' _ => hconst j' j
      _ = (p : ℂ) * Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) := by
          simp [ZMod.card]
  have hcj_zero : Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) = 0 := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    exact (mul_eq_zero.mp (hsum_eq.symm.trans hsplit0.symm)).resolve_left hp0
  let d := addOrderOf u₁
  have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite u₁)
  have hξ₁ : IsPrimitiveRoot ξ₁ d := by
    have h := isPrimitiveRoot_ζ_pow_addOrderOf hN (e.symm (u₁, 0))
    rwa [addOrderOf_crt_fst hcop u₁] at h
  have hξn : IsPrimitiveRoot ((ζ n) ^ u₁.val) d :=
    isPrimitiveRoot_ζ_pow_addOrderOf (NeZero.ne n) u₁
  have hdvd : Polynomial.cyclotomic d ℚ ∣ maskPoly (level hcop A j) :=
    (cyclotomic_dvd_iff_aeval_eq_zero hd_pos hξ₁ _).mpr hcj_zero
  have haeval_n : Polynomial.aeval ((ζ n) ^ u₁.val) (maskPoly (level hcop A j)) = 0 :=
    (cyclotomic_dvd_iff_aeval_eq_zero hd_pos hξn _).mp hdvd
  rwa [aeval_maskPoly (NeZero.ne n)] at haeval_n

/-- Corollary 3 (Łaba-Marshall bound): If (u₁, u₂) (u₂ ≠ 0) annihilates A and A.card < p,
then (u₁, 0) also annihilates A. -/
lemma sum_zero_fst_of_card_lt {n p : ℕ} [NeZero n] (hp : p.Prime)
    (hcop : Nat.Coprime n p) (A : Finset (ZMod (n * p)))
    (hcard : A.card < p) (u₁ : ZMod n) {u₂ : ZMod p} (hu₂ : u₂ ≠ 0)
    (hzero : ∑ a ∈ A, χ (n * p) ((ZMod.chineseRemainder hcop).symm (u₁, u₂)) a = 0) :
    ∑ a ∈ A, χ (n * p) ((ZMod.chineseRemainder hcop).symm (u₁, 0)) a = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let e := ZMod.chineseRemainder hcop
  let ξ₁ : ℂ := (ζ (n * p)) ^ (e.symm (u₁, 0)).val
  have hconst := level_eval_const_of_sum_zero hp hcop A u₁ hu₂ hzero
  have hsplit0 := sum_χ_crt_split hcop A u₁ 0
  have hval0 : e.symm ((0 : ZMod n), (0 : ZMod p)) = 0 := map_zero e.symm
  have hξ0 : (ζ (n * p)) ^ (e.symm ((0 : ZMod n), (0 : ZMod p))).val = 1 := by rw [hval0]; simp
  change ∑ a ∈ A, χ (n * p) (e.symm (u₁, 0)) a =
    ∑ j : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) *
    ((ζ (n * p)) ^ (e.symm ((0 : ZMod n), (0 : ZMod p))).val) ^ j.val at hsplit0
  simp only [hξ0, one_pow, mul_one] at hsplit0
  rw [hsplit0]
  by_contra hne
  have hall_ne : ∀ j : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) ≠ 0 := fun j h0 => by
    apply hne
    calc ∑ j' : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j'))
        = ∑ _j' : ZMod p, (0 : ℂ) := Finset.sum_congr rfl fun j' _ => (hconst j' j).trans h0
      _ = 0 := by simp
  have hall_pos : ∀ j : ZMod p, 1 ≤ (level hcop A j).card := fun j => by
    by_contra h0
    have hempty : level hcop A j = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hall_ne j
    simp [hempty, maskPoly]
  have hge : p ≤ A.card := by
    rw [card_eq_sum_level_card hcop A]
    calc p = ∑ _j : ZMod p, (1 : ℕ) := by simp [ZMod.card]
      _ ≤ ∑ j : ZMod p, (level hcop A j).card := Finset.sum_le_sum fun j _ => hall_pos j
  omega

/-- Case 1 of the inductive step: p ∤ A.card. -/
lemma spectral_imp_tiles_case1 {n p : ℕ} [NeZero n] (hp : p.Prime) (hnp : n < p)
    (hcop : Nat.Coprime n p)
    (hIH : ∀ B : Finset (ZMod n), OMA.S_arxiv_2607_26534.Spectral B → OMA.S_arxiv_2607_26534.Tiles B)
    {A S : Finset (ZMod (n * p))} (hAne : A.Nonempty) (hcard : S.card = A.card)
    (horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ a ∈ A, χ (n * p) (x - y) a = 0)
    (hndvd : ¬ p ∣ A.card) :
    OMA.S_arxiv_2607_26534.Tiles A := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN : n * p ≠ 0 := mul_ne_zero (NeZero.ne n) hp.ne_zero
  let e := ZMod.chineseRemainder hcop
  have horth_symm := spectral_symm hN hAne hcard horth
  -- Projection onto ZMod n is injective on both A and S
  have hinjA : Set.InjOn (fun a => (e a).1) (A : Set (ZMod (n * p))) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hdiff_ne : (e (a₁ - a₂)).2 ≠ 0 := by
      intro h2
      apply hne
      apply sub_eq_zero.mp
      apply e.injective
      ext
      · simp [sub_eq_zero.mpr heq]
      · simpa using h2
    have hcrt_eq : e.symm (0, (e (a₁ - a₂)).2) = a₁ - a₂ := by
      apply e.injective
      ext
      · simp [sub_eq_zero.mpr heq]
      · simp
    have hzero : ∑ s ∈ S, χ (n * p) (e.symm (0, (e (a₁ - a₂)).2)) s = 0 := by
      rw [hcrt_eq]; exact horth_symm a₁ ha₁ a₂ ha₂ hne
    have hconst := level_card_const_of_sum_zero hp hcop S hdiff_ne hzero
    have hdvd : p ∣ S.card := by
      rw [card_eq_sum_level_card hcop S]
      refine ⟨(level hcop S 0).card, ?_⟩
      calc ∑ j : ZMod p, (level hcop S j).card
          = ∑ _j : ZMod p, (level hcop S 0).card := Finset.sum_congr rfl fun j _ => hconst j 0
        _ = p * (level hcop S 0).card := by simp [ZMod.card]
    exact hndvd (hcard ▸ hdvd)
  have hinjS : Set.InjOn (fun s => (e s).1) (S : Set (ZMod (n * p))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    have hdiff_ne : (e (s₁ - s₂)).2 ≠ 0 := by
      intro h2
      apply hne
      apply sub_eq_zero.mp
      apply e.injective
      ext
      · simp [sub_eq_zero.mpr heq]
      · simpa using h2
    have hcrt_eq : e.symm (0, (e (s₁ - s₂)).2) = s₁ - s₂ := by
      apply e.injective
      ext
      · simp [sub_eq_zero.mpr heq]
      · simp
    have hzero : ∑ a ∈ A, χ (n * p) (e.symm (0, (e (s₁ - s₂)).2)) a = 0 := by
      rw [hcrt_eq]; exact horth s₁ hs₁ s₂ hs₂ hne
    have hconst := level_card_const_of_sum_zero hp hcop A hdiff_ne hzero
    have hdvd : p ∣ A.card := by
      rw [card_eq_sum_level_card hcop A]
      refine ⟨(level hcop A 0).card, ?_⟩
      calc ∑ j : ZMod p, (level hcop A j).card
          = ∑ _j : ZMod p, (level hcop A 0).card := Finset.sum_congr rfl fun j _ => hconst j 0
        _ = p * (level hcop A 0).card := by simp [ZMod.card]
    exact hndvd hdvd
  let B : Finset (ZMod n) := A.image (fun a => (e a).1)
  let T : Finset (ZMod n) := S.image (fun s => (e s).1)
  have hBcard : B.card = A.card := Finset.card_image_of_injOn hinjA
  have hTcard : T.card = S.card := Finset.card_image_of_injOn hinjS
  have hAlt : A.card < p := by
    calc A.card = B.card := hBcard.symm
      _ ≤ Fintype.card (ZMod n) := Finset.card_le_univ B
      _ = n := ZMod.card n
      _ < p := hnp
  -- Show B is spectral in ZMod n with spectrum T
  have hBspec : OMA.S_arxiv_2607_26534.Spectral B := by
    refine ⟨hAne.image _, T, by rw [hTcard, hBcard, hcard], ?_⟩
    intro x hx y hy hxy
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hy
    have hsne : s₁ ≠ s₂ := fun h => hxy (by rw [h])
    have hsum0 : ∑ a ∈ A, χ (n * p) (e.symm ((e s₁).1 - (e s₂).1, 0)) a = 0 := by
      have horth' : ∑ a ∈ A, χ (n * p) (e.symm ((e s₁).1 - (e s₂).1, (e s₁).2 - (e s₂).2)) a = 0 := by
        have : e.symm ((e s₁).1 - (e s₂).1, (e s₁).2 - (e s₂).2) = s₁ - s₂ := by
          apply e.injective
          rw [RingEquiv.apply_symm_apply, map_sub]
          rfl
        rw [this]
        exact horth s₁ hs₁ s₂ hs₂ hsne
      by_cases h2 : (e s₁).2 - (e s₂).2 = 0
      · rwa [h2] at horth'
      · exact sum_zero_fst_of_card_lt hp hcop A hAlt _ h2 horth'
    let u₁ := (e s₁).1 - (e s₂).1
    let ξ₁ : ℂ := (ζ (n * p)) ^ (e.symm (u₁, 0)).val
    have hsplit0 := sum_χ_crt_split hcop A u₁ 0
    have hval0 : e.symm ((0 : ZMod n), (0 : ZMod p)) = 0 := map_zero e.symm
    have hξ0 : (ζ (n * p)) ^ (e.symm ((0 : ZMod n), (0 : ZMod p))).val = 1 := by rw [hval0]; simp
    change ∑ a ∈ A, χ (n * p) (e.symm (u₁, 0)) a =
      ∑ j : ZMod p, Polynomial.aeval ξ₁ (maskPoly (level hcop A j)) *
      ((ζ (n * p)) ^ (e.symm ((0 : ZMod n), (0 : ZMod p))).val) ^ j.val at hsplit0
    simp only [hξ0, one_pow, mul_one] at hsplit0
    have haeval_B : Polynomial.aeval ξ₁ (maskPoly B) = 0 := by
      rw [← hsum0, hsplit0]
      simp only [maskPoly, map_sum, map_pow, aeval_X]
      rw [Finset.sum_image hinjA]
      have hLHS : ∑ a ∈ A, ξ₁ ^ (e a).1.val =
          ∑ a : ZMod (n * p), if a ∈ A then ξ₁ ^ (e a).1.val else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hLHS, ← Fintype.sum_equiv e.symm.toEquiv
        (fun xy => if e.symm xy ∈ A then ξ₁ ^ (e (e.symm xy)).1.val else 0)
        (fun a => if a ∈ A then ξ₁ ^ (e a).1.val else 0) (fun _ => rfl)]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [RingEquiv.apply_symm_apply, ← Finset.sum_filter]
      rfl
    let d := addOrderOf u₁
    have hd_pos : 0 < d := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite u₁)
    have hξ₁ : IsPrimitiveRoot ξ₁ d := by
      have h := isPrimitiveRoot_ζ_pow_addOrderOf hN (e.symm (u₁, 0))
      rwa [addOrderOf_crt_fst hcop u₁] at h
    have hξn : IsPrimitiveRoot ((ζ n) ^ u₁.val) d :=
      isPrimitiveRoot_ζ_pow_addOrderOf (NeZero.ne n) u₁
    have hdvd : Polynomial.cyclotomic d ℚ ∣ maskPoly B :=
      (cyclotomic_dvd_iff_aeval_eq_zero hd_pos hξ₁ _).mpr haeval_B
    have hzero_n := (cyclotomic_dvd_iff_aeval_eq_zero hd_pos hξn _).mp hdvd
    rw [aeval_maskPoly (NeZero.ne n)] at hzero_n
    exact hzero_n
  -- Lift tiling complement C of B in ZMod n to C × ZMod p in ZMod (n * p)
  obtain ⟨C, hC⟩ := hIH B hBspec
  let D : Finset (ZMod (n * p)) := (C ×ˢ (Finset.univ : Finset (ZMod p))).image e.symm
  refine ⟨D, fun x => ?_⟩
  obtain ⟨⟨⟨b0, hb0⟩, ⟨c0, hc0⟩⟩, hbc0, huniq_n⟩ := hC (e x).1
  obtain ⟨a0, ha0, ha0_eq⟩ := Finset.mem_image.mp hb0
  let d0 : ZMod (n * p) := e.symm (c0, (e x).2 - (e a0).2)
  have hd0 : d0 ∈ D := Finset.mem_image.mpr
    ⟨(c0, (e x).2 - (e a0).2), Finset.mem_product.mpr ⟨hc0, Finset.mem_univ _⟩, rfl⟩
  refine ⟨⟨⟨a0, ha0⟩, ⟨d0, hd0⟩⟩, ?_, ?_⟩
  · apply e.injective
    simp only [map_add, d0, RingEquiv.apply_symm_apply]
    ext
    · simpa [ha0_eq] using hbc0
    · simp
  · rintro ⟨⟨a1, ha1⟩, ⟨d1, hd1⟩⟩ heq
    obtain ⟨⟨c1, j1⟩, hcj1, rfl⟩ := Finset.mem_image.mp hd1
    have hc1 : c1 ∈ C := (Finset.mem_product.mp hcj1).1
    have hb1 : (e a1).1 ∈ B := Finset.mem_image_of_mem _ ha1
    have h1eq : (e a1).1 + c1 = (e x).1 := by
      have := congrArg (fun z => (e z).1) heq
      simpa [map_add] using this
    have hpair := huniq_n ⟨⟨(e a1).1, hb1⟩, ⟨c1, hc1⟩⟩ h1eq
    have ha1_fst : (e a1).1 = (e a0).1 := by
      have := congrArg (fun p => (p.1 : ZMod n)) hpair
      simpa [ha0_eq] using this
    have ha1_eq : a1 = a0 := hinjA ha1 ha0 ha1_fst
    have hc1_eq : c1 = c0 := congrArg (fun p => (p.2 : ZMod n)) hpair
    have hj1_eq : j1 = (e x).2 - (e a0).2 := by
      have h2 := congrArg (fun z => (e z).2) heq
      simp only [map_add, RingEquiv.apply_symm_apply, ha1_eq] at h2
      exact eq_sub_of_add_eq' h2
    subst ha1_eq; subst hc1_eq; subst hj1_eq
    rfl

/-- Case 2 of the inductive step: p ∣ A.card. -/
lemma spectral_imp_tiles_case2 {n p : ℕ} [NeZero n] (hsq : Squarefree n)
    (hp : p.Prime) (hnp : n < p) (hcop : Nat.Coprime n p)
    (hIH : ∀ B : Finset (ZMod n), OMA.S_arxiv_2607_26534.Spectral B → OMA.S_arxiv_2607_26534.Tiles B)
    {A S : Finset (ZMod (n * p))} (hAne : A.Nonempty) (hcard : S.card = A.card)
    (horth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ a ∈ A, χ (n * p) (x - y) a = 0)
    (hdvd : p ∣ A.card) :
    OMA.S_arxiv_2607_26534.Tiles A := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hN : n * p ≠ 0 := mul_ne_zero (NeZero.ne n) hp.ne_zero
  let e := ZMod.chineseRemainder hcop
  have horth_symm := spectral_symm hN hAne hcard horth
  obtain ⟨ℓ, hℓ⟩ := hdvd
  have hℓpos : 0 < ℓ := by
    have := hAne.card_pos; rw [hℓ] at this; exact Nat.pos_of_mul_pos_left this
  -- Since |S| = p * ℓ ≥ p > n, projection onto ZMod n is not injective on S (and on A)
  have hS_not_inj : ¬ Set.InjOn (fun s => (e s).1) (S : Set (ZMod (n * p))) := by
    intro hinj
    have hle : S.card ≤ n := by
      rw [← Finset.card_image_of_injOn hinj]
      calc (S.image (fun s => (e s).1)).card ≤ Fintype.card (ZMod n) := Finset.card_le_univ _
        _ = n := ZMod.card n
    have hge : p ≤ S.card := by rw [hcard, hℓ]; exact Nat.le_mul_of_pos_right p hℓpos
    omega
  have hA_not_inj : ¬ Set.InjOn (fun a => (e a).1) (A : Set (ZMod (n * p))) := by
    intro hinj
    have hle : A.card ≤ n := by
      rw [← Finset.card_image_of_injOn hinj]
      calc (A.image (fun a => (e a).1)).card ≤ Fintype.card (ZMod n) := Finset.card_le_univ _
        _ = n := ZMod.card n
    have hge : p ≤ A.card := by rw [hℓ]; exact Nat.le_mul_of_pos_right p hℓpos
    omega
  -- All p-levels of A have cardinality ℓ
  have hA_level_card : ∀ j : ZMod p, (level hcop A j).card = ℓ := by
    simp only [Set.InjOn, not_forall] at hS_not_inj
    obtain ⟨s₁, hs₁, s₂, hs₂, heq, hne⟩ := hS_not_inj
    have hdiff_ne : (e (s₁ - s₂)).2 ≠ 0 := by
      intro h2; apply hne; apply sub_eq_zero.mp; apply e.injective
      ext
      · simp [sub_eq_zero.mpr heq]
      · simpa using h2
    have hcrt_eq : e.symm (0, (e (s₁ - s₂)).2) = s₁ - s₂ := by
      apply e.injective; ext <;> simp [sub_eq_zero.mpr heq]
    have hzero : ∑ a ∈ A, χ (n * p) (e.symm (0, (e (s₁ - s₂)).2)) a = 0 := by
      rw [hcrt_eq]; exact horth s₁ hs₁ s₂ hs₂ hne
    have hconst := level_card_const_of_sum_zero hp hcop A hdiff_ne hzero
    intro j
    have hsum : A.card = p * (level hcop A j).card := by
      rw [card_eq_sum_level_card hcop A]
      calc ∑ j' : ZMod p, (level hcop A j').card
          = ∑ _j' : ZMod p, (level hcop A j).card := Finset.sum_congr rfl fun j' _ => hconst j' j
        _ = p * (level hcop A j).card := by simp [ZMod.card]
    rw [hℓ] at hsum
    exact Nat.eq_of_mul_eq_mul_left hp.pos hsum.symm
  -- All p-levels of S have cardinality ℓ
  have hS_level_card : ∀ j : ZMod p, (level hcop S j).card = ℓ := by
    simp only [Set.InjOn, not_forall] at hA_not_inj
    obtain ⟨a₁, ha₁, a₂, ha₂, heq, hne⟩ := hA_not_inj
    have hdiff_ne : (e (a₁ - a₂)).2 ≠ 0 := by
      intro h2; apply hne; apply sub_eq_zero.mp; apply e.injective
      ext
      · simp [sub_eq_zero.mpr heq]
      · simpa using h2
    have hcrt_eq : e.symm (0, (e (a₁ - a₂)).2) = a₁ - a₂ := by
      apply e.injective; ext <;> simp [sub_eq_zero.mpr heq]
    have hzero : ∑ s ∈ S, χ (n * p) (e.symm (0, (e (a₁ - a₂)).2)) s = 0 := by
      rw [hcrt_eq]; exact horth_symm a₁ ha₁ a₂ ha₂ hne
    have hconst := level_card_const_of_sum_zero hp hcop S hdiff_ne hzero
    intro j
    have hsum : S.card = p * (level hcop S j).card := by
      rw [card_eq_sum_level_card hcop S]
      calc ∑ j' : ZMod p, (level hcop S j').card
          = ∑ _j' : ZMod p, (level hcop S j).card := Finset.sum_congr rfl fun j' _ => hconst j' j
        _ = p * (level hcop S j).card := by simp [ZMod.card]
    rw [hcard, hℓ] at hsum
    exact Nat.eq_of_mul_eq_mul_left hp.pos hsum.symm
  -- Find a non-exceptional level j₀ : ZMod p where every x ∈ level S j₀ appears in another level
  have hex_good : ∃ j₀ : ZMod p, ∀ x ∈ level hcop S j₀, ∃ j' : ZMod p, j' ≠ j₀ ∧ x ∈ level hcop S j' := by
    by_contra hall_bad
    push Not at hall_bad
    -- For every j : ZMod p, pick x_j ∈ level S j that appears in no other level
    choose f hf_mem hf_uniq using hall_bad
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      exact hf_uniq j₁ j₂ (Ne.symm hne) (heq ▸ hf_mem j₂)
    have hle : Fintype.card (ZMod p) ≤ Fintype.card (ZMod n) := Fintype.card_le_of_injective f hf_inj
    simp only [ZMod.card] at hle
    omega
  obtain ⟨j₀, hj₀⟩ := hex_good
  let E : Finset (ZMod n) := level hcop S j₀
  -- Show E is a spectrum of every level A_j
  have hlevel_tiles : ∀ j : ZMod p, OMA.S_arxiv_2607_26534.Tiles (level hcop A j) := fun j => by
    apply hIH
    refine ⟨Finset.card_pos.mp (by rw [hA_level_card j]; exact hℓpos), E,
      by rw [hS_level_card j₀, hA_level_card j], ?_⟩
    intro x hx y hy hxy
    obtain ⟨j', hj'ne, hx'⟩ := hj₀ x hx
    have hmem1 : e.symm (x, j₀) ∈ S := (mem_level hcop S j₀ x).mp hx
    have hmem2 : e.symm (y, j₀) ∈ S := (mem_level hcop S j₀ y).mp hy
    have hmem3 : e.symm (x, j') ∈ S := (mem_level hcop S j' x).mp hx'
    have hne12 : e.symm (x, j₀) ≠ e.symm (y, j₀) := fun h => hxy (by
      have := congrArg (fun z => (e z).1) h; simpa using this)
    have hne32 : e.symm (x, j') ≠ e.symm (y, j₀) := fun h => hxy (by
      have := congrArg (fun z => (e z).1) h; simpa using this)
    have hzero1 : ∑ a ∈ A, χ (n * p) (e.symm (x - y, 0)) a = 0 := by
      have : e.symm (x - y, 0) = e.symm (x, j₀) - e.symm (y, j₀) := by
        apply e.injective; simp
      rw [this]; exact horth _ hmem1 _ hmem2 hne12
    have hzero2 : ∑ a ∈ A, χ (n * p) (e.symm (x - y, j' - j₀)) a = 0 := by
      have : e.symm (x - y, j' - j₀) = e.symm (x, j') - e.symm (y, j₀) := by
        apply e.injective; simp
      rw [this]; exact horth _ hmem3 _ hmem2 hne32
    exact level_sum_zero_of_both_zero hp hcop A (x - y) (sub_ne_zero.mpr hj'ne) hzero1 hzero2 j
  -- Every level A_j tiles ZMod n with the SAME canonical complement H = ℓ · ZMod n
  let H : Finset (ZMod n) := Finset.univ.image (fun y : ZMod n => (ℓ : ZMod n) * y)
  have hlevel_can : ∀ j : ZMod p, IsTiling (level hcop A j) H := fun j => by
    have h := tiles_canonical_complement hsq (hlevel_tiles j)
    rwa [hA_level_card j] at h
  -- Lift H × {0} to ZMod (n * p)
  let D : Finset (ZMod (n * p)) := H.image (fun h => e.symm (h, 0))
  refine ⟨D, fun x => ?_⟩
  obtain ⟨⟨⟨a0_n, ha0_n⟩, ⟨h0, hh0⟩⟩, hah0, huniq_n⟩ := hlevel_can (e x).2 (e x).1
  have ha0 : e.symm (a0_n, (e x).2) ∈ A := (mem_level hcop A (e x).2 a0_n).mp ha0_n
  have hd0 : e.symm (h0, 0) ∈ D := Finset.mem_image_of_mem _ hh0
  refine ⟨⟨⟨e.symm (a0_n, (e x).2), ha0⟩, ⟨e.symm (h0, 0), hd0⟩⟩, ?_, ?_⟩
  · apply e.injective
    simp only [map_add, RingEquiv.apply_symm_apply]
    ext
    · simpa using hah0
    · simp
  · rintro ⟨⟨a1, ha1⟩, ⟨d1, hd1⟩⟩ heq
    obtain ⟨h1, hh1, rfl⟩ := Finset.mem_image.mp hd1
    have hj_eq : (e a1).2 = (e x).2 := by
      have := congrArg (fun z => (e z).2) heq
      simpa [map_add] using this
    have ha1_mem : (e a1).1 ∈ level hcop A (e x).2 := by
      rw [mem_level]
      have : e.symm ((e a1).1, (e x).2) = a1 := by
        apply e.injective; ext <;> simp [hj_eq]
      rwa [this]
    have h1_eq : (e a1).1 + h1 = (e x).1 := by
      have := congrArg (fun z => (e z).1) heq
      simpa [map_add] using this
    have hpair := huniq_n ⟨⟨(e a1).1, ha1_mem⟩, ⟨h1, hh1⟩⟩ h1_eq
    have ha1_fst : (e a1).1 = a0_n := congrArg (fun p => (p.1 : ZMod n)) hpair
    have hh1_eq : h1 = h0 := congrArg (fun p => (p.2 : ZMod n)) hpair
    have ha1_eq : a1 = e.symm (a0_n, (e x).2) := by
      apply e.injective; ext <;> simp [ha1_fst, hj_eq]
    subst ha1_eq; subst hh1_eq
    rfl

/-- Full inductive step: S-T(ZMod n) → S-T(ZMod (n * p)) for square-free n and prime p > n. -/
lemma spectral_imp_tiles_mul_prime {n p : ℕ} [NeZero n] (hsq : Squarefree n)
    (hp : p.Prime) (hnp : n < p)
    (hIH : ∀ B : Finset (ZMod n), OMA.S_arxiv_2607_26534.Spectral B → OMA.S_arxiv_2607_26534.Tiles B)
    (A : Finset (ZMod (n * p))) (hA : OMA.S_arxiv_2607_26534.Spectral A) :
    OMA.S_arxiv_2607_26534.Tiles A := by
  have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (NeZero.ne n)) hnp)).symm
  obtain ⟨hAne, S, hcard, horth⟩ := hA
  by_cases hdvd : p ∣ A.card
  · exact spectral_imp_tiles_case2 hsq hp hnp hcop hIH hAne hcard horth hdvd
  · exact spectral_imp_tiles_case1 hp hnp hcop hIH hAne hcard horth hdvd

/-! ### Part 5: Base Case (Prime Modulus) and Final Induction -/

/-- Base case: every spectral subset of ZMod p (p prime) tiles ZMod p. -/
lemma spectral_imp_tiles_prime {p : ℕ} (hp : p.Prime)
    (A : Finset (ZMod p)) (hA : OMA.S_arxiv_2607_26534.Spectral A) :
    OMA.S_arxiv_2607_26534.Tiles A := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hAne, S, hcard, horth⟩ := hA
  by_cases h1 : A.card = 1
  · obtain ⟨a0, hAeq⟩ := Finset.card_eq_one.mp h1
    rw [hAeq]
    refine ⟨Finset.univ, fun x => ⟨⟨⟨a0, Finset.mem_singleton_self _⟩,
      ⟨x - a0, Finset.mem_univ _⟩⟩, by simp, ?_⟩⟩
    rintro ⟨⟨a1, ha1⟩, ⟨b1, _⟩⟩ heq
    have ha : a1 = a0 := Finset.mem_singleton.mp ha1
    subst ha
    have hb : b1 = x - a1 := eq_sub_of_add_eq' heq
    subst hb
    rfl
  · have hge2 : 2 ≤ S.card := by have := hAne.card_pos; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hzero : ∑ a ∈ A, χ p (x - y) a = 0 := horth x hx y hy hxy
    have hξ : IsPrimitiveRoot ((ζ p) ^ (x - y).val) p := by
      have h := isPrimitiveRoot_ζ_pow_addOrderOf hp.ne_zero (x - y)
      rwa [addOrderOf_zmod_prime hp (sub_ne_zero.mpr hxy)] at h
    let eFin : Fin p ≃ ZMod p :=
      { toFun := fun j => (j : ZMod p)
        invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
        left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    have hsum_fin : ∑ j : Fin p,
        Polynomial.aeval (1 : ℂ) (if (j : ZMod p) ∈ A then (1 : Polynomial ℚ) else 0) *
        ((ζ p) ^ (x - y).val) ^ (j : ℕ) = 0 := by
      have hrew : ∑ j : Fin p,
          Polynomial.aeval (1 : ℂ) (if (j : ZMod p) ∈ A then (1 : Polynomial ℚ) else 0) *
          ((ζ p) ^ (x - y).val) ^ (j : ℕ) = ∑ a ∈ A, χ p (x - y) a := by
        have h1' : ∑ j : Fin p,
            Polynomial.aeval (1 : ℂ) (if (j : ZMod p) ∈ A then (1 : Polynomial ℚ) else 0) *
            ((ζ p) ^ (x - y).val) ^ (j : ℕ) =
            ∑ a : ZMod p, if a ∈ A then χ p (x - y) a else 0 := by
          refine Fintype.sum_equiv eFin _ _ fun j => ?_
          by_cases hmem : (j : ZMod p) ∈ A
          · simp only [eFin, Equiv.coe_fn_mk, hmem, ↓reduceIte, map_one, one_mul]
            rw [χ_eq_pow_mul hp.ne_zero, ← pow_mul, ZMod.val_natCast_of_lt j.isLt]
          · simp [eFin, hmem]
        rw [h1', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hrew, hzero]
    have hconst := const_of_sum_mul_primRoot_eq_zero zero_lt_one hp (Nat.coprime_one_left p)
      IsPrimitiveRoot.one hξ (fun j : Fin p => if (j : ZMod p) ∈ A then 1 else 0) hsum_fin
    obtain ⟨a0, ha0⟩ := hAne
    have hall : A = Finset.univ := by
      ext a
      simp only [Finset.mem_univ, iff_true]
      have hc := hconst ⟨a.val, ZMod.val_lt a⟩ ⟨a0.val, ZMod.val_lt a0⟩
      simp only [ZMod.natCast_zmod_val, ha0, ↓reduceIte, map_one] at hc
      by_contra hnot
      simp only [hnot, ↓reduceIte, map_zero] at hc
      exact zero_ne_one hc
    rw [hall]
    refine ⟨{0}, fun x => ⟨⟨⟨x, Finset.mem_univ _⟩, ⟨0, Finset.mem_singleton_self _⟩⟩,
      by simp, ?_⟩⟩
    rintro ⟨⟨a1, _⟩, ⟨b1, hb1⟩⟩ heq
    have hb : b1 = 0 := Finset.mem_singleton.mp hb1
    subst hb
    have ha : a1 = x := by simpa using heq
    subst ha
    rfl

/-- Helper: product of rapidly growing primes is square-free and positive. -/
lemma prod_primes_pos_and_squarefree :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      (∀ i, (p i).Prime) →
      (∀ i : Fin k, 0 < i.val →
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p j) < p i) →
      (∏ i, p i) ≠ 0 ∧ Squarefree (∏ i, p i) := by
  intro k
  induction k with
  | zero =>
    intro _ _ _
    exact ⟨one_ne_zero, squarefree_one⟩
  | succ k ih =>
    intro p hp hgrow
    let p' : Fin k → ℕ := fun i => p i.castSucc
    have hp' : ∀ i, (p' i).Prime := fun i => hp i.castSucc
    have hgrow' : ∀ i : Fin k, 0 < i.val →
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p' j) < p' i := fun i hi => by
      have h := hgrow i.castSucc hi
      have hfilt : (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j < i.castSucc), p j) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p' j := by
        refine Finset.prod_bij (fun j hj => ⟨j.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact lt_trans hj i.isLt⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          refine ⟨j.castSucc, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj
        · intro j _; rfl
      rwa [hfilt] at h
    obtain ⟨hne', hsq'⟩ := ih p' hp' hgrow'
    rw [Fin.prod_univ_castSucc]
    refine ⟨mul_ne_zero hne' (hp (Fin.last k)).ne_zero, ?_⟩
    by_cases hk : k = 0
    · subst hk
      simpa using (hp (Fin.last 0)).squarefree
    · have hlt : (∏ i : Fin k, p' i) < p (Fin.last k) := by
        have h := hgrow (Fin.last k) (Nat.pos_of_ne_zero hk)
        have hfilt : (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j < Fin.last k), p j) =
            ∏ i : Fin k, p' i := by
          refine Finset.prod_bij (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact hj⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; refine ⟨j.castSucc, ?_, rfl⟩
            simp [Fin.lt_def, j.isLt]
          · intro _ _; rfl
        rwa [hfilt] at h
      have hcop : Nat.Coprime (∏ i : Fin k, p' i) (p (Fin.last k)) :=
        ((hp (Fin.last k)).coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne') hlt)).symm
      exact (Nat.squarefree_mul hcop).mpr ⟨hsq', (hp (Fin.last k)).squarefree⟩

/-- Main induction for spectral → tiles on rapidly growing primes. -/
lemma spectral_imp_tiles_growing :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      0 < k → (∀ i, (p i).Prime) →
      (∀ i : Fin k, 0 < i.val →
        (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p j) < p i) →
      ∀ A : Finset (ZMod (∏ i, p i)),
        OMA.S_arxiv_2607_26534.Spectral A → OMA.S_arxiv_2607_26534.Tiles A := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro p _ hp hgrow
    by_cases hk : k = 0
    · subst hk
      have hprod : (∏ i : Fin 1, p i) = p 0 := Fin.prod_univ_one p
      rw [hprod]
      exact spectral_imp_tiles_prime (hp 0)
    · let p' : Fin k → ℕ := fun i => p i.castSucc
      have hp' : ∀ i, (p' i).Prime := fun i => hp i.castSucc
      have hgrow' : ∀ i : Fin k, 0 < i.val →
          (∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p' j) < p' i := fun i hi => by
        have h := hgrow i.castSucc hi
        have hfilt : (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j < i.castSucc), p j) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin k => j < i), p' j := by
          refine Finset.prod_bij (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact lt_trans hj i.isLt⟩) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; refine ⟨j.castSucc, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          · intro _ _; rfl
        rwa [hfilt] at h
      have hIH := ih p' (Nat.pos_of_ne_zero hk) hp' hgrow'
      obtain ⟨hne', hsq'⟩ := prod_primes_pos_and_squarefree k p' hp' hgrow'
      have : NeZero (∏ i : Fin k, p' i) := ⟨hne'⟩
      have hlt : (∏ i : Fin k, p' i) < p (Fin.last k) := by
        have h := hgrow (Fin.last k) (Nat.pos_of_ne_zero hk)
        have hfilt : (∏ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j < Fin.last k), p j) =
            ∏ i : Fin k, p' i := by
          refine Finset.prod_bij (fun j hj => ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; exact hj⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; refine ⟨j.castSucc, ?_, rfl⟩; simp [Fin.lt_def, j.isLt]
          · intro _ _; rfl
        rwa [hfilt] at h
      rw [Fin.prod_univ_castSucc]
      exact spectral_imp_tiles_mul_prime hsq' (hp (Fin.last k)) hlt hIH

end OMA.Fuglede

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_26534.main := by
  intro k p hk _ hp hgrow A
  obtain ⟨hne, hsq⟩ := OMA.Fuglede.prod_primes_pos_and_squarefree k p hp hgrow
  exact ⟨OMA.Fuglede.spectral_imp_tiles_growing k p hk hp hgrow A,
    OMA.Fuglede.tiles_imp_spectral hne hsq⟩
