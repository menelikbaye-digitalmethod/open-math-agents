import OMAStatements.S_mo_306120

namespace MO306120

open OMA.S_mo_306120
open scoped Matrix

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev K := ZMod 2

abbrev I3 (n : ℕ) : Ideal (MvPolynomial (Fin 3) K) :=
  Ideal.span (Set.range fun i : Fin 3 => (MvPolynomial.X i : MvPolynomial (Fin 3) K) ^ n)

abbrev I2 (n : ℕ) : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span (Set.range fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) K) ^ n)

abbrev R3 (n : ℕ) := MvPolynomial (Fin 3) K ⧸ I3 n
def S2 (n : ℕ) := MvPolynomial (Fin 2) K ⧸ I2 n
instance (n : ℕ) : CommRing (S2 n) := Ideal.Quotient.commRing (I2 n)
instance (n : ℕ) : Algebra K (S2 n) := Ideal.Quotient.algebra K

def g3 : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2

def a (n : ℕ) : ℕ :=
  Module.finrank K
    (LinearMap.ker (Algebra.lmul K (R3 n) (Ideal.Quotient.mk (I3 n) g3)))

lemma kernelSeries_coeff (n : ℕ) :
    (PowerSeries.coeff n) (kernelSeries K MvPolynomial.X g3) = (a n : ℚ) := by
  simp [kernelSeries, a, R3, I3]

/-! ### Step 1: Ideal membership and reduction from 3 variables to 2 variables -/

lemma mem_span_pow_iff {r : ℕ} (n : ℕ) (f : MvPolynomial (Fin r) K) :
    f ∈ Ideal.span (Set.range fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) K) ^ n) ↔
      ∀ d : Fin r →₀ ℕ, (∀ i : Fin r, d i < n) → MvPolynomial.coeff d f = 0 := by
  let I : Ideal (MvPolynomial (Fin r) K) :=
    Ideal.span (Set.range fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) K) ^ n)
  let J : Ideal (MvPolynomial (Fin r) K) :=
    { carrier := {f | ∀ d : Fin r →₀ ℕ, (∀ i : Fin r, d i < n) → MvPolynomial.coeff d f = 0}
      zero_mem' := fun d _ => by simp
      add_mem' := fun {f₁ f₂} h₁ h₂ d hd => by simp [h₁ d hd, h₂ d hd]
      smul_mem' := fun p {f} hf d hd => by
        rw [smul_eq_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hb : ∀ i : Fin r, x.2 i < n := fun i => by
          have := hd i
          have hle : x.2 i ≤ (x.1 + x.2) i := by simp
          rw [hx] at hle
          omega
        simp [hf x.2 hb] }
  constructor
  · intro hf
    have hIJ : I ≤ J := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩ d hd
      dsimp only
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exfalso
        have hi := hd i
        rw [← h] at hi
        simp at hi
      · rfl
    exact hIJ hf
  · intro hf
    rw [f.as_sum]
    refine Ideal.sum_mem I fun d hd => ?_
    have hex : ∃ i : Fin r, n ≤ d i := by
      by_contra hall
      push Not at hall
      exact MvPolynomial.mem_support_iff.mp hd (hf d hall)
    obtain ⟨i, hi⟩ := hex
    have hd_eq : d = (d - Finsupp.single i n) + Finsupp.single i n := by
      ext j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hj
      · subst hj; omega
      · simp
    have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d f) =
        MvPolynomial.monomial (d - Finsupp.single i n) (MvPolynomial.coeff d f) *
          (MvPolynomial.X i : MvPolynomial (Fin r) K) ^ n := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one, ← hd_eq]
    rw [hmon]
    exact Ideal.mul_mem_left I _ (Ideal.subset_span ⟨i, rfl⟩)

lemma nontrivial_S2 {n : ℕ} (hn : 1 ≤ n) : Nontrivial (S2 n) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  intro htop
  have h1 : (1 : MvPolynomial (Fin 2) K) ∈ I2 n := by rw [htop]; trivial
  rw [mem_span_pow_iff] at h1
  have h0 := h1 0 (fun i => by simpa using (by omega : 0 < n))
  simp [MvPolynomial.coeff_one] at h0

def involFun : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval fun i : Fin 3 =>
    if i = 0 then g3 else MvPolynomial.X i

lemma involFun_X0 : involFun (MvPolynomial.X 0) = g3 := by
  simp [involFun]

lemma involFun_X1 : involFun (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [involFun]

lemma involFun_X2 : involFun (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  simp [involFun]

lemma involFun_comp : involFun.comp involFun = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change involFun (involFun (MvPolynomial.X 0)) = MvPolynomial.X 0
    rw [involFun_X0, g3, map_add, map_add, involFun_X0, involFun_X1, involFun_X2, g3]
    have h2 : ∀ x : MvPolynomial (Fin 3) K, x + x = 0 := fun x => by
      rw [← two_mul]
      have : (2 : MvPolynomial (Fin 3) K) = 0 := by
        rw [← map_ofNat MvPolynomial.C 2, show (2 : K) = 0 by decide, map_zero]
      rw [this, zero_mul]
    generalize (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = x0
    generalize (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = x1
    generalize (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = x2
    calc (x0 + x1 + x2) + x1 + x2
        = x0 + (x1 + x1) + (x2 + x2) := by ring
      _ = x0 := by rw [h2, h2, add_zero, add_zero]
  · change involFun (involFun (MvPolynomial.X 1)) = MvPolynomial.X 1
    rw [involFun_X1, involFun_X1]
  · change involFun (involFun (MvPolynomial.X 2)) = MvPolynomial.X 2
    rw [involFun_X2, involFun_X2]

def invol : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K :=
  AlgEquiv.ofAlgHom involFun involFun involFun_comp involFun_comp

lemma invol_X0 : invol (MvPolynomial.X 0) = g3 := involFun_X0
lemma invol_X1 : invol (MvPolynomial.X 1) = MvPolynomial.X 1 := involFun_X1
lemma invol_X2 : invol (MvPolynomial.X 2) = MvPolynomial.X 2 := involFun_X2

lemma invol_invol (f : MvPolynomial (Fin 3) K) : invol (invol f) = f :=
  congrArg (fun e : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K => e f) involFun_comp

lemma invol_g3 : invol g3 = MvPolynomial.X 0 := by
  rw [← invol_X0, invol_invol]

def mkS2 (n : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] S2 n :=
  Ideal.Quotient.mkₐ K (I2 n)

def y2 (n : ℕ) : S2 n := mkS2 n (MvPolynomial.X 0)
def z2 (n : ℕ) : S2 n := mkS2 n (MvPolynomial.X 1)

lemma y2_pow_eq_zero (n : ℕ) : y2 n ^ n = 0 := by
  rw [y2, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨0, rfl⟩)

lemma z2_pow_eq_zero (n : ℕ) : z2 n ^ n = 0 := by
  rw [z2, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨1, rfl⟩)

def polyP (n : ℕ) : Polynomial (S2 n) :=
  (Polynomial.X + Polynomial.C (y2 n + z2 n)) ^ n

def projPoly (n : ℕ) : MvPolynomial (Fin 3) K →ₐ[K] Polynomial (S2 n) :=
  (Polynomial.mapAlgHom (mkS2 n)).comp (MvPolynomial.finSuccEquiv K 2).toAlgHom

lemma projPoly_surjective (n : ℕ) : Function.Surjective (projPoly n) := by
  intro p
  obtain ⟨q, hq⟩ := Polynomial.map_surjective (mkS2 n).toRingHom Ideal.Quotient.mk_surjective p
  refine ⟨(MvPolynomial.finSuccEquiv K 2).symm q, ?_⟩
  change Polynomial.map (mkS2 n).toRingHom ((MvPolynomial.finSuccEquiv K 2)
    ((MvPolynomial.finSuccEquiv K 2).symm q)) = p
  rw [AlgEquiv.apply_symm_apply, hq]

lemma projPoly_X0 (n : ℕ) : projPoly n (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map (mkS2 n).toRingHom ((MvPolynomial.finSuccEquiv K 2) (MvPolynomial.X 0)) =
    Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero]
  simp

lemma projPoly_X1 (n : ℕ) : projPoly n (MvPolynomial.X 1) = Polynomial.C (y2 n) := by
  change Polynomial.map (mkS2 n).toRingHom
    ((MvPolynomial.finSuccEquiv K 2) (MvPolynomial.X (Fin.succ 0))) = Polynomial.C (y2 n)
  rw [MvPolynomial.finSuccEquiv_X_succ]
  rw [Polynomial.map_C]
  rfl

lemma projPoly_X2 (n : ℕ) : projPoly n (MvPolynomial.X 2) = Polynomial.C (z2 n) := by
  change Polynomial.map (mkS2 n).toRingHom
    ((MvPolynomial.finSuccEquiv K 2) (MvPolynomial.X (Fin.succ 1))) = Polynomial.C (z2 n)
  rw [MvPolynomial.finSuccEquiv_X_succ]
  rw [Polynomial.map_C]
  rfl

lemma projPoly_g3 (n : ℕ) : projPoly n g3 = Polynomial.X + Polynomial.C (y2 n + z2 n) := by
  simp [g3, projPoly_X0, projPoly_X1, projPoly_X2, map_add, add_assoc]

lemma ker_projPoly (n : ℕ) :
    RingHom.ker (projPoly n : MvPolynomial (Fin 3) K →+* Polynomial (S2 n)) =
      Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ n,
                  (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ n} := by
  ext f
  rw [RingHom.mem_ker]
  constructor
  · intro hf
    set q : Polynomial (MvPolynomial (Fin 2) K) := MvPolynomial.finSuccEquiv K 2 f
    have hq_map : Polynomial.map (Ideal.Quotient.mk (I2 n)) q = 0 := hf
    have hcoeff : ∀ j : ℕ, q.coeff j ∈ I2 n := fun j => by
      have := congrArg (fun p => p.coeff j) hq_map
      simp [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at this
      exact this
    have hmem_span : ∀ p : MvPolynomial (Fin 2) K, p ∈ I2 n →
        (MvPolynomial.finSuccEquiv K 2).symm (Polynomial.C p) ∈
          Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ n,
                      (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ n} := by
      intro p hp
      let ψ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 3) K :=
        ((MvPolynomial.finSuccEquiv K 2).symm.toRingHom).comp Polynomial.C
      have hψ0 : ψ (MvPolynomial.X 0) = MvPolynomial.X 1 := by
        apply (MvPolynomial.finSuccEquiv K 2).injective
        change (MvPolynomial.finSuccEquiv K 2) ((MvPolynomial.finSuccEquiv K 2).symm
          (Polynomial.C (MvPolynomial.X 0))) =
          (MvPolynomial.finSuccEquiv K 2) (MvPolynomial.X (Fin.succ 0))
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]
      have hψ1 : ψ (MvPolynomial.X 1) = MvPolynomial.X 2 := by
        apply (MvPolynomial.finSuccEquiv K 2).injective
        change (MvPolynomial.finSuccEquiv K 2) ((MvPolynomial.finSuccEquiv K 2).symm
          (Polynomial.C (MvPolynomial.X 1))) =
          (MvPolynomial.finSuccEquiv K 2) (MvPolynomial.X (Fin.succ 1))
        rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]
      have hle : Ideal.map ψ (I2 n) ≤
          Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ n,
                      (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ n} := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        fin_cases i
        · simp [map_pow, hψ0]
          exact Ideal.subset_span (by simp)
        · simp [map_pow, hψ1]
          exact Ideal.subset_span (by simp)
      exact hle (Ideal.mem_map_of_mem ψ hp)
    have hf_eq : f = (MvPolynomial.finSuccEquiv K 2).symm q := by
      simp [q]
    rw [hf_eq, q.as_sum_support_C_mul_X_pow, map_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (hmem_span (q.coeff j) (hcoeff j))
  · intro hf
    have hle : Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ n,
                           (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ n} ≤
        RingHom.ker (projPoly n : MvPolynomial (Fin 3) K →+* Polynomial (S2 n)) := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · change projPoly n ((MvPolynomial.X 1) ^ n) = 0
        rw [map_pow, projPoly_X1, ← map_pow, y2_pow_eq_zero, map_zero]
      · change projPoly n ((MvPolynomial.X 2) ^ n) = 0
        rw [map_pow, projPoly_X2, ← map_pow, z2_pow_eq_zero, map_zero]
    exact hle hf

lemma ker_quotPoly (n : ℕ) :
    RingHom.ker (((Ideal.Quotient.mkₐ K (Ideal.span {polyP n})).comp
      ((projPoly n).comp invol.toAlgHom)) :
        MvPolynomial (Fin 3) K →+* (Polynomial (S2 n) ⧸ Ideal.span {polyP n})) = I3 n := by
  let ψ : MvPolynomial (Fin 3) K →ₐ[K] Polynomial (S2 n) ⧸ Ideal.span {polyP n} :=
    (Ideal.Quotient.mkₐ K (Ideal.span {polyP n})).comp ((projPoly n).comp invol.toAlgHom)
  ext f
  rw [RingHom.mem_ker]
  constructor
  · intro hf
    have hmem : projPoly n (invol f) ∈ Ideal.span {polyP n} :=
      Ideal.Quotient.eq_zero_iff_mem.mp hf
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨h, hh⟩ := projPoly_surjective n q
    have hsub : projPoly n (invol f - g3 ^ n * h) = 0 := by
      rw [map_sub, map_mul, map_pow, projPoly_g3, hh, hq]
      simp [polyP]
    have hker : invol f - g3 ^ n * h ∈
        Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ n,
                    (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ n} := by
      rw [← ker_projPoly n]
      exact hsub
    have hmap : invol (invol f - g3 ^ n * h) ∈ I3 n := by
      have hle : Ideal.map invol.toRingHom
          (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 3) K) ^ n,
                       (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) ^ n}) ≤ I3 n := by
        rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, (rfl | rfl), rfl⟩
        · change invol ((MvPolynomial.X 1) ^ n) ∈ I3 n
          rw [map_pow, invol_X1]
          exact Ideal.subset_span ⟨1, rfl⟩
        · change invol ((MvPolynomial.X 2) ^ n) ∈ I3 n
          rw [map_pow, invol_X2]
          exact Ideal.subset_span ⟨2, rfl⟩
      exact hle (Ideal.mem_map_of_mem invol.toRingHom hker)
    have hf_eq : invol (invol f - g3 ^ n * h) = f - (MvPolynomial.X 0) ^ n * invol h := by
      rw [map_sub, map_mul, map_pow, invol_g3, invol_invol]
    rw [hf_eq] at hmap
    have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ^ n * invol h ∈ I3 n :=
      Ideal.mul_mem_right _ (I3 n) (Ideal.subset_span ⟨0, rfl⟩)
    simpa using Ideal.add_mem (I3 n) hmap hx0
  · intro hf
    have hle : I3 n ≤ RingHom.ker ψ.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change ψ ((MvPolynomial.X i) ^ n) = 0
      fin_cases i
      · change Ideal.Quotient.mk (Ideal.span {polyP n})
          (projPoly n (invol ((MvPolynomial.X 0) ^ n))) = 0
        rw [map_pow, invol_X0, map_pow, projPoly_g3, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span rfl
      · change Ideal.Quotient.mk (Ideal.span {polyP n})
          (projPoly n (invol ((MvPolynomial.X 1) ^ n))) = 0
        rw [map_pow, invol_X1, map_pow, projPoly_X1, ← map_pow, y2_pow_eq_zero, map_zero, map_zero]
      · change Ideal.Quotient.mk (Ideal.span {polyP n})
          (projPoly n (invol ((MvPolynomial.X 2) ^ n))) = 0
        rw [map_pow, invol_X2, map_pow, projPoly_X2, ← map_pow, z2_pow_eq_zero, map_zero, map_zero]
    exact hle hf

lemma a_eq_finrank_ker_S2 {n : ℕ} (hn : 1 ≤ n) :
    a n = Module.finrank K
      (LinearMap.ker (Algebra.lmul K (S2 n) ((y2 n + z2 n) ^ n))) := by
  have : Nontrivial (S2 n) := nontrivial_S2 hn
  let Q := Polynomial (S2 n) ⧸ Ideal.span {polyP n}
  let ψ : MvPolynomial (Fin 3) K →ₐ[K] Q :=
    (Ideal.Quotient.mkₐ K (Ideal.span {polyP n})).comp ((projPoly n).comp invol.toAlgHom)
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨f, hf⟩ := projPoly_surjective n p
    refine ⟨invol.symm f, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {polyP n}) (projPoly n (invol (invol.symm f))) = _
    rw [invol.apply_symm_apply, hf]
  let e1 : R3 n ≃ₐ[K] MvPolynomial (Fin 3) K ⧸ RingHom.ker (ψ : MvPolynomial (Fin 3) K →+* Q) :=
    Ideal.quotientEquivAlgOfEq K (ker_quotPoly n).symm
  let e2 : (MvPolynomial (Fin 3) K ⧸ RingHom.ker (ψ : MvPolynomial (Fin 3) K →+* Q)) ≃ₐ[K] Q :=
    Ideal.quotientKerAlgEquivOfSurjective hψ_surj
  let e : R3 n ≃ₐ[K] Q := e1.trans e2
  have heg : e (Ideal.Quotient.mk (I3 n) g3) = Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X := by
    change ψ g3 = _
    simp [ψ, invol_g3, projPoly_X0]
  have hstep1 : a n = Module.finrank K
      (LinearMap.ker (Algebra.lmul K Q (Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X))) := by
    unfold a
    let eKer : LinearMap.ker (Algebra.lmul K (R3 n) (Ideal.Quotient.mk (I3 n) g3)) ≃ₗ[K]
        LinearMap.ker (Algebra.lmul K Q (Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X)) :=
      { toFun := fun x => ⟨e x.1, by
          have hx : Ideal.Quotient.mk (I3 n) g3 * x.1 = 0 := x.2
          change Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X * e x.1 = 0
          rw [← heg, ← map_mul, hx, map_zero]⟩
        invFun := fun y => ⟨e.symm y.1, by
          have hy : Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X * y.1 = 0 := y.2
          change Ideal.Quotient.mk (I3 n) g3 * e.symm y.1 = 0
          apply e.injective
          rw [map_mul, heg, e.apply_symm_apply, hy, map_zero]⟩
        map_add' := fun x₁ x₂ => by apply Subtype.ext; exact map_add e x₁.1 x₂.1
        map_smul' := fun c x => by apply Subtype.ext; exact map_smul e c x.1
        left_inv := fun x => by apply Subtype.ext; simp
        right_inv := fun y => by apply Subtype.ext; simp }
    exact eKer.finrank_eq
  rw [hstep1]
  have hP_monic : (polyP n).Monic := (Polynomial.monic_X_add_C (y2 n + z2 n)).pow n
  have hP_deg : (polyP n).natDegree = n := by
    rw [polyP, Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C _),
      Polynomial.natDegree_X_add_C, mul_one]
  have hP_coeff0 : (polyP n).coeff 0 = (y2 n + z2 n) ^ n := by
    rw [Polynomial.coeff_zero_eq_eval_zero, polyP, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
  have hP_coeffn : (polyP n).coeff n = 1 := by
    calc (polyP n).coeff n
        = (polyP n).coeff (polyP n).natDegree := by rw [hP_deg]
      _ = 1 := hP_monic.leadingCoeff
  let Φ : LinearMap.ker (Algebra.lmul K (S2 n) ((y2 n + z2 n) ^ n)) →ₗ[K]
      LinearMap.ker (Algebra.lmul K Q (Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X)) :=
    { toFun := fun c =>
        ⟨Ideal.Quotient.mk (Ideal.span {polyP n}) (Polynomial.C c.1 * (polyP n).divX), by
          change Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X *
            Ideal.Quotient.mk (Ideal.span {polyP n}) (Polynomial.C c.1 * (polyP n).divX) = 0
          rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          refine ⟨Polynomial.C c.1, ?_⟩
          have hc : (y2 n + z2 n) ^ n * c.1 = 0 := c.2
          have hdiv := Polynomial.X_mul_divX_add (polyP n)
          calc Polynomial.X * (Polynomial.C c.1 * (polyP n).divX)
              = Polynomial.C c.1 * (Polynomial.X * (polyP n).divX) := by ring
            _ = Polynomial.C c.1 * (Polynomial.X * (polyP n).divX + Polynomial.C ((polyP n).coeff 0)) := by
                rw [mul_add, hP_coeff0, ← map_mul, mul_comm c.1, hc, map_zero, add_zero]
            _ = Polynomial.C c.1 * polyP n := by rw [hdiv]
            _ = polyP n * Polynomial.C c.1 := mul_comm _ _⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        change Ideal.Quotient.mk (Ideal.span {polyP n})
            (Polynomial.C (c₁.1 + c₂.1) * (polyP n).divX) =
          Ideal.Quotient.mk (Ideal.span {polyP n}) (Polynomial.C c₁.1 * (polyP n).divX) +
          Ideal.Quotient.mk (Ideal.span {polyP n}) (Polynomial.C c₂.1 * (polyP n).divX)
        rw [map_add, add_mul, map_add]
      map_smul' := fun r c => by
        apply Subtype.ext
        change (Ideal.Quotient.mkₐ K (Ideal.span {polyP n}))
            (Polynomial.C (r • c.1) * (polyP n).divX) =
          r • (Ideal.Quotient.mkₐ K (Ideal.span {polyP n})) (Polynomial.C c.1 * (polyP n).divX)
        rw [← map_smul]
        congr 1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← mul_assoc]
        rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro c₁ c₂ hEq
    have hmem : Polynomial.C (c₁.1 - c₂.1) * (polyP n).divX ∈ Ideal.span {polyP n} := by
      have h0 : Ideal.Quotient.mk (Ideal.span {polyP n}) (Polynomial.C c₁.1 * (polyP n).divX) =
          Ideal.Quotient.mk (Ideal.span {polyP n}) (Polynomial.C c₂.1 * (polyP n).divX) :=
        congrArg Subtype.val hEq
      rw [Ideal.Quotient.eq] at h0
      have hsub_eq : Polynomial.C c₁.1 * (polyP n).divX - Polynomial.C c₂.1 * (polyP n).divX =
          Polynomial.C (c₁.1 - c₂.1) * (polyP n).divX := by
        rw [map_sub, sub_mul]
      rwa [← hsub_eq]
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have hq0 : q = 0 := by
      by_contra hqne
      have hdeg : (polyP n * q).natDegree = n + q.natDegree := by
        rw [hP_monic.natDegree_mul' hqne, hP_deg]
      have hlc : (polyP n * q).coeff (n + q.natDegree) ≠ 0 := by
        rw [← hdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr (hP_monic.mul_right_ne_zero hqne)
      rw [← hq] at hlc
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_divX] at hlc
      have hgt : (polyP n).natDegree < n + q.natDegree + 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero] at hlc
      exact hlc rfl
    rw [hq0, mul_zero] at hq
    have hcoeff := congrArg (fun p => p.coeff (n - 1)) hq
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_divX, Polynomial.coeff_zero] at hcoeff
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, hP_coeffn, mul_one] at hcoeff
    exact Subtype.ext (sub_eq_zero.mp hcoeff)
  have hΦ_surj : Function.Surjective Φ := by
    intro u
    obtain ⟨f₀, hf₀⟩ := Ideal.Quotient.mk_surjective u.1
    set f : Polynomial (S2 n) := f₀ %ₘ polyP n
    have hf_mk : Ideal.Quotient.mk (Ideal.span {polyP n}) f = u.1 := by
      rw [← hf₀, Ideal.Quotient.eq]
      have hdiv := Polynomial.modByMonic_add_div f₀ (polyP n)
      have : f - f₀ = -(polyP n * (f₀ /ₘ polyP n)) := by
        linear_combination hdiv
      rw [this]
      exact Submodule.neg_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    have hf_deg : ∀ m ≥ n, f.coeff m = 0 := fun m hm => by
      by_cases hf0 : f = 0
      · simp [hf0]
      · have hlt : f.degree < (polyP n).degree := Polynomial.degree_modByMonic_lt f₀ hP_monic
        rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hP_monic.ne_zero,
          hP_deg] at hlt
        have hnat : f.natDegree < m := by
          have : f.natDegree < n := WithBot.coe_lt_coe.mp hlt
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hnat
    have hXf_mem : Polynomial.X * f ∈ Ideal.span {polyP n} := by
      have hu : Ideal.Quotient.mk (Ideal.span {polyP n}) Polynomial.X * u.1 = 0 := u.2
      rw [← hf_mk, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
      exact hu
    rw [Ideal.mem_span_singleton] at hXf_mem
    obtain ⟨q, hq⟩ := hXf_mem
    have hq_deg : q.natDegree = 0 := by
      by_contra hqdeg
      have hqne : q ≠ 0 := by intro h; simp [h] at hqdeg
      have hdeg : (polyP n * q).natDegree = n + q.natDegree := by
        rw [hP_monic.natDegree_mul' hqne, hP_deg]
      have hlc : (polyP n * q).coeff (n + q.natDegree) ≠ 0 := by
        rw [← hdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr (hP_monic.mul_right_ne_zero hqne)
      rw [← hq] at hlc
      have hXf_c : (Polynomial.X * f).coeff (n + q.natDegree) = f.coeff (n + q.natDegree - 1) := by
        cases h : n + q.natDegree with
        | zero => omega
        | succ k => simp [Polynomial.coeff_X_mul]
      rw [hXf_c, hf_deg _ (by omega)] at hlc
      exact hlc rfl
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    set c : S2 n := q.coeff 0
    have hc_ker : (y2 n + z2 n) ^ n * c = 0 := by
      have h0 := congrArg (fun p => p.coeff 0) hq
      rw [hqC] at h0
      simpa [Polynomial.coeff_X_mul_zero, hP_coeff0] using h0.symm
    refine ⟨⟨c, hc_ker⟩, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk (Ideal.span {polyP n}) (Polynomial.C c * (polyP n).divX) = u.1
    rw [← hf_mk]
    congr 1
    apply Polynomial.ext
    intro k
    have hmul : Polynomial.X * (Polynomial.C c * (polyP n).divX) = Polynomial.X * f := by
      rw [hq, hqC]
      have hdiv := Polynomial.X_mul_divX_add (polyP n)
      calc Polynomial.X * (Polynomial.C c * (polyP n).divX)
          = Polynomial.C c * (Polynomial.X * (polyP n).divX) := by ring
        _ = Polynomial.C c * (Polynomial.X * (polyP n).divX + Polynomial.C ((polyP n).coeff 0)) := by
            rw [mul_add, hP_coeff0, ← map_mul, mul_comm c, hc_ker, map_zero, add_zero]
        _ = Polynomial.C c * polyP n := by rw [hdiv]
        _ = polyP n * Polynomial.C c := mul_comm _ _
    have hk := congrArg (fun p => p.coeff (k + 1)) hmul
    simpa [Polynomial.coeff_X_mul] using hk
  exact (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).finrank_eq.symm

/-! ### Step 2: Coordinate representation on `S2 n` and block decomposition -/

def evalS2 (n : ℕ) : MvPolynomial (Fin 2) K →ₗ[K] (Fin n × Fin n → K) where
  toFun f p := MvPolynomial.coeff (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.2.1) f
  map_add' f₁ f₂ := by ext p; simp
  map_smul' c f := by ext p; simp

lemma ker_evalS2 (n : ℕ) : LinearMap.ker (evalS2 n) = (I2 n).restrictScalars K := by
  ext f
  simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_span_pow_iff]
  constructor
  · intro hf d hd
    have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
      ext i; fin_cases i <;> simp
    rw [hd_eq]
    exact congrFun hf (⟨d 0, hd 0⟩, ⟨d 1, hd 1⟩)
  · intro hf
    ext ⟨u, v⟩
    apply hf
    intro i
    fin_cases i <;> simp [u.2, v.2]

lemma evalS2_surjective (n : ℕ) : Function.Surjective (evalS2 n) := by
  intro φ
  refine ⟨∑ p : Fin n × Fin n,
    MvPolynomial.monomial (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.2.1) (φ p), ?_⟩
  ext q
  simp only [evalS2, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single q]
  · simp
  · intro p _ hpq
    split_ifs with h
    · exfalso
      apply hpq
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
      have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      simp at h0 h1
      exact Prod.ext (Fin.ext h0) (Fin.ext h1)
    · rfl
  · intro h; exact (h (Finset.mem_univ q)).elim

def matT (n k : ℕ) : Matrix (Fin (n - 1 - k)) (Fin (k + 1)) K :=
  fun j i => (Nat.choose n (k + 1 + j.1 - i.1) : K)

def mapT (n k : ℕ) : (Fin (k + 1) → K) →ₗ[K] (Fin (n - 1 - k) → K) :=
  (matT n k).mulVecLin

def mapM (n : ℕ) : (Fin n × Fin n → K) →ₗ[K] (Fin n × Fin n → K) where
  toFun φ p := ∑ j ∈ Finset.range (n + 1),
    if j ≤ p.1.1 ∧ n - j ≤ p.2.1 then
      (Nat.choose n j : K) * φ (⟨p.1.1 - j, by omega⟩, ⟨p.2.1 - (n - j), by omega⟩)
    else 0
  map_add' φ₁ φ₂ := by
    ext p
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  map_smul' c φ := by
    ext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

lemma evalS2_mul_pow (n : ℕ) (f : MvPolynomial (Fin 2) K) :
    evalS2 n (((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ n) * f) =
      mapM n (evalS2 n f) := by
  ext ⟨u, v⟩
  simp only [evalS2, mapM, LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_pow, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hmon : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ j *
      (MvPolynomial.X 1) ^ (n - j) * ((n.choose j : ℕ) : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) (n - j))
        (n.choose j : K) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, ← map_natCast MvPolynomial.C,
      mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial_mul']
  have hle_iff : Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) (n - j) ≤
      Finsupp.single (0 : Fin 2) u.1 + Finsupp.single (1 : Fin 2) v.1 ↔
      j ≤ u.1 ∧ n - j ≤ v.1 := by
    rw [Finsupp.le_def]
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rintro ⟨h1, h2⟩ i
      fin_cases i <;> simp <;> omega
  by_cases h1 : Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) (n - j) ≤
      Finsupp.single (0 : Fin 2) u.1 + Finsupp.single (1 : Fin 2) v.1
  · have h2 : j ≤ u.1 ∧ n - j ≤ v.1 := hle_iff.mp h1
    rw [if_pos h1, if_pos h2]
    congr 1
    have hsub : (Finsupp.single (0 : Fin 2) u.1 + Finsupp.single (1 : Fin 2) v.1) -
        (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) (n - j)) =
        Finsupp.single (0 : Fin 2) (u.1 - j) + Finsupp.single (1 : Fin 2) (v.1 - (n - j)) := by
      ext i; fin_cases i <;> simp
    rw [hsub]
  · have h2 : ¬ (j ≤ u.1 ∧ n - j ≤ v.1) := fun h => h1 (hle_iff.mpr h)
    rw [if_neg h1, if_neg h2]

lemma pi_fin_apply_eq {m : ℕ} {f : ℕ → ℕ} (ψ : (k : Fin m) → (Fin (f k.1) → K))
    {k₁ k₂ : Fin m} {j₁ : Fin (f k₁.1)} {j₂ : Fin (f k₂.1)}
    (hk : k₁ = k₂) (hj : j₁.1 = j₂.1) : ψ k₁ j₁ = ψ k₂ j₂ := by
  subst hk
  congr 1
  exact Fin.ext hj

lemma a_add_rank_sum {n : ℕ} (hn : 1 ≤ n) :
    a n + ∑ k ∈ Finset.range (n - 1), Module.finrank K (LinearMap.range (mapT n k)) = n * n := by
  rw [a_eq_finrank_ker_S2 hn]
  let eS : S2 n ≃ₗ[K] (Fin n × Fin n → K) :=
    (Submodule.quotEquivOfEq _ _ (ker_evalS2 n).symm).trans
      (LinearMap.quotKerEquivOfSurjective (evalS2 n) (evalS2_surjective n))
  have heS_intertwine : ∀ x : S2 n,
      eS (Algebra.lmul K (S2 n) ((y2 n + z2 n) ^ n) x) = mapM n (eS x) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change evalS2 n (((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ n) * f) =
      mapM n (evalS2 n f)
    exact evalS2_mul_pow n f
  have hker_eq : Module.finrank K
      (LinearMap.ker (Algebra.lmul K (S2 n) ((y2 n + z2 n) ^ n))) =
      Module.finrank K (LinearMap.ker (mapM n)) := by
    let eKer : LinearMap.ker (Algebra.lmul K (S2 n) ((y2 n + z2 n) ^ n)) ≃ₗ[K]
        LinearMap.ker (mapM n) :=
      { toFun := fun x => ⟨eS x.1, by
          rw [LinearMap.mem_ker, ← heS_intertwine, x.2, map_zero]⟩
        invFun := fun y => ⟨eS.symm y.1, by
          rw [LinearMap.mem_ker]
          apply eS.injective
          rw [heS_intertwine, eS.apply_symm_apply, y.2, map_zero]⟩
        map_add' := fun x₁ x₂ => by apply Subtype.ext; exact map_add eS x₁.1 x₂.1
        map_smul' := fun c x => by apply Subtype.ext; exact map_smul eS c x.1
        left_inv := fun x => by apply Subtype.ext; simp
        right_inv := fun y => by apply Subtype.ext; simp }
    exact eKer.finrank_eq
  rw [hker_eq]
  let D := (k : Fin (n - 1)) → (Fin (k.1 + 1) → K)
  let C := (k : Fin (n - 1)) → (Fin (n - 1 - k.1) → K)
  let proj : (Fin n × Fin n → K) →ₗ[K] D :=
    { toFun := fun φ k i => φ (⟨i.1, by omega⟩, ⟨k.1 - i.1, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let embed : C →ₗ[K] (Fin n × Fin n → K) :=
    { toFun := fun ψ p =>
        if h : n ≤ p.1.1 + p.2.1 then
          ψ ⟨p.1.1 + p.2.1 - n, by have := p.1.2; have := p.2.2; omega⟩
            ⟨p.1.1 - (p.1.1 + p.2.1 - n + 1), by dsimp; have := p.1.2; have := p.2.2; omega⟩
        else 0
      map_add' := fun ψ₁ ψ₂ => by
        funext p
        by_cases h : n ≤ p.1.1 + p.2.1
        · simp [h]; rfl
        · simp [h]
      map_smul' := fun c ψ => by
        funext p
        by_cases h : n ≤ p.1.1 + p.2.1
        · simp [h]; rfl
        · simp [h] }
  let B : D →ₗ[K] C :=
    { toFun := fun d k => mapT n k.1 (d k)
      map_add' := fun d₁ d₂ => by
        funext k j; exact congrFun (map_add (mapT n k.1) (d₁ k) (d₂ k)) j
      map_smul' := fun c d => by
        funext k j; exact congrFun (map_smul (mapT n k.1) c (d k)) j }
  have hproj_surj : Function.Surjective proj := by
    intro d
    refine ⟨fun p => if h : p.1.1 + p.2.1 < n - 1 then
        d ⟨p.1.1 + p.2.1, h⟩ ⟨p.1.1, by dsimp; have := p.1.2; have := p.2.2; omega⟩ else 0, ?_⟩
    funext k i
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_pos (by omega)]
    exact pi_fin_apply_eq (f := fun m => m + 1) d (Fin.ext (by dsimp; omega)) rfl
  have hembed_inj : Function.Injective embed := by
    intro ψ₁ ψ₂ hEq
    funext k j
    have hp := congrFun hEq (⟨k.1 + 1 + j.1, by omega⟩, ⟨n - 1 - j.1, by omega⟩)
    simp only [embed, LinearMap.coe_mk, AddHom.coe_mk] at hp
    rw [dif_pos (by omega), dif_pos (by omega)] at hp
    have hψ : ∀ ψ : C,
        ψ ⟨k.1 + 1 + j.1 + (n - 1 - j.1) - n, by omega⟩
          ⟨k.1 + 1 + j.1 - (k.1 + 1 + j.1 + (n - 1 - j.1) - n + 1), by dsimp; omega⟩ = ψ k j :=
      fun ψ => pi_fin_apply_eq (f := fun m => n - 1 - m) ψ
        (Fin.ext (by dsimp; omega)) (by dsimp; omega)
    rw [hψ ψ₁, hψ ψ₂] at hp
    exact hp
  have hM_eq : mapM n = embed.comp (B.comp proj) := by
    apply LinearMap.ext; intro φ; funext ⟨u, v⟩
    simp only [LinearMap.comp_apply, embed, B, proj, mapM, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with huv
    · rw [← Finset.sum_filter]
      simp only [mapT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matT]
      refine Finset.sum_bij'
        (fun j hj => ⟨u.1 - j, by rw [Finset.mem_filter] at hj; omega⟩)
        (fun i _ => u.1 - i.1)
        ?_ ?_ ?_ ?_ ?_
      · intro j _; exact Finset.mem_univ _
      · intro i _
        rw [Finset.mem_filter, Finset.mem_range]
        omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        dsimp only
        omega
      · intro i _
        apply Fin.ext
        dsimp only
        omega
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        dsimp only
        have hc : n.choose j =
            n.choose (u.1 + v.1 - n + 1 + (u.1 - (u.1 + v.1 - n + 1)) - (u.1 - j)) := by
          congr 1; omega
        have hp : ((⟨u.1 - j, by omega⟩, ⟨v.1 - (n - j), by omega⟩) : Fin n × Fin n) =
            (⟨u.1 - j, by omega⟩, ⟨u.1 + v.1 - n - (u.1 - j), by omega⟩) :=
          Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
        rw [hc, hp]
    · refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h
      · omega
      · rfl
  have hrange_M : Module.finrank K (LinearMap.range (mapM n)) =
      Module.finrank K (LinearMap.range B) := by
    rw [hM_eq]
    have h1 : LinearMap.range (B.comp proj) = LinearMap.range B :=
      LinearMap.range_comp_of_range_eq_top B (LinearMap.range_eq_top.mpr hproj_surj)
    rw [LinearMap.range_comp, h1]
    exact (Submodule.equivMapOfInjective embed hembed_inj (LinearMap.range B)).finrank_eq.symm
  have hrange_B : Module.finrank K (LinearMap.range B) =
      ∑ k ∈ Finset.range (n - 1), Module.finrank K (LinearMap.range (mapT n k)) := by
    let eR : LinearMap.range B ≃ₗ[K] ((k : Fin (n - 1)) → LinearMap.range (mapT n k.1)) :=
      { toFun := fun y k => ⟨y.1 k, by
          obtain ⟨d, hd⟩ := y.2
          exact ⟨d k, congrFun hd k⟩⟩
        invFun := fun z => ⟨fun k => (z k).1, by
          choose d hd using fun k => (z k).2
          exact ⟨d, funext hd⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eR.finrank_eq, Module.finrank_pi_fintype,
      Fin.sum_univ_eq_sum_range (fun k => Module.finrank K (LinearMap.range (mapT n k)))]
  have hrn := LinearMap.finrank_range_add_finrank_ker (mapM n)
  rw [hrange_M, hrange_B, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin] at hrn
  omega

/-! ### Binomial coefficients modulo 2 -/

lemma coeff_X_add_one_pow (n t : ℕ) :
    ((Polynomial.X + 1 : Polynomial K) ^ n).coeff t = (Nat.choose n t : K) := by
  rw [add_pow, Polynomial.finsetSum_coeff]
  by_cases h : t ≤ n
  · rw [Finset.sum_eq_single t]
    · simp [Polynomial.coeff_X_pow]
    · intro b _ hbt
      simp [Polynomial.coeff_X_pow, Ne.symm hbt]
    · intro ht
      exact (ht (Finset.mem_range.mpr (by omega))).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b < n + 1 := Finset.mem_range.mp hb
    simp [Polynomial.coeff_X_pow, show t ≠ b by omega]

lemma X_add_one_pow_two_pow (m : ℕ) :
    ((Polynomial.X + 1 : Polynomial K) ^ (2 ^ m)) = Polynomial.X ^ (2 ^ m) + 1 := by
  rw [add_pow_char_pow, one_pow]

lemma choose_two_pow_sub_one {m t : ℕ} (ht : t < 2 ^ m) :
    (Nat.choose (2 ^ m - 1) t : K) = 1 := by
  have hN : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hmul : (Polynomial.X + 1 : Polynomial K) * (Polynomial.X + 1) ^ (2 ^ m - 1) =
      (Polynomial.X + 1) * (∑ j ∈ Finset.range (2 ^ m), Polynomial.X ^ j) := by
    rw [← pow_succ', show 2 ^ m - 1 + 1 = 2 ^ m by omega, X_add_one_pow_two_pow]
    have hgeom : (Polynomial.X - 1 : Polynomial K) * (∑ j ∈ Finset.range (2 ^ m), Polynomial.X ^ j) =
        Polynomial.X ^ (2 ^ m) - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hneg1 : (-1 : Polynomial K) = 1 := by
      ext k
      simp only [Polynomial.coeff_neg, Polynomial.coeff_one]
      split_ifs
      · decide
      · simp
    have hsub : ∀ p : Polynomial K, p - 1 = p + 1 := fun p => by
      rw [sub_eq_add_neg, hneg1]
    rw [hsub, hsub] at hgeom
    exact hgeom.symm
  have hne : (Polynomial.X + 1 : Polynomial K) ≠ 0 := by
    intro h0
    have := congrArg (fun p => p.coeff 0) h0
    simp at this
  have hpoly : (Polynomial.X + 1 : Polynomial K) ^ (2 ^ m - 1) =
      ∑ j ∈ Finset.range (2 ^ m), Polynomial.X ^ j := mul_left_cancel₀ hne hmul
  rw [← coeff_X_add_one_pow, hpoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single t]
  · simp [Polynomial.coeff_X_pow]
  · intro b _ hbt
    simp [Polynomial.coeff_X_pow, Ne.symm hbt]
  · intro h; exact (h (Finset.mem_range.mpr ht)).elim

lemma choose_two_pow_add (m r t : ℕ) :
    (Nat.choose (2 ^ m + r) t : K) =
      (if 2 ^ m ≤ t then (Nat.choose r (t - 2 ^ m) : K) else 0) + (Nat.choose r t : K) := by
  rw [← coeff_X_add_one_pow, pow_add, X_add_one_pow_two_pow, add_mul, one_mul,
    Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', coeff_X_add_one_pow]
  split_ifs <;> simp [coeff_X_add_one_pow]

/-! ### Step 3: Exact formula for `a (2^m - 1)` -/

lemma a_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    a (2 ^ m - 1) + 3 * 2 ^ m = (2 ^ m) * (2 ^ m) + 3 := by
  set N := 2 ^ m
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa [N] using this
  have hn1 : 1 ≤ N - 1 := by omega
  have hsum := a_add_rank_sum hn1
  have hrank : ∀ k ∈ Finset.range (N - 1 - 1),
      Module.finrank K (LinearMap.range (mapT (N - 1) k)) = 1 := by
    intro k hk
    have hkn : k < N - 1 - 1 := Finset.mem_range.mp hk
    let ones : Fin (N - 1 - 1 - k) → K := fun _ => 1
    have hones_ne : ones ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, by omega⟩
      simp [ones] at this
    have hrange : LinearMap.range (mapT (N - 1) k) = Submodule.span K {ones} := by
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨∑ i : Fin (k + 1), v i, ?_⟩
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one, mapT, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, matT]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [choose_two_pow_sub_one (m := m) (by omega), one_mul]
      · rw [Submodule.span_singleton_le_iff_mem]
        let e0 : Fin (k + 1) := ⟨0, by omega⟩
        refine ⟨Pi.single e0 (1 : K), ?_⟩
        ext j
        simp only [mapT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matT, ones]
        rw [Finset.sum_eq_single e0]
        · simp only [e0, Pi.single_eq_same, mul_one, Nat.sub_zero]
          exact choose_two_pow_sub_one (m := m) (by omega)
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrange, finrank_span_singleton hones_ne]
  rw [Finset.sum_congr rfl hrank, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hsq : (N - 1) * (N - 1) + 2 * N = N * N + 1 := by
    zify [show 1 ≤ N by omega]
    ring
  omega

/-! ### Step 4: Exact formula for `a (2^m + r)` when `3 * r < 2^m` -/

lemma a_two_pow (m : ℕ) : a (2 ^ m) = (2 ^ m) * (2 ^ m) := by
  set N := 2 ^ m
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hsum := a_add_rank_sum hN1
  have hzero : ∀ k ∈ Finset.range (N - 1),
      Module.finrank K (LinearMap.range (mapT N k)) = 0 := by
    intro k hk
    have hkn : k < N - 1 := Finset.mem_range.mp hk
    have hT0 : mapT N k = 0 := by
      apply LinearMap.ext; intro v; funext j
      simp only [mapT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matT,
        LinearMap.zero_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hc := choose_two_pow_add m 0 (k + 1 + j.1 - i.1)
      rw [add_zero] at hc
      have hpos : 0 < k + 1 + j.1 - i.1 := by omega
      have hlt : k + 1 + j.1 - i.1 < N := by omega
      rw [if_neg (by omega), zero_add, Nat.choose_eq_zero_of_lt hpos, Nat.cast_zero] at hc
      rw [hc, zero_mul]
    rw [hT0, LinearMap.range_zero, finrank_bot]
  rw [Finset.sum_eq_zero hzero, add_zero] at hsum
  exact hsum

lemma rank_mapT_symm {n k : ℕ} (hk : k < n - 1) :
    Module.finrank K (LinearMap.range (mapT n (n - 2 - k))) =
      Module.finrank K (LinearMap.range (mapT n k)) := by
  change (matT n (n - 2 - k)).rank = (matT n k).rank
  let e1 : Fin (n - 1 - (n - 2 - k)) ≃ Fin (k + 1) :=
    { toFun := fun i => ⟨k - i.1, by omega⟩
      invFun := fun i => ⟨k - i.1, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  let e2 : Fin (n - 2 - k + 1) ≃ Fin (n - 1 - k) :=
    { toFun := fun j => ⟨n - 2 - k - j.1, by omega⟩
      invFun := fun j => ⟨n - 2 - k - j.1, by omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun j => Fin.ext (by dsimp; omega) }
  have hsub : matT n (n - 2 - k) = (matT n k)ᵀ.submatrix e1 e2 := by
    ext i j
    simp only [matT, Matrix.submatrix_apply, Matrix.transpose_apply, e1, e2,
      Equiv.coe_fn_mk]
    congr 2
    omega
  rw [hsub, Matrix.rank_submatrix, Matrix.rank_transpose]

lemma ker_mapT_two_pow_add {m r k : ℕ} (hr : 1 ≤ r) (h3r : 3 * r < 2 ^ m)
    (hk : k < 2 ^ m - r) (v : Fin (k + 1) → K) :
    v ∈ LinearMap.ker (mapT (2 ^ m + r) k) ↔
      ∀ i : Fin (k + 1), (i.1 < r ∨ k < i.1 + r) → v i = 0 := by
  set N := 2 ^ m
  set n := N + r
  have hlow : ∀ (s : ℕ) (hs : s < r),
      mapT n k v ⟨s, by omega⟩ =
        ∑ i : Fin (k + 1), (Nat.choose r (k + 1 + s - i.1) : K) * v i := by
    intro s hs
    simp only [mapT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matT]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [choose_two_pow_add m r (k + 1 + s - i.1), if_neg (by omega), zero_add]
  have hhigh : ∀ (s : ℕ) (hs : s < r),
      mapT n k v ⟨N - 1 - k + s, by omega⟩ =
        ∑ i : Fin (k + 1), (if i.1 ≤ s then (Nat.choose r (s - i.1) : K) else 0) * v i := by
    intro s hs
    simp only [mapT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matT]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht : k + 1 + (N - 1 - k + s) - i.1 = N + s - i.1 := by omega
    rw [ht, choose_two_pow_add m r (N + s - i.1)]
    have hgt : r < N + s - i.1 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, add_zero]
    congr 1
    split_ifs with h1 h2
    · congr 2; omega
    · omega
    · omega
    · rfl
  have hmid : ∀ (j : Fin (n - 1 - k)), r ≤ j.1 → j.1 < N - 1 - k → mapT n k v j = 0 := by
    intro j hj1 hj2
    simp only [mapT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matT]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [choose_two_pow_add m r (k + 1 + j.1 - i.1), if_neg (by omega), zero_add,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    have hlt_r : ∀ (t : ℕ) (ht : t < r) (htk : t ≤ k), v ⟨t, by omega⟩ = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht htk
        have h0 : mapT n k v ⟨N - 1 - k + t, by omega⟩ = 0 := congrFun hv _
        rw [hhigh t ht] at h0
        rw [Finset.sum_eq_single ⟨t, by omega⟩] at h0
        · simp at h0
          exact h0
        · intro i _ hi
          split_ifs with hle
          · have hilt : i.1 < t := by
              have : i.1 ≠ t := fun h => hi (Fin.ext h)
              omega
            rw [ih i.1 hilt (by omega) (by omega), mul_zero]
          · rw [zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hgt_r : ∀ (t : ℕ) (ht : t < r) (htk : t ≤ k), v ⟨k - t, by omega⟩ = 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht htk
        set s := r - 1 - t
        have hs : s < r := by omega
        have h0 : mapT n k v ⟨s, by omega⟩ = 0 := congrFun hv _
        rw [hlow s hs] at h0
        rw [Finset.sum_eq_single ⟨k - t, by omega⟩] at h0
        · have heq : k + 1 + s - (k - t) = r := by omega
          rw [heq, Nat.choose_self, Nat.cast_one, one_mul] at h0
          exact h0
        · intro i _ hi
          by_cases hlt : i.1 < k - t
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
          · have hgt : k - t < i.1 := by
              have : i.1 ≠ k - t := fun h => hi (Fin.ext h)
              omega
            have hkt : k - i.1 < t := by omega
            have hvi : v i = v ⟨k - (k - i.1), by omega⟩ := by
              congr 1; apply Fin.ext; dsimp; omega
            rw [hvi, ih (k - i.1) hkt (by omega) (by omega), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    intro i hi
    rcases hi with h1 | h2
    · exact hlt_r i.1 h1 (by omega)
    · have hkt : k - i.1 < r := by omega
      have hvi : v i = v ⟨k - (k - i.1), by omega⟩ := by
        congr 1; apply Fin.ext; dsimp; omega
      rw [hvi]
      exact hgt_r (k - i.1) hkt (by omega)
  · intro hv
    rw [LinearMap.mem_ker]
    ext j
    simp only [Pi.zero_apply]
    by_cases hj1 : j.1 < r
    · have hj_eq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
      rw [hj_eq, hlow j.1 hj1]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hki : k < i.1 + r
      · rw [hv i (Or.inr hki), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · by_cases hj2 : j.1 < N - 1 - k
      · exact hmid j (by omega) hj2
      · set s := j.1 - (N - 1 - k)
        have hs : s < r := by omega
        have hj_eq : j = ⟨N - 1 - k + s, by omega⟩ := by apply Fin.ext; dsimp; omega
        rw [hj_eq, hhigh s hs]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hle
        · rw [hv i (Or.inl (by omega)), mul_zero]
        · rw [zero_mul]

lemma rank_mapT_lt_two_mul {m r k : ℕ} (hr : 1 ≤ r) (h3r : 3 * r < 2 ^ m) (hk : k < 2 * r) :
    Module.finrank K (LinearMap.range (mapT (2 ^ m + r) k)) = k + 1 := by
  have hk' : k < 2 ^ m - r := by omega
  have hker : LinearMap.ker (mapT (2 ^ m + r) k) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [ker_mapT_two_pow_add hr h3r hk'] at hv
    ext i
    exact hv i (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (mapT (2 ^ m + r) k)
  rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  exact hrn

lemma rank_mapT_mid {m r k : ℕ} (hr : 1 ≤ r) (h3r : 3 * r < 2 ^ m)
    (hk1 : 2 * r ≤ k) (hk2 : k < 2 ^ m - r) :
    Module.finrank K (LinearMap.range (mapT (2 ^ m + r) k)) = 2 * r := by
  let eKer : LinearMap.ker (mapT (2 ^ m + r) k) ≃ₗ[K] (Fin (k + 1 - 2 * r) → K) :=
    { toFun := fun v j => v.1 ⟨r + j.1, by omega⟩
      invFun := fun w =>
        ⟨fun i => if h : r ≤ i.1 ∧ i.1 + r ≤ k then w ⟨i.1 - r, by omega⟩ else 0, by
          rw [ker_mapT_two_pow_add hr h3r hk2]
          intro i hi
          rw [dif_neg (by omega)]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by
        apply Subtype.ext; funext i
        have hv := (ker_mapT_two_pow_add hr h3r hk2 v.1).mp v.2
        dsimp only
        split_ifs with h
        · exact congrArg v.1 (Fin.ext (by dsimp; omega))
        · exact (hv i (by omega)).symm
      right_inv := fun w => by
        funext j
        dsimp only
        rw [dif_pos (by omega)]
        exact congrArg w (Fin.ext (by dsimp; omega)) }
  have hker_dim : Module.finrank K (LinearMap.ker (mapT (2 ^ m + r) k)) = k + 1 - 2 * r := by
    rw [eKer.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker (mapT (2 ^ m + r) k)
  rw [hker_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  omega

lemma sum_range_succ_add (t : ℕ) :
    2 * ∑ k ∈ Finset.range t, (k + 1) = t * (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma a_two_pow_add {m r : ℕ} (h3r : 3 * r < 2 ^ m) :
    a (2 ^ m + r) = (2 ^ m) * (2 ^ m) + 3 * r * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using a_two_pow m
  set N := 2 ^ m
  set n := N + r
  have hn1 : 1 ≤ n := by omega
  have hsum := a_add_rank_sum hn1
  have hsplit1 : ∑ k ∈ Finset.range (n - 1), Module.finrank K (LinearMap.range (mapT n k)) =
      (∑ k ∈ Finset.range (2 * r), Module.finrank K (LinearMap.range (mapT n k))) +
      (∑ k ∈ Finset.Ico (2 * r) (N - r), Module.finrank K (LinearMap.range (mapT n k))) +
      (∑ k ∈ Finset.Ico (N - r) (n - 1), Module.finrank K (LinearMap.range (mapT n k))) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ N - r) (by omega : N - r ≤ n - 1),
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 2 * r) (by omega : 2 * r ≤ N - r),
      ← Finset.range_eq_Ico]
  have hS1 : ∑ k ∈ Finset.range (2 * r), Module.finrank K (LinearMap.range (mapT n k)) =
      r * (2 * r + 1) := by
    have hcongr : ∑ k ∈ Finset.range (2 * r), Module.finrank K (LinearMap.range (mapT n k)) =
        ∑ k ∈ Finset.range (2 * r), (k + 1) :=
      Finset.sum_congr rfl fun k hk => rank_mapT_lt_two_mul hr h3r (Finset.mem_range.mp hk)
    rw [hcongr]
    have h2 := sum_range_succ_add (2 * r)
    have hmul : 2 * r * (2 * r + 1) = 2 * (r * (2 * r + 1)) := by ring
    omega
  have hS2 : ∑ k ∈ Finset.Ico (2 * r) (N - r), Module.finrank K (LinearMap.range (mapT n k)) =
      (N - 3 * r) * (2 * r) := by
    have hcongr : ∑ k ∈ Finset.Ico (2 * r) (N - r), Module.finrank K (LinearMap.range (mapT n k)) =
        ∑ _k ∈ Finset.Ico (2 * r) (N - r), (2 * r) :=
      Finset.sum_congr rfl fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact rank_mapT_mid hr h3r hk.1 hk.2
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    congr 1; omega
  have hS3 : ∑ k ∈ Finset.Ico (N - r) (n - 1), Module.finrank K (LinearMap.range (mapT n k)) =
      r * (2 * r - 1) := by
    have hbij : ∑ k ∈ Finset.Ico (N - r) (n - 1), Module.finrank K (LinearMap.range (mapT n k)) =
        ∑ k' ∈ Finset.range (2 * r - 1), (k' + 1) := by
      refine Finset.sum_nbij' (fun k => n - 2 - k) (fun k' => n - 2 - k') ?_ ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]; omega
      · intro k' hk'
        rw [Finset.mem_range] at hk'
        rw [Finset.mem_Ico]; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk; omega
      · intro k' hk'
        rw [Finset.mem_range] at hk'; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        rw [← rank_mapT_symm (by omega : k < n - 1)]
        exact rank_mapT_lt_two_mul hr h3r (by omega)
    rw [hbij]
    have h2 := sum_range_succ_add (2 * r - 1)
    have hmul : (2 * r - 1) * (2 * r - 1 + 1) = 2 * (r * (2 * r - 1)) := by
      have : 2 * r - 1 + 1 = 2 * r := by omega
      rw [this]; ring
    omega
  rw [hsplit1, hS1, hS2, hS3] at hsum
  have hn_eq : n = N + r := rfl
  rw [hn_eq] at hsum
  zify [show 3 * r ≤ N by omega, show 1 ≤ 2 * r by omega] at hsum ⊢
  linarith

/-! ### Step 5: Disproving rationality of `kernelSeries` -/

lemma not_isRational_g3 : ¬ isRational (kernelSeries K MvPolynomial.X g3) := by
  rintro ⟨p, q, hq0, hEq⟩
  set f := kernelSeries K MvPolynomial.X g3
  set d := q.natDegree
  have hq_ne : q ≠ 0 := by
    intro h; simp [h] at hq0
  have hqd : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  have hrec : ∀ n : ℕ, p.natDegree < n → d ≤ n →
      ∑ j ∈ Finset.range (d + 1), q.coeff j * (a (n - j) : ℚ) = 0 := by
    intro n hnp hnd
    have hcoeff := congrArg (PowerSeries.coeff n) hEq
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hnp,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (PowerSeries.coeff i) q.toPowerSeries * (PowerSeries.coeff j) f)] at hcoeff
    simp only [Polynomial.coeff_coe, f, kernelSeries_coeff] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjd => ?_
    rw [Finset.mem_range] at hjd
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · set m := p.natDegree + 1
    have hlt : p.natDegree < 2 ^ m := lt_trans (by omega : p.natDegree < m) Nat.lt_two_pow_self
    have h0 := hrec (2 ^ m) hlt (by omega)
    rw [hd0, Finset.sum_range_one, Nat.sub_zero, a_two_pow] at h0
    have hpos : (0 : ℚ) < ((2 ^ m * 2 ^ m : ℕ) : ℚ) := by positivity
    have : q.coeff 0 = 0 := by nlinarith
    exact hq0 this
  · set m := 3 * (d + 3) + p.natDegree + d + 5
    have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
    have hN_big : 3 * (d + 3) < 2 ^ m ∧ p.natDegree + d + 5 < 2 ^ m := by omega
    have hm1 : 1 ≤ m := by omega
    set S0 : ℚ := ∑ j ∈ Finset.range (d + 1), q.coeff j
    set B : ℚ := ∑ j ∈ Finset.range (d + 1), q.coeff j * ((d : ℚ) - (j : ℚ))
    set A : ℚ := ∑ j ∈ Finset.range (d + 1), q.coeff j * ((d : ℚ) - (j : ℚ)) ^ 2
    have hgen : ∀ (m' s : ℕ), 3 * (d + s) < 2 ^ m' → p.natDegree < 2 ^ m' + d + s →
        S0 * ((2 ^ m' : ℕ) : ℚ) ^ 2 +
          3 * (A + 2 * (s : ℚ) * B + (s : ℚ) ^ 2 * S0) = 0 := by
      intro m' s h3s hps
      have hr := hrec (2 ^ m' + d + s) hps (by omega)
      have hterm : ∀ j ∈ Finset.range (d + 1),
          q.coeff j * (a (2 ^ m' + d + s - j) : ℚ) =
            q.coeff j * ((2 ^ m' : ℕ) : ℚ) ^ 2 +
            3 * (q.coeff j * ((d : ℚ) - (j : ℚ)) ^ 2 +
                 2 * (s : ℚ) * (q.coeff j * ((d : ℚ) - (j : ℚ))) +
                 (s : ℚ) ^ 2 * q.coeff j) := by
        intro j hj
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : 2 ^ m' + d + s - j = 2 ^ m' + (d + s - j) := by omega
        rw [hsub, a_two_pow_add (by omega : 3 * (d + s - j) < 2 ^ m')]
        have hcast : ((d + s - j : ℕ) : ℚ) = (d : ℚ) - (j : ℚ) + (s : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hcast]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at hr
      exact hr
    have heq_m0 := hgen m 0 (by omega) (by omega)
    have heq_m1 := hgen (m + 1) 0 (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    have heq_s1 := hgen m 1 (by omega) (by omega)
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0)] at heq_m0 heq_m1
    simp only [Nat.cast_one, mul_one, one_pow, one_mul] at heq_s1
    have hpow : ((2 ^ (m + 1) : ℕ) : ℚ) = 2 * ((2 ^ m : ℕ) : ℚ) := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hpow] at heq_m1
    have hNpos : (0 : ℚ) < ((2 ^ m : ℕ) : ℚ) := by positivity
    have h3S0 : 3 * S0 * ((2 ^ m : ℕ) : ℚ) ^ 2 = 0 := by linear_combination heq_m1 - heq_m0
    have hN2pos : (0 : ℚ) < ((2 ^ m : ℕ) : ℚ) ^ 2 := by positivity
    have hS0 : S0 = 0 := by nlinarith
    have hA : A = 0 := by nlinarith
    have hB : B = 0 := by nlinarith
    have hr_bad := hrec (2 ^ m + d - 1) (by omega) (by omega)
    rw [Finset.sum_range_succ] at hr_bad
    have hfirst : ∑ j ∈ Finset.range d, q.coeff j * (a (2 ^ m + d - 1 - j) : ℚ) =
        ∑ j ∈ Finset.range d, q.coeff j * (((2 ^ m : ℕ) : ℚ) ^ 2 + 3 * (((d : ℚ) - (j : ℚ)) - 1) ^ 2) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j < d := Finset.mem_range.mp hj
      have hsub : 2 ^ m + d - 1 - j = 2 ^ m + (d - 1 - j) := by omega
      rw [hsub, a_two_pow_add (by omega : 3 * (d - 1 - j) < 2 ^ m)]
      have hcast : ((d - 1 - j : ℕ) : ℚ) = ((d : ℚ) - (j : ℚ)) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, hcast]
      ring
    have hlast : q.coeff d * (a (2 ^ m + d - 1 - d) : ℚ) =
        q.coeff d * (((2 ^ m : ℕ) : ℚ) ^ 2 + 3 * (((d : ℚ) - (d : ℚ)) - 1) ^ 2) -
          3 * ((2 ^ m : ℕ) : ℚ) * q.coeff d := by
      have hsub : 2 ^ m + d - 1 - d = 2 ^ m - 1 := by omega
      rw [hsub]
      have ha1 := a_two_pow_sub_one hm1
      have ha1_q : (a (2 ^ m - 1) : ℚ) + 3 * ((2 ^ m : ℕ) : ℚ) =
          ((2 ^ m : ℕ) : ℚ) * ((2 ^ m : ℕ) : ℚ) + 3 := by
        exact_mod_cast ha1
      linear_combination q.coeff d * ha1_q
    rw [hfirst, hlast, ← add_sub_assoc, ← Finset.sum_range_succ (fun j =>
        q.coeff j * (((2 ^ m : ℕ) : ℚ) ^ 2 + 3 * (((d : ℚ) - (j : ℚ)) - 1) ^ 2))] at hr_bad
    have hsum_zero : ∑ j ∈ Finset.range (d + 1),
        q.coeff j * (((2 ^ m : ℕ) : ℚ) ^ 2 + 3 * (((d : ℚ) - (j : ℚ)) - 1) ^ 2) = 0 := by
      have hexp : ∀ j ∈ Finset.range (d + 1),
          q.coeff j * (((2 ^ m : ℕ) : ℚ) ^ 2 + 3 * (((d : ℚ) - (j : ℚ)) - 1) ^ 2) =
            q.coeff j * ((2 ^ m : ℕ) : ℚ) ^ 2 +
            3 * (q.coeff j * ((d : ℚ) - (j : ℚ)) ^ 2 -
                 2 * (q.coeff j * ((d : ℚ) - (j : ℚ))) +
                 q.coeff j) := fun j _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change S0 * ((2 ^ m : ℕ) : ℚ) ^ 2 + 3 * (A - 2 * B + S0) = 0
      rw [hS0, hA, hB]
      ring
    rw [hsum_zero, zero_sub] at hr_bad
    have : q.coeff d = 0 := by nlinarith
    exact hqd this

/-! ### Universe lifting from `ZMod 2 : Type 0` to `ULift.{u} (ZMod 2) : Type u` -/

lemma kernelSeries_ulift :
    kernelSeries (ULift.{u} K) MvPolynomial.X
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 :
        MvPolynomial (Fin 3) (ULift.{u} K))) =
    kernelSeries K MvPolynomial.X g3 := by
  ext n
  simp only [kernelSeries, PowerSeries.coeff_mk]
  congr 1
  let eK : ULift.{u} K ≃+* K := ULift.ringEquiv
  let ePoly : MvPolynomial (Fin 3) (ULift.{u} K) ≃+* MvPolynomial (Fin 3) K :=
    { toFun := MvPolynomial.map eK.toRingHom
      invFun := MvPolynomial.map eK.symm.toRingHom
      left_inv := fun f => by
        rw [MvPolynomial.map_map]
        have : eK.symm.toRingHom.comp eK.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eK.symm_apply_apply x
        rw [this, MvPolynomial.map_id]
      right_inv := fun f => by
        rw [MvPolynomial.map_map]
        have : eK.toRingHom.comp eK.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eK.apply_symm_apply x
        rw [this, MvPolynomial.map_id]
      map_mul' := fun f₁ f₂ => map_mul (MvPolynomial.map eK.toRingHom) f₁ f₂
      map_add' := fun f₁ f₂ => map_add (MvPolynomial.map eK.toRingHom) f₁ f₂ }
  let Iu : Ideal (MvPolynomial (Fin 3) (ULift.{u} K)) :=
    Ideal.span (Set.range fun i : Fin 3 => (MvPolynomial.X i) ^ n)
  have hmapI : I3 n = Ideal.map ePoly.toRingHom Iu := by
    symm
    rw [Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [ePoly]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by simp [ePoly]⟩
  let eQ : (MvPolynomial (Fin 3) (ULift.{u} K) ⧸ Iu) ≃+* R3 n :=
    Ideal.quotientEquiv Iu (I3 n) ePoly hmapI
  have heQ_g : eQ (Ideal.Quotient.mk Iu (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) =
      Ideal.Quotient.mk (I3 n) g3 := by
    change Ideal.Quotient.mk (I3 n) (ePoly (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) = _
    simp [ePoly, g3]
  let M1 := LinearMap.ker (Algebra.lmul (ULift.{u} K) (MvPolynomial (Fin 3) (ULift.{u} K) ⧸ Iu)
    (Ideal.Quotient.mk Iu (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)))
  let M2 := LinearMap.ker (Algebra.lmul K (R3 n) (Ideal.Quotient.mk (I3 n) g3))
  let eKer : M1 ≃ M2 :=
    { toFun := fun x => ⟨eQ x.1, by
        have hx : Ideal.Quotient.mk Iu (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) * x.1 = 0 := x.2
        change Ideal.Quotient.mk (I3 n) g3 * eQ x.1 = 0
        rw [← heQ_g, ← map_mul, hx, map_zero]⟩
      invFun := fun y => ⟨eQ.symm y.1, by
        have hy : Ideal.Quotient.mk (I3 n) g3 * y.1 = 0 := y.2
        change Ideal.Quotient.mk Iu (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) * eQ.symm y.1 = 0
        apply eQ.injective
        rw [map_mul, heQ_g, eQ.apply_symm_apply, hy, map_zero]⟩
      left_inv := fun x => by apply Subtype.ext; exact eQ.symm_apply_apply x.1
      right_inv := fun y => by apply Subtype.ext; exact eQ.apply_symm_apply y.1 }
  -- Show R3 n is finite by injecting into Fin n × Fin n × Fin n → K
  have hfinR3 : Finite (R3 n) := by
    let φ : MvPolynomial (Fin 3) K →ₗ[K] (Fin n × Fin n × Fin n → K) :=
      { toFun := fun f p => MvPolynomial.coeff
          (Finsupp.single 0 p.1.1 + Finsupp.single 1 p.2.1.1 + Finsupp.single 2 p.2.2.1) f
        map_add' := fun _ _ => by funext p; simp
        map_smul' := fun _ _ => by funext p; simp }
    have hker : LinearMap.ker φ = (I3 n).restrictScalars K := by
      ext f
      simp only [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_span_pow_iff]
      constructor
      · intro hf d hd
        have hd_eq : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 2 (d 2) := by
          ext i; fin_cases i <;> simp
        rw [hd_eq]
        exact congrFun hf (⟨d 0, hd 0⟩, ⟨d 1, hd 1⟩, ⟨d 2, hd 2⟩)
      · intro hf
        funext ⟨u, v, w⟩
        apply hf
        intro i; fin_cases i <;> simp [u.2, v.2, w.2]
    let fR3 : R3 n → (Fin n × Fin n × Fin n → K) :=
      Quotient.lift (fun f => φ f) fun f₁ f₂ hrel => by
        have hsub : f₁ - f₂ ∈ (I3 n).restrictScalars K := Ideal.Quotient.eq.mp (Quotient.sound hrel)
        rw [← sub_eq_zero, ← map_sub]
        exact LinearMap.mem_ker.mp (hker.symm ▸ hsub)
    have hinj : Function.Injective fR3 := fun x₁ x₂ hEq => by
      obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x₁
      obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective x₂
      rw [Ideal.Quotient.eq]
      have h0 : φ (f₁ - f₂) = 0 := by rw [map_sub, sub_eq_zero]; exact hEq
      have hmem : f₁ - f₂ ∈ (I3 n).restrictScalars K := hker ▸ LinearMap.mem_ker.mpr h0
      exact hmem
    exact Finite.of_injective fR3 hinj
  have : Finite M2 := Subtype.finite
  have : Finite M1 := Finite.of_equiv M2 eKer.symm
  have : Finite (ULift.{u} K) := Finite.of_equiv K eK.symm.toEquiv
  have hcard1 : Nat.card M1 = Nat.card (ULift.{u} K) ^ Module.finrank (ULift.{u} K) M1 :=
    Module.natCard_eq_pow_finrank (K := ULift.{u} K) (V := M1)
  have hcard2 : Nat.card M2 = Nat.card K ^ Module.finrank K M2 :=
    Module.natCard_eq_pow_finrank (K := K) (V := M2)
  have hcardK : Nat.card (ULift.{u} K) = Nat.card K := Nat.card_congr eK.toEquiv
  have hcardM : Nat.card M1 = Nat.card M2 := Nat.card_congr eKer
  have hK2 : Nat.card K = 2 := by simp [K]
  have hpow : 2 ^ Module.finrank (ULift.{u} K) M1 = 2 ^ Module.finrank K M2 :=
    calc 2 ^ Module.finrank (ULift.{u} K) M1
        = Nat.card (ULift.{u} K) ^ Module.finrank (ULift.{u} K) M1 := by rw [hcardK, hK2]
      _ = Nat.card M1 := hcard1.symm
      _ = Nat.card M2 := hcardM
      _ = Nat.card K ^ Module.finrank K M2 := hcard2
      _ = 2 ^ Module.finrank K M2 := by rw [hK2]
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow

end

end MO306120

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306120.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrat := (hmain (ULift (ZMod 2)) 3).1
    (MvPolynomial.X (0 : Fin 3) + MvPolynomial.X 1 + MvPolynomial.X 2)
  rw [MO306120.kernelSeries_ulift] at hrat
  exact MO306120.not_isRational_g3 hrat
