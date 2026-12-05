import OMAStatements.S_oeis_a072888

namespace OMA.AuxA072888
open MvPolynomial

noncomputable def ev {σ : Type*} (w : (σ →₀ ℕ) → ℚ) : MvPolynomial σ ℚ →ₗ[ℚ] ℚ :=
  (basisMonomials σ ℚ).constr ℚ w

theorem ev_monomial {σ : Type*} (w : (σ →₀ ℕ) → ℚ) (s : σ →₀ ℕ) (c : ℚ) :
    ev w (monomial s c) = c * w s := by
  have h : (monomial s c : MvPolynomial σ ℚ) = c • (basisMonomials σ ℚ) s := by
    simp [coe_basisMonomials, smul_monomial]
  rw [h, map_smul, ev, Module.Basis.constr_basis, smul_eq_mul]

theorem ev_eq_sum {σ : Type*} (w : (σ →₀ ℕ) → ℚ) (P : MvPolynomial σ ℚ) :
    ev w P = ∑ s ∈ P.support, coeff s P * w s := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun s _ => ev_monomial w s _)

theorem lin_ext {σ : Type*} (f g : MvPolynomial σ ℚ →ₗ[ℚ] ℚ)
    (h : ∀ s : σ →₀ ℕ, f (monomial s 1) = g (monomial s 1)) (P : MvPolynomial σ ℚ) : f P = g P := by
  refine MvPolynomial.induction_on' P (fun s c => ?_) (fun p q hp hq => ?_)
  · have h1 : (monomial s c : MvPolynomial σ ℚ) = c • monomial s 1 := by simp [smul_monomial]
    rw [h1, map_smul, map_smul, h]
  · rw [map_add, map_add, hp, hq]

theorem ev_rename {σ τ : Type*} (f : σ → τ) (w : (τ →₀ ℕ) → ℚ) (P : MvPolynomial σ ℚ) :
    ev w (rename f P) = ev (fun s => w (s.mapDomain f)) P := by
  have h := lin_ext ((ev w).comp (rename f : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial τ ℚ).toLinearMap)
    (ev (fun s => w (s.mapDomain f))) (fun s => by simp [rename_monomial, ev_monomial]) P
  simpa using h

theorem ev_sum_weight {σ ι : Type*} (t : Finset ι) (w : ι → (σ →₀ ℕ) → ℚ) (P : MvPolynomial σ ℚ) :
    ev (fun s => ∑ i ∈ t, w i s) P = ∑ i ∈ t, ev (w i) P := by
  have h := lin_ext (ev (fun s => ∑ i ∈ t, w i s)) (∑ i ∈ t, ev (w i))
    (fun s => by simp [ev_monomial, LinearMap.sum_apply]) P
  simpa [LinearMap.sum_apply] using h

theorem ev_smul_weight {σ : Type*} (a : ℚ) (w : (σ →₀ ℕ) → ℚ) (P : MvPolynomial σ ℚ) :
    ev (fun s => a * w s) P = a * ev w P := by
  have h := lin_ext (ev (fun s => a * w s)) (a • ev w) (fun s => by simp [ev_monomial]) P
  simpa using h

theorem ev_congr_weight {σ : Type*} (w w' : (σ →₀ ℕ) → ℚ) (h : ∀ s, w s = w' s)
    (P : MvPolynomial σ ℚ) : ev w P = ev w' P := by
  rw [funext h]

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

/-- antisymmetrised weight -/
noncomputable def alt {n : ℕ} (w : (Fin n →₀ ℕ) → ℚ) (s : Fin n →₀ ℕ) : ℚ :=
  ∑ τ : Equiv.Perm (Fin n), (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℚ) * w (s.mapDomain τ)

def Antisym {n : ℕ} (P : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), rename τ P = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℚ) • P

theorem sign_sq {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℚ) * (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℚ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

theorem ev_alt {n : ℕ} (w : (Fin n →₀ ℕ) → ℚ) (P : MvPolynomial (Fin n) ℚ) (hP : Antisym P) :
    ev (alt w) P = (n.factorial : ℚ) * ev w P := by
  unfold alt
  rw [ev_sum_weight]
  have h1 : ∀ τ : Equiv.Perm (Fin n),
      ev (fun s => (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℚ) * w (s.mapDomain τ)) P = ev w P := by
    intro τ
    have h2 := ev_rename (⇑τ) w P
    rw [ev_smul_weight, ← h2, hP τ, map_smul, smul_eq_mul, ← mul_assoc, sign_sq, one_mul]
  rw [Finset.sum_congr rfl (fun τ _ => h1 τ)]
  simp [Finset.card_univ, Fintype.card_perm]

theorem alt_map {n : ℕ} (w : (Fin n →₀ ℕ) → ℚ) (s : Fin n →₀ ℕ) (ρ : Equiv.Perm (Fin n)) :
    alt w (s.mapDomain ρ) = (((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℚ) * alt w s := by
  unfold alt
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight ρ) _ _ (fun τ => ?_)
  have hc : (s.mapDomain ρ).mapDomain τ = s.mapDomain (τ * ρ) := by
    rw [Equiv.Perm.coe_mul, Finsupp.mapDomain_comp]
  rw [hc]
  simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
  have h := sign_sq ρ
  linear_combination (-(((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℚ) * w (s.mapDomain (τ * ρ))) * h

theorem alt_eq_zero {n : ℕ} (w : (Fin n →₀ ℕ) → ℚ) (s : Fin n →₀ ℕ) (i j : Fin n) (hij : i ≠ j)
    (h : s i = s j) : alt w s = 0 := by
  have hs : s.mapDomain (Equiv.swap i j) = s := by
    ext a
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  have h3 := alt_map w s (Equiv.swap i j)
  rw [hs, Equiv.Perm.sign_swap hij] at h3
  simp at h3
  linarith

theorem exists_sort {n : ℕ} (s : Fin n →₀ ℕ) (hs : Function.Injective s) :
    ∃ ρ : Equiv.Perm (Fin n), StrictAnti (fun i => (s.mapDomain ρ) i) := by
  have hm : StrictMono ((s : Fin n → ℕ) ∘ Tuple.sort s) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hs.comp (Tuple.sort s).injective)
  refine ⟨(Fin.revPerm.trans (Tuple.sort s)).symm, ?_⟩
  intro a b hab
  simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm, Equiv.trans_apply, Fin.revPerm_apply]
  exact hm (Fin.rev_lt_rev.mpr hab)

open Classical in
noncomputable def wStrict (n : ℕ) (s : Fin n →₀ ℕ) : ℚ :=
  if StrictAnti (fun i => s i) then 1 else 0

open Classical in
noncomputable def wPair {n m : ℕ} (p q : Fin m → Fin n) (s : Fin n →₀ ℕ) : ℚ :=
  if ∀ i, s (q i) < s (p i) then 1 else 0

theorem perm_eq_one_of_strict {n : ℕ} (μ : Fin n →₀ ℕ) (hμ : StrictAnti (fun i => μ i))
    (τ : Equiv.Perm (Fin n)) (h : StrictAnti (fun i => (μ.mapDomain τ) i)) : τ = 1 := by
  have hm : StrictMono (τ.symm : Fin n → Fin n) := by
    intro a b hab
    by_contra hcon
    rcases lt_or_eq_of_le (not_lt.mp hcon) with h1 | h1
    · have h2 : μ (τ.symm a) < μ (τ.symm b) := hμ h1
      have h3 : μ (τ.symm b) < μ (τ.symm a) := by
        simpa [Finsupp.mapDomain_equiv_apply] using h hab
      exact lt_asymm h2 h3
    · exact absurd (τ.symm.injective h1) (ne_of_gt hab)
  have h1 : (τ.symm : Fin n → Fin n) = id := le_antisymm hm.le_id hm.id_le
  ext a
  have h2 := congrFun h1 (τ a)
  simp at h2
  simp [← h2]

theorem alt_strict {n : ℕ} (μ : Fin n →₀ ℕ) (hμ : StrictAnti (fun i => μ i)) :
    alt (wStrict n) μ = 1 := by
  unfold alt
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · have h1 : μ.mapDomain ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n) = μ := by
      simp [Equiv.Perm.coe_one, Finsupp.mapDomain_id]
    simp [wStrict, hμ]
  · intro τ _ hτ
    have h1 : ¬ StrictAnti (fun i => (μ.mapDomain τ) i) :=
      fun h => hτ (perm_eq_one_of_strict μ hμ τ h)
    simp only [wStrict]
    rw [if_neg h1, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem alt_pair_const {n m : ℕ} (p q : Fin m → Fin n) (μ ν : Fin n →₀ ℕ)
    (hμ : StrictAnti (fun i => μ i)) (hν : StrictAnti (fun i => ν i)) :
    alt (wPair p q) μ = alt (wPair p q) ν := by
  unfold alt
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  have key : (∀ i, (μ.mapDomain τ) (q i) < (μ.mapDomain τ) (p i)) ↔
      (∀ i, (ν.mapDomain τ) (q i) < (ν.mapDomain τ) (p i)) := by
    simp only [Finsupp.mapDomain_equiv_apply]
    constructor
    · intro h i; exact (StrictAnti.lt_iff_gt hν).mpr ((StrictAnti.lt_iff_gt hμ).mp (h i))
    · intro h i; exact (StrictAnti.lt_iff_gt hμ).mpr ((StrictAnti.lt_iff_gt hν).mp (h i))
  simp only [wPair, key]

theorem alt_pair_eq {n m : ℕ} (p q : Fin m → Fin n) (μ : Fin n →₀ ℕ)
    (hμ : StrictAnti (fun i => μ i)) (s : Fin n →₀ ℕ) :
    alt (wPair p q) s = alt (wPair p q) μ * alt (wStrict n) s := by
  by_cases hs : Function.Injective s
  · obtain ⟨ρ, hρ⟩ := exists_sort s hs
    have h1 := alt_map (wPair p q) s ρ
    have h2 := alt_map (wStrict n) s ρ
    rw [alt_pair_const p q _ μ hρ hμ] at h1
    rw [alt_strict _ hρ] at h2
    linear_combination (-(alt (wStrict n) s)) * h1 + (alt (wPair p q) s) * h2
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hs
    rw [alt_eq_zero _ s i j hne hij, alt_eq_zero _ s i j hne hij, mul_zero]

theorem exists_strict (n : ℕ) : ∃ μ : Fin n →₀ ℕ, StrictAnti (fun i => μ i) := by
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin n => n - 1 - (i : ℕ)), ?_⟩
  intro a b hab
  show n - 1 - (b : ℕ) < n - 1 - (a : ℕ)
  have h1 := b.isLt
  have h2 : (a : ℕ) < b := hab
  omega

/-- Part I: pair-sum functional is a constant multiple of the strict-sum functional. -/
theorem pair_strict {n m : ℕ} (p q : Fin m → Fin n) (P Q : MvPolynomial (Fin n) ℚ)
    (hP : Antisym P) (hQ : Antisym Q) (hQ1 : ev (wStrict n) Q = 1) :
    ev (wPair p q) P = ev (wPair p q) Q * ev (wStrict n) P := by
  obtain ⟨μ, hμ⟩ := exists_strict n
  have key : ∀ R : MvPolynomial (Fin n) ℚ, Antisym R →
      ev (wPair p q) R = alt (wPair p q) μ * ev (wStrict n) R := by
    intro R hR
    have h1 := ev_alt (wPair p q) R hR
    have h2 := ev_alt (wStrict n) R hR
    have h3 : ev (alt (wPair p q)) R = alt (wPair p q) μ * ev (alt (wStrict n)) R := by
      rw [← ev_smul_weight]
      exact ev_congr_weight _ _ (alt_pair_eq p q μ hμ) R
    rw [h1, h2] at h3
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hf
    linear_combination h3
  rw [key P hP, key Q hQ, hQ1, mul_one]

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

/-- rational Vandermonde -/
noncomputable def Dq (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j)

theorem map_vandermonde (n : ℕ) :
    map (Int.castRingHom ℚ) (OMA.S_oeis_a072888.vandermonde n) = Dq n := by
  unfold OMA.S_oeis_a072888.vandermonde Dq
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_prod, Finset.filter_lt_eq_Ioi]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  simp

theorem prod_Ioi_rev {n : ℕ} {M : Type*} [CommMonoid M] (G : Fin n → Fin n → M) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, G (Fin.rev j) (Fin.rev i)
      = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, G i j := by
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij' (fun x _ => ⟨Fin.rev x.2, Fin.rev x.1⟩)
    (fun x _ => ⟨Fin.rev x.2, Fin.rev x.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx ⊢
    exact Fin.rev_lt_rev.mpr hx
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx ⊢
    exact Fin.rev_lt_rev.mpr hx
  · intro x hx
    cases x; simp
  · intro x hx
    cases x; simp
  · intro x hx
    rfl

theorem vdet_eq (n : ℕ) :
    Matrix.det (Matrix.vandermonde (fun i : Fin n => (X (Fin.rev i) : MvPolynomial (Fin n) ℚ)))
      = Dq n := by
  rw [Matrix.det_vandermonde]
  exact prod_Ioi_rev (fun i j => (X i - X j : MvPolynomial (Fin n) ℚ))

theorem antisym_Dq (n : ℕ) : Antisym (Dq n) := by
  intro τ
  rw [← vdet_eq, AlgHom.map_det]
  have h : (rename (⇑τ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ).mapMatrix
      (Matrix.vandermonde (fun i : Fin n => (X (Fin.rev i) : MvPolynomial (Fin n) ℚ)))
      = (Matrix.vandermonde (fun i : Fin n => (X (Fin.rev i) : MvPolynomial (Fin n) ℚ))).submatrix
          (Fin.revPerm.trans (τ.trans Fin.revPerm)) id := by
    ext i j
    simp [Matrix.vandermonde_apply, Fin.revPerm_apply]
  have hs : Equiv.Perm.sign (Fin.revPerm.trans (τ.trans Fin.revPerm)) = Equiv.Perm.sign τ := by
    rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_trans, mul_comm, ← mul_assoc, Int.units_mul_self,
      one_mul]
  rw [h, Matrix.det_permute, hs, smul_eq_C_mul]
  congr 1

theorem prod_X_pow_perm {n : ℕ} (f : Fin n → Fin n) :
    ∏ i : Fin n, (X (f i) : MvPolynomial (Fin n) ℚ) ^ (i : ℕ)
      = monomial (∑ i : Fin n, Finsupp.single (f i) (i : ℕ)) 1 := by
  rw [monomial_sum_one]
  exact Finset.prod_congr rfl (fun i _ => X_pow_eq_monomial)

theorem expo_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    (∑ i : Fin n, Finsupp.single (Fin.rev (σ i)) (i : ℕ)) a
      = ((σ.symm (Fin.rev a) : Fin n) : ℕ) := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (σ.symm (Fin.rev a))]
  · simp
  · intro b _ hb
    rw [Finsupp.single_apply, if_neg]
    intro h
    apply hb
    rw [← h]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

theorem perm_one_of_symm_id {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : (σ.symm : Fin n → Fin n) = id) : σ = 1 := by
  have h3 : σ.symm = 1 := Equiv.ext (fun a => congrFun h a)
  calc σ = (σ.symm).symm := (Equiv.symm_symm σ).symm
    _ = (1 : Equiv.Perm (Fin n)).symm := by rw [h3]
    _ = 1 := rfl

theorem ev_strict_term {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    wStrict n (∑ i : Fin n, Finsupp.single (Fin.rev (σ i)) (i : ℕ)) = if σ = 1 then 1 else 0 := by
  have key : StrictAnti (fun a => (∑ i : Fin n, Finsupp.single (Fin.rev (σ i)) (i : ℕ)) a)
      ↔ σ = 1 := by
    simp only [expo_apply]
    constructor
    · intro h
      have hm : StrictMono (σ.symm : Fin n → Fin n) := by
        intro a b hab
        have h5 := h (Fin.rev_lt_rev.mpr hab)
        simpa using h5
      exact perm_one_of_symm_id σ (le_antisymm hm.le_id hm.id_le)
    · rintro rfl
      intro a b hab
      show ((Fin.rev b : Fin n) : ℕ) < ((Fin.rev a : Fin n) : ℕ)
      exact Fin.rev_lt_rev.mpr hab
  simp only [wStrict, key]

theorem ev_det_term {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ev (wStrict n) ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n) ℚ) *
      ∏ i, Matrix.vandermonde (fun i : Fin n => (X (Fin.rev i) : MvPolynomial (Fin n) ℚ)) (σ i) i)
    = if σ = 1 then 1 else 0 := by
  have h1 : (∏ i, Matrix.vandermonde
      (fun i : Fin n => (X (Fin.rev i) : MvPolynomial (Fin n) ℚ)) (σ i) i)
      = monomial (∑ i : Fin n, Finsupp.single (Fin.rev (σ i)) (i : ℕ)) 1 := by
    simp only [Matrix.vandermonde_apply]
    exact prod_X_pow_perm (fun i => Fin.rev (σ i))
  have h2 : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : MvPolynomial (Fin n) ℚ)
      = C ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ)) := by
    simp
  rw [h1, h2, C_mul_monomial, ev_monomial, ev_strict_term]
  split_ifs with h
  · subst h; simp
  · simp

theorem ev_strict_Dq (n : ℕ) : ev (wStrict n) (Dq n) = 1 := by
  rw [← vdet_eq, Matrix.det_apply', map_sum]
  simp only [ev_det_term]
  simp

theorem Antisym.pow3 {n : ℕ} {P : MvPolynomial (Fin n) ℚ} (h : Antisym P) : Antisym (P ^ 3) := by
  intro τ
  rw [map_pow, h τ, smul_pow]
  congr 1
  have h1 := sign_sq τ
  linear_combination (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℚ) * h1

theorem schur_eq (n : ℕ) :
    ((OMA.S_oeis_a072888.schurCoefficientSum n : ℤ) : ℚ) = ev (wStrict n) (Dq n ^ 3) := by
  rw [← map_vandermonde, ← map_pow, ev_eq_sum,
    support_map_of_injective _ (RingHom.injective_int (Int.castRingHom ℚ))]
  unfold OMA.S_oeis_a072888.schurCoefficientSum
  dsimp only
  rw [Finset.sum_filter, Int.cast_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [wStrict, coeff_map]
  split_ifs <;> simp

/-- Part I applied to the cube of the Vandermonde. -/
theorem schur_pair (n m : ℕ) (p q : Fin m → Fin n) :
    ev (wPair p q) (Dq n ^ 3)
      = ev (wPair p q) (Dq n) * ((OMA.S_oeis_a072888.schurCoefficientSum n : ℤ) : ℚ) := by
  rw [schur_eq]
  exact pair_strict p q _ _ (antisym_Dq n).pow3 (antisym_Dq n) (ev_strict_Dq n)

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

theorem prod_Ioi_ite {n : ℕ} {M : Type*} [CommMonoid M] (i : Fin n) (f : Fin n → M) :
    ∏ j ∈ Finset.Ioi i, f j = ∏ j, if i < j then f j else 1 := by
  rw [← Finset.filter_lt_eq_Ioi, Finset.prod_filter]

theorem prod_Ioi_add {a b : ℕ} {M : Type*} [CommMonoid M] (G : Fin (a + b) → Fin (a + b) → M) :
    ∏ i, ∏ j ∈ Finset.Ioi i, G i j
      = (∏ i : Fin a, ∏ j ∈ Finset.Ioi i, G (Fin.castAdd b i) (Fin.castAdd b j)) *
        (∏ i : Fin a, ∏ j : Fin b, G (Fin.castAdd b i) (Fin.natAdd a j)) *
        (∏ i : Fin b, ∏ j ∈ Finset.Ioi i, G (Fin.natAdd a i) (Fin.natAdd a j)) := by
  have h1 : ∀ i j : Fin a, (Fin.castAdd b i < Fin.castAdd b j) ↔ i < j := fun i j => Iff.rfl
  have h2 : ∀ (i : Fin a) (j : Fin b), (Fin.castAdd b i < Fin.natAdd a j) ↔ True := by
    intro i j
    refine iff_true_intro ?_
    show (i : ℕ) < a + (j : ℕ)
    have := i.isLt
    omega
  have h3 : ∀ (i : Fin b) (j : Fin a), (Fin.natAdd a i < Fin.castAdd b j) ↔ False := by
    intro i j
    refine iff_false_intro (fun h => ?_)
    have h' : a + (i : ℕ) < (j : ℕ) := h
    have := j.isLt
    omega
  have h4 : ∀ i j : Fin b, (Fin.natAdd a i < Fin.natAdd a j) ↔ i < j := by
    intro i j
    show a + (i : ℕ) < a + (j : ℕ) ↔ (i : ℕ) < (j : ℕ)
    omega
  simp only [prod_Ioi_ite, Fin.prod_univ_add, h1, h2, h3, h4, if_true, if_false,
    Finset.prod_const_one, mul_one, one_mul, Finset.prod_mul_distrib, mul_assoc]

theorem prod_Ioi_castSucc {N : ℕ} {M : Type*} [CommMonoid M] (G : Fin (N + 1) → Fin (N + 1) → M) :
    ∏ i, ∏ j ∈ Finset.Ioi i, G i j
      = (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, G (Fin.castSucc i) (Fin.castSucc j)) *
        ∏ i : Fin N, G (Fin.castSucc i) (Fin.last N) := by
  have h1 : ∀ i j : Fin N, (Fin.castSucc i < Fin.castSucc j) ↔ i < j := fun i j => Iff.rfl
  have h2 : ∀ i : Fin N, (Fin.castSucc i < Fin.last N) ↔ True := fun i =>
    iff_true_intro (Fin.castSucc_lt_last i)
  have h3 : ∀ j : Fin N, (Fin.last N < Fin.castSucc j) ↔ False := by
    intro j
    refine iff_false_intro (fun h => ?_)
    have h' : N < (j : ℕ) := h
    have := j.isLt
    omega
  have h4 : (Fin.last N < Fin.last N) ↔ False := iff_false_intro (lt_irrefl _)
  simp only [prod_Ioi_ite, Fin.prod_univ_castSucc, h1, h2, h3, h4, if_true, if_false,
    Finset.prod_const_one, mul_one, one_mul, Finset.prod_mul_distrib, mul_assoc]

theorem prod_prod_split {n : ℕ} {M : Type*} [CommMonoid M] (F : Fin n → Fin n → M) :
    ∏ i, ∏ j, F i j = (∏ i, F i i) * ∏ i, ∏ j ∈ Finset.Ioi i, F i j * F j i := by
  have h : ∀ i j : Fin n, F i j = (if i = j then F i j else 1) *
      ((if i < j then F i j else 1) * (if j < i then F i j else 1)) := by
    intro i j
    rcases lt_trichotomy i j with h1 | h1 | h1
    · rw [if_neg h1.ne, if_pos h1, if_neg h1.asymm, one_mul, mul_one]
    · subst h1
      rw [if_pos rfl, if_neg (lt_irrefl _), mul_one, mul_one]
    · rw [if_neg h1.ne', if_neg h1.asymm, if_pos h1, one_mul, one_mul]
  calc ∏ i, ∏ j, F i j
      = ∏ i, ∏ j, (if i = j then F i j else 1) *
          ((if i < j then F i j else 1) * (if j < i then F i j else 1)) :=
        Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => h i j))
    _ = (∏ i, ∏ j, if i = j then F i j else 1) *
          ((∏ i, ∏ j, if i < j then F i j else 1) * (∏ i, ∏ j, if j < i then F i j else 1)) := by
        simp only [Finset.prod_mul_distrib]
    _ = (∏ i, F i i) *
          ((∏ i, ∏ j, if i < j then F i j else 1) * (∏ i, ∏ j, if i < j then F j i else 1)) := by
        congr 1
        · exact Finset.prod_congr rfl (fun i _ => by simp)
        · congr 1
          exact Finset.prod_comm
    _ = (∏ i, F i i) * ∏ i, ∏ j ∈ Finset.Ioi i, F i j * F j i := by
        congr 1
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [← Finset.prod_mul_distrib, prod_Ioi_ite]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        split_ifs <;> simp

noncomputable abbrev xv (m : ℕ) (i : Fin m) : MvPolynomial (Fin (m + m)) ℚ := X (Fin.castAdd m i)
noncomputable abbrev yv (m : ℕ) (i : Fin m) : MvPolynomial (Fin (m + m)) ℚ := X (Fin.natAdd m i)
noncomputable def tv (m : ℕ) (i : Fin m) : MvPolynomial (Fin (m + m)) ℚ :=
  (1 - xv m i) * (1 - yv m i)
noncomputable def idl (m : ℕ) : Ideal (MvPolynomial (Fin (m + m)) ℚ) :=
  Ideal.span (Set.range (fun i : Fin m => xv m i * yv m i - 1))
noncomputable def evP (m : ℕ) : MvPolynomial (Fin (m + m)) ℚ →ₗ[ℚ] ℚ :=
  ev (wPair (Fin.castAdd m) (Fin.natAdd m))

theorem cast_ne_nat (m : ℕ) (a b : Fin m) : Fin.castAdd m a ≠ Fin.natAdd m b := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := a.isLt
  simp at h1
  omega

theorem wPair_shift (m : ℕ) (i : Fin m) (s : Fin (m + m) →₀ ℕ) :
    wPair (Fin.castAdd m) (Fin.natAdd m)
      (s + (Finsupp.single (Fin.castAdd m i) 1 + Finsupp.single (Fin.natAdd m i) 1))
    = wPair (Fin.castAdd m) (Fin.natAdd m) s := by
  have hne := cast_ne_nat m
  have hne' : ∀ a b : Fin m, Fin.natAdd m b ≠ Fin.castAdd m a := fun a b h => hne a b h.symm
  have key : (∀ j, (s + (Finsupp.single (Fin.castAdd m i) 1 + Finsupp.single (Fin.natAdd m i) 1)
        : Fin (m + m) →₀ ℕ) (Fin.natAdd m j)
        < (s + (Finsupp.single (Fin.castAdd m i) 1 + Finsupp.single (Fin.natAdd m i) 1)
        : Fin (m + m) →₀ ℕ) (Fin.castAdd m j))
      ↔ (∀ j, s (Fin.natAdd m j) < s (Fin.castAdd m j)) := by
    refine forall_congr' (fun j => ?_)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    rw [if_neg (hne i j), if_neg (hne' j i)]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      omega
    · have h1 : Fin.castAdd m i ≠ Fin.castAdd m j := fun h =>
        hij (Fin.ext (by have h5 := congrArg Fin.val h; simpa using h5))
      have h2 : Fin.natAdd m i ≠ Fin.natAdd m j := fun h =>
        hij (Fin.ext (by have h5 := congrArg Fin.val h; simpa using h5))
      rw [if_neg h2, if_neg h1]
      omega
  simp only [wPair, key]

theorem evP_mul_xy (m : ℕ) (i : Fin m) (Q : MvPolynomial (Fin (m + m)) ℚ) :
    evP m (Q * (xv m i * yv m i)) = evP m Q := by
  have hx : (xv m i * yv m i) = monomial
      (Finsupp.single (Fin.castAdd m i) 1 + Finsupp.single (Fin.natAdd m i) 1) (1 : ℚ) := by
    show (monomial (Finsupp.single (Fin.castAdd m i) 1) (1 : ℚ)
      * monomial (Finsupp.single (Fin.natAdd m i) 1) 1 : MvPolynomial (Fin (m + m)) ℚ) = _
    rw [monomial_mul, mul_one]
  have h := lin_ext ((evP m).comp (LinearMap.mulRight ℚ (xv m i * yv m i))) (evP m)
    (fun s => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
      rw [hx, monomial_mul]
      unfold evP
      rw [ev_monomial, ev_monomial, wPair_shift]
      ring) Q
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at h
  exact h

theorem evP_kill (m : ℕ) (P : MvPolynomial (Fin (m + m)) ℚ) (hP : P ∈ idl m) :
    evP m P = 0 := by
  let J : Ideal (MvPolynomial (Fin (m + m)) ℚ) :=
    { carrier := {P | ∀ Q, evP m (Q * P) = 0}
      add_mem' := by
        intro a b ha hb Q
        rw [mul_add, map_add, ha Q, hb Q, add_zero]
      zero_mem' := by
        intro Q
        rw [mul_zero, map_zero]
      smul_mem' := by
        intro c a ha Q
        rw [smul_eq_mul, ← mul_assoc]
        exact ha (Q * c) }
  have hle : idl m ≤ J := by
    unfold idl
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show ∀ Q, evP m (Q * (xv m i * yv m i - 1)) = 0
    intro Q
    rw [mul_sub, map_sub, evP_mul_xy, mul_one, sub_self]
  have h : ∀ Q, evP m (Q * P) = 0 := hle hP
  have h1 := h 1
  rwa [one_mul] at h1

theorem evP_congr (m : ℕ) (P Q : MvPolynomial (Fin (m + m)) ℚ)
    (h : Ideal.Quotient.mk (idl m) P = Ideal.Quotient.mk (idl m) Q) : evP m P = evP m Q := by
  have h1 : P - Q ∈ idl m := Ideal.Quotient.eq.mp h
  have h2 := evP_kill m _ h1
  rw [map_sub] at h2
  linarith

theorem mk_xy (m : ℕ) (i : Fin m) :
    Ideal.Quotient.mk (idl m) (xv m i) * Ideal.Quotient.mk (idl m) (yv m i) = 1 := by
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (idl m)), Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

theorem quad_identity {A : Type*} [CommRing A] (x y u v : A) (hx : x * y = 1) (hu : u * v = 1) :
    (x - u) * (y - v) * ((x - v) * (u - y))
      = ((1 - x) * (1 - y) - (1 - u) * (1 - v)) * ((1 - u) * (1 - v) - (1 - x) * (1 - y)) := by
  linear_combination (-u^2 - 4*u*v + u*x + u*y + 2*u - v^2 + v*x + v*y + 2*v - 2*x - 2*y + 2) * hx
    + (u*x + u*y - 2*u + v*x + v*y - 2*v - x^2 + 2*x - y^2 + 2*y - 2) * hu

theorem sq_identity {A : Type*} [CommRing A] (x y : A) (hx : x * y = 1) :
    (x - y) ^ 2 = ((1 - x) * (1 - y)) * ((1 - x) * (1 - y) - 4) := by
  linear_combination (-x*y + 2*x + 2*y - 3) * hx

theorem lin_identity {A : Type*} [CommRing A] (x y : A) (hx : x * y = 1) :
    (1 - x) * (1 - y) = -(y * (1 - x) ^ 2) := by
  linear_combination (x - 1) * hx

noncomputable def Dm (m : ℕ) : MvPolynomial (Fin m) ℚ :=
  ∏ i : Fin m, ∏ j : Fin m, if i = j then 1 else (X i - X j)

theorem Dm_eq (m : ℕ) {A : Type*} [CommRing A] (t : Fin m → A) :
    ∏ i : Fin m, ∏ j : Fin m, (if i = j then (1 : A) else (t i - t j))
      = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (t i - t j) * (t j - t i) := by
  rw [prod_prod_split]
  have h1 : ∏ i : Fin m, (if i = i then (1 : A) else (t i - t i)) = 1 := by simp
  rw [h1, one_mul]
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j hj => ?_))
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  rw [if_neg hij, if_neg hij.symm]

theorem aeval_Dm (m : ℕ) {A : Type*} [CommRing A] [Algebra ℚ A] (t : Fin m → A) :
    aeval t (Dm m) = ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (t i - t j) * (t j - t i) := by
  rw [← Dm_eq]
  unfold Dm
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

theorem Dq_split (m : ℕ) :
    Dq (m + m) = (∏ i : Fin m, (xv m i - yv m i)) *
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
        ((xv m i - xv m j) * (yv m i - yv m j) * ((xv m i - yv m j) * (xv m j - yv m i))) := by
  unfold Dq
  rw [prod_Ioi_add (fun a b => (X a - X b : MvPolynomial (Fin (m + m)) ℚ)),
    prod_prod_split (fun i j : Fin m =>
      (X (Fin.castAdd m i) - X (Fin.natAdd m j) : MvPolynomial (Fin (m + m)) ℚ))]
  simp only [Finset.prod_mul_distrib, xv, yv]
  ring

theorem mk_Dq (m : ℕ) :
    Ideal.Quotient.mk (idl m) (Dq (m + m))
      = Ideal.Quotient.mk (idl m) ((∏ i : Fin m, (xv m i - yv m i)) * aeval (tv m) (Dm m)) := by
  rw [Dq_split, aeval_Dm]
  simp only [map_mul, map_prod, map_sub, map_one, tv]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
  exact quad_identity _ _ _ _ (mk_xy m i) (mk_xy m j)

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

noncomputable def Lam {σ : Type*} [Fintype σ] (μ : σ → ℕ → ℚ) : MvPolynomial σ ℚ →ₗ[ℚ] ℚ :=
  ev (fun s => ∏ i, μ i (s i))

theorem Lam_monomial {σ : Type*} [Fintype σ] (μ : σ → ℕ → ℚ) (s : σ →₀ ℕ) (c : ℚ) :
    Lam μ (monomial s c) = c * ∏ i, μ i (s i) := ev_monomial _ _ _

noncomputable def cat (k : ℕ) : ℚ := ((2 * k).choose k : ℚ) - ((2 * k).choose (k + 1) : ℚ)

theorem monomial_eq_prod {σ : Type*} [Fintype σ] (s : σ →₀ ℕ) (c : ℚ) :
    monomial s c = C c * ∏ i, (X i : MvPolynomial σ ℚ) ^ s i := by
  rw [monomial_eq, Finsupp.prod_fintype]
  intro i
  exact pow_zero _

theorem prod_monomial {σ ι : Type*} (t : Finset ι) (e : ι → σ →₀ ℕ) (c : ι → ℚ) :
    ∏ i ∈ t, monomial (e i) (c i) = monomial (∑ i ∈ t, e i) (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih, monomial_mul]

theorem mono_xy {σ : Type*} (a b : σ) (p q : ℕ) (c : ℚ) :
    monomial (Finsupp.single a p + Finsupp.single b q) c
      = C c * (X a : MvPolynomial σ ℚ) ^ p * X b ^ q := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul, C_mul_monomial, mul_one,
    mul_one]

theorem sum_range_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ y ∈ Finset.range 2, f y = f 0 + f 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem pairExp_apply (m : ℕ) (a b : Fin m → ℕ) (j : Fin m) :
    (∑ i : Fin m, (Finsupp.single (Fin.castAdd m i) (a i) + Finsupp.single (Fin.natAdd m i) (b i))
        : Fin (m + m) →₀ ℕ) (Fin.castAdd m j) = a j ∧
    (∑ i : Fin m, (Finsupp.single (Fin.castAdd m i) (a i) + Finsupp.single (Fin.natAdd m i) (b i))
        : Fin (m + m) →₀ ℕ) (Fin.natAdd m j) = b j := by
  have hne := cast_ne_nat m
  have hne' : ∀ a b : Fin m, Fin.natAdd m b ≠ Fin.castAdd m a := fun a b h => hne a b h.symm
  have hc : ∀ i j : Fin m, Fin.castAdd m i = Fin.castAdd m j ↔ i = j := by
    intro i j
    constructor
    · intro h; exact Fin.ext (by have h5 := congrArg Fin.val h; simpa using h5)
    · rintro rfl; rfl
  have hn : ∀ i j : Fin m, Fin.natAdd m i = Fin.natAdd m j ↔ i = j := by
    intro i j
    constructor
    · intro h; exact Fin.ext (by have h5 := congrArg Fin.val h; simpa using h5)
    · rintro rfl; rfl
  constructor
  · simp only [Finsupp.finsetSum_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hc,
      hne', if_false, add_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [Finsupp.finsetSum_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hn,
      hne, if_false, zero_add, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem evP_prod_sum (m : ℕ) {κ : Type*} (T : Fin m → Finset κ) (a b : Fin m → κ → ℕ)
    (c : Fin m → κ → ℚ) :
    evP m (∏ i : Fin m, ∑ z ∈ T i,
        monomial (Finsupp.single (Fin.castAdd m i) (a i z)
          + Finsupp.single (Fin.natAdd m i) (b i z)) (c i z))
      = ∏ i : Fin m, ∑ z ∈ T i, c i z * (if b i z < a i z then 1 else 0) := by
  classical
  rw [Finset.prod_univ_sum, map_sum, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [prod_monomial]
  unfold evP
  rw [ev_monomial, Finset.prod_mul_distrib]
  congr 1
  unfold wPair
  have key : (∀ j, (∑ i : Fin m, (Finsupp.single (Fin.castAdd m i) (a i (z i))
        + Finsupp.single (Fin.natAdd m i) (b i (z i))) : Fin (m + m) →₀ ℕ) (Fin.natAdd m j)
      < (∑ i : Fin m, (Finsupp.single (Fin.castAdd m i) (a i (z i))
        + Finsupp.single (Fin.natAdd m i) (b i (z i))) : Fin (m + m) →₀ ℕ) (Fin.castAdd m j))
      ↔ ∀ i, b i (z i) < a i (z i) := by
    refine forall_congr' (fun j => ?_)
    rw [(pairExp_apply m (fun i => a i (z i)) (fun i => b i (z i)) j).1,
      (pairExp_apply m (fun i => a i (z i)) (fun i => b i (z i)) j).2]
  by_cases h : ∀ i, b i (z i) < a i (z i)
  · rw [if_pos (key.mpr h)]
    symm
    apply Finset.prod_eq_one
    intro i _
    rw [if_pos (h i)]
  · rw [if_neg (fun h' => h (key.mp h'))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem one_sub_pow_expand (m k : ℕ) (i : Fin m) :
    (1 - xv m i) ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1),
      C ((-1 : ℚ) ^ j * ((2 * k).choose j : ℚ)) * xv m i ^ j := by
  rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [neg_pow (xv m i) j, one_pow, mul_one]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

theorem pair_expand (m k : ℕ) (i : Fin m) :
    (xv m i - yv m i) * (-(yv m i * (1 - xv m i) ^ 2)) ^ k
      = ∑ z ∈ Finset.range (2 * k + 1) ×ˢ Finset.range 2,
          monomial (Finsupp.single (Fin.castAdd m i) (z.1 + 1 - z.2)
            + Finsupp.single (Fin.natAdd m i) (k + z.2))
            ((-1 : ℚ) ^ (k + z.1 + z.2) * ((2 * k).choose z.1 : ℚ)) := by
  rw [Finset.sum_product, neg_pow (yv m i * (1 - xv m i) ^ 2) k, mul_pow, ← pow_mul,
    one_sub_pow_expand, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [sum_range_two, add_zero, Nat.sub_zero, Nat.add_sub_cancel, mono_xy, map_mul,
    map_pow, map_neg, map_one, map_natCast, xv, yv]
  ring

theorem pair_num_aux (k j : ℕ) :
    (-1 : ℚ) ^ (k + j) * ((2 * k).choose j : ℚ) * (if k < j + 1 then 1 else 0)
      + (-1 : ℚ) ^ (k + j + 1) * ((2 * k).choose j : ℚ) * (if k + 1 < j then 1 else 0)
    = (if j = k then ((2 * k).choose k : ℚ) else 0)
      + (if j = k + 1 then -((2 * k).choose (k + 1) : ℚ) else 0) := by
  rcases lt_trichotomy j k with h | h | h
  · have h1 : ¬ (k < j + 1) := by omega
    have h2 : ¬ (k + 1 < j) := by omega
    have h3 : j ≠ k := by omega
    have h4 : j ≠ k + 1 := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    ring
  · subst h
    have h1 : j < j + 1 := by omega
    have h2 : ¬ (j + 1 < j) := by omega
    have h4 : j ≠ j + 1 := by omega
    have h5 : (-1 : ℚ) ^ (j + j) = 1 := Even.neg_one_pow ⟨j, rfl⟩
    rw [if_pos h1, if_neg h2, if_pos rfl, if_neg h4, h5]
    ring
  · by_cases h' : j = k + 1
    · subst h'
      have h1 : k < k + 1 + 1 := by omega
      have h2 : ¬ (k + 1 < k + 1) := by omega
      have h3 : k + 1 ≠ k := by omega
      have h5 : (-1 : ℚ) ^ (k + (k + 1)) = -1 := Odd.neg_one_pow ⟨k, by ring⟩
      rw [if_pos h1, if_neg h2, if_neg h3, if_pos rfl, h5]
      ring
    · have h1 : k < j + 1 := by omega
      have h2 : k + 1 < j := by omega
      have h3 : j ≠ k := by omega
      rw [if_pos h1, if_pos h2, if_neg h3, if_neg h']
      ring

theorem pair_num (k : ℕ) :
    ∑ z ∈ Finset.range (2 * k + 1) ×ˢ Finset.range 2,
      ((-1 : ℚ) ^ (k + z.1 + z.2) * ((2 * k).choose z.1 : ℚ))
        * (if k + z.2 < z.1 + 1 - z.2 then 1 else 0) = cat k := by
  have hfin : ∑ j ∈ Finset.range (2 * k + 1),
      ((if j = k then ((2 * k).choose k : ℚ) else 0)
        + (if j = k + 1 then -((2 * k).choose (k + 1) : ℚ) else 0)) = cat k := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    unfold cat
    have m1 : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have m2 : k + 1 ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
      rw [if_pos m1, if_pos m2]
      ring
  rw [Finset.sum_product]
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans hfin
  rw [sum_range_two]
  simp only [add_zero, Nat.sub_zero, Nat.add_sub_cancel]
  exact pair_num_aux k j

theorem tv_pow_mk (m k : ℕ) (i : Fin m) :
    Ideal.Quotient.mk (idl m) (tv m i ^ k)
      = Ideal.Quotient.mk (idl m) ((-(yv m i * (1 - xv m i) ^ 2)) ^ k) := by
  rw [map_pow, map_pow]
  congr 1
  simp only [tv, map_mul, map_sub, map_one, map_neg, map_pow]
  exact lin_identity _ _ (mk_xy m i)

theorem evP_mono (m : ℕ) (s : Fin m →₀ ℕ) :
    evP m ((∏ i, (xv m i - yv m i)) * ∏ i, tv m i ^ s i) = ∏ i, cat (s i) := by
  have h1 : Ideal.Quotient.mk (idl m) ((∏ i, (xv m i - yv m i)) * ∏ i, tv m i ^ s i)
      = Ideal.Quotient.mk (idl m) (∏ i : Fin m,
          ∑ z ∈ Finset.range (2 * s i + 1) ×ˢ Finset.range 2,
            monomial (Finsupp.single (Fin.castAdd m i) (z.1 + 1 - z.2)
              + Finsupp.single (Fin.natAdd m i) (s i + z.2))
              ((-1 : ℚ) ^ (s i + z.1 + z.2) * ((2 * s i).choose z.1 : ℚ))) := by
    rw [← Finset.prod_mul_distrib, map_prod, map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pair_expand, map_mul, map_mul, tv_pow_mk]
  rw [evP_congr m _ _ h1, evP_prod_sum]
  exact Finset.prod_congr rfl (fun i _ => pair_num (s i))

theorem evP_tv (m : ℕ) (F : MvPolynomial (Fin m) ℚ) :
    evP m ((∏ i, (xv m i - yv m i)) * aeval (tv m) F) = Lam (fun _ => cat) F := by
  have h := lin_ext ((evP m).comp ((LinearMap.mulLeft ℚ (∏ i, (xv m i - yv m i))).comp
      (aeval (tv m) : MvPolynomial (Fin m) ℚ →ₐ[ℚ] MvPolynomial (Fin (m + m)) ℚ).toLinearMap))
    (Lam (fun _ => cat)) (fun s => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
      rw [Lam_monomial, one_mul, monomial_eq_prod]
      simp only [C_1, one_mul, map_prod, map_pow, aeval_X]
      exact evP_mono m s) F
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply] at h
  exact h

theorem evP_of_mk (m : ℕ) (P : MvPolynomial (Fin (m + m)) ℚ) (F : MvPolynomial (Fin m) ℚ)
    (h : Ideal.Quotient.mk (idl m) P
      = Ideal.Quotient.mk (idl m) ((∏ i, (xv m i - yv m i)) * aeval (tv m) F)) :
    evP m P = Lam (fun _ => cat) F := by
  rw [evP_congr m _ _ h, evP_tv]

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

noncomputable def setLast (N : ℕ) : MvPolynomial (Fin (N + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin N) ℚ :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin N) ℚ) (fun i : Fin N => X i) 1)

theorem setLast_castSucc (N : ℕ) (i : Fin N) : setLast N (X (Fin.castSucc i)) = X i := by
  unfold setLast
  rw [aeval_X, Fin.snoc_castSucc]

theorem setLast_last (N : ℕ) : setLast N (X (Fin.last N)) = 1 := by
  unfold setLast
  rw [aeval_X, Fin.snoc_last]

noncomputable def Aw (m : ℕ) : MvPolynomial (Fin m) ℚ :=
  ∏ i : Fin m, ((X i : MvPolynomial (Fin m) ℚ) * (X i - 4))

noncomputable def Xall (m : ℕ) : MvPolynomial (Fin m) ℚ :=
  ∏ i : Fin m, (X i : MvPolynomial (Fin m) ℚ)

noncomputable def evO (m : ℕ) : MvPolynomial (Fin (m + m + 1)) ℚ →ₗ[ℚ] ℚ :=
  ev (wPair (fun i : Fin m => Fin.castSucc (Fin.castAdd m i))
    (fun i : Fin m => Fin.castSucc (Fin.natAdd m i)))

theorem setLast_monomial (N : ℕ) (s : Fin (N + 1) →₀ ℕ) :
    setLast N (monomial s 1)
      = monomial (s.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn) 1 := by
  rw [monomial_eq_prod, monomial_eq_prod, map_mul, map_prod, Fin.prod_univ_castSucc]
  simp only [map_pow, setLast_castSucc, setLast_last, one_pow, mul_one,
    Finsupp.comapDomain_apply, C_1, map_one]

theorem wPair_congr {n n' m : ℕ} (p q : Fin m → Fin n) (s : Fin n →₀ ℕ)
    (p' q' : Fin m → Fin n') (s' : Fin n' →₀ ℕ)
    (h : ∀ i, s (q i) = s' (q' i) ∧ s (p i) = s' (p' i)) : wPair p q s = wPair p' q' s' := by
  unfold wPair
  have key : (∀ i, s (q i) < s (p i)) ↔ (∀ i, s' (q' i) < s' (p' i)) :=
    forall_congr' (fun i => by rw [(h i).1, (h i).2])
  by_cases hc : ∀ i, s (q i) < s (p i)
  · rw [if_pos hc, if_pos (key.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (key.mpr h'))]

theorem evO_eq (m : ℕ) (P : MvPolynomial (Fin (m + m + 1)) ℚ) :
    evO m P = evP m (setLast (m + m) P) := by
  have h := lin_ext (evO m) ((evP m).comp (setLast (m + m)).toLinearMap) (fun s => by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [setLast_monomial]
    unfold evO evP
    rw [ev_monomial, ev_monomial]
    rw [wPair_congr _ _ s (Fin.castAdd m) (Fin.natAdd m)
      (s.comapDomain Fin.castSucc (Fin.castSucc_injective (m + m)).injOn) (fun i =>
      ⟨by rw [Finsupp.comapDomain_apply], by rw [Finsupp.comapDomain_apply]⟩)]) P
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  exact h

theorem setLast_Dq (N : ℕ) : setLast N (Dq (N + 1)) = Dq N * ∏ i : Fin N, (X i - 1) := by
  unfold Dq
  rw [prod_Ioi_castSucc (fun a b => (X a - X b : MvPolynomial (Fin (N + 1)) ℚ))]
  simp only [map_mul, map_prod, map_sub, setLast_castSucc, setLast_last]

theorem prod_X_sub_one (m : ℕ) :
    ∏ i : Fin (m + m), ((X i : MvPolynomial (Fin (m + m)) ℚ) - 1)
      = aeval (tv m) (Xall m) := by
  unfold Xall
  rw [Fin.prod_univ_add, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [aeval_X]
  simp only [tv, xv, yv]
  ring

theorem E1 (m : ℕ) : evP m (Dq (m + m)) = Lam (fun _ => cat) (Dm m) :=
  evP_of_mk m _ _ (mk_Dq m)

theorem mk_delta_sq (m : ℕ) :
    Ideal.Quotient.mk (idl m) (∏ i : Fin m, (xv m i - yv m i)) ^ 2
      = Ideal.Quotient.mk (idl m) (aeval (tv m) (Aw m)) := by
  unfold Aw
  rw [← map_pow, ← Finset.prod_pow]
  simp only [map_prod, map_mul, map_sub, aeval_X, map_pow, map_ofNat, tv, map_one]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact sq_identity _ _ (mk_xy m i)

theorem mk_Dq3 (m : ℕ) :
    Ideal.Quotient.mk (idl m) (Dq (m + m) ^ 3)
      = Ideal.Quotient.mk (idl m) ((∏ i : Fin m, (xv m i - yv m i)) *
          aeval (tv m) (Aw m * Dm m ^ 3)) := by
  calc Ideal.Quotient.mk (idl m) (Dq (m + m) ^ 3)
      = (Ideal.Quotient.mk (idl m) (∏ i : Fin m, (xv m i - yv m i))
          * Ideal.Quotient.mk (idl m) (aeval (tv m) (Dm m))) ^ 3 := by
        rw [map_pow, mk_Dq, map_mul]
    _ = Ideal.Quotient.mk (idl m) (∏ i : Fin m, (xv m i - yv m i)) *
          (Ideal.Quotient.mk (idl m) (∏ i : Fin m, (xv m i - yv m i)) ^ 2
            * Ideal.Quotient.mk (idl m) (aeval (tv m) (Dm m)) ^ 3) := by ring
    _ = Ideal.Quotient.mk (idl m) (∏ i : Fin m, (xv m i - yv m i)) *
          (Ideal.Quotient.mk (idl m) (aeval (tv m) (Aw m))
            * Ideal.Quotient.mk (idl m) (aeval (tv m) (Dm m)) ^ 3) := by rw [mk_delta_sq]
    _ = _ := by simp only [map_mul, map_pow]

theorem E3 (m : ℕ) : evP m (Dq (m + m) ^ 3)
    = Lam (fun _ => cat) (Aw m * Dm m ^ 3) :=
  evP_of_mk m _ _ (mk_Dq3 m)

theorem O1 (m : ℕ) : evO m (Dq (m + m + 1)) = Lam (fun _ => cat) (Dm m * Xall m) := by
  rw [evO_eq, setLast_Dq, prod_X_sub_one]
  apply evP_of_mk
  rw [map_mul, mk_Dq]
  simp only [map_mul]
  ring

theorem O3 (m : ℕ) : evO m (Dq (m + m + 1) ^ 3)
    = Lam (fun _ => cat)
        (Aw m * Dm m ^ 3 * Xall m ^ 3) := by
  rw [evO_eq, map_pow, setLast_Dq, prod_X_sub_one]
  apply evP_of_mk
  rw [mul_pow, map_mul, mk_Dq3]
  simp only [map_mul, map_pow]
  ring

/-- Part II, even case. -/
theorem even_reduction (m : ℕ) :
    Lam (fun _ => cat) (Aw m * Dm m ^ 3)
      = Lam (fun _ => cat) (Dm m)
        * ((OMA.S_oeis_a072888.schurCoefficientSum (m + m) : ℤ) : ℚ) := by
  rw [← E3, ← E1]
  exact schur_pair (m + m) m _ _

/-- Part II, odd case. -/
theorem odd_reduction (m : ℕ) :
    Lam (fun _ => cat) (Aw m * Dm m ^ 3 * Xall m ^ 3)
      = Lam (fun _ => cat) (Dm m * Xall m)
        * ((OMA.S_oeis_a072888.schurCoefficientSum (m + m + 1) : ℤ) : ℚ) := by
  rw [← O3, ← O1]
  exact schur_pair (m + m + 1) m _ _

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

noncomputable def mom (c α β : ℚ) (k : ℕ) : ℚ :=
  c ^ k * ∏ i ∈ Finset.range k, ((α + i) / (α + β + i))

theorem mom_zero (c α β : ℚ) : mom c α β 0 = 1 := by simp [mom]

theorem mom_succ (c α β : ℚ) (k : ℕ) :
    mom c α β (k + 1) = mom c α β k * (c * ((α + k) / (α + β + k))) := by
  unfold mom
  rw [Finset.prod_range_succ, pow_succ]
  ring

theorem mom_pearson (c α β : ℚ) (hαβ : 0 < α + β) (k : ℕ) :
    (α + β + k) * mom c α β (k + 1) = c * (α + k) * mom c α β k := by
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have h : α + β + (k : ℚ) ≠ 0 := by linarith
  have h2 : (α + β + (k : ℚ)) * (α + β + (k : ℚ))⁻¹ = 1 := mul_inv_cancel₀ h
  rw [mom_succ, div_eq_mul_inv]
  linear_combination (mom c α β k * c * (α + k)) * h2

theorem mom_beta (c α β : ℚ) (hαβ : 0 < α + β) (k : ℕ) :
    mom c α (β + 1) k * (α + β + k) = mom c α β k * (α + β) := by
  induction k with
  | zero => simp [mom]
  | succ k ih =>
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have h1 : α + (β + 1) + (k : ℚ) ≠ 0 := by linarith
    have h2 : α + β + (k : ℚ) ≠ 0 := by linarith
    have e1 : (α + (β + 1) + (k : ℚ)) * (α + (β + 1) + (k : ℚ))⁻¹ = 1 := mul_inv_cancel₀ h1
    have e2 : (α + β + (k : ℚ)) * (α + β + (k : ℚ))⁻¹ = 1 := mul_inv_cancel₀ h2
    rw [mom_succ, mom_succ, div_eq_mul_inv, div_eq_mul_inv]
    push_cast
    linear_combination (mom c α (β + 1) k * c * (α + k)) * e1
      - (mom c α (β + 1) k * c * (α + k)) * e2
      + (c * (α + k) * (α + β + (k : ℚ))⁻¹) * ih

theorem mom_one (c α : ℚ) (hα : 0 < α) (k : ℕ) :
    mom c α 1 k * (α + k) = c ^ k * α := by
  induction k with
  | zero => simp [mom]
  | succ k ih =>
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have h1 : α + 1 + (k : ℚ) ≠ 0 := by linarith
    have e1 : (α + 1 + (k : ℚ)) * (α + 1 + (k : ℚ))⁻¹ = 1 := mul_inv_cancel₀ h1
    rw [mom_succ, div_eq_mul_inv]
    push_cast
    linear_combination (mom c α 1 k * c * (α + k)) * e1 + c * ih

theorem Lam_C_mul {σ : Type*} [Fintype σ] (μ : σ → ℕ → ℚ) (a : ℚ) (P : MvPolynomial σ ℚ) :
    Lam μ (C a * P) = a * Lam μ P := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem Lam_sym {m : ℕ} (ν : ℕ → ℚ) (τ : Equiv.Perm (Fin m)) (P : MvPolynomial (Fin m) ℚ) :
    Lam (fun _ => ν) (rename τ P) = Lam (fun _ => ν) P := by
  unfold Lam
  rw [ev_rename]
  refine ev_congr_weight _ _ (fun s => ?_) P
  simp only [Finsupp.mapDomain_equiv_apply]
  exact Equiv.prod_comp τ.symm (fun i => ν (s i))

theorem prod_split_a {m : ℕ} (μ : Fin m → ℕ → ℚ) (a : Fin m) (s : Fin m →₀ ℕ) :
    ∏ i, μ i (s i) = μ a (s a) * ∏ i ∈ Finset.univ.erase a, μ i (s i) :=
  (Finset.mul_prod_erase Finset.univ (fun i => μ i (s i)) (Finset.mem_univ a)).symm

theorem prod_shift_a {m : ℕ} (μ : Fin m → ℕ → ℚ) (a : Fin m) (s : Fin m →₀ ℕ) :
    ∏ i, μ i ((Finsupp.single a 1 + s : Fin m →₀ ℕ) i)
      = μ a (s a + 1) * ∏ i ∈ Finset.univ.erase a, μ i (s i) := by
  rw [prod_split_a μ a (Finsupp.single a 1 + s)]
  congr 1
  · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, add_comm]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hne : ¬ a = i := fun h => Finset.ne_of_mem_erase hi h.symm
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, if_neg hne, zero_add]

theorem prod_update_a {m : ℕ} (μ : Fin m → ℕ → ℚ) (a : Fin m) (ν : ℕ → ℚ) (s : Fin m →₀ ℕ) :
    ∏ i, (Function.update μ a ν i) (s i) = ν (s a) * ∏ i ∈ Finset.univ.erase a, μ i (s i) := by
  rw [prod_split_a (Function.update μ a ν) a s, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

theorem X_mul_monomial {m : ℕ} (a : Fin m) (s : Fin m →₀ ℕ) (c : ℚ) :
    (X a : MvPolynomial (Fin m) ℚ) * monomial s c = monomial (Finsupp.single a 1 + s) c := by
  show monomial (Finsupp.single a 1) (1 : ℚ) * monomial s c = _
  rw [monomial_mul, one_mul]

theorem X_mul_pderiv_monomial {m : ℕ} (a : Fin m) (s : Fin m →₀ ℕ) (c : ℚ) :
    (X a : MvPolynomial (Fin m) ℚ) * pderiv a (monomial s c) = monomial s (c * (s a : ℚ)) := by
  rw [pderiv_monomial]
  by_cases h : s a = 0
  · rw [h]
    simp
  · have hs : Finsupp.single a 1 + (s - Finsupp.single a 1) = s := by
      ext i
      by_cases hi : a = i
      · subst hi
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg hi]
        omega
    rw [X_mul_monomial, hs]

theorem Lam_X_mul {m : ℕ} (μ : Fin m → ℕ → ℚ) (a : Fin m) (P : MvPolynomial (Fin m) ℚ) :
    Lam μ (X a * P) = Lam (Function.update μ a (fun k => μ a (k + 1))) P := by
  refine MvPolynomial.induction_on' P (fun s c => ?_) (fun p q hp hq => ?_)
  · rw [X_mul_monomial, Lam_monomial, Lam_monomial, prod_shift_a, prod_update_a]
  · rw [mul_add, map_add, map_add, hp, hq]

theorem Lam_u_mul {m : ℕ} (c : ℚ) (μ : Fin m → ℕ → ℚ) (a : Fin m) (P : MvPolynomial (Fin m) ℚ) :
    Lam μ ((C c - X a) * P)
      = Lam (Function.update μ a (fun k => c * μ a k - μ a (k + 1))) P := by
  refine MvPolynomial.induction_on' P (fun s c' => ?_) (fun p q hp hq => ?_)
  · rw [sub_mul, C_mul_monomial, X_mul_monomial, map_sub, Lam_monomial, Lam_monomial,
      Lam_monomial, prod_shift_a, prod_update_a, prod_split_a μ a s]
    ring
  · rw [mul_add, map_add, map_add, hp, hq]

theorem pearson {m : ℕ} (c α β : ℚ) (ν : ℕ → ℚ)
    (hν : ∀ k : ℕ, (α + β + k) * ν (k + 1) = c * (α + k) * ν k) (a : Fin m)
    (P : MvPolynomial (Fin m) ℚ) :
    Lam (fun _ => ν) ((C c - X a) * (X a * pderiv a P)) + c * α * Lam (fun _ => ν) P
      - (α + β) * Lam (fun _ => ν) (X a * P) = 0 := by
  refine MvPolynomial.induction_on' P (fun s c' => ?_) (fun p q hp hq => ?_)
  · rw [X_mul_pderiv_monomial, X_mul_monomial, sub_mul, C_mul_monomial, X_mul_monomial, map_sub]
    simp only [Lam_monomial]
    rw [prod_shift_a (fun _ => ν) a s, prod_split_a (fun _ => ν) a s]
    linear_combination (-(c' * ∏ i ∈ Finset.univ.erase a, ν (s i))) * hν (s a)
  · simp only [map_add, mul_add]
    linarith

noncomputable def uu (m : ℕ) (c : ℚ) (i : Fin m) : MvPolynomial (Fin m) ℚ := C c - X i

theorem rename_uu (m : ℕ) (c : ℚ) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    rename τ (uu m c i) = uu m c (τ i) := by
  unfold uu
  rw [map_sub, rename_C, rename_X]

theorem rename_prod_uu (m : ℕ) (c : ℚ) (τ : Equiv.Perm (Fin m)) (S : Finset (Fin m))
    (h : ∀ i ∈ S, τ i = i) :
    rename τ (∏ i ∈ S, uu m c i) = ∏ i ∈ S, uu m c i := by
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i hi => by rw [rename_uu, h i hi])

theorem pderiv_prod_uu (m : ℕ) (c : ℚ) (a : Fin m) (S : Finset (Fin m)) (ha : a ∉ S) :
    pderiv a (∏ i ∈ S, uu m c i) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b S hb ih =>
    have hab : b ≠ a := fun h => ha (by rw [← h]; exact Finset.mem_insert_self b S)
    have haS : a ∉ S := fun h => ha (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hb, Derivation.leibniz, ih haS, smul_zero, zero_add]
    unfold uu
    rw [map_sub, pderiv_C, pderiv_X_of_ne hab, sub_zero, smul_zero]

theorem aomoto_in {m : ℕ} (c γ : ℚ) (ν : ℕ → ℚ) (a b : Fin m)
    (W U' G : MvPolynomial (Fin m) ℚ)
    (hU' : rename (Equiv.swap a b) U' = U')
    (hG2 : (X a - X b) * G = C (2 * γ) * W)
    (hG3 : rename (Equiv.swap a b) G = -G) :
    Lam (fun _ => ν) ((C c - X a) * (X a * ((uu m c b * U') * G)))
      = γ * Lam (fun _ => ν) (uu m c a * (uu m c b * U') * W) := by
  have hsw := Lam_sym ν (Equiv.swap a b) ((C c - X a) * (X a * ((uu m c b * U') * G)))
  have hren : rename (Equiv.swap a b) ((C c - X a) * (X a * ((uu m c b * U') * G)))
      = (C c - X b) * (X b * ((uu m c a * U') * (-G))) := by
    simp only [map_mul, map_sub, rename_C, rename_X, rename_uu, Equiv.swap_apply_left,
      Equiv.swap_apply_right, hU', hG3]
  have key : (C c - X a) * (X a * ((uu m c b * U') * G))
      + rename (Equiv.swap a b) ((C c - X a) * (X a * ((uu m c b * U') * G)))
      = C (2 * γ) * (uu m c a * (uu m c b * U') * W) := by
    rw [hren]
    unfold uu
    linear_combination ((C c - X a) * (C c - X b) * U') * hG2
  have h2 := congrArg (Lam (fun _ : Fin m => ν)) key
  rw [map_add, Lam_C_mul, hsw] at h2
  linarith

theorem aomoto_out {m : ℕ} (c γ : ℚ) (ν : ℕ → ℚ) (a b : Fin m)
    (W U G : MvPolynomial (Fin m) ℚ)
    (hW : rename (Equiv.swap a b) W = W)
    (hU : rename (Equiv.swap a b) U = U)
    (hG2 : (X a - X b) * G = C (2 * γ) * W)
    (hG3 : rename (Equiv.swap a b) G = -G) :
    Lam (fun _ => ν) ((C c - X a) * (X a * (U * G)))
      = γ * (2 * Lam (fun _ => ν) (uu m c a * U * W) - c * Lam (fun _ => ν) (U * W)) := by
  have hsw := Lam_sym ν (Equiv.swap a b) ((C c - X a) * (X a * (U * G)))
  have hren : rename (Equiv.swap a b) ((C c - X a) * (X a * (U * G)))
      = (C c - X b) * (X b * (U * (-G))) := by
    simp only [map_mul, map_sub, rename_C, rename_X, Equiv.swap_apply_left, hU, hG3]
  have key : (C c - X a) * (X a * (U * G))
      + rename (Equiv.swap a b) ((C c - X a) * (X a * (U * G)))
      = C (2 * γ) * (uu m c a * U * W) + C (2 * γ) * (uu m c b * U * W)
        - C (2 * γ) * (C c * (U * W)) := by
    rw [hren]
    unfold uu
    linear_combination ((C c - X a + (C c - X b) - C c) * U) * hG2
  have hsym : Lam (fun _ : Fin m => ν) (uu m c b * U * W)
      = Lam (fun _ : Fin m => ν) (uu m c a * U * W) := by
    have h3 := Lam_sym ν (Equiv.swap a b) (uu m c a * U * W)
    simp only [map_mul, rename_uu, Equiv.swap_apply_left, hU, hW] at h3
    exact h3
  have h2 := congrArg (Lam (fun _ : Fin m => ν)) key
  rw [map_add, map_sub, map_add, Lam_C_mul, Lam_C_mul, Lam_C_mul, Lam_C_mul, hsw, hsym] at h2
  linarith

theorem aomoto_gen {m : ℕ} (c α β γ : ℚ) (ν : ℕ → ℚ)
    (hν : ∀ k : ℕ, (α + β + k) * ν (k + 1) = c * (α + k) * ν k)
    (W : MvPolynomial (Fin m) ℚ) (G : Fin m → Fin m → MvPolynomial (Fin m) ℚ)
    (hW : ∀ τ : Equiv.Perm (Fin m), rename τ W = W)
    (hG1 : ∀ a, pderiv a W = ∑ b ∈ Finset.univ.erase a, G a b)
    (hG2 : ∀ a b, a ≠ b → (X a - X b) * G a b = C (2 * γ) * W)
    (S : Finset (Fin m)) (a : Fin m) (ha : a ∉ S) :
    Lam (fun _ => ν) ((∏ i ∈ insert a S, uu m c i) * W)
        * (α + β + γ * S.card + 2 * γ * (Finset.univ \ insert a S).card)
      = c * (β + γ * (Finset.univ \ insert a S).card)
        * Lam (fun _ => ν) ((∏ i ∈ S, uu m c i) * W) := by
  classical
  have hG3 : ∀ b, a ≠ b → rename (Equiv.swap a b) (G a b) = -G a b := by
    intro b hab
    have h1 := congrArg (rename (Equiv.swap a b)) (hG2 a b hab)
    rw [map_mul, map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
      map_mul, rename_C, hW] at h1
    have h2 := hG2 a b hab
    have h3 : (X a - X b : MvPolynomial (Fin m) ℚ)
        * (rename (Equiv.swap a b) (G a b) + G a b) = 0 := by
      linear_combination h2 - h1
    have h4 : (X a - X b : MvPolynomial (Fin m) ℚ) ≠ 0 :=
      sub_ne_zero.mpr (fun h => hab (X_injective h))
    have h5 := (mul_eq_zero.mp h3).resolve_left h4
    linear_combination h5
  have hdU : pderiv a (∏ i ∈ S, uu m c i) = 0 := pderiv_prod_uu m c a S ha
  have hd : pderiv a ((∏ i ∈ S, uu m c i) * W)
      = (∏ i ∈ S, uu m c i) * ∑ b ∈ Finset.univ.erase a, G a b := by
    rw [Derivation.leibniz, hdU, smul_zero, add_zero, smul_eq_mul, hG1]
  have hP := pearson c α β ν hν a ((∏ i ∈ S, uu m c i) * W)
  have hXa : (X a : MvPolynomial (Fin m) ℚ) * ((∏ i ∈ S, uu m c i) * W)
      = C c * ((∏ i ∈ S, uu m c i) * W) - uu m c a * (∏ i ∈ S, uu m c i) * W := by
    unfold uu
    ring
  have hins : (∏ i ∈ insert a S, uu m c i) * W = uu m c a * (∏ i ∈ S, uu m c i) * W := by
    rw [Finset.prod_insert ha]
  have h_in : ∀ b ∈ S, Lam (fun _ : Fin m => ν)
      ((C c - X a) * (X a * ((∏ i ∈ S, uu m c i) * G a b)))
      = γ * Lam (fun _ : Fin m => ν) (uu m c a * (∏ i ∈ S, uu m c i) * W) := by
    intro b hb
    have hab : a ≠ b := fun h => ha (by rw [h]; exact hb)
    have hUb : uu m c b * ∏ i ∈ S.erase b, uu m c i = ∏ i ∈ S, uu m c i :=
      Finset.mul_prod_erase S _ hb
    have hfix : ∀ i ∈ S.erase b, (Equiv.swap a b) i = i := by
      intro i hi
      have h1 : i ≠ b := Finset.ne_of_mem_erase hi
      have h2 : i ≠ a := fun h => ha (by rw [← h]; exact Finset.mem_of_mem_erase hi)
      exact Equiv.swap_apply_of_ne_of_ne h2 h1
    rw [← hUb]
    exact aomoto_in c γ ν a b W _ (G a b) (rename_prod_uu m c _ _ hfix) (hG2 a b hab) (hG3 b hab)
  have h_out : ∀ b ∈ Finset.univ \ insert a S, Lam (fun _ : Fin m => ν)
      ((C c - X a) * (X a * ((∏ i ∈ S, uu m c i) * G a b)))
      = γ * (2 * Lam (fun _ : Fin m => ν) (uu m c a * (∏ i ∈ S, uu m c i) * W)
          - c * Lam (fun _ : Fin m => ν) ((∏ i ∈ S, uu m c i) * W)) := by
    intro b hb
    have hb' := (Finset.mem_sdiff.mp hb).2
    have hab : a ≠ b := fun h => hb' (by rw [h]; exact Finset.mem_insert_self b S)
    have hbS : b ∉ S := fun h => hb' (Finset.mem_insert_of_mem h)
    have hfix : ∀ i ∈ S, (Equiv.swap a b) i = i := by
      intro i hi
      have h1 : i ≠ b := fun h => hbS (by rw [← h]; exact hi)
      have h2 : i ≠ a := fun h => ha (by rw [← h]; exact hi)
      exact Equiv.swap_apply_of_ne_of_ne h2 h1
    exact aomoto_out c γ ν a b W _ (G a b) (hW _) (rename_prod_uu m c _ _ hfix)
      (hG2 a b hab) (hG3 b hab)
  have hterm : Lam (fun _ : Fin m => ν)
      ((C c - X a) * (X a * pderiv a ((∏ i ∈ S, uu m c i) * W)))
      = ∑ b ∈ Finset.univ.erase a, Lam (fun _ : Fin m => ν)
          ((C c - X a) * (X a * ((∏ i ∈ S, uu m c i) * G a b))) := by
    rw [hd, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
  have hunion : Finset.univ.erase a = S ∪ (Finset.univ \ insert a S) := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
      true_and, Finset.mem_insert, not_or]
    constructor
    · intro h
      by_cases hb : b ∈ S
      · exact Or.inl hb
      · exact Or.inr ⟨h, hb⟩
    · rintro (hb | ⟨h, _⟩)
      · exact fun h => ha (by rw [← h]; exact hb)
      · exact h
  have hdisj : Disjoint S (Finset.univ \ insert a S) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    exact (Finset.mem_sdiff.mp hb').2 (Finset.mem_insert_of_mem hb)
  have hX2 : Lam (fun _ : Fin m => ν) (X a * ((∏ i ∈ S, uu m c i) * W))
      = c * Lam (fun _ : Fin m => ν) ((∏ i ∈ S, uu m c i) * W)
        - Lam (fun _ : Fin m => ν) (uu m c a * (∏ i ∈ S, uu m c i) * W) := by
    rw [hXa, map_sub, Lam_C_mul]
  rw [hterm, hunion, Finset.sum_union hdisj, Finset.sum_congr rfl h_in,
    Finset.sum_congr rfl h_out, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hX2] at hP
  rw [hins]
  linear_combination hP

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

theorem rename_Dm (m : ℕ) (τ : Equiv.Perm (Fin m)) : rename τ (Dm m) = Dm m := by
  unfold Dm
  simp only [map_prod]
  have h : ∀ i j : Fin m,
      rename τ (if i = j then (1 : MvPolynomial (Fin m) ℚ) else (X i - X j))
      = (if τ i = τ j then (1 : MvPolynomial (Fin m) ℚ) else (X (τ i) - X (τ j))) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg (fun h' => hij (τ.injective h')), map_sub, rename_X, rename_X]
  simp only [h]
  rw [← Equiv.prod_comp τ
    (fun i => ∏ j, if i = j then (1 : MvPolynomial (Fin m) ℚ) else (X i - X j))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact Equiv.prod_comp τ
    (fun j => if τ i = j then (1 : MvPolynomial (Fin m) ℚ) else (X (τ i) - X j))

theorem rename_Dm_pow (m g : ℕ) (τ : Equiv.Perm (Fin m)) : rename τ (Dm m ^ g) = Dm m ^ g := by
  rw [map_pow, rename_Dm]

theorem pderiv_prod {σ ι : Type*} [DecidableEq ι] (a : σ) (s : Finset ι)
    (F : ι → MvPolynomial σ ℚ) :
    pderiv a (∏ p ∈ s, F p) = ∑ p ∈ s, pderiv a (F p) * ∏ q ∈ s.erase p, F q := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Derivation.leibniz, ih, Finset.sum_insert hx,
      Finset.erase_insert hx, smul_eq_mul, smul_eq_mul, Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun p hp => ?_)
      have hxp : x ≠ p := fun h => hx (by rw [h]; exact hp)
      rw [Finset.erase_insert_of_ne hxp,
        Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      ring

noncomputable def Fp (m g : ℕ) (p : Fin m × Fin m) : MvPolynomial (Fin m) ℚ :=
  if p.1 = p.2 then 1 else (X p.1 - X p.2) ^ g

theorem Dm_pow_eq (m g : ℕ) : Dm m ^ g = ∏ p : Fin m × Fin m, Fp m g p := by
  unfold Dm Fp
  rw [← Finset.univ_product_univ, Finset.prod_product, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  dsimp only
  split_ifs <;> simp

noncomputable def Tt (m g : ℕ) (a : Fin m) (p : Fin m × Fin m) : MvPolynomial (Fin m) ℚ :=
  pderiv a (Fp m g p) * ∏ q ∈ (Finset.univ : Finset (Fin m × Fin m)).erase p, Fp m g q

noncomputable def Gg (m g : ℕ) (a b : Fin m) : MvPolynomial (Fin m) ℚ :=
  Tt m g a (a, b) + Tt m g a (b, a)

theorem pderiv_Fp_zero (m g : ℕ) (a i j : Fin m) (h : i = j ∨ (i ≠ a ∧ j ≠ a)) :
    pderiv a (Fp m g (i, j)) = 0 := by
  unfold Fp
  dsimp only
  split_ifs with h1
  · exact pderiv_one
  · rcases h with h | ⟨hi, hj⟩
    · exact absurd h h1
    · rw [Derivation.leibniz_pow, map_sub, pderiv_X_of_ne hi, pderiv_X_of_ne hj, sub_zero,
        smul_zero, smul_zero]

theorem sum_pairs_through {m : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin m)
    (T : Fin m × Fin m → M)
    (h0 : ∀ i j, i ≠ a → j ≠ a → T (i, j) = 0) (h1 : T (a, a) = 0) :
    ∑ p : Fin m × Fin m, T p = ∑ b ∈ Finset.univ.erase a, (T (a, b) + T (b, a)) := by
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_add_distrib,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), h1, zero_add]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
      Finset.sum_eq_zero (fun j hj => h0 i j (Finset.ne_of_mem_erase hi)
        (Finset.ne_of_mem_erase hj)), add_zero]

theorem pderiv_Dm_pow (m g : ℕ) (a : Fin m) :
    pderiv a (Dm m ^ g) = ∑ b ∈ Finset.univ.erase a, Gg m g a b := by
  classical
  rw [Dm_pow_eq, pderiv_prod]
  exact sum_pairs_through a (Tt m g a)
    (fun i j hi hj => by unfold Tt; rw [pderiv_Fp_zero m g a i j (Or.inr ⟨hi, hj⟩), zero_mul])
    (by unfold Tt; rw [pderiv_Fp_zero m g a a a (Or.inl rfl), zero_mul])

theorem pderiv_pow_lin {σ : Type*} (a : σ) (q : MvPolynomial σ ℚ) (g : ℕ) :
    q * pderiv a (q ^ g) = C (g : ℚ) * q ^ g * pderiv a q := by
  rw [Derivation.leibniz_pow]
  cases g with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_natCast]
    ring

theorem Gg_mul (m g : ℕ) (a b : Fin m) (hab : a ≠ b) :
    (X a - X b) * Gg m g a b = C (2 * (g : ℚ)) * Dm m ^ g := by
  classical
  have hprod : ∀ p : Fin m × Fin m,
      Fp m g p * ∏ q ∈ (Finset.univ : Finset (Fin m × Fin m)).erase p, Fp m g q = Dm m ^ g := by
    intro p
    rw [Dm_pow_eq]
    exact Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)
  have h1 : (X a - X b : MvPolynomial (Fin m) ℚ) * pderiv a (Fp m g (a, b))
      = C (g : ℚ) * Fp m g (a, b) := by
    have hF : Fp m g (a, b) = (X a - X b) ^ g := by
      unfold Fp
      exact if_neg hab
    rw [hF, pderiv_pow_lin, map_sub, pderiv_X_self, pderiv_X_of_ne hab.symm, sub_zero, mul_one]
  have h2 : (X a - X b : MvPolynomial (Fin m) ℚ) * pderiv a (Fp m g (b, a))
      = C (g : ℚ) * Fp m g (b, a) := by
    have hF : Fp m g (b, a) = (X b - X a) ^ g := by
      unfold Fp
      exact if_neg hab.symm
    have h3 := pderiv_pow_lin a (X b - X a : MvPolynomial (Fin m) ℚ) g
    rw [map_sub, pderiv_X_self, pderiv_X_of_ne hab.symm, zero_sub] at h3
    rw [hF]
    linear_combination (-1 : MvPolynomial (Fin m) ℚ) * h3
  have hC : (C (2 * (g : ℚ)) : MvPolynomial (Fin m) ℚ) = 2 * C (g : ℚ) := by
    rw [map_mul, map_ofNat]
  have e1 := hprod (a, b)
  have e2 := hprod (b, a)
  rw [hC]
  unfold Gg Tt
  linear_combination
    (∏ q ∈ (Finset.univ : Finset (Fin m × Fin m)).erase (a, b), Fp m g q) * h1
    + (∏ q ∈ (Finset.univ : Finset (Fin m × Fin m)).erase (b, a), Fp m g q) * h2
    + C (g : ℚ) * e1 + C (g : ℚ) * e2

theorem aomoto_Dm (m g : ℕ) (c α β : ℚ) (hαβ : 0 < α + β) (S : Finset (Fin m)) (a : Fin m)
    (ha : a ∉ S) :
    Lam (fun _ => mom c α β) ((∏ i ∈ insert a S, uu m c i) * Dm m ^ g)
        * (α + β + g * S.card + 2 * g * (Finset.univ \ insert a S).card)
      = c * (β + g * (Finset.univ \ insert a S).card)
        * Lam (fun _ => mom c α β) ((∏ i ∈ S, uu m c i) * Dm m ^ g) :=
  aomoto_gen c α β g (mom c α β) (mom_pearson c α β hαβ) (Dm m ^ g) (Gg m g)
    (fun τ => rename_Dm_pow m g τ) (fun a => pderiv_Dm_pow m g a)
    (fun a b hab => Gg_mul m g a b hab) S a ha

theorem aomoto_chain (m g : ℕ) (c α β : ℚ) (hαβ : 0 < α + β) (S : Finset (Fin m)) :
    Lam (fun _ => mom c α β) ((∏ i ∈ S, uu m c i) * Dm m ^ g)
        * ∏ k ∈ Finset.range S.card, (α + β + g * k + 2 * g * ((m : ℚ) - 1 - k))
      = Lam (fun _ => mom c α β) (Dm m ^ g)
        * ∏ k ∈ Finset.range S.card, (c * (β + g * ((m : ℚ) - 1 - k))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hcard : ((Finset.univ \ insert a S).card : ℚ) = (m : ℚ) - 1 - S.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert a S))
      rw [Finset.card_insert_of_notMem ha, Finset.card_univ, Fintype.card_fin] at h1
      have h2 : (((Finset.univ \ insert a S).card + (S.card + 1) : ℕ) : ℚ) = (m : ℚ) := by
        rw [h1]
      push_cast at h2
      linarith
    have hA := aomoto_Dm m g c α β hαβ S a ha
    rw [hcard] at hA
    rw [Finset.card_insert_of_notMem ha, Finset.prod_range_succ, Finset.prod_range_succ]
    linear_combination
      (∏ k ∈ Finset.range S.card, (α + β + g * k + 2 * g * ((m : ℚ) - 1 - k))) * hA
      + (c * (β + g * ((m : ℚ) - 1 - S.card))) * ih

theorem Lam_congr {σ : Type*} [Fintype σ] (μ μ' : σ → ℕ → ℚ) (h : ∀ i k, μ i k = μ' i k)
    (P : MvPolynomial σ ℚ) : Lam μ P = Lam μ' P := by
  have h1 : μ = μ' := funext (fun i => funext (h i))
  rw [h1]

theorem Lam_prod_u (m : ℕ) (c : ℚ) (T : Finset (Fin m)) :
    ∀ (μ : Fin m → ℕ → ℚ) (P : MvPolynomial (Fin m) ℚ),
    Lam μ ((∏ i ∈ T, uu m c i) * P)
      = Lam (fun i => if i ∈ T then (fun k => c * μ i k - μ i (k + 1)) else μ i) P := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro μ P
    simp
  | insert a T ha ih =>
    intro μ P
    rw [Finset.prod_insert ha, mul_assoc]
    show Lam μ ((C c - X a) * ((∏ i ∈ T, uu m c i) * P)) = _
    rw [Lam_u_mul, ih]
    refine Lam_congr _ _ (fun i k => ?_) P
    by_cases hi : i = a
    · subst hi
      rw [if_neg ha, if_pos (Finset.mem_insert_self _ _), Function.update_self]
    · rw [Function.update_of_ne hi]
      by_cases hT : i ∈ T
      · rw [if_pos hT, if_pos (Finset.mem_insert_of_mem hT)]
      · rw [if_neg hT, if_neg (fun h => (Finset.mem_insert.mp h).elim hi hT)]

theorem mom_shift (c α β : ℚ) (hαβ : 0 < α + β) (k : ℕ) :
    c * mom c α β k - mom c α β (k + 1) = (c * β / (α + β)) * mom c α (β + 1) k := by
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have h2 : α + β + (k : ℚ) ≠ 0 := by linarith
  have h0 : α + β ≠ 0 := by linarith
  have e2 : (α + β + (k : ℚ)) * (α + β + (k : ℚ))⁻¹ = 1 := mul_inv_cancel₀ h2
  have e0 : (α + β) * (α + β)⁻¹ = 1 := mul_inv_cancel₀ h0
  have hb := mom_beta c α β hαβ k
  rw [mom_succ, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-c * mom c α β k + c * β * (α + β)⁻¹ * mom c α (β + 1) k) * e2
    - (c * β * (α + β + (k : ℚ))⁻¹ * (α + β)⁻¹) * hb
    - (c * β * (α + β + (k : ℚ))⁻¹ * mom c α β k) * e0

theorem Lam_smul_const (m : ℕ) (κ : ℚ) (ν : ℕ → ℚ) (P : MvPolynomial (Fin m) ℚ) :
    Lam (fun _ : Fin m => fun k => κ * ν k) P = κ ^ m * Lam (fun _ : Fin m => ν) P := by
  refine MvPolynomial.induction_on' P (fun s c' => ?_) (fun p q hp hq => ?_)
  · rw [Lam_monomial, Lam_monomial, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  · rw [map_add, map_add, hp, hq]
    ring

theorem Lam_all_u (m : ℕ) (c α β : ℚ) (hαβ : 0 < α + β) (P : MvPolynomial (Fin m) ℚ) :
    Lam (fun _ => mom c α β) ((∏ i, uu m c i) * P)
      = (c * β / (α + β)) ^ m * Lam (fun _ => mom c α (β + 1)) P := by
  rw [Lam_prod_u, ← Lam_smul_const]
  refine Lam_congr _ _ (fun i k => ?_) P
  rw [if_pos (Finset.mem_univ i)]
  exact mom_shift c α β hαβ k

/-- Selberg-type functional. -/
noncomputable def Sel (m g : ℕ) (c α β : ℚ) : ℚ := Lam (fun _ : Fin m => mom c α β) (Dm m ^ g)

theorem sel_shift (m g : ℕ) (c α β : ℚ) (hαβ : 0 < α + β) :
    Sel m g c α (β + 1) * (c * β / (α + β)) ^ m
        * ∏ k ∈ Finset.range m, (α + β + g * k + 2 * g * ((m : ℚ) - 1 - k))
      = Sel m g c α β * ∏ k ∈ Finset.range m, (c * (β + g * ((m : ℚ) - 1 - k))) := by
  have h := aomoto_chain m g c α β hαβ Finset.univ
  rw [Lam_all_u m c α β hαβ, Finset.card_univ, Fintype.card_fin] at h
  unfold Sel
  linear_combination h

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

/-- set the last variable to the constant c -/
noncomputable def setLastC (N : ℕ) (c : ℚ) :
    MvPolynomial (Fin (N + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin N) ℚ :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin N) ℚ) (fun i : Fin N => X i) (C c))

theorem setLastC_castSucc (N : ℕ) (c : ℚ) (i : Fin N) :
    setLastC N c (X (Fin.castSucc i)) = X i := by
  unfold setLastC
  rw [aeval_X, Fin.snoc_castSucc]

theorem setLastC_last (N : ℕ) (c : ℚ) : setLastC N c (X (Fin.last N)) = C c := by
  unfold setLastC
  rw [aeval_X, Fin.snoc_last]

theorem setLastC_C (N : ℕ) (c c' : ℚ) : setLastC N c (C c') = C c' := by
  unfold setLastC
  rw [aeval_C]
  rfl

theorem setLastC_monomial (N : ℕ) (c : ℚ) (s : Fin (N + 1) →₀ ℕ) (c' : ℚ) :
    setLastC N c (monomial s c')
      = monomial (s.comapDomain Fin.castSucc (Fin.castSucc_injective N).injOn)
          (c' * c ^ s (Fin.last N)) := by
  rw [monomial_eq_prod, monomial_eq_prod, map_mul, map_prod, Fin.prod_univ_castSucc]
  simp only [map_pow, setLastC_castSucc, setLastC_last, setLastC_C, Finsupp.comapDomain_apply,
    map_mul]
  ring

theorem boundary_last (N : ℕ) (c α : ℚ) (hα : 0 < α) (P : MvPolynomial (Fin (N + 1)) ℚ) :
    α * Lam (fun _ : Fin N => mom c α 1) (setLastC N c P)
      = α * Lam (fun _ : Fin (N + 1) => mom c α 1) P
        + Lam (fun _ : Fin (N + 1) => mom c α 1)
            (X (Fin.last N) * pderiv (Fin.last N) P) := by
  refine MvPolynomial.induction_on' P (fun s c' => ?_) (fun p q hp hq => ?_)
  · rw [setLastC_monomial, X_mul_pderiv_monomial]
    simp only [Lam_monomial, Fin.prod_univ_castSucc, Finsupp.comapDomain_apply]
    have h := mom_one c α hα (s (Fin.last N))
    linear_combination (-(c' * ∏ i : Fin N, mom c α 1 (s (Fin.castSucc i)))) * h
  · simp only [map_add, mul_add]
    linarith

theorem rename_pderiv {m : ℕ} (τ : Equiv.Perm (Fin m)) (a : Fin m)
    (P : MvPolynomial (Fin m) ℚ) :
    rename τ (pderiv a P) = pderiv (τ a) (rename τ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    have e1 : rename τ (pderiv a (X i : MvPolynomial (Fin m) ℚ))
        = pderiv (τ a) (X (τ i) : MvPolynomial (Fin m) ℚ) := by
      by_cases hia : i = a
      · subst hia
        rw [pderiv_X_self, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne hia, pderiv_X_of_ne (fun h => hia (τ.injective h)), map_zero]
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      rename_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, e1, hp]

theorem euler_link (N : ℕ) (c α : ℚ) (hα : 0 < α) (d : ℕ) (P : MvPolynomial (Fin (N + 1)) ℚ)
    (hsym : ∀ τ : Equiv.Perm (Fin (N + 1)), rename τ P = P) (hhom : P.IsHomogeneous d) :
    ((d : ℚ) + (N + 1) * α) * Lam (fun _ : Fin (N + 1) => mom c α 1) P
      = α * (N + 1) * Lam (fun _ : Fin N => mom c α 1) (setLastC N c P) := by
  have hE := hhom.sum_X_mul_pderiv
  have h1 := congrArg (Lam (fun _ : Fin (N + 1) => mom c α 1)) hE
  rw [map_sum, map_nsmul, nsmul_eq_mul] at h1
  have h2 : ∀ a : Fin (N + 1),
      Lam (fun _ : Fin (N + 1) => mom c α 1) (X a * pderiv a P)
      = Lam (fun _ : Fin (N + 1) => mom c α 1) (X (Fin.last N) * pderiv (Fin.last N) P) := by
    intro a
    have h3 := Lam_sym (mom c α 1) (Equiv.swap a (Fin.last N)) (X a * pderiv a P)
    rw [map_mul, rename_X, rename_pderiv, hsym, Equiv.swap_apply_left] at h3
    exact h3.symm
  rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  have hb := boundary_last N c α hα P
  push_cast at h1
  linear_combination (-((N : ℚ) + 1)) * hb - h1

theorem setLastC_Dm (N : ℕ) (c : ℚ) :
    setLastC N c (Dm (N + 1)) = Dm N * ∏ i : Fin N, ((X i - C c) * (C c - X i)) := by
  unfold Dm
  have h1 : ∀ i j : Fin N, setLastC N c
      (if Fin.castSucc i = Fin.castSucc j then 1
        else (X (Fin.castSucc i) - X (Fin.castSucc j)))
      = (if i = j then 1 else (X i - X j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg (fun h => hij (Fin.castSucc_injective N h)), map_sub,
        setLastC_castSucc, setLastC_castSucc]
  have h2 : ∀ i : Fin N, setLastC N c
      (if Fin.castSucc i = Fin.last N then 1 else (X (Fin.castSucc i) - X (Fin.last N)))
      = X i - C c := by
    intro i
    rw [if_neg (Fin.castSucc_lt_last i).ne, map_sub, setLastC_castSucc, setLastC_last]
  have h3 : ∀ j : Fin N, setLastC N c
      (if Fin.last N = Fin.castSucc j then 1 else (X (Fin.last N) - X (Fin.castSucc j)))
      = C c - X j := by
    intro j
    rw [if_neg (Fin.castSucc_lt_last j).ne', map_sub, setLastC_castSucc, setLastC_last]
  have h4 : setLastC N c
      (if Fin.last N = Fin.last N then 1 else (X (Fin.last N) - X (Fin.last N))) = 1 := by
    rw [if_pos rfl, map_one]
  simp only [map_prod, map_mul, Fin.prod_univ_castSucc, h1, h2, h3, h4, mul_one,
    Finset.prod_mul_distrib, ↓reduceIte, map_one]
  ring

theorem prod_neg_sq (N : ℕ) (c : ℚ) :
    ∏ i : Fin N, (((X i : MvPolynomial (Fin N) ℚ) - C c) * (C c - X i))
      = C ((-1 : ℚ) ^ N) * (∏ i : Fin N, uu N c i) ^ 2 := by
  unfold uu
  have h : ∀ i : Fin N, ((X i : MvPolynomial (Fin N) ℚ) - C c) * (C c - X i)
      = (-1 : MvPolynomial (Fin N) ℚ) * (C c - X i) ^ 2 := fun i => by ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow, map_pow, map_neg, map_one]

theorem setLastC_Dm_pow (N g : ℕ) (c : ℚ) :
    setLastC N c (Dm (N + 1) ^ g)
      = C ((-1 : ℚ) ^ (N * g)) * ((∏ i : Fin N, uu N c i) ^ (2 * g) * Dm N ^ g) := by
  have hC : (C ((-1 : ℚ) ^ (N * g)) : MvPolynomial (Fin N) ℚ) = (C ((-1 : ℚ) ^ N)) ^ g := by
    rw [← map_pow, ← pow_mul]
  rw [map_pow, setLastC_Dm, prod_neg_sq, hC]
  ring

theorem Dm_homog (m : ℕ) :
    (Dm m).IsHomogeneous (∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else 1)) := by
  unfold Dm
  apply IsHomogeneous.prod
  intro i _
  apply IsHomogeneous.prod
  intro j _
  split_ifs
  · exact isHomogeneous_one _ _
  · exact (isHomogeneous_X _ i).sub (isHomogeneous_X _ j)

theorem dD_eq (m : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else 1)) + m = m * m := by
  have h : ∀ i : Fin m, (∑ j : Fin m, (if i = j then 0 else 1)) + 1 = m := by
    intro i
    have h1 : (∑ j : Fin m, (if i = j then (1 : ℕ) else 0)) = 1 := by simp
    have h2 : (∑ j : Fin m, ((if i = j then 0 else 1) + (if i = j then (1 : ℕ) else 0))) = m := by
      have h3 : ∀ j : Fin m, ((if i = j then 0 else 1) + (if i = j then (1 : ℕ) else 0)) = 1 := by
        intro j
        split_ifs <;> rfl
      simp [h3]
    rw [Finset.sum_add_distrib, h1] at h2
    exact h2
  calc (∑ i : Fin m, ∑ j : Fin m, (if i = j then 0 else 1)) + m
      = ∑ i : Fin m, ((∑ j : Fin m, (if i = j then 0 else 1)) + 1) := by
        rw [Finset.sum_add_distrib]
        simp
    _ = ∑ _i : Fin m, m := Finset.sum_congr rfl (fun i _ => h i)
    _ = m * m := by simp

/-- repeated insertion of all `u`'s -/
theorem Lam_all_u_pow (m : ℕ) (c α : ℚ) (hα : 0 < α) (n : ℕ) :
    ∀ (β : ℚ), 0 < β → ∀ (P : MvPolynomial (Fin m) ℚ),
    Lam (fun _ => mom c α β) ((∏ i, uu m c i) ^ n * P)
      = (∏ l ∈ Finset.range n, (c * (β + l) / (α + β + l))) ^ m
        * Lam (fun _ => mom c α (β + n)) P := by
  induction n with
  | zero =>
    intro β hβ P
    simp
  | succ n ih =>
    intro β hβ P
    have hαβ : 0 < α + β := by linarith
    rw [pow_succ', mul_assoc, Lam_all_u m c α β hαβ, ih (β + 1) (by linarith),
      Finset.prod_range_succ', mul_pow]
    have h1 : ∀ l : ℕ, c * (β + 1 + (l : ℚ)) / (α + (β + 1) + (l : ℚ))
        = c * (β + ((l + 1 : ℕ) : ℚ)) / (α + β + ((l + 1 : ℕ) : ℚ)) := by
      intro l
      push_cast
      ring_nf
    simp only [h1]
    push_cast
    ring_nf

/-- the link between m+1 and m variables at β = 1 -/
theorem sel_link (N g : ℕ) (c α : ℚ) (hα : 0 < α) :
    (((N + 1 : ℚ) * N) * g + (N + 1) * α) * Sel (N + 1) g c α 1
      = α * (N + 1) * ((-1 : ℚ) ^ (N * g)
          * ((∏ l ∈ Finset.range (2 * g), (c * (1 + l) / (α + 1 + l))) ^ N
            * Sel N g c α (1 + (2 * g : ℕ)))) := by
  have hd := dD_eq (N + 1)
  have hhom := (Dm_homog (N + 1)).pow g
  have hE := euler_link N c α hα _ (Dm (N + 1) ^ g) (fun τ => rename_Dm_pow (N + 1) g τ) hhom
  rw [setLastC_Dm_pow, Lam_C_mul, Lam_all_u_pow N c α hα (2 * g) 1 one_pos] at hE
  have hd' : ((∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i = j then 0 else 1) : ℕ) : ℚ)
      = (N + 1 : ℚ) * N := by
    have h5 : (((∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i = j then 0 else 1)) + (N + 1) : ℕ) : ℚ)
        = (((N + 1) * (N + 1) : ℕ) : ℚ) := by rw [hd]
    push_cast at h5
    push_cast
    linarith
  rw [Nat.cast_mul, hd'] at hE
  unfold Sel
  linear_combination hE

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

noncomputable def poch (x : ℚ) (n : ℕ) : ℚ := ∏ l ∈ Finset.range n, (x + l)

theorem poch_zero (x : ℚ) : poch x 0 = 1 := by simp [poch]

theorem poch_succ (x : ℚ) (n : ℕ) : poch x (n + 1) = poch x n * (x + n) := by
  unfold poch
  rw [Finset.prod_range_succ]

theorem poch_pos (x : ℚ) (hx : 0 < x) (n : ℕ) : 0 < poch x n := by
  unfold poch
  apply Finset.prod_pos
  intro l _
  have hl : (0 : ℚ) ≤ l := Nat.cast_nonneg l
  linarith

theorem poch_shift (x : ℚ) (n : ℕ) : poch (x + 1) n * x = poch x n * (x + n) := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [poch_succ, poch_succ]
    push_cast
    linear_combination (x + 1 + n) * ih

theorem poch_add (x : ℚ) (n k : ℕ) : poch x (n + k) = poch x n * poch (x + n) k := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    rw [← add_assoc, poch_succ, poch_succ, ih]
    push_cast
    ring

theorem fact_poch (n k : ℕ) : (n.factorial : ℚ) * poch (1 + n) k = ((n + k).factorial : ℚ) := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    rw [poch_succ, ← add_assoc, Nat.factorial_succ]
    push_cast
    linear_combination (1 + (n : ℚ) + k) * ih

theorem poch_one (n : ℕ) : poch 1 n = (n.factorial : ℚ) := by
  have h := fact_poch 0 n
  simpa using h

theorem prod_reflect_q (m : ℕ) (F : ℚ → ℚ) :
    ∏ k ∈ Finset.range m, F ((m : ℚ) - 1 - k) = ∏ j ∈ Finset.range m, F (j : ℚ) := by
  rw [← Finset.prod_range_reflect (fun j => F (j : ℚ)) m]
  refine Finset.prod_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_range.mp hk
  have e : ((m - 1 - k : ℕ) : ℚ) = (m : ℚ) - 1 - k := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  show F ((m : ℚ) - 1 - k) = F ((m - 1 - k : ℕ) : ℚ)
  rw [e]

theorem sel_shift' (m g : ℕ) (c α β : ℚ) (hc : c ≠ 0) (hα : 0 < α) (hβ : 0 < β) :
    Sel m g c α (β + 1) * β ^ m * ∏ j ∈ Finset.range m, (α + β + g * ((m : ℚ) - 1 + j))
      = Sel m g c α β * (α + β) ^ m * ∏ j ∈ Finset.range m, (β + g * j) := by
  have hαβ : 0 < α + β := by linarith
  have h := sel_shift m g c α β hαβ
  have h1 : ∏ k ∈ Finset.range m, (α + β + g * k + 2 * g * ((m : ℚ) - 1 - k))
      = ∏ j ∈ Finset.range m, (α + β + g * ((m : ℚ) - 1 + j)) := by
    rw [← prod_reflect_q m (fun y => α + β + g * ((m : ℚ) - 1 + y))]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    ring
  have h2 : ∏ k ∈ Finset.range m, (c * (β + g * ((m : ℚ) - 1 - k)))
      = c ^ m * ∏ j ∈ Finset.range m, (β + g * j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_reflect_q m (fun y => β + g * y)]
  rw [h1, h2, div_pow, mul_pow, div_eq_mul_inv] at h
  have hx : (α + β) ^ m ≠ 0 := pow_ne_zero m hαβ.ne'
  have hcm : c ^ m ≠ 0 := pow_ne_zero m hc
  have e : (α + β) ^ m * ((α + β) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hx
  apply mul_left_cancel₀ hcm
  linear_combination ((α + β) ^ m) * h
    - (c ^ m * Sel m g c α (β + 1) * β ^ m
        * ∏ j ∈ Finset.range m, (α + β + g * ((m : ℚ) - 1 + j))) * e

theorem Dm_one : Dm 1 = 1 := by
  unfold Dm
  simp

theorem Dm_zero : Dm 0 = 1 := by
  unfold Dm
  simp

theorem Lam_one {σ : Type*} [Fintype σ] (c α β : ℚ) :
    Lam (fun _ : σ => mom c α β) (1 : MvPolynomial σ ℚ) = 1 := by
  rw [← C_1, C_apply, Lam_monomial]
  simp [mom_zero]

theorem Sel_one (g : ℕ) (c α β : ℚ) : Sel 1 g c α β = 1 := by
  unfold Sel
  rw [Dm_one, one_pow, Lam_one]

theorem Sel_zero (g : ℕ) (c α β : ℚ) : Sel 0 g c α β = 1 := by
  unfold Sel
  rw [Dm_zero, one_pow, Lam_one]

theorem sel_chain (N g : ℕ) (c α : ℚ) (hc : c ≠ 0) (hα : 0 < α) (n : ℕ) :
    Sel (N + 1) g c α (1 + n) * poch 1 n ^ (N + 1)
        * ∏ j ∈ Finset.range (N + 1), poch (α + 1 + g * (N + j)) n
      = Sel (N + 1) g c α 1 * poch (α + 1) n ^ (N + 1)
        * ∏ j ∈ Finset.range (N + 1), poch (1 + g * j) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hA := sel_shift' (N + 1) g c α (1 + n) hc hα (by linarith)
    have e1 : (1 : ℚ) + ((n + 1 : ℕ) : ℚ) = 1 + n + 1 := by push_cast; ring
    have e2 : ∏ j ∈ Finset.range (N + 1),
        (α + (1 + (n : ℚ)) + g * (((N + 1 : ℕ) : ℚ) - 1 + j))
        = ∏ j ∈ Finset.range (N + 1), (α + 1 + g * (N + j) + n) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      push_cast
      ring
    have e3 : ∏ j ∈ Finset.range (N + 1), ((1 + (n : ℚ)) + (g : ℚ) * (j : ℚ))
        = ∏ j ∈ Finset.range (N + 1), ((1 : ℚ) + (g : ℚ) * (j : ℚ) + (n : ℚ)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      ring
    rw [e2, e3] at hA
    rw [e1]
    simp only [poch_succ, Finset.prod_mul_distrib, mul_pow]
    linear_combination
      (poch 1 n ^ (N + 1) * ∏ j ∈ Finset.range (N + 1), poch (α + 1 + g * (N + j)) n) * hA
      + ((α + 1 + n) ^ (N + 1)
          * ∏ j ∈ Finset.range (N + 1), ((1 : ℚ) + (g : ℚ) * (j : ℚ) + (n : ℚ))) * ih

theorem tele_fact (g M : ℕ) :
    (∏ j ∈ Finset.range M, poch (1 + g * j) (2 * g)) * (g.factorial : ℚ)
      = ((g * M).factorial : ℚ) * ((g * (M + 1)).factorial : ℚ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ]
    have h1 := fact_poch (g * M) (2 * g)
    have e : g * M + 2 * g = g * (M + 1 + 1) := by ring
    rw [e] at h1
    push_cast at h1
    linear_combination (poch (1 + g * M) (2 * g)) * ih
      + ((g * (M + 1)).factorial : ℚ) * h1

theorem tele_poch (g N K : ℕ) (x : ℚ) :
    (∏ j ∈ Finset.range K, poch (x + g * (N + j)) (2 * g)) * poch x (g * N)
        * poch x (g * (N + 1))
      = poch x (g * (N + K)) * poch x (g * (N + K + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ]
    have h := poch_add x (g * (N + K)) (2 * g)
    have e : g * (N + K) + 2 * g = g * (N + K + 1 + 1) := by ring
    rw [e] at h
    push_cast at h
    rw [show N + (K + 1) = N + K + 1 from rfl]
    linear_combination (poch (x + g * (N + K)) (2 * g)) * ih
      - (poch x (g * (N + K + 1))) * h

noncomputable def Uc (g N : ℕ) (α β : ℚ) : ℚ :=
  (g.factorial : ℚ) * poch (α + β) (2 * g * (N + 1)) * poch (α + β) (g * (2 * N + 1))

noncomputable def Vc (g N : ℕ) (c α β : ℚ) : ℚ :=
  c ^ (2 * g * (N + 1)) * (-1) ^ (g * (N + 1)) * poch α (g * (N + 1)) * poch β (g * (N + 1))
    * ((g * (N + 1 + 1)).factorial : ℚ) * poch (α + β) (g * N)

theorem prod_c_div (c α : ℚ) (hα : 0 < α) (n : ℕ) :
    (∏ l ∈ Finset.range n, (c * (1 + l) / (α + 1 + l))) * poch (α + 1) n = c ^ n * poch 1 n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have h2 : α + 1 + (n : ℚ) ≠ 0 := by linarith
    have e2 : (α + 1 + (n : ℚ)) * (α + 1 + (n : ℚ))⁻¹ = 1 := mul_inv_cancel₀ h2
    rw [Finset.prod_range_succ, poch_succ, poch_succ, pow_succ, div_eq_mul_inv]
    linear_combination
      ((∏ l ∈ Finset.range n, (c * (1 + l) / (α + 1 + l))) * (c * (1 + n)) * poch (α + 1) n) * e2
      + (c * (1 + n)) * ih

theorem J1_abs (M : ℕ) (X Y Z A B p12 pa pr f1 F1 F2 p1 p2 p3 p4 q s cc c2 α d nn : ℚ)
    (hα : 0 < α) (hd : 0 < d) (hB : 0 < B) (hpa : 0 < pa) (hnn : 0 < nn)
    (hL : nn * d * X = α * nn * (s * (pr ^ M * Z)))
    (hpr : pr * pa = c2 * p12)
    (hcc : c2 ^ M = cc)
    (hCh : Z * p12 ^ M * B = Y * pa ^ M * A)
    (T1 : A * f1 = F1 * F2)
    (T2 : B * p1 * p2 = p3 * p4)
    (S : p2 * α = q * d) :
    X * (f1 * p3 * p4) = Y * (cc * s * q * F1 * F2 * p1) := by
  have hprM : pr ^ M * pa ^ M = cc * p12 ^ M := by
    rw [← mul_pow, hpr, mul_pow, hcc]
  have hZ : nn * d * B * pa ^ M ≠ 0 := by positivity
  apply mul_right_cancel₀ hZ
  have h_a : nn * d * X * pa ^ M = α * nn * s * cc * p12 ^ M * Z := by
    linear_combination (pa ^ M) * hL + (α * nn * s * Z) * hprM
  have h_b : nn * d * X * pa ^ M * B = α * nn * s * cc * (Y * pa ^ M * A) := by
    linear_combination B * h_a + (α * nn * s * cc) * hCh
  linear_combination (f1 * p3 * p4) * h_b
    + (nn * Y * pa ^ M * s * cc) * ((α * p3 * p4) * T1 + (F1 * F2 * p1 * B) * S
        - (α * F1 * F2) * T2)

theorem ratio_base (N g : ℕ) (c α : ℚ) (hc : c ≠ 0) (hα : 0 < α) :
    Sel (N + 1 + 1) g c α 1 * Uc g N α 1 = Sel (N + 1) g c α 1 * Vc g N c α 1 := by
  have hL := sel_link (N + 1) g c α hα
  have hCh := sel_chain N g c α hc hα (2 * g)
  have hpr := prod_c_div c α hα (2 * g)
  have T1 := tele_fact g (N + 1)
  have T2 := tele_poch g N (N + 1) (α + 1)
  have S := poch_shift α (g * (N + 1))
  have e1 : g * (N + (N + 1)) = g * (2 * N + 1) := by ring
  have e2 : g * (N + (N + 1) + 1) = 2 * g * (N + 1) := by ring
  have e3 : (N + 1) * g = g * (N + 1) := by ring
  rw [e1, e2] at T2
  rw [e3] at hL
  unfold Uc Vc
  rw [poch_one]
  have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg g
  have hB : 0 < ∏ j ∈ Finset.range (N + 1), poch (α + 1 + g * (N + j)) (2 * g) := by
    apply Finset.prod_pos
    intro j _
    apply poch_pos
    have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    positivity
  have hpa : 0 < poch (α + 1) (2 * g) := poch_pos _ (by linarith) _
  have hd : 0 < α + (g : ℚ) * ((N : ℚ) + 1) := by positivity
  have hnn : (0 : ℚ) < (N : ℚ) + 1 + 1 := by positivity
  have hcc : (c ^ (2 * g)) ^ (N + 1) = c ^ (2 * g * (N + 1)) := by rw [← pow_mul]
  refine J1_abs (N + 1) _ _ (Sel (N + 1) g c α (1 + ((2 * g : ℕ) : ℚ)))
    (∏ j ∈ Finset.range (N + 1), poch (1 + g * j) (2 * g))
    (∏ j ∈ Finset.range (N + 1), poch (α + 1 + g * (N + j)) (2 * g))
    (poch 1 (2 * g)) (poch (α + 1) (2 * g))
    (∏ l ∈ Finset.range (2 * g), (c * (1 + l) / (α + 1 + l)))
    _ _ _ (poch (α + 1) (g * N)) (poch (α + 1) (g * (N + 1))) _ _ _ ((-1) ^ (g * (N + 1)))
    (c ^ (2 * g * (N + 1))) (c ^ (2 * g)) α (α + (g : ℚ) * ((N : ℚ) + 1)) ((N : ℚ) + 1 + 1)
    hα hd hB hpa hnn ?_ hpr hcc hCh T1 (by rw [T2, mul_comm]) ?_
  · simp only [Nat.cast_add, Nat.cast_one] at hL
    linear_combination hL
  · push_cast at S
    linear_combination S

theorem J2_abs (M : ℕ) (X' X Y' Y U' U V' V Pb Px Px2 x β d1 d2 d3 d4 : ℚ)
    (hβ : 0 < β) (hx : 0 < x) (hPx2 : 0 < Px2) (hd4 : 0 < d4)
    (A2 : X' * β ^ (M + 1) * Px2 = X * x ^ (M + 1) * (Pb * d1))
    (A1 : Y' * β ^ M * Px = Y * x ^ M * Pb)
    (IH : X * U = Y * V)
    (hU : U' * x ^ 2 = U * (d2 * d3))
    (hV : β * x * V' = V * (d1 * d4))
    (r2 : Px2 * d4 = Px * (d3 * d2)) : X' * U' = Y' * V' := by
  have hZ : β ^ (M + 1) * Px2 * (x ^ 2 * d4) ≠ 0 := by positivity
  apply mul_right_cancel₀ hZ
  have h1 : X' * U' * (β ^ (M + 1) * Px2 * (x ^ 2 * d4))
      = X * (x ^ (M + 1) * Pb * d1) * (U * (d2 * d3)) * d4 := by
    linear_combination (U' * x ^ 2 * d4) * A2 + (X * x ^ (M + 1) * Pb * d1 * d4) * hU
  have h2 : Y' * V' * (β ^ (M + 1) * Px2 * (x ^ 2 * d4))
      = Y * V * (x ^ (M + 1) * Pb * d1 * d4 * d3 * d2) := by
    linear_combination (Y' * β ^ M * Px2 * x * d4) * hV + (Y' * β ^ M * x * V * d1 * d4) * r2
      + (x * V * d1 * d4 * d3 * d2) * A1
  rw [h1, h2]
  linear_combination (x ^ (M + 1) * Pb * d1 * d2 * d3 * d4) * IH

theorem shift_prod (g N : ℕ) (x : ℚ) :
    (∏ j ∈ Finset.range (N + 1 + 1), (x + g * ((N : ℚ) + 1 + j))) * (x + g * N)
      = (∏ j ∈ Finset.range (N + 1), (x + g * ((N : ℚ) + j)))
        * ((x + g * (2 * N + 1)) * (x + g * (2 * N + 2))) := by
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ' _ N]
  have e : ∏ j ∈ Finset.range N, (x + g * ((N : ℚ) + 1 + j))
      = ∏ j ∈ Finset.range N, (x + g * ((N : ℚ) + ((j + 1 : ℕ) : ℚ))) :=
    Finset.prod_congr rfl (fun j _ => by push_cast; ring)
  rw [e]
  push_cast
  ring

theorem ratio_step (N g : ℕ) (c α β : ℚ) (hc : c ≠ 0) (hα : 0 < α) (hβ : 0 < β)
    (ih : Sel (N + 1 + 1) g c α β * Uc g N α β = Sel (N + 1) g c α β * Vc g N c α β) :
    Sel (N + 1 + 1) g c α (β + 1) * Uc g N α (β + 1)
      = Sel (N + 1) g c α (β + 1) * Vc g N c α (β + 1) := by
  have A2 := sel_shift' (N + 1 + 1) g c α β hc hα hβ
  have A1 := sel_shift' (N + 1) g c α β hc hα hβ
  have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg g
  have hx : 0 < α + β := by linarith
  have e2 : ∏ j ∈ Finset.range (N + 1 + 1),
      (α + β + g * (((N + 1 + 1 : ℕ) : ℚ) - 1 + j))
      = ∏ j ∈ Finset.range (N + 1 + 1), (α + β + g * ((N : ℚ) + 1 + j)) :=
    Finset.prod_congr rfl (fun j _ => by push_cast; ring)
  have e1 : ∏ j ∈ Finset.range (N + 1), (α + β + g * (((N + 1 : ℕ) : ℚ) - 1 + j))
      = ∏ j ∈ Finset.range (N + 1), (α + β + g * ((N : ℚ) + j)) :=
    Finset.prod_congr rfl (fun j _ => by push_cast; ring)
  rw [e2, Finset.prod_range_succ (fun j : ℕ => β + (g : ℚ) * (j : ℚ)) (N + 1)] at A2
  rw [e1] at A1
  have r2 := shift_prod g N (α + β)
  have s1 := poch_shift (α + β) (2 * g * (N + 1))
  have s2 := poch_shift (α + β) (g * (2 * N + 1))
  have s3 := poch_shift β (g * (N + 1))
  have s4 := poch_shift (α + β) (g * N)
  have ex : α + (β + 1) = α + β + 1 := by ring
  have hPx2 : 0 < ∏ j ∈ Finset.range (N + 1 + 1), (α + β + g * ((N : ℚ) + 1 + j)) := by
    apply Finset.prod_pos
    intro j _
    have hj : (0 : ℚ) ≤ j := Nat.cast_nonneg j
    positivity
  have hd4 : 0 < α + β + (g : ℚ) * (N : ℚ) := by positivity
  unfold Uc Vc at ih ⊢
  rw [ex]
  refine J2_abs (N + 1) _ _ _ _ _ _ _ _
    (∏ j ∈ Finset.range (N + 1), (β + (g : ℚ) * (j : ℚ)))
    (∏ j ∈ Finset.range (N + 1), (α + β + g * ((N : ℚ) + j)))
    (∏ j ∈ Finset.range (N + 1 + 1), (α + β + g * ((N : ℚ) + 1 + j)))
    (α + β) β (β + (g : ℚ) * ((N : ℚ) + 1)) (α + β + 2 * (g : ℚ) * ((N : ℚ) + 1))
    (α + β + (g : ℚ) * (2 * (N : ℚ) + 1)) (α + β + (g : ℚ) * (N : ℚ))
    hβ hx hPx2 hd4 ?_ A1 ih ?_ ?_ ?_
  · push_cast at A2
    linear_combination A2
  · push_cast at s1 s2
    linear_combination
      ((g.factorial : ℚ) * poch (α + β + 1) (g * (2 * N + 1)) * (α + β)) * s1
      + ((g.factorial : ℚ) * poch (α + β) (2 * g * (N + 1))
          * (α + β + 2 * (g : ℚ) * ((N : ℚ) + 1))) * s2
  · push_cast at s3 s4
    linear_combination
      (c ^ (2 * g * (N + 1)) * (-1) ^ (g * (N + 1)) * poch α (g * (N + 1))
          * ((g * (N + 1 + 1)).factorial : ℚ) * poch (α + β + 1) (g * N) * (α + β)) * s3
      + (c ^ (2 * g * (N + 1)) * (-1) ^ (g * (N + 1)) * poch α (g * (N + 1))
          * ((g * (N + 1 + 1)).factorial : ℚ) * poch β (g * (N + 1))
          * (β + (g : ℚ) * ((N : ℚ) + 1))) * s4
  · linear_combination r2

/-- Selberg ratio for natural β. -/
theorem ratio_nat (N g : ℕ) (c α : ℚ) (hc : c ≠ 0) (hα : 0 < α) (n : ℕ) :
    Sel (N + 1 + 1) g c α (1 + n) * Uc g N α (1 + n)
      = Sel (N + 1) g c α (1 + n) * Vc g N c α (1 + n) := by
  induction n with
  | zero =>
    have h := ratio_base N g c α hc hα
    simpa using h
  | succ n ih =>
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have h := ratio_step N g c α (1 + n) hc hα (by linarith) ih
    have e : (1 : ℚ) + ((n + 1 : ℕ) : ℚ) = 1 + n + 1 := by push_cast; ring
    rw [e]
    exact h

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

theorem mom_poch (c α β : ℚ) (hαβ : 0 < α + β) (k : ℕ) :
    mom c α β k * poch (α + β) k = c ^ k * poch α k := by
  induction k with
  | zero => simp [mom, poch]
  | succ k ih =>
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have h2 : α + β + (k : ℚ) ≠ 0 := by linarith
    have e2 : (α + β + (k : ℚ)) * (α + β + (k : ℚ))⁻¹ = 1 := mul_inv_cancel₀ h2
    rw [mom_succ, poch_succ, poch_succ, div_eq_mul_inv, pow_succ]
    linear_combination (mom c α β k * c * (α + k) * poch (α + β) k) * e2 + (c * (α + k)) * ih

def IsPoly (f : ℚ → ℚ) : Prop := ∃ p : Polynomial ℚ, ∀ x, f x = p.eval x

theorem IsPoly.const (a : ℚ) : IsPoly (fun _ => a) := ⟨Polynomial.C a, fun x => by simp⟩

theorem IsPoly.id : IsPoly (fun x => x) := ⟨Polynomial.X, fun x => by simp⟩

theorem IsPoly.add {f g : ℚ → ℚ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun x => by
    show f x + g x = _
    rw [Polynomial.eval_add, hp, hq]⟩

theorem IsPoly.mul {f g : ℚ → ℚ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun x => by
    show f x * g x = _
    rw [Polynomial.eval_mul, hp, hq]⟩

theorem IsPoly.pow {f : ℚ → ℚ} (hf : IsPoly f) (n : ℕ) : IsPoly (fun x => f x ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun x => by
    show f x ^ n = _
    rw [Polynomial.eval_pow, hp]⟩

theorem IsPoly.prod {ι : Type*} (s : Finset ι) (f : ι → ℚ → ℚ) (h : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun x => by simp⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨r, hr⟩ := h1.mul h2
    refine ⟨r, fun x => ?_⟩
    show ∏ i ∈ insert a s, f i x = _
    rw [Finset.prod_insert ha]
    exact hr x

theorem IsPoly.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ → ℚ) (h : ∀ i ∈ s, IsPoly (f i)) :
    IsPoly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x => by simp⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨r, hr⟩ := h1.add h2
    refine ⟨r, fun x => ?_⟩
    show ∑ i ∈ insert a s, f i x = _
    rw [Finset.sum_insert ha]
    exact hr x

theorem poly_ext (f g : ℚ → ℚ) (hf : IsPoly f) (hg : IsPoly g)
    (h : ∀ n : ℕ, f (1 + n) = g (1 + n)) : ∀ x, f x = g x := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  have hpq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (1 : ℚ) + n)
    · intro a b hab
      have hab' : (1 : ℚ) + a = 1 + b := hab
      have h3 : (a : ℚ) = b := by linarith
      exact_mod_cast h3
    · intro n
      show Polynomial.eval ((1 : ℚ) + n) p = Polynomial.eval ((1 : ℚ) + n) q
      rw [← hp, ← hq, h]
  intro x
  rw [hp, hq, hpq]

theorem poch_isPoly_add (a : ℚ) (n : ℕ) : IsPoly (fun β => poch (a + β) n) := by
  unfold poch
  exact IsPoly.prod _ _ (fun l _ => ((IsPoly.const a).add IsPoly.id).add (IsPoly.const (l : ℚ)))

theorem poch_isPoly (n : ℕ) : IsPoly (fun β => poch β n) := by
  unfold poch
  exact IsPoly.prod _ _ (fun l _ => IsPoly.id.add (IsPoly.const (l : ℚ)))

noncomputable def Bd (m g : ℕ) : ℕ := ∑ s ∈ (Dm m ^ g).support, ∑ i, s i

noncomputable def Pol (m g : ℕ) (c α β : ℚ) : ℚ :=
  ∑ s ∈ (Dm m ^ g).support, coeff s (Dm m ^ g) *
    ∏ i, (c ^ (s i) * poch α (s i) * ∏ l ∈ Finset.Ico (s i) (Bd m g), (α + β + (l : ℚ)))

theorem Pol_eq (m g : ℕ) (c α β : ℚ) (hαβ : 0 < α + β) :
    poch (α + β) (Bd m g) ^ m * Sel m g c α β = Pol m g c α β := by
  unfold Sel Lam Pol
  rw [ev_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hle : ∀ i, s i ≤ Bd m g := by
    intro i
    unfold Bd
    calc s i ≤ ∑ i, s i :=
          Finset.single_le_sum (f := fun i => s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun s' : Fin m →₀ ℕ => ∑ i, s' i)
          (fun _ _ => Nat.zero_le _) hs
  have hterm : ∀ i, poch (α + β) (Bd m g) * mom c α β (s i)
      = c ^ (s i) * poch α (s i) * ∏ l ∈ Finset.Ico (s i) (Bd m g), (α + β + (l : ℚ)) := by
    intro i
    have h1 := Finset.prod_range_mul_prod_Ico (fun l : ℕ => α + β + (l : ℚ)) (hle i)
    have h2 := mom_poch c α β hαβ (s i)
    unfold poch at h2 ⊢
    rw [← h1]
    linear_combination (∏ l ∈ Finset.Ico (s i) (Bd m g), (α + β + (l : ℚ))) * h2
  have hpow : poch (α + β) (Bd m g) ^ m = ∏ _i : Fin m, poch (α + β) (Bd m g) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => hterm i)

theorem Pol_isPoly (m g : ℕ) (c α : ℚ) : IsPoly (fun β => Pol m g c α β) := by
  unfold Pol
  refine IsPoly.sum _ _ (fun s _ => ?_)
  refine IsPoly.mul (IsPoly.const _) ?_
  refine IsPoly.prod _ _ (fun i _ => ?_)
  refine IsPoly.mul (IsPoly.const _) ?_
  refine IsPoly.prod _ _ (fun l _ => ?_)
  exact ((IsPoly.const α).add IsPoly.id).add (IsPoly.const (l : ℚ))

/-- Selberg ratio for all positive β. -/
theorem ratio_all (N g : ℕ) (c α β : ℚ) (hc : c ≠ 0) (hα : 0 < α) (hβ : 0 < β) :
    Sel (N + 1 + 1) g c α β * Uc g N α β = Sel (N + 1) g c α β * Vc g N c α β := by
  have hF2 : IsPoly (fun β => Pol (N + 1 + 1) g c α β * poch (α + β) (Bd (N + 1) g) ^ (N + 1)
      * Uc g N α β) := by
    unfold Uc
    refine IsPoly.mul (IsPoly.mul (Pol_isPoly _ g c α) ((poch_isPoly_add α _).pow _)) ?_
    exact ((IsPoly.const _).mul (poch_isPoly_add α _)).mul (poch_isPoly_add α _)
  have hF1 : IsPoly (fun β => Pol (N + 1) g c α β
      * poch (α + β) (Bd (N + 1 + 1) g) ^ (N + 1 + 1) * Vc g N c α β) := by
    unfold Vc
    refine IsPoly.mul (IsPoly.mul (Pol_isPoly _ g c α) ((poch_isPoly_add α _).pow _)) ?_
    exact (((((IsPoly.const _).mul (IsPoly.const _)).mul (IsPoly.const _)).mul
      (poch_isPoly _)).mul (IsPoly.const _)).mul (poch_isPoly_add α _)
  have key := poly_ext _ _ hF2 hF1 (fun n => by
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hαβ : 0 < α + (1 + (n : ℚ)) := by linarith
    have hr := ratio_nat N g c α hc hα n
    show Pol (N + 1 + 1) g c α (1 + n) * poch (α + (1 + n)) (Bd (N + 1) g) ^ (N + 1)
        * Uc g N α (1 + n)
      = Pol (N + 1) g c α (1 + n) * poch (α + (1 + n)) (Bd (N + 1 + 1) g) ^ (N + 1 + 1)
        * Vc g N c α (1 + n)
    rw [← Pol_eq (N + 1 + 1) g c α (1 + n) hαβ, ← Pol_eq (N + 1) g c α (1 + n) hαβ]
    linear_combination (poch (α + (1 + (n : ℚ))) (Bd (N + 1 + 1) g) ^ (N + 1 + 1)
      * poch (α + (1 + (n : ℚ))) (Bd (N + 1) g) ^ (N + 1)) * hr) β
  have hαβ : 0 < α + β := by linarith
  have key' : Pol (N + 1 + 1) g c α β * poch (α + β) (Bd (N + 1) g) ^ (N + 1) * Uc g N α β
      = Pol (N + 1) g c α β * poch (α + β) (Bd (N + 1 + 1) g) ^ (N + 1 + 1) * Vc g N c α β := key
  rw [← Pol_eq (N + 1 + 1) g c α β hαβ, ← Pol_eq (N + 1) g c α β hαβ] at key'
  have hp2 : 0 < poch (α + β) (Bd (N + 1 + 1) g) ^ (N + 1 + 1) := pow_pos (poch_pos _ hαβ _) _
  have hp1 : 0 < poch (α + β) (Bd (N + 1) g) ^ (N + 1) := pow_pos (poch_pos _ hαβ _) _
  have hZ : poch (α + β) (Bd (N + 1 + 1) g) ^ (N + 1 + 1)
      * poch (α + β) (Bd (N + 1) g) ^ (N + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hZ
  linear_combination key'

end OMA.AuxA072888

namespace OMA.AuxA072888
open MvPolynomial

theorem cat_mul (k : ℕ) : cat k * (k + 1) = (Nat.centralBinom k : ℚ) := by
  have h := Nat.choose_succ_right_eq (2 * k) k
  have e : 2 * k - k = k := by omega
  rw [e] at h
  have hq : ((2 * k).choose (k + 1) : ℚ) * (k + 1) = ((2 * k).choose k : ℚ) * k := by
    exact_mod_cast h
  unfold cat
  rw [Nat.centralBinom_eq_two_mul_choose]
  linear_combination (-1 : ℚ) * hq

theorem mom_cb (k : ℕ) : mom 4 (1 / 2) (3 / 2) k * (k + 1) = (Nat.centralBinom k : ℚ) := by
  induction k with
  | zero => simp [mom]
  | succ k ih =>
    have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
    have h2 : (1 / 2 : ℚ) + 3 / 2 + k ≠ 0 := by linarith
    have e2 : ((1 / 2 : ℚ) + 3 / 2 + k) * ((1 / 2 : ℚ) + 3 / 2 + k)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hc := Nat.succ_mul_centralBinom_succ k
    have hc' : ((k : ℚ) + 1) * ((k + 1).centralBinom : ℚ)
        = 2 * (2 * k + 1) * (k.centralBinom : ℚ) := by exact_mod_cast hc
    have hk1 : (k : ℚ) + 1 ≠ 0 := by linarith
    rw [mom_succ, div_eq_mul_inv ((1 / 2 : ℚ) + (k : ℚ)) ((1 / 2 : ℚ) + 3 / 2 + (k : ℚ))]
    push_cast
    apply mul_left_cancel₀ hk1
    linear_combination (((k : ℚ) + 1) * mom 4 (1 / 2) (3 / 2) k * 4 * (1 / 2 + k)) * e2
      + (4 * (k : ℚ) + 2) * ih - hc'

theorem cat_eq_mom (k : ℕ) : cat k = mom 4 (1 / 2) (3 / 2) k := by
  have h1 := cat_mul k
  have h2 := mom_cb k
  have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  have hk1 : (k : ℚ) + 1 ≠ 0 := by linarith
  apply mul_right_cancel₀ hk1
  rw [h1, h2]

theorem mom_alpha (c α β : ℚ) (k : ℕ) :
    mom c α β (k + 1) = (c * α / (α + β)) * mom c (α + 1) β k := by
  induction k with
  | zero =>
    rw [mom_succ, mom_zero, mom_zero]
    push_cast
    ring
  | succ k ih =>
    rw [mom_succ, ih, mom_succ c (α + 1)]
    push_cast
    ring

theorem Lam_prod_X (m : ℕ) (T : Finset (Fin m)) :
    ∀ (μ : Fin m → ℕ → ℚ) (P : MvPolynomial (Fin m) ℚ),
    Lam μ ((∏ i ∈ T, X i) * P)
      = Lam (fun i => if i ∈ T then (fun k => μ i (k + 1)) else μ i) P := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro μ P
    simp
  | insert a T ha ih =>
    intro μ P
    rw [Finset.prod_insert ha, mul_assoc, Lam_X_mul, ih]
    refine Lam_congr _ _ (fun i k => ?_) P
    by_cases hi : i = a
    · subst hi
      rw [if_neg ha, if_pos (Finset.mem_insert_self _ _), Function.update_self]
    · rw [Function.update_of_ne hi]
      by_cases hT : i ∈ T
      · rw [if_pos hT, if_pos (Finset.mem_insert_of_mem hT)]
      · rw [if_neg hT, if_neg (fun h => (Finset.mem_insert.mp h).elim hi hT)]

theorem Lam_all_X (m : ℕ) (c α β α' κ : ℚ) (hα' : α' = α + 1) (hκ : κ = c * α / (α + β))
    (P : MvPolynomial (Fin m) ℚ) :
    Lam (fun _ => mom c α β) (Xall m * P) = κ ^ m * Lam (fun _ => mom c α' β) P := by
  unfold Xall
  rw [Lam_prod_X, ← Lam_smul_const]
  refine Lam_congr _ _ (fun i k => ?_) P
  rw [if_pos (Finset.mem_univ i), hα', hκ]
  exact mom_alpha c α β k

theorem Lam_all_u' (m : ℕ) (c α β β' κ : ℚ) (hαβ : 0 < α + β) (hβ' : β' = β + 1)
    (hκ : κ = c * β / (α + β)) (P : MvPolynomial (Fin m) ℚ) :
    Lam (fun _ => mom c α β) ((∏ i, uu m c i) * P) = κ ^ m * Lam (fun _ => mom c α β') P := by
  rw [Lam_all_u m c α β hαβ, hβ', hκ]

theorem Aw_eq (m : ℕ) : Aw m = C ((-1 : ℚ) ^ m) * (Xall m * ∏ i, uu m 4 i) := by
  unfold Aw Xall uu
  have h4 : (C (4 : ℚ) : MvPolynomial (Fin m) ℚ) = 4 := map_ofNat C 4
  have h : ∀ i : Fin m, ((X i : MvPolynomial (Fin m) ℚ) * (X i - 4))
      = (-1 : MvPolynomial (Fin m) ℚ) * (X i * (C 4 - X i)) := by
    intro i
    rw [h4]
    ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow, map_neg, map_one]

theorem Lam_cat (m : ℕ) (P : MvPolynomial (Fin m) ℚ) :
    Lam (fun _ => cat) P = Lam (fun _ => mom 4 (1 / 2) (3 / 2)) P :=
  Lam_congr _ _ (fun _ k => cat_eq_mom k) P

theorem E1' (m : ℕ) : Lam (fun _ => cat) (Dm m) = Sel m 1 4 (1 / 2) (3 / 2) := by
  rw [Lam_cat]
  unfold Sel
  rw [pow_one]

theorem E3' (m : ℕ) :
    Lam (fun _ => cat) (Aw m * Dm m ^ 3) = (-2) ^ m * Sel m 3 4 (3 / 2) (5 / 2) := by
  have hpoly : Aw m * Dm m ^ 3
      = C ((-1 : ℚ) ^ m) * (Xall m * ((∏ i, uu m 4 i) * Dm m ^ 3)) := by
    rw [Aw_eq]
    ring
  rw [Lam_cat, hpoly, Lam_C_mul,
    Lam_all_X m 4 (1 / 2) (3 / 2) (3 / 2) 1 (by norm_num) (by norm_num),
    Lam_all_u' m 4 (3 / 2) (3 / 2) (5 / 2) 2 (by norm_num) (by norm_num) (by norm_num)]
  unfold Sel
  have e : ((-2 : ℚ)) ^ m = (-1) ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  rw [e, one_pow, one_mul]
  ring

theorem O1' (m : ℕ) : Lam (fun _ => cat) (Dm m * Xall m) = Sel m 1 4 (3 / 2) (3 / 2) := by
  rw [Lam_cat, mul_comm,
    Lam_all_X m 4 (1 / 2) (3 / 2) (3 / 2) 1 (by norm_num) (by norm_num)]
  unfold Sel
  rw [one_pow, one_mul, pow_one]

theorem O3' (m : ℕ) :
    Lam (fun _ => cat) (Aw m * Dm m ^ 3 * Xall m ^ 3)
      = (-14) ^ m * Sel m 3 4 (9 / 2) (5 / 2) := by
  have hpoly : Aw m * Dm m ^ 3 * Xall m ^ 3
      = C ((-1 : ℚ) ^ m) * (Xall m * (Xall m * (Xall m * (Xall m
          * ((∏ i, uu m 4 i) * Dm m ^ 3))))) := by
    rw [Aw_eq]
    ring
  rw [Lam_cat, hpoly, Lam_C_mul,
    Lam_all_X m 4 (1 / 2) (3 / 2) (3 / 2) 1 (by norm_num) (by norm_num),
    Lam_all_X m 4 (3 / 2) (3 / 2) (5 / 2) 2 (by norm_num) (by norm_num),
    Lam_all_X m 4 (5 / 2) (3 / 2) (7 / 2) (5 / 2) (by norm_num) (by norm_num),
    Lam_all_X m 4 (7 / 2) (3 / 2) (9 / 2) (14 / 5) (by norm_num) (by norm_num),
    Lam_all_u' m 4 (9 / 2) (3 / 2) (5 / 2) 1 (by norm_num) (by norm_num) (by norm_num)]
  unfold Sel
  have e : ((-14 : ℚ)) ^ m = (-1) ^ m * (2 ^ m * ((5 / 2) ^ m * (14 / 5) ^ m)) := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    norm_num
  rw [e, one_pow, one_mul, one_mul]
  ring

theorem poch_three (x : ℚ) : poch x 3 = x * (x + 1) * (x + 2) := by
  unfold poch
  simp [Finset.prod_range_succ]

theorem poch_six (x : ℚ) :
    poch x 6 = x * (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) := by
  unfold poch
  simp [Finset.prod_range_succ]

theorem ev1e (N : ℕ) :
    Vc 1 N 4 (1 / 2) (3 / 2) = (-1) ^ (N + 1) * ((N : ℚ) + 2) * Uc 1 N (1 / 2) (3 / 2) := by
  simp only [Uc, Vc, one_mul, mul_one]
  induction N with
  | zero => norm_num [poch, Finset.prod_range_succ, Nat.factorial]
  | succ N ih =>
    have a2 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [show 2 * (N + 1 + 1) = 2 * (N + 1) + 1 + 1 from by ring, a2]
    rw [a2] at ih
    simp only [poch_succ, Nat.factorial_succ] at ih ⊢
    push_cast at ih ⊢
    linear_combination (16 * (-1) * (1 / 2 + ((N : ℚ) + 1)) * (3 / 2 + ((N : ℚ) + 1))
      * ((N : ℚ) + 3) * (1 / 2 + 3 / 2 + (N : ℚ))) * ih

theorem ev1o (N : ℕ) :
    Vc 1 N 4 (3 / 2) (3 / 2) = (-1) ^ (N + 1) * ((N : ℚ) + 2) * Uc 1 N (3 / 2) (3 / 2) := by
  simp only [Uc, Vc, one_mul, mul_one]
  induction N with
  | zero => norm_num [poch, Finset.prod_range_succ, Nat.factorial]
  | succ N ih =>
    have a2 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [show 2 * (N + 1 + 1) = 2 * (N + 1) + 1 + 1 from by ring, a2]
    rw [a2] at ih
    simp only [poch_succ, Nat.factorial_succ] at ih ⊢
    push_cast at ih ⊢
    linear_combination (16 * (-1) * (3 / 2 + ((N : ℚ) + 1)) * (3 / 2 + ((N : ℚ) + 1))
      * ((N : ℚ) + 3) * (3 / 2 + 3 / 2 + (N : ℚ))) * ih

theorem ev3e (N : ℕ) :
    2 * Vc 3 N 4 (3 / 2) (5 / 2)
      = (-1) ^ (N + 1) * ((6 * (N : ℚ) + 7) * ((N : ℚ) + 2) * (3 * (N : ℚ) + 5))
        * Uc 3 N (3 / 2) (5 / 2) := by
  simp only [Uc, Vc]
  induction N with
  | zero => norm_num [poch, Finset.prod_range_succ, Nat.factorial]
  | succ N ih =>
    have a1 : 2 * 3 * (N + 1 + 1) = 2 * 3 * (N + 1) + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have a2 : 3 * (2 * (N + 1) + 1) = 3 * (2 * N + 1) + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have a3 : 3 * (N + 1 + 1 + 1) = 3 * (N + 1 + 1) + 1 + 1 + 1 := by ring
    have a4 : 3 * (N + 1 + 1) = 3 * (N + 1) + 1 + 1 + 1 := by ring
    have a5 : 3 * (N + 1) = 3 * N + 1 + 1 + 1 := by ring
    rw [a1, a2, a3, a4, a5]
    rw [a4, a5] at ih
    simp only [poch_succ, Nat.factorial_succ] at ih ⊢
    push_cast at ih ⊢
    linear_combination (4 ^ 6 * (-1) ^ 3
      * ((3 / 2 + (3 * (N : ℚ) + 3)) * (3 / 2 + (3 * (N : ℚ) + 4)) * (3 / 2 + (3 * (N : ℚ) + 5)))
      * ((5 / 2 + (3 * (N : ℚ) + 3)) * (5 / 2 + (3 * (N : ℚ) + 4)) * (5 / 2 + (3 * (N : ℚ) + 5)))
      * ((3 * (N : ℚ) + 7) * (3 * (N : ℚ) + 8) * (3 * (N : ℚ) + 9))
      * ((3 / 2 + 5 / 2 + 3 * (N : ℚ)) * (3 / 2 + 5 / 2 + (3 * (N : ℚ) + 1))
          * (3 / 2 + 5 / 2 + (3 * (N : ℚ) + 2)))) * ih

theorem ev3o (N : ℕ) :
    14 * Vc 3 N 4 (9 / 2) (5 / 2)
      = (-1) ^ (N + 1) * ((6 * (N : ℚ) + 13) * ((N : ℚ) + 2) * (3 * (N : ℚ) + 5))
        * Uc 3 N (9 / 2) (5 / 2) := by
  simp only [Uc, Vc]
  induction N with
  | zero => norm_num [poch, Finset.prod_range_succ, Nat.factorial]
  | succ N ih =>
    have a1 : 2 * 3 * (N + 1 + 1) = 2 * 3 * (N + 1) + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have a2 : 3 * (2 * (N + 1) + 1) = 3 * (2 * N + 1) + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    have a3 : 3 * (N + 1 + 1 + 1) = 3 * (N + 1 + 1) + 1 + 1 + 1 := by ring
    have a4 : 3 * (N + 1 + 1) = 3 * (N + 1) + 1 + 1 + 1 := by ring
    have a5 : 3 * (N + 1) = 3 * N + 1 + 1 + 1 := by ring
    rw [a1, a2, a3, a4, a5]
    rw [a4, a5] at ih
    simp only [poch_succ, Nat.factorial_succ] at ih ⊢
    push_cast at ih ⊢
    linear_combination (4 ^ 6 * (-1) ^ 3
      * ((9 / 2 + (3 * (N : ℚ) + 3)) * (9 / 2 + (3 * (N : ℚ) + 4)) * (9 / 2 + (3 * (N : ℚ) + 5)))
      * ((5 / 2 + (3 * (N : ℚ) + 3)) * (5 / 2 + (3 * (N : ℚ) + 4)) * (5 / 2 + (3 * (N : ℚ) + 5)))
      * ((3 * (N : ℚ) + 7) * (3 * (N : ℚ) + 8) * (3 * (N : ℚ) + 9))
      * ((9 / 2 + 5 / 2 + 3 * (N : ℚ)) * (9 / 2 + 5 / 2 + (3 * (N : ℚ) + 1))
          * (9 / 2 + 5 / 2 + (3 * (N : ℚ) + 2)))) * ih

theorem Uc_pos (g N : ℕ) (α β : ℚ) (h : 0 < α + β) : 0 < Uc g N α β := by
  unfold Uc
  have h1 := poch_pos (α + β) h (2 * g * (N + 1))
  have h2 := poch_pos (α + β) h (g * (2 * N + 1))
  have h3 : (0 : ℚ) < (g.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos g
  positivity

theorem step_gen (N g : ℕ) (α β K mult : ℚ) (hα : 0 < α) (hβ : 0 < β)
    (E : mult * Vc g N 4 α β = K * Uc g N α β) :
    mult * Sel (N + 1 + 1) g 4 α β = Sel (N + 1) g 4 α β * K := by
  have R := ratio_all N g 4 α β (by norm_num) hα hβ
  have hU : Uc g N α β ≠ 0 := (Uc_pos g N α β (by linarith)).ne'
  apply mul_right_cancel₀ hU
  linear_combination mult * R + (Sel (N + 1) g 4 α β) * E

theorem even_main (N : ℕ) :
    Sel (N + 1) 1 4 (1 / 2) (3 / 2) ≠ 0 ∧
    (-2 : ℚ) ^ (N + 1) * Sel (N + 1) 3 4 (3 / 2) (5 / 2)
      = Sel (N + 1) 1 4 (1 / 2) (3 / 2)
        * ((∏ k ∈ Finset.range (N + 1 + 1), ((1 : ℚ) - 3 * (k : ℚ)))
          * ∏ k ∈ Finset.range (N + 1), ((6 : ℚ) * (k : ℚ) + 1)) := by
  induction N with
  | zero =>
    rw [Sel_one, Sel_one]
    constructor
    · norm_num
    · norm_num [Finset.prod_range_succ]
  | succ N ih =>
    obtain ⟨hne, ih⟩ := ih
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    have a1 := step_gen N 1 (1 / 2) (3 / 2) ((-1) ^ (N + 1) * ((N : ℚ) + 2)) 1
      (by norm_num) (by norm_num) (by rw [one_mul]; exact ev1e N)
    have a3 := step_gen N 3 (3 / 2) (5 / 2)
      ((-1) ^ (N + 1) * ((6 * (N : ℚ) + 7) * ((N : ℚ) + 2) * (3 * (N : ℚ) + 5))) 2
      (by norm_num) (by norm_num) (ev3e N)
    rw [one_mul] at a1
    constructor
    · rw [a1]
      have h2 : (N : ℚ) + 2 ≠ 0 := by linarith
      exact mul_ne_zero hne (mul_ne_zero (pow_ne_zero _ (by norm_num)) h2)
    · rw [Finset.prod_range_succ (fun k : ℕ => (1 : ℚ) - 3 * (k : ℚ)) (N + 1 + 1),
        Finset.prod_range_succ (fun k : ℕ => (6 : ℚ) * (k : ℚ) + 1) (N + 1), a1]
      push_cast
      linear_combination (-(-2 : ℚ) ^ (N + 1)) * a3
        - ((-1) ^ (N + 1) * ((6 * (N : ℚ) + 7) * ((N : ℚ) + 2) * (3 * (N : ℚ) + 5))) * ih

theorem odd_main (N : ℕ) :
    Sel (N + 1) 1 4 (3 / 2) (3 / 2) ≠ 0 ∧
    (-14 : ℚ) ^ (N + 1) * Sel (N + 1) 3 4 (9 / 2) (5 / 2)
      = Sel (N + 1) 1 4 (3 / 2) (3 / 2)
        * ((∏ k ∈ Finset.range (N + 1 + 1), ((1 : ℚ) - 3 * (k : ℚ)))
          * ∏ k ∈ Finset.range (N + 1 + 1), ((6 : ℚ) * (k : ℚ) + 1)) := by
  induction N with
  | zero =>
    rw [Sel_one, Sel_one]
    constructor
    · norm_num
    · norm_num [Finset.prod_range_succ]
  | succ N ih =>
    obtain ⟨hne, ih⟩ := ih
    have hN : (0 : ℚ) ≤ N := Nat.cast_nonneg N
    have a1 := step_gen N 1 (3 / 2) (3 / 2) ((-1) ^ (N + 1) * ((N : ℚ) + 2)) 1
      (by norm_num) (by norm_num) (by rw [one_mul]; exact ev1o N)
    have a3 := step_gen N 3 (9 / 2) (5 / 2)
      ((-1) ^ (N + 1) * ((6 * (N : ℚ) + 13) * ((N : ℚ) + 2) * (3 * (N : ℚ) + 5))) 14
      (by norm_num) (by norm_num) (ev3o N)
    rw [one_mul] at a1
    constructor
    · rw [a1]
      have h2 : (N : ℚ) + 2 ≠ 0 := by linarith
      exact mul_ne_zero hne (mul_ne_zero (pow_ne_zero _ (by norm_num)) h2)
    · rw [Finset.prod_range_succ (fun k : ℕ => (1 : ℚ) - 3 * (k : ℚ)) (N + 1 + 1),
        Finset.prod_range_succ (fun k : ℕ => (6 : ℚ) * (k : ℚ) + 1) (N + 1 + 1), a1]
      push_cast
      linear_combination (-(-14 : ℚ) ^ (N + 1)) * a3
        - ((-1) ^ (N + 1) * ((6 * (N : ℚ) + 13) * ((N : ℚ) + 2) * (3 * (N : ℚ) + 5))) * ih

theorem even_final (N : ℕ) :
    ((OMA.S_oeis_a072888.schurCoefficientSum (N + 1 + (N + 1)) : ℤ) : ℚ)
      = (∏ k ∈ Finset.range (N + 1 + 1), ((1 : ℚ) - 3 * (k : ℚ)))
        * ∏ k ∈ Finset.range (N + 1), ((6 : ℚ) * (k : ℚ) + 1) := by
  obtain ⟨hne, h⟩ := even_main N
  have hr := even_reduction (N + 1)
  rw [E3', E1'] at hr
  apply mul_left_cancel₀ hne
  rw [← hr, h]

theorem odd_final (N : ℕ) :
    ((OMA.S_oeis_a072888.schurCoefficientSum (N + 1 + (N + 1) + 1) : ℤ) : ℚ)
      = (∏ k ∈ Finset.range (N + 1 + 1), ((1 : ℚ) - 3 * (k : ℚ)))
        * ∏ k ∈ Finset.range (N + 1 + 1), ((6 : ℚ) * (k : ℚ) + 1) := by
  obtain ⟨hne, h⟩ := odd_main N
  have hr := odd_reduction (N + 1)
  rw [O3', O1'] at hr
  apply mul_left_cancel₀ hne
  rw [← hr, h]

end OMA.AuxA072888

theorem OMA.solution : type_of% @OMA.S_oeis_a072888.main := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + m ∨ n = m + m + 1 := ⟨n / 2, by omega⟩
  rcases hm with rfl | rfl
  · obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    have h := OMA.AuxA072888.even_final N
    have e1 : (N + 1 + (N + 1)) / 2 + 1 = N + 1 + 1 := by omega
    have e2 : (N + 1 + (N + 1) - 1) / 2 + 1 = N + 1 := by omega
    rw [e1, e2]
    exact_mod_cast h
  · obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    have h := OMA.AuxA072888.odd_final N
    have e1 : (N + 1 + (N + 1) + 1) / 2 + 1 = N + 1 + 1 := by omega
    have e2 : (N + 1 + (N + 1) + 1 - 1) / 2 + 1 = N + 1 + 1 := by omega
    rw [e1, e2]
    exact_mod_cast h

