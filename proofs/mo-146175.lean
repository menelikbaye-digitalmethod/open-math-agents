import OMAStatements.S_mo_146175

/-!
Proof of eigenvalue separation of a Hermitian matrix under Gaussian perturbation (`mo-146175`).
-/

namespace OMA.P_mo_146175

open Matrix Polynomial MeasureTheory ProbabilityTheory Topology Metric

/-- Sylvester matrix of `(p, q)` of size `((n - 1) + n) × ((n - 1) + n)`.
Columns correspond to `U` (degree `< n - 1`) and `V` (degree `< n`),
so `(sylMat n p q) *ᵥ w` gives the first `(n - 1) + n` coefficients of `U * p + V * q`. -/
private noncomputable def sylMat {R : Type*} [CommRing R] (n : ℕ) (p q : R[X]) :
    Matrix (Fin ((n - 1) + n)) (Fin ((n - 1) + n)) R :=
  let e : Fin (n - 1) ⊕ Fin n ≃ Fin ((n - 1) + n) := finSumFinEquiv
  Matrix.of fun k c =>
    match e.symm c with
    | Sum.inl i => if (i : ℕ) ≤ (k : ℕ) then p.coeff ((k : ℕ) - (i : ℕ)) else 0
    | Sum.inr j => if (j : ℕ) ≤ (k : ℕ) then q.coeff ((k : ℕ) - (j : ℕ)) else 0

private noncomputable def sylDet {R : Type*} [CommRing R] (n : ℕ) (p q : R[X]) : R :=
  (sylMat n p q).det

private lemma sylMat_map {R S : Type*} [CommRing R] [CommRing S]
    (n : ℕ) (p q : R[X]) (f : R →+* S) :
    (sylMat n p q).map f = sylMat n (p.map f) (q.map f) := by
  ext k c
  dsimp [sylMat]
  cases h : finSumFinEquiv.symm c <;> simp [apply_ite f]

private lemma map_sylDet {R S : Type*} [CommRing R] [CommRing S]
    (n : ℕ) (p q : R[X]) (f : R →+* S) :
    f (sylDet n p q) = sylDet n (p.map f) (q.map f) := by
  dsimp [sylDet]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, sylMat_map]

private lemma sylMat_mulVec {R : Type*} [CommRing R] (n : ℕ) (p q : R[X])
    (w : Fin ((n - 1) + n) → R) (k : Fin ((n - 1) + n)) :
    (sylMat n p q *ᵥ w) k =
      ((∑ i : Fin (n - 1), C (w (finSumFinEquiv (Sum.inl i))) * X ^ (i : ℕ)) * p +
       (∑ j : Fin n, C (w (finSumFinEquiv (Sum.inr j))) * X ^ (j : ℕ)) * q).coeff k := by
  let e : Fin (n - 1) ⊕ Fin n ≃ Fin ((n - 1) + n) := finSumFinEquiv
  have hL :
      (sylMat n p q *ᵥ w) k =
        (∑ i : Fin (n - 1),
          (if (i : ℕ) ≤ (k : ℕ) then p.coeff ((k : ℕ) - (i : ℕ)) else 0) * w (e (Sum.inl i))) +
        (∑ j : Fin n,
          (if (j : ℕ) ≤ (k : ℕ) then q.coeff ((k : ℕ) - (j : ℕ)) else 0) * w (e (Sum.inr j))) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e]
    dsimp only [e]
    simp only [Fintype.sum_sum_type, sylMat, Matrix.of_apply, Equiv.symm_apply_apply]
  have hU :
      ((∑ i : Fin (n - 1), C (w (e (Sum.inl i))) * X ^ (i : ℕ)) * p).coeff k =
        ∑ i : Fin (n - 1),
          (if (i : ℕ) ≤ (k : ℕ) then p.coeff ((k : ℕ) - (i : ℕ)) else 0) * w (e (Sum.inl i)) := by
    rw [Finset.sum_mul]
    simp only [finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hV :
      ((∑ j : Fin n, C (w (e (Sum.inr j))) * X ^ (j : ℕ)) * q).coeff k =
        ∑ j : Fin n,
          (if (j : ℕ) ≤ (k : ℕ) then q.coeff ((k : ℕ) - (j : ℕ)) else 0) * w (e (Sum.inr j)) := by
    rw [Finset.sum_mul]
    simp only [finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [coeff_add, hU, hV, hL]

private lemma sum_C_mul_X_pow_natDegree_lt {R : Type*} [CommRing R]
    (m : ℕ) (hm : 0 < m) (c : Fin m → R) :
    (∑ i : Fin m, C (c i) * X ^ (i : ℕ)).natDegree < m := by
  by_cases hz : (∑ i : Fin m, C (c i) * X ^ (i : ℕ)) = 0
  · rw [hz, natDegree_zero]; exact hm
  · rw [natDegree_lt_iff_degree_lt hz]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr ?_
    intro i _
    exact (degree_C_mul_X_pow_le (i : ℕ) (c i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private lemma sum_C_mul_X_pow_coeff {R : Type*} [CommRing R]
    (m : ℕ) (c : Fin m → R) (i : Fin m) :
    (∑ j : Fin m, C (c j) * X ^ (j : ℕ)).coeff (i : ℕ) = c i := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Fin.val_injective.ne hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma sylDet_ne_zero_iff_separable {n : ℕ} (hn : 2 ≤ n)
    {p : ℂ[X]} (hp_monic : p.Monic) (hp_deg : p.natDegree = n) :
    sylDet n p (derivative p) ≠ 0 ↔ p.Separable := by
  rw [Polynomial.separable_def]
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hderiv_deg : (derivative p).natDegree ≤ n - 1 := by
    rw [← hp_deg]
    exact natDegree_derivative_le p
  let e : Fin (n - 1) ⊕ Fin n ≃ Fin ((n - 1) + n) := finSumFinEquiv
  constructor
  · intro hdet
    by_contra hnot
    let g := EuclideanDomain.gcd p (derivative p)
    have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p (derivative p)
    have hg_dvd_dp : g ∣ derivative p := EuclideanDomain.gcd_dvd_right p (derivative p)
    have hg_ne : g ≠ 0 := fun hz => hp_ne (by simpa [hz] using hg_dvd_p)
    have hg_not_unit : ¬IsUnit g := by
      intro hu
      apply hnot
      let u : ℂ[X]ˣ := hu.unit
      refine ⟨EuclideanDomain.gcdA p (derivative p) * ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]),
        EuclideanDomain.gcdB p (derivative p) * ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]), ?_⟩
      calc
        EuclideanDomain.gcdA p (derivative p) * ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]) * p +
            EuclideanDomain.gcdB p (derivative p) * ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]) * derivative p
            = (p * EuclideanDomain.gcdA p (derivative p) +
                derivative p * EuclideanDomain.gcdB p (derivative p)) * ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]) := by
              ring
        _ = g * ((u⁻¹ : ℂ[X]ˣ) : ℂ[X]) := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = 1 := by rw [← hu.unit_spec]; exact Units.mul_inv u
    have hg_deg_pos : 1 ≤ g.natDegree := by
      by_contra hlt
      have h0 : g.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h0
      have hc0 : c ≠ 0 := fun h0c => hg_ne (by rw [← hc, h0c, map_zero])
      exact hg_not_unit (by rw [← hc]; exact isUnit_C.mpr (Ne.isUnit hc0))
    obtain ⟨q₀, hq₀⟩ := hg_dvd_p
    obtain ⟨u₀, hu₀⟩ := hg_dvd_dp
    have hq₀_ne : q₀ ≠ 0 := fun hz => hp_ne (by rw [hq₀, hz, mul_zero])
    have hq₀_deg : q₀.natDegree < n := by
      have hsum : g.natDegree + q₀.natDegree = n := by
        rw [← hp_deg, hq₀, natDegree_mul hg_ne hq₀_ne]
      omega
    have hu₀_deg : u₀.natDegree < n - 1 := by
      by_cases hu0 : u₀ = 0
      · rw [hu0, natDegree_zero]; omega
      · have hsum : g.natDegree + u₀.natDegree = (derivative p).natDegree := by
          rw [hu₀, natDegree_mul hg_ne hu0]
        omega
    let w : Fin ((n - 1) + n) → ℂ := fun c =>
      match e.symm c with
      | Sum.inl i => u₀.coeff (i : ℕ)
      | Sum.inr j => (-q₀).coeff (j : ℕ)
    have hw_ne : w ≠ 0 := by
      intro hzw
      apply hq₀_ne
      ext k
      by_cases hk : k < n
      · have hzero := congrFun hzw (e (Sum.inr ⟨k, hk⟩))
        have hzero' : (-q₀).coeff k = 0 := by
          simpa [w, Equiv.symm_apply_apply] using hzero
        simpa using hzero'
      · have hgt : q₀.natDegree < k := by omega
        exact coeff_eq_zero_of_natDegree_lt hgt
    have hw_ker : sylMat n p (derivative p) *ᵥ w = 0 := by
      ext k
      rw [sylMat_mulVec]
      have hU_eq : (∑ i : Fin (n - 1), C (w (e (Sum.inl i))) * X ^ (i : ℕ)) = u₀ := by
        ext m
        rw [finsetSum_coeff]
        by_cases hm : m < n - 1
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · have hw_inl : w (e (Sum.inl ⟨m, hm⟩)) = u₀.coeff m := by
              dsimp only [w]
              rw [Equiv.symm_apply_apply]
            rw [coeff_C_mul_X_pow, if_pos rfl, hw_inl]
          · intro b _ hbm
            have : (b : ℕ) ≠ m := fun h => hbm (Fin.ext h)
            rw [coeff_C_mul_X_pow]
            exact if_neg (Ne.symm this)
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          exact Finset.sum_eq_zero fun b _ => by
            have : (b : ℕ) ≠ m := by omega
            rw [coeff_C_mul_X_pow]
            exact if_neg (Ne.symm this)
      have hV_eq : (∑ j : Fin n, C (w (e (Sum.inr j))) * X ^ (j : ℕ)) = -q₀ := by
        ext m
        rw [finsetSum_coeff]
        by_cases hm : m < n
        · rw [Finset.sum_eq_single ⟨m, hm⟩]
          · have hw_inr : w (e (Sum.inr ⟨m, hm⟩)) = (-q₀).coeff m := by
              dsimp only [w]
              rw [Equiv.symm_apply_apply]
            rw [coeff_C_mul_X_pow, if_pos rfl, hw_inr, coeff_neg]
          · intro b _ hbm
            have : (b : ℕ) ≠ m := fun h => hbm (Fin.ext h)
            rw [coeff_C_mul_X_pow]
            exact if_neg (Ne.symm this)
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_neg]; omega)]
          exact Finset.sum_eq_zero fun b _ => by
            have : (b : ℕ) ≠ m := by omega
            rw [coeff_C_mul_X_pow]
            exact if_neg (Ne.symm this)
      have hcomb : u₀ * p + (-q₀) * derivative p = 0 := by
        calc
          u₀ * p + (-q₀) * derivative p = u₀ * (g * q₀) - q₀ * (g * u₀) := by
            rw [← hq₀, ← hu₀]; ring
          _ = 0 := by ring
      change ((∑ i : Fin (n - 1), C (w (e (Sum.inl i))) * X ^ (i : ℕ)) * p +
          (∑ j : Fin n, C (w (e (Sum.inr j))) * X ^ (j : ℕ)) * derivative p).coeff (k : ℕ) = 0
      rw [hU_eq, hV_eq, hcomb, coeff_zero]
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_ker⟩)
  · intro hcop hdet
    obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let U : ℂ[X] := ∑ i : Fin (n - 1), C (w (e (Sum.inl i))) * X ^ (i : ℕ)
    let V : ℂ[X] := ∑ j : Fin n, C (w (e (Sum.inr j))) * X ^ (j : ℕ)
    have hU_deg : U.natDegree < n - 1 := sum_C_mul_X_pow_natDegree_lt (n - 1) (by omega) _
    have hV_deg : V.natDegree < n := sum_C_mul_X_pow_natDegree_lt n (by omega) _
    have hsum_zero : U * p + V * derivative p = 0 := by
      ext k
      by_cases hk : k < (n - 1) + n
      · have hk' := congrFun hw_ker ⟨k, hk⟩
        rw [sylMat_mulVec] at hk'
        simpa [U, V, e] using hk'
      · have hUp : (U * p).natDegree < (n - 1) + n := by
          by_cases hU0 : U = 0
          · rw [hU0, zero_mul, natDegree_zero]; omega
          · rw [natDegree_mul hU0 hp_ne, hp_deg]; omega
        have hVq : (V * derivative p).natDegree < (n - 1) + n := by
          by_cases hV0 : V = 0
          · rw [hV0, zero_mul, natDegree_zero]; omega
          · by_cases hdp0 : derivative p = 0
            · rw [hdp0, mul_zero, natDegree_zero]; omega
            · rw [natDegree_mul hV0 hdp0]; omega
        rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
          coeff_eq_zero_of_natDegree_lt (by omega), add_zero, coeff_zero]
    have hp_dvd_Vp : p ∣ V * derivative p := by
      refine ⟨-U, ?_⟩
      calc
        V * derivative p = -(U * p) := eq_neg_of_add_eq_zero_right hsum_zero
        _ = p * -U := by ring
    have hp_dvd_V : p ∣ V := hcop.dvd_of_dvd_mul_right hp_dvd_Vp
    have hV0 : V = 0 := by
      rcases hp_dvd_V with ⟨q, hVq⟩
      rw [hVq] at hV_deg
      by_cases hq0 : q = 0
      · simp [hVq, hq0]
      · have hdeg : (p * q).natDegree = p.natDegree + q.natDegree := natDegree_mul hp_ne hq0
        omega
    have hU0 : U = 0 := by
      have hUp : U * p = 0 := by simpa [hV0] using hsum_zero
      exact (mul_eq_zero.mp hUp).resolve_right hp_ne
    apply hw_ne
    ext c
    rcases h : e.symm c with i | j
    · have hci : c = e (Sum.inl i) := by rw [← h, Equiv.apply_symm_apply]
      rw [hci]
      have hc := sum_C_mul_X_pow_coeff (n - 1) (fun t => w (e (Sum.inl t))) i
      change U.coeff (i : ℕ) = w (e (Sum.inl i)) at hc
      rw [hU0, coeff_zero] at hc
      exact hc.symm
    · have hcj : c = e (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
      rw [hcj]
      have hc := sum_C_mul_X_pow_coeff n (fun t => w (e (Sum.inr t))) j
      change V.coeff (j : ℕ) = w (e (Sum.inr j)) at hc
      rw [hV0, coeff_zero] at hc
      exact hc.symm

private lemma separable_smul_charpoly {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} (hc : c ≠ 0) (hsep : B.charpoly.Separable) :
    (c • B).charpoly.Separable := by
  have hsplits : B.charpoly.Splits := IsAlgClosed.splits B.charpoly
  have hmonic : B.charpoly.Monic := Matrix.charpoly_monic B
  have hprod : B.charpoly = (B.charpoly.roots.map fun a => X - C a).prod :=
    hsplits.eq_prod_roots_of_monic hmonic
  have hnodup : B.charpoly.roots.Nodup := Polynomial.nodup_roots hsep
  have hchar : (c • B).charpoly =
      (B.charpoly.roots.map fun a => X - C (c * a)).prod := by
    have hdeg_card : B.charpoly.roots.card = n := by
      have hdeg := (Matrix.charpoly_natDegree_eq_dim B).trans (Fintype.card_fin n)
      rw [← hsplits.natDegree_eq_card_roots, hdeg]
    have hcomp :
        ((c • B).charpoly).comp (C c * X) = C (c ^ n) * B.charpoly := by
      rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_compRingHom_apply,
        RingHom.map_det, RingHom.mapMatrix_apply]
      have hmat :
          (c • B).charmatrix.map (Polynomial.compRingHom (C c * X)) =
            (C c) • B.charmatrix := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.map_apply, Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
            Polynomial.coe_compRingHom_apply, sub_comp, X_comp, C_comp]
          rw [map_mul]
          ring
        · simp only [Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply,
            smul_eq_mul, Polynomial.coe_compRingHom_apply, neg_comp, C_comp]
          rw [map_mul]
          ring
      rw [hmat, Matrix.det_smul, Fintype.card_fin, ← map_pow]
    have hprod_eval :
        (C (c ^ n) * (B.charpoly.roots.map fun a => X - C a).prod) =
          ((B.charpoly.roots.map fun a => X - C (c * a)).prod).comp (C c * X) := by
      rw [← Polynomial.coe_compRingHom_apply, map_multiset_prod]
      have hmap :
          (B.charpoly.roots.map fun a => X - C (c * a)).map
              (Polynomial.compRingHom (C c * X)) =
            B.charpoly.roots.map fun a => C c * (X - C a) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun a _ => ?_
        simp only [Function.comp_apply, Polynomial.coe_compRingHom_apply, sub_comp, X_comp, C_comp]
        rw [map_mul]
        ring
      rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        hdeg_card, ← map_pow]
    have heq_comp : ((c • B).charpoly).comp (C c * X) =
        ((B.charpoly.roots.map fun a => X - C (c * a)).prod).comp (C c * X) := by
      rw [hcomp]
      conv_lhs => rw [hprod]
      exact hprod_eval
    have hmul_inj : Function.Injective (fun q : ℂ[X] => q.comp (C c * X)) := by
      intro q₁ q₂ hq
      ext k
      have hcoeff := congrArg (fun q : ℂ[X] => q.coeff k) hq
      simp only [comp_C_mul_X_coeff] at hcoeff
      exact mul_right_cancel₀ (pow_ne_zero k hc) hcoeff
    exact hmul_inj heq_comp
  rw [hchar]
  have hprod_fin :
      (B.charpoly.roots.map fun a => X - C (c * a)).prod =
        ∏ a ∈ B.charpoly.roots.toFinset, (X - C (c * a)) := by
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    simp [Multiset.dedup_eq_self.mpr hnodup]
  rw [hprod_fin, Polynomial.separable_prod_X_sub_C_iff']
  intro a _ b _ hab
  exact mul_left_cancel₀ hc hab

private lemma exists_good_perturbation {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin n × Fin n → ℝ,
      sylDet n
        (A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ))).charpoly
        (derivative (A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ))).charpoly) ≠ 0 := by
  let D₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i : Fin n => (i : ℂ))
  have hD₀_char : D₀.charpoly = ∏ i : Fin n, (X - C (i : ℂ)) := by
    simp [D₀, Matrix.charpoly_diagonal]
  have hD₀_sep : D₀.charpoly.Separable := by
    rw [hD₀_char, Polynomial.separable_prod_X_sub_C_iff]
    intro i j hij
    exact Fin.val_injective (Nat.cast_injective hij)
  let P_t : Matrix (Fin n) (Fin n) (ℂ[X]) :=
    Matrix.of (fun i j => X * C (A i j) + C (D₀ i j))
  let R : ℂ[X] := sylDet n P_t.charpoly (derivative P_t.charpoly)
  have hR_eval : ∀ t : ℂ,
      R.eval t = sylDet n (t • A + D₀).charpoly (derivative (t • A + D₀).charpoly) := by
    intro t
    rw [← Polynomial.coe_evalRingHom t]
    change (evalRingHom t) (sylDet n P_t.charpoly (derivative P_t.charpoly)) = _
    rw [map_sylDet, ← Polynomial.derivative_map]
    have hmap : P_t.charpoly.map (evalRingHom t) = (t • A + D₀).charpoly := by
      rw [← Matrix.charpoly_map]
      congr 1
      ext i j
      simp [P_t]
      ring
    rw [hmap]
  have hR0 : R.eval 0 ≠ 0 := by
    rw [hR_eval 0, zero_smul, zero_add]
    exact (sylDet_ne_zero_iff_separable hn (Matrix.charpoly_monic D₀)
      ((Matrix.charpoly_natDegree_eq_dim D₀).trans (Fintype.card_fin n))).mpr hD₀_sep
  have hR_ne : R ≠ 0 := fun hz => hR0 (by rw [hz, eval_zero])
  have hfin : (Set.Infinite { s : ℝ | 0 < s ∧ R.eval ((ε * s : ℝ) : ℂ)⁻¹ = 0 }) → False := by
    intro hinf
    have hsub : (fun s : ℝ => ((ε * s : ℝ) : ℂ)⁻¹) '' { s : ℝ | 0 < s ∧ R.eval ((ε * s : ℝ) : ℂ)⁻¹ = 0 } ⊆
        (R.roots.toFinset : Set ℂ) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset]
      exact (mem_roots hR_ne).mpr hs.2
    have hinj : Set.InjOn (fun s : ℝ => ((ε * s : ℝ) : ℂ)⁻¹) { s : ℝ | 0 < s ∧ R.eval ((ε * s : ℝ) : ℂ)⁻¹ = 0 } := by
      intro s₁ hs₁ s₂ hs₂ heq
      have heq' : ((ε * s₁ : ℝ) : ℂ)⁻¹ = ((ε * s₂ : ℝ) : ℂ)⁻¹ := heq
      have heq'' := inv_inj.mp heq'
      have heqR : ε * s₁ = ε * s₂ := Complex.ofReal_injective heq''
      exact mul_left_cancel₀ hε.ne' heqR
    exact (R.roots.toFinset.finite_toSet.subset hsub).not_infinite (hinf.image hinj)
  have hex : ∃ s : ℝ, 0 < s ∧ R.eval ((ε * s : ℝ) : ℂ)⁻¹ ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hfin
    refine Set.Infinite.mono (fun s hs => ⟨hs, hno s hs⟩) (Set.Ioi_infinite 0)
  obtain ⟨s, hs_pos, hs_ne⟩ := hex
  let x : Fin n × Fin n → ℝ := fun p => if p.1 = p.2 then s * (p.1 : ℝ) else 0
  refine ⟨x, ?_⟩
  have hG : Matrix.of (fun i j => (x (i, j) : ℂ)) = (s : ℂ) • D₀ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [x, D₀]
    · simp [x, D₀, hij]
  let c : ℂ := ((ε * s : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hε.ne' hs_pos.ne')
  have hM_eq : A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ)) = c • (c⁻¹ • A + D₀) := by
    rw [hG, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
    congr 2
    simp [c, Complex.ofReal_mul]
  rw [hM_eq]
  rw [sylDet_ne_zero_iff_separable hn (Matrix.charpoly_monic _)
    ((Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin n))]
  refine separable_smul_charpoly hc_ne ?_
  rw [← sylDet_ne_zero_iff_separable hn (Matrix.charpoly_monic _)
    ((Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin n)),
    ← hR_eval c⁻¹]
  simpa [c] using hs_ne

private lemma mvPoly_continuous_eval {σ : Type*} (P : MvPolynomial σ ℂ) :
    Continuous (fun y : σ → ℂ => P.eval y) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

private lemma mvPoly_eval_finSuccEquiv {N : ℕ} (P : MvPolynomial (Fin (N + 1)) ℂ)
    (t : ℂ) (y : Fin N → ℂ) :
    MvPolynomial.eval (Fin.cons t y) P =
      ((MvPolynomial.finSuccEquiv ℂ N P).map (MvPolynomial.eval y)).eval t := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      simp [MvPolynomial.finSuccEquiv_X_succ]

private lemma pi_gaussian_mvPoly_zero_eq_zero :
    ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℂ),
      (∃ x : Fin N → ℝ, P.eval (fun i => (x i : ℂ)) ≠ 0) →
      Measure.pi (fun _ : Fin N => gaussianReal 0 1)
        { x : Fin N → ℝ | P.eval (fun i => (x i : ℂ)) = 0 } = 0
  | 0, P, hP => by
    obtain ⟨x₀, hx₀⟩ := hP
    have hemp : { x : Fin 0 → ℝ | P.eval (fun i => (x i : ℂ)) = 0 } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have : x = x₀ := Subsingleton.elim _ _
      rw [this]
      exact hx₀
    rw [hemp, measure_empty]
  | N + 1, P, hP => by
    obtain ⟨x₀, hx₀⟩ := hP
    let Q := MvPolynomial.finSuccEquiv ℂ N P
    have hx_eq : ∀ x : Fin (N + 1) → ℝ,
        (fun i : Fin (N + 1) => (x i : ℂ)) =
          Fin.cons ((x 0 : ℝ) : ℂ) (fun j : Fin N => (x j.succ : ℂ)) := by
      intro x; ext i; refine Fin.cases rfl (fun _ => rfl) i
    have hQ_ne : ∃ k : ℕ, (Q.coeff k).eval (fun j : Fin N => (x₀ j.succ : ℂ)) ≠ 0 := by
      by_contra hno
      push Not at hno
      have hzero : Q.map (MvPolynomial.eval (fun j : Fin N => (x₀ j.succ : ℂ))) = 0 := by
        ext k
        simp [hno k]
      apply hx₀
      rw [hx_eq x₀, mvPoly_eval_finSuccEquiv, hzero, eval_zero]
    obtain ⟨k, hk_ne⟩ := hQ_ne
    let ν : Measure ℝ := gaussianReal 0 1
    let μN : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N => ν)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (N + 1) => ν)) (ν.prod μN) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) => ν) 0
    let Z : Set (Fin (N + 1) → ℝ) := { x | P.eval (fun i => (x i : ℂ)) = 0 }
    let Z' : Set (ℝ × (Fin N → ℝ)) :=
      { p | ((Q.map (MvPolynomial.eval (fun j => (p.2 j : ℂ)))).eval (p.1 : ℂ)) = 0 }
    have hZ_pre : Z = e ⁻¹' Z' := by
      ext x
      simp only [Z, Z', Set.mem_preimage, Set.mem_ofPred_eq, e]
      rw [hx_eq x, mvPoly_eval_finSuccEquiv]
      rfl
    have hZ'_meas : MeasurableSet Z' := by
      have hcont : Continuous (fun p : ℝ × (Fin N → ℝ) =>
          ((Q.map (MvPolynomial.eval (fun j => (p.2 j : ℂ)))).eval (p.1 : ℂ))) := by
        have hpoly : ∀ p : ℝ × (Fin N → ℝ),
            ((Q.map (MvPolynomial.eval (fun j => (p.2 j : ℂ)))).eval (p.1 : ℂ)) =
              ∑ d ∈ Finset.range (Q.natDegree + 1),
                (Q.coeff d).eval (fun j => (p.2 j : ℂ)) * (p.1 : ℂ) ^ d := by
          intro p
          rw [eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
          refine Finset.sum_congr rfl fun d _ => ?_
          simp
        simp_rw [hpoly]
        refine continuous_finsetSum _ fun d _ => Continuous.mul ?_ ?_
        · exact (mvPoly_continuous_eval (Q.coeff d)).comp
            (continuous_pi fun j => Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd))
        · exact (Complex.continuous_ofReal.comp continuous_fst).pow d
      exact isClosed_eq hcont continuous_const |>.measurableSet
    change (Measure.pi fun _ : Fin (N + 1) => ν) Z = 0
    rw [hZ_pre, hmp.measure_preimage hZ'_meas.nullMeasurableSet]
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hZ'_meas,
      Measure.measure_prod_null (measurable_swap hZ'_meas)]
    have hZk_null : μN { y : Fin N → ℝ | (Q.coeff k).eval (fun j => (y j : ℂ)) = 0 } = 0 :=
      pi_gaussian_mvPoly_zero_eq_zero N (Q.coeff k) ⟨fun j => x₀ j.succ, hk_ne⟩
    have hZk_ae : ∀ᵐ y ∂μN, (Q.coeff k).eval (fun j => (y j : ℂ)) ≠ 0 := by
      rw [ae_iff]
      convert hZk_null using 2
      ext y
      simp
    filter_upwards [hZk_ae] with y hy_ne
    let qy : ℂ[X] := Q.map (MvPolynomial.eval (fun j => (y j : ℂ)))
    have hqy_ne : qy ≠ 0 := by
      intro hz
      have := congrArg (fun p : ℂ[X] => p.coeff k) hz
      simp [qy] at this
      exact hy_ne this
    have hfin_pre : { t : ℝ | qy.eval (t : ℂ) = 0 } ⊆ ((fun t : ℝ => (t : ℂ)) ⁻¹' (qy.roots.toFinset : Set ℂ)) := by
      intro t ht
      rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
      exact (mem_roots hqy_ne).mpr ht
    have hfin : Set.Finite { t : ℝ | qy.eval (t : ℂ) = 0 } :=
      (qy.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset hfin_pre
    have hvol : volume { t : ℝ | qy.eval (t : ℂ) = 0 } = 0 := hfin.measure_zero volume
    have hac : ν ≪ volume := gaussianReal_absolutelyContinuous 0 one_ne_zero
    exact hac hvol

end OMA.P_mo_146175

open OMA.S_mo_146175 OMA.P_mo_146175 Matrix Polynomial MeasureTheory ProbabilityTheory Topology Metric in
theorem OMA.solution : type_of% @OMA.S_mo_146175.main := by
  intro n A _ ε hε δ hδ
  by_cases hn2 : n < 2
  · refine ⟨1, one_pos, ?_⟩
    have hle : (Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 1))
        { x : Fin n × Fin n → ℝ |
          ∃ eigs : Fin n → ℂ,
            (A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ))).charpoly =
              ∏ i : Fin n, (X - C (eigs i)) ∧
            ∀ i j : Fin n, i ≠ j → (1 : ℝ) ≤ dist (eigs i) (eigs j) } = 1 := by
      have huniv :
          { x : Fin n × Fin n → ℝ |
            ∃ eigs : Fin n → ℂ,
              (A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ))).charpoly =
                ∏ i : Fin n, (X - C (eigs i)) ∧
              ∀ i j : Fin n, i ≠ j → (1 : ℝ) ≤ dist (eigs i) (eigs j) } = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        let M := A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ))
        rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
        · refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i⟩
          rw [Finset.univ_eq_empty, Finset.prod_empty]
          exact Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _)
            ((Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin 0))
        · have hdeg1 : M.charpoly.natDegree = 1 := Matrix.charpoly_natDegree_eq_dim M
          have hmon : M.charpoly.Monic := Matrix.charpoly_monic M
          refine ⟨fun _ => -M.charpoly.coeff 0, ?_, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
          change M.charpoly = ∏ i : Fin 1, (X - C (-M.charpoly.coeff 0))
          rw [Fin.prod_univ_one]
          ext k
          rcases k with _ | _ | k
          · simp
          · have hc1 : M.charpoly.coeff M.charpoly.natDegree = 1 := hmon.leadingCoeff
            rw [hdeg1] at hc1
            simp [hc1]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega : M.charpoly.natDegree < k + 2)]
            simp [coeff_X]
      rw [huniv, measure_univ]
    rw [hle]
    exact tsub_le_self
  · push Not at hn2
    let μ : Measure (Fin n × Fin n → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
    let M : (Fin n × Fin n → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
      fun x => A + (ε : ℂ) • Matrix.of (fun i j => (x (i, j) : ℂ))
    let D_fn : (Fin n × Fin n → ℝ) → ℂ :=
      fun x => sylDet n (M x).charpoly (derivative (M x).charpoly)
    let eIdx : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
    let G_mv : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) ℂ) :=
      Matrix.of (fun i j => MvPolynomial.X (eIdx (i, j)))
    let M_mv : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) ℂ) :=
      A.map MvPolynomial.C + (MvPolynomial.C (ε : ℂ) : MvPolynomial (Fin (n * n)) ℂ) • G_mv
    let P_mv : MvPolynomial (Fin (n * n)) ℂ := sylDet n M_mv.charpoly (derivative M_mv.charpoly)
    have hP_eval : ∀ x : Fin n × Fin n → ℝ,
        P_mv.eval (fun k => (x (eIdx.symm k) : ℂ)) = D_fn x := by
      intro x
      let φ := MvPolynomial.eval (fun k : Fin (n * n) => (x (eIdx.symm k) : ℂ))
      change φ (sylDet n M_mv.charpoly (derivative M_mv.charpoly)) = D_fn x
      have hM_eq : M_mv.map φ = M x := by
        ext i j
        simp [φ, M_mv, G_mv, M]
      rw [map_sylDet, ← Polynomial.derivative_map, ← Matrix.charpoly_map, hM_eq]
    obtain ⟨x₀, hx₀⟩ := exists_good_perturbation hn2 A hε
    have hP_ne : ∃ y : Fin (n * n) → ℝ, P_mv.eval (fun k => (y k : ℂ)) ≠ 0 := by
      refine ⟨fun k => x₀ (eIdx.symm k), ?_⟩
      rw [hP_eval]
      exact hx₀
    have hnull_pi : Measure.pi (fun _ : Fin (n * n) => gaussianReal 0 1)
        { y : Fin (n * n) → ℝ | P_mv.eval (fun k => (y k : ℂ)) = 0 } = 0 :=
      pi_gaussian_mvPoly_zero_eq_zero (n * n) P_mv hP_ne
    have hmp_idx : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx)
        μ (Measure.pi (fun _ : Fin (n * n) => gaussianReal 0 1)) :=
      measurePreserving_piCongrLeft (fun _ : Fin (n * n) => gaussianReal 0 1) eIdx
    have hD_null : μ { x : Fin n × Fin n → ℝ | D_fn x = 0 } = 0 := by
      have hpre : { x : Fin n × Fin n → ℝ | D_fn x = 0 } =
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx) ⁻¹'
            { y : Fin (n * n) → ℝ | P_mv.eval (fun k => (y k : ℂ)) = 0 } := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        have hev : (fun k : Fin (n * n) => (x (eIdx.symm k) : ℂ)) =
            fun k => ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) eIdx) x k : ℂ) := by
          ext k
          simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [← hP_eval x, hev]
      have hmeas : MeasurableSet { y : Fin (n * n) → ℝ | P_mv.eval (fun k => (y k : ℂ)) = 0 } := by
        have hcont : Continuous (fun y : Fin (n * n) → ℝ => P_mv.eval (fun k => (y k : ℂ))) :=
          (mvPoly_continuous_eval P_mv).comp
            (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply k))
        exact isClosed_eq hcont continuous_const |>.measurableSet
      rw [hpre, hmp_idx.measure_preimage hmeas.nullMeasurableSet, hnull_pi]
    have hD_cont : Continuous D_fn := by
      have heq : D_fn = fun x => P_mv.eval (fun k => (x (eIdx.symm k) : ℂ)) := by
        ext x; exact (hP_eval x).symm
      rw [heq]
      exact (mvPoly_continuous_eval P_mv).comp
        (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply (eIdx.symm k)))
    let U : ℕ → Set (Fin n × Fin n → ℝ) := fun k =>
      { x | ‖x‖ < (k : ℝ) ∧ (1 : ℝ) / ((k : ℝ) + 1) < ‖D_fn x‖ }
    have hU_mono : Monotone U := by
      intro a b hab x hx
      refine ⟨hx.1.trans_le (Nat.cast_le.mpr hab), ?_⟩
      have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ (1 : ℝ) / ((a : ℝ) + 1) := by
        gcongr
      exact hle.trans_lt hx.2
    have hU_union : (⋃ k : ℕ, U k) = { x | D_fn x ≠ 0 } := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, U]
      constructor
      · rintro ⟨k, _, hk⟩
        intro hz
        rw [hz, norm_zero] at hk
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      · intro hne
        have hpos : 0 < ‖D_fn x‖ := norm_pos_iff.mpr hne
        obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖x‖
        obtain ⟨k₂, hk₂⟩ := exists_nat_gt (1 / ‖D_fn x‖)
        refine ⟨max k₁ k₂, hk₁.trans_le (Nat.cast_le.mpr (le_max_left _ _)), ?_⟩
        have h2 : 1 / ‖D_fn x‖ < ((max k₁ k₂ : ℕ) : ℝ) + 1 := by
          have : (k₂ : ℝ) ≤ ((max k₁ k₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
          linarith
        rw [div_lt_iff₀ hpos] at h2
        rw [div_lt_iff₀ (by positivity)]
        linarith
    have h_tendsto : Filter.Tendsto (fun k : ℕ => μ (U k)) Filter.atTop (𝓝 (μ (⋃ k : ℕ, U k))) :=
      tendsto_measure_iUnion_atTop hU_mono
    have hunion_one : μ (⋃ k : ℕ, U k) = 1 := by
      rw [hU_union]
      have hcompl : { x : Fin n × Fin n → ℝ | D_fn x ≠ 0 } = { x | D_fn x = 0 }ᶜ := rfl
      have hmeas : MeasurableSet { x : Fin n × Fin n → ℝ | D_fn x = 0 } :=
        (isClosed_eq hD_cont continuous_const).measurableSet
      rw [hcompl, prob_compl_eq_one_iff₀ hmeas.nullMeasurableSet]
      exact hD_null
    rw [hunion_one] at h_tendsto
    have hδ_lt : 1 - ENNReal.ofReal δ < 1 := by
      by_cases hle1 : 1 ≤ ENNReal.ofReal δ
      · rw [tsub_eq_zero_of_le hle1]; exact zero_lt_one
      · exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨k, hk_prob⟩ := (h_tendsto.eventually (Ioi_mem_nhds hδ_lt)).exists
    let K : Set (Fin n × Fin n → ℝ) :=
      { x | ‖x‖ ≤ (k : ℝ) ∧ (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖D_fn x‖ }
    have hUK : U k ⊆ K := fun x hx => ⟨hx.1.le, hx.2.le⟩
    have hK_cpt : IsCompact K := by
      have hclosed : IsClosed { x : Fin n × Fin n → ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖D_fn x‖ } :=
        isClosed_le continuous_const hD_cont.norm
      have hball : K = closedBall (0 : Fin n × Fin n → ℝ) (k : ℝ) ∩
          { x | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖D_fn x‖ } := by
        ext x; simp [K, dist_zero_right]
      rw [hball]
      exact (isCompact_closedBall _ _).inter_right hclosed
    have hsplit_eigs : ∀ x : Fin n × Fin n → ℝ, ∃ eigs : Fin n → ℂ,
        (M x).charpoly = ∏ i : Fin n, (X - C (eigs i)) := by
      intro x
      have hsp : (M x).charpoly.Splits := IsAlgClosed.splits (M x).charpoly
      have hmon : (M x).charpoly.Monic := Matrix.charpoly_monic (M x)
      have hcard : (M x).charpoly.roots.card = n := by
        have hdeg := (Matrix.charpoly_natDegree_eq_dim (M x)).trans (Fintype.card_fin n)
        rw [← hsp.natDegree_eq_card_roots, hdeg]
      have hlen : (M x).charpoly.roots.toList.length = n := by
        simpa [Multiset.length_toList] using hcard
      let eigs : Fin n → ℂ := fun i =>
        (M x).charpoly.roots.toList.get ⟨i.1, by omega⟩
      refine ⟨eigs, ?_⟩
      rw [hsp.eq_prod_roots_of_monic hmon]
      have hprod_list :
          ((M x).charpoly.roots.map fun a => X - C a).prod =
            ((M x).charpoly.roots.toList.map fun a => X - C a).prod := by
        conv_lhs => rw [← Multiset.coe_toList (M x).charpoly.roots]
        simp
      rw [hprod_list]
      symm
      calc
        ∏ i : Fin n, (X - C (eigs i))
            = ∏ i : Fin (M x).charpoly.roots.toList.length,
                (X - C ((M x).charpoly.roots.toList.get i)) := by
              refine Finset.prod_bij (fun i _ => ⟨i.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
                (fun i j _ _ h => Fin.ext (Fin.mk.inj h))
                (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        _ = ((M x).charpoly.roots.toList.map fun a => X - C a).prod := by
              rw [← List.prod_ofFn]
              congr 1
              apply List.ext_get
              · simp
              · intro i h1 h2; simp
    let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, (‖A i j‖ + ε * (k : ℝ))
    have hB_bound : ∀ x ∈ K, ∀ eigs : Fin n → ℂ,
        (M x).charpoly = ∏ i : Fin n, (X - C (eigs i)) → ∀ i : Fin n, ‖eigs i‖ ≤ B := by
      intro x hx eigs heigs i
      have hroot : (M x).charpoly.IsRoot (eigs i) := by
        rw [IsRoot, heigs, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hdet0 : (scalar (Fin n) (eigs i) - M x).det = 0 := by
        rw [← Matrix.eval_charpoly]
        exact hroot
      obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image Finset.univ (fun r : Fin n => ‖v r‖)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hv_pos : 0 < ‖v r‖ := by
        by_contra hle
        apply hv_ne
        ext t
        have : ‖v t‖ ≤ 0 := (hr_max t (Finset.mem_univ t)).trans (not_lt.mp hle)
        exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
      have hrow : (M x *ᵥ v) r = eigs i * v r := by
        have h0 := congrFun hv_ker r
        simp only [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.zero_apply,
          Matrix.scalar_apply] at h0
        exact (sub_eq_zero.mp (by simpa using h0)).symm
      have hnorm_row : ‖eigs i‖ * ‖v r‖ ≤ (∑ j : Fin n, ‖M x r j‖) * ‖v r‖ := by
        calc
          ‖eigs i‖ * ‖v r‖ = ‖eigs i * v r‖ := (norm_mul _ _).symm
          _ = ‖(M x *ᵥ v) r‖ := by rw [hrow]
          _ = ‖∑ j : Fin n, M x r j * v j‖ := rfl
          _ ≤ ∑ j : Fin n, ‖M x r j * v j‖ := norm_sum_le _ _
          _ = ∑ j : Fin n, ‖M x r j‖ * ‖v j‖ := by simp
          _ ≤ ∑ j : Fin n, ‖M x r j‖ * ‖v r‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact mul_le_mul_of_nonneg_left (hr_max j (Finset.mem_univ j)) (norm_nonneg _)
          _ = (∑ j : Fin n, ‖M x r j‖) * ‖v r‖ := (Finset.sum_mul _ _ _).symm
      have hM_sum : ∑ j : Fin n, ‖M x r j‖ ≤ B := by
        have hrow_le : ∑ j : Fin n, ‖M x r j‖ ≤ ∑ j : Fin n, (‖A r j‖ + ε * (k : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hx_entry : ‖x (r, j)‖ ≤ (k : ℝ) := (norm_le_pi_norm x (r, j)).trans hx.1
          calc
            ‖M x r j‖ = ‖A r j + (ε : ℂ) * (x (r, j) : ℂ)‖ := rfl
            _ ≤ ‖A r j‖ + ‖(ε : ℂ) * (x (r, j) : ℂ)‖ := norm_add_le _ _
            _ = ‖A r j‖ + ε * ‖x (r, j)‖ := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.le]
            _ ≤ ‖A r j‖ + ε * (k : ℝ) := by gcongr
        exact hrow_le.trans (Finset.single_le_sum (f := fun i => ∑ j : Fin n, (‖A i j‖ + ε * (k : ℝ)))
          (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ r))
      exact le_trans (le_of_mul_le_mul_right hnorm_row hv_pos) hM_sum
    have hgap_exists : ∃ f : ℝ, 0 < f ∧ ∀ x ∈ K, ∃ eigs : Fin n → ℂ,
        (M x).charpoly = ∏ i : Fin n, (X - C (eigs i)) ∧
        ∀ i j : Fin n, i ≠ j → f ≤ dist (eigs i) (eigs j) := by
      by_contra hno
      push Not at hno
      have hbad_m : ∀ m : ℕ, ∃ x ∈ K, ∃ eigs : Fin n → ℂ,
          (M x).charpoly = ∏ i : Fin n, (X - C (eigs i)) ∧
          ∃ i j : Fin n, i ≠ j ∧ dist (eigs i) (eigs j) < (1 : ℝ) / ((m : ℝ) + 1) := by
        intro m
        obtain ⟨x, hx, hnot⟩ := hno (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨eigs, heigs⟩ := hsplit_eigs x
        exact ⟨x, hx, eigs, heigs, hnot eigs heigs⟩
      choose xm hxm_K eigsm heigsm im jm hijm hdistm using hbad_m
      let P_set : Set ((Fin n × Fin n → ℝ) × (Fin n → ℂ)) :=
        K ×ˢ Set.pi Set.univ (fun _ : Fin n => closedBall (0 : ℂ) B)
      have hP_cpt : IsCompact P_set :=
        hK_cpt.prod (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)
      have hmem_P : ∀ m : ℕ, (xm m, eigsm m) ∈ P_set := fun m =>
        ⟨hxm_K m, fun i _ => mem_closedBall_zero_iff.mpr (hB_bound (xm m) (hxm_K m) (eigsm m) (heigsm m) i)⟩
      obtain ⟨⟨x_lim, eigs_lim⟩, hx_lim_mem, φ, hφ_mono, hφ_lim⟩ :=
        hP_cpt.tendsto_subseq hmem_P
      have hφ_x : Filter.Tendsto (fun m => xm (φ m)) Filter.atTop (𝓝 x_lim) :=
        continuous_fst.continuousAt.tendsto.comp hφ_lim
      have hφ_eigs : Filter.Tendsto (fun m => eigsm (φ m)) Filter.atTop (𝓝 eigs_lim) :=
        continuous_snd.continuousAt.tendsto.comp hφ_lim
      have hex_pair : ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧
          ∃ᶠ m in Filter.atTop, im (φ m) = i₀ ∧ jm (φ m) = j₀ := by
        have hfreq : ∃ p : Fin n × Fin n,
            ∃ᶠ m in Filter.atTop, (im (φ m), jm (φ m)) = p := by
          by_contra hno_freq
          push Not at hno_freq
          have hev : ∀ᶠ m in Filter.atTop, ∀ p : Fin n × Fin n, (im (φ m), jm (φ m)) ≠ p :=
            Filter.eventually_all.mpr hno_freq
          obtain ⟨m, hm⟩ := hev.exists
          exact hm (im (φ m), jm (φ m)) rfl
        obtain ⟨⟨i₀, j₀⟩, hfreq'⟩ := hfreq
        have hne : i₀ ≠ j₀ := by
          obtain ⟨m, hm⟩ := hfreq'.exists
          have := hijm (φ m)
          rw [Prod.ext_iff] at hm
          dsimp only at hm
          rwa [hm.1, hm.2] at this
        refine ⟨i₀, j₀, hne, hfreq'.mono fun m hm => Prod.ext_iff.mp hm⟩
      obtain ⟨i₀, j₀, hij₀, hfreq_pair⟩ := hex_pair
      have heigs_eq : eigs_lim i₀ = eigs_lim j₀ := by
        have hlim_dist : Filter.Tendsto
            (fun m => dist (eigsm (φ m) i₀) (eigsm (φ m) j₀))
            Filter.atTop (𝓝 (dist (eigs_lim i₀) (eigs_lim j₀))) :=
          ((continuous_apply i₀).continuousAt.tendsto.comp hφ_eigs).dist
            ((continuous_apply j₀).continuousAt.tendsto.comp hφ_eigs)
        have hdist_le : ∀ ε₀ > 0, dist (eigs_lim i₀) (eigs_lim j₀) ≤ ε₀ := by
          intro ε₀ hε₀
          obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (by positivity : 0 < ε₀ / 2)
          have hev_ball : ∀ᶠ m in Filter.atTop,
              |dist (eigsm (φ m) i₀) (eigsm (φ m) j₀) - dist (eigs_lim i₀) (eigs_lim j₀)| < ε₀ / 2 := by
            simpa [Real.dist_eq] using
              hlim_dist.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε₀ / 2))
          have hev_m : ∀ᶠ m in Filter.atTop, M₀ + 1 ≤ φ m := by
            have := hφ_mono.tendsto_atTop
            exact this.eventually (Filter.eventually_ge_atTop (M₀ + 1))
          obtain ⟨m, ⟨hm_pair, hm_ball, hm_ge⟩⟩ :=
            (hfreq_pair.and_eventually (hev_ball.and hev_m)).exists
          have h1 : dist (eigsm (φ m) i₀) (eigsm (φ m) j₀) < (1 : ℝ) / ((φ m : ℝ) + 1) := by
            simpa [hm_pair.1, hm_pair.2] using hdistm (φ m)
          have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) ≤ (1 : ℝ) / ((M₀ : ℝ) + 1) := by
            gcongr
            exact_mod_cast (Nat.le_of_succ_le hm_ge)
          have h3 : dist (eigsm (φ m) i₀) (eigsm (φ m) j₀) < ε₀ / 2 :=
            lt_trans (lt_of_lt_of_le h1 h2) hM₀
          have := (abs_lt.mp hm_ball).1
          linarith
        have h0 : dist (eigs_lim i₀) (eigs_lim j₀) ≤ 0 := by
          by_contra hpos
          push Not at hpos
          have := hdist_le (dist (eigs_lim i₀) (eigs_lim j₀) / 2) (by linarith)
          linarith
        exact dist_eq_zero.mp (le_antisymm h0 dist_nonneg)
      have hchar_lim : (M x_lim).charpoly = ∏ i : Fin n, (X - C (eigs_lim i)) := by
        ext t
        have hcoeff_lhs : Filter.Tendsto (fun m => (M (xm (φ m))).charpoly.coeff t)
            Filter.atTop (𝓝 ((M x_lim).charpoly.coeff t)) := by
          have hcoeff_eq : ∀ x : Fin n × Fin n → ℝ,
              (M x).charpoly.coeff t =
                (M_mv.charpoly.coeff t).eval (fun k => (x (eIdx.symm k) : ℂ)) := by
            intro x
            let φx := MvPolynomial.eval (fun k : Fin (n * n) => (x (eIdx.symm k) : ℂ))
            have hM_eq : M x = M_mv.map φx := by
              ext i j
              simp [φx, M, M_mv, G_mv]
            rw [hM_eq, Matrix.charpoly_map, Polynomial.coeff_map]
          simp_rw [hcoeff_eq]
          have hcont : Continuous (fun x : Fin n × Fin n → ℝ =>
              (M_mv.charpoly.coeff t).eval (fun k => (x (eIdx.symm k) : ℂ))) :=
            (mvPoly_continuous_eval (M_mv.charpoly.coeff t)).comp
              (continuous_pi fun k => Complex.continuous_ofReal.comp (continuous_apply (eIdx.symm k)))
          exact hcont.continuousAt.tendsto.comp hφ_x
        have hcoeff_rhs : Filter.Tendsto (fun m => (∏ i : Fin n, (X - C (eigsm (φ m) i))).coeff t)
            Filter.atTop (𝓝 ((∏ i : Fin n, (X - C (eigs_lim i))).coeff t)) := by
          have hprod_cont : ∀ s : Finset (Fin n), ∀ u : ℕ,
              Continuous (fun z : Fin n → ℂ => (∏ i ∈ s, (X - C (z i))).coeff u) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              intro u
              simpa using continuous_const
            | insert a s has ih =>
              intro u
              have heq : (fun z : Fin n → ℂ => (∏ i ∈ insert a s, (X - C (z i))).coeff u) =
                  fun z => ((X - C (z a)) * ∏ i ∈ s, (X - C (z i))).coeff u := by
                ext z; rw [Finset.prod_insert has]
              rw [heq]
              rcases u with _ | u
              · have h0 : (fun z : Fin n → ℂ =>
                    ((X - C (z a)) * ∏ i ∈ s, (X - C (z i))).coeff 0) =
                    fun z => -(z a * (∏ i ∈ s, (X - C (z i))).coeff 0) := by
                  ext z
                  simp [sub_mul]
                rw [h0]
                exact ((continuous_apply a).mul (ih 0)).neg
              · have h1 : (fun z : Fin n → ℂ =>
                    ((X - C (z a)) * ∏ i ∈ s, (X - C (z i))).coeff (u + 1)) =
                    fun z => (∏ i ∈ s, (X - C (z i))).coeff u -
                      z a * (∏ i ∈ s, (X - C (z i))).coeff (u + 1) := by
                  ext z
                  simp [sub_mul, coeff_X_mul, coeff_C_mul]
                rw [h1]
                exact (ih u).sub ((continuous_apply a).mul (ih (u + 1)))
          exact (hprod_cont Finset.univ t).continuousAt.tendsto.comp hφ_eigs
        have heq_m : ∀ m, (M (xm (φ m))).charpoly.coeff t =
            (∏ i : Fin n, (X - C (eigsm (φ m) i))).coeff t := fun m => by
          rw [heigsm (φ m)]
        exact tendsto_nhds_unique (hcoeff_lhs.congr heq_m) hcoeff_rhs
      have hnot_sep : ¬ (M x_lim).charpoly.Separable := by
        intro hsep
        have hnodup := Polynomial.nodup_roots hsep
        rw [hchar_lim] at hnodup
        have hroots : (∏ i : Fin n, (X - C (eigs_lim i))).roots =
            Multiset.map eigs_lim Finset.univ.val := by
          have hm : (Finset.univ.val.map fun i => X - C (eigs_lim i)) =
              (Finset.univ.val.map eigs_lim).map fun a => X - C a := by
            rw [Multiset.map_map]; rfl
          rw [Finset.prod_eq_multiset_prod, hm]
          exact Polynomial.roots_multiset_prod_X_sub_C _
        rw [hroots] at hnodup
        have hinj := (Multiset.nodup_map_iff_inj_on (Finset.univ.nodup)).mp hnodup
        exact hij₀ (hinj i₀ (Finset.mem_univ i₀) j₀ (Finset.mem_univ j₀) heigs_eq)
      have hD0 : D_fn x_lim = 0 := by
        dsimp [D_fn]
        by_contra hne
        exact hnot_sep ((sylDet_ne_zero_iff_separable hn2 (Matrix.charpoly_monic _)
          ((Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin n))).mp hne)
      have hDx_pos : (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖D_fn x_lim‖ := hx_lim_mem.1.2
      rw [hD0, norm_zero] at hDx_pos
      linarith [show (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) by positivity]
    obtain ⟨f, hf_pos, hf_K⟩ := hgap_exists
    refine ⟨f, hf_pos, ?_⟩
    refine le_trans hk_prob.le (measure_mono ?_)
    intro x hx
    exact hf_K x (hUK hx)
