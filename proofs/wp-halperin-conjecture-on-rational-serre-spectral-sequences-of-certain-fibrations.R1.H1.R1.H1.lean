import OMAReductions.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H1_R1
import Mathlib

namespace HalperinOneVariable

open MvPolynomial
open scoped Pointwise

-- Krull dimension obstruction from
-- wp-halperin-conjecture-on-rational-serre-spectral-sequences-of-certain-fibrations.R1.H1.R1.
private lemma isRegular_quotient_step {R : Type*} [CommRing R] (r : R) (rs : List R)
    (h : RingTheory.Sequence.IsRegular R (r :: rs)) :
    r ∈ nonZeroDivisors R ∧
      RingTheory.Sequence.IsRegular (R ⧸ Ideal.span {r})
        (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) := by
  rw [RingTheory.Sequence.isRegular_cons_iff'] at h
  refine ⟨?_, ?_⟩
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    exact h.1 (by simpa [smul_eq_mul, mul_comm] using hx)
  · have hspan : r • (⊤ : Submodule R R) = Ideal.span {r} := by
      rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
    let e : QuotSMulTop r R ≃ₗ[R ⧸ Ideal.span {r}] (R ⧸ Ideal.span {r}) :=
      { Submodule.quotEquivOfEq (r • (⊤ : Submodule R R)) (Ideal.span {r}) hspan with
        map_smul' := by
          intro a x
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
          rfl }
    exact (e.isRegular_congr _).mp h.2

private lemma ringKrullDim_quotient_add_length_le_of_isRegular_aux (k : ℕ) :
    ∀ {R : Type*} [CommRing R] (rs : List R), rs.length = k →
      RingTheory.Sequence.IsRegular R rs →
      ringKrullDim (R ⧸ Ideal.ofList rs) + (k : WithBot ℕ∞) ≤ ringKrullDim R := by
  induction k with
  | zero =>
    intro R _ rs hlen _
    cases rs with
    | nil =>
      rw [Ideal.ofList_nil]
      simp only [Nat.cast_zero, add_zero]
      exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)).le
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro R _ rs hlen h
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨hr, hreg'⟩ := isRegular_quotient_step r rs h
      have hstep := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
      have hih := ih (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) (by simp [hlen]) hreg'
      have hiso : (R ⧸ Ideal.span {r}) ⧸ Ideal.ofList (rs.map (Ideal.Quotient.mk (Ideal.span {r}))) ≃+*
          R ⧸ Ideal.ofList (r :: rs) := by
        rw [← Ideal.map_ofList]
        exact (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {r}) (Ideal.ofList rs)).trans
          (Ideal.quotEquivOfEq (Ideal.ofList_cons r rs).symm)
      have hdim_eq := ringKrullDim_eq_of_ringEquiv hiso
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← hdim_eq, ← add_assoc]
      exact le_trans (add_le_add hih le_rfl) hstep

private lemma not_all_map_zero {n : ℕ}
    (relations : Fin n → MvPolynomial (Fin n) ℚ)
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℚ) (List.ofFn relations))
    (ev : MvPolynomial (Fin n) ℚ →+* Polynomial ℚ) (hev_surj : Function.Surjective ev)
    (hker : ∀ k : Fin n, ev (relations k) = 0) : False := by
  let I := Ideal.ofList (List.ofFn relations)
  have hI_le : I ≤ RingHom.ker ev := by
    change Ideal.span {r | r ∈ List.ofFn relations} ≤ RingHom.ker ev
    rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_ofPred_eq, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    exact hker k
  let liftEv : (MvPolynomial (Fin n) ℚ ⧸ I) →+* Polynomial ℚ :=
    Ideal.Quotient.lift I ev (fun _ h => hI_le h)
  have hlift_surj : Function.Surjective liftEv := by
    intro p
    obtain ⟨q, rfl⟩ := hev_surj p
    exact ⟨Ideal.Quotient.mk I q, rfl⟩
  have h1 : ringKrullDim (Polynomial ℚ) ≤ ringKrullDim (MvPolynomial (Fin n) ℚ ⧸ I) :=
    ringKrullDim_le_of_surjective liftEv hlift_surj
  have hpoly : ringKrullDim (Polynomial ℚ) = 1 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  have hmv : ringKrullDim (MvPolynomial (Fin n) ℚ) = (n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
    simp
  have hle := ringKrullDim_quotient_add_length_le_of_isRegular_aux n (List.ofFn relations)
    (List.length_ofFn) hreg
  rw [hmv] at hle
  rw [hpoly] at h1
  have hcomb : (1 : WithBot ℕ∞) + (n : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) :=
    le_trans (add_le_add h1 le_rfl) hle
  have hnat : ((1 + n : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by
    simpa [Nat.cast_add, Nat.cast_one] using hcomb
  have : 1 + n ≤ n := by exact_mod_cast hnat
  omega


private abbrev R := MvPolynomial (Fin 3) ℚ
private abbrev B := MvPolynomial (Fin 2) ℚ

private lemma ofList_ofFn (f : Fin 3 → R) :
    Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
  change Ideal.span {r | r ∈ List.ofFn f} = _
  congr 1
  ext p
  exact List.mem_ofFn

private lemma regular_mod_ofList {S : Type*} [CommRing S] {rs : List S}
    (h : RingTheory.Sequence.IsRegular S rs) (i : ℕ) (hi : i < rs.length)
    {u : S} (hu : rs[i] * u ∈ Ideal.ofList (rs.take i)) :
    u ∈ Ideal.ofList (rs.take i) := by
  let J := Ideal.ofList (rs.take i)
  have heq : J • (⊤ : Submodule S S) = J := by rw [smul_eq_mul, Ideal.mul_top]
  have hreg := h.toIsWeaklyRegular.regular_mod_prev i hi
  change IsSMulRegular (S ⧸ (J • (⊤ : Submodule S S))) rs[i] at hreg
  rw [heq] at hreg
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hreg
  change rs[i] • Ideal.Quotient.mk J u = rs[i] • (0 : S ⧸ J)
  rw [smul_zero]
  change Ideal.Quotient.mk J (rs[i] * u) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hu

/-- Each coefficient of a syzygy of a regular triple belongs to the ideal of the other two. -/
private lemma syzygy_mem {f : Fin 3 → R}
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn f)) {a : Fin 3 → R}
    (h : ∑ j, a j * f j = 0) (i : Fin 3) :
    a i ∈ Ideal.span {r | ∃ j, j ≠ i ∧ r = f j} := by
  have hlist : List.ofFn f = [f 0, f 1, f 2] := by simp [List.ofFn_succ]
  rw [hlist] at hreg
  rw [Fin.sum_univ_three] at h
  have ha2 : a 2 ∈ Ideal.ofList [f 0, f 1] := by
    refine regular_mod_ofList hreg 2 (by simp) ?_
    change f 2 * a 2 ∈ Ideal.ofList [f 0, f 1]
    have hsum : a 0 * f 0 + a 1 * f 1 ∈ Ideal.ofList [f 0, f 1] :=
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    rw [mul_comm, eq_neg_of_add_eq_zero_right h]
    exact (Ideal.ofList [f 0, f 1]).neg_mem hsum
  rw [Ideal.ofList_cons, Ideal.ofList_singleton, Submodule.mem_sup] at ha2
  obtain ⟨_, hx, _, hy, hxy⟩ := ha2
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hfirst : f 0 ≠ 0 := by
    intro hz
    have hc := (RingTheory.Sequence.isRegular_cons_iff R _ _).mp hreg
    exact one_ne_zero (hc.1 (show f 0 • (1 : R) = f 0 • 0 by simp [hz]))
  have hrel : (a 0 + x * f 2) * f 0 + (a 1 + y * f 2) * f 1 = 0 := by
    linear_combination h + f 2 * hxy
  have h1 : a 1 + y * f 2 ∈ Ideal.span {f 0} := by
    have hmem : a 1 + y * f 2 ∈ Ideal.ofList [f 0] := by
      refine regular_mod_ofList hreg 1 (by simp) ?_
      change f 1 * (a 1 + y * f 2) ∈ Ideal.ofList [f 0]
      rw [mul_comm, eq_neg_of_add_eq_zero_right hrel]
      exact (Ideal.ofList [f 0]).neg_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    simpa using hmem
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp h1
  have h0 : a 0 = -t * f 1 - x * f 2 := by
    apply mul_right_cancel₀ hfirst
    linear_combination hrel - f 1 * ht
  have h1' : a 1 = f 0 * t - y * f 2 := by
    linear_combination ht
  fin_cases i
  · change a 0 ∈ Ideal.span {r | ∃ j, j ≠ 0 ∧ r = f j}
    rw [h0]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by decide, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, by decide, rfl⟩))
  · change a 1 ∈ Ideal.span {r | ∃ j, j ≠ 1 ∧ r = f j}
    rw [h1', mul_comm (f 0) t]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by decide, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, by decide, rfl⟩))
  · change a 2 ∈ Ideal.span {r | ∃ j, j ≠ 2 ∧ r = f j}
    rw [← hxy, mul_comm (f 0) x, mul_comm (f 1) y]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, by decide, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, by decide, rfl⟩))

private lemma weighted_component_mul (w : Fin 3 → ℕ) (a g : R) {d : ℕ}
    (hg : g.IsWeightedHomogeneous w d) (m : ℕ) :
    weightedHomogeneousComponent w m (a * g) =
      (if d ≤ m then weightedHomogeneousComponent w (m - d) a else 0) * g := by
  let := weightedGradedAlgebra ℚ w
  rw [← weightedDecomposition.decompose'_apply]
  change (DirectSum.decompose (weightedHomogeneousSubmodule ℚ w) (a * g) m : R) = _
  have h := DirectSum.coe_decompose_mul_of_right_mem
    (𝒜 := weightedHomogeneousSubmodule ℚ w) (a := a) m
    (show g ∈ weightedHomogeneousSubmodule ℚ w d from hg)
  rw [h]
  split_ifs
  · exact congrArg (· * g) (weightedDecomposition.decompose'_apply ℚ w a (m - d))
  · simp

/-- An expression for a homogeneous element of an ideal using only the required degrees. -/
private lemma homogeneous_coefficients {ι : Type*} [Fintype ι] (w : Fin 3 → ℕ)
    (f : ι → R) (d : ι → ℕ) (hf : ∀ i, (f i).IsWeightedHomogeneous w (d i))
    {u : R} {m : ℕ} (hu : u.IsWeightedHomogeneous w m)
    (hmem : u ∈ Ideal.span (Set.range f)) :
    ∃ a : ι → R, (∑ i, a i * f i) = u ∧
      (∀ i, (a i).IsWeightedHomogeneous w (m - d i)) ∧ (∀ i, m < d i → a i = 0) := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  let a := fun i => if d i ≤ m then weightedHomogeneousComponent w (m - d i) (b i) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · calc
      ∑ i, a i * f i = ∑ i, weightedHomogeneousComponent w m (b i * f i) := by
        exact Finset.sum_congr rfl fun i _ => (weighted_component_mul w _ _ (hf i) m).symm
      _ = u := by rw [← map_sum, hb, hu.weightedHomogeneousComponent_same]
  · intro i
    dsimp [a]
    split_ifs
    · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · exact isWeightedHomogeneous_zero _ _ _
  · intro i hi
    simp [a, Nat.not_le_of_lt hi]

private abbrev swapVariables : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- View the last variable as the indeterminate of a univariate polynomial. -/
private noncomputable def asPolynomial : R ≃ₐ[ℚ] Polynomial B :=
  (renameEquiv ℚ swapVariables).trans (finSuccEquiv ℚ 2)

private lemma asPolynomial_X2 : asPolynomial (X 2) = Polynomial.X := by
  simp [asPolynomial, swapVariables, finSuccEquiv_X_zero]

private lemma asPolynomial_X0 : asPolynomial (X 0) = Polynomial.C (X 1) := by
  simpa [asPolynomial, swapVariables] using (finSuccEquiv_X_succ (R := ℚ) (j := (1 : Fin 2)))

private lemma asPolynomial_X1 : asPolynomial (X 1) = Polynomial.C (X 0) := by
  have h : swapVariables 1 = 1 := by decide
  simpa [asPolynomial, h] using (finSuccEquiv_X_succ (R := ℚ) (j := (0 : Fin 2)))

private lemma asPolynomial_C (c : ℚ) : asPolynomial (C c) = Polynomial.C (C c) := by
  simp [asPolynomial, finSuccEquiv_apply]

private lemma asPolynomial_pderiv (q : R) :
    asPolynomial (pderiv 2 q) = (asPolynomial q).derivative := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [asPolynomial_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    have hX : asPolynomial (pderiv 2 (X i)) = (asPolynomial (X i)).derivative := by
      fin_cases i
      · change asPolynomial (pderiv 2 (X 0)) = (asPolynomial (X 0)).derivative
        simp [asPolynomial_X0, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      · change asPolynomial (pderiv 2 (X 1)) = (asPolynomial (X 1)).derivative
        simp [asPolynomial_X1, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      · change asPolynomial (pderiv 2 (X 2)) = (asPolynomial (X 2)).derivative
        simp [asPolynomial_X2]
    rw [hX]
    ring

private lemma coeff_asPolynomial (q : R) (s : Fin 3 →₀ ℕ) :
    ((asPolynomial q).coeff ((s.mapDomain swapVariables) 0)).coeff ((s.mapDomain swapVariables).tail) =
      q.coeff s := by
  change ((finSuccEquiv ℚ 2 (rename swapVariables q)).coeff _).coeff _ = _
  rw [finSuccEquiv_coeff_coeff, Finsupp.cons_tail, coeff_rename_mapDomain swapVariables (Equiv.injective swapVariables)]

private lemma coeff_asPolynomial_cons (q : R) (k : ℕ) (m : Fin 2 →₀ ℕ) :
    ((asPolynomial q).coeff k).coeff m = q.coeff ((m.cons k).mapDomain swapVariables) := by
  have h : ((m.cons k).mapDomain swapVariables).mapDomain swapVariables = m.cons k := by
    rw [← Finsupp.mapDomain_comp]
    have heq : swapVariables ∘ swapVariables = id := funext (Equiv.swap_apply_self _ _)
    rw [heq, Finsupp.mapDomain_id]
  have h' := coeff_asPolynomial q ((m.cons k).mapDomain swapVariables)
  rw [h, Finsupp.cons_zero, Finsupp.tail_cons] at h'
  exact h'

private lemma weighted_degree_of_coeff {w : Fin 3 → ℕ} {q : R} {d : ℕ}
    (hq : q.IsWeightedHomogeneous w d) {k : ℕ} {m : Fin 2 →₀ ℕ}
    (h : ((asPolynomial q).coeff k).coeff m ≠ 0) :
    m 1 * w 0 + m 0 * w 1 + k * w 2 = d := by
  rw [coeff_asPolynomial_cons] at h
  have hw := hq h
  rwa [Finsupp.weight_eq_sum, Fin.sum_univ_three, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply,
    Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    show swapVariables 1 = 1 by decide, Finsupp.cons_zero,
    show (2 : Fin 3) = (1 : Fin 2).succ by decide,
    show (1 : Fin 3) = (0 : Fin 2).succ by decide, Finsupp.cons_succ, Finsupp.cons_succ] at hw

private lemma coeff_zero_of_degree_lt {w : Fin 3 → ℕ} {q : R} {d : ℕ}
    (hq : q.IsWeightedHomogeneous w d) {k : ℕ} (h : d < k * w 2) :
    (asPolynomial q).coeff k = 0 := by
  ext m
  rw [coeff_zero]
  by_contra hn
  have hh := weighted_degree_of_coeff hq hn
  omega

private lemma asPolynomial_eq_C_of_degree_lt {w : Fin 3 → ℕ} {q : R} {d : ℕ}
    (hq : q.IsWeightedHomogeneous w d) (hd : d < w 2) :
    asPolynomial q = Polynomial.C ((asPolynomial q).coeff 0) := by
  apply Polynomial.ext
  intro k
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_C_succ]
    apply coeff_zero_of_degree_lt hq
    simpa [Nat.succ_mul, Nat.add_comm] using lt_of_lt_of_le hd (Nat.le_add_right (w 2) (k * w 2))

private lemma coeff_C_at_weight {w : Fin 3 → ℕ} (hw : ∀ i, 0 < w i)
    {q : R} {k : ℕ} (hq : q.IsWeightedHomogeneous w (k * w 2)) :
    (asPolynomial q).coeff k = C (((asPolynomial q).coeff k).coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst m
    simp
  rw [coeff_C, if_neg (Ne.symm hm)]
  by_contra hne
  have heq := weighted_degree_of_coeff hq hne
  have h0 := hw 0
  have h1 := hw 1
  have h2 : m 1 = 0 := by
    have hh : m 1 * w 0 = 0 := by omega
    exact (mul_eq_zero.mp hh).resolve_right (Nat.ne_of_gt h0)
  have h3 : m 0 = 0 := by
    have hh : m 0 * w 1 = 0 := by omega
    exact (mul_eq_zero.mp hh).resolve_right (Nat.ne_of_gt h1)
  apply hm
  ext i
  fin_cases i
  · exact h3
  · exact h2

private noncomputable def zCoeff (k : ℕ) (q : R) : R :=
  asPolynomial.symm (Polynomial.C ((asPolynomial q).coeff k))

@[simp] private lemma asPolynomial_zCoeff (k : ℕ) (q : R) :
    asPolynomial (zCoeff k q) = Polynomial.C ((asPolynomial q).coeff k) :=
  asPolynomial.apply_symm_apply _

@[simp] private lemma zCoeff_zero (k : ℕ) : zCoeff k 0 = 0 := by
  simp [zCoeff]

@[simp] private lemma zCoeff_add (k : ℕ) (p q : R) :
    zCoeff k (p + q) = zCoeff k p + zCoeff k q := by
  simp [zCoeff, Polynomial.coeff_add]

@[simp] private lemma zCoeff_sub (k : ℕ) (p q : R) :
    zCoeff k (p - q) = zCoeff k p - zCoeff k q := by
  simp [zCoeff, Polynomial.coeff_sub]

private lemma zCoeff_eq_zero {k : ℕ} {q : R} (h : (asPolynomial q).coeff k = 0) :
    zCoeff k q = 0 := by
  simp [zCoeff, h]

private lemma zCoeff_mul_right (k : ℕ) (p q : R)
    (hq : asPolynomial q = Polynomial.C ((asPolynomial q).coeff 0)) :
    zCoeff k (p * q) = zCoeff k p * q := by
  apply asPolynomial.injective
  simp only [asPolynomial_zCoeff, map_mul]
  conv_lhs => rw [hq]
  rw [Polynomial.coeff_mul_C, map_mul, ← hq]

private lemma zCoeff_zero_hom {w : Fin 3 → ℕ} {q : R} {d : ℕ}
    (hq : q.IsWeightedHomogeneous w d) : (zCoeff 0 q).IsWeightedHomogeneous w d := by
  intro s hs
  rw [← coeff_asPolynomial (zCoeff 0 q) s, asPolynomial_zCoeff, Polynomial.coeff_C] at hs
  split_ifs at hs with hz
  · apply hq
    rw [← coeff_asPolynomial q s, hz]
    exact hs
  · exact (hs (coeff_zero _)).elim

private lemma pderiv_hom (w : Fin 3 → ℕ) {q : R} {d : ℕ}
    (hq : q.IsWeightedHomogeneous w d) (hle : w 2 ≤ d) :
    (pderiv 2 q).IsWeightedHomogeneous w (d - w 2) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h := hq (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h
  omega

private lemma isUnit_succ_natCast (S : Type*) [Semiring S] [Algebra ℚ S] (k : ℕ) :
    IsUnit ((k : S) + 1) := by
  have hu : IsUnit ((k : ℚ) + 1) := isUnit_iff_ne_zero.mpr (by positivity)
  simpa only [map_add, map_natCast, map_one] using hu.map (algebraMap ℚ S)

private lemma mul_sub_zCoeff_dvd {p q f : R} {v b : B}
    (hp : asPolynomial p = Polynomial.C v) (hf : asPolynomial f = Polynomial.C b)
    (h : f ∣ p * pderiv 2 q) :
    f ∣ p * (q - zCoeff 0 q) := by
  have h' := map_dvd asPolynomial h
  rw [map_mul, asPolynomial_pderiv, hp, hf, Polynomial.C_dvd_iff_dvd_coeff] at h'
  rw [← map_dvd_iff asPolynomial, map_mul, map_sub, asPolynomial_zCoeff, hp, hf,
    Polynomial.C_dvd_iff_dvd_coeff]
  intro k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_C_succ, sub_zero]
    have hk := h' k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_derivative, ← mul_assoc] at hk
    exact (isUnit_succ_natCast B k).dvd_mul_right.mp hk

private lemma mem_of_zCoeff_deriv_mem {I : Ideal R} {p q : R} {k : ℕ} {v : B} {c : ℚ}
    (hp : asPolynomial p = Polynomial.C v)
    (hc : (asPolynomial q).coeff (k + 1) = C c) (hc0 : c ≠ 0)
    (h : zCoeff k (p * pderiv 2 q) ∈ I) : p ∈ I := by
  have heq : zCoeff k (p * pderiv 2 q) = p * (C c * ((k : R) + 1)) := by
    apply asPolynomial.injective
    simp only [asPolynomial_zCoeff, map_mul, asPolynomial_pderiv, hp, Polynomial.coeff_C_mul,
      Polynomial.coeff_derivative, hc, asPolynomial_C, map_add, map_natCast, map_one]
  rw [heq] at h
  have hu : IsUnit (C c * ((k : R) + 1)) :=
    ((isUnit_iff_ne_zero.mpr hc0).map C).mul (isUnit_succ_natCast R k)
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  have hz := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr h
  rw [map_mul] at hz
  exact (hu.map (Ideal.Quotient.mk I)).mul_right_cancel (hz.trans (zero_mul _).symm)

private lemma exists_pure_coefficient (f : Fin 3 → R)
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn f)) :
    ∃ j k, ((asPolynomial (f j)).coeff k).coeff 0 ≠ 0 := by
  by_contra! h
  let ev : R →+* Polynomial ℚ :=
    (Polynomial.mapRingHom (constantCoeff : B →+* ℚ)).comp asPolynomial.toRingHom
  apply not_all_map_zero f hreg ev
  · exact (Polynomial.map_surjective _ (fun c => ⟨C c, by simp⟩)).comp asPolynomial.surjective
  · intro j
    apply Polynomial.ext
    intro k
    simpa [ev, Polynomial.coeff_map, constantCoeff] using h j k

/-- Cancel the middle relation in weights strictly below the third relation. -/
private lemma cancel_middle (w : Fin 3 → ℕ) {f : Fin 3 → R}
    (hreg : RingTheory.Sequence.IsRegular R (List.ofFn f)) (σ : Equiv.Perm (Fin 3))
    {d₀ d₂ : ℕ} (h₀ : (f (σ 0)).IsWeightedHomogeneous w d₀)
    (h₂ : (f (σ 2)).IsWeightedHomogeneous w d₂)
    {u : R} {m : ℕ} (hu : u.IsWeightedHomogeneous w m) (hm : m < d₂)
    (h : u * f (σ 1) ∈ Ideal.span {f (σ 0)}) :
    u ∈ Ideal.span {f (σ 0)} := by
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp h
  let a : Fin 3 → R := ![-v, u, 0]
  let b := a ∘ σ.symm
  have hsum : ∑ j, b j * f j = 0 := by
    calc
      ∑ j, b j * f j = ∑ j, a j * f (σ j) := by
        symm
        exact Fintype.sum_equiv σ _ _ fun j => by simp [b]
      _ = 0 := by
        rw [Fin.sum_univ_three]
        change -v * f (σ 0) + u * f (σ 1) + 0 * f (σ 2) = 0
        rw [hv]
        ring
  have hb : b (σ 1) = u := by simp [b, a]
  have hmem := syzygy_mem hreg hsum (σ 1)
  rw [hb] at hmem
  let g : Fin 2 → R := ![f (σ 0), f (σ 2)]
  have hmem' : u ∈ Ideal.span (Set.range g) := by
    refine Ideal.span_mono ?_ hmem
    rintro r ⟨j, hj, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hi : i ≠ 1 := fun hi => hj (congrArg σ hi)
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact (hi rfl).elim
    · exact ⟨1, rfl⟩
  let d : Fin 2 → ℕ := ![d₀, d₂]
  have hg : ∀ i, (g i).IsWeightedHomogeneous w (d i) := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₂
  obtain ⟨a', heq, _, hz⟩ := homogeneous_coefficients w g d hg hu hmem'
  rw [Fin.sum_univ_two, hz 1 hm, zero_mul, add_zero] at heq
  rw [← heq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private lemma eval_single_lift (I : Ideal R) (D : Derivation ℚ (R ⧸ I) (R ⧸ I))
    (p : R) (h₀ : D (Ideal.Quotient.mk I (X 0)) = 0)
    (h₁ : D (Ideal.Quotient.mk I (X 1)) = 0)
    (h₂ : D (Ideal.Quotient.mk I (X 2)) = Ideal.Quotient.mk I p) (q : R) :
    D (Ideal.Quotient.mk I q) = Ideal.Quotient.mk I (p * pderiv 2 q) := by
  have hX (i : Fin 3) :
      D (Ideal.Quotient.mk I (X i)) = Ideal.Quotient.mk I (p * pderiv 2 (X i)) := by
    fin_cases i
    · change D (Ideal.Quotient.mk I (X 0)) = Ideal.Quotient.mk I (p * pderiv 2 (X 0))
      simp [h₀, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    · change D (Ideal.Quotient.mk I (X 1)) = Ideal.Quotient.mk I (p * pderiv 2 (X 1))
      simp [h₁, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    · change D (Ideal.Quotient.mk I (X 2)) = Ideal.Quotient.mk I (p * pderiv 2 (X 2))
      simp [h₂]
  induction q using MvPolynomial.induction_on with
  | C c =>
    have hz : D (Ideal.Quotient.mk I (C c)) = 0 := D.map_algebraMap c
    simp [hz]
  | add q r hq hr =>
    simp [hq, hr, mul_add]
  | mul_X q i hq =>
    rw [map_mul, D.leibniz, hq, hX, Derivation.leibniz]
    simp only [smul_eq_mul, ← map_mul, ← map_add]
    congr 1
    ring

private lemma proveH1 :
    OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H1_R1.H1 := by
  classical
  unfold OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H1_R1.H1
  intro w relations _ _ hw hrel
  dsimp only
  intro hreg drop hdrop _ hle D hD hX0 hX1
  let I := Ideal.ofList (List.ofFn relations)
  let project := Ideal.Quotient.mk I
  obtain ⟨p, hp, hp_eq⟩ := (hD (w 2) (X 2) (isWeightedHomogeneous_X ℚ w 2)).2 hle
  have hpC := asPolynomial_eq_C_of_degree_lt hp (show w 2 - drop < w 2 by omega)
  suffices hp_mem : p ∈ I by
    have hX2 : D (project (X 2)) = project 0 :=
      hp_eq.trans ((Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem).trans (map_zero project).symm)
    ext x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    simpa using eval_single_lift I D 0 hX0 hX1 hX2 q

  by_contra hp_mem
  have hp_ne : p ≠ 0 := fun h => hp_mem (h ▸ I.zero_mem)
  choose degrees hdeg_pos hhom using hrel
  let σ := Tuple.sort degrees
  let f := relations ∘ σ
  let d := degrees ∘ σ
  have hsort : Monotone d := Tuple.monotone_sort degrees
  have hpos : ∀ i, 0 < d i := fun i => hdeg_pos (σ i)
  have hf : ∀ i, (f i).IsWeightedHomogeneous w (d i) := fun i => hhom (σ i)
  have hI : I = Ideal.span (Set.range f) := by
    change Ideal.ofList (List.ofFn relations) = _
    rw [ofList_ofFn]
    congr 1
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by simp [f]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, rfl⟩
  have hmem (i : Fin 3) : f i ∈ I := hI ▸ Ideal.subset_span (Set.mem_range_self i)
  let δ (q : R) : R := p * pderiv 2 q
  have hδmem (i : Fin 3) : δ (f i) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_single_lift I D p hX0 hX1 hp_eq]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i), map_zero]
  have hδhom (i : Fin 3) : (δ (f i)).IsWeightedHomogeneous w (d i - drop) := by
    by_cases hi : w 2 ≤ d i
    · have heq : w 2 - drop + (d i - w 2) = d i - drop := by omega
      exact heq ▸ hp.mul (pderiv_hom w (hf i) hi)
    · have hz : pderiv 2 (f i) = 0 := by
        apply asPolynomial.injective
        rw [asPolynomial_pderiv, asPolynomial_eq_C_of_degree_lt (hf i) (Nat.lt_of_not_ge hi),
          Polynomial.derivative_C, map_zero]
      dsimp only [δ]
      rw [hz, mul_zero]
      exact isWeightedHomogeneous_zero _ _ _
  have hrepr (i : Fin 3) : ∃ a : Fin 3 → R, (∑ j, a j * f j) = δ (f i) ∧
      (∀ j, (a j).IsWeightedHomogeneous w (d i - drop - d j)) ∧
      (∀ j, d i - drop < d j → a j = 0) :=
    homogeneous_coefficients w f d hf (hδhom i) (hI ▸ hδmem i)
  choose a ha hahom hazero using hrepr
  have ha_zero (i j : Fin 3) (hij : i ≤ j) : a i j = 0 := by
    apply hazero i j
    have := hsort hij
    have := hpos j
    omega
  have hδ0 : δ (f 0) = 0 := by
    rw [← ha 0]
    exact Finset.sum_eq_zero fun j _ => by rw [ha_zero 0 j (Fin.zero_le _), zero_mul]
  have hf0C : asPolynomial (f 0) = Polynomial.C ((asPolynomial (f 0)).coeff 0) := by
    apply Polynomial.eq_C_of_derivative_eq_zero
    have hz : pderiv 2 (f 0) = 0 := (mul_eq_zero.mp hδ0).resolve_left hp_ne
    rw [← asPolynomial_pderiv, hz, map_zero]
  have hδ1 : δ (f 1) = a 1 0 * f 0 := by
    rw [← ha 1, Fin.sum_univ_three, ha_zero 1 1 le_rfl, ha_zero 1 2 (by decide)]
    simp
  have hδ2 : δ (f 2) = a 2 0 * f 0 + a 2 1 * f 1 := by
    rw [← ha 2, Fin.sum_univ_three, ha_zero 2 2 le_rfl, zero_mul, add_zero]
  have coeff_mul_mem (k : ℕ) (u : R) {v : R}
      (hv : asPolynomial v = Polynomial.C ((asPolynomial v).coeff 0)) (h : v ∈ I) :
      zCoeff k (u * v) ∈ I := by
    rw [zCoeff_mul_right k u v hv]
    exact I.mul_mem_left _ h

  obtain ⟨i, k, hk⟩ := exists_pure_coefficient relations hreg
  let j := σ.symm i
  have hk' : ((asPolynomial (f j)).coeff k).coeff 0 ≠ 0 := by simpa [f, j] using hk
  have heq := weighted_degree_of_coeff (hf j) hk'
  simp only [Finsupp.zero_apply, zero_mul, zero_add] at heq
  have hkpos : 0 < k := by
    have := hpos j
    by_contra! h
    have : k = 0 := by omega
    rw [this, zero_mul] at heq
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
  have hscalar : (asPolynomial (f j)).coeff (k + 1) =
      C (((asPolynomial (f j)).coeff (k + 1)).coeff 0) :=
    coeff_C_at_weight (fun i => (hw i).1) (heq.symm ▸ hf j)
  apply hp_mem
  apply mem_of_zCoeff_deriv_mem hpC hscalar hk'
  change zCoeff k (δ (f j)) ∈ I
  have fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  rcases fin3_cases j with hj | hj | hj
  · rw [hj, hf0C, Polynomial.coeff_C_succ, coeff_zero] at hk'
    exact (hk' rfl).elim
  · rw [hj, hδ1]
    exact coeff_mul_mem k _ hf0C (hmem 0)
  · rw [hj] at heq ⊢
    by_cases hd1 : d 1 < w 2
    · have hf1C := asPolynomial_eq_C_of_degree_lt (hf 1) hd1
      rw [hδ2, zCoeff_add]
      exact I.add_mem (coeff_mul_mem k _ hf0C (hmem 0)) (coeff_mul_mem k _ hf1C (hmem 1))
    · -- In the quotient by the first relation, p annihilates the positive
      -- powers of X 2 in the middle relation. This lets its constant term
      -- replace the middle relation in the derivative equation.
      let b := zCoeff 0 (f 1)
      let J : Ideal R := Ideal.span {f 0}
      have hf0_mem : f 0 ∈ J := Ideal.subset_span (Set.mem_singleton _)
      have hdvd : f 0 ∣ δ (f 1) := ⟨a 1 0, by rw [hδ1, mul_comm]⟩
      have hpb : p * (f 1 - b) ∈ J :=
        Ideal.mem_span_singleton.mpr (mul_sub_zCoeff_dvd hpC hf0C hdvd)
      let u := δ (f 2) - b * a 2 1
      have hmul : u * f 1 ∈ J := by
        have hcross : u * f 1 = (p * (f 1 - b)) * pderiv 2 (f 2) + b * (a 2 0 * f 0) := by
          dsimp only [u, δ]
          dsimp only [δ] at hδ2
          linear_combination b * hδ2
        rw [hcross]
        exact J.add_mem (J.mul_mem_right _ hpb) (J.mul_mem_left _ (J.mul_mem_left _ hf0_mem))
      have hub : (b * a 2 1).IsWeightedHomogeneous w (d 2 - drop) := by
        by_cases h : d 1 ≤ d 2 - drop
        · have heq : d 1 + (d 2 - drop - d 1) = d 2 - drop := by omega
          exact heq ▸ (zCoeff_zero_hom (hf 1)).mul (hahom 2 1)
        · rw [hazero 2 1 (Nat.lt_of_not_ge h), mul_zero]
          exact isWeightedHomogeneous_zero _ _ _
      have hu : u ∈ J :=
        cancel_middle w hreg σ (hf 0) (hf 2) ((hδhom 2).sub hub)
          (by have := hpos 2; omega) hmul
      obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hu
      have huv : zCoeff k u ∈ I := by
        rw [hv, mul_comm]
        exact coeff_mul_mem k _ hf0C (hmem 0)
      have hac : zCoeff k (a 2 1) = 0 := by
        by_cases h : d 2 - drop < d 1
        · rw [hazero 2 1 h, zCoeff_zero]
        · apply zCoeff_eq_zero (coeff_zero_of_degree_lt (hahom 2 1) ?_)
          rw [Nat.succ_mul] at heq
          omega
      have hbC : asPolynomial b = Polynomial.C ((asPolynomial b).coeff 0) := by
        simp [b]
      change zCoeff k (δ (f 2) - b * a 2 1) ∈ I at huv
      rw [zCoeff_sub, mul_comm b, zCoeff_mul_right _ _ _ hbC, hac, zero_mul, sub_zero] at huv
      exact huv

end HalperinOneVariable

theorem OMA.solution :
    OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H1_R1.H1 :=
  HalperinOneVariable.proveH1
