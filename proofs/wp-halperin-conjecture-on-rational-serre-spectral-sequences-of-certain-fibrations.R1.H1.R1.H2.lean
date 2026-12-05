import OMAReductions.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H1_R1
import Mathlib

/-!
For a triangular lift with `δ(y) = x^m` and `δ(z) = x^k q`, take `F` with
`∂F/∂y = q` and put `U = x^(m-k) z - F`. Substitution of `U` for `z`
makes it possible to represent invariants using `x` and `U` after clearing powers of `x`.
The regular-sequence dimension bound then rules out a specialization on which all
three relations vanish.
-/

namespace HalperinRankThree

open MvPolynomial
open scoped Pointwise

/- The regular-sequence dimension bound and the weighted polynomial identities
   used below are from wp-halperin-conjecture-on-rational-serre-spectral-sequences-of-certain-fibrations.R1.H1.R1. -/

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

private lemma weight_eq_sum {n : ℕ} (weights : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    Finsupp.weight weights m = ∑ i : Fin n, m i * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype m (fun i c => c • weights i)
    (fun i => zero_smul ℕ (weights i))]
  simp only [smul_eq_mul]

private lemma weight_single {n : ℕ} (weights : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    Finsupp.weight weights (Finsupp.single i k) = k * weights i := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (zero_smul ℕ (weights i)), smul_eq_mul]

private lemma pderiv_eq_zero_iff_no_var {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.pderiv i p = 0 ↔ ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0 := by
  constructor
  · intro hp m hm
    by_contra hmi
    have hpos : 0 < m i := Nat.pos_of_ne_zero hmi
    let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
    have hadd : m' + Finsupp.single i 1 = m := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [m']; omega
      · simp [m', hji]
    have hcoeff := congrArg (fun q => MvPolynomial.coeff m' q) hp
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv, hadd] at hcoeff
    have : p.coeff m = 0 := by
      have : p.coeff m * ((m' i : ℕ) + 1 : ℚ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using hcoeff
      exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast (Nat.succ_ne_zero (m' i)))
    exact hm this
  · intro h
    ext m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hzero : p.coeff (m + Finsupp.single i 1) = 0
    · simp [hzero]
    · exfalso
      have hmi := h (m + Finsupp.single i 1) hzero
      simp at hmi

private lemma isWeightedHomogeneous_pderiv_lt {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hlt : d < weights i) :
    MvPolynomial.pderiv i p = 0 := by
  rw [pderiv_eq_zero_iff_no_var]
  intro m hm
  have hwt := hp hm
  rw [weight_eq_sum] at hwt
  have hle : m i * weights i ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (m j * weights j)) (Finset.mem_univ i)
  by_contra hne
  have : 1 ≤ m i := Nat.pos_of_ne_zero hne
  nlinarith

private lemma isWeightedHomogeneous_pderiv_ge {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (i : Fin n) (hle : weights i ≤ d) :
    (MvPolynomial.pderiv i p).IsWeightedHomogeneous weights (d - weights i) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have hwt := hp hne
  rw [map_add, weight_single, one_mul] at hwt
  omega

private lemma coeff_zero_of_isWeightedHomogeneous_pos {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d) (hd : 0 < d) :
    p.coeff 0 = 0 := by
  by_contra hne
  have hwt := hp hne
  simp at hwt
  omega

private lemma no_var_of_isWeightedHomogeneous_lt {n : ℕ} (weights : Fin n → ℕ)
    {p : MvPolynomial (Fin n) ℚ} {d : ℕ} (hp : p.IsWeightedHomogeneous weights d)
    (j : Fin n) (hlt : d < weights j) :
    ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m j = 0 := by
  intro m hm
  have hwt := hp hm
  rw [weight_eq_sum] at hwt
  have hle : m j * weights j ≤ d := by
    rw [← hwt]
    exact Finset.single_le_sum (fun k _ => Nat.zero_le (m k * weights k)) (Finset.mem_univ j)
  by_contra hne
  have : 1 ≤ m j := Nat.pos_of_ne_zero hne
  nlinarith

private lemma weightedHomogeneousComponent_mul_of_hom {n : ℕ} (weights : Fin n → ℕ)
    (a g : MvPolynomial (Fin n) ℚ) {dg : ℕ} (hg : g.IsWeightedHomogeneous weights dg) (m : ℕ) :
    (m < dg → MvPolynomial.weightedHomogeneousComponent weights m (a * g) = 0) ∧
    (dg ≤ m → MvPolynomial.weightedHomogeneousComponent weights m (a * g) =
      MvPolynomial.weightedHomogeneousComponent weights (m - dg) a * g) := by
  constructor
  · intro hlt
    ext e
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with he
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · exfalso
        have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        omega
    · rfl
  · intro hle
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    split_ifs with he
    · refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hwt2 := hg hgx
        have hsum : Finsupp.weight weights x.1 + Finsupp.weight weights x.2 = m := by
          rw [← map_add, hadd, he]
        have hwt1 : Finsupp.weight weights x.1 = m - dg := by omega
        rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwt1]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hgx : g.coeff x.2 = 0
      · simp [hgx]
      · rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        split_ifs with hwt1
        · exfalso
          have hadd : x.1 + x.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hwt2 := hg hgx
          have hsum : Finsupp.weight weights e = m := by
            rw [← hadd, map_add, hwt1, hwt2]
            omega
          exact he hsum
        · simp

private lemma mem_span_hom_elim {n k : ℕ} (weights : Fin n → ℕ)
    (g : Fin k → MvPolynomial (Fin n) ℚ) (dg : Fin k → ℕ)
    (hg : ∀ j, (g j).IsWeightedHomogeneous weights (dg j))
    {h : MvPolynomial (Fin n) ℚ} {m : ℕ} (hh : h.IsWeightedHomogeneous weights m)
    (hmem : h ∈ Ideal.ofList (List.ofFn g)) :
    h ∈ Ideal.span {p : MvPolynomial (Fin n) ℚ | ∃ j : Fin k, dg j ≤ m ∧ p = g j} := by
  have hrange : Ideal.ofList (List.ofFn g) = Ideal.span (Set.range g) := by
    change Ideal.span {r | r ∈ List.ofFn g} = Ideal.span (Set.range g)
    congr 1
    ext p
    simp [List.mem_ofFn]
  rw [hrange, Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hcomp : MvPolynomial.weightedHomogeneousComponent weights m h = h :=
    hh.weightedHomogeneousComponent_same
  rw [← hcomp, ← ha, map_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  by_cases hjm : dg j ≤ m
  · rw [(weightedHomogeneousComponent_mul_of_hom weights (a j) (g j) (hg j) m).2 hjm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hjm, rfl⟩)
  · rw [(weightedHomogeneousComponent_mul_of_hom weights (a j) (g j) (hg j) m).1 (Nat.lt_of_not_ge hjm)]
    exact Ideal.zero_mem _

private lemma isWeightedHomogeneous_lift_deriv {n : ℕ} (weights : Fin n → ℕ) (drop : ℕ)
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hp : ∀ i : Fin n, (weights i < drop ∧ p i = 0) ∨
      (drop ≤ weights i ∧ (p i).IsWeightedHomogeneous weights (weights i - drop)))
    {h : MvPolynomial (Fin n) ℚ} {d : ℕ} (hh : h.IsWeightedHomogeneous weights d) :
    (d < drop → ∑ i : Fin n, p i * MvPolynomial.pderiv i h = 0) ∧
    (drop ≤ d → (∑ i : Fin n, p i * MvPolynomial.pderiv i h).IsWeightedHomogeneous weights (d - drop)) := by
  constructor
  · intro hlt
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases hp i with ⟨_, hp0⟩ | ⟨hwi, _⟩
    · simp [hp0]
    · rw [isWeightedHomogeneous_pderiv_lt weights hh i (by omega), mul_zero]
  · intro hle
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
    rcases hp i with ⟨_, hp0⟩ | ⟨hwi, hphom⟩
    · rw [hp0, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    · by_cases hdw : d < weights i
      · rw [isWeightedHomogeneous_pderiv_lt weights hh i hdw, mul_zero]
        exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
      · have hpd := isWeightedHomogeneous_pderiv_ge weights hh i (Nat.le_of_not_lt hdw)
        have hmul := hphom.mul hpd
        have heq : (weights i - drop) + (d - weights i) = d - drop := by omega
        simpa [heq] using hmul

private lemma eval_lift_deriv {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℚ))
    (D : Derivation ℚ (MvPolynomial (Fin n) ℚ ⧸ I) (MvPolynomial (Fin n) ℚ ⧸ I))
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (hp : ∀ i : Fin n, D (Ideal.Quotient.mk I (MvPolynomial.X i)) = Ideal.Quotient.mk I (p i))
    (h : MvPolynomial (Fin n) ℚ) :
    D (Ideal.Quotient.mk I h) = Ideal.Quotient.mk I (∑ i : Fin n, p i * MvPolynomial.pderiv i h) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    have h0 : D (Ideal.Quotient.mk I (MvPolynomial.C c)) = 0 := by
      change D (algebraMap ℚ (MvPolynomial (Fin n) ℚ ⧸ I) c) = 0
      exact D.map_algebraMap c
    rw [h0]
    simp
  | add f g ihf ihg =>
    rw [map_add, D.map_add, ihf, ihg, ← map_add]
    congr 1
    simp [map_add, mul_add, Finset.sum_add_distrib]
  | mul_X f j ihf =>
    rw [map_mul, D.leibniz, ihf, hp j]
    simp only [smul_eq_mul, ← map_mul, ← map_add]
    congr 1
    have hsum :
        ∑ i : Fin n, p i * MvPolynomial.pderiv i (f * MvPolynomial.X j) =
        ∑ i : Fin n, (p i * (MvPolynomial.pderiv i f * MvPolynomial.X j) +
          p i * (f * MvPolynomial.pderiv i (MvPolynomial.X j))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add]
      ring
    rw [hsum, Finset.sum_add_distrib]
    have h1 :
        ∑ i : Fin n, p i * (MvPolynomial.pderiv i f * MvPolynomial.X j) =
        MvPolynomial.X j * ∑ i : Fin n, p i * MvPolynomial.pderiv i f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 :
        ∑ i : Fin n, p i * (f * MvPolynomial.pderiv i (MvPolynomial.X j)) = f * p j := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1, h2]
    ring

private lemma aeval_eq_of_no_var {n : ℕ} {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (v w : Fin n → S)
    (p : MvPolynomial (Fin n) ℚ)
    (hagree : ∀ i : Fin n, v i ≠ w i → ∀ m : Fin n →₀ ℕ, p.coeff m ≠ 0 → m i = 0) :
    MvPolynomial.aeval v p = MvPolynomial.aeval w p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun i hi => ?_
  have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  by_cases hvw : v i = w i
  · rw [hvw]
  · exfalso
    exact hmi (hagree i hvw m (MvPolynomial.mem_support_iff.mp hm))

private lemma deriv_comp_aeval {n : ℕ}
    (p : Fin n → MvPolynomial (Fin n) ℚ)
    (v : Fin n → MvPolynomial (Fin n) ℚ)
    (h : MvPolynomial (Fin n) ℚ) :
    ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v h) =
    ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k h) *
      (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add f g ihf ihg =>
    simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib]
    rw [ihf, ihg]
  | mul_X f j ihf =>
    rw [map_mul, MvPolynomial.aeval_X]
    have hL :
        ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f * v j) =
        v j * (∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f)) +
        MvPolynomial.aeval v f * (∑ i : Fin n, p i * MvPolynomial.pderiv i (v j)) := by
      have h1 :
          ∑ i : Fin n, p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f * v j) =
          ∑ i : Fin n, (v j * (p i * MvPolynomial.pderiv i (MvPolynomial.aeval v f)) +
            MvPolynomial.aeval v f * (p i * MvPolynomial.pderiv i (v j))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hR :
        ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k (f * MvPolynomial.X j)) *
          (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) =
        v j * (∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k f) *
          (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) +
        MvPolynomial.aeval v f * (∑ i : Fin n, p i * MvPolynomial.pderiv i (v j)) := by
      have h1 :
          ∑ k : Fin n, MvPolynomial.aeval v (MvPolynomial.pderiv k (f * MvPolynomial.X j)) *
            (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k)) =
          ∑ k : Fin n, (v j * (MvPolynomial.aeval v (MvPolynomial.pderiv k f) *
              (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) +
            MvPolynomial.aeval v f * MvPolynomial.aeval v (MvPolynomial.pderiv k (MvPolynomial.X (R := ℚ) j)) *
              (∑ i : Fin n, p i * MvPolynomial.pderiv i (v k))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          MvPolynomial.aeval_X]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hkj)]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hL, hR, ihf]

/-! ### Divisibility and specialization in three variables -/

private abbrev R := MvPolynomial (Fin 3) ℚ

private noncomputable abbrev x : R := X 0
private noncomputable abbrev y : R := X 1
private noncomputable abbrev z : R := X 2

private noncomputable def eraseVar (i : Fin 3) : R →ₐ[ℚ] R :=
  aeval (fun j => if j = i then 0 else X j)

@[simp] private lemma eraseVar_X (i j : Fin 3) :
    eraseVar i (X j) = if j = i then 0 else X j := by simp [eraseVar]

private lemma coeff_eraseVar (i : Fin 3) (f : R) (e : Fin 3 →₀ ℕ) :
    (eraseVar i f).coeff e = if e i = 0 then f.coeff e else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial m a =>
    by_cases hm : m i = 0
    · have h : eraseVar i (monomial m a) = monomial m a := by
        change aeval _ _ = _
        rw [aeval_monomial, MvPolynomial.algebraMap_eq, monomial_eq]
        congr 1
        apply Finsupp.prod_congr
        intro j hj
        have hji : j ≠ i := fun h => (Finsupp.mem_support_iff.mp hj) (h ▸ hm)
        simp [hji]
      rw [h, coeff_monomial]
      by_cases he : m = e
      · subst e; simp [hm]
      · simp [he]
    · have h : eraseVar i (monomial m a) = 0 := by
        change aeval _ _ = _
        rw [aeval_monomial, Finsupp.prod]
        rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hm) (by simp [hm])]
        simp
      rw [h, coeff_zero, coeff_monomial]
      by_cases he : m = e
      · subst e; simp [hm]
      · simp [he]

private lemma eraseVar_eq_self {f : R} {i : Fin 3} (h : pderiv i f = 0) :
    eraseVar i f = f := by
  ext e
  rw [coeff_eraseVar]
  split_ifs with he
  · rfl
  · by_contra hn
    exact he ((pderiv_eq_zero_iff_no_var i f).mp h e (Ne.symm hn))

private lemma eraseVar_pderiv {i j : Fin 3} (h : i ≠ j) (f : R) :
    eraseVar i (pderiv j f) = pderiv j (eraseVar i f) := by
  ext e
  simp only [coeff_eraseVar, coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h,
    add_zero]
  split_ifs <;> simp

private lemma eraseVar_hom {w : Fin 3 → ℕ} {f : R} {d : ℕ}
    (h : f.IsWeightedHomogeneous w d) (i : Fin 3) :
    (eraseVar i f).IsWeightedHomogeneous w d := by
  intro e he
  rw [coeff_eraseVar] at he
  split_ifs at he
  · exact h he
  · exact (he rfl).elim

private lemma X_pow_dvd_iff (i : Fin 3) (n : ℕ) (f : R) :
    X i ^ n ∣ f ↔ ∀ e : Fin 3 →₀ ℕ, f.coeff e ≠ 0 → n ≤ e i := by
  rw [X_pow_eq_monomial, monomial_one_dvd_iff_modMonomial_eq_zero]
  constructor
  · intro h e he
    by_contra hn
    apply he
    have hle : ¬ Finsupp.single i n ≤ e := fun hh => hn (Finsupp.single_le_iff.mp hh)
    rw [← coeff_modMonomial_of_not_le f hle, h, coeff_zero]
  · intro h
    ext e
    rw [coeff_zero]
    by_cases he : n ≤ e i
    · exact coeff_modMonomial_of_le f (Finsupp.single_le_iff.mpr he)
    · rw [coeff_modMonomial_of_not_le f (by simpa [Finsupp.single_le_iff] using he)]
      exact not_not.mp (mt (h e) he)

private lemma eraseVar_eq_zero_iff (i : Fin 3) (f : R) :
    eraseVar i f = 0 ↔ X i ∣ f := by
  rw [← pow_one (X i : R), X_pow_dvd_iff]
  constructor
  · intro h e he
    by_contra hn
    have hz : e i = 0 := by omega
    exact he (by simpa [coeff_eraseVar, hz] using congrArg (coeff e) h)
  · intro h
    ext e
    by_cases he : e i = 0
    · have hf : f.coeff e = 0 := by by_contra hn; have := h e hn; omega
      simp [coeff_eraseVar, he, hf]
    · simp [coeff_eraseVar, he]

private lemma X_dvd_sub_eraseVar (i : Fin 3) (f : R) :
    X i ∣ f - eraseVar i f := by
  rw [← pow_one (X i : R), X_pow_dvd_iff]
  intro e he
  by_contra hn
  have hz : e i = 0 := by omega
  exact he (by simp [coeff_sub, coeff_eraseVar, hz])

private lemma hom_of_X_pow_mul {w : Fin 3 → ℕ} {i : Fin 3} {n d : ℕ} {f : R}
    (h : (X i ^ n * f).IsWeightedHomogeneous w d) :
    f.IsWeightedHomogeneous w (d - n * w i) ∧ (f ≠ 0 → n * w i ≤ d) := by
  have hw : ∀ e : Fin 3 →₀ ℕ, f.coeff e ≠ 0 →
      n * w i + Finsupp.weight w e = d := by
    intro e he
    have hne : (X i ^ n * f).coeff (Finsupp.single i n + e) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact he
    simpa [map_add, weight_single] using h hne
  refine ⟨fun e he => by have := hw e he; omega, fun hf => ?_⟩
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hf
  have := hw e (mem_support_iff.mp he)
  omega

private lemma hom_X_pow (w : Fin 3 → ℕ) (i : Fin 3) (n : ℕ) :
    (X i ^ n : R).IsWeightedHomogeneous w (n * w i) := by
  simpa [smul_eq_mul] using (isWeightedHomogeneous_X ℚ w i).pow n

private lemma hom_C_mul {w : Fin 3 → ℕ} {f : R} {d : ℕ}
    (h : f.IsWeightedHomogeneous w d) (c : ℚ) :
    (C c * f).IsWeightedHomogeneous w d := by
  simpa using (isWeightedHomogeneous_C w c).mul h

private lemma hom_one_var (w : Fin 3 → ℕ) {f : R} {d : ℕ} {i : Fin 3}
    (hi : 0 < w i) (hf : f.IsWeightedHomogeneous w d) (hn : f ≠ 0)
    (hs : ∀ e : Fin 3 →₀ ℕ, f.coeff e ≠ 0 → ∀ j, j ≠ i → e j = 0) :
    ∃ c : ℚ, ∃ n : ℕ, c ≠ 0 ∧ n * w i = d ∧ f = C c * X i ^ n := by
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hn
  have he' := mem_support_iff.mp he
  have single : ∀ m : Fin 3 →₀ ℕ, f.coeff m ≠ 0 → m = Finsupp.single i (m i) := by
    intro m hm
    ext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Finsupp.single_eq_of_ne hj, hs m hm j hj]
  have hw : ∀ m : Fin 3 →₀ ℕ, f.coeff m ≠ 0 → m i * w i = d := by
    intro m hm
    conv_lhs => rw [show m i * w i = Finsupp.weight w (Finsupp.single i (m i)) from
      (weight_single w i (m i)).symm]
    rw [← single m hm]
    exact hf hm
  refine ⟨f.coeff e, e i, he', hw e he', ?_⟩
  ext m
  rw [coeff_C_mul, coeff_X_pow]
  by_cases hm : Finsupp.single i (e i) = m
  · rw [if_pos hm, mul_one]
    exact congrArg (fun q => f.coeff q) ((single e he').trans hm).symm
  · rw [if_neg hm, mul_zero]
    by_contra hn'
    have h : m i = e i := Nat.eq_of_mul_eq_mul_right hi ((hw m hn').trans (hw e he').symm)
    exact hm (by rw [← h, ← single m hn'])

private lemma factor_weighted_X (w : Fin 3 → ℕ) (ha : 0 < w 0)
    {f : R} {d : ℕ} (hf : f.IsWeightedHomogeneous w d) (hn : f ≠ 0) :
    ∃ r e : ℕ, ∃ g : R, f = x ^ r * g ∧ d = e + r * w 0 ∧
      g.IsWeightedHomogeneous w e ∧ eraseVar 0 g ≠ 0 := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases h : eraseVar 0 f = 0
    · obtain ⟨g, rfl⟩ := (eraseVar_eq_zero_iff 0 f).mp h
      have hg : g ≠ 0 := by intro hg; exact hn (by simp [hg])
      obtain ⟨hgh, hle⟩ := hom_of_X_pow_mul (n := 1) (by simpa using hf)
      have hd : w 0 ≤ d := by simpa using hle hg
      have hg' : g.IsWeightedHomogeneous w (d - w 0) := by simpa using hgh
      obtain ⟨r, e, p, hp, hd', hph, hpn⟩ := ih (d - w 0) (by omega) hg' hg
      refine ⟨r + 1, e, p, ?_, ?_, hph, hpn⟩
      · rw [hp, pow_succ']; ring
      · rw [Nat.add_mul, one_mul]; omega
    · exact ⟨0, d, f, by simp, by simp, hf, h⟩

private lemma pderiv_surj (i : Fin 3) : Function.Surjective (pderiv (R := ℚ) i) := by
  intro f
  induction f using MvPolynomial.induction_on' with
  | add a b ia ib =>
    obtain ⟨g, hg⟩ := ia
    obtain ⟨h, hh⟩ := ib
    exact ⟨g + h, by rw [map_add, hg, hh]⟩
  | monomial e c =>
    refine ⟨monomial (e + Finsupp.single i 1) (c / ((e i : ℚ) + 1)), ?_⟩
    rw [pderiv_monomial, add_tsub_cancel_right]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ _ (by positivity)]

private lemma exists_weighted_primitive (w : Fin 3 → ℕ) {f : R} {d : ℕ}
    (i j : Fin 3) (hij : j ≠ i) (hf : f.IsWeightedHomogeneous w d) (hj : pderiv j f = 0) :
    ∃ F : R, F.IsWeightedHomogeneous w (d + w i) ∧ pderiv i F = f ∧ pderiv j F = 0 := by
  let G := ∑ e ∈ f.support, monomial (e + Finsupp.single i 1) (f.coeff e / ((e i : ℚ) + 1))
  have hpd (e : Fin 3 →₀ ℕ) :
      pderiv i (monomial (e + Finsupp.single i 1) (f.coeff e / ((e i : ℚ) + 1))) =
        monomial e (f.coeff e) := by
    rw [pderiv_monomial, add_tsub_cancel_right]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ _ (by positivity)]
  refine ⟨G, ?_, ?_, ?_⟩
  · refine IsWeightedHomogeneous.sum _ _ _ fun e he => ?_
    apply isWeightedHomogeneous_monomial
    rw [map_add, weight_single, one_mul, hf (mem_support_iff.mp he)]
  · simp only [G, map_sum, hpd]
    exact f.as_sum.symm
  · rw [pderiv_eq_zero_iff_no_var] at hj ⊢
    intro e he
    simp only [G, coeff_sum] at he
    obtain ⟨m, hm, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [coeff_monomial] at hne
    split_ifs at hne with hme
    · rw [← hme, Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero]
      exact hj m (mem_support_iff.mp hm)
    · contradiction

/-! ### Invariants of a triangular derivation -/

private noncomputable def triDer (a p : R) : Derivation ℚ R R :=
  a • pderiv 1 + p • pderiv 2

private lemma triDer_apply (a p f : R) :
    triDer a p f = a * pderiv 1 f + p * pderiv 2 f := by
  rfl

@[simp] private lemma triDer_x (a p : R) : triDer a p x = 0 := by
  simp [triDer_apply]
@[simp] private lemma triDer_y (a p : R) : triDer a p y = a := by
  simp [triDer_apply]
@[simp] private lemma triDer_z (a p : R) : triDer a p z = p := by
  simp [triDer_apply]

private lemma der_mul_x_pow (δ : Derivation ℚ R R) (hx : δ x = 0) (n : ℕ) (f : R) :
    δ (x ^ n * f) = x ^ n * δ f := by
  have hn : δ (x ^ n) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, Derivation.leibniz, hx, ih]
  simp [Derivation.leibniz, hn, smul_eq_mul]

private noncomputable def invSub (U : R) : R →ₐ[ℚ] R :=
  aeval ![x, y, U]

@[simp] private lemma invSub_x (U : R) : invSub U x = x := by simp [invSub]
@[simp] private lemma invSub_y (U : R) : invSub U y = y := by simp [invSub]
@[simp] private lemma invSub_z (U : R) : invSub U z = U := by simp [invSub]

private lemma invSub_injective (s : ℕ) {F : R} (hF : pderiv 2 F = 0) :
    Function.Injective (invSub (x ^ s * z - F)) := by
  let K := FractionRing R
  let ι : R →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  have hx : ι (x ^ s) ≠ 0 := fun h => (pow_ne_zero s (X_ne_zero 0)) (hinj (h.trans (map_zero ι).symm))
  let v : Fin 3 → K := ![ι x, ι y, (ι z + ι F) / ι (x ^ s)]
  let ψ : R →ₐ[ℚ] K := aeval v
  have hψF : ψ F = ι F := by
    have hι : aeval (fun i : Fin 3 => ι (X i)) = ι := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    rw [← AlgHom.congr_fun hι F]
    apply aeval_eq_of_no_var
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact (pderiv_eq_zero_iff_no_var 2 F).mp hF
  have hcomp : ψ.comp (invSub (x ^ s * z - F)) = ι := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change ψ (invSub _ x) = ι x
      simp [ψ, v]
    · change ψ (invSub _ y) = ι y
      simp [ψ, v]
    · change ψ (invSub _ z) = ι z
      rw [invSub_z, map_sub, map_mul, map_pow, hψF, show ψ x = ι x by simp [ψ, v],
        show ψ z = (ι z + ι F) / ι (x ^ s) by simp [ψ, v], ← map_pow]
      rw [mul_comm (ι (x ^ s)), div_mul_cancel₀ _ hx, add_sub_cancel_right]
  intro a b hab
  apply hinj
  rw [← AlgHom.congr_fun hcomp a, ← AlgHom.congr_fun hcomp b]
  exact congrArg ψ hab

private lemma invSub_clear (s : ℕ) (F : R) (hF : pderiv 2 F = 0) (f : R) :
    ∃ n : ℕ, ∃ P : R, x ^ n * f = invSub (x ^ s * z - F) P := by
  let φ := invSub (x ^ s * z - F)
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add a b ia ib =>
    obtain ⟨n, A, ha⟩ := ia
    obtain ⟨m, B, hb⟩ := ib
    refine ⟨n + m, x ^ m * A + x ^ n * B, ?_⟩
    change x ^ (n + m) * (a + b) = φ _
    simp only [map_add, map_mul, map_pow, φ, invSub_x]
    rw [← ha, ← hb, pow_add]
    ring
  | mul_X a i ia =>
    obtain ⟨n, A, ha⟩ := ia
    fin_cases i
    · refine ⟨n, A * x, ?_⟩
      change x ^ n * (a * x) = φ (A * x)
      rw [map_mul, show φ x = x by simp [φ], ← ha, mul_assoc]
    · refine ⟨n, A * y, ?_⟩
      change x ^ n * (a * y) = φ (A * y)
      rw [map_mul, show φ y = y by simp [φ], ← ha, mul_assoc]
    · have hφF : φ F = F := by
        calc
          φ F = aeval X F := by
            apply aeval_eq_of_no_var
            intro j hj
            fin_cases j
            · exact (hj rfl).elim
            · exact (hj rfl).elim
            · exact (pderiv_eq_zero_iff_no_var 2 F).mp hF
          _ = F := aeval_X_left_apply F
      refine ⟨n + s, A * (z + F), ?_⟩
      change x ^ (n + s) * (a * z) = φ (A * (z + F))
      rw [map_mul, map_add, hφF, ← ha, show φ z = x ^ s * z - F by simp [φ], pow_add]
      ring

private lemma triDer_invSub {a p U : R} (hU : triDer a p U = 0)
    (ha : invSub U a = a) (f : R) :
    triDer a p (invSub U f) = invSub U (a * pderiv 1 f) := by
  have hsum (g : R) :
      ∑ i : Fin 3, (![0, a, p] : Fin 3 → R) i * pderiv i g = triDer a p g := by
    simp [Fin.sum_univ_three, triDer_apply]
  change triDer a p (aeval ![x, y, U] f) = _
  rw [← hsum, deriv_comp_aeval]
  have h0 : ∑ i : Fin 3, (![0, a, p] : Fin 3 → R) i * pderiv i (![x, y, U] 0) = 0 := by
    rw [hsum]; exact triDer_x a p
  have h1 : ∑ i : Fin 3, (![0, a, p] : Fin 3 → R) i * pderiv i (![x, y, U] 1) = a := by
    rw [hsum]; exact triDer_y a p
  have h2 : ∑ i : Fin 3, (![0, a, p] : Fin 3 → R) i * pderiv i (![x, y, U] 2) = 0 := by
    rw [hsum]; exact hU
  rw [Fin.sum_univ_three, h0, h1, h2, mul_zero, mul_zero, zero_add, add_zero]
  change invSub U (pderiv 1 f) * a = _
  rw [map_mul, ha, mul_comm]

private lemma invSub_approximation {m s : ℕ} {p F : R} (hF : pderiv 2 F = 0)
    (hU : triDer (x ^ m) p (x ^ s * z - F) = 0)
    {G f q : R} (hG : pderiv 1 G = 0)
    (hf : triDer (x ^ m) p f = invSub (x ^ s * z - F) G * q) :
    ∃ n : ℕ, ∃ h Q : R, pderiv 1 h = 0 ∧
      x ^ n * f = invSub (x ^ s * z - F) h + invSub (x ^ s * z - F) G * Q := by
  let U := x ^ s * z - F
  let φ := invSub U
  let δ := triDer (x ^ m) p
  obtain ⟨n, P, hP⟩ := invSub_clear s F hF f
  obtain ⟨l, B, hB⟩ := invSub_clear s F hF q
  have hPd : φ (x ^ m * pderiv 1 P) = x ^ n * (φ G * q) := by
    calc
      _ = δ (φ P) := (triDer_invSub hU (by simp) P).symm
      _ = δ (x ^ n * f) := congrArg δ hP.symm
      _ = _ := by rw [der_mul_x_pow δ (triDer_x _ _), hf]
  have hP' : pderiv 1 (x ^ (l + m) * P) = G * (x ^ n * B) := by
    apply invSub_injective s hF
    change φ (pderiv 1 (x ^ (l + m) * P)) = φ _
    rw [der_mul_x_pow _ (by simp), pow_add, mul_assoc]
    simp only [map_mul, map_pow, φ, invSub_x]
    have hPd' : x ^ m * φ (pderiv 1 P) = x ^ n * (φ G * q) := by
      simpa only [map_mul, map_pow, invSub_x, φ] using hPd
    rw [hPd', ← hB]
    ring
  obtain ⟨T, hT⟩ := pderiv_surj 1 (x ^ n * B)
  refine ⟨l + m + n, x ^ (l + m) * P - G * T, φ T, ?_, ?_⟩
  · rw [map_sub, hP', pderiv_mul, hG, hT, zero_mul, zero_add, sub_self]
  · change _ = φ _ + φ _ * φ _
    rw [map_sub, map_mul φ G T, sub_add_cancel, map_mul, map_pow, show φ x = x by simp [φ],
      ← hP, pow_add, mul_assoc]

private lemma weighted_component_aeval {w v : Fin 3 → ℕ} {vals : Fin 3 → R}
    (hvals : ∀ i, (vals i).IsWeightedHomogeneous w (v i)) (d : ℕ) (f : R) :
    weightedHomogeneousComponent w d (aeval vals f) =
      aeval vals (weightedHomogeneousComponent v d f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial e c =>
    have hmono : (monomial e c).IsWeightedHomogeneous v (Finsupp.weight v e) :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    have himage : (aeval vals (monomial e c)).IsWeightedHomogeneous w (Finsupp.weight v e) := by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
        MvPolynomial.algebraMap_eq, weight_eq_sum, Fin.sum_univ_three]
      have hpow (i : Fin 3) : (vals i ^ e i).IsWeightedHomogeneous w (e i * v i) := by
        simpa [smul_eq_mul] using (hvals i).pow (e i)
      exact hom_C_mul (((hpow 0).mul (hpow 1)).mul (hpow 2)) c
    by_cases hd : d = Finsupp.weight v e
    · subst d; rw [hmono.weightedHomogeneousComponent_same, himage.weightedHomogeneousComponent_same]
    · rw [hmono.weightedHomogeneousComponent_ne _ hd, himage.weightedHomogeneousComponent_ne _ hd, map_zero]

private lemma invSub_hom_values {w : Fin 3 → ℕ} {W : ℕ} {U : R}
    (hU : U.IsWeightedHomogeneous w W) :
    ∀ i, ((![x, y, U] : Fin 3 → R) i).IsWeightedHomogeneous w ((![w 0, w 1, W] : Fin 3 → ℕ) i) := by
  intro i
  fin_cases i
  · exact isWeightedHomogeneous_X ℚ w 0
  · exact isWeightedHomogeneous_X ℚ w 1
  · exact hU

private lemma graded_approximation {w : Fin 3 → ℕ} {W d n gdeg : ℕ} {U f G h Q : R}
    (hU : U.IsWeightedHomogeneous w W) (hf : f.IsWeightedHomogeneous w d)
    (hG : (invSub U G).IsWeightedHomogeneous w gdeg) (hh : pderiv 1 h = 0)
    (heq : x ^ n * f = invSub U h + invSub U G * Q) :
    ∃ h' Q' : R, pderiv 1 h' = 0 ∧
      h'.IsWeightedHomogeneous ![w 0, w 1, W] (d + n * w 0) ∧
      x ^ n * f = invSub U h' + invSub U G * Q' := by
  let v : Fin 3 → ℕ := ![w 0, w 1, W]
  let e := d + n * w 0
  let h' := weightedHomogeneousComponent v e h
  have hh' : pderiv 1 h' = 0 := by
    apply (pderiv_eq_zero_iff_no_var 1 _).mpr
    intro m hm
    simp only [h', coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm
    · exact (pderiv_eq_zero_iff_no_var 1 _).mp hh m hm
    · contradiction
  have hleft : (x ^ n * f).IsWeightedHomogeneous w e := by
    simpa [e, Nat.add_comm] using (hom_X_pow w 0 n).mul hf
  have hcomp := congrArg (weightedHomogeneousComponent w e) heq
  rw [hleft.weightedHomogeneousComponent_same, map_add] at hcomp
  have heval : weightedHomogeneousComponent w e (invSub U h) = invSub U h' :=
    weighted_component_aeval (invSub_hom_values hU) e h
  rw [heval, mul_comm (invSub U G) Q] at hcomp
  rcases le_or_gt gdeg e with hle | hlt
  · rw [(weightedHomogeneousComponent_mul_of_hom w Q (invSub U G) hG e).2 hle,
      mul_comm _ (invSub U G)] at hcomp
    exact ⟨h', _, hh', weightedHomogeneousComponent_isWeightedHomogeneous _ _, hcomp⟩
  · rw [(weightedHomogeneousComponent_mul_of_hom w Q (invSub U G) hG e).1 hlt] at hcomp
    exact ⟨h', 0, hh', weightedHomogeneousComponent_isWeightedHomogeneous _ _, by simpa using hcomp⟩

private lemma invSub_erase (U h : R) :
    eraseVar 0 (invSub U h) = eraseVar 0 (invSub U (eraseVar 0 h)) := by
  obtain ⟨q, hq⟩ := X_dvd_sub_eraseVar 0 h
  have he := congrArg (fun p => eraseVar 0 (invSub U p)) hq
  simp only [map_sub, map_mul, invSub_x, eraseVar_X] at he
  exact sub_eq_zero.mp he

private lemma invSub_erase_pow {U h : R} {l : ℕ} {c : ℚ}
    (hh : eraseVar 0 h = C c * z ^ l) :
    eraseVar 0 (invSub U h) = C c * (eraseVar 0 U) ^ l := by
  rw [invSub_erase U h, hh]
  simp

private lemma residue_no_y (v : Fin 3 → ℕ) {d : ℕ} {h : R} (hv : 0 < v 2)
    (hh : h.IsWeightedHomogeneous v d) (hy : pderiv 1 h = 0) :
    eraseVar 0 h = 0 ∨ ∃ c : ℚ, ∃ l : ℕ, c ≠ 0 ∧ l * v 2 = d ∧
      eraseVar 0 h = C c * z ^ l := by
  by_cases hn : eraseVar 0 h = 0
  · exact Or.inl hn
  · right
    apply hom_one_var v hv (eraseVar_hom hh 0) hn
    intro e he j hj
    have e0 : e 0 = 0 := by
      by_contra h0; exact he (by simp [coeff_eraseVar, h0])
    have hne : h.coeff e ≠ 0 := by simpa [coeff_eraseVar, e0] using he
    have e1 := (pderiv_eq_zero_iff_no_var 1 h).mp hy e hne
    fin_cases j
    · exact e0
    · exact e1
    · exact (hj rfl).elim

private lemma no_y_of_x_mul {h : R} (hh : pderiv 1 (x * h) = 0) : pderiv 1 h = 0 := by
  rw [pderiv_mul, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), zero_mul, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left (X_ne_zero 0)

private lemma descend_invariant {v : Fin 3 → ℕ} {U f : R} {d n : ℕ}
    (hv : 0 < v 2) (hU : eraseVar 0 U ≠ 0)
    (he : ∃ h : R, pderiv 1 h = 0 ∧ h.IsWeightedHomogeneous v (d + n * v 0) ∧
      x ^ n * f = invSub U h) :
    ∃ h : R, pderiv 1 h = 0 ∧ h.IsWeightedHomogeneous v d ∧ f = invSub U h := by
  induction n with
  | zero =>
    obtain ⟨h, hy, hh, heq⟩ := he
    exact ⟨h, hy, by simpa using hh, by simpa using heq⟩
  | succ n ih =>
    obtain ⟨h, hy, hh, heq⟩ := he
    have hzero : eraseVar 0 (invSub U h) = 0 := by
      rw [← heq, map_mul, map_pow, eraseVar_X, if_pos rfl, zero_pow (Nat.succ_ne_zero _), zero_mul]
    have hhzero : eraseVar 0 h = 0 := by
      rcases residue_no_y v hv hh hy with h0 | ⟨c, l, hc, _, hr⟩
      · exact h0
      · rw [invSub_erase_pow hr] at hzero
        exact (mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hU) hzero).elim
    obtain ⟨h', hr⟩ := (eraseVar_eq_zero_iff 0 h).mp hhzero
    have hy' : pderiv 1 h' = 0 := no_y_of_x_mul (hr ▸ hy)
    have hh₀ : (x ^ 1 * h').IsWeightedHomogeneous v (d + (n + 1) * v 0) := by
      simpa [← hr] using hh
    have hh' := (hom_of_X_pow_mul hh₀).1
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel] at hh'
    apply ih
    refine ⟨h', hy', hh', ?_⟩
    rw [pow_succ', mul_assoc, hr, map_mul, invSub_x] at heq
    exact mul_left_cancel₀ (X_ne_zero 0) heq

/-! The residue of a homogeneous polynomial in the invariant coordinates is a single power of
the invariant variable. Subtracting a multiple of the first relation eliminates that power
and makes it possible to divide by the first variable. -/

private lemma peel_invariant {v : Fin 3 → ℕ} {G h : R} {l d : ℕ} {b : ℚ}
    (hv : 0 < v 2) (hb : b ≠ 0) (hG : pderiv 1 G = 0)
    (hGh : G.IsWeightedHomogeneous v (l * v 2)) (hGr : eraseVar 0 G = C b * z ^ l)
    (hh : pderiv 1 h = 0) (hhh : h.IsWeightedHomogeneous v d) (hdeg : l * v 2 < d + v 2) :
    ∃ t h' : R, pderiv 1 h' = 0 ∧ h'.IsWeightedHomogeneous v (d - v 0) ∧
      h = G * t + x * h' := by
  have divide (g : R) (hg : g.IsWeightedHomogeneous v d) (hyg : pderiv 1 g = 0)
      (h0 : eraseVar 0 g = 0) :
      ∃ h' : R, pderiv 1 h' = 0 ∧ h'.IsWeightedHomogeneous v (d - v 0) ∧ g = x * h' := by
    obtain ⟨h', heq⟩ := (eraseVar_eq_zero_iff 0 g).mp h0
    have hhpow : (x ^ 1 * h').IsWeightedHomogeneous v d := by simpa [← heq] using hg
    exact ⟨h', no_y_of_x_mul (heq ▸ hyg), by simpa using (hom_of_X_pow_mul hhpow).1, heq⟩
  rcases residue_no_y v hv hhh hh with h0 | ⟨c, j, _, hjd, hr⟩
  · obtain ⟨h', hy', hh', heq⟩ := divide h hhh hh h0
    exact ⟨0, h', hy', hh', by simpa using heq⟩
  · have hlj : l ≤ j := by
      by_contra! h
      have hmul := Nat.mul_le_mul_right (v 2) (show j + 1 ≤ l by omega)
      rw [Nat.add_mul, one_mul, hjd] at hmul
      omega
    let t := C (c / b) * z ^ (j - l)
    have htd : pderiv 1 t = 0 := by
      rw [pderiv_C_mul]
      have hpow : pderiv 1 (z ^ (j - l)) = 0 := by
        generalize j - l = n
        induction n with
        | zero => simp
        | succ n ih => simp [pow_succ, ih]
      rw [hpow, mul_zero]
    have hwt := hGh.mul (hom_C_mul (hom_X_pow v 2 (j - l)) (c / b))
    have hw : l * v 2 + (j - l) * v 2 = d := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hlj, hjd]
    rw [hw] at hwt
    have h0 : eraseVar 0 (h - G * t) = 0 := by
      simp only [map_sub, map_mul, hr, hGr, t, algHom_C, map_pow, eraseVar_X, if_neg (by decide : (2 : Fin 3) ≠ 0)]
      have hc : b * (c / b) = c := by field_simp
      rw [MvPolynomial.algebraMap_eq, mul_mul_mul_comm, ← map_mul, hc, ← pow_add, Nat.add_sub_of_le hlj, sub_self]
    have hyd : pderiv 1 (h - G * t) = 0 := by simp [hh, hG, htd]
    obtain ⟨h', hy', hh', heq⟩ := divide _ (hhh.sub hwt) hyd h0
    exact ⟨t, h', hy', hh', by linear_combination heq⟩

private lemma descend_mod_invariant {v : Fin 3 → ℕ} {U G f : R} {d n l : ℕ} {b : ℚ}
    (hv : 0 < v 2) (hb : b ≠ 0) (hG : pderiv 1 G = 0)
    (hGh : G.IsWeightedHomogeneous v (l * v 2)) (hGr : eraseVar 0 G = C b * z ^ l)
    (hU : eraseVar 0 U ≠ 0) (hd : l * v 2 ≤ d)
    (he : ∃ h Q : R, pderiv 1 h = 0 ∧ h.IsWeightedHomogeneous v (d + n * v 0) ∧
      x ^ n * f = invSub U h + invSub U G * Q) :
    ∃ h Q : R, pderiv 1 h = 0 ∧ h.IsWeightedHomogeneous v d ∧
      f = invSub U h + invSub U G * Q := by
  induction n with
  | zero =>
    obtain ⟨h, Q, hy, hh, heq⟩ := he
    exact ⟨h, Q, hy, by simpa using hh, by simpa using heq⟩
  | succ n ih =>
    obtain ⟨h, Q, hy, hh, heq⟩ := he
    obtain ⟨t, h', hy', hh', ht⟩ := peel_invariant hv hb hG hGh hGr hy hh (by omega)
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_sub_cancel] at hh'
    have hmain : x * (x ^ n * f - invSub U h') = invSub U G * (invSub U t + Q) := by
      rw [ht, map_add, map_mul, map_mul, invSub_x, pow_succ', mul_assoc] at heq
      linear_combination heq
    have hGn : ¬ x ∣ invSub U G := by
      rw [← eraseVar_eq_zero_iff, invSub_erase_pow hGr]
      exact mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero _ hU)
    have hdiv : x ∣ invSub U t + Q := (X_dvd_mul_iff.mp ⟨_, hmain.symm⟩).resolve_left hGn
    obtain ⟨q, hq⟩ := hdiv
    apply ih
    refine ⟨h', q, hy', hh', ?_⟩
    rw [hq, mul_left_comm] at hmain
    exact sub_eq_iff_eq_add'.mp (mul_left_cancel₀ (X_ne_zero 0) hmain)

private lemma truncate_invariant {v : Fin 3 → ℕ} {G h : R} {l d n : ℕ} {b : ℚ}
    (hv : 0 < v 2) (hb : b ≠ 0) (hG : pderiv 1 G = 0)
    (hGh : G.IsWeightedHomogeneous v (l * v 2)) (hGr : eraseVar 0 G = C b * z ^ l)
    (hh : pderiv 1 h = 0) (hhh : h.IsWeightedHomogeneous v d)
    (hdeg : ∀ j < n, l * v 2 < (d - j * v 0) + v 2) :
    ∃ t Q : R, h = G * t + x ^ n * Q := by
  induction n generalizing h d with
  | zero => exact ⟨0, h, by simp⟩
  | succ n ih =>
    obtain ⟨t, h', hy', hh', ht⟩ := peel_invariant hv hb hG hGh hGr hh hhh
      (by simpa using hdeg 0 (Nat.zero_lt_succ n))
    obtain ⟨u, Q, hu⟩ := ih hy' hh' (fun j hj => by
      rw [Nat.sub_sub, Nat.add_comm (v 0), ← Nat.succ_mul]
      exact hdeg (j + 1) (by omega))
    refine ⟨t + x * u, Q, ?_⟩
    rw [ht, hu, pow_succ']
    ring

/-! ### Dimension bounds and degree ordering -/

private lemma ofList_ofFn (g : Fin 3 → R) :
    Ideal.ofList (List.ofFn g) = Ideal.span (Set.range g) := by
  change Ideal.span {r | r ∈ List.ofFn g} = _
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_range]

private lemma dim_poly : ringKrullDim R = 3 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  simp

private lemma not_two_generators {I : Ideal R} (hI : ringKrullDim (R ⧸ I) + 3 ≤ 3)
    {a b : R} (ha : a.coeff 0 = 0) (hb : b.coeff 0 = 0)
    (hle : I ≤ Ideal.span {a, b}) : False := by
  let P₁ := RingHom.ker (eraseVar 0).toRingHom
  let P₂ := RingHom.ker ((eraseVar 1).comp (eraseVar 0)).toRingHom
  let P₃ := RingHom.ker (constantCoeff : R →+* ℚ)
  let hp₁ : P₁.IsPrime := RingHom.ker_isPrime _
  let hp₂ : P₂.IsPrime := RingHom.ker_isPrime _
  let hp₃ : P₃.IsPrime := RingHom.ker_isPrime _
  have h01 : (⊥ : Ideal R) < P₁ := by
    refine lt_of_le_of_ne bot_le (fun he => ?_)
    have hx : x ∈ P₁ := by change eraseVar 0 x = 0; simp
    rw [← he, Ideal.mem_bot] at hx
    exact X_ne_zero 0 hx
  have h12 : P₁ < P₂ := by
    refine lt_of_le_of_ne (fun f hf => ?_) (fun he => ?_)
    · change eraseVar 1 (eraseVar 0 f) = 0
      change eraseVar 0 f = 0 at hf
      rw [hf, map_zero]
    · have hy : y ∈ P₂ := by change eraseVar 1 (eraseVar 0 y) = 0; simp
      rw [← he] at hy
      change eraseVar 0 y = 0 at hy
      simp at hy
  have h23 : P₂ < P₃ := by
    refine lt_of_le_of_ne (fun f hf => ?_) (fun he => ?_)
    · change f.coeff 0 = 0
      change eraseVar 1 (eraseVar 0 f) = 0 at hf
      simpa [coeff_eraseVar] using congrArg (coeff 0) hf
    · have hz : z ∈ P₃ := by change constantCoeff z = 0; simp
      rw [← he] at hz
      change eraseVar 1 (eraseVar 0 z) = 0 at hz
      simp at hz
  have hP₁ : 1 ≤ P₁.height := by
    simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime h01
  have hP₂ : 2 ≤ P₂.height := by
    calc
      2 = 1 + 1 := by decide
      _ ≤ P₁.height + 1 := add_le_add hP₁ le_rfl
      _ ≤ P₂.height := Ideal.height_add_one_le_of_lt_of_isPrime h12
  have hP₃ : 3 ≤ P₃.height := by
    calc
      3 = 2 + 1 := by decide
      _ ≤ P₂.height + 1 := add_le_add hP₂ le_rfl
      _ ≤ P₃.height := Ideal.height_add_one_le_of_lt_of_isPrime h23
  have hc : ({a, b} : Set R).encard ≤ 2 := by
    calc
      _ ≤ ({b} : Set R).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; decide
  have hsub : ({a, b} : Set R) ⊆ P₃ := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  have h := Ideal.height_le_ringKrullDim_quotient_add_encard (p := P₃) _ hsub
  have hdim := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle)
  have hc' : (({a, b} : Set R).encard : WithBot ℕ∞) ≤ 2 :=
    WithBot.coe_le_coe.mpr hc
  have hp' : (3 : WithBot ℕ∞) ≤ P₃.height := WithBot.coe_le_coe.mpr hP₃
  have h3 : 3 ≤ ringKrullDim (R ⧸ I) + 2 := hp'.trans (h.trans (add_le_add hdim hc'))
  have h4 : (4 : WithBot ℕ∞) ≤ 3 := by
    calc
      4 = 3 + 1 := by norm_num
      _ ≤ (ringKrullDim (R ⧸ I) + 2) + 1 := add_le_add h3 le_rfl
      _ = ringKrullDim (R ⧸ I) + 3 := by rw [add_assoc]; norm_num
      _ ≤ 3 := hI
  norm_num at h4

private lemma no_polynomial_quotient {I : Ideal R} (hI : ringKrullDim (R ⧸ I) + 3 ≤ 3)
    (ev : R →ₐ[ℚ] Polynomial ℚ) (hev : Function.Surjective ev)
    (hker : I ≤ RingHom.ker ev.toRingHom) : False := by
  let e := Ideal.Quotient.lift I ev.toRingHom (fun _ h => hker h)
  have hes : Function.Surjective e := by
    intro p
    obtain ⟨q, rfl⟩ := hev p
    exact ⟨Ideal.Quotient.mk I q, rfl⟩
  have hdim := ringKrullDim_le_of_surjective e hes
  have hp : ringKrullDim (Polynomial ℚ) = 1 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  rw [hp] at hdim
  have h : (4 : WithBot ℕ∞) ≤ 3 := by
    calc
      4 = 1 + 3 := by norm_num
      _ ≤ ringKrullDim (R ⧸ I) + 3 := add_le_add hdim le_rfl
      _ ≤ 3 := hI
  norm_num at h

private lemma lt_generators {w : Fin 3 → ℕ} {g : Fin 3 → R} {d : Fin 3 → ℕ}
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (d i))
    {m drop : ℕ} (hdrop : 0 < drop) (hm : m * w 0 = w 1 - drop)
    (h1 : drop ≤ w 1) (h2 : drop ≤ w 2)
    {p : R} (hp : p.IsWeightedHomogeneous w (w 2 - drop))
    {j : Fin 3} (hmem : triDer (x ^ m) p (g j) ∈ Ideal.ofList (List.ofFn g)) :
    triDer (x ^ m) p (g j) ∈ Ideal.span {f : R | ∃ l : Fin 3, d l < d j ∧ f = g l} := by
  let P : Fin 3 → R := ![0, x ^ m, p]
  have hP : ∀ i : Fin 3, (w i < drop ∧ P i = 0) ∨
      (drop ≤ w i ∧ (P i).IsWeightedHomogeneous w (w i - drop)) := by
    intro i
    fin_cases i
    · change (w 0 < drop ∧ P 0 = 0) ∨ (drop ≤ w 0 ∧ (P 0).IsWeightedHomogeneous w (w 0 - drop))
      by_cases hi : w 0 < drop
      · exact Or.inl ⟨hi, rfl⟩
      · exact Or.inr ⟨by omega, isWeightedHomogeneous_zero _ _ _⟩
    · exact Or.inr ⟨h1, by simpa [P, hm] using hom_X_pow w 0 m⟩
    · exact Or.inr ⟨h2, hp⟩
  have hsum : ∑ i : Fin 3, P i * pderiv i (g j) = triDer (x ^ m) p (g j) := by
    simp [Fin.sum_univ_three, P, triDer_apply]
  have h := isWeightedHomogeneous_lift_deriv w drop P hP (hg j)
  rw [hsum] at h
  by_cases hlt : d j < drop
  · rw [h.1 hlt]
    exact Ideal.zero_mem _
  · apply Ideal.span_mono _ (mem_span_hom_elim w g d hg (h.2 (by omega)) hmem)
    rintro f ⟨l, hl, rfl⟩
    exact ⟨l, by omega, rfl⟩

private lemma sorted_lift_relations {w : Fin 3 → ℕ} {g : Fin 3 → R} {d : Fin 3 → ℕ}
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (d i))
    (h01 : d 0 ≤ d 1) (h12 : d 1 ≤ d 2)
    {m drop : ℕ} (hdrop : 0 < drop) (hm : m * w 0 = w 1 - drop)
    (h1 : drop ≤ w 1) (h2 : drop ≤ w 2)
    {p : R} (hp : p.IsWeightedHomogeneous w (w 2 - drop))
    (hmem : ∀ j, triDer (x ^ m) p (g j) ∈ Ideal.ofList (List.ofFn g)) :
    triDer (x ^ m) p (g 0) = 0 ∧
      (∃ q, triDer (x ^ m) p (g 1) = g 0 * q) ∧
      (∃ a b, triDer (x ^ m) p (g 2) = a * g 0 + b * g 1) := by
  have ht j := lt_generators hg hdrop hm h1 h2 hp (hmem j)
  have h0 : {f : R | ∃ i : Fin 3, d i < d 0 ∧ f = g i} ⊆ ∅ := by
    rintro f ⟨i, hi, rfl⟩
    exfalso
    fin_cases i
    · change d 0 < d 0 at hi; omega
    · change d 1 < d 0 at hi; omega
    · change d 2 < d 0 at hi; omega
  have h1' : {f : R | ∃ i : Fin 3, d i < d 1 ∧ f = g i} ⊆ {g 0} := by
    rintro f ⟨i, hi, rfl⟩
    fin_cases i
    · rfl
    · change d 1 < d 1 at hi; omega
    · change d 2 < d 1 at hi; omega
  have h2' : {f : R | ∃ i : Fin 3, d i < d 2 ∧ f = g i} ⊆ {g 0, g 1} := by
    rintro f ⟨i, hi, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · change d 2 < d 2 at hi; omega
  have hz := Ideal.span_mono h0 (ht 0)
  rw [Ideal.span_empty, Ideal.mem_bot] at hz
  exact ⟨hz, Ideal.mem_span_singleton.mp (Ideal.span_mono h1' (ht 1)),
    (Ideal.mem_span_pair.mp (Ideal.span_mono h2' (ht 2))).imp
      (fun a ha => ha.imp (fun b hb => hb.symm))⟩

private lemma eval_single_pderiv {n : ℕ} (i : Fin n) (h : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)
      (MvPolynomial.pderiv i h) =
    Polynomial.derivative
      (MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0) h) := by
  let ev : MvPolynomial (Fin n) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun j : Fin n => if j = i then (Polynomial.X : Polynomial ℚ) else 0)
  change ev (MvPolynomial.pderiv i h) = Polynomial.derivative (ev h)
  induction h using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | mul_X f j ihf =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add ev, map_mul ev, map_mul ev,
      map_mul ev, Polynomial.derivative_mul, ihf]
    by_cases hji : j = i
    · subst hji
      simp [ev, MvPolynomial.aeval_X]
      ring
    · simp [ev, MvPolynomial.aeval_X, hji]

private lemma exists_sort_fin3 (w : Fin 3 → ℕ) :
    ∃ σ : Fin 3 ≃ Fin 3, w (σ 0) ≤ w (σ 1) ∧ w (σ 1) ≤ w (σ 2) := by
  by_cases h01 : w 0 ≤ w 1
  · by_cases h12 : w 1 ≤ w 2
    · exact ⟨Equiv.refl _, h01, h12⟩
    · by_cases h02 : w 0 ≤ w 2
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          rw [h0, h1]; exact h02
        · have h1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have h2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          rw [h1, h2]; omega
      · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), ?_, ?_⟩
        · have h0 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 0 = 2 := by decide
          have h1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 0 := by decide
          rw [h0, h1]; omega
        · have h1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 1 = 0 := by decide
          have h2 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) 2 = 1 := by decide
          rw [h1, h2]; exact h01
  · by_cases h02 : w 0 ≤ w 2
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · have h0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
        have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        rw [h0, h1]; omega
      · have h1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
        have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        rw [h1, h2]; exact h02
    · by_cases h12 : w 1 ≤ w 2
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), ?_, ?_⟩
        · have h0 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 0 = 1 := by decide
          have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 1 = 2 := by decide
          rw [h0, h1]; exact h12
        · have h1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 1 = 2 := by decide
          have h2 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 0 2)) 2 = 0 := by decide
          rw [h1, h2]; omega
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
          have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          rw [h0, h1]; omega
        · have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
          rw [h1, h2]; omega

private lemma isWeightedHomogeneous_const_of_zero {n : ℕ} (weights : Fin n → ℕ)
    (hw : ∀ i, 0 < weights i) {p : MvPolynomial (Fin n) ℚ}
    (hp : p.IsWeightedHomogeneous weights 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hwt := hp hne
    rw [weight_eq_sum] at hwt
    apply hm
    ext j
    have hle : m j * weights j ≤ 0 := by
      rw [← hwt]
      exact Finset.single_le_sum (fun k _ => Nat.zero_le (m k * weights k)) (Finset.mem_univ j)
    have := hw j
    have : m j = 0 := by nlinarith
    simpa using this

/-! ### Specializations for the two possible residues of the invariant -/

private lemma axis_surjective (ev : R →ₐ[ℚ] Polynomial ℚ) (i : Fin 3)
    (hi : ev (X i) = Polynomial.X) : Function.Surjective ev := by
  have he : ev.comp (Polynomial.aeval (X i)) = AlgHom.id ℚ _ := by
    apply Polynomial.algHom_ext
    simpa using hi
  intro p
  exact ⟨Polynomial.aeval (X i) p, AlgHom.congr_fun he p⟩

private lemma axis_erase (ev : R →ₐ[ℚ] Polynomial ℚ) (hx : ev x = 0) (f : R) :
    ev (eraseVar 0 f) = ev f := by
  obtain ⟨q, hq⟩ := X_dvd_sub_eraseVar 0 f
  have he := congrArg ev hq
  simp only [map_sub, map_mul, hx, zero_mul] at he
  exact (sub_eq_zero.mp he).symm

private lemma axis_constant (ev : R →ₐ[ℚ] Polynomial ℚ)
    (hv : ∀ i, (ev (X i)).coeff 0 = 0) (f : R) : (ev f).coeff 0 = f.coeff 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, coeff_add, hp, hq]
  | mul_X p i _ =>
    rw [map_mul, Polynomial.mul_coeff_zero, hv, mul_zero]
    simp [MvPolynomial.coeff_mul_X']

private lemma derivative_along_axis (ev : R →ₐ[ℚ] Polynomial ℚ)
    (δ : Derivation ℚ R R) (h : ∀ i, ev (δ (X i)) = Polynomial.derivative (ev (X i))) (f : R) :
    ev (δ f) = Polynomial.derivative (ev f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp, h i]
    ring

private lemma pderiv_pow_dvd {f : R} {i : Fin 3} {j : ℕ}
    (hpos : ∀ e : Fin 3 →₀ ℕ, f.coeff e ≠ 0 → 0 < e i)
    (hd : X i ^ j ∣ pderiv i f) : X i ^ (j + 1) ∣ f := by
  rw [X_pow_dvd_iff] at hd ⊢
  intro e he
  let m := e - Finsupp.single i 1
  have heq : m + Finsupp.single i 1 = e := by
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (hpos e he))
  have hm : (pderiv i f).coeff m ≠ 0 := by
    rw [coeff_pderiv, heq]
    exact mul_ne_zero he (by positivity)
  have := hd m hm
  simp only [m, Finsupp.tsub_apply, Finsupp.single_eq_same] at this
  have := hpos e he
  omega

private structure AxisMode (w : Fin 3 → ℕ) (δ : Derivation ℚ R R) (s : ℕ) (U : R) where
  ev : R →ₐ[ℚ] Polynomial ℚ
  J : Ideal R
  surj : Function.Surjective ev
  ev_x : ev x = 0
  coeff_zero : ∀ i, (ev (X i)).coeff 0 = 0
  le_ker : J ≤ RingHom.ker ev.toRingHom
  U_mem : eraseVar 0 U ∈ J
  deriv_zero : ∀ f, eraseVar 0 (δ f) ∈ J → Polynomial.derivative (ev f) = 0
  approx_mem : ∀ {f d}, f.IsWeightedHomogeneous w d → 0 < d →
    x ^ (s + 1) ∣ δ f → eraseVar 0 f ∈ J

private lemma axis_eq_zero_of_deriv (ev : R →ₐ[ℚ] Polynomial ℚ)
    (hv : ∀ i, (ev (X i)).coeff 0 = 0) {w : Fin 3 → ℕ} {d : ℕ} {f : R}
    (hf : f.IsWeightedHomogeneous w d) (hd : 0 < d)
    (h : Polynomial.derivative (ev f) = 0) : ev f = 0 := by
  rw [Polynomial.eq_C_of_derivative_eq_zero h, axis_constant ev hv,
    coeff_zero_of_isWeightedHomogeneous_pos w hf hd, map_zero]

private noncomputable def axisMode_zero (w : Fin 3 → ℕ) {F q : R} {e : ℕ}
    (hFh : F.IsWeightedHomogeneous w e) (he : 0 < e)
    (hF : pderiv 1 F = q) (hFz : pderiv 2 F = 0) (hqz : pderiv 2 q = 0) :
    AxisMode w (triDer (x ^ 0) q) 0 (x ^ 0 * z - F) := by
  let vy : Fin 3 → Polynomial ℚ := fun j => if j = 1 then Polynomial.X else 0
  let ey : R →ₐ[ℚ] Polynomial ℚ := aeval vy
  let v : Fin 3 → Polynomial ℚ := ![0, Polynomial.X, ey F]
  let ev : R →ₐ[ℚ] Polynomial ℚ := aeval v
  have hx : ev x = 0 := by simp [ev, v]
  have hy : ev y = Polynomial.X := by simp [ev, v]
  have hz : ev z = ey F := by simp [ev, v]
  have hev_eq (f : R) (hf : pderiv 2 f = 0) : ev f = ey f := by
    apply aeval_eq_of_no_var
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact (pderiv_eq_zero_iff_no_var 2 f).mp hf
  have hcv : ∀ i, (ey (X i)).coeff 0 = 0 := by
    intro i
    fin_cases i <;> simp [ey, vy]
  have hcoeff : ∀ i, (ev (X i)).coeff 0 = 0 := by
    intro i
    fin_cases i
    · change (ev x).coeff 0 = 0; simp [hx]
    · change (ev y).coeff 0 = 0; simp [hy]
    · change (ev z).coeff 0 = 0
      rw [hz, axis_constant ey hcv, coeff_zero_of_isWeightedHomogeneous_pos w hFh he]
  have hder (f : R) : ev (triDer (x ^ 0) q f) = Polynomial.derivative (ev f) := by
    apply derivative_along_axis
    intro i
    fin_cases i
    · change ev (triDer _ _ x) = Polynomial.derivative (ev x); simp [hx]
    · change ev (triDer _ _ y) = Polynomial.derivative (ev y); simp [hy]
    · change ev (triDer _ _ z) = Polynomial.derivative (ev z)
      rw [triDer_z, hev_eq q hqz, hz]
      have ht := eval_single_pderiv (1 : Fin 3) F
      change ey (pderiv 1 F) = Polynomial.derivative (ey F) at ht
      rwa [hF] at ht
  refine ⟨ev, RingHom.ker ev.toRingHom, axis_surjective ev 1 hy, hx, hcoeff, le_rfl, ?_, ?_, ?_⟩
  · change ev (eraseVar 0 (x ^ 0 * z - F)) = 0
    rw [axis_erase ev hx, map_sub, pow_zero, one_mul, hz, hev_eq F hFz, sub_self]
  · intro f hf
    change ev (eraseVar 0 (triDer (x ^ 0) q f)) = 0 at hf
    rwa [axis_erase ev hx, hder] at hf
  · intro f d hf hd hdiv
    change ev (eraseVar 0 f) = 0
    rw [axis_erase ev hx]
    apply axis_eq_zero_of_deriv ev hcoeff hf hd
    rw [← hder, ← axis_erase ev hx (triDer (x ^ 0) q f)]
    rw [Nat.zero_add, pow_one, ← eraseVar_eq_zero_iff] at hdiv
    rw [hdiv, map_zero]

private noncomputable def axisMode_pos (w : Fin 3 → ℕ) {s j : ℕ} (hs : 0 < s) {q U : R} {c : ℚ}
    (hc : c ≠ 0) (hq : eraseVar 0 q = C c * y ^ j)
    (hU : y ^ (j + 1) ∣ eraseVar 0 U) :
    AxisMode w (triDer (x ^ s) q) s U := by
  let v : Fin 3 → Polynomial ℚ := fun i => if i = 2 then Polynomial.X else 0
  let ev : R →ₐ[ℚ] Polynomial ℚ := aeval v
  have hx : ev x = 0 := by simp [ev, v]
  have hy : ev y = 0 := by simp [ev, v]
  have hz : ev z = Polynomial.X := by simp [ev, v]
  let J : Ideal R := Ideal.span {y ^ (j + 1)}
  have hle : J ≤ RingHom.ker ev.toRingHom := by
    rw [Ideal.span_le]
    intro f hf
    obtain rfl : f = y ^ (j + 1) := hf
    change ev (y ^ (j + 1)) = 0
    simp [hy]
  refine ⟨ev, J, axis_surjective ev 2 hz, hx, ?_, hle, Ideal.mem_span_singleton.mpr hU, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [ev, v]
  · intro f hf
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hf
    rw [triDer_apply, map_add, map_mul, map_mul, map_pow, eraseVar_X, if_pos rfl,
      zero_pow (Nat.ne_of_gt hs), zero_mul, zero_add, hq] at ha
    rw [pow_succ] at ha
    have hcanc : C c * eraseVar 0 (pderiv 2 f) = y * a := by
      apply mul_left_cancel₀ (pow_ne_zero j (X_ne_zero 1))
      linear_combination ha
    have he := congrArg ev hcanc
    simp only [map_mul, aeval_C, Polynomial.algebraMap_apply, hy, zero_mul, ev] at he
    have ht := eval_single_pderiv (2 : Fin 3) f
    change ev (pderiv 2 f) = Polynomial.derivative (ev f) at ht
    have hh : ev (eraseVar 0 (pderiv 2 f)) = 0 :=
      (mul_eq_zero.mp he).resolve_left (Polynomial.C_ne_zero.mpr hc)
    rwa [axis_erase ev hx, ht] at hh
  · intro f d hf hd hdiv
    change eraseVar 0 f ∈ Ideal.span {y ^ (j + 1)}
    rw [Ideal.mem_span_singleton]
    have hn : ¬ x ∣ q := by
      rw [← eraseVar_eq_zero_iff, hq]
      exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ (X_ne_zero 1))
    have hmul : x ^ s ∣ q * pderiv 2 f := by
      have hh := (pow_dvd_pow x (Nat.le_succ s)).trans hdiv
      rw [triDer_apply] at hh
      exact (dvd_add_right (dvd_mul_right (x ^ s) (pderiv 1 f))).mp hh
    obtain ⟨a, ha⟩ := (X_prime (R := ℚ) (i := (0 : Fin 3))).pow_dvd_of_dvd_mul_left s hn hmul
    obtain ⟨b, hb⟩ := hdiv
    have heq : pderiv 1 f + q * a = x * b := by
      apply mul_left_cancel₀ (pow_ne_zero s (X_ne_zero 0))
      rw [triDer_apply, ha, pow_succ] at hb
      linear_combination hb
    have hz0 : pderiv 2 (eraseVar 0 f) = 0 := by
      rw [← eraseVar_pderiv (by decide : (0 : Fin 3) ≠ 2), ha, map_mul, map_pow, eraseVar_X,
        if_pos rfl, zero_pow (Nat.ne_of_gt hs), zero_mul]
    have hdy : y ^ j ∣ pderiv 1 (eraseVar 0 f) := by
      have he := congrArg (eraseVar 0) heq
      simp only [map_add, map_mul, eraseVar_X] at he
      change eraseVar 0 (pderiv 1 f) + eraseVar 0 q * eraseVar 0 a = 0 at he
      rw [eraseVar_pderiv (by decide : (0 : Fin 3) ≠ 1), hq] at he
      exact ⟨-(C c * eraseVar 0 a), by linear_combination he⟩
    refine pderiv_pow_dvd (fun e h => ?_) hdy
    have h0 : e 0 = 0 := by
      by_contra hn
      exact h (by simp [coeff_eraseVar, hn])
    have h2 := (pderiv_eq_zero_iff_no_var 2 _).mp hz0 e h
    by_contra! h1
    have e0 : e = 0 := by
      ext i
      fin_cases i
      · exact h0
      · exact Nat.eq_zero_of_le_zero h1
      · exact h2
    subst e
    exact h (coeff_zero_of_isWeightedHomogeneous_pos w (eraseVar_hom hf 0) hd)

private lemma invSub_preserves_weight {w : Fin 3 → ℕ} {W d : ℕ} {U f : R}
    (hU : U.IsWeightedHomogeneous w W) (hf : f.IsWeightedHomogeneous ![w 0, w 1, W] d) :
    (invSub U f).IsWeightedHomogeneous w d := by
  have he : weightedHomogeneousComponent w d (invSub U f) = invSub U f := by
    exact (weighted_component_aeval (invSub_hom_values hU) d f).trans
      (congrArg (invSub U) hf.weightedHomogeneousComponent_same)
  rw [← he]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

private lemma ideal_mem_of_dvd {J : Ideal R} {a b : R} (ha : a ∈ J) (h : a ∣ b) : b ∈ J := by
  obtain ⟨c, rfl⟩ := h
  exact Ideal.mul_mem_right _ _ ha

private lemma residue_divides {G f a b : R} {k : ℕ}
    (hG : eraseVar 0 G ≠ 0) (he : x ^ k * f = G * a + x ^ (k + 1) * b) :
    eraseVar 0 G ∣ eraseVar 0 f := by
  have hdiv : x ^ k ∣ G * a := by
    apply (dvd_add_left (show x ^ k ∣ x ^ (k + 1) * b from
      dvd_mul_of_dvd_left (pow_dvd_pow x (Nat.le_succ k)) b)).mp
    rw [← he]
    exact dvd_mul_right _ _
  have hn : ¬ x ∣ G := fun h => hG ((eraseVar_eq_zero_iff 0 G).mpr h)
  obtain ⟨c, hc⟩ := (X_prime (R := ℚ) (i := (0 : Fin 3))).pow_dvd_of_dvd_mul_left k hn hdiv
  have hf : f = G * c + x * b := by
    apply mul_left_cancel₀ (pow_ne_zero k (X_ne_zero 0))
    rw [hc, pow_succ] at he
    linear_combination he
  exact ⟨eraseVar 0 c, by simp [hf]⟩

/-! ### Applying the specializations to the three relations -/

private lemma contradiction_in_mode {w : Fin 3 → ℕ} (hw : ∀ i, 0 < w i)
    {g : Fin 3 → R} {d : Fin 3 → ℕ} (hg : ∀ i, (g i).IsWeightedHomogeneous w (d i))
    (hd : ∀ i, 0 < d i) (h01 : d 0 ≤ d 1)
    {m k s W : ℕ} (hks : k + s = m) (hW : m * w 0 < W)
    {p q F : R} (hp : p = x ^ k * q) (hFz : pderiv 2 F = 0)
    (hUF : triDer (x ^ m) p (x ^ s * z - F) = 0)
    (hUh : (x ^ s * z - F).IsWeightedHomogeneous w W) (hUn : eraseVar 0 (x ^ s * z - F) ≠ 0)
    (mode : AxisMode w (triDer (x ^ s) q) s (x ^ s * z - F))
    (hcap : ringKrullDim (R ⧸ Ideal.ofList (List.ofFn g)) + 3 ≤ 3)
    (hx : x ^ m ∉ Ideal.ofList (List.ofFn g))
    (hz0 : triDer (x ^ m) p (g 0) = 0)
    (hz1 : ∃ a, triDer (x ^ m) p (g 1) = g 0 * a)
    (hz2 : ∃ a b, triDer (x ^ m) p (g 2) = a * g 0 + b * g 1) : False := by
  let I := Ideal.ofList (List.ofFn g)
  let U := x ^ s * z - F
  let φ := invSub U
  let v : Fin 3 → ℕ := ![w 0, w 1, W]
  let δ := triDer (x ^ m) p
  let δ' := triDer (x ^ s) q
  have hδ (f : R) : δ f = x ^ k * δ' f := by
    change triDer (x ^ m) p f = x ^ k * triDer (x ^ s) q f
    rw [triDer_apply, triDer_apply, hp, ← hks, pow_add]
    ring
  have hgc (i : Fin 3) : (g i).coeff 0 = 0 :=
    coeff_zero_of_isWeightedHomogeneous_pos w (hg i) (hd i)
  have hgmem (i : Fin 3) : g i ∈ I := by
    change g i ∈ Ideal.ofList (List.ofFn g)
    rw [ofList_ofFn]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hgn : g 0 ≠ 0 := by
    intro he
    apply not_two_generators hcap (hgc 1) (hgc 2)
    rw [ofList_ofFn, Ideal.span_le]
    rintro f ⟨i, rfl⟩
    fin_cases i
    · change g 0 ∈ _
      rw [he]; exact Ideal.zero_mem _
    · exact Ideal.subset_span (Or.inl rfl)
    · exact Ideal.subset_span (Or.inr rfl)
  have hv : ∀ i, 0 < v i := by
    intro i
    fin_cases i
    · exact hw 0
    · exact hw 1
    · change 0 < W
      omega
  obtain ⟨n, H, Q, hHy, hH⟩ := invSub_approximation hFz hUF (G := 0) (q := 0)
    (by simp) (by simpa using hz0)
  obtain ⟨H', Q', hHy', hHh', hH'⟩ := graded_approximation hUh (hg 0)
    (isWeightedHomogeneous_zero ℚ w 0 : (φ 0).IsWeightedHomogeneous w 0) hHy hH
  obtain ⟨H₀, hH₀y, hH₀h, hH₀⟩ := descend_invariant (v := v) (hv 2) hUn
    ⟨H', hHy', hHh', by simpa using hH'⟩
  have hH₀n : H₀ ≠ 0 := by
    intro h0; exact hgn (by simp [hH₀, h0])
  obtain ⟨r, e, G, hHG, hde, hGh, hGN⟩ := factor_weighted_X v (hv 0) hH₀h hH₀n
  have hG₀y : pderiv 1 G = 0 := by
    rw [hHG, der_mul_x_pow _ (by simp)] at hH₀y
    exact (mul_eq_zero.mp hH₀y).resolve_left (pow_ne_zero r (X_ne_zero 0))
  rcases residue_no_y v (hv 2) hGh hG₀y with hzero | ⟨c, l, hc, hld, hres⟩
  · exact (hGN hzero).elim
  have hg0 : g 0 = x ^ r * φ G := by
    rw [hH₀, hHG, map_mul, map_pow, invSub_x]
  have hkill (f : R) (hf : eraseVar 0 f ∈ mode.J) : mode.ev f = 0 := by
    rw [← axis_erase mode.ev mode.ev_x f]
    exact mode.le_ker hf
  have hfinish (h0 : mode.ev (g 0) = 0) (h1 : mode.ev (g 1) = 0)
      (h2 : eraseVar 0 (δ' (g 2)) ∈ mode.J) : False := by
    have h2' : mode.ev (g 2) = 0 :=
      axis_eq_zero_of_deriv mode.ev mode.coeff_zero (hg 2) (hd 2) (mode.deriv_zero _ h2)
    refine no_polynomial_quotient hcap mode.ev mode.surj ?_
    rw [ofList_ofFn, Ideal.span_le]
    rintro f ⟨i, rfl⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2'
  by_cases hl : l = 0
  · have he : e = 0 := by simpa [hl] using hld.symm
    have hGconst : G = C (G.coeff 0) :=
      isWeightedHomogeneous_const_of_zero v hv (he ▸ hGh)
    have hGc : G.coeff 0 ≠ 0 := by
      intro hh
      have hG0 : G = 0 := hGconst.trans (by simp [hh])
      exact hGN (by rw [hG0, map_zero])
    have hg0c : g 0 = x ^ r * C (G.coeff 0) := by
      rw [hg0]
      congr 1
      exact (congrArg φ hGconst).trans (by simp)
    have hr : m < r := by
      by_contra! h
      apply hx
      have hh : x ^ m = (x ^ (m - r) * C (G.coeff 0)⁻¹) * g 0 := by
        rw [hg0c]
        calc
          x ^ m = x ^ (m - r) * x ^ r := by rw [← pow_add, Nat.sub_add_cancel h]
          _ = (x ^ (m - r) * x ^ r) * C ((G.coeff 0)⁻¹ * G.coeff 0) := by
            rw [inv_mul_cancel₀ hGc, map_one, mul_one]
          _ = _ := by rw [map_mul]; ring
      rw [hh]
      exact Ideal.mul_mem_left I _ (hgmem 0)
    have hπg1 : eraseVar 0 (g 1) ≠ 0 := by
      intro hzero
      apply not_two_generators hcap (a := x) (by simp) (hgc 2)
      rw [ofList_ofFn, Ideal.span_le]
      rintro f ⟨i, rfl⟩
      fin_cases i
      · change g 0 ∈ _
        rw [hg0c, show r = (r - 1) + 1 by omega, pow_succ]
        exact ideal_mem_of_dvd (Ideal.subset_span (Or.inl rfl)) (by
          refine ⟨x ^ (r - 1) * C (G.coeff 0), ?_⟩
          ring)
      · exact ideal_mem_of_dvd (Ideal.subset_span (Or.inl rfl))
          ((eraseVar_eq_zero_iff 0 _).mp hzero)
      · exact Ideal.subset_span (Or.inr rfl)
    obtain ⟨a, ha⟩ := hz1
    change δ (g 1) = g 0 * a at ha
    rw [hδ, hg0c] at ha
    have hdiv : x ^ (s + 1) ∣ δ' (g 1) := by
      apply (mul_dvd_mul_iff_left (pow_ne_zero k (X_ne_zero 0))).mp
      rw [← pow_add, ha]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (pow_dvd_pow x (show k + (s + 1) ≤ r by omega)) _) _
    have h1 := mode.approx_mem (hg 1) (hd 1) hdiv
    apply hfinish (by rw [hg0c, map_mul, map_pow, mode.ev_x, zero_pow (by omega), zero_mul]) (hkill _ h1)
    obtain ⟨b, c', hb⟩ := hz2
    change δ (g 2) = b * g 0 + c' * g 1 at hb
    rw [hδ, hg0c] at hb
    have hpow : x ^ (k + 1) ∣ x ^ r := pow_dvd_pow x (by omega)
    obtain ⟨c'', hc''⟩ := hpow
    rw [hc''] at hb
    have heq : x ^ k * δ' (g 2) = g 1 * c' + x ^ (k + 1) * (b * c'' * C (G.coeff 0)) := by
      linear_combination hb
    exact ideal_mem_of_dvd h1 (residue_divides hπg1 heq)
  · have hGh' : G.IsWeightedHomogeneous v (l * v 2) := hld ▸ hGh
    have hφG : (φ G).IsWeightedHomogeneous w (l * v 2) := invSub_preserves_weight hUh hGh'
    have hπG : eraseVar 0 (φ G) ∈ mode.J := by
      change eraseVar 0 (invSub U G) ∈ mode.J
      rw [invSub_erase_pow hres]
      apply Ideal.mul_mem_left
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
      rw [pow_succ]
      exact Ideal.mul_mem_left _ _ mode.U_mem
    have hφGn : eraseVar 0 (φ G) ≠ 0 := by
      change eraseVar 0 (invSub U G) ≠ 0
      rw [invSub_erase_pow hres]
      exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ hUn)
    obtain ⟨a, ha⟩ := hz1
    have ha' : δ (g 1) = φ G * (x ^ r * a) := by
      rw [ha, hg0]; ring
    obtain ⟨N, H₁, Q₁, hHy₁, hH₁⟩ := invSub_approximation hFz hUF hG₀y ha'
    obtain ⟨H₂, Q₂, hHy₂, hHh₂, hH₂⟩ := graded_approximation hUh (hg 1) hφG hHy₁ hH₁
    have hd1 : l * v 2 ≤ d 1 := by omega
    obtain ⟨H₃, Q₃, hHy₃, hHh₃, hH₃⟩ := descend_mod_invariant (v := v)
      (hv 2) hc hG₀y hGh' hres hUn hd1 ⟨H₂, Q₂, hHy₂, hHh₂, hH₂⟩
    have hdeg (j : ℕ) (hj : j < k + 1) : l * v 2 < (d 1 - j * v 0) + v 2 := by
      have hle : j * w 0 ≤ m * w 0 := Nat.mul_le_mul_right _ (by omega)
      change l * W < d 1 - j * w 0 + W
      change l * W ≤ d 1 at hd1
      omega
    obtain ⟨T, Q₄, hT⟩ := truncate_invariant (hv 2) hc hG₀y hGh' hres hHy₃ hHh₃ hdeg
    have hg1 : g 1 = φ G * (φ T + Q₃) + x ^ (k + 1) * φ Q₄ := by
      rw [hH₃, hT, map_add, map_mul, map_mul, map_pow, invSub_x]
      ring
    have hπg0 : eraseVar 0 (g 0) ∈ mode.J := by
      rw [hg0, map_mul]
      exact Ideal.mul_mem_left _ _ hπG
    have hπg1 : eraseVar 0 (g 1) ∈ mode.J := by
      have he : eraseVar 0 (g 1) = eraseVar 0 (φ G) * eraseVar 0 (φ T + Q₃) := by
        simp [hg1, zero_pow (Nat.succ_ne_zero k)]
      rw [he]
      exact Ideal.mul_mem_right _ _ hπG
    apply hfinish (hkill _ hπg0) (hkill _ hπg1)
    obtain ⟨b, c', hb⟩ := hz2
    change δ (g 2) = b * g 0 + c' * g 1 at hb
    rw [hδ, hg0, hg1] at hb
    have heq : x ^ k * δ' (g 2) =
        φ G * (b * x ^ r + c' * (φ T + Q₃)) + x ^ (k + 1) * (c' * φ Q₄) := by
      linear_combination hb
    exact ideal_mem_of_dvd hπG (residue_divides hφGn heq)

private lemma no_pderiv_of_X_factor {r : ℕ} {p q : R}
    (hp : p = x ^ r * q) (h : pderiv 2 p = 0) : pderiv 2 q = 0 := by
  rw [hp, der_mul_x_pow _ (by simp)] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (X_ne_zero 0))

private lemma residue_no_z (w : Fin 3 → ℕ) {f : R} {d : ℕ}
    (hw : 0 < w 1) (hf : f.IsWeightedHomogeneous w d) (hz : pderiv 2 f = 0)
    (hn : eraseVar 0 f ≠ 0) :
    ∃ c : ℚ, ∃ j : ℕ, c ≠ 0 ∧ j * w 1 = d ∧ eraseVar 0 f = C c * y ^ j := by
  apply hom_one_var w hw (eraseVar_hom hf 0) hn
  intro e he i hi
  have h0 : e 0 = 0 := by
    by_contra h0; exact he (by simp [coeff_eraseVar, h0])
  have he' : f.coeff e ≠ 0 := by simpa [coeff_eraseVar, h0] using he
  fin_cases i
  · exact h0
  · exact (hi rfl).elim
  · exact (pderiv_eq_zero_iff_no_var 2 f).mp hz e he'

private lemma triangular_contradiction {w : Fin 3 → ℕ} (hw : ∀ i, 0 < w i)
    (h12 : w 1 ≤ w 2) {g : Fin 3 → R} {d : Fin 3 → ℕ}
    (hg : ∀ i, (g i).IsWeightedHomogeneous w (d i))
    (hd : ∀ i, 0 < d i) (hd01 : d 0 ≤ d 1) (hd12 : d 1 ≤ d 2)
    {m drop : ℕ} (hdrop : 0 < drop) (h1 : drop ≤ w 1) (hm : m * w 0 = w 1 - drop)
    {p : R} (hph : p.IsWeightedHomogeneous w (w 2 - drop)) (hpz : pderiv 2 p = 0)
    (hcap : ringKrullDim (R ⧸ Ideal.ofList (List.ofFn g)) + 3 ≤ 3)
    (hx : x ^ m ∉ Ideal.ofList (List.ofFn g))
    (hpres : ∀ j, triDer (x ^ m) p (g j) ∈ Ideal.ofList (List.ofFn g)) : False := by
  obtain ⟨hz0, hz1, hz2⟩ :=
    sorted_lift_relations hg hd01 hd12 hdrop hm h1 (h1.trans h12) hph hpres
  have hfactor : ∃ k ≤ m, ∃ q : R, p = x ^ k * q ∧
      q.IsWeightedHomogeneous w (w 2 - drop - k * w 0) ∧ (k < m → eraseVar 0 q ≠ 0) := by
    by_cases h : x ^ m ∣ p
    · obtain ⟨q, hq⟩ := h
      have hh := hom_of_X_pow_mul (hq ▸ hph)
      exact ⟨m, le_rfl, q, hq, hh.1, fun h => (Nat.lt_irrefl _ h).elim⟩
    · have hpn : p ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
      obtain ⟨k, e, q, hq, he, hqh, hqn⟩ := factor_weighted_X w (hw 0) hph hpn
      have hk : k < m := by
        by_contra! hle
        exact h (hq ▸ dvd_mul_of_dvd_left (pow_dvd_pow x hle) q)
      exact ⟨k, hk.le, q, hq, by simpa [he] using hqh, fun _ => hqn⟩
  obtain ⟨k, hk, q, hq, hqh, hqn⟩ := hfactor
  let s := m - k
  let W := w 2 + s * w 0
  have hks : k + s = m := Nat.add_sub_of_le hk
  have hsum : k * w 0 + s * w 0 = m * w 0 := by rw [← Nat.add_mul, hks]
  have hW : m * w 0 < W := by dsimp [W]; omega
  have hwt : w 2 - drop - k * w 0 + w 1 = W := by dsimp [W]; omega
  have hqz := no_pderiv_of_X_factor hq hpz
  obtain ⟨F, hFh, hFd, hFz⟩ := exists_weighted_primitive w 1 2 (by decide) hqh hqz
  rw [hwt] at hFh
  have hUh : (x ^ s * z - F).IsWeightedHomogeneous w W := by
    exact (by simpa [W, Nat.add_comm] using (hom_X_pow w 0 s).mul (isWeightedHomogeneous_X ℚ w 2) :
        (x ^ s * z).IsWeightedHomogeneous w W).sub hFh
  have hUF : triDer (x ^ m) p (x ^ s * z - F) = 0 := by
    rw [map_sub, der_mul_x_pow _ (triDer_x _ _), triDer_z, triDer_apply, hFd, hFz, mul_zero,
      add_zero, hq, ← mul_assoc, ← pow_add, Nat.add_comm s k, hks, sub_self]
  have hbranch : eraseVar 0 (x ^ s * z - F) ≠ 0 ∧
      Nonempty (AxisMode w (triDer (x ^ s) q) s (x ^ s * z - F)) := by
    by_cases hs : s = 0
    · have hD : pderiv 2 (z - eraseVar 0 F) = 1 := by
        rw [map_sub, pderiv_X_self, ← eraseVar_pderiv (by decide : (0 : Fin 3) ≠ 2),
          hFz, map_zero, sub_zero]
      constructor
      · intro hh
        have h0 : z - eraseVar 0 F = 0 := by simpa [hs] using hh
        rw [h0, map_zero] at hD
        exact zero_ne_one hD
      · rw [hs]
        exact ⟨axisMode_zero w hFh (by omega) hFd hFz hqz⟩
    · have hs' : 0 < s := Nat.pos_of_ne_zero hs
      have hq0 := hqn (by omega)
      obtain ⟨c, j, hc, hje, hqj⟩ := residue_no_z w (hw 1) hqh hqz hq0
      have hF0 : eraseVar 0 F ≠ 0 := by
        intro h0
        apply hq0
        rw [← hFd, eraseVar_pderiv (by decide : (0 : Fin 3) ≠ 1), h0, map_zero]
      obtain ⟨b, l, hb, hlW, hF'⟩ := residue_no_z w (hw 1) hFh hFz hF0
      have hl : l = j + 1 := by
        apply Nat.eq_of_mul_eq_mul_right (hw 1)
        rw [hlW, Nat.add_mul, one_mul, hje, hwt]
      have hres : eraseVar 0 (x ^ s * z - F) = -eraseVar 0 F := by
        simp [zero_pow hs]
      constructor
      · rw [hres, neg_ne_zero]
        exact hF0
      · refine ⟨axisMode_pos w hs' hc hqj ?_⟩
        rw [hres, hF', hl]
        exact ⟨-(C b), by ring⟩
  obtain ⟨hUn, ⟨mode⟩⟩ := hbranch
  exact contradiction_in_mode hw hg hd hd01 hks hW hq hFz hUF hUh hUn mode hcap hx hz0 hz1 hz2

private lemma prove_H2 :
    OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H1_R1.H2 := by
  classical
  intro w relations _ h12 hw hrel
  dsimp only
  intro hreg drop hdrop _ h1 D hD hDx hDy
  exfalso
  let I := Ideal.ofList (List.ofFn relations)
  let project := Ideal.Quotient.mk I
  have h2 := h1.trans h12
  obtain ⟨p1, h1h, hp1⟩ := (hD (w 1) y (isWeightedHomogeneous_X ℚ w 1)).2 h1
  obtain ⟨p2, h2h, hp2⟩ := (hD (w 2) z (isWeightedHomogeneous_X ℚ w 2)).2 h2
  have h1n : p1 ≠ 0 := by
    intro he
    exact hDy (by rw [hp1, he, map_zero])
  obtain ⟨c, m, hc, hm, hmono⟩ := hom_one_var w (hw 0).1 h1h h1n (fun e he i hi => by
    fin_cases i
    · exact (hi rfl).elim
    · exact no_var_of_isWeightedHomogeneous_lt w h1h 1 (by omega) e he
    · exact no_var_of_isWeightedHomogeneous_lt w h1h 2 (by omega) e he)
  have hxm : x ^ m ∉ I := by
    intro hmem
    apply hDy
    rw [hp1, hmono, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, mul_zero]
  let p := C c⁻¹ * p2
  have hph : p.IsWeightedHomogeneous w (w 2 - drop) := hom_C_mul h2h _
  have hpz : pderiv 2 p = 0 := isWeightedHomogeneous_pderiv_lt w hph 2 (by omega)
  let P : Fin 3 → R := ![0, p1, p2]
  have hPX : ∀ i : Fin 3, D (project (X i)) = project (P i) := by
    intro i
    fin_cases i
    · exact hDx.trans (map_zero project).symm
    · exact hp1
    · exact hp2
  have hδmem (j : Fin 3) : triDer (x ^ m) p (relations j) ∈ I := by
    have hr : relations j ∈ I := by
      change relations j ∈ Ideal.ofList (List.ofFn relations)
      rw [ofList_ofFn]
      exact Ideal.subset_span ⟨j, rfl⟩
    have hproj := eval_lift_deriv I D P hPX (relations j)
    change D (project (relations j)) = project _ at hproj
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero] at hproj
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hproj.symm
    have hh := Ideal.mul_mem_left I (C c⁻¹) hmem
    rw [Fin.sum_univ_three] at hh
    change C c⁻¹ * (0 * pderiv 0 (relations j) + p1 * pderiv 1 (relations j) +
      p2 * pderiv 2 (relations j)) ∈ I at hh
    rw [zero_mul, zero_add, mul_add, hmono, ← mul_assoc, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_mul, ← mul_assoc] at hh
    exact hh
  choose degs hdp hdh using hrel
  obtain ⟨σ, hd01, hd12⟩ := exists_sort_fin3 degs
  let g : Fin 3 → R := relations ∘ σ
  have hI : Ideal.ofList (List.ofFn g) = I := by
    change Ideal.ofList (List.ofFn g) = Ideal.ofList (List.ofFn relations)
    rw [ofList_ofFn, ofList_ofFn]
    congr 1
    ext f
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨σ j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨σ.symm j, by simp [g]⟩
  have hcap : ringKrullDim (R ⧸ I) + 3 ≤ 3 := by
    have hh := ringKrullDim_quotient_add_length_le_of_isRegular_aux 3 (List.ofFn relations)
      (List.length_ofFn) hreg
    rw [dim_poly] at hh
    simpa [I] using hh
  have hcap' : ringKrullDim (R ⧸ Ideal.ofList (List.ofFn g)) + 3 ≤ 3 := by rwa [hI]
  refine triangular_contradiction (g := g) (d := degs ∘ σ) (fun i => (hw i).1)
    h12 (fun i => hdh (σ i)) (fun i => hdp (σ i)) hd01 hd12 hdrop h1 hm hph hpz hcap'
    (by rwa [hI]) ?_
  intro i
  rw [hI]
  exact hδmem (σ i)

end HalperinRankThree

theorem OMA.solution :
    OMA.R_wp_halperin_conjecture_on_rational_serre_spectral_sequences_of_certain_fibrations_R1_H1_R1.H2 :=
  HalperinRankThree.prove_H2
