import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two.R1.H2.R1.H1.R1.H2`

Proves the Tsen-Lang theorem over `ℂ(x_1, ..., x_m)`: every homogeneous polynomial `Φ` of
degree `d > 0` in `N > d^m` variables over `MvRatFunc (Fin m) ℂ` has a nontrivial zero.

Proof outline:
1. Over an algebraically closed field `k`, fewer than `|σ|` polynomials in `MvPolynomial σ k`
   with zero constant term have a common nonzero zero (Krull's height theorem + Nullstellensatz).
2. Clear denominators of `Φ` to obtain a homogeneous degree-`d` form `Φ'` over
   `MvPolynomial (Fin m) ℂ` whose coefficients have degree `≤ r` in each variable `x_j`.
3. Substitute generic polynomials `v_i(x) = ∑_{a ∈ [0, t]^m} c_{i, a} x^a`. Every coefficient
   of `Φ'(v)` is a polynomial in the `N (t + 1)^m` unknowns `c_{i, a}` with zero constant term,
   and `Φ'(v)` has degree `≤ d * t + r` in each `x_j`, giving at most `(d * t + r + 1)^m`
   equations.
4. Since `d^m < N`, for sufficiently large `t` we have `(d * t + r + 1)^m < N * (t + 1)^m`,
   so step 1 yields a nonzero polynomial zero of `Φ'`, hence a nonzero zero of `Φ`.
-/

namespace OMA.P_TsenLang

open MvPolynomial

/- ### Section 1: Common Nonzero Zero over an Algebraically Closed Field -/

section CommonZero

variable {k : Type*} [Field k]

/-- Substitute `0` for variables `X j` with `j < i`. -/
private noncomputable def kill (N i : ℕ) : MvPolynomial (Fin N) k →ₐ[k] MvPolynomial (Fin N) k :=
  aeval fun j => if (j : ℕ) < i then 0 else X j

private lemma kill_succ_comp (N i : ℕ) :
    (kill (k := k) N (i + 1)).comp (kill N i) = kill N (i + 1) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [kill, AlgHom.comp_apply, aeval_X]
  split_ifs <;> simp_all
  omega

private lemma ker_kill_le (N i : ℕ) :
    RingHom.ker (kill (k := k) N i) ≤ RingHom.ker (kill (k := k) N (i + 1)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← kill_succ_comp, AlgHom.comp_apply]
  change kill N (i + 1) (kill N i f) = 0
  rw [hf, map_zero]

private lemma height_ker_kill (N : ℕ) :
    ∀ i ≤ N, (i : ℕ∞) ≤ (RingHom.ker (kill (k := k) N i)).height := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have : (RingHom.ker (kill (k := k) N i)).IsPrime := RingHom.ker_isPrime _
    have : (RingHom.ker (kill (k := k) N (i + 1))).IsPrime := RingHom.ker_isPrime _
    have hlt : RingHom.ker (kill (k := k) N i) < RingHom.ker (kill (k := k) N (i + 1)) := by
      refine lt_of_le_of_ne (ker_kill_le N i) ?_
      intro h
      have hx : (X ⟨i, by omega⟩ : MvPolynomial (Fin N) k) ∈ RingHom.ker (kill (k := k) N (i + 1)) := by
        rw [RingHom.mem_ker]; simp [kill]
      rw [← h, RingHom.mem_ker] at hx
      simp [kill, X_ne_zero] at hx
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    calc ((i + 1 : ℕ) : ℕ∞) = (i : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (RingHom.ker (kill (k := k) N i)).height + 1 := by gcongr
      _ ≤ _ := hstep

private lemma mem_ker_kill_N {N : ℕ} (f : MvPolynomial (Fin N) k) :
    f ∈ RingHom.ker (kill (k := k) N N) ↔ constantCoeff f = 0 := by
  have : kill (k := k) N N = aeval 0 := by
    apply MvPolynomial.algHom_ext; intro j; simp [kill]
  rw [RingHom.mem_ker, this, aeval_zero]
  simp

/-- Over an algebraically closed field, fewer than `N` polynomials without constant term
    have a common nonzero zero. -/
private theorem exists_common_zero [IsAlgClosed k] {N : ℕ} (s : Finset (MvPolynomial (Fin N) k))
    (hs : s.card < N) (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : Fin N → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (s : Set _)
  set M := RingHom.ker (kill (k := k) N N)
  have hM : M.IsPrime := RingHom.ker_isPrime _
  have hIM : I ≤ M := by
    rw [Ideal.span_le]
    intro f hf
    exact (mem_ker_kill_N f).mpr (h0 f hf)
  have hzero : ∀ v ∈ zeroLocus k I, v = 0 := by
    intro v hv
    by_contra hv0
    obtain ⟨f, hf, hfv⟩ := hcon v hv0
    apply hfv
    have := (mem_zeroLocus_iff.mp hv) f (Ideal.subset_span hf)
    simpa [aeval_eq_eval] using this
  have hMrad : M ≤ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    intro f hf v hv
    rw [hzero v hv]
    have := (mem_ker_kill_N f).mp hf
    simpa [aeval_zero] using this
  have hmin : M ∈ I.minimalPrimes := by
    refine ⟨⟨hM, hIM⟩, fun q hq _ => ?_⟩
    exact hMrad.trans ((Ideal.IsPrime.radical_le_iff hq.1).mpr hq.2)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := height_ker_kill (k := k) N N le_rfl
  have : ((N : ℕ) : ℕ∞) ≤ s.card := h2.trans h1
  exact absurd (by exact_mod_cast this) (not_le.mpr hs)

private theorem exists_common_zero_fintype [IsAlgClosed k] {σ : Type*} [Fintype σ]
    (s : Finset (MvPolynomial σ k)) (hs : s.card < Fintype.card σ)
    (h0 : ∀ f ∈ s, constantCoeff f = 0) :
    ∃ v : σ → k, v ≠ 0 ∧ ∀ f ∈ s, eval v f = 0 := by
  classical
  set e := Fintype.equivFin σ
  obtain ⟨w, hw0, hw⟩ := exists_common_zero (s.image (rename e))
    (lt_of_le_of_lt Finset.card_image_le (by simpa using hs)) (by
      intro f hf
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      rw [constantCoeff_rename]; exact h0 g hg)
  refine ⟨w ∘ e, ?_, ?_⟩
  · intro h; apply hw0; funext j
    have := congrFun h (e.symm j); simpa using this
  · intro f hf
    have := hw (rename e f) (Finset.mem_image_of_mem _ hf)
    rwa [eval_rename] at this

end CommonZero

/- ### Section 2: Tsen-Lang Box Count over `MvPolynomial (Fin m) ℂ` -/

section BoxCount

/-- Arithmetic growth lemma: if `d^m < N`, then `(d * t + r + 1)^m < N * (t + 1)^m`
    for sufficiently large `t : ℕ`. -/
private lemma exists_box_size {m d N r : ℕ} (hN : d ^ m < N) :
    ∃ t : ℕ, (d * t + r + 1) ^ m < N * (t + 1) ^ m := by
  have hlim : Filter.Tendsto (fun t : ℕ => ((d * t + r + 1 : ℝ) / (t + 1)) ^ m)
      Filter.atTop (nhds ((d : ℝ) ^ m)) := by
    have h1 : Filter.Tendsto (fun t : ℕ => (d * (t : ℝ) + (r + 1 : ℝ)) / ((t : ℝ) + 1))
        Filter.atTop (nhds (d : ℝ)) := by
      have hrewrite : (fun t : ℕ => (d * (t : ℝ) + (r + 1 : ℝ)) / ((t : ℝ) + 1)) =
          fun t : ℕ => (d : ℝ) + ((r + 1 : ℝ) - d) / ((t : ℝ) + 1) := by
        funext t
        have ht : (t : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrewrite]
      have hdiv : Filter.Tendsto (fun t : ℕ => ((r + 1 : ℝ) - d) / ((t : ℝ) + 1))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add hdiv
    simpa [add_assoc] using h1.pow m
  have hlt_real : (d : ℝ) ^ m < (N : ℝ) := by exact_mod_cast hN
  have hev : ∀ᶠ t : ℕ in Filter.atTop, ((d * t + r + 1 : ℝ) / (t + 1)) ^ m < (N : ℝ) :=
    hlim.eventually (gt_mem_nhds hlt_real)
  obtain ⟨t, ht⟩ := hev.exists
  refine ⟨t, ?_⟩
  have hpos : (0 : ℝ) < ((t : ℝ) + 1) ^ m := by positivity
  rw [div_pow, div_lt_iff₀ hpos] at ht
  exact_mod_cast ht

/-- Convert a bounded multi-index `a : Fin m → Fin (B + 1)` to a `Finsupp (Fin m) ℕ`. -/
private noncomputable def toFinsupp {m B : ℕ} (a : Fin m → Fin (B + 1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j : ℕ))

@[simp]
private lemma toFinsupp_apply {m B : ℕ} (a : Fin m → Fin (B + 1)) (j : Fin m) :
    toFinsupp a j = (a j : ℕ) := rfl

private lemma degreeOf_map_le' {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (j : σ) (p : MvPolynomial σ R) : degreeOf j (map f p) ≤ degreeOf j p := by
  rw [degreeOf_le_iff]
  intro e he
  exact monomial_le_degreeOf j (support_map_subset f p he)

private lemma degreeOf_pow_le {σ R : Type*} [CommSemiring R] (j : σ) (p : MvPolynomial σ R) (n : ℕ) :
    degreeOf j (p ^ n) ≤ n * degreeOf j p := by
  induction n with
  | zero => simp [degreeOf_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (degreeOf_mul_le j (p ^ n) p).trans (Nat.add_le_add_right ih _)

private lemma degreeOf_prod_le {σ ι R : Type*} [CommSemiring R] (j : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    degreeOf j (∏ i ∈ s, f i) ≤ ∑ i ∈ s, degreeOf j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [degreeOf_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (degreeOf_mul_le j (f a) (∏ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma degreeOf_sum_le {σ ι R : Type*} [CommSemiring R] (j : σ) (s : Finset ι)
    (f : ι → MvPolynomial σ R) {B : ℕ} (hB : ∀ i ∈ s, degreeOf j (f i) ≤ B) :
    degreeOf j (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degreeOf_add_le j _ _).trans
      (max_le (hB a (Finset.mem_insert_self a s)) (ih fun i hi => hB i (Finset.mem_insert_of_mem hi)))

/-- Polynomial Tsen-Lang over `MvPolynomial (Fin m) ℂ`: every homogeneous form of degree `d > 0`
    in `N > d^m` variables with coefficients in `ℂ[x_1, ..., x_m]` has a nonzero polynomial zero. -/
private theorem tsen_lang_poly (m d N : ℕ) (Φ : MvPolynomial (Fin N) (MvPolynomial (Fin m) ℂ))
    (hd : 0 < d) (hΦ : Φ.IsHomogeneous d) (hN : d ^ m < N) :
    ∃ v : Fin N → MvPolynomial (Fin m) ℂ, v ≠ 0 ∧ eval v Φ = 0 := by
  classical
  -- Uniform bound `r` on the degree in each `x_j` of every coefficient of `Φ`.
  set r : ℕ := ∑ e ∈ Φ.support, ∑ j : Fin m, degreeOf j (Φ.coeff e)
  have hr : ∀ e ∈ Φ.support, ∀ j : Fin m, degreeOf j (Φ.coeff e) ≤ r := by
    intro e he j
    calc degreeOf j (Φ.coeff e)
        ≤ ∑ j' : Fin m, degreeOf j' (Φ.coeff e) :=
          Finset.single_le_sum (f := fun j' => degreeOf j' (Φ.coeff e)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ r := Finset.single_le_sum (f := fun e' => ∑ j' : Fin m, degreeOf j' (Φ.coeff e')) (fun _ _ => Nat.zero_le _) he
  -- Choose box size `t` with `(d * t + r + 1)^m < N * (t + 1)^m`.
  obtain ⟨t, ht⟩ := exists_box_size (r := r) hN
  -- Unknown scalar coefficients `σ := Fin N × (Fin m → Fin (t + 1))`.
  let σ := Fin N × (Fin m → Fin (t + 1))
  let R := MvPolynomial σ ℂ
  -- Generic polynomial vector `V i : MvPolynomial (Fin m) R`.
  let V : Fin N → MvPolynomial (Fin m) R := fun i =>
    ∑ a : Fin m → Fin (t + 1), monomial (toFinsupp a) (X (i, a) : R)
  have hV_deg : ∀ i : Fin N, ∀ j : Fin m, degreeOf j (V i) ≤ t := by
    intro i j
    apply degreeOf_sum_le
    intro a _
    rw [degreeOf_le_iff]
    intro e he
    have heq : e = toFinsupp a := by
      have := support_monomial_subset he
      simpa using this
    rw [heq, toFinsupp_apply]
    exact Nat.lt_succ_iff.mp (a j).isLt
  -- Substitute `V` into `Φ` over `R`.
  let liftCoeff : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) R :=
    MvPolynomial.map (MvPolynomial.C : ℂ →+* R)
  let Q : MvPolynomial (Fin m) R := eval V (MvPolynomial.map liftCoeff Φ)
  -- Degree bound: `degreeOf j Q ≤ d * t + r` for all `j : Fin m`.
  have hQ_deg : ∀ j : Fin m, degreeOf j Q ≤ d * t + r := by
    intro j
    have hQ_eq : Q = ∑ e ∈ Φ.support,
        liftCoeff (Φ.coeff e) * ∏ i : Fin N, (V i) ^ (e i) := by
      have h1 : Q = eval₂ liftCoeff V Φ := eval_map liftCoeff V Φ
      rw [h1, eval₂_eq']
    rw [hQ_eq]
    apply degreeOf_sum_le
    intro e he
    have hdeg_e : ∑ i : Fin N, e i = d := by
      have := hΦ (mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
    calc degreeOf j (liftCoeff (Φ.coeff e) * ∏ i : Fin N, (V i) ^ (e i))
        ≤ degreeOf j (liftCoeff (Φ.coeff e)) + degreeOf j (∏ i : Fin N, (V i) ^ (e i)) :=
          degreeOf_mul_le j _ _
      _ ≤ r + ∑ i : Fin N, degreeOf j ((V i) ^ (e i)) :=
          Nat.add_le_add ((degreeOf_map_le' _ j _).trans (hr e he j)) (degreeOf_prod_le j _ _)
      _ ≤ r + ∑ i : Fin N, e i * t :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
            (degreeOf_pow_le j (V i) (e i)).trans (Nat.mul_le_mul_left _ (hV_deg i j))) _
      _ = r + (∑ i : Fin N, e i) * t := by rw [Finset.sum_mul]
      _ = d * t + r := by rw [hdeg_e]; omega
  -- Evaluating `Q` at a scalar vector `c : σ → ℂ` equals `eval (v c) Φ`.
  let evalV : (σ → ℂ) → Fin N → MvPolynomial (Fin m) ℂ := fun c i =>
    MvPolynomial.map (eval c) (V i)
  have hmap_Q : ∀ c : σ → ℂ, MvPolynomial.map (eval c) Q = eval (evalV c) Φ := by
    intro c
    have hcomp : (MvPolynomial.map (eval c)).comp liftCoeff = RingHom.id (MvPolynomial (Fin m) ℂ) := by
      apply MvPolynomial.ringHom_ext
      · intro x; simp only [RingHom.comp_apply, RingHom.id_apply, liftCoeff, map_C]; exact congrArg C (eval_C x)
      · intro j; simp [liftCoeff]
    have hQ2 : Q = eval₂ liftCoeff V Φ := by simp [Q, eval_map]
    rw [hQ2, hom_eval₂, hcomp]
    rfl
  -- Collect equations `E_b := Q.coeff (toFinsupp b)` for `b : Fin m → Fin (d * t + r + 1)`.
  let eqs : Finset R := Finset.univ.image (fun b : Fin m → Fin (d * t + r + 1) => Q.coeff (toFinsupp b))
  have heqs_card : eqs.card < Fintype.card σ := by
    calc eqs.card ≤ (Finset.univ : Finset (Fin m → Fin (d * t + r + 1))).card := Finset.card_image_le
      _ = (d * t + r + 1) ^ m := by simp
      _ < N * (t + 1) ^ m := ht
      _ = Fintype.card σ := by simp [σ]
  have heqs_zero : ∀ f ∈ eqs, constantCoeff f = 0 := by
    intro f hf
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    have h0 : eval (0 : σ → ℂ) (Q.coeff (toFinsupp b)) =
        (MvPolynomial.map (eval (0 : σ → ℂ)) Q).coeff (toFinsupp b) := by
      rw [coeff_map]
    rw [← eval_zero, h0, hmap_Q]
    have hV0 : evalV 0 = 0 := by
      funext i
      simp [evalV, V]
    rw [hV0]
    have hΦ0 : eval (0 : Fin N → MvPolynomial (Fin m) ℂ) Φ = 0 := by
      rw [eval_zero]
      exact hΦ.coeff_eq_zero (by simp; omega)
    rw [hΦ0, coeff_zero]
  -- Apply `exists_common_zero_fintype` over `ℂ`.
  obtain ⟨c, hc0, hceq⟩ := exists_common_zero_fintype eqs heqs_card heqs_zero
  refine ⟨evalV c, ?_, ?_⟩
  · intro hv0
    apply hc0
    funext ⟨i, a⟩
    have hi : evalV c i = 0 := congrFun hv0 i
    have hcoeff := congrArg (fun p : MvPolynomial (Fin m) ℂ => p.coeff (toFinsupp a)) hi
    simp only [coeff_zero, evalV, V, map_sum, map_monomial, eval_X, coeff_sum, coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single a] at hcoeff
    · simpa using hcoeff
    · intro a' _ hne
      rw [if_neg]
      intro heq
      apply hne
      funext j
      apply Fin.ext
      exact congrArg (fun f : Fin m →₀ ℕ => f j) heq
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  · rw [← hmap_Q c]
    ext e
    rw [coeff_map, coeff_zero]
    by_cases hle : ∀ j : Fin m, e j ≤ d * t + r
    · let b : Fin m → Fin (d * t + r + 1) := fun j => ⟨e j, Nat.lt_succ_of_le (hle j)⟩
      have he_eq : e = toFinsupp b := by ext j; rfl
      rw [he_eq]
      exact hceq (Q.coeff (toFinsupp b)) (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    · push Not at hle
      obtain ⟨j, hj⟩ := hle
      have hnot : e ∉ Q.support := fun hmem =>
        not_le_of_gt hj ((monomial_le_degreeOf j hmem).trans (hQ_deg j))
      rw [notMem_support_iff.mp hnot, map_zero]

end BoxCount

/- ### Section 3: Clearing Denominators to `MvRatFunc (Fin m) ℂ` -/

private theorem tsen_lang (m d N : ℕ) (Φ : MvPolynomial (Fin N) (MvRatFunc (Fin m) ℂ))
    (hd : 0 < d) (hΦ : Φ.IsHomogeneous d) (hN : d ^ m < N) :
    ∃ v : Fin N → MvRatFunc (Fin m) ℂ, v ≠ 0 ∧ eval v Φ = 0 := by
  classical
  let A := MvPolynomial (Fin m) ℂ
  let K := MvRatFunc (Fin m) ℂ
  let ι : A →+* K := algebraMap A K
  have hι_inj : Function.Injective ι := IsFractionRing.injective A K
  -- Write each coefficient `Φ.coeff e` as `num e / den e` with `den e ≠ 0`.
  let sec := fun e : Fin N →₀ ℕ => IsLocalization.sec (nonZeroDivisors A) (Φ.coeff e)
  let num : (Fin N →₀ ℕ) → A := fun e => (sec e).1
  let den : (Fin N →₀ ℕ) → A := fun e => ((sec e).2 : A)
  have hden_ne : ∀ e, den e ≠ 0 := fun e => nonZeroDivisors.ne_zero (sec e).2.2
  have hsec_eq : ∀ e, ι (num e) = ι (den e) * Φ.coeff e := fun e => by
    have h := IsLocalization.sec_spec (nonZeroDivisors A) (Φ.coeff e)
    simpa [ι, num, den, sec, mul_comm] using h.symm
  -- Common denominator `D = ∏ e ∈ Φ.support, den e`.
  let D : A := ∏ e ∈ Φ.support, den e
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => hden_ne e
  -- Cleared-denominator polynomial `Φ' : MvPolynomial (Fin N) A`.
  let c : (Fin N →₀ ℕ) → A := fun e => num e * ∏ e' ∈ Φ.support.erase e, den e'
  let Φ' : MvPolynomial (Fin N) A := ∑ e ∈ Φ.support, monomial e (c e)
  have hΦ'_hom : Φ'.IsHomogeneous d := by
    intro e he
    have he_supp : e ∈ Φ.support := by
      by_contra hnot
      have h0 : Φ'.coeff e = 0 := by
        simp only [Φ', coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun e' he' => if_neg (fun (h : e' = e) => hnot (h ▸ he'))
      exact he h0
    exact hΦ (mem_support_iff.mp he_supp)
  have hΦ'_map : MvPolynomial.map ι Φ' = C (ι D) * Φ := by
    ext e
    rw [coeff_map, coeff_C_mul]
    by_cases he : e ∈ Φ.support
    · simp only [Φ', coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single e]
      · simp only [↓reduceIte, c, map_mul, map_prod]
        rw [hsec_eq e]
        have hD_split : ι D = ι (den e) * ∏ e' ∈ Φ.support.erase e, ι (den e') := by
          simp only [D, map_prod]
          exact (Finset.mul_prod_erase Φ.support (fun e' => ι (den e')) he).symm
        rw [hD_split]; ring
      · intro e' _ hne; exact if_neg hne
      · intro hnot; exact absurd he hnot
    · have h0 : Φ.coeff e = 0 := notMem_support_iff.mp he
      have h0' : Φ'.coeff e = 0 := by
        simp only [Φ', coeff_sum, coeff_monomial]
        exact Finset.sum_eq_zero fun e' he' => if_neg (fun (h : e' = e) => he (h ▸ he'))
      rw [h0, h0', map_zero, mul_zero]
  -- Apply polynomial Tsen-Lang to `Φ'`.
  obtain ⟨v, hv0, hvΦ'⟩ := tsen_lang_poly m d N Φ' hd hΦ'_hom hN
  refine ⟨fun i => ι (v i), ?_, ?_⟩
  · intro h
    apply hv0
    funext i
    exact hι_inj (by simpa using congrFun h i)
  · have heval : eval (fun i => ι (v i)) (MvPolynomial.map ι Φ') = 0 := by
      rw [eval_map]
      have h := MvPolynomial.hom_eval₂ Φ' (RingHom.id A) ι v
      simp only [RingHom.comp_id] at h
      rw [← h]
      change ι (eval v Φ') = 0
      rw [hvΦ', map_zero]
    rw [hΦ'_map, eval_mul, eval_C] at heval
    have hιD : ι D ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hD_ne
    exact (mul_eq_zero.mp heval).resolve_left hιD

end OMA.P_TsenLang

theorem OMA.solution :
    OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_R1_H2_R1_H1_R1.H2 :=
  fun m d N Φ hd hΦ hN => OMA.P_TsenLang.tsen_lang m d N Φ hd hΦ hN
