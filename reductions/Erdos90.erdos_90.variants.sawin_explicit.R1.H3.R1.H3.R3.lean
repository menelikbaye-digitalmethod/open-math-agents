import OMAReductions.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1
import Mathlib

/-!
# Finite-discriminant checks and the remaining relative residue estimate

It suffices to test the least admissible parameter for each CM pair.
Minkowski ideal counting proves the claimed class-number estimate for every
sufficiently large parameter of fixed degree when the real discriminant is
at most its cube. The polynomial-logarithmic comparison gives an explicit
threshold. For cubic real bases the discriminant tower forces this condition.
Hermite's finiteness theorem makes the sextic test a single finite obligation.
The remaining analytic input is needed only in real degree at least four when
the least parameter is small or the real discriminant exceeds its cube.

Will Sawin, An explicit lower bound for the unit distance problem, Lemma 9.
https://arxiv.org/abs/2605.20579
Credit: @rautej1. The transfer and cyclotomic estimates retain @JaviSoto's
attribution and source identifiers below. SPDX-License-Identifier: Apache-2.0.
-/
/- Norm-preserving ideal counts in a number field. -/

namespace OMA.PrimePacking
open scoped Classical

/-- Factorization and a distinguishing slot over each prime encode a multiset
as a positive tuple without changing its total weight. -/
theorem pack_positive {A J : Type*} [Fintype J] (p f : A → ℕ) (label : A → J)
    (hp : ∀ x, (p x).Prime) (hf : ∀ x, 0 < f x)
    (unique : ∀ x y, p x = p y → label x = label y → x = y) :
    ∃ e : Multiset A ↪ (J → ℕ), (∀ l j, 0 < e l j) ∧
      ∀ l, ∏ j, e l j = (l.map fun x => (p x)^(f x)).prod := by
  let coord (p f : A → ℕ) (label : A → J) (l : Multiset A) (j : J) : ℕ :=
    (l.map fun x => if label x = j then (p x)^(f x) else 1).prod

  have coord_pos (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
      (l : Multiset A) (j : J) : 0 < coord p f label l j := by
    induction l using Multiset.induction with
    | empty => simp [coord]
    | cons x l ih =>
      simp only [coord, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      split <;> positivity [hp x |>.pos]

  have coord_prod (p f : A → ℕ) (label : A → J) (l : Multiset A) :
      ∏ j, coord p f label l j = (l.map fun x => (p x)^(f x)).prod := by
    induction l using Multiset.induction with
    | empty => simp [coord]
    | cons x l ih =>
      simp only [coord, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
      rw [Finset.prod_mul_distrib, ih]
      simp

  have coord_valuation (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
      (unique : ∀ x y, p x = p y → label x = label y → x = y)
      (l : Multiset A) (x : A) :
      (coord p f label l (label x)).factorization (p x) = l.count x * f x := by
    induction l using Multiset.induction with
    | empty => simp [coord]
    | cons y l ih =>
      have hc : coord p f label (y ::ₘ l) (label x) =
          (if label y = label x then p y ^ f y else 1) * coord p f label l (label x) := by simp [coord]
      rw [hc, Nat.factorization_mul (by split <;> positivity [hp y |>.pos])
        (coord_pos p f label hp l (label x)).ne', Finsupp.add_apply, ih]
      by_cases e : y = x
      · subst y
        simp [Nat.Prime.factorization_pow (hp x), Nat.add_mul, Nat.add_comm]
      · have ene : x ≠ y := Ne.symm e
        by_cases h : label y = label x
        · have hne : p y ≠ p x := fun eq => e (unique y x eq h)
          simp [ene, h, Ne.symm hne, (hp y).factorization_pow]
        · simp [ene, h]

  have coord_injective (p f : A → ℕ) (label : A → J) (hp : ∀ x, (p x).Prime)
      (hf : ∀ x, 0 < f x) (unique : ∀ x y, p x = p y → label x = label y → x = y) :
      Function.Injective (coord p f label) := by
    intro l m heq
    apply Multiset.ext.mpr
    intro x
    have h := congrArg (fun a : J → ℕ => (a (label x)).factorization (p x)) heq
    change (coord p f label l (label x)).factorization (p x) =
      (coord p f label m (label x)).factorization (p x) at h
    simp only [coord_valuation p f label hp unique] at h
    exact Nat.eq_of_mul_eq_mul_right (hf x) h
  exact ⟨⟨coord p f label, coord_injective p f label hp hf unique⟩,
    coord_pos p f label hp, coord_prod p f label⟩

end OMA.PrimePacking

namespace OMA.Louboutin
open NumberField UniqueFactorizationMonoid
open scoped NumberField Classical

/-- A norm-preserving injection of the nonzero integral ideals into ordered positive
integer tuples with one entry for each degree of the number field. -/
theorem exists_ideal_norm_encoding (F : Type*) [Field F] [NumberField F] :
    ∃ e : { I : Ideal (𝓞 F) // I ≠ ⊥ } ↪ (Fin (Module.finrank ℚ F) → ℕ),
      (∀ I j, 0 < e I j) ∧ ∀ I, ∏ j, e I j = Ideal.absNorm I.val := by
  let PrimeIdeal := { P : Ideal (𝓞 F) // Prime P }
  let primeFiber (p : ℕ) := (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)

  /- Enumerate the primes above each rational prime among at most `[F:ℚ]` slots. -/
  let fiberSlot (p : ℕ) (hp : p.Prime) :
      primeFiber p ↪ Fin (Module.finrank ℚ F) := by
    let : Fact p.Prime := ⟨hp⟩
    have h := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) (𝓞 F)
    rw [RingOfIntegers.rank] at h
    have hc : Fintype.card (primeFiber p) ≤ Module.finrank ℚ F := by
      rw [← h, ← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum (fun q _ => Nat.mul_pos
        (q.1.ramificationIdx_pos ℤ) (q.1.inertiaDeg_pos ℤ))
    exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)

  let ratPrime (P : PrimeIdeal) : ℕ := (P.val.under ℤ).absNorm

  have ratPrime_prime (P : PrimeIdeal) : (ratPrime P).Prime := by
    let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
    let : NeZero P.val := ⟨P.property.ne_zero⟩
    exact Nat.absNorm_under_prime P.val

  let asOver (P : PrimeIdeal) : primeFiber (ratPrime P) :=
    ⟨P.val, Ideal.isPrime_of_prime P.property, Int.liesOver_span_absNorm P.val⟩

  let slot (P : PrimeIdeal) := fiberSlot _ (ratPrime_prime P) (asOver P)

  have slot_unique (P Q : PrimeIdeal) (hpp : ratPrime P = ratPrime Q)
      (hslot : slot P = slot Q) : P = Q := by
    have recover {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (A : primeFiber p) (B : primeFiber q)
        (he : p = q) (hs : fiberSlot p hp A = fiberSlot q hq B) : A.val = B.val := by
      subst q
      exact congrArg Subtype.val ((fiberSlot p hp).injective hs)
    exact Subtype.ext <| recover (ratPrime_prime P) (ratPrime_prime Q) (asOver P) (asOver Q) hpp hslot

  let degreeAt (P : PrimeIdeal) := P.val.inertiaDeg ℤ

  have degreeAt_pos (P : PrimeIdeal) : 0 < degreeAt P := by
    let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
    exact P.val.inertiaDeg_pos ℤ

  have norm_atom (P : PrimeIdeal) : (ratPrime P)^(degreeAt P) = P.val.absNorm := by
    let : P.val.IsPrime := Ideal.isPrime_of_prime P.property
    let : P.val.LiesOver (Ideal.span {((ratPrime P : ℕ) : ℤ)}) := Int.liesOver_span_absNorm P.val
    exact Ideal.pow_inertiaDeg _ _

  let primeFactors (I : Ideal (𝓞 F)) : Multiset (PrimeIdeal) :=
    (normalizedFactors I).attach.map fun P => ⟨P.val, prime_of_normalized_factor _ P.property⟩

  have factor_ideals (I : Ideal (𝓞 F)) :
      (primeFactors I).map Subtype.val = normalizedFactors I := by
    simp [primeFactors]

  have recover_ideal {I : Ideal (𝓞 F)} (hne : I ≠ ⊥) :
      ((primeFactors I).map Subtype.val).prod = I := by
    rw [factor_ideals]
    exact associated_iff_eq.mp (prod_normalizedFactors hne)
  obtain ⟨encode,positive,product_eq⟩ := OMA.PrimePacking.pack_positive
    ratPrime degreeAt slot ratPrime_prime degreeAt_pos slot_unique
  let e : { I : Ideal (𝓞 F) // I ≠ ⊥ } ↪ (Fin (Module.finrank ℚ F) → ℕ) :=
    ⟨fun I => encode (primeFactors I.val), by
      intro I J h
      have he := encode.injective h
      apply Subtype.ext
      rw [← recover_ideal I.property, ← recover_ideal J.property, he]⟩
  refine ⟨e, fun I j => positive _ j, ?_⟩
  intro I
  change ∏ j, encode (primeFactors I.val) j = _
  rw [product_eq]
  simp_rw [norm_atom]
  have product := congrArg Ideal.absNorm (recover_ideal I.property)
  simpa only [map_multiset_prod, Multiset.map_map, Function.comp_def] using product

end OMA.Louboutin

namespace OMA.Louboutin
open NumberField Module NumberField.InfinitePlace Real
open scoped NumberField nonZeroDivisors

/-- Count any finite family of distinct positive integer tuples with bounded product.
Fixing the last d coordinates leaves at most ⌊B⌋ divided by their product
choices for the first coordinate. The sum of the reciprocals factorizes. -/
theorem count_tuples_hyperbola {ι : Type*} [Fintype ι] {d : ℕ}
    (x : ι → Fin (d+1) → ℕ) (hx : ∀ c j, 0 < x c j) (hinj : Function.Injective x)
    {B : ℝ} (hB : 1 ≤ B) (bound : ∀ c, ((∏ j, x c j : ℕ) : ℝ) ≤ B) :
    (Fintype.card ι : ℝ) ≤ B * (1 + log B)^d := by
  classical
  let N := ⌊B⌋₊
  have prodBound (c) : ∏ j, x c j ≤ N := Nat.le_floor (bound c)
  have coord (c j) : x c j ≤ N :=
    (Nat.le_of_dvd (Finset.prod_pos (fun k _ => hx c k))
      (Finset.dvd_prod_of_mem (x c) (Finset.mem_univ j))).trans (prodBound c)
  let tail (c : ι) (j : Fin d) : Fin N :=
    ⟨x c j.succ - 1, by have := hx c j.succ; have := coord c j.succ; omega⟩
  have tail_eq (c j) : (tail c j).val + 1 = x c j.succ := by
    change x c j.succ - 1 + 1 = _; have := hx c j.succ; omega
  let den (p : Fin d → Fin N) := ∏ j, ((p j).val + 1)
  have den_pos (p) : 0 < den p := Finset.prod_pos (fun j _ => Nat.succ_pos _)
  have firstBound (c) : x c 0 ≤ N / den (tail c) := by
    apply (Nat.le_div_iff_mul_le (den_pos _)).mpr
    simpa only [den, tail_eq, Fin.prod_univ_succ] using prodBound c
  let pool := (p : Fin d → Fin N) × Fin (N / den p)
  let encode (c : ι) : pool :=
    ⟨tail c, ⟨x c 0 - 1, by have := hx c 0; have := firstBound c; omega⟩⟩
  have hi : Function.Injective encode := by
    intro c e he
    have ht : tail c = tail e := congrArg Sigma.fst he
    have h0 := congrArg (fun q : pool => q.2.val) he
    change x c 0 - 1 = x e 0 - 1 at h0
    apply hinj
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · have := hx c 0; have := hx e 0; omega
    · rw [← tail_eq c k, ← tail_eq e k, ht]
  have hc := Fintype.card_le_of_injective encode hi
  change Fintype.card ι ≤ Fintype.card ((p : Fin d → Fin N) × Fin (N / den p)) at hc
  simp only [Fintype.card_sigma, Fintype.card_fin] at hc
  let weight (j : Fin N) : ℝ := ((j.val + 1 : ℕ) : ℝ)⁻¹
  have harm : (∑ j, weight j) = (harmonic N : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i+1 : ℕ) : ℝ)⁻¹), harmonic, Rat.cast_sum]
    simp
  have term (p : Fin d → Fin N) : ((N / den p : ℕ) : ℝ) ≤ B * ∏ j, weight (p j) := by
    have recip : (∏ j, weight (p j)) = (den p : ℝ)⁻¹ := by
      simp only [den, weight, Nat.cast_prod, Finset.prod_inv_distrib]
    rw [recip, ← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr (den_pos p)), ← Nat.cast_mul]
    exact (show (((N / den p) * den p : ℕ) : ℝ) ≤ (N : ℝ) by
      exact_mod_cast Nat.div_mul_le_self N (den p)).trans (Nat.floor_le (by linarith))
  calc
    (Fintype.card ι : ℝ) ≤ ∑ p, ((N / den p : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ p, B * ∏ j, weight (p j) := Finset.sum_le_sum (fun p _ => term p)
    _ = B * (harmonic N : ℝ)^d := by rw [← Finset.mul_sum, ← Fintype.sum_pow, harm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by rw [← harm]; exact Finset.sum_nonneg fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      (harmonic_floor_le_one_add_log B hB) d) (by linarith)

/-- A degree-uniform elementary class-number bound at Minkowski's cutoff. -/
theorem minkowski_hyperbola_class_bound (K : Type*) [Field K] [NumberField K] :
    let m := finrank ℚ K
    let B := (4 / π)^nrComplexPlaces K *
      ((m.factorial : ℝ) / (m : ℝ)^m * sqrt |(discr K : ℝ)|)
    (classNumber K : ℝ) ≤ B * (1 + log B)^(m-1) := by
  classical
  let m := finrank ℚ K
  let B := (4 / π)^nrComplexPlaces K *
    ((m.factorial : ℝ) / (m : ℝ)^m * sqrt |(discr K : ℝ)|)
  change (classNumber K : ℝ) ≤ B * (1 + log B)^(m-1)
  choose rep cls bound using (exists_ideal_in_class_of_norm_le (K := K))
  let I (c : ClassGroup (𝓞 K)) : {I : Ideal (𝓞 K) // I ≠ ⊥} :=
    ⟨(rep c).val, nonZeroDivisors.coe_ne_zero (rep c)⟩
  have b (c) : ((I c).val.absNorm : ℝ) ≤ B := bound c
  have oneB : 1 ≤ B := by
    have hp := Ideal.absNorm_pos_of_nonZeroDivisors (rep 1)
    exact (show (1 : ℝ) ≤ ((I 1).val.absNorm : ℝ) by exact_mod_cast hp).trans (b 1)
  have enc := exists_ideal_norm_encoding K
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from finrank_pos.ne')
  rw [show finrank ℚ K = d+1 from hd] at enc
  rw [hd]
  obtain ⟨e, pos, norm⟩ := enc
  apply count_tuples_hyperbola (fun c => e (I c)) (fun c j => pos _ j) _ oneB
  · intro c
    rw [norm]
    exact b c
  · intro c c' eq
    have hI : (I c).val = (I c').val := congrArg Subtype.val (e.injective eq)
    have hrep : rep c = rep c' := Subtype.ext hI
    rw [← cls c, ← cls c', hrep]

end OMA.Louboutin

namespace OMA.Louboutin
open NumberField
open scoped NumberField

/-- A quadratic extension has enough absolute discriminant to dominate both the
square of its base discriminant and an exponential in the base degree. -/
theorem quadratic_discriminant_ratio (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (hdeg : Module.finrank F K = 2) :
    (3/2 : ℝ) ^ Module.finrank ℚ F ≤ |(discr K : ℝ)| / |(discr F : ℝ)| := by
  let d := Module.finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  have degree : Module.finrank ℚ K = 2*d := by
    rw [← Module.finrank_mul_finrank ℚ F K, hdeg, Nat.mul_comm]
  have lower := NumberField.abs_discr_ge (K := K) (by omega : 1 < Module.finrank ℚ K)
  rw [degree] at lower
  have scale : (2/3 : ℝ) ^ (2*d) ≤ 4/9 := calc
    _ ≤ (2/3 : ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num
  have main : ((3/2 : ℝ)^d)^2 ≤ |(discr K : ℝ)| := calc
    _ = (3/2 : ℝ)^(2*d) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ ((2/3 : ℝ)*(3*Real.pi/4))^(2*d) := by
      gcongr
      linarith [Real.pi_gt_three]
    _ = (2/3 : ℝ)^(2*d)*(3*Real.pi/4)^(2*d) := mul_pow _ _ _
    _ ≤ 4/9*(3*Real.pi/4)^(2*d) := mul_le_mul_of_nonneg_right scale (by positivity)
    _ ≤ _ := by exact_mod_cast lower
  have tower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
  rw [hdeg] at tower
  have norm_pos : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 K)) := by
    by_contra! h
    have : (discr K).natAbs = 0 := by simpa [Nat.eq_zero_of_le_zero h] using tower
    exact discr_ne_zero K (Int.natAbs_eq_zero.mp this)
  have smaller : (discr F).natAbs ^ 2 ≤ (discr K).natAbs := by
    rw [tower]
    exact Nat.le_mul_of_pos_left _ norm_pos
  have smaller' : |(discr F : ℝ)| ^ 2 ≤ |(discr K : ℝ)| := by
    have cast_abs (v : ℤ) : |(v : ℝ)| = (v.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp only [cast_abs]
    exact_mod_cast smaller
  apply (le_div_iff₀ (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).mpr
  rcases le_total |(discr F : ℝ)| ((3/2 : ℝ)^d) with h | h
  · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by simpa [sq] using main)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (by simpa [sq] using smaller')

end OMA.Louboutin

/-
# From a CM residue bound to Sawin's relative class-number bound

The two arithmetic sections below are adapted from `lefttosolve2/open-math-agents`
under Apache-2.0. Both commits identify Javi (JaviSoto) as author and Codex as co-author.

* PR #20910, `reductions/Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.lean`,
  commit 9df9ffcf9baa45f4c6611741ec23bc28e525d0ee,
  blob 397c9a4cf1cc8b6b67fd60f68397f051c7cd81d9.
* PR #27270, `proofs/Erdos90.erdos_90.variants.sawin_explicit.R1.H3.R1.H3.R1.H1.lean`,
  commit 9a0987647d817cfd7772259a22867fd16a339877,
  blob f64ae7d26c5c9887786b6415ff5e001cda70aeb3.

The extracted sections have new namespaces and import Mathlib directly. The final
theorem specializes the transfer to a single CM field and discharges its
roots-of-unity hypothesis by the extracted cyclotomic estimate.
-/

namespace OMA.Louboutin.ClassNumberArithmetic
open NumberField NumberField.Units NumberField.InfinitePlace Real Module
open scoped NumberField

private theorem ratio (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    let F := maximalRealSubfield K
    (2*π)^finrank ℚ F * sqrt |(discr F : ℝ)| * (classNumber K : ℝ) *
        dedekindZeta_residue F ≤
      (IsCMField.indexRealUnits K : ℝ) * torsionOrder K * sqrt |(discr K : ℝ)| *
        classNumber F * dedekindZeta_residue K := by
  let F := maximalRealSubfield K
  change (2*π)^finrank ℚ F * _ * _ * _ ≤ _
  let d := finrank ℚ F
  have pos : 0 < d := finrank_pos
  have cr : nrComplexPlaces K = d := by
    have h := IsTotallyComplex.finrank K
    rw [← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K] at h
    omega
  have rk : Units.rank K + 1 = d := by
    rw [Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,IsTotallyComplex.nrRealPlaces_eq_zero,
      zero_add,cr]
    omega
  have powrel : (2:ℝ)^d = 2^Units.rank K*2 := by rw [←rk,pow_succ]
  have ri := IsCMField.regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K
  have qp : 0 < (IsCMField.indexRealUnits K : ℝ) := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h|h <;> rw [h] <;> norm_num
  have rr : regulator K * (IsCMField.indexRealUnits K : ℝ) = 2^Units.rank K * regulator F := by
    change regulator K / regulator F = _ at ri
    field_simp [regulator_ne_zero F,qp.ne'] at ri
    linarith
  have wp : 2 ≤ torsionOrder F := by
    have h := even_iff_two_dvd.mp (even_torsionOrder F)
    exact Nat.le_of_dvd (torsionOrder_pos F) h
  have low : (2:ℝ) ≤ torsionOrder F := by exact_mod_cast wp
  have sF : 0 < sqrt |(discr F : ℝ)| := Real.sqrt_pos.mpr
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
  have sK : 0 < sqrt |(discr K : ℝ)| := Real.sqrt_pos.mpr
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have wF : 0 < (torsionOrder F : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos F)
  have wK : 0 < (torsionOrder K : ℝ) := Nat.cast_pos.mpr (torsionOrder_pos K)
  have realP : nrRealPlaces F = d := (IsTotallyReal.finrank F).symm
  change (2*π)^d * sqrt _ * _ * dedekindZeta_residue F ≤ _ * _ * sqrt _ * _ * dedekindZeta_residue K
  rw [dedekindZeta_residue_def F,dedekindZeta_residue_def K,realP,
    IsTotallyReal.nrComplexPlaces_eq_zero,IsTotallyComplex.nrRealPlaces_eq_zero,cr]
  simp only [pow_zero, mul_one, one_mul]
  field_simp [wF.ne',wK.ne',sK.ne',sF.ne']
  rw [powrel]
  let C := sqrt |(discr F : ℝ)| * (classNumber K : ℝ) * (classNumber F : ℝ)
  have nonneg : 0 ≤ C * (2^Units.rank K * regulator F) := by
    dsimp [C]
    have := regulator_pos F
    positivity
  calc _ = (C * (2^Units.rank K * regulator F))*2 := by dsimp [C,F]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left low nonneg
       _ = _ := by rw [← rr]; dsimp [C,F]; ring

private theorem from_residue (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (lam : ℝ) (hl : 1 < lam)
    (hr : |(discr K : ℝ)| / |(discr (maximalRealSubfield K) : ℝ)| ≤
      lam ^ finrank ℚ (maximalRealSubfield K))
    (roots : (torsionOrder K : ℝ) ≤ 2*lam^2)
    (zeta : dedekindZeta_residue K ≤ dedekindZeta_residue (maximalRealSubfield K) *
      (2 * (exp 1 * log lam / 2) ^ finrank ℚ (maximalRealSubfield K))) :
    (classNumber K : ℝ) ≤ (classNumber (maximalRealSubfield K) : ℝ) *
      (8 * lam^2 * (sqrt lam * log lam * (exp 1 / (4 * π)))^finrank ℚ (maximalRealSubfield K)) := by
  let F := maximalRealSubfield K
  let d := finrank ℚ F
  change _ / |(discr F : ℝ)| ≤ lam^d at hr
  change _ ≤ dedekindZeta_residue F * (2 * (exp 1 * log lam / 2)^d) at zeta
  change _ ≤ (classNumber F : ℝ) * (8 * lam^2 * _^d)
  have posF : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have sqrtpos : 0 < sqrt |(discr F : ℝ)| := Real.sqrt_pos.mpr posF
  have dcap := (div_le_iff₀ posF).mp hr
  have sp (m : ℕ) : sqrt (lam^m) = (sqrt lam)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg (by linarith) _),ih,pow_succ]
  have sc : sqrt |(discr K : ℝ)| ≤ sqrt |(discr F : ℝ)| * (sqrt lam)^d := by
    calc _ ≤ sqrt (lam^d * |(discr F : ℝ)|) := Real.sqrt_le_sqrt dcap
         _ = _ := by rw [mul_comm,Real.sqrt_mul posF.le,sp]
  have qi : (IsCMField.indexRealUnits K : ℝ) ≤ 2 := by
    rcases IsCMField.indexRealUnits_eq_one_or_two K with h|h <;> rw [h] <;> norm_num
  have lc : 0 < log lam := Real.log_pos hl
  have rf := dedekindZeta_residue_pos F
  have rk := dedekindZeta_residue_pos K
  have hK := ratio K
  change (2*π)^d * sqrt |(discr F : ℝ)| * (classNumber K:ℝ) * dedekindZeta_residue F ≤
    (IsCMField.indexRealUnits K:ℝ) * torsionOrder K * sqrt |(discr K : ℝ)| *
    classNumber F * dedekindZeta_residue K at hK
  have powers : (2*π)^d * (sqrt lam * log lam * (exp 1 / (4*π)))^d =
      (sqrt lam)^d * (exp 1 * log lam/2)^d := by
    rw [←mul_pow,←mul_pow]
    congr 1
    field_simp
    ring
  let A := (2*π)^d * sqrt |(discr F : ℝ)| * dedekindZeta_residue F
  have Ap : 0 < A := by dsimp [A]; positivity
  apply le_of_mul_le_mul_left (a := A) _ Ap
  calc _ = (2*π)^d * sqrt |(discr F : ℝ)| * (classNumber K:ℝ) * dedekindZeta_residue F := by
         dsimp [A]; ring
       _ ≤ _ := hK
       _ ≤ (2:ℝ) * (2*lam^2) * (sqrt |(discr F : ℝ)| * (sqrt lam)^d) * classNumber F *
             (dedekindZeta_residue F * (2 * (exp 1 * log lam / 2)^d)) := by gcongr
       _ = (sqrt |(discr F : ℝ)| * dedekindZeta_residue F) *
           ((classNumber F : ℝ) * (8*lam^2)) * ((sqrt lam)^d * (exp 1 * log lam/2)^d) := by ring
       _ = _ := by rw [←powers]; dsimp [A]; ring

theorem transfer (F K : Type*) [Field F] [NumberField F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (lam : ℝ) (hl : 1 < lam)
    (hr : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam^finrank ℚ F)
    (roots : (torsionOrder K : ℝ) ≤ 2*lam^2)
    (analytic : dedekindZeta_residue K ≤ dedekindZeta_residue (maximalRealSubfield K) *
      (2 * (exp 1 * log lam / 2)^finrank ℚ F)) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8*lam^2*(sqrt lam*log lam*(exp 1/(4*π)))^finrank ℚ F) := by
  let : IsCMField K := IsCMField.ofCMExtension F K
  let e := CMExtension.equivMaximalRealSubfield F K
  have dim := e.toRatAlgEquiv.toLinearEquiv.finrank_eq
  have hd := discr_eq_discr_of_algEquiv F e.toRatAlgEquiv
  have hc : classNumber F = classNumber (maximalRealSubfield K) :=
    Fintype.card_congr (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e)).toEquiv
  rw [dim,hd] at hr
  rw [dim] at analytic
  rw [hc,dim]
  exact from_residue K lam hl hr roots analytic

/-- Monotonicity in the supplied root-discriminant bound, starting from the
actual log-conductor expression in Louboutin's Theorem 2. -/
theorem analytic_cap (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (lam : ℝ)
    (hr : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam^finrank ℚ F)
    (bound : dedekindZeta_residue K ≤ dedekindZeta_residue F *
      (2 * (exp 1 * log (|(discr K : ℝ)| / |(discr F : ℝ)|) /
        (2 * (finrank ℚ F : ℝ)))^finrank ℚ F)) :
    dedekindZeta_residue K ≤ dedekindZeta_residue F * (2*(exp 1*log lam/2)^finrank ℚ F) := by
  let D := |(discr K : ℝ)| / |(discr F : ℝ)|
  have d : 0 < (finrank ℚ F : ℝ) := Nat.cast_pos.mpr finrank_pos
  have dp : 0 < D := div_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
    (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
  have hdiv := discr_dvd_discr F K
  have hsize := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) (Int.natAbs_dvd_natAbs.mpr hdiv)
  have hD : 1 ≤ D := by
    apply (one_le_div (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).mpr
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (show ((discr F).natAbs : ℝ) ≤ ((discr K).natAbs : ℝ) by exact_mod_cast hsize)
  have logs := Real.log_le_log dp hr
  rw [Real.log_pow] at logs
  change _ ≤ dedekindZeta_residue F * (2*(exp 1*log D/(2 * (finrank ℚ F:ℝ)))^_) at bound
  have h : exp 1 * log D / (2*(finrank ℚ F : ℝ)) ≤ exp 1 * log lam / 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc _ ≤ exp 1 * ((finrank ℚ F : ℝ)*log lam) := mul_le_mul_of_nonneg_left logs (exp_pos _).le
         _ = _ := by ring
  have p : 0 ≤ exp 1*log D/(2*(finrank ℚ F:ℝ)) :=
    div_nonneg (mul_nonneg (exp_pos _).le (Real.log_nonneg hD)) (by positivity)
  exact bound.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ p h _) (by norm_num)) (dedekindZeta_residue_pos F).le)

end OMA.Louboutin.ClassNumberArithmetic

namespace OMA.Louboutin.CyclotomicArithmetic
open NumberField Finset Module
open scoped IntermediateField

private theorem prime_product (n m : ℕ) (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, p ^ (m / (p-1)))^2 ≤ (2*n)^m := by
  let S := n.primeFactors
  have individual (p) (hp : p ∈ S) :
      (p ^ (m / (p-1)))^2 ≤ (if p = 2 then 2^m else 1) * p^m := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    split_ifs with eq
    · subst p
      simp [sq]
    · rw [one_mul,← pow_mul]
      apply Nat.pow_le_pow_right hprime.pos
      have hp3 : 2 ≤ p-1 := by have := hprime.two_le; omega
      have hh := Nat.div_mul_le_self m (p-1)
      exact (Nat.mul_le_mul_left _ hp3).trans hh
  calc _ = ∏ p ∈ S, (p ^ (m / (p-1)))^2 := (prod_pow ..).symm
       _ ≤ ∏ p ∈ S, (if p = 2 then 2^m else 1) * p^m :=
         prod_le_prod' individual
       _ = (if 2 ∈ S then 2^m else 1) * (∏ p ∈ S, p)^m := by
         rw [prod_mul_distrib,prod_pow]
         simp
       _ ≤ 2^m * n^m := by
         apply Nat.mul_le_mul
         · split_ifs <;> first | rfl | exact Nat.one_le_pow _ _ (by decide)
         · exact Nat.pow_le_pow_left (Nat.le_of_dvd hn n.prod_primeFactors_dvd) _
       _ = _ := (mul_pow ..).symm

private theorem cyclo_nat (E : Type*) [Field E] [NumberField E]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ E] :
    n ^ n.totient ≤ 2 ^ n.totient * (discr E).natAbs ^ 2 := by
  let q := ∏ p ∈ n.primeFactors, p ^ (n.totient/(p-1))
  have e : (discr E).natAbs = n^n.totient/q := by
    rw [IsCyclotomicExtension.Rat.discr n E]
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
    rw [← Int.natCast_pow, ← Int.natCast_div]
    rfl
  have prod_eq : (discr E).natAbs * q = n^n.totient := by
    rw [e, Nat.div_mul_cancel (Nat.prod_primeFactors_pow_totient_ediv_dvd (NeZero.pos n))]
  have hq : 0 < q := Finset.prod_pos fun p hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have h := prime_product n n.totient (NeZero.pos n)
  change q^2 ≤ _ at h
  rw [mul_pow,← prod_eq,sq,← Nat.mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_right h hq
  calc _ = (discr E).natAbs * q := prod_eq.symm
       _ ≤ (discr E).natAbs * (2^n.totient * (discr E).natAbs) := Nat.mul_le_mul_left _ h'
       _ = _ := by ring

private theorem discr_tower (E K : Type*) [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra E K] : (discr E).natAbs ^ finrank E K ≤ (discr K).natAbs := by
  have eq := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) K (𝓞 K)
  have positive : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  rw [eq] at positive ⊢
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right positive)

/-- Torsion in any number field is bounded by twice the square of its
root discriminant. The stated equivalent integral inequality avoids roots. -/
theorem torsion_discr (K : Type*) [Field K] [NumberField K] :
    Units.torsionOrder K ^ finrank ℚ K ≤ 2 ^ finrank ℚ K * (discr K).natAbs ^ 2 := by
  let n := Units.torsionOrder K
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Units.torsion K)
  have prim : IsPrimitiveRoot u n := by
    change IsPrimitiveRoot u (Nat.card (Units.torsion K))
    rw [← hu]
    exact IsPrimitiveRoot.orderOf u
  let z : K := algebraMap (𝓞 K) K (u.val : 𝓞 K)
  have hζ : IsPrimitiveRoot z n :=
    (IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.coe_submonoidClass_iff.mpr prim)).map_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  let E := ℚ⟮z⟯
  let : IsCyclotomicExtension {n} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have dE : finrank ℚ E = n.totient :=
    IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))
  have h := cyclo_nat E n
  rw [← dE] at h
  have step := Nat.pow_le_pow_left h (finrank E K)
  change n^_ ≤ _
  rw [← finrank_mul_finrank ℚ E K, pow_mul, pow_mul]
  refine step.trans ?_
  rw [mul_pow,pow_right_comm (discr E).natAbs]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (discr_tower E K) 2)

/-- The form entering Sawin's relative class-number bound. -/
theorem torsion_le (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (lam : ℝ) (hlam : 0 ≤ lam)
    (hr : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam ^ finrank ℚ F) :
    (Units.torsionOrder K : ℝ) ≤ 2 * lam^2 := by
  have deg : finrank ℚ K = finrank ℚ F * 2 := by
    rw [← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have cpos : 0 < |(discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have dr := discr_tower F K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F K] at dr
  have le_disc : |(discr F : ℝ)| ^ 2 ≤ |(discr K : ℝ)| := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using
      (show ((discr F).natAbs : ℝ)^2 ≤ ((discr K).natAbs : ℝ) by exact_mod_cast dr)
  have hK := (div_le_iff₀ cpos).mp hr
  have hF : |(discr F : ℝ)| ≤ lam^finrank ℚ F := by
    apply le_of_mul_le_mul_right _ cpos
    simpa only [← sq] using le_disc.trans hK
  have disc_cap : |(discr K : ℝ)| ≤ lam^finrank ℚ K := by
    rw [deg, pow_mul, sq]
    exact hK.trans (mul_le_mul_of_nonneg_left hF (pow_nonneg hlam _))
  have raw := torsion_discr K
  have rb : (Units.torsionOrder K : ℝ)^finrank ℚ K ≤
      2^finrank ℚ K * |(discr K : ℝ)|^2 := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using
      (show (Units.torsionOrder K : ℝ)^finrank ℚ K ≤
        2^finrank ℚ K*((discr K).natAbs : ℝ)^2 by exact_mod_cast raw)
  apply le_of_pow_le_pow_left₀ (n := finrank ℚ K) finrank_pos.ne' (by positivity)
  rw [mul_pow, pow_right_comm lam]
  exact rb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) disc_cap 2)
    (by positivity))

end OMA.Louboutin.CyclotomicArithmetic

namespace OMA.Louboutin
open NumberField Real Module

/-- The explicit relative class-number estimate for a CM quadratic extension
of a specified real base field, from Louboutin's residue estimate for that extension. -/
theorem class_number_bound_of_cm_residue (F K : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (lam : ℝ) (hl : 1 < lam)
    (hdisc : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam ^ finrank ℚ F)
    (bound :
      let R := maximalRealSubfield K
      let d := finrank ℚ R
      dedekindZeta_residue K ≤ dedekindZeta_residue R *
        (2 * (exp 1 * log (|(discr K : ℝ)| / |(discr R : ℝ)|) / (2*(d : ℝ)))^d)) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8 * lam ^ 2 * (sqrt lam * log lam * (exp 1 / (4 * π))) ^ finrank ℚ F) := by
  let : IsCMField K := IsCMField.ofCMExtension F K
  let e := CMExtension.equivMaximalRealSubfield F K
  have dim := e.toRatAlgEquiv.toLinearEquiv.finrank_eq
  have hd := discr_eq_discr_of_algEquiv F e.toRatAlgEquiv
  apply ClassNumberArithmetic.transfer F K lam hl hdisc
    (CyclotomicArithmetic.torsion_le F K lam (by linarith) hdisc)
  rw [dim]
  apply ClassNumberArithmetic.analytic_cap (maximalRealSubfield K) K lam _ bound
  simpa only [← dim, ← hd] using hdisc

end OMA.Louboutin

namespace OMA.Louboutin

open NumberField NumberField.InfinitePlace NumberField.Units Real
open scoped NumberField Classical

variable (K : Type*) [Field K] [NumberField K]

theorem regulator_of_one_place (h : Fintype.card (InfinitePlace K) = 1) : regulator K = 1 := by
  obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.mp h
  let : IsEmpty {w : InfinitePlace K // w ≠ v} := ⟨fun w => w.property (hv w.val)⟩
  let e : {w : InfinitePlace K // w ≠ v} ≃ Fin (Units.rank K) :=
    Fintype.equivFinOfCardEq (by simp [Units.rank, h])
  rw [regulator_eq_det K v e, Matrix.det_isEmpty, abs_one]

theorem degree_one_invariants (hd : Module.finrank ℚ K = 1) :
    discr K = 1 ∧ dedekindZeta_residue K = 1 := by
  let e : ℚ ≃ₐ[ℚ] K := AlgEquiv.ofBijective (Algebra.ofId ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd)
  have hdisc : discr K = 1 := (discr_eq_discr_of_algEquiv ℚ e).symm.trans Rat.numberField_discr
  let ie : ℤ ≃+* 𝓞 K := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapAlgEquiv e).toRingEquiv
  have PID : IsPrincipalIdealRing (𝓞 K) := IsPrincipalIdealRing.of_surjective ie ie.surjective
  have hc := (classNumber_eq_one_iff (K := K)).mpr PID
  have hr := nrRealPlaces_eq_one_of_finrank_eq_one hd
  have hz := nrComplexPlaces_eq_zero_of_finrank_eq_one hd
  have hreg := regulator_of_one_place K (by simp [card_eq_nrRealPlaces_add_nrComplexPlaces,hr,hz])
  have hw := torsionOrder_eq_two_of_odd_finrank (K := K) (by rw [hd]; decide)
  refine ⟨hdisc,?_⟩
  rw [dedekindZeta_residue_def, hdisc, hr, hz, hw, hreg, hc]
  norm_num

theorem imaginary_quadratic_invariants [IsTotallyComplex K] (hd : Module.finrank ℚ K = 2) :
    dedekindZeta_residue K = 2*π*(classNumber K : ℝ) /
      ((torsionOrder K : ℝ)*Real.sqrt |(discr K : ℝ)|) ∧
    2 ≤ torsionOrder K ∧ 3 ≤ |(discr K : ℝ)| := by
  have hR := IsTotallyComplex.nrRealPlaces_eq_zero (K := K)
  have hS := card_add_two_mul_card_eq_rank K
  have hC : nrComplexPlaces K = 1 := by omega
  have hreg := regulator_of_one_place K (by simp [card_eq_nrRealPlaces_add_nrComplexPlaces,hR,hC])
  have hdsc := abs_discr_gt_two (K := K) (by omega)
  have hi : (3:ℤ) ≤ |discr K| := by omega
  refine ⟨?_,Nat.le_of_dvd (torsionOrder_pos K) (even_iff_two_dvd.mp (even_torsionOrder K)),?_⟩
  · simp [dedekindZeta_residue_def, hR, hC, hreg]
  · exact_mod_cast hi

/-- The elementary discriminant dependence of the imaginary quadratic residue once
the count of classes represented below the Minkowski bound is available. -/
theorem quadratic_residue_bound_of_classNumber [IsTotallyComplex K] (hd : Module.finrank ℚ K = 2)
    (classes : let D := |(discr K : ℝ)|; let B := (2/π)*Real.sqrt D
      (classNumber K : ℝ) ≤ B*(1+Real.log B)) :
    dedekindZeta_residue K ≤ Real.exp 1 * Real.log |(discr K : ℝ)| := by
  let D := |(discr K : ℝ)|
  let B := (2/π)*Real.sqrt D
  change (classNumber K : ℝ) ≤ B*(1+Real.log B) at classes
  obtain ⟨res, tors, discr₀⟩ := imaginary_quadratic_invariants K hd
  change (3:ℝ) ≤ D at discr₀
  have dp : 0 < D := by linarith
  have sp := Real.sqrt_pos_of_pos dp
  have wp : (2:ℝ) ≤ torsionOrder K := by exact_mod_cast tors
  have wp' : (0:ℝ) < torsionOrder K := by linarith
  have first : dedekindZeta_residue K ≤ π*(classNumber K : ℝ)/Real.sqrt D := by
    rw [res]
    change 2*π*(classNumber K : ℝ)/((torsionOrder K : ℝ)*Real.sqrt D) ≤ _
    apply (div_le_div_iff₀ (mul_pos wp' sp) sp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr wp) (show 0 ≤ π*(classNumber K : ℝ)*Real.sqrt D by positivity)]
  have second : π*(classNumber K : ℝ)/Real.sqrt D ≤ 2*(1+Real.log B) := by
    apply (div_le_iff₀ sp).mpr
    calc π*(classNumber K : ℝ) ≤ π*(B*(1+Real.log B)) := by gcongr
         _ = 2*(1+Real.log B)*Real.sqrt D := by dsimp [B]; field_simp
  have blog : Real.log B = Real.log (2/π) + Real.log D/2 := by
    rw [show B = _ from rfl, Real.log_mul (by positivity) sp.ne', Real.log_sqrt dp.le]
  have rle : 2/π ≤ (2/3:ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_three]
  have rlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2/π)
  have lD : 1 ≤ Real.log D := (Real.le_log_iff_exp_le dp).mpr (Real.exp_one_lt_three.le.trans discr₀)
  have hlower : (5/2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlarge := mul_le_mul_of_nonneg_right hlower (show 0 ≤ Real.log D by linarith)
  rw [blog] at second
  exact first.trans (second.trans (by change _ ≤ Real.exp 1*Real.log D; linarith))

end OMA.Louboutin

/- The scalar estimate for the totally complex quartic Minkowski bound. -/

namespace OMA.Louboutin
open Real

/-- The logarithmic cube is controlled uniformly, even with the weaker
constant 1/6 in the Minkowski bound. -/
theorem quartic_log_cube_bound {r B : ℝ} (hr : 0 < r) (hB : 1 ≤ B)
    (hcap : B ≤ r^2/6) : B*(1+log B)^3 ≤ (1/3)*r^3*(log r)^2 := by
  have bp : 0 < B := zero_lt_one.trans_le hB
  have un : 0 ≤ 1+log B := by linarith [log_nonneg hB]
  have six : 1 ≤ log 6 := (le_log_iff_exp_le (by norm_num)).mpr
    (by linarith [exp_one_lt_three])
  have small : log (8/3) ≤ 1 := (log_le_iff_le_exp (by norm_num)).mpr
    (by linarith [exp_one_gt_d9])
  have twice := log_le_log bp hcap
  rw [log_div (by positivity) (by norm_num), log_pow] at twice
  have ulog : 1+log B ≤ 2*log r := by norm_num at twice; linarith
  have cap' : B ≤ (r/4)^2*(8/3) := by nlinarith
  have tangent := log_le_log bp cap'
  rw [log_mul (by positivity) (by norm_num), log_pow] at tangent
  have ur : 1+log B ≤ r/2 := by
    norm_num at tangent
    linarith [log_le_sub_one_of_pos (by positivity : 0 < r/4)]
  have cube : (1+log B)^3 ≤ (2*log r)^2*(r/2) := by
    rw [pow_succ (1+log B) 2]
    exact mul_le_mul (pow_le_pow_left₀ un ulog 2) ur un (sq_nonneg _)
  calc
    _ ≤ (r^2/6)*((2*log r)^2*(r/2)) :=
      mul_le_mul hcap cube (pow_nonneg un 3) (by positivity)
    _ = _ := by ring

/-- Quartic scalar inequality in the conductor normalization. -/
theorem quartic_minkowski_scalar {r B : ℝ} (hr : 1 < r) (hB : 1 ≤ B)
    (hcap : B ≤ (3/(2*π^2))*r^2) :
    B*(1+log B)^3 ≤ 8*r^2*(sqrt r*log r*(exp 1/(4*π)))^2 := by
  have rp : 0 < r := zero_lt_one.trans hr
  have cc : (3:ℝ)/(2*π^2) ≤ 1/6 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [pi_gt_three, sq_nonneg (π-3)]
  have hcap' : B ≤ r^2/6 :=
    hcap.trans ((mul_le_mul_of_nonneg_right cc (sq_nonneg r)).trans_eq (by ring))
  have coeff : (1/3 : ℝ) ≤ 8*(exp 1/(4*π))^2 := by
    have pi_upper : π ≤ 16/5 := by linarith [pi_lt_d2]
    have e_lower : (8:ℝ)/3 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have p2 := pow_le_pow_left₀ pi_pos.le pi_upper 2
    have e2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8/3) e_lower 2
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  calc
    _ ≤ (1/3)*r^3*(log r)^2 := quartic_log_cube_bound rp hB hcap'
    _ ≤ (8*(exp 1/(4*π))^2)*r^3*(log r)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right coeff (by positivity)) (sq_nonneg _)
    _ = _ := by simp only [mul_pow, Real.sq_sqrt rp.le]; ring

end OMA.Louboutin

namespace OMA.Louboutin
open NumberField Real Module NumberField.InfinitePlace
open scoped NumberField

theorem quadratic_sqrt_discr_cap (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] {A : ℝ} (ha : 0 ≤ A)
    (cap : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ A) : sqrt |(discr K : ℝ)| ≤ A := by
  have tower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F K] at tower
  have dvd : (discr F).natAbs ^ 2 ∣ (discr K).natAbs := by
    rw [tower]; exact dvd_mul_left _ _
  have h : |(discr F : ℝ)| ^ 2 ≤ |(discr K : ℝ)| := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using
      (show (((discr F).natAbs : ℝ)^2) ≤ ((discr K).natAbs : ℝ) by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) dvd)
  have fp : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have kc := (div_le_iff₀ fp).mp cap
  have fc : |(discr F : ℝ)| ≤ A := le_of_mul_le_mul_right (by simpa only [← sq] using h.trans kc) fp
  exact (Real.sqrt_le_iff).mpr ⟨ha, (kc.trans (mul_le_mul_of_nonneg_left fc ha)).trans_eq (sq A).symm⟩

end OMA.Louboutin

namespace OMA.Louboutin
open NumberField Real Module NumberField.InfinitePlace
open scoped NumberField nonZeroDivisors

/-- Sawin's relative class-number inequality for a degree-four CM extension.
The Minkowski argument in fact applies to every totally complex quadratic
extension of a quadratic base field. -/
theorem quartic_cm_class_number_bound (F K : Type*) [Field F] [NumberField F]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] (hd : finrank ℚ F = 2)
    (lam : ℝ) (hl : 1 < lam)
    (hdisc : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam ^ finrank ℚ F) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8 * lam^2 * (sqrt lam * log lam * (exp 1 / (4*π))) ^ finrank ℚ F) := by
  have hk : finrank ℚ K = 4 := by
    rw [← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K, hd]
  have places := IsTotallyComplex.finrank K
  have hc : nrComplexPlaces K = 2 := by omega
  let B := 3/(2*π^2) * sqrt |(discr K : ℝ)|
  have mink : (4/π)^nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K : ℝ)^(finrank ℚ K) *
        sqrt |(discr K : ℝ)|) = B := by
    rw [hk,hc]; norm_num [Nat.factorial,B]; ring
  have h := minkowski_hyperbola_class_bound K
  change (classNumber K : ℝ) ≤ _ * (1+log _)^(finrank ℚ K-1) at h
  rw [mink,hk] at h
  obtain ⟨J,_,hj⟩ := exists_ideal_in_class_of_norm_le (K := K) (1 : ClassGroup (𝓞 K))
  rw [mink] at hj
  have b1 : 1 ≤ B := (show (1 : ℝ) ≤ (J.val.absNorm : ℝ) by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J).trans hj
  rw [hd] at hdisc ⊢
  have cap := quadratic_sqrt_discr_cap F K (A := lam^2) (sq_nonneg _) hdisc
  have bc : B ≤ (3/(2*π^2))*lam^2 := mul_le_mul_of_nonneg_left cap (by positivity)
  have u := h.trans (quartic_minkowski_scalar hl b1 bc)
  have hf : (1 : ℝ) ≤ classNumber F := by exact_mod_cast classNumber_pos F
  exact u.trans (le_mul_of_one_le_left (by positivity) hf)

end OMA.Louboutin

/- Uniform absorption of the logarithmic factor in the class-number count. -/

namespace OMA.SawinLarge
open Filter Real
open scoped Topology

theorem scalar_at_cutoff (d : ℕ) {A c r B : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hcut : (let k := 2*d-1
      let C : ℝ := |log A| + d + 4
      max (exp 1) ((A*C^k * ((2:ℝ)^k * k.factorial) / (8*c^d))^2)) ≤ r) (hB : 1 ≤ B) (cap : B ≤ A*r^(d+3)) :
    B*(1+log B)^(2*d-1) ≤ 8*r^4*(r*c)^d := by
  let k := 2*d-1
  let C : ℝ := |log A| + d + 4
  have hC : 0 < C := by dsimp [C]; positivity
  let M : ℝ := A*C^k * ((2 : ℝ)^k * k.factorial) / (8*c^d)
  change max (exp 1) (M^2) ≤ r at hcut
  have hr := (exp_pos 1).trans_le ((le_max_left _ _).trans hcut)
  have hl : 1 ≤ log r := (le_log_iff_exp_le hr).mpr ((le_max_left _ _).trans hcut)
  have hm : M ≤ sqrt r := le_sqrt_of_sq_le ((le_max_right _ _).trans hcut)
  have bp : 0 < B := zero_lt_one.trans_le hB
  have lb := log_le_log bp cap
  rw [log_mul hA.ne' (pow_ne_zero _ hr.ne'), log_pow] at lb
  have log_est : 1+log B ≤ C*log r := by
    dsimp only [C]
    push_cast at lb
    nlinarith [le_abs_self (log A), mul_nonneg (abs_nonneg (log A)) (sub_nonneg.mpr hl)]
  have hn : 0 ≤ 1+log B := by linarith [log_nonneg hB]
  have ls : 0 ≤ log r := by linarith
  have hser := Real.pow_div_factorial_le_exp (log r / 2) (by positivity) k
  rw [Real.exp_half,Real.exp_log hr,div_pow] at hser
  have hlogpow : (log r)^k ≤ ((2:ℝ)^k * k.factorial) * sqrt r := by
    have fpos : (0 : ℝ) < k.factorial := by positivity
    rw [div_div,div_le_iff₀ (mul_pos (pow_pos (by norm_num) _) fpos)] at hser
    linarith
  have hden : 0 < 8*c^d := by positivity
  have aux : A*C^k * ((2 : ℝ)^k * k.factorial) ≤ sqrt r * (8*c^d) :=
    (div_le_iff₀ hden).mp hm
  have hcost : A*(C*log r)^k ≤ (8*c^d)*r := by
    rw [mul_pow]
    calc
      _ = (A*C^k)*((log r)^k) := by ring
      _ ≤ (A*C^k)*(((2:ℝ)^k*k.factorial)*sqrt r) :=
        mul_le_mul_of_nonneg_left hlogpow (by positivity)
      _ = (A*C^k*((2:ℝ)^k*k.factorial))*sqrt r := by ring
      _ ≤ (sqrt r * (8*c^d))*sqrt r := mul_le_mul_of_nonneg_right aux (sqrt_nonneg _)
      _ = _ := by linear_combination (8*c^d) * sq_sqrt hr.le
  calc
    _ ≤ (A*r^(d+3))*((C*log r)^k) :=
      mul_le_mul cap (pow_le_pow_left₀ hn log_est k) (pow_nonneg hn _) (by positivity)
    _ = r^(d+3)*(A*(C*log r)^k) := by ring
    _ ≤ r^(d+3)*((8*c^d)*r) := mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by rw [pow_add,mul_pow]; ring

end OMA.SawinLarge

/- An unconditional range of the Sawin relative class-number inequality. -/

namespace OMA.SawinLarge
open NumberField NumberField.InfinitePlace Module Real Filter
open scoped NumberField Topology

/-- This effective threshold works uniformly for every pair of fields of the given
degree whose base discriminant is at most the cube of the parameter. -/
theorem class_bound_at_cutoff (d : ℕ) (hdeg : 0 < d) (lam : ℝ) (hcut : (let A : ℝ := ((4/π)^d * (((2*d).factorial : ℝ)/(2*d : ℝ)^(2*d)))
      let c := exp 1/(4*π)
      let R := (let k := 2*d-1
      let C : ℝ := |log A| + d + 4
      max (exp 1) ((A*C^k * ((2:ℝ)^k * k.factorial) / (8*c^d))^2))
      max (exp 1) (R^2)) ≤ lam)
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (hd : finrank ℚ F = d) (hF : |(discr F : ℝ)| ≤ lam^3)
    (hK : |(discr K : ℝ)| / |(discr F : ℝ)| ≤ lam^d) :
    (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8 * lam^2 * (sqrt lam * log lam * (exp 1/(4*π)))^d) := by
  let c := exp 1/(4*π)
  let A : ℝ := ((4/π)^d * (((2*d).factorial : ℝ)/(2*d : ℝ)^(2*d)))
  have hA : 0 < A := by dsimp [A]; positivity
  let R : ℝ := (let k := 2*d-1
      let C : ℝ := |log A| + d + 4
      max (exp 1) ((A*C^k * ((2:ℝ)^k * k.factorial) / (8*c^d))^2))
  have hc : 0 < c := by dsimp [c]; positivity
  change max (exp 1) ((R)^2) ≤ lam at hcut
  have hpos := (exp_pos 1).trans_le ((le_max_left _ _).trans hcut)
  have hlog : 1 ≤ log lam := (le_log_iff_exp_le hpos).mpr ((le_max_left _ _).trans hcut)
  have hr : R ≤ sqrt lam :=
    le_sqrt_of_sq_le ((le_max_right _ _).trans hcut)
  have degree : finrank ℚ K = 2*d := by
    rw [← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K, hd, Nat.mul_comm]
  have places := IsTotallyComplex.finrank K
  have arch : nrComplexPlaces K = d := by omega
  let B := A * sqrt |(discr K : ℝ)|
  have mink : (4/π)^nrComplexPlaces K * (((finrank ℚ K).factorial : ℝ) /
      (finrank ℚ K : ℝ)^(finrank ℚ K) * sqrt |(discr K : ℝ)|) = B := by
    rw [degree,arch]
    simp [B,A,mul_assoc]
  have cnt := OMA.Louboutin.minkowski_hyperbola_class_bound K
  change (classNumber K : ℝ) ≤ _*(1+log _)^(finrank ℚ K-1) at cnt
  rw [mink,degree] at cnt
  obtain ⟨J,_,hj⟩ := exists_ideal_in_class_of_norm_le (K := K) (1 : ClassGroup (𝓞 K))
  rw [mink] at hj
  have b1 : 1 ≤ B := (show (1:ℝ) ≤ ((J.val.absNorm):ℝ) by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors J).trans hj
  have fp : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have cap : |(discr K : ℝ)| ≤ lam^(d+3) := by
    rw [pow_add]
    exact ((div_le_iff₀ fp).1 hK).trans (mul_le_mul_of_nonneg_left hF (pow_nonneg hpos.le d))
  have sc : sqrt |(discr K : ℝ)| ≤ (sqrt lam)^(d+3) := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt hpos.le]
    exact cap
  have bc : B ≤ A * (sqrt lam)^(d+3) :=
    mul_le_mul_of_nonneg_left sc hA.le
  have est := cnt.trans (scalar_at_cutoff d hA hc hr b1 bc)
  have sq4 : (sqrt lam)^4 = lam^2 := by
    rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt hpos.le]
  rw [sq4] at est
  have grow : sqrt lam * c ≤ sqrt lam * log lam * c := by
    gcongr; exact le_mul_of_one_le_right (sqrt_nonneg _) hlog
  have comp := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hc.le) grow d
  have cf : (1 : ℝ) ≤ classNumber F := by exact_mod_cast classNumber_pos F
  exact (est.trans (mul_le_mul_of_nonneg_left comp (by positivity))).trans
    (le_mul_of_one_le_left (by positivity) cf)


end OMA.SawinLarge

/- The smallest admissible parameter and effective discriminant bounds. -/

namespace OMA.SawinLarge
open NumberField Real Module
open scoped NumberField

theorem base_discr_le_ratio (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] :
    |(discr F : ℝ)| ≤ |(discr K : ℝ)| / |(discr F : ℝ)| := by
  have tower := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F K] at tower
  have factor : (discr F).natAbs^2 ∣ (discr K).natAbs := by rw [tower]; exact dvd_mul_left _ _
  have lower := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) factor
  apply (le_div_iff₀ (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))).mpr
  rw [← sq]
  simpa only [Nat.cast_natAbs,Int.cast_abs] using
    (show ((discr F).natAbs : ℝ)^2 ≤ ((discr K).natAbs : ℝ) by exact_mod_cast lower)

theorem root_spec {R lam : ℝ} {d : ℕ} (hd : 0 < d) (hR : (3/2:ℝ)^d ≤ R)
    (hl : 1 < lam) (hcap : R ≤ lam^d) :
    let x := R^((d:ℝ)⁻¹)
    1 < x ∧ x^d = R ∧ x ≤ lam := by
  have hr : 1 < R := lt_of_lt_of_le (one_lt_pow₀ (by norm_num) hd.ne') hR
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  let x := R^((d:ℝ)⁻¹)
  have hx : 1 < x := one_lt_rpow hr (inv_pos.mpr hp)
  have he : x^d = R := rpow_inv_natCast_pow (zero_lt_one.trans hr).le hd.ne'
  refine ⟨hx,he,?_⟩
  by_contra! H
  have := pow_lt_pow_left₀ H (zero_lt_one.trans hl).le hd.ne'
  linarith [he,hcap]

theorem monotone_bound {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) (d : ℕ) :
    8*x^2*(sqrt x * log x * (exp 1/(4*π)))^d ≤
      8*y^2*(sqrt y * log y * (exp 1/(4*π)))^d := by
  have xp : 0 < x := zero_lt_one.trans hx
  have lx := log_nonneg hx.le
  have ly := log_nonneg (hx.le.trans hxy)
  gcongr

/-- A bounded parameter implies a bounded absolute discriminant in the quadratic tower. -/
theorem discr_bound_of_scale {D B x T : ℝ} (hB : 0 < B) (hx : 0 ≤ x) (hT : x ≤ T)
    (d : ℕ) (base : B ≤ x^d) (ratio : D / B ≤ x^d) : D ≤ T^(2*d) := by
  calc
    D ≤ x^d*B := (div_le_iff₀ hB).mp ratio
    _ ≤ x^d*x^d := mul_le_mul_of_nonneg_left base (pow_nonneg hx _)
    _ = x^(2*d) := by rw [two_mul,pow_add]
    _ ≤ T^(2*d) := pow_le_pow_left₀ hx hT _


end OMA.SawinLarge

namespace OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R3
open OMA.Louboutin OMA.SawinLarge NumberField NumberField.InfinitePlace Module Real
open scoped NumberField

/-- Check the endpoint for the finite list of sextic CM fields below the
explicit absolute discriminant bound. -/
def H1 : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d := finrank ℚ F
    let x := (|(discr K : ℝ)| / |(discr F : ℝ)|)^((d : ℝ)⁻¹)
    d = 3 → |(discr K : ℝ)| ≤ (let A : ℝ := ((4/π)^d * (((2*d).factorial : ℝ)/(2*d : ℝ)^(2*d)))
      let c := exp 1/(4*π)
      let R := (let k := 2*d-1
      let C : ℝ := |log A| + d + 4
      max (exp 1) ((A*C^k * ((2:ℝ)^k * k.factorial) / (8*c^d))^2))
      max (exp 1) (R^2))^(2*d) →
      (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
        (8*x^2*(sqrt x * log x * (exp 1/(4*π)))^d)

/-- In degree at least four the remaining analytic input is confined to
small parameters or to real discriminants larger than the cube of the endpoint. -/
def H2 : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra F K] [Algebra.IsQuadraticExtension F K],
    let d := finrank ℚ F
    let x := (|(discr K : ℝ)| / |(discr F : ℝ)|)^((d : ℝ)⁻¹)
    4 ≤ d → (x < (let A : ℝ := ((4/π)^d * (((2*d).factorial : ℝ)/(2*d : ℝ)^(2*d)))
      let c := exp 1/(4*π)
      let R := (let k := 2*d-1
      let C : ℝ := |log A| + d + 4
      max (exp 1) ((A*C^k * ((2:ℝ)^k * k.factorial) / (8*c^d))^2))
      max (exp 1) (R^2)) ∨ x^3 < |(discr F : ℝ)|) →
      let R := maximalRealSubfield K
      let e := finrank ℚ R
      dedekindZeta_residue K ≤ dedekindZeta_residue R *
        (2*(exp 1 * log (|(discr K : ℝ)| / |(discr R : ℝ)|) / (2*(e : ℝ)))^e)

theorem main : H1 → H2 → OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1.H3 := by
  intro tab high F K _ _ _ _ _ _ _ _ _ _ lam hl hdisc
  let d := finrank ℚ F
  have hd : 0 < d := finrank_pos
  have small : finrank ℚ F ≤ 2 → (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8*lam^2*(sqrt lam*log lam*(exp 1/(4*π)))^(finrank ℚ F)) := by
    intro low
    by_cases h2 : finrank ℚ F = 2
    · exact quartic_cm_class_number_bound F K h2 lam hl hdisc
    have h1 : finrank ℚ F = 1 := by change 0 < finrank ℚ F at hd; omega
    let _ := IsCMField.ofCMExtension F K
    have dim := (CMExtension.equivMaximalRealSubfield F K).toRatAlgEquiv.toLinearEquiv.finrank_eq
    have hk : finrank ℚ K = 2 := by
      rw [← finrank_mul_finrank ℚ F K, Algebra.IsQuadraticExtension.finrank_eq_two F K,h1,one_mul]
    have places := IsTotallyComplex.finrank K
    have hc : nrComplexPlaces K = 1 := by omega
    have h := minkowski_hyperbola_class_bound K
    simp only [hk,hc] at h
    norm_num [Nat.factorial] at h
    have cl : (classNumber K : ℝ) ≤ (2/π*sqrt |(discr K:ℝ)|)*
        (1+log (2/π*sqrt |(discr K:ℝ)|)) := by
      convert h using 1
      ring_nf
    have rr := quadratic_residue_bound_of_classNumber K hk cl
    apply class_number_bound_of_cm_residue F K lam hl hdisc
    obtain ⟨disc,res⟩ := degree_one_invariants (maximalRealSubfield K) (dim ▸ h1)
    dsimp only
    rw [← dim,h1,res,disc]
    have cancel (x : ℝ) : 2*(x/2) = x := by ring
    simpa [cancel] using rr
  let T : ℝ := (let A : ℝ := ((4/π)^d * (((2*d).factorial : ℝ)/(2*d : ℝ)^(2*d)))
      let c := exp 1/(4*π)
      let R := (let k := 2*d-1
      let C : ℝ := |log A| + d + 4
      max (exp 1) ((A*C^k * ((2:ℝ)^k * k.factorial) / (8*c^d))^2))
      max (exp 1) (R^2))
  by_cases low : d ≤ 2
  · exact small low
  let x := (|(discr K : ℝ)| / |(discr F : ℝ)|)^((d : ℝ)⁻¹)
  have ratio0 := quadratic_discriminant_ratio F K (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  obtain ⟨hx,he,hxl⟩ := root_spec hd ratio0 hl hdisc
  change 1 < x at hx
  change x^d = _ at he
  have base := (base_discr_le_ratio F K).trans_eq he.symm
  have atx : (classNumber K : ℝ) ≤ (classNumber F : ℝ) *
      (8*x^2*(sqrt x*log x*(exp 1/(4*π)))^d) := by
    by_cases ht : T ≤ x
    · by_cases hf : |(discr F : ℝ)| ≤ x^3
      · exact class_bound_at_cutoff d hd x ht F K rfl hf he.ge
      · have four : 4 ≤ d := by
          by_contra! h
          exact hf (base.trans (pow_le_pow_right₀ hx.le (by omega)))
        exact class_number_bound_of_cm_residue F K x hx he.ge
          (high F K four (Or.inr (lt_of_not_ge hf)))
    · by_cases three : d = 3
      · apply tab F K three
        exact discr_bound_of_scale (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F)))
          (zero_lt_one.trans hx).le (le_of_not_ge ht) d base he.ge
      · exact class_number_bound_of_cm_residue F K x hx he.ge
          (high F K (by omega) (Or.inl (lt_of_not_ge ht)))
  exact atx.trans (mul_le_mul_of_nonneg_left (monotone_bound hx hxl d) (by positivity))

end OMA.R_Erdos90_erdos_90_variants_sawin_explicit_R1_H3_R1_H3_R3
