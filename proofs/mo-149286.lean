import OMAStatements.S_mo_149286
import Mathlib

/-!
Four sufficiently close unit vectors in three-space cannot have all six angles rational
multiples of pi if every triple satisfies strict spherical triangle inequalities.
A pyramid with sufficiently many base vertices forces such a cluster of directions
with strict triangle inequalities at the apex of every realization of its face order.
-/

namespace OMA.Mo149286

open scoped BigOperators Nat
open Finset Polynomial

private noncomputable def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

private lemma primitive_root {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn

private lemma conjugate_sum {ι : Type*} (s : Finset ι) (c : ι → ℚ) (e : ι → ℕ)
    {n k : ℕ} (hn : n ≠ 0) (hk : k.Coprime n)
    (h : ∑ i ∈ s, (c i : ℂ) * root n ^ e i = 0) :
    ∑ i ∈ s, (c i : ℂ) * (root n ^ k) ^ e i = 0 := by
  let : NeZero (n : ℚ) := ⟨by exact_mod_cast hn⟩
  let f : ℚ[X] := ∑ i ∈ s, C (c i) * X ^ e i
  have hf : aeval (root n) f = 0 := by simpa [f] using h
  have hd := minpoly.dvd ℚ (root n) hf
  rw [← (primitive_root hn).minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn))] at hd
  have hz : aeval (root n ^ k) (cyclotomic n ℚ) = 0 := by
    rw [((primitive_root hn).pow_of_coprime _ hk).minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn))]
    exact minpoly.aeval _ _
  obtain ⟨g, hg⟩ := hd
  have : aeval (root n ^ k) f = 0 := by rw [hg, map_mul, hz, zero_mul]
  simpa [f] using this

private lemma root_pow_mul {m p : ℕ} (hm : m ≠ 0) (hp : p ≠ 0) :
    root (m * p) ^ p = root m := by
  rw [root, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma root_char {m p : ℕ} [NeZero p] (hm : m ≠ 0) (j r : ℕ) :
    ZMod.stdAddChar ((j : ZMod p) * (r : ZMod p)) =
      root (m * p) ^ (j * m * r) := by
  rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe, root, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma bad_conjugate {m p : ℕ} (hp : p.Prime) {j : ℕ}
    (h : ¬ (1 + j * m).Coprime (m * p)) :
    (1 : ZMod p) + (j : ZMod p) * (m : ZMod p) = 0 := by
  obtain ⟨q, hq, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hqm : ¬ q ∣ m := by
    intro h'
    have hd := Nat.dvd_sub ha (dvd_mul_of_dvd_right h' j)
    simp [hq.not_dvd_one] at hd
  have he := (Nat.dvd_prime hp).mp ((hq.dvd_mul.mp hb).resolve_left hqm)
  rcases he with he | rfl
  · exact (hq.ne_one he).elim
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using
    (ZMod.natCast_eq_zero_iff (1 + j * m) q).2 ha

-- Group the terms by their exponents modulo p. Galois conjugation gives
-- vanishing Fourier coefficients of the resulting function on ZMod p.
private lemma equal_residue {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℚ)
    (e : ι → ℕ) {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hbad : p ∣ m ∨ s.card < p) (h : ∑ i ∈ s, (c i : ℂ) * root (m * p) ^ e i = 0)
    (hmin : ∀ t ⊆ s, t.Nonempty →
      (∑ i ∈ t, (c i : ℂ) * root (m * p) ^ e i = 0) → t = s)
    {a : ι} (ha : a ∈ s) (he : e a = 0) : ∀ i ∈ s, p ∣ e i := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let C : ι → ℂ := fun i => (c i : ℂ) * root (m * p) ^ e i
  let F : ZMod p → ℂ := fun k => ∑ i ∈ s.filter (fun i => (e i : ZMod p) = k), C i
  let G : ZMod p → ℂ := ZMod.dft F
  have hG (j : ZMod p) : G (-j) =
      ∑ i ∈ s, (c i : ℂ) * (root (m * p) ^ (1 + j.val * m)) ^ e i := by
    simp only [G, ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul, F, mul_sum]
    calc
      _ = ∑ x : ZMod p, ∑ i ∈ s.filter (fun i => (e i : ZMod p) = x),
              ZMod.stdAddChar ((e i : ZMod p) * j) * C i := by
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = _ := ?_
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (e i : ZMod p))]
    apply Finset.sum_congr rfl
    intro i hi
    conv_lhs => rw [mul_comm, ← ZMod.natCast_zmod_val j, root_char hm]
    simp only [C, pow_add]
    ring
  have hG' (j : ZMod p) (hj : 1 + j * (m : ZMod p) ≠ 0) : G (-j) = 0 := by
    rw [hG]
    apply conjugate_sum s c e (mul_ne_zero hm hp.ne_zero) _ h
    by_contra hh
    exact hj (by simpa using bad_conjugate hp hh)
  have hz : G = 0 := by
    ext k
    change G k = 0
    by_contra hk
    have hb (j : ZMod p) (hj : G j ≠ 0) : 1 + (-j) * (m : ZMod p) = 0 := by
      by_contra h'
      exact hj (by simpa using hG' (-j) h')
    have hmn : (m : ZMod p) ≠ 0 := by intro hh; simpa [hh] using hb k hk
    have huniq : ∀ j : ZMod p, j ≠ k → G j = 0 := by
      intro j hj
      by_contra hj'
      apply hj
      apply mul_right_cancel₀ hmn
      linear_combination -(hb j hj') + hb k hk
    have hpc : s.card < p := hbad.resolve_left (fun hm' => hmn ((ZMod.natCast_eq_zero_iff m p).2 hm'))
    obtain ⟨l, hl⟩ : ∃ l : ZMod p, l ∉ s.image (fun i => (e i : ZMod p)) := by
      by_contra! hh
      have heq : s.image (fun i => (e i : ZMod p)) = univ := eq_univ_of_forall hh
      have hle := card_image_le (s := s) (f := fun i => (e i : ZMod p))
      rw [heq, card_univ, ZMod.card] at hle
      omega
    have hFl : F l = 0 := by
      apply sum_eq_zero
      intro i hi
      exact (hl (mem_image.mpr ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩)).elim
    have hd := congrFun (ZMod.dft_dft F) (-l)
    change ZMod.dft G (-l) = _ at hd
    simp only [neg_neg, hFl, smul_zero, ZMod.dft_apply] at hd
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [huniq j hj]) (by simp)] at hd
    exact hk ((smul_eq_zero.mp hd).resolve_left (by
      intro hz; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
        have hh := AddChar.map_add_eq_mul ZMod.stdAddChar (- (k * -l)) (k * -l)
        rw [neg_add_cancel, AddChar.map_zero_eq_one, hz, zero_mul] at hh
        exact hh)))
  have hF : F = 0 := (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] _).injective (by simpa [G] using hz)
  have hfilter := hmin (s.filter (fun i => (e i : ZMod p) = 0)) (filter_subset _ _)
    ⟨a, mem_filter.mpr ⟨ha, by simp [he]⟩⟩ (congrFun hF 0)
  intro i hi
  have hi' : i ∈ s.filter (fun i => (e i : ZMod p) = 0) := by rwa [hfilter]
  exact (ZMod.natCast_eq_zero_iff (e i) p).mp (mem_filter.mp hi').2

/-- A minimal relation whose powers lie in a sufficiently short arc has one exponent. -/
private lemma small_nat_relation {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℚ)
    (n : ℕ) (hn : n ≠ 0) (e : ι → ℕ) (h : ∑ i ∈ s, (c i : ℂ) * root n ^ e i = 0)
    (hmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, (c i : ℂ) * root n ^ e i = 0) → t = s)
    (hsmall : ∀ i ∈ s, e i * s.card.factorial < n)
    {a : ι} (ha : a ∈ s) (he : e a = 0) : ∀ i ∈ s, e i = 0 := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hbad : ∃ p, p.Prime ∧ p ∣ n ∧ (p * p ∣ n ∨ s.card < p)
    · obtain ⟨p, hp, ⟨m, rfl⟩, hbad⟩ := hbad
      rw [mul_comm p m] at hn h hmin hsmall
      have hm : m ≠ 0 := fun hm => hn (by simp [hm])
      have hb : p ∣ m ∨ s.card < p := hbad.imp_left (fun h => (Nat.dvd_of_mul_dvd_mul_left hp.pos h))
      have hd := equal_residue s c e hm hp hb h hmin ha he
      let e' := fun i => e i / p
      have hrepr (i) (hi : i ∈ s) : e i = p * e' i := (Nat.mul_div_cancel' (hd i hi)).symm
      have hterm (i) (hi : i ∈ s) : root (m * p) ^ e i = root m ^ e' i := by
        rw [hrepr i hi, pow_mul, root_pow_mul hm hp.ne_zero]
      have hsum (t : Finset ι) (ht : t ⊆ s) :
          (∑ i ∈ t, (c i : ℂ) * root (m * p) ^ e i) =
            ∑ i ∈ t, (c i : ℂ) * root m ^ e' i :=
        sum_congr rfl fun i hi => by rw [hterm i (ht hi)]
      have hlt : m < p * m := by nlinarith [hp.one_lt, Nat.pos_of_ne_zero hm]
      have hsmall' (i) (hi : i ∈ s) : e' i * s.card.factorial < m := by
        have hs := hsmall i hi
        rw [hrepr i hi, mul_assoc, mul_comm m p] at hs
        exact Nat.lt_of_mul_lt_mul_left hs
      have hz := ih m hlt hm e' ((hsum s Subset.rfl).symm.trans h)
        (fun t ht htne hz => hmin t ht htne ((hsum t ht).trans hz)) hsmall'
        (by simp [e', he])
      intro i hi
      rw [hrepr i hi, hz i hi, mul_zero]
    · push Not at hbad
      have hsf : Squarefree n := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd =>
        (hbad p hp (dvd_of_mul_right_dvd hd)).1 hd
      have hnf : n ∣ s.card.factorial := by
        rw [← Nat.prod_primeFactors_of_squarefree hsf,
          Nat.prod_primeFactors_dvd_iff (Nat.factorial_ne_zero _)]
        intro p hp
        obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hp', hp'.dvd_factorial.mpr (hbad p hp' hpn).2,
          Nat.factorial_ne_zero _⟩
      intro i hi
      have hle := Nat.le_of_dvd (Nat.factorial_pos _) hnf
      by_contra hnz
      have hmul := Nat.mul_le_mul_right s.card.factorial (Nat.pos_of_ne_zero hnz)
      change 1 * s.card.factorial ≤ _ at hmul
      rw [one_mul] at hmul
      exact (not_lt_of_ge (hle.trans hmul)) (hsmall i hi)

private noncomputable def expRat (q : ℚ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))

private lemma expRat_add (a b : ℚ) : expRat (a + b) = expRat a * expRat b := by
  simp [expRat, mul_add, Complex.exp_add]

private lemma expRat_div {n : ℕ} (e : ℕ) : expRat ((e : ℚ) / n) = root n ^ e := by
  rw [root, ← Complex.exp_nat_mul, expRat]
  push_cast
  congr 1
  ring

private lemma no_small_relation (s : Finset ℚ) (c : ℚ → ℚ) (hs : s.Nonempty)
    (hc : ∀ x ∈ s, c x ≠ 0)
    (hwidth : ∀ x ∈ s, ∀ y ∈ s, (x - y) * s.card.factorial < 1)
    (h : ∑ x ∈ s, (c x : ℂ) * expRat x = 0) : False := by
  classical
  let T := s.powerset.filter fun t => t.Nonempty ∧ ∑ x ∈ t, (c x : ℂ) * expRat x = 0
  obtain ⟨t, ht, htmin⟩ := exists_min_image T Finset.card (by
    exact ⟨s, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hs, h⟩⟩)
  obtain ⟨hts, htne, htz⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp hts
  let a := t.min' htne
  have ha : a ∈ t := t.min'_mem _
  let n := ∏ x ∈ t, (x - a).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => Rat.den_nz _
  let e (x : ℚ) : ℕ := (x - a).num.toNat * (n / (x - a).den)
  have he (x) (hx : x ∈ t) : (e x : ℚ) / n = x - a := by
    have hxa : 0 ≤ x - a := sub_nonneg.mpr (t.min'_le x hx)
    have hd : (x - a).den ∣ n := dvd_prod_of_mem _ hx
    have hn' : (((x - a).den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_nz (x - a))
    have hdiv : ((n / (x - a).den : ℕ) : ℚ) = (n : ℚ) / (x - a).den := by
      apply (eq_div_iff hn').mpr
      exact_mod_cast Nat.div_mul_cancel hd
    dsimp [e]
    have hnum : ((x - a).num.toNat : ℚ) = (x - a).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hxa)
    rw [Nat.cast_mul, hnum, hdiv]
    calc
      _ = ((x-a).num : ℚ) / (x-a).den := by field_simp
      _ = x - a := Rat.num_div_den _
  have hea : e a = 0 := by simp [e]
  have hterm (x) (hx : x ∈ t) : expRat x = expRat a * root n ^ e x := by
    rw [← expRat_div, he x hx, ← expRat_add]
    congr 1
    ring
  have hsum (u : Finset ℚ) (hu : u ⊆ t) : (∑ x ∈ u, (c x : ℂ) * expRat x) =
      expRat a * ∑ x ∈ u, (c x : ℂ) * root n ^ e x := by
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [hterm x (hu hx)]; ring
  have htz' : ∑ x ∈ t, (c x : ℂ) * root n ^ e x = 0 := by
    rw [hsum t Subset.rfl] at htz
    exact (mul_eq_zero.mp htz).resolve_left (Complex.exp_ne_zero _)
  have hmin (u : Finset ℚ) (hu : u ⊆ t) (hune : u.Nonempty)
      (huz : ∑ x ∈ u, (c x : ℂ) * root n ^ e x = 0) : u = t := by
    apply eq_of_subset_of_card_le hu
    apply htmin
    exact mem_filter.mpr ⟨mem_powerset.mpr (hu.trans hts), hune, by rw [hsum u hu, huz, mul_zero]⟩
  have hsmall (x : ℚ) (hx : x ∈ t) : e x * t.card.factorial < n := by
    have h₁ := hwidth x (hts hx) a (hts ha)
    have h₂ : (t.card.factorial : ℚ) ≤ s.card.factorial := by
      exact_mod_cast Nat.factorial_le (card_le_card hts)
    have h₃ := (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (t.min'_le x hx))).trans_lt h₁
    rw [← he x hx, div_mul_eq_mul_div, div_lt_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)] at h₃
    exact_mod_cast (by simpa using h₃ : (e x : ℚ) * t.card.factorial < n)
  have hzero := small_nat_relation t c n hn e htz' hmin hsmall ha hea
  have hta : t = {a} := eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx => by
    have hh := he x hx
    rw [hzero x hx, Nat.cast_zero, zero_div] at hh
    exact sub_eq_zero.mp hh.symm⟩
  rw [hta, sum_singleton, hea, pow_zero, mul_one] at htz'
  exact hc a (hts ha) (by exact_mod_cast htz')

open AddMonoidAlgebra

private abbrev ExpPoly := AddMonoidAlgebra ℚ ℚ

private noncomputable def Mon (d : ℚ) : ExpPoly := AddMonoidAlgebra.single d 1

private noncomputable def Cos (d : ℚ) : ExpPoly := Mon d + Mon (-d)

private def Leading (f : ExpPoly) (d c : ℚ) : Prop :=
  f.coeff d = c ∧ ∀ x, d < x → f.coeff x = 0

private lemma Leading.widen {f : ExpPoly} {d c d' : ℚ} (h : Leading f d c) (hd : d < d') :
    Leading f d' 0 := ⟨h.2 _ hd, fun x hx => h.2 x (hd.trans hx)⟩

private lemma Leading.add {f g : ExpPoly} {d c e : ℚ} (hf : Leading f d c)
    (hg : Leading g d e) : Leading (f + g) d (c + e) := by
  constructor
  · simp [hf.1, hg.1]
  · intro x hx
    simp [hf.2 x hx, hg.2 x hx]

private lemma Leading.sub {f g : ExpPoly} {d c e : ℚ} (hf : Leading f d c)
    (hg : Leading g d e) : Leading (f - g) d (c - e) := by
  constructor
  · simp [hf.1, hg.1]
  · intro x hx
    simp [hf.2 x hx, hg.2 x hx]

private lemma Leading.mul {f g : ExpPoly} {d e c b : ℚ} (hf : Leading f d c)
    (hg : Leading g e b) : Leading (f * g) (d + e) (c * b) := by
  have hle (i : ℚ) (hi : i ∈ f.coeff.support) : i ≤ d := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hi) (hf.2 _ h)
  constructor
  · rw [coeff_mul_apply_left, Finsupp.sum, sum_eq_single d]
    · rw [hf.1, show -d + (d + e) = e by ring, hg.1]
    · intro i hi hine
      rw [hg.2 _ (by have := (hle i hi).lt_of_ne hine; linarith), mul_zero]
    · intro hd
      simp [Finsupp.notMem_support_iff.mp hd]
  · intro x hx
    rw [coeff_mul_apply_left, Finsupp.sum]
    apply sum_eq_zero
    intro i hi
    rw [hg.2 _ (by have := hle i hi; linarith), mul_zero]

private lemma leading_mon (d : ℚ) : Leading (Mon d) d 1 := by
  constructor
  · simp [Mon, coeff_single]
  · intro x hx
    simp [Mon, coeff_single, hx.ne']

private lemma leading_cos {d : ℚ} (hd : 0 < d) : Leading (Cos d) d 1 := by
  simpa [Cos] using (leading_mon d).add ((leading_mon (-d)).widen (by linarith : -d < d))

private lemma leading_const (n : ℕ) : Leading (n : ExpPoly) 0 (n : ℚ) := by
  induction n with
  | zero => simp [Leading]
  | succ n ih =>
    have h := ih.add (leading_mon 0)
    simpa [Mon, ← AddMonoidAlgebra.one_def, Nat.cast_succ] using h

private def triangle (a b c : ℚ) : Prop := a < b + c ∧ b < a + c ∧ c < a + b

private def detFormula {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  16 - 4 * (a*a+b*b+c*c+d*d+e*e+f*f) + 4 * (a*c*f+a*d*e+b*c*e+b*d*f)
  + (a*b-c*d)*(a*b-c*d) + (e*f)*(e*f) - 2 * (e*f*(a*b+c*d))

private lemma det_formula {R : Type*} [CommRing R] (a b c d e f : R) :
    (!![2,a,c,e; a,2,f,d; c,f,2,b; e,d,b,2] : Matrix (Fin 4) (Fin 4) R).det =
      detFormula a b c d e f := by
  simp [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_succ, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove, detFormula]
  ring

-- The opposite edge pairs give the largest candidate degrees. When the two
-- largest pair sums coincide, the leading terms in their difference cancel.
private lemma det_polynomial_ordered (a b c d e f : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h₁ : triangle a c f) (h₂ : triangle a d e) (h₃ : triangle b c e) (h₄ : triangle b d f)
    (hab : c+d ≤ a+b) (hcd : e+f ≤ c+d) :
    detFormula (Cos a) (Cos b) (Cos c) (Cos d) (Cos e) (Cos f) ≠ 0 := by
  obtain ⟨h₁a, h₁b, h₁c⟩ := h₁
  obtain ⟨h₂a, h₂b, h₂c⟩ := h₂
  obtain ⟨h₃a, h₃b, h₃c⟩ := h₃
  obtain ⟨h₄a, h₄b, h₄c⟩ := h₄
  let A := Cos a * Cos b
  let B := Cos c * Cos d
  let C := Cos e * Cos f
  have hA : Leading A (a+b) 1 := by simpa [A] using (leading_cos ha).mul (leading_cos hb)
  have hB : Leading B (c+d) 1 := by simpa [B] using (leading_cos hc).mul (leading_cos hd)
  have hC : Leading C (e+f) 1 := by simpa [C] using (leading_cos he).mul (leading_cos hf)
  have hlow (x : ℚ) (hx : a+b+(e+f) ≤ x) :
      Leading (16 - 4 * (Cos a*Cos a+Cos b*Cos b+Cos c*Cos c+Cos d*Cos d+Cos e*Cos e+Cos f*Cos f)
        + 4 * (Cos a*Cos c*Cos f+Cos a*Cos d*Cos e+Cos b*Cos c*Cos e+Cos b*Cos d*Cos f)) x 0 := by
    have H (y) (hy : 0 < y) (hh : y+y < x) : Leading (Cos y * Cos y) x 0 :=
      ((leading_cos hy).mul (leading_cos hy)).widen hh
    have HH (y z w) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hh : y+z+w < x) :
        Leading (Cos y * Cos z * Cos w) x 0 :=
      (((leading_cos hy).mul (leading_cos hz)).mul (leading_cos hw)).widen hh
    have hsq := (((((H a ha (by linarith)).add (H b hb (by linarith))).add
      (H c hc (by linarith))).add (H d hd (by linarith))).add (H e he (by linarith))).add
      (H f hf (by linarith))
    have htri := (((HH a c f ha hc hf (by linarith)).add (HH a d e ha hd he (by linarith))).add
      (HH b c e hb hc he (by linarith))).add (HH b d f hb hd hf (by linarith))
    have hx0 : 0 < x := by linarith
    have hsq' := (leading_const 4).mul hsq
    have htri' := (leading_const 4).mul htri
    simp only [zero_add, add_zero, mul_zero] at hsq' htri'
    simpa using (((leading_const 16).widen hx0).sub hsq').add htri'
  have hform : detFormula (Cos a) (Cos b) (Cos c) (Cos d) (Cos e) (Cos f) =
      16 - 4 * (Cos a*Cos a+Cos b*Cos b+Cos c*Cos c+Cos d*Cos d+Cos e*Cos e+Cos f*Cos f)
        + 4 * (Cos a*Cos c*Cos f+Cos a*Cos d*Cos e+Cos b*Cos c*Cos e+Cos b*Cos d*Cos f)
        + (A-B)*(A-B) + C*C - 2*(C*(A+B)) := rfl
  rw [hform]
  by_cases hab' : c+d < a+b
  · let x := a+b+(a+b)
    have hAB : Leading (A - B) (a+b) 1 := by simpa using hA.sub (hB.widen hab')
    have hAB' : Leading (A + B) (a+b) 1 := by simpa using hA.add (hB.widen hab')
    have hL := (((hlow x (by dsimp [x]; linarith)).add (hAB.mul hAB)).add
      ((hC.mul hC).widen (by dsimp [x]; linarith))).sub
        (((leading_const 2).mul (hC.mul hAB')).widen (by dsimp [x]; linarith))
    norm_num at hL
    intro hz
    rw [hz] at hL
    norm_num [Leading] at hL
  · have hab' : c+d = a+b := le_antisymm hab (le_of_not_gt hab')
    let x := a+b+(e+f)
    have hdiff : A-B = Mon (a + -b) + Mon (-a + b) - (Mon (c + -d) + Mon (-c + d)) := by
      have hh : -a + -b = -c + -d := by linarith
      simp only [A, B, Cos, Mon, add_mul, mul_add, single_mul_single, mul_one, hab', hh]
      ring
    have hAB : Leading (A-B) (x/2) 0 := by
      rw [hdiff]
      have H (y : ℚ) (hy : y < x/2) := (leading_mon y).widen hy
      simpa using ((H (a + -b) (by dsimp [x]; linarith)).add
        (H (-a + b) (by dsimp [x]; linarith))).sub
          ((H (c + -d) (by dsimp [x]; linarith)).add (H (-c + d) (by dsimp [x]; linarith)))
    have hAB' : Leading (A+B) (a+b) 2 := by
      rw [hab'] at hB
      convert hA.add hB using 1
      norm_num
    have hsq : Leading ((A-B)*(A-B)) x 0 := by
      simpa [show x / 2 + x / 2 = x by ring] using hAB.mul hAB
    have hcross : Leading (2*(C*(A+B))) x 4 := by
      have H := (leading_const 2).mul (hC.mul hAB')
      norm_num [x, add_comm (e+f)] at H ⊢
      exact H
    by_cases hlt : e+f < a+b
    · have hL := (((hlow x le_rfl).add hsq).add
        ((hC.mul hC).widen (by dsimp [x]; linarith))).sub hcross
      intro hz
      rw [hz] at hL
      norm_num [Leading] at hL
    · have hEq : e+f = a+b := by linarith
      have hCC : Leading (C*C) x 1 := by
        simpa [x, ← hEq] using hC.mul hC
      have hL := (((hlow x le_rfl).add hsq).add hCC).sub hcross
      intro hz
      rw [hz] at hL
      norm_num [Leading] at hL

private lemma det_polynomial (a b c d e f : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (h₁ : triangle a c f) (h₂ : triangle a d e) (h₃ : triangle b c e) (h₄ : triangle b d f) :
    detFormula (Cos a) (Cos b) (Cos c) (Cos d) (Cos e) (Cos f) ≠ 0 := by
  have swap₁ : ∀ a b c d e f : ExpPoly, detFormula a b c d e f = detFormula c d a b e f := by
    intros; unfold detFormula; ring
  have swap₂ : ∀ a b c d e f : ExpPoly, detFormula a b c d e f = detFormula a b e f c d := by
    intros; unfold detFormula; ring
  rcases le_total (c+d) (a+b) with hab | hab <;> rcases le_total (e+f) (c+d) with hcd | hcd
  · exact det_polynomial_ordered a b c d e f ha hb hc hd he hf h₁ h₂ h₃ h₄ hab hcd
  · rcases le_total (e+f) (a+b) with h | h
    · rw [swap₂]
      exact det_polynomial_ordered a b e f c d ha hb he hf hc hd (by unfold triangle at *; grind)
        (by unfold triangle at *; grind) (by unfold triangle at *; grind) (by unfold triangle at *; grind) h hcd
    · rw [swap₂, swap₁]
      apply det_polynomial_ordered <;> first | assumption | (unfold triangle at *; grind)
  · rcases le_total (e+f) (a+b) with h | h
    · rw [swap₁]
      apply det_polynomial_ordered <;> first | assumption | (unfold triangle at *; grind)
    · rw [swap₁, swap₂]
      apply det_polynomial_ordered <;> first | assumption | (unfold triangle at *; grind)
  · rw [swap₁, swap₂, swap₁]
    apply det_polynomial_ordered <;> first | assumption | (unfold triangle at *; grind)

open scoped Pointwise

private def Bounded (f : ExpPoly) (n : ℕ) (r : ℚ) : Prop :=
  f.coeff.support.card ≤ n ∧ ∀ x ∈ f.coeff.support, |x| ≤ r

private lemma Bounded.add {f g : ExpPoly} {n m : ℕ} {r : ℚ}
    (hf : Bounded f n r) (hg : Bounded g m r) : Bounded (f + g) (n+m) r := by
  have hsub : (f+g).coeff.support ⊆ f.coeff.support ∪ g.coeff.support := Finsupp.support_add
  refine ⟨(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hf.1 hg.1)), ?_⟩
  intro x hx
  rcases mem_union.mp (hsub hx) with hx | hx
  · exact hf.2 x hx
  · exact hg.2 x hx

private lemma Bounded.mul {f g : ExpPoly} {n m : ℕ} {r s : ℚ}
    (hf : Bounded f n r) (hg : Bounded g m s) : Bounded (f * g) (n*m) (r+s) := by
  have hsub := support_coeff_mul_subset f g
  refine ⟨(card_le_card hsub).trans (card_add_le.trans (Nat.mul_le_mul hf.1 hg.1)), ?_⟩
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (hsub hx)
  exact (abs_add_le a b).trans (add_le_add (hf.2 a ha) (hg.2 b hb))

private lemma Bounded.neg {f : ExpPoly} {n : ℕ} {r : ℚ} (hf : Bounded f n r) :
    Bounded (-f) n r := by
  simpa [Bounded] using hf

private lemma bounded_sum {ι : Type*} (s : Finset ι) (f : ι → ExpPoly) (n : ℕ) (r : ℚ)
    (hf : ∀ i ∈ s, Bounded (f i) n r) : Bounded (∑ i ∈ s, f i) (s.card * n) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bounded]
  | @insert i t hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.add_mul, one_mul, add_comm _ n]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

private lemma bounded_mon (d r : ℚ) (hd : |d| ≤ r) : Bounded (Mon d) 1 r := by
  simpa [Bounded, Mon, coeff_single] using hd

private lemma bounded_cos (d r : ℚ) (hd : |d| ≤ r) : Bounded (Cos d) 2 r :=
  (bounded_mon d r hd).add (bounded_mon (-d) r (by simpa using hd))

-- Each of the 24 determinant terms has at most 2^4 monomials.
private lemma bounded_det (M : Matrix (Fin 4) (Fin 4) ExpPoly) (r : ℚ)
    (hM : ∀ i j, Bounded (M i j) 2 r) : Bounded M.det 384 (4*r) := by
  rw [Matrix.det_apply']
  have H (σ : Equiv.Perm (Fin 4)) : Bounded (∏ i, M (σ i) i) 16 (4*r) := by
    rw [Fin.prod_univ_four]
    convert (hM (σ 0) 0).mul ((hM (σ 1) 1).mul ((hM (σ 2) 2).mul (hM (σ 3) 3))) using 1
    · simp [mul_assoc]
    · ring
  have H' (σ : Equiv.Perm (Fin 4)) :
      Bounded ((↑(Equiv.Perm.sign σ) : ExpPoly) * ∏ i, M (σ i) i) 16 (4*r) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> push_cast <;>
      simp only [one_mul, neg_mul]
    · exact H σ
    · exact (H σ).neg
  convert bounded_sum univ _ 16 (4*r) (fun σ _ => H' σ) using 1
  norm_num [Fintype.card_perm]

private noncomputable def evalExp : ExpPoly →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Rat.castHom ℂ)
    { toFun := fun x => expRat x.toAdd
      map_one' := by simp [expRat]
      map_mul' := fun x y => expRat_add x.toAdd y.toAdd } (fun _ _ => Commute.all _ _)

private lemma evalExp_apply (f : ExpPoly) : evalExp f =
    ∑ d ∈ f.coeff.support, (f.coeff d : ℂ) * expRat d := rfl

private lemma evalExp_cos (q : ℚ) : evalExp (Cos q) =
    2 * (Real.cos (2 * Real.pi * (q : ℝ)) : ℂ) := by
  rw [Cos, map_add]
  simp only [Mon, evalExp, liftNCRingHom_single, map_one, one_mul]
  change expRat q + expRat (-q) = _
  rw [Complex.ofReal_cos]
  unfold Complex.cos expRat
  push_cast
  have h : (2 * (Real.pi : ℂ) * (q : ℂ)) * Complex.I = 2 * Real.pi * Complex.I * (q : ℂ) := by ring
  rw [h]
  ring_nf

private def radius : ℚ := 1 / (16 * ((384 : ℕ).factorial : ℚ))

private lemma radius_pos : 0 < radius := by unfold radius; positivity

private lemma radius_lt_half : radius < 1 / 2 := by
  have h : (1 : ℚ) ≤ ((384 : ℕ).factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos 384
  unfold radius
  rw [div_lt_iff₀ (by positivity)]
  linarith

private lemma evalExp_ne_zero {f : ExpPoly} (hf : f ≠ 0) (hb : Bounded f 384 (4 * radius)) :
    evalExp f ≠ 0 := by
  intro h
  apply no_small_relation f.coeff.support f.coeff
  · rw [Finset.nonempty_iff_ne_empty]
    exact fun hz => hf (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp hz))
  · exact fun _ => Finsupp.mem_support_iff.mp
  · intro x hx y hy
    have H : x - y ≤ 8 * radius := by
      have hx' := le_abs_self x
      have hy' := neg_le_abs y
      linarith [hb.2 x hx, hb.2 y hy]
    have hcard : (f.coeff.support.card.factorial : ℚ) ≤ ((384 : ℕ).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_le hb.1
    calc
      _ ≤ (8 * radius) * f.coeff.support.card.factorial := by gcongr
      _ ≤ (8 * radius) * ((384 : ℕ).factorial : ℚ) := mul_le_mul_of_nonneg_left hcard (by positivity [radius_pos])
      _ < 1 := by
        unfold radius
        have hn : (0 : ℚ) < ((384 : ℕ).factorial : ℚ) := by positivity
        generalize ((384 : ℕ).factorial : ℚ) = K at hn ⊢
        field_simp [hn.ne']
        nlinarith
  · simpa only [evalExp_apply] using h

open OMA.S_mo_149286 InnerProductGeometry
open scoped RealInnerProductSpace

private lemma no_cluster (u : Fin 4 → Space) (hu : ∀ i, ‖u i‖ = 1)
    (hrat : ∀ i j, i ≠ j → ∃ q : ℚ, angle (u i) (u j) = (q : ℝ) * Real.pi)
    (hpos : ∀ i j, i ≠ j → 0 < angle (u i) (u j))
    (hsmall : ∀ i j, i ≠ j → angle (u i) (u j) < 2 * Real.pi * (radius : ℝ))
    (htri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      angle (u i) (u k) < angle (u i) (u j) + angle (u j) (u k)) : False := by
  have hr (i j : Fin 4) : ∃ q : ℚ, angle (u i) (u j) = (2 * Real.pi) * (q : ℝ) := by
    by_cases h : i = j
    · subst j
      have hne : u i ≠ 0 := by
        intro hz
        simpa [hz] using hu i
      exact ⟨0, by simp [angle_self hne]⟩
    obtain ⟨q, hq⟩ := hrat i j h
    exact ⟨q / 2, by rw [hq]; push_cast; ring⟩
  choose q hq using hr
  have hp (i j) (h : i ≠ j) : 0 < q i j := by
    have H := hpos i j h
    rw [hq] at H
    exact_mod_cast pos_of_mul_pos_right H (by positivity : 0 ≤ 2 * Real.pi)
  have hs (i j) (h : i ≠ j) : |q i j| ≤ radius := by
    rw [abs_of_pos (hp i j h)]
    have H := hsmall i j h
    rw [hq] at H
    exact_mod_cast (lt_of_mul_lt_mul_left H (by positivity : 0 ≤ 2 * Real.pi)).le
  have hij (i j) : q i j = q j i := by
    have H := (hq i j).symm.trans ((angle_comm ..).trans (hq j i))
    exact_mod_cast mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) H
  have ht (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      q i k < q i j + q j k := by
    have H := htri i j k hij hjk hik
    simp only [hq, ← mul_add] at H
    exact_mod_cast (lt_of_mul_lt_mul_left H (by positivity : 0 ≤ 2 * Real.pi))
  have hTriangle (i j k : Fin 4) (hne : i ≠ j) (hne' : j ≠ k) (hne'' : i ≠ k) :
      triangle (q i j) (q i k) (q j k) := by
    refine ⟨?_, ht i j k hne hne' hne'', ?_⟩
    · rw [hij j k]
      exact ht i k j hne'' hne'.symm hne
    · rw [hij i j]
      exact ht j i k hne.symm hne'' hne'
  let a := Cos (q 0 1)
  let b := Cos (q 2 3)
  let c := Cos (q 0 2)
  let d := Cos (q 1 3)
  let e := Cos (q 0 3)
  let f := Cos (q 1 2)
  let M : Matrix (Fin 4) (Fin 4) ExpPoly := !![2,a,c,e; a,2,f,d; c,f,2,b; e,d,b,2]
  have h2 : Bounded (2 : ExpPoly) 2 radius := by
    have heq : (2 : ExpPoly) = Mon 0 + Mon 0 := by simp [Mon, ← AddMonoidAlgebra.one_def, one_add_one_eq_two]
    rw [heq]
    exact (bounded_mon 0 radius (by simpa using radius_pos.le)).add
      (bounded_mon 0 radius (by simpa using radius_pos.le))
  have hBound (i j : Fin 4) : Bounded (M i j) 2 radius := by
    fin_cases i <;> fin_cases j <;> first | exact h2 |
      (apply bounded_cos; apply hs; decide)
  have hne : M.det ≠ 0 := by
    rw [show M.det = detFormula a b c d e f from det_formula ..]
    apply det_polynomial <;> try (apply hp; decide)
    · exact hTriangle 0 1 2 (by decide) (by decide) (by decide)
    · simpa only [triangle, add_comm, and_left_comm, and_comm, and_assoc] using
        hTriangle 0 1 3 (by decide) (by decide) (by decide)
    · simpa only [triangle, add_comm, and_left_comm, and_comm, and_assoc] using
        hTriangle 0 2 3 (by decide) (by decide) (by decide)
    · simpa only [triangle, add_comm, and_left_comm, and_comm, and_assoc] using
        hTriangle 1 2 3 (by decide) (by decide) (by decide)
  apply evalExp_ne_zero hne (bounded_det M radius hBound)
  rw [RingHom.map_det]
  change (M.map evalExp).det = 0
  have hentry (i j : Fin 4) : M i j = if i = j then 2 else Cos (q i j) := by
    fin_cases i <;> fin_cases j <;> simp [M, a, b, c, d, e, f, hij] <;>
      exact congrArg Cos (hij _ _)
  have hGram : M.map evalExp = (2 : ℂ) • (Matrix.gram ℝ u).map Complex.ofReal := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul, hentry]
    split_ifs with h
    · subst j
      rw [real_inner_self_eq_norm_sq, hu]
      simpa using map_natCast evalExp 2
    · rw [evalExp_cos, ← hq, inner_eq_cos_angle_of_norm_eq_one (hu i) (hu j)]
  rw [hGram, Matrix.det_smul]
  change _ * ((Complex.ofRealHom.mapMatrix (Matrix.gram ℝ u)).det) = 0
  rw [← Complex.ofRealHom.map_det]
  have hG : (Matrix.gram ℝ u).det = 0 := by
    by_contra hn
    have hh := (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hn).fintype_card_le_finrank
    simp [Space] at hh
  simp [hG]

open Set

-- The supporting functional extends from the generators to the hull by convexity.
-- The same argument is used in mo-389412.
private lemma expose_of_support (S F : Set Space) (l : Space →L[ℝ] ℝ) (r : ℝ)
    (hconv : Convex ℝ F) (hsub : F ⊆ convexHull ℝ S) (hconst : ∀ x ∈ F, l x = r)
    (hle : ∀ x ∈ S, l x ≤ r) (heq : ∀ x ∈ S, l x = r → x ∈ F) :
    IsExposed ℝ (convexHull ℝ S) F := by
  intro hne
  let C := {x : Space | l x ≤ r ∧ (l x = r → x ∈ F)}
  have hc : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change l x ≤ r ∧ (l x = r → x ∈ F) at hx
    change l y ≤ r ∧ (l y = r → y ∈ F) at hy
    change l (a • x + b • y) ≤ r ∧ (l (a • x + b • y) = r → a • x + b • y ∈ F)
    simp only [map_add, map_smul, smul_eq_mul]
    constructor
    · calc
        a * l x + b * l y ≤ a * r + b * r :=
          add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = r := by rw [← add_mul, hab, one_mul]
    · intro h
      by_cases ha' : a = 0
      · have hb' : b = 1 := by linarith
        subst a; subst b
        simpa using hy.2 (by simpa using h)
      by_cases hb' : b = 0
      · have ha'' : a = 1 := by linarith
        subst a; subst b
        simpa using hx.2 (by simpa using h)
      have hx' : l x = r := by
        by_contra! hne'
        have hlt : l x < r := hx.1.lt_of_ne hne'
        nlinarith [congrArg (fun t : ℝ => t * r) hab,
          mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) (sub_pos.mpr hlt),
          mul_nonneg hb (sub_nonneg.mpr hy.1)]
      have hy' : l y = r := by
        by_contra! hne'
        have hlt : l y < r := hy.1.lt_of_ne hne'
        nlinarith [congrArg (fun t : ℝ => t * r) hab,
          mul_pos (lt_of_le_of_ne hb (Ne.symm hb')) (sub_pos.mpr hlt),
          mul_nonneg ha (sub_nonneg.mpr hx.1)]
      exact hconv (hx.2 hx') (hy.2 hy') ha hb hab
  have hC : convexHull ℝ S ⊆ C := convexHull_min (fun x hx => ⟨hle x hx, heq x hx⟩) hc
  refine ⟨l, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨hsub hx, fun y hy => (hC hy).1.trans_eq (hconst x hx).symm⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hne
    exact (hC hx.1).2 ((hC hx.1).1.antisymm ((hconst y hy).symm.trans_le (hx.2 y (hsub hy))))

private lemma extreme_exposed (S : Finset Space) {x : Space}
    (hx : x ∈ (convexHull ℝ (S : Set Space)).extremePoints ℝ) :
    IsExposed ℝ (convexHull ℝ (S : Set Space)) {x} := by
  let T := (S : Set Space) \ {x}
  have hnot : x ∉ convexHull ℝ T := by
    apply ((convex_convexHull ℝ (S : Set Space)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hx).2.imp
    intro hx'
    exact convexHull_mono (𝕜 := ℝ)
      (Set.sdiff_subset_sdiff_left (subset_convexHull ℝ (S : Set Space))) hx'
  have hT : T.Finite := S.finite_toSet.subset Set.sdiff_subset
  obtain ⟨l, r, hl, hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ T) (hT.isClosed_convexHull ℝ) hnot
  apply expose_of_support (S : Set Space) {x} l (l x) (convex_singleton _) (singleton_subset_iff.mpr hx.1)
    (fun y hy => by rw [mem_singleton_iff.mp hy])
  · intro y hy
    by_cases h : y = x
    · simp [h]
    · exact ((hl y (subset_convexHull ℝ T ⟨hy, h⟩)).trans hr).le
  · intro y hy he
    by_contra! hn
    exact ((hl y (subset_convexHull ℝ T ⟨hy, hn⟩)).trans hr).ne he

private lemma exposed_hull_extreme (S : Finset Space) {F : Set Space}
    (hF : IsExposed ℝ (convexHull ℝ (S : Set Space)) F) :
    F = convexHull ℝ (F.extremePoints ℝ) := by
  have hf : (F.extremePoints ℝ).Finite := S.finite_toSet.subset
    (hF.isExtreme.extremePoints_subset_extremePoints.trans extremePoints_convexHull_subset)
  have h := closure_convexHull_extremePoints (hF.isCompact (S.finite_toSet.isCompact_convexHull ℝ))
    (hF.convex (convex_convexHull _ _))
  rwa [(hf.isClosed_convexHull ℝ).closure_eq, eq_comm] at h

private lemma endpoints_exposed (S : Finset Space) {x y : Space}
    (hF : IsExposed ℝ (convexHull ℝ (S : Set Space)) (segment ℝ x y)) :
    IsExposed ℝ (convexHull ℝ (S : Set Space)) {x} ∧
      IsExposed ℝ (convexHull ℝ (S : Set Space)) {y} := by
  have hE : (segment ℝ x y).extremePoints ℝ ⊆ ({x,y} : Set Space) := by
    rw [← convexHull_pair]
    exact extremePoints_convexHull_subset
  have hull := exposed_hull_extreme S hF
  have H (z w : Space) (hz : z ∈ segment ℝ x y)
      (h : (segment ℝ x y).extremePoints ℝ ⊆ {z,w}) : z ∈ (segment ℝ x y).extremePoints ℝ := by
    by_contra hz'
    have h' : (segment ℝ x y).extremePoints ℝ ⊆ {w} := by
      intro p hp
      exact (h hp).resolve_left (fun hp' => hz' (hp' ▸ hp))
    have hw := (convexHull_min h' (convex_singleton w)) (hull ▸ hz)
    exact hz' ((mem_singleton_iff.mp hw).symm ▸ (by
      have hs : (segment ℝ x y).extremePoints ℝ = {w} := by
        refine h'.antisymm (singleton_subset_iff.mpr ?_)
        by_contra hW
        have hemp : (segment ℝ x y).extremePoints ℝ = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          exact fun u hu => hW ((mem_singleton_iff.mp (h' hu)) ▸ hu)
        rw [hemp, convexHull_empty] at hull
        exact (hull ▸ hz : z ∈ (∅ : Set Space))
      rw [hs]; exact mem_singleton w))
  exact ⟨extreme_exposed S (hF.isExtreme.extremePoints_subset_extremePoints
      (H x y (left_mem_segment ℝ x y) hE)),
    extreme_exposed S (hF.isExtreme.extremePoints_subset_extremePoints
      (H y x (right_mem_segment ℝ x y) (by simpa only [Set.pair_comm y x] using hE)))⟩

private instance faceBot (P : Set Space) : OrderBot (FaceOrder P) where
  bot := ⟨∅, isExposed_empty⟩
  bot_le _ := empty_subset _

private lemma atom_singleton {P : Set Space} {x : Space} (hx : IsExposed ℝ P {x}) :
    IsAtom (⟨{x}, hx⟩ : FaceOrder P) := by
  refine isAtom_iff_le_of_ge.mpr ⟨?_, ?_⟩
  · intro he
    have H : ({x} : Set Space) = ∅ := congrArg Subtype.val he
    simp at H
  · intro F hF hle
    have hne : (F : Set Space).Nonempty := by
      by_contra he
      exact hF (Subtype.ext (Set.not_nonempty_iff_eq_empty.mp he))
    obtain ⟨y, hy⟩ := hne
    have hey : y = x := hle hy
    exact singleton_subset_iff.mpr (hey ▸ hy)

private lemma atom_is_singleton (S : Finset Space) {F : FaceOrder (convexHull ℝ (S : Set Space))}
    (hF : IsAtom F) : ∃ x : Space, (F : Set Space) = {x} := by
  have hne : (F : Set Space).Nonempty := by
    by_contra he
    exact hF.ne_bot (Subtype.ext (Set.not_nonempty_iff_eq_empty.mp he))
  obtain ⟨x, hx⟩ := (F.property.isCompact (S.finite_toSet.isCompact_convexHull ℝ)).extremePoints_nonempty hne
  let A : FaceOrder (convexHull ℝ (S : Set Space)) :=
    ⟨{x}, extreme_exposed S (F.property.isExtreme.extremePoints_subset_extremePoints hx)⟩
  have hle : A ≤ F := singleton_subset_iff.mpr hx.1
  exact ⟨x, congrArg Subtype.val ((hF.le_iff_eq (atom_singleton A.property).ne_bot).mp hle).symm⟩

private lemma extreme_in_segment_end {P : Set Space} {x y z : Space}
    (hz : IsExposed ℝ P {z}) (hx : x ∈ P) (hy : y ∈ P) (hm : z ∈ segment ℝ x y) :
    z = x ∨ z = y := by
  by_contra! h
  exact h.1.symm (hz.isExtreme.mem_extremePoints.2 hx hy
    (mem_openSegment_of_ne_left_right h.1.symm h.2.symm hm))

private lemma face_eq_segment (S : Finset Space) {F A B : FaceOrder (convexHull ℝ (S : Set Space))}
    {x y : Space} (hA : (A : Set Space) = {x}) (hB : (B : Set Space) = {y}) (ha : A ≤ F) (hb : B ≤ F)
    (hat : ∀ G, IsAtom G → G ≤ F → G = A ∨ G = B) : (F : Set Space) = segment ℝ x y := by
  have hx : x ∈ (F : Set Space) := ha (hA.symm ▸ mem_singleton x)
  have hy : y ∈ (F : Set Space) := hb (hB.symm ▸ mem_singleton y)
  have hconv := F.property.convex (convex_convexHull ℝ (S : Set Space))
  apply Set.Subset.antisymm _ (hconv.segment_subset hx hy)
  rw [exposed_hull_extreme S F.property, ← convexHull_pair]
  apply convexHull_mono
  intro z hz
  let G : FaceOrder (convexHull ℝ (S : Set Space)) :=
    ⟨{z}, extreme_exposed S (F.property.isExtreme.extremePoints_subset_extremePoints hz)⟩
  rcases hat G (atom_singleton G.property) (singleton_subset_iff.mpr hz.1) with hg | hg
  · exact Or.inl (singleton_injective ((congrArg Subtype.val hg).trans hA))
  · exact Or.inr (mem_singleton_iff.mpr (singleton_injective ((congrArg Subtype.val hg).trans hB)))

-- Points of the parabola in the plane of the base.
private def basePoint (i : ℕ) : Space := WithLp.toLp 2 ![(i : ℝ), (i : ℝ) ^ 2, 1]

private lemma basePoint_ne_zero (i : ℕ) : basePoint i ≠ 0 := by
  intro h
  have H := congrArg (fun x : Space => x 2) h
  change (1 : ℝ) = 0 at H
  exact one_ne_zero H

private lemma basePoint_injective : Function.Injective basePoint := by
  intro i j h
  have H := congrArg (fun x : Space => x 0) h
  change (i : ℝ) = (j : ℝ) at H
  exact_mod_cast H

private noncomputable def pyramidVertices (n : ℕ) : Finset Space :=
  open Classical in insert 0 ((Finset.range n).image basePoint)

private lemma zero_mem_pyramidVertices (n : ℕ) : (0 : Space) ∈ pyramidVertices n := by
  classical
  simp [pyramidVertices]

private lemma basePoint_mem_pyramidVertices {n i : ℕ} (hi : i < n) :
    basePoint i ∈ pyramidVertices n := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem basePoint (Finset.mem_range.mpr hi))

private lemma pyramid_solid {n : ℕ} (hn : 3 ≤ n) :
    IsConvexPolyhedron (convexHull ℝ (pyramidVertices n : Set Space)) := by
  refine ⟨interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr ?_, ⟨pyramidVertices n, rfl⟩⟩
  let A := affineSpan ℝ (pyramidVertices n : Set Space)
  change A = ⊤
  have h0 : (0 : Space) ∈ A := subset_affineSpan ℝ _ (zero_mem_pyramidVertices n)
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, h0⟩).mp
  apply eq_top_iff.mpr
  intro x _
  have hb (i : ℕ) (hi : i < 3) : basePoint i ∈ A.direction := by
    have H := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (pyramidVertices n : Set Space)
        (basePoint_mem_pyramidVertices (hi.trans_le hn))) h0
    simpa using H
  let a := x 2 - (3 * x 0 - x 1) / 2
  let b := 2 * x 0 - x 1
  let c := (x 1 - x 0) / 2
  have hx : x = a • basePoint 0 + b • basePoint 1 + c • basePoint 2 := by
    ext i
    fin_cases i <;>
      simp [a, b, c, basePoint, PiLp.add_apply, PiLp.smul_apply] <;> ring
  exact hx ▸ A.direction.add_mem
    (A.direction.add_mem (A.direction.smul_mem a (hb 0 (by decide)))
      (A.direction.smul_mem b (hb 1 (by decide))))
    (A.direction.smul_mem c (hb 2 (by decide)))

private noncomputable def baseSupport (i : ℕ) : Space →L[ℝ] ℝ :=
  (2 * (i : ℝ)) • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0 -
    PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1 -
    (i : ℝ) ^ 2 • PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2

private lemma baseSupport_apply (i j : ℕ) : baseSupport i (basePoint j) = -((j : ℝ) - i)^2 := by
  simp [baseSupport, basePoint]
  ring

private lemma pyramid_edge {n i : ℕ} (hi : i < n) :
    IsExposed ℝ (convexHull ℝ (pyramidVertices n : Set Space)) (segment ℝ 0 (basePoint i)) := by
  classical
  have hzero : (0 : Space) ∈ (pyramidVertices n : Set Space) := zero_mem_pyramidVertices n
  have hi' : basePoint i ∈ (pyramidVertices n : Set Space) := basePoint_mem_pyramidVertices hi
  have hS (x : Space) (hx : x ∈ (pyramidVertices n : Set Space)) :
      baseSupport i x ≤ 0 ∧ (baseSupport i x = 0 → x ∈ segment ℝ 0 (basePoint i)) := by
    change x ∈ pyramidVertices n at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨by simp, fun _ => left_mem_segment ℝ _ _⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [baseSupport_apply]
    refine ⟨neg_nonpos.mpr (sq_nonneg _), ?_⟩
    intro h
    have H : (j : ℝ) = i := sub_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp h))
    have : j = i := by exact_mod_cast H
    subst j
    exact right_mem_segment ℝ _ _
  apply expose_of_support _ _ (baseSupport i) 0 (convex_segment ..)
  · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hzero)
      (subset_convexHull ℝ _ hi')
  · rw [← convexHull_pair]
    intro x hx
    have hc : Convex ℝ {y : Space | baseSupport i y = 0} := by
      intro x hx y hy a b _ _ _
      change baseSupport i x = 0 at hx
      change baseSupport i y = 0 at hy
      change baseSupport i (a • x + b • y) = 0
      simp [hx, hy]
    exact convexHull_min (fun y hy => by
      rcases hy with rfl | hy
      · simp
      · rw [Set.mem_singleton_iff.mp hy]
        simp [baseSupport_apply]) hc hx
  · exact fun x hx => (hS x hx).1
  · exact fun x hx => (hS x hx).2

-- The endpoints of an exposed segment are exactly the atoms below it.
private lemma atoms_below_segment (S : Finset Space) {F A B : FaceOrder (convexHull ℝ (S : Set Space))}
    {x y : Space} (hF : (F : Set Space) = segment ℝ x y)
    (hA : (A : Set Space) = {x}) (hB : (B : Set Space) = {y}) :
    ∀ G, IsAtom G → G ≤ F → G = A ∨ G = B := by
  intro G hG hGF
  obtain ⟨z, hz⟩ := atom_is_singleton S hG
  have hz' : IsExposed ℝ (convexHull ℝ (S : Set Space)) {z} := hz ▸ G.property
  have hx : x ∈ convexHull ℝ (S : Set Space) :=
    F.property.subset (hF.symm ▸ left_mem_segment ℝ x y)
  have hy : y ∈ convexHull ℝ (S : Set Space) :=
    F.property.subset (hF.symm ▸ right_mem_segment ℝ x y)
  have hm : z ∈ segment ℝ x y := hF ▸ hGF (hz.symm ▸ Set.mem_singleton z)
  rcases extreme_in_segment_end hz' hx hy hm with rfl | rfl
  · exact Or.inl (Subtype.ext (hz.trans hA.symm))
  · exact Or.inr (Subtype.ext (hz.trans hB.symm))

private lemma realization_has_star {n : ℕ} (hn : 3 ≤ n) (S : Finset Space)
    (e : FaceOrder (convexHull ℝ (pyramidVertices n : Set Space)) ≃o
      FaceOrder (convexHull ℝ (S : Set Space))) :
    ∃ (v : Space) (a : Fin n → Space), Function.Injective a ∧
      (∀ i, a i ≠ v) ∧
      (∀ i, IsExposed ℝ (convexHull ℝ (S : Set Space)) {a i}) ∧
      ∀ i, IsExposed ℝ (convexHull ℝ (S : Set Space)) (segment ℝ v (a i)) := by
  let V : FaceOrder (convexHull ℝ (pyramidVertices n : Set Space)) :=
    ⟨{0}, (endpoints_exposed _ (pyramid_edge (i := 0) (by omega : 0 < n))).1⟩
  let B (i : Fin n) : FaceOrder (convexHull ℝ (pyramidVertices n : Set Space)) :=
    ⟨{basePoint i.val}, (endpoints_exposed _ (pyramid_edge i.isLt)).2⟩
  let F (i : Fin n) : FaceOrder (convexHull ℝ (pyramidVertices n : Set Space)) :=
    ⟨segment ℝ 0 (basePoint i.val), pyramid_edge i.isLt⟩
  obtain ⟨v, hv⟩ := atom_is_singleton S ((e.isAtom_iff V).2 (atom_singleton V.property))
  have hB (i : Fin n) : ∃ w : Space, (e (B i) : Set Space) = {w} :=
    atom_is_singleton S ((e.isAtom_iff (B i)).2 (atom_singleton (B i).property))
  choose a ha using hB
  refine ⟨v, a, ?_, ?_, fun i => ha i ▸ (e (B i)).property, ?_⟩
  · intro i j hij
    apply Fin.ext
    apply basePoint_injective
    apply Set.singleton_injective
    exact congrArg Subtype.val (e.injective (Subtype.ext ((ha i).trans ((congrArg
      (fun x : Space => ({x} : Set Space)) hij).trans (ha j).symm))))
  · intro i hi
    apply basePoint_ne_zero i.val
    apply Set.singleton_injective
    exact congrArg Subtype.val (e.injective (Subtype.ext ((ha i).trans ((congrArg
      (fun x : Space => ({x} : Set Space)) hi).trans hv.symm))))
  · intro i
    have hV : V ≤ F i := Set.singleton_subset_iff.mpr (left_mem_segment ℝ _ _)
    have hBi : B i ≤ F i := Set.singleton_subset_iff.mpr (right_mem_segment ℝ _ _)
    have hat (G : FaceOrder (convexHull ℝ (S : Set Space))) (hg : IsAtom G)
        (hle : G ≤ e (F i)) : G = e V ∨ G = e (B i) := by
      have hh := atoms_below_segment (pyramidVertices n) (F := F i) (A := V) (B := B i)
        rfl rfl rfl (e.symm G) ((e.symm.isAtom_iff G).2 hg) (by simpa using e.symm.monotone hle)
      simpa using hh.imp (congrArg e) (congrArg e)
    have he := face_eq_segment S hv (ha i) (e.monotone hV) (e.monotone hBi) hat
    exact he ▸ (e (F i)).property

-- A supporting functional of a radial edge vanishes in its direction and
-- is strictly negative in every other edge direction.
private lemma directions_support {ι : Type*} {Q : Set Space} {v : Space} {a : ι → Space}
    (hai : Function.Injective a) (hav : ∀ i, a i ≠ v)
    (ha : ∀ i, IsExposed ℝ Q {a i}) (he : ∀ i, IsExposed ℝ Q (segment ℝ v (a i))) (i : ι) :
    ∃ l : Space →L[ℝ] ℝ, l (NormedSpace.normalize (a i - v)) = 0 ∧
      ∀ j, j ≠ i → l (NormedSpace.normalize (a j - v)) < 0 := by
  obtain ⟨l, hl⟩ := he i ⟨v, left_mem_segment ℝ _ _⟩
  have hv := he i |>.subset (left_mem_segment ℝ _ _)
  have hm (j : ι) : a j ∈ Q := (ha j).subset (Set.mem_singleton _)
  have hvmax : ∀ x ∈ Q, l x ≤ l v :=
    (show v ∈ {x ∈ Q | ∀ y ∈ Q, l y ≤ l x} from hl ▸ left_mem_segment ℝ v (a i)).2
  have himax : ∀ x ∈ Q, l x ≤ l (a i) :=
    (show a i ∈ {x ∈ Q | ∀ y ∈ Q, l y ≤ l x} from hl ▸ right_mem_segment ℝ v (a i)).2
  refine ⟨l, ?_, ?_⟩
  · have hh := (hvmax (a i) (hm i)).antisymm (himax v hv)
    simp [NormedSpace.normalize, hh]
  · intro j hj
    have hne : a j ∉ segment ℝ v (a i) := by
      intro hmem
      rcases extreme_in_segment_end (ha j) hv (hm i) hmem with h | h
      · exact hav j h
      · exact hj (hai h)
    have hlt : l (a j) < l v := lt_of_le_of_ne (hvmax _ (hm j)) (fun h => by
      apply hne
      rw [hl]
      exact ⟨hm j, fun x hx => (hvmax x hx).trans_eq h.symm⟩)
    rw [NormedSpace.normalize, map_smul, smul_eq_mul, map_sub]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hav j))))
      (sub_neg.mpr hlt)

private lemma exists_cluster_size (ε : ℝ) (hε : 0 < ε) (hεπ : ε < Real.pi) :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ u : Fin n → Space, (∀ i, ‖u i‖ = 1) →
      ∃ k : Fin 4 ↪ Fin n, ∀ i j, angle (u (k i)) (u (k j)) < ε := by
  classical
  let δ := (1 - Real.cos ε) / 2
  have hδ : 0 < δ := by
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hεπ.le hε
    simp only [Real.cos_zero] at H
    dsimp [δ]
    linarith
  obtain ⟨T, _, hT, hcover⟩ := (isCompact_sphere (0 : Space) 1).finite_cover_balls hδ
  let n := 3 * hT.toFinset.card + 3
  refine ⟨n, by dsimp [n]; omega, ?_⟩
  intro u hu
  have hcent (i : Fin n) : ∃ c ∈ hT.toFinset, dist (u i) c < δ := by
    have hi : u i ∈ Metric.sphere (0 : Space) 1 := by simpa [Metric.mem_sphere] using hu i
    obtain ⟨c, hc, hdist⟩ := Set.mem_iUnion₂.mp (hcover hi)
    exact ⟨c, hT.mem_toFinset.mpr hc, hdist⟩
  choose c hc hdist using hcent
  obtain ⟨w, _, hw⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := c) (s := Finset.univ) (t := hT.toFinset) (n := 3) (fun i _ => hc i)
    (by simp [n, Nat.mul_comm])
  let U := Finset.univ.filter (fun i => c i = w)
  have hU : 4 ≤ U.card := by dsimp [U]; omega
  let k₀ : Fin 4 ↪ U := (Fin.castLEEmb hU).trans U.equivFin.symm.toEmbedding
  let k : Fin 4 ↪ Fin n := k₀.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hk (i : Fin 4) : dist (u (k i)) w < δ := by
    have H : c (k i) = w := (Finset.mem_filter.mp (k₀ i).property).2
    simpa only [H] using hdist (k i)
  refine ⟨k, fun i j => ?_⟩
  have hd : ‖u (k i) - u (k j)‖ < 1 - Real.cos ε := by
    rw [← dist_eq_norm]
    have H := dist_triangle_right (u (k i)) (u (k j)) w
    have hi := hk i
    have hj := hk j
    dsimp [δ] at hi hj
    linarith
  have hinner := real_inner_le_norm (u (k i) - u (k j)) (u (k i))
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm (u (k i)) (u (k j)),
    inner_eq_cos_angle_of_norm_eq_one (hu _) (hu _), one_pow, mul_one] at hinner
  by_contra! h
  have hcos := Real.strictAntiOn_cos.antitoneOn
    (show ε ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hε.le, hεπ.le⟩)
    (show angle (u (k i)) (u (k j)) ∈ Set.Icc (0 : ℝ) Real.pi from ⟨angle_nonneg _ _, angle_le_pi _ _⟩) h
  linarith

private theorem counterexample : ¬ (type_of% @OMA.S_mo_149286.main) := by
  classical
  intro H
  let ε : ℝ := 2 * Real.pi * (radius : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity [radius_pos]
  have hεπ : ε < Real.pi := by
    have hr : (radius : ℝ) < 1 / 2 := by
      have hh : (radius : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr radius_lt_half
      push_cast at hh
      exact hh
    dsimp [ε]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hr)]
  obtain ⟨n, hn, hcluster⟩ := exists_cluster_size ε hε hεπ
  obtain ⟨Q, hQ, ⟨e⟩, hrat⟩ := H _ (pyramid_solid hn)
  obtain ⟨S, rfl⟩ := hQ.2
  obtain ⟨v, a, hai, hav, ha, he⟩ := realization_has_star hn S e
  let u (i : Fin n) := NormedSpace.normalize (a i - v)
  have hu (i : Fin n) : ‖u i‖ = 1 := NormedSpace.norm_normalize (sub_ne_zero.mpr (hav i))
  have huz (i : Fin n) : u i ≠ 0 := by
    intro hz
    simpa [hz] using hu i
  obtain ⟨k, hk⟩ := hcluster u hu
  have hsupport (i : Fin n) : ∃ l : Space →L[ℝ] ℝ, l (u i) = 0 ∧
      ∀ j, j ≠ i → l (u j) < 0 := directions_support hai hav ha he i
  apply no_cluster (u ∘ k) (fun i => hu (k i))
  · intro i j hij
    simpa only [Function.comp_apply, u, angle_normalize_left, angle_normalize_right] using
      hrat v (a (k i)) (a (k j)) (hav _) (hav _) (hai.ne (k.injective.ne hij)) (he _) (he _)
  · intro i j hij
    change 0 < angle (u (k i)) (u (k j))
    apply lt_of_le_of_ne (angle_nonneg _ _)
    intro h
    have heq := eq_of_angle_eq_zero_of_norm_eq h.symm ((hu (k i)).trans (hu (k j)).symm)
    obtain ⟨l, hl, hlt⟩ := hsupport (k i)
    exact (hlt (k j) (k.injective.ne hij.symm)).ne (heq ▸ hl)
  · exact fun i j _ => hk i j
  · intro i j k' hij hjk hik
    change angle (u (k i)) (u (k k')) < angle (u (k i)) (u (k j)) + angle (u (k j)) (u (k k'))
    apply lt_of_le_of_ne (angle_le_angle_add_angle _ _ _)
    intro h
    rcases (angle_eq_angle_add_angle_iff (huz (k j))).mp h with hπ | hspan
    · exact (not_lt_of_ge hεπ.le) (hπ ▸ hk i k')
    rw [Submodule.mem_span_pair] at hspan
    obtain ⟨s, t, hs⟩ := hspan
    obtain ⟨l, hl, hlt⟩ := hsupport (k j)
    have hs' : u (k j) = (s : ℝ) • u (k i) + (t : ℝ) • u (k k') := by
      simpa only [NNReal.smul_def] using hs.symm
    have hsum : (s : ℝ) * l (u (k i)) + (t : ℝ) * l (u (k k')) = 0 := by
      have hh := congrArg l hs'
      simpa [hl] using hh.symm
    have hlt₁ := hlt (k i) (k.injective.ne hij)
    have hlt₂ := hlt (k k') (k.injective.ne hjk.symm)
    have hnon₁ : (s : ℝ) * l (u (k i)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos s.2 hlt₁.le
    have hnon₂ : (t : ℝ) * l (u (k k')) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hlt₂.le
    have hs0 : (s : ℝ) = 0 := (mul_eq_zero.mp (show (s : ℝ) * l (u (k i)) = 0 by linarith)).resolve_right hlt₁.ne
    have ht0 : (t : ℝ) = 0 := (mul_eq_zero.mp (show (t : ℝ) * l (u (k k')) = 0 by linarith)).resolve_right hlt₂.ne
    exact huz (k j) (by simpa [hs0, ht0] using hs')

end OMA.Mo149286

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149286.main) := by
  exact OMA.Mo149286.counterexample
