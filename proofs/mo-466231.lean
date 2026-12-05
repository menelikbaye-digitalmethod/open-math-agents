import OMAStatements.S_mo_466231

open scoped BigOperators
open Matrix MvPolynomial

noncomputable section

namespace OMA.MO466231Proof

open Classical

variable {k : Type*} [Field k] {n : ℕ}

abbrev Var (n : ℕ) := Fin n × Fin n
abbrev Mat (n : ℕ) (k : Type*) := Matrix (Fin n) (Fin n) k

def entries (A : Mat n k) : Var n → k := fun x => A x.1 x.2

def generic (n : ℕ) (k : Type*) [CommRing k] : Mat n (MvPolynomial (Var n) k) :=
  Matrix.of fun i j => X (i,j)

lemma map_generic (A : Mat n k) : (generic n k).map (eval (entries A)) = A := by
  ext i j
  simp [generic, entries]

lemma eval_det_generic (A : Mat n k) : eval (entries A) (generic n k).det = A.det := by
  calc
    _ = ((generic n k).map (eval (entries A))).det := RingHom.map_det _ _
    _ = _ := by rw [map_generic]

lemma eq_zero_of_eval_GL [CharZero k] {p : MvPolynomial (Var n) k}
    (hp : ∀ g : GL (Fin n) k, eval (entries g.val) p = 0) : p = 0 := by
  have hd : (generic n k).det ≠ 0 := by
    intro hh
    have h := congrArg (eval (entries (1 : Mat n k))) hh
    rw [eval_det_generic, det_one, map_zero] at h
    exact one_ne_zero h
  suffices p * (generic n k).det = 0 from (mul_eq_zero.mp this).resolve_right hd
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  let A : Mat n k := Matrix.of fun i j => x (i,j)
  have hx : entries A = x := by funext i; cases i; rfl
  rw [← hx, eval_det_generic]
  by_cases hA : A.det = 0
  · rw [hA, mul_zero]
  · let g : GL (Fin n) k := GeneralLinearGroup.mk' A (invertibleOfNonzero hA)
    rw [show A = g.val from rfl, hp, zero_mul]

-- A trivial summand lets one tensor degree encode every bounded-degree polynomial.
def pad (n : ℕ) (k : Type*) [Semiring k] :
    Mat n k →* Matrix (Option (Fin n)) (Option (Fin n)) k where
  toFun A := Matrix.of fun i j => i.elim (j.elim 1 (fun _ => 0)) (fun a => j.elim 0 (A a))
  map_one' := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  map_mul' A B := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply, Fintype.sum_option]

def tensorMat (ι : Type*) [Fintype ι] [DecidableEq ι] (k : Type*) [CommSemiring k]
    (d : ℕ) : Matrix ι ι k →* Matrix (Fin d → ι) (Fin d → ι) k where
  toFun A := Matrix.of fun a b => ∏ i, A (a i) (b i)
  map_one' := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.one_apply]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
      rw [Matrix.one_apply_ne hab]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
  map_mul' A B := by
    ext a b
    change (∏ i, ∑ j, A (a i) j * B j (b i)) =
      ∑ w : Fin d → ι, (∏ i, A (a i) (w i)) * ∏ i, B (w i) (b i)
    simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]

def universal (n : ℕ) (k : Type*) [CommSemiring k] (d : ℕ) :
    Mat n k →* Matrix (Fin d → Option (Fin n)) (Fin d → Option (Fin n)) k :=
  (tensorMat _ k d).comp (pad n k)

abbrev wordIndex (n d : ℕ) := Fin d → Option (Fin n)

def genericTensor (n d : ℕ) (k : Type*) [CommRing k] :
    Matrix (wordIndex n d) (wordIndex n d) (MvPolynomial (Var n) k) :=
  universal n _ d (generic n k)

lemma map_genericTensor (d : ℕ) (A : Mat n k) :
    (genericTensor n d k).map (eval (entries A)) = universal n k d A := by
  ext a b
  change eval (entries A) (∏ i, pad n _ (generic n k) (a i) (b i)) =
    ∏ i, pad n k A (a i) (b i)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases a i <;> cases b i <;> simp [pad, generic, entries]

def coord {ι : Type*} (i j : ι) : Matrix ι ι k →ₗ[k] k where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wordSlice (d : ℕ) (i j : Option (Fin n)) :
    Matrix (wordIndex n (d+1)) (wordIndex n (d+1)) k →ₗ[k]
      Matrix (wordIndex n d) (wordIndex n d) k where
  toFun A := Matrix.of fun a b => A (Fin.cons i a) (Fin.cons j b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma wordSlice_universal (d : ℕ) (A : Mat n k) (i j : Option (Fin n)) :
    wordSlice d i j (universal n k (d+1) A) =
      pad n k A i j • universal n k d A := by
  ext a b
  change (∏ t, pad n k A (Fin.cons (α := fun _ => Option (Fin n)) i a t) (Fin.cons (α := fun _ => Option (Fin n)) j b t)) =
    pad n k A i j * ∏ t, pad n k A (a t) (b t)
  rw [Fin.prod_univ_succ]
  simp

lemma polynomial_linear (p : MvPolynomial (Var n) k) :
    ∃ D, ∀ d ≥ D, ∃ L : Matrix (wordIndex n d) (wordIndex n d) k →ₗ[k] k,
      ∀ A : Mat n k, L (universal n k d A) = eval (entries A) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun d _ => ⟨a • coord (fun _ => none) (fun _ => none), fun A => ?_⟩⟩
    change a * (∏ t : Fin d, pad n k A none none) = _
    simp [pad]
  | add p q hp hq =>
    obtain ⟨Dp,hp⟩ := hp
    obtain ⟨Dq,hq⟩ := hq
    refine ⟨max Dp Dq, fun d hd => ?_⟩
    obtain ⟨f,hf⟩ := hp d (le_trans (le_max_left _ _) hd)
    obtain ⟨g,hg⟩ := hq d (le_trans (le_max_right _ _) hd)
    exact ⟨f + g, fun A => by simp [hf, hg]⟩
  | mul_X p v hp =>
    obtain ⟨D,hD⟩ := hp
    refine ⟨D+1, fun d hd => ?_⟩
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨f,hf⟩ := hD d (by omega)
      refine ⟨f.comp (wordSlice d (some v.1) (some v.2)), fun A => ?_⟩
      simp [wordSlice_universal, hf, pad, entries, mul_comm]

def matGL (n : ℕ) (k : Type*) [Field k] : GL (Fin n) k →* Mat n k where
  toFun g := g.val
  map_one' := rfl
  map_mul' _ _ := rfl

def groupTensor (n d : ℕ) (k : Type*) [Field k] :
    MonoidAlgebra k (GL (Fin n) k) →ₐ[k] Matrix (wordIndex n d) (wordIndex n d) k :=
  MonoidAlgebra.lift _ _ _ ((universal n k d).comp (matGL n k))

@[simp] lemma groupTensor_of (d : ℕ) (g : GL (Fin n) k) :
    groupTensor n d k (MonoidAlgebra.of _ _ g) = universal n k d g.val :=
  MonoidAlgebra.lift_of (R := k) ((universal n k d).comp (matGL n k)) g

abbrev tensorImage (n d : ℕ) (k : Type*) [Field k] := (groupTensor n d k).range

lemma genericTensor_entry (d : ℕ) (a b : wordIndex n d) :
    genericTensor n d k a b = 0 ∨
      ∃ m, genericTensor n d k a b = monomial m (1 : k) := by
  change (∏ i, pad n _ (generic n k) (a i) (b i)) = 0 ∨
    ∃ m, (∏ i, pad n _ (generic n k) (a i) (b i)) = monomial m (1 : k)
  have he (i : Fin d) : pad n _ (generic n k) (a i) (b i) = 0 ∨
      ∃ m, pad n _ (generic n k) (a i) (b i) = monomial m (1 : k) := by
    cases a i <;> cases b i
    · exact Or.inr ⟨0, by simp [pad]⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => exact Or.inr ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rcases he i with hh | ⟨m,hm⟩
    · simp [hh]
    rcases ih with hh | ⟨m',hm'⟩
    · simp [hh]
    · exact Or.inr ⟨m+m', by rw [hm,hm',monomial_mul,one_mul]⟩

lemma image_entries {d : ℕ} (B : tensorImage n d k) (a b i j : wordIndex n d)
    (h : genericTensor n d k a b = genericTensor n d k i j) : B.val a b = B.val i j := by
  obtain ⟨x, hx⟩ := B.property
  change groupTensor n d k x = B.val at hx
  rw [← hx]
  clear hx
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [groupTensor_of, ← map_genericTensor]
    exact congrArg (eval (entries g.val)) h
  | add x y hx hy => simp [map_add, Matrix.add_apply, hx, hy]
  | smul r x hx => simp [map_smul, Matrix.smul_apply, hx]

lemma image_entry_zero {d : ℕ} (B : tensorImage n d k) (a b : wordIndex n d)
    (h : genericTensor n d k a b = 0) : B.val a b = 0 := by
  obtain ⟨x, hx⟩ := B.property
  change groupTensor n d k x = B.val at hx
  rw [← hx]
  clear hx
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [groupTensor_of, ← map_genericTensor, Matrix.map_apply, h, map_zero]
  | add x y hx hy => simp [map_add, Matrix.add_apply, hx, hy]
  | smul r x hx => simp [map_smul, Matrix.smul_apply, hx]

def transposeGL (g : GL (Fin n) k) : GL (Fin n) k where
  val := g.valᵀ
  inv := (g⁻¹).valᵀ
  val_inv := by rw [← transpose_mul, Units.inv_mul, transpose_one]
  inv_val := by rw [← transpose_mul, Units.mul_inv, transpose_one]

lemma universal_transpose (d : ℕ) (A : Mat n k) :
    universal n k d Aᵀ = (universal n k d A)ᵀ := by
  ext a b
  change (∏ t, pad n k Aᵀ (a t) (b t)) = ∏ t, pad n k A (b t) (a t)
  apply Finset.prod_congr rfl
  intro t _
  cases a t <;> cases b t <;> rfl

lemma trace_eval_poly {d : ℕ} (B : Matrix (wordIndex n d) (wordIndex n d) k) (A : Mat n k) :
    eval (entries A) (∑ i, ∑ j, C (B i j) * genericTensor n d k i j) =
      Matrix.trace (B * (universal n k d A)ᵀ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, map_sum,
    map_mul, eval_C]
  have h (i j : wordIndex n d) :
      eval (entries A) (genericTensor n d k i j) = universal n k d A i j :=
    congrArg (fun M : Matrix (wordIndex n d) (wordIndex n d) k => M i j) (map_genericTensor d A)
  simp only [h]

-- A radical element pairs to zero with every transposed tensor matrix.
-- Each occurring monomial gives the sum over a nonempty set of equal entries.
lemma semisimple_tensorImage (n d : ℕ) (k : Type*) [Field k] [CharZero k] :
    IsSemisimpleRing (tensorImage n d k) := by
  let S := tensorImage n d k
  have : IsArtinianRing S := isArtinian_of_tower k inferInstance
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply le_antisymm _ bot_le
  intro B hB
  obtain ⟨r,hr⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := S)
  have ht (g : GL (Fin n) k) :
      Matrix.trace (B.val * (universal n k d g.val)ᵀ) = 0 := by
    let C' : S := (groupTensor n d k).rangeRestrict (MonoidAlgebra.of _ _ (transposeGL g))
    have hC : C'.val = (universal n k d g.val)ᵀ := by
      change groupTensor n d k (MonoidAlgebra.of _ _ (transposeGL g)) = _
      rw [groupTensor_of]
      exact universal_transpose d g.val
    have hc : B * C' ∈ Ring.jacobson S := Ideal.mul_mem_right _ _ hB
    have hpow := Ideal.pow_mem_pow hc r
    rw [Ideal.jacobson_bot] at hr
    change (Ring.jacobson S) ^ r = ⊥ at hr
    rw [hr] at hpow
    have hn : IsNilpotent (B * C') := ⟨r, Ideal.mem_bot.mp hpow⟩
    have hm := hn.map (groupTensor n d k).range.val
    have hz : Matrix.trace (B.val * C'.val) = 0 :=
      (Matrix.isNilpotent_trace_of_isNilpotent hm).eq_zero
    simpa only [hC] using hz
  let p : MvPolynomial (Var n) k :=
    ∑ i, ∑ j, C (B.val i j) * genericTensor n d k i j
  have hp : p = 0 := eq_zero_of_eval_GL fun g => by rw [show p = _ from rfl, trace_eval_poly, ht]
  apply Ideal.mem_bot.mpr
  apply Subtype.ext
  ext a b
  change B.val a b = 0
  rcases genericTensor_entry (k := k) d a b with h | ⟨m,hm⟩
  · exact image_entry_zero B a b h
  let s : Finset (wordIndex n d × wordIndex n d) :=
    Finset.univ.filter fun ij => genericTensor n d k ij.1 ij.2 = monomial m 1
  have hs : (a,b) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hcount : (s.card : k) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨_,hs⟩).ne'
  have hterm (i j : wordIndex n d) :
      B.val i j * coeff m (genericTensor n d k i j) =
        if (i,j) ∈ s then B.val a b else 0 := by
    by_cases hj : (i,j) ∈ s
    · have hab := (Finset.mem_filter.mp hj).2
      rw [if_pos hj, hab, coeff_monomial, if_pos rfl, mul_one]
      exact image_entries B i j a b (hab.trans hm.symm)
    · rw [if_neg hj]
      rcases genericTensor_entry (k := k) d i j with h | ⟨q,hq⟩
      · simp [h]
      · have hqm : q ≠ m := fun eq => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ hq⟩)
        simp [hq, coeff_monomial, hqm]
  have hc := congrArg (coeff m) hp
  change coeff m (∑ i, ∑ j, C (B.val i j) * genericTensor n d k i j) = coeff m 0 at hc
  simp only [coeff_sum, coeff_C_mul, coeff_zero, hterm] at hc
  rw [← Finset.sum_product'] at hc
  simp only [Finset.univ_product_univ, Prod.mk.eta] at hc
  rw [← Finset.sum_filter] at hc
  have hf : Finset.univ.filter (fun ij : wordIndex n d × wordIndex n d => ij ∈ s) = s := by
    ext ij; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left hcount

-- The adjugate parametrization avoids division when extending polynomial identities.
section DiagonalDensity

def conjugationNumerator (A : Mat n k) (d : Fin n → k) : Mat n k :=
  A * diagonal d * A.adjugate

lemma numerator_at_unit (g : GL (Fin n) k) (d : Fin n → k) :
    conjugationNumerator g.val d = g.val * diagonal (fun i => g.val.det * d i) * (g⁻¹).val := by
  have hAdj : g.val.adjugate = g.val.det • (g⁻¹).val := by
    calc
      _ = (g⁻¹).val * (g.val * g.val.adjugate) := by
        rw [← Matrix.mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [mul_adjugate, mul_smul_comm, mul_one]
  rw [conjugationNumerator, hAdj, mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h]

lemma map_numerator {K : Type*} [Field K] (f : k →+* K) (A : Mat n k) (d : Fin n → k) :
    (conjugationNumerator A d).map f = conjugationNumerator (A.map f) (f ∘ d) := by
  change f.mapMatrix (A * diagonal d * A.adjugate) = _
  rw [map_mul, map_mul, RingHom.map_adjugate]
  simp [conjugationNumerator, RingHom.mapMatrix_apply, Function.comp_def]

-- Real parameters produce Hermitian matrices.
-- Allowing complex parameters in the same expression reaches every matrix.
lemma hermitian_box (p : MvPolynomial (Var n) ℂ)
    (hp : ∀ A : Mat n ℂ, A.IsHermitian → eval (entries A) p = 0) : p = 0 := by
  let q : MvPolynomial (Var n ⊕ Var n) ℂ :=
    bind₁ (fun x : Var n => X (Sum.inl x) + X (Sum.inl x.swap) +
      C Complex.I * (X (Sum.inr x) - X (Sum.inr x.swap))) p
  have he (x : Var n ⊕ Var n → ℂ) :
      eval x q = eval (fun a : Var n =>
        x (Sum.inl a) + x (Sum.inl a.swap) +
          Complex.I * (x (Sum.inr a) - x (Sum.inr a.swap))) p := by
    change eval₂Hom (RingHom.id ℂ) x (bind₁ _ p) = _
    rw [eval₂Hom_bind₁]
    simp only [map_add, map_mul, map_sub, eval₂Hom_C, eval₂Hom_X', RingHom.id_apply]
    rfl
  have hq : q = 0 := by
    let s : Set ℂ := Set.range ((↑) : ℝ → ℂ)
    apply MvPolynomial.funext_set (fun _ => s) (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
    intro x hx
    have hr (i) : star (x i) = x i := by
      obtain ⟨t, ht⟩ := hx i (Set.mem_univ i)
      rw [← ht]
      exact Complex.conj_ofReal t
    let A : Mat n ℂ := Matrix.of fun i j =>
      x (Sum.inl (i,j)) + x (Sum.inl (j,i)) +
        Complex.I * (x (Sum.inr (i,j)) - x (Sum.inr (j,i)))
    have hA : A.IsHermitian := by
      apply Matrix.IsHermitian.ext
      intro i j
      change star (_ + _ + Complex.I * (_ - _)) = _
      simp only [star_add, star_mul', star_sub, hr, Complex.star_def, Complex.conj_I]
      change _ = x (Sum.inl (i,j)) + x (Sum.inl (j,i)) +
        Complex.I * (x (Sum.inr (i,j)) - x (Sum.inr (j,i)))
      ring
    rw [he, map_zero]
    have hentry : entries A = (fun a : Var n =>
        x (Sum.inl a) + x (Sum.inl a.swap) +
          Complex.I * (x (Sum.inr a) - x (Sum.inr a.swap))) := by
      funext i
      cases i
      rfl
    rw [← hentry]
    exact hp A hA
  apply MvPolynomial.funext
  intro y
  let x : Var n ⊕ Var n → ℂ :=
    Sum.elim (fun a => y a / 2) (fun a => y a / (2 * Complex.I))
  have hx : (fun a : Var n =>
        x (Sum.inl a) + x (Sum.inl a.swap) +
          Complex.I * (x (Sum.inr a) - x (Sum.inr a.swap))) = y := by
    funext a
    change y a / 2 + y a.swap / 2 + Complex.I *
      (y a / (2 * Complex.I) - y a.swap / (2 * Complex.I)) = y a
    field_simp [Complex.I_ne_zero]
    ring
  simpa only [he, hx, map_zero] using congrArg (eval x) hq

lemma complex_of_numerator (p : MvPolynomial (Var n) ℂ)
    (hp : ∀ (A : Mat n ℂ) (d : Fin n → ℂ), eval (entries (conjugationNumerator A d)) p = 0) :
    p = 0 := by
  apply hermitian_box p
  intro A hA
  let g : GL (Fin n) ℂ := Unitary.toUnits hA.eigenvectorUnitary
  let d : Fin n → ℂ := Complex.ofReal ∘ hA.eigenvalues
  have hAd : A = g.val * diagonal d * (g⁻¹).val := by
    simpa [g, d, Unitary.conjStarAlgAut_apply, Unitary.val_inv_toUnits_apply] using hA.spectral_theorem
  let d' : Fin n → ℂ := fun i => g.val.det⁻¹ * d i
  have hh : (fun i => g.val.det * d' i) = d := by
    funext i
    simp [d', g.det_ne_zero]
  simpa only [numerator_at_unit, hh, ← hAd] using hp g.val d'

lemma rational_of_numerator (p : MvPolynomial (Var n) ℚ)
    (hp : ∀ (A : Mat n ℚ) (d : Fin n → ℚ), A.det ≠ 0 → (∀ i, d i ≠ 0) →
      eval (entries (conjugationNumerator A d)) p = 0) :
    p = 0 := by
  let S := Var n ⊕ Fin n
  let P : Mat n (MvPolynomial S ℚ) := Matrix.of fun i j => X (Sum.inl (i,j))
  let D : Fin n → MvPolynomial S ℚ := fun i => X (Sum.inr i)
  let b := P * diagonal D * P.adjugate
  let q := bind₁ (entries b) p
  let e := P.det * ∏ i, D i
  have heval {K : Type} [Field K] (f : ℚ →+* K) (A : Mat n K) (d : Fin n → K) :
      let E := eval₂Hom f (Sum.elim (entries A) d)
      E q = eval₂Hom f (entries (conjugationNumerator A d)) p ∧
      E e = A.det * ∏ i, d i := by
    dsimp only
    let E := eval₂Hom f (Sum.elim (entries A) d)
    have hP : E.mapMatrix P = A := by
      ext i j
      change E (X (Sum.inl (i,j))) = _
      exact eval₂Hom_X' f _ _
    have hD : E.mapMatrix (diagonal D) = diagonal d := by
      ext i j
      change E ((diagonal D) i j) = _
      by_cases hij : i = j
      · subst j; simp [E, D]
      · simp [diagonal_apply_ne _ hij, map_zero]
    have hb : E.mapMatrix b = conjugationNumerator A d := by
      simp only [b, map_mul, hD, hP, RingHom.map_adjugate, conjugationNumerator]
    constructor
    · change eval₂Hom f _ (bind₁ _ p) = _
      rw [eval₂Hom_bind₁]
      have hi : (fun i => E (entries b i)) = entries (conjugationNumerator A d) := by
        funext i
        exact congrArg (fun M : Mat n K => M i.1 i.2) hb
      rw [hi]
    · change E (P.det * ∏ i, D i) = _
      rw [map_mul, RingHom.map_det E P, hP, map_prod]
      simp [E, D]
  have hq : q = 0 := by
    have he : e ≠ 0 := by
      intro hh
      have h := (heval (RingHom.id ℚ) 1 (fun _ => 1)).2
      rw [hh, map_zero, det_one, Finset.prod_const_one, mul_one] at h
      exact zero_ne_one h
    apply (mul_eq_zero.mp ?_).resolve_right he
    apply MvPolynomial.funext
    intro x
    let A : Mat n ℚ := Matrix.of fun i j => x (Sum.inl (i,j))
    let d : Fin n → ℚ := x ∘ Sum.inr
    have hx : Sum.elim (entries A) d = x := by funext i; cases i <;> rfl
    obtain ⟨h₁,h₂⟩ := heval (RingHom.id ℚ) A d
    change eval _ q = eval _ p at h₁
    change eval _ e = _ at h₂
    rw [hx] at h₁ h₂
    rw [map_mul, h₁, h₂, map_zero]
    by_cases ha : A.det = 0
    · simp [ha]
    by_cases hd : ∀ i, d i ≠ 0
    · rw [hp A d ha hd, zero_mul]
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, mul_zero]
  let f : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hpc : MvPolynomial.map f p = 0 := by
    apply complex_of_numerator
    intro A d
    have h := (heval f A d).1
    rw [hq, map_zero] at h
    rw [← eval₂_eq_eval_map]
    exact h.symm
  exact (MvPolynomial.map_injective f f.injective) (hpc.trans (map_zero _).symm)

lemma general_of_numerator [CharZero k] (p : MvPolynomial (Var n) k)
    (hp : ∀ (A : Mat n k) (d : Fin n → k), A.det ≠ 0 → (∀ i, d i ≠ 0) →
      eval (entries (conjugationNumerator A d)) p = 0) :
    p = 0 := by
  let f : ℚ →+* k := algebraMap ℚ k
  ext m
  rw [coeff_zero]
  by_contra hm
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hm
  let q : MvPolynomial (Var n) ℚ := ∑ v ∈ p.support, monomial v (l (coeff v p))
  have hq : q = 0 := by
    apply rational_of_numerator
    intro A d hA hd
    let B := conjugationNumerator A d
    have hb : eval (entries (B.map f)) p = 0 := by
      rw [map_numerator]
      apply hp
      · change (f.mapMatrix A).det ≠ 0
        rw [← RingHom.map_det]
        simpa only [map_zero] using f.injective.ne hA
      · intro i
        simpa only [Function.comp_apply, map_zero] using f.injective.ne (hd i)
    have heval : eval (entries B) q = l (eval (entries (B.map f)) p) := by
      dsimp only [q]
      conv_rhs => rw [p.as_sum]
      simp only [map_sum, eval_monomial]
      apply Finset.sum_congr rfl
      intro v _
      have hv : v.prod (fun a j => entries (B.map f) a ^ j) =
          f (v.prod (fun a j => entries B a ^ j)) := by
        simp only [Finsupp.prod, map_prod, map_pow]
        rfl
      rw [hv, mul_comm (coeff v p), ← Algebra.smul_def, l.map_smul, smul_eq_mul, mul_comm]
    rw [heval, hb, map_zero]
  apply hl
  have h := congrArg (coeff m) hq
  have hs : m ∈ p.support := mem_support_iff.mpr hm
  simpa [q, coeff_sum, coeff_monomial, hs] using h

end DiagonalDensity

section ModuleCharacters

universe u
variable {F A : Type u} [Field F] [Ring A] [Algebra F A]

def moduleChar (F : Type u) {A : Type u} [Field F] [Ring A] [Algebra F A]
    (M : Type u) [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    (a : A) : F :=
  LinearMap.trace F M (Algebra.lsmul F F M a)

variable {M N : Type u} [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
  [AddCommGroup N] [Module F N] [Module A N] [IsScalarTower F A N]

lemma moduleChar_equiv (e : M ≃ₗ[A] N) (a : A) :
    moduleChar F M a = moduleChar F N a := by
  have h : (e.restrictScalars F).conj (Algebra.lsmul F F M a) = Algebra.lsmul F F N a := by
    ext x
    change e (a • e.symm x) = a • x
    rw [e.map_smul, e.apply_symm_apply]
  rw [moduleChar, moduleChar, ← h, LinearMap.trace_conj']

lemma moduleChar_prod [Module.Finite F M] [Module.Finite F N] (a : A) : moduleChar F (M × N) a = moduleChar F M a + moduleChar F N a :=
  LinearMap.trace_prodMap' (Algebra.lsmul F F M a) (Algebra.lsmul F F N a)

lemma moduleChar_one [Module.Finite F M] : moduleChar F M (1 : A) = (Module.finrank F M : F) := by
  simp [moduleChar, LinearMap.trace_one]

-- An idempotent generating a simple left ideal detects a common simple summand.
-- Split that summand off both modules and induct on the remaining dimension.
lemma semisimple_character_iso_aux [CharZero F] [IsSemisimpleRing A] :
    ∀ (m : ℕ) (M N : Type u)
      [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M] [Module.Finite F M]
      [AddCommGroup N] [Module F N] [Module A N] [IsScalarTower F A N] [Module.Finite F N],
        Module.finrank F M = m →
          (∀ a : A, moduleChar F M a = moduleChar F N a) → Nonempty (M ≃ₗ[A] N) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro M N _ _ _ _ _ _ _ _ _ _ hm hχ
    by_cases hm0 : m = 0
    · have hN : Module.finrank F N = 0 := by
        have h := hχ 1
        rw [moduleChar_one, moduleChar_one, hm, hm0, Nat.cast_zero] at h
        exact_mod_cast h.symm
      have := Module.finrank_zero_iff.mp (hm.trans hm0)
      have := Module.finrank_zero_iff.mp hN
      exact ⟨LinearEquiv.ofSubsingleton M N⟩
    have : Nontrivial M := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank F M)
    obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule A M)
    have : IsSimpleModule A S := isSimpleModule_iff_isAtom.mpr hS
    have : Nontrivial S := IsSimpleModule.nontrivial A S
    obtain ⟨I, ⟨eSI⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A S
    have : IsSimpleModule A I := IsSimpleModule.congr eSI.symm
    have : Nontrivial I := IsSimpleModule.nontrivial A I
    obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
    have heI : e ∈ I := hI ▸ Ideal.subset_span (Set.mem_singleton e)
    have hne : e ≠ 0 := by
      rintro rfl
      have hbot : I = ⊥ := by simpa using hI
      have hsub : Subsingleton I := by rw [hbot]; infer_instance
      exact not_subsingleton I hsub
    let zI : I := ⟨e, heI⟩
    have hzI : zI ≠ 0 := fun h => hne (congrArg Subtype.val h)
    have hfix : e • zI = zI := Subtype.ext he
    let z : S := eSI.symm zI
    have hz : (z : M) ≠ 0 := by
      intro h
      have hz' : z = 0 := Subtype.ext h
      apply hzI
      apply eSI.symm.injective
      simpa only [map_zero] using hz'
    have hzfix : e • (z : M) = z := by
      have h := congrArg eSI.symm hfix
      rw [eSI.symm.map_smul] at h
      exact congrArg Subtype.val h
    have hidem : IsIdempotentElem (Algebra.lsmul F F M e) := he.map _
    have hpos : moduleChar F M e ≠ 0 := by
      intro hzero
      have h := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hidem hzero
      have h' := LinearMap.congr_fun h (z : M)
      exact hz (hzfix.symm.trans h')
    obtain ⟨x, hx⟩ : ∃ x : N, e • x ≠ 0 := by
      by_contra! hh
      apply hpos
      have hzero : Algebra.lsmul F F N e = 0 := LinearMap.ext hh
      rw [hχ, moduleChar, hzero, map_zero]
    let f : I →ₗ[A] N :=
      { toFun := fun a => (a : A) • x
        map_add' := fun a b => add_smul (a : A) (b : A) x
        map_smul' := fun r a => mul_smul r (a : A) x }
    have hf : f ≠ 0 := fun h => hx (LinearMap.congr_fun h zI)
    let T := LinearMap.range f
    let eST : S ≃ₗ[A] T := eSI.trans (LinearEquiv.ofInjective f (LinearMap.injective_of_ne_zero hf))
    obtain ⟨P, hP⟩ := exists_isCompl S
    obtain ⟨Q, hQ⟩ := exists_isCompl T
    let eM := S.prodEquivOfIsCompl P hP
    let eN := T.prodEquivOfIsCompl Q hQ
    have : Module.Finite F S := inferInstanceAs (Module.Finite F (S.restrictScalars F))
    have : Module.Finite F T := inferInstanceAs (Module.Finite F (T.restrictScalars F))
    have : Module.Finite F P := inferInstanceAs (Module.Finite F (P.restrictScalars F))
    have : Module.Finite F Q := inferInstanceAs (Module.Finite F (Q.restrictScalars F))
    have hdim : Module.finrank F S + Module.finrank F P = m := by
      rw [← Module.finrank_prod]
      exact ((eM.restrictScalars F).finrank_eq).trans hm
    have hSpos : 0 < Module.finrank F S := Module.finrank_pos
    have hPdim : Module.finrank F P < m := by omega
    have hPQ (a : A) : moduleChar F P a = moduleChar F Q a := by
      have hMp := moduleChar_equiv (F := F) eM a
      have hNq := moduleChar_equiv (F := F) eN a
      rw [moduleChar_prod] at hMp hNq
      have hST := moduleChar_equiv (F := F) eST a
      exact add_left_cancel (hMp.trans ((hχ a).trans (hNq.symm.trans
        (congrArg (fun t => t + moduleChar F Q a) hST.symm))))
    obtain ⟨ePQ⟩ := ih (Module.finrank F P) hPdim P Q rfl hPQ
    exact ⟨eM.symm.trans ((LinearEquiv.prodCongr eST ePQ).trans eN)⟩

lemma semisimple_character_iso [CharZero F] [IsSemisimpleRing A] [Module.Finite F M] [Module.Finite F N]
    (hχ : ∀ a : A, moduleChar F M a = moduleChar F N a) : Nonempty (M ≃ₗ[A] N) :=
  semisimple_character_iso_aux (Module.finrank F M) M N rfl hχ

end ModuleCharacters

open OMA.S_mo_466231

section Representations

def detTwist {m : ℕ} (r : ℕ) (ρ : MatrixRepresentation k n m) : MatrixRepresentation k n m where
  toFun g := g.val.det ^ r • ρ g
  map_one' := by simp [Matrix.det_one]
  map_mul' g h := by
    rw [Units.val_mul, Matrix.det_mul, mul_pow, ρ.map_mul, smul_mul_smul_comm]

lemma polynomial_detTwist {m r R : ℕ} {ρ : MatrixRepresentation k n m} (hr : r ≤ R)
    (h : ∀ i j : Fin m, ∃ p : MvPolynomial (Var n) k, ∀ g : GL (Fin n) k,
      eval (entries g.val) p = g.val.det ^ r * LinearMap.toMatrixAlgEquiv' (ρ g) i j) :
    ∀ i j : Fin m, ∃ p : MvPolynomial (Var n) k, ∀ g : GL (Fin n) k,
      eval (entries g.val) p = LinearMap.toMatrixAlgEquiv' (detTwist R ρ g) i j := by
  intro i j
  obtain ⟨p,hp⟩ := h i j
  refine ⟨(generic n k).det ^ (R-r) * p, fun g => ?_⟩
  simp only [map_mul, map_pow, eval_det_generic, hp, detTwist, MonoidHom.coe_mk,
    OneHom.coe_mk, map_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add]
  rw [Nat.sub_add_cancel hr]

lemma rep_trace_conjugate {m : ℕ} (ρ : MatrixRepresentation k n m) (g h : GL (Fin n) k) :
    LinearMap.trace k (Fin m → k) (ρ (g * h * g⁻¹)) =
      LinearMap.trace k (Fin m → k) (ρ h) := by
  rw [ρ.map_mul, ρ.map_mul]
  exact LinearMap.trace_conj k (ρ h) (Units.map ρ (toUnits g))

lemma rep_trace_of_restriction [CharZero k] {m l : ℕ}
    (ρ : MatrixRepresentation k n m) (σ : MatrixRepresentation k n l)
    (p : Fin m → Fin m → MvPolynomial (Var n) k)
    (q : Fin l → Fin l → MvPolynomial (Var n) k)
    (hp : ∀ i j g, eval (entries g.val) (p i j) = LinearMap.toMatrixAlgEquiv' (ρ g) i j)
    (hq : ∀ i j g, eval (entries g.val) (q i j) = LinearMap.toMatrixAlgEquiv' (σ g) i j)
    (h : ∀ d : Fin n → kˣ, LinearMap.trace k (Fin m → k) (ρ (diagonalInclusion k n d)) =
      LinearMap.trace k (Fin l → k) (σ (diagonalInclusion k n d))) :
    ∀ g, LinearMap.trace k (Fin m → k) (ρ g) = LinearMap.trace k (Fin l → k) (σ g) := by
  let f : MvPolynomial (Var n) k := (∑ i, p i i) - ∑ j, q j j
  have hF (g : GL (Fin n) k) :
      eval (entries g.val) f = LinearMap.trace k (Fin m → k) (ρ g) -
          LinearMap.trace k (Fin l → k) (σ g) := by
    rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin m)),
      LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin l))]
    simp only [f, map_sub, map_sum, hp, hq, Matrix.trace, Matrix.diag]
    rfl
  have hf : f = 0 := by
    apply general_of_numerator
    intro A d hA hd
    let g : GL (Fin n) k := GeneralLinearGroup.mk' A (invertibleOfNonzero hA)
    let z : Fin n → kˣ := fun i => Units.mk0 (A.det * d i) (mul_ne_zero hA (hd i))
    have hN : conjugationNumerator A d = (g * diagonalInclusion k n z * g⁻¹).val := by
      change conjugationNumerator g.val d = _
      exact numerator_at_unit g d
    rw [hN, hF, rep_trace_conjugate, rep_trace_conjugate, h, sub_self]
  intro g
  rw [← sub_eq_zero, ← hF, hf, map_zero]

-- Linear coordinate functionals make the representation factor through the tensor image.
lemma factor_polynomial {m : ℕ} (ρ : MatrixRepresentation k n m)
    (p : Fin m → Fin m → MvPolynomial (Var n) k)
    (hp : ∀ i j g, eval (entries g.val) (p i j) = LinearMap.toMatrixAlgEquiv' (ρ g) i j) :
    ∃ D, ∀ d ≥ D, ∃ φ : tensorImage n d k →ₐ[k] Module.End k (Fin m → k),
      ∀ g, φ ((groupTensor n d k).rangeRestrict (MonoidAlgebra.of _ _ g)) = ρ g := by
  choose D hD using fun a : Fin m × Fin m => polynomial_linear (p a.1 a.2)
  refine ⟨Finset.univ.sup D, fun d hd => ?_⟩
  choose L hL using fun a : Fin m × Fin m =>
    hD a d (le_trans (Finset.le_sup (f := D) (Finset.mem_univ a)) hd)
  let T := groupTensor n d k
  let R := MonoidAlgebra.lift k (Module.End k (Fin m → k)) _ ρ
  let M : Module.End k (Fin m → k) →ₗ[k] Mat m k := LinearMap.toMatrixAlgEquiv'.toLinearMap
  have hR (g : GL (Fin n) k) : R (MonoidAlgebra.of _ _ g) = ρ g :=
    MonoidAlgebra.lift_of ρ g
  have hv (x) (a : Fin m × Fin m) : L a (T x) = M (R x) a.1 a.2 := by
    induction x using MonoidAlgebra.induction_on with
    | of g => rw [hR, show T _ = universal n k d g.val from groupTensor_of d g, hL, hp]; rfl
    | add x y hx hy => simp [map_add, Matrix.add_apply, hx, hy]
    | smul r x hx => simp [map_smul, Matrix.smul_apply, hx]
  have hk : ∀ x, x ∈ RingHom.ker T.toRingHom → R x = 0 := by
    intro x hx
    change T x = 0 at hx
    apply LinearMap.toMatrixAlgEquiv'.injective
    ext i j
    have h := hv x (i,j)
    rw [hx, map_zero] at h
    exact h.symm
  let T' := T.rangeRestrict
  have hk' : ∀ x, x ∈ RingHom.ker T'.toRingHom → R x = 0 := by
    intro x hx
    apply hk x
    have hzero : T' x = 0 := hx
    exact congrArg Subtype.val hzero
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := T') T.rangeRestrict_surjective
  let φ := (Ideal.Quotient.liftₐ (RingHom.ker T'.toRingHom) R hk').comp e.symm.toAlgHom
  refine ⟨φ, fun g => ?_⟩
  let x := MonoidAlgebra.of k (GL (Fin n) k) g
  have hx : e.symm (T' x) = Ideal.Quotient.mk (RingHom.ker T'.toRingHom) x :=
    Ideal.quotientKerAlgEquivOfSurjective_symm_apply T.rangeRestrict_surjective x
  change (Ideal.Quotient.liftₐ (RingHom.ker T'.toRingHom) R hk') (e.symm (T' x)) = ρ g
  rw [hx]
  exact hR g

lemma polynomial_rep_iso [CharZero k] {m l : ℕ}
    (ρ : MatrixRepresentation k n m) (σ : MatrixRepresentation k n l)
    (p : Fin m → Fin m → MvPolynomial (Var n) k)
    (q : Fin l → Fin l → MvPolynomial (Var n) k)
    (hp : ∀ i j g, eval (entries g.val) (p i j) = LinearMap.toMatrixAlgEquiv' (ρ g) i j)
    (hq : ∀ i j g, eval (entries g.val) (q i j) = LinearMap.toMatrixAlgEquiv' (σ g) i j)
    (h : ∀ g, LinearMap.trace k (Fin m → k) (ρ g) = LinearMap.trace k (Fin l → k) (σ g)) :
    ∃ e : (Fin m → k) ≃ₗ[k] (Fin l → k), ∀ g x, e (ρ g x) = σ g (e x) := by
  obtain ⟨Dρ, hρ⟩ := factor_polynomial ρ p hp
  obtain ⟨Dσ, hσ⟩ := factor_polynomial σ q hq
  let d := max Dρ Dσ
  obtain ⟨φ,hφ⟩ := hρ d (le_max_left _ _)
  obtain ⟨ψ,hψ⟩ := hσ d (le_max_right _ _)
  let A := tensorImage n d k
  let T := (groupTensor n d k).rangeRestrict
  let V := Fin m → k
  let W := Fin l → k
  have : IsSemisimpleRing A := semisimple_tensorImage n d k
  let : Module A V := Module.compHom V φ.toRingHom
  let : Module A W := Module.compHom W ψ.toRingHom
  have : IsScalarTower k A V := IsScalarTower.of_algebraMap_smul fun r v => by
    change φ (algebraMap k A r) v = r • v
    rw [φ.commutes]
    rfl
  have : IsScalarTower k A W := IsScalarTower.of_algebraMap_smul fun r w => by
    change ψ (algebraMap k A r) w = r • w
    rw [ψ.commutes]
    rfl
  have hV (a : A) : moduleChar k V a = LinearMap.trace k V (φ a) := rfl
  have hW (a : A) : moduleChar k W a = LinearMap.trace k W (ψ a) := rfl
  have hh (a : A) : moduleChar k V a = moduleChar k W a := by
    rw [hV, hW]
    obtain ⟨x,rfl⟩ := (groupTensor n d k).rangeRestrict_surjective a
    change LinearMap.trace k V (φ (T x)) = LinearMap.trace k W (ψ (T x))
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [show φ (T _) = ρ g from hφ g, show ψ (T _) = σ g from hψ g]
      exact h g
    | add x y hx hy => simp [map_add, hx, hy]
    | smul r x hx => simp [map_smul, hx]
  obtain ⟨e⟩ := semisimple_character_iso hh
  refine ⟨e.restrictScalars k, fun g x => ?_⟩
  have he := e.map_smul (T (MonoidAlgebra.of _ _ g)) x
  change e (φ (T (MonoidAlgebra.of _ _ g)) x) = ψ (T (MonoidAlgebra.of _ _ g)) (e x) at he
  rw [show φ (T (MonoidAlgebra.of _ _ g)) = ρ g from hφ g,
      show ψ (T (MonoidAlgebra.of _ _ g)) = σ g from hψ g] at he
  exact he

lemma solve [CharZero k] {m l : ℕ} (ρ : MatrixRepresentation k n m) (σ : MatrixRepresentation k n l)
    (hρ : IsAlgebraic ρ) (hσ : IsAlgebraic σ)
    (h : ∃ e : (Fin m → k) ≃ₗ[k] (Fin l → k), ∀ (d : Fin n → kˣ) (x : Fin m → k),
      e (ρ (diagonalInclusion k n d) x) = σ (diagonalInclusion k n d) (e x)) :
    ∃ e : (Fin m → k) ≃ₗ[k] (Fin l → k), ∀ g x, e (ρ g x) = σ g (e x) := by
  obtain ⟨r,hr⟩ := hρ
  obtain ⟨s,hs⟩ := hσ
  obtain ⟨e,he⟩ := h
  let R := max r s
  let ρ' := detTwist R ρ
  let σ' := detTwist R σ
  choose p hp using polynomial_detTwist (R := R) (le_max_left r s) hr
  choose q hq using polynomial_detTwist (R := R) (le_max_right r s) hs
  have he' (d : Fin n → kˣ) (x : Fin m → k) :
      e (ρ' (diagonalInclusion k n d) x) = σ' (diagonalInclusion k n d) (e x) := by
    change e ((diagonalInclusion k n d).val.det ^ R • ρ (diagonalInclusion k n d) x) =
      (diagonalInclusion k n d).val.det ^ R • σ (diagonalInclusion k n d) (e x)
    rw [e.map_smul, he]
  have hdiag (d : Fin n → kˣ) :
      LinearMap.trace k (Fin m → k) (ρ' (diagonalInclusion k n d)) =
        LinearMap.trace k (Fin l → k) (σ' (diagonalInclusion k n d)) := by
    have hc : e.conj (ρ' (diagonalInclusion k n d)) = σ' (diagonalInclusion k n d) := by
      apply LinearMap.ext
      intro x
      change e (ρ' (diagonalInclusion k n d) (e.symm x)) = σ' (diagonalInclusion k n d) x
      rw [he', e.apply_symm_apply]
    rw [← hc, LinearMap.trace_conj']
  obtain ⟨u,hu⟩ := polynomial_rep_iso ρ' σ' p q hp hq
    (rep_trace_of_restriction ρ' σ' p q hp hq hdiag)
  refine ⟨u, fun g x => ?_⟩
  have hux := hu g x
  change u (g.val.det ^ R • ρ g x) = g.val.det ^ R • σ g (u x) at hux
  rw [u.map_smul] at hux
  exact (smul_right_injective _ (pow_ne_zero _ g.det_ne_zero)) hux

end Representations

end OMA.MO466231Proof

theorem OMA.solution : type_of% @OMA.S_mo_466231.main := by
  intro k _ _ n m l ρ σ hρ hσ h
  exact OMA.MO466231Proof.solve ρ σ hρ hσ h
