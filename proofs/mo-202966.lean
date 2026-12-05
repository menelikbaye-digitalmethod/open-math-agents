import OMAStatements.S_mo_202966

namespace SolPB202966

abbrev F := ZMod 103

instance : Fact (Nat.Prime 103) := ⟨by decide⟩

private def addList (u v : List ℕ) : List ℕ := List.zipWith (fun a b => (a + b) % 103) u v

private def scaleList (a : ℕ) (u : List ℕ) : List ℕ := u.map fun b => (a * b) % 103

private def shift (f u : List ℕ) : List ℕ :=
  match u with
  | [] => []
  | a :: xs => addList (xs ++ [0]) (scaleList (103 - a % 103) f)

private def mulList (f u v : List ℕ) : List ℕ :=
  v.foldl (fun w a => addList (shift f w) (scaleList a u)) (List.replicate f.length 0)

private def frob (f a : List ℕ) : List ℕ :=
  let a2 := mulList f a a
  let a4 := mulList f a2 a2
  let a8 := mulList f a4 a4
  let a16 := mulList f a8 a8
  let a32 := mulList f a16 a16
  let a64 := mulList f a32 a32
  mulList f a64 (mulList f a32 (mulList f a4 (mulList f a2 a)))

section ModularArithmetic

variable {R : Type*} [CommRing R]

private def value (φ : F →+* R) (x : R) : List ℕ → R
  | [] => 0
  | a :: xs => φ (a : F) * x ^ xs.length + value φ x xs

private lemma length_addList {u v : List ℕ} (h : u.length = v.length) :
    (addList u v).length = u.length := by
  simp [addList, h]

private lemma length_scaleList (a : ℕ) (u : List ℕ) :
    (scaleList a u).length = u.length := by
  simp [scaleList]

private lemma value_addList (φ : F →+* R) (x : R) {u v : List ℕ}
    (h : u.length = v.length) : value φ x (addList u v) = value φ x u + value φ x v := by
  induction u generalizing v with
  | nil => simp [addList, value, List.eq_nil_of_length_eq_zero h.symm]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      have h' : u.length = v.length := by simpa using h
      change value φ x (((a + b) % 103) :: addList u v) =
        value φ x (a :: u) + value φ x (b :: v)
      simp only [value, length_addList h', ← h', ZMod.natCast_mod, Nat.cast_add, map_add, ih h']
      ring

private lemma value_scaleList (φ : F →+* R) (x : R) (a : ℕ) (u : List ℕ) :
    value φ x (scaleList a u) = φ (a : F) * value φ x u := by
  induction u with
  | nil => simp [scaleList, value]
  | cons b u ih =>
    change value φ x ((a * b) % 103 :: scaleList a u) = φ (a : F) * value φ x (b :: u)
    simp only [value, length_scaleList, ZMod.natCast_mod, Nat.cast_mul, map_mul, ih]
    ring

private lemma value_zero (φ : F →+* R) (x : R) (n : ℕ) :
    value φ x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

private lemma value_append_zero (φ : F →+* R) (x : R) (u : List ℕ) :
    value φ x (u ++ [0]) = x * value φ x u := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    simp only [List.cons_append, value, List.length_append, List.length_singleton, ih, pow_succ]
    ring

private lemma value_pad (φ : F →+* R) (x : R) (n : ℕ) (u : List ℕ) :
    value φ x (List.replicate n 0 ++ u) = value φ x u := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

private lemma negRep (a : ℕ) : ((103 - a % 103 : ℕ) : F) = -(a : F) := by
  rw [Nat.cast_sub (Nat.mod_lt _ (by decide : 0 < 103)).le, ZMod.natCast_mod]
  have hp : ((103 : ℕ) : F) = 0 := by decide
  rw [hp, zero_sub]

private lemma length_shift {f u : List ℕ} (hu : u.length = f.length) :
    (shift f u).length = f.length := by
  cases u with
  | nil => simpa [shift] using hu
  | cons a u =>
    have he : (u ++ [0]).length = (scaleList (103 - a % 103) f).length := by
      simpa [length_scaleList] using hu
    rw [shift, length_addList he, he, length_scaleList]

private lemma value_shift (φ : F →+* R) (x : R) {f u : List ℕ}
    (hx : x ^ f.length = -value φ x f) (hu : u.length = f.length) :
    value φ x (shift f u) = x * value φ x u := by
  cases u with
  | nil => simp [shift, value]
  | cons a u =>
    have he : (u ++ [0]).length = (scaleList (103 - a % 103) f).length := by
      simpa [length_scaleList] using hu
    rw [shift, value_addList φ x he, value_append_zero, value_scaleList, negRep, map_neg, value]
    change u.length + 1 = f.length at hu
    rw [← hu, pow_succ] at hx
    have hv : value φ x f = -(x ^ u.length * x) := by rw [hx, neg_neg]
    rw [hv]
    ring

private lemma length_update {f u w : List ℕ} (hu : u.length = f.length) (hw : w.length = f.length)
    (a : ℕ) : (addList (shift f w) (scaleList a u)).length = f.length := by
  rw [length_addList (by rw [length_shift hw, length_scaleList, hu]), length_shift hw]

private lemma length_mulList {f u v : List ℕ} (hu : u.length = f.length) :
    (mulList f u v).length = f.length := by
  have h (w : List ℕ) (hw : w.length = f.length) :
      (v.foldl (fun w a => addList (shift f w) (scaleList a u)) w).length = f.length := by
    induction v generalizing w with
    | nil => exact hw
    | cons a v ih => exact ih _ (length_update hu hw a)
  exact h _ (List.length_replicate ..)

private lemma value_mulList (φ : F →+* R) (x : R) {f u v : List ℕ}
    (hx : x ^ f.length = -value φ x f) (hu : u.length = f.length) :
    value φ x (mulList f u v) = value φ x u * value φ x v := by
  have h (w : List ℕ) (hw : w.length = f.length) :
      value φ x (v.foldl (fun w a => addList (shift f w) (scaleList a u)) w) =
        value φ x w * x ^ v.length + value φ x u * value φ x v := by
    induction v generalizing w with
    | nil => simp [value]
    | cons a v ih =>
      have he : (shift f w).length = (scaleList a u).length := by
        rw [length_shift hw, length_scaleList, hu]
      simp only [List.foldl_cons, ih _ (length_update hu hw a), value_addList φ x he,
        value_shift φ x hx hw, value_scaleList, List.length_cons, pow_succ, value]
      ring
  unfold mulList
  rw [h _ (List.length_replicate ..), value_zero, zero_mul, zero_add]

private lemma value_frob (φ : F →+* R) (x : R) {f u : List ℕ}
    (hx : x ^ f.length = -value φ x f) (hu : u.length = f.length) :
    value φ x (frob f u) = (value φ x u) ^ 103 := by
  let a2 := mulList f u u
  let a4 := mulList f a2 a2
  let a8 := mulList f a4 a4
  let a16 := mulList f a8 a8
  let a32 := mulList f a16 a16
  let a64 := mulList f a32 a32
  have h2 : a2.length = f.length := length_mulList hu
  have h4 : a4.length = f.length := length_mulList h2
  have h8 : a8.length = f.length := length_mulList h4
  have h16 : a16.length = f.length := length_mulList h8
  have h32 : a32.length = f.length := length_mulList h16
  have h64 : a64.length = f.length := length_mulList h32
  change value φ x (mulList f a64 (mulList f a32 (mulList f a4 (mulList f a2 u)))) = _
  rw [value_mulList (v := mulList f a32 (mulList f a4 (mulList f a2 u))) φ x hx h64,
    value_mulList (v := mulList f a4 (mulList f a2 u)) φ x hx h32,
    value_mulList (v := mulList f a2 u) φ x hx h4,
    value_mulList (v := u) φ x hx h2]
  have e64 : value φ x a64 = value φ x a32 * value φ x a32 := value_mulList φ x hx h32
  have e32 : value φ x a32 = value φ x a16 * value φ x a16 := value_mulList φ x hx h16
  have e16 : value φ x a16 = value φ x a8 * value φ x a8 := value_mulList φ x hx h8
  have e8 : value φ x a8 = value φ x a4 * value φ x a4 := value_mulList φ x hx h4
  have e4 : value φ x a4 = value φ x a2 * value φ x a2 := value_mulList φ x hx h2
  have e2 : value φ x a2 = value φ x u * value φ x u := value_mulList φ x hx hu
  rw [e64, e32, e16, e8, e4, e2]
  ring

end ModularArithmetic

end SolPB202966

namespace SolPB202966

open Polynomial OMA.S_mo_202966

private lemma sum_rotate (s : Multiset ℂ) (c u : ℂ) :
    (s.map (rotate c u)).sum = u * s.sum + (s.card : ℂ) * ((1 - u) * c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih, rotate]
    ring

private lemma center_fixed {p : ℂ[X]} (hp : 0 < p.natDegree) {c u : ℂ} (hu : u ≠ 1)
    (h : p.roots.map (rotate c u) = p.roots) : c = centroid p := by
  have hs : p.Splits := IsAlgClosed.splits p
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  have hd : (p.natDegree : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsum : (p.natDegree : ℂ) * c = p.roots.sum := by
    have he := congrArg Multiset.sum h
    rw [sum_rotate, ← hs.natDegree_eq_card_roots] at he
    apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hu))
    linear_combination he
  unfold centroid
  apply (eq_div_iff (mul_ne_zero hd hl)).mpr
  rw [hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff]
  linear_combination p.leadingCoeff * hsum

private lemma comp_linear_coeff (p : ℂ[X]) (u : ℂ) (j : ℕ) :
    (p.comp (C u * X)).coeff j = p.coeff j * u ^ j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
    by_cases h : n = j
    · subst j
      simp
    · simp [coeff_monomial, h]

private lemma affine_product {p : ℂ[X]} (a b : ℂ) (ha : a ≠ 0) :
    p.comp (C a * X + C b) = C (p.leadingCoeff * a ^ p.natDegree) *
      (p.roots.map (fun z => X - C (a⁻¹ * (z - b)))).prod := by
  have hs : p.Splits := IsAlgClosed.splits p
  have hl (z : ℂ) : (X - C z).comp (C a * X + C b) = C a * (X - C (a⁻¹ * (z - b))) := by
    rw [sub_comp, X_comp, C_comp, mul_sub, ← C_mul, ← mul_assoc, mul_inv_cancel₀ ha,
      one_mul, C_sub]
    abel
  calc
    p.comp (C a * X + C b) =
        (compRingHom (C a * X + C b))
          (C p.leadingCoeff * (p.roots.map fun z => X - C z).prod) := by
      exact congrArg (fun q : ℂ[X] => q.comp (C a * X + C b)) hs.eq_prod_roots
    _ = _ := by
      simp only [map_mul, coe_compRingHom_apply, C_comp, map_multiset_prod, Multiset.map_map,
        Function.comp_def, hl, Multiset.prod_map_mul]
      rw [Multiset.map_const', Multiset.prod_replicate, ← C_pow, ← hs.natDegree_eq_card_roots,
        ← mul_assoc, ← C_mul]

private lemma undo (c u z : ℂ) (hu : u ≠ 0) : rotate c u (rotate c u⁻¹ z) = z := by
  calc
    _ = c + (u * u⁻¹) * (z - c) := by unfold rotate; ring
    _ = z := by rw [mul_inv_cancel₀ hu]; ring

private lemma cov_iff_roots (p : ℂ[X]) (hp : p ≠ 0) (c u : ℂ) (hu : u ≠ 0) :
    p.comp (C u * X + C ((1 - u) * c)) = C (u ^ p.natDegree) * p ↔
      p.roots.map (rotate c u) = p.roots := by
  have hs : p.Splits := IsAlgClosed.splits p
  have hinv (z : ℂ) : u⁻¹ * (z - (1 - u) * c) = rotate c u⁻¹ z := by
    unfold rotate
    calc
      _ = (u⁻¹ * u) * c + u⁻¹ * (z - c) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hu, one_mul]
  have hprod : p.comp (C u * X + C ((1 - u) * c)) =
      C (p.leadingCoeff * u ^ p.natDegree) *
        ((p.roots.map (rotate c u⁻¹)).map (fun z => X - C z)).prod := by
    simpa only [hinv, Multiset.map_map, Function.comp_def] using
      affine_product (p := p) u ((1 - u) * c) hu
  have hr : (C (u ^ p.natDegree) * p) =
      C (p.leadingCoeff * u ^ p.natDegree) * (p.roots.map (fun z => X - C z)).prod := by
    calc
      _ = C (u ^ p.natDegree) *
          (C p.leadingCoeff * (p.roots.map (fun z => X - C z)).prod) :=
        congrArg (fun q => C (u ^ p.natDegree) * q) hs.eq_prod_roots
      _ = _ := by rw [← mul_assoc, ← C_mul, mul_comm (u ^ p.natDegree)]
  rw [hprod, hr]
  have hne : p.leadingCoeff * u ^ p.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hu)
  have hCanc : ∀ s t : Multiset ℂ, C (p.leadingCoeff * u ^ p.natDegree) *
      (s.map (fun z => X - C z)).prod =
      C (p.leadingCoeff * u ^ p.natDegree) * (t.map (fun z => X - C z)).prod ↔ s = t := by
    intro s t
    constructor
    · intro he
      have he' := congrArg Polynomial.roots he
      simpa only [roots_C_mul _ hne, roots_multiset_prod_X_sub_C] using he'
    · rintro rfl
      rfl
  rw [hCanc]
  constructor <;> intro he
  · have hh := congrArg (fun s : Multiset ℂ => s.map (rotate c u)) he
    simpa [Multiset.map_map, Function.comp_def, undo c u _ hu, eq_comm] using hh
  · have huv (z : ℂ) : rotate c u⁻¹ (rotate c u z) = z := by
      simpa only [inv_inv] using undo c u⁻¹ z (inv_ne_zero hu)
    have hh := congrArg (fun s : Multiset ℂ => s.map (rotate c u⁻¹)) he
    simpa [Multiset.map_map, Function.comp_def, huv] using hh.symm

private lemma translation_cov (p : ℂ[X]) (c u : ℂ) :
    p.comp (C u * X + C ((1 - u) * c)) = C (u ^ p.natDegree) * p ↔
      (p.comp (X + C c)).comp (C u * X) = C (u ^ p.natDegree) * (p.comp (X + C c)) := by
  let shift : ℂ[X] := X + C c
  have hshift : (C u * X + C ((1 - u) * c)).comp shift = shift.comp (C u * X) := by
    simp only [shift, add_comp, mul_comp, X_comp, C_comp, C_mul, C_sub, C_1, sub_comp, one_comp]
    ring
  have hinv : shift.comp (X - C c) = X := by simp [shift, add_comp, X_comp, C_comp]
  constructor
  · intro h
    have he := congrArg (fun q : ℂ[X] => q.comp shift) h
    rw [comp_assoc, hshift, ← comp_assoc, mul_comp, C_comp] at he
    exact he
  · intro h
    have h' : (p.comp (C u * X + C ((1 - u) * c))).comp shift =
        (C (u ^ p.natDegree) * p).comp shift := by
      rw [comp_assoc, hshift, ← comp_assoc, mul_comp, C_comp]
      exact h
    have he := congrArg (fun q : ℂ[X] => q.comp (X - C c)) h' 
    simpa only [comp_assoc, hinv, comp_X] using he

private lemma rotation_test (p : ℂ[X]) (hp : 0 < p.natDegree) (c u : ℂ) (hu : u ≠ 0) :
    (p.roots.map (rotate c u) = p.roots ↔
      u = 1 ∨ c = centroid p ∧ (∀ j : ℕ,
        (p.comp (X + C c)).coeff j ≠ 0 → u ^ j = u ^ p.natDegree)) := by
  have hcov := (cov_iff_roots p (ne_zero_of_natDegree_gt hp) c u hu).symm.trans
    (translation_cov p c u)
  constructor
  · intro h
    by_cases hu' : u = 1
    · exact Or.inl hu'
    refine Or.inr ⟨center_fixed hp hu' h, ?_⟩
    intro j hj
    have he := congrArg (fun q : ℂ[X] => q.coeff j) (hcov.mp h)
    rw [comp_linear_coeff, coeff_C_mul, mul_comm (u ^ p.natDegree)] at he
    exact mul_left_cancel₀ hj he
  · rintro (rfl | ⟨_, h⟩)
    · have hId : rotate c 1 = id := by
        funext z
        simp [rotate]
      rw [hId, Multiset.map_id]
    apply hcov.mpr
    ext j
    rw [comp_linear_coeff, coeff_C_mul, mul_comm (u ^ p.natDegree)]
    by_cases hj : (p.comp (X + C c)).coeff j = 0
    · simp [hj]
    · rw [h j hj]


open Polynomial OMA.S_mo_202966

private lemma degree_le (R : Type*) [Semiring R] [Nontrivial R] (l : List ℕ) :
    (fromCoeffs R l).natDegree ≤ l.length - 1 := by
  induction l with
  | nil => simp [fromCoeffs]
  | cons a l ih =>
    simp only [fromCoeffs, List.length_cons, Nat.add_sub_cancel]
    refine natDegree_add_le_of_degree_le ?_ (ih.trans (Nat.sub_le ..))
    exact (natDegree_C_mul_le _ _).trans (by simp)

private lemma coeffs_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (l : List ℕ) :
    (fromCoeffs R l).map f = fromCoeffs S l := by
  induction l with
  | nil => simp [fromCoeffs]
  | cons a l ih => simp [fromCoeffs, ih]

private lemma degree_source (R : Type*) [Semiring R] [Nontrivial R] (h : (8589934592 : R) ≠ 0) :
    (fromCoeffs R coefficients).natDegree = 34 := by
  apply le_antisymm (degree_le R coefficients)
  apply le_natDegree_of_ne_zero
  have h₁ : (fromCoeffs R coefficients).coeff 34 = (8589934592 : R) := by
    simp [coefficients, fromCoeffs]
  exact h₁ ▸ h

private lemma source_top (R : Type*) [Semiring R] :
    (fromCoeffs R coefficients).coeff 34 = (8589934592 : R) ∧
      (fromCoeffs R coefficients).coeff 33 = (150323855360 : R) ∧
      (fromCoeffs R coefficients).coeff 31 = (11025181048833 : R) := by
  simp [coefficients, fromCoeffs]

private lemma primitive_source : (fromCoeffs ℤ coefficients).IsPrimitive := by
  intro a ha
  have h₁ := (C_dvd_iff_dvd_coeff _ _).mp ha 34
  have h₂ := (C_dvd_iff_dvd_coeff _ _).mp ha 31
  rw [(source_top ℤ).1] at h₁
  rw [(source_top ℤ).2.2] at h₂
  have hc : IsCoprime (8589934592 : ℤ) 11025181048833 := by
    refine ⟨5512590523133, -4294967295, ?_⟩
    norm_num
  exact hc.isUnit_of_dvd' h₁ h₂

private noncomputable def shiftedCoeff {R : Type*} [CommRing R] (c : R) (k : ℕ) : List ℕ → R
  | [] => 0
  | a :: xs => (if k ≤ xs.length then (a : R) * (xs.length.choose k : R) *
      c ^ (xs.length - k) else 0) + shiftedCoeff c k xs

private lemma comp_coeff_from (R : Type*) [CommRing R] (c : R) (l : List ℕ) (k : ℕ) :
    ((fromCoeffs R l).comp (X + C c)).coeff k = shiftedCoeff c k l := by
  induction l with
  | nil => simp [fromCoeffs, shiftedCoeff]
  | cons a l ih =>
    simp only [fromCoeffs, add_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add,
      coeff_C_mul, coeff_X_add_C_pow, shiftedCoeff, ih]
    by_cases h : k ≤ l.length
    · simp [h, mul_comm, mul_left_comm]
    · simp [h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

private lemma source_centered :
    centroid (fromCoeffs ℂ coefficients) = (-35 : ℂ) / 68 ∧
      ((fromCoeffs ℂ coefficients).comp (X + C ((-35 : ℂ) / 68))).coeff 32 =
        (3943316848640 : ℂ) / 17 ∧
      ((fromCoeffs ℂ coefficients).comp (X + C ((-35 : ℂ) / 68))).coeff 31 =
        (56534654517537 : ℂ) / 289 := by
  have hd := degree_source ℂ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold centroid leadingCoeff nextCoeff
    rw [hd]
    norm_num [(source_top ℂ).1, (source_top ℂ).2.1]
  · rw [comp_coeff_from]
    norm_num [coefficients, shiftedCoeff, Nat.choose]
  · rw [comp_coeff_from]
    norm_num [coefficients, shiftedCoeff, Nat.choose]

private lemma source_asymmetry (c u : ℂ) (hu : u ≠ 0)
    (h : (fromCoeffs ℂ coefficients).roots.map (rotate c u) = (fromCoeffs ℂ coefficients).roots) :
    u = 1 := by
  let p := fromCoeffs ℂ coefficients
  have hd : p.natDegree = 34 := degree_source ℂ (by norm_num)
  rcases (rotation_test p (by rw [hd]; decide) c u hu).mp h with h | ⟨hc, h⟩
  · exact h
  have he := source_centered
  have h₃₂ : u ^ 32 = u ^ 34 := by
    rw [← hd]
    apply h
    rw [hc, show p = fromCoeffs ℂ coefficients from rfl, he.1, he.2.1]
    norm_num
  have h₃₁ : u ^ 31 = u ^ 34 := by
    rw [← hd]
    apply h
    rw [hc, show p = fromCoeffs ℂ coefficients from rfl, he.1, he.2.2]
    norm_num
  have h31_32 : u ^ 31 = u ^ 32 := h₃₁.trans h₃₂.symm
  have hprod : u ^ 31 * 1 = u ^ 31 * u :=
    (mul_one _).trans (h31_32.trans (pow_succ u 31))
  exact (mul_left_cancel₀ (pow_ne_zero _ hu) hprod).symm

private def modulusCoeffs : List ℕ :=
  [69, 34, 5, 70, 25, 92, 68, 43, 41, 50, 38, 100, 84, 48, 21, 33, 100, 0, 101, 37, 5, 12, 88, 87, 56, 24, 89, 45, 57, 71, 58, 65, 87, 96]

private def residues : Fin 35 → List ℕ := ![
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [101, 35, 16, 19, 30, 83, 5, 22, 51, 4, 81, 34, 0, 95, 57, 29, 26, 5, 2, 29, 48, 2, 0, 37, 90, 63, 25, 91, 37, 18, 56, 84, 5, 72],
  [89, 65, 18, 94, 97, 35, 60, 58, 88, 100, 61, 23, 75, 77, 34, 74, 83, 74, 24, 37, 38, 68, 20, 84, 15, 82, 21, 5, 67, 45, 41, 16, 60, 54],
  [57, 16, 18, 86, 93, 73, 71, 46, 44, 77, 64, 45, 37, 65, 68, 92, 70, 100, 18, 89, 76, 68, 69, 94, 46, 60, 56, 88, 30, 50, 13, 13, 71, 39],
  [46, 10, 43, 25, 59, 36, 16, 26, 50, 56, 91, 94, 22, 82, 93, 8, 35, 51, 27, 101, 14, 93, 73, 76, 48, 43, 32, 65, 97, 67, 7, 86, 63, 8],
  [6, 9, 50, 82, 69, 44, 54, 10, 0, 43, 84, 62, 2, 94, 6, 14, 89, 94, 83, 6, 12, 6, 88, 100, 74, 53, 102, 100, 85, 50, 101, 85, 59, 2],
  [53, 100, 23, 0, 2, 37, 5, 42, 62, 88, 31, 52, 102, 80, 78, 56, 57, 50, 102, 47, 59, 47, 90, 83, 44, 69, 53, 65, 61, 62, 35, 89, 1, 1],
  [96, 70, 18, 10, 27, 45, 44, 92, 21, 54, 49, 70, 51, 9, 39, 77, 41, 9, 96, 39, 7, 86, 21, 42, 94, 97, 77, 94, 82, 62, 102, 36, 48, 49],
  [11, 28, 7, 27, 59, 33, 77, 62, 72, 46, 55, 40, 21, 58, 45, 88, 70, 32, 49, 85, 40, 10, 3, 24, 17, 27, 98, 94, 70, 38, 75, 81, 71, 37],
  [25, 76, 13, 76, 14, 40, 61, 43, 11, 87, 62, 97, 70, 96, 58, 70, 5, 63, 12, 73, 57, 100, 57, 44, 82, 95, 16, 67, 7, 78, 6, 102, 76, 29],
  [18, 24, 97, 15, 49, 28, 44, 59, 37, 100, 99, 60, 98, 90, 33, 8, 0, 55, 95, 100, 36, 68, 58, 88, 37, 100, 2, 99, 21, 35, 62, 67, 77, 44],
  [19, 51, 83, 100, 42, 28, 53, 81, 54, 6, 51, 61, 63, 39, 91, 35, 12, 40, 76, 99, 27, 42, 29, 66, 62, 23, 2, 50, 17, 11, 33, 6, 13, 53],
  [28, 70, 28, 61, 22, 28, 27, 55, 78, 30, 62, 11, 32, 13, 43, 76, 65, 19, 60, 70, 64, 46, 83, 30, 81, 49, 95, 85, 66, 82, 73, 67, 43, 68],
  [95, 57, 34, 8, 59, 86, 99, 8, 54, 82, 32, 57, 101, 76, 17, 35, 43, 51, 85, 88, 1, 60, 9, 82, 22, 16, 7, 98, 2, 94, 76, 42, 46, 11],
  [67, 14, 65, 19, 91, 59, 85, 0, 12, 55, 5, 16, 93, 20, 29, 11, 68, 94, 25, 25, 74, 52, 85, 15, 75, 81, 22, 4, 84, 0, 4, 66, 85, 9],
  [10, 60, 15, 54, 92, 44, 71, 25, 86, 47, 32, 29, 2, 19, 30, 48, 17, 34, 63, 34, 47, 50, 24, 6, 15, 23, 43, 100, 11, 6, 29, 100, 43, 39],
  [35, 26, 37, 96, 60, 35, 32, 72, 77, 7, 6, 66, 93, 91, 46, 96, 98, 57, 65, 31, 18, 76, 35, 84, 91, 29, 63, 39, 50, 63, 35, 92, 95, 52],
  [56, 68, 88, 48, 30, 57, 19, 67, 47, 6, 20, 35, 73, 79, 56, 95, 75, 97, 67, 28, 17, 7, 65, 99, 96, 37, 26, 32, 27, 85, 65, 63, 46, 70],
  [48, 25, 35, 17, 28, 22, 63, 24, 69, 38, 10, 10, 67, 35, 33, 10, 38, 26, 86, 17, 34, 30, 9, 75, 10, 9, 99, 13, 23, 45, 37, 1, 12, 27],
  [61, 8, 10, 52, 50, 33, 12, 39, 55, 14, 62, 66, 14, 80, 9, 22, 22, 74, 58, 56, 1, 16, 78, 101, 4, 22, 17, 43, 68, 100, 52, 84, 13, 35],
  [47, 56, 36, 18, 26, 25, 70, 63, 73, 30, 4, 12, 42, 16, 70, 24, 75, 17, 51, 71, 94, 95, 86, 52, 38, 28, 40, 36, 10, 58, 72, 82, 45, 67],
  [87, 49, 30, 73, 53, 8, 66, 28, 65, 33, 91, 93, 32, 7, 8, 7, 8, 86, 48, 43, 54, 13, 25, 64, 75, 6, 52, 98, 84, 18, 88, 87, 29, 37],
  [70, 8, 94, 47, 3, 9, 97, 26, 44, 35, 46, 100, 99, 46, 58, 35, 41, 48, 82, 69, 80, 85, 67, 80, 78, 3, 97, 75, 32, 62, 5, 32, 12, 32],
  [83, 25, 45, 80, 88, 66, 4, 17, 95, 61, 22, 35, 47, 18, 51, 23, 35, 35, 47, 22, 86, 65, 13, 49, 25, 9, 14, 1, 34, 90, 22, 70, 32, 53],
  [101, 31, 37, 35, 49, 57, 44, 10, 100, 71, 94, 29, 43, 14, 62, 35, 64, 41, 39, 61, 63, 73, 85, 63, 62, 47, 69, 5, 5, 25, 67, 15, 92, 85],
  [51, 78, 6, 56, 75, 77, 24, 37, 27, 88, 11, 24, 10, 0, 26, 29, 79, 12, 87, 21, 57, 13, 24, 86, 8, 37, 78, 31, 33, 37, 87, 76, 90, 52],
  [0, 22, 28, 32, 31, 1, 59, 64, 57, 12, 92, 84, 57, 9, 10, 64, 25, 76, 28, 84, 12, 28, 67, 5, 4, 83, 58, 72, 33, 67, 55, 23, 59, 40],
  [1, 61, 78, 76, 25, 21, 0, 2, 19, 12, 5, 15, 94, 39, 69, 75, 19, 71, 48, 32, 100, 57, 6, 91, 49, 12, 54, 83, 91, 24, 67, 45, 26, 92],
  [35, 46, 8, 29, 98, 35, 99, 98, 7, 64, 23, 20, 81, 48, 65, 102, 32, 37, 27, 49, 29, 89, 97, 29, 68, 99, 47, 32, 44, 1, 84, 85, 78, 4],
  [44, 17, 72, 51, 72, 73, 89, 90, 63, 35, 12, 57, 80, 47, 45, 53, 48, 91, 36, 95, 10, 32, 94, 20, 8, 63, 18, 82, 50, 96, 24, 30, 15, 0],
  [73, 49, 3, 92, 74, 47, 34, 84, 36, 88, 60, 47, 45, 51, 43, 79, 5, 62, 69, 36, 33, 54, 37, 70, 51, 88, 44, 12, 29, 102, 15, 52, 57, 57],
  [45, 30, 23, 41, 19, 90, 81, 94, 99, 37, 22, 4, 77, 36, 24, 17, 30, 84, 61, 100, 52, 32, 21, 82, 89, 3, 97, 42, 82, 17, 3, 91, 50, 58],
  [5, 88, 49, 10, 9, 93, 12, 89, 86, 69, 97, 66, 99, 14, 15, 67, 27, 73, 37, 13, 95, 37, 14, 85, 48, 59, 0, 67, 60, 84, 37, 45, 49, 57],
  [85, 70, 29, 16, 53, 97, 71, 12, 12, 73, 9, 31, 32, 2, 31, 94, 40, 96, 101, 1, 7, 48, 13, 54, 42, 30, 21, 89, 53, 79, 17, 44, 86, 40],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]

private def inverse2 : List ℕ :=
  [28, 96, 14, 29, 40, 68, 27, 41, 47, 90, 77, 76, 1, 42, 43, 91, 88, 34, 39, 21, 54, 82, 7, 17, 92, 79, 102, 50, 88, 91, 91, 73, 28, 20]

private def inverse17 : List ℕ :=
  [80, 58, 58, 26, 71, 21, 31, 66, 33, 48, 4, 82, 70, 65, 40, 6, 64, 9, 7, 14, 31, 80, 51, 66, 61, 97, 14, 64, 53, 59, 10, 3, 71, 32]

set_option maxHeartbeats 0 in
private lemma residue_step (i : Fin 34) : frob modulusCoeffs (residues i.castSucc) = residues i.succ := by
  fin_cases i <;> decide +kernel

private noncomputable def modulusPoly : F[X] := X ^ 34 + fromCoeffs F modulusCoeffs

private lemma modulus_degree : modulusPoly.natDegree = 34 := by
  have h := degree_le F modulusCoeffs
  have h' : (fromCoeffs F modulusCoeffs).natDegree < (X ^ 34 : F[X]).natDegree := by
    rw [natDegree_X_pow]
    exact h.trans_lt (by decide)
  unfold modulusPoly
  rw [natDegree_add_eq_left_of_natDegree_lt h', natDegree_X_pow]

private lemma value_polynomial (q : F[X]) (l : List ℕ) :
    AdjoinRoot.mk q (fromCoeffs F l) = value (AdjoinRoot.of q) (AdjoinRoot.root q) l := by
  induction l with
  | nil => simp [fromCoeffs, value]
  | cons a l ih =>
    simp [fromCoeffs, value, ih, AdjoinRoot.mk_X]

private lemma modulus_root {q : F[X]} (hq : q ∣ modulusPoly) :
    (AdjoinRoot.root q) ^ modulusCoeffs.length =
      -value (AdjoinRoot.of q) (AdjoinRoot.root q) modulusCoeffs := by
  have h := (AdjoinRoot.mk_eq_zero (f := q)).mpr hq
  rw [modulusPoly, map_add, map_pow, AdjoinRoot.mk_X, value_polynomial] at h
  change (AdjoinRoot.root q) ^ 34 = _
  exact eq_neg_of_add_eq_zero_left h

private lemma residue_zero : residues 0 = List.replicate 32 0 ++ [1, 0] := by decide +kernel

private lemma residue_end : residues 34 = residues 0 := by decide +kernel

private lemma residue_length (i : Fin 35) : (residues i).length = modulusCoeffs.length := by
  fin_cases i <;> decide +kernel

private lemma residue_value {R : Type*} [CommRing R] (φ : F →+* R) (x : R)
    (hx : x ^ modulusCoeffs.length = -value φ x modulusCoeffs) (i : Fin 35) :
    value φ x (residues i) = x ^ (103 ^ i.val : ℕ) := by
  induction i using Fin.induction with
  | zero => rw [residue_zero, value_pad]; simp [value]
  | succ i ih =>
    rw [← residue_step i, value_frob φ x hx (residue_length _), ih,
      Fin.val_succ, Fin.val_castSucc, Nat.pow_succ, pow_mul]

private def residueDiff (i : Fin 35) : List ℕ := addList (residues i) (scaleList 102 (residues 0))

private lemma value_diff {R : Type*} [CommRing R] (φ : F →+* R) (x : R)
    (hx : x ^ modulusCoeffs.length = -value φ x modulusCoeffs) (i : Fin 35) :
    value φ x (residueDiff i) = x ^ (103 ^ i.val : ℕ) - x := by
  unfold residueDiff
  have hl : (residues i).length = (scaleList 102 (residues 0)).length := by
    rw [length_scaleList, residue_length, residue_length]
  have hcast : ((102 : ℕ) : F) = -1 := by decide +kernel
  rw [value_addList φ x hl, value_scaleList, hcast, map_neg, map_one,
    residue_value φ x hx i, residue_value φ x hx 0]
  simp [sub_eq_add_neg]

private lemma inverseCheck2 :
    mulList modulusCoeffs inverse2 (residueDiff 2) = List.replicate 33 0 ++ [1] := by decide +kernel

private lemma inverseCheck17 :
    mulList modulusCoeffs inverse17 (residueDiff 17) = List.replicate 33 0 ++ [1] := by decide +kernel

private lemma inverse_value {R : Type*} [CommRing R] (φ : F →+* R) (x : R)
    (hx : x ^ modulusCoeffs.length = -value φ x modulusCoeffs) (i : Fin 35) (u : List ℕ)
    (hu : u.length = modulusCoeffs.length)
    (hi : mulList modulusCoeffs u (residueDiff i) = List.replicate 33 0 ++ [1]) :
    value φ x u * (x ^ (103 ^ i.val : ℕ) - x) = 1 := by
  rw [← value_diff φ x hx, ← value_mulList φ x hx hu, hi, value_pad]
  simp [value]

private lemma divides_frobenius :
    modulusPoly ∣ (X ^ (103 ^ 34 : ℕ) - X : F[X]) := by
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  let x := AdjoinRoot.root modulusPoly
  change x ^ (103 ^ 34 : ℕ) = x
  have hx := modulus_root (q := modulusPoly) dvd_rfl
  have h := residue_value (AdjoinRoot.of modulusPoly) x hx 34
  rw [residue_end, residue_zero, value_pad] at h
  simpa [value] using h.symm

private lemma divisor_degrees {d : ℕ} (h : d ∣ 34) (hd : 0 < d) :
    d = 34 ∨ d ∣ 2 ∨ d ∣ 17 := by
  have htest : ∀ i : Fin 35, 0 < i.val → i.val ∣ 34 → i.val = 34 ∨ i.val ∣ 2 ∨ i.val ∣ 17 := by
    decide +kernel
  exact htest ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)⟩ hd h

private lemma normalized_irreducible : Irreducible modulusPoly := by
  have hpos : 0 < modulusPoly.natDegree := by rw [modulus_degree]; decide
  have hn : modulusPoly ≠ 0 := ne_zero_of_natDegree_gt hpos
  have hunit : ¬ IsUnit modulusPoly := by
    intro h
    have he := isUnit_iff_degree_eq_zero.mp h
    rw [degree_eq_natDegree hn, modulus_degree] at he
    norm_num at he
  obtain ⟨q, hq, hqdiv⟩ := WfDvdMonoid.exists_irreducible_factor hunit hn
  let : Fact (Irreducible q) := ⟨hq⟩
  have hcard : Nat.card F = 103 := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have hdeg : q.natDegree ∣ 34 := by
    apply hq.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    rw [hcard]
    exact hqdiv.trans divides_frobenius
  have impossible (i : Fin 35) (u : List ℕ) (hu : u.length = modulusCoeffs.length)
      (hi : mulList modulusCoeffs u (residueDiff i) = List.replicate 33 0 ++ [1])
      (h : q.natDegree ∣ i.val) : False := by
    have hd := hq.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h
    rw [hcard] at hd
    have he := (AdjoinRoot.mk_eq_zero (f := q)).mpr hd
    rw [map_sub, map_pow, AdjoinRoot.mk_X] at he
    have huv := inverse_value (AdjoinRoot.of q) (AdjoinRoot.root q) (modulus_root hqdiv) i u hu hi
    rw [he, mul_zero] at huv
    exact zero_ne_one huv
  have hEq : q.natDegree = 34 := by
    rcases divisor_degrees hdeg hq.natDegree_pos with he | h2 | h17
    · exact he
    · exact (impossible 2 inverse2 (by decide) inverseCheck2 h2).elim
    · exact (impossible 17 inverse17 (by decide) inverseCheck17 h17).elim
  obtain ⟨r, hr⟩ := hqdiv
  have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hn
  have hrDeg : r.natDegree = 0 := by
    have he := natDegree_mul hq.ne_zero hr0
    rw [← hr, modulus_degree, hEq] at he
    omega
  have hrUnit : IsUnit r := by
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hr0, hrDeg]
    rfl
  obtain ⟨u, rfl⟩ := hrUnit
  rw [hr]
  exact (irreducible_mul_units u).mpr hq

private lemma value_at_X (l : List ℕ) : value (C : F →+* F[X]) X l = fromCoeffs F l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [value, fromCoeffs, ih]

private lemma mod_irreducible : Irreducible (fromCoeffs F coefficients) := by
  have h := value_scaleList (C : F →+* F[X]) X 9 coefficients
  simp only [value_at_X] at h
  have hl : scaleList 9 coefficients = 1 :: modulusCoeffs := by decide +kernel
  rw [hl, fromCoeffs, Nat.cast_one, C_1, one_mul] at h
  change modulusPoly = C (↑(9 : ℕ) : F) * fromCoeffs F coefficients at h
  have hm := normalized_irreducible
  rw [h, mul_comm] at hm
  have hUnit : IsUnit (C (↑(9 : ℕ) : F)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by decide))
  obtain ⟨u, hu⟩ := hUnit
  rw [← hu] at hm
  exact (irreducible_mul_units u).mp hm

private lemma reduce_irreducible {p : ℤ[X]} (hp : p.IsPrimitive)
    (hl : (Int.castRingHom F) p.leadingCoeff ≠ 0)
    (hi : Irreducible (p.map (Int.castRingHom F))) : Irreducible p := by
  let f := Int.castRingHom F
  refine ⟨fun h => hi.not_isUnit (h.map (mapRingHom f)), ?_⟩
  intro a b hab
  have hab' : p.map f = a.map f * b.map f := by rw [hab, Polynomial.map_mul]
  have hcc : f a.leadingCoeff * f b.leadingCoeff ≠ 0 := by
    rw [← map_mul, ← leadingCoeff_mul, ← hab]
    exact hl
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hcc
  have aux (q : ℤ[X]) (hq : q ∣ p) (hqc : f q.leadingCoeff ≠ 0) (hqu : IsUnit (q.map f)) :
      IsUnit q := by
    have hdeg : (q.map f).natDegree = 0 := by
      have he := isUnit_iff_degree_eq_zero.mp hqu
      exact natDegree_eq_of_degree_eq_some he
    rw [natDegree_map_of_leadingCoeff_ne_zero f hqc] at hdeg
    rw [eq_C_of_natDegree_le_zero hdeg.le] at hq ⊢
    exact isUnit_C.mpr (hp _ hq)
  rcases hi.isUnit_or_isUnit hab' with hau | hbu
  · exact Or.inl (aux a ⟨b, hab⟩ ha hau)
  · exact Or.inr (aux b ⟨a, hab.trans (mul_comm a b)⟩ hb hbu)

private lemma rationals_irreducible : Irreducible (fromCoeffs ℚ coefficients) := by
  have hl : (Int.castRingHom F) (fromCoeffs ℤ coefficients).leadingCoeff ≠ 0 := by
    rw [leadingCoeff, degree_source ℤ (by norm_num), (source_top ℤ).1]
    decide +kernel
  have hi := reduce_irreducible primitive_source hl (by rw [coeffs_map]; exact mod_irreducible)
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast primitive_source).mp hi
  rwa [coeffs_map] at h

private lemma source_no_rotation (c u : ℂ) (hu : u ≠ 0)
    (h : Set.MapsTo (rotate c u) {z | (fromCoeffs ℂ coefficients).IsRoot z}
      {z | (fromCoeffs ℂ coefficients).IsRoot z}) : u = 1 := by
  let p := fromCoeffs ℂ coefficients
  have hSep : p.Separable := by
    change (fromCoeffs ℂ coefficients).Separable
    rw [← coeffs_map (algebraMap ℚ ℂ)]
    exact rationals_irreducible.separable.map
  have hne : p ≠ 0 := hSep.ne_zero
  have hInj : Function.Injective (rotate c u) := by
    intro x y he
    have hs : x - c = y - c := mul_left_cancel₀ hu (add_left_cancel he)
    exact sub_left_inj.mp hs
  apply source_asymmetry c u hu
  apply Multiset.eq_of_le_of_card_le _ (by simp)
  apply (Multiset.le_iff_subset ((Polynomial.nodup_roots hSep).map hInj)).mpr
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
  exact (mem_roots hne).mpr (h ((mem_roots hne).mp hx))

end SolPB202966

theorem OMA.solution : type_of% @OMA.S_mo_202966.main := by
  exact ⟨SolPB202966.rotation_test, SolPB202966.rationals_irreducible, SolPB202966.source_no_rotation⟩
