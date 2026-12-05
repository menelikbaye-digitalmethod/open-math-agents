import OMAStatements.S_mo_339353

-- Problem: mo-339353 (statement written in this run, statements/mo-339353.lean)
-- Credit: @julianibarz

open LaurentPolynomial Matrix
open scoped Matrix MatrixGroups

namespace Mo339353

private def pencil {R : Type*} [CommRing R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  !![t - 1, 3; 0, t - 11]

private lemma map_pencil {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) (t : R) :
    (pencil t).map f = pencil (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pencil, Matrix.map_apply, map_ofNat]

private noncomputable def counterexample : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹] := pencil (T 1)

private lemma baseChange_T (m : ℕ) :
    OMA.S_mo_339353.baseChange m (T 1) = T 1 := by
  simp only [OMA.S_mo_339353.baseChange, T, AddMonoidAlgebra.mapRingHom_single, map_one]

private lemma counterexample_map (p : ℕ) :
    counterexample.map (OMA.S_mo_339353.baseChange p) =
      pencil (T (R := Localization.Away (p : ℤ)) 1) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change OMA.S_mo_339353.baseChange p (T 1 - 1) = T 1 - 1
    rw [map_sub, baseChange_T p, map_one]
  · change OMA.S_mo_339353.baseChange p 3 = 3
    exact map_ofNat (OMA.S_mo_339353.baseChange p) 3
  · change OMA.S_mo_339353.baseChange p 0 = 0
    exact map_zero (OMA.S_mo_339353.baseChange p)
  · change OMA.S_mo_339353.baseChange p (T 1 - 11) = T 1 - 11
    rw [map_sub, baseChange_T p, map_ofNat]

section Construction

variable {R : Type*} [CommRing R]

private noncomputable def upper (x : R) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![1, x; 0, 1] (by simp [Matrix.det_fin_two])

private noncomputable def lower (x : R) : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![1, 0; x, 1] (by simp [Matrix.det_fin_two])

private noncomputable def swapMatrix : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

-- A shear changes the upper-right entry by a multiple of the difference of the roots.
private lemma conjugate_pencil (t x : R) :
    (upper (-x)).val * pencil t * (upper x).val =
      !![t - 1, 3 + 10 * x; 0, t - 11] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, pencil, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma diagonalize_unit (a b : R) (u : Rˣ) :
    ((lower (-(b * ↑u⁻¹))).val * !![a, (u : R); 0, b] *
      (swapMatrix : GL (Fin 2) R).val * (upper (-(a * ↑u⁻¹))).val).IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [lower, upper, swapMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_left_comm]
  · simp [lower, upper, swapMatrix, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  · exact (hij rfl).elim

private lemma diagonalize_pencil (t x : R) (h : IsUnit (3 + 10 * x)) :
    ∃ P Q : GL (Fin 2) R, (P.val * pencil t * Q.val).IsDiag := by
  obtain ⟨u, hu⟩ := h
  refine ⟨lower (-((t - 11) * ↑u⁻¹)) * upper (-x),
    upper x * swapMatrix * upper (-((t - 1) * ↑u⁻¹)), ?_⟩
  simp only [Units.val_mul]
  have eq : ((lower (-((t - 11) * ↑u⁻¹))).val * (upper (-x)).val) * pencil t *
      ((upper x).val * (swapMatrix : GL (Fin 2) R).val * (upper (-((t - 1) * ↑u⁻¹))).val) =
    (lower (-((t - 11) * ↑u⁻¹))).val * ((upper (-x)).val * pencil t * (upper x).val) *
      (swapMatrix : GL (Fin 2) R).val * (upper (-((t - 1) * ↑u⁻¹))).val := by
    simp only [mul_assoc]
  rw [eq, conjugate_pencil, ← hu]
  exact diagonalize_unit _ _ u

end Construction

private lemma counterexample_mem {p : ℕ} (hp : 0 < p)
    (hx : ∃ x : ℤ, 3 + 10 * x = (p : ℤ) ∨ 3 + 10 * x = -(p : ℤ)) :
    p ∈ OMA.S_mo_339353.S counterexample := by
  obtain ⟨x, hx⟩ := hx
  let f : ℤ →+* (Localization.Away (p : ℤ))[T;T⁻¹] :=
    C.comp (algebraMap ℤ (Localization.Away (p : ℤ)))
  have hdiv : (3 + 10 * x) ∣ (p : ℤ) := by
    rcases hx with hx | hx
    · simpa only [hx] using (dvd_refl (p : ℤ))
    · rw [hx]
      exact ⟨-1, by ring⟩
  have hf : IsUnit (f (3 + 10 * x)) :=
    (IsLocalization.Away.isUnit_of_dvd (S := Localization.Away (p : ℤ)) (p : ℤ) hdiv).map C
  have hu : IsUnit (3 + 10 * f x) := by
    simpa only [map_add, map_mul, map_ofNat] using hf
  refine ⟨hp, ?_⟩
  change ∃ P Q : GL (Fin 2) _, (P.val * counterexample.map
    (OMA.S_mo_339353.baseChange p) * Q.val).IsDiag
  rw [counterexample_map p]
  exact diagonalize_pencil (T 1) (f x) hu

private abbrev AwayOne := Localization.Away ((1 : ℕ) : ℤ)
private abbrev AwayEleven := Localization.Away (11 : ℤ)

private noncomputable def atOneCoeff : AwayOne →+* ℤ :=
  IsLocalization.Away.lift (g := RingHom.id ℤ) ((1 : ℕ) : ℤ) (by simp)

private noncomputable def red : AwayEleven →+* ZMod 5 :=
  IsLocalization.Away.lift (g := Int.castRingHom (ZMod 5)) 11
    (by change IsUnit (11 : ZMod 5); rw [show (11 : ZMod 5) = 1 by decide]; exact isUnit_one)

private lemma red_algebraMap (a : ℤ) :
    red (algebraMap ℤ AwayEleven a) = (a : ZMod 5) :=
  IsLocalization.Away.lift_eq 11 _ a

private lemma red_eleven : red (algebraMap ℤ AwayEleven 11) = 1 :=
  (red_algebraMap 11).trans (by decide)

private noncomputable def eleven : AwayElevenˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := AwayEleven) (11 : ℤ)).unit

private lemma eleven_coe : (eleven : AwayEleven) = 11 := by
  simp [eleven]

private noncomputable def evOne : AwayOne[T;T⁻¹] →+* ℤ :=
  LaurentPolynomial.eval₂ atOneCoeff 1

private noncomputable def evEleven : AwayOne[T;T⁻¹] →+* AwayEleven :=
  LaurentPolynomial.eval₂ ((algebraMap ℤ AwayEleven).comp atOneCoeff) eleven

private lemma red_evals (f : AwayOne[T;T⁻¹]) :
    red (evEleven f) = (evOne f : ZMod 5) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, Int.cast_add, ha, hb]
  | C_mul_T n a =>
    simp only [evEleven, evOne, map_mul, eval₂_C, eval₂_T, RingHom.comp_apply, _root_.one_zpow,
      Units.val_one, mul_one]
    have hr : Units.map red.toMonoidHom eleven = 1 := by
      apply Units.ext
      change red (eleven : AwayEleven) = 1
      rw [show (eleven : AwayEleven) = algebraMap ℤ AwayEleven 11 from
        (IsLocalization.Away.algebraMap_isUnit (S := AwayEleven) (11 : ℤ)).unit_spec]
      exact red_eleven
    have hp : red (↑(eleven ^ n) : AwayEleven) = 1 := by
      change ((Units.map red.toMonoidHom (eleven ^ n) : (ZMod 5)ˣ) : ZMod 5) = 1
      rw [map_zpow, hr, _root_.one_zpow]
      rfl
    rw [hp, mul_one]
    exact red_algebraMap _

-- The numerator of a unit divides a power of eleven.
private lemma red_unit (u : AwayEleven) (hu : IsUnit u) :
    red u = 1 ∨ red u = -1 := by
  obtain ⟨⟨a, ⟨d, hd⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (11 : ℤ)) u
  obtain ⟨k, rfl⟩ := hd
  change u * algebraMap ℤ AwayEleven ((11 : ℤ) ^ k) = algebraMap ℤ AwayEleven a at h
  have ha : IsUnit (algebraMap ℤ AwayEleven a) := by
    rw [← h, map_pow]
    exact hu.mul ((IsLocalization.Away.algebraMap_isUnit (11 : ℤ)).pow k)
  obtain ⟨d, ⟨l, rfl⟩, had⟩ :=
    (IsLocalization.algebraMap_isUnit_iff (M := Submonoid.powers (11 : ℤ))).mp ha
  have habs : a.natAbs ∣ 11 ^ l := by
    simpa using Int.natAbs_dvd_natAbs.mpr had
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp habs
  have h' := congrArg red h
  change red (u * algebraMap ℤ AwayEleven ((11 : ℤ) ^ k)) =
    red (algebraMap ℤ AwayEleven a) at h'
  have heq : red u = (a : ZMod 5) := by
    rw [map_mul, map_pow, map_pow, red_eleven, one_pow, mul_one, red_algebraMap] at h'
    exact h'
  rw [heq]
  have hsign : a = (11 : ℤ) ^ j ∨ a = -((11 : ℤ) ^ j) := by
    have hnat : ((a.natAbs : ℕ) : ℤ) = (11 : ℤ) ^ j := by exact_mod_cast hj
    omega
  rcases hsign with rfl | rfl
  · left
    push_cast
    simp [show (11 : ZMod 5) = 1 by decide]
  · right
    push_cast
    simp [show (11 : ZMod 5) = 1 by decide]

private lemma diag_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    {B : Matrix (Fin 2) (Fin 2) R} (h : B.IsDiag) : (f.mapMatrix B).IsDiag := by
  intro i j hij
  change f (B i j) = 0
  rw [h hij, map_zero]

private def rowSum {R : Type*} [CommRing R] (P : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :=
  P i 0 + P i 1

-- The annihilating row of a nonzero diagonal matrix has one zero coordinate.
private lemma unit_row_sum {R : Type*} [CommRing R] [IsDomain R]
    (A : Matrix (Fin 2) (Fin 2) R) (P Q : GL (Fin 2) R)
    (hA : A ≠ 0) (hdiag : (P.val * A * Q.val).IsDiag)
    (w : Fin 2 → R) (hw : w ᵥ* A = 0) (a b : R) (hab : w 0 * a + w 1 * b = 1) :
    IsUnit (w 0 * rowSum P⁻¹.val 0 + w 1 * rowSum P⁻¹.val 1) := by
  let D := P.val * A * Q.val
  let z := w ᵥ* P⁻¹.val
  have hD : D ≠ 0 := by
    intro hzero
    apply hA
    calc
      A = (P⁻¹.val * P.val) * A * (Q.val * Q⁻¹.val) := by
        rw [P.inv_mul, Q.mul_inv, one_mul, mul_one]
      _ = P⁻¹.val * D * Q⁻¹.val := by simp only [D, mul_assoc]
      _ = 0 := by rw [hzero, mul_zero, zero_mul]
  have hzp : z ᵥ* P.val = w := by
    rw [show z = w ᵥ* P⁻¹.val from rfl, Matrix.vecMul_vecMul, P.inv_mul, Matrix.vecMul_one]
  have hzD : z ᵥ* D = 0 := by
    calc
      z ᵥ* D = ((z ᵥ* P.val) ᵥ* A) ᵥ* Q.val := by simp only [D, Matrix.vecMul_vecMul]
      _ = 0 := by rw [hzp, hw, Matrix.zero_vecMul]
  have hprod (i : Fin 2) : z i * D.diag i = 0 := by
    have hD' : Matrix.diagonal D.diag = D := hdiag.diagonal_diag
    rw [← hD'] at hzD
    simpa only [Matrix.vecMul_diagonal, Pi.zero_apply] using congrFun hzD i
  have hzero : z 0 = 0 ∨ z 1 = 0 := by
    by_contra! h
    apply hD
    have hD' : Matrix.diagonal D.diag = D := hdiag.diagonal_diag
    rw [← hD']
    have h' : D.diag = 0 := by
      funext i
      fin_cases i
      · exact (mul_eq_zero.mp (hprod 0)).resolve_left h.1
      · exact (mul_eq_zero.mp (hprod 1)).resolve_left h.2
    rw [h', Matrix.diagonal_zero']
  have hzsum : z 0 + z 1 = w 0 * rowSum P⁻¹.val 0 + w 1 * rowSum P⁻¹.val 1 := by
    simp only [z, Matrix.vecMul, dotProduct, Fin.sum_univ_two, rowSum]
    ring
  have hcoord (i : Fin 2) : z 0 * P.val 0 i + z 1 * P.val 1 i = w i := by
    simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hzp i
  rw [← hzsum]
  rcases hzero with hz | hz
  · rw [hz, zero_add, isUnit_iff_exists_inv]
    refine ⟨P.val 1 0 * a + P.val 1 1 * b, ?_⟩
    rw [← hab, ← hcoord 0, ← hcoord 1, hz]
    ring
  · rw [hz, add_zero, isUnit_iff_exists_inv]
    refine ⟨P.val 0 0 * a + P.val 0 1 * b, ?_⟩
    rw [← hab, ← hcoord 0, ← hcoord 1, hz]
    ring

private lemma map_equivalence {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (A : Matrix (Fin 2) (Fin 2) R)
    (P Q : GL (Fin 2) R) (h : (P.val * A * Q.val).IsDiag) :
    ((GeneralLinearGroup.map f P).val * A.map f *
      (GeneralLinearGroup.map f Q).val).IsDiag := by
  have hm := diag_map f h
  rw [map_mul, map_mul] at hm
  exact hm

private lemma inverse_row_sum_map {R K : Type*} [CommRing R] [CommRing K]
    (e : R →+* K) (P : GL (Fin 2) R) (i : Fin 2) :
    rowSum (GeneralLinearGroup.map e P)⁻¹.val i = e (rowSum P⁻¹.val i) := by
  have hm : (GeneralLinearGroup.map e P)⁻¹ = GeneralLinearGroup.map e P⁻¹ :=
    (map_inv (GeneralLinearGroup.map e) P).symm
  rw [hm]
  change e (P⁻¹.val i 0) + e (P⁻¹.val i 1) = e (P⁻¹.val i 0 + P⁻¹.val i 1)
  exact (map_add _ _ _).symm

-- At the two roots, the surviving row coordinates must be units with incompatible residues.
private lemma incompatible_evaluations {R : Type*} [CommRing R] (t : R)
    (eOne : R →+* ℤ) (eEleven : R →+* AwayEleven)
    (e1 : eOne t = 1) (e11 : eEleven t = 11)
    (hred : ∀ f, red (eEleven f) = (eOne f : ZMod 5))
    (P Q : GL (Fin 2) R) (hdiag : (P.val * pencil t * Q.val).IsDiag) : False := by
  let : IsDomain AwayEleven := Localization.Away.isDomain (by decide : (11 : ℤ) ≠ 0)
  have map1 : (pencil t).map eOne = pencil (1 : ℤ) :=
    (map_pencil eOne t).trans (congrArg pencil e1)
  have map11 : (pencil t).map eEleven = pencil (11 : AwayEleven) :=
    (map_pencil eEleven t).trans (congrArg pencil e11)
  have h1 := map_equivalence eOne (pencil t) P Q hdiag
  have h11 := map_equivalence eEleven (pencil t) P Q hdiag
  rw [map1] at h1
  rw [map11] at h11
  have hA1 : pencil (1 : ℤ) ≠ 0 := by
    intro h
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
    norm_num [pencil] at h'
  have hA11 : pencil (11 : AwayEleven) ≠ 0 := by
    intro h
    have h' : (3 : AwayEleven) = 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) AwayEleven => M 0 1) h
    have hh := congrArg red h'
    exact (by decide : (3 : ZMod 5) ≠ 0) (by simpa only [map_ofNat, map_zero] using hh)
  have hw1 : ![(10 : ℤ), 3] ᵥ* pencil 1 = 0 := by
    funext i
    fin_cases i <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two, pencil]
  have hw11 : ![(0 : AwayEleven), 1] ᵥ* pencil 11 = 0 := by
    funext i
    fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, pencil]
  have hu1 := unit_row_sum _ _ _ hA1 h1 _ hw1 1 (-3) (by norm_num)
  have hu11 := unit_row_sum _ _ _ hA11 h11 _ hw11 0 1 (by simp)
  let g := rowSum P⁻¹.val 0
  let f := rowSum P⁻¹.val 1
  have hu1' : IsUnit (10 * eOne g + 3 * eOne f) := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, inverse_row_sum_map] using hu1
  have hu11' : IsUnit (eEleven f) := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, inverse_row_sum_map, zero_mul, zero_add, one_mul]
      using hu11
  have hres : ((10 * eOne g + 3 * eOne f : ℤ) : ZMod 5) = 3 * red (eEleven f) := by
    push_cast
    rw [hred, show (10 : ZMod 5) = 0 by decide, zero_mul, zero_add]
  rcases Int.isUnit_iff.mp hu1' with hu | hu <;>
    rcases red_unit _ hu11' with hr | hr <;> rw [hu, hr] at hres <;> revert hres <;> decide

private lemma evOne_T : evOne (T 1) = 1 := by
  simp only [evOne, eval₂_T, zpow_one, Units.val_one]

private lemma evEleven_T : evEleven (T 1) = 11 := by
  simp only [evEleven, eval₂_T, zpow_one, eleven_coe]

private lemma no_diag_at_one :
    ∀ P Q : GL (Fin 2) AwayOne[T;T⁻¹],
      (P.val * pencil (T (R := AwayOne) 1) * Q.val).IsDiag → False :=
  @incompatible_evaluations (AwayOne[T;T⁻¹]) _ (T (R := AwayOne) 1)
    evOne evEleven evOne_T evEleven_T red_evals

private lemma one_not_mem : 1 ∉ OMA.S_mo_339353.S counterexample := by
  rintro ⟨_, P, Q, hdiag⟩
  change (P.val * counterexample.map (OMA.S_mo_339353.baseChange 1) * Q.val).IsDiag at hdiag
  rw [counterexample_map 1] at hdiag
  exact no_diag_at_one P Q hdiag

private lemma residue_product :
    ∀ a b : Fin 5, ((a.val * b.val) % 5 = 2 ∨ (a.val * b.val) % 5 = 3) →
      ¬ (a.val = 2 ∨ a.val = 3) → (b.val = 2 ∨ b.val = 3) := by
  decide

private lemma prime_factor_bad {n : ℕ} (hn : n % 5 = 2 ∨ n % 5 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn1 : n ≠ 1 := by omega
    have hn0 : 0 < n := by omega
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd hn1
    by_cases h : p % 5 = 2 ∨ p % 5 = 3
    · exact ⟨p, hp, dvd_mul_right p k, h⟩
    have hk : k % 5 = 2 ∨ k % 5 = 3 := by
      rw [Nat.mul_mod] at hn
      exact residue_product ⟨p % 5, Nat.mod_lt _ (by decide)⟩
        ⟨k % 5, Nat.mod_lt _ (by decide)⟩ hn h
    have hlt : k < p * k := by nlinarith [hp.two_le, show 0 < k by omega]
    obtain ⟨q, hq, hqk, hq5⟩ := ih k hlt hk
    exact ⟨q, hq, dvd_mul_of_dvd_right hqk p, hq5⟩

-- A product of the listed primes gives an integer with a new prime factor in these classes.
private lemma infinitely_many_bad_primes :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≠ 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)} := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro hf
  let s := hf.toFinset
  let b : ℕ := ∏ p ∈ s, p
  have hb : (b : ZMod 5) ≠ 0 := by
    dsimp [b]
    rw [Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    have h := hf.mem_toFinset.mp hp
    change p.Prime ∧ p ≠ 2 ∧ (p % 5 = 2 ∨ p % 5 = 3) at h
    intro hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    omega
  let N := 2 * b ^ 4 + 1
  have hN : (N : ZMod 5) = 3 := by
    dsimp [N]
    push_cast
    have h := ZMod.pow_card_sub_one_eq_one hb
    change (b : ZMod 5) ^ 4 = 1 at h
    rw [h]
    norm_num
  have hN' : N % 5 = 3 := by
    have h := congrArg ZMod.val hN
    rw [ZMod.val_natCast] at h
    exact h
  obtain ⟨p, hp, hpN, hm⟩ := prime_factor_bad (Or.inr hN')
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    change 2 ∣ 2 * b ^ 4 + 1 at hpN
    omega
  have hps : p ∈ s := hf.mem_toFinset.mpr ⟨hp, hp2, hm⟩
  have hpb : p ∣ b := Finset.dvd_prod_of_mem _ hps
  have hpm : p ∣ 2 * b ^ 4 := dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) 2
  have hp1 : p ∣ 1 := by
    have h := Nat.dvd_sub hpN hpm
    simpa [N] using h
  exact hp.not_dvd_one hp1

private lemma bad_prime_signed {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p % 5 = 2 ∨ p % 5 = 3) : ∃ x : ℤ, 3 + 10 * x = (p : ℤ) ∨
      3 + 10 * x = -(p : ℤ) := by
  have hop : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hm : (p : ℤ) % 10 = 3 ∨ (p : ℤ) % 10 = 7 := by omega
  rcases hm with hm | hm
  · exact ⟨((p : ℤ) - 3) / 10, Or.inl (by omega)⟩
  · exact ⟨(-(p : ℤ) - 3) / 10, Or.inr (by omega)⟩

end Mo339353

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339353.main) := by
  intro h
  apply Mo339353.infinitely_many_bad_primes
  refine (h 2 Mo339353.counterexample).subset ?_
  rintro p ⟨hp, hp2, hp5⟩
  refine ⟨Mo339353.counterexample_mem hp.pos (Mo339353.bad_prime_signed hp hp2 hp5), ?_⟩
  rintro ⟨d, hd, hdp, hne⟩
  rcases (Nat.dvd_prime hp).mp hdp with rfl | rfl
  · exact Mo339353.one_not_mem hd
  · exact hne rfl
