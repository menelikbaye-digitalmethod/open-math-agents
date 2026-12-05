import OMAStatements.S_mo_204340
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.NatAbs

open scoped BigOperators ArithmeticFunction.zeta
open Finset
open OMA.S_mo_204340

namespace OMA.S_mo_204340

private theorem minor_bound {m n K k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : InBox K A) (ij : MinorIndex m n k) :
    (minor A ij).natAbs ≤ k.factorial * K ^ k := by
  rw [minor, Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), K ^ k := by
      apply Finset.sum_le_sum
      intro σ _
      change (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A (ij.1 (σ i)) (ij.2 i)).natAbs ≤ K ^ k
      rw [Int.natAbs_mul, Int.units_natAbs, one_mul]
      change Int.natAbsHom (∏ i, A (ij.1 (σ i)) (ij.2 i)) ≤ K ^ k
      rw [map_prod]
      calc
        _ ≤ ∏ _ : Fin k, K := Finset.prod_le_prod' fun i _ => hA (ij.1 (σ i)) (ij.2 i)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm, Nat.mul_comm]

private theorem divisor_bound {m n K k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : InBox K A) : determinantalDivisor A k ≤ k.factorial * K ^ k := by
  classical
  by_cases h : determinantalDivisor A k = 0
  · simp [h]
  · have hex : ∃ ij : MinorIndex m n k, (minor A ij).natAbs ≠ 0 := by
      simpa [determinantalDivisor, Finset.gcd_eq_zero_iff] using h
    obtain ⟨ij, hij⟩ := hex
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hij)
      (Finset.gcd_dvd (f := fun ij : MinorIndex m n k => (minor A ij).natAbs) (mem_univ ij))).trans
        (minor_bound hA ij)

private theorem testModulus_pos (K k : ℕ) : 0 < testModulus K k := Nat.factorial_pos _

private theorem gcd_test_eq {K k x : ℕ} (hx : x ≤ k.factorial * K ^ k) :
    x.gcd (testModulus K k) = if x = 0 then testModulus K k else x := by
  split_ifs with hz
  · simp [hz]
  · exact Nat.gcd_eq_left_iff_dvd.mpr (Nat.dvd_factorial (Nat.pos_of_ne_zero hz) (by omega))

private theorem gcd_test_injective {K k x y : ℕ} (hx : x ≤ k.factorial * K ^ k)
    (hy : y ≤ k.factorial * K ^ k) :
    x.gcd (testModulus K k) = y.gcd (testModulus K k) ↔ x = y := by
  have hlt : k.factorial * K ^ k < testModulus K k :=
    (Nat.lt_succ_self _).trans_le (Nat.self_le_factorial _)
  rw [gcd_test_eq hx, gcd_test_eq hy]
  split_ifs <;> omega

private theorem sum_moebius_divisors (u : ℕ) :
    ∑ d ∈ u.divisors, ArithmeticFunction.moebius d = if u = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f u)
    ArithmeticFunction.moebius_mul_coe_zeta
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using h

/-- Inversion of the divisibility test on the divisors of a positive integer. -/
private theorem moebius_indicator {N a b : ℕ} (hN : N ≠ 0) (ha0 : 0 < a) (hb0 : 0 < b)
    (ha : a ∣ N) (hb : b ∣ N) :
    ∑ d ∈ (N / a).divisors, (if a * d ∣ b then ArithmeticFunction.moebius d else 0) =
      if a = b then 1 else 0 := by
  classical
  by_cases hab : a ∣ b
  · obtain ⟨u, rfl⟩ := hab
    have hNu : u ∣ N / a := (Nat.dvd_div_iff_mul_dvd ha).mpr hb
    have hNa : N / a ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) ha) ha0)
    simp_rw [Nat.mul_dvd_mul_iff_left ha0]
    rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hNa hNu, sum_moebius_divisors]
    have heq : a = a * u ↔ u = 1 := by
      exact ⟨fun h => (Nat.eq_of_mul_eq_mul_left ha0 ((Nat.mul_one a).trans h)).symm,
        fun h => by simp [h]⟩
    simp only [heq]
  · have hab' : a ≠ b := fun h => hab (h ▸ dvd_rfl)
    have hnd (d : ℕ) : ¬ a * d ∣ b := fun h => hab ((dvd_mul_right a d).trans h)
    simp [hnd, hab']

private theorem moebius_profile {s : ℕ} (N a b : Fin s → ℕ)
    (hN : ∀ i, N i ≠ 0) (ha0 : ∀ i, 0 < a i) (hb0 : ∀ i, 0 < b i)
    (ha : ∀ i, a i ∣ N i) (hb : ∀ i, b i ∣ N i) :
    ∑ d ∈ Fintype.piFinset (fun i => (N i / a i).divisors),
      (∏ i, ArithmeticFunction.moebius (d i)) * (if ∀ i, a i * d i ∣ b i then 1 else 0) =
      if ∀ i, a i = b i then 1 else 0 := by
  classical
  calc
    _ = ∑ d ∈ Fintype.piFinset (fun i => (N i / a i).divisors),
        ∏ i, if a i * d i ∣ b i then ArithmeticFunction.moebius (d i) else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.prod_ite_zero]
      simp only [mem_univ, forall_true_left]
      split_ifs <;> simp
    _ = ∏ i, ∑ d ∈ (N i / a i).divisors,
          if a i * d ∣ b i then ArithmeticFunction.moebius d else 0 :=
      (Finset.prod_univ_sum (fun i => (N i / a i).divisors)
        (fun i d => if a i * d ∣ b i then ArithmeticFunction.moebius d else 0)).symm
    _ = _ := by
      have h (i : Fin s) := moebius_indicator (hN i) (ha0 i) (hb0 i) (ha i) (hb i)
      simp_rw [h, Finset.prod_ite_zero, mem_univ, forall_true_left, Finset.prod_const_one]

private def residue {L q : ℕ} (hq : 0 < q) (x : Fin L) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ hq⟩

private def residueMatrix {m n L q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin m) (Fin n) (Fin L)) : Matrix (Fin m) (Fin n) (Fin q) :=
  fun i j => residue hq (A i j)

private theorem residue_card {L q : ℕ} (hq : 0 < q) (r : Fin q) :
    Fintype.card {x : Fin L // residue hq x = r} = liftWeight L q r.val := by
  classical
  let s := (Finset.range L).filter (fun x => x ≡ r.val [MOD q])
  have hr : r.val % q = r.val := Nat.mod_eq_of_lt r.isLt
  let e : {x : Fin L // residue hq x = r} ≃ ↥s :=
    { toFun := fun x => ⟨x.val.val, by
        have hx : x.val.val % q = r.val := congrArg Fin.val x.property
        simp only [s, Finset.mem_filter, Finset.mem_range, Nat.ModEq, hr]
        exact ⟨x.val.isLt, hx⟩⟩
      invFun := fun x => by
        have hx : x.val < L ∧ x.val % q = r.val := by
          simpa only [s, Finset.mem_filter, Finset.mem_range, Nat.ModEq, hr] using x.property
        exact ⟨⟨x.val, hx.1⟩, Fin.ext hx.2⟩
      left_inv := fun x => Subtype.ext (Fin.ext rfl)
      right_inv := fun x => Subtype.ext rfl }
  calc
    _ = s.card := by rw [Fintype.card_congr e, Fintype.card_coe]
    _ = _ := by
      rw [show s.card = L.count (· ≡ r.val [MOD q]) from (Nat.count_eq_card_filter_range _ _).symm,
        Nat.count_modEq_card L hq r.val, hr, liftWeight]

private theorem matrix_residue_card {m n L q : ℕ} (hq : 0 < q)
    (R : Matrix (Fin m) (Fin n) (Fin q)) :
    Fintype.card {A : Matrix (Fin m) (Fin n) (Fin L) // residueMatrix hq A = R} =
      ∏ i : Fin m, ∏ j : Fin n, liftWeight L q (R i j).val := by
  classical
  let e : {A : Matrix (Fin m) (Fin n) (Fin L) // residueMatrix hq A = R} ≃
      ((i : Fin m) → (j : Fin n) → {x : Fin L // residue hq x = R i j}) :=
    { toFun := fun A i j => ⟨A.val i j, congrFun (congrFun A.property i) j⟩
      invFun := fun f => ⟨fun i j => (f i j).val, funext fun i => funext fun j => (f i j).property⟩
      left_inv := fun A => Subtype.ext rfl
      right_inv := fun f => by funext i j; exact Subtype.ext rfl }
  rw [Fintype.card_congr e]
  simp_rw [Fintype.card_pi, residue_card hq]

private abbrev DividesMinors {m n : ℕ} (t : Fin (min m n) → ℕ)
    (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)), (t k : ℤ) ∣ minor A ij

private theorem minor_residue {m n L q K t k : ℕ} (hq : 0 < q) (ht : t ∣ q)
    (A : Matrix (Fin m) (Fin n) (Fin L)) (ij : MinorIndex m n k) :
    (t : ℤ) ∣ minor (shiftEntries K (residueMatrix hq A)) ij ↔
      (t : ℤ) ∣ minor (shiftEntries K A) ij := by
  let φ : ℤ →+* ZMod t := Int.castRingHom (ZMod t)
  have hcast (x : Fin L) :
      φ (((residue hq x).val : ℤ) - K) = φ ((x.val : ℤ) - K) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
    have hqm : (q : ℤ) ∣ (x.val : ℤ) - (x.val % q : ℕ) := by
      refine ⟨(x.val / q : ℕ), ?_⟩
      have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_add_div x.val q)
      exact (sub_eq_iff_eq_add).2 (by simpa only [Nat.cast_add, Nat.cast_mul, add_comm] using h.symm)
    have htm : (t : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 ht
    simpa only [residue, sub_sub_sub_cancel_right] using htm.trans hqm
  have hmap : φ.mapMatrix ((shiftEntries K (residueMatrix hq A)).submatrix ij.1 ij.2) =
      φ.mapMatrix ((shiftEntries K A).submatrix ij.1 ij.2) := by
    ext i j
    exact hcast (A (ij.1 i) (ij.2 j))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change φ (minor (shiftEntries K (residueMatrix hq A)) ij) = 0 ↔ φ (minor (shiftEntries K A) ij) = 0
  rw [minor, minor, φ.map_det, φ.map_det, hmap]

private theorem dividesMinors_residue {m n L q K : ℕ} {t : Fin (min m n) → ℕ}
    (hq : 0 < q) (ht : ∀ k, t k ∣ q) (A : Matrix (Fin m) (Fin n) (Fin L)) :
    DividesMinors t (shiftEntries K (residueMatrix hq A)) ↔ DividesMinors t (shiftEntries K A) := by
  unfold DividesMinors
  exact forall_congr' fun k => forall_congr' fun ij => minor_residue hq (ht k) A ij

private theorem congruenceCount_eq_sum (m n K : ℕ) (t : Fin (min m n) → ℕ)
    (ht : ∀ k, t k ≠ 0) :
    congruenceCount m n K t =
      ∑ A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)),
        if DividesMinors t (shiftEntries K A) then 1 else 0 := by
  classical
  let q := Finset.univ.lcm t
  have hq : 0 < q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun k _ => ht k)
  let reduce : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) → Matrix (Fin m) (Fin n) (Fin q) :=
    residueMatrix hq
  let indicator (A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1))) : ℤ :=
    if DividesMinors t (shiftEntries K A) then 1 else 0
  calc
    congruenceCount m n K t = ∑ R : Matrix (Fin m) (Fin n) (Fin q),
        if DividesMinors t (shiftEntries K R) then
          ∏ i : Fin m, ∏ j : Fin n, (liftWeight (2 * K + 1) q (R i j).val : ℤ)
        else 0 := by
      unfold congruenceCount
      apply Finset.sum_congr rfl
      intro R _
      unfold DividesMinors
      split_ifs <;> rfl
    _ = ∑ R, ∑ A : {A // reduce A = R}, indicator A.val := by
      apply Finset.sum_congr rfl
      intro R _
      have hsame (A : {A // reduce A = R}) :
          DividesMinors t (shiftEntries K A.val) ↔ DividesMinors t (shiftEntries K R) := by
        exact (dividesMinors_residue hq (fun k => Finset.dvd_lcm (mem_univ k)) A.val).symm.trans
          (congrArg (fun X : Matrix (Fin m) (Fin n) (Fin q) =>
            DividesMinors t (shiftEntries K X)) A.property).to_iff
      unfold indicator
      simp_rw [hsame]
      split_ifs with h
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        change _ = (Fintype.card {A // residueMatrix hq A = R} : ℤ)
        rw [matrix_residue_card hq]
        push_cast
        rfl
      · simp
    _ = _ := Fintype.sum_fiberwise reduce indicator

private theorem shift_inBox {m n K : ℕ} (A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1))) :
    InBox K (shiftEntries K A) := by
  intro i j
  have hij := (A i j).isLt
  change (((A i j).val : ℤ) - (K : ℤ)).natAbs ≤ K
  omega

private def boxEquiv (m n K : ℕ) : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) ≃
    {A : Matrix (Fin m) (Fin n) ℤ // InBox K A} where
  toFun A := ⟨shiftEntries K A, shift_inBox A⟩
  invFun A i j := ⟨(A.val i j + K).toNat, by have h := A.property i j; omega⟩
  left_inv A := by
    funext i j
    apply Fin.ext
    change ((((A i j).val : ℤ) - K + K).toNat : ℕ) = (A i j).val
    omega
  right_inv A := by
    apply Subtype.ext
    funext i j
    change (((A.val i j + K).toNat : ℕ) : ℤ) - K = A.val i j
    have h := A.property i j
    omega

private theorem card_box_eq_sum {m n K : ℕ} (p : Matrix (Fin m) (Fin n) ℤ → Prop)
    [DecidablePred p] :
    (Nat.card {A : Matrix (Fin m) (Fin n) ℤ // InBox K A ∧ p A} : ℤ) =
      ∑ A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)), if p (shiftEntries K A) then 1 else 0 := by
  classical
  let e : {A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) // p (shiftEntries K A)} ≃
      {A : Matrix (Fin m) (Fin n) ℤ // InBox K A ∧ p A} :=
    (Equiv.subtypeEquivOfSubtype (p := fun A => p A.val) (boxEquiv m n K)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (InBox K) p)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

private theorem dvd_divisor_iff {m n k a : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} :
    a ∣ determinantalDivisor A k ↔ ∀ ij : MinorIndex m n k, (a : ℤ) ∣ minor A ij := by
  simp only [determinantalDivisor, Finset.dvd_gcd_iff, mem_univ, forall_true_left, Int.natCast_dvd]

end OMA.S_mo_204340

/-- The exact finite-box Smith normal form count. -/
theorem OMA.solution : type_of% @OMA.S_mo_204340.main := by
  classical
  intro m n K B hB hSmith
  let N (k : Fin (min m n)) := testModulus K (k.val + 1)
  let profile (A : Matrix (Fin m) (Fin n) ℤ) (k : Fin (min m n)) : ℕ :=
    (determinantalDivisor A (k.val + 1)).gcd (N k)
  let c := profile B
  let D := Fintype.piFinset (fun k => (N k / c k).divisors)
  let weight (d : Fin (min m n) → ℕ) := ∏ k, ArithmeticFunction.moebius (d k)
  have hN (k : Fin (min m n)) : 0 < N k := testModulus_pos K (k.val + 1)
  have hpos (A : Matrix (Fin m) (Fin n) ℤ) (k : Fin (min m n)) : 0 < profile A k :=
    Nat.gcd_pos_of_pos_right _ (hN k)
  have hdvd (A : Matrix (Fin m) (Fin n) ℤ) (k : Fin (min m n)) : profile A k ∣ N k :=
    Nat.gcd_dvd_right _ _
  have hform {A : Matrix (Fin m) (Fin n) ℤ} (hA : InBox K A) :
      HasSmithNormalForm A B ↔ ∀ k, c k = profile A k := by
    unfold HasSmithNormalForm
    rw [and_iff_right hSmith]
    exact forall_congr' fun k => eq_comm.trans (gcd_test_injective
      (divisor_bound (k := k.val + 1) hB) (divisor_bound (k := k.val + 1) hA)).symm
  have htests (A : Matrix (Fin m) (Fin n) ℤ) {d : Fin (min m n) → ℕ} (hd : d ∈ D) :
      DividesMinors (fun k => c k * d k) A ↔ ∀ k, c k * d k ∣ profile A k := by
    have hq (k : Fin (min m n)) : c k * d k ∣ N k :=
      (Nat.dvd_div_iff_mul_dvd (hdvd B k)).mp
        (Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hd k))
    unfold DividesMinors
    refine forall_congr' fun k => ?_
    rw [← dvd_divisor_iff, show profile A k = _ from rfl, Nat.dvd_gcd_iff, and_iff_left (hq k)]
  have hterm (A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1))) :
      (∑ d ∈ D, weight d * (if DividesMinors (fun k => c k * d k) (shiftEntries K A) then 1 else 0)) =
        if HasSmithNormalForm (shiftEntries K A) B then 1 else 0 := by
    rw [if_congr (hform (shift_inBox A)) rfl rfl]
    refine (Finset.sum_congr rfl (fun d hd => ?_)).trans
      (moebius_profile N c (profile (shiftEntries K A)) (fun k => (hN k).ne')
        (hpos B) (hpos _) (hdvd B) (hdvd _))
    rw [if_congr (htests _ hd) rfl rfl]
  calc
    _ = ∑ A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)),
        if HasSmithNormalForm (shiftEntries K A) B then 1 else 0 := card_box_eq_sum _
    _ = ∑ A : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)),
        ∑ d ∈ D, weight d * (if DividesMinors (fun k => c k * d k) (shiftEntries K A) then 1 else 0) :=
      Finset.sum_congr rfl fun A _ => (hterm A).symm
    _ = ∑ d ∈ D, weight d * congruenceCount m n K (fun k => c k * d k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have ht (k : Fin (min m n)) : c k * d k ≠ 0 :=
        Nat.mul_ne_zero (hpos B k).ne' (Nat.pos_of_mem_divisors (Fintype.mem_piFinset.mp hd k)).ne'
      rw [congruenceCount_eq_sum m n K _ ht, Finset.mul_sum]
    _ = smithCount K B := rfl
