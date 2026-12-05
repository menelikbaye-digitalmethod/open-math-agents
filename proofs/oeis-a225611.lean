import OMAStatements.S_oeis_a225611
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a225611

open OMA.S_oeis_a225611

private lemma prove_a225611 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) : (sunMatrix p).det = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h2ne : (2 : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
  have hsum0 : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := quadraticChar_sum_zero hchar
  have hchi_m1 : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card p, show (p : ZMod 4) = 3 by rw [← ZMod.natCast_mod, hp4]; rfl]; decide
  have hsq_sum : ∀ f : ZMod p → ℤ, ∑ u : ZMod p, f (u ^ 2) = ∑ w : ZMod p, (1 + quadraticChar (ZMod p) w) * f w := fun f => by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ZMod p => u ^ 2) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]), Finset.sum_const, nsmul_eq_mul]
    congr 1
    by_cases hw0 : w = 0
    · subst hw0; rw [show Finset.univ.filter (fun u : ZMod p => u ^ 2 = 0) = {0} by ext u; simp]; simp
    · by_cases hsq : IsSquare w
      · obtain ⟨r, hr⟩ := hsq
        have hne : r ≠ -r := fun h => (mul_eq_zero.mp (by linear_combination h : (2 : ZMod p) * r = 0)).elim h2ne
          (fun hr0 => hw0 (by rw [hr, hr0, mul_zero]))
        rw [show Finset.univ.filter (fun u : ZMod p => u ^ 2 = w) = {r, -r} by
            ext u; simp [hr, ← sq, sq_eq_sq_iff_eq_or_eq_neg],
          Finset.card_pair hne, (quadraticChar_one_iff_isSquare hw0).mpr ⟨r, hr⟩]; norm_num
      · rw [show Finset.univ.filter (fun u : ZMod p => u ^ 2 = w) = ∅ by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            exact fun hu => hsq ⟨u, by rw [← hu, sq]⟩,
          Finset.card_empty, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]; norm_num
  have hchar_sum : ∑ t : ZMod p, quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) * quadraticChar (ZMod p) t = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p)),
      show (1 + 6 * (1 : ZMod p) + 1 ^ 2) = 2 ^ 2 * 2 by ring, map_mul, map_pow, quadraticChar_sq_one h2ne, one_mul, map_one, mul_one]
    have hbij : ∑ t ∈ Finset.univ.erase (1 : ZMod p), quadraticChar (ZMod p) (1 + 6 * t + t ^ 2) * quadraticChar (ZMod p) t =
        ∑ u ∈ Finset.univ.erase (-1 : ZMod p), quadraticChar (ZMod p) ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) := by
      refine (Finset.sum_bij (fun u _ => (u - 1) * (u + 1)⁻¹) (fun u hu => ?_) (fun u1 h1 u2 h2 heq => ?_) (fun t ht => ?_) (fun u hu => ?_)).symm
      · have hu1 : u + 1 ≠ 0 := fun h => (Finset.mem_erase.mp hu).1 (by linear_combination h)
        refine Finset.mem_erase.mpr ⟨fun heq => h2ne (by
          have : u - 1 = u + 1 := by calc u - 1 = (u - 1) * (u + 1)⁻¹ * (u + 1) := by field_simp [hu1]
            _ = u + 1 := by rw [heq, one_mul]
          linear_combination -this), Finset.mem_univ _⟩
      · have hu1 : u1 + 1 ≠ 0 := fun h => (Finset.mem_erase.mp h1).1 (by linear_combination h)
        have hu2 : u2 + 1 ≠ 0 := fun h => (Finset.mem_erase.mp h2).1 (by linear_combination h)
        have hcr := congrArg (· * ((u1 + 1) * (u2 + 1))) heq
        field_simp [hu1, hu2] at hcr
        exact (mul_eq_zero.mp (by linear_combination hcr : (2 : ZMod p) * (u1 - u2) = 0)).elim (absurd · h2ne) (by intro h; linear_combination h)
      · have ht1 : 1 - t ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (by linear_combination -h)
        refine ⟨(1 + t) * (1 - t)⁻¹, Finset.mem_erase.mpr ⟨fun h => h2ne (by
          have : 1 + t = -(1 - t) := by calc 1 + t = (1 + t) * (1 - t)⁻¹ * (1 - t) := by field_simp [ht1]
            _ = -(1 - t) := by rw [h]; ring
          linear_combination this), Finset.mem_univ _⟩, ?_⟩
        rw [show (1 + t) * (1 - t)⁻¹ - 1 = 2 * t * (1 - t)⁻¹ by field_simp [ht1]; ring,
          show (1 + t) * (1 - t)⁻¹ + 1 = 2 * (1 - t)⁻¹ by field_simp [ht1]; ring]
        field_simp [ht1, h2ne]
      · have hu1 : u + 1 ≠ 0 := fun h => (Finset.mem_erase.mp hu).1 (by linear_combination h)
        set t := (u - 1) * (u + 1)⁻¹
        have hid : (1 + 6 * t + t ^ 2) * t = (2 * ((u + 1) ^ 2)⁻¹) ^ 2 * ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) := by
          dsimp [t]; field_simp [hu1]; ring
        rw [← map_mul (quadraticChar (ZMod p)) (1 + 6 * t + t ^ 2), hid,
          map_mul (quadraticChar (ZMod p)) ((2 * ((u + 1) ^ 2)⁻¹) ^ 2),
          map_pow, quadraticChar_sq_one (mul_ne_zero h2ne (inv_ne_zero (pow_ne_zero 2 hu1))), one_mul]
    rw [hbij, show ∑ u ∈ Finset.univ.erase (-1 : ZMod p), quadraticChar (ZMod p) ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) =
        ∑ u : ZMod p, quadraticChar (ZMod p) ((u ^ 2 - 1) * (2 * u ^ 2 - 1)) by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod p))]; simp,
      hsq_sum (fun w => quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)))]
    have hsp : ∑ w : ZMod p, (1 + quadraticChar (ZMod p) w) * quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) =
        (∑ w : ZMod p, quadraticChar (ZMod p) ((w - 1) * (2 * w - 1))) +
        ∑ w : ZMod p, quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by rw [add_mul, one_mul, ← map_mul, ← mul_assoc]
    have hS1 : ∑ w : ZMod p, quadraticChar (ZMod p) ((w - 1) * (2 * w - 1)) = -quadraticChar (ZMod p) 2 := by
      rw [← Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) (fun x => quadraticChar (ZMod p) (x * (2 * x + 1))) _
        (fun x => by dsimp; congr 1; ring)]
      have hinv : ∑ x : ZMod p, quadraticChar (ZMod p) (x * (2 * x + 1)) =
          ∑ y : ZMod p, (if y = 0 then (0 : ℤ) else quadraticChar (ZMod p) (2 + y)) := by
        rw [← Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun y => if y = 0 then 0 else quadraticChar (ZMod p) (2 + y)) _ fun y => ?_]
        simp only [Equiv.inv_apply]
        by_cases hy : y = 0
        · subst hy; simp
        · rw [if_neg hy, show y⁻¹ * (2 * y⁻¹ + 1) = (y⁻¹) ^ 2 * (2 + y) by field_simp [hy],
            map_mul, map_pow, quadraticChar_sq_one (inv_ne_zero hy), one_mul]
      rw [hinv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), if_pos rfl, zero_add,
        Finset.sum_congr rfl (fun y hy => if_neg (Finset.mem_erase.mp hy).1)]
      have htot : ∑ y : ZMod p, quadraticChar (ZMod p) (2 + y) = 0 :=
        (Fintype.sum_equiv (Equiv.addLeft (2 : ZMod p)) _ _ fun _ => rfl).trans hsum0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), add_zero] at htot; linarith
    have hS2 : ∑ w : ZMod p, quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) = 0 := by
      have hneg : ∑ w : ZMod p, quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) =
          -∑ w : ZMod p, quadraticChar (ZMod p) (w * (w - 1) * (2 * w - 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv ⟨fun w => 1 - w, fun w => 1 - w, fun _ => by ring, fun _ => by ring⟩ _ _ fun w => ?_
        dsimp; rw [show (1 - w) * (1 - w - 1) * (2 * (1 - w) - 1) = (-1) * (w * (w - 1) * (2 * w - 1)) by ring,
          map_mul (quadraticChar (ZMod p)) (-1), hchi_m1]; ring
      linarith
    rw [hsp, hS1, hS2]; ring
  let v : Fin (p - 1) → ℤ := fun j => quadraticChar (ZMod p) ((j.val + 1 : ℕ) : ZMod p)
  have hMv : (sunMatrix p).mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, sunMatrix, Matrix.of_apply, Pi.zero_apply, v]
    set x : ZMod p := ((i.val + 1 : ℕ) : ZMod p)
    have hx : x ≠ 0 := fun h0 => by
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (i.val + 1) p).mp h0); have := i.isLt; omega
    have hsz : ∑ j : Fin (p - 1), legendreSym p (((i.val + 1 : ℕ) : ℤ) ^ 2 + 6 * ((i.val + 1 : ℕ) : ℤ) * ((j.val + 1 : ℕ) : ℤ) +
        ((j.val + 1 : ℕ) : ℤ) ^ 2) * quadraticChar (ZMod p) ((j.val + 1 : ℕ) : ZMod p) =
        ∑ y : ZMod p, quadraticChar (ZMod p) (x ^ 2 + 6 * x * y + y ^ 2) * quadraticChar (ZMod p) y := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), MulChar.map_zero, mul_zero, zero_add]
      refine Finset.sum_bij (fun (j : Fin (p - 1)) _ => ((j.val + 1 : ℕ) : ZMod p))
        (fun j _ => Finset.mem_erase.mpr ⟨fun h0 => by
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (j.val + 1) p).mp h0); have := j.isLt; omega, Finset.mem_univ _⟩)
        (fun j1 _ j2 _ heq => Fin.ext (by
          have h := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by have := j1.isLt; omega), ZMod.val_natCast_of_lt (by have := j2.isLt; omega)] at h; omega))
        (fun y hy => ⟨⟨y.val - 1, by have := ZMod.val_lt y; omega⟩, Finset.mem_univ _, by
          have hy0 : 0 < y.val := Nat.pos_of_ne_zero fun h => (Finset.mem_erase.mp hy).1 (by rw [← ZMod.natCast_zmod_val y, h]; simp)
          simp [Nat.sub_add_cancel hy0]⟩)
        fun j _ => by
          change quadraticChar (ZMod p) ((((i.val + 1 : ℕ) : ℤ) ^ 2 + 6 * ((i.val + 1 : ℕ) : ℤ) * ((j.val + 1 : ℕ) : ℤ) +
            ((j.val + 1 : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) * _ = _
          dsimp [x]; push_cast; rfl
    rw [hsz, ← Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ (fun _ => rfl), ← mul_zero (quadraticChar (ZMod p) x),
      ← hchar_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.mulLeft₀_apply]
    rw [show x ^ 2 + 6 * x * (x * t) + (x * t) ^ 2 = x ^ 2 * (1 + 6 * t + t ^ 2) by ring,
      map_mul, map_pow, quadraticChar_sq_one hx, one_mul, map_mul]; ring
  by_contra hne
  have hdetq : ((sunMatrix p).map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (sunMatrix p)).det ≠ 0
    rw [← RingHom.map_det]; simp only [Int.coe_castRingHom]; exact_mod_cast hne
  have hq : ((sunMatrix p).map (Int.castRingHom ℚ)).mulVec (fun j => (v j : ℚ)) = 0 := by
    ext i; have hi := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply] at hi ⊢; exact_mod_cast hi
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdetq hq) ⟨0, by have := hp.two_le; omega⟩
  simp [v] at h0

end OMA.P_oeis_a225611

theorem OMA.solution : type_of% @OMA.S_oeis_a225611.main := OMA.P_oeis_a225611.prove_a225611
