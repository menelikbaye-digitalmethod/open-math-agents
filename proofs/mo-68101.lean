import OMAStatements.S_mo_68101
import Mathlib

namespace MO68101

open OMA.S_mo_68101

theorem solution : type_of% @OMA.S_mo_68101.main := by
  intro F _ _ A _ _ _ J hnil
  refine ⟨fun φ => ?_⟩
  -- the group has 8 elements
  have hG : Nat.card (onePlus J) = 8 := by
    rw [Nat.card_congr φ.toEquiv]; simp [Nat.card_eq_fintype_card]
  -- J has 8 elements: u ↦ u - 1 is a bijection onto J
  have hJ : Nat.card J = 8 := by
    rw [← hG]
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun u => ⟨((u : Aˣ) : A) - 1, u.2⟩) ⟨?_, ?_⟩
    · intro u v h
      have h' : ((u : Aˣ) : A) = ((v : Aˣ) : A) := by
        have := congrArg Subtype.val h; simpa using this
      exact Subtype.ext (Units.ext h')
    · intro j
      have hu : IsUnit (1 + (j : A)) := (hnil j j.2).isUnit_one_add
      refine ⟨⟨hu.unit, ?_⟩, ?_⟩
      · show ((hu.unit : Aˣ) : A) - 1 ∈ J
        simp [IsUnit.unit_spec]
      · apply Subtype.ext; simp [IsUnit.unit_spec]
  -- characteristic 2
  have : Finite J := Nat.finite_of_card_ne_zero (by omega)
  have : Module.Finite F J := Module.Finite.of_finite
  have hcardJ : Nat.card J = Nat.card F ^ Module.finrank F J := Module.natCard_eq_pow_finrank
  obtain ⟨p, hchar, n, hp, hF⟩ := FiniteField.card' F
  have hFn : Nat.card F = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hF
  have hd0 : Module.finrank F J ≠ 0 := by
    intro h; rw [h, pow_zero] at hcardJ; omega
  have hp2 : p = 2 := by
    have h8 : p ∣ 2 ^ 3 := by
      rw [show (2:ℕ) ^ 3 = 8 by norm_num, ← hJ, hcardJ, hFn, ← pow_mul]
      exact dvd_pow_self p (by positivity)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h8)
  subst hp2
  have two_zero : (2 : A) = 0 := by
    have : (2 : F) = 0 := CharP.cast_eq_zero F 2
    have h := congrArg (algebraMap F A) this
    rwa [map_ofNat, map_zero] at h
  have hd3 : Module.finrank F J ≤ 3 := by
    by_contra hcon
    push Not at hcon
    have h2F : 2 ≤ Nat.card F := by
      rw [hFn]; exact Nat.le_self_pow (PNat.ne_zero n) 2 |>.trans' le_rfl
    have : 2 ^ 4 ≤ Nat.card F ^ Module.finrank F J :=
      (Nat.pow_le_pow_left h2F 4).trans (Nat.pow_le_pow_right (by omega) hcon)
    rw [← hcardJ, hJ] at this; norm_num at this
  -- the generator
  set g : onePlus J := φ.symm (Multiplicative.ofAdd 1) with hg
  have hord : orderOf g = 8 := by
    rw [hg, MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  set x : A := (((g : Aˣ) : A)) - 1 with hx
  have hxJ : x ∈ J := g.2
  -- left multiplication by x on J
  let T : J →ₗ[F] J :=
    { toFun := fun y => ⟨x * y, J.mul_mem hxJ y.2⟩
      map_add' := fun a b => by ext; simp [mul_add]
      map_smul' := fun c a => by ext; simp }
  have hT : ∀ k (y : J), ((T ^ k) y : A) = x ^ k * y := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', Module.End.mul_apply]; simp [T, ih, pow_succ', mul_assoc]
  have hTnil : IsNilpotent T := by
    obtain ⟨m, hm⟩ := hnil x hxJ
    exact ⟨m, LinearMap.ext fun y => Subtype.ext (by rw [hT]; simp [hm])⟩
  have hTd : T ^ Module.finrank F J = 0 := by
    simpa [IsNilpotent.charpoly_eq_X_pow_finrank hTnil, map_pow, Polynomial.aeval_X]
      using T.aeval_self_charpoly
  have hT3 : T ^ 3 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd3
    rw [hk, pow_add] at *
    simp [hTd]
  have hx4 : x ^ 4 = 0 := by
    have := congrArg (fun L => ((L ⟨x, hxJ⟩ : J) : A)) hT3
    simp only [hT, LinearMap.zero_apply, ZeroMemClass.coe_zero] at this
    rw [pow_succ]; exact this
  -- (1 + x)^4 = 1 + x^4 = 1
  have hg4 : g ^ 4 = 1 := by
    apply Subtype.ext; apply Units.ext
    have hgx : ((g : Aˣ) : A) = 1 + x := by rw [hx]; abel
    have h2x : ∀ y : A, 2 * y = 0 := fun y => by rw [two_zero, zero_mul]
    simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one]
    rw [hgx]
    have : (1 + x) ^ 4 = 1 + x ^ 4 + 2 * (2 * x + 3 * x ^ 2 + 2 * x ^ 3) := by
      rw [(Commute.one_left x).add_pow]
      simp [Finset.sum_range_succ, Nat.choose]
      noncomm_ring
    rw [this, hx4, h2x]; simp
  have := orderOf_dvd_of_pow_eq_one hg4
  rw [hord] at this
  norm_num at this

end MO68101

theorem OMA.solution : type_of% @OMA.S_mo_68101.main := MO68101.solution
