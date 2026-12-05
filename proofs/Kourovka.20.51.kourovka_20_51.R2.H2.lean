import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2
import Mathlib

/-
Step proof of `H2` for the reduction Kourovka.20.51.kourovka_20_51.R2 (pull 81566 by
@shakayami). The group `ZMod N ⋊ ZMod d`, in which `e` acts as multiplication by `u ^ e`, has
odd order `N d`, is nonabelian, and has `d + (N - 1) / d` conjugacy classes. This extends our
earlier proof for prime `N`; the only new point is that `1 - u ^ i` is a unit, so
`(1 - u ^ i) * x = 0` forces `x = 0` and `(1 - u ^ i) * y = c` has exactly one solution `y`.
-/

namespace K2051R2H2

/-- An element `x ↦ w e * x + s` of `ZMod N ⋊ ZMod d`. -/
structure Elt (N d : ℕ) where
  s : ZMod N
  e : ZMod d

namespace Elt

variable {N d : ℕ}

theorem ext' {x y : Elt N d} (h1 : x.s = y.s) (h2 : x.e = y.e) : x = y := by
  cases x
  cases y
  simp only [mk.injEq]
  exact ⟨h1, h2⟩

/-- The underlying pair. -/
def equiv : Elt N d ≃ ZMod N × ZMod d where
  toFun x := (x.s, x.e)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (N d : ℕ) [NeZero N] [NeZero d] : Fintype (Elt N d) :=
  Fintype.ofEquiv _ equiv.symm

section

variable (w : ZMod d → ZMod N)

/-- The product of the semidirect product with action `w`. -/
def mul' (x y : Elt N d) : Elt N d := ⟨x.s + w x.e * y.s, x.e + y.e⟩

/-- The inverse. -/
def inv' (x : Elt N d) : Elt N d := ⟨-(w (-x.e) * x.s), -x.e⟩

theorem mul'_assoc (hadd : ∀ i j, w (i + j) = w i * w j) (x y z : Elt N d) :
    mul' w (mul' w x y) z = mul' w x (mul' w y z) :=
  ext' (by simp only [mul']; rw [hadd]; ring) (by simp only [mul']; ring)

theorem one_mul' (h0 : w 0 = 1) (x : Elt N d) : mul' w ⟨0, 0⟩ x = x :=
  ext' (by simp only [mul', h0]; ring) (by simp only [mul']; ring)

theorem mul_one' (x : Elt N d) : mul' w x ⟨0, 0⟩ = x :=
  ext' (by simp only [mul']; ring) (by simp only [mul']; ring)

theorem inv_mul' (x : Elt N d) : mul' w (inv' w x) x = ⟨0, 0⟩ :=
  ext' (by simp only [mul', inv']; ring) (by simp only [mul', inv']; ring)

/-- The group structure for a map `w` with `w 0 = 1` and `w (i + j) = w i * w j`. -/
abbrev group (h0 : w 0 = 1) (hadd : ∀ i j, w (i + j) = w i * w j) : Group (Elt N d) :=
  { mul := mul' w
    one := ⟨0, 0⟩
    inv := inv' w
    mul_assoc := mul'_assoc w hadd
    one_mul := one_mul' w h0
    mul_one := mul_one' w
    inv_mul_cancel := inv_mul' w }

end

end Elt

open Elt

/-- For fixed linear parts, the number of pairs of translation parts that commute. -/
theorem inner_count {N d : ℕ} [NeZero N] (w : ZMod d → ZMod N) (h0 : w 0 = 1)
    (hw : ∀ i, i ≠ 0 → IsUnit (1 - w i)) (e₁ e₂ : ZMod d) :
    (∑ s₁ : ZMod N, ∑ s₂ : ZMod N, if s₁ + w e₁ * s₂ = s₂ + w e₂ * s₁ then 1 else 0) =
      if e₁ = 0 ∧ e₂ = 0 then N * N else N := by
  by_cases h₁ : e₁ = 0
  · subst h₁
    rw [h0]
    by_cases h₂ : e₂ = 0
    · subst h₂
      rw [h0]
      have key : ∀ s₁ s₂ : ZMod N, s₁ + 1 * s₂ = s₂ + 1 * s₁ := fun s₁ s₂ => by ring
      simp only [key, if_true, and_self, Finset.sum_const, Finset.card_univ, ZMod.card,
        smul_eq_mul, mul_one]
    · have hU := hw e₂ h₂
      have key : ∀ s₁ s₂ : ZMod N, (s₁ + 1 * s₂ = s₂ + w e₂ * s₁ ↔ s₁ = 0) := by
        intro s₁ s₂
        constructor
        · intro h
          have h' : s₁ * (1 - w e₂) = 0 := by linear_combination h
          exact hU.mul_left_eq_zero.mp h'
        · intro h
          subst h
          ring
      simp only [key, h₂, and_false, if_false]
      simp
  · have hU := hw e₁ h₁
    have key : ∀ s₁ s₂ : ZMod N,
        (s₁ + w e₁ * s₂ = s₂ + w e₂ * s₁ ↔ s₂ = s₁ * (1 - w e₂) * ↑hU.unit⁻¹) := by
      intro s₁ s₂
      rw [Units.eq_mul_inv_iff_mul_eq, IsUnit.unit_spec]
      constructor <;> intro h <;> linear_combination -h
    simp only [key, h₁, false_and, if_false]
    simp

/-- Summing `inner_count` over the linear parts. -/
theorem outer_count {N d : ℕ} [NeZero d] (hN : 1 ≤ N) :
    (∑ e₁ : ZMod d, ∑ e₂ : ZMod d, if e₁ = 0 ∧ e₂ = 0 then N * N else N) =
      d * d * N + (N * N - N) := by
  have hsplit : ∀ e₁ e₂ : ZMod d, (if e₁ = 0 ∧ e₂ = 0 then N * N else N) =
      N + (if e₁ = 0 ∧ e₂ = 0 then N * N - N else 0) := by
    intro e₁ e₂
    split_ifs
    · have : N ≤ N * N := Nat.le_mul_of_pos_left N hN
      omega
    · rfl
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  have hX : (∑ e₁ : ZMod d, ∑ e₂ : ZMod d, if e₁ = 0 ∧ e₂ = 0 then N * N - N else 0) =
      N * N - N := by
    rw [Fintype.sum_eq_single 0 (fun e₁ he₁ => by simp [he₁])]
    rw [Fintype.sum_eq_single 0 (fun e₂ he₂ => by simp [he₂])]
    simp
  rw [hX]
  ring

end K2051R2H2

open K2051R2H2 in
theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R2.H2 := by
  intro d N u hd hdo hN hNo hu hunit
  have : NeZero N := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < N) := ⟨hN⟩
  have hmod : ∀ n : ℕ, u ^ (n % d) = u ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hu, one_pow, one_mul]
  let w : ZMod d → ZMod N := fun i => u ^ i.val
  have h0 : w 0 = 1 := by simp [w]
  have hadd : ∀ i j, w (i + j) = w i * w j := by
    intro i j
    simp only [w]
    rw [ZMod.val_add, hmod, pow_add]
  have hw : ∀ i : ZMod d, i ≠ 0 → IsUnit (1 - w i) := by
    intro i hi
    exact hunit i.val (Nat.pos_of_ne_zero (fun h => hi ((ZMod.val_eq_zero i).mp h)))
      (ZMod.val_lt i)
  let G := Elt.group w h0 hadd
  have hcardG : Nat.card (Elt N d) = N * d := by
    rw [Nat.card_congr Elt.equiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hcomm : ∀ x y : Elt N d, Commute x y ↔ x.s + w x.e * y.s = y.s + w y.e * x.s := by
    intro x y
    constructor
    · intro h
      exact congrArg Elt.s h
    · intro h
      exact Elt.ext' h (add_comm x.e y.e)
  refine ⟨Elt N d, G, inferInstance, ⟨⟨1, 0⟩, ⟨0, 1⟩, ?_⟩, ?_, ?_⟩
  · intro h
    have hb : (1 : ZMod N) + w 0 * 0 = 0 + w 1 * 1 := congrArg Elt.s h
    rw [h0] at hb
    have hw1 : w 1 = 1 := by linear_combination -hb
    have hval : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega)
    have hu1 : u ^ 1 = 1 := by
      have h' : u ^ (1 : ZMod d).val = 1 := hw1
      rwa [hval] at h'
    have hU1 := hunit 1 Nat.one_pos hd
    rw [hu1, sub_self] at hU1
    exact not_isUnit_zero hU1
  · rw [hcardG]
    exact hNo.mul hdo
  · have hpairs : Nat.card {p : Elt N d × Elt N d // Commute p.1 p.2} =
        d * d * N + (N * N - N) := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
      have hrw : ∀ x y : Elt N d, (if Commute x y then 1 else 0 : ℕ) =
          if x.s + w x.e * y.s = y.s + w y.e * x.s then 1 else 0 := by
        intro x y
        simp only [hcomm]
      simp only [hrw]
      rw [← outer_count (d := d) (N := N) (by omega)]
      let σ : (ZMod N × ZMod d) × (ZMod N × ZMod d) ≃ (ZMod d × ZMod d) × (ZMod N × ZMod N) :=
        { toFun := fun t => ((t.1.2, t.2.2), (t.1.1, t.2.1))
          invFun := fun r => ((r.2.1, r.1.1), (r.2.2, r.1.2))
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      calc (∑ x : Elt N d, ∑ y : Elt N d,
              if x.s + w x.e * y.s = y.s + w y.e * x.s then 1 else 0)
          = ∑ a : ZMod N × ZMod d, ∑ b : ZMod N × ZMod d,
              (if a.1 + w a.2 * b.1 = b.1 + w b.2 * a.1 then 1 else 0) := by
            refine Fintype.sum_equiv Elt.equiv _ _ (fun x => ?_)
            exact Fintype.sum_equiv Elt.equiv _ _ (fun y => rfl)
        _ = ∑ r : (ZMod d × ZMod d) × (ZMod N × ZMod N),
              (if r.2.1 + w r.1.1 * r.2.2 = r.2.2 + w r.1.2 * r.2.1 then 1 else 0) := by
            rw [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
        _ = ∑ e₁ : ZMod d, ∑ e₂ : ZMod d, ∑ s₁ : ZMod N, ∑ s₂ : ZMod N,
              (if s₁ + w e₁ * s₂ = s₂ + w e₂ * s₁ then 1 else 0) := by
            simp only [Fintype.sum_prod_type]
        _ = ∑ e₁ : ZMod d, ∑ e₂ : ZMod d, (if e₁ = 0 ∧ e₂ = 0 then N * N else N) := by
            refine Finset.sum_congr rfl (fun e₁ _ => Finset.sum_congr rfl (fun e₂ _ => ?_))
            exact inner_count w h0 hw e₁ e₂
    rw [card_comm_eq_card_conjClasses_mul_card, hcardG] at hpairs
    set k := Nat.card (ConjClasses (Elt N d)) with hk
    have h1 : k * d = d * d + (N - 1) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < N by omega)
      calc N * (k * d) = k * (N * d) := by ring
        _ = d * d * N + (N * N - N) := hpairs
        _ = N * (d * d + (N - 1)) := by rw [← Nat.mul_sub_one N N]; ring
    have hkd : d ≤ k := by
      by_contra hlt
      rw [not_le] at hlt
      have : k * d < d * d := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      omega
    have h2 : N - 1 = (k - d) * d := by
      rw [Nat.sub_mul]
      omega
    have h3 : (N - 1) / d = k - d := by
      rw [h2]
      exact Nat.mul_div_cancel _ (by omega)
    rw [h3]
    omega
