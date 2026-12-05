import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2
import Mathlib

-- Credit: @vavo

/-! Compare finite dyadic descent with the growth from principal cocycles.
H1 is a finite-level Kummer count before quotienting by coboundaries.
H2 asks for one level at which locally soluble cocycles grow more slowly
than an extra dyadic direction on top of the principal contribution.
One such level excludes a point of the corresponding exact order in Sha. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3
open WeierstrassCurve ContinuousCohomology

private theorem bounded_of_small_layer {A : Type*} [AddCommGroup A]
    (finite : ∀ n : ℕ, Finite {x : A // (2^n : ℕ) • x=0})
    (m : ℕ) (small : Nat.card {x : A // (2^m : ℕ) • x=0} < 2^m) :
    ∃ B : ℕ, ∀ n : ℕ, Nat.card {x : A // (2^n : ℕ) • x=0} ≤ B := by
  classical
  let L (n : ℕ) := (nsmulAddMonoidHom (α := A) (2^n)).ker
  have fin (n : ℕ) : Finite (L n) := finite n
  have absent (x : A) : addOrderOf x ≠ 2^m := by
    intro eq
    have h : x ∈ L m := by change (2^m : ℕ) • x=0; rw [← eq,addOrderOf_nsmul_eq_zero]
    let y : L m := ⟨x,h⟩
    have order : addOrderOf y=2^m := by rw [← eq]; exact (AddSubgroup.addOrderOf_coe y).symm
    have bound : addOrderOf y ≤ Nat.card (L m) := addOrderOf_le_card
    rw [order] at bound
    exact small.not_ge bound
  refine ⟨Nat.card (L m),fun n => ?_⟩
  have le : L n ≤ L m := by
    intro x hx
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (show (2^n : ℕ) • x=0 from hx))
    by_cases h : k ≤ m
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hk ▸ pow_dvd_pow 2 h)
    · have order : orderOf (Multiplicative.ofAdd x)=2^k := hk
      exact False.elim (absent _ (orderOf_pow_orderOf_div (x := Multiplicative.ofAdd x)
        (by rw [order]; positivity) (by rw [order]; exact pow_dvd_pow 2 (by omega : m ≤ k))))
  exact Nat.card_le_card_of_injective (AddSubgroup.inclusion le) (AddSubgroup.inclusion_injective le)

def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    let X := E.galoisRepresentation
    let C := Nat.card {z : cocycles X 1 // π X 1 z=0 ∧ (2 : ℕ) • z=0}
    let S := fun n : ℕ => Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2^n : ℕ) • z=0}
    ∀ n : ℕ, Finite {x : E.tateShafarevich // (2^n : ℕ) • x=0} ∧
      S n=C^n * Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x=0}

def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    let X := E.galoisRepresentation
    let C := Nat.card {z : cocycles X 1 // π X 1 z=0 ∧ (2 : ℕ) • z=0}
    let S := fun n : ℕ => Nat.card {z : cocycles X 1 // π X 1 z ∈ E.tateShafarevich ∧ (2^n : ℕ) • z=0}
    ∃ n : ℕ, S n < (C*2)^n


theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H1 := by
  intro counts growth E hE
  obtain ⟨n,hn⟩ := growth E
  have eq := (counts E n).2
  rw [eq,mul_pow] at hn
  exact bounded_of_small_layer (fun m => (counts E m).1) n (Nat.lt_of_mul_lt_mul_left hn)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3
