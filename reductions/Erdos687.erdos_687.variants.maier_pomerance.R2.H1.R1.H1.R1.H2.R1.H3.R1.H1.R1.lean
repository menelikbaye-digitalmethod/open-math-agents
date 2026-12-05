import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! # Reference below an even prefix through ratio eleven fifths -/

-- Credit: @carterleffen

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
open Filter Finset Real
open scoped Classical

def H1 : Prop := ∀ (P : Finset ℕ) (T : Finset (Finset ℕ)), T⊆P.powerset →
  ∀ u∈T, ∀ hu : u.Nonempty, Even u.card →

    let m := u.min' hu
    let D := fun d : Finset ℕ => ∏ p∈d,(p:ℝ)
    let I := fun d : Finset ℕ => u⊆d ∧ ∀ p∈u,∀ q∈d\u,q < p
    let S := (P.filter (· < m)).powerset.filter fun s => u∪s∈T
    (∑ d∈T.filter I,(-1:ℝ)^d.card/D d) = (∑ s∈S,(-1:ℝ)^s.card/D s)/D u

def H2 : Prop := ∀ K b : ℝ, 0<K → 1<b → ∀ᶠ z : ℝ in atTop,
  let L := log z; let Y := ⌊z^2/L^2⌋₊; let w := L/(log L)^2
  let P := (Icc (⌊w⌋₊+1) ⌊z⌋₊).filter Nat.Prime
  let Q := (range (⌊w⌋₊+1)).filter Nat.Prime
  let v := fun S : Finset ℕ => ∏ p∈S,(1-(p:ℝ)⁻¹)
  let D := fun d : Finset ℕ => ∏ p∈d,(p:ℝ)
  let g := fun d => log (Y/D d)/log w+2-1/100; let e := fun p : ℕ => log p/log w
  let T := P.powerset.filter fun d => ∀ p∈d, let A := d.filter (p ≤ ·)
    Even A.card → max (2*e p) (e p+2) ≤ g A
  ∀ u∈T, ∀ hu : u.Nonempty, Even u.card →
    let m := u.min' hu
    exp (K*(log w)^3) ≤ m → (m:ℝ) ≤ exp (b*K*(log w)^3) → 2 ≤ g u/e m → g u/e m ≤ 11/5 →
    let t := g u/e m
    let S := (P.filter (· < m)).powerset.filter fun s => u∪s∈T
    v Q * (∑ s∈S,(-1:ℝ)^s.card/D s) ≤
      (2*exp eulerMascheroniConstant*log (t-1)/t+1/500)*v (Nat.primesLE m)

def H3 : Prop := ∀ t : ℝ, 2≤t → t≤11/5 →
  2*exp eulerMascheroniConstant*log (t-1)/t+1/500 ≤ 33/100

theorem main : H1 → H2 → H3 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h₁ h₂ h₃
  classical
  intro K b hK hb
  filter_upwards [h₂ K b hK hb] with z hz
  dsimp only at hz ⊢
  intro u hu hne he hlow hhigh ht ht'
  have hpoly := hz u hu hne he hlow hhigh ht ht'
  have hexpand := h₁ _ _ (Finset.filter_subset _ _) u hu hne he
  dsimp only at hexpand
  rw [hexpand]
  have hp := h₃ _ ht ht'
  have hv (v : ℕ) : 0 ≤ ∏ p ∈ Nat.primesLE v, (1-(p:ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p h
    have h₀ : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h₀)
  have hbound := hpoly.trans (mul_le_mul_of_nonneg_right hp (hv _))
  have hD : 0 ≤ ∏ p∈u, (p:ℝ) := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  exact le_of_eq_of_le (by ring) (le_trans (mul_le_mul_of_nonneg_left hbound
    (div_nonneg (Nat.cast_nonneg _) hD)) (le_of_eq (by ring)))

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
