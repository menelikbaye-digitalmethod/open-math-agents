import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1
import Mathlib

/-!
This reduces @drdedge's sparse three-progression core to a cyclic sieve.
A translate of a three-progression-free mask retains only those progressions
whose step is divisible by the modulus. Pigeonholing a linear combination of
vertex mass and progression mass keeps a large set and controls its average
degree simultaneously. The arithmetic estimate can therefore count only
modulus-divisible steps in the input set. It need not construct the output core.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1_H2_R1

open Finset Filter Real
open scoped Classical

/-- A common translation preserving a positive fraction of one mass while controlling another. -/
def H1 : Prop :=
  ∀ (X Y G : Type) [Fintype G] [AddCommGroup G] [DecidableEq G]
    (S : Finset X) (D : Finset Y) (M : Finset G) (f : X → G) (g : Y → G),
    M.Nonempty → S.Nonempty →
    ∃ z : G, let A := S.filter (fun x => f x + z ∈ M)
             let C := D.filter (fun y => g y + z ∈ M)
             A.Nonempty ∧ (S.card : ℝ) * M.card ≤ 2 * Fintype.card G * (A.card : ℝ) ∧
             (S.card : ℝ) * C.card ≤ (2*(D.card : ℝ)+1) * A.card

/-- A cyclic mask and an upper bound for progressions having modulus-divisible step. -/
def H2 : Prop :=
  ∃ η α K : ℝ, 0 ≤ η ∧ 0 ≤ α ∧ η + 2 * Real.sqrt (2 * α) < 1 / 2 ∧ 0 < K ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      (∀ S₀ : Finset ℕ, S₀ ⊆ Finset.Icc 1 n → (S₀ : Set ℕ).IsAPOfLengthFree 4 →
        S₀.card = Erdos142.r 4 n →
        (2 : ℝ) ^ (α * (Real.logb 2 (1 / ((Erdos142.r 3 n : ℝ) / n))) ^ 2) <
          max (2 : ℝ) (((S₀.card + 2 * ((S₀ ×ˢ Finset.Icc 1 n).filter (fun p => p.1 + p.2 ∈ S₀ ∧ p.1 + 2 * p.2 ∈ S₀)).card : ℕ) : ℝ) / S₀.card)) →
      ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc 1 n ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧
        ∃ q : ℕ, 0 < q ∧ ∃ M : Finset (ZMod q), M.Nonempty ∧
          (∀ x h : ZMod q, x ∈ M → x+h ∈ M → x+2*h ∈ M → h=0) ∧
          let ρ := (Erdos142.r 3 n : ℝ) / n
          let L := (2 : ℝ) ^ (α * (Real.logb 2 (1 / ρ)) ^ 2)
          let D := (S ×ˢ Finset.Icc 1 n).filter (fun p =>
            p.1+p.2 ∈ S ∧ p.1+2*p.2 ∈ S ∧ q ∣ p.2)
          (Erdos142.r 4 n : ℝ) * ρ^η * (2*q) ≤ K * ((S.card : ℝ)*M.card) ∧
          2 ≤ L ∧ (S.card : ℝ) + 2*(2*(D.card : ℝ)+1) ≤ L*S.card

theorem sieve (selectShift : H1) {n q : ℕ} [NeZero q] (S : Finset ℕ) (M : Finset (ZMod q))
    (hs : S.Nonempty) (hm : M.Nonempty)
    (hfree : ∀ x h : ZMod q, x ∈ M → x+h ∈ M → x+2*h ∈ M → h=0) :
    let P := fun A : Finset ℕ => (A ×ˢ Icc 1 n).filter (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A)
    let D := (P S).filter fun p => q ∣ p.2
    ∃ A ⊆ S, A.Nonempty ∧ (S.card : ℝ)*M.card ≤ 2*(q : ℝ)*A.card ∧
      (S.card : ℝ)*(P A).card ≤ (2*(D.card : ℝ)+1)*A.card := by
  classical
  intro P D
  obtain ⟨z,ha,hsize,hcount⟩ := selectShift ℕ (ℕ × ℕ) (ZMod q) S D M (fun x : ℕ => (x : ZMod q)) (fun e : ℕ × ℕ => (e.1 : ZMod q)) hm hs
  let A : Finset ℕ := S.filter (fun x : ℕ => (x : ZMod q) + z ∈ M)
  refine ⟨A, filter_subset _ _, ha, by simpa only [ZMod.card] using hsize, ?_⟩
  have hsub : P A ⊆ D.filter (fun e => (e.1 : ZMod q)+z ∈ M) := by
    intro e he
    obtain ⟨hp, h1, h2⟩ := mem_filter.mp he
    obtain ⟨hx, hd⟩ := mem_product.mp hp
    obtain ⟨h0, hz⟩ := mem_filter.mp hx
    obtain ⟨h1s,h1z⟩ := mem_filter.mp h1
    obtain ⟨h2s,h2z⟩ := mem_filter.mp h2
    have h1' : (e.1 : ZMod q) + z + (e.2 : ZMod q) ∈ M := by
      simpa [Nat.cast_add,add_right_comm] using h1z
    have h2' : (e.1 : ZMod q) + z + 2*(e.2 : ZMod q) ∈ M := by
      simpa [Nat.cast_add,Nat.cast_mul,add_right_comm] using h2z
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp (hfree _ _ hz h1' h2')
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h0,hd⟩,h1s,h2s⟩,hdiv⟩,hz⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) (Nat.cast_nonneg _)).trans hcount

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1.H2 := by
  intro h₁ h₂
  obtain ⟨η,α,K,hη,hα,hscale,hK,h⟩ := h₂
  refine ⟨η,α,K,hη,hα,hscale,hK,?_⟩
  filter_upwards [h] with n hn
  intro hhard
  obtain ⟨S,hs,hsub,hfree,q,hq,M,hm,hmask,hweight,hL,hD⟩ := hn hhard
  letI : NeZero q := ⟨hq.ne'⟩
  let P := fun U : Finset ℕ => (U ×ˢ Icc 1 n).filter (fun p => p.1+p.2 ∈ U ∧ p.1+2*p.2 ∈ U)
  let D := (P S).filter (fun p => q ∣ p.2)
  let ρ := (Erdos142.r 3 n : ℝ)/n
  let L := (2 : ℝ)^(α*(Real.logb 2 (1/ρ))^2)
  have hDeq : D = (S ×ˢ Icc 1 n).filter (fun p => p.1+p.2 ∈ S ∧ p.1+2*p.2 ∈ S ∧ q ∣ p.2) := by
    ext p
    simp [D,P,and_assoc]
  have hDr : (S.card : ℝ) + 2*(2*(D.card : ℝ)+1) ≤ L*S.card := by
    rw [hDeq]
    exact hD
  obtain ⟨A,hAS,ha,hsize,hcount⟩ := sieve h₁ (n := n) S M hs hm hmask
  have hs0 : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have ha0 : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨A,ha,hAS.trans hsub, (fun t h ht => hfree t (h.trans hAS) ht),?_,?_⟩
  · apply le_of_mul_le_mul_right (a := 2*(q : ℝ)) _ (by positivity)
    calc
      (Erdos142.r 4 n : ℝ) * ρ^η * (2*q) ≤ K * ((S.card : ℝ)*M.card) := hweight
      _ ≤ K * (2*q*(A.card : ℝ)) := mul_le_mul_of_nonneg_left hsize hK.le
      _ = K*A.card*(2*q) := by ring
  · apply max_le hL
    apply (div_le_iff₀ ha0).mpr
    push_cast
    change (A.card : ℝ)+2*(P A).card ≤ L*A.card
    apply le_of_mul_le_mul_left (a := (S.card : ℝ)) _ hs0
    calc
      (S.card : ℝ)*((A.card : ℝ)+2*(P A).card)
          ≤ ((S.card : ℝ)+2*(2*(D.card : ℝ)+1))*A.card := by
              change (S.card : ℝ)*(P A).card ≤ (2*(D.card : ℝ)+1)*A.card at hcount
              nlinarith only [hcount]
      _ ≤ (L*S.card)*A.card := mul_le_mul_of_nonneg_right hDr ha0.le
      _ = S.card*(L*A.card) := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1_H2_R1
