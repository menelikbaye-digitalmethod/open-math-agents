import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-! # Optimal exceptional differences for four-term-free sets

Sorting the multiplicities of the common differences separately in each
triadic band gives the exact best residual after a prescribed number of
deletions. The number of levels in this computation is at most one third
of the cardinality of the chosen set. Two tests on the input set discharge
cases of the parent estimate, leaving a scalar estimate on the other inputs.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1

open Finset

/-- The residual at optimal legal selectors is the sum of the truncated
level counts. Every other legal choice has at least this residual. -/
def H1 : Prop := by
  classical
  exact ∀ (N m r : ℕ) (B : Finset ℕ), (B : Set ℕ).IsAPOfLengthFree 4 →
    let tail := fun (B : Finset ℕ) (m r : ℕ) =>
      ∑ i ∈ range (N+1), ∑ j ∈ range (B.card/3),
        (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
          j < (if m ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0)).card - r)
    let legal := fun (d : Fin r → ℕ → ℕ) => ∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)
    let residual := fun (d : Fin r → ℕ → ℕ) => ((B ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B ∧ m ∣ p.2 ∧
        ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card
    (∃ d, legal d ∧ residual d = tail B m r) ∧
      ∀ e, legal e → tail B m r ≤ residual e

/-- When deleting one difference per band on the whole set leaves more than
N triples and fewer than half the points have low start degree, bound the
explicit sum of the remaining multiplicities on a nonempty subset. -/
def H2 : Prop := by
  classical
  exact
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    let tail := fun (B : Finset ℕ) (m r : ℕ) =>
      ∑ i ∈ range (N+1), ∑ j ∈ range (B.card/3),
        (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
          j < (if m ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0)).card - r)
    N < tail A 1 1 →
    2*(A.filter (fun x => A.card * ((Icc 1 N).filter fun s => x+s ∈ A ∧ x+2*s ∈ A).card ≤ N)).card < A.card →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * 16^r * (B.card + tail B m r) ≤ L*N*B.card^3

/-- Bound the induced triple count by summing the start degrees of the
chosen points in the original set. -/
theorem low_start (N : ℕ) (A : Finset ℕ) (ha : 0 < A.card) :
    let B := A.filter (fun x => A.card * ((Icc 1 N).filter fun s => x+s ∈ A ∧ x+2*s ∈ A).card ≤ N)
    ((B ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B)).card ≤ N := by
  classical
  let B := A.filter (fun x => A.card * ((Icc 1 N).filter fun s => x+s ∈ A ∧ x+2*s ∈ A).card ≤ N)
  let V := Icc 1 N
  let P := fun (x s : ℕ) => x+s ∈ B ∧ x+2*s ∈ B
  let E := (B ×ˢ V).filter fun p => P p.1 p.2
  change E.card ≤ N
  have sub : B ⊆ A := filter_subset _ _
  have split : E.card = ∑ x ∈ B, (V.filter (P x)).card := by
    simp only [E,card_eq_sum_ones,sum_filter,sum_product]
  have bound (x : ℕ) (hx : x ∈ B) : A.card * (V.filter (P x)).card ≤ N := by
    apply le_trans (Nat.mul_le_mul_left _ (card_le_card (t := V.filter
      (fun s => x+s ∈ A ∧ x+2*s ∈ A)) ?_)) (mem_filter.mp hx).2
    intro s hs
    obtain ⟨hv,h₁,h₂⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hv,sub h₁,sub h₂⟩
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    A.card * E.card = ∑ x ∈ B, A.card * (V.filter (P x)).card := by rw [split,mul_sum]
    _ ≤ ∑ _x ∈ B, N := sum_le_sum bound
    _ = B.card * N := by simp
    _ ≤ A.card * N := Nat.mul_le_mul_right _ (card_le_card sub)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2.H2 := by
  classical
  intro select remaining
  obtain ⟨L, solve⟩ := remaining
  refine ⟨max 32 L, ?_⟩
  intro N A hN sub free flat rich sums
  have ha : A.Nonempty := by
    by_contra! empty
    simp [empty] at rich
  have size : A.card ≤ N := by simpa using card_le_card sub
  let tail := fun (B : Finset ℕ) (m r : ℕ) =>
      ∑ i ∈ range (N+1), ∑ j ∈ range (B.card/3),
        (((Icc 1 N).filter fun s => Nat.log 3 s = i ∧
          j < (if m ∣ s then (B.filter fun x => x+s ∈ B ∧ x+2*s ∈ B).card else 0)).card - r)
  let B := A.filter (fun x => A.card * ((Icc 1 N).filter fun s => x+s ∈ A ∧ x+2*s ∈ A).card ≤ N)
  by_cases first : tail A 1 1 ≤ N
  · obtain ⟨⟨d,legal,eq⟩,_⟩ := select N 1 1 A free
    refine ⟨A,Subset.rfl,ha,1,0,1,by decide,by decide,d,legal,?_⟩
    dsimp only at eq
    erw [eq]
    change A.card^3 * 9^0 * 16^1 * (A.card + tail A 1 1) ≤ max 32 L*N*A.card^3
    calc
      _ ≤ A.card^3 * 9^0 * 16^1 * (N+N) := Nat.mul_le_mul_left _ (Nat.add_le_add size first)
      _ = 32*N*A.card^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  by_cases half : A.card ≤ 2*B.card
  · have non : B.Nonempty := card_pos.mp (by have := card_pos.mpr ha; omega)
    have bsize : B.card ≤ N := (card_le_card (filter_subset _ _)).trans size
    have few := low_start N A (card_pos.mpr ha)
    let d : Fin 0 → ℕ → ℕ := fun u => Fin.elim0 u
    refine ⟨B,filter_subset _ _,non,1,0,0,by decide,by decide,d,(fun u => Fin.elim0 u),?_⟩
    simp only [pow_zero,mul_one,one_dvd,Fin.forall_fin_zero,and_true]
    calc
      _ ≤ (2*B.card)^3 * (N+N) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left half 3) (Nat.add_le_add bsize few)
      _ = 16*N*B.card^3 := by ring
      _ ≤ max 32 L*N*B.card^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((by decide : 16 ≤ 32).trans (le_max_left _ _)))
  obtain ⟨C,hC,non,m,k,r,hm,hk,bound⟩ :=
    solve N A hN sub free flat rich sums (Nat.lt_of_not_ge first) (Nat.lt_of_not_ge half)
  have hfree : (C : Set ℕ).IsAPOfLengthFree 4 := fun Y hY hAP => free Y (hY.trans hC) hAP
  obtain ⟨⟨d,leg,eq⟩,_⟩ := select N m r C hfree
  refine ⟨C,hC,non,m,k,r,hm,hk,d,leg,?_⟩
  dsimp only at eq
  erw [eq]
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R1
