import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
# Testing first arithmetic Folkman obstructions at dyadic midpoints

József Balogh, Hong Liu and Maryam Sharifzadeh study the first interval admitting
a four-progression-free set that cannot be colored with q three-free colors.
Philip Hall's marriage theorem pairs local colors in the two halves whenever
every oversized rectangle of color labels contains a pair free of crossing triples.
The remaining arithmetic question concerns a single doubling step at powers of two.
Subadditivity of the four-free extremal number costs a factor of at most eight.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

/-- A crossing triple has its first and last points on opposite sides of the cut. -/
def H1 : Prop :=
  let crosses := fun (D : ℕ) (S : Finset ℕ) =>
    ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a + 2*d ∧
      a ∈ S ∧ a + d ∈ S ∧ a + 2*d ∈ S
  ∀ (q D : ℕ) (A B : Fin q → Finset ℕ),
    (∀ i, A i ⊆ Icc 1 D ∧ ((A i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
    (∀ j, B j ⊆ Icc (D+1) (2*D) ∧ ((B j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
    (∀ I J : Finset (Fin q), q < I.card + J.card →
      ∃ i ∈ I, ∃ j ∈ J, ¬ crosses D (A i ∪ B j)) →
    ∃ C : Fin q → Finset ℕ, univ.biUnion A ∪ univ.biUnion B ⊆ univ.biUnion C ∧
      ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3

/-- A one-scale estimate about midpoint collisions between two adjacent palettes.
Only powers of two occur, and the scale hypothesis concerns four-free sets in one half. -/
def H2 : Prop :=
  let crosses := fun (D : ℕ) (S : Finset ℕ) =>
    ∃ a d : ℕ, 0 < d ∧ a ≤ D ∧ D < a + 2*d ∧
      a ∈ S ∧ a + d ∈ S ∧ a + 2*d ∈ S
  ∃ K : ℕ, ∀ k q : ℕ, let D := 2^k
    0 < q → K*D < q^2 * r 4 D →
    (∀ Y : Finset ℕ, Y ⊆ Icc 1 D → (Y : Set ℕ).IsAPOfLengthFree 4 →
      ∃ C : Fin q → Finset ℕ, Y ⊆ univ.biUnion C ∧
        ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
    ∀ X : Finset ℕ, X ⊆ Icc 1 (2*D) → (X : Set ℕ).IsAPOfLengthFree 4 →
    ∃ A B : Fin q → Finset ℕ, X ⊆ univ.biUnion A ∪ univ.biUnion B ∧
      (∀ i, A i ⊆ X ∩ Icc 1 D ∧ ((A i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (∀ j, B j ⊆ X ∩ Icc (D+1) (2*D) ∧ ((B j : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      ∀ I J : Finset (Fin q), q < I.card + J.card →
        ∃ i ∈ I, ∃ j ∈ J, ¬ crosses D (A i ∪ B j)

theorem dyadic_before {L : ℕ} (hl : 1 < L) :
    ∃ k : ℕ, 2^k < L ∧ L ≤ 2 * 2^k := by
  let k := Nat.log 2 (L-1)
  have low := Nat.pow_log_le_self 2 (x := L-1) (by omega)
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (L-1)
  rw [pow_succ] at high
  exact ⟨k, by dsimp [k]; omega, by dsimp [k]; omega⟩

theorem short_palette {q L : ℕ} (hq : 0 < q) (hL : L ≤ 1)
    {X : Finset ℕ} (inside : X ⊆ Icc 1 L) :
    ∃ C : Fin q → Finset ℕ, X ⊆ univ.biUnion C ∧
      ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
  refine ⟨fun _ => Icc 1 1, ?_, ?_⟩
  · intro x hx
    exact mem_biUnion.mpr ⟨⟨0, hq⟩, mem_univ _, Icc_subset_Icc_right hL (inside hx)⟩
  · intro i
    apply free_of_noAP (by decide)
    rintro ⟨a, d, hd, h⟩
    have h0 : a ∈ Icc 1 1 := by simpa using h 0 (by decide)
    have h1 : a+d ∈ Icc 1 1 := by simpa using h 1 (by decide)
    have := (mem_Icc.mp h0).1
    have := (mem_Icc.mp h1).2
    omega

theorem eight_intervals (D : ℕ) : r 4 (8*D) ≤ 8 * r 4 D := by
  have a : r 4 (2*D) ≤ 2*r 4 D := maxCard_double_le 4 D
  have b : r 4 (2*(2*D)) ≤ 2*r 4 (2*D) := maxCard_double_le 4 (2*D)
  have c : r 4 (2*(2*(2*D))) ≤ 2*r 4 (2*(2*D)) := maxCard_double_le 4 (2*(2*D))
  rw [show 8*D = 2*(2*(2*D)) by omega]
  omega

/-- Conditioning only on the first failing scale suffices for the entire extremal number
at four times that scale. In particular the set being measured need not be uncolorable. -/
theorem first_scale_bound (glue : H1) (scale : H2) :
    let paint := fun (q : ℕ) (S : Finset ℕ) =>
      ∃ C : Fin q → Finset ℕ, S ⊆ univ.biUnion C ∧
        ∀ i, ((C i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3
    ∃ C : ℕ, ∀ (q L : ℕ) (X : Finset ℕ), 0 < q → X ⊆ Icc 1 L →
      (X : Set ℕ).IsAPOfLengthFree 4 → ¬ paint q X →
      (∀ D < L, ∀ Y : Finset ℕ, Y ⊆ Icc 1 D → (Y : Set ℕ).IsAPOfLengthFree 4 → paint q Y) →
      q^2 * r 4 (4*L) ≤ C*L := by
  obtain ⟨K, step⟩ := scale
  refine ⟨8*K, ?_⟩
  intro q L X hq inside four fails smaller
  have hl : 1 < L := by
    by_contra! short
    exact fails (short_palette hq short inside)
  obtain ⟨k, hlow, hhigh⟩ := dyadic_before hl
  let D : ℕ := 2^k
  change D < L at hlow
  change L ≤ 2*D at hhigh
  have gap : q^2 * r 4 D ≤ K*D := by
    by_contra! large
    obtain ⟨A, B, cover, left, right, pairs⟩ :=
      step k q hq large (smaller D hlow) X (inside.trans (Icc_subset_Icc_right hhigh)) four
    obtain ⟨F, hF, clean⟩ := glue q D A B
      (fun i => ⟨(left i).1.trans inter_subset_right, (left i).2⟩)
      (fun i => ⟨(right i).1.trans inter_subset_right, (right i).2⟩) pairs
    exact fails ⟨F, cover.trans hF, clean⟩
  have cap : r 4 (4*L) ≤ 8*r 4 D :=
    (maxCard_monotone 4 (by omega : 4*L ≤ 8*D)).trans (eight_intervals D)
  calc
    q^2 * r 4 (4*L) ≤ q^2 * (8*r 4 D) := Nat.mul_le_mul_left _ cap
    _ = 8*(q^2 * r 4 D) := by ring
    _ ≤ 8*(K*D) := Nat.mul_le_mul_left _ gap
    _ = 8*K*D := by ring
    _ ≤ 8*K*L := Nat.mul_le_mul_left _ hlow.le

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro glue profile
  obtain ⟨K, bound⟩ := first_scale_bound glue profile
  refine ⟨K, ?_⟩
  intro q L hq first_bad previous Z zinside zfree _ _ _
  obtain ⟨X, inside, four, fails⟩ := first_bad
  have cost := bound q L X hq inside four fails (by
    intro D hd Y hy yf
    by_contra hn
    exact previous D hd ⟨Y, hy, yf, hn⟩)
  exact (Nat.mul_le_mul_left (q^2) (card_le_maxCard zinside zfree)).trans cost

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1
