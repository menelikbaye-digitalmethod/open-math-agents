import OMAReductions.R_Erdos104_erdos_104_R2
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Discard centers with more than K contacts. Each such center through a
point uses at least K other points, and each pair occurs at most twice.
Truncation preserves the minimum point degree up to a factor of two. -/
namespace OMA.R_Erdos104_erdos_104_R2_H3_R1

open Finset EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ (P D : Finset ℝ²) (K : ℕ),
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (D.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card ≤ 2) →
    (∀ c ∈ D, K < (P.filter (fun p => dist p c = 1)).card) →
    ∀ p ∈ P, (D.filter (fun c => dist p c = 1)).card * K ≤ P.card * 2

def H2 : Prop :=
  ∀ (K : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ P C : Finset ℝ², N ≤ P.card →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (C.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card ≤ 2) →
    (∀ c ∈ C, 3 ≤ (P.filter (fun p => dist p c = 1)).card ∧
      (P.filter (fun p => dist p c = 1)).card ≤ K) →
    (∀ p ∈ P, δ * (P.card : ℝ) ≤ ((C.filter (fun c => dist p c = 1)).card : ℝ)) →
    (C.card : ℝ) ≤ δ * (P.card : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R2.H3 := by
  classical
  intro star bounded η hη
  obtain ⟨K, hk⟩ := exists_nat_gt (4 / η)
  have hK : 0 < (K : ℝ) := (div_pos (by norm_num) hη).trans hk
  have hscale : 2 ≤ (η/2) * (K : ℝ) := by
    have := (div_lt_iff₀ hη).mp hk
    linarith
  obtain ⟨N, sparse⟩ := bounded K (η/2) (by positivity)
  refine ⟨N, ?_⟩
  intro P C hn pair rich degree
  let small (c : ℝ²) := (P.filter (fun p => dist p c = 1)).card ≤ K
  let B := C.filter small
  let D := C.filter (fun c => ¬ small c)
  have inherit (A : Finset ℝ²) (sub : A ⊆ C) (p) (hp : p ∈ P) (q) (hq : q ∈ P) (hne : p ≠ q) :
      (A.filter (fun c => dist p c = 1 ∧ dist q c = 1)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ sub)).trans (pair p hp q hq hne)
  have hD (p) (hp : p ∈ P) :
      ((D.filter (fun c => dist p c = 1)).card : ℝ) ≤ (η/2)*P.card := by
    have a := star P D K (inherit D (filter_subset ..))
      (fun c hc => lt_of_not_ge (mem_filter.mp hc).2) p hp
    have b : ((D.filter (fun c => dist p c = 1)).card : ℝ)*K ≤ (P.card : ℝ)*2 := by exact_mod_cast a
    apply le_of_mul_le_mul_right (a := (K : ℝ)) _ hK
    nlinarith only [b, mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)]
  have part : B ∪ D = C := filter_union_filter_not_eq ..
  have dis : Disjoint B D := disjoint_filter_filter_not ..
  have low := sparse P B hn (inherit B (filter_subset ..))
    (fun c hc => ⟨rich c (mem_filter.mp hc).1, (mem_filter.mp hc).2⟩) (by
      intro p hp
      have h := degree p hp
      have eq := card_union_of_disjoint (dis.mono (filter_subset (fun c => dist p c = 1) B)
        (filter_subset (fun c => dist p c = 1) D))
      rw [← filter_union,part] at eq
      have er := congrArg (fun x : ℕ => (x:ℝ)) eq
      push_cast at er
      linarith [hD p hp])
  have hcard := card_nsmul_le_card_nsmul (fun (c p : ℝ²) => dist p c = 1)
    (s := D) (t := P) (m := (1:ℝ)) (n := η/2*P.card) (by
      intro c hc
      have h := rich c (mem_filter.mp hc).1
      change (1:ℝ) ≤ ((P.filter (fun p => dist p c = 1)).card : ℝ)
      exact_mod_cast (show 1 ≤ (P.filter (fun p => dist p c = 1)).card by omega)) (fun p hp => hD p hp)
  simp only [nsmul_eq_mul, mul_one] at hcard
  have eq := card_union_of_disjoint dis
  rw [part] at eq
  have er := congrArg (fun x : ℕ => (x:ℝ)) eq
  push_cast at er
  nlinarith only [er,low,hcard]

end OMA.R_Erdos104_erdos_104_R2_H3_R1
