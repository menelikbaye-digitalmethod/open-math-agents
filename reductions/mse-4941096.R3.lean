import OMAStatements.S_mse_4941096
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Periodic models of the integer-line digraph question

Source: https://math.stackexchange.com/questions/4941096
Credit: @sunidhiashtekar (Codex)

With a fixed move set, translate negative moves by the smallest move and
positive moves by the largest. These two translates give a new second
neighbor for every first neighbor. The sum of the two moves closest to zero
from opposite sides gives one more. This rules out every one-pattern model,
with no restriction on the bandwidth or outdegree.

The remaining questions are whether an example can be made periodic and
whether a periodic example can have two different local move sets.
-/

namespace OMA.R_mse_4941096_R3

open OMA.S_mse_4941096

theorem secondMoves_card_gt (s : Finset ℤ) (hz : 0 ∉ s)
    (hn : ∃ x ∈ s, x < 0) (hp : ∃ x ∈ s, 0 < x) :
    s.card < ((s.biUnion fun x => s.image (x + ·)) \ s).card := by
  obtain ⟨a, ha, ha0⟩ := hn
  obtain ⟨b, hb, hb0⟩ := hp
  let lo := s.min' ⟨a, ha⟩
  let hi := s.max' ⟨b, hb⟩
  have hlo : lo ∈ s := s.min'_mem _
  have hhi : hi ∈ s := s.max'_mem _
  have bounds {x} (hx : x ∈ s) : lo ≤ x ∧ x ≤ hi :=
    ⟨s.min'_le _ hx, s.le_max' _ hx⟩
  have low : lo < 0 := lt_of_le_of_lt (bounds ha).1 ha0
  have high : 0 < hi := lt_of_lt_of_le hb0 (bounds hb).2
  let f (x : ℤ) := if x < 0 then lo + x else hi + x
  have injective : Function.Injective f := by
    intro x y he
    dsimp [f] at he
    split_ifs at he <;> omega
  have exterior {x} (hx : x ∈ s) : f x < lo ∨ hi < f x := by
    have : x ≠ 0 := fun h => hz (h ▸ hx)
    dsimp [f]
    split_ifs <;> omega
  have sum_mem {x y : ℤ} (hx : x ∈ s) (hy : y ∈ s) (h : x + y ∉ s) :
      x + y ∈ (s.biUnion fun x => s.image (x + ·)) \ s :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩, h⟩
  have image_sub : s.image f ⊆ (s.biUnion fun x => s.image (x + ·)) \ s := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    have outside : f x ∉ s := by
      intro hin
      rcases exterior hx with h | h <;> obtain ⟨_, _⟩ := bounds hin <;> omega
    by_cases h : x < 0
    · simpa only [f, if_pos h] using sum_mem hlo hx (by simpa only [f, if_pos h] using outside)
    · simpa only [f, if_neg h] using sum_mem hhi hx (by simpa only [f, if_neg h] using outside)
  -- The negative move closest to zero and its positive counterpart give one
  -- further sum inside the gap between those two moves.
  let neg := s.filter (· < 0)
  let pos := s.filter (0 < ·)
  have hneg : neg.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, ha0⟩⟩
  have hpos : pos.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, hb0⟩⟩
  let u := neg.max' hneg
  let v := pos.min' hpos
  have hu : u ∈ s ∧ u < 0 := Finset.mem_filter.mp (neg.max'_mem hneg)
  have hv : v ∈ s ∧ 0 < v := Finset.mem_filter.mp (pos.min'_mem hpos)
  have gap : u + v ∉ s := by
    intro h
    rcases lt_trichotomy (u + v) 0 with hlt | heq | hgt
    · have : u + v ≤ u := neg.le_max' _ (Finset.mem_filter.mpr ⟨h, hlt⟩)
      omega
    · exact hz (heq ▸ h)
    · have : v ≤ u + v := pos.min'_le _ (Finset.mem_filter.mpr ⟨h, hgt⟩)
      omega
  have extra : u + v ∉ s.image f := by
    intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    have := bounds hu.1
    have := bounds hv.1
    rcases exterior hx with h | h <;> omega
  rw [← s.card_image_of_injective injective]
  exact Finset.card_lt_card (Finset.ssubset_iff_of_subset image_sub |>.mpr
    ⟨u + v, sum_mem hu.1 hv.1 gap, extra⟩)

/-- Strong connectivity supplies both signs, already from the paths from zero
to its two immediate integer neighbors. -/
theorem strict_growth_of_strongly_connected (s : Finset ℤ) (hz : 0 ∉ s)
    (connected : ∀ a b : ℤ,
      Relation.ReflTransGen (fun x y : ℤ => y - x ∈ s) a b) :
    s.card < ((s.biUnion fun x => s.image (x + ·)) \ s).card := by
  apply secondMoves_card_gt s hz
  · by_contra! nonneg
    have path_bound {b : ℤ}
        (path : Relation.ReflTransGen (fun x y : ℤ => y - x ∈ s) 0 b) : 0 ≤ b := by
      induction path with
      | refl => exact le_rfl
      | tail _ edge ih =>
        have := nonneg _ edge
        omega
    have := path_bound (connected 0 (-1))
    omega
  · by_contra! nonpos
    have path_bound {b : ℤ}
        (path : Relation.ReflTransGen (fun x y : ℤ => y - x ∈ s) 0 b) : b ≤ 0 := by
      induction path with
      | refl => exact le_rfl
      | tail _ edge ih =>
        have := nonpos _ edge
        omega
    have := path_bound (connected 0 1)
    omega

private theorem mem_moves (out : ℤ → Finset ℤ) (v w : ℤ) :
    w - v ∈ ((out v).image (· - v)) ↔ w ∈ out v := by
  simp

theorem not_constant_moves (out : ℤ → Finset ℤ) (graph : exampleGraph out) :
    ¬ (∀ v, ((out v).image (· - v)) = ((out 0).image (· - (0 : ℤ)))) := by
  intro constant
  have at_zero : ((out 0).image (· - (0 : ℤ))) = out 0 := by simp
  have edge (x y : ℤ) : y ∈ out x ↔ y - x ∈ out 0 := by
    rw [← mem_moves out x y, constant x, at_zero]
  have edge_eq : (fun i j : ℤ => j ∈ out i) = (fun i j : ℤ => j - i ∈ out 0) := by
    funext i j
    exact propext (edge i j)
  have connected := graph.2.2.1
  rw [edge_eq] at connected
  have growth := strict_growth_of_strongly_connected (out 0) (graph.1 0) connected
  have sub : ((out 0).biUnion fun x => (out 0).image (x + ·)) \ out 0 ⊆ second out 0 := by
    intro z hz
    obtain ⟨hsum, hout⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨x, hx, hval⟩ := Finset.mem_biUnion.mp hsum
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hval
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨x, hx, (edge x (x+y)).mpr (by simpa using hy)⟩, hout⟩
  exact (Nat.not_lt_of_ge ((Finset.card_le_card sub).trans (graph.2.2.2.2 0).ge)) growth

/-- A periodic-model property: any example implies the existence of an example
whose finite move pattern repeats after a positive number of vertices. -/
def H1 : Prop :=
  (∃ out, exampleGraph out) → ∃ out, exampleGraph out ∧
    ∃ p : ℕ, 0 < p ∧ Function.Periodic (fun v => (out v).image (· - v)) (p : ℤ)

/-- Exclude periodic examples that use distinct move sets at two vertices. -/
def H2 : Prop :=
  ∀ (out : ℤ → Finset ℤ) (p : ℕ), 0 < p → Function.Periodic (fun v => (out v).image (· - v)) (p : ℤ) →
    (∃ u v : ℤ, ((out u).image (· - u)) ≠ ((out v).image (· - v))) → ¬ exampleGraph out

theorem main : H1 → H2 → type_of% @OMA.S_mse_4941096.main := by
  intro periodic varying hex
  obtain ⟨out, graph, p, hp, period⟩ := periodic hex
  have nonconstant := not_constant_moves out graph
  push Not at nonconstant
  obtain ⟨v, hv⟩ := nonconstant
  exact varying out p hp period ⟨v, 0, hv⟩ graph

end OMA.R_mse_4941096_R3
