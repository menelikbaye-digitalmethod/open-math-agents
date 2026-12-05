import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R4.H2.R3.H2.R1.H2.R1.H1

Encode each outer pair `(a, d)` forming a four-strip secant by its line `L = line[ℝ, a, d]`.
By `NonCollinearFor 5`, `L ∩ V` contains at most 4 points, so `a` and `d` are uniquely determined
by `L`, giving injectivity of `(a, d) ↦ line[ℝ, a, d]`. Any two of the chosen points
`x L, y L, z L ∈ L` have distinct first coordinates and therefore uniquely determine `L`.
-/

namespace ProofR4H2R3H2R1H2R1H1

open EuclideanGeometry
open scoped Classical Finset

private lemma collinear_of_subset_line {a d : ℝ²} {S : Set ℝ²} (ha : a ∈ S)
    (hS : ∀ p ∈ S, p ∈ line[ℝ, a, d]) : Collinear ℝ S := by
  rw [collinear_iff_of_mem ha]
  refine ⟨a -ᵥ d, fun p hp => ?_⟩
  have hv : p -ᵥ a ∈ (line[ℝ, a, d]).direction :=
    AffineSubspace.vsub_mem_direction (hS p hp) (left_mem_affineSpan_pair ℝ a d)
  rw [direction_affineSpan, vectorSpan_pair] at hv
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨r, ?_⟩
  change r • (a - d) = p - a at hr
  change p = r • (a - d) + a
  rw [hr]
  abel

private lemma ne_of_coord_lt {p q : ℝ²} (h : p 0 < q 0) : p ≠ q :=
  fun heq => lt_irrefl (p 0) (heq ▸ h)

private lemma mem_four_of_nonCollinear {V : Finset ℝ²} (hnc : NonCollinearFor 5 (V : Set ℝ²))
    {s t u : ℝ} (hst : s < t) (htu : t < u)
    {a b c d w : ℝ²} (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∈ V) (hdV : d ∈ V) (hwV : w ∈ V)
    (has : a 0 < s) (hsb : s < b 0) (hbt : b 0 < t) (htc : t < c 0) (hcu : c 0 < u) (hud : u < d 0)
    (hbL : b ∈ line[ℝ, a, d]) (hcL : c ∈ line[ℝ, a, d]) (hwL : w ∈ line[ℝ, a, d]) :
    w = a ∨ w = b ∨ w = c ∨ w = d := by
  by_contra hnot
  have hwa : w ≠ a := fun h => hnot (Or.inl h)
  have hwb : w ≠ b := fun h => hnot (Or.inr (Or.inl h))
  have hwc : w ≠ c := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
  have hwd : w ≠ d := fun h => hnot (Or.inr (Or.inr (Or.inr h)))
  have hab : a ≠ b := ne_of_coord_lt (by linarith)
  have hac : a ≠ c := ne_of_coord_lt (by linarith)
  have had : a ≠ d := ne_of_coord_lt (by linarith)
  have hbc : b ≠ c := ne_of_coord_lt (by linarith)
  have hbd : b ≠ d := ne_of_coord_lt (by linarith)
  have hcd : c ≠ d := ne_of_coord_lt (by linarith)
  let T : Finset ℝ² := {a, b, c, d, w}
  have hTcard : T.card = 5 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hwa.symm])]
    rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hwb.symm])]
    rw [Finset.card_insert_of_notMem (by simp [hcd, hwc.symm])]
    rw [Finset.card_insert_of_notMem (by simp [hwd.symm])]
    simp
  have hTsub : (T : Set ℝ²) ⊆ (V : Set ℝ²) := by
    intro p hp
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hTline : ∀ p ∈ (T : Set ℝ²), p ∈ line[ℝ, a, d] := by
    intro p hp
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    rcases hp with h | h | h | h | h
    · rw [h]; exact left_mem_affineSpan_pair ℝ a d
    · rw [h]; exact hbL
    · rw [h]; exact hcL
    · rw [h]; exact right_mem_affineSpan_pair ℝ a d
    · rw [h]; exact hwL
  have hTcol : Collinear ℝ (T : Set ℝ²) :=
    collinear_of_subset_line (by simp [T]) hTline
  exact hnc (T : Set ℝ²) hTsub T.finite_toSet (by rw [Set.ncard_coe_finset, hTcard]) hTcol

end ProofR4H2R3H2R1H2R1H1

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1_H2_R1.H1 := by
  intro V hnc s t u hst htu
  let E : Finset (ℝ² × ℝ²) := (V ×ˢ V).filter (fun e => e.1 0 < s ∧ u < e.2 0 ∧
    (∃ b ∈ V, s < b 0 ∧ b 0 < t ∧ b ∈ line[ℝ, e.1, e.2]) ∧
    (∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ line[ℝ, e.1, e.2]))
  let A : Finset (AffineSubspace ℝ ℝ²) := E.image (fun e => line[ℝ, e.1, e.2])
  let P : AffineSubspace ℝ ℝ² → Prop := fun L =>
    ∃ p : ℝ² × ℝ² × ℝ²,
      p.1 ∈ V ∧ p.2.1 ∈ V ∧ p.2.2 ∈ V ∧
      p.1 0 < s ∧ s < p.2.1 0 ∧ p.2.1 0 < t ∧ u < p.2.2 0 ∧
      L = line[ℝ, p.1, p.2.2] ∧ p.2.1 ∈ L ∧
      ∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ L
  let pick : AffineSubspace ℝ ℝ² → ℝ² × ℝ² × ℝ² := fun L =>
    if h : P L then Classical.choose h else (0, 0, 0)
  let x : AffineSubspace ℝ ℝ² → ℝ² := fun L => (pick L).1
  let y : AffineSubspace ℝ ℝ² → ℝ² := fun L => (pick L).2.1
  let z : AffineSubspace ℝ ℝ² → ℝ² := fun L => (pick L).2.2
  have hPL : ∀ L ∈ A, P L := by
    intro L hL
    rcases Finset.mem_image.mp hL with ⟨e, he, rfl⟩
    obtain ⟨heV, hes, heu, ⟨b, hbV, hsb, hbt, hbL⟩, ⟨c, hcV, htc, hcu, hcL⟩⟩ :=
      Finset.mem_filter.mp he
    obtain ⟨he1V, he2V⟩ := Finset.mem_product.mp heV
    exact ⟨(e.1, b, e.2), he1V, hbV, he2V, hes, hsb, hbt, heu, rfl, hbL, c, hcV, htc, hcu, hcL⟩
  have hpts : ∀ L ∈ A, x L ∈ V ∧ y L ∈ V ∧ z L ∈ V ∧
      x L 0 < s ∧ s < y L 0 ∧ y L 0 < t ∧ u < z L 0 ∧
      L = line[ℝ, x L, z L] ∧ y L ∈ L ∧
      ∃ c ∈ V, t < c 0 ∧ c 0 < u ∧ c ∈ L := by
    intro L hL
    have h := hPL L hL
    have hpick : pick L = Classical.choose h := dif_pos h
    simpa only [x, y, z, hpick] using Classical.choose_spec h
  have hinjE : Set.InjOn (fun e : ℝ² × ℝ² => line[ℝ, e.1, e.2]) (E : Set (ℝ² × ℝ²)) := by
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    obtain ⟨he₁V, hes₁, heu₁, ⟨b₁, hb₁V, hsb₁, hbt₁, hb₁L⟩, ⟨c₁, hc₁V, htc₁, hcu₁, hc₁L⟩⟩ :=
      Finset.mem_filter.mp he₁
    obtain ⟨he₂V, hes₂, heu₂, _, _⟩ := Finset.mem_filter.mp he₂
    obtain ⟨he₁1V, he₁2V⟩ := Finset.mem_product.mp he₁V
    obtain ⟨he₂1V, he₂2V⟩ := Finset.mem_product.mp he₂V
    have hw1 : e₂.1 ∈ line[ℝ, e₁.1, e₁.2] := heq ▸ left_mem_affineSpan_pair ℝ e₂.1 e₂.2
    have hw2 : e₂.2 ∈ line[ℝ, e₁.1, e₁.2] := heq ▸ right_mem_affineSpan_pair ℝ e₂.1 e₂.2
    have h1 : e₂.1 = e₁.1 := by
      rcases ProofR4H2R3H2R1H2R1H1.mem_four_of_nonCollinear hnc hst htu
          he₁1V hb₁V hc₁V he₁2V he₂1V hes₁ hsb₁ hbt₁ htc₁ hcu₁ heu₁ hb₁L hc₁L hw1 with
        h | h | h | h
      · exact h
      · exfalso; linarith [congrArg (fun p : ℝ² => p 0) h]
      · exfalso; linarith [congrArg (fun p : ℝ² => p 0) h]
      · exfalso; linarith [congrArg (fun p : ℝ² => p 0) h]
    have h2 : e₂.2 = e₁.2 := by
      rcases ProofR4H2R3H2R1H2R1H1.mem_four_of_nonCollinear hnc hst htu
          he₁1V hb₁V hc₁V he₁2V he₂2V hes₁ hsb₁ hbt₁ htc₁ hcu₁ heu₁ hb₁L hc₁L hw2 with
        h | h | h | h
      · exfalso; linarith [congrArg (fun p : ℝ² => p 0) h]
      · exfalso; linarith [congrArg (fun p : ℝ² => p 0) h]
      · exfalso; linarith [congrArg (fun p : ℝ² => p 0) h]
      · exact h
    exact Prod.ext h1.symm h2.symm
  have hcard : E.card ≤ A.card := by
    rw [Finset.card_image_of_injOn hinjE]
  have hxy : Set.InjOn (fun L => (x L, y L)) (A : Set _) := by
    intro L₁ hL₁ L₂ hL₂ heq
    dsimp only at heq
    obtain ⟨hx, hy⟩ := Prod.mk.inj heq
    obtain ⟨_, _, _, hxs₁, hsy₁, _, _, hL₁eq, hyL₁, _⟩ := hpts L₁ hL₁
    obtain ⟨_, _, _, _, _, _, _, hL₂eq, hyL₂, _⟩ := hpts L₂ hL₂
    have hne : x L₁ ≠ y L₁ := ProofR4H2R3H2R1H2R1H1.ne_of_coord_lt (by linarith)
    have h1 : line[ℝ, x L₁, y L₁] = L₁ := by
      conv_rhs => rw [hL₁eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ (x L₁) (z L₁)) (hL₁eq ▸ hyL₁) hne
    have h2 : line[ℝ, x L₂, y L₂] = L₂ := by
      conv_rhs => rw [hL₂eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ (x L₂) (z L₂)) (hL₂eq ▸ hyL₂) (hx ▸ hy ▸ hne)
    rw [← h1, ← h2, hx, hy]
  have hyz : Set.InjOn (fun L => (y L, z L)) (A : Set _) := by
    intro L₁ hL₁ L₂ hL₂ heq
    dsimp only at heq
    obtain ⟨hy, hz⟩ := Prod.mk.inj heq
    obtain ⟨_, _, _, _, _, hyt₁, huz₁, hL₁eq, hyL₁, _⟩ := hpts L₁ hL₁
    obtain ⟨_, _, _, _, _, _, _, hL₂eq, hyL₂, _⟩ := hpts L₂ hL₂
    have hne : y L₁ ≠ z L₁ := ProofR4H2R3H2R1H2R1H1.ne_of_coord_lt (by linarith)
    have h1 : line[ℝ, y L₁, z L₁] = L₁ := by
      conv_rhs => rw [hL₁eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (hL₁eq ▸ hyL₁) (right_mem_affineSpan_pair ℝ (x L₁) (z L₁)) hne
    have h2 : line[ℝ, y L₂, z L₂] = L₂ := by
      conv_rhs => rw [hL₂eq]
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (hL₂eq ▸ hyL₂) (right_mem_affineSpan_pair ℝ (x L₂) (z L₂)) (hy ▸ hz ▸ hne)
    rw [← h1, ← h2, hy, hz]
  have hzx : Set.InjOn (fun L => (z L, x L)) (A : Set _) := by
    intro L₁ hL₁ L₂ hL₂ heq
    dsimp only at heq
    obtain ⟨hz, hx⟩ := Prod.mk.inj heq
    obtain ⟨_, _, _, _, _, _, _, hL₁eq, _, _⟩ := hpts L₁ hL₁
    obtain ⟨_, _, _, _, _, _, _, hL₂eq, _, _⟩ := hpts L₂ hL₂
    rw [hL₁eq, hL₂eq, hx, hz]
  exact ⟨A, x, y, z, hcard, hpts, hxy, hyz, hzx⟩
