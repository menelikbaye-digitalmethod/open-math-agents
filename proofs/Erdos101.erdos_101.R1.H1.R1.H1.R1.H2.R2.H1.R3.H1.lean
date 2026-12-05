import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3
import Mathlib.Tactic

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R3.H1

For any heavy base pair `(a, b) ∈ W1 × W2`, `a ∈ W1` and `b ∈ W2` are distinct points on
`line[ℝ, a, b]` disjoint from `W3`. Under `NonCollinearFor 5 (W1 ∪ W2 ∪ W3)`, at most two
points of `W3` can lie on `line[ℝ, a, b]`. Pigeonholing the third-vertex fiber `F` of size
`≥ η * |W1 ∪ W2 ∪ W3|` across those at most two side witnesses selects a single `z : W3`
serving at least `(η / 2) * |W1 ∪ W2 ∪ W3|` third vertices.
-/

namespace ProofR1H1R1H1R1H2R2H1R3H1

open EuclideanGeometry Finset
open scoped Classical BigOperators

private lemma collinear_affineSpan_pair (p q : ℝ²) :
    Collinear ℝ (line[ℝ, p, q] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨t, by simp [AffineMap.lineMap_apply]⟩

private lemma w3_on_line_card_le_two {W1 W2 W3 : Finset ℝ²}
    (hd12 : Disjoint W1 W2) (hd13 : Disjoint W1 W3) (hd23 : Disjoint W2 W3)
    (hcap : NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²))
    (a : W1) (b : W2) :
    ((Finset.univ : Finset W3).filter
      (fun z : W3 => (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)])).card ≤ 2 := by
  set Z := (Finset.univ : Finset W3).filter
    (fun z : W3 => (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)])
  by_contra! hgt
  let emb : W3 ↪ ℝ² := ⟨Subtype.val, Subtype.val_injective⟩
  let Zm : Finset ℝ² := Z.map emb
  have hab : (a : ℝ²) ≠ (b : ℝ²) := fun eq =>
    Finset.disjoint_left.mp hd12 a.property (eq ▸ b.property)
  have haZm : (a : ℝ²) ∉ Zm := by
    intro hm
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm
    exact Finset.disjoint_left.mp hd13 a.property (hz ▸ z.property)
  have hbZm : (b : ℝ²) ∉ Zm := by
    intro hm
    obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hm
    exact Finset.disjoint_left.mp hd23 b.property (hz ▸ z.property)
  let K : Finset ℝ² := insert (a : ℝ²) (insert (b : ℝ²) Zm)
  have hKcard : 5 ≤ K.card := by
    have h1 : (a : ℝ²) ∉ insert (b : ℝ²) Zm := by
      simp [hab, haZm]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hbZm, Finset.card_map]
    omega
  obtain ⟨U, hUK, hU5⟩ := Finset.exists_subset_card_eq hKcard
  have hUsub : (U : Set ℝ²) ⊆ ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) := by
    intro x hx
    have hxK := hUK hx
    simp only [K, Zm, Finset.mem_insert, Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hxK
    rcases hxK with rfl | rfl | ⟨z, _, rfl⟩
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ a.property))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ b.property))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ z.property)
  have hUline : (U : Set ℝ²) ⊆ (line[ℝ, (a : ℝ²), (b : ℝ²)] : Set ℝ²) := by
    intro x hx
    have hxK := hUK hx
    simp only [K, Zm, Finset.mem_insert, Finset.mem_map, emb, Function.Embedding.coeFn_mk] at hxK
    rcases hxK with rfl | rfl | ⟨z, hzZ, rfl⟩
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact (Finset.mem_filter.mp hzZ).2
  exact hcap (U : Set ℝ²) hUsub U.finite_toSet
    (by rw [Set.ncard_coe_finset]; exact hU5)
    ((collinear_affineSpan_pair (a : ℝ²) (b : ℝ²)).subset hUline)

theorem prove_h1 : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3.H1 := by
  intro η hη
  refine ⟨1, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hcap C P _ hPfib hCprop ab hab
  let n : ℝ := (W1 ∪ W2 ∪ W3).card
  have hn_pos : 0 < n := by
    dsimp [n]
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  let F : Finset W3 := (Finset.univ : Finset W3).filter (fun c => (ab.1, ab.2, c) ∈ C)
  have hFcard : η * n ≤ (F.card : ℝ) := hPfib ab hab
  have hFpos : 0 < F.card := by
    have : (0 : ℝ) < (F.card : ℝ) := lt_of_lt_of_le (mul_pos hη hn_pos) hFcard
    exact_mod_cast this
  let Z : Finset W3 := (Finset.univ : Finset W3).filter
    (fun z : W3 => (z : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (ab.2 : ℝ²)])
  have hZle2 : Z.card ≤ 2 := w3_on_line_card_le_two hd12 hd13 hd23 hcap ab.1 ab.2
  have hex : ∀ c : W3, c ∈ F → ∃ z : W3, z ∈ Z ∧
      ∃ x : W1, ∃ y : W2,
        (x : ℝ²) ∈ line[ℝ, (ab.2 : ℝ²), (c : ℝ²)] ∧
        (y : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (c : ℝ²)] ∧
        (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] := by
    intro c hcF
    have hcC : (ab.1, ab.2, c) ∈ C := (Finset.mem_filter.mp hcF).2
    obtain ⟨_, x, y, z, hx, hy, hz, hxy⟩ := hCprop (ab.1, ab.2, c) hcC
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, x, y, hx, hy, hxy⟩
  let pickZ : W3 → W3 := fun c => if hc : c ∈ F then (hex c hc).choose else Classical.choice ⟨(Finset.card_pos.mp hFpos).choose⟩
  have hpick_mem : ∀ c ∈ F, pickZ c ∈ Z := by
    intro c hc
    simp only [pickZ, dif_pos hc]
    exact (hex c hc).choose_spec.1
  have hpick_prop : ∀ c (hc : c ∈ F), ∃ x : W1, ∃ y : W2,
      (x : ℝ²) ∈ line[ℝ, (ab.2 : ℝ²), (c : ℝ²)] ∧
      (y : ℝ²) ∈ line[ℝ, (ab.1 : ℝ²), (c : ℝ²)] ∧
      (pickZ c : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] := by
    intro c hc
    simp only [pickZ, dif_pos hc]
    exact (hex c hc).choose_spec.2
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hFpos
  have hZne : Z.Nonempty := ⟨pickZ c₀, hpick_mem c₀ hc₀⟩
  let fibZ : W3 → Finset W3 := fun z => F.filter (fun c => pickZ c = z)
  obtain ⟨z₀, hz₀Z, hz₀max⟩ := Z.exists_max_image (fun z => (fibZ z).card) hZne
  have hsum : F.card = ∑ z ∈ Z, (fibZ z).card :=
    Finset.card_eq_sum_card_fiberwise (fun c hc => hpick_mem c hc)
  have hF_le_2 : F.card ≤ 2 * (fibZ z₀).card := by
    calc
      F.card = ∑ z ∈ Z, (fibZ z).card := hsum
      _ ≤ ∑ _z ∈ Z, (fibZ z₀).card := Finset.sum_le_sum fun z hz => hz₀max z hz
      _ = Z.card * (fibZ z₀).card := by simp
      _ ≤ 2 * (fibZ z₀).card := Nat.mul_le_mul_right _ hZle2
  have hF_le_2R : (F.card : ℝ) ≤ 2 * ((fibZ z₀).card : ℝ) := by exact_mod_cast hF_le_2
  refine ⟨z₀, (Finset.mem_filter.mp hz₀Z).2, fibZ z₀, by linarith, ?_⟩
  intro c hcS
  obtain ⟨hcF, hcz⟩ := Finset.mem_filter.mp hcS
  refine ⟨(Finset.mem_filter.mp hcF).2, ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hpick_prop c hcF
  exact ⟨x, y, hx, hy, hcz ▸ hxy⟩

end ProofR1H1R1H1R1H2R2H1R3H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R3.H1 :=
  ProofR1H1R1H1R1H2R2H1R3H1.prove_h1
