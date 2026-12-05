import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R12.H2.R2.H2.R2 of step Erdos101.erdos_101.R12.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Bipartite Chord-Interior Product Caps, Core Peeling, and Linear Part Floors (`R12.H2.R2.H2.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R12_H2_R2.H2` (subquadratic sparsity of five-free, `C_4`-free
bipartite chord-interior quadruple configurations `(A, B, Q)` with strict cross-ratio `> 1`) by
proving unconditionally:

1. **Exact bipartite chord-interior product caps (`chord_endpoint_cap`, `chord_interior_cap`,
   `chord_cross_cap`)**: `C_4`-freeness (`2 ≤ card(∩) → q = r`) implies injectivity of
   `q ↦ (q.1, q.2.2.2) ∈ A.offDiag`, `q ↦ (q.2.1, q.2.2.1) ∈ B.offDiag`, and
   `q ↦ (q.1, q.2.1) ∈ A ×ˢ B`, giving `|Q'| ≤ |A'| * (|A'| - 1)`, `|Q'| ≤ |B'| * (|B'| - 1)`,
   and `|Q'| ≤ |A'| * |B'|`.
2. **Unconditional linear part-size floors**: combining `(η / 32) * (|A| + |B|)^2 ≤ |Q'|` with
   `|Q'| ≤ |A'| * |B'|` forces `(η / 32) * (|A| + |B|) ≤ |A'|` and `(η / 32) * (|A| + |B|) ≤ |B'|`.

This splits `R12.H2.R2.H2` cleanly into:
- `H1`: iterative bipartite minimum-degree quadruple core peeling `(A, B, Q) ↦ (A', B', Q')`
  retaining `(η / 32) * (|A| + |B|)^2 ≤ |Q'|` and minimum degree `(η / 32) * (|A| + |B|)` on
  every point of `A' ∪ B'`;
- `H2`: sparsity of regularized minimum-degree bipartite chord-interior quadruple configurations
  carrying linear part sizes and all three product caps.
-/

namespace OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Bipartite minimum-degree quadruple core peeling: from `(A, B, Q)` with `Disjoint A B` and
`(1 / 16) * η * (|A| + |B|)^2 ≤ |Q|`, extract `A' ⊆ A`, `B' ⊆ B`, `Q' ⊆ Q` with
`(1 / 32) * η * (|A| + |B|)^2 ≤ |Q'|`, preserving endpoint/interior membership in `A'` and `B'`,
and minimum degree `(1 / 32) * η * (|A| + |B|)` on every point of `A' ∪ B'`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 →
    ∀ (A B : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      Disjoint A B →
      (∀ q ∈ Q, q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B) →
      (1 / 16 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      ∃ (A' B' : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        A' ⊆ A ∧ B' ⊆ B ∧ Q' ⊆ Q ∧
        (∀ q ∈ Q', q.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.2.1 ∈ B' ∧ q.2.2.1 ∈ B') ∧
        (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        ∀ p ∈ A' ∪ B', (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ≤
          ((Q'.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card : ℝ)

/-- Sparsity of regularized minimum-degree bipartite chord-interior quadruple configurations
equipped with linear part sizes and endpoint/interior/cross product caps. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (A B : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      N ≤ A.card + B.card → Disjoint A B →
      (∀ G : Finset ℝ², G ⊆ A ∪ B → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
      (∀ q ∈ Q,
        q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧
        q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          1 < (t2 * (1 - t1)) / (t2 - t1) ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
          q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ≤ (A.card : ℝ) →
      (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ≤ (B.card : ℝ) →
      Q.card ≤ A.card * (A.card - 1) →
      Q.card ≤ B.card * (B.card - 1) →
      Q.card ≤ A.card * B.card →
      (∀ p ∈ A ∪ B, (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ≤
        ((Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card : ℝ)) →
      (Q.card : ℝ) < (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ^ 2

private lemma offDiag_card_eq {α : Type*} [DecidableEq α] (S : Finset α) :
    S.offDiag.card = S.card * (S.card - 1) := by
  rw [Finset.offDiag_card]
  cases h : S.card with
  | zero => simp
  | succ k =>
    have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by rw [Nat.mul_succ, Nat.add_sub_cancel]
    simpa using this

/-- Endpoint pair cap `|Q| ≤ |A| * (|A| - 1)`. -/
theorem chord_endpoint_cap {A : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hQ : ∀ q ∈ Q, q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.1 ≠ q.2.2.2)
    (hc4 : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) :
    Q.card ≤ A.card * (A.card - 1) := by
  have hinj : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.2.2)) (Q : Set _) := by
    intro q hq0 r hr0 heq
    dsimp only at heq
    have hq : q ∈ Q := Finset.mem_coe.mp hq0
    have hr : r ∈ Q := Finset.mem_coe.mp hr0
    obtain ⟨h1, h4⟩ := Prod.mk.inj heq
    have hsub : ({q.1, q.2.2.2} : Finset ℝ²) ⊆
        ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩ ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, by rw [h1]; simp⟩
      · exact Finset.mem_inter.mpr ⟨by simp, by rw [h4]; simp⟩
    have h2 : 2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
        ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card := by
      have hc2 : ({q.1, q.2.2.2} : Finset ℝ²).card = 2 := Finset.card_pair (hQ q hq).2.2
      exact hc2.symm.le.trans (Finset.card_le_card hsub)
    exact hc4 q hq r hr h2
  rw [← Finset.card_image_of_injOn hinj, ← offDiag_card_eq A]
  refine Finset.card_le_card fun xy hxy => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxy
  exact Finset.mem_offDiag.mpr ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2⟩

/-- Interior pair cap `|Q| ≤ |B| * (|B| - 1)`. -/
theorem chord_interior_cap {B : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hQ : ∀ q ∈ Q, q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧ q.2.1 ≠ q.2.2.1)
    (hc4 : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) :
    Q.card ≤ B.card * (B.card - 1) := by
  have hinj : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.2.1, q.2.2.1)) (Q : Set _) := by
    intro q hq0 r hr0 heq
    dsimp only at heq
    have hq : q ∈ Q := Finset.mem_coe.mp hq0
    have hr : r ∈ Q := Finset.mem_coe.mp hr0
    obtain ⟨h2', h3'⟩ := Prod.mk.inj heq
    have hsub : ({q.2.1, q.2.2.1} : Finset ℝ²) ⊆
        ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩ ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, by rw [h2']; simp⟩
      · exact Finset.mem_inter.mpr ⟨by simp, by rw [h3']; simp⟩
    have h2 : 2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
        ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card := by
      have hc2 : ({q.2.1, q.2.2.1} : Finset ℝ²).card = 2 := Finset.card_pair (hQ q hq).2.2
      exact hc2.symm.le.trans (Finset.card_le_card hsub)
    exact hc4 q hq r hr h2
  rw [← Finset.card_image_of_injOn hinj, ← offDiag_card_eq B]
  refine Finset.card_le_card fun xy hxy => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxy
  exact Finset.mem_offDiag.mpr ⟨(hQ q hq).1, (hQ q hq).2.1, (hQ q hq).2.2⟩

/-- Cross endpoint-interior cap `|Q| ≤ |A| * |B|`. -/
theorem chord_cross_cap {A B : Finset ℝ²} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hAB : Disjoint A B)
    (hQ : ∀ q ∈ Q, q.1 ∈ A ∧ q.2.1 ∈ B)
    (hc4 : ∀ q ∈ Q, ∀ r ∈ Q,
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) :
    Q.card ≤ A.card * B.card := by
  have hinj : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² => (q.1, q.2.1)) (Q : Set _) := by
    intro q hq0 r hr0 heq
    dsimp only at heq
    have hq : q ∈ Q := Finset.mem_coe.mp hq0
    have hr : r ∈ Q := Finset.mem_coe.mp hr0
    obtain ⟨h1, h2'⟩ := Prod.mk.inj heq
    have hne : q.1 ≠ q.2.1 := fun h => Finset.disjoint_left.mp hAB (hQ q hq).1 (h ▸ (hQ q hq).2)
    have hsub : ({q.1, q.2.1} : Finset ℝ²) ⊆
        ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩ ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨by simp, by rw [h1]; simp⟩
      · exact Finset.mem_inter.mpr ⟨by simp, by rw [h2']; simp⟩
    have h2 : 2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
        ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card := by
      have hc2 : ({q.1, q.2.1} : Finset ℝ²).card = 2 := Finset.card_pair hne
      exact hc2.symm.le.trans (Finset.card_le_card hsub)
    exact hc4 q hq r hr h2
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  refine Finset.card_le_card fun xy hxy => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxy
  exact Finset.mem_product.mpr (hQ q hq)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R2.H2 := by
  intro h1 h2 η hη hη12
  obtain ⟨N2, hN2⟩ := h2 η hη hη12
  refine ⟨max 1 (⌈(16 * (N2 : ℝ)) / η⌉₊ + 1), fun A B Q hN hAB h5 hQprop hc4 => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨A', B', Q', hA'A, hB'B, hQ'Q, hQ'mem, hQ'ge, hdeg'⟩ :=
    h1 η hη hη12 A B Q hAB
      (fun q hq => ⟨(hQprop q hq).1, (hQprop q hq).2.1, (hQprop q hq).2.2.1, (hQprop q hq).2.2.2.1⟩)
      hge
  have hAB' : Disjoint A' B' := hAB.mono hA'A hB'B
  have hc4' : ∀ q ∈ Q', ∀ r ∈ Q',
      2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
           ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r :=
    fun q hq r hr => hc4 q (hQ'Q hq) r (hQ'Q hr)
  have hQ'prop : ∀ q ∈ Q',
      q.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.2.1 ∈ B' ∧ q.2.2.1 ∈ B' ∧
      q.1 ≠ q.2.2.2 ∧ q.2.1 ≠ q.2.2.1 ∧
      ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
        1 < (t2 * (1 - t1)) / (t2 - t1) ∧
        q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
        q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2 := by
    intro q hq
    have hm := hQ'mem q hq
    have hp := hQprop q (hQ'Q hq)
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩
  have hcapA := chord_endpoint_cap
    (fun q hq => ⟨(hQ'prop q hq).1, (hQ'prop q hq).2.1, (hQ'prop q hq).2.2.2.2.1⟩) hc4'
  have hcapB := chord_interior_cap
    (fun q hq => ⟨(hQ'prop q hq).2.2.1, (hQ'prop q hq).2.2.2.1, (hQ'prop q hq).2.2.2.2.2.1⟩) hc4'
  have hcapAB := chord_cross_cap hAB'
    (fun q hq => ⟨(hQ'prop q hq).1, (hQ'prop q hq).2.2.1⟩) hc4'
  have hSpos : (0 : ℝ) < ((A.card + B.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB'le : B'.card ≤ A.card + B.card :=
    (Finset.card_le_card hB'B).trans (Nat.le_add_left B.card A.card)
  have hA'le : A'.card ≤ A.card + B.card :=
    (Finset.card_le_card hA'A).trans (Nat.le_add_right A.card B.card)
  have hA'ge : (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ≤ (A'.card : ℝ) := by
    have hle : Q'.card ≤ A'.card * (A.card + B.card) :=
      hcapAB.trans (Nat.mul_le_mul_left A'.card hB'le)
    have hR : (Q'.card : ℝ) ≤ (A'.card : ℝ) * ((A.card + B.card : ℕ) : ℝ) := by exact_mod_cast hle
    nlinarith
  have hB'ge : (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ≤ (B'.card : ℝ) := by
    have hle : Q'.card ≤ B'.card * (A.card + B.card) :=
      (by rw [mul_comm]; exact hcapAB : Q'.card ≤ B'.card * A'.card).trans
        (Nat.mul_le_mul_left B'.card hA'le)
    have hR : (Q'.card : ℝ) ≤ (B'.card : ℝ) * ((A.card + B.card : ℕ) : ℝ) := by exact_mod_cast hle
    nlinarith
  have hS'leS : ((A'.card + B'.card : ℕ) : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add (Finset.card_le_card hA'A) (Finset.card_le_card hB'B)
  have hS'ge : (1 / 16 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) ≤ ((A'.card + B'.card : ℕ) : ℝ) := by
    push_cast at hA'ge hB'ge ⊢; linarith
  have hS'N2 : N2 ≤ A'.card + B'.card := by
    have hceil : (16 * (N2 : ℝ)) / η ≤ ((A.card + B.card : ℕ) : ℝ) := by
      have hc : ⌈(16 * (N2 : ℝ)) / η⌉₊ ≤ A.card + B.card := by
        have := (le_max_right 1 (⌈(16 * (N2 : ℝ)) / η⌉₊ + 1)).trans hN
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hmul : (N2 : ℝ) ≤ (1 / 16 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hceil (show (0 : ℝ) ≤ (1 / 16 : ℝ) * η by positivity)
      have heq : (1 / 16 : ℝ) * η * ((16 * (N2 : ℝ)) / η) = (N2 : ℝ) := by field_simp [hη.ne']
      linarith
    exact_mod_cast hmul.trans hS'ge
  have hscale : (1 / 32 : ℝ) * η * ((A'.card + B'.card : ℕ) : ℝ) ≤
      (1 / 32 : ℝ) * η * ((A.card + B.card : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hS'leS (by positivity)
  have hlt := hN2 A' B' Q' hS'N2 hAB'
    (fun G hG => h5 G (hG.trans (Finset.union_subset_union hA'A hB'B)))
    hQ'prop hc4' (hscale.trans hA'ge) (hscale.trans hB'ge) hcapA hcapB hcapAB
    (fun p hp => hscale.trans (hdeg' p hp))
  have hsq : ((A'.card + B'.card : ℕ) : ℝ) ^ 2 ≤ ((A.card + B.card : ℕ) : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) ≤ (1 / 32 : ℝ) * η := by positivity
  nlinarith

end OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2
