import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R6.H2.R3.H2.R1 of step Erdos101.erdos_101.R6.H2.R3.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/3 Dual Star-Cap Closure, Transverse Grid Cap, and Dual Core Peeling (`R6.H2.R3.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R6_H2_R3.H2` (sparsity of dual focal-line transverse systems
`(A, Q, a1, a2, B, Q1, Q2)` with 3-to-1 fiber caps on both anchors) by proving unconditionally:

1. **Exact dual star degree cap and global pair-packing (`dual_star_cap`, `dual_pair_packing`)**:
   any two distinct dual lines `a ≠ b ∈ A` meet in at most one concurrency vertex `q`, giving
   `3 * deg_Q(a) ≤ |A| - 1` for every `a ∈ A` and `12 * |Q| ≤ |A| * (|A| - 1)`.
2. **Sharp universal `1 / 3` closure on `c`**: if `1 / 3 ≤ c` and `1 ≤ |A|`, then `B = ∅`
   (any `b ∈ B` would satisfy `(1 / 3) * |A| ≤ c * |A| ≤ deg_Q(b) ≤ (|A| - 1) / 3`), so
   `(B.card : ℝ) = 0 < c * |A|` holds unconditionally with `N = 1`.
3. **Exact transverse grid cap (`dual_transverse_grid_cap`)**: from the explicit reconstruction
   `(q1, q2) ↦ b`, `B.card ≤ Q1.card * Q2.card`, alongside `3 * Q1.card ≤ A.card - 1` and
   `3 * Q2.card ≤ A.card - 1`.

For `0 < c < 1 / 3`, this splits `R6.H2.R3.H2` cleanly into:
- `H1`: bipartite incidence double-counting on `(B, Q)` (`(c^2 / 4) * |A|^2 ≤ |Q|`) followed by
  iterative complete-4-concurrency minimum-degree core peeling `(A', Q')` with
  `(c^2 / 8) * |A|^2 ≤ |Q'|`, `(3 * c^2 / 2) * |A|^2 ≤ |A'|^2`, and
  `deg_{Q'}(a) ≥ (c^2 / 8) * |A|` for all `a ∈ A'`;
- `H2`: sparsity of dual focal-line transverse systems carrying `|B| ≤ |Q1| * |Q2|` and a
  strictly minimum-degree complete-4-concurrency core `(A', Q')`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Bipartite incidence double-counting on `(B, Q)` and iterative complete-4-concurrency
minimum-degree core peeling (`0 < c < 1 / 3`). -/
def H1 : Prop :=
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  ∀ c : ℝ, 0 < c → c < 1 / 3 →
    ∀ (A Q B : Finset ℝ²), B ⊆ A →
      (∀ q ∈ Q, (A.filter (fun a => inc a q)).card = 4) →
      c * (A.card : ℝ) ≤ (B.card : ℝ) →
      (∀ b ∈ B, c * (A.card : ℝ) ≤ ((Q.filter (fun q => inc b q)).card : ℝ)) →
      ∃ (A' Q' : Finset ℝ²), A' ⊆ A ∧ Q' ⊆ Q ∧
        (∀ q ∈ Q', (A'.filter (fun a => inc a q)).card = 4) ∧
        (c ^ 2 / 8) * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        (3 * c ^ 2 / 2) * (A.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ^ 2 ∧
        ∀ a ∈ A', (c ^ 2 / 8) * (A.card : ℝ) ≤ ((Q'.filter (fun q => inc a q)).card : ℝ)

/-- Sparsity of dual focal-line transverse systems (`0 < c < 1 / 3`) equipped with anchor star caps,
transverse grid cap `|B| ≤ |Q1| * |Q2|`, and a minimum-degree complete-4-concurrency core `(A', Q')`. -/
def H2 : Prop :=
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  ∀ c : ℝ, 0 < c → c < 1 / 3 → ∃ N : ℕ,
    ∀ (A Q A' Q' B Q1 Q2 : Finset ℝ²) (a1 a2 : ℝ²), N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => inc a q)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => inc a q)).card = 4) →
      a1 ∈ A → a2 ∈ A → a1 ≠ a2 →
      B ⊆ A → a1 ∉ B → a2 ∉ B →
      Q1 ⊆ Q.filter (fun q => inc a1 q) → Q2 ⊆ Q.filter (fun q => inc a2 q) →
      B.card ≤ 3 * Q1.card → B.card ≤ 3 * Q2.card →
      3 * Q1.card ≤ A.card - 1 → 3 * Q2.card ≤ A.card - 1 →
      B.card ≤ Q1.card * Q2.card →
      (∀ q ∈ Q1, (B.filter (fun b => inc b q)).card ≤ 3) →
      (∀ q ∈ Q2, (B.filter (fun b => inc b q)).card ≤ 3) →
      (∀ b ∈ B, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 0 ≠ q2 0 ∧
        inc b q1 ∧ inc b q2 ∧
        b 0 = (q1 1 - q2 1) / (q1 0 - q2 0) ∧ b 1 = b 0 * q1 0 - q1 1) →
      c * (A.card : ℝ) ≤ (B.card : ℝ) →
      A' ⊆ A → Q' ⊆ Q →
      (∀ q ∈ Q', (A'.filter (fun a => inc a q)).card = 4) →
      (3 * c ^ 2 / 2) * (A.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ^ 2 →
      (∀ a ∈ A', (c ^ 2 / 8) * (A.card : ℝ) ≤ ((Q'.filter (fun q => inc a q)).card : ℝ)) →
      (Q'.card : ℝ) < (c ^ 2 / 8) * (A.card : ℝ) ^ 2

/-- Two distinct dual lines `a ≠ b` intersect in at most one concurrency vertex `q`. -/
theorem dual_pt_unique {a b q1 q2 : ℝ²} (hne : a ≠ b)
    (h1a : q1 1 = a 0 * q1 0 - a 1) (h1b : q1 1 = b 0 * q1 0 - b 1)
    (h2a : q2 1 = a 0 * q2 0 - a 1) (h2b : q2 1 = b 0 * q2 0 - b 1) : q1 = q2 := by
  have hd0 : a 0 - b 0 ≠ 0 := by
    intro h0
    apply hne; ext i; fin_cases i
    · change a 0 = b 0; linarith
    · change a 1 = b 1; have : a 0 = b 0 := by linarith
      rw [this] at h1a; linarith
  have hx : q1 0 = q2 0 := by
    have : (a 0 - b 0) * (q1 0 - q2 0) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hd0
    linarith
  ext i; fin_cases i
  · change q1 0 = q2 0; exact hx
  · change q1 1 = q2 1; rw [h1a, h2a, hx]

/-- Exact dual star degree cap `3 * deg_Q(a) ≤ |A| - 1` for every `a ∈ A`. -/
theorem dual_star_cap {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4)
    {a : ℝ²} (ha : a ∈ A) :
    3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card - 1 := by
  let Qa := Q.filter (fun q => q 1 = a 0 * q 0 - a 1)
  let fib : ℝ² → Finset ℝ² := fun q => (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a
  have hdisj : (Qa : Set ℝ²).PairwiseDisjoint fib := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨hba, hb1'⟩ := Finset.mem_erase.mp hb1
    obtain ⟨_, hb2'⟩ := Finset.mem_erase.mp hb2
    exact hne (dual_pt_unique hba
      (Finset.mem_filter.mp hb1').2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hb2').2 (Finset.mem_filter.mp hq2).2)
  have hsub : Qa.biUnion fib ⊆ A.erase a := by
    intro b hb
    obtain ⟨q, _, hbq⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hbq
    exact Finset.mem_erase.mpr ⟨hba, (Finset.mem_filter.mp hbA).1⟩
  have hcard3 : ∀ q ∈ Qa, (fib q).card = 3 := by
    intro q hq
    obtain ⟨hqQ, haq⟩ := Finset.mem_filter.mp hq
    dsimp only [fib]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, haq⟩), hQ4 q hqQ]
  calc
    3 * Qa.card = ∑ _q ∈ Qa, 3 := by simp [mul_comm]
    _ = ∑ q ∈ Qa, (fib q).card := Finset.sum_congr rfl fun q hq => (hcard3 q hq).symm
    _ = (Qa.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (A.erase a).card := Finset.card_le_card hsub
    _ = A.card - 1 := Finset.card_erase_of_mem ha

/-- Global dual pair-packing conservation `12 * |Q| ≤ |A| * (|A| - 1)`. -/
theorem dual_pair_packing {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) :
    12 * Q.card ≤ A.card * (A.card - 1) := by
  have hsum : ∑ a ∈ A, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card = 4 * Q.card := by
    calc
      ∑ a ∈ A, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card
          = ∑ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _q ∈ Q, 4 := Finset.sum_congr rfl hQ4
      _ = 4 * Q.card := by simp [mul_comm]
  calc
    12 * Q.card = 3 * (4 * Q.card) := by ring
    _ = 3 * ∑ a ∈ A, (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by rw [hsum]
    _ = ∑ a ∈ A, 3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _a ∈ A, (A.card - 1) := Finset.sum_le_sum fun a ha => dual_star_cap hQ4 ha
    _ = A.card * (A.card - 1) := by simp

/-- Transverse grid cap `|B| ≤ |Q1| * |Q2|` from unique dual-line reconstruction. -/
theorem dual_transverse_grid_cap {B Q1 Q2 : Finset ℝ²}
    (hrec : ∀ b ∈ B, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 0 ≠ q2 0 ∧
      q1 1 = b 0 * q1 0 - b 1 ∧ q2 1 = b 0 * q2 0 - b 1 ∧
      b 0 = (q1 1 - q2 1) / (q1 0 - q2 0) ∧ b 1 = b 0 * q1 0 - q1 1) :
    B.card ≤ Q1.card * Q2.card := by
  have hex : ∀ b ∈ B, ∃ pair : ℝ² × ℝ², pair ∈ Q1 ×ˢ Q2 ∧
      b 0 = (pair.1 1 - pair.2 1) / (pair.1 0 - pair.2 0) ∧
      b 1 = b 0 * pair.1 0 - pair.1 1 := by
    intro b hb
    obtain ⟨q1, hq1, q2, hq2, _, _, _, hb0, hb1⟩ := hrec b hb
    exact ⟨(q1, q2), Finset.mem_product.mpr ⟨hq1, hq2⟩, hb0, hb1⟩
  let emb : ℝ² → ℝ² × ℝ² := fun b => if h : b ∈ B then (hex b h).choose else (0, 0)
  have hinj : Set.InjOn emb (B : Set ℝ²) := by
    intro b1 hb10 b2 hb20 heq
    have hb1 : b1 ∈ B := Finset.mem_coe.mp hb10
    have hb2 : b2 ∈ B := Finset.mem_coe.mp hb20
    have s1 := (hex b1 hb1).choose_spec
    have s2 := (hex b2 hb2).choose_spec
    have e0 : b1 0 = b2 0 := by
      have h1 : b1 0 = ((emb b1).1 1 - (emb b1).2 1) / ((emb b1).1 0 - (emb b1).2 0) := by
        simp only [emb, dif_pos hb1]; exact s1.2.1
      have h2 : b2 0 = ((emb b2).1 1 - (emb b2).2 1) / ((emb b2).1 0 - (emb b2).2 0) := by
        simp only [emb, dif_pos hb2]; exact s2.2.1
      rw [h1, h2, heq]
    have e1 : b1 1 = b2 1 := by
      have h1 : b1 1 = b1 0 * (emb b1).1 0 - (emb b1).1 1 := by
        simp only [emb, dif_pos hb1]; exact s1.2.2
      have h2 : b2 1 = b2 0 * (emb b2).1 0 - (emb b2).1 1 := by
        simp only [emb, dif_pos hb2]; exact s2.2.2
      rw [h1, h2, e0, heq]
    ext i; fin_cases i
    · change b1 0 = b2 0; exact e0
    · change b1 1 = b2 1; exact e1
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  refine Finset.card_le_card fun pair hpair => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpair
  simp only [emb, dif_pos hb]
  exact (hex b hb).choose_spec.1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R3.H2 := by
  intro h1 h2 c hc
  by_cases hbig : 1 / 3 ≤ c
  · refine ⟨1, fun A Q hN _ hQ4 _ _ B _ _ _ _ _ hBA _ _ _ _ _ _ _ _ _ hdeg => ?_⟩
    by_cases hBne : B.Nonempty
    · obtain ⟨b, hb⟩ := hBne
      have hstar := dual_star_cap hQ4 (hBA hb)
      have hdegb := hdeg b hb
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsub : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ A.card by omega), Nat.cast_one]
      have hstarR : (3 : ℝ) * ((Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card : ℝ) ≤
          (A.card : ℝ) - 1 := by
        have : ((3 * (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card : ℕ) : ℝ) ≤
            ((A.card - 1 : ℕ) : ℝ) := by exact_mod_cast hstar
        push_cast [hsub] at this; linarith
      nlinarith
    · have hB0 : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBne)
      rw [hB0]; push_cast
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
  · have hc3 : c < 1 / 3 := not_le.mp hbig
    obtain ⟨N2, hN2⟩ := h2 c hc hc3
    refine ⟨N2, fun A Q hN hle4 hQ4 a1 a2 B Q1 Q2 ha1 ha2 ha12 hBA ha1B ha2B
        hQ1 hQ2 hB1 hB2 hcap1 hcap2 hrec hdeg => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨A', Q', hA'A, hQ'Q, hQ'4, hQ'ge, hA'sq, hA'deg⟩ := h1 c hc hc3 A Q B hBA hQ4 hge hdeg
    have hstar1 : 3 * Q1.card ≤ A.card - 1 :=
      (Nat.mul_le_mul_left 3 (Finset.card_le_card hQ1)).trans (dual_star_cap hQ4 ha1)
    have hstar2 : 3 * Q2.card ≤ A.card - 1 :=
      (Nat.mul_le_mul_left 3 (Finset.card_le_card hQ2)).trans (dual_star_cap hQ4 ha2)
    have hgrid := dual_transverse_grid_cap hrec
    have hlt := hN2 A Q A' Q' B Q1 Q2 a1 a2 hN hle4 hQ4 ha1 ha2 ha12 hBA ha1B ha2B
      hQ1 hQ2 hB1 hB2 hstar1 hstar2 hgrid hcap1 hcap2 hrec hge hA'A hQ'Q hQ'4 hA'sq hA'deg
    linarith

end OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R1
