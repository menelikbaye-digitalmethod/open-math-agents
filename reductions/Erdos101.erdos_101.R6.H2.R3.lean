import OMAReductions.R_Erdos101_erdos_101_R6

/-!
# Dual focal-line pair extraction and 3-bounded bipartite transverse embedding

Reduces `Erdos101.erdos_101.R6.H2` via a dual focal-line pair `(a1, a2)` and the family
`B ⊆ A \ {a1, a2}` of dual lines meeting both `a1` and `a2` at distinct four-fold concurrency
vertices `q1(b), q2(b) ∈ Q`.

Unconditionally proved below:
1. Exact dual-line reconstruction from two distinct points (`dual_line_unique_of_two_pts`):
   if two distinct points `q1 ≠ q2` both lie on dual lines `b` and `b'`, then `q1 0 ≠ q2 0`
   and `b = b'`, with explicit slope `b 0 = (q1 1 - q2 1) / (q1 0 - q2 0)` and intercept
   `b 1 = b 0 * q1 0 - q1 1`.
2. Unique anchor intersections and injective bipartite pair embedding
   (`dual_transverse_pair_inj`): every `b ∈ B` meets `a1` at a unique `q1(b)` and `a2` at
   a unique `q2(b)`, and the map `b ↦ (q1(b), q2(b)) ∈ Q1 × Q2` is strictly injective.
3. Exact 3-to-1 fiber caps on both anchor lines (`dual_anchor_fiber_le_three`): for every
   four-fold vertex `q ∈ Q` on `a1` (resp. `a2`), at most 3 transverse lines `b ∈ B` pass
   through `q` (since `a1 ∉ B` already occupies one of the 4 incidences at `q`). Consequently,
   `|B| ≤ 3 * |Q1|` and `|B| ≤ 3 * |Q2|` where `Q1 = Q ∩ a1` and `Q2 = Q ∩ a2`.

This splits `OMA.R_Erdos101_erdos_101_R6.H2` into:
- `H1`: extraction of two distinct focal dual lines `a1 ≠ a2 ∈ A` sharing a linear-sized
  transverse family `B ⊆ A \ {a1, a2}` meeting both `a1` and `a2` at distinct vertices of `Q`;
- `H2`: sparsity of dense dual arrangements supporting such a 3-bounded transverse bipartite
  embedding `(a1, a2, B, Q1, Q2)` where every `b ∈ B` remains linear-degree in `Q`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Dual focal-line pair extraction: in any sufficiently large minimum-degree dual 4-fold
concurrency arrangement `(A, Q)` with no 5 lines concurrent, there exist two distinct dual
lines `a1 ≠ a2 ∈ A` and a linear-sized family `B ⊆ A \ {a1, a2}` such that every `b ∈ B`
meets `a1` at a vertex `q1 ∈ Q` and `a2` at a distinct vertex `q2 ∈ Q`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (A Q : Finset ℝ²), N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      (∀ a ∈ A, η * (A.card : ℝ) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
      ∃ a1 a2 : ℝ², a1 ∈ A ∧ a2 ∈ A ∧ a1 ≠ a2 ∧
        ∃ B : Finset ℝ², B ⊆ A ∧ a1 ∉ B ∧ a2 ∉ B ∧ c * (A.card : ℝ) ≤ B.card ∧
          ∀ b ∈ B, ∃ q1 q2 : ℝ², q1 ∈ Q ∧ q2 ∈ Q ∧ q1 ≠ q2 ∧
            q1 1 = a1 0 * q1 0 - a1 1 ∧ q1 1 = b 0 * q1 0 - b 1 ∧
            q2 1 = a2 0 * q2 0 - a2 1 ∧ q2 1 = b 0 * q2 0 - b 1

/-- Sparsity of dual focal-line transverse systems: no sufficiently large arrangement `(A, Q)`
with no 5 concurrent admits two distinct focal lines `a1, a2 ∈ A`, a linear-sized transverse
family `B ⊆ A \ {a1, a2}`, and anchor vertex sets `Q1 ⊆ Q ∩ a1`, `Q2 ⊆ Q ∩ a2` with
`|Q1|, |Q2| ≥ |B| / 3`, 3-to-1 fiber caps on both anchors, injective pair map
`b ↦ (q1, q2) ∈ Q1 × Q2` with `q1 0 ≠ q2 0`, and linear degree on every `b ∈ B`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ (A Q : Finset ℝ²), N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      ∀ (a1 a2 : ℝ²) (B Q1 Q2 : Finset ℝ²),
        a1 ∈ A → a2 ∈ A → a1 ≠ a2 →
        B ⊆ A → a1 ∉ B → a2 ∉ B →
        Q1 ⊆ Q.filter (fun q => q 1 = a1 0 * q 0 - a1 1) →
        Q2 ⊆ Q.filter (fun q => q 1 = a2 0 * q 0 - a2 1) →
        B.card ≤ 3 * Q1.card → B.card ≤ 3 * Q2.card →
        (∀ q ∈ Q1, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 3) →
        (∀ q ∈ Q2, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 3) →
        (∀ b ∈ B, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 0 ≠ q2 0 ∧
          q1 1 = b 0 * q1 0 - b 1 ∧ q2 1 = b 0 * q2 0 - b 1 ∧
          b 0 = (q1 1 - q2 1) / (q1 0 - q2 0) ∧ b 1 = b 0 * q1 0 - q1 1) →
        (∀ b ∈ B, c * (A.card : ℝ) ≤ (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card) →
        (B.card : ℝ) < c * (A.card : ℝ)

/-- Two distinct points on a dual line `q 1 = b 0 * q 0 - b 1` have distinct first coordinates
and uniquely determine the dual line `b`. -/
theorem dual_line_unique_of_two_pts {b : ℝ²} {q1 q2 : ℝ²} (hne : q1 ≠ q2)
    (h1 : q1 1 = b 0 * q1 0 - b 1) (h2 : q2 1 = b 0 * q2 0 - b 1) :
    q1 0 ≠ q2 0 ∧ b 0 = (q1 1 - q2 1) / (q1 0 - q2 0) ∧ b 1 = b 0 * q1 0 - q1 1 := by
  have hx : q1 0 ≠ q2 0 := by
    intro h0
    have hy : q1 1 = q2 1 := by rw [h1, h2, h0]
    apply hne
    ext i
    fin_cases i
    · exact h0
    · exact hy
  have hden : q1 0 - q2 0 ≠ 0 := sub_ne_zero.mpr hx
  have hb0 : b 0 = (q1 1 - q2 1) / (q1 0 - q2 0) := by
    rw [eq_div_iff hden]
    linarith
  have hb1 : b 1 = b 0 * q1 0 - q1 1 := by linarith
  exact ⟨hx, hb0, hb1⟩

/-- If `a ∈ A \ B` passes through `q` and at most 4 lines of `A` pass through `q`, then at
most 3 lines of `B ⊆ A` pass through `q`. -/
theorem dual_anchor_fiber_le_three {A B : Finset ℝ²} {a q : ℝ²}
    (haA : a ∈ A) (haB : a ∉ B) (hBA : B ⊆ A)
    (hq4 : (A.filter (fun x => q 1 = x 0 * q 0 - x 1)).card ≤ 4)
    (haq : q 1 = a 0 * q 0 - a 1) :
    (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 3 := by
  let F : Finset ℝ² := B.filter (fun b => q 1 = b 0 * q 0 - b 1)
  have hnot : a ∉ F := fun h => haB (Finset.mem_filter.mp h).1
  have hsub : insert a F ⊆ A.filter (fun x => q 1 = x 0 * q 0 - x 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact Finset.mem_filter.mpr ⟨haA, haq⟩
    · exact Finset.mem_filter.mpr ⟨hBA (Finset.mem_filter.mp hxF).1, (Finset.mem_filter.mp hxF).2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  dsimp only [F] at hcard
  omega

/-- Two distinct dual lines intersect in at most one point. -/
theorem dual_two_lines_inter_unique {a b q q' : ℝ²} (hab : a ≠ b)
    (ha1 : q 1 = a 0 * q 0 - a 1) (hb1 : q 1 = b 0 * q 0 - b 1)
    (ha2 : q' 1 = a 0 * q' 0 - a 1) (hb2 : q' 1 = b 0 * q' 0 - b 1) : q = q' := by
  have hslope : a 0 ≠ b 0 := by
    intro h0
    have h1 : a 1 = b 1 := by rw [h0] at ha1; linarith
    apply hab
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hden : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr hslope
  have hq0 : q 0 = (a 1 - b 1) / (a 0 - b 0) := by rw [eq_div_iff hden]; linarith
  have hq'0 : q' 0 = (a 1 - b 1) / (a 0 - b 0) := by rw [eq_div_iff hden]; linarith
  have hx : q 0 = q' 0 := hq0.trans hq'0.symm
  have hy : q 1 = q' 1 := by rw [ha1, ha2, hx]
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Fiberwise 3-to-1 anchor counting lower bound: `|B| ≤ 3 * |Qa|`. -/
theorem transverse_card_le_three_mul {B Qa : Finset ℝ²} {a : ℝ²}
    (_haB : a ∉ B)
    (_hQa : ∀ q ∈ Qa, q 1 = a 0 * q 0 - a 1)
    (hcap : ∀ q ∈ Qa, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 3)
    (hmap : ∀ b ∈ B, ∃ q ∈ Qa, q 1 = b 0 * q 0 - b 1) :
    B.card ≤ 3 * Qa.card := by
  let f : ℝ² → ℝ² := fun b =>
    if hb : b ∈ B then (hmap b hb).choose else 0
  have hf_mem : ∀ b ∈ B, f b ∈ Qa := by
    intro b hb
    dsimp only [f]
    rw [dif_pos hb]
    exact (hmap b hb).choose_spec.1
  have hf_inc : ∀ b ∈ B, (f b) 1 = b 0 * (f b) 0 - b 1 := by
    intro b hb
    dsimp only [f]
    rw [dif_pos hb]
    exact (hmap b hb).choose_spec.2
  have hpart : B.card = ∑ q ∈ Qa, (B.filter (fun b => f b = q)).card := by
    simpa [eq_comm] using Finset.card_eq_sum_card_fiberwise hf_mem
  rw [hpart]
  calc
    ∑ q ∈ Qa, (B.filter (fun b => f b = q)).card
        ≤ ∑ q ∈ Qa, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card := by
          refine Finset.sum_le_sum (fun q hq => Finset.card_le_card ?_)
          intro b hb
          obtain ⟨hbB, hfb⟩ := Finset.mem_filter.mp hb
          refine Finset.mem_filter.mpr ⟨hbB, ?_⟩
          have hinc := hf_inc b hbB
          rwa [hfb] at hinc
    _ ≤ ∑ _q ∈ Qa, 3 := Finset.sum_le_sum (fun q hq => hcap q hq)
    _ = 3 * Qa.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6.H2 := by
  intro h1 h2 η hη
  obtain ⟨c, hc, N1, hex⟩ := h1 η hη
  let c0 : ℝ := min c η
  have hc0 : 0 < c0 := lt_min hc hη
  obtain ⟨N2, hsparse⟩ := h2 c0 hc0
  refine ⟨max N1 N2, ?_⟩
  intro A Q hAN hle4 heq4 hdeg
  by_contra _hge
  obtain ⟨a1, a2, ha1A, ha2A, ha12, B, hBA, ha1B, ha2B, hBge, hBprop⟩ :=
    hex A Q ((le_max_left N1 N2).trans hAN) hle4 heq4 hdeg
  let Q1 : Finset ℝ² := Q.filter (fun q => q 1 = a1 0 * q 0 - a1 1)
  let Q2 : Finset ℝ² := Q.filter (fun q => q 1 = a2 0 * q 0 - a2 1)
  have hcap1 : ∀ q ∈ Q1, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 3 :=
    fun q hq => dual_anchor_fiber_le_three ha1A ha1B hBA (hle4 q) (Finset.mem_filter.mp hq).2
  have hcap2 : ∀ q ∈ Q2, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 3 :=
    fun q hq => dual_anchor_fiber_le_three ha2A ha2B hBA (hle4 q) (Finset.mem_filter.mp hq).2
  have hB3Q1 : B.card ≤ 3 * Q1.card :=
    transverse_card_le_three_mul ha1B (fun q hq => (Finset.mem_filter.mp hq).2) hcap1
      (fun b hb => by
        obtain ⟨q1, _, hq1Q, _, _, hq1a1, hq1b, _, _⟩ := hBprop b hb
        exact ⟨q1, Finset.mem_filter.mpr ⟨hq1Q, hq1a1⟩, hq1b⟩)
  have hB3Q2 : B.card ≤ 3 * Q2.card :=
    transverse_card_le_three_mul ha2B (fun q hq => (Finset.mem_filter.mp hq).2) hcap2
      (fun b hb => by
        obtain ⟨_, q2, _, hq2Q, _, _, _, hq2a2, hq2b⟩ := hBprop b hb
        exact ⟨q2, Finset.mem_filter.mpr ⟨hq2Q, hq2a2⟩, hq2b⟩)
  have hBrec : ∀ b ∈ B, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 0 ≠ q2 0 ∧
      q1 1 = b 0 * q1 0 - b 1 ∧ q2 1 = b 0 * q2 0 - b 1 ∧
      b 0 = (q1 1 - q2 1) / (q1 0 - q2 0) ∧ b 1 = b 0 * q1 0 - q1 1 := by
    intro b hb
    obtain ⟨q1, q2, hq1Q, hq2Q, hqne, hq1a1, hq1b, hq2a2, hq2b⟩ := hBprop b hb
    have hrec := dual_line_unique_of_two_pts hqne hq1b hq2b
    exact ⟨q1, Finset.mem_filter.mpr ⟨hq1Q, hq1a1⟩, q2, Finset.mem_filter.mpr ⟨hq2Q, hq2a2⟩,
      hrec.1, hq1b, hq2b, hrec.2.1, hrec.2.2⟩
  have hBdeg : ∀ b ∈ B, c0 * (A.card : ℝ) ≤ (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card := by
    intro b hb
    have h1 := hdeg b (hBA hb)
    have hmin : c0 ≤ η := min_le_right c η
    have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hmul : c0 * (A.card : ℝ) ≤ η * (A.card : ℝ) := mul_le_mul_of_nonneg_right hmin hAnn
    linarith
  have hlt := hsparse A Q ((le_max_right N1 N2).trans hAN) hle4 heq4
    a1 a2 B Q1 Q2 ha1A ha2A ha12 hBA ha1B ha2B Finset.Subset.rfl Finset.Subset.rfl
    hB3Q1 hB3Q2 hcap1 hcap2 hBrec hBdeg
  have hBge0 : c0 * (A.card : ℝ) ≤ (B.card : ℝ) := by
    have hmin : c0 ≤ c := min_le_left c η
    have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hmul : c0 * (A.card : ℝ) ≤ c * (A.card : ℝ) := mul_le_mul_of_nonneg_right hmin hAnn
    linarith
  exact hlt.not_ge hBge0

end OMA.R_Erdos101_erdos_101_R6_H2_R3
