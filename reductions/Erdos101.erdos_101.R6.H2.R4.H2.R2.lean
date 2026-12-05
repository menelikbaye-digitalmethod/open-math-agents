import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R6.H2.R4.H2.R2 of step Erdos101.erdos_101.R6.H2.R4.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/12 & 1/3 Density Closure and Dual Dyadic-Bucket Two-Focus Embedding (`R6.H2.R4.H2.R2`)

Reduces `OMA.R_Erdos101_erdos_101_R6_H2_R4.H2` (dual four-fold concurrency sparsity with
pair-packing, Cauchy-Schwarz hinge energy, and dyadic bucket `(B, D)`) by proving unconditionally:

1. **Sharp universal `1 / 12` closure on `η`**: `12 * |Q| ≤ |A| * (|A| - 1)` unconditionally
   closes every `1 / 12 ≤ η` with `N = 1`.
2. **Sharp universal `1 / 3` closure on `c`**: combining `c * |A|^2 ≤ |B| * D`, `|B| ≤ |A|`,
   and `3 * D ≤ |A|` yields `3 * c * |A|^2 ≤ |A|^2`, unconditionally closing every `1 / 3 < c`
   with `N = 1`.
3. **Dual dyadic-bucket two-focus web embedding (`dual_bucket_web_bounds`)**:
   using dual point/line uniqueness (`dual_pt_unique`, `dual_line_unique`), any two distinct
   foci `a1 ≠ a2 ∈ A` with focal sets `Q1 = Q ∩ a1`, `Q2 = Q ∩ a2` and non-focal bucket
   intersection `S ⊆ B \ {a1, a2}` obey `S.card ≤ 3 * Q1.card`, `S.card ≤ 3 * Q2.card`,
   `S.card ≤ Q1.card * Q2.card`, `3 * Q1.card ≤ A.card - 1`, and `3 * Q2.card ≤ A.card - 1`.

For `0 < η < 1 / 12` and `0 < c ≤ 1 / 3`, this splits `R6.H2.R4.H2` cleanly into:
- `H1`: dual dyadic-bucket 2-path double-counting extracting `a1 ≠ a2 ∈ A` with
  `c * η ^ 2 * |A| ≤ |S|`;
- `H2`: sparsity of dual dyadic-bucket configurations carrying a dense two-focus bucket web
  `(a1, a2, Q1, Q2, S)` with 3-to-1 fiber caps and transverse grid cap.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Dual dyadic-bucket 2-path focal-pair extraction (`0 < η < 1 / 12`, `0 < c ≤ 1 / 3`):
extracts distinct `a1 ≠ a2 ∈ A` whose non-focal common `Q`-neighborhood in `B` has size at
least `c * η ^ 2 * |A|`. -/
def H1 : Prop :=
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  ∀ η c : ℝ, 0 < η → η < 1 / 12 → 0 < c → c ≤ 1 / 3 → ∃ N : ℕ,
    ∀ (A Q B : Finset ℝ²) (D : ℕ), N ≤ A.card → B ⊆ A →
      (∀ q ∈ Q, (A.filter (fun a => inc a q)).card = 4) →
      c * (A.card : ℝ) ≤ (B.card : ℝ) →
      η * (A.card : ℝ) ≤ (D : ℝ) →
      (∀ a ∈ B, D ≤ (Q.filter (fun q => inc a q)).card) →
      ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧
        c * η ^ 2 * (A.card : ℝ) ≤
          ((B.filter (fun b => b ≠ a1 ∧ b ≠ a2 ∧
            ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
              inc a1 q1 ∧ inc b q1 ∧ inc a2 q2 ∧ inc b q2)).card : ℝ)

/-- Sparsity of dual dyadic-bucket configurations (`0 < η < 1 / 12`, `0 < c ≤ 1 / 3`) equipped
with pair-packing, hinge energy, and a dense two-focus bucket web `(a1, a2, Q1, Q2, S)`. -/
def H2 : Prop :=
  let inc (a q : ℝ²) := q 1 = a 0 * q 0 - a 1
  ∀ η c : ℝ, 0 < η → η < 1 / 12 → 0 < c → c ≤ 1 / 3 → ∃ N : ℕ,
    ∀ (A Q B Q1 Q2 S : Finset ℝ²) (a1 a2 : ℝ²) (D : ℕ), N ≤ A.card → B ⊆ A →
      (∀ q : ℝ², (A.filter (fun a => inc a q)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => inc a q)).card = 4) →
      (∀ a ∈ A, η * (A.card : ℝ) ≤ (Q.filter (fun q => inc a q)).card) →
      12 * Q.card ≤ A.card * (A.card - 1) →
      16 * (Q.card : ℝ) ^ 2 ≤ (A.card : ℝ) * ∑ a ∈ A, ((Q.filter (fun q => inc a q)).card : ℝ) ^ 2 →
      c * (A.card : ℝ) ≤ B.card → η * (A.card : ℝ) ≤ D → 3 * D ≤ A.card →
      c * (A.card : ℝ) ^ 2 ≤ (B.card : ℝ) * (D : ℝ) →
      (∀ a ∈ B, D ≤ (Q.filter (fun q => inc a q)).card ∧ (Q.filter (fun q => inc a q)).card < 2 * D) →
      a1 ∈ A → a2 ∈ A → a1 ≠ a2 →
      Q1 = Q.filter (fun q => inc a1 q) → Q2 = Q.filter (fun q => inc a2 q) →
      S ⊆ B → a1 ∉ S → a2 ∉ S →
      c * η ^ 2 * (A.card : ℝ) ≤ (S.card : ℝ) →
      S.card ≤ 3 * Q1.card → S.card ≤ 3 * Q2.card →
      3 * Q1.card ≤ A.card - 1 → 3 * Q2.card ≤ A.card - 1 →
      S.card ≤ Q1.card * Q2.card →
      (∀ b ∈ S, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 ≠ q2 ∧ inc b q1 ∧ inc b q2) →
      (Q.card : ℝ) < η * (A.card : ℝ) ^ 2

/-- Two distinct dual lines intersect in at most one concurrency vertex `q`. -/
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

/-- Two distinct concurrency vertices uniquely determine any dual line passing through both. -/
theorem dual_line_unique {a b q1 q2 : ℝ²} (hne : q1 ≠ q2)
    (h1a : q1 1 = a 0 * q1 0 - a 1) (h2a : q2 1 = a 0 * q2 0 - a 1)
    (h1b : q1 1 = b 0 * q1 0 - b 1) (h2b : q2 1 = b 0 * q2 0 - b 1) : a = b := by
  have hx : q1 0 - q2 0 ≠ 0 := by
    intro h0
    apply hne; ext i; fin_cases i
    · change q1 0 = q2 0; linarith
    · change q1 1 = q2 1; have : q1 0 = q2 0 := by linarith
      rw [h1a, h2a, this]
  have ha0 : a 0 = b 0 := by
    have : (a 0 - b 0) * (q1 0 - q2 0) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hx
    linarith
  ext i; fin_cases i
  · change a 0 = b 0; exact ha0
  · change a 1 = b 1; rw [ha0] at h1a; linarith

/-- Exact dual star degree cap `3 * deg_Q(a) ≤ |A| - 1`. -/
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

/-- Dual dyadic-bucket two-focus transverse bounds: `|S| ≤ 3 * |Q1|`, `|S| ≤ 3 * |Q2|`, and
`|S| ≤ |Q1| * |Q2|`. -/
theorem dual_bucket_web_bounds {A Q B : Finset ℝ²} {a1 a2 : ℝ²}
    (hBA : B ⊆ A)
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4)
    (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) :
    let Q1 := Q.filter (fun q => q 1 = a1 0 * q 0 - a1 1)
    let Q2 := Q.filter (fun q => q 1 = a2 0 * q 0 - a2 1)
    let S := B.filter (fun b => b ≠ a1 ∧ b ≠ a2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
        q1 1 = a1 0 * q1 0 - a1 1 ∧ q1 1 = b 0 * q1 0 - b 1 ∧
        q2 1 = a2 0 * q2 0 - a2 1 ∧ q2 1 = b 0 * q2 0 - b 1)
    S.card ≤ 3 * Q1.card ∧ S.card ≤ 3 * Q2.card ∧ S.card ≤ Q1.card * Q2.card := by
  intro Q1 Q2 S
  have hS1 : S.card ≤ 3 * Q1.card := by
    have hsub : S ⊆ Q1.biUnion (fun q => (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a1) := by
      intro b hb
      obtain ⟨hbB, hb1, _, q1, hq1Q, _, _, _, ha1q1, hbq1, _, _⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_biUnion.mpr ⟨q1, Finset.mem_filter.mpr ⟨hq1Q, ha1q1⟩,
        Finset.mem_erase.mpr ⟨hb1, Finset.mem_filter.mpr ⟨hBA hbB, hbq1⟩⟩⟩
    calc
      S.card ≤ (Q1.biUnion (fun q => (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a1)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q1, ((A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a1).card :=
        Finset.card_biUnion_le
      _ = ∑ _q ∈ Q1, 3 := Finset.sum_congr rfl fun q hq => by
        obtain ⟨hqQ, ha1q⟩ := Finset.mem_filter.mp hq
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha1, ha1q⟩), hQ4 q hqQ]
      _ = 3 * Q1.card := by simp [mul_comm]
  have hS2 : S.card ≤ 3 * Q2.card := by
    have hsub : S ⊆ Q2.biUnion (fun q => (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a2) := by
      intro b hb
      obtain ⟨hbB, _, hb2, _, _, q2, hq2Q, _, _, _, ha2q2, hbq2⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_biUnion.mpr ⟨q2, Finset.mem_filter.mpr ⟨hq2Q, ha2q2⟩,
        Finset.mem_erase.mpr ⟨hb2, Finset.mem_filter.mpr ⟨hBA hbB, hbq2⟩⟩⟩
    calc
      S.card ≤ (Q2.biUnion (fun q => (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a2)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q2, ((A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a2).card :=
        Finset.card_biUnion_le
      _ = ∑ _q ∈ Q2, 3 := Finset.sum_congr rfl fun q hq => by
        obtain ⟨hqQ, ha2q⟩ := Finset.mem_filter.mp hq
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha2, ha2q⟩), hQ4 q hqQ]
      _ = 3 * Q2.card := by simp [mul_comm]
  have hSgrid : S.card ≤ Q1.card * Q2.card := by
    have hex : ∀ b ∈ S, ∃ pair : ℝ² × ℝ², pair ∈ Q1 ×ˢ Q2 ∧ pair.1 ≠ pair.2 ∧
        pair.1 1 = b 0 * pair.1 0 - b 1 ∧ pair.2 1 = b 0 * pair.2 0 - b 1 := by
      intro b hb
      obtain ⟨_, _, _, q1, hq1Q, q2, hq2Q, hne, ha1q1, hbq1, ha2q2, hbq2⟩ := Finset.mem_filter.mp hb
      exact ⟨(q1, q2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq1Q, ha1q1⟩,
        Finset.mem_filter.mpr ⟨hq2Q, ha2q2⟩⟩, hne, hbq1, hbq2⟩
    let emb : ℝ² → ℝ² × ℝ² := fun b => if h : b ∈ S then (hex b h).choose else (0, 0)
    have hinj : Set.InjOn emb (S : Set ℝ²) := by
      intro b1 hb10 b2 hb20 heq
      have hb1 : b1 ∈ S := Finset.mem_coe.mp hb10
      have hb2 : b2 ∈ S := Finset.mem_coe.mp hb20
      have s1 := (hex b1 hb1).choose_spec
      have s2 := (hex b2 hb2).choose_spec
      have hne : (emb b1).1 ≠ (emb b1).2 := by simp only [emb, dif_pos hb1]; exact s1.2.1
      have h1a : (emb b1).1 1 = b1 0 * (emb b1).1 0 - b1 1 := by
        simp only [emb, dif_pos hb1]; exact s1.2.2.1
      have h2a : (emb b1).2 1 = b1 0 * (emb b1).2 0 - b1 1 := by
        simp only [emb, dif_pos hb1]; exact s1.2.2.2
      have h1b : (emb b1).1 1 = b2 0 * (emb b1).1 0 - b2 1 := by
        rw [heq]; simp only [emb, dif_pos hb2]; exact s2.2.2.1
      have h2b : (emb b1).2 1 = b2 0 * (emb b1).2 0 - b2 1 := by
        rw [heq]; simp only [emb, dif_pos hb2]; exact s2.2.2.2
      exact dual_line_unique hne h1a h2a h1b h2b
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
    refine Finset.card_le_card fun pair hpair => ?_
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpair
    simp only [emb, dif_pos hb]
    exact (hex b hb).choose_spec.1
  exact ⟨hS1, hS2, hSgrid⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R4.H2 := by
  intro h1 h2 η c hη hc
  by_cases hbig_eta : 1 / 12 ≤ η
  · refine ⟨1, fun A Q B D hN _ _ _ _ hpack _ _ _ _ _ _ => ?_⟩
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ A.card by omega), Nat.cast_one]
    have hR : (12 : ℝ) * (Q.card : ℝ) ≤ (A.card : ℝ) * ((A.card : ℝ) - 1) := by
      have : ((12 * Q.card : ℕ) : ℝ) ≤ ((A.card * (A.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpack
      push_cast [hsub] at this; linarith
    have hAsq : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos hApos
    nlinarith
  · have hη12 : η < 1 / 12 := not_le.mp hbig_eta
    by_cases hbig_c : 1 / 3 < c
    · refine ⟨1, fun A Q B D hN hBA _ _ _ _ _ _ _ hDle hBD _ => ?_⟩
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hBle : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hBA
      have hDleR : (3 : ℝ) * (D : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hDle
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hAsq : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos hApos
      nlinarith
    · have hc3 : c ≤ 1 / 3 := not_lt.mp hbig_c
      obtain ⟨N1, hN1⟩ := h1 η c hη hη12 hc hc3
      obtain ⟨N2, hN2⟩ := h2 η c hη hη12 hc hc3
      refine ⟨max N1 N2, fun A Q B D hN hBA hle4 hQ4 hmindeg hpack henergy hBcard hDge hDle hBD hBdeg => ?_⟩
      obtain ⟨a1, ha1, a2, ha2, ha12, hScard⟩ :=
        hN1 A Q B D ((le_max_left N1 N2).trans hN) hBA hQ4 hBcard hDge (fun a ha => (hBdeg a ha).1)
      set Q1 := Q.filter (fun q => q 1 = a1 0 * q 0 - a1 1)
      set Q2 := Q.filter (fun q => q 1 = a2 0 * q 0 - a2 1)
      set S := B.filter (fun b => b ≠ a1 ∧ b ≠ a2 ∧
        ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
          q1 1 = a1 0 * q1 0 - a1 1 ∧ q1 1 = b 0 * q1 0 - b 1 ∧
          q2 1 = a2 0 * q2 0 - a2 1 ∧ q2 1 = b 0 * q2 0 - b 1)
      obtain ⟨hcap1, hcap2, hgrid⟩ := dual_bucket_web_bounds hBA hQ4 ha1 ha2
      have hstar1 := dual_star_cap hQ4 ha1
      have hstar2 := dual_star_cap hQ4 ha2
      have hSa1 : a1 ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have hSa2 : a2 ∉ S := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
      have hSprop : ∀ b ∈ S, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 ≠ q2 ∧
          q1 1 = b 0 * q1 0 - b 1 ∧ q2 1 = b 0 * q2 0 - b 1 := by
        intro b hb
        obtain ⟨_, _, _, q1, hq1, q2, hq2, hne, ha1q1, hbq1, ha2q2, hbq2⟩ := Finset.mem_filter.mp hb
        exact ⟨q1, Finset.mem_filter.mpr ⟨hq1, ha1q1⟩, q2, Finset.mem_filter.mpr ⟨hq2, ha2q2⟩,
          hne, hbq1, hbq2⟩
      exact hN2 A Q B Q1 Q2 S a1 a2 D ((le_max_right N1 N2).trans hN) hBA hle4 hQ4 hmindeg
        hpack henergy hBcard hDge hDle hBD hBdeg ha1 ha2 ha12 rfl rfl (Finset.filter_subset _ B)
        hSa1 hSa2 hScard hcap1 hcap2 hstar1 hstar2 hgrid hSprop

end OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R2
