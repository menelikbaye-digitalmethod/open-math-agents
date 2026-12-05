import OMAReductions.R_Erdos101_erdos_101_R13_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R13.H2.R1.H3.R1 of step Erdos101.erdos_101.R13.H2.R1.H3
-- Credit: @joffewilliam

/-!
# Sharp 1/12 & 1/3 Density Closure and Dyadic-Bucket Two-Focus Polar Embedding

Reduces `OMA.R_Erdos101_erdos_101_R13_H2_R1.H3` (subquadratic unit dot-product sparsity with
pair-packing, hinge energy, and dyadic degree bucket `(W, D)`) by proving unconditionally:

1. **Sharp universal `1 / 12` closure on `η`**: `12 * |Q| ≤ |P| * (|P| - 1)` unconditionally
   closes every `1 / 12 ≤ η` with `N = 1`.
2. **Sharp universal `1 / 3` closure on `c`**: `c * |P| ≤ D` and `3 * D ≤ |P|` unconditionally
   close every `1 / 3 < c` with `N = 1`.
3. **Dyadic-bucket two-focus polar web embedding (`polar_bucket_web_bounds`)**:
   using polar Cramer uniqueness (`polar_unique_pair`, `pt_unique_pair`), any two distinct foci
   `p1 ≠ p2 ∈ P` with pencils `Q1 = Q ∩ p1`, `Q2 = Q ∩ p2` and non-focal bucket intersection
   `S ⊆ W \ {p1, p2}` obey `S.card ≤ 3 * Q1.card`, `S.card ≤ 3 * Q2.card`,
   `S.card ≤ Q1.card * Q2.card`, `3 * Q1.card ≤ P.card - 1`, and `3 * Q2.card ≤ P.card - 1`.

For `0 < η < 1 / 12` and `0 < c ≤ 1 / 3`, this splits `R13.H2.R1.H3` cleanly into:
- `H1`: dyadic-bucket 2-path double-counting extracting `p1 ≠ p2 ∈ P` whose non-focal common
  `Q`-neighborhood `S ⊆ W` has size at least `c ^ 3 * |P|`;
- `H2`: sparsity of dyadic-bucket unit dot-product configurations carrying such a dense two-focus
  bucket web `(p1, p2, Q1, Q2, S)` with 3-to-1 fiber caps and transverse grid cap.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Dyadic-bucket 2-path focal-pair extraction (`0 < c ≤ 1 / 3`): inside any sufficiently large
4-regular unit dot-product configuration `(P, Q)` with a bucket `W ⊆ P` satisfying `c * |P| ≤ |W|`,
`c * |P| ≤ D`, and `D ≤ deg_Q(p)` on `W`, there exist distinct `p1 ≠ p2 ∈ P` whose non-focal
common `Q`-neighborhood in `W` has size at least `c ^ 3 * |P|`. -/
def H1 : Prop :=
  let inc (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  ∀ c : ℝ, 0 < c → c ≤ 1 / 3 → ∃ N : ℕ,
    ∀ (P Q W : Finset ℝ²) (D : ℕ), N ≤ P.card → W ⊆ P →
      (∀ q ∈ Q, (P.filter (fun p => inc p q)).card = 4) →
      c * (P.card : ℝ) ≤ (W.card : ℝ) →
      c * (P.card : ℝ) ≤ (D : ℝ) →
      (∀ p ∈ W, D ≤ (Q.filter (fun q => inc p q)).card) →
      ∃ p1 ∈ P, ∃ p2 ∈ P, p1 ≠ p2 ∧
        c ^ 3 * (P.card : ℝ) ≤
          ((W.filter (fun p => p ≠ p1 ∧ p ≠ p2 ∧
            ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
              inc p1 q1 ∧ inc p q1 ∧ inc p2 q2 ∧ inc p q2)).card : ℝ)

/-- Sparsity of dyadic-bucket unit dot-product configurations (`0 < η < 1 / 12`, `0 < c ≤ 1 / 3`)
equipped with pair-packing, hinge energy, two distinct foci `p1 ≠ p2 ∈ P`, and a dense non-focal
bucket web `S ⊆ W \ {p1, p2}` (`c ^ 3 * |P| ≤ |S|`) with 3-to-1 fiber and grid caps. -/
def H2 : Prop :=
  let inc (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  ∀ η c : ℝ, 0 < η → η < 1 / 12 → 0 < c → c ≤ 1 / 3 → ∃ N : ℕ,
    ∀ (P Q W Q1 Q2 S : Finset ℝ²) (p1 p2 : ℝ²) (D : ℕ), N ≤ P.card →
      (∀ q : ℝ², (P.filter (fun p => inc p q)).card ≤ 4) →
      (∀ q ∈ Q, (P.filter (fun p => inc p q)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤ (Q.filter (fun q => inc p q)).card) →
      12 * Q.card ≤ P.card * (P.card - 1) →
      16 * Q.card ^ 2 ≤ P.card * ∑ p ∈ P, (Q.filter (fun q => inc p q)).card ^ 2 →
      W ⊆ P → c * (P.card : ℝ) ≤ (W.card : ℝ) →
      c * (P.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ P.card →
      c * (P.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ p ∈ W, D ≤ (Q.filter (fun q => inc p q)).card ∧
        (Q.filter (fun q => inc p q)).card < 2 * D) →
      p1 ∈ P → p2 ∈ P → p1 ≠ p2 →
      Q1 = Q.filter (fun q => inc p1 q) → Q2 = Q.filter (fun q => inc p2 q) →
      S ⊆ W → p1 ∉ S → p2 ∉ S →
      c ^ 3 * (P.card : ℝ) ≤ (S.card : ℝ) →
      S.card ≤ 3 * Q1.card → S.card ≤ 3 * Q2.card →
      3 * Q1.card ≤ P.card - 1 → 3 * Q2.card ≤ P.card - 1 →
      S.card ≤ Q1.card * Q2.card →
      (∀ p ∈ S, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 ≠ q2 ∧ inc p q1 ∧ inc p q2) →
      (Q.card : ℝ) < η * (P.card : ℝ) ^ 2

/-- Two distinct points `p ≠ q ∈ ℝ²` lying on common unit dot-product lines uniquely determine the polar. -/
theorem polar_unique_pair {p q u v : ℝ²} (hpq : p ≠ q)
    (hpu : p 0 * u 0 + p 1 * u 1 = 1) (hqu : q 0 * u 0 + q 1 * u 1 = 1)
    (hpv : p 0 * v 0 + p 1 * v 1 = 1) (hqv : q 0 * v 0 + q 1 * v 1 = 1) : u = v := by
  have hdet : p 0 * q 1 - p 1 * q 0 ≠ 0 := by
    intro h0
    have hdiff : (p 0 - q 0) * u 0 + (p 1 - q 1) * u 1 = 0 := by linarith
    have h0eq : p 0 - q 0 = 0 := by
      have : (p 0 - q 0) * (p 0 * u 0 + p 1 * u 1) =
          p 0 * ((p 0 - q 0) * u 0 + (p 1 - q 1) * u 1) + (p 0 * q 1 - p 1 * q 0) * u 1 := by ring
      rw [hpu, hdiff, h0] at this; linarith
    have h1eq : p 1 - q 1 = 0 := by
      have : (p 1 - q 1) * (p 0 * u 0 + p 1 * u 1) =
          p 1 * ((p 0 - q 0) * u 0 + (p 1 - q 1) * u 1) - (p 0 * q 1 - p 1 * q 0) * u 0 := by ring
      rw [hpu, hdiff, h0] at this; linarith
    apply hpq; ext i; fin_cases i
    · change p 0 = q 0; linarith
    · change p 1 = q 1; linarith
  have hu0 : (p 0 * q 1 - p 1 * q 0) * (u 0 - v 0) = 0 := by
    have : (p 0 * q 1 - p 1 * q 0) * (u 0 - v 0) =
        q 1 * ((p 0 * u 0 + p 1 * u 1) - (p 0 * v 0 + p 1 * v 1)) -
        p 1 * ((q 0 * u 0 + q 1 * u 1) - (q 0 * v 0 + q 1 * v 1)) := by ring
    rw [hpu, hpv, hqu, hqv] at this; linarith
  have hu1 : (p 0 * q 1 - p 1 * q 0) * (u 1 - v 1) = 0 := by
    have : (p 0 * q 1 - p 1 * q 0) * (u 1 - v 1) =
        p 0 * ((q 0 * u 0 + q 1 * u 1) - (q 0 * v 0 + q 1 * v 1)) -
        q 0 * ((p 0 * u 0 + p 1 * u 1) - (p 0 * v 0 + p 1 * v 1)) := by ring
    rw [hpu, hpv, hqu, hqv] at this; linarith
  have e0 := (mul_eq_zero.mp hu0).resolve_left hdet
  have e1 := (mul_eq_zero.mp hu1).resolve_left hdet
  ext i; fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith

/-- Polar symmetry: two distinct polars `u ≠ v` uniquely determine any common incident point. -/
theorem pt_unique_pair {p q u v : ℝ²} (huv : u ≠ v)
    (hpu : p 0 * u 0 + p 1 * u 1 = 1) (hpv : p 0 * v 0 + p 1 * v 1 = 1)
    (hqu : q 0 * u 0 + q 1 * u 1 = 1) (hqv : q 0 * v 0 + q 1 * v 1 = 1) : p = q :=
  polar_unique_pair huv (by linarith) (by linarith) (by linarith) (by linarith)

/-- Exact star degree cap `3 * deg_Q(p) ≤ |P| - 1` for every `p ∈ P`. -/
theorem polar_star_bound {P Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    {p : ℝ²} (hp : p ∈ P) :
    3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ P.card - 1 := by
  let Qp := Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)
  let fib : ℝ² → Finset ℝ² := fun q => (P.filter (fun r => r 0 * q 0 + r 1 * q 1 = 1)).erase p
  have hdisj : (Qp : Set ℝ²).PairwiseDisjoint fib := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
    obtain ⟨hrp, hr1'⟩ := Finset.mem_erase.mp hr1
    obtain ⟨_, hr2'⟩ := Finset.mem_erase.mp hr2
    exact hne (polar_unique_pair hrp
      (Finset.mem_filter.mp hr1').2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hr2').2 (Finset.mem_filter.mp hq2).2)
  have hsub : Qp.biUnion fib ⊆ P.erase p := by
    intro r hr
    obtain ⟨q, _, hrq⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hrp, hrP⟩ := Finset.mem_erase.mp hrq
    exact Finset.mem_erase.mpr ⟨hrp, (Finset.mem_filter.mp hrP).1⟩
  have hcard3 : ∀ q ∈ Qp, (fib q).card = 3 := by
    intro q hq
    obtain ⟨hqQ, hpq⟩ := Finset.mem_filter.mp hq
    dsimp only [fib]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpq⟩), hQ4 q hqQ]
  calc
    3 * Qp.card = ∑ _q ∈ Qp, 3 := by simp [mul_comm]
    _ = ∑ q ∈ Qp, (fib q).card := Finset.sum_congr rfl fun q hq => (hcard3 q hq).symm
    _ = (Qp.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (P.erase p).card := Finset.card_le_card hsub
    _ = P.card - 1 := Finset.card_erase_of_mem hp

/-- Dyadic-bucket two-focus transverse pencil bounds: `|S| ≤ 3 * |Q1|`, `|S| ≤ 3 * |Q2|`, and
`|S| ≤ |Q1| * |Q2|`. -/
theorem polar_bucket_web_bounds {P Q W : Finset ℝ²} {p1 p2 : ℝ²}
    (hWP : W ⊆ P)
    (hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4)
    (hp1 : p1 ∈ P) (hp2 : p2 ∈ P) :
    let Q1 := Q.filter (fun q => p1 0 * q 0 + p1 1 * q 1 = 1)
    let Q2 := Q.filter (fun q => p2 0 * q 0 + p2 1 * q 1 = 1)
    let S := W.filter (fun p => p ≠ p1 ∧ p ≠ p2 ∧
      ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
        p1 0 * q1 0 + p1 1 * q1 1 = 1 ∧ p 0 * q1 0 + p 1 * q1 1 = 1 ∧
        p2 0 * q2 0 + p2 1 * q2 1 = 1 ∧ p 0 * q2 0 + p 1 * q2 1 = 1)
    S.card ≤ 3 * Q1.card ∧ S.card ≤ 3 * Q2.card ∧ S.card ≤ Q1.card * Q2.card := by
  intro Q1 Q2 S
  have hS1 : S.card ≤ 3 * Q1.card := by
    have hsub : S ⊆ Q1.biUnion (fun q => (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).erase p1) := by
      intro p hp
      obtain ⟨hpW, hpne1, _, q1, hq1Q, _, _, _, hp1q1, hpq1, _, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨q1, Finset.mem_filter.mpr ⟨hq1Q, hp1q1⟩,
        Finset.mem_erase.mpr ⟨hpne1, Finset.mem_filter.mpr ⟨hWP hpW, hpq1⟩⟩⟩
    calc
      S.card ≤ (Q1.biUnion (fun q => (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).erase p1)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q1, ((P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).erase p1).card :=
        Finset.card_biUnion_le
      _ = ∑ _q ∈ Q1, 3 := Finset.sum_congr rfl fun q hq => by
        obtain ⟨hqQ, hp1q⟩ := Finset.mem_filter.mp hq
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp1, hp1q⟩), hQ4 q hqQ]
      _ = 3 * Q1.card := by simp [mul_comm]
  have hS2 : S.card ≤ 3 * Q2.card := by
    have hsub : S ⊆ Q2.biUnion (fun q => (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).erase p2) := by
      intro p hp
      obtain ⟨hpW, _, hpne2, _, _, q2, hq2Q, _, _, _, hp2q2, hpq2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨q2, Finset.mem_filter.mpr ⟨hq2Q, hp2q2⟩,
        Finset.mem_erase.mpr ⟨hpne2, Finset.mem_filter.mpr ⟨hWP hpW, hpq2⟩⟩⟩
    calc
      S.card ≤ (Q2.biUnion (fun q => (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).erase p2)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q2, ((P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).erase p2).card :=
        Finset.card_biUnion_le
      _ = ∑ _q ∈ Q2, 3 := Finset.sum_congr rfl fun q hq => by
        obtain ⟨hqQ, hp2q⟩ := Finset.mem_filter.mp hq
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp2, hp2q⟩), hQ4 q hqQ]
      _ = 3 * Q2.card := by simp [mul_comm]
  have hSgrid : S.card ≤ Q1.card * Q2.card := by
    have hex : ∀ p ∈ S, ∃ pair : ℝ² × ℝ², pair ∈ Q1 ×ˢ Q2 ∧ pair.1 ≠ pair.2 ∧
        p 0 * pair.1 0 + p 1 * pair.1 1 = 1 ∧ p 0 * pair.2 0 + p 1 * pair.2 1 = 1 := by
      intro p hp
      obtain ⟨_, _, _, q1, hq1Q, q2, hq2Q, hne, hp1q1, hpq1, hp2q2, hpq2⟩ := Finset.mem_filter.mp hp
      exact ⟨(q1, q2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq1Q, hp1q1⟩,
        Finset.mem_filter.mpr ⟨hq2Q, hp2q2⟩⟩, hne, hpq1, hpq2⟩
    let emb : ℝ² → ℝ² × ℝ² := fun p => if h : p ∈ S then (hex p h).choose else (0, 0)
    have hemb_inj : Set.InjOn emb (S : Set ℝ²) := by
      intro p hp0 q hq0 hpq
      have hp : p ∈ S := Finset.mem_coe.mp hp0
      have hq : q ∈ S := Finset.mem_coe.mp hq0
      have sp := (hex p hp).choose_spec
      have sq := (hex q hq).choose_spec
      have hne : (emb p).1 ≠ (emb p).2 := by simp only [emb, dif_pos hp]; exact sp.2.1
      have hp1' : p 0 * (emb p).1 0 + p 1 * (emb p).1 1 = 1 := by
        simp only [emb, dif_pos hp]; exact sp.2.2.1
      have hp2' : p 0 * (emb p).2 0 + p 1 * (emb p).2 1 = 1 := by
        simp only [emb, dif_pos hp]; exact sp.2.2.2
      have hq1' : q 0 * (emb p).1 0 + q 1 * (emb p).1 1 = 1 := by
        rw [hpq]; simp only [emb, dif_pos hq]; exact sq.2.2.1
      have hq2' : q 0 * (emb p).2 0 + q 1 * (emb p).2 1 = 1 := by
        rw [hpq]; simp only [emb, dif_pos hq]; exact sq.2.2.2
      exact pt_unique_pair hne hp1' hp2' hq1' hq2'
    rw [← Finset.card_image_of_injOn hemb_inj, ← Finset.card_product]
    refine Finset.card_le_card fun pair hpair => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hpair
    simp only [emb, dif_pos hp]
    exact (hex p hp).choose_spec.1
  exact ⟨hS1, hS2, hSgrid⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13_H2_R1.H3 := by
  intro h1 h2 η c hη hc
  by_cases hbig_eta : 1 / 12 ≤ η
  · refine ⟨1, fun P Q W D hN _ _ _ hpack _ _ _ _ _ _ _ => ?_⟩
    have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((P.card - 1 : ℕ) : ℝ) = (P.card : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ P.card by omega), Nat.cast_one]
    have hR : (12 : ℝ) * (Q.card : ℝ) ≤ (P.card : ℝ) * ((P.card : ℝ) - 1) := by
      have : ((12 * Q.card : ℕ) : ℝ) ≤ ((P.card * (P.card - 1) : ℕ) : ℝ) := by exact_mod_cast hpack
      push_cast [hsub] at this
      linarith
    have hPsq : (0 : ℝ) < (P.card : ℝ) ^ 2 := sq_pos_of_pos hPpos
    nlinarith
  · have hη12 : η < 1 / 12 := not_le.mp hbig_eta
    by_cases hbig_c : 1 / 3 < c
    · refine ⟨1, fun P Q W D hN _ _ _ _ _ _ _ hDge hDle _ _ => ?_⟩
      have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hDleR : (3 : ℝ) * (D : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hDle
      nlinarith
    · have hc3 : c ≤ 1 / 3 := not_lt.mp hbig_c
      obtain ⟨N1, hN1⟩ := h1 c hc hc3
      obtain ⟨N2, hN2⟩ := h2 η c hη hη12 hc hc3
      refine ⟨max N1 N2, fun P Q W D hN hle4 hQ4 hmindeg hpack henergy hWP hWcard hDge hDle hWD hWdeg => ?_⟩
      obtain ⟨p1, hp1, p2, hp2, hp12, hScard⟩ :=
        hN1 P Q W D ((le_max_left N1 N2).trans hN) hWP hQ4 hWcard hDge (fun p hp => (hWdeg p hp).1)
      set Q1 := Q.filter (fun q => p1 0 * q 0 + p1 1 * q 1 = 1)
      set Q2 := Q.filter (fun q => p2 0 * q 0 + p2 1 * q 1 = 1)
      set S := W.filter (fun p => p ≠ p1 ∧ p ≠ p2 ∧
        ∃ q1 ∈ Q, ∃ q2 ∈ Q, q1 ≠ q2 ∧
          p1 0 * q1 0 + p1 1 * q1 1 = 1 ∧ p 0 * q1 0 + p 1 * q1 1 = 1 ∧
          p2 0 * q2 0 + p2 1 * q2 1 = 1 ∧ p 0 * q2 0 + p 1 * q2 1 = 1)
      obtain ⟨hcap1, hcap2, hgrid⟩ := polar_bucket_web_bounds hWP hQ4 hp1 hp2
      have hstar1 := polar_star_bound hQ4 hp1
      have hstar2 := polar_star_bound hQ4 hp2
      have hSp1 : p1 ∉ S := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have hSp2 : p2 ∉ S := fun h => (Finset.mem_filter.mp h).2.2.1 rfl
      have hSprop : ∀ p ∈ S, ∃ q1 ∈ Q1, ∃ q2 ∈ Q2, q1 ≠ q2 ∧
          p 0 * q1 0 + p 1 * q1 1 = 1 ∧ p 0 * q2 0 + p 1 * q2 1 = 1 := by
        intro p hp
        obtain ⟨_, _, _, q1, hq1, q2, hq2, hne, hp1q1, hpq1, hp2q2, hpq2⟩ := Finset.mem_filter.mp hp
        exact ⟨q1, Finset.mem_filter.mpr ⟨hq1, hp1q1⟩, q2, Finset.mem_filter.mpr ⟨hq2, hp2q2⟩,
          hne, hpq1, hpq2⟩
      exact hN2 P Q W Q1 Q2 S p1 p2 D ((le_max_right N1 N2).trans hN) hle4 hQ4 hmindeg hpack
        henergy hWP hWcard hDge hDle hWD hWdeg hp1 hp2 hp12 rfl rfl (Finset.filter_subset _ W)
        hSp1 hSp2 hScard hcap1 hcap2 hstar1 hstar2 hgrid hSprop

end OMA.R_Erdos101_erdos_101_R13_H2_R1_H3_R1
