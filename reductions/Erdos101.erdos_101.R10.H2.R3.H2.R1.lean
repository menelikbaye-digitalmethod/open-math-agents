import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3

/-!
# Reduction of `Erdos101.erdos_101.R10.H2.R3.H2`: South-Pole meridian fan decomposition,
tilted-circle transversality, equator-cap height bound, and dyadic tilted-degree bucketing

Target `OMA.R_Erdos101_erdos_101_R10_H2_R3.H2` asks for subquadratic sparsity
`(C.card : ℝ) < η * U.card ^ 2` for `0 < η < 1 / 12` on South-Pole-centered, equator-balanced
five-free four-point North-Pole circle configurations `(U, C)` on `S² \ {N}` carrying at least
`η |U|` great-circle meridians (`n 2 = 0`).

We prove unconditionally:
1. South-Pole meridian characterization and linear-independence uniqueness
   (`south_pole_inc_iff`, `meridian_eq_of_sphere_pt`): a North-Pole circle passes through the
   South Pole `s0 = ![0, 0, -1]` iff `n 2 = 0`, and any point `u ∈ S² \ {N, s0}` lies on at
   most one canonical great-circle meridian.
2. Disjoint meridian fan construction (`meridian_fan_structure`): letting
   `C0 = C.filter (fun n => n 2 = 0)` and `Uf = C0.biUnion (fun n => (U.filter (inc n)).erase s0)`,
   the 3-point meridian fibers are pairwise disjoint in `U.erase s0`, giving exact size
   `Uf.card = 3 * C0.card ≥ 3 * η * U.card`, linear meridian cap `3 * C0.card ≤ U.card - 1`,
   and unique meridian incidence for every `u ∈ Uf`.
3. Tilted-circle isolation, transversality, hinge energy, and equator-cap height bound
   (`tilted_circle_transversal`, `tilted_circle_hinge_energy`, `sphere_circle_height_bound`):
   every tilted circle `m ∈ Ct = C.filter (fun n => n 2 ≠ 0)` avoids `s0` (all 4 points lie in
   `U.erase s0`), meets every meridian `n ∈ C0` in at most 1 point of `U.erase s0`, satisfies
   `m 2 ^ 2 * (1 - u 2) ≤ 1 + u 2` at every incident `u ∈ S² \ {N}` (so circles with `|m 2| > 1`
   stay strictly in the northern hemisphere `u 2 > 0`), and obeys the tilted tangent-direction
   and Cauchy-Schwarz hinge-energy bounds on `U.erase s0`.
4. Meridian absorption: for `U.card > 2 / (3 * η)`, `C0.card < (η / 2) * U.card ^ 2`, so any
   violation of `(C.card : ℝ) < η * U.card ^ 2` forces `(η / 2) * U.card ^ 2 < Ct.card`.

This splits `R10.H2.R3.H2` into:
- `H1`: dyadic popular-degree shell extraction for dense 4-uniform pair-packed North-Pole circle
  families on `U.erase s0`;
- `H2`: subquadratic sparsity `(Ct.card : ℝ) < (η / 2) * U.card ^ 2` for tilted North-Pole
  circles equipped with the disjoint meridian fan `(C0, Uf)`, meridian transversality,
  equator-cap height bound, hinge energy, tangent bound, and dyadic regular tilted-degree shell
  `(W, D)`.
-/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R1

open OMA.R_Erdos101_erdos_101_R10
open OMA.R_Erdos101_erdos_101_R10_H2_R3
open scoped Classical Finset

/-- Dyadic popular-degree shell extraction for dense 4-uniform pair-packed circle families:
given `ρ > 0`, any sufficiently large `U, C` with 4-point circles, star degree cap
`3 * deg_C(u) ≤ |U| - 1`, and `ρ * |U|^2 ≤ |C|` admits a linear-size subset `W ⊆ U` and
linear scale `D` (`3 * D ≤ |U|`) with `D ≤ deg_C(u) < 2 * D` for every `u ∈ W`. -/
def H1 : Prop :=
  let inc := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (U C : Finset (Fin 3 → ℝ)), N ≤ U.card →
      (∀ m ∈ C, (U.filter (inc m)).card = 4) →
      (∀ u ∈ U, 3 * (C.filter (fun m => inc m u)).card ≤ U.card - 1) →
      ρ * (U.card : ℝ) ^ 2 ≤ C.card →
      ∃ W : Finset (Fin 3 → ℝ), ∃ D : ℕ,
        W ⊆ U ∧ c * (U.card : ℝ) ≤ W.card ∧
        c * (U.card : ℝ) ≤ D ∧ 3 * D ≤ U.card ∧
        ∀ u ∈ W,
          D ≤ (C.filter (fun m => inc m u)).card ∧
          (C.filter (fun m => inc m u)).card < 2 * D

/-- Core: subquadratic sparsity `(Ct.card : ℝ) < (η / 2) * U.card ^ 2` for tilted North-Pole
circles (`m 2 ≠ 0`) on South-Pole-centered, equator-balanced configurations equipped with the
disjoint meridian fan `(C0, Uf)`, meridian transversality, equator-cap height bound, hinge
energy, tangent-direction bound, and dyadic near-regular tilted-degree shell `(W, D)`. -/
def H2 : Prop :=
  let inc := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
  let s0 : Fin 3 → ℝ := ![0, 0, -1]
  ∀ η c : ℝ, 0 < η → η < 1 / 12 → 0 < c → ∃ N : ℕ,
    ∀ (U C0 Ct Uf W : Finset (Fin 3 → ℝ)), ∀ D : ℕ,
      let Ur := U.erase s0
      N ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      s0 ∈ U →
      U.card / 2 ≤ (U.filter (fun u => u 2 ≤ 0)).card →
      U.card / 2 ≤ (U.filter (fun u => 0 ≤ u 2)).card →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (U.filter (inc n)).card ≤ 4) →
      (∀ n ∈ C0, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        n 2 = 0 ∧ (U.filter (inc n)).card = 4) →
      Uf ⊆ Ur → Uf.card = 3 * C0.card →
      3 * η * (U.card : ℝ) ≤ Uf.card → 3 * C0.card ≤ Ur.card →
      (∀ u ∈ Uf, (C0.filter (fun n => inc n u)).card = 1) →
      (∀ m ∈ Ct, (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) ∧
        m 2 ≠ 0 ∧ (Ur.filter (inc m)).card = 4) →
      (∀ m ∈ Ct, ∀ n ∈ C0, ((Ur.filter (inc m)) ∩ (Ur.filter (inc n))).card ≤ 1) →
      (∀ m ∈ Ct, ∀ u ∈ U, inc m u → m 2 ^ 2 * (1 - u 2) ≤ 1 + u 2) →
      4 * Ct.card ≤ (Ct.image (fun m => (m 0, m 1))).card * Ur.card →
      16 * Ct.card ^ 2 ≤ Ur.card * ∑ u ∈ Ur, (Ct.filter (fun m => inc m u)).card ^ 2 →
      W ⊆ Ur → c * (Ur.card : ℝ) ≤ W.card →
      c * (Ur.card : ℝ) ≤ D → 3 * D ≤ Ur.card →
      (∀ u ∈ W, D ≤ (Ct.filter (fun m => inc m u)).card ∧
        (Ct.filter (fun m => inc m u)).card < 2 * D) →
      (Ct.card : ℝ) < (η / 2) * (U.card : ℝ) ^ 2

/-- A North-Pole circle passes through the South Pole `![0, 0, -1]` iff `n 2 = 0`. -/
lemma south_pole_inc_iff (n : Fin 3 → ℝ) :
    let s0 : Fin 3 → ℝ := ![0, 0, -1]
    (n 0 * s0 0 + n 1 * s0 1 + n 2 * (1 - s0 2) = 0) ↔ n 2 = 0 := by
  intro s0
  simp only [s0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- Every point `u ∈ S² \ {N}` other than the South Pole `![0, 0, -1]` has strictly positive
equatorial radius squared `u 0 ^ 2 + u 1 ^ 2 > 0`. -/
lemma equatorial_sq_pos {u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hne : u ≠ (![(0 : ℝ), 0, -1] : Fin 3 → ℝ)) :
    0 < u 0 ^ 2 + u 1 ^ 2 := by
  by_contra hle
  have h0 : u 0 = 0 := by nlinarith
  have h1 : u 1 = 0 := by nlinarith
  have h2sq : u 2 ^ 2 = 1 := by nlinarith [hu.1]
  have h2 : u 2 = -1 := by
    have hfac : (u 2 - 1) * (u 2 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith [hu.2]
    · linarith
  apply hne
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- Any two canonical great-circle meridians (`n 2 = 0`) incident to a common point
`u ∈ S² \ {N, s0}` must coincide (by linear dependence of their unit normals in the canonical
half-circle). -/
theorem meridian_eq_of_sphere_pt {u n1 n2 : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hne : u ≠ (![(0 : ℝ), 0, -1] : Fin 3 → ℝ))
    (hn1 : n1 0 ^ 2 + n1 1 ^ 2 = 1 ∧ (0 < n1 0 ∨ (n1 0 = 0 ∧ 0 < n1 1)))
    (hn2 : n2 0 ^ 2 + n2 1 ^ 2 = 1 ∧ (0 < n2 0 ∨ (n2 0 = 0 ∧ 0 < n2 1)))
    (hz1 : n1 2 = 0) (hz2 : n2 2 = 0)
    (hi1 : n1 0 * u 0 + n1 1 * u 1 + n1 2 * (1 - u 2) = 0)
    (hi2 : n2 0 * u 0 + n2 1 * u 1 + n2 2 * (1 - u 2) = 0) :
    n1 = n2 := by
  have hrad : 0 < u 0 ^ 2 + u 1 ^ 2 := equatorial_sq_pos hu hne
  have hl1 : n1 0 * u 0 + n1 1 * u 1 = 0 := by rw [hz1] at hi1; linarith
  have hl2 : n2 0 * u 0 + n2 1 * u 1 = 0 := by rw [hz2] at hi2; linarith
  have hdet0 : (n1 0 * n2 1 - n1 1 * n2 0) * u 0 = 0 := by
    linear_combination n2 1 * hl1 - n1 1 * hl2
  have hdet1 : (n1 0 * n2 1 - n1 1 * n2 0) * u 1 = 0 := by
    linear_combination -n2 0 * hl1 + n1 0 * hl2
  have hdet : n1 0 * n2 1 - n1 1 * n2 0 = 0 := by
    have hsq : (n1 0 * n2 1 - n1 1 * n2 0) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) = 0 := by
      linear_combination (n1 0 * n2 1 - n1 1 * n2 0) * u 0 * hdet0 +
        (n1 0 * n2 1 - n1 1 * n2 0) * u 1 * hdet1
    have h0 : (n1 0 * n2 1 - n1 1 * n2 0) ^ 2 = 0 :=
      (mul_eq_zero.mp hsq).resolve_right (ne_of_gt hrad)
    exact sq_eq_zero_iff.mp h0
  have hdot_sq : (n1 0 * n2 0 + n1 1 * n2 1) ^ 2 = 1 := by
    linear_combination (n2 0 ^ 2 + n2 1 ^ 2) * hn1.1 + hn2.1 -
      (n1 0 * n2 1 - n1 1 * n2 0) * hdet
  have hdot : n1 0 * n2 0 + n1 1 * n2 1 = 1 ∨ n1 0 * n2 0 + n1 1 * n2 1 = -1 := by
    have hfac : (n1 0 * n2 0 + n1 1 * n2 1 - 1) * (n1 0 * n2 0 + n1 1 * n2 1 + 1) = 0 := by
      linear_combination hdot_sq
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  rcases hdot with hpos | hneg
  · have hdiff : (n1 0 - n2 0) ^ 2 + (n1 1 - n2 1) ^ 2 = 0 := by
      linear_combination hn1.1 + hn2.1 - 2 * hpos
    have he0 : n1 0 = n2 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (n1 0 - n2 0), sq_nonneg (n1 1 - n2 1), hdiff]))
    have he1 : n1 1 = n2 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (n1 0 - n2 0), sq_nonneg (n1 1 - n2 1), hdiff]))
    ext i
    fin_cases i
    · exact he0
    · exact he1
    · exact hz1.trans hz2.symm
  · exfalso
    have hsum : (n1 0 + n2 0) ^ 2 + (n1 1 + n2 1) ^ 2 = 0 := by
      linear_combination hn1.1 + hn2.1 + 2 * hneg
    have hs0 : n1 0 + n2 0 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (n1 0 + n2 0), sq_nonneg (n1 1 + n2 1), hsum])
    have hs1 : n1 1 + n2 1 = 0 := sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (n1 0 + n2 0), sq_nonneg (n1 1 + n2 1), hsum])
    rcases hn1.2 with h1p | ⟨h1z, h1p⟩ <;> rcases hn2.2 with h2p | ⟨h2z, h2p⟩ <;> linarith

/-- Disjoint meridian fan decomposition: the 3-point meridian fibers `(U.filter (inc n)).erase s0`
across `C0 = C.filter (fun n => n 2 = 0)` are pairwise disjoint in `U.erase s0`, forming a fan
`Uf ⊆ U.erase s0` of exact cardinality `3 * C0.card` with unique meridian incidence and
`3 * C0.card ≤ (U.erase s0).card`. -/
theorem meridian_fan_structure {U C : Finset (Fin 3 → ℝ)}
    (hU : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hs0 : (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) ∈ U)
    (hC : ∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) :
    let s0 : Fin 3 → ℝ := ![0, 0, -1]
    let inc := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
    let C0 := C.filter (fun n => n 2 = 0)
    let Uf := C0.biUnion (fun n => (U.filter (inc n)).erase s0)
    Uf ⊆ U.erase s0 ∧
    Uf.card = 3 * C0.card ∧
    3 * C0.card ≤ (U.erase s0).card ∧
    (∀ u ∈ Uf, (C0.filter (fun n => inc n u)).card = 1) := by
  intro s0 inc C0 Uf
  let fib (n : Fin 3 → ℝ) : Finset (Fin 3 → ℝ) := (U.filter (inc n)).erase s0
  have hsub : Uf ⊆ U.erase s0 := by
    intro u hu
    obtain ⟨n, _, huf⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hne, hfilt⟩ := Finset.mem_erase.mp huf
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hfilt).1⟩
  have hdisj : Set.PairwiseDisjoint (C0 : Set (Fin 3 → ℝ)) fib := by
    intro n1 hn1 n2 hn2 hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨hune, hf1⟩ := Finset.mem_erase.mp hu1
    obtain ⟨_, hf2⟩ := Finset.mem_erase.mp hu2
    obtain ⟨huU, hi1⟩ := Finset.mem_filter.mp hf1
    obtain ⟨_, hi2⟩ := Finset.mem_filter.mp hf2
    obtain ⟨hn1C, hz1⟩ := Finset.mem_filter.mp hn1
    obtain ⟨hn2C, hz2⟩ := Finset.mem_filter.mp hn2
    exact hne (meridian_eq_of_sphere_pt (hU u huU) hune (hC n1 hn1C).1 (hC n2 hn2C).1
      hz1 hz2 hi1 hi2)
  have hfib : ∀ n ∈ C0, (fib n).card = 3 := by
    intro n hn
    obtain ⟨hnC, hz⟩ := Finset.mem_filter.mp hn
    have hmem : s0 ∈ U.filter (inc n) :=
      Finset.mem_filter.mpr ⟨hs0, (south_pole_inc_iff n).mpr hz⟩
    dsimp only [fib]
    rw [Finset.card_erase_of_mem hmem, (hC n hnC).2]
  have hcard : Uf.card = 3 * C0.card := by
    dsimp only [Uf]
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : 3 * C0.card ≤ (U.erase s0).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  have huniq : ∀ u ∈ Uf, (C0.filter (fun n => inc n u)).card = 1 := by
    intro u hu
    obtain ⟨n0, hn0, huf⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hune, hf0⟩ := Finset.mem_erase.mp huf
    obtain ⟨huU, hi0⟩ := Finset.mem_filter.mp hf0
    obtain ⟨hn0C, hz0⟩ := Finset.mem_filter.mp hn0
    have hset : C0.filter (fun n => inc n u) = {n0} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, hi⟩
        obtain ⟨hnC, hz⟩ := Finset.mem_filter.mp hn
        exact meridian_eq_of_sphere_pt (hU u huU) hune (hC n hnC).1 (hC n0 hn0C).1
          hz hz0 hi hi0
      · rintro rfl
        exact ⟨hn0, hi0⟩
    rw [hset, Finset.card_singleton]
  exact ⟨hsub, hcard, hle, huniq⟩

/-- Equator-cap height bound: for any `u ∈ S² \ {N}` incident to a canonical North-Pole circle
`m`, `m 2 ^ 2 * (1 - u 2) ≤ 1 + u 2`. In particular, `1 < m 2 ^ 2` forces `0 < u 2`. -/
theorem sphere_circle_height_bound {m u : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 = 1)
    (hinc : m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0) :
    m 2 ^ 2 * (1 - u 2) ≤ 1 + u 2 := by
  have hpos : 0 < 1 - u 2 := sub_pos.mpr hu.2
  have hcs : (m 0 * u 0 + m 1 * u 1) ^ 2 ≤ (m 0 ^ 2 + m 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by
    have hnn := sq_nonneg (m 0 * u 1 - m 1 * u 0)
    have hid : (m 0 ^ 2 + m 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) - (m 0 * u 0 + m 1 * u 1) ^ 2 =
        (m 0 * u 1 - m 1 * u 0) ^ 2 := by ring
    linarith
  have hu01 : u 0 ^ 2 + u 1 ^ 2 = (1 - u 2) * (1 + u 2) := by linarith [hu.1]
  rw [hm, one_mul, hu01] at hcs
  have heq : m 2 * (1 - u 2) = -(m 0 * u 0 + m 1 * u 1) := by linarith
  have hsq : m 2 ^ 2 * (1 - u 2) ^ 2 = (m 0 * u 0 + m 1 * u 1) ^ 2 := by
    calc m 2 ^ 2 * (1 - u 2) ^ 2 = (m 2 * (1 - u 2)) ^ 2 := by ring
      _ = (-(m 0 * u 0 + m 1 * u 1)) ^ 2 := by rw [heq]
      _ = (m 0 * u 0 + m 1 * u 1) ^ 2 := by ring
  have hfac : (1 - u 2) * (m 2 ^ 2 * (1 - u 2)) ≤ (1 - u 2) * (1 + u 2) := by
    have hrew : (1 - u 2) * (m 2 ^ 2 * (1 - u 2)) = m 2 ^ 2 * (1 - u 2) ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_left hfac hpos

/-- Tilted-circle meridian transversality: a tilted canonical North-Pole circle (`m 2 ≠ 0`) and
a canonical great-circle meridian (`n 2 = 0`) share at most 1 point of `U.erase s0`. -/
theorem tilted_circle_transversal {U : Finset (Fin 3 → ℝ)} {m n : Fin 3 → ℝ}
    (hU : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hm : m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1)))
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)))
    (hmz : m 2 ≠ 0) (hnz : n 2 = 0) :
    let Ur := U.erase (![(0 : ℝ), 0, -1] : Fin 3 → ℝ)
    let inc := fun (k u : Fin 3 → ℝ) => k 0 * u 0 + k 1 * u 1 + k 2 * (1 - u 2) = 0
    ((Ur.filter (inc m)) ∩ (Ur.filter (inc n))).card ≤ 1 := by
  intro Ur inc
  by_contra hgt
  have h1 : 1 < ((Ur.filter (inc m)) ∩ (Ur.filter (inc n))).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  obtain ⟨hum, hun⟩ := Finset.mem_inter.mp hu
  obtain ⟨hvm, hvn⟩ := Finset.mem_inter.mp hv
  obtain ⟨huUr, himu⟩ := Finset.mem_filter.mp hum
  obtain ⟨_, hinu⟩ := Finset.mem_filter.mp hun
  obtain ⟨hvUr, himv⟩ := Finset.mem_filter.mp hvm
  obtain ⟨_, hinv⟩ := Finset.mem_filter.mp hvn
  have heq : m = n :=
    north_plane_unique_of_two_sphere_pts
      (hU u (Finset.mem_of_mem_erase huUr)) (hU v (Finset.mem_of_mem_erase hvUr))
      huv hm hn himu himv hinu hinv
  exact hmz (heq ▸ hnz)

/-- Cauchy-Schwarz hinge energy for any 4-uniform circle family `Ct` on `Ur`:
`16 * Ct.card ^ 2 ≤ Ur.card * ∑ u ∈ Ur, deg_Ct(u) ^ 2`. -/
theorem tilted_circle_hinge_energy {Ur Ct : Finset (Fin 3 → ℝ)}
    (hCt : ∀ m ∈ Ct,
      (Ur.filter (fun u => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)).card = 4) :
    16 * Ct.card ^ 2 ≤
      Ur.card * ∑ u ∈ Ur,
        (Ct.filter (fun m => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)).card ^ 2 := by
  let inc := fun (m u : Fin 3 → ℝ) => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0
  let deg (u : Fin 3 → ℝ) : ℕ := (Ct.filter (fun m => inc m u)).card
  have hdouble : ∑ u ∈ Ur, deg u = 4 * Ct.card := by
    have hcomm : ∑ u ∈ Ur, deg u = ∑ m ∈ Ct, (Ur.filter (inc m)).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm, Finset.sum_congr rfl (fun m hm => hCt m hm), Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hcs_real :
      (∑ u ∈ Ur, (deg u : ℝ)) ^ 2 ≤ (Ur.card : ℝ) * ∑ u ∈ Ur, (deg u : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ u ∈ Ur, ∑ v ∈ Ur, ((deg u : ℝ) - (deg v : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        ∑ u ∈ Ur, ∑ v ∈ Ur, ((deg u : ℝ) - (deg v : ℝ)) ^ 2 =
        2 * (Ur.card : ℝ) * ∑ u ∈ Ur, (deg u : ℝ) ^ 2 - 2 * (∑ u ∈ Ur, (deg u : ℝ)) ^ 2 := by
      have h1 : ∀ u ∈ Ur,
          ∑ v ∈ Ur, ((deg u : ℝ) - (deg v : ℝ)) ^ 2 =
          (Ur.card : ℝ) * (deg u : ℝ) ^ 2 - 2 * (deg u : ℝ) * (∑ v ∈ Ur, (deg v : ℝ)) +
            ∑ v ∈ Ur, (deg v : ℝ) ^ 2 := by
        intro u _
        have hsq : ∀ v ∈ Ur,
            ((deg u : ℝ) - (deg v : ℝ)) ^ 2 =
            (deg u : ℝ) ^ 2 - 2 * (deg u : ℝ) * (deg v : ℝ) + (deg v : ℝ) ^ 2 := by
          intro v _; ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid :
          ∑ u ∈ Ur, 2 * (deg u : ℝ) * (∑ v ∈ Ur, (deg v : ℝ)) =
          2 * (∑ u ∈ Ur, (deg u : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hmid]
      ring
    linarith
  have hcs_nat : (∑ u ∈ Ur, deg u) ^ 2 ≤ Ur.card * ∑ u ∈ Ur, deg u ^ 2 := by
    exact_mod_cast hcs_real
  have hsq : 16 * Ct.card ^ 2 = (4 * Ct.card) ^ 2 := by ring
  rw [hsq, ← hdouble]
  exact hcs_nat

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R3.H2 := by
  intro h1 h2 η hη hη12
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨c, hc, N1, hbuck⟩ := h1 (η / 2) hη2
  obtain ⟨N2, hcore⟩ := h2 η c hη hη12 hc
  obtain ⟨N3, hN3⟩ := exists_nat_gt (2 / (3 * η))
  refine ⟨max (max (N1 + 1) N2) (max N3 2), ?_⟩
  intro U C hUcard hUsph hs0 hbal_le hbal_ge hU5 hC hmerid _
  by_contra hnotlt
  have hCge : η * (U.card : ℝ) ^ 2 ≤ (C.card : ℝ) := not_lt.mp hnotlt
  let s0 : Fin 3 → ℝ := ![0, 0, -1]
  let inc := fun (n u : Fin 3 → ℝ) => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
  let Ur := U.erase s0
  let C0 := C.filter (fun n => n 2 = 0)
  let Ct := C.filter (fun n => n 2 ≠ 0)
  let Uf := C0.biUnion (fun n => (U.filter (inc n)).erase s0)
  have hN1 : N1 + 1 ≤ U.card := (le_max_left _ _).trans ((le_max_left _ _).trans hUcard)
  have hN2 : N2 ≤ U.card := (le_max_right _ _).trans ((le_max_left _ _).trans hUcard)
  have hN3_le : N3 ≤ U.card := (le_max_left _ _).trans ((le_max_right _ _).trans hUcard)
  have hU2 : 2 ≤ U.card := (le_max_right _ _).trans ((le_max_right _ _).trans hUcard)
  have hUr_card : Ur.card = U.card - 1 := Finset.card_erase_of_mem hs0
  have hUr_N1 : N1 ≤ Ur.card := by omega
  have hUr_sph : ∀ u ∈ Ur, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1 :=
    fun u hu => hUsph u (Finset.mem_of_mem_erase hu)
  obtain ⟨hUf_sub, hUf_card, hC0_le, hUf_uniq⟩ := meridian_fan_structure hUsph hs0 hC
  change Uf ⊆ Ur at hUf_sub
  change Uf.card = 3 * C0.card at hUf_card
  change 3 * C0.card ≤ Ur.card at hC0_le
  change ∀ u ∈ Uf, (C0.filter (fun n => inc n u)).card = 1 at hUf_uniq
  have hUf_ge : 3 * η * (U.card : ℝ) ≤ (Uf.card : ℝ) := by
    have hcast : (Uf.card : ℝ) = 3 * (C0.card : ℝ) := by exact_mod_cast hUf_card
    linarith
  have hC0_props : ∀ n ∈ C0,
      (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      n 2 = 0 ∧ (U.filter (inc n)).card = 4 := by
    intro n hn
    obtain ⟨hnC, hz⟩ := Finset.mem_filter.mp hn
    exact ⟨(hC n hnC).1, hz, (hC n hnC).2⟩
  have hCt_props : ∀ m ∈ Ct,
      (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) ∧
      m 2 ≠ 0 ∧ (Ur.filter (inc m)).card = 4 := by
    intro m hm
    obtain ⟨hmC, hmz⟩ := Finset.mem_filter.mp hm
    have hfilt : Ur.filter (inc m) = U.filter (inc m) := by
      ext u
      simp only [Ur, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, huU⟩, hi⟩; exact ⟨huU, hi⟩
      · rintro ⟨huU, hi⟩
        refine ⟨⟨?_, huU⟩, hi⟩
        rintro rfl
        exact hmz ((south_pole_inc_iff m).mp hi)
    exact ⟨(hC m hmC).1, hmz, by rw [hfilt]; exact (hC m hmC).2⟩
  have hpart : C0.card + Ct.card = C.card := by
    have hdisj : Disjoint C0 Ct :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : C0 ∪ Ct = C := by
      ext n; simp only [C0, Ct, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hC0_small : (C0.card : ℝ) < (η / 2) * (U.card : ℝ) ^ 2 := by
    have h3η : 0 < 3 * η := by linarith
    have hUgt : 2 / (3 * η) < (U.card : ℝ) := lt_of_lt_of_le hN3 (by exact_mod_cast hN3_le)
    have h2lt : 2 < 3 * η * (U.card : ℝ) := by
      have := (div_lt_iff₀ h3η).mp hUgt
      linarith
    have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
    have hC0_le_U : (3 : ℝ) * (C0.card : ℝ) ≤ (U.card : ℝ) := by
      have hnat : 3 * C0.card ≤ U.card := by omega
      exact_mod_cast hnat
    have hmul : 2 * (U.card : ℝ) < (3 * η * (U.card : ℝ)) * (U.card : ℝ) :=
      mul_lt_mul_of_pos_right h2lt hUpos
    have hsq : (3 * η * (U.card : ℝ)) * (U.card : ℝ) = 3 * η * (U.card : ℝ) ^ 2 := by ring
    linarith
  have hCt_ge : (η / 2) * (U.card : ℝ) ^ 2 ≤ (Ct.card : ℝ) := by
    have hpart_r : (C0.card : ℝ) + (Ct.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hCt_ge_Ur : (η / 2) * (Ur.card : ℝ) ^ 2 ≤ (Ct.card : ℝ) := by
    have hUr_le : (Ur.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : Ur.card ≤ U.card)
    have hUr_nn : (0 : ℝ) ≤ (Ur.card : ℝ) := Nat.cast_nonneg _
    have hsq : (Ur.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by nlinarith
    have hmul : (η / 2) * (Ur.card : ℝ) ^ 2 ≤ (η / 2) * (U.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (le_of_lt hη2)
    exact hmul.trans hCt_ge
  have hCt_deg : ∀ u ∈ Ur, 3 * (Ct.filter (fun m => inc m u)).card ≤ Ur.card - 1 := by
    intro u hu
    exact three_mul_deg_le_pred hUr_sph (fun m hm => ⟨(hCt_props m hm).1, (hCt_props m hm).2.2⟩) hu
  obtain ⟨W, D, hWsub, hWcard, hDge, hDle, hWdeg⟩ :=
    hbuck Ur Ct hUr_N1 (fun m hm => (hCt_props m hm).2.2) hCt_deg hCt_ge_Ur
  have htrans : ∀ m ∈ Ct, ∀ n ∈ C0,
      ((Ur.filter (inc m)) ∩ (Ur.filter (inc n))).card ≤ 1 := by
    intro m hm n hn
    exact tilted_circle_transversal hUsph (hCt_props m hm).1 (hC0_props n hn).1
      (hCt_props m hm).2.1 (hC0_props n hn).2.1
  have hheight : ∀ m ∈ Ct, ∀ u ∈ U, inc m u → m 2 ^ 2 * (1 - u 2) ≤ 1 + u 2 := by
    intro m hm u hu hi
    exact sphere_circle_height_bound (hUsph u hu) (hCt_props m hm).1.1 hi
  have hdirs : 4 * Ct.card ≤ (Ct.image (fun m => (m 0, m 1))).card * Ur.card :=
    four_mul_C_le_dirs_mul_U hUr_sph (fun m hm => (hCt_props m hm).2.2)
  have henergy : 16 * Ct.card ^ 2 ≤
      Ur.card * ∑ u ∈ Ur, (Ct.filter (fun m => inc m u)).card ^ 2 :=
    tilted_circle_hinge_energy (fun m hm => (hCt_props m hm).2.2)
  have hCt_lt := hcore U C0 Ct Uf W D hN2 hUsph hs0 hbal_le hbal_ge hU5 hC0_props
    hUf_sub hUf_card hUf_ge hC0_le hUf_uniq hCt_props htrans hheight hdirs henergy
    hWsub hWcard hDge hDle hWdeg
  linarith

end OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R1
