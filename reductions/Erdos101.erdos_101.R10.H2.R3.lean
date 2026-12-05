import OMAReductions.R_Erdos101_erdos_101_R10

/-!
# Reduction of `Erdos101.erdos_101.R10.H2`: spherical pair-packing, North-Pole tangent disjointness,
South-Pole meridian centering, and equator-balanced Möbius dilation

Target `OMA.R_Erdos101_erdos_101_R10.H2` asks for subquadratic sparsity `(C.card : ℝ) < η * U.card^2`
of minimum-degree five-free four-point North-Pole circle configurations `(U, C)` on `S² \ {N}`.

We prove unconditionally:
1. Spherical pair-packing bounds (`three_mul_deg_le_pred`, `twelve_mul_C_le`):
   via `north_plane_unique_of_two_sphere_pts`, every `u ∈ U` satisfies `3 * deg_C(u) ≤ U.card - 1`,
   and double counting gives `12 * C.card ≤ U.card * (U.card - 1)`. In particular, `R10.H2` holds
   unconditionally whenever `1 / 12 ≤ η`.
2. North-Pole tangent disjointness (`four_mul_C_le_dirs_mul_U`):
   distinct canonical North-Pole circles sharing the same tangent normal `(n 0, n 1)` at `N` are
   pairwise disjoint on `S² \ {N}`, so each tangent direction carries at most `U.card / 4` circles
   and `4 * C.card ≤ (C.image (fun n => (n 0, n 1))).card * U.card`.
3. South-Pole meridian centering (`south_pole_center`):
   conjugating planar translation `p ↦ p - p0` by stereographic projection maps any `u0 ∈ U` to
   the South Pole `![0, 0, -1]`, preserves `S² \ {N}`, canonical North-Pole normals, five-freeness,
   4-regularity, and maps all `≥ η |U|` circles through `u0` to great-circle meridians (`n 2 = 0`).

This splits `R10.H2` into:
- `H1`: equator-balanced spherical Möbius dilation (scaling `p ↦ λ p` on `ℝ²`, `λ > 0`, fixes `N`
  and the South Pole `![0, 0, -1]`, preserves North-Pole tangents and great circles `n 2 = 0`, and
  places at least `|U| / 2` points in each closed hemisphere `u 2 ≤ 0` and `0 ≤ u 2`).
- `H2`: subquadratic sparsity for `0 < η < 1 / 12` on South-Pole-centered, equator-balanced
  spherical configurations `(U, C)` carrying `≥ η |U|` great-circle meridians (`n 2 = 0`) and
  satisfying `4 * |C| ≤ |D| * |U|`.
-/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R3

open OMA.R_Erdos101_erdos_101_R10
open scoped Classical Finset

/-- Equator-balanced spherical Möbius dilation: any finite set `U ⊆ S² \ {N}` of size `≥ 2`
containing the South Pole `![0, 0, -1]` admits a positive radial dilation `λ > 0` whose
stereographic image `U'` has at least `|U| / 2` points in each closed hemisphere `u 2 ≤ 0` and
`0 ≤ u 2`. -/
def H1 : Prop :=
  ∀ U : Finset (Fin 3 → ℝ), 2 ≤ U.card →
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) ∈ U →
    ∃ lam : ℝ, 0 < lam ∧
      let dil : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u =>
        let x := lam * (u 0 / (1 - u 2))
        let y := lam * (u 1 / (1 - u 2))
        let d := x ^ 2 + y ^ 2 + 1
        ![2 * x / d, 2 * y / d, (x ^ 2 + y ^ 2 - 1) / d]
      U.card / 2 ≤ ((U.image dil).filter (fun u => u 2 ≤ 0)).card ∧
      U.card / 2 ≤ ((U.image dil).filter (fun u => 0 ≤ u 2)).card

/-- Core: subquadratic sparsity for `0 < η < 1 / 12` on South-Pole-centered, equator-balanced
five-free four-point North-Pole circle configurations `(U, C)` with `≥ η |U|` great-circle
meridians and North-Pole tangent lower bound `4 * |C| ≤ |D| * |U|`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (U C : Finset (Fin 3 → ℝ)), N ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) ∈ U →
      U.card / 2 ≤ (U.filter (fun u => u 2 ≤ 0)).card →
      U.card / 2 ≤ (U.filter (fun u => 0 ≤ u 2)).card →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
      (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
      η * (U.card : ℝ) ≤ (C.filter (fun n => n 2 = 0)).card →
      4 * C.card ≤ (C.image (fun n => (n 0, n 1))).card * U.card →
      (C.card : ℝ) < η * (U.card : ℝ) ^ 2

/-- Point-degree pair-packing bound on `S² \ {N}`: `3 * deg_C(u) ≤ |U| - 1`. -/
theorem three_mul_deg_le_pred {U C : Finset (Fin 3 → ℝ)}
    (hU : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hC : ∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4)
    {u : Fin 3 → ℝ} (hu : u ∈ U) :
    3 * (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤
      U.card - 1 := by
  let Cu := C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
  let fib (n : Fin 3 → ℝ) : Finset (Fin 3 → ℝ) :=
    (U.filter (fun v => n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0)).erase u
  have hsub : Cu.biUnion fib ⊆ U.erase u := by
    intro v hv
    obtain ⟨n, _, hvn⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvne, hvU⟩ := Finset.mem_erase.mp hvn
    exact Finset.mem_erase.mpr ⟨hvne, (Finset.mem_filter.mp hvU).1⟩
  have hdisj : Set.PairwiseDisjoint (Cu : Set (Fin 3 → ℝ)) fib := by
    intro n1 hn1 n2 hn2 hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨hvne, hv1'⟩ := Finset.mem_erase.mp hv1
    obtain ⟨_, hv2'⟩ := Finset.mem_erase.mp hv2
    have hvU : v ∈ U := (Finset.mem_filter.mp hv1').1
    exact hne (north_plane_unique_of_two_sphere_pts (hU u hu) (hU v hvU) hvne.symm
      (hC n1 (Finset.mem_filter.mp hn1).1).1 (hC n2 (Finset.mem_filter.mp hn2).1).1
      (Finset.mem_filter.mp hn1).2 (Finset.mem_filter.mp hv1').2
      (Finset.mem_filter.mp hn2).2 (Finset.mem_filter.mp hv2').2)
  have hfib : ∀ n ∈ Cu, (fib n).card = 3 := by
    intro n hn
    have hmem : u ∈ U.filter (fun v => n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0) :=
      Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp hn).2⟩
    rw [Finset.card_erase_of_mem hmem, (hC n (Finset.mem_filter.mp hn).1).2]
  have hbi : (Cu.biUnion fib).card = 3 * Cu.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hle : (Cu.biUnion fib).card ≤ (U.erase u).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem hu] at hle
  exact hle

/-- Global spherical pair-packing bound: `12 * |C| ≤ |U| * (|U| - 1)`. -/
theorem twelve_mul_C_le {U C : Finset (Fin 3 → ℝ)}
    (hU : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hC : ∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) :
    12 * C.card ≤ U.card * (U.card - 1) := by
  have hdouble :
      ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card =
      4 * C.card := by
    have h1 :
        ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card =
        ∑ n ∈ C, (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1, Finset.sum_congr rfl (fun n hn => (hC n hn).2), Finset.sum_const, smul_eq_mul,
      mul_comm]
  calc 12 * C.card
      = 3 * (4 * C.card) := by ring
    _ = 3 * ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card := by
        rw [hdouble]
    _ = ∑ u ∈ U, 3 * (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _u ∈ U, (U.card - 1) :=
        Finset.sum_le_sum fun u hu => three_mul_deg_le_pred hU hC hu
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- North-Pole tangent disjointness: distinct circles sharing `(n 0, n 1)` are disjoint on
`S² \ {N}`, giving `4 * |C| ≤ |D| * |U|`. -/
theorem four_mul_C_le_dirs_mul_U {U C : Finset (Fin 3 → ℝ)}
    (hU : ∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hC : ∀ n ∈ C,
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) :
    4 * C.card ≤ (C.image (fun n => (n 0, n 1))).card * U.card := by
  let D := C.image (fun n => (n 0, n 1))
  have hpart : ∀ d ∈ D, 4 * (C.filter (fun n => (n 0, n 1) = d)).card ≤ U.card := by
    intro d _
    let Cd := C.filter (fun n => (n 0, n 1) = d)
    let pts (n : Fin 3 → ℝ) : Finset (Fin 3 → ℝ) :=
      U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    have hdisj : Set.PairwiseDisjoint (Cd : Set (Fin 3 → ℝ)) pts := by
      intro n1 hn1 n2 hn2 hne
      refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
      have h1d : (n1 0, n1 1) = d := (Finset.mem_filter.mp hn1).2
      have h2d : (n2 0, n2 1) = d := (Finset.mem_filter.mp hn2).2
      have he0 : n1 0 = n2 0 := congrArg Prod.fst (h1d.trans h2d.symm)
      have he1 : n1 1 = n2 1 := congrArg Prod.snd (h1d.trans h2d.symm)
      have hinc1 : n1 0 * u 0 + n1 1 * u 1 + n1 2 * (1 - u 2) = 0 := (Finset.mem_filter.mp hu1).2
      have hinc2 : n2 0 * u 0 + n2 1 * u 1 + n2 2 * (1 - u 2) = 0 := (Finset.mem_filter.mp hu2).2
      have hu2 : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hU u (Finset.mem_filter.mp hu1).1).2)
      have he2 : n1 2 = n2 2 := by
        have hmul : (n1 2 - n2 2) * (1 - u 2) = 0 := by rw [he0, he1] at hinc1; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hu2)
      apply hne
      ext i; fin_cases i
      · exact he0
      · exact he1
      · exact he2
    have hsub : Cd.biUnion pts ⊆ U := by
      intro u hu
      obtain ⟨n, _, hun⟩ := Finset.mem_biUnion.mp hu
      exact (Finset.mem_filter.mp hun).1
    have hbi : (Cd.biUnion pts).card = 4 * Cd.card := by
      rw [Finset.card_biUnion hdisj,
        Finset.sum_congr rfl (fun n hn => hC n (Finset.mem_filter.mp hn).1),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hbi]
    exact Finset.card_le_card hsub
  have hsum : ∑ d ∈ D, (C.filter (fun n => (n 0, n 1) = d)).card = C.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun n : Fin 3 → ℝ => (n 0, n 1))
      (fun n hn => Finset.mem_image_of_mem _ hn)]
  calc 4 * C.card
      = 4 * ∑ d ∈ D, (C.filter (fun n => (n 0, n 1) = d)).card := by rw [hsum]
    _ = ∑ d ∈ D, 4 * (C.filter (fun n => (n 0, n 1) = d)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _d ∈ D, U.card := Finset.sum_le_sum hpart
    _ = D.card * U.card := by rw [Finset.sum_const, smul_eq_mul]

/-- Any affine transformation `p ↦ (lam * (p 0 - x0), lam * (p 1 - y0))` (`lam > 0`) conjugated
by stereographic projection preserves `S² \ {N}`, injectivity, and canonical North-Pole circles. -/
lemma sphere_mobius_props {lam x0 y0 : ℝ} (hlam : 0 < lam) :
    let τ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u =>
      let x := lam * (u 0 / (1 - u 2) - x0)
      let y := lam * (u 1 / (1 - u 2) - y0)
      let d := x ^ 2 + y ^ 2 + 1
      ![2 * x / d, 2 * y / d, (x ^ 2 + y ^ 2 - 1) / d]
    let τC : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun n =>
      ![n 0, n 1, lam * (n 0 * x0 + n 1 * y0 + n 2)]
    (∀ u : Fin 3 → ℝ, (τ u) 0 ^ 2 + (τ u) 1 ^ 2 + (τ u) 2 ^ 2 = 1 ∧ (τ u) 2 < 1) ∧
    (∀ u v : Fin 3 → ℝ,
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1) →
      τ u = τ v → u = v) ∧
    Function.Injective τC ∧
    (∀ n u : Fin 3 → ℝ, u 2 < 1 →
      ((τC n) 0 * (τ u) 0 + (τC n) 1 * (τ u) 1 + (τC n) 2 * (1 - (τ u) 2) = 0 ↔
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)) := by
  intro τ τC
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only [τ]
    set x := lam * (u 0 / (1 - u 2) - x0)
    set y := lam * (u 1 / (1 - u 2) - y0)
    set d := x ^ 2 + y ^ 2 + 1
    have hdpos : 0 < d := by dsimp only [d]; positivity
    have hdne : d ≠ 0 := ne_of_gt hdpos
    constructor
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hdne]
      dsimp only [d]; ring
    · simp only [Matrix.cons_val]
      rw [div_lt_one hdpos]
      dsimp only [d]; linarith
  · intro u v hu hv heq
    have hrec : ∀ w : Fin 3 → ℝ,
        (τ w) 0 / (1 - (τ w) 2) = lam * (w 0 / (1 - w 2) - x0) ∧
        (τ w) 1 / (1 - (τ w) 2) = lam * (w 1 / (1 - w 2) - y0) := by
      intro w
      dsimp only [τ]
      set x := lam * (w 0 / (1 - w 2) - x0)
      set y := lam * (w 1 / (1 - w 2) - y0)
      set d := x ^ 2 + y ^ 2 + 1
      have hdne : d ≠ 0 := ne_of_gt (by dsimp only [d]; positivity)
      have h1 : 1 - (x ^ 2 + y ^ 2 - 1) / d = 2 / d := by
        dsimp only [d]; field_simp [hdne]; ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [h1]
      constructor <;> field_simp [hdne]
    have hx : lam * (u 0 / (1 - u 2) - x0) = lam * (v 0 / (1 - v 2) - x0) := by
      rw [← (hrec u).1, ← (hrec v).1, heq]
    have hy : lam * (u 1 / (1 - u 2) - y0) = lam * (v 1 / (1 - v 2) - y0) := by
      rw [← (hrec u).2, ← (hrec v).2, heq]
    have hpx : u 0 / (1 - u 2) = v 0 / (1 - v 2) := by
      have := mul_left_cancel₀ hlamne hx; linarith
    have hpy : u 1 / (1 - u 2) = v 1 / (1 - v 2) := by
      have := mul_left_cancel₀ hlamne hy; linarith
    have hu1 : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu.2)
    have hv1 : 1 - v 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv.2)
    have hnorm_u : (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2 = (1 + u 2) / (1 - u 2) := by
      field_simp [hu1]
      linear_combination hu.1
    have hnorm_v : (v 0 / (1 - v 2)) ^ 2 + (v 1 / (1 - v 2)) ^ 2 = (1 + v 2) / (1 - v 2) := by
      field_simp [hv1]
      linear_combination hv.1
    have hfrac : (1 + u 2) / (1 - u 2) = (1 + v 2) / (1 - v 2) := by
      rw [← hnorm_u, ← hnorm_v, hpx, hpy]
    have h2 : u 2 = v 2 := by
      have hmul : (1 + u 2) * (1 - v 2) = (1 + v 2) * (1 - u 2) := by
        have := (div_eq_div_iff hu1 hv1).mp hfrac
        exact this
      linarith
    have h0 : u 0 = v 0 := by
      rw [h2] at hpx
      exact (div_left_inj' hv1).mp hpx
    have h1 : u 1 = v 1 := by
      rw [h2] at hpy
      exact (div_left_inj' hv1).mp hpy
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro n1 n2 heq
    have h0 : n1 0 = n2 0 := by
      have := congrFun heq 0
      simpa only [τC, Matrix.cons_val_zero] using this
    have h1 : n1 1 = n2 1 := by
      have := congrFun heq 1
      simpa only [τC, Matrix.cons_val_one, Matrix.cons_val_zero] using this
    have h2 : n1 2 = n2 2 := by
      have h := congrFun heq 2
      simp only [τC, Matrix.cons_val] at h
      have hcancel := mul_left_cancel₀ hlamne h
      rw [h0, h1] at hcancel
      linarith
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro n u hu2
    dsimp only [τ, τC]
    set x := lam * (u 0 / (1 - u 2) - x0)
    set y := lam * (u 1 / (1 - u 2) - y0)
    set d := x ^ 2 + y ^ 2 + 1
    have hdpos : 0 < d := by dsimp only [d]; positivity
    have hdne : d ≠ 0 := ne_of_gt hdpos
    have hu1 : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu2)
    have halg : n 0 * (2 * x / d) + n 1 * (2 * y / d) +
        lam * (n 0 * x0 + n 1 * y0 + n 2) * (1 - (x ^ 2 + y ^ 2 - 1) / d) =
        2 * lam * (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2)) / (d * (1 - u 2)) := by
      dsimp only [x, y, d]
      field_simp [hdne, hu1]
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [halg, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · have h2l : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlamne
        exact (mul_eq_zero.mp h).resolve_left h2l
      · exact absurd h (mul_ne_zero hdne hu1)
    · intro h
      left
      rw [h, mul_zero]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10.H2 := by
  intro h1 h2 η hη
  by_cases hbig : 1 / 12 ≤ η
  · refine ⟨1, fun U C hU hUsph _ hC _ => ?_⟩
    have hpack : (12 : ℝ) * (C.card : ℝ) ≤ (U.card : ℝ) * ((U.card : ℝ) - 1) := by
      have hnat := twelve_mul_C_le hUsph hC
      have hcast : ((12 * C.card : ℕ) : ℝ) ≤ ((U.card * (U.card - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hU] at hcast
      exact hcast
    have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
    have hlt : (C.card : ℝ) < (1 / 12 : ℝ) * (U.card : ℝ) ^ 2 := by nlinarith
    have hle : (1 / 12 : ℝ) * (U.card : ℝ) ^ 2 ≤ η * (U.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbig (sq_nonneg _)
    linarith
  · have hηlt : η < 1 / 12 := not_le.mp hbig
    obtain ⟨N, hN⟩ := h2 η hη hηlt
    refine ⟨max N 2, fun U C hU hUsph hU5 hC hUdeg => ?_⟩
    have hU2 : 2 ≤ U.card := (le_max_right N 2).trans hU
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let x0 : ℝ := u0 0 / (1 - u0 2)
    let y0 : ℝ := u0 1 / (1 - u0 2)
    let τ1 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u =>
      let x := 1 * (u 0 / (1 - u 2) - x0)
      let y := 1 * (u 1 / (1 - u 2) - y0)
      let d := x ^ 2 + y ^ 2 + 1
      ![2 * x / d, 2 * y / d, (x ^ 2 + y ^ 2 - 1) / d]
    let τ1C : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun n =>
      ![n 0, n 1, 1 * (n 0 * x0 + n 1 * y0 + n 2)]
    obtain ⟨hτ1_sph, hτ1_inj, hτ1C_inj, hτ1_inc⟩ :=
      sphere_mobius_props (lam := 1) (x0 := x0) (y0 := y0) zero_lt_one
    have hτ1_injOn : Set.InjOn τ1 (U : Set (Fin 3 → ℝ)) :=
      fun u hu v hv heq => hτ1_inj u v (hUsph u hu) (hUsph v hv) heq
    let U1 : Finset (Fin 3 → ℝ) := U.image τ1
    let C1 : Finset (Fin 3 → ℝ) := C.image τ1C
    have hU1_card : U1.card = U.card := Finset.card_image_of_injOn hτ1_injOn
    have hU1_sph : ∀ u ∈ U1, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1 := by
      intro u hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      exact hτ1_sph v
    have hτ1_u0 : τ1 u0 = ![(0 : ℝ), 0, -1] := by
      dsimp only [τ1, x0, y0]
      ext i; fin_cases i <;> simp
    have hS1 : (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) ∈ U1 := hτ1_u0 ▸ Finset.mem_image_of_mem τ1 hu0
    obtain ⟨lam, hlam, hbal_le, hbal_ge⟩ := h1 U1 (by omega) hU1_sph hS1
    let τ2 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun u =>
      let x := lam * (u 0 / (1 - u 2) - 0)
      let y := lam * (u 1 / (1 - u 2) - 0)
      let d := x ^ 2 + y ^ 2 + 1
      ![2 * x / d, 2 * y / d, (x ^ 2 + y ^ 2 - 1) / d]
    let τ2C : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun n =>
      ![n 0, n 1, lam * (n 0 * 0 + n 1 * 0 + n 2)]
    obtain ⟨hτ2_sph, hτ2_inj, hτ2C_inj, hτ2_inc⟩ :=
      sphere_mobius_props (lam := lam) (x0 := 0) (y0 := 0) hlam
    have hτ2_eq_dil : ∀ u : Fin 3 → ℝ, τ2 u =
        (let x := lam * (u 0 / (1 - u 2))
         let y := lam * (u 1 / (1 - u 2))
         let d := x ^ 2 + y ^ 2 + 1
         ![2 * x / d, 2 * y / d, (x ^ 2 + y ^ 2 - 1) / d]) := fun u => by
      dsimp only [τ2]; simp only [sub_zero]
    have hτ2_injOn : Set.InjOn τ2 (U1 : Set (Fin 3 → ℝ)) :=
      fun u hu v hv heq => hτ2_inj u v (hU1_sph u hu) (hU1_sph v hv) heq
    let U2 : Finset (Fin 3 → ℝ) := U1.image τ2
    let C2 : Finset (Fin 3 → ℝ) := C1.image τ2C
    have hU2_eq : U2 = U1.image (fun u =>
        let x := lam * (u 0 / (1 - u 2))
        let y := lam * (u 1 / (1 - u 2))
        let d := x ^ 2 + y ^ 2 + 1
        ![2 * x / d, 2 * y / d, (x ^ 2 + y ^ 2 - 1) / d]) := by
      ext x; simp only [U2, Finset.mem_image, hτ2_eq_dil]
    have hU2_card : U2.card = U.card := (Finset.card_image_of_injOn hτ2_injOn).trans hU1_card
    have hC2_card : C2.card = C.card :=
      (Finset.card_image_of_injective C1 hτ2C_inj).trans (Finset.card_image_of_injective C hτ1C_inj)
    have hU2_sph : ∀ u ∈ U2, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1 := by
      intro u hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      exact hτ2_sph v
    have hτ2_S : τ2 ![(0 : ℝ), 0, -1] = ![(0 : ℝ), 0, -1] := by
      dsimp only [τ2]
      ext i; fin_cases i <;> simp
    have hS2 : (![(0 : ℝ), 0, -1] : Fin 3 → ℝ) ∈ U2 := hτ2_S ▸ Finset.mem_image_of_mem τ2 hS1
    have hbal2_le : U2.card / 2 ≤ (U2.filter (fun u => u 2 ≤ 0)).card := by
      rw [hU2_card, ← hU1_card, hU2_eq]; exact hbal_le
    have hbal2_ge : U2.card / 2 ≤ (U2.filter (fun u => 0 ≤ u 2)).card := by
      rw [hU2_card, ← hU1_card, hU2_eq]; exact hbal_ge
    have hU2_filter : ∀ n : Fin 3 → ℝ,
        (U2.filter (fun u => (τ2C (τ1C n)) 0 * u 0 + (τ2C (τ1C n)) 1 * u 1 +
          (τ2C (τ1C n)) 2 * (1 - u 2) = 0)).card =
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card := by
      intro n
      have hset : U2.filter (fun u => (τ2C (τ1C n)) 0 * u 0 + (τ2C (τ1C n)) 1 * u 1 +
            (τ2C (τ1C n)) 2 * (1 - u 2) = 0) =
          (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).image (τ2 ∘ τ1) := by
        ext w
        simp only [U2, U1, Finset.mem_filter, Finset.mem_image, Function.comp_apply]
        constructor
        · rintro ⟨⟨v, ⟨u, huU, rfl⟩, rfl⟩, hinc⟩
          refine ⟨u, ⟨huU, ?_⟩, rfl⟩
          exact (hτ1_inc n u (hUsph u huU).2).mp ((hτ2_inc (τ1C n) (τ1 u) (hτ1_sph u).2).mp hinc)
        · rintro ⟨u, ⟨huU, hinc⟩, rfl⟩
          refine ⟨⟨τ1 u, ⟨u, huU, rfl⟩, rfl⟩, ?_⟩
          exact (hτ2_inc (τ1C n) (τ1 u) (hτ1_sph u).2).mpr ((hτ1_inc n u (hUsph u huU).2).mpr hinc)
      rw [hset]
      refine Finset.card_image_of_injOn fun u hu v hv heq => ?_
      have huU : u ∈ U := (Finset.mem_filter.mp hu).1
      have hvU : v ∈ U := (Finset.mem_filter.mp hv).1
      exact hτ1_injOn huU hvU
        (hτ2_injOn (Finset.mem_image_of_mem τ1 huU) (Finset.mem_image_of_mem τ1 hvU) heq)
    have hU2_5 : ∀ m : Fin 3 → ℝ,
        (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) →
        (U2.filter (fun u => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)).card ≤ 4 := by
      intro m hm
      let n : Fin 3 → ℝ := ![m 0, m 1, m 2 / lam - m 0 * x0 - m 1 * y0]
      have hmn : τ2C (τ1C n) = m := by
        have hlamne : lam ≠ 0 := ne_of_gt hlam
        ext i; fin_cases i
        · simp [τ2C, τ1C, n]
        · simp [τ2C, τ1C, n]
        · change lam * (m 0 * 0 + m 1 * 0 + 1 * (m 0 * x0 + m 1 * y0 + (m 2 / lam - m 0 * x0 - m 1 * y0))) = m 2
          field_simp [hlamne]; ring
      rw [← hmn, hU2_filter n]
      refine hU5 n ?_
      simpa only [n, Matrix.cons_val_zero, Matrix.cons_val_one] using hm
    have hC2_4 : ∀ m ∈ C2,
        (m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))) ∧
        (U2.filter (fun u => m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)).card = 4 := by
      intro m hm
      obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm1
      constructor
      · simpa only [τ2C, τ1C, Matrix.cons_val_zero, Matrix.cons_val_one] using (hC n hn).1
      · rw [hU2_filter n]
        exact (hC n hn).2
    have hmerid : η * (U2.card : ℝ) ≤ (C2.filter (fun n => n 2 = 0)).card := by
      have hsub :
          (C.filter (fun n => n 0 * u0 0 + n 1 * u0 1 + n 2 * (1 - u0 2) = 0)).image
            (τ2C ∘ τ1C) ⊆ C2.filter (fun m => m 2 = 0) := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hnC, hinc⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hnC), ?_⟩
        have hu01 : 1 - u0 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hUsph u0 hu0).2)
        simp only [Function.comp_apply, τ2C, τ1C, x0, y0,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [hu01]
        linear_combination lam * hinc
      have hle :
          (C.filter (fun n => n 0 * u0 0 + n 1 * u0 1 + n 2 * (1 - u0 2) = 0)).card ≤
          (C2.filter (fun m => m 2 = 0)).card := by
        calc _ = ((C.filter (fun n => n 0 * u0 0 + n 1 * u0 1 + n 2 * (1 - u0 2) = 0)).image
              (τ2C ∘ τ1C)).card :=
              (Finset.card_image_of_injective _ (hτ2C_inj.comp hτ1C_inj)).symm
          _ ≤ _ := Finset.card_le_card hsub
      rw [hU2_card]
      exact (hUdeg u0 hu0).trans (by exact_mod_cast hle)
    have hdirs := four_mul_C_le_dirs_mul_U hU2_sph (fun m hm => (hC2_4 m hm).2)
    have hlt := hN U2 C2 (by rw [hU2_card]; exact (le_max_left N 2).trans hU)
      hU2_sph hS2 hbal2_le hbal2_ge hU2_5 hC2_4 hmerid hdirs
    rwa [hC2_card, hU2_card] at hlt

end OMA.R_Erdos101_erdos_101_R10_H2_R3
