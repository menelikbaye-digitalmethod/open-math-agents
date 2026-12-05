import OMAReductions.R_Erdos101_erdos_101_R8

/-!
# Origin-Circle Pair-Packing Conservation, Concyclic Hinge Energy, and Dyadic Degree Bucketing

Reduces `OMA.R_Erdos101_erdos_101_R8.H2` (subquadratic bound for four-point circles through
the origin) without any coordinate change via pure extremal concyclic incidence inequalities,
completely independent of 4-partite rainbow color-coding (`R8.H2.R1`):

1. **Exact pair determination (`origin_circle_unique_of_pair`)**: Any two distinct nonzero
   points `q1 ≠ q2` determine at most one circle through the origin
   `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1`.
2. **Exact concyclic pair-packing conservation (`origin_circle_pair_packing`)**: Every
   four-point origin-circle accounts for `12` ordered distinct pairs in `Sstar.offDiag`,
   and distinct origin-circles have disjoint pair sets, yielding
   `12 * |U| ≤ |Sstar| * (|Sstar| - 1)`.
3. **Exact concyclic star degree cap (`origin_circle_star_cap`)**: Every point `q ∈ Sstar`
   lies on at most `(|Sstar| - 1) / 3` four-point origin-circles (`3 * deg_U(q) ≤ |Sstar| - 1`).
4. **Exact incidence double-counting and Cauchy-Schwarz concyclic hinge energy
   (`origin_circle_sum_deg`, `origin_circle_hinge_energy`)**:
   `∑ q ∈ Sstar, deg_U(q) = 4 * |U|` and `16 * |U|^2 ≤ |Sstar| * ∑ q ∈ Sstar, deg_U(q)^2`.

This splits `OMA.R_Erdos101_erdos_101_R8.H2` into:
- `H1`: Dyadic point-degree bucketing on any dense four-point origin-circle family `U`.
- `H2`: Extremal sparsity for four-point origin-circle families obeying exact pair-packing
  conservation, Cauchy-Schwarz concyclic hinge energy, and a dyadic near-regular degree
  bucket `W ⊆ Sstar`.
-/

namespace OMA.R_Erdos101_erdos_101_R8_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Dyadic point-degree bucketing on dense four-point origin-circle families: any dense
family `U` of exact four-point circles through the origin (`ε * |Sstar|^2 < |U|`) admits a
dyadic degree scale `D` and a subset `W ⊆ Sstar` with `c * |Sstar| ≤ |W|`,
`c * |Sstar| ≤ D`, `3 * D ≤ |Sstar|`, `c * |Sstar|^2 ≤ |W| * D`, and
`deg_U(q) ∈ [D, 2 * D)` for all `q ∈ W`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ Sstar U : Finset ℝ², N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar →
      (∀ u ∈ U, u ≠ 0 ∧
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
      ε * (Sstar.card : ℝ) ^ 2 < (U.card : ℝ) →
      ∃ W : Finset ℝ², ∃ D : ℕ,
        W ⊆ Sstar ∧ c * (Sstar.card : ℝ) ≤ (W.card : ℝ) ∧
        c * (Sstar.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ Sstar.card ∧
        c * (Sstar.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ q ∈ W,
          D ≤ (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ∧
          (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card < 2 * D

/-- Extremal sparsity for four-point origin-circle systems equipped with pair-packing
conservation `12 * |U| ≤ |Sstar| * (|Sstar| - 1)`, Cauchy-Schwarz concyclic hinge energy
`16 * |U|^2 ≤ |Sstar| * ∑ deg_U(q)^2`, and a dyadic near-regular degree bucket `W ⊆ Sstar`. -/
def H2 : Prop :=
  ∀ ε c : ℝ, 0 < ε → 0 < c → ∃ N : ℕ,
    ∀ Sstar U W : Finset ℝ², ∀ D : ℕ,
      N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar →
      (∀ u : ℝ², u ≠ 0 →
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
      (∀ u ∈ U, u ≠ 0 ∧
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
      12 * U.card ≤ Sstar.card * (Sstar.card - 1) →
      16 * U.card ^ 2 ≤ Sstar.card *
        ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ^ 2 →
      W ⊆ Sstar → c * (Sstar.card : ℝ) ≤ (W.card : ℝ) →
      c * (Sstar.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ Sstar.card →
      c * (Sstar.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ q ∈ W,
        D ≤ (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ∧
        (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card < 2 * D) →
      (U.card : ℝ) ≤ ε * (Sstar.card : ℝ) ^ 2

/-- No two distinct nonzero points on an origin-passing circle are collinear with the origin. -/
lemma origin_circle_nonradial {q1 q2 u : ℝ²} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0) (hne : q1 ≠ q2)
    (h1 : q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1)
    (h2 : q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1) :
    q1 0 * q2 1 - q1 1 * q2 0 ≠ 0 := by
  intro hdet
  have hsq1 : 0 < q1 0 ^ 2 + q1 1 ^ 2 := by
    by_contra hle
    have hx : q1 0 = 0 := by nlinarith [sq_nonneg (q1 0), sq_nonneg (q1 1)]
    have hy : q1 1 = 0 := by nlinarith [sq_nonneg (q1 0), sq_nonneg (q1 1)]
    exact hq1 (by ext i; fin_cases i <;> simp [hx, hy])
  have hsq2 : 0 < q2 0 ^ 2 + q2 1 ^ 2 := by
    by_contra hle
    have hx : q2 0 = 0 := by nlinarith [sq_nonneg (q2 0), sq_nonneg (q2 1)]
    have hy : q2 1 = 0 := by nlinarith [sq_nonneg (q2 0), sq_nonneg (q2 1)]
    exact hq2 (by ext i; fin_cases i <;> simp [hx, hy])
  let t : ℝ := (q1 0 * q2 0 + q1 1 * q2 1) / (q1 0 ^ 2 + q1 1 ^ 2)
  have ht0 : q2 0 = t * q1 0 := by
    dsimp only [t]
    field_simp [ne_of_gt hsq1]
    linear_combination -q1 1 * hdet
  have ht1 : q2 1 = t * q1 1 := by
    dsimp only [t]
    field_simp [ne_of_gt hsq1]
    linear_combination q1 0 * hdet
  have hq2_eq : q2 0 ^ 2 + q2 1 ^ 2 = t ^ 2 * (q1 0 ^ 2 + q1 1 ^ 2) := by
    rw [ht0, ht1]; ring
  have hlin : u 0 * q2 0 + u 1 * q2 1 = t * (q1 0 ^ 2 + q1 1 ^ 2) := by
    rw [ht0, ht1]; linear_combination -t * h1
  have ht_quad : t * (t - 1) * (q1 0 ^ 2 + q1 1 ^ 2) = 0 := by linarith
  have ht01 : t = 0 ∨ t = 1 := by
    rcases mul_eq_zero.mp ht_quad with hmul | hzero
    · rcases mul_eq_zero.mp hmul with ht0' | ht1'
      · exact Or.inl ht0'
      · exact Or.inr (sub_eq_zero.mp ht1')
    · linarith
  rcases ht01 with ht0' | ht1'
  · rw [ht0', zero_mul] at ht0 ht1
    exact hq2 (by ext i; fin_cases i <;> simp [ht0, ht1])
  · rw [ht1', one_mul] at ht0 ht1
    exact hne (by ext i; fin_cases i <;> simp [ht0, ht1])

/-- Any two distinct nonzero points determine at most one circle through the origin. -/
theorem origin_circle_unique_of_pair {q1 q2 u v : ℝ²} (hq1 : q1 ≠ 0) (hq2 : q2 ≠ 0)
    (hne : q1 ≠ q2)
    (hu1 : q1 0 ^ 2 + q1 1 ^ 2 = u 0 * q1 0 + u 1 * q1 1)
    (hu2 : q2 0 ^ 2 + q2 1 ^ 2 = u 0 * q2 0 + u 1 * q2 1)
    (hv1 : q1 0 ^ 2 + q1 1 ^ 2 = v 0 * q1 0 + v 1 * q1 1)
    (hv2 : q2 0 ^ 2 + q2 1 ^ 2 = v 0 * q2 0 + v 1 * q2 1) : u = v := by
  have hdet := origin_circle_nonradial hq1 hq2 hne hu1 hu2
  have hd1 : (u 0 - v 0) * q1 0 + (u 1 - v 1) * q1 1 = 0 := by linarith
  have hd2 : (u 0 - v 0) * q2 0 + (u 1 - v 1) * q2 1 = 0 := by linarith
  have hx : (u 0 - v 0) * (q1 0 * q2 1 - q1 1 * q2 0) = 0 := by
    linear_combination q2 1 * hd1 - q1 1 * hd2
  have hy : (u 1 - v 1) * (q1 0 * q2 1 - q1 1 * q2 0) = 0 := by
    linear_combination -q2 0 * hd1 + q1 0 * hd2
  have hu0 : u 0 = v 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hdet)
  have hu1' : u 1 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hdet)
  ext i; fin_cases i <;> simp [hu0, hu1']

/-- Exact concyclic pair-packing conservation: `12 * |U| ≤ |Sstar| * (|Sstar| - 1)`. -/
theorem origin_circle_pair_packing {Sstar U : Finset ℝ²} (h0 : (0 : ℝ²) ∉ Sstar)
    (hU4 : ∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) :
    12 * U.card ≤ Sstar.card * (Sstar.card - 1) := by
  let pairs : ℝ² → Finset (ℝ² × ℝ²) :=
    fun u => (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).offDiag
  have hdisj : (U : Set ℝ²).PairwiseDisjoint pairs := by
    intro u1 _ u2 _ hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    have hpS := (Finset.mem_filter.mp hp1).1
    have hqS := (Finset.mem_filter.mp hq1).1
    exact hne (origin_circle_unique_of_pair (fun h => h0 (h ▸ hpS)) (fun h => h0 (h ▸ hqS)) hpq
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hcard : ∀ u ∈ U, (pairs u).card = 12 := by
    intro u hu
    dsimp only [pairs]
    rw [Finset.offDiag_card, (hU4 u hu).2]
  have hsub : U.biUnion pairs ⊆ Sstar.offDiag := by
    intro pq hpq
    obtain ⟨u, _, hpqu⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqu
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * U.card = ∑ u ∈ U, (pairs u).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (U.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Sstar.offDiag.card := Finset.card_le_card hsub
    _ = Sstar.card * Sstar.card - Sstar.card := Finset.offDiag_card (s := Sstar)
    _ = Sstar.card * (Sstar.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Exact concyclic star degree cap: `3 * deg_U(q) ≤ |Sstar| - 1`. -/
theorem origin_circle_star_cap {Sstar U : Finset ℝ²} (h0 : (0 : ℝ²) ∉ Sstar)
    (hU4 : ∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4)
    {q : ℝ²} (hq : q ∈ Sstar) :
    3 * (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ Sstar.card - 1 := by
  let stars : ℝ² → Finset ℝ² :=
    fun u => (Sstar.filter (fun r => r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1)).erase q
  have hdisj : ((U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)) : Set ℝ²).PairwiseDisjoint stars := by
    intro u1 hu1 u2 hu2 hne
    apply Finset.disjoint_left.mpr
    intro r hr1 hr2
    obtain ⟨hrq, hr1f⟩ := Finset.mem_erase.mp hr1
    obtain ⟨_, hr2f⟩ := Finset.mem_erase.mp hr2
    exact hne (origin_circle_unique_of_pair (fun h => h0 (h ▸ hq))
      (fun h => h0 (h ▸ (Finset.mem_filter.mp hr1f).1)) hrq.symm
      (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hr1f).2
      (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hr2f).2)
  have hcard : ∀ u ∈ U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1),
      (stars u).card = 3 := by
    intro u hu
    dsimp only [stars]
    have hqmem : q ∈ Sstar.filter (fun r => r 0 ^ 2 + r 1 ^ 2 = u 0 * r 0 + u 1 * r 1) :=
      Finset.mem_filter.mpr ⟨hq, (Finset.mem_filter.mp hu).2⟩
    rw [Finset.card_erase_of_mem hqmem, (hU4 u (Finset.mem_filter.mp hu).1).2]
  have hsub : (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).biUnion stars ⊆ Sstar.erase q := by
    intro r hr
    obtain ⟨u, _, hru⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hrq, hrf⟩ := Finset.mem_erase.mp hru
    exact Finset.mem_erase.mpr ⟨hrq, (Finset.mem_filter.mp hrf).1⟩
  calc
    3 * (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card
        = ∑ u ∈ U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1), (stars u).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ((U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).biUnion stars).card :=
          (Finset.card_biUnion hdisj).symm
    _ ≤ (Sstar.erase q).card := Finset.card_le_card hsub
    _ = Sstar.card - 1 := Finset.card_erase_of_mem hq

/-- Exact concyclic incidence double-counting: `∑ q ∈ Sstar, deg_U(q) = 4 * |U|`. -/
theorem origin_circle_sum_deg {Sstar U : Finset ℝ²}
    (hU4 : ∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) :
    ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4 * U.card := by
  calc
    ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card
        = ∑ q ∈ Sstar, ∑ u ∈ U, if q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
    _ = ∑ u ∈ U, ∑ q ∈ Sstar, if q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ u ∈ U, (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
    _ = ∑ _u ∈ U, 4 := Finset.sum_congr rfl fun u hu => (hU4 u hu).2
    _ = 4 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cauchy-Schwarz concyclic hinge second-moment inequality:
`16 * |U|^2 ≤ |Sstar| * ∑ q ∈ Sstar, deg_U(q)^2`. -/
theorem origin_circle_hinge_energy {Sstar U : Finset ℝ²}
    (hU4 : ∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) :
    16 * U.card ^ 2 ≤ Sstar.card *
      ∑ q ∈ Sstar, (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ^ 2 := by
  let f : ℝ² → ℕ :=
    fun q => (U.filter (fun u => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card
  change 16 * U.card ^ 2 ≤ Sstar.card * ∑ q ∈ Sstar, f q ^ 2
  have hcs :
      (∑ q ∈ Sstar, (f q : ℝ) * (1 : ℝ)) ^ 2 ≤
        (∑ q ∈ Sstar, (f q : ℝ) ^ 2) * (∑ _q ∈ Sstar, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Sstar (fun q => (f q : ℝ)) (fun _ => (1 : ℝ))
  have hsum : (∑ q ∈ Sstar, (f q : ℝ)) = 4 * (U.card : ℝ) := by
    exact_mod_cast origin_circle_sum_deg hU4
  have h1 : (∑ q ∈ Sstar, (f q : ℝ) * (1 : ℝ)) = 4 * (U.card : ℝ) := by
    simpa only [mul_one] using hsum
  have h2 : (∑ _q ∈ Sstar, (1 : ℝ) ^ 2) = (Sstar.card : ℝ) := by simp
  rw [h1, h2] at hcs
  have hreal : (16 : ℝ) * (U.card : ℝ) ^ 2 ≤
      (Sstar.card : ℝ) * ∑ q ∈ Sstar, (f q : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hreal

/-- Main reduction: dyadic degree bucketing (`H1`) and concyclic pair-packing/energy dyadic
sparsity (`H2`) imply `OMA.R_Erdos101_erdos_101_R8.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R8.H2 := by
  intro h1 h2 ε hε
  obtain ⟨c, hc, N1, hbuck⟩ := h1 ε hε
  obtain ⟨N2, hsparse⟩ := h2 ε c hε hc
  refine ⟨max N1 N2, fun Sstar U hN h0 hle4 hU4 => ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨W, D, hWS, hWcard, hDge, hDle, hWD, hWdeg⟩ :=
    hbuck Sstar U ((le_max_left N1 N2).trans hN) h0 hU4 hgt
  have hle := hsparse Sstar U W D ((le_max_right N1 N2).trans hN) h0 hle4 hU4
    (origin_circle_pair_packing h0 hU4) (origin_circle_hinge_energy hU4)
    hWS hWcard hDge hDle hWD hWdeg
  linarith

end OMA.R_Erdos101_erdos_101_R8_H2_R2
