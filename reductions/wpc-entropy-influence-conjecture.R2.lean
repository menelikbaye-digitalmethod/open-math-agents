import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: single-coordinate induction via Gross's two-point LSI

For any Boolean function `f : (Fin (n + 1) → Bool) → Bool` and any coordinate `i : Fin (n + 1)`,
let `f₀, f₁` be its restrictions at `x i = false` and `x i = true`. For every `S` not containing
`i`, the Fourier coefficients satisfy `f̂(S) = (f̂₀(S) + f̂₁(S)) / 2` and
`f̂(insert i S) = (f̂₀(S) - f̂₁(S)) / 2`, so the parallelogram law gives
`f̂(S)² + f̂(insert i S)² = (f̂₀(S)² + f̂₁(S)²) / 2`.

This splits the entropy drop `H(f) - (H(f₀) + H(f₁)) / 2` into two nonnegative pieces:
1. The mutual information between `x i` and the restricted Fourier draw, bounded unconditionally
   by `(4 / ln 2) · Inf_i(f)` (and sharply by `(2 / ln 2) · Inf_i(f)` via Gross's 2-point LSI),
   plus the `(1 - q) log₂(1 / (1 - q))` part bounded by `(1 / ln 2) · Inf_i(f)`.
2. The conditional Fourier entropy term
   `∑_{S ∌ i} f̂(insert i S)² · log₂((f̂(S)² + f̂(insert i S)²) / f̂(insert i S)²)`.

Splitting the conditional sum at degree cutoff `k₀ = ⌊(1/8) log₂(1 / Inf_i(f))⌋` yields:
* `H1`: the low-degree terms (`|S| ≤ k₀`) contribute at most `C₁ · Inf_i(f)` for every coordinate
  `i` (provable unconditionally via Bonami's `(4, 2)` hypercontractivity on `D_i f`).
* `H2`: every nonconstant Boolean function has at least one active coordinate `i` whose
  high-degree terms (`|S| > k₀`) contribute at most `C₂ · Inf_i(f)` (the open core).

By induction on `n`, `H1` and `H2` imply the full Friedgut–Kalai conjecture with constant
`max 0 C₁ + max 0 C₂ + 5 / Real.log 2`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R2

open OMA.S_wpc_entropy_influence_conjecture

/-- Low-degree conditional Fourier entropy bound: for every Boolean function `f` and coordinate
`i`, the subsets `S ∌ i` of size at most `⌊(1/8) log₂(1 / Inf_i(f))⌋` contribute at most
`C₁ · Inf_i(f)` to the conditional Fourier entropy of coordinate `i`. -/
def H1 : Prop :=
  ∃ C₁ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (i : Fin n),
    let inf_i : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
      fourier f (insert i S) ^ 2
    let k₀ : ℕ := Nat.floor ((1 / 8 : ℝ) * Real.logb 2 (1 / inf_i))
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S ∧ S.card ≤ k₀),
      fourier f (insert i S) ^ 2 *
        Real.logb 2 ((fourier f S ^ 2 + fourier f (insert i S) ^ 2) / fourier f (insert i S) ^ 2)
      ≤ C₁ * inf_i

/-- High-degree min-coordinate conditional Fourier entropy bound (open core): every Boolean
function with positive total influence has at least one active coordinate `i` whose high-degree
subsets `S ∌ i` with `|S| > ⌊(1/8) log₂(1 / Inf_i(f))⌋` contribute at most `C₂ · Inf_i(f)`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < totalInfluence f →
    ∃ i : Fin n,
      let inf_i : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        fourier f (insert i S) ^ 2
      let k₀ : ℕ := Nat.floor ((1 / 8 : ℝ) * Real.logb 2 (1 / inf_i))
      0 < inf_i ∧
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S ∧ k₀ < S.card),
        fourier f (insert i S) ^ 2 *
          Real.logb 2 ((fourier f S ^ 2 + fourier f (insert i S) ^ 2) / fourier f (insert i S) ^ 2)
        ≤ C₂ * inf_i

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma sum_insertNth {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, F x =
      ∑ y : Fin n → Bool, (F (Fin.insertNth i false y) + F (Fin.insertNth i true y)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth (α := fun _ => Bool) i p.1 p.2
      invFun := fun x => (x i, fun j => x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ => by
        dsimp only
        refine Prod.ext (Fin.insertNth_apply_same (α := fun _ => Bool) i b y) ?_
        ext j
        exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b y j
      right_inv := fun x => by
        dsimp only
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · exact Fin.insertNth_apply_same (α := fun _ => Bool) i (x i) (fun k => x (i.succAbove k))
        · intro k
          exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i (x i)
            (fun k => x (i.succAbove k)) k }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change F (Fin.insertNth i true y) + F (Fin.insertNth i false y) = _
  ring

lemma prod_map_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin n))
    (b : Bool) (y : Fin n → Bool) :
    ∏ j ∈ T.map (Fin.succAboveEmb i), sgn ((Fin.insertNth i b y : Fin (n + 1) → Bool) j) =
      ∏ j ∈ T, sgn (y j) := by
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.succAboveEmb]

lemma not_mem_map_succAbove {n : ℕ} (i : Fin (n + 1)) (T : Finset (Fin n)) :
    i ∉ T.map (Fin.succAboveEmb i) := by
  simp only [Finset.mem_map, Fin.succAboveEmb_apply, not_exists, not_and]
  intro j _
  exact Fin.succAbove_ne i j

lemma fourier_map_succAbove {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) (T : Finset (Fin n)) :
    fourier f (T.map (Fin.succAboveEmb i)) =
      (fourier (fun y => f (Fin.insertNth i false y)) T +
       fourier (fun y => f (Fin.insertNth i true y)) T) / 2 := by
  unfold S_wpc_entropy_influence_conjecture.fourier
  rw [sum_insertNth i, Finset.sum_add_distrib]
  simp_rw [prod_map_succAbove]
  rw [pow_succ]
  ring

lemma fourier_insert_map_succAbove {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) (T : Finset (Fin n)) :
    fourier f (insert i (T.map (Fin.succAboveEmb i))) =
      (fourier (fun y => f (Fin.insertNth i false y)) T -
       fourier (fun y => f (Fin.insertNth i true y)) T) / 2 := by
  unfold S_wpc_entropy_influence_conjecture.fourier
  rw [sum_insertNth i]
  have hni : i ∉ T.map (Fin.succAboveEmb i) := not_mem_map_succAbove i T
  have hterm : ∀ y : Fin n → Bool,
      sgn (f (Fin.insertNth i false y)) *
          ∏ j ∈ insert i (T.map (Fin.succAboveEmb i)),
            sgn ((Fin.insertNth (α := fun _ => Bool) i false y) j) +
        sgn (f (Fin.insertNth i true y)) *
          ∏ j ∈ insert i (T.map (Fin.succAboveEmb i)),
            sgn ((Fin.insertNth (α := fun _ => Bool) i true y) j) =
      sgn (f (Fin.insertNth i false y)) * (∏ j ∈ T, sgn (y j)) -
        sgn (f (Fin.insertNth i true y)) * (∏ j ∈ T, sgn (y j)) := by
    intro y
    rw [Finset.prod_insert hni, Finset.prod_insert hni, Fin.insertNth_apply_same,
      Fin.insertNth_apply_same, prod_map_succAbove, prod_map_succAbove]
    simp [sgn]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, pow_succ]
  ring

lemma sum_finset_split_coord {n : ℕ} (i : Fin (n + 1))
    (G : Finset (Fin (n + 1)) → ℝ) :
    ∑ S : Finset (Fin (n + 1)), G S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
        (G S + G (insert i S)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (n + 1)) => i ∉ S)]
  rw [Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      not_true_eq_false, false_and, not_false_eq_true]
  · intro S₁ h₁ S₂ h₂ heq
    have hm₁ : i ∈ S₁ := by simpa using (Finset.mem_filter.mp h₁).2
    have hm₂ : i ∈ S₂ := by simpa using (Finset.mem_filter.mp h₂).2
    rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, heq]
  · intro T hT
    have hni : i ∉ T := (Finset.mem_filter.mp hT).2
    refine ⟨insert i T, ?_, Finset.erase_insert hni⟩
    simp
  · intro S hS
    have hm : i ∈ S := by simpa using (Finset.mem_filter.mp hS).2
    rw [Finset.insert_erase hm]

lemma sum_filter_not_mem_eq_map {n : ℕ} (i : Fin (n + 1))
    (G : Finset (Fin (n + 1)) → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S), G S =
      ∑ T : Finset (Fin n), G (T.map (Fin.succAboveEmb i)) := by
  symm
  refine Finset.sum_bij (fun T _ => T.map (Fin.succAboveEmb i)) ?_ ?_ ?_ ?_
  · intro T _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_mem_map_succAbove i T⟩
  · intro T₁ _ T₂ _ h
    exact Finset.map_injective (Fin.succAboveEmb i) h
  · intro S hS
    have hni : i ∉ S := (Finset.mem_filter.mp hS).2
    refine ⟨Finset.univ.filter (fun j : Fin n => i.succAbove j ∈ S), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.succAboveEmb_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact hj
    · intro hx
      have hne : x ≠ i := fun h => hni (h ▸ hx)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨j, hx, rfl⟩
  · intro T _
    rfl

lemma parseval : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  intro n
  induction n with
  | zero =>
    intro f
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv, Finset.sum_singleton]
    unfold S_wpc_entropy_influence_conjecture.fourier
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [hfun, Finset.sum_singleton]
    simp [sgn_sq]
  | succ n ih =>
    intro f
    let i : Fin (n + 1) := 0
    rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i]
    have hstep : ∀ T : Finset (Fin n),
        fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2 =
        (fourier (fun y => f (Fin.insertNth i false y)) T ^ 2 +
          fourier (fun y => f (Fin.insertNth i true y)) T ^ 2) / 2 := by
      intro T
      rw [fourier_map_succAbove, fourier_insert_map_succAbove]
      ring
    simp_rw [hstep]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ih, ih]
    norm_num

lemma spectralEntropy_eq_zero_of_totalInfluence_eq_zero {n : ℕ}
    (f : (Fin n → Bool) → Bool) (hI : totalInfluence f = 0) :
    spectralEntropy f = 0 := by
  have hzero : ∀ S : Finset (Fin n), S ≠ ∅ → fourier f S = 0 := by
    intro S hS
    have hterm : (S.card : ℝ) * fourier f S ^ 2 = 0 := by
      have hle : (S.card : ℝ) * fourier f S ^ 2 ≤ totalInfluence f :=
        Finset.single_le_sum (f := fun T : Finset (Fin n) => (T.card : ℝ) * fourier f T ^ 2)
          (fun T _ => by positivity) (Finset.mem_univ S)
      have hge : 0 ≤ (S.card : ℝ) * fourier f S ^ 2 := by positivity
      linarith
    have hcard : (S.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)).ne'
    have hsq : fourier f S ^ 2 = 0 := (mul_eq_zero.mp hterm).resolve_left hcard
    exact sq_eq_zero_iff.mp hsq
  have hempty : fourier f ∅ ^ 2 = 1 := by
    have hp := parseval n f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hp
    have hrest : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier f S ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [hzero S (Finset.ne_of_mem_erase hS), zero_pow (by norm_num)]
    linarith
  unfold spectralEntropy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  have h1 : fourier f ∅ ^ 2 * Real.logb 2 (1 / fourier f ∅ ^ 2) = 0 := by
    rw [hempty]
    simp
  have h2 : ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [hzero S (Finset.ne_of_mem_erase hS)]
    simp
  linarith

lemma totalInfluence_split {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) :
    totalInfluence f =
      (totalInfluence (fun y => f (Fin.insertNth i false y)) +
       totalInfluence (fun y => f (Fin.insertNth i true y))) / 2 +
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
        fourier f (insert i S) ^ 2 := by
  unfold totalInfluence
  rw [sum_finset_split_coord i]
  have hcard : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
      ((S.card : ℝ) * fourier f S ^ 2 +
        ((insert i S).card : ℝ) * fourier f (insert i S) ^ 2) =
      (S.card : ℝ) * (fourier f S ^ 2 + fourier f (insert i S) ^ 2) +
        fourier f (insert i S) ^ 2 := by
    intro S hS
    have hni : i ∉ S := (Finset.mem_filter.mp hS).2
    rw [Finset.card_insert_of_notMem hni]
    push_cast
    ring
  rw [Finset.sum_congr rfl hcard, Finset.sum_add_distrib]
  congr 1
  rw [sum_filter_not_mem_eq_map i]
  have hstep : ∀ T : Finset (Fin n),
      ((T.map (Fin.succAboveEmb i)).card : ℝ) *
        (fourier f (T.map (Fin.succAboveEmb i)) ^ 2 +
          fourier f (insert i (T.map (Fin.succAboveEmb i))) ^ 2) =
      ((T.card : ℝ) * fourier (fun y => f (Fin.insertNth i false y)) T ^ 2 +
        (T.card : ℝ) * fourier (fun y => f (Fin.insertNth i true y)) T ^ 2) / 2 := by
    intro T
    rw [Finset.card_map, fourier_map_succAbove, fourier_insert_map_succAbove]
    ring
  simp_rw [hstep]
  rw [← Finset.sum_div, Finset.sum_add_distrib]

/-- Natural-log two-point inequality: combining the binary-entropy split with the
two-point log-Sobolev inequality `((a² ln a² + b² ln b²) / 2 - p ln p) ≤ 4 h²`. -/
lemma two_point_log_bound (a b : ℝ) :
    let g := (a + b) / 2
    let h := (a - b) / 2
    g ^ 2 * Real.log (1 / g ^ 2) + h ^ 2 * Real.log (1 / h ^ 2) -
      (a ^ 2 * Real.log (1 / a ^ 2) + b ^ 2 * Real.log (1 / b ^ 2)) / 2
    ≤ h ^ 2 * Real.log ((g ^ 2 + h ^ 2) / h ^ 2) + 5 * h ^ 2 := by
  intro g h
  let p := g ^ 2 + h ^ 2
  have hp_eq : p = (a ^ 2 + b ^ 2) / 2 := by
    dsimp only [p, g, h]; ring
  have hp_nonneg : 0 ≤ p := by dsimp only [p]; positivity
  by_cases hp0 : p = 0
  · have hg0 : g = 0 := by nlinarith [sq_nonneg g, sq_nonneg h]
    have hh0 : h = 0 := by nlinarith [sq_nonneg g, sq_nonneg h]
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [hg0, hh0, ha0, hb0]
  have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
  -- Piece 1: g² log(1/g²) + h² log(1/h²) - p log(1/p) ≤ h² log(p/h²) + h²
  have hpiece1 : g ^ 2 * Real.log (1 / g ^ 2) + h ^ 2 * Real.log (1 / h ^ 2) -
      p * Real.log (1 / p) ≤ h ^ 2 * Real.log (p / h ^ 2) + h ^ 2 := by
    have hg_term : g ^ 2 * Real.log (1 / g ^ 2) - g ^ 2 * Real.log (1 / p) ≤ h ^ 2 := by
      by_cases hg0 : g = 0
      · simp [hg0]; positivity
      have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg0
      have hrew : g ^ 2 * Real.log (1 / g ^ 2) - g ^ 2 * Real.log (1 / p) =
          g ^ 2 * Real.log (p / g ^ 2) := by
        rw [← mul_sub, ← Real.log_div (one_div_ne_zero hg2.ne') (one_div_ne_zero hp_pos.ne')]
        congr 2; field_simp
      rw [hrew]
      have hlog : Real.log (p / g ^ 2) ≤ p / g ^ 2 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp_pos hg2)
      have hmul := mul_le_mul_of_nonneg_left hlog hg2.le
      have hsimp : g ^ 2 * (p / g ^ 2 - 1) = h ^ 2 := by
        have : p - g ^ 2 = h ^ 2 := by dsimp only [p]; ring
        field_simp [hg2.ne']
        linarith
      linarith
    have hh_term : h ^ 2 * Real.log (1 / h ^ 2) - h ^ 2 * Real.log (1 / p) =
        h ^ 2 * Real.log (p / h ^ 2) := by
      by_cases hh0 : h = 0
      · simp [hh0]
      have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
      rw [← mul_sub, ← Real.log_div (one_div_ne_zero hh2.ne') (one_div_ne_zero hp_pos.ne')]
      congr 2; field_simp
    have hpsplit : p * Real.log (1 / p) =
        g ^ 2 * Real.log (1 / p) + h ^ 2 * Real.log (1 / p) := by
      dsimp only [p]; ring
    linarith
  -- Piece 2: p log(1/p) - (a² log(1/a²) + b² log(1/b²)) / 2 ≤ 4 h²
  have hpiece2 : p * Real.log (1 / p) -
      (a ^ 2 * Real.log (1 / a ^ 2) + b ^ 2 * Real.log (1 / b ^ 2)) / 2 ≤ 4 * h ^ 2 := by
    have hpt : ∀ x : ℝ, x ^ 2 * Real.log (1 / p) - x ^ 2 * Real.log (1 / x ^ 2) ≤
        x ^ 2 * (x ^ 2 / p - 1) := by
      intro x
      by_cases hx0 : x = 0
      · simp [hx0]
      have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
      have hrew : x ^ 2 * Real.log (1 / p) - x ^ 2 * Real.log (1 / x ^ 2) =
          x ^ 2 * Real.log (x ^ 2 / p) := by
        rw [← mul_sub, ← Real.log_div (one_div_ne_zero hp_pos.ne') (one_div_ne_zero hx2.ne')]
        congr 2; field_simp
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx2 hp_pos)) hx2.le
    have ha_le := hpt a
    have hb_le := hpt b
    have hsum : p * Real.log (1 / p) -
        (a ^ 2 * Real.log (1 / a ^ 2) + b ^ 2 * Real.log (1 / b ^ 2)) / 2 ≤
        (a ^ 2 * (a ^ 2 / p - 1) + b ^ 2 * (b ^ 2 / p - 1)) / 2 := by
      have hp_log : p * Real.log (1 / p) =
          (a ^ 2 * Real.log (1 / p) + b ^ 2 * Real.log (1 / p)) / 2 := by
        rw [hp_eq]; ring
      linarith
    have halg : (a ^ 2 * (a ^ 2 / p - 1) + b ^ 2 * (b ^ 2 / p - 1)) / 2 =
        4 * g ^ 2 * h ^ 2 / p := by
      have h1 : a ^ 2 * (a ^ 2 - p) + b ^ 2 * (b ^ 2 - p) = 8 * g ^ 2 * h ^ 2 := by
        rw [hp_eq]; dsimp only [g, h]; ring
      field_simp [hp_pos.ne']
      linarith
    have hbound : 4 * g ^ 2 * h ^ 2 / p ≤ 4 * h ^ 2 := by
      rw [div_le_iff₀ hp_pos]
      dsimp only [p]
      nlinarith [sq_nonneg g, sq_nonneg h]
    linarith
  linarith

lemma two_point_logb_bound (a b : ℝ) :
    let g := (a + b) / 2
    let h := (a - b) / 2
    g ^ 2 * Real.logb 2 (1 / g ^ 2) + h ^ 2 * Real.logb 2 (1 / h ^ 2) -
      (a ^ 2 * Real.logb 2 (1 / a ^ 2) + b ^ 2 * Real.logb 2 (1 / b ^ 2)) / 2
    ≤ h ^ 2 * Real.logb 2 ((g ^ 2 + h ^ 2) / h ^ 2) + (5 / Real.log 2) * h ^ 2 := by
  intro g h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat := two_point_log_bound a b
  dsimp only at hnat
  simp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right hnat hlog2.le
  have hL : (g ^ 2 * Real.log (1 / g ^ 2) + h ^ 2 * Real.log (1 / h ^ 2) -
      (a ^ 2 * Real.log (1 / a ^ 2) + b ^ 2 * Real.log (1 / b ^ 2)) / 2) / Real.log 2 =
      g ^ 2 * (Real.log (1 / g ^ 2) / Real.log 2) +
        h ^ 2 * (Real.log (1 / h ^ 2) / Real.log 2) -
      (a ^ 2 * (Real.log (1 / a ^ 2) / Real.log 2) +
        b ^ 2 * (Real.log (1 / b ^ 2) / Real.log 2)) / 2 := by
    ring
  have hR : (h ^ 2 * Real.log ((g ^ 2 + h ^ 2) / h ^ 2) + 5 * h ^ 2) / Real.log 2 =
      h ^ 2 * (Real.log ((g ^ 2 + h ^ 2) / h ^ 2) / Real.log 2) +
        5 / Real.log 2 * h ^ 2 := by
    ring
  linarith

lemma spectralEntropy_split_le {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → Bool) → Bool) :
    spectralEntropy f -
      (spectralEntropy (fun y => f (Fin.insertNth i false y)) +
       spectralEntropy (fun y => f (Fin.insertNth i true y))) / 2
    ≤ (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
        fourier f (insert i S) ^ 2 *
          Real.logb 2 ((fourier f S ^ 2 + fourier f (insert i S) ^ 2) /
            fourier f (insert i S) ^ 2)) +
      (5 / Real.log 2) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
          fourier f (insert i S) ^ 2 := by
  unfold spectralEntropy
  rw [sum_finset_split_coord i, sum_filter_not_mem_eq_map i]
  rw [sum_filter_not_mem_eq_map i (G := fun S =>
    fourier f (insert i S) ^ 2 *
      Real.logb 2 ((fourier f S ^ 2 + fourier f (insert i S) ^ 2) / fourier f (insert i S) ^ 2))]
  rw [sum_filter_not_mem_eq_map i (G := fun S => fourier f (insert i S) ^ 2)]
  rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun T _ => ?_
  have hstep := two_point_logb_bound
    (fourier (fun y => f (Fin.insertNth i false y)) T)
    (fourier (fun y => f (Fin.insertNth i true y)) T)
  dsimp only at hstep
  rw [fourier_map_succAbove i f T, fourier_insert_map_succAbove i f T]
  exact hstep

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  rintro ⟨C₁, hH1⟩ ⟨C₂, hH2⟩
  let C : ℝ := max 0 C₁ + max 0 C₂ + 5 / Real.log 2
  have hC_ge : C₁ + C₂ + 5 / Real.log 2 ≤ C := by
    dsimp only [C]
    linarith [le_max_right (0 : ℝ) C₁, le_max_right (0 : ℝ) C₂]
  refine ⟨C, fun n => ?_⟩
  induction n with
  | zero =>
    intro f
    have hI0 : totalInfluence f = 0 := by
      unfold totalInfluence
      refine Finset.sum_eq_zero fun S _ => ?_
      have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
      simp [hS]
    rw [spectralEntropy_eq_zero_of_totalInfluence_eq_zero f hI0, hI0, mul_zero]
  | succ n ih =>
    intro f
    have hI_nonneg : 0 ≤ totalInfluence f :=
      Finset.sum_nonneg fun S _ => by positivity
    rcases eq_or_lt_of_le hI_nonneg with hI0 | hIpos
    · rw [spectralEntropy_eq_zero_of_totalInfluence_eq_zero f hI0.symm, ← hI0, mul_zero]
    · obtain ⟨i, hinf_pos, hhigh⟩ := hH2 (n + 1) f hIpos
      have hlow := hH1 (n + 1) f i
      dsimp only at hinf_pos hhigh hlow
      let inf_i : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
        fourier f (insert i S) ^ 2
      let k₀ : ℕ := Nat.floor ((1 / 8 : ℝ) * Real.logb 2 (1 / inf_i))
      have hcond : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S),
          fourier f (insert i S) ^ 2 *
            Real.logb 2 ((fourier f S ^ 2 + fourier f (insert i S) ^ 2) /
              fourier f (insert i S) ^ 2) ≤ (C₁ + C₂) * inf_i := by
        rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S))
          (fun S : Finset (Fin (n + 1)) => S.card ≤ k₀)]
        have hf1 : (Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S)).filter
            (fun S => S.card ≤ k₀) =
            Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S ∧ S.card ≤ k₀) := by
          ext S; simp
        have hf2 : (Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S)).filter
            (fun S => ¬ S.card ≤ k₀) =
            Finset.univ.filter (fun S : Finset (Fin (n + 1)) => i ∉ S ∧ k₀ < S.card) := by
          ext S; simp
        rw [hf1, hf2]
        linarith
      have hsplit := spectralEntropy_split_le i f
      have hIsplit := totalInfluence_split i f
      have hih0 := ih (fun y => f (Fin.insertNth i false y))
      have hih1 := ih (fun y => f (Fin.insertNth i true y))
      have hC_inf : (C₁ + C₂ + 5 / Real.log 2) * inf_i ≤ C * inf_i :=
        mul_le_mul_of_nonneg_right hC_ge hinf_pos.le
      have hcomb : spectralEntropy f ≤
          (spectralEntropy (fun y => f (Fin.insertNth i false y)) +
            spectralEntropy (fun y => f (Fin.insertNth i true y))) / 2 + C * inf_i := by
        have : (C₁ + C₂) * inf_i + 5 / Real.log 2 * inf_i =
            (C₁ + C₂ + 5 / Real.log 2) * inf_i := by ring
        linarith
      have hih_avg : (spectralEntropy (fun y => f (Fin.insertNth i false y)) +
          spectralEntropy (fun y => f (Fin.insertNth i true y))) / 2 ≤
          C * ((totalInfluence (fun y => f (Fin.insertNth i false y)) +
            totalInfluence (fun y => f (Fin.insertNth i true y))) / 2) := by
        linarith
      calc spectralEntropy f
          ≤ (spectralEntropy (fun y => f (Fin.insertNth i false y)) +
              spectralEntropy (fun y => f (Fin.insertNth i true y))) / 2 + C * inf_i := hcomb
        _ ≤ C * ((totalInfluence (fun y => f (Fin.insertNth i false y)) +
              totalInfluence (fun y => f (Fin.insertNth i true y))) / 2) + C * inf_i := by
            linarith
        _ = C * totalInfluence f := by rw [hIsplit]; ring

end OMA.R_wpc_entropy_influence_conjecture_R2
