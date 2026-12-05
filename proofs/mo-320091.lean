import OMAStatements.S_mo_320091
import Mathlib

/-
Proof that the fraction of 2-deficient tables on `n` elements tends to `1 - e^(-7/2)`.

Step 1 (the counting formula of the question). A table `T` is not 2-deficient exactly when, for
all `i < j`, the four entries `T i i`, `T j j`, `T i j`, `T j i` take at least three values
(`nondef_iff`). For given diagonal entries `a = T i i`, `b = T j j` the number of admissible pairs
`(T i j, T j i)` is `(n-1)(n-2)` if `a = b` and `n^2 - 4` otherwise (`wcount_same`,
`wcount_diff`). A table is its diagonal `d` together with one pair of entries for each `i < j`,
so the number of tables that are not 2-deficient is the sum over all diagonals `d` of the product
over `i < j` of these weights (`card_fiber`, `card_nondef`): this is the formula `S` of the
question. Dividing each weight by `n^2 - 4` gives, for `n ≥ 3`,
`S = (n^2 - 4)^(n choose 2) * F n x n` with `x = 3 / (n + 2)`, where
`F n x k = ∑ over d : Fin k → Fin n of (1 - x)^(number of pairs i < j with d i = d j)`
(`nondef_real`).

Step 2 (a recursion in the number `k` of coordinates). Prepending a value `v` to a `k`-tuple `d`
multiplies its weight by `∏ j, (1 - x * [v = d j])` (`W_cons`). For numbers `e j` in `[0, 1]`,
`1 - x ∑ e j ≤ ∏ (1 - x e j) ≤ 1 - x ∑ e j + x^2 ∑_{i<j} e i e j` (`bonf`). Summing over `v` gives
`n - x k ≤ ∑ v, ∏ j, (1 - x [v = d j]) ≤ n - x k + x^2 c`, with `c` the number of colliding pairs
of `d` (`S_bounds`), and `(1 - x)^c * x^2 * c ≤ x` (`err_bound`). Hence
`(n - x k) F k ≤ F (k+1) ≤ (n - x k) F k + x n^k` (`F_bounds`), and by induction
`P ≤ F n x n ≤ P + x n^n` with `P = ∏_{j<n} (n - x j)` (`F_sandwich`).

Step 3 (limits). So the fraction of tables that are not 2-deficient lies between `A * B` and
`A * (B + x)` with `A = (1 - 4/n^2)^(n choose 2)` and `B = ∏_{j<n} (1 - x j / n)`
(`ratio_bounds`). From `exp (-t/(1-u)) ≤ 1 - t ≤ exp (-t)` for `0 ≤ t ≤ u < 1`, both `A` and `B`
are squeezed between exponentials (`A_bounds`, `B_bounds`) that tend to `e^(-2)` and `e^(-3/2)`,
and `x → 0`. Therefore the fraction of tables that are not 2-deficient tends to `e^(-7/2)`
(`tendsto_nondef`), and the fraction of 2-deficient tables, which is one minus it
(`compl_ratio`), tends to `1 - e^(-7/2)`.
-/

open Finset

namespace MO320091

open OMA.S_mo_320091

variable {n : ℕ}


/-- the four products of a pair take at least three values -/
abbrev Good (a b u v : Fin n) : Prop := 2 < ({a, b, u, v} : Finset (Fin n)).card

lemma image_pair (T : Table n) (i j : Fin n) :
    Finset.image (fun p : Fin n × Fin n => T p.1 p.2) (({i, j} : Finset (Fin n)) ×ˢ {i, j})
      = {T i i, T j j, T i j, T j i} := by
  ext y
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha | ha, hb | hb⟩, rfl⟩ <;> simp [ha, hb]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨i, i, by simp, rfl⟩
    · exact ⟨j, j, by simp, rfl⟩
    · exact ⟨i, j, by simp, rfl⟩
    · exact ⟨j, i, by simp, rfl⟩

lemma nondef_iff (T : Table n) :
    ¬ Deficient 2 T ↔ ∀ i j : Fin n, i < j → Good (T i i) (T j j) (T i j) (T j i) := by
  constructor
  · intro h i j hij
    by_contra hc
    apply h
    refine ⟨{i, j}, Finset.card_pair hij.ne, ?_⟩
    rw [image_pair]
    exact not_lt.mp hc
  · rintro h ⟨s, hs, hcard⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
    rw [image_pair] at hcard
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact absurd (h i j hlt) (not_lt.mpr hcard)
    · have h' := h j i hlt
      have e : ({T j j, T i i, T j i, T i j} : Finset (Fin n)) = {T i i, T j j, T i j, T j i} := by
        ext y
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [Good, e] at h'
      exact absurd h' (not_lt.mpr hcard)

lemma good_same (a u v : Fin n) : Good a a u v ↔ (u ≠ a ∧ v ≠ a ∧ u ≠ v) := by
  unfold Good
  by_cases h1 : u = a <;> by_cases h2 : v = a <;> by_cases h3 : u = v <;>
    simp_all [eq_comm]

lemma good_diff (a b u v : Fin n) (hab : a ≠ b) :
    Good a b u v ↔ ¬ ((u = a ∨ u = b) ∧ (v = a ∨ v = b)) := by
  unfold Good
  by_cases h1 : u = a <;> by_cases h2 : v = a <;> by_cases h3 : u = b <;> by_cases h4 : v = b <;>
    by_cases h5 : u = v <;> simp_all [Finset.card_insert_eq_ite, eq_comm]

/-- number of admissible pairs of off-diagonal entries, given the two diagonal entries -/
def wcount (a b : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => Good a b p.1 p.2).card

lemma wcount_same (a : Fin n) : wcount a a = (n - 1) * (n - 2) := by
  have h : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => Good a a p.1 p.2)
      = ((Finset.univ : Finset (Fin n)).erase a).offDiag := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_same, Finset.mem_offDiag,
      Finset.mem_erase, and_true]
  rw [wcount, h, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  have h2 : n - 2 = n - 1 - 1 := by omega
  rw [h2, Nat.mul_sub_one (n - 1) (n - 1)]

lemma wcount_diff (a b : Fin n) (hab : a ≠ b) : wcount a b = n * n - 4 := by
  have h : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => Good a b p.1 p.2)
      = ((({a, b} : Finset (Fin n)) ×ˢ ({a, b} : Finset (Fin n))))ᶜ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_diff a b u v hab,
      Finset.mem_compl, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  rw [wcount, h, Finset.card_compl, Finset.card_product, Finset.card_pair hab, Fintype.card_prod,
    Fintype.card_fin]

lemma card_fiber (d : Fin n → Fin n) :
    (((Finset.univ : Finset (Table n)).filter fun T =>
        ∀ i j : Fin n, i < j → Good (T i i) (T j j) (T i j) (T j i)).filter
          fun T => (fun i => T i i) = d).card
      = ∏ i : Fin n, ∏ j : Fin n, if i < j then wcount (d i) (d j) else 1 := by
  classical
  have h1 : (((Finset.univ : Finset (Table n)).filter fun T =>
        ∀ i j : Fin n, i < j → Good (T i i) (T j j) (T i j) (T j i)).filter
          fun T => (fun i => T i i) = d).card
      = (Fintype.piFinset (fun p : {p : Fin n × Fin n // p.1 < p.2} =>
          (Finset.univ : Finset (Fin n × Fin n)).filter
            fun q => Good (d p.1.1) (d p.1.2) q.1 q.2)).card := by
    refine Finset.card_nbij' (fun T p => (T p.1.1 p.1.2, T p.1.2 p.1.1))
      (fun g a b => if h : a < b then (g ⟨(a, b), h⟩).1
        else if h' : b < a then (g ⟨(b, a), h'⟩).2 else d a) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      obtain ⟨hgood, rfl⟩ := hT
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rintro ⟨⟨a, b⟩, hab⟩
      exact hgood a b hab
    · intro g hg
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ,
        true_and] at hg
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i j hij => ?_, ?_⟩
      · have := hg ⟨(i, j), hij⟩
        simpa [hij, not_lt_of_gt hij] using this
      · funext i
        simp
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      obtain ⟨-, rfl⟩ := hT
      funext a b
      by_cases h : a < b
      · simp [h]
      · by_cases h' : b < a
        · simp [h, h']
        · have hab : a = b := le_antisymm (not_lt.mp h') (not_lt.mp h)
          subst hab
          simp
    · intro g _
      funext ⟨⟨a, b⟩, hab⟩
      simp [hab, not_lt_of_gt hab]
  rw [h1, Fintype.card_piFinset]
  change ∏ p : {p : Fin n × Fin n // p.1 < p.2}, wcount (d p.1.1) (d p.1.2) = _
  rw [← Finset.prod_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
    (fun p => wcount (d p.1) (d p.2))]
  rw [Finset.prod_filter, Fintype.prod_prod_type]

lemma card_nondef :
    Nat.card {T : Table n // ¬ Deficient 2 T}
      = ∑ d : Fin n → Fin n, ∏ i : Fin n, ∏ j : Fin n, if i < j then wcount (d i) (d j) else 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : (Finset.univ.filter fun T : Table n => ¬ Deficient 2 T)
      = Finset.univ.filter fun T : Table n =>
        ∀ i j : Fin n, i < j → Good (T i i) (T j j) (T i j) (T j i) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact nondef_iff T
  rw [h, Finset.card_eq_sum_card_fiberwise (f := fun T : Table n => fun i => T i i)
    (t := Finset.univ) (by intro x _; simp)]
  exact Finset.sum_congr rfl fun d _ => card_fiber d



/-- weight of a tuple `d`: product over pairs `i < j` of `1 - x` if `d i = d j`, else `1`. -/
noncomputable def W (x : ℝ) {k : ℕ} (d : Fin k → Fin n) : ℝ :=
  ∏ i : Fin k, ∏ j : Fin k, if i < j then (if d i = d j then 1 - x else 1) else 1

/-- number of colliding pairs -/
def coll {k : ℕ} (d : Fin k → Fin n) : ℕ :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then (if d i = d j then 1 else 0) else 0

lemma W_eq_pow (x : ℝ) {k : ℕ} (d : Fin k → Fin n) : W x d = (1 - x) ^ coll d := by
  unfold W coll
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma W_cons (x : ℝ) {k : ℕ} (v : Fin n) (d : Fin k → Fin n) :
    W x (Fin.cons v d : Fin (k + 1) → Fin n)
      = (∏ j : Fin k, if v = d j then 1 - x else 1) * W x d := by
  unfold W
  simp [Fin.prod_univ_succ, Fin.succ_lt_succ_iff]

lemma bonf {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ (k : ℕ) (e : Fin k → ℝ), (∀ j, 0 ≤ e j ∧ e j ≤ 1) →
      (0 ≤ ∏ j, (1 - x * e j)) ∧
      (0 ≤ ∑ j, e j) ∧
      (0 ≤ ∑ i, ∑ j, (if i < j then e i * e j else 0)) ∧
      (1 - x * ∑ j, e j ≤ ∏ j, (1 - x * e j)) ∧
      (∏ j, (1 - x * e j)
        ≤ 1 - x * ∑ j, e j + x ^ 2 * ∑ i, ∑ j, (if i < j then e i * e j else 0)) := by
  intro k
  induction k with
  | zero => intro e _; simp
  | succ k ih =>
    intro e he
    obtain ⟨h0, hs, hq, h1, h2⟩ := ih (fun j => e j.succ) (fun j => he j.succ)
    have ha0 := (he 0).1
    have ha1 := (he 0).2
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.succ_pos, Fin.not_lt_zero,
      Fin.succ_lt_succ_iff, if_true, if_false, zero_add, ← Finset.mul_sum]
    set p := ∏ j : Fin k, (1 - x * e j.succ) with hp
    set s := ∑ j : Fin k, e j.succ with hs'
    set q := ∑ i : Fin k, ∑ j : Fin k, (if i < j then e i.succ * e j.succ else 0) with hq'
    set a := e 0 with ha
    have hxa : 0 ≤ 1 - x * a := by nlinarith
    have hxa' : 0 ≤ x * a := mul_nonneg hx0 ha0
    refine ⟨mul_nonneg hxa h0, by positivity, by positivity, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left h1 hxa
      nlinarith [mul_nonneg (mul_nonneg hx0 hx0) (mul_nonneg ha0 hs)]
    · have := mul_le_mul_of_nonneg_left h2 hxa
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hx0 hx0) (mul_nonneg hx0 ha0)) hq]

/-- sum of the weights of all `k`-tuples -/
noncomputable def F (n : ℕ) (x : ℝ) (k : ℕ) : ℝ := ∑ d : Fin k → Fin n, W x d

lemma F_succ (x : ℝ) (k : ℕ) :
    F n x (k + 1) = ∑ d : Fin k → Fin n,
      W x d * ∑ v : Fin n, ∏ j : Fin k, (if v = d j then 1 - x else 1) := by
  unfold F
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  change W x (Fin.cons v d : Fin (k + 1) → Fin n) = _
  rw [W_cons]
  ring

lemma S_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (d : Fin k → Fin n) :
    (n : ℝ) - x * k ≤ ∑ v : Fin n, ∏ j : Fin k, (if v = d j then 1 - x else 1) ∧
    ∑ v : Fin n, ∏ j : Fin k, (if v = d j then 1 - x else 1)
      ≤ (n : ℝ) - x * k + x ^ 2 * coll d := by
  have key : ∀ v : Fin n, (∏ j : Fin k, (if v = d j then 1 - x else 1))
      = ∏ j : Fin k, (1 - x * (if v = d j then (1 : ℝ) else 0)) := by
    intro v
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hb := fun v : Fin n => bonf hx0 hx1 k (fun j => if v = d j then (1 : ℝ) else 0)
    (fun j => by split_ifs <;> norm_num)
  have hsum1 : ∑ v : Fin n, ∑ j : Fin k, (if v = d j then (1 : ℝ) else 0) = k := by
    rw [Finset.sum_comm]; simp
  have hsum2 : ∑ v : Fin n, ∑ i : Fin k, ∑ j : Fin k,
      (if i < j then (if v = d i then (1 : ℝ) else 0) * (if v = d j then (1 : ℝ) else 0) else 0)
      = coll d := by
    rw [Finset.sum_comm]
    unfold coll
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : i < j
    · simp only [h1, if_true]
      by_cases h2 : d i = d j
      · simp [h2]
      · have h3 : ¬ d j = d i := fun h => h2 h.symm
        simp [h2, h3]
    · simp [h1]
  constructor
  · calc (n : ℝ) - x * k
        = ∑ v : Fin n, (1 - x * ∑ j : Fin k, (if v = d j then (1 : ℝ) else 0)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]; simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => by rw [key v]; exact (hb v).2.2.2.1
  · calc ∑ v : Fin n, ∏ j : Fin k, (if v = d j then 1 - x else 1)
        ≤ ∑ v : Fin n, (1 - x * ∑ j : Fin k, (if v = d j then (1 : ℝ) else 0)
            + x ^ 2 * ∑ i : Fin k, ∑ j : Fin k,
              (if i < j then (if v = d i then (1 : ℝ) else 0) * (if v = d j then (1 : ℝ) else 0)
                else 0)) :=
          Finset.sum_le_sum fun v _ => by rw [key v]; exact (hb v).2.2.2.2
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsum1, hsum2]
          simp

lemma err_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (a : ℕ) :
    (1 - x) ^ a * (x ^ 2 * a) ≤ x := by
  have h1 : 1 + (a : ℝ) * x ≤ (1 + x) ^ a := one_add_mul_le_pow (by linarith) a
  have h2 : 0 ≤ (1 - x) ^ a := pow_nonneg (by linarith) a
  have h3 : (1 - x) ^ a * (1 + x) ^ a ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · nlinarith
    · nlinarith
  have h4 : (1 - x) ^ a * ((a : ℝ) * x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have := mul_le_mul_of_nonneg_left h4 hx0
  nlinarith

lemma F_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    ((n : ℝ) - x * k) * F n x k ≤ F n x (k + 1) ∧
    F n x (k + 1) ≤ ((n : ℝ) - x * k) * F n x k + x * (n : ℝ) ^ k := by
  rw [F_succ]
  have hW : ∀ d : Fin k → Fin n, 0 ≤ W x d := fun d => by
    rw [W_eq_pow]; exact pow_nonneg (by linarith) _
  constructor
  · unfold F
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (S_bounds hx0 hx1 d).1 (hW d)
  · calc ∑ d : Fin k → Fin n, W x d * ∑ v : Fin n, ∏ j : Fin k, (if v = d j then 1 - x else 1)
        ≤ ∑ d : Fin k → Fin n, (((n : ℝ) - x * k) * W x d + x) :=
          Finset.sum_le_sum fun d _ => by
            have h1 := mul_le_mul_of_nonneg_left (S_bounds hx0 hx1 d).2 (hW d)
            have h2 := err_bound hx0 hx1 (coll d)
            rw [← W_eq_pow] at h2
            nlinarith
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [F, mul_comm]

/-- the comparison product -/
noncomputable def P (n : ℕ) (x : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((n : ℝ) - x * j)

lemma F_sandwich {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hn : 0 < n) : ∀ k, k ≤ n →
    P n x k ≤ F n x k ∧ F n x k ≤ P n x k + k * x * (n : ℝ) ^ k / n := by
  intro k
  induction k with
  | zero => intro _; simp [P, F, W]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := F_bounds (n := n) hx0 hx1 k
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hfac : 0 ≤ (n : ℝ) - x * k := by nlinarith
    have hfac' : (n : ℝ) - x * k ≤ n := by nlinarith
    have hP : P n x (k + 1) = P n x k * ((n : ℝ) - x * k) := by
      unfold P; rw [Finset.prod_range_succ]
    have hE : 0 ≤ (k : ℝ) * x * (n : ℝ) ^ k / n := by positivity
    rw [hP]
    constructor
    · calc P n x k * ((n : ℝ) - x * k) ≤ F n x k * ((n : ℝ) - x * k) :=
            mul_le_mul_of_nonneg_right h1 hfac
        _ = ((n : ℝ) - x * k) * F n x k := by ring
        _ ≤ _ := h3
    · have e1 : ((n : ℝ) - x * k) * F n x k
          ≤ ((n : ℝ) - x * k) * (P n x k + k * x * (n : ℝ) ^ k / n) :=
        mul_le_mul_of_nonneg_left h2 hfac
      have e2 : ((n : ℝ) - x * k) * (k * x * (n : ℝ) ^ k / n) ≤ n * (k * x * (n : ℝ) ^ k / n) :=
        mul_le_mul_of_nonneg_right hfac' hE
      have e3 : (n : ℝ) * (k * x * (n : ℝ) ^ k / n) = k * x * (n : ℝ) ^ k := by
        field_simp
      have e4 : ((k + 1 : ℕ) : ℝ) * x * (n : ℝ) ^ (k + 1) / n = (k + 1) * x * (n : ℝ) ^ k := by
        push_cast; field_simp; ring
      rw [e4]
      nlinarith

lemma wcount_real (hn : 3 ≤ n) (a b : Fin n) :
    (wcount a b : ℝ) = ((n : ℝ) ^ 2 - 4) * (if a = b then 1 - 3 / ((n : ℝ) + 2) else 1) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : a = b
  · subst h
    rw [wcount_same, if_pos rfl, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have h2 : (n : ℝ) + 2 ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  · rw [wcount_diff a b h, if_neg h, Nat.cast_sub (by nlinarith)]
    push_cast
    ring

lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  have := Nat.choose_succ_succ k 1
  simpa using this

lemma pairs_pow (β : ℝ) : ∀ k : ℕ,
    (∏ i : Fin k, ∏ j : Fin k, if i < j then β else 1) = β ^ (k.choose 2) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Fin.prod_univ_succ, Fin.succ_pos, Fin.not_lt_zero, Fin.succ_lt_succ_iff, if_true,
      if_false, one_mul]
    rw [ih, choose_two_succ, pow_add]
    simp

lemma nondef_real (hn : 3 ≤ n) :
    (Nat.card {T : Table n // ¬ Deficient 2 T} : ℝ)
      = ((n : ℝ) ^ 2 - 4) ^ (n.choose 2) * F n (3 / ((n : ℝ) + 2)) n := by
  rw [card_nondef]
  push_cast
  unfold F W
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← pairs_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h1 : i < j
  · simp only [h1, if_true]
    rw [wcount_real hn]
  · simp [h1]

lemma sq_eq_add_choose : ∀ m : ℕ, m * m = m + 2 * m.choose 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [choose_two_succ]
    calc (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      _ = m + 1 + 2 * (m + m.choose 2) := by rw [ih]; ring

lemma card_table : (Nat.card (Table n) : ℝ) = (n : ℝ) ^ n * ((n : ℝ) ^ 2) ^ (n.choose 2) := by
  have h : Nat.card (Table n) = n ^ (n * n) := by
    unfold Table
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]
  rw [h, sq_eq_add_choose n]
  push_cast
  rw [pow_add, pow_mul]

/-- the ratio of non-2-deficient tables lies between `A * B` and `A * (B + x)` -/
lemma ratio_bounds (hn : 3 ≤ n) :
    (1 - 4 / (n : ℝ) ^ 2) ^ (n.choose 2)
        * ∏ j ∈ Finset.range n, (1 - 3 / ((n : ℝ) + 2) * j / n)
      ≤ (Nat.card {T : Table n // ¬ Deficient 2 T} : ℝ) / (Nat.card (Table n) : ℝ) ∧
    (Nat.card {T : Table n // ¬ Deficient 2 T} : ℝ) / (Nat.card (Table n) : ℝ)
      ≤ (1 - 4 / (n : ℝ) ^ 2) ^ (n.choose 2)
        * (∏ j ∈ Finset.range n, (1 - 3 / ((n : ℝ) + 2) * j / n) + 3 / ((n : ℝ) + 2)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hx0 : (0 : ℝ) ≤ 3 / ((n : ℝ) + 2) := by positivity
  have hx1 : 3 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  obtain ⟨h1, h2⟩ := F_sandwich (n := n) hx0 hx1 (by omega) n le_rfl
  set x : ℝ := 3 / ((n : ℝ) + 2) with hx
  set B : ℝ := ∏ j ∈ Finset.range n, (1 - x * j / n) with hB
  have hP : P n x n = (n : ℝ) ^ n * B := by
    unfold P
    rw [hB, ← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    field_simp
  have he : (n : ℝ) * x * (n : ℝ) ^ n / n = x * (n : ℝ) ^ n := by
    field_simp
  rw [he] at h2
  have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hF1 : B ≤ F n x n / (n : ℝ) ^ n := by
    rw [le_div_iff₀ hnn]; linarith
  have hF2 : F n x n / (n : ℝ) ^ n ≤ B + x := by
    rw [div_le_iff₀ hnn]; linarith
  have hA : (1 - 4 / (n : ℝ) ^ 2) = ((n : ℝ) ^ 2 - 4) / (n : ℝ) ^ 2 := by
    field_simp
  have hA0 : (0 : ℝ) ≤ (1 - 4 / (n : ℝ) ^ 2) ^ (n.choose 2) := by
    apply pow_nonneg
    rw [hA]
    apply div_nonneg _ (by positivity)
    nlinarith
  have hratio : (Nat.card {T : Table n // ¬ Deficient 2 T} : ℝ) / (Nat.card (Table n) : ℝ)
      = (1 - 4 / (n : ℝ) ^ 2) ^ (n.choose 2) * (F n x n / (n : ℝ) ^ n) := by
    rw [nondef_real hn, card_table, hA, div_pow, ← hx]
    field_simp
  rw [hratio]
  exact ⟨mul_le_mul_of_nonneg_left hF1 hA0, mul_le_mul_of_nonneg_left hF2 hA0⟩

lemma one_sub_ge_exp {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < 1) :
    Real.exp (-(t / (1 - u))) ≤ 1 - t := by
  have h1u : 0 < 1 - u := by linarith
  have hs : 0 ≤ t / (1 - u) := div_nonneg ht h1u.le
  have h1 : 1 + t / (1 - u) ≤ Real.exp (t / (1 - u)) := by
    linarith [Real.add_one_le_exp (t / (1 - u))]
  have h2 : t ≤ t / (1 - u) * (1 - t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1u]
    nlinarith
  have h3 : 0 < 1 + t / (1 - u) := by linarith
  rw [Real.exp_neg]
  calc (Real.exp (t / (1 - u)))⁻¹ ≤ (1 + t / (1 - u))⁻¹ := inv_anti₀ h3 h1
    _ ≤ 1 - t := by
        rw [inv_le_iff_one_le_mul₀ h3]
        nlinarith

lemma prod_sandwich {ι : Type*} (s : Finset ι) (t : ι → ℝ) (u : ℝ) (hu : u < 1)
    (ht : ∀ j ∈ s, 0 ≤ t j ∧ t j ≤ u) :
    Real.exp (-((∑ j ∈ s, t j) / (1 - u))) ≤ ∏ j ∈ s, (1 - t j) ∧
    ∏ j ∈ s, (1 - t j) ≤ Real.exp (-(∑ j ∈ s, t j)) := by
  constructor
  · rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le)
      (fun j hj => one_sub_ge_exp (ht j hj).1 (ht j hj).2 hu)
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod (fun j hj => by linarith [(ht j hj).2])
      (fun j hj => by linarith [Real.add_one_le_exp (-(t j))])

lemma A_bounds (hn : 3 ≤ n) :
    Real.exp (-((2 - 2 / (n : ℝ)) / (1 - 4 / (n : ℝ) ^ 2))) ≤ (1 - 4 / (n : ℝ) ^ 2) ^ (n.choose 2) ∧
    (1 - 4 / (n : ℝ) ^ 2) ^ (n.choose 2) ≤ Real.exp (-(2 - 2 / (n : ℝ))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 4 / (n : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have h := prod_sandwich (Finset.range (n.choose 2)) (fun _ => 4 / (n : ℝ) ^ 2)
    (4 / (n : ℝ) ^ 2) hu (fun j _ => ⟨by positivity, le_rfl⟩)
  simp only [Finset.sum_const, Finset.prod_const, Finset.card_range, nsmul_eq_mul] at h
  have e : (n.choose 2 : ℝ) * (4 / (n : ℝ) ^ 2) = 2 - 2 / (n : ℝ) := by
    rw [Nat.cast_choose_two]
    field_simp
    ring
  rw [e] at h
  exact h

lemma sum_range_cast : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j : ℝ) = m * (m - 1) / 2 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma B_bounds (hn : 3 ≤ n) :
    Real.exp (-((3 / 2 - (9 / 2) / ((n : ℝ) + 2)) / (1 - 3 / ((n : ℝ) + 2))))
      ≤ ∏ j ∈ Finset.range n, (1 - 3 / ((n : ℝ) + 2) * j / n) ∧
    ∏ j ∈ Finset.range n, (1 - 3 / ((n : ℝ) + 2) * j / n)
      ≤ Real.exp (-(3 / 2 - (9 / 2) / ((n : ℝ) + 2))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : 3 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have ht : ∀ j ∈ Finset.range n, 0 ≤ 3 / ((n : ℝ) + 2) * j / n ∧
      3 / ((n : ℝ) + 2) * j / n ≤ 3 / ((n : ℝ) + 2) := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; exact hj')
  have h := prod_sandwich (Finset.range n) (fun j => 3 / ((n : ℝ) + 2) * j / n)
    (3 / ((n : ℝ) + 2)) hx1 ht
  have e : ∑ j ∈ Finset.range n, 3 / ((n : ℝ) + 2) * j / n = 3 / 2 - (9 / 2) / ((n : ℝ) + 2) := by
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_range_cast]
    field_simp
    ring
  rw [e] at h
  exact h

open Filter in
lemma tendsto_aux (c : ℝ) : Tendsto (fun n : ℕ => c / ((n : ℝ) + 2)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

open Filter in
lemma tendsto_u : Tendsto (fun n : ℕ => 4 / (n : ℝ) ^ 2) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

open Filter in
lemma tendsto_lower : Tendsto (fun n : ℕ =>
    Real.exp (-((2 - 2 / (n : ℝ)) / (1 - 4 / (n : ℝ) ^ 2)))
      * Real.exp (-((3 / 2 - (9 / 2) / ((n : ℝ) + 2)) / (1 - 3 / ((n : ℝ) + 2)))))
    atTop (nhds (Real.exp (-(7 / 2)))) := by
  have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  have ha : Tendsto (fun n : ℕ => -((2 - 2 / (n : ℝ)) / (1 - 4 / (n : ℝ) ^ 2))) atTop
      (nhds (-((2 - 0) / (1 - 0)))) :=
    ((tendsto_const_nhds.sub h2).div (tendsto_const_nhds.sub tendsto_u) (by norm_num)).neg
  have hb : Tendsto (fun n : ℕ => -((3 / 2 - (9 / 2) / ((n : ℝ) + 2)) / (1 - 3 / ((n : ℝ) + 2))))
      atTop (nhds (-((3 / 2 - 0) / (1 - 0)))) :=
    ((tendsto_const_nhds.sub (tendsto_aux (9 / 2))).div
      (tendsto_const_nhds.sub (tendsto_aux 3)) (by norm_num)).neg
  have h := ((Real.continuous_exp.tendsto _).comp ha).mul ((Real.continuous_exp.tendsto _).comp hb)
  have e : Real.exp (-((2 - 0) / (1 - 0))) * Real.exp (-((3 / 2 - 0) / (1 - 0)))
      = Real.exp (-(7 / 2)) := by
    rw [← Real.exp_add]; norm_num
  rw [e] at h
  exact h

open Filter in
lemma tendsto_upper : Tendsto (fun n : ℕ =>
    Real.exp (-(2 - 2 / (n : ℝ)))
      * (Real.exp (-(3 / 2 - (9 / 2) / ((n : ℝ) + 2))) + 3 / ((n : ℝ) + 2)))
    atTop (nhds (Real.exp (-(7 / 2)))) := by
  have h2 : Tendsto (fun n : ℕ => 2 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  have ha : Tendsto (fun n : ℕ => -(2 - 2 / (n : ℝ))) atTop (nhds (-(2 - 0))) :=
    (tendsto_const_nhds.sub h2).neg
  have hb : Tendsto (fun n : ℕ => -(3 / 2 - (9 / 2) / ((n : ℝ) + 2))) atTop
      (nhds (-(3 / 2 - 0))) :=
    (tendsto_const_nhds.sub (tendsto_aux (9 / 2))).neg
  have h := ((Real.continuous_exp.tendsto _).comp ha).mul
    (((Real.continuous_exp.tendsto _).comp hb).add (tendsto_aux 3))
  have e : Real.exp (-(2 - 0)) * (Real.exp (-(3 / 2 - 0)) + 0) = Real.exp (-(7 / 2)) := by
    rw [add_zero, ← Real.exp_add]; norm_num
  rw [e] at h
  exact h

open Filter in
lemma tendsto_nondef : Tendsto (fun n : ℕ =>
    (Nat.card {T : Table n // ¬ Deficient 2 T} : ℝ) / (Nat.card (Table n) : ℝ))
    atTop (nhds (Real.exp (-(7 / 2)))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_lower tendsto_upper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    obtain ⟨hA1, hA2⟩ := A_bounds hn
    obtain ⟨hB1, hB2⟩ := B_bounds hn
    exact (mul_le_mul hA1 hB1 (Real.exp_pos _).le ((Real.exp_pos _).le.trans hA1)).trans
      (ratio_bounds hn).1
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    obtain ⟨hA1, hA2⟩ := A_bounds hn
    obtain ⟨hB1, hB2⟩ := B_bounds hn
    have hx0 : (0 : ℝ) ≤ 3 / ((n : ℝ) + 2) := by positivity
    refine (ratio_bounds hn).2.trans (mul_le_mul hA2 (by linarith) ?_ (Real.exp_pos _).le)
    have := (Real.exp_pos (-((3 / 2 - (9 / 2) / ((n : ℝ) + 2)) / (1 - 3 / ((n : ℝ) + 2))))).le
    linarith

lemma compl_ratio (hn : 3 ≤ n) :
    (Nat.card {T : Table n // Deficient 2 T} : ℝ) / (Nat.card (Table n) : ℝ)
      = 1 - (Nat.card {T : Table n // ¬ Deficient 2 T} : ℝ) / (Nat.card (Table n) : ℝ) := by
  classical
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (Nat.card (Table n) : ℝ) := by
    rw [card_table]; positivity
  have hsum : Nat.card {T : Table n // Deficient 2 T} + Nat.card {T : Table n // ¬ Deficient 2 T}
      = Nat.card (Table n) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl]
    have := Fintype.card_subtype_le (fun T : Table n => Deficient 2 T)
    omega
  have hsum' : (Nat.card {T : Table n // Deficient 2 T} : ℝ)
      + (Nat.card {T : Table n // ¬ Deficient 2 T} : ℝ) = (Nat.card (Table n) : ℝ) := by
    exact_mod_cast hsum
  field_simp
  linarith

end MO320091

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_320091.main := by
  have h : Tendsto (fun n : ℕ =>
      1 - (Nat.card {T : OMA.S_mo_320091.Table n // ¬ OMA.S_mo_320091.Deficient 2 T} : ℝ)
        / (Nat.card (OMA.S_mo_320091.Table n) : ℝ))
      atTop (nhds (1 - Real.exp (-(7 / 2)))) :=
    tendsto_const_nhds.sub MO320091.tendsto_nondef
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  exact (MO320091.compl_ratio hn).symm
