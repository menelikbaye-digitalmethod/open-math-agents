import OMAStatements.S_mo_366285
import Mathlib

-- Disproof on Fin 3 with the Renyi divergence of order 2, D q p = log (sum_x q x ^ 2 / p x).
-- It agrees with Jeffrey's rule: on the constraint set sum q^2/p = sum J^2/p + sum (q - J)^2/p for
-- the Jeffrey posterior J. It is not an f-divergence: a two-point update scaled by 1/2 and by 1/4
-- gives log (9/8) and log (17/16), while any f-divergence would give values in ratio 2 : 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_366285
open OMA.S_mo_366285
open Finset

/-- The chi-square divergence of `q` from `p`. -/
noncomputable def chi2 {n : ℕ} (q p : Fin n → ℝ) : ℝ := ∑ x, (q x - p x) ^ 2 / p x

lemma chi2_nonneg {n : ℕ} (q p : Fin n → ℝ) (hp : ∀ x, 0 < p x) : 0 ≤ chi2 q p :=
  Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hp x).le

lemma cell_pos {n m : ℕ} (cell : Fin n → Fin m) (hs : Function.Surjective cell)
    (p : Fin n → ℝ) (hp : ∀ x, 0 < p x) (i : Fin m) :
    0 < ∑ y ∈ univ.filter (fun y => cell y = i), p y := by
  obtain ⟨x, hx⟩ := hs i
  exact Finset.sum_pos (fun y _ => hp y) ⟨x, by simp [hx]⟩

lemma jeffrey_div {n m : ℕ} (cell : Fin n → Fin m) (p : Fin n → ℝ) (k : Fin m → ℝ)
    (x : Fin n) : jeffrey cell p k x =
      p x * (k (cell x) / ∑ y ∈ univ.filter (fun y => cell y = cell x), p y) := by
  unfold jeffrey
  ring

lemma sum_cell {n m : ℕ} (cell : Fin n → Fin m) (g : Fin m → ℝ) (r : Fin n → ℝ) :
    ∑ x, g (cell x) * r x = ∑ i, g i * ∑ x ∈ univ.filter (fun x => cell x = i), r x := by
  rw [← Finset.sum_fiberwise univ cell (fun x => g (cell x) * r x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

lemma jeffrey_cell_sum {n m : ℕ} (cell : Fin n → Fin m) (hs : Function.Surjective cell)
    (p : Fin n → ℝ) (k : Fin m → ℝ) (hp : ∀ x, 0 < p x) (i : Fin m) :
    ∑ x ∈ univ.filter (fun x => cell x = i), jeffrey cell p k x = k i := by
  have hP := cell_pos cell hs p hp i
  have h : ∀ x ∈ univ.filter (fun x => cell x = i), jeffrey cell p k x =
      p x * (k i / ∑ y ∈ univ.filter (fun y => cell y = i), p y) := by
    intro x hx
    rw [jeffrey_div cell p k x, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul]
  field_simp

/-- Pythagorean identity: on the constraint set, the chi-square divergence splits. -/
lemma chi2_eq {n m : ℕ} (cell : Fin n → Fin m) (hs : Function.Surjective cell)
    (p : Fin n → ℝ) (k : Fin m → ℝ) (hp : ∀ x, 0 < p x) (q : Fin n → ℝ)
    (hq : ∀ i, ∑ x ∈ univ.filter (fun x => cell x = i), q x = k i) :
    chi2 q p = chi2 (jeffrey cell p k) p + ∑ x, (q x - jeffrey cell p k x) ^ 2 / p x := by
  set c : Fin m → ℝ := fun i => k i / ∑ y ∈ univ.filter (fun y => cell y = i), p y with hc
  have hJ : ∀ x, jeffrey cell p k x = p x * c (cell x) := fun x => jeffrey_div cell p k x
  have key : ∑ x, (c (cell x) - 1) * (q x - jeffrey cell p k x) = 0 := by
    rw [sum_cell cell (fun i => c i - 1) (fun x => q x - jeffrey cell p k x)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_sub_distrib, hq i, jeffrey_cell_sum cell hs p k hp i, sub_self, mul_zero]
  have hterm : ∀ x, (q x - p x) ^ 2 / p x = (jeffrey cell p k x - p x) ^ 2 / p x +
      (q x - jeffrey cell p k x) ^ 2 / p x +
        2 * ((c (cell x) - 1) * (q x - jeffrey cell p k x)) := by
    intro x
    have hpx := (hp x).ne'
    rw [hJ x]
    field_simp
    ring
  unfold chi2
  rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, key]
  ring

/-- The Renyi divergence of order 2. -/
noncomputable def renyi2 {n : ℕ} (q p : Fin n → ℝ) : ℝ := Real.log (∑ x, q x ^ 2 / p x)

lemma sumsq_eq {n : ℕ} (q p : Fin n → ℝ) (hp : ∀ x, 0 < p x) (hq1 : ∑ x, q x = 1)
    (hp1 : ∑ x, p x = 1) : ∑ x, q x ^ 2 / p x = chi2 q p + 1 := by
  have h : ∀ x, (q x - p x) ^ 2 / p x = q x ^ 2 / p x - 2 * q x + p x := by
    intro x
    have hpx := (hp x).ne'
    field_simp
    ring
  unfold chi2
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hq1, hp1]
  ring

lemma sum_jeffrey {n m : ℕ} (cell : Fin n → Fin m) (hs : Function.Surjective cell)
    (p : Fin n → ℝ) (k : Fin m → ℝ) (hp : ∀ x, 0 < p x) (hk : IsProb k) :
    ∑ x, jeffrey cell p k x = 1 := by
  rw [← Finset.sum_fiberwise univ cell (jeffrey cell p k)]
  rw [Finset.sum_congr rfl (fun i _ => jeffrey_cell_sum cell hs p k hp i)]
  exact hk.2

lemma agrees (n : ℕ) : AgreesWithJeffrey n renyi2 := by
  intro m cell hs p k hpP hp hkP q hqP hq
  have h := chi2_eq cell hs p k hp q hq
  have hR : 0 ≤ ∑ x, (q x - jeffrey cell p k x) ^ 2 / p x :=
    Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hp x).le
  have h0 := chi2_nonneg (jeffrey cell p k) p hp
  have hJ := sumsq_eq (jeffrey cell p k) p hp (sum_jeffrey cell hs p k hp hkP) hpP.2
  have hQ := sumsq_eq q p hp hqP.2 hpP.2
  have hJpos : 0 < ∑ x, jeffrey cell p k x ^ 2 / p x := by rw [hJ]; linarith
  have hle : ∑ x, jeffrey cell p k x ^ 2 / p x ≤ ∑ x, q x ^ 2 / p x := by
    rw [hJ, hQ, h]; linarith
  refine ⟨Real.log_le_log hJpos hle, ?_⟩
  intro heq
  have h2 : ∑ x, q x ^ 2 / p x = ∑ x, jeffrey cell p k x ^ 2 / p x :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (lt_of_lt_of_le hJpos hle)) (Set.mem_Ioi.mpr hJpos) heq
  have hR0 : ∑ x, (q x - jeffrey cell p k x) ^ 2 / p x = 0 := by
    rw [hJ, hQ, h] at h2
    linarith
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => div_nonneg (sq_nonneg _) (hp y).le)).mp hR0 x (Finset.mem_univ x)
  rw [div_eq_zero_iff] at hx
  rcases hx with hx | hx
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hx
    linarith
  · exact absurd hx (hp x).ne'

lemma not_fdiv : ¬ IsFDivergence 3 renyi2 := by
  rintro ⟨f, -, hf1, hrep⟩
  have hp1 : IsProb (![1/4, 1/4, 1/2] : Fin 3 → ℝ) :=
    ⟨fun x => by fin_cases x <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have hq1 : IsProb (![1/8, 3/8, 1/2] : Fin 3 → ℝ) :=
    ⟨fun x => by fin_cases x <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have hp2 : IsProb (![1/8, 1/8, 3/4] : Fin 3 → ℝ) :=
    ⟨fun x => by fin_cases x <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have hq2 : IsProb (![1/16, 3/16, 3/4] : Fin 3 → ℝ) :=
    ⟨fun x => by fin_cases x <;> norm_num, by simp [Fin.sum_univ_three]; norm_num⟩
  have e1 := hrep _ _ hp1 (fun x => by fin_cases x <;> norm_num) hq1
    (fun x => by fin_cases x <;> norm_num)
  have e2 := hrep _ _ hp2 (fun x => by fin_cases x <;> norm_num) hq2
    (fun x => by fin_cases x <;> norm_num)
  simp only [renyi2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e1 e2
  norm_num [hf1] at e1 e2
  have h3 : Real.log (9 / 8) = Real.log ((17 / 16) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h4 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 9 / 8))
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < (17 / 16) ^ 2)) h3
  norm_num at h4

theorem solution : ¬ (∀ (n : ℕ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
    (∀ p q, IsProb p → (∀ x, 0 < p x) → IsProb q → 0 ≤ D q p) →
    (∀ p, IsProb p → (∀ x, 0 < p x) → D p p = 0) →
    AgreesWithJeffrey n D → IsFDivergence n D) := by
  intro h
  refine not_fdiv (h 3 renyi2 ?_ ?_ (agrees 3))
  · intro p q hpP hp hqP
    unfold renyi2
    rw [sumsq_eq q p hp hqP.2 hpP.2]
    exact Real.log_nonneg (by linarith [chi2_nonneg q p hp])
  · intro p hpP hp
    unfold renyi2
    rw [sumsq_eq p p hp hpP.2 hpP.2]
    simp [chi2]

end OMA.P_mo_366285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366285.main) := OMA.P_mo_366285.solution
