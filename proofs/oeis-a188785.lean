import OMAStatements.S_oeis_a188785
import Mathlib

open OMA.S_oeis_a188785 PowerSeries

def OMA.a188785_d0 (d : ℕ) : ℕ := if d = 0 then 1 else 0

def OMA.a188785_d1 (d : ℕ) : ℕ := if d = 1 then 1 else 0

theorem OMA.a188785_i0 (a b : ℕ) :
    OMA.a188785_d0 (a + b) = OMA.a188785_d0 a * OMA.a188785_d0 b := by
  unfold OMA.a188785_d0
  split_ifs <;> omega

theorem OMA.a188785_i1 (a b : ℕ) :
    OMA.a188785_d1 (a + b) =
      OMA.a188785_d1 a * OMA.a188785_d0 b + OMA.a188785_d0 a * OMA.a188785_d1 b := by
  unfold OMA.a188785_d0 OMA.a188785_d1
  split_ifs <;> omega

/-- Distance of two coordinates. -/
def OMA.a188785_D {n : ℕ} (x y : Fin n) : ℕ := ((x : ℤ) - y).natAbs

theorem OMA.a188785_C0 (n : ℕ) :
    ∑ x : Fin n, ∑ y : Fin n, OMA.a188785_d0 (OMA.a188785_D x y) = n := by
  have h : ∀ x : Fin n, ∑ y : Fin n, OMA.a188785_d0 (OMA.a188785_D x y) = 1 := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp [OMA.a188785_d0, OMA.a188785_D]
    · intro y _ hy
      unfold OMA.a188785_d0 OMA.a188785_D
      rw [if_neg]
      intro h
      apply hy
      apply Fin.ext
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl (fun x _ => h x)]
  simp

/-- Pairs at distance one, counted over `range`. -/
def OMA.a188785_c1 (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, OMA.a188785_d1 (((i : ℤ) - j).natAbs)

theorem OMA.a188785_edge (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), OMA.a188785_d1 (((i : ℤ) - ((k + 1 : ℕ) : ℤ)).natAbs) = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_eq_zero]
  · unfold OMA.a188785_d1
    rw [if_pos]
    push_cast
    omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold OMA.a188785_d1
    rw [if_neg]
    push_cast
    omega

theorem OMA.a188785_edge' (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), OMA.a188785_d1 ((((k + 1 : ℕ) : ℤ) - (j : ℤ)).natAbs) = 1 := by
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) (OMA.a188785_edge k)
  congr 1
  omega

theorem OMA.a188785_c1v (k : ℕ) : OMA.a188785_c1 (k + 1) = 2 * k := by
  induction k with
  | zero => simp [OMA.a188785_c1, OMA.a188785_d1]
  | succ k ih =>
    have e : OMA.a188785_c1 (k + 1 + 1) = OMA.a188785_c1 (k + 1)
        + ∑ i ∈ Finset.range (k + 1), OMA.a188785_d1 (((i : ℤ) - ((k + 1 : ℕ) : ℤ)).natAbs)
        + ∑ j ∈ Finset.range (k + 1), OMA.a188785_d1 ((((k + 1 : ℕ) : ℤ) - (j : ℤ)).natAbs)
        + OMA.a188785_d1 ((((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)).natAbs) := by
      unfold OMA.a188785_c1
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ (fun j => OMA.a188785_d1 (((_ : ℤ) - (j : ℤ)).natAbs)) (k + 1),
        Finset.sum_add_distrib]
      ring
    rw [e, ih, OMA.a188785_edge, OMA.a188785_edge']
    simp [OMA.a188785_d1]
    ring

theorem OMA.a188785_C1 (n : ℕ) :
    ∑ x : Fin n, ∑ y : Fin n, OMA.a188785_d1 (OMA.a188785_D x y) = OMA.a188785_c1 n := by
  unfold OMA.a188785_c1 OMA.a188785_D
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, OMA.a188785_d1 (((i : ℤ) - j).natAbs)) n]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Fin.sum_univ_eq_sum_range (fun j => OMA.a188785_d1 (((x : ℕ) : ℤ) - (j : ℤ)).natAbs) n]

/-- Walks are ordered pairs of adjacent cells. -/
noncomputable def OMA.a188785_eqv (n : ℕ) :
    {w : Fin 2 → Fin n × Fin n × Fin n × Fin n // IsWalk w} ≃
      {pq : (Fin n × Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n × Fin n) // Adj pq.1 pq.2} where
  toFun w := ⟨(w.1 0, w.1 1), w.2.2⟩
  invFun pq := ⟨![pq.1.1, pq.1.2], by
    have hne : pq.1.1 ≠ pq.1.2 := by
      intro h
      have h2 := pq.2
      rw [h] at h2
      simp [Adj] at h2
    refine ⟨?_, pq.2⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv pq := rfl

set_option maxHeartbeats 4000000 in
theorem OMA.a188785_cnt (n : ℕ) : a n = 4 * (OMA.a188785_c1 n * n ^ 3) := by
  classical
  unfold a
  rw [Fintype.card_congr (OMA.a188785_eqv n), Fintype.card_subtype, Finset.card_filter]
  have h : ∀ pq : (Fin n × Fin n × Fin n × Fin n) × (Fin n × Fin n × Fin n × Fin n),
      (if Adj pq.1 pq.2 then 1 else 0) =
        OMA.a188785_d1 (OMA.a188785_D pq.1.1 pq.2.1 + OMA.a188785_D pq.1.2.1 pq.2.2.1
          + OMA.a188785_D pq.1.2.2.1 pq.2.2.2.1 + OMA.a188785_D pq.1.2.2.2 pq.2.2.2.2) := by
    intro pq
    unfold OMA.a188785_d1
    exact if_congr Iff.rfl rfl rfl
  rw [Finset.sum_congr rfl (fun pq _ => h pq)]
  simp only [Fintype.sum_prod_type, OMA.a188785_i1, OMA.a188785_i0, add_mul,
    Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hc := OMA.a188785_C0 n
  have hd := OMA.a188785_C1 n
  rw [hc, hd]
  ring

theorem OMA.a188785_cf (n : ℕ) : (a n : ℤ) = 8 * (n : ℤ) ^ 4 - 8 * (n : ℤ) ^ 3 := by
  rw [OMA.a188785_cnt]
  cases n with
  | zero => simp
  | succ k =>
    rw [OMA.a188785_c1v]
    push_cast
    ring

theorem OMA.a188785_rec (m : ℕ) : (a (m + 5) : ℤ) =
    5 * a (m + 4) - 10 * a (m + 3) + 10 * a (m + 2) - 5 * a (m + 1) + a m := by
  simp only [OMA.a188785_cf]
  push_cast
  ring

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188785.main := by
  have v : ∀ n : ℕ, (a n : ℚ) = 8 * (n : ℚ) ^ 4 - 8 * (n : ℚ) ^ 3 := by
    intro n
    have h := OMA.a188785_cf n
    exact_mod_cast h
  have v1 : (a 1 : ℚ) = 0 := by rw [v]; norm_num
  have v2 : (a 2 : ℚ) = 64 := by rw [v]; norm_num
  have v3 : (a 3 : ℚ) = 432 := by rw [v]; norm_num
  have v4 : (a 4 : ℚ) = 1536 := by rw [v]; norm_num
  have v5 : (a 5 : ℚ) = 4000 := by rw [v]; norm_num
  refine ⟨?_, ?_⟩
  · have h5 : (5 : ℚ⟦X⟧) = C (5 : ℚ) := (map_ofNat C 5).symm
    have h10 : (10 : ℚ⟦X⟧) = C (10 : ℚ) := (map_ofNat C 10).symm
    have h64 : (64 : ℚ⟦X⟧) = C (64 : ℚ) := (map_ofNat C 64).symm
    have h112 : (112 : ℚ⟦X⟧) = C (112 : ℚ) := (map_ofNat C 112).symm
    have h16 : (16 : ℚ⟦X⟧) = C (16 : ℚ) := (map_ofNat C 16).symm
    have e1 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 5 =
        PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
          - (5 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 1)
          + (10 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 2)
          - (10 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 3)
          + (5 : ℚ⟦X⟧) * (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 4)
          - PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * X ^ 5 := by ring
    have e2 : (16 * X ^ 2 * (4 + 7 * X + X ^ 2) : ℚ⟦X⟧) =
        (64 : ℚ⟦X⟧) * (1 * X ^ 2) + (112 : ℚ⟦X⟧) * (1 * X ^ 3) + (16 : ℚ⟦X⟧) * (1 * X ^ 4) := by ring
    rw [e1, e2, h5, h10, h64, h112, h16]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk]
    match n with
    | 0 => simp
    | 1 => simp [v1]
    | 2 => simp [v1, v2]
    | 3 => simp [v1, v2, v3]; norm_num
    | 4 => simp [v1, v2, v3, v4]; norm_num
    | 5 => simp [v1, v2, v3, v4, v5]; norm_num
    | (m + 6) =>
      have s1 : m + 6 - 1 = m + 5 := by omega
      have s2 : m + 6 - 2 = m + 4 := by omega
      have s3 : m + 6 - 3 = m + 3 := by omega
      have s4 : m + 6 - 4 = m + 2 := by omega
      have s5 : m + 6 - 5 = m + 1 := by omega
      have c1 : (1 : ℕ) ≤ m + 6 := by omega
      have c2 : (2 : ℕ) ≤ m + 6 := by omega
      have c3 : (3 : ℕ) ≤ m + 6 := by omega
      have c4 : (4 : ℕ) ≤ m + 6 := by omega
      have c5 : (5 : ℕ) ≤ m + 6 := by omega
      have z0 : ¬ (m + 6 = 0) := by omega
      have z1 : ¬ (m + 5 = 0) := by omega
      have z2 : ¬ (m + 4 = 0) := by omega
      have z3 : ¬ (m + 3 = 0) := by omega
      have z4 : ¬ (m + 2 = 0) := by omega
      have z5 : ¬ (m + 1 = 0) := by omega
      simp only [s1, s2, s3, s4, s5, c1, c2, c3, c4, c5, z0, z1, z2, z3, z4, z5, if_true, if_false, v]
      push_cast
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h := OMA.a188785_rec m
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
      show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    exact h
