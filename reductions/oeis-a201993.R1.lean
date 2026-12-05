import OMAStatements.S_oeis_a201993

/-!
# Inverting Cantrell's bound and its initial packing range

The square-root threshold is equivalent to an explicit quadratic inequality,
including at zero. Thus its least solution is the natural ceiling of a quadratic.
The current Packomania tables realize the bound for every integer radius through
27. At radius 28 their best count is 675 and Cantrell's formula asks for 676.
-/

namespace OMA.R_oeis_a201993_R1

open OMA.S_oeis_a201993

private theorem density_bounds : (1:ℝ)/2 ≤ rho ∧ rho ≤ 90691/100000 := by
  have pos : 0 < Real.sqrt 3 := by positivity
  have eq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have low : (1.73205 : ℝ) ≤ Real.sqrt 3 := by nlinarith only [eq, pos]
  have high : Real.sqrt 3 ≤ 2 := by nlinarith only [eq, pos]
  dsimp [rho]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [Real.pi_gt_d2, high]
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [Real.pi_lt_d6, low]

private theorem closed_form (n : ℕ) (hn : 1 ≤ n) :
    a n = ⌈rho*(n:ℝ)*(n-2) + n/2 + 1⌉₊ := by
  have rp : 0 < rho := by linarith only [density_bounds.1]
  have bn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have dpos : 0 < 4*rho := by positivity
  have lhs : 0 < 4*rho*((n:ℝ)-1)+1 := by
    have := mul_nonneg dpos.le (sub_nonneg.mpr bn)
    linarith
  have member (k : ℕ) : (n:ℝ) ≤ 1 + (Real.sqrt ((4*rho-1)^2 + 16*rho*((k:ℝ)-1))-1)/(4*rho) ↔
      rho*(n:ℝ)*(n-2) + n/2 + 1 ≤ k := by
    have first : (n:ℝ) ≤ 1 + (Real.sqrt ((4*rho-1)^2 + 16*rho*((k:ℝ)-1))-1)/(4*rho) ↔
        4*rho*((n:ℝ)-1)+1 ≤ Real.sqrt ((4*rho-1)^2 + 16*rho*((k:ℝ)-1)) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ dpos]
      constructor <;> intro h <;> linarith only [h]
    rw [first, Real.le_sqrt' lhs, ← sub_nonneg]
    have ident : (4*rho-1)^2 + 16*rho*((k:ℝ)-1) - (4*rho*((n:ℝ)-1)+1)^2 =
        (16*rho)*((k:ℝ) - (rho*(n:ℝ)*(n-2)+n/2+1)) := by ring
    rw [ident, mul_nonneg_iff_of_pos_left (by positivity : 0 < 16*rho), sub_nonneg]
  apply le_antisymm
  · apply Nat.sInf_le
    exact (member _).mpr (Nat.le_ceil _)
  · let S : Set ℕ := {k | (n:ℝ) ≤ 1 + (Real.sqrt ((4*rho-1)^2 + 16*rho*((k:ℝ)-1))-1)/(4*rho)}
    have nonempty : S.Nonempty := ⟨_, (member _).mpr (Nat.le_ceil _)⟩
    exact Nat.ceil_le.mpr ((member (a n)).mp (show sInf S ∈ S from Nat.sInf_mem nonempty))

private theorem table_cap (n k : ℕ) (hn : 2 ≤ n)
    (arith : 90691*n*(n-2) + 50000*n + 100000 ≤ 100000*k) : a n ≤ k := by
  rw [closed_form _ (by omega), Nat.ceil_le]
  have bound : (90691:ℝ)*n*↑(n-2) + 50000*n + 100000 ≤ 100000*k := by exact_mod_cast arith
  rw [Nat.cast_sub hn] at bound
  norm_num only [Nat.cast_ofNat] at bound
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have cmp := mul_le_mul_of_nonneg_right density_bounds.2
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn'))
  nlinarith only [cmp,bound]

private theorem restrict_count {n k : ℕ} (limit : a n ≤ k)
    (h : ∃ c : Fin k → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧
      (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))) :
    ∃ c : Fin (a n) → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧
      (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  obtain ⟨c,wall,sep⟩ := h
  let e (i : Fin (a n)) : Fin k := ⟨i.val, lt_of_lt_of_le i.isLt limit⟩
  refine ⟨fun i => c (e i), fun i => wall (e i), fun i j hne => sep _ _ ?_⟩
  intro hit
  exact hne (Fin.ext (congrArg (fun z : Fin k => z.val) hit))

/-- Integer packing counts attained at each radius through 27. -/
def H1 : Prop :=
  ∀ n k : ℕ, (n,k) ∈ ([(1,1), (2,2), (3,6), (4,11), (5,18), (6,26), (7,37), (8,49), (9,63), (10,79), (11,97), (12,116), (13,138), (14,161), (15,186), (16,213), (17,241), (18,272), (19,304), (20,338), (21,374), (22,412), (23,451), (24,492), (25,535), (26,580), (27,627)] : List (ℕ × ℕ)) →
    ∃ c : Fin k → EuclideanSpace ℝ (Fin 2), (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧
      (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

/-- Cantrell's remaining radii, with the required number given explicitly. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n → ∃ c : Fin ⌈rho*(n:ℝ)*(n-2) + n/2 + 1⌉₊ → EuclideanSpace ℝ (Fin 2),
    (∀ i, ‖c i‖ ≤ (n:ℝ)-1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201993.main := by
  intro lo hi n hn
  by_cases large : 28 ≤ n
  · exact restrict_count (le_of_eq (closed_form n hn)) (hi n large)
  have small : n ≤ 27 := by omega
  interval_cases n
  · apply restrict_count _ (lo 1 1 (by decide))
    rw [closed_form _ (by decide), Nat.ceil_le]
    norm_num
    linarith only [density_bounds.1]
  · exact restrict_count (table_cap 2 2 (by decide) (by decide)) (lo 2 2 (by decide))
  · exact restrict_count (table_cap 3 6 (by decide) (by decide)) (lo 3 6 (by decide))
  · exact restrict_count (table_cap 4 11 (by decide) (by decide)) (lo 4 11 (by decide))
  · exact restrict_count (table_cap 5 18 (by decide) (by decide)) (lo 5 18 (by decide))
  · exact restrict_count (table_cap 6 26 (by decide) (by decide)) (lo 6 26 (by decide))
  · exact restrict_count (table_cap 7 37 (by decide) (by decide)) (lo 7 37 (by decide))
  · exact restrict_count (table_cap 8 49 (by decide) (by decide)) (lo 8 49 (by decide))
  · exact restrict_count (table_cap 9 63 (by decide) (by decide)) (lo 9 63 (by decide))
  · exact restrict_count (table_cap 10 79 (by decide) (by decide)) (lo 10 79 (by decide))
  · exact restrict_count (table_cap 11 97 (by decide) (by decide)) (lo 11 97 (by decide))
  · exact restrict_count (table_cap 12 116 (by decide) (by decide)) (lo 12 116 (by decide))
  · exact restrict_count (table_cap 13 138 (by decide) (by decide)) (lo 13 138 (by decide))
  · exact restrict_count (table_cap 14 161 (by decide) (by decide)) (lo 14 161 (by decide))
  · exact restrict_count (table_cap 15 186 (by decide) (by decide)) (lo 15 186 (by decide))
  · exact restrict_count (table_cap 16 213 (by decide) (by decide)) (lo 16 213 (by decide))
  · exact restrict_count (table_cap 17 241 (by decide) (by decide)) (lo 17 241 (by decide))
  · exact restrict_count (table_cap 18 272 (by decide) (by decide)) (lo 18 272 (by decide))
  · exact restrict_count (table_cap 19 304 (by decide) (by decide)) (lo 19 304 (by decide))
  · exact restrict_count (table_cap 20 338 (by decide) (by decide)) (lo 20 338 (by decide))
  · exact restrict_count (table_cap 21 374 (by decide) (by decide)) (lo 21 374 (by decide))
  · exact restrict_count (table_cap 22 412 (by decide) (by decide)) (lo 22 412 (by decide))
  · exact restrict_count (table_cap 23 451 (by decide) (by decide)) (lo 23 451 (by decide))
  · exact restrict_count (table_cap 24 492 (by decide) (by decide)) (lo 24 492 (by decide))
  · exact restrict_count (table_cap 25 535 (by decide) (by decide)) (lo 25 535 (by decide))
  · exact restrict_count (table_cap 26 580 (by decide) (by decide)) (lo 26 580 (by decide))
  · exact restrict_count (table_cap 27 627 (by decide) (by decide)) (lo 27 627 (by decide))

end OMA.R_oeis_a201993_R1
