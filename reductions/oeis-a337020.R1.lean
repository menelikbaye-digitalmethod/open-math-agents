import OMAStatements.S_oeis_a337020

/-!
# Endpoints of the constant parts of A337020

Increasing the square's area preserves any configuration of the unit-area disks.
On each constant interval of the proposed table, it suffices to attain the count
at the smallest area and exclude one additional disk at the largest area.
-/

namespace OMA.R_oeis_a337020_R1

open OMA.S_oeis_a337020

private theorem larger_area {n m k : ℕ} (hnm : n ≤ m) (h : Packable n k) : Packable m k := by
  obtain ⟨f, walls, sep⟩ := h
  have le : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnm)
  refine ⟨f, fun i => ?_, sep⟩
  obtain ⟨xl, xu, yl, yu⟩ := walls i
  exact ⟨xl, xu.trans (sub_le_sub_right le _), yl, yu.trans (sub_le_sub_right le _)⟩

private theorem plateau {n lo hi k : ℕ} (hl : lo ≤ n) (hu : n ≤ hi)
    (pack : Packable lo k) (stop : ¬ Packable hi (k+1)) : a n = k := by
  apply IsGreatest.csSup_eq
  refine ⟨larger_area hl pack, ?_⟩
  intro j hj
  by_contra! h
  obtain ⟨f, walls, sep⟩ := hj
  let e : Fin (k+1) → Fin j := fun i => ⟨i.val, by omega⟩
  have ei : Function.Injective e := by
    intro i t hit
    exact Fin.ext (congrArg (fun z : Fin j => z.val) hit)
  apply stop
  apply larger_area hu
  exact ⟨fun i => f (e i), fun i => walls (e i), fun i t hit =>
    sep (e i) (e t) (fun he => hit (ei he))⟩

/-- Constructions at the first square area of each plateau. -/
def H1 : Prop :=
  ∀ n k : ℕ, (n, k) ∈ ([(40, 31), (42, 33), (44, 34), (45, 35), (46, 36), (48, 38), (49, 39), (51, 40), (52, 41), (53, 42), (55, 43), (56, 44), (58, 46), (60, 47), (61, 48), (62, 49), (63, 50), (64, 52), (66, 53), (68, 54), (69, 55), (70, 56)] : List (ℕ × ℕ)) → Packable n k

/-- Obstructions at the last square area of each plateau. -/
def H2 : Prop :=
  ∀ n k : ℕ, (n, k) ∈ ([(41, 31), (43, 33), (44, 34), (45, 35), (47, 36), (48, 38), (50, 39), (51, 40), (52, 41), (54, 42), (55, 43), (57, 44), (59, 46), (60, 47), (61, 48), (62, 49), (63, 50), (65, 52), (67, 53), (68, 54), (69, 55), (70, 56)] : List (ℕ × ℕ)) → ¬ Packable n (k+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337020.main := by
  intro lo hi n hn hm
  interval_cases n
  · exact plateau (by decide : 40 ≤ 40) (by decide : 40 ≤ 41) (lo 40 31 (by decide)) (hi 41 31 (by decide))
  · exact plateau (by decide : 40 ≤ 41) (by decide : 41 ≤ 41) (lo 40 31 (by decide)) (hi 41 31 (by decide))
  · exact plateau (by decide : 42 ≤ 42) (by decide : 42 ≤ 43) (lo 42 33 (by decide)) (hi 43 33 (by decide))
  · exact plateau (by decide : 42 ≤ 43) (by decide : 43 ≤ 43) (lo 42 33 (by decide)) (hi 43 33 (by decide))
  · exact plateau (by decide : 44 ≤ 44) (by decide : 44 ≤ 44) (lo 44 34 (by decide)) (hi 44 34 (by decide))
  · exact plateau (by decide : 45 ≤ 45) (by decide : 45 ≤ 45) (lo 45 35 (by decide)) (hi 45 35 (by decide))
  · exact plateau (by decide : 46 ≤ 46) (by decide : 46 ≤ 47) (lo 46 36 (by decide)) (hi 47 36 (by decide))
  · exact plateau (by decide : 46 ≤ 47) (by decide : 47 ≤ 47) (lo 46 36 (by decide)) (hi 47 36 (by decide))
  · exact plateau (by decide : 48 ≤ 48) (by decide : 48 ≤ 48) (lo 48 38 (by decide)) (hi 48 38 (by decide))
  · exact plateau (by decide : 49 ≤ 49) (by decide : 49 ≤ 50) (lo 49 39 (by decide)) (hi 50 39 (by decide))
  · exact plateau (by decide : 49 ≤ 50) (by decide : 50 ≤ 50) (lo 49 39 (by decide)) (hi 50 39 (by decide))
  · exact plateau (by decide : 51 ≤ 51) (by decide : 51 ≤ 51) (lo 51 40 (by decide)) (hi 51 40 (by decide))
  · exact plateau (by decide : 52 ≤ 52) (by decide : 52 ≤ 52) (lo 52 41 (by decide)) (hi 52 41 (by decide))
  · exact plateau (by decide : 53 ≤ 53) (by decide : 53 ≤ 54) (lo 53 42 (by decide)) (hi 54 42 (by decide))
  · exact plateau (by decide : 53 ≤ 54) (by decide : 54 ≤ 54) (lo 53 42 (by decide)) (hi 54 42 (by decide))
  · exact plateau (by decide : 55 ≤ 55) (by decide : 55 ≤ 55) (lo 55 43 (by decide)) (hi 55 43 (by decide))
  · exact plateau (by decide : 56 ≤ 56) (by decide : 56 ≤ 57) (lo 56 44 (by decide)) (hi 57 44 (by decide))
  · exact plateau (by decide : 56 ≤ 57) (by decide : 57 ≤ 57) (lo 56 44 (by decide)) (hi 57 44 (by decide))
  · exact plateau (by decide : 58 ≤ 58) (by decide : 58 ≤ 59) (lo 58 46 (by decide)) (hi 59 46 (by decide))
  · exact plateau (by decide : 58 ≤ 59) (by decide : 59 ≤ 59) (lo 58 46 (by decide)) (hi 59 46 (by decide))
  · exact plateau (by decide : 60 ≤ 60) (by decide : 60 ≤ 60) (lo 60 47 (by decide)) (hi 60 47 (by decide))
  · exact plateau (by decide : 61 ≤ 61) (by decide : 61 ≤ 61) (lo 61 48 (by decide)) (hi 61 48 (by decide))
  · exact plateau (by decide : 62 ≤ 62) (by decide : 62 ≤ 62) (lo 62 49 (by decide)) (hi 62 49 (by decide))
  · exact plateau (by decide : 63 ≤ 63) (by decide : 63 ≤ 63) (lo 63 50 (by decide)) (hi 63 50 (by decide))
  · exact plateau (by decide : 64 ≤ 64) (by decide : 64 ≤ 65) (lo 64 52 (by decide)) (hi 65 52 (by decide))
  · exact plateau (by decide : 64 ≤ 65) (by decide : 65 ≤ 65) (lo 64 52 (by decide)) (hi 65 52 (by decide))
  · exact plateau (by decide : 66 ≤ 66) (by decide : 66 ≤ 67) (lo 66 53 (by decide)) (hi 67 53 (by decide))
  · exact plateau (by decide : 66 ≤ 67) (by decide : 67 ≤ 67) (lo 66 53 (by decide)) (hi 67 53 (by decide))
  · exact plateau (by decide : 68 ≤ 68) (by decide : 68 ≤ 68) (lo 68 54 (by decide)) (hi 68 54 (by decide))
  · exact plateau (by decide : 69 ≤ 69) (by decide : 69 ≤ 69) (lo 69 55 (by decide)) (hi 69 55 (by decide))
  · exact plateau (by decide : 70 ≤ 70) (by decide : 70 ≤ 70) (lo 70 56 (by decide)) (hi 70 56 (by decide))

end OMA.R_oeis_a337020_R1
