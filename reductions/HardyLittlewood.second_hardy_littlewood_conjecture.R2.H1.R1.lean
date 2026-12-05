import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reduction `HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R1`

Reduces `HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1`
(`π (x + y) ≤ π x + π y` for `69 ≤ y ≤ x ≤ 2 * y`) to two explicit one-variable
prime-counting bounds (`H1` and `H2`) valid for `n ≥ 347`, closing `69 ≤ y < 347`
by a finite monotone grid cover.

Credit: @IvanWest33
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1

open scoped Nat.Prime

private lemma two_fifths_le_log_three_halves : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h5 : (Real.exp (2 / 5 : ℝ)) ^ (5 : ℕ) ≤ (3 / 2 : ℝ) ^ (5 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have hmul : (5 : ℕ) * (2 / 5 : ℝ) = (2 : ℝ) := by norm_num
    rw [hmul, show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hsq : Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 := by nlinarith
    norm_num at hsq ⊢
    linarith
  exact le_of_not_gt fun hlt =>
    not_lt_of_ge h5 (pow_lt_pow_left₀ hlt (by norm_num) (by decide))

private lemma analytic_step
    (h1 : ∀ n : ℕ, 347 ≤ n → (n : ℝ) / Real.log (n : ℝ) * (1 + 9 / (10 * Real.log (n : ℝ))) ≤ (π n : ℝ))
    (h2 : ∀ n : ℕ, 347 ≤ n → (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ))))
    (x y : ℕ)
    (hy : 347 ≤ y) (hle : y ≤ x) (h2y : x ≤ 2 * y) :
    π (x + y) ≤ π x + π y := by
  have hx : 347 ≤ x := le_trans hy hle
  have hxy : 347 ≤ x + y := by omega
  have hXpos : (0 : ℝ) < (x : ℝ) := by positivity
  have hYpos : (0 : ℝ) < (y : ℝ) := by positivity
  have hXYpos : (0 : ℝ) < ((x + y : ℕ) : ℝ) := by positivity
  have hXgt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hYgt1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast (show 1 < y by omega)
  have hXYgt1 : (1 : ℝ) < ((x + y : ℕ) : ℝ) := by exact_mod_cast (show 1 < x + y by omega)
  have hLx : 0 < Real.log (x : ℝ) := Real.log_pos hXgt1
  have hLy : 0 < Real.log (y : ℝ) := Real.log_pos hYgt1
  have hLxy : 0 < Real.log ((x + y : ℕ) : ℝ) := Real.log_pos hXYgt1
  have hLx_le : Real.log (x : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) :=
    Real.log_le_log hXpos (by exact_mod_cast (show x ≤ x + y by omega))
  have hLy_le : Real.log (y : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) :=
    Real.log_le_log hYpos (by exact_mod_cast (show y ≤ x + y by omega))
  have hX_cast : ((x + y : ℕ) : ℝ) = (x : ℝ) + (y : ℝ) := by push_cast; ring
  have hrat_x : (3 / 2 : ℝ) ≤ ((x + y : ℕ) : ℝ) / (x : ℝ) := by
    rw [le_div_iff₀ hXpos, hX_cast]
    have h2y' : (x : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast h2y
    linarith
  have hrat_y : (3 / 2 : ℝ) ≤ ((x + y : ℕ) : ℝ) / (y : ℝ) := by
    rw [le_div_iff₀ hYpos, hX_cast]
    have hle' : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
    linarith
  have hdiff_x : (2 / 5 : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) - Real.log (x : ℝ) := by
    rw [← Real.log_div hXYpos.ne' hXpos.ne']
    exact two_fifths_le_log_three_halves.trans (Real.log_le_log (by norm_num) hrat_x)
  have hdiff_y : (2 / 5 : ℝ) ≤ Real.log ((x + y : ℕ) : ℝ) - Real.log (y : ℝ) := by
    rw [← Real.log_div hXYpos.ne' hYpos.ne']
    exact two_fifths_le_log_three_halves.trans (Real.log_le_log (by norm_num) hrat_y)
  have hterm : ∀ {u L Lu : ℝ}, 0 < u → 0 < Lu → 0 < L → Lu ≤ L → (2 / 5 : ℝ) ≤ L - Lu →
      u / L * (1 + 13 / (10 * L)) ≤ u / Lu * (1 + 9 / (10 * Lu)) := by
    intro u L Lu hu hLu hL hleL hgap
    have h1inv : 1 / L + (2 / 5 : ℝ) * (1 / L ^ 2) ≤ 1 / Lu := by
      have hsub : 1 / Lu - 1 / L = (L - Lu) / (Lu * L) := by
        field_simp [hLu.ne', hL.ne']
      have hden : Lu * L ≤ L ^ 2 := by nlinarith
      have hfrac : (2 / 5 : ℝ) / L ^ 2 ≤ (L - Lu) / (Lu * L) := by
        calc
          (2 / 5 : ℝ) / L ^ 2 ≤ (L - Lu) / L ^ 2 := by
            exact div_le_div_of_nonneg_right hgap (by positivity)
          _ ≤ (L - Lu) / (Lu * L) := by
            exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
      have hrew : (2 / 5 : ℝ) * (1 / L ^ 2) = (2 / 5 : ℝ) / L ^ 2 := by ring
      linarith
    have h2inv : 1 / L ^ 2 ≤ 1 / Lu ^ 2 := by
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hcombine : 1 / L + 13 / 10 * (1 / L ^ 2) ≤ 1 / Lu + 9 / 10 * (1 / Lu ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcombine hu.le
    calc
      u / L * (1 + 13 / (10 * L)) = u * (1 / L + 13 / 10 * (1 / L ^ 2)) := by
        field_simp [hL.ne']
      _ ≤ u * (1 / Lu + 9 / 10 * (1 / Lu ^ 2)) := hmul
      _ = u / Lu * (1 + 9 / (10 * Lu)) := by
        field_simp [hLu.ne']
  have htx := hterm hXpos hLx hLxy hLx_le hdiff_x
  have hty := hterm hYpos hLy hLxy hLy_le hdiff_y
  have hreal : (π (x + y) : ℝ) ≤ (π x : ℝ) + (π y : ℝ) := by
    calc
      (π (x + y) : ℝ)
        ≤ ((x + y : ℕ) : ℝ) / Real.log ((x + y : ℕ) : ℝ) *
            (1 + 13 / (10 * Real.log ((x + y : ℕ) : ℝ))) := h2 (x + y) hxy
      _ = (x : ℝ) / Real.log ((x + y : ℕ) : ℝ) *
            (1 + 13 / (10 * Real.log ((x + y : ℕ) : ℝ))) +
          (y : ℝ) / Real.log ((x + y : ℕ) : ℝ) *
            (1 + 13 / (10 * Real.log ((x + y : ℕ) : ℝ))) := by
        rw [hX_cast]; ring
      _ ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 9 / (10 * Real.log (x : ℝ))) +
          (y : ℝ) / Real.log (y : ℝ) * (1 + 9 / (10 * Real.log (y : ℝ))) :=
        add_le_add htx hty
      _ ≤ (π x : ℝ) + (π y : ℝ) := add_le_add (h1 x hx) (h1 y hy)
  exact_mod_cast hreal

private lemma small_prime_mem :
    ∀ p : Fin 37, p.val.Prime → p.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
  decide

private lemma small_mem_prime :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), p.Prime := by
  decide

private lemma isPrime1051_iff (n : ℕ) (hn : n ≤ 1051) :
    n.Prime ↔
      (2 ≤ n ∧ (n ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) ∨
        ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun p => n % p != 0) = true)) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    by_cases hmem : n ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ)
    · exact Or.inl hmem
    · right
      rw [List.all_eq_true]
      intro p hp_mem
      have hp_prime := small_mem_prime p hp_mem
      have hne : p ≠ n := fun h => hmem (h ▸ hp_mem)
      have hndvd : ¬ p ∣ n := fun hdvd =>
        hne ((hp.eq_one_or_self_of_dvd p hdvd).resolve_left hp_prime.ne_one)
      simp only [bne_iff_ne, ne_eq]
      exact fun hmod => hndvd (Nat.dvd_of_mod_eq_zero hmod)
  · rintro ⟨h2, hmem | hall⟩
    · exact small_mem_prime n hmem
    · by_contra hnp
      have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt : n.minFac < 37 := by nlinarith
      have hmem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) :=
        small_prime_mem ⟨n.minFac, hlt⟩ hmp
      rw [List.all_eq_true] at hall
      have hmod := hall n.minFac hmem
      simp only [bne_iff_ne, ne_eq] at hmod
      exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

private lemma primeCounting_eq_countP_range (n : ℕ) (hn : n ≤ 1051) :
    π n = (List.range (n + 1)).countP
      (fun m => decide (2 ≤ m) &&
        (decide (m ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ)) ||
          ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun p => m % p != 0))) := by
  induction n with
  | zero =>
    decide
  | succ k ih =>
    have hstep : π (k + 1) = π k + (if (k + 1).Prime then 1 else 0) :=
      Nat.count_succ Nat.Prime (k + 1)
    rw [hstep, ih (by omega)]
    conv_rhs => rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    have hiff := isPrime1051_iff (k + 1) hn
    by_cases hp : (k + 1).Prime
    · have hb : (decide (2 ≤ k + 1) &&
          (decide (k + 1 ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ)) ||
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun p => (k + 1) % p != 0))) = true := by
        simpa [Bool.and_eq_true, Bool.or_eq_true] using hiff.mp hp
      rw [if_pos hp, hb]
      simp
    · have hb : (decide (2 ≤ k + 1) &&
          (decide (k + 1 ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ)) ||
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun p => (k + 1) % p != 0))) = false := by
        cases hval : (decide (2 ≤ k + 1) &&
          (decide (k + 1 ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ)) ||
            ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun p => (k + 1) % p != 0)))
        · rfl
        · exfalso
          apply hp
          apply hiff.mpr
          simpa [Bool.and_eq_true, Bool.or_eq_true] using hval
      rw [if_neg hp, hb]
      simp

private lemma scanl_getD_aux (p : ℕ → Bool) :
    ∀ (l : List ℕ) (acc k : ℕ), k ≤ l.length →
      (l.scanl (fun a m => if p m then a + 1 else a) acc).getD k 0 =
        acc + (l.take k).countP p := by
  intro l
  induction l with
  | nil =>
    intro acc k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp
  | cons a t ih =>
    intro acc k hk
    cases k with
    | zero =>
      simp
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hget : (acc :: t.scanl (fun a m => if p m then a + 1 else a) (if p a then acc + 1 else acc)).getD (k' + 1) 0 =
          (t.scanl (fun a m => if p m then a + 1 else a) (if p a then acc + 1 else acc)).getD k' 0 := by
        simp [List.getD]
      rw [List.scanl_cons, hget, ih _ k' hk', List.take_succ_cons, List.countP_cons]
      cases p a
      · simp
      · simp; omega

private lemma scanl_getD_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ∀ k ≤ N,
      ((List.range N).scanl (fun acc m => if p m then acc + 1 else acc) 0).getD k 0 =
        (List.range k).countP p := by
  intro k hk
  have h1 := scanl_getD_aux p (List.range N) 0 k (by simpa using hk)
  have htake : (List.range N).take k = List.range k := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp
  simpa [htake] using h1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma grid_table_ok :
    let p : ℕ → Bool := fun m => decide (2 ≤ m) &&
      (decide (m ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ)) ||
        ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun d => m % d != 0))
    let tab : List ℕ := (List.range 1052).scanl (fun acc m => if p m then acc + 1 else acc) 0
    let lo : List ℕ := (List.range 42).map (fun i => tab.getD (69 + 15 * i + 1) 0)
    let hi : List ℕ := (List.range 60).map (fun s => tab.getD (166 + 15 * s + 1) 0)
    ∀ j : Fin 19, ∀ i : Fin 42,
      j.val ≤ i.val → 69 + 15 * i.val ≤ 2 * (69 + 15 * j.val + 14) →
        hi.getD (i.val + j.val) 0 ≤ lo.getD i.val 0 + lo.getD j.val 0 := by
  decide

private lemma finite_range (x y : ℕ) (hy : 69 ≤ y) (hyu : y < 347)
    (hle : y ≤ x) (h2y : x ≤ 2 * y) :
    π (x + y) ≤ π x + π y := by
  let j := (y - 69) / 15
  let i := (x - 69) / 15
  have hj_lt : j < 19 := by dsimp [j]; omega
  have hi_lt : i < 42 := by dsimp [i]; omega
  have hji : j ≤ i := by dsimp [i, j]; omega
  have hy0 : 69 + 15 * j ≤ y := by dsimp [j]; omega
  have hy1 : y ≤ 69 + 15 * j + 14 := by dsimp [j]; omega
  have hx0 : 69 + 15 * i ≤ x := by dsimp [i]; omega
  have hx1 : x ≤ 69 + 15 * i + 14 := by dsimp [i]; omega
  have hcond : 69 + 15 * i ≤ 2 * (69 + 15 * j + 14) := by omega
  have hgrid := grid_table_ok ⟨j, hj_lt⟩ ⟨i, hi_lt⟩ hji hcond
  dsimp only at hgrid
  let p : ℕ → Bool := fun m => decide (2 ≤ m) &&
    (decide (m ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ)) ||
      ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun d => m % d != 0))
  let tab : List ℕ := (List.range 1052).scanl (fun acc m => if p m then acc + 1 else acc) 0
  have htab : ∀ n ≤ 1051, tab.getD (n + 1) 0 = π n := by
    intro n hn
    rw [primeCounting_eq_countP_range n hn]
    exact scanl_getD_eq_countP p 1052 (n + 1) (by omega)
  have hij_lt : i + j < 60 := by omega
  have hhi_eq : ((List.range 60).map (fun s => tab.getD (166 + 15 * s + 1) 0)).getD (i + j) 0 =
      tab.getD (166 + 15 * (i + j) + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have hlo_i : ((List.range 42).map (fun k => tab.getD (69 + 15 * k + 1) 0)).getD i 0 =
      tab.getD (69 + 15 * i + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  have hlo_j : ((List.range 42).map (fun k => tab.getD (69 + 15 * k + 1) 0)).getD j 0 =
      tab.getD (69 + 15 * j + 1) 0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  change ((List.range 60).map (fun s => tab.getD (166 + 15 * s + 1) 0)).getD (i + j) 0 ≤
      ((List.range 42).map (fun k => tab.getD (69 + 15 * k + 1) 0)).getD i 0 +
      ((List.range 42).map (fun k => tab.getD (69 + 15 * k + 1) 0)).getD j 0 at hgrid
  rw [hhi_eq, hlo_i, hlo_j, htab _ (by omega), htab _ (by omega), htab _ (by omega)] at hgrid
  have hsum_le : x + y ≤ 166 + 15 * (i + j) := by omega
  calc
    π (x + y) ≤ π (166 + 15 * (i + j)) := Nat.monotone_primeCounting hsum_le
    _ ≤ π (69 + 15 * i) + π (69 + 15 * j) := hgrid
    _ ≤ π x + π y := Nat.add_le_add (Nat.monotone_primeCounting hx0) (Nat.monotone_primeCounting hy0)

/-- Explicit prime-counting lower bound (implied by Dusart 1999 for `n ≥ 599` and direct check on `[347, 598]`). -/
def H1 : Prop :=
  ∀ n : ℕ, 347 ≤ n → (n : ℝ) / Real.log (n : ℝ) * (1 + 9 / (10 * Real.log (n : ℝ))) ≤ (π n : ℝ)

/-- Explicit prime-counting upper bound (implied by Dusart 1999, which gives `1.2762` for all `n ≥ 2`). -/
def H2 : Prop :=
  ∀ n : ℕ, 347 ≤ n → (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ)))

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.H1 := by
  intro h1 h2 x y hy hle h2y _
  by_cases hbig : 347 ≤ y
  · exact analytic_step h1 h2 x y hbig hle h2y
  · exact finite_range x y hy (by omega) hle h2y

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1
