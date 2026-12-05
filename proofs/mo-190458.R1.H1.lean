import OMAReductions.R_mo_190458_R1

open OMA.S_mo_190458 Filter
open scoped Topology

private theorem half_choose (n k : ℕ) : (n+1).choose k ≤ 2^n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => decide
      | succ k => rw [Nat.choose_eq_zero_of_lt (by omega : 0+1 < k.succ.succ)]; exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => simp only [Nat.choose_zero_right]; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))
    | succ k =>
      rw [Nat.choose_succ_succ, pow_succ]
      simpa only [Nat.mul_two] using Nat.add_le_add (ih k) (ih k.succ)

private theorem fair_bound (n k : ℕ) : binMass (n+1) (1/2) k ≤ 1/2 := by
  by_cases hk : k ≤ n+1
  · have c : ((n+1).choose k : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast half_choose n k
    unfold binMass
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← pow_add, Nat.add_sub_of_le hk, div_pow]
    simp only [one_pow]
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [pow_succ]
    linarith
  · simp [binMass, Nat.choose_eq_zero_of_lt (by omega : n+1 < k)]

theorem OMA.solution : OMA.R_mo_190458_R1.H1 := by
  intro n hn k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a := cylinder (m+1) (fun _ => 1/2) k
  have nonneg (d : ℕ) : 0 ≤ a d := by
    apply Finset.prod_nonneg
    intro j _
    dsimp [binMass]
    positivity
  have bound (d : ℕ) : a d ≤ (1/2 : ℝ)^d := by
    calc
      _ ≤ ∏ _j ∈ Finset.range d, (1/2 : ℝ) := by
        apply Finset.prod_le_prod
        · intro j _
          dsimp [binMass]
          positivity
        · intro j _
          exact fair_bound m _
      _ = _ := by simp
  have lower : 0 ≤ ⨅ d, a d := le_ciInf nonneg
  have below (d : ℕ) : (⨅ j, a j) ≤ (1/2 : ℝ)^d :=
    (ciInf_le ⟨0, by rintro _ ⟨j,rfl⟩; exact nonneg j⟩ d).trans (bound d)
  have lim : Tendsto (fun d : ℕ => (1/2 : ℝ)^d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds lim below) lower
