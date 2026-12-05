import OMAStatements.S_arxiv_2606_30287

/-!
A common dyadic grid for the conjecture of Milojević and Sudakov.
The bias numerator and all integer weights use one denominator. Rounding the
weights leaves a remainder assigned to one coordinate, so every grid vector
has the exact total. Every strictly losing outcome stays losing eventually.
The probability of the fixed original winning family is continuous in the bias,
which handles ties in the limiting event. Counting equiprobable outcomes gives
a natural-number inequality. A winning singleton already provides the required
probability. The two remaining cases distinguish the existence of a winning pair.
-/

namespace OMA.R_arxiv_2606_30287_R3
open OMA.S_arxiv_2606_30287 Filter Topology

private theorem quantile (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n => (⌊c * ((2 ^ n : ℕ) : ℝ)⌋₊ : ℝ) / (2 ^ n : ℕ)) atTop (𝓝 c) := by
  apply (tendsto_nat_floor_mul_div_atTop hc).comp
  simpa using (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))

private theorem denominator_floor {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (i₀ : Fin m) :
    ∃ u : ℕ → Fin m → ℕ, (∀ n, ∑ i, u n i = 2 ^ n) ∧
      ∀ i, Tendsto (fun n => (u n i : ℝ) / (2 ^ n : ℕ)) atTop (𝓝 (w i)) := by
  let den (n : ℕ) : ℕ := 2 ^ n
  let base (n : ℕ) (i : Fin m) : ℕ := ⌊w i * (den n : ℝ)⌋₊
  let grid (n : ℕ) (i : Fin m) : ℕ :=
    base n i + if i=i₀ then den n - ∑ j, base n j else 0
  have base_sum_le (n : ℕ) : ∑ i, base n i ≤ den n := by
    have hh : (∑ i, (base n i : ℝ)) ≤ ∑ i, w i * (den n : ℝ) :=
      Finset.sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (hw i) (by positivity))
    rw [← Finset.sum_mul, hs, one_mul] at hh
    exact_mod_cast hh
  have grid_sum (n : ℕ) : ∑ i, grid n i = den n := by
    simp only [grid, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have := base_sum_le n
    omega
  have grid_limit (i : Fin m) : Tendsto (fun n => (grid n i : ℝ) / den n) atTop (𝓝 (w i)) := by
    have hi (i : Fin m) := quantile (w i) (hw i)
    change ∀ i : Fin m, Tendsto (fun n => (base n i : ℝ) / den n) atTop (𝓝 (w i)) at hi
    by_cases he : i = i₀
    · rw [he]
      have hS : Tendsto (fun n => ∑ j, (base n j : ℝ) / den n) atTop (𝓝 1) := by
        rw [← hs]
        exact tendsto_finsetSum _ fun j _ => hi j
      have h : Tendsto (fun n => (base n i₀ : ℝ) / den n +
          (1 - ∑ j, (base n j : ℝ) / den n)) atTop (𝓝 (w i₀)) := by
        simpa using (hi i₀).add (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hS)
      apply h.congr
      intro n
      have hn : (den n : ℝ) ≠ 0 := by simp [den]
      simp [grid, Nat.cast_sub (base_sum_le n), add_div, sub_div, hn, Finset.sum_div]
    · simpa [grid, he] using hi i
  exact ⟨grid, grid_sum, grid_limit⟩

private theorem compare_count {m : ℕ} (d a : ℕ) (u : Fin m → ℕ) (hd : 0 < d) (ha : a ≤ d)
    (hc : a * d ^ m ≤ d * ∑ v : Fin m → Bool,
      if a ≤ ∑ i, (if v i then u i else 0) then ∏ i, (if v i then a else d - a) else 0) :
    (a : ℝ) / d ≤ probAboveMean m (fun i => (u i : ℝ) / d) ((a : ℝ) / d) := by
  classical
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc' : (a : ℝ) * (d : ℝ) ^ m ≤ (d : ℝ) *
      ∑ v : Fin m → Bool, if a ≤ ∑ i, (if v i then u i else 0)
        then ∏ i, (if v i then (a : ℝ) else (d - a : ℕ)) else 0 := by
    exact_mod_cast hc
  have atom (v : Fin m → Bool) :
      (∏ i, if v i then (a : ℝ) / d else 1 - (a : ℝ) / d) =
        (∏ i, if v i then (a : ℝ) else (d - a : ℕ)) / (d : ℝ) ^ m := by
    rw [show (d : ℝ) ^ m = ∏ _i : Fin m, (d : ℝ) by simp, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases v i <;> simp [Nat.cast_sub ha, sub_div, hd'.ne']
  have threshold (v : Fin m → Bool) :
      ((a : ℝ) / d ≤ ∑ i, (u i : ℝ) / d * (if v i then 1 else 0)) ↔
        a ≤ ∑ i, (if v i then u i else 0) := by
    have hterm (i : Fin m) : (u i : ℝ) / d * (if v i then 1 else 0) =
        (if v i then (u i : ℝ) else 0) / d := by cases v i <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right hd']
    norm_cast
  have hprob : probAboveMean m (fun i => (u i : ℝ) / d) ((a : ℝ) / d) =
      (∑ v : Fin m → Bool, if a ≤ ∑ i, (if v i then u i else 0)
        then ∏ i, (if v i then (a : ℝ) else (d - a : ℕ)) else 0) / (d : ℝ) ^ m := by
    unfold probAboveMean
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [atom v]
    by_cases h : a ≤ ∑ i, (if v i then u i else 0)
    · rw [if_pos ((threshold v).2 h), if_pos h, mul_one]
    · rw [if_neg (fun h₀ => h ((threshold v).1 h₀)), if_neg h, mul_zero, zero_div]
  rw [hprob, div_le_div_iff₀ hd' (pow_pos hd' m)]
  simpa [mul_comm] using hc'

private theorem singleton_bound {m : ℕ} (d a : ℕ) (hab : a ≤ d)
    (u : Fin m → ℕ) (j : Fin m) (hj : a ≤ u j) :
    a * d ^ m ≤ d * ∑ v : Fin m → Bool,
      if a ≤ ∑ i, (if v i then u i else 0) then ∏ i, (if v i then a else d - a) else 0 := by
  classical
  let g (i : Fin m) (b : Bool) := if b then a else if i = j then 0 else d-a
  have hrow (i : Fin m) : ∑ b : Bool, g i b = if i=j then a else d := by
    rw [Fintype.sum_bool]
    by_cases h : i = j <;> simp [g,h]
    omega
  have hmass : (∑ v : Fin m → Bool, ∏ i, g i (v i)) = ∏ i, (if i=j then a else d) := by
    simp_rw [← hrow]
    symm
    simpa only [Fintype.piFinset_univ] using Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool)) g
  have hsmall : (∏ i ∈ Finset.univ.erase j, if i=j then a else d) = d ^ (m - 1) := by
    calc
      _ = ∏ _i ∈ Finset.univ.erase j, d := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [if_neg (Finset.mem_erase.mp hi).1]
      _ = _ := by simp
  have hvalue : d * (∑ v : Fin m → Bool, ∏ i, g i (v i)) = a * d ^ m := by
    rw [hmass, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hsmall]
    change d * ((if j=j then a else d) * d ^ (m - 1)) = a * d ^ m
    rw [if_pos rfl]
    have hm : 0 < m := j.isLt.trans_le' (Nat.zero_le _)
    rw [show d ^ m = d ^ (m-1) * d by rw [← pow_succ]; congr 1; omega]
    ring
  rw [← hvalue]
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro v _
  cases hv : v j with
  | false =>
    have hz : ∏ i, g i (v i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [g,hv]
    simp [hz]
  | true =>
    have hwin : a ≤ ∑ i, (if v i then u i else 0) := by
      apply hj.trans
      calc
        u j = (if v j then u j else 0) := by simp [hv]
        _ ≤ _ := Finset.single_le_sum (fun i _ => Nat.zero_le (if v i then u i else 0)) (Finset.mem_univ j)
    rw [if_pos hwin]
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i = j
    · subst i
      simp [g,hv]
    · simp [g,h]

private theorem from_grid (hcount : ∀ m n : ℕ, 0 < m → ∀ u : Fin m → ℕ,
    (∀ i, 0 < u i) → ∑ i, u i = 2 ^ n → ∀ a : ℕ, 3 * a ≤ 2 ^ n →
      a * (2 ^ n) ^ m ≤ 2 ^ n * ∑ v : Fin m → Bool,
        if a ≤ ∑ i, (if v i then u i else 0) then ∏ i, (if v i then a else 2 ^ n - a) else 0) :
    type_of% @OMA.S_arxiv_2606_30287.main := by
  classical
  intro p hp hthird m w hm hpos hsum
  obtain ⟨u, hu, hlim⟩ := denominator_floor w (fun i => (hpos i).le) hsum ⟨0, hm⟩
  let a (n : ℕ) := ⌊p * ((2 ^ n : ℕ) : ℝ)⌋₊
  let q (n : ℕ) := (a n : ℝ) / (2 ^ n : ℕ)
  let wn (n : ℕ) (i : Fin m) := (u n i : ℝ) / ((2 ^ n : ℕ) : ℝ)
  have hq : Tendsto q atTop (𝓝 p) := quantile p hp
  have hw (i : Fin m) : Tendsto (fun n => wn n i) atTop (𝓝 (w i)) := hlim i
  have ha (n : ℕ) : 3 * a n ≤ (2 ^ n : ℕ) := by
    have hD : 0 ≤ ((2 ^ n : ℕ) : ℝ) := by positivity
    have h := Nat.floor_le (mul_nonneg hp hD)
    have : (3 : ℝ) * (a n : ℝ) ≤ (2 ^ n : ℕ) := by
      dsimp [a]; nlinarith [mul_nonneg (show 0 ≤ 1/3 - p by linarith) hD]
    exact_mod_cast this
  have hpgrid : ∀ᶠ n in atTop, ∀ i, 0 < u n i := by
    refine eventually_all.mpr fun i => ((hw i).eventually (eventually_gt_nhds (hpos i))).mono ?_
    intro n hn
    by_contra! hbad
    simp [wn, Nat.eq_zero_of_le_zero hbad] at hn
  have hineq : ∀ᶠ n in atTop, q n ≤ probAboveMean m (wn n) (q n) := by
    filter_upwards [hpgrid] with n hn
    exact compare_count ((2 ^ n : ℕ)) (a n) (u n) (by positivity) (by have := ha n; omega)
      (hcount m n hm (u n) hn (hu n) (a n) (ha n))
  let weight (s : ℝ) (v : Fin m → Bool) := ∏ i, if v i then s else 1-s
  let sel (f : Fin m → ℝ) (v : Fin m → Bool) := ∑ i, f i * (if v i then 1 else 0)
  let bound (s : ℝ) := ∑ v : Fin m → Bool, weight s v * (if p ≤ sel w v then 1 else 0)
  have hatom (v : Fin m → Bool) : Continuous fun s => weight s v := by
    apply continuous_finsetProd
    intro i _
    by_cases h : v i <;> simp [h] <;> fun_prop
  have hb : Tendsto (fun n => bound (q n)) atTop (𝓝 (probAboveMean m w p)) :=
    tendsto_finsetSum _ fun v _ => ((hatom v).continuousAt.tendsto.comp hq).mul_const _
  have hs (v : Fin m → Bool) : Tendsto (fun n => sel (wn n) v) atTop (𝓝 (sel w v)) :=
    tendsto_finsetSum _ fun i _ => (hw i).mul_const _
  have he : ∀ᶠ n in atTop, ∀ v : Fin m → Bool, sel w v < p → sel (wn n) v < q n := by
    refine eventually_all.mpr fun v => ?_
    by_cases h : sel w v < p
    · exact ((hs v).eventually_lt hq h).mono fun _ hx _ => hx
    · exact .of_forall fun _ h' => (h h').elim
  refine le_of_tendsto_of_tendsto hq hb ?_
  filter_upwards [he,hineq] with n hn hi
  apply hi.trans
  apply Finset.sum_le_sum
  intro v _
  have hq₀ : 0 ≤ q n := by dsimp [q]; positivity
  have hq₁ : q n ≤ 1 := by
    have aa : a n ≤ (2 ^ n : ℕ) := by have := ha n; omega
    simpa [q] using (div_le_one_of_le₀ (Nat.cast_le.mpr aa : (a n : ℝ) ≤ (2 ^ n : ℕ)) (by positivity))
  have hW : 0 ≤ weight (q n) v := by
    exact Finset.prod_nonneg fun i _ => by cases v i <;> simp [hq₀,hq₁]
  change weight (q n) v * (if q n ≤ sel (wn n) v then 1 else 0) ≤
    weight (q n) v * (if p ≤ sel w v then 1 else 0)
  apply mul_le_mul_of_nonneg_left _ hW
  by_cases h : p ≤ sel w v
  · rw [if_pos h]; split <;> norm_num
  · rw [if_neg h, if_neg (not_le.mpr (hn v (lt_of_not_ge h)))]

/-- Integer profiles admitting a winning pair but no winning singleton. -/
def H1 : Prop := ∀ (m k : ℕ), 0 < m → ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → ∑ i, u i = 2 ^ k →
    ∀ a : ℕ, 0 < a → 3 * a ≤ 2 ^ k → (∀ i, u i < a) →
    (∃ i j : Fin m, i ≠ j ∧ a ≤ u i + u j) →
    a * (2 ^ k) ^ m ≤ 2 ^ k * ∑ v : Fin m → Bool,
      if a ≤ ∑ i, (if v i then u i else 0) then ∏ i, (if v i then a else 2 ^ k - a) else 0

/-- Integer profiles in which a winning selection needs at least three coordinates. -/
def H2 : Prop := ∀ (m k : ℕ), 0 < m → ∀ u : Fin m → ℕ, (∀ i, 0 < u i) → ∑ i, u i = 2 ^ k →
    ∀ a : ℕ, 0 < a → 3 * a ≤ 2 ^ k → (∀ i, u i < a) →
    ¬ (∃ i j : Fin m, i ≠ j ∧ a ≤ u i + u j) →
    a * (2 ^ k) ^ m ≤ 2 ^ k * ∑ v : Fin m → Bool,
      if a ≤ ∑ i, (if v i then u i else 0) then ∏ i, (if v i then a else 2 ^ k - a) else 0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2606_30287.main := by
  intro h₁ h₂
  apply from_grid
  intro m k hm u hu hsum a ha
  by_cases hzero : a = 0
  · simp [hzero]
  by_cases hsingle : ∃ i : Fin m, a ≤ u i
  · obtain ⟨i, hi⟩ := hsingle
    exact singleton_bound (2 ^ k) a (by omega) u i hi
  push Not at hsingle
  by_cases hpair : ∃ i j : Fin m, i ≠ j ∧ a ≤ u i + u j
  · exact h₁ m k hm u hu hsum a (by omega) ha hsingle hpair
  · exact h₂ m k hm u hu hsum a (by omega) ha hsingle hpair

end OMA.R_arxiv_2606_30287_R3
