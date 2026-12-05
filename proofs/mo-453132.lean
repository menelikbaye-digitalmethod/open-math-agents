import OMAStatements.S_mo_453132

namespace MO453132

open MeasureTheory Set Filter OMA.S_mo_453132
open scoped ENNReal NNReal Topology

section Combinatorics

def M (k : ℕ) : ℕ := (2 * k).choose (k - 1)

lemma M_pos {k : ℕ} (hk : 2 ≤ k) : 0 < M k :=
  Nat.choose_pos (by omega)

lemma q2 {k : ℕ} (hk : 2 ≤ k) : 2 * M k < 2 ^ (2 * k) := by
  have hsym : (2 * k).choose (k + 1) = M k := by
    dsimp [M]
    have h := Nat.choose_symm (by omega : k - 1 ≤ 2 * k)
    rw [show 2 * k - (k - 1) = k + 1 by omega] at h
    exact h
  have hkpos : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  have hsub : ({k - 1, k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun j => (2 * k).choose j) hsub
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.sum_singleton, hsym, Nat.sum_range_choose (2 * k)] at hsum
  change M k + ((2 * k).choose k + M k) ≤ 2 ^ (2 * k) at hsum
  omega

lemma q3 {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (2 * k) ≤ (2 * k + 1) * (2 * M k) := by
  have h1 : 2 ^ (2 * k) ≤ (2 * k + 1) * (2 * k).choose k := by
    calc 2 ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j :=
          (Nat.sum_range_choose (2 * k)).symm
      _ ≤ ∑ _ ∈ Finset.range (2 * k + 1), (2 * k).choose ((2 * k) / 2) :=
          Finset.sum_le_sum fun j _ => Nat.choose_le_middle j (2 * k)
      _ = (2 * k + 1) * (2 * k).choose k := by
          simp [show 2 * k / 2 = k by omega]
  have h2 : (2 * k).choose k ≤ 2 * M k := by
    have heq := Nat.choose_succ_right_eq (2 * k) (k - 1)
    rw [show k - 1 + 1 = k by omega, show 2 * k - (k - 1) = k + 1 by omega] at heq
    dsimp [M]
    nlinarith
  exact le_trans h1 (Nat.mul_le_mul_left _ h2)

lemma q4 {k : ℕ} (hk : 2 ≤ k) : 2 ≤ M k := by
  have hpow : 2 * (2 * k + 1) < 2 ^ (2 * k) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      omega
  have hmul := q3 hk
  have hlt : 2 * (2 * k + 1) < (2 * k + 1) * (2 * M k) := lt_of_lt_of_le hpow hmul
  have h2 : 2 < 2 * M k := by nlinarith
  omega

noncomputable def alpha (k : ℕ) : ℝ :=
  Real.log (M k) / (2 * (k : ℝ) * Real.log 2)

lemma alpha_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alpha k := by
  have hM2 : (2 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast q4 hk
  have hlogM : 0 < Real.log (M k) := Real.log_pos (by linarith)
  have hden : 0 < 2 * (k : ℝ) * Real.log 2 := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact div_pos hlogM hden

lemma alpha_lt_one {k : ℕ} (hk : 2 ≤ k) : alpha k < 1 := by
  have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
  have hlt : (M k : ℝ) < (2 : ℝ) ^ (2 * k) := by
    have := q2 hk
    have h2 : (M k : ℝ) < 2 * (M k : ℝ) := by linarith
    have hpow : (2 * (M k : ℝ)) < (2 : ℝ) ^ (2 * k) := by exact_mod_cast this
    linarith
  have hlog : Real.log (M k) < (2 * (k : ℝ)) * Real.log 2 := by
    calc Real.log (M k) < Real.log ((2 : ℝ) ^ (2 * k)) := Real.log_lt_log hMpos hlt
      _ = ((2 * k : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * k)
      _ = 2 * (k : ℝ) * Real.log 2 := by push_cast; ring
  have hden : 0 < 2 * (k : ℝ) * Real.log 2 := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact (div_lt_one hden).mpr hlog

lemma q8 : Tendsto alpha atTop (𝓝 1) := by
  have hlow : ∀ k : ℕ, 2 ≤ k →
      1 - Real.log ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2) ≤ alpha k := by
    intro k hk
    have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
    have hpow := q3 hk
    have hpowR : (2 : ℝ) ^ (2 * k) ≤ (2 * (k : ℝ) + 1) * (2 * (M k : ℝ)) := by
      exact_mod_cast hpow
    have hlog_le : Real.log ((2 : ℝ) ^ (2 * k)) ≤
        Real.log (((2 * (k : ℝ) + 1) * 2) * (M k : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow, Real.log_mul (by positivity) hMpos.ne'] at hlog_le
    have hden : 0 < 2 * (k : ℝ) * Real.log 2 := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    rw [one_sub_div hden.ne']
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hlog_le
    dsimp [alpha]
    rw [div_le_div_iff_of_pos_right hden]
    linarith
  have hlim : Tendsto (fun k : ℕ =>
      1 - Real.log ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hscale : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1) * 2) atTop atTop := by
      refine tendsto_atTop_mono (fun k : ℕ => by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
        ?_
      exact tendsto_natCast_atTop_atTop
    have h1 := hlog_div.comp hscale
    have hratio : Tendsto (fun k : ℕ =>
        ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2)) atTop (𝓝 (2 / Real.log 2)) := by
      have heq : (fun k : ℕ => ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2)) =ᶠ[atTop]
          fun k : ℕ => (2 + 1 / (k : ℝ)) / Real.log 2 := by
        refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      refine Tendsto.congr' heq.symm ?_
      refine Tendsto.div_const ?_ (Real.log 2)
      have htop_div : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add htop_div
    have hprod := h1.mul hratio
    simp only [zero_mul] at hprod
    refine hprod.congr' ?_
    refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
    have hpos1 : (2 * (k : ℝ) + 1) * 2 ≠ 0 := by positivity
    dsimp [Function.comp_def]
    rw [div_mul_div_cancel₀ hpos1]
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.2 ⟨2, fun k hk => hlow k hk⟩
  · refine eventually_atTop.2 ⟨2, fun k hk => (alpha_lt_one hk).le⟩

end Combinatorics

section BlockCoding

def q9 (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  (Finset.univ : Finset (Fin (2 * k))).powersetCard (k - 1)

def q10 (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  (Finset.univ : Finset (Fin (2 * k))).powersetCard (k + 1)

lemma q11 (k : ℕ) : (q9 k).card = M k := by
  dsimp [q9, M]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma q12 {k : ℕ} (hk : 2 ≤ k) : (q10 k).card = M k := by
  dsimp [q10, M]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h := Nat.choose_symm (by omega : k - 1 ≤ 2 * k)
  rw [show 2 * k - (k - 1) = k + 1 by omega] at h
  exact h

noncomputable def q13 (k : ℕ) : Fin (M k) ≃ q9 k :=
  (Fintype.equivFinOfCardEq (by simp [q11 k])).symm

noncomputable def q14 {k : ℕ} (hk : 2 ≤ k) : Fin (M k) ≃ q10 k :=
  (Fintype.equivFinOfCardEq (by simp [q12 hk])).symm

def q15 (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (j + 1), 10 ^ r

lemma cumulBlocks_zero : q15 0 = 1 := by simp [q15]

lemma q17 (j : ℕ) :
    q15 (j + 1) = q15 j + 10 ^ (j + 1) := by
  simp [q15, Finset.sum_range_succ]

lemma q18 : StrictMono q15 := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [q17]
  have : 0 < 10 ^ (j + 1) := by positivity
  omega

lemma q19 (j : ℕ) : j + 1 ≤ q15 j := by
  induction j with
  | zero => simp [q15]
  | succ j ih =>
    rw [q17]
    have : 1 ≤ 10 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

lemma q20 (j : ℕ) : 9 * q15 j < 10 ^ (j + 1) := by
  induction j with
  | zero => norm_num [q15]
  | succ j ih =>
    rw [q17]
    have hpow : 10 ^ (j + 2) = 10 * 10 ^ (j + 1) := by ring
    omega

def q21 (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j => q15 j ≤ n)).card

lemma q22 {n j : ℕ} (hj0 : j = 0 ∧ n < q15 0 ∨
    ∃ j', j = j' + 1 ∧ q15 j' ≤ n ∧ n < q15 (j' + 1)) :
    q21 n = j := by
  have hfilt : (Finset.range (n + 1)).filter (fun r => q15 r ≤ n) = Finset.range j := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hj0 with ⟨rfl, hn0⟩ | ⟨j', rfl, hlo, hhi⟩
    · constructor
      · rintro ⟨_, hle⟩
        have hle0 := q18.monotone (Nat.zero_le r) |>.trans hle
        omega
      · intro hr; simp at hr
    · constructor
      · rintro ⟨_, hle⟩
        by_contra hnot
        have hge : j' + 1 ≤ r := by omega
        have h1 := q18.monotone hge
        omega
      · intro hr
        have hle_j : r ≤ j' := by omega
        have h1 := (q18.monotone hle_j).trans hlo
        have h2 := q19 r
        omega
  dsimp [q21]
  rw [hfilt, Finset.card_range]

lemma q23 {j n : ℕ}
    (hlo : q15 j ≤ n) (hhi : n < q15 (j + 1)) :
    q21 n = j + 1 :=
  q22 (Or.inr ⟨j, rfl, hlo, hhi⟩)

noncomputable def q24 (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    Fin (2 * k) → Bool :=
  if q21 n % 2 = 0 then
    fun d => decide (d ∈ (q13 k c).1)
  else
    fun d => decide (d ∈ (q14 hk c).1)

lemma q25 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Function.Injective (q24 k hk n) := by
  intro c₁ c₂ h
  dsimp [q24] at h
  split_ifs at h with hpar
  · apply (q13 k).injective
    apply Subtype.ext
    ext d
    have := congrFun h d
    simpa [decide_eq_decide] using this
  · apply (q14 hk).injective
    apply Subtype.ext
    ext d
    have := congrFun h d
    simpa [decide_eq_decide] using this

lemma q26 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    (Finset.univ.filter (fun d => q24 k hk n c d = true)).card =
      if q21 n % 2 = 0 then k - 1 else k + 1 := by
  dsimp [q24]
  split_ifs with hpar
  · have hmem := (q13 k c).2
    dsimp [q9] at hmem
    have hcard := (Finset.mem_powersetCard.mp hmem).2
    have heq : Finset.univ.filter (fun d => decide (d ∈ (q13 k c).1) = true) =
        (q13 k c).1 := by
      ext d
      simp
    rw [heq]
    exact hcard
  · have hmem := (q14 hk c).2
    dsimp [q10] at hmem
    have hcard := (Finset.mem_powersetCard.mp hmem).2
    have heq : Finset.univ.filter (fun d => decide (d ∈ (q14 hk c).1) = true) =
        (q14 hk c).1 := by
      ext d
      simp
    rw [heq]
    exact hcard

lemma q27 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    ∃ d : Fin (2 * k), q24 k hk n c d = true := by
  have hc := q26 hk n c
  have hpos : 0 < (Finset.univ.filter (fun d => q24 k hk n c d = true)).card := by
    rw [hc]
    split_ifs <;> omega
  rcases Finset.card_pos.mp hpos with ⟨d, hd⟩
  exact ⟨d, (Finset.mem_filter.mp hd).2⟩

lemma q28 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    ∃ d : Fin (2 * k), q24 k hk n c d = false := by
  have hc := q26 hk n c
  have hlt : (Finset.univ.filter (fun d => q24 k hk n c d = true)).card <
      (Finset.univ : Finset (Fin (2 * k))).card := by
    rw [hc, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> omega
  by_contra hno
  push Not at hno
  have hsub : (Finset.univ : Finset (Fin (2 * k))) ⊆
      Finset.univ.filter (fun d => q24 k hk n c d = true) := by
    intro d _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases h : q24 k hk n c d
    · exact absurd h (hno d)
    · rfl
  have hle := Finset.card_le_card hsub
  omega

noncomputable def q29 (k : ℕ) (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (m : ℕ) : Bool :=
  q24 k hk (m / (2 * k)) (ω (m / (2 * k))) ⟨m % (2 * k), Nat.mod_lt m (by omega)⟩

lemma q30 {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) :
    (∑ d ∈ Finset.range (2 * k), if q29 k hk ω (2 * k * n + d) then (1 : ℝ) else 0) =
      if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
  have hsum : (∑ d ∈ Finset.range (2 * k), if q29 k hk ω (2 * k * n + d) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun d : Fin (2 * k) => q24 k hk n (ω n) d = true)).card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun d =>
      if q29 k hk ω (2 * k * n + d) then (1 : ℝ) else 0)]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hdiv : (2 * k * n + d.1) / (2 * k) = n := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.2, Nat.zero_add]
    have hmod : (2 * k * n + d.1) % (2 * k) = d.1 := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.2]
    have hbit : q29 k hk ω (2 * k * n + d.1) = q24 k hk n (ω n) d := by
      dsimp [q29]
      have hf : (⟨(2 * k * n + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
        Fin.ext hmod
      simp only [hdiv, hf]
    rw [hbit]
    cases q24 k hk n (ω n) d <;> simp
  rw [hsum, q26 hk n (ω n)]
  split_ifs <;> rfl

lemma q31 {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (N : ℕ) :
    (∑ i ∈ Finset.range (2 * k * N), if q29 k hk ω i then (1 : ℝ) else 0) =
      ∑ n ∈ Finset.range N, if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih, q30 hk ω N]

lemma q32 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((k - 1 : ℕ) : ℝ) ≤ (if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ∧
      (if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
  split_ifs
  · exact ⟨le_rfl, by exact_mod_cast (by omega : k - 1 ≤ k + 1)⟩
  · exact ⟨by exact_mod_cast (by omega : k - 1 ≤ k + 1), le_rfl⟩

lemma digitsOf_mem_X {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) :
    binaryValue (q29 k hk ω) ∈ nonConvergentDigitSet := by
  refine ⟨q29 k hk ω, rfl, ?_⟩
  let a := q29 k hk ω
  have hfreq_bd : ∀ n : ℕ, 0 ≤ digitFreq a n ∧ digitFreq a n ≤ 1 := by
    intro n
    dsimp [digitFreq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · constructor
      · positivity
      · have hle : (∑ i ∈ Finset.range n, if a i then (1 : ℝ) else 0) ≤ n := by
          calc ∑ i ∈ Finset.range n, (if a i then (1 : ℝ) else 0)
              ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
            _ = n := by simp
        exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr hle
  have hbd_inf : IsBoundedUnder (· ≥ ·) atTop (digitFreq a) :=
    ⟨(0 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun n => (hfreq_bd n).1)⟩
  have hbd_sup : IsBoundedUnder (· ≤ ·) atTop (digitFreq a) :=
    ⟨(1 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun n => (hfreq_bd n).2)⟩
  have heven : ∃ᶠ n in atTop, digitFreq a n ≤ (5 * (k : ℝ) - 4) / (10 * (k : ℝ)) := by
    rw [frequently_atTop]
    intro N
    let m := N + 1
    let j := 2 * m - 1
    let T := q15 j
    let L := 10 ^ (j + 1)
    let Ntot := T + L
    have hNtot : Ntot = q15 (2 * m) := by
      dsimp [Ntot, T, L]
      rw [show 2 * m = j + 1 by omega, q17]
    refine ⟨2 * k * Ntot, ?_, ?_⟩
    · have hj : j + 1 ≤ T := q19 j
      have hm_le : N ≤ T := by dsimp [j, m] at hj; omega
      have hle_tot : N ≤ Ntot := hm_le.trans (Nat.le_add_right T L)
      have hk1 : 1 ≤ 2 * k := by omega
      calc N ≤ Ntot := hle_tot
        _ = 1 * Ntot := (one_mul _).symm
        _ ≤ (2 * k) * Ntot := Nat.mul_le_mul_right _ hk1
    dsimp [digitFreq]
    rw [q31 hk ω Ntot]
    have hsplit : ∑ n ∈ Finset.range Ntot,
        (if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.range T, if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico T (T + L),
          if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
      rw [show Ntot = T + L from rfl, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right T L)]
    rw [hsplit]
    have hhead : (∑ n ∈ Finset.range T,
        if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      calc _ ≤ ∑ _ ∈ Finset.range T, ((k + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun n _ => (q32 hk n).2
        _ = (T : ℝ) * ((k + 1 : ℕ) : ℝ) := by simp; ring
    have htail : (∑ n ∈ Finset.Ico T (T + L),
        if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (L : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico T (T + L),
          (if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
            ((k - 1 : ℕ) : ℝ) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hhi : n < q15 (j + 1) := by
          rw [q17]; exact hn.2
        have hm := q23 hn.1 hhi
        rw [hm, show j + 1 = 2 * m by omega]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, nsmul_eq_mul]
    have hnum_le : (∑ n ∈ Finset.range T,
        if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        (∑ n ∈ Finset.Ico T (T + L),
          if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) * ((k + 1 : ℕ) : ℝ) + (L : ℝ) * ((k - 1 : ℕ) : ℝ) := add_le_add hhead htail.le
    have h9 : (9 : ℝ) * (T : ℝ) ≤ (L : ℝ) := by
      have := (q20 j).le
      exact_mod_cast this
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      exact_mod_cast (rfl : k - 1 = k - 1)
    have hkp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hden_pos : (0 : ℝ) < (2 * k * Ntot : ℕ) := by
      have hLpos : 0 < L := by dsimp [L]; positivity
      have hNpos : 0 < Ntot := Nat.add_pos_right T hLpos
      have hkpos : 0 < k := by omega
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) hkpos) hNpos
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hcastN : ((2 * k * Ntot : ℕ) : ℝ) = 2 * (k : ℝ) * ((T : ℝ) + (L : ℝ)) := by
      push_cast [Ntot]; ring
    rw [hcastN]
    calc ((∑ n ∈ Finset.range T, if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Ico T (T + L), if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) *
          (10 * (k : ℝ))
        ≤ ((T : ℝ) * ((k + 1 : ℕ) : ℝ) + (L : ℝ) * ((k - 1 : ℕ) : ℝ)) * (10 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = ((T : ℝ) * ((k : ℝ) + 1) + (L : ℝ) * ((k : ℝ) - 1)) * (10 * (k : ℝ)) := by
          rw [hkm1, hkp1]
      _ ≤ (5 * (k : ℝ) - 4) * (2 * (k : ℝ) * ((T : ℝ) + (L : ℝ))) := by nlinarith
  have hodd : ∃ᶠ n in atTop, (5 * (k : ℝ) + 4) / (10 * (k : ℝ)) ≤ digitFreq a n := by
    rw [frequently_atTop]
    intro N
    let j := 2 * N
    let T := q15 j
    let L := 10 ^ (j + 1)
    let Ntot := T + L
    refine ⟨2 * k * Ntot, ?_, ?_⟩
    · have hj : j + 1 ≤ T := q19 j
      have hn_le : N ≤ T := by dsimp [j] at hj; omega
      have hle_tot : N ≤ Ntot := hn_le.trans (Nat.le_add_right T L)
      have hk1 : 1 ≤ 2 * k := by omega
      calc N ≤ Ntot := hle_tot
        _ = 1 * Ntot := (one_mul _).symm
        _ ≤ (2 * k) * Ntot := Nat.mul_le_mul_right _ hk1
    dsimp [digitFreq]
    rw [q31 hk ω Ntot]
    have hsplit : ∑ n ∈ Finset.range Ntot,
        (if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.range T, if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico T (T + L),
          if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
      rw [show Ntot = T + L from rfl, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right T L)]
    rw [hsplit]
    have hhead : (T : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.range T,
          if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
      calc (T : ℝ) * ((k - 1 : ℕ) : ℝ) = ∑ _ ∈ Finset.range T, ((k - 1 : ℕ) : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun n _ => (q32 hk n).1
    have htail : (∑ n ∈ Finset.Ico T (T + L),
        if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (L : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico T (T + L),
          (if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
            ((k + 1 : ℕ) : ℝ) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hhi : n < q15 (j + 1) := by
          rw [q17]; exact hn.2
        have hm := q23 hn.1 hhi
        rw [hm]
        have hmod : (j + 1) % 2 ≠ 0 := by omega
        rw [if_neg hmod]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, nsmul_eq_mul]
    have hnum_ge : (T : ℝ) * ((k - 1 : ℕ) : ℝ) + (L : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        (∑ n ∈ Finset.range T,
          if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        (∑ n ∈ Finset.Ico T (T + L),
          if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) := add_le_add hhead htail.ge
    have h9 : (9 : ℝ) * (T : ℝ) ≤ (L : ℝ) := by
      have := (q20 j).le
      exact_mod_cast this
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      exact_mod_cast (rfl : k - 1 = k - 1)
    have hkp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hden_pos : (0 : ℝ) < (2 * k * Ntot : ℕ) := by
      have hLpos : 0 < L := by dsimp [L]; positivity
      have hNpos : 0 < Ntot := Nat.add_pos_right T hLpos
      have hkpos : 0 < k := by omega
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) hkpos) hNpos
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hcastN : ((2 * k * Ntot : ℕ) : ℝ) = 2 * (k : ℝ) * ((T : ℝ) + (L : ℝ)) := by
      push_cast [Ntot]; ring
    rw [hcastN]
    calc (5 * (k : ℝ) + 4) * (2 * (k : ℝ) * ((T : ℝ) + (L : ℝ)))
        ≤ (10 * (k : ℝ)) * ((T : ℝ) * ((k : ℝ) - 1) + (L : ℝ) * ((k : ℝ) + 1)) := by nlinarith
      _ = (10 * (k : ℝ)) * ((T : ℝ) * ((k - 1 : ℕ) : ℝ) + (L : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          rw [hkm1, hkp1]
      _ ≤ (10 * (k : ℝ)) * ((∑ n ∈ Finset.range T,
            if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Ico T (T + L),
            if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hnum_ge (by positivity)
      _ = ((∑ n ∈ Finset.range T,
            if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Ico T (T + L),
            if q21 n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) * (10 * (k : ℝ)) :=
          mul_comm _ _
  have hliminf := Filter.liminf_le_of_frequently_le heven hbd_inf
  have hlimsup := Filter.le_limsup_of_frequently_le hodd hbd_sup
  have hkpos : (0 : ℝ) < 10 * (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hstrict : (5 * (k : ℝ) - 4) / (10 * (k : ℝ)) < (5 * (k : ℝ) + 4) / (10 * (k : ℝ)) := by
    rw [div_lt_div_iff_of_pos_right hkpos]
    linarith
  exact lt_of_le_of_lt hliminf (lt_of_lt_of_le hstrict hlimsup)

end BlockCoding

section BinaryAnalysis

noncomputable def evalK (k : ℕ) (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) : ℝ :=
  binaryValue (q29 k hk ω)

lemma q35 : Summable (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + 1)) := by
  have hgeom : Summable (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact hgeom.comp_injective (fun a b h => by omega)

lemma q36 : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1)) = 1 := by
  have hgeom : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hshift : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1)) = (2 : ℝ)⁻¹ * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [hshift, hgeom]
  norm_num

lemma q37 (N : ℕ) :
    (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (N + m + 1)) = (2 : ℝ)⁻¹ ^ N := by
  have h : (fun m : ℕ => (2 : ℝ)⁻¹ ^ (N + m + 1)) =
      fun m => (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) := by
    ext m; ring
  rw [h, tsum_mul_left, q36, mul_one]

lemma q38 (a : ℕ → Bool) :
    Summable (fun m : ℕ => if a m then (2 : ℝ)⁻¹ ^ (m + 1) else 0) :=
  Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
    (fun m => by split_ifs <;> [exact le_rfl; positivity]) q35

lemma q39 {k : ℕ} (hk : 2 ≤ k) : Continuous (evalK k hk) := by
  refine continuous_tsum ?_ q35 ?_
  · intro m
    let f : Fin (M k) → ℝ := fun c =>
      if q24 k hk (m / (2 * k)) c ⟨m % (2 * k), Nat.mod_lt m (by omega)⟩
      then (2 : ℝ)⁻¹ ^ (m + 1) else 0
    have hf : Continuous f := continuous_of_discreteTopology
    exact hf.comp (continuous_apply (m / (2 * k)))
  · intro m ω
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> [exact le_rfl; positivity]

lemma evalK_mem_Icc {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) :
    evalK k hk ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun m => by split_ifs <;> positivity, ?_⟩
  calc evalK k hk ω ≤ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) :=
        Summable.tsum_le_tsum (fun m => by split_ifs <;> [exact le_rfl; positivity])
          (q38 _) q35
    _ = 1 := q36

noncomputable def q41 {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * k * n), if q29 k hk ω i then 2 ^ (2 * k * n - 1 - i) else 0

noncomputable def q42 {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) : ℝ :=
  ∑' m : ℕ, if q29 k hk ω (2 * k * n + m) then (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) else 0

lemma q43 {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) :
    evalK k hk ω = (q41 hk ω n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + q42 hk ω n := by
  dsimp [evalK, binaryValue, q42]
  rw [← Summable.sum_add_tsum_nat_add (2 * k * n) (q38 (q29 k hk ω))]
  congr 1
  · dsimp [q41]
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    split_ifs
    · have hexp : 2 * k * n = (2 * k * n - 1 - i) + (i + 1) := by omega
      push_cast
      symm
      calc (2 : ℝ) ^ (2 * k * n - 1 - i) * (2 : ℝ)⁻¹ ^ (2 * k * n)
          = (2 : ℝ) ^ (2 * k * n - 1 - i) *
              ((2 : ℝ)⁻¹ ^ (2 * k * n - 1 - i) * (2 : ℝ)⁻¹ ^ (i + 1)) := by
            rw [← pow_add, ← hexp]
        _ = ((2 : ℝ) ^ (2 * k * n - 1 - i) * (2 : ℝ)⁻¹ ^ (2 * k * n - 1 - i)) *
              (2 : ℝ)⁻¹ ^ (i + 1) := by ring
        _ = 1 * (2 : ℝ)⁻¹ ^ (i + 1) := by rw [← mul_pow]; norm_num
        _ = (2 : ℝ)⁻¹ ^ (i + 1) := one_mul _
    · simp
  · refine tsum_congr fun m => ?_
    simp [Nat.add_comm m (2 * k * n)]

lemma q44 {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) :
    0 < q42 hk ω n ∧ q42 hk ω n < (2 : ℝ)⁻¹ ^ (2 * k * n) := by
  have hs_tail : Summable (fun m : ℕ =>
      if q29 k hk ω (2 * k * n + m) then (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) else 0) :=
    (q38 (q29 k hk ω)).comp_injective (fun a b h => by omega)
  have hs_pow : Summable (fun m : ℕ => (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1)) :=
    q35.comp_injective (fun a b h => by omega)
  have hbit (d : Fin (2 * k)) :
      q29 k hk ω (2 * k * n + d.1) = q24 k hk n (ω n) d := by
    have hdiv : (2 * k * n + d.1) / (2 * k) = n := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.2, Nat.zero_add]
    have hmod : (2 * k * n + d.1) % (2 * k) = d.1 := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.2]
    dsimp [q29]
    have hf : (⟨(2 * k * n + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
      Fin.ext hmod
    simp only [hdiv, hf]
  constructor
  · obtain ⟨d₁, hd₁⟩ := q27 hk n (ω n)
    have hdig1 : q29 k hk ω (2 * k * n + d₁.1) = true := (hbit d₁).trans hd₁
    have hle : (2 : ℝ)⁻¹ ^ (2 * k * n + d₁.1 + 1) ≤ q42 hk ω n := by
      have hterm := Summable.le_tsum hs_tail d₁.1 (fun m _ => by split_ifs <;> positivity)
      dsimp [q42]
      simpa [hdig1] using hterm
    exact lt_of_lt_of_le (by positivity) hle
  · obtain ⟨d₀, hd₀⟩ := q28 hk n (ω n)
    have hdig0 : q29 k hk ω (2 * k * n + d₀.1) = false := (hbit d₀).trans hd₀
    let rem : ℕ → ℝ := fun m =>
      if q29 k hk ω (2 * k * n + m) then 0 else (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1)
    have hs_rem : Summable rem :=
      Summable.of_nonneg_of_le (fun m => by dsimp [rem]; split_ifs <;> positivity)
        (fun m => by dsimp [rem]; split_ifs <;> [positivity; exact le_rfl]) hs_pow
    have hadd : (fun m : ℕ =>
        (if q29 k hk ω (2 * k * n + m) then (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) else 0) + rem m) =
        fun m => (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) := by
      ext m; dsimp [rem]; split_ifs <;> ring
    have hsum_eq : q42 hk ω n + ∑' m : ℕ, rem m = (2 : ℝ)⁻¹ ^ (2 * k * n) := by
      dsimp [q42]
      rw [← hs_tail.tsum_add hs_rem, hadd, q37]
    have hrem_pos : 0 < ∑' m : ℕ, rem m := by
      have hterm := Summable.le_tsum hs_rem d₀.1 (fun m _ => by dsimp [rem]; split_ifs <;> positivity)
      have h0 : rem d₀.1 = (2 : ℝ)⁻¹ ^ (2 * k * n + d₀.1 + 1) := by simp [rem, hdig0]
      rw [h0] at hterm
      exact lt_of_lt_of_le (by positivity) hterm
    linarith

lemma q45 {k : ℕ} (hk : 2 ≤ k) {ω ω' : ℕ → Fin (M k)} {n : ℕ}
    (hpref : ∀ i < n, ω' i = ω i) :
    dist (evalK k hk ω') (evalK k hk ω) < (2 : ℝ)⁻¹ ^ (2 * k * n) := by
  have hp_eq : q41 hk ω' n = q41 hk ω n := by
    dsimp [q41]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hdiv : i / (2 * k) < n := Nat.div_lt_of_lt_mul (by linarith)
    simp only [q29, hpref (i / (2 * k)) hdiv]
    rfl
  rw [Real.dist_eq, q43 hk ω' n, q43 hk ω n, hp_eq]
  have ⟨h1, h2⟩ := q44 hk ω' n
  have ⟨h3, h4⟩ := q44 hk ω n
  rw [abs_sub_lt_iff]
  constructor <;> linarith

lemma q46 {N : ℕ} (b₁ b₂ : ℕ → Bool)
    (h : (∑ i ∈ Finset.range N, if b₁ i then 2 ^ (N - 1 - i) else 0) =
      ∑ i ∈ Finset.range N, if b₂ i then 2 ^ (N - 1 - i) else 0) :
    ∀ i < N, b₁ i = b₂ i := by
  by_contra hne
  push Not at hne
  let S := (Finset.range N).filter (fun i => b₁ i ≠ b₂ i)
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi, hneq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hneq⟩⟩
  let i₀ := S.min' hSne
  have hi₀_mem := S.min'_mem hSne
  rw [Finset.mem_filter, Finset.mem_range] at hi₀_mem
  have hagree : ∀ i < i₀, b₁ i = b₂ i := by
    intro i hi
    by_contra hdiff
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdiff⟩
    have := S.min'_le i himem
    omega
  have hsplit (b : ℕ → Bool) :
      (∑ i ∈ Finset.range N, if b i then 2 ^ (N - 1 - i) else 0) =
      (∑ i ∈ Finset.range i₀, if b i then 2 ^ (N - 1 - i) else 0) +
      (if b i₀ then 2 ^ (N - 1 - i₀) else 0) +
      ∑ i ∈ Finset.Ico (i₀ + 1) N, if b i then 2 ^ (N - 1 - i) else 0 := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : i₀ + 1 ≤ N), Finset.sum_range_succ]
  rw [hsplit b₁, hsplit b₂] at h
  have hpre : (∑ i ∈ Finset.range i₀, if b₁ i then 2 ^ (N - 1 - i) else 0) =
      ∑ i ∈ Finset.range i₀, if b₂ i then 2 ^ (N - 1 - i) else 0 :=
    Finset.sum_congr rfl fun i hi => by simp [hagree i (Finset.mem_range.mp hi)]
  rw [hpre, add_assoc, add_assoc] at h
  replace h := add_left_cancel h
  have htail_lt (b : ℕ → Bool) :
      (∑ i ∈ Finset.Ico (i₀ + 1) N, if b i then 2 ^ (N - 1 - i) else 0) < 2 ^ (N - 1 - i₀) := by
    calc _ ≤ ∑ i ∈ Finset.Ico (i₀ + 1) N, 2 ^ (N - 1 - i) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = ∑ j ∈ Finset.range (N - 1 - i₀), 2 ^ j := by
          refine Finset.sum_bij (fun i _ => N - 1 - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            rw [Finset.mem_Ico] at ha hb
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            refine ⟨N - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
      _ = 2 ^ (N - 1 - i₀) - 1 := by
          have hgeom (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              omega
          exact hgeom (N - 1 - i₀)
      _ < 2 ^ (N - 1 - i₀) := Nat.sub_lt (by positivity) Nat.one_pos
  cases hb1 : b₁ i₀ <;> cases hb2 : b₂ i₀
  · exact absurd (hb1.trans hb2.symm) hi₀_mem.2
  · have hlt := htail_lt b₁
    rw [hb1, hb2] at h
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
    omega
  · have hlt := htail_lt b₂
    rw [hb1, hb2] at h
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
    omega
  · exact absurd (hb1.trans hb2.symm) hi₀_mem.2

lemma q47 {k : ℕ} (hk : 2 ≤ k) {n : ℕ} {ω₁ ω₂ : ℕ → Fin (M k)}
    (h : q41 hk ω₁ n = q41 hk ω₂ n) : ∀ i < n, ω₁ i = ω₂ i := by
  have hdig := q46 (q29 k hk ω₁) (q29 k hk ω₂) h
  intro i hi
  apply q25 hk i
  ext d
  have hd : 2 * k * i + d.1 < 2 * k * n := by
    have : d.1 < 2 * k := d.2
    nlinarith
  have h1 := hdig (2 * k * i + d.1) hd
  have hdiv : (2 * k * i + d.1) / (2 * k) = i := by
    rw [Nat.add_comm (2 * k * i) d.1, Nat.mul_comm (2 * k) i,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.2, Nat.zero_add]
  have hmod : (2 * k * i + d.1) % (2 * k) = d.1 := by
    rw [Nat.add_comm (2 * k * i) d.1, Nat.mul_comm (2 * k) i,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.2]
  have hbit : q29 k hk ω₁ (2 * k * i + d.1) = q24 k hk i (ω₁ i) d := by
    dsimp [q29]
    have hf : (⟨(2 * k * i + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
      Fin.ext hmod
    simp only [hdiv, hf]
  have hbit2 : q29 k hk ω₂ (2 * k * i + d.1) = q24 k hk i (ω₂ i) d := by
    dsimp [q29]
    have hf : (⟨(2 * k * i + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
      Fin.ext hmod
    simp only [hdiv, hf]
  rw [← hbit, ← hbit2]
  exact h1

lemma q48 {k : ℕ} (hk : 2 ≤ k) {ω ω' : ℕ → Fin (M k)}
    {n : ℕ} (hd : dist (evalK k hk ω') (evalK k hk ω) < (2 : ℝ)⁻¹ ^ (2 * k * n)) :
    |(q41 hk ω' n : ℤ) - (q41 hk ω n : ℤ)| ≤ 1 := by
  rw [Real.dist_eq, q43 hk ω' n, q43 hk ω n] at hd
  have ⟨h1, h2⟩ := q44 hk ω' n
  have ⟨h3, h4⟩ := q44 hk ω n
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * k * n) := by positivity
  have hlt2 : |(q41 hk ω' n : ℝ) - (q41 hk ω n : ℝ)| < 2 := by
    have hmul : |(q41 hk ω' n : ℝ) - (q41 hk ω n : ℝ)| * (2 : ℝ)⁻¹ ^ (2 * k * n) <
        2 * (2 : ℝ)⁻¹ ^ (2 * k * n) := by
      conv_lhs => rw [← abs_of_pos hpow_pos, ← abs_mul]
      have heq : ((q41 hk ω' n : ℝ) - (q41 hk ω n : ℝ)) * (2 : ℝ)⁻¹ ^ (2 * k * n) =
          ((q41 hk ω' n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + q42 hk ω' n -
            ((q41 hk ω n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + q42 hk ω n)) +
            (q42 hk ω n - q42 hk ω' n) := by ring
      rw [heq]
      have htail_abs : |q42 hk ω n - q42 hk ω' n| < (2 : ℝ)⁻¹ ^ (2 * k * n) := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith
      calc _ ≤ |((q41 hk ω' n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + q42 hk ω' n -
              ((q41 hk ω n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + q42 hk ω n))| +
            |q42 hk ω n - q42 hk ω' n| := abs_add_le _ _
        _ < (2 : ℝ)⁻¹ ^ (2 * k * n) + (2 : ℝ)⁻¹ ^ (2 * k * n) := add_lt_add hd htail_abs
        _ = 2 * (2 : ℝ)⁻¹ ^ (2 * k * n) := by ring
    exact lt_of_mul_lt_mul_right hmul hpow_pos.le
  have hlt2Z : |(q41 hk ω' n : ℤ) - (q41 hk ω n : ℤ)| < 2 := by
    exact_mod_cast hlt2
  omega

end BinaryAnalysis

section MeasureAndRegularity

noncomputable def q49 (k : ℕ) : Measure (Fin (M k)) :=
  ((M k : ℝ≥0∞)⁻¹) • Measure.count

lemma q50 {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (q49 k) := by
  refine ⟨?_⟩
  dsimp [q49]
  rw [Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
  have hne0 : (M k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos hk).ne'
  have hnetop : (M k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.inv_mul_cancel hne0 hnetop

noncomputable def nu (k : ℕ) (hk : 2 ≤ k) : Measure (ℕ → Fin (M k)) :=
  let _ : IsProbabilityMeasure (q49 k) := q50 hk
  Measure.infinitePi (fun _ => q49 k)

lemma q52 {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (nu k hk) := by
  let _ : IsProbabilityMeasure (q49 k) := q50 hk
  dsimp [nu]
  infer_instance

noncomputable def mu (k : ℕ) (hk : 2 ≤ k) : Measure ℝ :=
  (nu k hk).map (evalK k hk)

lemma isProbabilityMeasure_mu {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (mu k hk) := by
  let _ : IsProbabilityMeasure (nu k hk) := q52 hk
  exact Measure.isProbabilityMeasure_map (q39 hk).measurable.aemeasurable

def cyl (k : ℕ) (n : ℕ) (p : Fin n → Fin (M k)) : Set (ℕ → Fin (M k)) :=
  (Finset.range n : Set ℕ).pi fun i =>
    if hi : i < n then {p ⟨i, hi⟩} else Set.univ

lemma q56 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (p : Fin n → Fin (M k)) :
    nu k hk (cyl k n p) = (M k : ℝ≥0∞)⁻¹ ^ n := by
  let _ : IsProbabilityMeasure (q49 k) := q50 hk
  dsimp [nu, cyl]
  rw [Measure.infinitePi_pi _ (fun i _ => by
    split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ)]
  have hterm : ∀ i ∈ Finset.range n,
      q49 k (if hi : i < n then {p ⟨i, hi⟩} else Set.univ) = (M k : ℝ≥0∞)⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dif_pos hi]
    dsimp [q49]
    rw [Measure.count_singleton, mul_one]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

lemma q57 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((2 : ℝ)⁻¹ ^ (2 * k * n)) ^ alpha k = (M k : ℝ)⁻¹ ^ n := by
  have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ (2 * k * n) := by positivity
  rw [Real.rpow_def_of_pos hpow_pos, Real.log_pow, Real.log_inv]
  have hexp : (((2 * k * n : ℕ) : ℝ) * -Real.log 2) * alpha k =
      ((n : ℝ) * (-Real.log (M k))) := by
    dsimp [alpha]
    push_cast
    field_simp
  rw [hexp, show (n : ℝ) * (-Real.log (M k)) = Real.log (M k : ℝ)⁻¹ * (n : ℝ) by
      rw [Real.log_inv]; ring, ← Real.rpow_def_of_pos (inv_pos.mpr hMpos), Real.rpow_natCast]

lemma q58 {k : ℕ} (hk : 2 ≤ k) :
    ((2 : ℝ) ^ (2 * k)) ^ alpha k = (M k : ℝ) := by
  have h := q57 hk 1
  rw [pow_one, mul_one, inv_pow, Real.inv_rpow (by positivity), inv_inj] at h
  exact h

lemma mu_ball_lower {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k))
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ENNReal.ofReal ((M k : ℝ)⁻¹ * r ^ alpha k) ≤ mu k hk (Metric.ball (evalK k hk ω) r) := by
  have hpow_tend : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ (2 * k * n)) atTop (𝓝 0) := by
    have h2 : (2 : ℝ)⁻¹ ^ (2 * k) < 1 := by
      rw [inv_pow]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
    simpa [pow_mul] using h
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (2 * k * n) < r :=
    (hpow_tend.eventually (gt_mem_nhds hr.1)).exists
  classical
  let n := Nat.find hex
  have hn_lt : (2 : ℝ)⁻¹ ^ (2 * k * n) < r := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero, pow_zero] at hn_lt
    linarith [hr.2]
  have hn1_ge : r ≤ (2 : ℝ)⁻¹ ^ (2 * k * (n - 1)) := by
    have := Nat.find_min hex (by omega : n - 1 < n)
    linarith
  let p : Fin n → Fin (M k) := fun i => ω i.1
  have hsub : cyl k n p ⊆ evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r := by
    intro ω' hω'
    rw [Set.mem_preimage, Metric.mem_ball]
    have hpref : ∀ i < n, ω' i = ω i := by
      intro i hi
      have hmem := hω' i (Finset.mem_range.mpr hi)
      dsimp only at hmem
      rw [dif_pos hi, Set.mem_singleton_iff] at hmem
      exact hmem
    exact (q45 hk hpref).trans hn_lt
  have hmeas_ball : MeasurableSet (Metric.ball (evalK k hk ω) r) :=
    Metric.isOpen_ball.measurableSet
  calc ENNReal.ofReal ((M k : ℝ)⁻¹ * r ^ alpha k)
      ≤ ENNReal.ofReal ((M k : ℝ)⁻¹ ^ n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hstep : (2 : ℝ)⁻¹ ^ (2 * k) * r ≤ (2 : ℝ)⁻¹ ^ (2 * k * n) := by
          calc (2 : ℝ)⁻¹ ^ (2 * k) * r
              ≤ (2 : ℝ)⁻¹ ^ (2 * k) * (2 : ℝ)⁻¹ ^ (2 * k * (n - 1)) :=
                mul_le_mul_of_nonneg_left hn1_ge (by positivity)
            _ = (2 : ℝ)⁻¹ ^ (2 * k * n) := by
                rw [← pow_add]
                congr 1
                calc 2 * k + 2 * k * (n - 1) = 2 * k * (1 + (n - 1)) := by ring
                  _ = 2 * k * n := by rw [Nat.add_sub_cancel' hn_pos]
        have hal := Real.rpow_le_rpow (mul_nonneg (by positivity) hr.1.le) hstep (alpha_pos hk).le
        rw [Real.mul_rpow (by positivity) hr.1.le, q57 hk n] at hal
        have hal1 : ((2 : ℝ)⁻¹ ^ (2 * k)) ^ alpha k = (M k : ℝ)⁻¹ := by
          simpa using q57 hk 1
        rwa [hal1] at hal
    _ = (M k : ℝ≥0∞)⁻¹ ^ n := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast M_pos hk),
          ENNReal.ofReal_natCast]
    _ = nu k hk (cyl k n p) := (q56 hk n p).symm
    _ ≤ nu k hk (evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r) := measure_mono hsub
    _ = mu k hk (Metric.ball (evalK k hk ω) r) := by
        dsimp [mu]
        rw [Measure.map_apply (q39 hk).measurable hmeas_ball]

lemma mu_ball_upper {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k))
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    mu k hk (Metric.ball (evalK k hk ω) r) ≤ ENNReal.ofReal (3 * (M k : ℝ) * r ^ alpha k) := by
  have : IsProbabilityMeasure (mu k hk) := isProbabilityMeasure_mu hk
  by_cases hr_big : (2 : ℝ)⁻¹ ^ (2 * k) < r
  · have h1 : (1 : ℝ) ≤ (M k : ℝ) * r ^ alpha k := by
      have hal : ((2 : ℝ)⁻¹ ^ (2 * k)) ^ alpha k ≤ r ^ alpha k :=
        Real.rpow_le_rpow (by positivity) hr_big.le (alpha_pos hk).le
      have hal1 : ((2 : ℝ)⁻¹ ^ (2 * k)) ^ alpha k = (M k : ℝ)⁻¹ := by
        simpa using q57 hk 1
      rw [hal1] at hal
      have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
      calc (1 : ℝ) = (M k : ℝ) * (M k : ℝ)⁻¹ := (mul_inv_cancel₀ hMpos.ne').symm
        _ ≤ (M k : ℝ) * r ^ alpha k := mul_le_mul_of_nonneg_left hal hMpos.le
    calc mu k hk (Metric.ball (evalK k hk ω) r) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (3 * (M k : ℝ) * r ^ alpha k) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  · push Not at hr_big
    have hpow_tend : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ (2 * k * n)) atTop (𝓝 0) := by
      have h2 : (2 : ℝ)⁻¹ ^ (2 * k) < 1 := by
        rw [inv_pow]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
      simpa [pow_mul] using h
    have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (2 * k * n) < r :=
      (hpow_tend.eventually (gt_mem_nhds hr.1)).exists
    classical
    let m := Nat.find hex
    have hm_lt : (2 : ℝ)⁻¹ ^ (2 * k * m) < r := Nat.find_spec hex
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt2
      have hm_le1 : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with hm0 | hm1
      · rw [hm0, mul_zero, pow_zero] at hm_lt; linarith [hr.2]
      · rw [hm1, mul_one] at hm_lt; linarith
    let n := m - 1
    have hn_pos : 1 ≤ n := by omega
    have hr_le : r ≤ (2 : ℝ)⁻¹ ^ (2 * k * n) := by
      have := Nat.find_min hex (by omega : n < m)
      linarith
    have hsucc_lt : (2 : ℝ)⁻¹ ^ (2 * k * (n + 1)) < r := by
      rw [show n + 1 = m by omega]; exact hm_lt
    let P := q41 hk ω n
    let idxSet : Finset ℕ := (Finset.Icc (P - 1) (P + 1))
    have hcard_idx : idxSet.card ≤ 3 := by
      calc idxSet.card = (P + 1) + 1 - (P - 1) := Nat.card_Icc (P - 1) (P + 1)
        _ ≤ 3 := by omega
    let f : (Fin n → Fin (M k)) → ℕ := fun p =>
      q41 hk (fun i => if hi : i < n then p ⟨i, hi⟩ else ⟨0, M_pos hk⟩) n
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ heq
      have hagree := q47 hk heq
      ext i
      have hi := hagree i.1 i.2
      rw [dif_pos i.2, dif_pos i.2] at hi
      exact congrArg Fin.val hi
    let S : Finset (Fin n → Fin (M k)) := Finset.univ.filter (fun p => f p ∈ idxSet)
    have hcard_S : S.card ≤ 3 := by
      have himg : (S.image f).card ≤ idxSet.card :=
        Finset.card_le_card (fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          exact (Finset.mem_filter.mp hp).2)
      rw [Finset.card_image_of_injective S hf_inj] at himg
      exact himg.trans hcard_idx
    have hcover : evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r ⊆ ⋃ p ∈ S, cyl k n p := by
      intro ω' hω'
      rw [Set.mem_preimage, Metric.mem_ball] at hω'
      have hdist_lt : dist (evalK k hk ω') (evalK k hk ω) < (2 : ℝ)⁻¹ ^ (2 * k * n) :=
        lt_of_lt_of_le hω' hr_le
      have habs := abs_le.mp (q48 hk hdist_lt)
      let p' : Fin n → Fin (M k) := fun i => ω' i.1
      have hp'_eq : f p' = q41 hk ω' n := by
        dsimp [f, q41]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hdiv : i / (2 * k) < n := Nat.div_lt_of_lt_mul (by linarith)
        simp only [q29, p', dif_pos hdiv]
        rfl
      have hp'_mem : p' ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hp'_eq, Finset.mem_Icc]
        dsimp [P]
        omega
      refine Set.mem_biUnion hp'_mem fun i hi => ?_
      rw [Finset.mem_coe, Finset.mem_range] at hi
      dsimp only
      rw [dif_pos hi, Set.mem_singleton_iff]
    have hmeas_ball : MeasurableSet (Metric.ball (evalK k hk ω) r) :=
      Metric.isOpen_ball.measurableSet
    calc mu k hk (Metric.ball (evalK k hk ω) r)
        = nu k hk (evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r) := by
          dsimp [mu]; rw [Measure.map_apply (q39 hk).measurable hmeas_ball]
      _ ≤ nu k hk (⋃ p ∈ S, cyl k n p) := measure_mono hcover
      _ ≤ ∑ p ∈ S, nu k hk (cyl k n p) := measure_biUnion_finset_le S (cyl k n)
      _ = (S.card : ℝ≥0∞) * (M k : ℝ≥0∞)⁻¹ ^ n := by
          simp_rw [q56 hk n, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (M k : ℝ≥0∞)⁻¹ ^ n := by
          gcongr
          exact_mod_cast hcard_S
      _ = ENNReal.ofReal (3 * (M k : ℝ)⁻¹ ^ n) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast M_pos hk), ENNReal.ofReal_natCast]
          simp
      _ ≤ ENNReal.ofReal (3 * (M k : ℝ) * r ^ alpha k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep : (2 : ℝ)⁻¹ ^ (2 * k * n) < (2 : ℝ) ^ (2 * k) * r := by
            calc (2 : ℝ)⁻¹ ^ (2 * k * n)
                = (2 : ℝ) ^ (2 * k) * (2 : ℝ)⁻¹ ^ (2 * k * (n + 1)) := by
                  rw [mul_add, mul_one, pow_add, mul_comm ((2 : ℝ)⁻¹ ^ (2 * k * n)), ← mul_assoc]
                  have hne : (2 : ℝ) ^ (2 * k) * (2 : ℝ)⁻¹ ^ (2 * k) = 1 := by
                    rw [← mul_pow]; norm_num
                  rw [hne, one_mul]
              _ < (2 : ℝ) ^ (2 * k) * r := mul_lt_mul_of_pos_left hsucc_lt (by positivity)
          have hal := Real.rpow_le_rpow (by positivity) hstep.le (alpha_pos hk).le
          rw [q57 hk n, Real.mul_rpow (by positivity) hr.1.le,
            q58 hk] at hal
          linarith

lemma mu_range_eq_one {k : ℕ} (hk : 2 ≤ k) :
    mu k hk (Set.range (evalK k hk)) = 1 := by
  let _ : IsProbabilityMeasure (nu k hk) := q52 hk
  have hcomp : IsCompact (Set.range (evalK k hk)) :=
    isCompact_range (q39 hk)
  dsimp [mu]
  rw [Measure.map_apply (q39 hk).measurable hcomp.measurableSet,
    Set.preimage_range, measure_univ]

lemma support_mu_eq_range {k : ℕ} (hk : 2 ≤ k) :
    (mu k hk).support = Set.range (evalK k hk) := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (Set.range (evalK k hk)) :=
      (isCompact_range (q39 hk)).isClosed
    refine Measure.support_subset_of_isClosed hclosed ?_
    rw [mem_ae_iff]
    let _ : IsProbabilityMeasure (mu k hk) := isProbabilityMeasure_mu hk
    rw [measure_compl hclosed.measurableSet (measure_ne_top _ _), mu_range_eq_one hk,
      measure_univ, tsub_self]
  · rintro _ ⟨ω, rfl⟩
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro r hr
    let r' := min r 1
    have hr' : r' ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hr zero_lt_one, min_le_right _ _⟩
    have hlow := mu_ball_lower hk ω hr'
    have hpos : 0 < ENNReal.ofReal ((M k : ℝ)⁻¹ * r' ^ alpha k) := by
      rw [ENNReal.ofReal_pos]
      have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
      exact mul_pos (inv_pos.mpr hMpos) (Real.rpow_pos_of_pos hr'.1 _)
    exact lt_of_lt_of_le hpos (hlow.trans (measure_mono (Metric.ball_subset_ball (min_le_left _ _))))

lemma q63 {k : ℕ} (hk : 2 ≤ k) (x : ℝ) : mu k hk {x} = 0 := by
  by_cases hx : x ∈ (mu k hk).support
  · rw [support_mu_eq_range hk] at hx
    rcases hx with ⟨ω, rfl⟩
    rw [← nonpos_iff_eq_zero]
    have htend : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (3 * (M k : ℝ) * ((1 / ((n : ℝ) + 1)) ^ alpha k))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact htop.inv_tendsto_atTop.congr (fun n => (one_div ((n : ℝ) + 1)).symm)
      have hpow : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ alpha k) atTop (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ => x ^ alpha k) 0 :=
          Real.continuousAt_rpow_const 0 (alpha k) (Or.inr (alpha_pos hk).le)
        simpa [Function.comp_def, Real.zero_rpow (alpha_pos hk).ne'] using hc.tendsto.comp hinv
      have hmul : Tendsto (fun n : ℕ =>
          3 * (M k : ℝ) * ((1 / ((n : ℝ) + 1)) ^ alpha k)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hpow
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hmul
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n => ?_
    have hr : (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr.1))).trans
      (mu_ball_upper hk ω hr)
  · rcases Measure.notMem_support_iff_exists.mp hx with ⟨U, hU, hU0⟩
    exact measure_mono_null (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)) hU0

end MeasureAndRegularity

section MainProof

lemma q64 {k : ℕ} (hk : 2 ≤ k) :
    ((ENNReal.ofReal (3 * (M k : ℝ)))⁻¹ • mu k hk) ≤ μH[alpha k] := by
  let C : ℝ := 3 * (M k : ℝ)
  have hCpos : 0 < C := by
    have : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
    positivity
  refine Measure.le_hausdorffMeasure (alpha k) _ (1 / 2 : ℝ≥0∞) (by norm_num) fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  suffices hmu_le : mu k hk s ≤ ENNReal.ofReal C * Metric.ediam s ^ alpha k by
    calc (ENNReal.ofReal C)⁻¹ * mu k hk s
        ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Metric.ediam s ^ alpha k) :=
          mul_le_mul_of_nonneg_left hmu_le (by simp)
      _ = ((ENNReal.ofReal C)⁻¹ * ENNReal.ofReal C) * Metric.ediam s ^ alpha k :=
          (mul_assoc _ _ _).symm
      _ = 1 * Metric.ediam s ^ alpha k := by
          rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top]
      _ = Metric.ediam s ^ alpha k := one_mul _
  by_cases hne : (s ∩ (mu k hk).support).Nonempty
  · rcases hne with ⟨x, hxs, hxsupp⟩
    rw [support_mu_eq_range hk] at hxsupp
    rcases hxsupp with ⟨ω, rfl⟩
    by_cases hdiam0 : Metric.ediam s = 0
    · have hsub : s ⊆ {evalK k hk ω} := by
        intro y hy
        rw [Set.mem_singleton_iff, ← edist_eq_zero, ← nonpos_iff_eq_zero, ← hdiam0]
        exact Metric.edist_le_ediam_of_mem hy hxs
      calc mu k hk s ≤ mu k hk {evalK k hk ω} := measure_mono hsub
        _ = 0 := q63 hk _
        _ ≤ _ := by simp
    · have hdiam_pos : 0 < Metric.ediam s := pos_iff_ne_zero.mpr hdiam0
      have hdiam_le_half : (Metric.ediam s).toReal ≤ 1 / 2 := by
        have := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) hs
        simpa using this
      have hdiam_real_pos : 0 < (Metric.ediam s).toReal :=
        ENNReal.toReal_pos hdiam0 (ne_top_of_le_ne_top (by norm_num) hs)
      have hbound : ∀ m : ℕ, mu k hk s ≤
          ENNReal.ofReal (C * ((Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)) ^ alpha k) := by
        intro m
        let r : ℝ := (Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)
        have hr : r ∈ Set.Ioc (0 : ℝ) 1 := by
          constructor
          · positivity
          · have : (1 / ((m : ℝ) + 3)) ≤ 1 / 3 := by
              gcongr; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
            linarith
        have hs_ball : s ⊆ Metric.ball (evalK k hk ω) r := by
          intro y hy
          rw [Metric.mem_ball, dist_edist]
          have hle : (edist y (evalK k hk ω)).toReal ≤ (Metric.ediam s).toReal :=
            ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) hs)
              (Metric.edist_le_ediam_of_mem hy hxs)
          have hposm : 0 < 1 / ((m : ℝ) + 3) := by positivity
          linarith
        exact (measure_mono hs_ball).trans (mu_ball_upper hk ω hr)
      have htend : Tendsto (fun m : ℕ =>
          ENNReal.ofReal (C * ((Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)) ^ alpha k))
          atTop (𝓝 (ENNReal.ofReal (C * (Metric.ediam s).toReal ^ alpha k))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        refine tendsto_const_nhds.mul ?_
        refine (ContinuousAt.tendsto ((Real.continuousAt_rpow_const _ _
          (Or.inl hdiam_real_pos.ne')))).comp ?_
        have htop : Tendsto (fun m : ℕ => (m : ℝ) + 3) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [Function.comp_def, one_div] using tendsto_const_nhds.add htop.inv_tendsto_atTop
      have hlim := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
      rwa [ENNReal.ofReal_mul hCpos.le,
        ← ENNReal.ofReal_rpow_of_pos hdiam_real_pos,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) hs)] at hlim
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : s ⊆ ((mu k hk).support)ᶜ := fun y hy hy2 =>
      Set.notMem_empty y (hne ▸ ⟨hy, hy2⟩)
    rw [support_mu_eq_range hk] at hsub
    let _ : IsProbabilityMeasure (mu k hk) := isProbabilityMeasure_mu hk
    have h0 : mu k hk (Set.range (evalK k hk))ᶜ = 0 := by
      rw [measure_compl (isCompact_range (q39 hk)).isClosed.measurableSet
        (measure_ne_top _ _), mu_range_eq_one hk, measure_univ, tsub_self]
    calc mu k hk s ≤ mu k hk (Set.range (evalK k hk))ᶜ := measure_mono hsub
      _ = 0 := h0
      _ ≤ _ := by simp

lemma dimH_nonConvergentDigitSet_eq_one : dimH nonConvergentDigitSet = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  have hge_alpha : ∀ k : ℕ, 2 ≤ k → ENNReal.ofReal (alpha k) ≤ dimH nonConvergentDigitSet := by
    intro k hk
    have hle := q64 hk
    have hsub : Set.range (evalK k hk) ⊆ nonConvergentDigitSet := by
      rintro _ ⟨ω, rfl⟩
      exact digitsOf_mem_X hk ω
    have hpos_lhs : 0 < ((ENNReal.ofReal (3 * (M k : ℝ)))⁻¹ • mu k hk) nonConvergentDigitSet := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hC_ne : (ENNReal.ofReal (3 * (M k : ℝ)))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have hmu_ge : 1 ≤ mu k hk nonConvergentDigitSet := by
        rw [← mu_range_eq_one hk]
        exact measure_mono hsub
      exact ENNReal.mul_pos hC_ne (lt_of_lt_of_le zero_lt_one hmu_ge).ne'
    have hH_ne0 : μH[((alpha k).toNNReal : ℝ)] nonConvergentDigitSet ≠ 0 := by
      rw [Real.coe_toNNReal _ (alpha_pos hk).le]
      exact (lt_of_lt_of_le hpos_lhs (hle nonConvergentDigitSet)).ne'
    have hdim := le_dimH_of_hausdorffMeasure_ne_zero hH_ne0
    change ENNReal.ofReal (alpha k) ≤ dimH nonConvergentDigitSet at hdim
    exact hdim
  have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (alpha k)) atTop (𝓝 1) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp q8
    simpa only [Function.comp_def, ENNReal.ofReal_one] using h1
  exact le_of_tendsto htend (eventually_atTop.2 ⟨2, fun k hk => hge_alpha k hk⟩)

end MainProof

end MO453132

theorem OMA.solution : type_of% @OMA.S_mo_453132.main := by
  refine ⟨⟨MO453132.alpha 2, MO453132.alpha_pos (le_rfl : 2 ≤ 2), MO453132.alpha_lt_one (le_rfl : 2 ≤ 2),
      MO453132.mu 2 (le_rfl : 2 ≤ 2), MO453132.isProbabilityMeasure_mu (le_rfl : 2 ≤ 2), ?_, ?_, ?_⟩,
      MO453132.dimH_nonConvergentDigitSet_eq_one⟩
  · rw [MO453132.support_mu_eq_range (le_rfl : 2 ≤ 2)]
    rintro _ ⟨ω, rfl⟩
    exact MO453132.evalK_mem_Icc (le_rfl : 2 ≤ 2) ω
  · refine ⟨(MO453132.M 2 : ℝ)⁻¹, 3 * (MO453132.M 2 : ℝ),
      inv_pos.mpr (by exact_mod_cast MO453132.M_pos (le_rfl : 2 ≤ 2)),
      mul_pos (by norm_num) (by exact_mod_cast MO453132.M_pos (le_rfl : 2 ≤ 2)),
      fun x hx r hr => ?_⟩
    rw [MO453132.support_mu_eq_range (le_rfl : 2 ≤ 2)] at hx
    rcases hx with ⟨ω, rfl⟩
    exact ⟨MO453132.mu_ball_lower (le_rfl : 2 ≤ 2) ω hr,
      MO453132.mu_ball_upper (le_rfl : 2 ≤ 2) ω hr⟩
  · have hsub : Set.range (MO453132.evalK 2 (le_rfl : 2 ≤ 2)) ⊆
        OMA.S_mo_453132.nonConvergentDigitSet := by
      rintro _ ⟨ω, rfl⟩
      exact MO453132.digitsOf_mem_X (le_rfl : 2 ≤ 2) ω
    have h1 : 1 ≤ MO453132.mu 2 (le_rfl : 2 ≤ 2) OMA.S_mo_453132.nonConvergentDigitSet := by
      rw [← MO453132.mu_range_eq_one (le_rfl : 2 ≤ 2)]
      exact MeasureTheory.measure_mono hsub
    exact lt_of_lt_of_le zero_lt_one h1
