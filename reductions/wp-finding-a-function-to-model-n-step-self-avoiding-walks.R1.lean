import OMAStatements.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

/-!
# Hammersley–Morton Reduction for Square-Lattice Self-Avoiding Walks

The conjecture `OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.main` asserts both
the existence of the square-lattice connective constant `μ > 1` and Nienhuis's predicted critical
exponent `γ - 1 = 11 / 32` for `n`-step self-avoiding walks (`walkCount n`).

This reduction proves the **Hammersley–Morton Theorem (1954)** unconditionally in Lean 4:

1. **Exponential Lower Bound**: `2 ^ n ≤ walkCount n` for every `n : ℕ` (via North–East walks,
   whose coordinate sum `x + y` strictly increases at every step).
2. **Submultiplicativity**: `walkCount (m + n) ≤ walkCount m * walkCount n` for all `m, n : ℕ`
   (by splitting an `(m + n)`-step walk into its prefix of length `m` and translated suffix of
   length `n`).
3. **Fekete's Subadditive Lemma**: For every subadditive sequence `a : ℕ → ℝ` bounded below by
   `B * n` with `0 ≤ B`, `a n / n → sInf {a k / k | 0 < k}` as `n → ∞`.
4. **Existence & Bounds of the Connective Constant**: Setting `L := sInf {log (walkCount k) / k | 0 < k}`
   and `μ := Real.exp L`, we prove `2 ≤ μ` (hence `1 < μ`) and
   `Tendsto (fun n => Real.log (walkCount n) / n) atTop (nhds (Real.log μ))`.

Consequently, the first two conjuncts of `main` are completely resolved, and the remaining open
Nienhuis critical-exponent conjecture splits cleanly into two asymptotic bounds:

* `H1`: Lower bound `liminf ((log (walkCount n) - n * L) / log n) ≥ 11 / 32`.
* `H2`: Upper bound `limsup ((log (walkCount n) - n * L) / log n) ≤ 11 / 32`.
-/

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1

open Filter
open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

/-- `H1`: Asymptotic lower bound for Nienhuis's critical exponent `11 / 32` relative to the
connective constant `L = inf_{k > 0} log(walkCount k) / k`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      (11 / 32 : ℝ) - ε ≤
        (Real.log (walkCount n : ℝ) -
          (n : ℝ) * sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) /
          Real.log (n : ℝ)

/-- `H2`: Asymptotic upper bound for Nienhuis's critical exponent `11 / 32` relative to the
connective constant `L = inf_{k > 0} log(walkCount k) / k`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (walkCount n : ℝ) -
          (n : ℝ) * sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) /
          Real.log (n : ℝ) ≤
        (11 / 32 : ℝ) + ε

section

/-! ### Part 1: Exponential Lower Bound via North–East Walks -/

private lemma card_filter_fin_lt {n : ℕ} (j : Fin (n + 1)) :
    (Finset.univ.filter (fun i : Fin n => i.val < j.val)).card = j.val := by
  have hbij :
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).card = (Finset.range j.val).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      have hkj : k < j.val := Finset.mem_range.mp hk
      have hkn : k < n := by omega
      exact ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma two_pow_le_walkCount (n : ℕ) : 2 ^ n ≤ walkCount n := by
  classical
  let f : (Fin n → Fin 2) → (Fin n → Fin 4) :=
    fun b i => if b i = 0 then (0 : Fin 4) else (2 : Fin 4)
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ h
    funext i
    have hi := congrFun h i
    dsimp [f] at hi
    by_cases h1 : b₁ i = 0 <;> by_cases h2 : b₂ i = 0
    · rw [h1, h2]
    · simp [h1, h2] at hi
    · simp [h1, h2] at hi
    · apply Fin.ext
      have hb1 : (b₁ i).val < 2 := (b₁ i).isLt
      have hb2 : (b₂ i).val < 2 := (b₂ i).isLt
      have h1' : (b₁ i).val ≠ 0 := fun hz => h1 (Fin.ext hz)
      have h2' : (b₂ i).val ≠ 0 := fun hz => h2 (Fin.ext hz)
      omega
  have hf_mem :
      Finset.univ.image f ⊆
        Finset.univ.filter (fun w : Fin n → Fin 4 => Function.Injective (vertex w)) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hsum : ∀ j : Fin (n + 1), (vertex (f b) j).1 + (vertex (f b) j).2 = (j.val : ℤ) := by
      intro j
      unfold vertex
      rw [Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin n, (step (f b i)).1 + (step (f b i)).2 = (1 : ℤ) := by
        intro i
        dsimp [f]
        split_ifs <;> decide
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val),
            ((step (f b i)).1 + (step (f b i)).2)
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), (1 : ℤ) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact hterm i
        _ = ((Finset.univ.filter (fun i : Fin n => i.val < j.val)).card : ℤ) := by
              simp
        _ = (j.val : ℤ) := by
              rw [card_filter_fin_lt j]
    intro j₁ j₂ hj
    have hval : (j₁.val : ℤ) = (j₂.val : ℤ) := by
      rw [← hsum j₁, ← hsum j₂, hj]
    exact Fin.ext (Int.ofNat.inj hval)
  have hcard : 2 ^ n = (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_pi]
    simp
  rw [hcard]
  unfold walkCount
  exact Finset.card_le_card hf_mem

private lemma walkCount_pos (n : ℕ) : 0 < walkCount n :=
  lt_of_lt_of_le (pow_pos (by norm_num) n) (two_pow_le_walkCount n)

/-! ### Part 2: Submultiplicativity of `walkCount` -/

private lemma vertex_prefix {m n : ℕ} (w : Fin (m + n) → Fin 4) (j : Fin (m + 1)) :
    vertex (fun i : Fin m => w ⟨i.val, by omega⟩) j = vertex w ⟨j.val, by omega⟩ := by
  unfold vertex
  refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (m + n))) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk
    have hkj : k.val < j.val := (Finset.mem_filter.mp hk).2
    have hkm : k.val < m := by omega
    exact ⟨⟨k.val, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩, Fin.ext rfl⟩
  · intro i _
    rfl

private lemma vertex_suffix {m n : ℕ} (w : Fin (m + n) → Fin 4) (j : Fin (n + 1)) :
    vertex w ⟨m + j.val, by omega⟩ =
      vertex w ⟨m, by omega⟩ + vertex (fun i : Fin n => w ⟨m + i.val, by omega⟩) j := by
  unfold vertex
  let S₁ : Finset (Fin (m + n)) := Finset.univ.filter (fun i : Fin (m + n) => i.val < m)
  let S₂ : Finset (Fin (m + n)) :=
    Finset.univ.filter (fun i : Fin (m + n) => m ≤ i.val ∧ i.val < m + j.val)
  have hunion :
      Finset.univ.filter (fun i : Fin (m + n) => i.val < m + j.val) = S₁ ∪ S₂ := by
    ext i
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij
    (fun i hi => (⟨i.val - m, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro i₁ hi₁ i₂ hi₂ h
    have h1 := (Finset.mem_filter.mp hi₁).2.1
    have h2 := (Finset.mem_filter.mp hi₂).2.1
    have hv := congrArg Fin.val h
    dsimp at hv
    exact Fin.ext (by omega)
  · intro k hk
    have hkj : k.val < j.val := (Finset.mem_filter.mp hk).2
    refine ⟨⟨m + k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, ?_⟩
    exact Fin.ext (by simp)
  · intro i hi
    have h1 := (Finset.mem_filter.mp hi).2.1
    dsimp only
    have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (m + n)) = i := Fin.ext (by dsimp; omega)
    rw [hidx]

private lemma walkCount_submultiplicative (m n : ℕ) :
    walkCount (m + n) ≤ walkCount m * walkCount n := by
  classical
  let split : (Fin (m + n) → Fin 4) → (Fin m → Fin 4) × (Fin n → Fin 4) :=
    fun w => (fun i => w ⟨i.val, by omega⟩, fun i => w ⟨m + i.val, by omega⟩)
  have hsplit_inj : Function.Injective split := by
    intro w₁ w₂ h
    funext k
    by_cases hkm : k.val < m
    · have h1 := congrFun (congrArg Prod.fst h) ⟨k.val, hkm⟩
      simpa [split] using h1
    · have h2 := congrFun (congrArg Prod.snd h) ⟨k.val - m, by omega⟩
      have hidx : (⟨m + (k.val - m), by omega⟩ : Fin (m + n)) = k := Fin.ext (by dsimp; omega)
      simpa [split, hidx] using h2
  let SAWm := Finset.univ.filter (fun w : Fin m → Fin 4 => Function.Injective (vertex w))
  let SAWn := Finset.univ.filter (fun w : Fin n → Fin 4 => Function.Injective (vertex w))
  let SAWmn := Finset.univ.filter (fun w : Fin (m + n) → Fin 4 => Function.Injective (vertex w))
  have hsub : SAWmn.image split ⊆ SAWm ×ˢ SAWn := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    have hinj : Function.Injective (vertex w) := (Finset.mem_filter.mp hw).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro j₁ j₂ hj
      rw [vertex_prefix, vertex_prefix] at hj
      have := congrArg Fin.val (hinj hj)
      exact Fin.ext this
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro j₁ j₂ hj
      have hEq : vertex w ⟨m + j₁.val, by omega⟩ = vertex w ⟨m + j₂.val, by omega⟩ := by
        rw [vertex_suffix, vertex_suffix, hj]
      have := congrArg Fin.val (hinj hEq)
      dsimp at this
      exact Fin.ext (by omega)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hsplit_inj, Finset.card_product] at hcard
  exact hcard

/-! ### Part 3: Fekete's Subadditive Lemma -/

private lemma subadd_mul_add {a : ℕ → ℝ} (hsub : ∀ m n, a (m + n) ≤ a m + a n)
    (q m r : ℕ) : a (q * m + r) ≤ (q : ℝ) * a m + a r := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    have hidx : (q + 1) * m + r = (q * m + r) + m := by ring
    rw [hidx]
    calc
      a ((q * m + r) + m) ≤ a (q * m + r) + a m := hsub (q * m + r) m
      _ ≤ ((q : ℝ) * a m + a r) + a m := by linarith
      _ = ((q + 1 : ℕ) : ℝ) * a m + a r := by push_cast; ring

private lemma fekete_subadditive {a : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hsub : ∀ m n, a (m + n) ≤ a m + a n)
    (hlow : ∀ n : ℕ, 0 < n → B ≤ a n / (n : ℝ)) :
    let L := sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = a k / (k : ℝ) }
    B ≤ L ∧ Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (nhds L) := by
  intro L
  let S : Set ℝ := { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = a k / (k : ℝ) }
  have hSne : S.Nonempty := ⟨a 1 / (1 : ℕ), 1, Nat.one_pos, rfl⟩
  have hSbdd : BddBelow S := by
    refine ⟨B, ?_⟩
    rintro x ⟨k, hk, rfl⟩
    exact hlow k hk
  have hBL : B ≤ L := by
    refine le_csInf hSne ?_
    rintro x ⟨k, hk, rfl⟩
    exact hlow k hk
  have hL_le : ∀ n : ℕ, 0 < n → L ≤ a n / (n : ℝ) := fun n hn =>
    csInf_le hSbdd ⟨n, hn, rfl⟩
  refine ⟨hBL, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L < L + ε / 2 := by linarith
  obtain ⟨x, ⟨m, hm_pos, rfl⟩, hx_lt⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
  let M : ℝ := ∑ r ∈ Finset.range m, |a r|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg (fun r _ => abs_nonneg (a r))
  have ha_le_M : ∀ r : ℕ, r < m → a r ≤ M := by
    intro r hr
    calc
      a r ≤ |a r| := le_abs_self (a r)
      _ ≤ ∑ i ∈ Finset.range m, |a i| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (a i)) (Finset.mem_range.mpr hr)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M / (ε / 2))
  refine ⟨max N₀ 1, ?_⟩
  intro n hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right N₀ 1) hn)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_N₀ : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N₀ 1) hn
  have hM_div : M / (n : ℝ) < ε / 2 := by
    have hN₀_pos : M / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN₀ hn_ge_N₀
    rw [div_lt_iff₀ hn_real_pos]
    have hε2 : (0 : ℝ) < ε / 2 := by linarith
    have := (div_lt_iff₀ hε2).mp hN₀_pos
    linarith
  have hL_nonneg : 0 ≤ L := le_trans hB hBL
  have hLε_pos : 0 < L + ε / 2 := by linarith
  let q := n / m
  let r := n % m
  have hqr : q * m + r = n := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod n m
  have hr_lt : r < m := Nat.mod_lt n hm_pos
  have hqm_le : (q : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have : q * m ≤ n := by omega
    exact_mod_cast this
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have ha_m_lt : a m < (m : ℝ) * (L + ε / 2) := by
    have := (div_lt_iff₀ hm_real_pos).mp hx_lt
    linarith
  have ha_n_le : a n ≤ (n : ℝ) * (L + ε / 2) + M := by
    have h1 := subadd_mul_add hsub q m r
    rw [hqr] at h1
    have h2 : (q : ℝ) * a m ≤ (q : ℝ) * ((m : ℝ) * (L + ε / 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt ha_m_lt) (Nat.cast_nonneg q)
    have h3 : (q : ℝ) * ((m : ℝ) * (L + ε / 2)) ≤ (n : ℝ) * (L + ε / 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hqm_le (le_of_lt hLε_pos)
    linarith [ha_le_M r hr_lt]
  have hupper : a n / (n : ℝ) < L + ε := by
    have hdiv : a n / (n : ℝ) ≤ L + ε / 2 + M / (n : ℝ) := by
      rw [div_le_iff₀ hn_real_pos]
      have hmul : (L + ε / 2 + M / (n : ℝ)) * (n : ℝ) = (n : ℝ) * (L + ε / 2) + M := by
        field_simp
      rw [hmul]
      exact ha_n_le
    linarith
  have hlower : L ≤ a n / (n : ℝ) := hL_le n hn_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Part 4: Main Reduction -/

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks.main := by
  intro h1 h2
  let a : ℕ → ℝ := fun n => Real.log (walkCount n : ℝ)
  have hsub : ∀ m n : ℕ, a (m + n) ≤ a m + a n := by
    intro m n
    dsimp [a]
    have hpos_mn : (0 : ℝ) < (walkCount (m + n) : ℝ) := Nat.cast_pos.mpr (walkCount_pos (m + n))
    have hpos_m : (0 : ℝ) < (walkCount m : ℝ) := Nat.cast_pos.mpr (walkCount_pos m)
    have hpos_n : (0 : ℝ) < (walkCount n : ℝ) := Nat.cast_pos.mpr (walkCount_pos n)
    have hle : (walkCount (m + n) : ℝ) ≤ (walkCount m : ℝ) * (walkCount n : ℝ) := by
      exact_mod_cast walkCount_submultiplicative m n
    calc
      Real.log (walkCount (m + n) : ℝ)
          ≤ Real.log ((walkCount m : ℝ) * (walkCount n : ℝ)) := Real.log_le_log hpos_mn hle
      _ = Real.log (walkCount m : ℝ) + Real.log (walkCount n : ℝ) :=
          Real.log_mul (ne_of_gt hpos_m) (ne_of_gt hpos_n)
  have hlow : ∀ n : ℕ, 0 < n → Real.log 2 ≤ a n / (n : ℝ) := by
    intro n hn
    dsimp [a]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos]
    have h2pow : (2 : ℝ) ^ n ≤ (walkCount n : ℝ) := by
      exact_mod_cast two_pow_le_walkCount n
    have hlog : Real.log ((2 : ℝ) ^ n) ≤ Real.log (walkCount n : ℝ) :=
      Real.log_le_log (pow_pos (by norm_num) n) h2pow
    rw [Real.log_pow] at hlog
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfek := fekete_subadditive (le_of_lt hlog2_pos) hsub hlow
  let L : ℝ := sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }
  have hL_ge : Real.log 2 ≤ L := hfek.1
  have hL_lim : Tendsto (fun n : ℕ => Real.log (walkCount n : ℝ) / (n : ℝ)) atTop (nhds L) :=
    hfek.2
  refine ⟨Real.exp L, ?_, ?_, ?_⟩
  · have hL_pos : 0 < L := lt_of_lt_of_le hlog2_pos hL_ge
    simpa using Real.exp_lt_exp.mpr hL_pos
  · simpa [Real.log_exp] using hL_lim
  · rw [Real.log_exp, Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hev1 := h1 (ε / 2) hε2
    have hev2 := h2 (ε / 2) hε2
    have hev : ∀ᶠ n : ℕ in atTop,
        (11 / 32 : ℝ) - ε / 2 ≤
          (Real.log (walkCount n : ℝ) - (n : ℝ) * L) / Real.log (n : ℝ) ∧
        (Real.log (walkCount n : ℝ) - (n : ℝ) * L) / Real.log (n : ℝ) ≤
          (11 / 32 : ℝ) + ε / 2 :=
      hev1.and hev2
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hN n hn with ⟨hl, hu⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1
