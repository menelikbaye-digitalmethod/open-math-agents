import OMAReductions.R_Erdos1145_erdos_1145_R1

-- Credit: @Oceanswave
/-! `Nat.nth` enumeration, ratio discretization, `antidiagonal` injection, and `ℕ∞` limsup-top
bridge (`Erdos1145.erdos_1145.R1.H1`). -/

open Set Filter Pointwise Topology AdditiveCombinatorics
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1145_erdos_1145_R1.H1 := by
  intro h2 A B hA_inf hB_inf htend hadd
  let a : ℕ → ℕ := Nat.nth (· ∈ A)
  let b : ℕ → ℕ := Nat.nth (· ∈ B)
  have ha_mono : StrictMono a := Nat.nth_strictMono hA_inf
  have hb_mono : StrictMono b := Nat.nth_strictMono hB_inf
  have ha_mem : ∀ i, a i ∈ A := Nat.nth_mem_of_infinite hA_inf
  have hb_mem : ∀ j, b j ∈ B := Nat.nth_mem_of_infinite hB_inf
  have ha_range : Set.range a = A := Nat.range_nth_of_infinite hA_inf
  have hb_range : Set.range b = B := Nat.range_nth_of_infinite hB_inf
  have hratio : ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * a n ≤ (k + 1) * b n ∧ k * b n ≤ (k + 1) * a n := by
    intro k hk
    have hε : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 / ((k + 1 : ℕ) : ℝ)) hε
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hb_pos : 0 < b n := lt_of_lt_of_le (by omega : 0 < n) (hb_mono.id_le n)
    have hb_pos_r : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hb_pos
    have hd := hN n hnN
    rw [Real.dist_eq, abs_lt] at hd
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 : (a n : ℝ) / (b n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
      have hsub : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
        one_div_le_one_div_of_le hk_pos (by exact_mod_cast (by omega : k ≤ k + 1))
      have heq : 1 + 1 / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by push_cast; field_simp
      linarith
    have h2' : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (a n : ℝ) / (b n : ℝ) := by
      have heq : 1 - 1 / ((k + 1 : ℕ) : ℝ) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hc1 : (k : ℝ) * (a n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (b n : ℝ) := by
      rw [div_le_div_iff₀ hb_pos_r hk_pos] at h1
      linarith
    have hc2 : (k : ℝ) * (b n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (a n : ℝ) := by
      rw [div_le_div_iff₀ hk1_pos hb_pos_r] at h2'
      linarith
    exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2⟩
  have hsum_cov : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ i j : ℕ, a i + b j = n := by
    rw [eventually_atTop] at hadd
    obtain ⟨N₀, hN₀⟩ := hadd
    refine ⟨N₀, fun n hn => ?_⟩
    obtain ⟨x, hxA, y, hyB, hxy⟩ := Set.mem_add.mp (hN₀ n hn)
    rw [← ha_range] at hxA
    rw [← hb_range] at hyB
    obtain ⟨i, rfl⟩ := hxA
    obtain ⟨j, rfl⟩ := hyB
    exact ⟨i, j, hxy⟩
  have hunb := h2 a b (fun n => ha_mono (Nat.lt_succ_self n))
    (fun n => hb_mono (Nat.lt_succ_self n)) hratio hsum_cov
  have hconv_ge : ∀ n : ℕ,
      ((Finset.range (n + 1)).filter fun i => ∃ j : ℕ, a i + b j = n).card ≤
      ((𝟙_A ∗ 𝟙_B : ℕ → ℕ) n) := by
    intro n
    have hconv_eq : ((𝟙_A ∗ 𝟙_B : ℕ → ℕ) n) =
        ((Finset.range (n + 1)).filter fun x => x ∈ A ∧ n - x ∈ B).card := by
      rw [Finset.card_filter, sumConv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [indicatorOne, Set.indicator, mul_ite, mul_one, mul_zero]
      split_ifs <;> tauto
    rw [hconv_eq]
    refine Finset.card_le_card_of_injOn (fun i => a i) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      obtain ⟨_, j, hij⟩ := hi
      refine ⟨by omega, ha_mem i, ?_⟩
      rw [show n - a i = b j by omega]
      exact hb_mem j
    · intro i₁ _ i₂ _ heq
      exact ha_mono.injective heq
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc => ?_
  cases c with
  | top => exact (lt_irrefl ⊤ hc).elim
  | coe M =>
    have hfreq : ∃ᶠ n : ℕ in atTop,
        ((M + 1 : ℕ) : ℕ∞) ≤ (((𝟙_A ∗ 𝟙_B : ℕ → ℕ) n : ℕ) : ℕ∞) := by
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hnN, hcard⟩ := hunb (M + 1) N
      refine ⟨n, hnN, ?_⟩
      exact_mod_cast hcard.trans (hconv_ge n)
    have hle : ((M + 1 : ℕ) : ℕ∞) ≤ limsup (fun n => (((𝟙_A ∗ 𝟙_B : ℕ → ℕ) n : ℕ) : ℕ∞)) atTop :=
      Filter.le_limsup_of_frequently_le hfreq
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self M) hle
