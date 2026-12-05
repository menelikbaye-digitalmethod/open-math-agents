import OMAReductions.R_Erdos1075_erdos_1075_R1

-- Credit: @Oceanswave
/-! Rational density threshold and `Nat.findGreatest` size-sequence synthesis bridge
(`Erdos1075.erdos_1075.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1075_erdos_1075_R1.H1 := by
  intro h2 r hr
  obtain ⟨q, M₀, hq1, hq⟩ := h2 r hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let c : ℝ := ((q + 1 : ℕ) : ℝ) / ((q : ℝ) * (r : ℝ) ^ r)
  refine ⟨c, ?_, ?_⟩
  · dsimp only [c]
    rw [inv_pow, inv_eq_one_div, div_lt_div_iff₀ (pow_pos hr_pos r) (mul_pos hq_pos (pow_pos hr_pos r))]
    push_cast
    nlinarith [pow_pos hr_pos r]
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let N₀ : ℕ → ℕ := fun M => if hM : M₀ ≤ M then Classical.choose (hq (k + 1) (by omega) M hM) else 0
    have hN₀ : ∀ M : ℕ, M₀ ≤ M → ∀ n : ℕ, N₀ M ≤ n →
        ∀ H : Finset (Finset (Fin n)),
          (∀ e ∈ H, e.card = r) →
          (k + 1 + 1) * n ^ r ≤ (k + 1) * r ^ r * H.card →
          ∃ S : Finset (Fin n), S.card = M ∧
            (q + 1) * M ^ r ≤ q * r ^ r * (H.filter (· ⊆ S)).card := by
      intro M hM n hn
      simp only [N₀, hM, ↓reduceDIte] at hn
      exact Classical.choose_spec (hq (k + 1) (by omega) M hM) n hn
    let m : ℕ → ℕ := fun n => Nat.findGreatest (fun M => M₀ ≤ M ∧ N₀ M ≤ n) n
    have hm_tend : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      let M := max B M₀
      refine ⟨max M (N₀ M), fun n hn => ?_⟩
      have hle : M ≤ m n := Nat.le_findGreatest ((le_max_left _ _).trans hn)
        ⟨le_max_right B M₀, (le_max_right _ _).trans hn⟩
      exact (le_max_left B M₀).trans hle
    refine ⟨m, hm_tend, ?_⟩
    rw [eventually_atTop]
    refine ⟨max M₀ (N₀ M₀), fun n hn H huni hedge => ?_⟩
    have hm_spec : M₀ ≤ m n ∧ N₀ (m n) ≤ n :=
      Nat.findGreatest_spec (P := fun M => M₀ ≤ M ∧ N₀ M ≤ n)
        ((le_max_left _ _).trans hn) ⟨le_rfl, (le_max_right _ _).trans hn⟩
    have hedge_nat : (k + 1 + 1) * n ^ r ≤ (k + 1) * r ^ r * H.card := by
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
        simpa [Nat.cast_add, Nat.cast_one] using hk.le
      have h1 : (1 + 1 / ((k + 1 : ℕ) : ℝ)) * ((n : ℝ) / (r : ℝ)) ^ r ≤ (H.card : ℝ) := by
        have hnn : (0 : ℝ) ≤ ((n : ℝ) / (r : ℝ)) ^ r := by positivity
        nlinarith
      have hden : 0 < ((k + 1 : ℕ) : ℝ) * (r : ℝ) ^ r := mul_pos hk1_pos (pow_pos hr_pos r)
      have h2' : ((k + 1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ r ≤
          ((k + 1 : ℕ) : ℝ) * (r : ℝ) ^ r * (H.card : ℝ) := by
        have hlhs : (1 + 1 / ((k + 1 : ℕ) : ℝ)) * ((n : ℝ) / (r : ℝ)) ^ r *
            (((k + 1 : ℕ) : ℝ) * (r : ℝ) ^ r) = ((k + 1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ r := by
          rw [div_pow]
          push_cast
          field_simp
        have hm := mul_le_mul_of_nonneg_right h1 hden.le
        rw [hlhs] at hm
        linarith
      exact_mod_cast h2'
    obtain ⟨S, hScard, hSedge⟩ := hN₀ (m n) hm_spec.1 n hm_spec.2 H huni hedge_nat
    refine ⟨S, hScard, ?_⟩
    have hSedge_r : ((q + 1 : ℕ) : ℝ) * (m n : ℝ) ^ r ≤
        (q : ℝ) * (r : ℝ) ^ r * ((H.filter (· ⊆ S)).card : ℝ) := by
      exact_mod_cast hSedge
    change c * (S.card : ℝ) ^ r ≤ ((H.filter (· ⊆ S)).card : ℝ)
    rw [hScard]
    dsimp only [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hq_pos (pow_pos hr_pos r))]
    linarith
