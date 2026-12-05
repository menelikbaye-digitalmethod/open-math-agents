import OMAReductions.R_Erdos942_erdos_942_R2
import Mathlib

-- Step Erdos942.erdos_942.R2.H1: hypothesis H1 of reduction Erdos942.erdos_942.R2
-- Credit: @muhuuh
-- Keep c. Pick s(0) < s(1) < ... with s(k) ∈ S_k = {n | h n > (log n)^(c - 1/(k+1))}, s(k) > 3. With J1 the
-- diagonal index of the eventual upper bounds (thresholds M(k), G = partial sums, Nat.findGreatest) and
-- J2(n) = #{i < n | s i < n}, put J = min J1 J2 and o(n) = 1/(J(n)+1). Then o → 0; for large n the bound at
-- J1(n) ≥ J(n) gives h < (log n)^(c + o n); and J(s k) ≤ J2(s k) ≤ k gives h(s k) > (log s k)^(c - o(s k)).
-- (log n ≥ 1 for n ≥ 3, so larger exponents give larger powers.)

open Filter Topology Asymptotics Erdos942

namespace OMA.B1Erdos942

theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  norm_num at this
  linarith

theorem log_ge_one (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have h3 : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  linarith [log_three_gt_one]

end OMA.B1Erdos942

theorem OMA.solution : OMA.R_Erdos942_erdos_942_R2.H1 := by
  rintro ⟨c, hc, hk⟩
  refine ⟨c, hc, ?_⟩
  choose hE hI using hk
  have hE' : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M,
      (erdos_942.h n : ℝ) < (Real.log n) ^ (c + 1 / ((k : ℝ) + 1)) :=
    fun k => Filter.eventually_atTop.mp (hE k)
  choose M hM using hE'
  choose F hFmem hFgt using fun k m => (hI k).exists_gt m
  obtain ⟨s, hs0, hsS⟩ : ∃ s : ℕ → ℕ, s 0 = F 0 3 ∧ ∀ i, s (i + 1) = F (i + 1) (s i) :=
    ⟨fun i => Nat.rec (motive := fun _ => ℕ) (F 0 3) (fun j sj => F (j + 1) sj) i, rfl,
      fun i => rfl⟩
  have hsmono : StrictMono s :=
    strictMono_nat_of_lt_succ (fun i => by rw [hsS]; exact hFgt (i + 1) (s i))
  have hs3 : ∀ i, 3 < s i := by
    intro i
    induction i with
    | zero => rw [hs0]; exact hFgt 0 3
    | succ i ih => rw [hsS]; exact lt_trans ih (hFgt (i + 1) (s i))
  have hsmem : ∀ i : ℕ, s i ∈ {n : ℕ | (erdos_942.h n : ℝ) > (Real.log n) ^ (c - 1 / ((i : ℝ) + 1))} := by
    intro i
    cases i with
    | zero => rw [hs0]; exact hFmem 0 3
    | succ i => rw [hsS]; exact hFmem (i + 1) (s i)
  have hsge : ∀ i, i ≤ s i := fun i => hsmono.id_le i
  let G : ℕ → ℕ := fun j => ∑ i ∈ Finset.range (j + 1), M i
  have hMG : ∀ j, M j ≤ G j := fun j =>
    Finset.single_le_sum (f := M) (fun i _ => Nat.zero_le _) (Finset.self_mem_range_succ j)
  let J1 : ℕ → ℕ := fun n => Nat.findGreatest (fun j => G j ≤ n) n
  let J2 : ℕ → ℕ := fun n => ((Finset.range n).filter (fun i : ℕ => s i < n)).card
  let J : ℕ → ℕ := fun n => min (J1 n) (J2 n)
  have hJ2lo : ∀ k n, s k < n → k ≤ J2 n := by
    intro k n hn
    have hsub : Finset.range k ⊆ (Finset.range n).filter (fun i : ℕ => s i < n) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_filter, Finset.mem_range]
      have h1 : s i < s k := hsmono hi
      exact ⟨lt_of_le_of_lt (hsge i) (lt_trans h1 hn), lt_trans h1 hn⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_range] at this
  have hJ2hi : ∀ k, J2 (s k) ≤ k := by
    intro k
    have hsub : (Finset.range (s k)).filter (fun i : ℕ => s i < s k) ⊆ Finset.range k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_range]
      exact hsmono.lt_iff_lt.mp hi.2
    have := Finset.card_le_card hsub
    rwa [Finset.card_range] at this
  refine ⟨fun n => 1 / ((J n : ℝ) + 1), ?_, ?_, ?_⟩
  · have ht : Tendsto (fun n => 1 / ((J n : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨max (max (G k) k) (s k + 1), fun n hn => ?_⟩
      have hn1 : max (G k) k ≤ n := le_of_max_le_left hn
      have hn2 : s k + 1 ≤ n := le_of_max_le_right hn
      have hk1 : k ≤ J1 n :=
        Nat.le_findGreatest (le_of_max_le_right hn1) (le_of_max_le_left hn1)
      have hk2 : k ≤ J2 n := hJ2lo k n (by omega)
      have hkJ : k ≤ J n := le_min hk1 hk2
      have hJR : (k : ℝ) ≤ (J n : ℝ) := by exact_mod_cast hkJ
      have hpos : (0 : ℝ) < 1 / ((J n : ℝ) + 1) := by positivity
      show dist (1 / ((J n : ℝ) + 1)) 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      calc 1 / ((J n : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ < ε := hk
    exact (Asymptotics.isLittleO_one_iff ℝ).mpr ht
  · filter_upwards [eventually_ge_atTop (max (G 0) 3)] with n hn
    have hn0 : G 0 ≤ n := le_of_max_le_left hn
    have hn3 : 3 ≤ n := le_of_max_le_right hn
    have hspec : G (J1 n) ≤ n :=
      Nat.findGreatest_spec (P := fun j => G j ≤ n) (Nat.zero_le n) hn0
    have hb := hM (J1 n) n ((hMG _).trans hspec)
    have hJle : (J n : ℝ) ≤ (J1 n : ℝ) := by exact_mod_cast (min_le_left (J1 n) (J2 n))
    have hexp : c + 1 / ((J1 n : ℝ) + 1) ≤ c + 1 / ((J n : ℝ) + 1) := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (J n : ℝ) + 1)
        (by linarith : (J n : ℝ) + 1 ≤ (J1 n : ℝ) + 1)
      linarith
    exact lt_of_lt_of_le hb
      (Real.rpow_le_rpow_of_exponent_le (OMA.B1Erdos942.log_ge_one n hn3) hexp)
  · refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hsmono.injective)
    rintro _ ⟨k, rfl⟩
    have hJk : (J (s k) : ℝ) ≤ k := by
      exact_mod_cast (le_trans (min_le_right (J1 (s k)) (J2 (s k))) (hJ2hi k))
    have hexp : c - 1 / ((J (s k) : ℝ) + 1) ≤ c - 1 / ((k : ℝ) + 1) := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (J (s k) : ℝ) + 1)
        (by linarith : (J (s k) : ℝ) + 1 ≤ (k : ℝ) + 1)
      linarith
    have hm := hsmem k
    simp only [Set.mem_setOf_eq] at hm ⊢
    exact lt_of_le_of_lt
      (Real.rpow_le_rpow_of_exponent_le (OMA.B1Erdos942.log_ge_one (s k) (hs3 k).le) hexp) hm
