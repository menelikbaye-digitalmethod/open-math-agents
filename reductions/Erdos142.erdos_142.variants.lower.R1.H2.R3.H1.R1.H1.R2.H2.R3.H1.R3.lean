import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3

/-!
# Super-Quadratic Color Scale, Popular Difference-Fiber 2-AP Extraction, and `k = 4` vs. `k ≥ 5` Split

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H1` (forcing a `k`-AP
inside locally interval-uniform subsets `A ⊆ range N` of density `≥ 1 / r` at quasipolynomial scale)
by establishing two unconditional structural ingredients in `main` and splitting `k = 4` from `k ≥ 5`:

1. **Unconditional polynomial scale calibration (`scale_gt_four_k_mul_r_sq`)**:
   Enlarging `D ≥ 2` and `K ≥ 4 * k + 1`, the quasipolynomial hypothesis
   `K * (2 + log r) ^ D ≤ log N` implies `4 * k * r ^ 2 < N` and `4 * k * r < A.card`.
2. **Exact off-diagonal pair decomposition and popular common-step 2-AP fiber (`exists_popular_shift`)**:
   Proves `2 * {(x, y) ∈ A × A : x < y}.card + A.card = A.card ^ 2`, identifies each difference fiber
   `y - x = h` (`h ∈ Icc 1 (N - 1)`) bijectively with `A.filter (fun x => x + h ∈ A)`, and extracts a
   popular shift `h₀ ∈ Icc 1 (N - 1)` satisfying `N ≤ 4 * r ^ 2 * (A.filter (fun x => x + h₀ ∈ A)).card`.
3. **Length-4 (`k = 4`) vs. higher-order (`5 ≤ k`) progression split (`H1`, `H2`)**:
   Separates the four-term locally uniform progression problem (`H1`) from `5 ≤ k` (`H2`), passing both
   the polynomial scale bound and the popular 2-AP shift witness `h₀`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R3

open Finset Real

private lemma scale_gt_four_k_mul_r_sq {k N r D : ℕ} {K : ℝ}
    (hk : 4 ≤ k) (hr : 2 ≤ r) (hD : 2 ≤ D) (hK : 4 * (k : ℝ) + 1 ≤ K)
    (hNlog : K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ)) :
    4 * k * r ^ 2 < N := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr_ge1
  have hbase_ge1 : (1 : ℝ) ≤ 2 + Real.log (r : ℝ) := by linarith
  have hpow2 : (2 + Real.log (r : ℝ)) ^ 2 ≤ (2 + Real.log (r : ℝ)) ^ D :=
    pow_le_pow_right₀ hbase_ge1 hD
  have hsq_ge : 4 + 4 * Real.log (r : ℝ) ≤ (2 + Real.log (r : ℝ)) ^ 2 := by nlinarith
  have hk_pos_nat : 0 < 4 * k := by omega
  have h4k_pos : (0 : ℝ) < (4 * k : ℝ) := by exact_mod_cast hk_pos_nat
  have hlog_4k : Real.log (4 * (k : ℝ)) < 4 * (k : ℝ) := by
    have h := Real.log_le_sub_one_of_pos h4k_pos
    linarith
  have hK_nn : 0 ≤ K := by linarith
  have hprod_ge : (4 * (k : ℝ) + 1) * (4 + 4 * Real.log (r : ℝ)) ≤ K * (2 + Real.log (r : ℝ)) ^ D := by
    have h1 : (4 * (k : ℝ) + 1) * (4 + 4 * Real.log (r : ℝ)) ≤
        K * (4 + 4 * Real.log (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hK (by linarith)
    have h2 : K * (4 + 4 * Real.log (r : ℝ)) ≤ K * (2 + Real.log (r : ℝ)) ^ D :=
      mul_le_mul_of_nonneg_left (hsq_ge.trans hpow2) hK_nn
    exact h1.trans h2
  have hlog_prod_eq : Real.log ((4 * (k : ℝ)) * (r : ℝ) ^ 2) =
      Real.log (4 * (k : ℝ)) + 2 * Real.log (r : ℝ) := by
    rw [Real.log_mul h4k_pos.ne' (pow_pos hr_pos 2).ne', Real.log_pow]
    ring
  have hN_lt : (4 * (k : ℝ)) * (r : ℝ) ^ 2 < (N : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
    have hlog_lt : Real.log ((4 * (k : ℝ)) * (r : ℝ) ^ 2) < Real.log (N : ℝ) := by
      nlinarith [hprod_ge, hNlog, hlog_4k, hlog_prod_eq]
    have hN0 : N ≠ 0 := by
      rintro rfl
      simp only [Nat.cast_zero, Real.log_zero] at hprod_ge hNlog
      nlinarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
    have htarget_pos : (0 : ℝ) < (4 * (k : ℝ)) * (r : ℝ) ^ 2 := mul_pos h4k_pos (pow_pos hr_pos 2)
    rw [← Real.exp_log htarget_pos, ← Real.exp_log hN_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  exact_mod_cast hN_lt

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hsub : s.filter p ⊆ s := Finset.filter_subset p s
  have hsdiff : s \ s.filter p = s.filter (fun x => ¬ p x) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, add_comm] at hc
  exact hc

private lemma two_mul_lt_pairs_add_card (A : Finset ℕ) :
    2 * ((A ×ˢ A).filter (fun p => p.1 < p.2)).card + A.card = A.card ^ 2 := by
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  set Off := (A ×ˢ A).filter (fun p => ¬ p.1 = p.2)
  set Q := Off.filter (fun p => ¬ p.1 < p.2)
  set Diag := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hdiag_split : Diag.card + Off.card = (A ×ˢ A).card :=
    card_filter_add_not (A ×ˢ A) (fun p => p.1 = p.2)
  have hdiag_card : Diag.card = A.card := by
    have heq : Diag = A.image (fun x => (x, x)) := by
      ext ⟨x, y⟩
      simp only [Diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl, rfl⟩
      · rintro ⟨z, hz, rfl, rfl⟩; exact ⟨⟨hz, hz⟩, rfl⟩
    rw [heq]
    exact Finset.card_image_of_injective A (fun a b h => (Prod.mk.inj h).1)
  have hP_eq : Off.filter (fun p => p.1 < p.2) = P := by
    ext ⟨x, y⟩
    simp only [Off, P, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hxy, _⟩, hlt⟩; exact ⟨hxy, hlt⟩
    · rintro ⟨hxy, hlt⟩; exact ⟨⟨hxy, by omega⟩, hlt⟩
  have hoff_split : P.card + Q.card = Off.card := by
    have h := card_filter_add_not Off (fun p => p.1 < p.2)
    rwa [hP_eq] at h
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Q, Off, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, by omega⟩
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · rintro ⟨x, y⟩ hq
      simp only [Q, Off, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(y, x), ?_, rfl⟩
      simp only [P, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hq.1.1.2, hq.1.1.1⟩, by omega⟩
  rw [Finset.card_product, ← sq, hdiag_card] at hdiag_split
  omega

private lemma exists_popular_shift {N r : ℕ} {A : Finset ℕ}
    (hN : 2 ≤ N) (hAsub : A ⊆ Finset.range N) (hdens : N ≤ r * A.card) (hA2 : 2 ≤ A.card) :
    ∃ h₀ ∈ Finset.Icc 1 (N - 1),
      N ≤ 4 * r ^ 2 * (A.filter (fun x => x + h₀ ∈ A)).card := by
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 < p.2)
  set I := Finset.Icc 1 (N - 1)
  have hP_mem : ∀ p ∈ P, p.2 - p.1 ∈ I := by
    rintro ⟨x, y⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have hx := Finset.mem_range.mp (hAsub hp.1.1)
    have hy := Finset.mem_range.mp (hAsub hp.1.2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfib_sum : ∑ h ∈ I, (P.filter (fun p => p.2 - p.1 = h)).card = P.card :=
    (Finset.card_eq_sum_card_fiberwise hP_mem).symm
  have hfib_eq : ∀ h ∈ I, (P.filter (fun p => p.2 - p.1 = h)).card =
      (A.filter (fun x => x + h ∈ A)).card := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      obtain ⟨hpP, hsub⟩ := Finset.mem_filter.mp hp
      obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hpP
      obtain ⟨hxA, hyA⟩ := Finset.mem_product.mp hprod
      dsimp only at hlt hsub ⊢
      have hy_eq : x + h = y := by omega
      exact Finset.mem_filter.mpr ⟨hxA, hy_eq.symm ▸ hyA⟩
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      dsimp only at heq
      obtain ⟨hpP₁, hsub₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, hlt₁⟩ := Finset.mem_filter.mp hpP₁
      obtain ⟨hpP₂, hsub₂⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨_, hlt₂⟩ := Finset.mem_filter.mp hpP₂
      dsimp only at hlt₁ hsub₁ hlt₂ hsub₂
      exact Prod.ext heq (by omega)
    · intro x hx
      obtain ⟨hxA, hxhA⟩ := Finset.mem_filter.mp hx
      refine ⟨(x, x + h), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxA, hxhA⟩,
        by dsimp only; omega⟩, by dsimp only; omega⟩
  have hsum_A : ∑ h ∈ I, (A.filter (fun x => x + h ∈ A)).card = P.card := by
    rw [← hfib_sum]
    exact (Finset.sum_congr rfl hfib_eq).symm
  have hIne : I.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨h₀, hh₀I, hh₀_max⟩ :=
    Finset.exists_max_image I (fun h => (A.filter (fun x => x + h ∈ A)).card) hIne
  have hI_card : I.card = N - 1 := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hP_le : P.card ≤ (N - 1) * (A.filter (fun x => x + h₀ ∈ A)).card := by
    calc P.card = ∑ h ∈ I, (A.filter (fun x => x + h ∈ A)).card := hsum_A.symm
      _ ≤ ∑ _h ∈ I, (A.filter (fun x => x + h₀ ∈ A)).card :=
          Finset.sum_le_sum (fun h hh => hh₀_max h hh)
      _ = I.card * (A.filter (fun x => x + h₀ ∈ A)).card := by simp
      _ = (N - 1) * (A.filter (fun x => x + h₀ ∈ A)).card := by rw [hI_card]
  have hpair_id : 2 * P.card + A.card = A.card ^ 2 := two_mul_lt_pairs_add_card A
  have h4P_ge : A.card ^ 2 ≤ 4 * P.card := by
    have h2A : 2 * A.card ≤ A.card ^ 2 := by nlinarith
    nlinarith
  have hN_sq : N ^ 2 ≤ r ^ 2 * A.card ^ 2 := by
    have hsq := Nat.pow_le_pow_left hdens 2
    simpa [mul_pow] using hsq
  have hmul_N : N * N ≤ N * (4 * r ^ 2 * (A.filter (fun x => x + h₀ ∈ A)).card) := by
    have hN1 : N - 1 ≤ N := Nat.sub_le N 1
    have hP_le_N : P.card ≤ N * (A.filter (fun x => x + h₀ ∈ A)).card :=
      hP_le.trans (Nat.mul_le_mul_right _ hN1)
    nlinarith
  exact ⟨h₀, hh₀I, Nat.le_of_mul_le_mul_left hmul_N (by omega)⟩

/-- Four-term (`k = 4`) locally uniform progression existence equipped with super-quadratic
color scale `16 * r ^ 2 < N` and popular 2-AP shift `h₀ ∈ Icc 1 (N - 1)`. -/
def H1 : Prop :=
  ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → 16 * r ^ 2 < N → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        (∃ h₀ ∈ Finset.Icc 1 (N - 1), N ≤ 4 * r ^ 2 * (A.filter (fun x => x + h₀ ∈ A)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + 3 * d < N ∧ ∀ i : Fin 4, a + i.val * d ∈ A

/-- Higher-length (`5 ≤ k`) locally uniform progression existence equipped with super-quadratic
color scale `4 * k * r ^ 2 < N` and popular 2-AP shift `h₀ ∈ Icc 1 (N - 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
    ∀ N r : ℕ, 2 ≤ r → 4 * k * r ^ 2 < N → K * (2 + Real.log (r : ℝ)) ^ D ≤ Real.log (N : ℝ) →
      ∀ A : Finset ℕ, A ⊆ Finset.range N → N ≤ r * A.card →
        (∀ t M : ℕ, N ≤ 2 * r * M → r * (A ∩ Finset.Icc t (t + M)).card ≤ 2 * M) →
        (∃ h₀ ∈ Finset.Icc 1 (N - 1), N ≤ 4 * r ^ 2 * (A.filter (fun x => x + h₀ ∈ A)).card) →
        ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧ ∀ i : Fin k, a + i.val * d ∈ A

/-- Main reduction bridge. -/
theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3.H1 := by
  intro h1 h2 k hk
  by_cases hk4 : k = 4
  · subst hk4
    obtain ⟨K₁, D₁, hK₁, _, force1⟩ := h1
    let K : ℝ := max K₁ 17
    let D : ℕ := max D₁ 2
    have hK_ge1 : (1 : ℝ) ≤ K := hK₁.trans (le_max_left K₁ 17)
    refine ⟨K, D, hK_ge1, by omega, ?_⟩
    intro N r hr2 hNlog A hAsub hdens hunif
    have hscale : 4 * 4 * r ^ 2 < N :=
      scale_gt_four_k_mul_r_sq (by decide) hr2 (le_max_right D₁ 2)
        (by have : (17 : ℝ) ≤ K := le_max_right K₁ 17; push_cast; linarith) hNlog
    have hA2 : 2 ≤ A.card := by
      have : 4 * 4 * r * r < r * A.card := by nlinarith
      nlinarith
    have hpop := exists_popular_shift (by nlinarith) hAsub hdens hA2
    have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
    have hNlog1 : K₁ * (2 + Real.log (r : ℝ)) ^ D₁ ≤ Real.log (N : ℝ) := by
      have hpow : (2 + Real.log (r : ℝ)) ^ D₁ ≤ (2 + Real.log (r : ℝ)) ^ D :=
        pow_le_pow_right₀ (by linarith) (le_max_left D₁ 2)
      exact (mul_le_mul (le_max_left K₁ 17) hpow (by positivity) (by linarith)).trans hNlog
    exact force1 N r hr2 (by simpa using hscale) hNlog1 A hAsub hdens hunif hpop
  · have hk5 : 5 ≤ k := by omega
    obtain ⟨K₂, D₂, hK₂, _, force2⟩ := h2 k hk5
    let K : ℝ := max K₂ (4 * (k : ℝ) + 1)
    let D : ℕ := max D₂ 2
    have hK_ge1 : (1 : ℝ) ≤ K := hK₂.trans (le_max_left K₂ _)
    refine ⟨K, D, hK_ge1, by omega, ?_⟩
    intro N r hr2 hNlog A hAsub hdens hunif
    have hscale : 4 * k * r ^ 2 < N :=
      scale_gt_four_k_mul_r_sq hk hr2 (le_max_right D₂ 2) (le_max_right K₂ _) hNlog
    have hA2 : 2 ≤ A.card := by
      have hk1 : 1 ≤ k := by omega
      have hr_mul : 4 * r * r ≤ 4 * k * r ^ 2 := by nlinarith
      nlinarith
    have hpop := exists_popular_shift (by nlinarith) hAsub hdens hA2
    have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
    have hNlog2 : K₂ * (2 + Real.log (r : ℝ)) ^ D₂ ≤ Real.log (N : ℝ) := by
      have hpow : (2 + Real.log (r : ℝ)) ^ D₂ ≤ (2 + Real.log (r : ℝ)) ^ D :=
        pow_le_pow_right₀ (by linarith) (le_max_left D₂ 2)
      exact (mul_le_mul (le_max_left K₂ _) hpow (by positivity) (by linarith)).trans hNlog
    exact force2 N r hr2 hscale hNlog2 A hAsub hdens hunif hpop

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R3
