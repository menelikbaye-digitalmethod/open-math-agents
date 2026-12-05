import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1: Quartic Single-Zero Face Boundary Reduction

This reduction resolves the single-zero face boundary frequencies (`card = 1`) of the 3D quartic
(`|I| = 4`) discrete Fourier expansion in
`R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1` into two unconditional ingredients:
- `H1`: **Zero-frequency vanishing** (PNT in arithmetic progressions): for every `W > 0`,
  `r : ZMod W`, and `c : ℕ` with `IsUnit (r + c)`, the normalized balanced sum
  `(1 / N) * ∑_{1 ≤ n ≤ N, n ≡ r (mod W)} ((W.totient / W) * Λ(n + c) - 1)` tends to `0`.
- `H2`: **Uniform `O(1)` upper bound on the 2D strictly interior ternary Fourier sum**:
  for every valid `m` and pairwise distinct `i₁, i₂, i₃`, eventually in `s`, for every surviving
  `r : ZMod W`, the normalized 2D strictly interior ternary Fourier sum is eventually bounded
  by a constant `C > 0`.

On each single-zero face, exactly one coordinate `j₀ ∈ I.erase i₀` of `ξ : (I.erase i₀) → Fin (N + 1)`
vanishes and the remaining two coordinates `j₁, j₂` vary over `Finset.Ico 1 (N + 1)`.
Decomposing the `card = 1` frequency set into the 3 disjoint fibers indexed by `j₀` factors each
fiber as `(E j₀ 0 / (N + 1))` times the normalized 2D strictly interior ternary Fourier sum,
showing `H1 → H2 → parent.H1`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- Vanishing of the zero-frequency (`ξ = 0`) balanced `W`-tricked exponential sum on every
arithmetic progression `n ≡ r (mod W)` with `r + c` a unit modulo `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W → ∀ (r : ZMod W) (c : ℕ), IsUnit (r + (c : ZMod W)) →
    Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1))
      atTop (𝓝 0)

/-- Uniform `O(1)` upper bound on the 2D strictly interior ternary discrete Fourier sum
for every surviving residue class `r : ZMod W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₃) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ ≤ C

lemma filter_one_zero_eq_biUnion {J : Type*} [Fintype J] [DecidableEq J] (N : ℕ) :
    (Finset.univ : Finset (J → Fin (N + 1))).filter
        (fun ξ => ((Finset.univ : Finset J).filter (fun j => (ξ j).val = 0)).card = 1) =
      (Finset.univ : Finset J).biUnion (fun j₀ =>
        (Finset.univ : Finset (J → Fin (N + 1))).filter
          (fun ξ => (ξ j₀).val = 0 ∧ ∀ j : J, j ≠ j₀ → (ξ j).val ≠ 0)) := by
  ext ξ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro hcard
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
    refine ⟨j₀, ?_, ?_⟩
    · have hmem : j₀ ∈ (Finset.univ : Finset J).filter (fun j => (ξ j).val = 0) := by
        rw [hj₀]
        exact Finset.mem_singleton_self j₀
      exact (Finset.mem_filter.mp hmem).2
    · intro j hne h0
      have hmem : j ∈ (Finset.univ : Finset J).filter (fun j => (ξ j).val = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩
      rw [hj₀, Finset.mem_singleton] at hmem
      exact hne hmem
  · rintro ⟨j₀, h0, hne⟩
    have hset : (Finset.univ : Finset J).filter (fun j => (ξ j).val = 0) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        by_contra h
        exact hne j h hj
      · rintro rfl
        exact h0
    rw [hset, Finset.card_singleton]

lemma pairwiseDisjoint_one_zero_fibers {J : Type*} [Fintype J] [DecidableEq J] (N : ℕ) :
    Set.PairwiseDisjoint ((Finset.univ : Finset J) : Set J) (fun j₀ =>
      (Finset.univ : Finset (J → Fin (N + 1))).filter
        (fun ξ => (ξ j₀).val = 0 ∧ ∀ j : J, j ≠ j₀ → (ξ j).val ≠ 0)) := by
  intro j₁ _ j₂ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro ξ hξ1 hξ2
  exact (Finset.mem_filter.mp hξ1).2.2 j₂ hne.symm (Finset.mem_filter.mp hξ2).2.1

lemma sum_one_zero_fiber_eq {J : Type*} [Fintype J] [DecidableEq J]
    (j₀ j₁ j₂ : J) (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂)
    (huniv : (Finset.univ : Finset J) = {j₀, j₁, j₂})
    (N : ℕ) (g : (J → Fin (N + 1)) → ℂ) :
    ∑ ξ ∈ (Finset.univ : Finset (J → Fin (N + 1))).filter
        (fun ξ => (ξ j₀).val = 0 ∧ ∀ j : J, j ≠ j₀ → (ξ j).val ≠ 0), g ξ =
      ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
        g (fun j => if j = j₀ then ⟨0, Nat.succ_pos N⟩
                    else if j = j₁ then ⟨ξ₁ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
                    else ⟨ξ₂ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun p _ => fun j =>
      if j = j₀ then ⟨0, Nat.succ_pos N⟩
      else if j = j₁ then ⟨p.1 % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
      else ⟨p.2 % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Ico] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by simp, ?_⟩
    intro j hj0
    have hjmem : j ∈ ({j₀, j₁, j₂} : Finset J) := by
      rw [← huniv]
      exact Finset.mem_univ j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
    rcases hjmem with rfl | rfl | rfl
    · exact absurd rfl hj0
    · simp only [hj0, ↓reduceIte, Nat.mod_eq_of_lt hp.1.2]
      omega
    · simp only [hj0, h12.symm, ↓reduceIte, Nat.mod_eq_of_lt hp.2.2]
      omega
  · intro p hp q hq heq
    simp only [Finset.mem_product, Finset.mem_Ico] at hp hq
    have h1 : p.1 = q.1 := by
      have hv := congrArg (fun f => (f j₁).val) heq
      simp only [h01.symm, ↓reduceIte, Nat.mod_eq_of_lt hp.1.2, Nat.mod_eq_of_lt hq.1.2] at hv
      exact hv
    have h2 : p.2 = q.2 := by
      have hv := congrArg (fun f => (f j₂).val) heq
      simp only [h02.symm, h12.symm, ↓reduceIte, Nat.mod_eq_of_lt hp.2.2, Nat.mod_eq_of_lt hq.2.2] at hv
      exact hv
    exact Prod.ext h1 h2
  · intro ξ hξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ
    refine ⟨((ξ j₁).val, (ξ j₂).val), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Ico]
      have h1ne : (ξ j₁).val ≠ 0 := hξ.2 j₁ h01.symm
      have h2ne : (ξ j₂).val ≠ 0 := hξ.2 j₂ h02.symm
      exact ⟨⟨Nat.pos_of_ne_zero h1ne, (ξ j₁).isLt⟩, ⟨Nat.pos_of_ne_zero h2ne, (ξ j₂).isLt⟩⟩
    · funext j
      apply Fin.ext
      have hjmem : j ∈ ({j₀, j₁, j₂} : Finset J) := by
        rw [← huniv]
        exact Finset.mem_univ j
      simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
      rcases hjmem with rfl | rfl | rfl
      · simp [hξ.1]
      · simp [h01.symm, Nat.mod_eq_of_lt (ξ j).isLt]
      · simp [h02.symm, h12.symm, Nat.mod_eq_of_lt (ξ j).isLt]
  · intro p _
    rfl

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI4 i₀ hi₀ ε hε
  have hcard3 : (I.erase i₀).card = 3 := by
    rw [Finset.card_erase_of_mem hi₀, hI4]
  have huniv_card : (Finset.univ : Finset (I.erase i₀)).card = 3 := by
    simp [hcard3]
  have hpair : ∀ j₀ : I.erase i₀,
      ∃ j₁ j₂ : I.erase i₀, j₀ ≠ j₁ ∧ j₀ ≠ j₂ ∧ j₁ ≠ j₂ ∧
        (Finset.univ : Finset (I.erase i₀)) = {j₀, j₁, j₂} := by
    intro j₀
    have herase : ((Finset.univ : Finset (I.erase i₀)).erase j₀).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), huniv_card]
    obtain ⟨j₁, j₂, h12, hset⟩ := Finset.card_eq_two.mp herase
    have hj1mem : j₁ ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀ := by
      rw [hset]; simp
    have hj2mem : j₂ ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀ := by
      rw [hset]; simp
    have h01 : j₀ ≠ j₁ := (Finset.mem_erase.mp hj1mem).1.symm
    have h02 : j₀ ≠ j₂ := (Finset.mem_erase.mp hj2mem).1.symm
    refine ⟨j₁, j₂, h01, h02, h12, ?_⟩
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hj : j = j₀
    · left; exact hj
    · right
      have hmem : j ∈ (Finset.univ : Finset (I.erase i₀)).erase j₀ :=
        Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
  choose j₁ j₂ h01 h02 h12 huniv_eq using hpair
  have hH2_all : ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
      ∀ j₀ : I.erase i₀,
        let W := 2 * ∏ q ∈ s, (q : ℕ)
        ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
          ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
            ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₁ j₀).1) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₂ j₀).1) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
              starRingEnd ℂ
                (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                  (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I *
                      (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ ≤ C := by
    rw [Filter.eventually_all]
    intro j₀
    have h12' : (j₁ j₀).1 ≠ (j₂ j₀).1 := fun h => h12 j₀ (Subtype.ext h)
    have h13' : (j₁ j₀).1 ≠ i₀ := (Finset.mem_erase.mp (j₁ j₀).2).1
    have h23' : (j₂ j₀).1 ≠ i₀ := (Finset.mem_erase.mp (j₂ j₀).2).1
    exact hH2 m hzero heven hinj hlocal (j₁ j₀).1 (j₂ j₀).1 i₀ h12' h13' h23'
  filter_upwards [hH2_all] with s hs
  intro W r hr
  have hWpos : 0 < W := by
    have hprod : 0 < ∏ q ∈ s, (q : ℕ) := Finset.prod_pos (fun q _ => q.2.1.pos)
    omega
  have hfiber_bound : ∀ j₀ : I.erase i₀, ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => (ξ j₀).val = 0 ∧ ∀ j : I.erase i₀, j ≠ j₀ → (ξ j).val ≠ 0),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε / 3 := by
    intro j₀
    obtain ⟨C, hCpos, hC⟩ := hs j₀ r hr
    have hδpos : 0 < ε / (3 * C) := div_pos hε (by positivity)
    have hPNT := hH1 W hWpos r (m j₀.1) (hr j₀.1)
    have hPNT_ev : ∀ᶠ N : ℕ in atTop,
        |(1 / (N : ℝ)) *
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1)| < ε / (3 * C) := by
      have hball := Metric.tendsto_atTop.mp hPNT (ε / (3 * C)) hδpos
      rw [Filter.eventually_atTop]
      obtain ⟨N₀, hN₀⟩ := hball
      refine ⟨N₀, fun N hN => ?_⟩
      simpa [Real.dist_eq] using hN₀ N hN
    filter_upwards [hC, hPNT_ev, Filter.eventually_ge_atTop 1] with N hCN hPNTN hN1
    rw [sum_one_zero_fiber_eq j₀ (j₁ j₀) (j₂ j₀) (h01 j₀) (h02 j₀) (h12 j₀) (huniv_eq j₀) N]
    have hterm_eq :
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((if j = j₀ then (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))
                     else if j = j₁ j₀ then ⟨ξ₁ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
                     else ⟨ξ₂ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩).val : ℂ) *
                    (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀,
                    ((if j = j₀ then (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))
                      else if j = j₁ j₀ then ⟨ξ₁ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
                      else ⟨ξ₂ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩).val : ℂ)) *
                    (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
        (((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) : ℝ) : ℂ)) *
          ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₁ j₀).1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₂ j₀).1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            starRingEnd ℂ
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₁ hξ₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ₂ hξ₂ => ?_
      have hξ1lt : ξ₁ < N + 1 := (Finset.mem_Ico.mp hξ₁).2
      have hξ2lt : ξ₂ < N + 1 := (Finset.mem_Ico.mp hξ₂).2
      have hnotmem1 : j₀ ∉ ({j₁ j₀, j₂ j₀} : Finset (I.erase i₀)) := by
        simp [h01 j₀, h02 j₀]
      have hnotmem2 : j₁ j₀ ∉ ({j₂ j₀} : Finset (I.erase i₀)) := by
        simp [h12 j₀]
      have hprod_eval :
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  (((if j = j₀ then (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))
                     else if j = j₁ j₀ then ⟨ξ₁ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
                     else ⟨ξ₂ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩).val : ℂ) *
                    (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
          (((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) : ℝ) : ℂ)) *
          ((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₁ j₀).1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
           (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₂ j₀).1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) := by
        rw [huniv_eq j₀, Finset.prod_insert hnotmem1, Finset.prod_insert hnotmem2, Finset.prod_singleton]
        simp only [↓reduceIte, (h01 j₀).symm, (h02 j₀).symm, (h12 j₀).symm,
          Nat.mod_eq_of_lt hξ1lt, Nat.mod_eq_of_lt hξ2lt, Nat.cast_zero, zero_mul, zero_div,
          mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_sum]
      have hsum_eval :
          (∑ j : I.erase i₀,
            ((if j = j₀ then (⟨0, Nat.succ_pos N⟩ : Fin (N + 1))
              else if j = j₁ j₀ then ⟨ξ₁ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩
              else ⟨ξ₂ % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩).val : ℂ)) =
          (ξ₁ : ℂ) + (ξ₂ : ℂ) := by
        rw [huniv_eq j₀, Finset.sum_insert hnotmem1, Finset.sum_insert hnotmem2, Finset.sum_singleton]
        simp only [↓reduceIte, (h01 j₀).symm, (h02 j₀).symm, (h12 j₀).symm,
          Nat.mod_eq_of_lt hξ1lt, Nat.mod_eq_of_lt hξ2lt, Nat.cast_zero, zero_add]
      rw [hprod_eval, hsum_eval]
      ring
    rw [hterm_eq, hcard3]
    have hfactor :
        ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 3)) *
          ((((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) : ℝ) : ℂ)) *
            ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₁ j₀).1) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₂ j₀).1) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
              starRingEnd ℂ
                (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                  (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                    Complex.exp (2 * Real.pi * Complex.I *
                      (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) =
        ((((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) : ℝ) : ℂ)) /
          ((N + 1 : ℕ) : ℂ)) *
        (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
          ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₁ j₀).1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₁ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m (j₂ j₀).1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
            starRingEnd ℂ
              (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
                (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I *
                    (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) := by
      ring
    rw [hfactor, norm_mul]
    have hE0_le :
        ‖(((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1) : ℝ) : ℂ)) /
          ((N + 1 : ℕ) : ℂ)‖ < ε / (3 * C) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      have hdiv_le :
          |∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1)| /
            ((N + 1 : ℕ) : ℝ) ≤
          |(1 / (N : ℝ)) *
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j₀.1) - 1)| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hNpos), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hNpos hNle
      exact lt_of_le_of_lt hdiv_le hPNTN
    calc
      ‖_‖ * ‖_‖ ≤ ‖_‖ * C := mul_le_mul_of_nonneg_left hCN (norm_nonneg _)
      _ < (ε / (3 * C)) * C := mul_lt_mul_of_pos_right hE0_le hCpos
      _ = ε / 3 := by field_simp
  have hfiber_all : ∀ᶠ N : ℕ in atTop, ∀ j₀ : I.erase i₀,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => (ξ j₀).val = 0 ∧ ∀ j : I.erase i₀, j ≠ j₀ → (ξ j).val ≠ 0),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε / 3 :=
    Filter.eventually_all.mpr hfiber_bound
  filter_upwards [hfiber_all] with N hN
  rw [filter_one_zero_eq_biUnion N, Finset.sum_biUnion (pairwiseDisjoint_one_zero_fibers N), Finset.mul_sum]
  have hnonempty : (Finset.univ : Finset (I.erase i₀)).Nonempty :=
    Finset.card_pos.mp (by omega)
  calc
    ‖∑ j₀ : I.erase i₀, _‖ ≤ ∑ j₀ : I.erase i₀, ‖_‖ := norm_sum_le _ _
    _ < ∑ _j₀ : I.erase i₀, (ε / 3) := Finset.sum_lt_sum_of_nonempty hnonempty (fun j₀ _ => hN j₀)
    _ = ε := by
      rw [Finset.sum_const, huniv_card, nsmul_eq_mul]
      ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
