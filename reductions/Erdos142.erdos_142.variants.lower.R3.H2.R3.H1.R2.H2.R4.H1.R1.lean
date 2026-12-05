import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4
import Mathlib

/-!
# Dyadic summability for 4-AP-free sets from prime-cyclic GAP density increment

This reduction proves `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4.H1`,
the summability of `r 4 (4 ^ j) / 4 ^ j`, from two inputs:
- `H1`: a prime-cyclic amplified multi-dimensional GAP density increment for 4-AP-free subsets
  of `ZMod p` with super-constant boost `exp (c * t ^ ν)` and `log log` scale loss `O(t ^ γ)`
  (`γ < ν < 1`), matching the quasipolynomial density-increment regime.
- `H2`: Szemeredi theorem for 4-term arithmetic progressions on initial integer intervals.

The proof extracts a dense 1D cyclic arithmetic progression from a multi-dimensional GAP by
pigeonhole on coordinate fibers, pulls 4-AP-freeness back to `[1, M]`, transfers integer sets to
`ZMod p` via Bertrand primes and `cyclic_freiman_embed`, maintains a concave sublinear potential
`A * q ^ β + R <= log (log N)` with `β = max β₀ (1 + γ - ν) < 1`, terminates by strong induction
against `H2`, inverts the resulting quasipolynomial bound
`r 4 N <= C' * N * exp (-c' * (log (log N)) ^ (1 + η))`, and deduces summability on `4 ^ j`.

-- Credit: summable_exp_loglog_four_pow adapts proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H2.lean
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4_H1_R1

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (apFree_iff exists_maximizer)
open OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3 (cyclic_freiman_embed)
open scoped BigOperators

/-- Prime-cyclic amplified multi-dimensional GAP density increment for 4-AP-free subsets. -/
def H1 : Prop :=
  ∃ (ν γ β₀ c C₀ C₁ D T L₀ : ℝ),
    0 < ν ∧ ν < 1 ∧ 0 ≤ γ ∧ γ < ν ∧ 0 < β₀ ∧ β₀ < 1 ∧
    0 < c ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ D ∧
    ∀ (p : ℕ), p.Prime → 5 ≤ p →
      ∀ E : Finset (ZMod p), 0 < E.card →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
        let t : ℝ := max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ)))
        T < t → D * t ^ β₀ + L₀ ≤ Real.log (Real.log (p : ℝ)) →
          ∃ (d : ℕ) (a : ZMod p) (q : Fin d → ZMod p) (L : Fin d → ℕ),
            1 ≤ d ∧ Real.log (d : ℝ) ≤ C₁ * t ^ γ ∧
            (∀ r, q r ≠ 0 ∧ 1 ≤ L r ∧ L r ≤ p) ∧
            2 ≤ ∏ r : Fin d, L r ∧
            Real.log (Real.log (p : ℝ)) - C₀ * t ^ γ ≤
              Real.log (Real.log ((∏ r : Fin d, L r : ℕ) : ℝ)) ∧
            Real.exp (c * t ^ ν) * ((E.card : ℝ) / (p : ℝ)) ≤
              (((Finset.univ : Finset ((r : Fin d) → Fin (L r))).filter
                (fun v ↦ a + ∑ r : Fin d, ((v r).val : ZMod p) * q r ∈ E)).card : ℝ) /
              ((∏ r : Fin d, L r : ℕ) : ℝ)

/-- Szemeredi theorem for 4-term arithmetic progressions on initial integer intervals. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℕ,
    S ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ (S.card : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S

lemma gap_to_ap_extraction {p d : ℕ} (hd1 : 1 ≤ d)
    (a : ZMod p) (q : Fin d → ZMod p) (L : Fin d → ℕ) (E : Finset (ZMod p))
    (hqL : ∀ r, q r ≠ 0 ∧ 1 ≤ L r ∧ L r ≤ p)
    (hV2 : 2 ≤ ∏ r : Fin d, L r) {α : ℝ}
    (hH : α ≤ (((Finset.univ : Finset ((r : Fin d) → Fin (L r))).filter
      (fun v ↦ a + ∑ r : Fin d, ((v r).val : ZMod p) * q r ∈ E)).card : ℝ) /
      ((∏ r : Fin d, L r : ℕ) : ℝ)) :
    ∃ (M : ℕ) (a' d' : ZMod p),
      d' ≠ 0 ∧ 2 ≤ M ∧ M ≤ p ∧
      Real.log (Real.log ((∏ r : Fin d, L r : ℕ) : ℝ)) - Real.log (d : ℝ) ≤
        Real.log (Real.log (M : ℝ)) ∧
      α ≤ (((Finset.Icc 1 M).filter (fun i : ℕ ↦ a' + (i : ZMod p) * d' ∈ E)).card : ℝ) /
        (M : ℝ) := by
  classical
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) L hne
  set M : ℕ := L r₀
  set d' : ZMod p := q r₀
  set V : ℕ := ∏ r : Fin d, L r
  have hMp : M ≤ p := (hqL r₀).2.2
  have hM1 : 1 ≤ M := (hqL r₀).2.1
  have hd'_ne : d' ≠ 0 := (hqL r₀).1
  have hV_le_Md : V ≤ M ^ d := by
    calc
      V = ∏ r : Fin d, L r := rfl
      _ ≤ ∏ _r : Fin d, M :=
        Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _) (fun r _ ↦ hr₀ r (Finset.mem_univ r))
      _ = M ^ d := by simp
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hM_le1 : M ≤ 1 := by omega
    have hpow : M ^ d ≤ 1 := by
      calc M ^ d ≤ 1 ^ d := Nat.pow_le_pow_left hM_le1 d
        _ = 1 := one_pow d
    omega
  have hloglog : Real.log (Real.log (V : ℝ)) - Real.log (d : ℝ) ≤ Real.log (Real.log (M : ℝ)) := by
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlogV_pos : 0 < Real.log (V : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < V))
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hV_le_MdR : (V : ℝ) ≤ (M : ℝ) ^ d := by exact_mod_cast hV_le_Md
    have hlogV_le : Real.log (V : ℝ) ≤ (d : ℝ) * Real.log (M : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log hV_pos hV_le_MdR
    have h1 : Real.log (Real.log (V : ℝ)) ≤ Real.log ((d : ℝ) * Real.log (M : ℝ)) :=
      Real.log_le_log hlogV_pos hlogV_le
    rw [Real.log_mul hd_pos.ne' hlogM_pos.ne'] at h1
    linarith
  let H : Finset ((r : Fin d) → Fin (L r)) :=
    Finset.univ.filter (fun v ↦ a + ∑ r : Fin d, ((v r).val : ZMod p) * q r ∈ E)
  let z₀ : Fin (L r₀) := ⟨0, by omega⟩
  let B : Finset ((r : Fin d) → Fin (L r)) := Finset.univ.filter (fun w ↦ w r₀ = z₀)
  let Φ : ((r : Fin d) → Fin (L r)) × Fin M → ((r : Fin d) → Fin (L r)) :=
    fun x ↦ Function.update x.1 r₀ x.2
  have hΦ_bij : Set.BijOn Φ ((B ×ˢ (Finset.univ : Finset (Fin M)) : Finset _) : Set _)
      ((Finset.univ : Finset ((r : Fin d) → Fin (L r))) : Set _) := by
    refine ⟨fun _ _ ↦ Finset.mem_univ _, ?_, ?_⟩
    · rintro ⟨w₁, j₁⟩ h₁ ⟨w₂, j₂⟩ h₂ heq
      have hw₁ : w₁ r₀ = z₀ := (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2
      have hw₂ : w₂ r₀ = z₀ := (Finset.mem_filter.mp (Finset.mem_product.mp h₂).1).2
      have hj : j₁ = j₂ := by
        have := congr_fun heq r₀
        simpa [Φ] using this
      have hw : w₁ = w₂ := by
        funext r
        by_cases hr : r = r₀
        · subst hr; exact hw₁.trans hw₂.symm
        · have := congr_fun heq r
          simpa [Φ, hr] using this
      exact Prod.ext hw hj
    · intro v _
      refine ⟨(Function.update v r₀ z₀, v r₀), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
          Finset.mem_univ _⟩
      · change Function.update (Function.update v r₀ z₀) r₀ (v r₀) = v
        simp
  have hBM : B.card * M = V := by
    have hcard := Finset.card_bij (fun x _ ↦ Φ x)
      (fun x hx ↦ hΦ_bij.mapsTo hx)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ hΦ_bij.injOn hx₁ hx₂ heq)
      (fun v hv ↦ by
        obtain ⟨x, hx, rfl⟩ := hΦ_bij.surjOn hv
        exact ⟨x, hx, rfl⟩)
    have hcard_prod : (B ×ˢ (Finset.univ : Finset (Fin M))).card = B.card * M := by
      simp
    have hcard_univ : (Finset.univ : Finset ((r : Fin d) → Fin (L r))).card = V := by
      simp [V, Fintype.card_pi]
    omega
  let fiber : ((r : Fin d) → Fin (L r)) → Finset (Fin M) :=
    fun w ↦ Finset.univ.filter (fun j ↦ Function.update w r₀ j ∈ H)
  have hH_sum : H.card = ∑ w ∈ B, (fiber w).card := by
    have hcard := Finset.card_bij
      (fun x (_ : x ∈ (B ×ˢ (Finset.univ : Finset (Fin M))).filter (fun x ↦ Φ x ∈ H)) ↦ Φ x)
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun x₁ hx₁ x₂ hx₂ heq ↦
        hΦ_bij.injOn (Finset.mem_filter.mp hx₁).1 (Finset.mem_filter.mp hx₂).1 heq)
      (fun v hv ↦ by
        obtain ⟨x, hx, rfl⟩ := hΦ_bij.surjOn (Finset.mem_univ v)
        exact ⟨x, Finset.mem_filter.mpr ⟨hx, hv⟩, rfl⟩)
    rw [← hcard, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [fiber, Φ, Finset.card_filter]
  have hB_ne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hB0
    rw [hB0, Finset.card_empty, zero_mul] at hBM
    omega
  have hpig : ∃ w ∈ B, H.card * M ≤ (fiber w).card * V := by
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ w ∈ B, (fiber w).card * V < ∑ _w ∈ B, H.card * M :=
      Finset.sum_lt_sum_of_nonempty hB_ne hlt
    rw [← Finset.sum_mul, ← hH_sum, Finset.sum_const, smul_eq_mul] at hsum_lt
    have heq : B.card * (H.card * M) = H.card * V := by
      rw [← hBM]; ring
    omega
  obtain ⟨w, hwB, hw_bound⟩ := hpig
  have hwr₀ : (w r₀).val = 0 := by
    have h := (Finset.mem_filter.mp hwB).2
    simpa [z₀] using congr_arg Fin.val h
  let a' : ZMod p := a + (∑ r : Fin d, ((w r).val : ZMod p) * q r) - d'
  let U : Finset ℕ := (Finset.Icc 1 M).filter (fun i : ℕ ↦ a' + (i : ZMod p) * d' ∈ E)
  have hfib_le : (fiber w).card ≤ U.card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin M ↦ j.val + 1) ?_ ?_
    · intro j hj
      have hj_lt : j.val < M := j.isLt
      have hjH : Function.update w r₀ j ∈ H := (Finset.mem_filter.mp hj).2
      have hjE : a + ∑ r : Fin d, ((Function.update w r₀ j r).val : ZMod p) * q r ∈ E :=
        (Finset.mem_filter.mp hjH).2
      have hsum_eq :
          ∑ r : Fin d, ((Function.update w r₀ j r).val : ZMod p) * q r =
            (∑ r : Fin d, ((w r).val : ZMod p) * q r) + (j.val : ZMod p) * d' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
            ← Finset.add_sum_erase _ (fun r ↦ ((w r).val : ZMod p) * q r) (Finset.mem_univ r₀)]
        have hrest :
            ∑ r ∈ Finset.univ.erase r₀, ((Function.update w r₀ j r).val : ZMod p) * q r =
              ∑ r ∈ Finset.univ.erase r₀, ((w r).val : ZMod p) * q r := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
        rw [hrest, Function.update_self, hwr₀]
        simp [d']
        ring
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt hj_lt⟩, ?_⟩
      have hpt : a' + ((j.val + 1 : ℕ) : ZMod p) * d' =
          a + ∑ r : Fin d, ((Function.update w r₀ j r).val : ZMod p) * q r := by
        rw [hsum_eq]
        dsimp [a']
        push_cast
        ring
      rwa [hpt]
    · intro j₁ _ j₂ _ heq
      dsimp at heq
      exact Fin.ext (by omega)
  refine ⟨M, a', d', hd'_ne, hM2, hMp, hloglog, ?_⟩
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hratio : (H.card : ℝ) / (V : ℝ) ≤ (U.card : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ hV_pos hM_pos]
    have hnat : H.card * M ≤ U.card * V := hw_bound.trans (Nat.mul_le_mul_right V hfib_le)
    exact_mod_cast hnat
  exact hH.trans hratio

lemma cyclic_ap_pullback_free {p M : ℕ} (hp : p.Prime) (hMp : M ≤ p)
    {a' d' : ZMod p} (hd' : d' ≠ 0) {E : Finset (ZMod p)}
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) :
    ¬ ∃ b r : ℕ, 0 < r ∧ ∀ i < 4,
      b + i * r ∈ (Finset.Icc 1 M).filter (fun j : ℕ ↦ a' + (j : ZMod p) * d' ∈ E) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨b, r, hr, hmem⟩
  have h0 := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem 0 (by omega))).1
  have h3 := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem 3 (by omega))).1
  have hr_lt : r < p := by omega
  have hr_ne : (r : ZMod p) ≠ 0 := by
    intro h0z
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0z
    have hle : p ≤ r := Nat.le_of_dvd hr hdvd
    omega
  refine hE ⟨a' + (b : ZMod p) * d', (r : ZMod p) * d', mul_ne_zero hr_ne hd', fun i hi ↦ ?_⟩
  have hiE := (Finset.mem_filter.mp (hmem i hi)).2
  have hcast : a' + (b : ZMod p) * d' + (i : ZMod p) * ((r : ZMod p) * d') =
      a' + ((b + i * r : ℕ) : ZMod p) * d' := by
    push_cast
    ring
  rwa [hcast]

lemma rpow_sub_ge_deriv {β x y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy0 : 0 < y) (hyx : y ≤ x) :
    β * x ^ (β - 1) * (x - y) ≤ x ^ β - y ^ β := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ β) (Set.Icc y x) := by
      intro t ht
      exact (Real.continuousAt_rpow_const t β (Or.inl (lt_of_lt_of_le hy0 ht.1).ne')).continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ β) (Set.Ioo y x) := by
      intro t ht
      exact (Real.hasDerivAt_rpow_const (p := β) (Or.inl (lt_trans hy0 ht.1).ne')).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ β) hlt hcont hdiff
    have hc_pos : 0 < c := lt_trans hy0 hc.1
    have hderiv : deriv (fun t : ℝ ↦ t ^ β) c = β * c ^ (β - 1) :=
      (Real.hasDerivAt_rpow_const (p := β) (Or.inl hc_pos.ne')).deriv
    rw [hderiv] at hslope
    have hpow : x ^ (β - 1) ≤ c ^ (β - 1) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hxy_pos : 0 < x - y := sub_pos.mpr hlt
    have hmul : β * x ^ (β - 1) ≤ (x ^ β - y ^ β) / (x - y) := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_left hpow hβ0.le
    exact (le_div_iff₀ hxy_pos).mp hmul

lemma log_four_lt_two : Real.log 4 < 2 := by
  have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (4 : ℝ) < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  exact he2

lemma integer_density_step
    {ν γ β₀ c C₀ C₁ D T L₀ R : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hγ0 : 0 ≤ γ) (hγν : γ < ν)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) (hc0 : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D) (hR : L₀ ≤ R)
    (hinc : ∀ (p : ℕ), p.Prime → 5 ≤ p →
      ∀ E : Finset (ZMod p), 0 < E.card →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
        let t : ℝ := max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ)))
        T < t → D * t ^ β₀ + L₀ ≤ Real.log (Real.log (p : ℝ)) →
          ∃ (d : ℕ) (a : ZMod p) (q : Fin d → ZMod p) (L : Fin d → ℕ),
            1 ≤ d ∧ Real.log (d : ℝ) ≤ C₁ * t ^ γ ∧
            (∀ r, q r ≠ 0 ∧ 1 ≤ L r ∧ L r ≤ p) ∧
            2 ≤ ∏ r : Fin d, L r ∧
            Real.log (Real.log (p : ℝ)) - C₀ * t ^ γ ≤
              Real.log (Real.log ((∏ r : Fin d, L r : ℕ) : ℝ)) ∧
            Real.exp (c * t ^ ν) * ((E.card : ℝ) / (p : ℝ)) ≤
              (((Finset.univ : Finset ((r : Fin d) → Fin (L r))).filter
                (fun v ↦ a + ∑ r : Fin d, ((v r).val : ZMod p) * q r ∈ E)).card : ℝ) /
              ((∏ r : Fin d, L r : ℕ) : ℝ))
    {N : ℕ} (hN2 : 2 ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hScard : 0 < S.card) (hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S)
    (hq_gt : max T (max 4 (max ((4 / c) ^ (1 / ν)) (c ^ (1 / (1 - ν))))) <
      max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))))
    (hbud : max 1 (max (2 * D) (4 * (C₀ + C₁) / (c * max β₀ (1 + γ - ν)))) *
      (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ (max β₀ (1 + γ - ν)) + R ≤
      Real.log (Real.log (N : ℝ))) :
    ∃ (M : ℕ) (U : Finset ℕ),
      2 ≤ M ∧ U ⊆ Finset.Icc 1 M ∧ 0 < U.card ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ U) ∧
      max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) + 1 ≤
        max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) ∧
      max 1 (max (2 * D) (4 * (C₀ + C₁) / (c * max β₀ (1 + γ - ν)))) *
        (max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))) ^ (max β₀ (1 + γ - ν)) + R ≤
        Real.log (Real.log (M : ℝ)) := by
  set β : ℝ := max β₀ (1 + γ - ν)
  set T₁ : ℝ := max T (max 4 (max ((4 / c) ^ (1 / ν)) (c ^ (1 / (1 - ν)))))
  set A : ℝ := max 1 (max (2 * D) (4 * (C₀ + C₁) / (c * β)))
  set q : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
  have hβ0 : 0 < β := lt_of_lt_of_le hβ₀0 (le_max_left _ _)
  have hβ1 : β < 1 := max_lt hβ₀1 (by linarith)
  have hβ₀_le : β₀ ≤ β := le_max_left _ _
  have hγ_le_exp : γ ≤ β - 1 + ν := by
    have : 1 + γ - ν ≤ β := le_max_right _ _
    linarith
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_2D : 2 * D ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA_C : 4 * (C₀ + C₁) / (c * β) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hqT : T < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hq4 : 4 < q := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq_gt
  have hq_c1 : (4 / c) ^ (1 / ν) < q :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq_gt
  have hq_c2 : c ^ (1 / (1 - ν)) < q :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq_gt
  have hq_pos : 0 < q := by linarith
  have hq_ge1 : 1 ≤ q := by linarith
  have hq_eq : q = Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
    rcases max_choice 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with h | h
    · exfalso; have : q = 2 := h; linarith
    · exact h
  have hcq_ge4 : 4 < c * q ^ ν := by
    have h1 : ((4 / c) ^ (1 / ν)) ^ ν < q ^ ν :=
      Real.rpow_lt_rpow (by positivity) hq_c1 hν0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hν0.ne', Real.rpow_one] at h1
    linarith [(div_lt_iff₀ hc0).mp h1]
  have hcq_lt_q : c * q ^ ν < q := by
    have h1ν : 0 < 1 - ν := by linarith
    have h1 : (c ^ (1 / (1 - ν))) ^ (1 - ν) < q ^ (1 - ν) :=
      Real.rpow_lt_rpow (by positivity) hq_c2 h1ν
    rw [← Real.rpow_mul hc0.le, one_div_mul_cancel h1ν.ne', Real.rpow_one] at h1
    have h2 : c * q ^ ν < q ^ (1 - ν) * q ^ ν :=
      mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hq_pos ν)
    rw [← Real.rpow_add hq_pos] at h2
    simpa [sub_add_cancel] using h2
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hp5 : 5 ≤ p := by omega
  obtain ⟨E, hEcard, hEfree⟩ := cyclic_freiman_embed (by decide : 4 ≤ 4) hp2N hS hSfree
  have hEpos : 0 < E.card := by omega
  set t : ℝ := max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard
  have hE_eq : (E.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hEcard
  have hq_lt_t : q < t := by
    have hNp : (N : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : N < p)
    have hdiv : 2 * (N : ℝ) / (S.card : ℝ) < 2 * (p : ℝ) / (E.card : ℝ) := by
      rw [hE_eq]
      exact div_lt_div_of_pos_right (by linarith) hS_pos
    have hlog : Real.log (2 * (N : ℝ) / (S.card : ℝ)) < Real.log (2 * (p : ℝ) / (E.card : ℝ)) :=
      Real.log_lt_log (by positivity) hdiv
    exact lt_of_lt_of_le (hq_eq ▸ hlog) (le_max_right _ _)
  have ht_eq : t = Real.log (2 * (p : ℝ) / (E.card : ℝ)) := by
    rcases max_choice 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ))) with h | h
    · exfalso; have : t = 2 := h; linarith
    · exact h
  have ht_le_q4 : t ≤ q + Real.log 4 := by
    have hp4NR : (p : ℝ) ≤ 4 * (N : ℝ) := by
      have : p ≤ 4 * N := by omega
      exact_mod_cast this
    have hdiv : 2 * (p : ℝ) / (E.card : ℝ) ≤ 4 * (2 * (N : ℝ) / (S.card : ℝ)) := by
      rw [hE_eq, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hS_pos.le
    have hlog := Real.log_le_log (by positivity) hdiv
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    linarith [ht_eq, hq_eq]
  have ht_le_2q : t ≤ 2 * q := by linarith [log_four_lt_two]
  have ht_pos : 0 < t := lt_trans hq_pos hq_lt_t
  have hlogN_le_logp : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (p : ℝ)) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : N ≤ p)
    exact Real.log_le_log hlogN_pos (Real.log_le_log hN_pos hNp)
  have hDt_le : D * t ^ β₀ + L₀ ≤ Real.log (Real.log (p : ℝ)) := by
    have htβ₀ : t ^ β₀ ≤ 2 * q ^ β := by
      calc t ^ β₀ ≤ (2 * q) ^ β₀ := Real.rpow_le_rpow ht_pos.le ht_le_2q hβ₀0.le
        _ = (2 : ℝ) ^ β₀ * q ^ β₀ := Real.mul_rpow (by norm_num) hq_pos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * q ^ β := by
          refine mul_le_mul ?_ ?_ (Real.rpow_nonneg hq_pos.le β₀) (by positivity)
          · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ₀1.le
          · exact Real.rpow_le_rpow_of_exponent_le hq_ge1 hβ₀_le
        _ = 2 * q ^ β := by rw [Real.rpow_one]
    have h1 : D * t ^ β₀ ≤ A * q ^ β := by
      calc D * t ^ β₀ ≤ D * (2 * q ^ β) := mul_le_mul_of_nonneg_left htβ₀ hD
        _ = (2 * D) * q ^ β := by ring
        _ ≤ A * q ^ β := mul_le_mul_of_nonneg_right hA_2D (Real.rpow_nonneg hq_pos.le β)
    linarith
  obtain ⟨d, a, qv, L, hd1, hlogd, hqL, hV2, hlogV, hdens⟩ :=
    hinc p hp hp5 E hEpos hEfree (lt_trans hqT hq_lt_t) hDt_le
  obtain ⟨M, a', d', hd'_ne, hM2, hMp, hlogM_V, hdens_M⟩ :=
    gap_to_ap_extraction hd1 a qv L E hqL hV2 hdens
  set U : Finset ℕ := (Finset.Icc 1 M).filter (fun i : ℕ ↦ a' + (i : ZMod p) * d' ∈ E)
  have hUsub : U ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
  have hUfree : ¬ ∃ b r : ℕ, 0 < r ∧ ∀ i < 4, b + i * r ∈ U :=
    cyclic_ap_pullback_free hp hMp hd'_ne hEfree
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEpos
  have hUcard_posR : (0 : ℝ) < (U.card : ℝ) := by
    have hpos : 0 < Real.exp (c * t ^ ν) * ((E.card : ℝ) / (p : ℝ)) := by positivity
    have hdiv_pos : 0 < (U.card : ℝ) / (M : ℝ) := lt_of_lt_of_le hpos hdens_M
    exact (div_pos_iff_of_pos_right hM_pos).mp hdiv_pos
  have hUpos : 0 < U.card := by exact_mod_cast hUcard_posR
  set q' : ℝ := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
  have hq'_le : q' ≤ q - (c / 2) * q ^ ν := by
    have hlogU : Real.log (2 * (M : ℝ) / (U.card : ℝ)) ≤ t - c * t ^ ν := by
      have hinv : 2 * (M : ℝ) / (U.card : ℝ) ≤
          Real.exp (-(c * t ^ ν)) * (2 * (p : ℝ) / (E.card : ℝ)) := by
        have hexp_pos : 0 < Real.exp (c * t ^ ν) := Real.exp_pos _
        rw [Real.exp_neg]
        have hdens' : (Real.exp (c * t ^ ν) * (E.card : ℝ)) / (p : ℝ) ≤ (U.card : ℝ) / (M : ℝ) := by
          rw [mul_div_assoc]; exact hdens_M
        have h1 : Real.exp (c * t ^ ν) * (E.card : ℝ) * (M : ℝ) ≤ (U.card : ℝ) * (p : ℝ) :=
          (div_le_div_iff₀ hp_pos hM_pos).mp hdens'
        rw [div_le_iff₀ hUcard_posR]
        have h2 : 2 * (M : ℝ) * (Real.exp (c * t ^ ν) * (E.card : ℝ)) ≤
            2 * (p : ℝ) * (U.card : ℝ) := by linarith
        have h3 : (Real.exp (c * t ^ ν))⁻¹ * (2 * (p : ℝ) / (E.card : ℝ)) * (U.card : ℝ) =
            (2 * (p : ℝ) * (U.card : ℝ)) / (Real.exp (c * t ^ ν) * (E.card : ℝ)) := by
          field_simp [hexp_pos.ne', hE_pos.ne']
        rw [h3, le_div_iff₀ (mul_pos hexp_pos hE_pos)]
        exact h2
      have hlog := Real.log_le_log (by positivity) hinv
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog
      linarith [ht_eq]
    have htν_ge : q ^ ν ≤ t ^ ν := Real.rpow_le_rpow hq_pos.le hq_lt_t.le hν0.le
    have hlogU_le : Real.log (2 * (M : ℝ) / (U.card : ℝ)) ≤ q - (c / 2) * q ^ ν := by
      have h1 : c * q ^ ν ≤ c * t ^ ν := mul_le_mul_of_nonneg_left htν_ge hc0.le
      linarith [log_four_lt_two]
    have h2_le : (2 : ℝ) ≤ q - (c / 2) * q ^ ν := by linarith
    exact max_le h2_le hlogU_le
  have hq'_step : q' + 1 ≤ q := by linarith
  have hlogM_ge : Real.log (Real.log (N : ℝ)) - 2 * (C₀ + C₁) * q ^ γ ≤
      Real.log (Real.log (M : ℝ)) := by
    have htγ : t ^ γ ≤ 2 * q ^ γ := by
      calc t ^ γ ≤ (2 * q) ^ γ := Real.rpow_le_rpow ht_pos.le ht_le_2q hγ0
        _ = (2 : ℝ) ^ γ * q ^ γ := Real.mul_rpow (by norm_num) hq_pos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * q ^ γ := by
          refine mul_le_mul ?_ le_rfl (Real.rpow_nonneg hq_pos.le γ) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 * q ^ γ := by rw [Real.rpow_one]
    have hCsum : (C₀ + C₁) * t ^ γ ≤ 2 * (C₀ + C₁) * q ^ γ := by
      have := mul_le_mul_of_nonneg_left htγ (add_nonneg hC₀ hC₁)
      linarith
    linarith
  have hbud_M : A * q' ^ β + R ≤ Real.log (Real.log (M : ℝ)) := by
    have hq'_pos : 0 < q' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
    have hq'_le_q : q' ≤ q := by linarith
    have hderiv := rpow_sub_ge_deriv hβ0 hβ1 hq'_pos hq'_le_q
    have hdrop : (c / 2) * q ^ ν ≤ q - q' := by linarith
    have hdiff_ge : (c * β / 2) * q ^ γ ≤ q ^ β - q' ^ β := by
      have h1 : β * q ^ (β - 1) * ((c / 2) * q ^ ν) ≤ β * q ^ (β - 1) * (q - q') :=
        mul_le_mul_of_nonneg_left hdrop (by positivity)
      have h2 : β * q ^ (β - 1) * ((c / 2) * q ^ ν) = (c * β / 2) * q ^ (β - 1 + ν) := by
        rw [show β * q ^ (β - 1) * ((c / 2) * q ^ ν) = (c * β / 2) * (q ^ (β - 1) * q ^ ν) by ring,
            ← Real.rpow_add hq_pos]
      have h3 : q ^ γ ≤ q ^ (β - 1 + ν) := Real.rpow_le_rpow_of_exponent_le hq_ge1 hγ_le_exp
      have h4 : (c * β / 2) * q ^ γ ≤ (c * β / 2) * q ^ (β - 1 + ν) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have hAdiff : 2 * (C₀ + C₁) * q ^ γ ≤ A * (q ^ β - q' ^ β) := by
      have h1 : A * ((c * β / 2) * q ^ γ) ≤ A * (q ^ β - q' ^ β) :=
        mul_le_mul_of_nonneg_left hdiff_ge (by linarith)
      have h2 : 2 * (C₀ + C₁) ≤ A * (c * β / 2) := by
        have hcβ : 0 < c * β := mul_pos hc0 hβ0
        have := (div_le_iff₀ hcβ).mp hA_C
        linarith
      have h3 : 2 * (C₀ + C₁) * q ^ γ ≤ (A * (c * β / 2)) * q ^ γ :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hq_pos.le γ)
      linarith
    linarith
  exact ⟨M, U, hM2, hUsub, hUpos, hUfree, hq'_step, hbud_M⟩

lemma no_budget_and_quasipoly_bound
    {ν γ β₀ c C₀ C₁ D T L₀ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hγ0 : 0 ≤ γ) (hγν : γ < ν)
    (hβ₀0 : 0 < β₀) (hβ₀1 : β₀ < 1) (hc0 : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hD : 0 ≤ D)
    (hinc : ∀ (p : ℕ), p.Prime → 5 ≤ p →
      ∀ E : Finset (ZMod p), 0 < E.card →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
        let t : ℝ := max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ)))
        T < t → D * t ^ β₀ + L₀ ≤ Real.log (Real.log (p : ℝ)) →
          ∃ (d : ℕ) (a : ZMod p) (q : Fin d → ZMod p) (L : Fin d → ℕ),
            1 ≤ d ∧ Real.log (d : ℝ) ≤ C₁ * t ^ γ ∧
            (∀ r, q r ≠ 0 ∧ 1 ≤ L r ∧ L r ≤ p) ∧
            2 ≤ ∏ r : Fin d, L r ∧
            Real.log (Real.log (p : ℝ)) - C₀ * t ^ γ ≤
              Real.log (Real.log ((∏ r : Fin d, L r : ℕ) : ℝ)) ∧
            Real.exp (c * t ^ ν) * ((E.card : ℝ) / (p : ℝ)) ≤
              (((Finset.univ : Finset ((r : Fin d) → Fin (L r))).filter
                (fun v ↦ a + ∑ r : Fin d, ((v r).val : ZMod p) * q r ∈ E)).card : ℝ) /
              ((∏ r : Fin d, L r : ℕ) : ℝ))
    (hszem : H2) :
    ∃ (C' c' η : ℝ), 0 < C' ∧ 0 < c' ∧ 0 < η ∧
      ∀ N : ℕ, 3 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) →
        (S.card : ℝ) ≤ C' * (N : ℝ) * Real.exp (-c' * (Real.log (Real.log (N : ℝ))) ^ (1 + η)) := by
  set β : ℝ := max β₀ (1 + γ - ν)
  set T₁ : ℝ := max T (max 4 (max ((4 / c) ^ (1 / ν)) (c ^ (1 / (1 - ν)))))
  set A : ℝ := max 1 (max (2 * D) (4 * (C₀ + C₁) / (c * β)))
  have hβ0 : 0 < β := lt_of_lt_of_le hβ₀0 (le_max_left _ _)
  have hβ1 : β < 1 := max_lt hβ₀1 (by linarith)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := by linarith
  obtain ⟨N₀, hN₀⟩ := hszem (2 * Real.exp (-T₁)) (by positivity)
  set R : ℝ := max L₀ (max 1 (Real.log (Real.log ((max 3 N₀ : ℕ) : ℝ)) + 1))
  have hRL₀ : L₀ ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRlog : Real.log (Real.log ((max 3 N₀ : ℕ) : ℝ)) + 1 ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hno_bud : ∀ (m : ℕ) (N : ℕ) (S : Finset ℕ),
      2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ S) →
      ⌊max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))⌋₊ = m →
      ¬ (A * (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β + R ≤
        Real.log (Real.log (N : ℝ))) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro N S hN2 hS hScard hSfree hfloor hbud
      set q : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
      have hN_gt : max 3 N₀ < N := by
        by_contra hle
        have hN_le : N ≤ max 3 N₀ := by omega
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hNR : (N : ℝ) ≤ ((max 3 N₀ : ℕ) : ℝ) := by exact_mod_cast hN_le
        have hloglog := Real.log_le_log hlogN_pos (Real.log_le_log hN_pos hNR)
        have hAq : 0 < A * q ^ β := mul_pos hApos (Real.rpow_pos_of_pos hq_pos β)
        linarith
      by_cases hqT : q ≤ T₁
      · have hlog_le : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ T₁ :=
          (le_max_right _ _).trans hqT
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard
        have hexp_ge : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp T₁ := by
          rw [← Real.log_le_iff_le_exp (by positivity)]
          exact hlog_le
        have hdens : 2 * Real.exp (-T₁) * (N : ℝ) ≤ (S.card : ℝ) := by
          rw [Real.exp_neg]
          have h1 : 2 * (N : ℝ) ≤ Real.exp T₁ * (S.card : ℝ) := (div_le_iff₀ hS_pos).mp hexp_ge
          have h2 : 2 * (Real.exp T₁)⁻¹ * (N : ℝ) = (2 * (N : ℝ)) / Real.exp T₁ := by ring
          rw [h2, div_le_iff₀ (Real.exp_pos T₁)]
          linarith
        exact hSfree (hN₀ N (by omega) S hS hdens)
      · push Not at hqT
        obtain ⟨M, U, hM2, hUsub, hUpos, hUfree, hq'_step, hbud_M⟩ :=
          integer_density_step hν0 hν1 hγ0 hγν hβ₀0 hβ₀1 hc0 hC₀ hC₁ hD hRL₀
            hinc hN2 hS hScard hSfree hqT hbud
        set q' : ℝ := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        have hq'_nonneg : 0 ≤ q' := le_trans (by norm_num) (le_max_left _ _)
        have hfl_lt : ⌊q'⌋₊ < m := by
          rw [← hfloor]
          have h1 : ⌊q'⌋₊ + 1 = ⌊q' + 1⌋₊ := (Nat.floor_add_one hq'_nonneg).symm
          have h2 : ⌊q' + 1⌋₊ ≤ ⌊q⌋₊ := Nat.floor_mono hq'_step
          omega
        exact ih ⌊q'⌋₊ hfl_lt M U hM2 hUsub hUpos hUfree rfl hbud_M
  set η : ℝ := (1 - β) / β
  have hη : 0 < η := div_pos (by linarith) hβ0
  have h1η : 1 + η = 1 / β := by
    dsimp [η]; field_simp [hβ0.ne']; ring
  set c' : ℝ := (1 / (2 * A)) ^ (1 + η)
  have hc' : 0 < c' := by positivity
  set L₁ : ℝ := max 1 (max (2 * R) (4 * A * (2 : ℝ) ^ β))
  have hL₁_1 : 1 ≤ L₁ := le_max_left _ _
  have hL₁_2R : 2 * R ≤ L₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hL₁_4A : 4 * A * (2 : ℝ) ^ β ≤ L₁ := (le_max_right _ _).trans (le_max_right _ _)
  set C' : ℝ := max 2 (Real.exp (c' * L₁ ^ (1 + η)))
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  refine ⟨C', c', η, hC'pos, hc', hη, fun N hN3 S hS hSfree ↦ ?_⟩
  rcases Nat.eq_zero_or_pos S.card with hS0 | hScard
  · rw [hS0, Nat.cast_zero]; positivity
  · set L : ℝ := Real.log (Real.log (N : ℝ))
    have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hlog3 : (1 : ℝ) < Real.log (N : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    have hL_pos : 0 < L := Real.log_pos hlog3
    by_cases hL_le : L ≤ L₁
    · have hpow_le : L ^ (1 + η) ≤ L₁ ^ (1 + η) :=
        Real.rpow_le_rpow hL_pos.le hL_le (by linarith)
      have hexp_ge : 1 ≤ C' * Real.exp (-c' * L ^ (1 + η)) := by
        calc (1 : ℝ) = Real.exp (c' * L₁ ^ (1 + η)) * Real.exp (-(c' * L₁ ^ (1 + η))) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ C' * Real.exp (-c' * L ^ (1 + η)) := by
              refine mul_le_mul (le_max_right _ _) ?_ (Real.exp_pos _).le hC'pos.le
              apply Real.exp_le_exp.mpr
              nlinarith
      have hcard_le : (S.card : ℝ) ≤ (N : ℝ) := by
        have h1 : S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hS
        rw [Nat.card_Icc] at h1
        have h2 : S.card ≤ N := by omega
        exact_mod_cast h2
      calc (S.card : ℝ) ≤ (N : ℝ) := hcard_le
        _ = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * (C' * Real.exp (-c' * L ^ (1 + η))) :=
            mul_le_mul_of_nonneg_left hexp_ge (by linarith)
        _ = C' * (N : ℝ) * Real.exp (-c' * L ^ (1 + η)) := by ring
    · push Not at hL_le
      set q : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      have hnb := hno_bud ⌊q⌋₊ N S (by omega) hS hScard hSfree rfl
      push Not at hnb
      have hAq_gt : L / 2 < A * q ^ β := by linarith
      have hq_gt2 : 2 < q := by
        have h2β_lt : (2 : ℝ) ^ β < q ^ β := by
          have : A * (2 : ℝ) ^ β < A * q ^ β := by linarith
          exact lt_of_mul_lt_mul_left this hApos.le
        by_contra hq_le2
        push Not at hq_le2
        have : q ^ β ≤ (2 : ℝ) ^ β :=
          Real.rpow_le_rpow (le_trans (by norm_num) (le_max_left _ _)) hq_le2 hβ0.le
        linarith
      have hq_eq : q = Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
        rcases max_choice 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with h | h
        · exfalso; have : q = 2 := h; linarith
        · exact h
      have hdiv_lt : L / (2 * A) < q ^ β := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have hq_ge_pow : c' * L ^ (1 + η) ≤ q := by
        have h1 : (L / (2 * A)) ^ (1 + η) ≤ (q ^ β) ^ (1 + η) :=
          Real.rpow_le_rpow (by positivity) hdiv_lt.le (by linarith)
        have h2 : (q ^ β) ^ (1 + η) = q := by
          rw [← Real.rpow_mul (by linarith), h1η, mul_one_div_cancel hβ0.ne', Real.rpow_one]
        have h3 : (L / (2 * A)) ^ (1 + η) = c' * L ^ (1 + η) := by
          rw [show L / (2 * A) = (1 / (2 * A)) * L by ring,
              Real.mul_rpow (by positivity) hL_pos.le]
        linarith
      have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard
      have hexp_le : Real.exp (c' * L ^ (1 + η)) ≤ 2 * (N : ℝ) / (S.card : ℝ) := by
        rw [← Real.le_log_iff_exp_le (by positivity)]
        linarith [hq_eq]
      have hcard_le2 : (S.card : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-c' * L ^ (1 + η)) := by
        rw [show -c' * L ^ (1 + η) = -(c' * L ^ (1 + η)) by ring, Real.exp_neg]
        have h1 : (S.card : ℝ) * Real.exp (c' * L ^ (1 + η)) ≤ 2 * (N : ℝ) := by
          have := (le_div_iff₀ hS_pos).mp hexp_le
          linarith
        rw [show 2 * (N : ℝ) * (Real.exp (c' * L ^ (1 + η)))⁻¹ =
            (2 * (N : ℝ)) / Real.exp (c' * L ^ (1 + η)) by ring,
            le_div_iff₀ (Real.exp_pos _)]
        exact h1
      calc (S.card : ℝ) ≤ 2 * (N : ℝ) * Real.exp (-c' * L ^ (1 + η)) := hcard_le2
        _ ≤ C' * (N : ℝ) * Real.exp (-c' * L ^ (1 + η)) := by
            have h2C : (2 : ℝ) ≤ C' := le_max_left _ _
            have hpos : 0 ≤ (N : ℝ) * Real.exp (-c' * L ^ (1 + η)) := by positivity
            nlinarith

lemma summable_exp_loglog_four_pow {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Summable (fun j : ℕ ↦ Real.exp (-c * (Real.log (Real.log ((4 : ℝ) ^ j))) ^ (1 + η))) := by
  have E := eventually_gt_atTop (0 : ℝ)
  have l : 0 < Real.log 4 := by positivity
  apply ((Real.summable_nat_rpow.2 (neg_lt_neg one_lt_two)).mul_right
    ((Real.log 4) ^ (-(2 : ℝ)))).of_norm_bounded_eventually_nat
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const l).eventually
    (E.and (tendsto_log_atTop.eventually
      (E.and (((tendsto_rpow_atTop hη).const_mul_atTop hc).eventually_ge_atTop 2))))] with j ⟨hz, hy, hj⟩
  rw [Real.log_pow, Real.norm_eq_abs, Real.abs_exp, ← Real.mul_rpow j.cast_nonneg l.le,
    Real.rpow_def_of_pos hz, Real.exp_le_exp, Real.rpow_add hy, Real.rpow_one]
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4.H1 := by
  intro h1 h2
  obtain ⟨ν, γ, β₀, c, C₀, C₁, D, T, L₀, hν0, hν1, hγ0, hγν, hβ₀0, hβ₀1, hc0, hC₀, hC₁, hD, hinc⟩ := h1
  obtain ⟨C', c', η, hC', hc', hη, hbound⟩ :=
    no_budget_and_quasipoly_bound hν0 hν1 hγ0 hγν hβ₀0 hβ₀1 hc0 hC₀ hC₁ hD hinc h2
  show Summable (fun j : ℕ ↦ (r 4 (4 ^ j) : ℝ) / (4 : ℝ) ^ j)
  rw [← summable_nat_add_iff 1]
  have hsum_top : Summable (fun j : ℕ ↦
      C' * Real.exp (-c' * (Real.log (Real.log ((4 : ℝ) ^ (j + 1)))) ^ (1 + η))) :=
    (summable_nat_add_iff 1).mpr ((summable_exp_loglog_four_pow hc' hη).mul_left C')
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hsum_top
  have hN3 : 3 ≤ 4 ^ (j + 1) := by
    have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    rw [pow_succ]
    omega
  obtain ⟨S, hSsub, hSfree, hScard⟩ := exists_maximizer (by decide : 1 < 4) (4 ^ (j + 1))
  have hSbd := hbound (4 ^ (j + 1)) hN3 S hSsub ((apFree_iff (by decide : 1 < 4)).mp hSfree)
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ (j + 1) := by positivity
  rw [div_le_iff₀ h4pos]
  have hcast : ((4 ^ (j + 1) : ℕ) : ℝ) = (4 : ℝ) ^ (j + 1) := by push_cast; rfl
  rw [hScard]
  rw [hcast] at hSbd
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R4_H1_R1
