import OMAStatements.S_mo_468790
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_468790_R1

open OMA.S_mo_468790

/-!
# Reduction of `mo-468790` (Exceptional Gaps Between 5-Smooth Integers)

We formalize a structural dyadic-shell and one-sided Diophantine reduction (`H1 → H2 → main`),
building directly on `@MMexicann`'s dyadic window bridge (desk notes `#163410`, `#163843`):
1. **Exact Classification of Odd 5-Smooth Numbers (`odd_smooth6_eq_pow`):**
   Every odd 5-smooth number equals `3^b * 5^c` for unique `b, c : ℕ`.
2. **Sharp Logarithmic Bound on Odd Starts per Dyadic Window (`card_starts_le`):**
   At most `Nat.log 5 N + 2` odd 5-smooth starts can have their following smooth gap intersect
   `[N / 2, N)` (at most 1 crossing `N / 2`, plus at most `Nat.log 5 N + 1` inside `[N / 2, N)`
   because for fixed `c`, `3^b * 5^c` can fall in `[N / 2, N)` for at most one `b`).
3. **Strong-Induction Dyadic Window Bridge (`tendsto_of_window_bound`):**
   Formalizes `@MMexicann` note `#163843`: if for every `ε > 0`, `[N / 2, N)` eventually contains
   at most `(ε / 2) * (N - N / 2)` exceptional integers, then `exceptionalProportion → 0`.
4. **Pure-`ℕ` One-Sided Diophantine Reduction (`H1 → H2 → main`):**
   Eliminates `Nat.smoothNumbers`, `exceptional`, `exceptionalProportion`, `Filter.Tendsto`, and
   even `ℝ`, reducing `main` to two symmetric one-sided approximation hypotheses at scale `o(1 / c)`:
   - `H1`: powers of `5` approximated from above by `2^a * 3^b` (handles `lo = 3^b * 5^c` with `3^b ≤ 5^c`).
   - `H2`: powers of `3` approximated from above by `2^a * 5^c` (handles `lo = 3^b * 5^c` with `5^c < 3^b`).
-/

/-- Products of powers of `2`, `3`, `5` belong to `Nat.smoothNumbers 6`. -/
lemma pow_two_three_five_mem_smooth6 (a b c : ℕ) :
    2 ^ a * 3 ^ b * 5 ^ c ∈ Nat.smoothNumbers 6 := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h23 | h5
  · rcases hp.dvd_mul.mp h23 with h2 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      omega
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h5)
    omega

/-- Doubling preserves membership in `Nat.smoothNumbers 6`. -/
lemma two_mul_mem_smooth6 {m : ℕ} (hm : m ∈ Nat.smoothNumbers 6) :
    2 * m ∈ Nat.smoothNumbers 6 := by
  rw [Nat.mem_smoothNumbers'] at hm ⊢
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h2 | h
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    omega
  · exact hm p hp h

/-- Every odd 5-smooth number has the form `3^b * 5^c`. -/
lemma odd_smooth6_eq_pow {lo : ℕ} (hsm : lo ∈ Nat.smoothNumbers 6) (hodd : Odd lo) :
    ∃ b c : ℕ, lo = 3 ^ b * 5 ^ c := by
  induction lo using Nat.strong_induction_on with
  | h n ih =>
    have hne : n ≠ 0 := hsm.1
    by_cases hn1 : n = 1
    · exact ⟨0, 0, by omega⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hplt6 : p < 6 := (Nat.mem_smoothNumbers'.mp hsm) p hp hpdvd
      have hpne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := hpdvd
        omega
      have hp35 : p = 3 ∨ p = 5 := by
        have hp2 : 2 ≤ p := hp.two_le
        have hp4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
        omega
      obtain ⟨m, hm⟩ := hpdvd
      have hm_lt : m < n := by
        have hm_pos : 0 < m := by
          by_contra h0
          have : m = 0 := by omega
          subst this
          simp at hm
          exact hne hm
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hm_sm : m ∈ Nat.smoothNumbers 6 := by
        rw [Nat.mem_smoothNumbers'] at hsm ⊢
        intro q hq hqdvd
        exact hsm q hq (dvd_trans hqdvd ⟨p, by rw [hm, mul_comm]⟩)
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ho
        · exfalso
          obtain ⟨k, hk⟩ := hodd
          have : n = 2 * (p * r) := by rw [hm, hr]; ring
          omega
        · exact ho
      obtain ⟨b, c, hbc⟩ := ih m hm_lt hm_sm hm_odd
      rcases hp35 with hp3 | hp5
      · refine ⟨b + 1, c, ?_⟩
        rw [hm, hp3, hbc]
        ring
      · refine ⟨b, c + 1, ?_⟩
        rw [hm, hp5, hbc]
        ring

/-- For `lo = 3^b * 5^c`, its 5-adic valuation is `c` and `lo` is uniquely determined by `b` and `c`. -/
lemma factorization_five_pow_three_five (b c : ℕ) :
    (3 ^ b * 5 ^ c).factorization 5 = c := by
  have h30 : (3 ^ b : ℕ) ≠ 0 := by positivity
  have h50 : (5 ^ c : ℕ) ≠ 0 := by positivity
  rw [Nat.factorization_mul h30 h50, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  have h35 : (3 : ℕ).factorization 5 = 0 := by
    rw [Nat.Prime.factorization Nat.prime_three]
    simp
  have h55 : (5 : ℕ).factorization 5 = 1 := Nat.Prime.factorization_self Nat.prime_five
  rw [h35, h55]
  ring

/-- The number of odd 5-smooth integers in `[N / 2, N)` is at most `Nat.log 5 N + 1` for `N ≥ 2`. -/
lemma card_odd_smooth6_Ico_le {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.Ico (N / 2) N).filter (fun lo => lo ∈ Nat.smoothNumbers 6 ∧ Odd lo)).card ≤
      Nat.log 5 N + 1 := by
  let S := (Finset.Ico (N / 2) N).filter (fun lo => lo ∈ Nat.smoothNumbers 6 ∧ Odd lo)
  have hmaps : Set.MapsTo (fun lo : ℕ => lo.factorization 5) (S : Set ℕ)
      (Finset.range (Nat.log 5 N + 1) : Set ℕ) := by
    intro lo hlo
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, S] at hlo
    simp only [Finset.mem_coe, Finset.mem_range]
    have hlo_pos : 0 < lo := Nat.pos_of_ne_zero hlo.2.1.1
    have hdvd : 5 ^ (lo.factorization 5) ∣ lo := Nat.ordProj_dvd lo 5
    have hle : 5 ^ (lo.factorization 5) ≤ N := le_trans (Nat.le_of_dvd hlo_pos hdvd) (le_of_lt hlo.1.2)
    have hlog : lo.factorization 5 ≤ Nat.log 5 N := Nat.le_log_of_pow_le (by decide) hle
    omega
  have hinj : Set.InjOn (fun lo : ℕ => lo.factorization 5) (S : Set ℕ) := by
    intro lo₁ h1 lo₂ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, S] at h1 h2
    obtain ⟨b₁, c₁, rfl⟩ := odd_smooth6_eq_pow h1.2.1 h1.2.2
    obtain ⟨b₂, c₂, rfl⟩ := odd_smooth6_eq_pow h2.2.1 h2.2.2
    have hc : c₁ = c₂ := by
      dsimp only at heq
      rw [factorization_five_pow_three_five, factorization_five_pow_three_five] at heq
      exact heq
    subst hc
    have hb : b₁ = b₂ := by
      rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
      · exfalso
        have h3mul : 3 * (3 ^ b₁ * 5 ^ c₁) ≤ 3 ^ b₂ * 5 ^ c₁ := by
          have : 3 ^ (b₁ + 1) ≤ 3 ^ b₂ := Nat.pow_le_pow_right (by decide) hlt
          have := Nat.mul_le_mul_right (5 ^ c₁) this
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
        omega
      · rfl
      · exfalso
        have h3mul : 3 * (3 ^ b₂ * 5 ^ c₁) ≤ 3 ^ b₁ * 5 ^ c₁ := by
          have : 3 ^ (b₂ + 1) ≤ 3 ^ b₁ := Nat.pow_le_pow_right (by decide) hgt
          have := Nat.mul_le_mul_right (5 ^ c₁) this
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
        omega
    rw [hb]
  simpa using Finset.card_le_card_of_injOn (fun lo : ℕ => lo.factorization 5) hmaps hinj

/-- Strong-induction dyadic window bridge (formalizing `@MMexicann` note `#163843`):
if for every `ε > 0` there is a threshold `N₁` above which `[N / 2, N)` contains at most
`(ε / 2) * (N - N / 2)` exceptional integers, then `exceptionalProportion → 0`. -/
lemma tendsto_of_window_bound
    (hwin : ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      letI := Classical.decPred (· ∈ exceptional)
      (((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card : ℝ) ≤
        (ε / 2) * ((N - N / 2 : ℕ) : ℝ)) :
    Filter.Tendsto exceptionalProportion Filter.atTop (nhds 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁_pos, hN₁⟩ := hwin ε hε
  have hcount : ∀ N : ℕ,
      (((Finset.range N).filter (· ∈ exceptional)).card : ℝ) ≤
        (ε / 2) * (N : ℝ) + (N₁ : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N₁
      · have hle : ((Finset.range n).filter (· ∈ exceptional)).card ≤ n := by
          calc
            ((Finset.range n).filter (· ∈ exceptional)).card ≤ (Finset.range n).card :=
              Finset.card_filter_le _ _
            _ = n := Finset.card_range n
        have hle_real : (((Finset.range n).filter (· ∈ exceptional)).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast hle
        have hn_real : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast le_of_lt hn
        have hnonneg : 0 ≤ (ε / 2) * (n : ℝ) := by positivity
        linarith
      · have hn_ge : N₁ ≤ n := Nat.le_of_not_lt hn
        have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        have hih := ih (n / 2) hhalf_lt
        have hstep := hN₁ n hn_ge
        have hunion : (Finset.range n).filter (· ∈ exceptional) =
            (Finset.range (n / 2)).filter (· ∈ exceptional) ∪
            (Finset.Ico (n / 2) n).filter (· ∈ exceptional) := by
          ext x
          by_cases hx : x ∈ exceptional
          · simp [hx]
            omega
          · simp [hx]
        have hdisj : Disjoint ((Finset.range (n / 2)).filter (· ∈ exceptional))
            ((Finset.Ico (n / 2) n).filter (· ∈ exceptional)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2
          omega
        have hcard_add : ((Finset.range n).filter (· ∈ exceptional)).card =
            ((Finset.range (n / 2)).filter (· ∈ exceptional)).card +
            ((Finset.Ico (n / 2) n).filter (· ∈ exceptional)).card := by
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hcast : (((Finset.range n).filter (· ∈ exceptional)).card : ℝ) =
            (((Finset.range (n / 2)).filter (· ∈ exceptional)).card : ℝ) +
            (((Finset.Ico (n / 2) n).filter (· ∈ exceptional)).card : ℝ) := by
          exact_mod_cast hcard_add
        have hsum_nat : ((n / 2 : ℕ) : ℝ) + ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) := by
          have : n / 2 + (n - n / 2) = n := by omega
          exact_mod_cast this
        have hmul_sum : (ε / 2) * ((n / 2 : ℕ) : ℝ) + (ε / 2) * ((n - n / 2 : ℕ) : ℝ) =
            (ε / 2) * (n : ℝ) := by
          rw [← mul_add, hsum_nat]
        rw [hcast]
        linarith
  refine ⟨max 1 (Nat.ceil (2 * (N₁ : ℝ) / ε) + 1), ?_⟩
  intro N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hN))
  have hnonneg : 0 ≤ exceptionalProportion N := by
    dsimp only [exceptionalProportion]
    positivity
  have hbound : exceptionalProportion N ≤ ε / 2 + (N₁ : ℝ) / (N : ℝ) := by
    dsimp only [exceptionalProportion]
    have h1 := hcount N
    have h2 : (((Finset.range N).filter (· ∈ exceptional)).card : ℝ) / (N : ℝ) ≤
        ((ε / 2) * (N : ℝ) + (N₁ : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
    have h3 : ((ε / 2) * (N : ℝ) + (N₁ : ℝ)) / (N : ℝ) = ε / 2 + (N₁ : ℝ) / (N : ℝ) := by
      field_simp
    linarith
  have hN_gt : 2 * (N₁ : ℝ) / ε < (N : ℝ) := by
    have h1 : 2 * (N₁ : ℝ) / ε ≤ (Nat.ceil (2 * (N₁ : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * (N₁ : ℝ) / ε) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) hN
    linarith
  have htail : (N₁ : ℝ) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 := mul_lt_mul_of_pos_left hN_gt hε
    have h2 : ε * (2 * (N₁ : ℝ) / ε) = 2 * (N₁ : ℝ) := by field_simp
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Hypothesis `H1` (One-Sided `{2, 3}`-Approximation of Powers of `5` at Scale `o(1 / c)`):
for every `K`, every sufficiently large `c` admits `d ≤ c` and `a, b` with
`5^d < 2^a * 3^b` and `K * (2 * c + 3) * (2^a * 3^b - 5^d) ≤ 5^d`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∃ a b d : ℕ, d ≤ c ∧ 5 ^ d < 2 ^ a * 3 ^ b ∧
      K * (2 * c + 3) * (2 ^ a * 3 ^ b - 5 ^ d) ≤ 5 ^ d

/-- Hypothesis `H2` (One-Sided `{2, 5}`-Approximation of Powers of `3` at Scale `o(1 / b)`):
for every `K`, every sufficiently large `b` admits `d ≤ b` and `a, c` with
`3^d < 2^a * 5^c` and `K * (2 * b + 3) * (2^a * 5^c - 3^d) ≤ 3^d`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b →
    ∃ a c d : ℕ, d ≤ b ∧ 3 ^ d < 2 ^ a * 5 ^ c ∧
      K * (2 * b + 3) * (2 ^ a * 5 ^ c - 3 ^ d) ≤ 3 ^ d

/-- Main reduction theorem: one-sided Diophantine approximations `H1` and `H2` together imply
`OMA.S_mo_468790.main` (`exceptionalProportion → 0`). -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_468790.main := by
  intro h1 h2
  classical
  refine tendsto_of_window_bound ?_
  intro ε hε
  let K : ℕ := Nat.ceil (4 / ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hKε : 4 < (K : ℝ) * ε := by
    have h1' : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have h2' : (Nat.ceil (4 / ε) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast rfl
    have h3' : 4 / ε < (K : ℝ) := by linarith
    have h4' := mul_lt_mul_of_pos_right h3' hε
    rwa [div_mul_cancel₀ 4 (ne_of_gt hε)] at h4'
  obtain ⟨c₀, hc₀⟩ := h1 K
  obtain ⟨b₀, hb₀⟩ := h2 K
  let M : ℕ := max (5 ^ (2 * c₀)) (3 ^ (2 * b₀)) + 1
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  -- Step 1: Every odd 5-smooth `lo ≥ M` has a next 5-smooth number within `lo / (K * (log_5(4*lo) + 2))`.
  have hgap : ∀ lo : ℕ, M ≤ lo → lo ∈ Nat.smoothNumbers 6 → Odd lo →
      ∃ hi : ℕ, hi ∈ Nat.smoothNumbers 6 ∧ lo < hi ∧
        K * (Nat.log 5 (4 * lo) + 2) * (hi - lo) ≤ lo := by
    intro lo hloM hsm hodd
    obtain ⟨b, c, rfl⟩ := odd_smooth6_eq_pow hsm hodd
    by_cases hbc : 3 ^ b ≤ 5 ^ c
    · have hlo_le : 3 ^ b * 5 ^ c ≤ 5 ^ (2 * c) := by
        calc
          3 ^ b * 5 ^ c ≤ 5 ^ c * 5 ^ c := Nat.mul_le_mul_right _ hbc
          _ = 5 ^ (2 * c) := by rw [← pow_add, two_mul]
      have hc_ge : c₀ ≤ c := by
        have hlt : 5 ^ (2 * c₀) < 5 ^ (2 * c) := lt_of_lt_of_le (Nat.lt_of_succ_le (le_trans (Nat.succ_le_succ (le_max_left _ _)) hloM)) hlo_le
        have h2lt : 2 * c₀ < 2 * c := (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hlt
        omega
      have hlog_le : Nat.log 5 (4 * (3 ^ b * 5 ^ c)) ≤ 2 * c := by
        have h4lt : 4 * (3 ^ b * 5 ^ c) < 5 ^ (2 * c + 1) := by
          have : 4 * (3 ^ b * 5 ^ c) ≤ 4 * 5 ^ (2 * c) := Nat.mul_le_mul_left 4 hlo_le
          have hpos : 0 < 5 ^ (2 * c) := by positivity
          rw [pow_succ']
          omega
        have hlt := Nat.log_lt_of_lt_pow (by positivity) h4lt
        omega
      obtain ⟨a', b', d, hdc, hgt, happrox⟩ := hc₀ c hc_ge
      let hi : ℕ := 2 ^ a' * 3 ^ (b + b') * 5 ^ (c - d)
      have hhi_sm : hi ∈ Nat.smoothNumbers 6 := pow_two_three_five_mem_smooth6 _ _ _
      have hlo_fac : 3 ^ b * 5 ^ c = 5 ^ d * (3 ^ b * 5 ^ (c - d)) := by
        have h5 : 5 ^ c = 5 ^ d * 5 ^ (c - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdc]
        rw [h5]
        ring
      have hhi_fac : hi = 2 ^ a' * 3 ^ b' * (3 ^ b * 5 ^ (c - d)) := by
        dsimp only [hi]
        rw [pow_add]
        ring
      have hrem_pos : 0 < 3 ^ b * 5 ^ (c - d) := by positivity
      have hlo_lt_hi : 3 ^ b * 5 ^ c < hi := by
        rw [hlo_fac, hhi_fac]
        exact Nat.mul_lt_mul_of_pos_right hgt hrem_pos
      have hdiff : hi - 3 ^ b * 5 ^ c = (2 ^ a' * 3 ^ b' - 5 ^ d) * (3 ^ b * 5 ^ (c - d)) := by
        rw [hlo_fac, hhi_fac, Nat.mul_sub_right_distrib]
      have hbound : K * (Nat.log 5 (4 * (3 ^ b * 5 ^ c)) + 2) * (hi - 3 ^ b * 5 ^ c) ≤ 3 ^ b * 5 ^ c := by
        calc
          K * (Nat.log 5 (4 * (3 ^ b * 5 ^ c)) + 2) * (hi - 3 ^ b * 5 ^ c)
              ≤ K * (2 * c + 3) * (hi - 3 ^ b * 5 ^ c) := by
                apply Nat.mul_le_mul_right
                apply Nat.mul_le_mul_left
                omega
          _ = K * (2 * c + 3) * (2 ^ a' * 3 ^ b' - 5 ^ d) * (3 ^ b * 5 ^ (c - d)) := by
                rw [hdiff]
                ring
          _ ≤ 5 ^ d * (3 ^ b * 5 ^ (c - d)) := Nat.mul_le_mul_right _ happrox
          _ = 3 ^ b * 5 ^ c := hlo_fac.symm
      exact ⟨hi, hhi_sm, hlo_lt_hi, hbound⟩
    · have hcb : 5 ^ c < 3 ^ b := Nat.lt_of_not_le hbc
      have hlo_le : 3 ^ b * 5 ^ c ≤ 3 ^ (2 * b) := by
        calc
          3 ^ b * 5 ^ c ≤ 3 ^ b * 3 ^ b := Nat.mul_le_mul_left _ (le_of_lt hcb)
          _ = 3 ^ (2 * b) := by rw [← pow_add, two_mul]
      have hb_ge : b₀ ≤ b := by
        have hlt : 3 ^ (2 * b₀) < 3 ^ (2 * b) := lt_of_lt_of_le (Nat.lt_of_succ_le (le_trans (Nat.succ_le_succ (le_max_right _ _)) hloM)) hlo_le
        have h2lt : 2 * b₀ < 2 * b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
        omega
      have hlog_le : Nat.log 5 (4 * (3 ^ b * 5 ^ c)) ≤ 2 * b := by
        have h35 : 3 ^ (2 * b) ≤ 5 ^ (2 * b) := Nat.pow_le_pow_left (by decide) _
        have h4lt : 4 * (3 ^ b * 5 ^ c) < 5 ^ (2 * b + 1) := by
          have : 4 * (3 ^ b * 5 ^ c) ≤ 4 * 5 ^ (2 * b) := Nat.mul_le_mul_left 4 (le_trans hlo_le h35)
          have hpos : 0 < 5 ^ (2 * b) := by positivity
          rw [pow_succ']
          omega
        have hlt := Nat.log_lt_of_lt_pow (by positivity) h4lt
        omega
      obtain ⟨a', c', d, hdb, hgt, happrox⟩ := hb₀ b hb_ge
      let hi : ℕ := 2 ^ a' * 3 ^ (b - d) * 5 ^ (c + c')
      have hhi_sm : hi ∈ Nat.smoothNumbers 6 := pow_two_three_five_mem_smooth6 _ _ _
      have hlo_fac : 3 ^ b * 5 ^ c = 3 ^ d * (3 ^ (b - d) * 5 ^ c) := by
        have h3 : 3 ^ b = 3 ^ d * 3 ^ (b - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdb]
        rw [h3]
        ring
      have hhi_fac : hi = 2 ^ a' * 5 ^ c' * (3 ^ (b - d) * 5 ^ c) := by
        dsimp only [hi]
        rw [pow_add]
        ring
      have hrem_pos : 0 < 3 ^ (b - d) * 5 ^ c := by positivity
      have hlo_lt_hi : 3 ^ b * 5 ^ c < hi := by
        rw [hlo_fac, hhi_fac]
        exact Nat.mul_lt_mul_of_pos_right hgt hrem_pos
      have hdiff : hi - 3 ^ b * 5 ^ c = (2 ^ a' * 5 ^ c' - 3 ^ d) * (3 ^ (b - d) * 5 ^ c) := by
        rw [hlo_fac, hhi_fac, Nat.mul_sub_right_distrib]
      have hbound : K * (Nat.log 5 (4 * (3 ^ b * 5 ^ c)) + 2) * (hi - 3 ^ b * 5 ^ c) ≤ 3 ^ b * 5 ^ c := by
        calc
          K * (Nat.log 5 (4 * (3 ^ b * 5 ^ c)) + 2) * (hi - 3 ^ b * 5 ^ c)
              ≤ K * (2 * b + 3) * (hi - 3 ^ b * 5 ^ c) := by
                apply Nat.mul_le_mul_right
                apply Nat.mul_le_mul_left
                omega
          _ = K * (2 * b + 3) * (2 ^ a' * 5 ^ c' - 3 ^ d) * (3 ^ (b - d) * 5 ^ c) := by
                rw [hdiff]
                ring
          _ ≤ 3 ^ d * (3 ^ (b - d) * 5 ^ c) := Nat.mul_le_mul_right _ happrox
          _ = 3 ^ b * 5 ^ c := hlo_fac.symm
      exact ⟨hi, hhi_sm, hlo_lt_hi, hbound⟩
  -- Step 2: Apply the gap bound to every dyadic window `[N / 2, N)` for `N ≥ 4 * M`.
  refine ⟨4 * M, by omega, ?_⟩
  intro N hN
  -- Define `nextSmooth lo` as the least 5-smooth number strictly greater than `lo`.
  let nextSmooth : ℕ → ℕ := fun lo =>
    if h : ∃ hi, hi ∈ Nat.smoothNumbers 6 ∧ lo < hi then Nat.find h else 0
  have hnext_spec : ∀ lo, lo ∈ Nat.smoothNumbers 6 →
      nextSmooth lo ∈ Nat.smoothNumbers 6 ∧ lo < nextSmooth lo ∧
      ∀ m, m ∈ Nat.smoothNumbers 6 → lo < m → nextSmooth lo ≤ m := by
    intro lo hlo
    have hex : ∃ hi, hi ∈ Nat.smoothNumbers 6 ∧ lo < hi :=
      ⟨2 * lo, two_mul_mem_smooth6 hlo, by have := Nat.pos_of_ne_zero hlo.1; omega⟩
    have hfind := Nat.find_spec hex
    refine ⟨?_, ?_, ?_⟩
    · simpa [nextSmooth, hex] using hfind.1
    · simpa [nextSmooth, hex] using hfind.2
    · intro m hm hlt
      simpa [nextSmooth, hex] using Nat.find_min' hex ⟨hm, hlt⟩
  let Starts : Finset ℕ :=
    (Finset.Ico (N / 4) N).filter (fun lo => lo ∈ Nat.smoothNumbers 6 ∧ Odd lo ∧ N / 2 < nextSmooth lo)
  -- Every exceptional integer in `[N / 2, N)` lies in `[lo, nextSmooth lo)` for some `lo ∈ Starts`.
  have hcover : (Finset.Ico (N / 2) N).filter (· ∈ exceptional) ⊆
      Starts.biUnion (fun lo => Finset.Ico lo (nextSmooth lo)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨hn_lo, hn_hi⟩, lo, hi, hlo_sm, hhi_sm, hlo_odd, ⟨hlo_le_n, hn_lt_hi⟩, hno⟩ := hn
    have hhi_eq : hi = nextSmooth lo := by
      obtain ⟨hns_sm, hlo_lt_ns, hns_min⟩ := hnext_spec lo hlo_sm
      have hle1 : nextSmooth lo ≤ hi := hns_min hi hhi_sm (lt_of_le_of_lt hlo_le_n hn_lt_hi)
      have hle2 : hi ≤ nextSmooth lo := by
        by_contra hlt
        exact hno (nextSmooth lo) hns_sm ⟨hlo_lt_ns, Nat.lt_of_not_le hlt⟩
      omega
    have hns_le_2lo : nextSmooth lo ≤ 2 * lo := by
      have hlo_pos : 0 < lo := Nat.pos_of_ne_zero hlo_sm.1
      exact (hnext_spec lo hlo_sm).2.2 (2 * lo) (two_mul_mem_smooth6 hlo_sm) (by omega)
    rw [hhi_eq] at hn_lt_hi
    refine Finset.mem_biUnion.mpr ⟨lo, ?_, Finset.mem_Ico.mpr ⟨hlo_le_n, hn_lt_hi⟩⟩
    simp only [Finset.mem_filter, Finset.mem_Ico, Starts]
    exact ⟨⟨by omega, lt_of_le_of_lt hlo_le_n hn_hi⟩, hlo_sm, hlo_odd, lt_of_le_of_lt hn_lo hn_lt_hi⟩
  -- Bound `Starts.card ≤ Nat.log 5 N + 2`.
  have hStarts_card : Starts.card ≤ Nat.log 5 N + 2 := by
    let Slow := Starts.filter (fun lo => lo < N / 2)
    let Shigh := Starts.filter (fun lo => ¬ lo < N / 2)
    have hSlow_le : Slow.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro lo₁ h1 lo₂ h2
      simp only [Finset.mem_filter, Finset.mem_Ico, Slow, Starts] at h1 h2
      rcases lt_trichotomy lo₁ lo₂ with hlt | rfl | hgt
      · exfalso
        have hle := (hnext_spec lo₁ h1.1.2.1).2.2 lo₂ h2.1.2.1 hlt
        omega
      · rfl
      · exfalso
        have hle := (hnext_spec lo₂ h2.1.2.1).2.2 lo₁ h1.1.2.1 hgt
        omega
    have hShigh_sub : Shigh ⊆
        (Finset.Ico (N / 2) N).filter (fun lo => lo ∈ Nat.smoothNumbers 6 ∧ Odd lo) := by
      intro lo hlo
      simp only [Finset.mem_filter, Finset.mem_Ico, Shigh, Starts] at hlo ⊢
      exact ⟨⟨by omega, hlo.1.1.2⟩, hlo.1.2.1, hlo.1.2.2.1⟩
    have hShigh_le : Shigh.card ≤ Nat.log 5 N + 1 :=
      le_trans (Finset.card_le_card hShigh_sub) (card_odd_smooth6_Ico_le (by omega))
    have hpart : Starts.card = Slow.card + Shigh.card := by
      have hunion : Slow ∪ Shigh = Starts := by
        ext lo
        simp only [Finset.mem_union, Finset.mem_filter, Slow, Shigh]
        tauto
      have hdisj : Disjoint Slow Shigh := by
        rw [Finset.disjoint_left]
        intro lo h1 h2
        simp only [Finset.mem_filter, Slow, Shigh] at h1 h2
        exact h2.2 h1.2
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega
  -- Bound each gap in `Starts`.
  have hterm_le : ∀ lo ∈ Starts, K * (Nat.log 5 N + 2) * (nextSmooth lo - lo) ≤ N := by
    intro lo hlo
    simp only [Finset.mem_filter, Finset.mem_Ico, Starts] at hlo
    obtain ⟨⟨hlo_ge, hlo_lt⟩, hlo_sm, hlo_odd, hns_gt⟩ := hlo
    have hloM : M ≤ lo := by omega
    obtain ⟨hi, hhi_sm, hlo_lt_hi, hhi_bound⟩ := hgap lo hloM hlo_sm hlo_odd
    have hns_le_hi : nextSmooth lo ≤ hi := (hnext_spec lo hlo_sm).2.2 hi hhi_sm hlo_lt_hi
    have hns_le_2lo : nextSmooth lo ≤ 2 * lo := by
      have hlo_pos : 0 < lo := Nat.pos_of_ne_zero hlo_sm.1
      exact (hnext_spec lo hlo_sm).2.2 (2 * lo) (two_mul_mem_smooth6 hlo_sm) (by omega)
    have hN_le_4lo : N ≤ 4 * lo := by omega
    have hlog_mono : Nat.log 5 N ≤ Nat.log 5 (4 * lo) := Nat.log_mono_right hN_le_4lo
    calc
      K * (Nat.log 5 N + 2) * (nextSmooth lo - lo)
          ≤ K * (Nat.log 5 (4 * lo) + 2) * (hi - lo) := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul_left K (by omega)
            · omega
      _ ≤ lo := hhi_bound
      _ ≤ N := le_of_lt hlo_lt
  have hW_card_le : ((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card ≤
      ∑ lo ∈ Starts, (nextSmooth lo - lo) := by
    calc
      ((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card
          ≤ (Starts.biUnion (fun lo => Finset.Ico lo (nextSmooth lo))).card :=
            Finset.card_le_card hcover
      _ ≤ ∑ lo ∈ Starts, (Finset.Ico lo (nextSmooth lo)).card := Finset.card_biUnion_le
      _ = ∑ lo ∈ Starts, (nextSmooth lo - lo) := by
            refine Finset.sum_congr rfl fun lo _ => Nat.card_Ico lo (nextSmooth lo)
  have hmul_bound : K * (Nat.log 5 N + 2) * ((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card ≤
      (Nat.log 5 N + 2) * N := by
    calc
      K * (Nat.log 5 N + 2) * ((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card
          ≤ K * (Nat.log 5 N + 2) * ∑ lo ∈ Starts, (nextSmooth lo - lo) :=
            Nat.mul_le_mul_left _ hW_card_le
      _ = ∑ lo ∈ Starts, K * (Nat.log 5 N + 2) * (nextSmooth lo - lo) := Finset.mul_sum _ _ _
      _ ≤ ∑ _lo ∈ Starts, N := Finset.sum_le_sum hterm_le
      _ = Starts.card * N := by simp
      _ ≤ (Nat.log 5 N + 2) * N := Nat.mul_le_mul_right N hStarts_card
  have hKW_le : K * ((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card ≤ N := by
    have hlog_pos : 0 < Nat.log 5 N + 2 := by omega
    have h1 : (Nat.log 5 N + 2) * (K * ((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card) ≤
        (Nat.log 5 N + 2) * N := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_bound
    exact Nat.le_of_mul_le_mul_left h1 hlog_pos
  have hKW_real : (K : ℝ) * (((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hKW_le
  have hhalf_real : (N : ℝ) ≤ 2 * ((N - N / 2 : ℕ) : ℝ) := by
    have : N ≤ 2 * (N - N / 2) := by omega
    exact_mod_cast this
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hW_nonneg : (0 : ℝ) ≤ (((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card : ℝ) := by
    positivity
  have h1 : (((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card : ℝ) * (4 : ℝ) ≤
      (((Finset.Ico (N / 2) N).filter (· ∈ exceptional)).card : ℝ) * ((K : ℝ) * ε) :=
    mul_le_mul_of_nonneg_left (le_of_lt hKε) hW_nonneg
  nlinarith

end OMA.R_mo_468790_R1
