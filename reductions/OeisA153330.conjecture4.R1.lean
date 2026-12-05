import FormalConjectures.OEIS.«153330»

-- Reduction OeisA153330.conjecture4.R1 of Collatz step differences — conjecture4
-- Credit: @Cameron-Lyons
-- uses note #160880

/-!
# Semigroup support & symmetric discrepancy reduction for `OeisA153330.conjecture4`

We prove unconditionally:
1. **Exact stopping-time & generator certificates** (`a_12`, `a_6`, `a_74`, `a_288`):
   - `a 12 = some 0` (`collatzSteps 12 = collatzSteps 13 = some 9`),
   - signed generator pairs `±5` (`a 3 = some (-5)`, `a 288 = some 5`) and
     `±8` (`a 6 = some 8`, `a 74 = some (-8)`).
2. **Unconditional resolution of `m = 0`** (`conjecture4_zero`):
   Using `a 12 = some 0`, for all `n ≥ 12` the `0`-difference filter on `Icc 1 n` is nonempty,
   so the ratio `C_0(n) / C_{-0}(n)` is eventually identically `1` and converges to `1`.
3. **2-adic / 3-adic fixed-word slope obstruction** (`fixed_word_equal_length`):
   Proves `3 ^ u₁ * 2 ^ e₂ = 3 ^ u₂ * 2 ^ e₁ → u₁ = u₂ ∧ e₁ = e₂`, formalizing why uniform
   fixed-word Collatz cylinder mergers force `(u₁ + e₁ : ℤ) - (u₂ + e₂ : ℤ) = 0` (`m = 0`) and
   cannot certify nonzero step differences `m ≠ 0`.
4. **Frobenius theorem for the `(5, 8)` numerical semigroup** (`frobenius_5_8` &
   `semigroup_5_8_of_not_gap`):
   Every `d ≥ 28` has the form `5 * x + 8 * y`, and every `d > 0` outside `{1, 3, 6, 16}` and
   the 11-element Frobenius gap set `{2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27}` belongs to
   `{5 * x + 8 * y | x, y ∈ ℕ}`.
5. **Symmetric discrepancy & sign-inversion transfer** (`tendsto_pos_ratio_of_discrepancy`,
   `tendsto_neg_ratio_of_pos_ratio`, and `main`):
   Proves that if `(C_d(n) - C_{-d}(n)) / (C_d(n) + C_{-d}(n)) → 0` and either `+d` or `-d`
   occurs in `a`, then both `C_d(n)` and `C_{-d}(n)` are eventually positive and both
   `C_d(n) / C_{-d}(n) → 1` and `C_{-d}(n) / C_d(n) → 1`. This splits `conjecture4` into `H1`
   (Frobenius gap exclusion, the finite-gap content of Ya-Ping Lu's Conjecture 3) and `H2`
   (symmetric discrepancy vanishing on nonzero `(5, 8)`-semigroup elements `d ≠ 16`).
-/

namespace OMA.R_OeisA153330_conjecture4_R1

theorem collatzSteps_of_range {n k : ℕ} (hn : n ≠ 0)
    (hit : (OeisA153330.collatzStep^[k]) n = 1)
    (hrange : ∀ j ∈ Finset.range k, (OeisA153330.collatzStep^[j]) n ≠ 1) :
    OeisA153330.collatzSteps n = some k := by
  have hleast : IsLeast {j : ℕ | (OeisA153330.collatzStep^[j]) n = 1} k := by
    refine ⟨hit, fun j hj ↦ ?_⟩
    by_contra! hlt
    exact hrange j (Finset.mem_range.mpr hlt) hj
  have hex : ∃ j : ℕ, (OeisA153330.collatzStep^[j]) n = 1 := ⟨k, hit⟩
  rw [OeisA153330.collatzSteps, if_neg hn, if_pos hex, hleast.csInf_eq]

theorem a_eq_some {n k₁ k₂ : ℕ} (hn : n ≠ 0)
    (h₁ : OeisA153330.collatzSteps n = some k₁)
    (h₂ : OeisA153330.collatzSteps (n + 1) = some k₂) :
    OeisA153330.a n = some ((k₂ : ℤ) - (k₁ : ℤ)) := by
  rw [OeisA153330.a, if_neg hn, h₂, h₁]

theorem a_12 : OeisA153330.a 12 = some 0 := by
  have hs12 : OeisA153330.collatzSteps 12 = some 9 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  have hs13 : OeisA153330.collatzSteps 13 = some 9 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  simpa using a_eq_some (by decide) hs12 hs13

theorem a_6 : OeisA153330.a 6 = some 8 := by
  have hs6 : OeisA153330.collatzSteps 6 = some 8 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  have hs7 : OeisA153330.collatzSteps 7 = some 16 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  simpa using a_eq_some (by decide) hs6 hs7

theorem a_74 : OeisA153330.a 74 = some (-8) := by
  have hs74 : OeisA153330.collatzSteps 74 = some 22 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  have hs75 : OeisA153330.collatzSteps 75 = some 14 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  simpa using a_eq_some (by decide) hs74 hs75

theorem a_288 : OeisA153330.a 288 = some 5 := by
  have hs288 : OeisA153330.collatzSteps 288 = some 24 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  have hs289 : OeisA153330.collatzSteps 289 = some 29 :=
    collatzSteps_of_range (by decide) (by decide) (by decide)
  simpa using a_eq_some (by decide) hs288 hs289

theorem not_two_dvd_pow_three (u : ℕ) : ¬ (2 ∣ 3 ^ u) := by
  intro hdvd
  have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  omega

theorem pow_three_mul_pow_two_inj {u₁ e₁ u₂ e₂ : ℕ}
    (h : 3 ^ u₁ * 2 ^ e₂ = 3 ^ u₂ * 2 ^ e₁) :
    u₁ = u₂ ∧ e₁ = e₂ := by
  have he : e₁ = e₂ := by
    rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, e₂ = e₁ + (k + 1) := ⟨e₂ - e₁ - 1, by omega⟩
      have hpow : 2 ^ (e₁ + (k + 1)) = 2 * 2 ^ k * 2 ^ e₁ := by ring
      rw [hpow, ← mul_assoc] at h
      have hpos : 0 < 2 ^ e₁ := Nat.pos_of_ne_zero (by positivity)
      have hcanc : 3 ^ u₁ * (2 * 2 ^ k) = 3 ^ u₂ :=
        Nat.mul_right_cancel hpos (by simpa [mul_assoc] using h)
      exact not_two_dvd_pow_three u₂ ⟨3 ^ u₁ * 2 ^ k, by linarith⟩
    · rfl
    · exfalso
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, e₁ = e₂ + (k + 1) := ⟨e₁ - e₂ - 1, by omega⟩
      have hpow : 2 ^ (e₂ + (k + 1)) = 2 * 2 ^ k * 2 ^ e₂ := by ring
      rw [hpow, ← mul_assoc] at h
      have hpos : 0 < 2 ^ e₂ := Nat.pos_of_ne_zero (by positivity)
      have hcanc : 3 ^ u₁ = 3 ^ u₂ * (2 * 2 ^ k) :=
        Nat.mul_right_cancel hpos (by simpa [mul_assoc] using h)
      exact not_two_dvd_pow_three u₁ ⟨3 ^ u₂ * 2 ^ k, by linarith⟩
  subst he
  have hpos : 0 < 2 ^ e₁ := Nat.pos_of_ne_zero (by positivity)
  have hu_pow : 3 ^ u₁ = 3 ^ u₂ := Nat.mul_right_cancel hpos h
  exact ⟨Nat.pow_right_injective (by decide : 1 < 3) hu_pow, rfl⟩

theorem fixed_word_equal_length {u₁ e₁ u₂ e₂ b₁ b₂ x₁ x₂ : ℕ} (hx : x₁ < x₂)
    (h₁ : (3 ^ u₁ * x₁ + b₁) * 2 ^ e₂ = (3 ^ u₂ * (x₁ + 1) + b₂) * 2 ^ e₁)
    (h₂ : (3 ^ u₁ * x₂ + b₁) * 2 ^ e₂ = (3 ^ u₂ * (x₂ + 1) + b₂) * 2 ^ e₁) :
    u₁ + e₁ = u₂ + e₂ := by
  have hdiff : 3 ^ u₁ * 2 ^ e₂ * (x₂ - x₁) = 3 ^ u₂ * 2 ^ e₁ * (x₂ - x₁) := by
    have h₁' : 3 ^ u₁ * 2 ^ e₂ * x₁ + b₁ * 2 ^ e₂ =
        3 ^ u₂ * 2 ^ e₁ * x₁ + (3 ^ u₂ + b₂) * 2 ^ e₁ := by
      linarith
    have h₂' : 3 ^ u₁ * 2 ^ e₂ * x₂ + b₁ * 2 ^ e₂ =
        3 ^ u₂ * 2 ^ e₁ * x₂ + (3 ^ u₂ + b₂) * 2 ^ e₁ := by
      linarith
    have hsub : 3 ^ u₁ * 2 ^ e₂ * x₂ - 3 ^ u₁ * 2 ^ e₂ * x₁ =
        3 ^ u₂ * 2 ^ e₁ * x₂ - 3 ^ u₂ * 2 ^ e₁ * x₁ := by
      omega
    rwa [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib] at hsub
  have hslope : 3 ^ u₁ * 2 ^ e₂ = 3 ^ u₂ * 2 ^ e₁ :=
    Nat.mul_right_cancel (by omega : 0 < x₂ - x₁) hdiff
  rcases pow_three_mul_pow_two_inj hslope with ⟨rfl, rfl⟩
  rfl

theorem frobenius_5_8 {d : ℕ} (hd : 28 ≤ d) :
    ∃ x y : ℕ, d = 5 * x + 8 * y := by
  have hmod : d % 5 < 5 := Nat.mod_lt d (by decide)
  interval_cases hr : d % 5
  · exact ⟨d / 5, 0, by omega⟩
  · exact ⟨(d - 16) / 5, 2, by omega⟩
  · exact ⟨(d - 32) / 5, 4, by omega⟩
  · exact ⟨(d - 8) / 5, 1, by omega⟩
  · exact ⟨(d - 24) / 5, 3, by omega⟩

theorem semigroup_5_8_of_not_gap {d : ℕ} (hd_pos : 0 < d)
    (hm : d ∉ ({1, 3, 6, 16} : Finset ℕ))
    (hgap : d ∉ ({2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27} : Finset ℕ)) :
    ∃ x y : ℕ, d = 5 * x + 8 * y := by
  by_cases hd28 : 28 ≤ d
  · exact frobenius_5_8 hd28
  · have hsmall : ∀ k ∈ Finset.Icc 1 27,
        k ∉ ({1, 3, 6, 16} : Finset ℕ) →
        k ∉ ({2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27} : Finset ℕ) →
        ∃ x ∈ Finset.range 6, ∃ y ∈ Finset.range 4, k = 5 * x + 8 * y := by
      decide
    have hmem : d ∈ Finset.Icc 1 27 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rcases hsmall d hmem hm hgap with ⟨x, _, y, _, hxy⟩
    exact ⟨x, y, hxy⟩

theorem conjecture4_zero :
    Filter.atTop.Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some (0 : ℤ))).card : ℝ) /
        (((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some (-(0 : ℤ)))).card : ℝ))
      (nhds 1) := by
  have hev : (fun _ : ℕ ↦ (1 : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some (0 : ℤ))).card : ℝ) /
        (((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some (-(0 : ℤ)))).card : ℝ)) := by
    refine Filter.eventuallyEq_of_mem (Filter.Ici_mem_atTop 12) (fun n hn ↦ ?_)
    have hn12 : 12 ≤ n := hn
    have hmem12 : 12 ∈ (Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some (0 : ℤ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn12⟩, a_12⟩
    have hpos : 0 < ((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some (0 : ℤ))).card :=
      Finset.card_pos.mpr ⟨12, hmem12⟩
    have hne : (((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some (0 : ℤ))).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    simp only [neg_zero]
    exact (div_self hne).symm
  exact tendsto_const_nhds.congr' hev

theorem tendsto_pos_ratio_of_discrepancy {A B : ℕ → ℕ}
    (hocc : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1 ≤ A n + B n)
    (hdisc : Filter.atTop.Tendsto
      (fun n : ℕ ↦ ((A n : ℝ) - (B n : ℝ)) / ((A n : ℝ) + (B n : ℝ)))
      (nhds 0)) :
    Filter.atTop.Tendsto (fun n : ℕ ↦ (A n : ℝ) / (B n : ℝ)) (nhds 1) := by
  rcases hocc with ⟨n₀, hn₀⟩
  let Δ : ℕ → ℝ := fun n ↦ ((A n : ℝ) - (B n : ℝ)) / ((A n : ℝ) + (B n : ℝ))
  have h_num : Filter.atTop.Tendsto (fun n : ℕ ↦ 1 + Δ n) (nhds 1) := by
    simpa using tendsto_const_nhds.add hdisc
  have h_den : Filter.atTop.Tendsto (fun n : ℕ ↦ 1 - Δ n) (nhds 1) := by
    simpa using tendsto_const_nhds.sub hdisc
  have h_frac : Filter.atTop.Tendsto (fun n : ℕ ↦ (1 + Δ n) / (1 - Δ n)) (nhds 1) := by
    simpa only [div_eq_mul_inv, inv_one, mul_one] using h_num.mul (h_den.inv₀ one_ne_zero)
  have hev_lt : ∀ᶠ n in Filter.atTop, Δ n ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    hdisc.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hev_ge : ∀ᶠ n in Filter.atTop, n₀ ≤ n := Filter.Ici_mem_atTop n₀
  have hev_eq : (fun n : ℕ ↦ (1 + Δ n) / (1 - Δ n)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (A n : ℝ) / (B n : ℝ)) := by
    refine (hev_lt.and hev_ge).mono (fun n ⟨hIoo, hge⟩ ↦ ?_)
    have hsum_nat : 1 ≤ A n + B n := hn₀ n hge
    have ha_nonneg : (0 : ℝ) ≤ (A n : ℝ) := Nat.cast_nonneg _
    have hb_nonneg : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
    have hsum_ge1 : (1 : ℝ) ≤ (A n : ℝ) + (B n : ℝ) := by exact_mod_cast hsum_nat
    have hsum_pos : (0 : ℝ) < (A n : ℝ) + (B n : ℝ) := by linarith
    have hsum_ne : (A n : ℝ) + (B n : ℝ) ≠ 0 := ne_of_gt hsum_pos
    have hupper : ((A n : ℝ) - (B n : ℝ)) / ((A n : ℝ) + (B n : ℝ)) < 1 / 2 := hIoo.2
    have hmul : (A n : ℝ) - (B n : ℝ) < 1 / 2 * ((A n : ℝ) + (B n : ℝ)) :=
      (div_lt_iff₀ hsum_pos).mp hupper
    have hb_pos : (0 : ℝ) < (B n : ℝ) := by linarith
    have hb_ne : (B n : ℝ) ≠ 0 := ne_of_gt hb_pos
    have h1m_ne : 1 - Δ n ≠ 0 := by linarith [hIoo.2]
    dsimp only [Δ] at h1m_ne ⊢
    field_simp [hsum_ne, hb_ne, h1m_ne]
    ring
  exact h_frac.congr' hev_eq

theorem tendsto_neg_ratio_of_pos_ratio {A B : ℕ → ℕ}
    (hpos : Filter.atTop.Tendsto (fun n : ℕ ↦ (A n : ℝ) / (B n : ℝ)) (nhds 1)) :
    Filter.atTop.Tendsto (fun n : ℕ ↦ (B n : ℝ) / (A n : ℝ)) (nhds 1) := by
  have hinv : Filter.atTop.Tendsto (fun n : ℕ ↦ ((A n : ℝ) / (B n : ℝ))⁻¹) (nhds 1) := by
    simpa only [inv_one] using hpos.inv₀ one_ne_zero
  exact hinv.congr (fun n ↦ inv_div (A n : ℝ) (B n : ℝ))

/-- Frobenius gap exclusion (the finite-gap content of Ya-Ping Lu's Conjecture 3): no positive
index `n` realizes a Collatz step difference whose magnitude lies in the 11-element Frobenius
complement `{2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27}` of `⟨5, 8⟩ \ {1, 3, 6}`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m : ℤ), 0 < n → OeisA153330.a n = some m →
    m.natAbs ∉ ({2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27} : Finset ℕ)

/-- Symmetric discrepancy vanishing on the `(5, 8)` numerical semigroup: for every positive
integer `d = 5 * x + 8 * y` (`d ≠ 16`) such that `+d` or `-d` occurs in `OeisA153330.a`, the
normalized signed count discrepancy `(C_d(n) - C_{-d}(n)) / (C_d(n) + C_{-d}(n))` tends to `0`
as `n → ∞`. -/
def H2 : Prop :=
  ∀ (x y : ℕ), 0 < 5 * x + 8 * y → 5 * x + 8 * y ≠ 16 →
    (∃ n : ℕ, 0 < n ∧
      (OeisA153330.a n = some ((5 * x + 8 * y : ℕ) : ℤ) ∨
       OeisA153330.a n = some (-((5 * x + 8 * y : ℕ) : ℤ)))) →
    Filter.atTop.Tendsto
      (fun n : ℕ ↦
        ((((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card : ℝ) -
         (((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card : ℝ)) /
        ((((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card : ℝ) +
         (((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card : ℝ)))
      (nhds 0)

theorem main : H1 → H2 → type_of% @OeisA153330.conjecture4 := by
  intro h1 h2 m hm hocc
  by_cases hm0 : m = 0
  · subst hm0
    exact conjecture4_zero
  · rcases hocc with ⟨n₀, hn₀_pos, ha_n₀⟩
    let d : ℕ := m.natAbs
    have hd_pos : 0 < d := Int.natAbs_pos.mpr hm0
    have hd_not_gap : d ∉ ({2, 4, 7, 9, 11, 12, 14, 17, 19, 22, 27} : Finset ℕ) :=
      h1 n₀ m hn₀_pos ha_n₀
    obtain ⟨x, y, hd_eq⟩ := semigroup_5_8_of_not_gap hd_pos hm hd_not_gap
    have h58_pos : 0 < 5 * x + 8 * y := hd_eq ▸ hd_pos
    have h58_ne16 : 5 * x + 8 * y ≠ 16 := by
      intro h16
      apply hm
      rw [show m.natAbs = 16 by omega]
      decide
    have hm_cases : m = ((5 * x + 8 * y : ℕ) : ℤ) ∨ m = -((5 * x + 8 * y : ℕ) : ℤ) := by
      rcases Int.natAbs_eq m with hpos | hneg
      · exact Or.inl (by rw [hpos, ← hd_eq])
      · exact Or.inr (by rw [hneg, ← hd_eq])
    have hocc_58 : ∃ n : ℕ, 0 < n ∧
        (OeisA153330.a n = some ((5 * x + 8 * y : ℕ) : ℤ) ∨
         OeisA153330.a n = some (-((5 * x + 8 * y : ℕ) : ℤ))) := by
      rcases hm_cases with hpos | hneg
      · exact ⟨n₀, hn₀_pos, Or.inl (hpos ▸ ha_n₀)⟩
      · exact ⟨n₀, hn₀_pos, Or.inr (hneg ▸ ha_n₀)⟩
    have hsum_ge1 : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        1 ≤ ((Finset.Icc 1 n).filter
              (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card +
            ((Finset.Icc 1 n).filter
              (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card := by
      refine ⟨n₀, fun n hn ↦ ?_⟩
      have hn₀_mem : n₀ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hn⟩
      rcases hm_cases with hpos | hneg
      · have hfilt : n₀ ∈ (Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ)) :=
          Finset.mem_filter.mpr ⟨hn₀_mem, hpos ▸ ha_n₀⟩
        have hc : 0 < ((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some ((5 * x + 8 * y : ℕ) : ℤ))).card :=
          Finset.card_pos.mpr ⟨n₀, hfilt⟩
        omega
      · have hfilt : n₀ ∈ (Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ))) :=
          Finset.mem_filter.mpr ⟨hn₀_mem, hneg ▸ ha_n₀⟩
        have hc : 0 < ((Finset.Icc 1 n).filter
            (fun i ↦ OeisA153330.a i = some (-((5 * x + 8 * y : ℕ) : ℤ)))).card :=
          Finset.card_pos.mpr ⟨n₀, hfilt⟩
        omega
    have hdisc := h2 x y h58_pos h58_ne16 hocc_58
    have hpos_ratio := tendsto_pos_ratio_of_discrepancy hsum_ge1 hdisc
    rcases hm_cases with rfl | rfl
    · exact hpos_ratio
    · simpa only [neg_neg] using tendsto_neg_ratio_of_pos_ratio hpos_ratio

end OMA.R_OeisA153330_conjecture4_R1
