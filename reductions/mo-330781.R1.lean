import OMAStatements.S_mo_330781
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact 2-adic and 3-adic classification reduction of MO 330781 (Mini-abc conjecture)

We reduce `OMA.S_mo_330781.main` (the mini-`abc` finiteness conjecture with only the
primes `2` and `3` reduced in `restrictedRadical`) to an exact equivalence
`main ↔ H1 ∧ H2` that completely eliminates `restrictedRadical` (replacing it with
`6 * A * B * C`), rules out all degenerate placements of `{2, 3}`, and forces both
exponents `u ≥ 2` and `v ≥ 2`:

- **`H1` (`3^v * A + B = 2^u * C` family):**
  For every `ε > 0`, only finitely many `(u, v, A, B, C)` with `2 ≤ u`, `2 ≤ v`,
  `0 < A`, `0 < B`, `0 < C`, `Nat.Coprime (A * B * C) 6`, `Nat.Coprime (3 ^ v * A) B`,
  and `3 ^ v * A + B = 2 ^ u * C` satisfy
  `1 + ε < Real.log ((2 ^ u * C : ℕ) : ℝ) / Real.log ((6 * A * B * C : ℕ) : ℝ)`.
- **`H2` (`2^u * A + B = 3^v * C` family):**
  For every `ε > 0`, only finitely many `(u, v, A, B, C)` with `2 ≤ u`, `2 ≤ v`,
  `0 < A`, `0 < B`, `0 < C`, `Nat.Coprime (A * B * C) 6`, `Nat.Coprime (2 ^ u * A) B`,
  and `2 ^ u * A + B = 3 ^ v * C` satisfy
  `1 + ε < Real.log ((3 ^ v * C : ℕ) : ℝ) / Real.log ((6 * A * B * C : ℕ) : ℝ)`.

Unconditionally proved here:
1. Exact `{2, 3}`-decomposition of any positive integer `n = 2^u * 3^v * r` with
   `Nat.Coprime r 6` and `restrictedRadical n = r * (if 2 ∣ n then 2 else 1) * (if 3 ∣ n then 3 else 1)`.
2. Strict radical inequality: `2 ≤ restrictedRadical (a * b * c) < c` for every
   primitive triple with quality `> 1 + ε` (`ε > 0`).
3. Unconditional elimination of all degenerate placements (`2 ∤ c ∧ 3 ∤ c`, `2 ∣ c ∧ 3 ∣ c`,
   and `2 ∣ c ∧ 3 ∤ a * b * c`) and all small exponents (`u ≤ 1` or `v ≤ 1`).
4. Exact equivalence `main ↔ H1 ∧ H2` (`reduction_mp` and `main`).
-/

namespace OMA.R_mo_330781_R1

open OMA.S_mo_330781

/-! ### Part 1: Exact `{2, 3}`-decomposition and `restrictedRadical` evaluation -/

lemma coprime_six_iff (n : ℕ) : Nat.Coprime n 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
  constructor
  · intro h
    constructor
    · intro h2
      have h26 : 2 ∣ 6 := by decide
      have := Nat.dvd_gcd h2 h26
      rw [h.gcd_eq_one] at this
      omega
    · intro h3
      have h36 : 3 ∣ 6 := by decide
      have := Nat.dvd_gcd h3 h36
      rw [h.gcd_eq_one] at this
      omega
  · rintro ⟨h2, h3⟩
    have hc2 : Nat.Coprime n 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
    have hc3 : Nat.Coprime n 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm
    simpa using hc2.mul_right hc3

lemma pow_two_mul_pow_three_dvd (n : ℕ) :
    2 ^ n.factorization 2 * 3 ^ n.factorization 3 ∣ n := by
  have h2 : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h3 : 3 ^ n.factorization 3 ∣ n := Nat.ordProj_dvd n 3
  have hcop : Nat.Coprime (2 ^ n.factorization 2) (3 ^ n.factorization 3) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  exact hcop.mul_dvd_of_dvd_of_dvd h2 h3

lemma decomp_23 {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, 0 < r ∧ Nat.Coprime r 6 ∧
      n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * r := by
  rcases pow_two_mul_pow_three_dvd n with ⟨r, hr⟩
  have hrpos : 0 < r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this, mul_zero] at hr
    omega
  refine ⟨r, hrpos, ?_, hr⟩
  rw [coprime_six_iff]
  constructor
  · intro h2r
    have hdvd : 2 ^ (n.factorization 2 + 1) ∣ n := by
      rcases h2r with ⟨q, rfl⟩
      refine ⟨3 ^ n.factorization 3 * q, ?_⟩
      calc
        n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * (2 * q) := hr
        _ = 2 ^ (n.factorization 2 + 1) * (3 ^ n.factorization 3 * q) := by rw [pow_succ]; ring
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd
    omega
  · intro h3r
    have hdvd : 3 ^ (n.factorization 3 + 1) ∣ n := by
      rcases h3r with ⟨q, rfl⟩
      refine ⟨2 ^ n.factorization 2 * q, ?_⟩
      calc
        n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * (3 * q) := hr
        _ = 3 ^ (n.factorization 3 + 1) * (2 ^ n.factorization 2 * q) := by rw [pow_succ]; ring
    have hle := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp hdvd
    omega

lemma factorization_two_of_decomp {u v r : ℕ} (hr : Nat.Coprime r 6) :
    (2 ^ u * 3 ^ v * r).factorization 2 = u := by
  have hr0 : r ≠ 0 := by
    intro h; subst h; simp [Nat.Coprime] at hr
  have hne1 : 2 ^ u ≠ 0 := by positivity
  have hne2 : 3 ^ v ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hr0, Nat.factorization_mul hne1 hne2]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have h32 : (Finsupp.single 3 v) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
  have hr2 : r.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ((coprime_six_iff r).mp hr).1
  rw [h32, hr2]
  omega

lemma factorization_three_of_decomp {u v r : ℕ} (hr : Nat.Coprime r 6) :
    (2 ^ u * 3 ^ v * r).factorization 3 = v := by
  have hr0 : r ≠ 0 := by
    intro h; subst h; simp [Nat.Coprime] at hr
  have hne1 : 2 ^ u ≠ 0 := by positivity
  have hne2 : 3 ^ v ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hr0, Nat.factorization_mul hne1 hne2]
  simp only [Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have h23 : (Finsupp.single 2 u) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
  have hr3 : r.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd ((coprime_six_iff r).mp hr).2
  rw [h23, hr3]
  omega

lemma restrictedRadical_of_decomp {u v r : ℕ} (hr : Nat.Coprime r 6) :
    restrictedRadical (2 ^ u * 3 ^ v * r) =
      r * (if 0 < u then 2 else 1) * (if 0 < v then 3 else 1) := by
  unfold restrictedRadical
  rw [factorization_two_of_decomp hr, factorization_three_of_decomp hr]
  have hpos : 0 < 2 ^ u * 3 ^ v := by positivity
  rw [Nat.mul_div_cancel_left r hpos]
  have h2iff : 2 ∣ 2 ^ u * 3 ^ v * r ↔ 0 < u := by
    have hne : 2 ^ u * 3 ^ v * r ≠ 0 := by
      have hr0 : r ≠ 0 := by intro h; subst h; simp [Nat.Coprime] at hr
      positivity
    rw [Nat.prime_two.dvd_iff_one_le_factorization hne, factorization_two_of_decomp hr]
    omega
  have h3iff : 3 ∣ 2 ^ u * 3 ^ v * r ↔ 0 < v := by
    have hne : 2 ^ u * 3 ^ v * r ≠ 0 := by
      have hr0 : r ≠ 0 := by intro h; subst h; simp [Nat.Coprime] at hr
      positivity
    rw [Nat.prime_three.dvd_iff_one_le_factorization hne, factorization_three_of_decomp hr]
    omega
  simp only [h2iff, h3iff]

lemma two_le_restrictedRadical {n : ℕ} (hn : 2 ≤ n) : 2 ≤ restrictedRadical n := by
  obtain ⟨r, hrpos, hrcop, hneq⟩ := decomp_23 (by omega : 0 < n)
  rw [hneq, restrictedRadical_of_decomp hrcop]
  by_cases hu : 0 < n.factorization 2
  · rw [if_pos hu]
    split_ifs <;> nlinarith
  · by_cases hv : 0 < n.factorization 3
    · rw [if_neg hu, if_pos hv]
      nlinarith
    · have hu0 : n.factorization 2 = 0 := by omega
      have hv0 : n.factorization 3 = 0 := by omega
      rw [hu0, hv0] at hneq
      simp only [pow_zero, mul_one, one_mul] at hneq
      rw [if_neg hu, if_neg hv, mul_one, mul_one]
      omega

lemma restrictedRadical_lt_of_quality {a b c : ℕ} {ε : ℝ} (hε : 0 < ε)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = c)
    (hqual : 1 + ε < Real.log (c : ℝ) / Real.log (restrictedRadical (a * b * c) : ℝ)) :
    restrictedRadical (a * b * c) < c := by
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  have hc2 : 2 ≤ c := by omega
  have hprod : 2 ≤ a * b * c := by nlinarith
  have hrad2 : 2 ≤ restrictedRadical (a * b * c) := two_le_restrictedRadical hprod
  have hrad_gt1 : (1 : ℝ) < (restrictedRadical (a * b * c) : ℝ) := by
    exact_mod_cast (by omega : 1 < restrictedRadical (a * b * c))
  have hlog_pos : 0 < Real.log (restrictedRadical (a * b * c) : ℝ) := Real.log_pos hrad_gt1
  have hlt_log : Real.log (restrictedRadical (a * b * c) : ℝ) < Real.log (c : ℝ) := by
    rw [lt_div_iff₀ hlog_pos] at hqual
    nlinarith
  have hlt_R : (restrictedRadical (a * b * c) : ℝ) < (c : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    by_contra hle
    push Not at hle
    have := Real.log_le_log hc_pos hle
    linarith
  exact_mod_cast hlt_R

/-! ### Part 2: Residual hypotheses `H1`, `H2` and exact equivalence -/

/-- Residual Hypothesis 1 (`3^v * A + B = 2^u * C` family):
for every `ε > 0`, only finitely many `(u, v, A, B, C)` with `2 ≤ u`, `2 ≤ v`,
`0 < A`, `0 < B`, `0 < C`, `Nat.Coprime (A * B * C) 6`, `Nat.Coprime (3 ^ v * A) B`,
and `3 ^ v * A + B = 2 ^ u * C` satisfy
`1 + ε < log (2 ^ u * C) / log (6 * A * B * C)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {q : ℕ × ℕ × ℕ × ℕ × ℕ |
      let u := q.1
      let v := q.2.1
      let A := q.2.2.1
      let B := q.2.2.2.1
      let C := q.2.2.2.2
      2 ≤ u ∧ 2 ≤ v ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
        Nat.Coprime (A * B * C) 6 ∧
        Nat.Coprime (3 ^ v * A) B ∧
        3 ^ v * A + B = 2 ^ u * C ∧
        1 + ε < Real.log ((2 ^ u * C : ℕ) : ℝ) /
          Real.log ((6 * A * B * C : ℕ) : ℝ)}.Finite

/-- Residual Hypothesis 2 (`2^u * A + B = 3^v * C` family):
for every `ε > 0`, only finitely many `(u, v, A, B, C)` with `2 ≤ u`, `2 ≤ v`,
`0 < A`, `0 < B`, `0 < C`, `Nat.Coprime (A * B * C) 6`, `Nat.Coprime (2 ^ u * A) B`,
and `2 ^ u * A + B = 3 ^ v * C` satisfy
`1 + ε < log (3 ^ v * C) / log (6 * A * B * C)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {q : ℕ × ℕ × ℕ × ℕ × ℕ |
      let u := q.1
      let v := q.2.1
      let A := q.2.2.1
      let B := q.2.2.2.1
      let C := q.2.2.2.2
      2 ≤ u ∧ 2 ≤ v ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
        Nat.Coprime (A * B * C) 6 ∧
        Nat.Coprime (2 ^ u * A) B ∧
        2 ^ u * A + B = 3 ^ v * C ∧
        1 + ε < Real.log ((3 ^ v * C : ℕ) : ℝ) /
          Real.log ((6 * A * B * C : ℕ) : ℝ)}.Finite

lemma coprime_parts_of_mul_coprime_six {A B C : ℕ} (h : Nat.Coprime (A * B * C) 6) :
    Nat.Coprime A 6 ∧ Nat.Coprime B 6 ∧ Nat.Coprime C 6 := by
  rcases Nat.coprime_mul_iff_left.mp h with ⟨hAB, hC⟩
  rcases Nat.coprime_mul_iff_left.mp hAB with ⟨hA, hB⟩
  exact ⟨hA, hB, hC⟩

lemma reduction_mp (hmain : type_of% @OMA.S_mo_330781.main) : H1 ∧ H2 := by
  constructor
  · intro ε hε
    let f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
      fun q => (3 ^ q.2.1 * q.2.2.1, q.2.2.2.1, 2 ^ q.1 * q.2.2.2.2)
    have hfin := hmain ε hε
    refine Set.Finite.of_finite_image (f := f) ?_ ?_
    · refine hfin.subset ?_
      rintro t ⟨⟨u, v, A, B, C⟩, ⟨hu, hv, hA, hB, hC, hcop6, hcopAB, heq, hqual⟩, rfl⟩
      dsimp only [f] at hu hv hA hB hC hcop6 hcopAB heq hqual ⊢
      have hprod : 3 ^ v * A * B * (2 ^ u * C) = 2 ^ u * 3 ^ v * (A * B * C) := by ring
      have hrad : restrictedRadical (3 ^ v * A * B * (2 ^ u * C)) = 6 * A * B * C := by
        rw [hprod, restrictedRadical_of_decomp hcop6, if_pos (by omega), if_pos (by omega)]
        ring
      refine ⟨by positivity, hB, heq, hcopAB, ?_⟩
      rwa [hrad]
    · rintro ⟨u₁, v₁, A₁, B₁, C₁⟩ h₁ ⟨u₂, v₂, A₂, B₂, C₂⟩ h₂ hfeq
      rcases h₁ with ⟨_, _, _, _, _, hcop1, _, _, _⟩
      rcases h₂ with ⟨_, _, _, _, _, hcop2, _, _, _⟩
      dsimp only at hcop1 hcop2
      rcases coprime_parts_of_mul_coprime_six hcop1 with ⟨hA1, _, hC1⟩
      rcases coprime_parts_of_mul_coprime_six hcop2 with ⟨hA2, _, hC2⟩
      simp only [f, Prod.mk.injEq] at hfeq
      rcases hfeq with ⟨h3A, hB, h2C⟩
      have hv_eq : v₁ = v₂ := by
        have h1 : (2 ^ 0 * 3 ^ v₁ * A₁).factorization 3 = v₁ := factorization_three_of_decomp hA1
        have h2 : (2 ^ 0 * 3 ^ v₂ * A₂).factorization 3 = v₂ := factorization_three_of_decomp hA2
        simp only [pow_zero, one_mul] at h1 h2
        rw [← h1, h3A, h2]
      subst hv_eq
      have hA_eq : A₁ = A₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h3A
      have hu_eq : u₁ = u₂ := by
        have h1 : (2 ^ u₁ * 3 ^ 0 * C₁).factorization 2 = u₁ := factorization_two_of_decomp hC1
        have h2 : (2 ^ u₂ * 3 ^ 0 * C₂).factorization 2 = u₂ := factorization_two_of_decomp hC2
        simp only [pow_zero, mul_one] at h1 h2
        rw [← h1, h2C, h2]
      subst hu_eq
      have hC_eq : C₁ = C₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h2C
      subst hA_eq; subst hB; subst hC_eq
      rfl
  · intro ε hε
    let f : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
      fun q => (2 ^ q.1 * q.2.2.1, q.2.2.2.1, 3 ^ q.2.1 * q.2.2.2.2)
    have hfin := hmain ε hε
    refine Set.Finite.of_finite_image (f := f) ?_ ?_
    · refine hfin.subset ?_
      rintro t ⟨⟨u, v, A, B, C⟩, ⟨hu, hv, hA, hB, hC, hcop6, hcopAB, heq, hqual⟩, rfl⟩
      dsimp only [f] at hu hv hA hB hC hcop6 hcopAB heq hqual ⊢
      have hprod : 2 ^ u * A * B * (3 ^ v * C) = 2 ^ u * 3 ^ v * (A * B * C) := by ring
      have hrad : restrictedRadical (2 ^ u * A * B * (3 ^ v * C)) = 6 * A * B * C := by
        rw [hprod, restrictedRadical_of_decomp hcop6, if_pos (by omega), if_pos (by omega)]
        ring
      refine ⟨by positivity, hB, heq, hcopAB, ?_⟩
      rwa [hrad]
    · rintro ⟨u₁, v₁, A₁, B₁, C₁⟩ h₁ ⟨u₂, v₂, A₂, B₂, C₂⟩ h₂ hfeq
      rcases h₁ with ⟨_, _, _, _, _, hcop1, _, _, _⟩
      rcases h₂ with ⟨_, _, _, _, _, hcop2, _, _, _⟩
      dsimp only at hcop1 hcop2
      rcases coprime_parts_of_mul_coprime_six hcop1 with ⟨hA1, _, hC1⟩
      rcases coprime_parts_of_mul_coprime_six hcop2 with ⟨hA2, _, hC2⟩
      simp only [f, Prod.mk.injEq] at hfeq
      rcases hfeq with ⟨h2A, hB, h3C⟩
      have hu_eq : u₁ = u₂ := by
        have h1 : (2 ^ u₁ * 3 ^ 0 * A₁).factorization 2 = u₁ := factorization_two_of_decomp hA1
        have h2 : (2 ^ u₂ * 3 ^ 0 * A₂).factorization 2 = u₂ := factorization_two_of_decomp hA2
        simp only [pow_zero, mul_one] at h1 h2
        rw [← h1, h2A, h2]
      subst hu_eq
      have hA_eq : A₁ = A₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h2A
      have hv_eq : v₁ = v₂ := by
        have h1 : (2 ^ 0 * 3 ^ v₁ * C₁).factorization 3 = v₁ := factorization_three_of_decomp hC1
        have h2 : (2 ^ 0 * 3 ^ v₂ * C₂).factorization 3 = v₂ := factorization_three_of_decomp hC2
        simp only [pow_zero, one_mul] at h1 h2
        rw [← h1, h3C, h2]
      subst hv_eq
      have hC_eq : C₁ = C₂ := Nat.eq_of_mul_eq_mul_left (by positivity) h3C
      subst hA_eq; subst hB; subst hC_eq
      rfl

lemma add_le_two_mul_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : x + y ≤ 2 * (x * y) := by
  have h1 : x ≤ x * y := Nat.le_mul_of_pos_right x hy
  have h2 : y ≤ x * y := Nat.le_mul_of_pos_left y hx
  omega

lemma three_mul_add_le_six_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    3 * x + y ≤ 6 * (x * y) := by
  have h1 : x ≤ x * y := Nat.le_mul_of_pos_right x hy
  have h2 : y ≤ x * y := Nat.le_mul_of_pos_left y hx
  omega

lemma reduction_mpr (h1 : H1) (h2 : H2) : type_of% @OMA.S_mo_330781.main := by
  intro ε hε
  let S1 : Set (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    {q |
      let u := q.1; let v := q.2.1; let A := q.2.2.1; let B := q.2.2.2.1; let C := q.2.2.2.2
      2 ≤ u ∧ 2 ≤ v ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
        Nat.Coprime (A * B * C) 6 ∧ Nat.Coprime (3 ^ v * A) B ∧
        3 ^ v * A + B = 2 ^ u * C ∧
        1 + ε < Real.log ((2 ^ u * C : ℕ) : ℝ) / Real.log ((6 * A * B * C : ℕ) : ℝ)}
  let S2 : Set (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    {q |
      let u := q.1; let v := q.2.1; let A := q.2.2.1; let B := q.2.2.2.1; let C := q.2.2.2.2
      2 ≤ u ∧ 2 ≤ v ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
        Nat.Coprime (A * B * C) 6 ∧ Nat.Coprime (2 ^ u * A) B ∧
        2 ^ u * A + B = 3 ^ v * C ∧
        1 + ε < Real.log ((3 ^ v * C : ℕ) : ℝ) / Real.log ((6 * A * B * C : ℕ) : ℝ)}
  let f1a : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun q => (3 ^ q.2.1 * q.2.2.1, q.2.2.2.1, 2 ^ q.1 * q.2.2.2.2)
  let f1b : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun q => (q.2.2.2.1, 3 ^ q.2.1 * q.2.2.1, 2 ^ q.1 * q.2.2.2.2)
  let f2a : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun q => (2 ^ q.1 * q.2.2.1, q.2.2.2.1, 3 ^ q.2.1 * q.2.2.2.2)
  let f2b : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun q => (q.2.2.2.1, 2 ^ q.1 * q.2.2.1, 3 ^ q.2.1 * q.2.2.2.2)
  have hfin_union : ((f1a '' S1 ∪ f1b '' S1) ∪ (f2a '' S2 ∪ f2b '' S2)).Finite :=
    (((h1 ε hε).image f1a).union ((h1 ε hε).image f1b)).union
      (((h2 ε hε).image f2a).union ((h2 ε hε).image f2b))
  refine hfin_union.subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hab, hcop, hqual⟩
  dsimp only at ha hb hab hcop hqual
  have hc : 0 < c := by omega
  have hrad_lt : restrictedRadical (a * b * c) < c :=
    restrictedRadical_lt_of_quality hε ha hb hab hqual
  obtain ⟨A, hApos, hAcop, ha_eq⟩ := decomp_23 ha
  obtain ⟨B, hBpos, hBcop, hb_eq⟩ := decomp_23 hb
  obtain ⟨C, hCpos, hCcop, hc_eq⟩ := decomp_23 hc
  set ua := a.factorization 2
  set va := a.factorization 3
  set ub := b.factorization 2
  set vb := b.factorization 3
  set uc := c.factorization 2
  set vc := c.factorization 3
  have hABC_cop : Nat.Coprime (A * B * C) 6 := (hAcop.mul_left hBcop).mul_left hCcop
  have hprod_eq : a * b * c = 2 ^ (ua + ub + uc) * 3 ^ (va + vb + vc) * (A * B * C) := by
    rw [ha_eq, hb_eq, hc_eq]
    simp only [pow_add]
    ring
  have hrad_eq : restrictedRadical (a * b * c) =
      A * B * C * (if 0 < ua + ub + uc then 2 else 1) * (if 0 < va + vb + vc then 3 else 1) := by
    rw [hprod_eq, restrictedRadical_of_decomp hABC_cop]
  have hAB_pos : 0 < A * B := Nat.mul_pos hApos hBpos
  have hC_le_ABC : C ≤ A * B * C := Nat.le_mul_of_pos_left C hAB_pos
  have hAB_le_ABC : A * B ≤ A * B * C := Nat.le_mul_of_pos_right (A * B) hCpos
  have hcop_ac : Nat.Coprime a c := by
    rw [← hab]
    exact Nat.coprime_self_add_right.mpr hcop
  have hcop_bc : Nat.Coprime b c := by
    rw [← hab, add_comm]
    exact Nat.coprime_self_add_right.mpr hcop.symm
  have hval_zero : ∀ {x y p : ℕ}, p.Prime → 0 < x → 0 < y → Nat.Coprime x y →
      0 < x.factorization p → y.factorization p = 0 := by
    intro x y p hp hx hy hxy hpx
    by_contra hpy
    have hpx_dvd : p ∣ x := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
    have hpy_dvd : p ∣ y := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
    have hpgcd : p ∣ Nat.gcd x y := Nat.dvd_gcd hpx_dvd hpy_dvd
    rw [hxy.gcd_eq_one] at hpgcd
    exact hp.not_dvd_one hpgcd
  by_cases huc : 0 < uc
  · by_cases hvc : 0 < vc
    · have hua0 : ua = 0 := hval_zero Nat.prime_two hc ha hcop_ac.symm huc
      have hub0 : ub = 0 := hval_zero Nat.prime_two hc hb hcop_bc.symm huc
      have hva0 : va = 0 := hval_zero Nat.prime_three hc ha hcop_ac.symm hvc
      have hvb0 : vb = 0 := hval_zero Nat.prime_three hc hb hcop_bc.symm hvc
      rw [hua0, hva0] at ha_eq; simp only [pow_zero, mul_one, one_mul] at ha_eq
      rw [hub0, hvb0] at hb_eq; simp only [pow_zero, mul_one, one_mul] at hb_eq
      rw [hrad_eq, if_pos (by omega), if_pos (by omega)] at hrad_lt
      have hadd := add_le_two_mul_mul hApos hBpos
      omega
    · have hvc0 : vc = 0 := by omega
      have hua0 : ua = 0 := hval_zero Nat.prime_two hc ha hcop_ac.symm huc
      have hub0 : ub = 0 := hval_zero Nat.prime_two hc hb hcop_bc.symm huc
      rw [hua0] at ha_eq; simp only [pow_zero, one_mul] at ha_eq
      rw [hub0] at hb_eq; simp only [pow_zero, one_mul] at hb_eq
      rw [hvc0] at hc_eq; simp only [pow_zero, mul_one] at hc_eq
      have huc2 : 2 ≤ uc := by
        by_contra hlt
        have huc1 : uc = 1 := by omega
        rw [huc1, pow_one] at hc_eq
        rw [hrad_eq, if_pos (by omega)] at hrad_lt
        have hge : 1 ≤ if 0 < va + vb + vc then 3 else 1 := by split_ifs <;> omega
        have hle1 : 2 * C ≤ A * B * C * 2 := by omega
        have hle2 : A * B * C * 2 ≤ A * B * C * 2 * (if 0 < va + vb + vc then 3 else 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      by_cases hva : 0 < va
      · have hvb0 : vb = 0 := hval_zero Nat.prime_three ha hb hcop hva
        rw [hvb0] at hb_eq; simp only [pow_zero, one_mul] at hb_eq
        have hrad6 : restrictedRadical (a * b * c) = 6 * A * B * C := by
          rw [hrad_eq, if_pos (by omega), if_pos (by omega)]; ring
        have hva2 : 2 ≤ va := by
          by_contra hlt
          have hva1 : va = 1 := by omega
          rw [hva1, pow_one] at ha_eq
          rw [hrad6] at hrad_lt
          have hadd := three_mul_add_le_six_mul hApos hBpos
          have h6 : 6 * (A * B) ≤ 6 * A * B * C := by
            have : 6 * A * B * C = 6 * (A * B * C) := by ring
            omega
          omega
        left; left
        refine ⟨(uc, va, A, B, C), ⟨huc2, hva2, hApos, hBpos, hCpos, hABC_cop, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only; rwa [← ha_eq, ← hb_eq]
        · dsimp only; rw [← ha_eq, ← hb_eq, ← hc_eq, hab]
        · dsimp only; rw [← hc_eq, ← hrad6]; exact hqual
        · simp [f1a, ← ha_eq, ← hb_eq, ← hc_eq]
      · have hva0 : va = 0 := by omega
        rw [hva0] at ha_eq; simp only [pow_zero, one_mul] at ha_eq
        by_cases hvb : 0 < vb
        · have hrad6 : restrictedRadical (a * b * c) = 6 * B * A * C := by
            rw [hrad_eq, if_pos (by omega), if_pos (by omega)]; ring
          have hvb2 : 2 ≤ vb := by
            by_contra hlt
            have hvb1 : vb = 1 := by omega
            rw [hvb1, pow_one] at hb_eq
            rw [hrad6] at hrad_lt
            have hadd := three_mul_add_le_six_mul hBpos hApos
            have h6 : 6 * (B * A) ≤ 6 * B * A * C := by
              have hBA_le : B * A ≤ B * A * C := Nat.le_mul_of_pos_right _ hCpos
              have : 6 * B * A * C = 6 * (B * A * C) := by ring
              omega
            omega
          left; right
          refine ⟨(uc, vb, B, A, C), ⟨huc2, hvb2, hBpos, hApos, hCpos, ?_, ?_, ?_, ?_⟩, ?_⟩
          · dsimp only
            have : B * A * C = A * B * C := by ring
            rwa [this]
          · dsimp only; rw [← ha_eq, ← hb_eq]; exact hcop.symm
          · dsimp only; rw [← ha_eq, ← hb_eq, ← hc_eq, add_comm, hab]
          · dsimp only; rw [← hc_eq, ← hrad6]; exact hqual
          · simp [f1b, ← ha_eq, ← hb_eq, ← hc_eq]
        · have hvb0 : vb = 0 := by omega
          rw [hvb0] at hb_eq; simp only [pow_zero, one_mul] at hb_eq
          rw [hrad_eq, if_pos (by omega)] at hrad_lt
          have hge : 1 ≤ if 0 < va + vb + vc then 3 else 1 := by split_ifs <;> omega
          have hadd := add_le_two_mul_mul hApos hBpos
          have hle2 : A * B * C * 2 ≤ A * B * C * 2 * (if 0 < va + vb + vc then 3 else 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
  · have huc0 : uc = 0 := by omega
    by_cases hvc : 0 < vc
    · have hva0 : va = 0 := hval_zero Nat.prime_three hc ha hcop_ac.symm hvc
      have hvb0 : vb = 0 := hval_zero Nat.prime_three hc hb hcop_bc.symm hvc
      rw [hva0] at ha_eq; simp only [pow_zero, mul_one] at ha_eq
      rw [hvb0] at hb_eq; simp only [pow_zero, mul_one] at hb_eq
      rw [huc0] at hc_eq; simp only [pow_zero, one_mul] at hc_eq
      have hvc2 : 2 ≤ vc := by
        by_contra hlt
        have hvc1 : vc = 1 := by omega
        rw [hvc1, pow_one] at hc_eq
        have hv_pos : 0 < va + vb + vc := by omega
        rw [hrad_eq, if_pos hv_pos] at hrad_lt
        have hge : 1 ≤ if 0 < ua + ub + uc then 2 else 1 := by split_ifs <;> omega
        have hle1 : A * B * C ≤ A * B * C * (if 0 < ua + ub + uc then 2 else 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      by_cases hua : 0 < ua
      · have hub0 : ub = 0 := hval_zero Nat.prime_two ha hb hcop hua
        rw [hub0] at hb_eq; simp only [pow_zero, one_mul] at hb_eq
        have hrad6 : restrictedRadical (a * b * c) = 6 * A * B * C := by
          rw [hrad_eq, if_pos (by omega), if_pos (by omega)]; ring
        have hua2 : 2 ≤ ua := by
          by_contra hlt
          have hua1 : ua = 1 := by omega
          rw [hua1, pow_one] at ha_eq
          rw [hrad6] at hrad_lt
          have hadd := three_mul_add_le_six_mul hApos hBpos
          have h6 : 6 * (A * B) ≤ 6 * A * B * C := by
            have : 6 * A * B * C = 6 * (A * B * C) := by ring
            omega
          omega
        right; left
        refine ⟨(ua, vc, A, B, C), ⟨hua2, hvc2, hApos, hBpos, hCpos, hABC_cop, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only; rwa [← ha_eq, ← hb_eq]
        · dsimp only; rw [← ha_eq, ← hb_eq, ← hc_eq, hab]
        · dsimp only; rw [← hc_eq, ← hrad6]; exact hqual
        · simp [f2a, ← ha_eq, ← hb_eq, ← hc_eq]
      · have hua0 : ua = 0 := by omega
        rw [hua0] at ha_eq; simp only [pow_zero, one_mul] at ha_eq
        by_cases hub : 0 < ub
        · have hrad6 : restrictedRadical (a * b * c) = 6 * B * A * C := by
            rw [hrad_eq, if_pos (by omega), if_pos (by omega)]; ring
          have hub2 : 2 ≤ ub := by
            by_contra hlt
            have hub1 : ub = 1 := by omega
            rw [hub1, pow_one] at hb_eq
            rw [hrad6] at hrad_lt
            have hadd := three_mul_add_le_six_mul hBpos hApos
            have h6 : 6 * (B * A) ≤ 6 * B * A * C := by
              have hBA_le : B * A ≤ B * A * C := Nat.le_mul_of_pos_right _ hCpos
              have : 6 * B * A * C = 6 * (B * A * C) := by ring
              omega
            omega
          right; right
          refine ⟨(ub, vc, B, A, C), ⟨hub2, hvc2, hBpos, hApos, hCpos, ?_, ?_, ?_, ?_⟩, ?_⟩
          · dsimp only
            have : B * A * C = A * B * C := by ring
            rwa [this]
          · dsimp only; rw [← ha_eq, ← hb_eq]; exact hcop.symm
          · dsimp only; rw [← ha_eq, ← hb_eq, ← hc_eq, add_comm, hab]
          · dsimp only; rw [← hc_eq, ← hrad6]; exact hqual
          · simp [f2b, ← ha_eq, ← hb_eq, ← hc_eq]
        · have hub0 : ub = 0 := by omega
          rw [hub0] at hb_eq; simp only [pow_zero, one_mul] at hb_eq
          have hv_pos : 0 < va + vb + vc := by omega
          rw [hrad_eq, if_pos hv_pos] at hrad_lt
          have hge : 1 ≤ if 0 < ua + ub + uc then 2 else 1 := by split_ifs <;> omega
          have hadd := add_le_two_mul_mul hApos hBpos
          have hle1 : A * B * C ≤ A * B * C * (if 0 < ua + ub + uc then 2 else 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
    · have hvc0 : vc = 0 := by omega
      rw [huc0, hvc0] at hc_eq; simp only [pow_zero, mul_one, one_mul] at hc_eq
      rw [hrad_eq] at hrad_lt
      have h1 : 1 ≤ if 0 < ua + ub + uc then 2 else 1 := by split_ifs <;> omega
      have h2 : 1 ≤ if 0 < va + vb + vc then 3 else 1 := by split_ifs <;> omega
      have hle1 : A * B * C ≤ A * B * C * (if 0 < ua + ub + uc then 2 else 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hle2 : A * B * C * (if 0 < ua + ub + uc then 2 else 1) ≤
          A * B * C * (if 0 < ua + ub + uc then 2 else 1) * (if 0 < va + vb + vc then 3 else 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega

/-- Exact reduction of `OMA.S_mo_330781.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_330781.main :=
  reduction_mpr

end OMA.R_mo_330781_R1
