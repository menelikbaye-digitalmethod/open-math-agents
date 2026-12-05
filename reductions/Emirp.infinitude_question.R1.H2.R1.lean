import OMAReductions.R_Emirp_infinitude_question_R1

-- Reduction Emirp.infinitude_question.R1.H2.R1
-- of step Emirp.infinitude_question.R1.H2
-- Credit: @galkatz373

/-!
# Diagonal square elimination, factor-range bounds, and Type-I / Type-II bilinear split for Emirp.infinitude_question.R1.H2

For `k ≥ 8` and `X = 10 ^ (k + 1)`, every prime pair `w = (a, b)` counted in `R1.H2` (`a ≤ b`,
`X < a ^ 3`, `10 ^ k ≤ a * b < X`, `(Emirp.reverse10 (a * b)).Prime`, `Emirp.reverse10 (a * b) < a * b`)
satisfies unconditionally:
1. **Local prime-factor and digit constraints:** `23 ≤ a` (since `22 ^ 3 < 10 ^ 9 ≤ X`), hence
   `a.Coprime 30` and `b.Coprime 30`; `a ^ 2 < X` and `b ^ 3 < X ^ 2`; and `(a * b) % 10 ∈ {1, 3, 7, 9}`.
2. **Unconditional elimination of squares (`a = b`):** the diagonal `a = b` injects into
   `Finset.range (Nat.sqrt X + 1)` with `a ≥ 1`, hence has cardinality at most
   `Nat.sqrt X ≤ X / (60 * (k + 1) ^ 2)` for all `k ≥ 8`.
3. **Bilinear Type-I / Type-II decomposition of strict semiprimes (`a < b`) at `a ^ 5 ≤ X ^ 2`:**
   - `H1` (**Type I unbalanced range**, `X < a ^ 3 ∧ a ^ 5 ≤ X ^ 2`, i.e. `X ^ (1/3) < a ≤ X ^ (2/5)`):
     cardinality `≤ X / (12 * (k + 1) ^ 2)`.
   - `H2` (**Type II balanced range**, `X ^ 2 < a ^ 5 ∧ a ^ 2 < X`, i.e. `X ^ (2/5) < a < X ^ (1/2)`):
     cardinality `≤ X / (10 * (k + 1) ^ 2)`.

Since `1 / 12 + 1 / 10 + 1 / 60 = 1 / 5`, combining `H1`, `H2`, and the diagonal square bound
yields `≤ X / (5 * (k + 1) ^ 2)` for all `k ≥ max K1 (max K2 8)`.
-/

namespace OMA.R_Emirp_infinitude_question_R1_H2_R1

open Finset

private theorem sqrt_bound_of_ge_eight {k : ℕ} (hk : 8 ≤ k) :
    Nat.sqrt (10 ^ (k + 1)) ≤ 10 ^ (k + 1) / (60 * (k + 1) ^ 2) := by
  have hsq : 3600 * (k + 1) ^ 4 ≤ 10 ^ (k + 1) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have h4 : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
        have h1 : 9 ≤ m + 1 := by omega
        nlinarith [sq_nonneg ((m + 1) ^ 2), sq_nonneg (m + 1)]
      calc 3600 * (m + 1 + 1) ^ 4
          ≤ 3600 * (2 * (m + 1) ^ 4) := Nat.mul_le_mul_left 3600 h4
        _ = 2 * (3600 * (m + 1) ^ 4) := by ring
        _ ≤ 10 * 10 ^ (m + 1) := by omega
        _ = 10 ^ (m + 1 + 1) := by rw [pow_succ (10 : ℕ) (m + 1), mul_comm]
  set X := 10 ^ (k + 1)
  set d := 60 * (k + 1) ^ 2
  have hd_pos : 0 < d := by positivity
  have hmul : d * d ≤ X := by
    have : d * d = 3600 * (k + 1) ^ 4 := by dsimp only [d]; ring
    rw [this]; exact hsq
  have hsqrt_le : Nat.sqrt X * d ≤ X := by
    have h1 : (Nat.sqrt X * d) ^ 2 ≤ X * X := by
      calc (Nat.sqrt X * d) ^ 2 = (Nat.sqrt X * Nat.sqrt X) * (d * d) := by ring
        _ ≤ X * X := Nat.mul_le_mul (Nat.sqrt_le X) hmul
    nlinarith only [h1]
  exact (Nat.le_div_iff_mul_le hd_pos).mpr hsqrt_le

private theorem coprime_30_of_prime_ge_23 {p : ℕ} (hp : p.Prime) (h23 : 23 ≤ p) :
    p.Coprime 30 := by
  have h2 : p.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h; omega).symm
  have h3 : p.Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h; omega).symm
  have h5 : p.Coprime 5 :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h; omega).symm
  exact (h2.mul_right h3).mul_right h5

/-- Type-I unbalanced bilinear upper bound (`X ^ (1/3) < a ≤ X ^ (2/5)`, `a < b`, `a, b` primes
coprime to `30` with `b ^ 3 < X ^ 2`). -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10 ^ (k + 1)
    (((Finset.range X) ×ˢ (Finset.range X)).filter fun w : ℕ × ℕ =>
      let m := w.1 * w.2
      w.1.Prime ∧ w.2.Prime ∧ 23 ≤ w.1 ∧ w.1 < w.2 ∧
        w.1.Coprime 30 ∧ w.2.Coprime 30 ∧
        X < w.1 ^ 3 ∧ w.1 ^ 5 ≤ X ^ 2 ∧ w.2 ^ 3 < X ^ 2 ∧
        10 ^ k ≤ m ∧ m < X ∧ (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m).card
      ≤ X / (12 * (k + 1) ^ 2)

/-- Type-II balanced bilinear upper bound (`X ^ (2/5) < a < X ^ (1/2)`, `a < b`, `a, b` primes
coprime to `30` with `a ^ 2 < X` and `b ^ 3 < X ^ 2`). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10 ^ (k + 1)
    (((Finset.range X) ×ˢ (Finset.range X)).filter fun w : ℕ × ℕ =>
      let m := w.1 * w.2
      w.1.Prime ∧ w.2.Prime ∧ 23 ≤ w.1 ∧ w.1 < w.2 ∧
        w.1.Coprime 30 ∧ w.2.Coprime 30 ∧
        X ^ 2 < w.1 ^ 5 ∧ w.1 ^ 2 < X ∧ w.2 ^ 3 < X ^ 2 ∧
        10 ^ k ≤ m ∧ m < X ∧ (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m).card
      ≤ X / (10 * (k + 1) ^ 2)

theorem main : H1 → H2 → OMA.R_Emirp_infinitude_question_R1.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max K1 (max K2 8), ?_⟩
  intro k hk
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk8 : 8 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  let X := 10 ^ (k + 1)
  let T := ((Finset.range X) ×ˢ (Finset.range X)).filter fun w : ℕ × ℕ =>
    let m := w.1 * w.2
    w.1.Prime ∧ w.2.Prime ∧ w.1 ≤ w.2 ∧ X < w.1 ^ 3 ∧
      10 ^ k ≤ m ∧ m < X ∧ (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m
  let T1 := ((Finset.range X) ×ˢ (Finset.range X)).filter fun w : ℕ × ℕ =>
    let m := w.1 * w.2
    w.1.Prime ∧ w.2.Prime ∧ 23 ≤ w.1 ∧ w.1 < w.2 ∧
      w.1.Coprime 30 ∧ w.2.Coprime 30 ∧
      X < w.1 ^ 3 ∧ w.1 ^ 5 ≤ X ^ 2 ∧ w.2 ^ 3 < X ^ 2 ∧
      10 ^ k ≤ m ∧ m < X ∧ (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m
  let T2 := ((Finset.range X) ×ˢ (Finset.range X)).filter fun w : ℕ × ℕ =>
    let m := w.1 * w.2
    w.1.Prime ∧ w.2.Prime ∧ 23 ≤ w.1 ∧ w.1 < w.2 ∧
      w.1.Coprime 30 ∧ w.2.Coprime 30 ∧
      X ^ 2 < w.1 ^ 5 ∧ w.1 ^ 2 < X ∧ w.2 ^ 3 < X ^ 2 ∧
      10 ^ k ≤ m ∧ m < X ∧ (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m
  let D := T.filter fun w => w.1 = w.2
  have hD_card : D.card ≤ Nat.sqrt X := by
    have hsub : D.image Prod.fst ⊆ Finset.Icc 1 (Nat.sqrt X) := by
      intro a ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      have hwD := Finset.mem_filter.mp hw
      have hwT := Finset.mem_filter.mp hwD.1
      have ha_pos : 1 ≤ w.1 := hwT.2.1.one_le
      have hsq_lt : w.1 * w.1 < X := by
        have := hwT.2.2.2.2.2.2.1
        rwa [← hwD.2] at this
      have hle : w.1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (le_of_lt hsq_lt)
      exact Finset.mem_Icc.mpr ⟨ha_pos, hle⟩
    have hinj : Set.InjOn Prod.fst (D : Set (ℕ × ℕ)) := by
      intro u hu v hv heq
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      ext
      · exact heq
      · rw [← hu', ← hv', heq]
    calc D.card = (D.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (Nat.sqrt X)).card := Finset.card_le_card hsub
      _ = Nat.sqrt X := by simp
  have hsub : T ⊆ D ∪ (T1 ∪ T2) := by
    intro w hw
    have hwT := Finset.mem_filter.mp hw
    obtain ⟨hp1, hp2, hle, hcube, hmlo, hmhi, hrp, hrlt⟩ := hwT.2
    by_cases heq : w.1 = w.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, heq⟩)
    · apply Finset.mem_union_right
      have hlt : w.1 < w.2 := lt_of_le_of_ne hle heq
      have hX9 : 10 ^ 9 ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
      have ha23 : 23 ≤ w.1 := by
        by_contra hlt23
        have : w.1 ≤ 22 := by omega
        have h3 : w.1 ^ 3 ≤ 22 ^ 3 := Nat.pow_le_pow_left this 3
        have : 22 ^ 3 < 10 ^ 9 := by decide
        omega
      have hcop1 : w.1.Coprime 30 := coprime_30_of_prime_ge_23 hp1 ha23
      have hcop2 : w.2.Coprime 30 := coprime_30_of_prime_ge_23 hp2 (by omega)
      have ha2 : w.1 ^ 2 < X := by
        calc w.1 ^ 2 = w.1 * w.1 := by ring
          _ < w.1 * w.2 := Nat.mul_lt_mul_of_pos_left hlt hp1.pos
          _ < X := hmhi
      have hb3 : w.2 ^ 3 < X ^ 2 := by
        have h1 : (w.1 * w.2) ^ 3 < X ^ 3 := Nat.pow_lt_pow_left hmhi (by decide)
        have h2 : X * w.2 ^ 3 < w.1 ^ 3 * w.2 ^ 3 :=
          Nat.mul_lt_mul_of_pos_right hcube (pow_pos hp2.pos 3)
        have h3 : w.1 ^ 3 * w.2 ^ 3 = (w.1 * w.2) ^ 3 := by ring
        have h4 : X * w.2 ^ 3 < X * X ^ 2 := by
          calc X * w.2 ^ 3 < w.1 ^ 3 * w.2 ^ 3 := h2
            _ = (w.1 * w.2) ^ 3 := h3
            _ < X ^ 3 := h1
            _ = X * X ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_left h4
      by_cases h5 : w.1 ^ 5 ≤ X ^ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwT.1,
          hp1, hp2, ha23, hlt, hcop1, hcop2, hcube, h5, hb3, hmlo, hmhi, hrp, hrlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwT.1,
          hp1, hp2, ha23, hlt, hcop1, hcop2, by omega, ha2, hb3, hmlo, hmhi, hrp, hrlt⟩)
  have hcard : T.card ≤ D.card + T1.card + T2.card := by
    calc T.card ≤ (D ∪ (T1 ∪ T2)).card := Finset.card_le_card hsub
      _ ≤ D.card + (T1 ∪ T2).card := Finset.card_union_le _ _
      _ ≤ D.card + (T1.card + T2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = D.card + T1.card + T2.card := by ring
  have hD_le : D.card ≤ X / (60 * (k + 1) ^ 2) :=
    le_trans hD_card (sqrt_bound_of_ge_eight hk8)
  have hT1_le : T1.card ≤ X / (12 * (k + 1) ^ 2) := h1 k hk1
  have hT2_le : T2.card ≤ X / (10 * (k + 1) ^ 2) := h2 k hk2
  have hsum_le : X / (60 * (k + 1) ^ 2) + X / (12 * (k + 1) ^ 2) + X / (10 * (k + 1) ^ 2) ≤
      X / (5 * (k + 1) ^ 2) := by
    set d := (k + 1) ^ 2
    set q := X / d
    have h60 : X / (60 * d) = q / 60 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have h12 : X / (12 * d) = q / 12 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have h10 : X / (10 * d) = q / 10 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    have h5 : X / (5 * d) = q / 5 := by rw [mul_comm, Nat.div_div_eq_div_mul]
    rw [h60, h12, h10, h5]
    omega
  exact le_trans hcard (le_trans (Nat.add_le_add (Nat.add_le_add hD_le hT1_le) hT2_le) hsum_le)

end OMA.R_Emirp_infinitude_question_R1_H2_R1
