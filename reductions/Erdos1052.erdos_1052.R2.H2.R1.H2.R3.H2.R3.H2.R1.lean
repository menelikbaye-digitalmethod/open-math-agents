import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2
-- Credit: @OjusSinghal

/-!
# Odd-d Graham Weight Tightening, Mod-3 Parity Lock, Upper-Half 3-Forcing, and Boundary Split (`R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H2` (uniform cardinality bound on the
surviving `q >= 5` Graham window) by proving four unconditional arithmetic theorems inside
`section Helpers` and `main`:

1. **Tightened `Odd d` Graham weight ceiling (`33554432 / 17409735` vs `16777216 / 5803245`)**:
   Whenever `Odd d` (`d = orderOf (2 : ZMod q) / 2`), `3 ∣ 2 ^ d + 1` forces `3 ∣ D₀`, hence
   `3 ∈ S'`, `¬ 3 ∣ m` (by LTE at `3` + squarefreeness), and `∀ p ∈ S', ¬ 3 ∣ 1 + p` (by
   `not_sq_dvd_lhs`). Thus `S'.erase 3` is `g`-closed with no `3`-leaf, so `path_bound` +
   `prod_mersenne_leaves_le (q := 3)` bounds its weight by `(8388608 / 5803245) * W_q`.
   Multiplying by `1 + 1 / 3 = 4 / 3` tightens the `Odd d` ceiling by a factor of `2 / 3` to
   `(33554432 / 17409735) * W_q`, unconditionally closing every `Odd d` triple in
   `(33554432 / 17409735 * W_q, 16777216 / 5803245 * W_q]` (including `q = 11, j = 1, k₀ = 3`
   and `q = 43, j = 1, k₀ = 5`).
2. **Mod-3 and 2-adic parity lock for `Odd d`**: since every `p ∈ S' \ {3}` satisfies `p % 3 = 1`
   and all odd `q`-free prime factors of `1 + p` lie in `S' \ {3}` (hence are `≡ 1 (mod 3)`),
   reducing `1 + p = 2 ^ e * q ^ f * c` in `ZMod 3` proves unconditionally that for every
   `p ∈ S' \ {3}`: `q % 3 = 1 → Odd ((1 + p).factorization 2)` and
   `q % 3 = 2 → Odd ((1 + p).factorization 2 + (1 + p).factorization q)`.
3. **Half-ceiling `3`-parent forcing for `Even d`**: whenever `3 ∉ S'`, the Graham ceiling halves
   to `(8388608 / 5803245) * W_q`, giving an explicit uniform bound on `S'.card` whenever
   `(8388608 / 5803245) * W_q < q ^ j / 2 ^ (k₀ - 1)`. On this entire upper half of the `Even d`
   window, every remaining solution has `3 ∈ S'`, and since `Even (d * m)` implies
   `¬ 3 ∣ 2 ^ (d * m) + 1`, there exists `p ∈ S'` with `3 ∣ 1 + p`.
4. **Exact boundary separation `v₀ = j` vs `v₀ < j`**: when `v₀ = j`, LTE and `q`-balance force
   `¬ q ∣ m` and `∀ p ∈ S', ¬ q ∣ 1 + p` (pure `q`-free Graham forest, `W_q = 1`).

This splits the surviving core into three strictly narrower, structurally enriched hypotheses:
- `H1`: pure `q`-free boundary `v₀ = j` (`¬ q ∣ m`, `∀ p ∈ S', ¬ q ∣ 1 + p`, tightened `Odd d`
  ceiling + mod-3/2-adic parity lock, and `Even d` upper-half `3`-parent forcing).
- `H2`: positive `q`-budget `v₀ < j`, `Odd d` (tightened ceiling `(33554432 / 17409735) * W_q`,
  `3 ∈ S'`, `¬ 3 ∣ m`, `p % 3 = 1`, and mod-3 parity lock).
- `H3`: positive `q`-budget `v₀ < j`, `Even d` (with unconditional upper-half `3`-parent forcing).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
  (two_le_orderOf_two dvd_two_pow_add_one_iff_zmod dvd_two_pow_half_orderOf_add_one
   lte_two_pow_mul ordCompl_dvd_of_odd_mul mem_S'_of_dvd not_sq_dvd_lhs shift_dvd_inj
   factorization_q_balance rat_balance_eq prod_mersenne_leaves_le prod_q_leaves_le B_ge_one)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052
  (path_bound B_step one_add_le_B two_mul_le)

/-- Pure `q`-free boundary `v₀ = j`: zero `q`-exits (`¬ q ∣ m` and `∀ p ∈ S', ¬ q ∣ 1 + p`),
tightened `Odd d` ceiling `33554432 / 17409735` with mod-3/2-adic oddness on `S' \ {3}`, and
upper-half `3`-parent forcing for `Even d`. -/
def H1 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    Even (orderOf (2 : ZMod q)) →
    let d := orderOf (2 : ZMod q) / 2
    let D₀ := ordCompl[q] (2 ^ d + 1)
    (2 ^ d + 1).factorization q = j → Squarefree D₀ →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      (if Odd d then (33554432 : ℚ) / 17409735 else 16777216 / 5803245) →
    ∃ M : ℕ, ∀ m : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ d * m → Odd m → ¬ q ∣ m →
      Squarefree (ordCompl[q] (2 ^ (d * m) + 1)) →
      1 ≤ S'.card → S'.card ≤ d * m + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ q ∣ 1 + p) →
      D₀ ∣ ∏ p ∈ S', p →
      ordCompl[q] (2 ^ (d * m) + 1) ∣ ∏ p ∈ S', p →
      (Odd d → 3 ∈ S' ∧ ¬ 3 ∣ m ∧
        ∀ p ∈ S', p ≠ 3 → p % 3 = 1 ∧ Odd ((1 + p).factorization 2)) →
      (Even d → (8388608 : ℚ) / 5803245 < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) →
        3 ∈ S' ∧ ∃ p ∈ S', 3 ∣ 1 + p) →
      (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
        2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

/-- Positive `q`-budget `v₀ < j` with `Odd d`: tightened ceiling `(33554432 / 17409735) * W_q`,
permanent `3 ∈ S'`, `¬ 3 ∣ m`, all `p ∈ S' \ {3}` congruent to `1 (mod 3)`, and the exact mod-3
parity lock on `(1 + p).factorization 2` and `(1 + p).factorization q`. -/
def H2 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    Even (orderOf (2 : ZMod q)) →
    let d := orderOf (2 : ZMod q) / 2
    let v₀ := (2 ^ d + 1).factorization q
    let D₀ := ordCompl[q] (2 ^ d + 1)
    Odd d → v₀ < j → Squarefree D₀ →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((33554432 : ℚ) / 17409735) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ m : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ d * m → Odd m → ¬ 3 ∣ m → m.factorization q ≤ j - v₀ →
      Squarefree (ordCompl[q] (2 ^ (d * m) + 1)) →
      1 ≤ S'.card → S'.card ≤ d * m + 1 - k₀ →
      3 ∈ S' →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ 3 ∣ 1 + p) →
      (∀ p ∈ S', p ≠ 3 → p % 3 = 1 ∧
        (q % 3 = 1 → Odd ((1 + p).factorization 2)) ∧
        (q % 3 = 2 → Odd ((1 + p).factorization 2 + (1 + p).factorization q))) →
      D₀ ∣ ∏ p ∈ S', p →
      ordCompl[q] (2 ^ (d * m) + 1) ∣ ∏ p ∈ S', p →
      (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
        2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

/-- Positive `q`-budget `v₀ < j` with `Even d`: narrow Graham window with unconditional upper-half
`3`-parent forcing (`3 ∈ S' ∧ ∃ p ∈ S', 3 ∣ 1 + p` whenever `R > (8388608 / 5803245) * W_q`). -/
def H3 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → 5 ≤ q → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    Even (orderOf (2 : ZMod q)) →
    let d := orderOf (2 : ZMod q) / 2
    let v₀ := (2 ^ d + 1).factorization q
    let D₀ := ordCompl[q] (2 ^ d + 1)
    Even d → v₀ < j → Squarefree D₀ →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((16777216 : ℚ) / 5803245) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ m : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ d * m → Odd m → m.factorization q ≤ j - v₀ →
      Squarefree (ordCompl[q] (2 ^ (d * m) + 1)) →
      1 ≤ S'.card → S'.card ≤ d * m + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      D₀ ∣ ∏ p ∈ S', p →
      ordCompl[q] (2 ^ (d * m) + 1) ∣ ∏ p ∈ S', p →
      (((8388608 : ℚ) / 5803245) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) <
        (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) →
        3 ∈ S' ∧ ∃ p ∈ S', 3 ∣ 1 + p) →
      (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
        2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

section Helpers

private lemma three_dvd_two_pow_add_one_of_odd {n : ℕ} (hn : Odd n) : 3 ∣ 2 ^ n + 1 := by
  apply dvd_two_pow_add_one_iff_zmod.mpr
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, hn.neg_one_pow]

private lemma not_three_dvd_two_pow_add_one_of_even {n : ℕ} (hn : Even n) : ¬ 3 ∣ 2 ^ n + 1 := by
  intro hd
  have hz := dvd_two_pow_add_one_iff_zmod.mp hd
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2, hn.neg_one_pow] at hz
  exact absurd hz (by decide)

private lemma card_bound_of_weight_lt {q k₀ j a : ℕ} {S' : Finset ℕ} {W : ℚ}
    (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀) (hScard : S'.card ≤ a + 1 - k₀)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hW : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ W)
    (hWlt : W < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) :
    S'.card ≤ Nat.ceil (W / ((q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) - W)) := by
  set R : ℚ := (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  have hrat := rat_balance_eq ha hk₀ hS' hbal
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h1pos : (0 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by positivity
  have hRW : 0 < R - W := by linarith
  have hmul : R ≤ (1 + 1 / (2 : ℚ) ^ a) * W := by
    dsimp only [R]
    rw [← hrat]
    exact mul_le_mul_of_nonneg_left hW h1pos.le
  have hdiff : R - W ≤ W / (2 : ℚ) ^ a := by
    have : (1 + 1 / (2 : ℚ) ^ a) * W = W + W / (2 : ℚ) ^ a := by ring
    linarith
  have hpow : (2 : ℚ) ^ a ≤ W / (R - W) := by
    rw [le_div_iff₀ hRW]
    have h1 := (le_div_iff₀ h2a_pos).mp hdiff
    linarith
  have ha_lt : (a : ℚ) < (2 : ℚ) ^ a := by exact_mod_cast Nat.lt_two_pow_self (n := a)
  have ha_le : a ≤ Nat.ceil (W / (R - W)) := by
    have h1 : (a : ℚ) ≤ (Nat.ceil (W / (R - W)) : ℚ) := (ha_lt.le.trans hpow).trans (Nat.le_ceil _)
    exact_mod_cast h1
  omega

private lemma graham_weight_ceiling_no_three {q k₀ j a v₀ : ℕ} {S' T : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hv₀ : v₀ ≤ (2 ^ a + 1).factorization q)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hTsub : T ⊆ S') (h3T : 3 ∉ T)
    (hTclosed : ∀ p ∈ T, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + p → r ∈ T) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let g : ℕ → ℕ := fun p => Nat.minFac (ordCompl[q] (ordCompl[2] (p + 1)))
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hg_dvd : ∀ p : ℕ, g p ∣ p + 1 := fun p =>
    (Nat.minFac_dvd _).trans ((Nat.ordCompl_dvd _ q).trans (Nat.ordCompl_dvd _ 2))
  have hg_eq_one : ∀ p : ℕ, g p = 1 → ∃ e, p + 1 = 2 ^ e * q ^ ((p + 1).factorization q) := by
    intro p h1
    set m := ordCompl[2] (p + 1)
    have hcomp1 : ordCompl[q] m = 1 := Nat.minFac_eq_one_iff.mp h1
    have hsplit2 : 2 ^ (p + 1).factorization 2 * m = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hsplitq : q ^ m.factorization q * ordCompl[q] m = m :=
      Nat.ordProj_mul_ordCompl_eq_self m q
    rw [hcomp1, mul_one] at hsplitq
    have hm_pos : m ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfacq : m.factorization q = (p + 1).factorization q := by
      have hf := congrArg (fun n : ℕ => n.factorization q) hsplit2
      try dsimp only at hf
      rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add] at hf
      exact hf
    refine ⟨(p + 1).factorization 2, ?_⟩
    have hqm : q ^ (p + 1).factorization q = m := by rw [← hfacq]; exact hsplitq
    rw [hqm]
    exact hsplit2.symm
  have hg_ne_one : ∀ p : ℕ, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ q := by
    intro p hne
    have ho1 : ordCompl[q] (ordCompl[2] (p + 1)) ≠ 1 :=
      fun h => hne (Nat.minFac_eq_one_iff.mpr h)
    refine ⟨Nat.minFac_prime ho1, ?_, ?_⟩
    · intro h2
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [h2] at h3
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h3.trans (Nat.ordCompl_dvd _ q))
    · intro hqeq
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [hqeq] at h3
      exact Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos 2 (by omega)).ne' h3
  have hg_mem_of_ne_one : ∀ p ∈ T, g p ≠ 1 → g p ∈ T := by
    intro p hp hne
    obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p hne
    exact hTclosed p hp (g p) hgp hg2 hgq (by rw [add_comm]; exact hg_dvd p)
  have hg_ne_one_of_mem : ∀ p ∈ T, g p ∈ T → g p ≠ 1 := by
    intro p _ hmem h1
    have hprime := (hS' (g p) (hTsub hmem)).1
    rw [h1] at hprime
    exact Nat.not_prime_one hprime
  have hpath : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ T.filter (fun l => g l ∉ T), B l := by
    refine path_bound g B T.card T rfl
      (fun p hp => (hS' p (hTsub hp)).1.pos)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have h2m := two_mul_le hgp hg2 (hS' p (hTsub hp)).1 (hS' p (hTsub hp)).2.1 (hg_dvd p)
        have := hgp.two_le
        omega)
      (fun p hp p' hp' hgmem heq => by
        obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
        have hd2 : g p ∣ 1 + p' := by rw [heq, add_comm]; exact hg_dvd p'
        exact shift_dvd_inj hq hS' hbal hgp hg2 hgq (hTsub hp) (hTsub hp') hd1 hd2)
      (fun p hp => one_add_le_B (hS' p (hTsub hp)).1.two_le)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        exact B_step hgp.two_le
          (two_mul_le hgp hg2 (hS' p (hTsub hp)).1 (hS' p (hTsub hp)).2.1 (hg_dvd p)))
  set L := T.filter (fun l => g l ∉ T)
  have hleaf_form : ∀ l ∈ L, ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q) := by
    intro l hl
    obtain ⟨hlT, hgl⟩ := Finset.mem_filter.mp hl
    by_cases h1 : g l = 1
    · exact hg_eq_one l h1
    · exact absurd (hg_mem_of_ne_one l hlT h1) hgl
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun l => q ∣ l + 1) B
  set Lq := L.filter (fun l => q ∣ l + 1)
  set L₀ := L.filter (fun l => ¬ q ∣ l + 1)
  have hL0_le : ∏ l ∈ L₀, B l ≤ (8388608 : ℚ) / 5803245 := by
    have h := prod_mersenne_leaves_le (q := 3) (L₀ := L₀) fun l hl => by
      obtain ⟨hlL, hnq⟩ := Finset.mem_filter.mp hl
      have hlT : l ∈ T := (Finset.mem_filter.mp hlL).1
      obtain ⟨e, he⟩ := hleaf_form l hlL
      rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
      exact ⟨(hS' l (hTsub hlT)).1, fun h3 => h3T (h3 ▸ hlT), e, he⟩
    rw [if_pos rfl] at h
    exact h
  have hLq_sum : ∑ l ∈ Lq, (l + 1).factorization q ≤ j - v₀ := by
    have hsub : Lq ⊆ S' := fun l hl =>
      hTsub (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hsum1 : ∑ l ∈ Lq, (l + 1).factorization q ≤ ∑ p ∈ S', (1 + p).factorization q := by
      have hcongr : ∑ l ∈ Lq, (l + 1).factorization q = ∑ l ∈ Lq, (1 + l).factorization q :=
        Finset.sum_congr rfl fun l _ => by rw [add_comm]
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hbalq := factorization_q_balance hq hq2 hS' hbal
    omega
  have hLq_le := prod_q_leaves_le (q := q) (jrem := j - v₀) (Lq := Lq) hq hq2
    (fun l hl => by
      obtain ⟨hlL, hqd⟩ := Finset.mem_filter.mp hl
      have hlS : l ∈ S' := hTsub (Finset.mem_filter.mp hlL).1
      exact ⟨(hS' l hlS).1, (hS' l hlS).2.1, hqd, hleaf_form l hlL⟩)
    hLq_sum
  have hLq_nn : 0 ≤ ∏ l ∈ Lq, B l :=
    Finset.prod_nonneg fun l hl => by
      have hlS : l ∈ S' := hTsub (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
      linarith [B_ge_one (hS' l hlS).1.two_le]
  calc
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ L, B l := hpath
    _ = (∏ l ∈ Lq, B l) * (∏ l ∈ L₀, B l) := hsplit.symm
    _ = (∏ l ∈ L₀, B l) * (∏ l ∈ Lq, B l) := mul_comm _ _
    _ ≤ ((8388608 : ℚ) / 5803245) *
          min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
            (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) :=
        mul_le_mul hL0_le hLq_le hLq_nn (by norm_num)

private lemma odd_d_properties {q k₀ j d m : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hd : Odd d) (hm : Odd m)
    (hsq : Squarefree (ordCompl[q] (2 ^ (d * m) + 1)))
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hD0S : ordCompl[q] (2 ^ d + 1) ∣ ∏ p ∈ S', p)
    (hbal : (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
      2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    3 ∈ S' ∧ ¬ 3 ∣ m ∧ (∀ p ∈ S', ¬ 3 ∣ 1 + p) := by
  have h3q : (3 : ℕ) ≠ q := by omega
  have h3d : 3 ∣ 2 ^ d + 1 := three_dvd_two_pow_add_one_of_odd hd
  have h3D0 : 3 ∣ ordCompl[q] (2 ^ d + 1) := by
    have hcop : Nat.Coprime 3 (q ^ (2 ^ d + 1).factorization q) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
        h3q ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h))).pow_right _
    have h1 : 3 ∣ q ^ (2 ^ d + 1).factorization q * ordCompl[q] (2 ^ d + 1) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact h3d
    exact hcop.dvd_of_dvd_mul_left h1
  have h3S' : 3 ∈ S' := by
    have h3prod : 3 ∣ ∏ p ∈ S', p := h3D0.trans hD0S
    obtain ⟨p, hpS, h3p⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp h3prod
    rwa [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS' p hpS).1).mp h3p]
  have hnot3m : ¬ 3 ∣ m := by
    intro h3m
    have hlte := lte_two_pow_mul Nat.prime_three (by decide) h3d hm
    have hv3d : 1 ≤ (2 ^ d + 1).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp h3d
    have hv3m : 1 ≤ m.factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hm.pos.ne').mp h3m
    have h9 : 3 ^ 2 ∣ 2 ^ (d * m) + 1 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
    have hcop : Nat.Coprime (3 ^ 2) (q ^ (2 ^ (d * m) + 1).factorization q) :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
        h3q ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)).pow_left 2).pow_right _
    have h9ord : 3 * 3 ∣ ordCompl[q] (2 ^ (d * m) + 1) := by
      have h1 : 3 ^ 2 ∣ q ^ (2 ^ (d * m) + 1).factorization q * ordCompl[q] (2 ^ (d * m) + 1) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact h9
      simpa [sq] using hcop.dvd_of_dvd_mul_left h1
    have hu := hsq 3 h9ord
    rw [Nat.isUnit_iff] at hu
    omega
  have hno3 : ∀ p ∈ S', ¬ 3 ∣ 1 + p := by
    intro p hpS h3p
    have h3dm : 3 ∣ 2 ^ (d * m) + 1 := three_dvd_two_pow_add_one_of_odd (hd.mul hm)
    have h3prod : 3 ∣ ∏ x ∈ S', (1 + x) := h3p.trans (Finset.dvd_prod_of_mem _ hpS)
    exact not_sq_dvd_lhs hq hS' hbal Nat.prime_three (by decide) h3q (mul_dvd_mul h3dm h3prod)
  exact ⟨h3S', hnot3m, hno3⟩

private lemma graham_weight_ceiling_odd_d {q k₀ j d m v₀ : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q) (hv₀ : v₀ ≤ (2 ^ (d * m) + 1).factorization q)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (h3S' : 3 ∈ S') (hno3 : ∀ p ∈ S', ¬ 3 ∣ 1 + p)
    (hbal : (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
      2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤
      ((33554432 : ℚ) / 17409735) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  have hq2 : q ≠ 2 := by omega
  have hclosed : ∀ p ∈ S'.erase 3, ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + p →
      r ∈ S'.erase 3 := by
    intro p hp r hr hr2 hrq hrd
    have hpS : p ∈ S' := Finset.mem_of_mem_erase hp
    have hrS : r ∈ S' := mem_S'_of_dvd hq hS' hbal hr hr2 hrq
      (dvd_mul_of_dvd_right (hrd.trans (Finset.dvd_prod_of_mem _ hpS)) _)
    have hr3 : r ≠ 3 := fun h => hno3 p hpS (h ▸ hrd)
    exact Finset.mem_erase.mpr ⟨hr3, hrS⟩
  have hceil := graham_weight_ceiling_no_three hq hq2 hv₀ hS' hbal
    (Finset.erase_subset 3 S') (Finset.notMem_erase 3 S') hclosed
  rw [← Finset.mul_prod_erase S' (fun p : ℕ => 1 + 1 / (p : ℚ)) h3S']
  have h43 : (1 + 1 / ((3 : ℕ) : ℚ)) = (4 : ℚ) / 3 := by norm_num
  rw [h43]
  calc
    ((4 : ℚ) / 3) * ∏ p ∈ S'.erase 3, (1 + 1 / (p : ℚ))
        ≤ ((4 : ℚ) / 3) * (((8388608 : ℚ) / 5803245) *
            min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
              (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))) :=
          mul_le_mul_of_nonneg_left hceil (by norm_num)
    _ = ((33554432 : ℚ) / 17409735) *
          min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
            (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by ring

private lemma mod_three_parity_lock {q k₀ j a p : ℕ} {S' : Finset ℕ}
    (hq : q.Prime) (hq5 : 5 ≤ q)
    (hS' : ∀ r ∈ S', r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (hbal : (2 ^ a + 1) * (∏ r ∈ S', (1 + r)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ r ∈ S', r)
    (hno3 : ∀ r ∈ S', ¬ 3 ∣ 1 + r) (hpS : p ∈ S') (hp3 : p ≠ 3) :
    p % 3 = 1 ∧
      (q % 3 = 1 → Odd ((1 + p).factorization 2)) ∧
      (q % 3 = 2 → Odd ((1 + p).factorization 2 + (1 + p).factorization q)) := by
  have hq2 : q ≠ 2 := by omega
  have hmod1 : ∀ r ∈ S', r ≠ 3 → r % 3 = 1 := by
    intro r hrS hr3
    have hnot3r : ¬ 3 ∣ r := fun h => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS' r hrS).1).mp h).symm
    have hnot3r1 : ¬ 3 ∣ 1 + r := hno3 r hrS
    omega
  have hp1 : p % 3 = 1 := hmod1 p hpS hp3
  set e := (1 + p).factorization 2
  set f := (1 + p).factorization q
  set m2 := ordCompl[2] (1 + p)
  set c := ordCompl[q] m2
  have hm2_pos : 0 < m2 := Nat.ordCompl_pos 2 (by omega)
  have hc_pos : 0 < c := Nat.ordCompl_pos q hm2_pos.ne'
  have hsplit2 : 2 ^ e * m2 = 1 + p := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hfacq : m2.factorization q = f := by
    have hf := congrArg (fun n : ℕ => n.factorization q) hsplit2
    try dsimp only at hf
    rw [Nat.factorization_mul (by positivity) hm2_pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add] at hf
    exact hf
  have hsplitq : q ^ f * c = m2 := by
    rw [← hfacq]
    exact Nat.ordProj_mul_ordCompl_eq_self m2 q
  have h1p_eq : 2 ^ e * q ^ f * c = 1 + p := by
    rw [mul_assoc, hsplitq, hsplit2]
  have hc_zmod : (c : ZMod 3) = 1 := by
    have hprod := Nat.prod_factorization_pow_eq_self hc_pos.ne'
    have hcast := congrArg (Nat.cast : ℕ → ZMod 3) hprod
    rw [← hcast, Finsupp.prod, Nat.cast_prod]
    refine Finset.prod_eq_one fun r hr => ?_
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrc : r ∣ c := Nat.dvd_of_mem_primeFactors hr
    have hr1p : r ∣ 1 + p := hrc.trans ((Nat.ordCompl_dvd m2 q).trans (Nat.ordCompl_dvd (1 + p) 2))
    have hr2 : r ≠ 2 := fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      (h ▸ (hrc.trans (Nat.ordCompl_dvd m2 q)))
    have hrq : r ≠ q := fun h => by
      subst h
      exact Nat.not_dvd_ordCompl hq hm2_pos.ne' hrc
    have hrS : r ∈ S' := mem_S'_of_dvd hq hS' hbal hrp hr2 hrq
      (dvd_mul_of_dvd_right (hr1p.trans (Finset.dvd_prod_of_mem _ hpS)) _)
    have hr3 : r ≠ 3 := fun h => hno3 p hpS (h ▸ hr1p)
    have hr1 : r % 3 = 1 := hmod1 r hrS hr3
    have hrz : (r : ZMod 3) = 1 := by
      rw [← Nat.mod_add_div r 3, hr1]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30]
      ring
    rw [Nat.cast_pow, hrz, one_pow]
  have hz_eq : (-1 : ZMod 3) ^ e * (q : ZMod 3) ^ f = -1 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod 3) h1p_eq
    push_cast at hcast
    rw [hc_zmod, mul_one] at hcast
    have h2m1 : (2 : ZMod 3) = -1 := by decide
    have hpz : (p : ZMod 3) = 1 := by
      rw [← Nat.mod_add_div p 3, hp1]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30]
      ring
    rw [h2m1, hpz] at hcast
    have h11 : (1 : ZMod 3) + 1 = -1 := by decide
    rwa [h11] at hcast
  refine ⟨hp1, ?_, ?_⟩
  · intro hq1
    have hqz : (q : ZMod 3) = 1 := by
      rw [← Nat.mod_add_div q 3, hq1]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30]
      ring
    rw [hqz, one_pow, mul_one] at hz_eq
    rcases Nat.even_or_odd e with hev | hodd
    · rw [hev.neg_one_pow] at hz_eq
      exact absurd hz_eq (by decide)
    · exact hodd
  · intro hq2m
    have hqz : (q : ZMod 3) = -1 := by
      rw [← Nat.mod_add_div q 3, hq2m]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      have h2m1 : (2 : ZMod 3) = -1 := by decide
      rw [h30, h2m1]
      ring
    rw [hqz, ← pow_add] at hz_eq
    rcases Nat.even_or_odd (e + f) with hev | hodd
    · rw [hev.neg_one_pow] at hz_eq
      exact absurd hz_eq (by decide)
    · exact hodd

private lemma exists_three_parent_of_even_d {q k₀ j d m : ℕ} {S' : Finset ℕ}
    (hd : Even d) (h3S' : 3 ∈ S')
    (hbal : (2 ^ (d * m) + 1) * (∏ p ∈ S', (1 + p)) =
      2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    ∃ p ∈ S', 3 ∣ 1 + p := by
  have h3rhs : 3 ∣ 2 ^ (d * m + 1 - k₀) * q ^ j * ∏ p ∈ S', p :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ h3S') _
  rw [← hbal] at h3rhs
  have hnot3 : ¬ 3 ∣ 2 ^ (d * m) + 1 := not_three_dvd_two_pow_add_one_of_even (hd.mul_right m)
  rcases Nat.prime_three.dvd_mul.mp h3rhs with h1 | h2
  · exact absurd h1 hnot3
  · exact (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => 1 + p)).mp h2

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro h1 h2 h3 q k₀ j hq hq5 hk₀ hj hlt heven d v₀ D₀ hv0_le hsqD0 _hT0 hW_le
  have hq2 : q ≠ 2 := by omega
  have hqd : q ∣ 2 ^ d + 1 := dvd_two_pow_half_orderOf_add_one hq hq2 heven
  set W_q : ℚ := min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
    (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
  set R : ℚ := (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  have hv0_le_dm : ∀ m : ℕ, Odd m → v₀ ≤ (2 ^ (d * m) + 1).factorization q := fun m hm => by
    rw [lte_two_pow_mul hq hq2 hqd hm]
    omega
  -- Split boundary v₀ = j vs positive q-budget v₀ < j
  rcases eq_or_lt_of_le hv0_le with hv0_eq | hv0_lt
  · -- Case 1: v₀ = j (zero q-exits, W_q = 1)
    have hWq1 : W_q = 1 := by
      dsimp only [W_q]
      rw [hv0_eq, Nat.sub_self, pow_zero, show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty,
        min_self]
    have hW_le1 : R ≤ 16777216 / 5803245 := by
      have : R ≤ ((16777216 : ℚ) / 5803245) * W_q := hW_le
      simpa [hWq1] using this
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · -- Subcase 1a: v₀ = j, Even d
      have hW_if : R ≤ if Odd d then (33554432 : ℚ) / 17409735 else 16777216 / 5803245 := by
        rw [if_neg (Nat.not_odd_iff_even.mpr hd_even)]
        exact hW_le1
      obtain ⟨M₁, hM₁⟩ := h1 q k₀ j hq hq5 hk₀ hj hlt heven hv0_eq hsqD0 hW_if
      by_cases hhalf : (8388608 : ℚ) / 5803245 < R
      · let M₀ : ℕ := Nat.ceil (((8388608 : ℚ) / 5803245) / (R - (8388608 : ℚ) / 5803245))
        refine ⟨max M₀ M₁, fun m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord hbal => ?_⟩
        by_cases h3S' : 3 ∈ S'
        · have hnotqm : ¬ q ∣ m := fun hqm => by
            have := (hq.dvd_iff_one_le_factorization hm_odd.pos.ne').mp hqm
            omega
          have hnoqp : ∀ p ∈ S', ¬ q ∣ 1 + p := fun p hp hqp => by
            have hfac_dm : (2 ^ (d * m) + 1).factorization q = j := by
              rw [lte_two_pow_mul hq hq2 hqd hm_odd]
              omega
            have hbalq := factorization_q_balance hq hq2 hS' hbal
            have hge1 : 1 ≤ (1 + p).factorization q :=
              (hq.dvd_iff_one_le_factorization (by omega)).mp hqp
            have hle := Finset.single_le_sum (f := fun x => (1 + x).factorization q)
              (fun _ _ => Nat.zero_le _) hp
            omega
          have hpar := exists_three_parent_of_even_d hd_even h3S' hbal
          exact (hM₁ m S' hkm hm_odd hnotqm hsq hSc1 hSc2
            (fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2, hnoqp p hp⟩)
            hD0S hord (fun h => absurd h (Nat.not_odd_iff_even.mpr hd_even))
            (fun _ _ => ⟨h3S', hpar⟩) hbal).trans (le_max_right M₀ M₁)
        · have hceil := graham_weight_ceiling_no_three hq hq2 (hv0_le_dm m hm_odd) hS' hbal
            subset_rfl h3S' fun p hp r hr hr2 hrq hrd =>
              mem_S'_of_dvd hq hS' hbal hr hr2 hrq
                (dvd_mul_of_dvd_right (hrd.trans (Finset.dvd_prod_of_mem _ hp)) _)
          have hceil1 : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ (8388608 : ℚ) / 5803245 := by
            have : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ((8388608 : ℚ) / 5803245) * W_q := hceil
            simpa [hWq1] using this
          exact (card_bound_of_weight_lt hkm hk₀ hSc2 hS' hbal hceil1 hhalf).trans
            (le_max_left M₀ M₁)
      · refine ⟨M₁, fun m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord hbal => ?_⟩
        have hnotqm : ¬ q ∣ m := fun hqm => by
          have := (hq.dvd_iff_one_le_factorization hm_odd.pos.ne').mp hqm
          omega
        have hnoqp : ∀ p ∈ S', ¬ q ∣ 1 + p := fun p hp hqp => by
          have hfac_dm : (2 ^ (d * m) + 1).factorization q = j := by
            rw [lte_two_pow_mul hq hq2 hqd hm_odd]
            omega
          have hbalq := factorization_q_balance hq hq2 hS' hbal
          have hge1 : 1 ≤ (1 + p).factorization q :=
            (hq.dvd_iff_one_le_factorization (by omega)).mp hqp
          have hle := Finset.single_le_sum (f := fun x => (1 + x).factorization q)
            (fun _ _ => Nat.zero_le _) hp
          omega
        exact hM₁ m S' hkm hm_odd hnotqm hsq hSc1 hSc2
          (fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2, hnoqp p hp⟩)
          hD0S hord (fun h => absurd h (Nat.not_odd_iff_even.mpr hd_even))
          (fun _ hlt' => absurd hlt' hhalf) hbal
    · -- Subcase 1b: v₀ = j, Odd d (tightened ceiling 33554432 / 17409735)
      by_cases hodd_lt : (33554432 : ℚ) / 17409735 < R
      · refine ⟨Nat.ceil (((33554432 : ℚ) / 17409735) / (R - (33554432 : ℚ) / 17409735)),
          fun m S' hkm hm_odd _ hsq _ hSc2 hS' hD0S _ hbal => ?_⟩
        obtain ⟨h3S', _, hno3⟩ := odd_d_properties hq hq5 hd_odd hm_odd hsq hS' hD0S hbal
        have hceil := graham_weight_ceiling_odd_d hq hq5 (hv0_le_dm m hm_odd) hS' h3S' hno3 hbal
        have hceil1 : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ (33554432 : ℚ) / 17409735 := by
          have : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ((33554432 : ℚ) / 17409735) * W_q := hceil
          simpa [hWq1] using this
        exact card_bound_of_weight_lt hkm hk₀ hSc2 hS' hbal hceil1 hodd_lt
      · have hW_if : R ≤ if Odd d then (33554432 : ℚ) / 17409735 else 16777216 / 5803245 := by
          rw [if_pos hd_odd]
          exact not_lt.mp hodd_lt
        obtain ⟨M₁, hM₁⟩ := h1 q k₀ j hq hq5 hk₀ hj hlt heven hv0_eq hsqD0 hW_if
        refine ⟨M₁, fun m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord hbal => ?_⟩
        obtain ⟨h3S', hnot3m, hno3⟩ := odd_d_properties hq hq5 hd_odd hm_odd hsq hS' hD0S hbal
        have hnotqm : ¬ q ∣ m := fun hqm => by
          have := (hq.dvd_iff_one_le_factorization hm_odd.pos.ne').mp hqm
          omega
        have hnoqp : ∀ p ∈ S', ¬ q ∣ 1 + p := fun p hp hqp => by
          have hfac_dm : (2 ^ (d * m) + 1).factorization q = j := by
            rw [lte_two_pow_mul hq hq2 hqd hm_odd]
            omega
          have hbalq := factorization_q_balance hq hq2 hS' hbal
          have hge1 : 1 ≤ (1 + p).factorization q :=
            (hq.dvd_iff_one_le_factorization (by omega)).mp hqp
          have hle := Finset.single_le_sum (f := fun x => (1 + x).factorization q)
            (fun _ _ => Nat.zero_le _) hp
          omega
        have hlock : ∀ p ∈ S', p ≠ 3 → p % 3 = 1 ∧ Odd ((1 + p).factorization 2) := by
          intro p hp hp3
          obtain ⟨hp1, hq1, hq2m⟩ := mod_three_parity_lock hq hq5 hS' hbal hno3 hp hp3
          have hfq0 : (1 + p).factorization q = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (hnoqp p hp)
          have hqne3 : ¬ 3 ∣ q := fun h => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
            omega
          refine ⟨hp1, ?_⟩
          have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases hqmod with hq1' | hq2'
          · exact hq1 hq1'
          · simpa [hfq0] using hq2m hq2'
        exact hM₁ m S' hkm hm_odd hnotqm hsq hSc1 hSc2
          (fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2, hnoqp p hp⟩)
          hD0S hord (fun _ => ⟨h3S', hnot3m, hlock⟩)
          (fun hev _ => absurd hd_odd (Nat.not_odd_iff_even.mpr hev)) hbal
  · -- Case 2: v₀ < j (positive q-budget)
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · -- Subcase 2a: v₀ < j, Even d (dispatch to H3 with upper-half 3-parent forcing)
      obtain ⟨M₃, hM₃⟩ := h3 q k₀ j hq hq5 hk₀ hj hlt heven hd_even hv0_lt hsqD0 hW_le
      by_cases hhalf : ((8388608 : ℚ) / 5803245) * W_q < R
      · let M₀ : ℕ :=
          Nat.ceil ((((8388608 : ℚ) / 5803245) * W_q) / (R - ((8388608 : ℚ) / 5803245) * W_q))
        refine ⟨max M₀ M₃, fun m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord hbal => ?_⟩
        by_cases h3S' : 3 ∈ S'
        · have hpar := exists_three_parent_of_even_d hd_even h3S' hbal
          exact (hM₃ m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord
            (fun _ => ⟨h3S', hpar⟩) hbal).trans (le_max_right M₀ M₃)
        · have hceil := graham_weight_ceiling_no_three hq hq2 (hv0_le_dm m hm_odd) hS' hbal
            subset_rfl h3S' fun p hp r hr hr2 hrq hrd =>
              mem_S'_of_dvd hq hS' hbal hr hr2 hrq
                (dvd_mul_of_dvd_right (hrd.trans (Finset.dvd_prod_of_mem _ hp)) _)
          exact (card_bound_of_weight_lt hkm hk₀ hSc2 hS' hbal hceil hhalf).trans
            (le_max_left M₀ M₃)
      · exact ⟨M₃, fun m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord hbal =>
          hM₃ m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord
            (fun hlt' => absurd hlt' hhalf) hbal⟩
    · -- Subcase 2b: v₀ < j, Odd d (tightened ceiling 33554432 / 17409735 * W_q, dispatch to H2)
      by_cases hodd_lt : ((33554432 : ℚ) / 17409735) * W_q < R
      · refine ⟨Nat.ceil ((((33554432 : ℚ) / 17409735) * W_q) /
            (R - ((33554432 : ℚ) / 17409735) * W_q)),
          fun m S' hkm hm_odd _ hsq _ hSc2 hS' hD0S _ hbal => ?_⟩
        obtain ⟨h3S', _, hno3⟩ := odd_d_properties hq hq5 hd_odd hm_odd hsq hS' hD0S hbal
        have hceil := graham_weight_ceiling_odd_d hq hq5 (hv0_le_dm m hm_odd) hS' h3S' hno3 hbal
        exact card_bound_of_weight_lt hkm hk₀ hSc2 hS' hbal hceil hodd_lt
      · obtain ⟨M₂, hM₂⟩ := h2 q k₀ j hq hq5 hk₀ hj hlt heven hd_odd hv0_lt hsqD0 (not_lt.mp hodd_lt)
        refine ⟨M₂, fun m S' hkm hm_odd hm_fac hsq hSc1 hSc2 hS' hD0S hord hbal => ?_⟩
        obtain ⟨h3S', hnot3m, hno3⟩ := odd_d_properties hq hq5 hd_odd hm_odd hsq hS' hD0S hbal
        exact hM₂ m S' hkm hm_odd hnot3m hm_fac hsq hSc1 hSc2 h3S'
          (fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2, hno3 p hp⟩)
          (fun p hp hp3 => mod_three_parity_lock hq hq5 hS' hbal hno3 hp hp3)
          hD0S hord hbal

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R1
