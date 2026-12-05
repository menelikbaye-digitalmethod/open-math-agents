import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H1
-- Credit: @OjusSinghal

/-!
# Exact LTE 3-Adic Valuation Stratification, No-7 Mersenne Tightening, and Boundary Parity Lock (`R2`)

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H1` (uniform support-cardinality bound for
the surviving `q = 3` Graham window, `j ≥ 2`, `a.factorization 3 ≤ j - 1`) orthogonally to `.R1`
by stratifying solutions by the exact 3-adic valuation `r = a.factorization 3 ∈ {0, ..., j - 1}`
and proving three unconditional arithmetic theorems inside `section Helpers` and `main`:

1. **Exact LTE `v_3(a)`-tightened Graham weight ceiling**: for every odd `a` with
   `r = a.factorization 3`, Lifting The Exponent (`lte_two_pow_mul` at `q = 3, d = 1`) yields
   `(2 ^ a + 1).factorization 3 = 1 + r`, tightening the `3`-leaf budget from `j - 1` down to
   `j - 1 - r` and unconditionally closing every stratum `r` with
   `W_base(R) * W_3(j - 1 - r) < 3 ^ j / 2 ^ (k₀ - 1)` (for example `9 ∣ a` at `(k₀ = 5, j = 3)`
   and `(k₀ = 6, j = 4)`).
2. **Exact small-prime exclusion (`1 + 1 / p < R`) and no-7 Mersenne leaf ceiling**: every prime
   `p ∈ S'` satisfies `1 + 1 / (p : ℚ) < R = 3 ^ j / 2 ^ (k₀ - 1)`. Whenever `R ≤ 8 / 7`, `7 ∉ S'`
   is forced unconditionally, dropping the Mersenne leaf ceiling from `8388608 / 5803245`
   (`B(7) * B(31) * B(127) * 2048 / 2047 ≈ 1.4455`) down to
   `B(31) * B(127) * 2048 / 2047 = 2097152 / 1934415 ≈ 1.08413`. In particular, at the unique
   surviving `j = 2` pair `(k₀ = 4, j = 2)` (`R = 9 / 8 = 1.125`), the `3 ∣ a` stratum (`r = 1`)
   is completely closed unconditionally.
3. **Exact `ZMod 3` 2-adic parity lock at the boundary `r = j - 1`**: when `a.factorization 3 = j - 1`,
   `3`-balance forces `∀ p ∈ S', ¬ 3 ∣ 1 + p`, and reducing `1 + p = 2 ^ e * c` in `ZMod 3` proves
   unconditionally that every `p ∈ S'` satisfies `p % 3 = 1 ∧ Odd ((1 + p).factorization 2)`.

This splits the surviving core into two structurally enriched subgoals assembled via `Finset.sup`
over `r ∈ Finset.range j`:
- `H1`: zero-`3`-exit boundary stratum `a.factorization 3 = j - 1` (tightened ceiling
  `if R ≤ 8 / 7 then 2097152 / 1934415 else 8388608 / 5803245`, `p % 3 = 1`, `Odd (v_2(1 + p))`,
  and `1 + 1 / p < R`).
- `H2`: fixed interior stratum `r = a.factorization 3 < j - 1` with LTE-tightened Graham window
  `W_base(R) * W_3(j - 1 - r)`, exact `3`-adic shift sum `j - 1 - r`, and `1 + 1 / p < R`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3
  (lte_two_pow_mul mem_S'_of_dvd shift_dvd_inj factorization_q_balance rat_balance_eq
   prod_mersenne_leaves_le prod_q_leaves_le B_ge_one)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052
  (path_bound tail_bound B_step one_add_le_B mersenne_small two_mul_le)

/-- Zero-`3`-exit boundary stratum `a.factorization 3 = j - 1`: every `p ∈ S'` satisfies
`p % 3 = 1`, `Odd ((1 + p).factorization 2)`, and `1 + 1 / p < 3 ^ j / 2 ^ (k₀ - 1)`, inside the
tightened Mersenne ceiling (`2097152 / 1934415` when `R ≤ 8 / 7`, else `8388608 / 5803245`). -/
def H1 : Prop :=
  ∀ k₀ j : ℕ, 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      (if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
        then (2097152 : ℚ) / 1934415 else 8388608 / 5803245) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 = j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p % 3 = 1 ∧
        Odd ((1 + p).factorization 2) ∧
        1 + 1 / (p : ℚ) < (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

/-- Fixed interior 3-adic valuation stratum `r = a.factorization 3 < j - 1`: LTE-tightened Graham
weight window `W_base(R) * W_3(j - 1 - r)`, exact shift-valuation sum `j - 1 - r`, and
small-prime exclusion `1 + 1 / p < R`. -/
def H2 : Prop :=
  ∀ k₀ j r : ℕ, 2 ≤ k₀ → 2 ≤ j → r < j - 1 → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      (if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
        then (2097152 : ℚ) / 1934415 else 8388608 / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1 - r))
          (∏ t ∈ Finset.Icc 1 (j - 1 - r), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 = r →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧
        1 + 1 / (p : ℚ) < (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) →
      ∑ p ∈ S', (1 + p).factorization 3 = j - 1 - r →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      S'.card ≤ M

section Helpers

private lemma one_add_inv_lt_ratio {k₀ j a : ℕ} {S' : Finset ℕ}
    (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p) :
    ∀ p ∈ S', 1 + 1 / (p : ℚ) < (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) := by
  intro p hpS
  have hrat := rat_balance_eq ha hk₀ hS' hbal
  have hprod_ge : 1 + 1 / (p : ℚ) ≤ ∏ x ∈ S', (1 + 1 / (x : ℚ)) := by
    rw [← Finset.mul_prod_erase S' (fun x : ℕ => 1 + 1 / (x : ℚ)) hpS]
    have hrest : (1 : ℚ) ≤ ∏ x ∈ S'.erase p, (1 + 1 / (x : ℚ)) :=
      Finset.one_le_prod fun x _ => by
        have : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
        linarith
    have hp_pos : (0 : ℚ) < 1 + 1 / (p : ℚ) := by positivity
    nlinarith
  have hprod_pos : (0 : ℚ) < ∏ x ∈ S', (1 + 1 / (x : ℚ)) :=
    Finset.prod_pos fun x _ => by positivity
  have h1lt : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  nlinarith

private lemma card_bound_of_weight_lt {k₀ j a : ℕ} {S' : Finset ℕ} {W : ℚ}
    (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀) (hScard : S'.card ≤ a + 1 - k₀)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p)
    (hW : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ W)
    (hWlt : W < (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)) :
    S'.card ≤ Nat.ceil (W / ((3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) - W)) := by
  set R : ℚ := (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  have hrat := rat_balance_eq ha hk₀ hS' hbal
  push_cast at hrat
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

private lemma prod_mersenne_leaves_no_seven_le {L₀ : Finset ℕ}
    (hL₀ : ∀ l ∈ L₀, l.Prime ∧ l ≠ 3 ∧ l ≠ 7 ∧ ∃ e, l + 1 = 2 ^ e) :
    ∏ l ∈ L₀, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤ (2097152 : ℚ) / 1934415 := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hB0 : ∀ l ∈ L₀, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hL₀ l hl).1.two_le]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L₀ (fun l => l < 8191) B
  have htail : ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l ≤ 2048 / 2047 := by
    have htb := tail_bound _ (L₀.filter (fun l => ¬ l < 8191)) 8191 rfl (by norm_num)
      (fun l hl => by have := (Finset.mem_filter.mp hl).2; omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨e, he⟩ := (hL₀ l (Finset.mem_filter.mp hl).1).2.2.2
        obtain ⟨e', he'⟩ := (hL₀ l' (Finset.mem_filter.mp hl').1).2.2.2
        have hee : e < e' := by
          by_contra hcon
          have : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine htb.trans ?_
    norm_num
  have htail0 : 0 ≤ ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l :=
    Finset.prod_nonneg fun l hl => hB0 l (Finset.mem_filter.mp hl).1
  have hsub : L₀.filter (fun l => l < 8191) ⊆ ({31, 127} : Finset ℕ) := by
    intro l hl
    obtain ⟨hl0, hlt⟩ := Finset.mem_filter.mp hl
    obtain ⟨hlp, hl3, hl7, e, he⟩ := hL₀ l hl0
    have hms := mersenne_small hlp he hlt
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hms with rfl | rfl | rfl | rfl
    · exact absurd rfl hl3
    · exact absurd rfl hl7
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsmall : ∏ l ∈ L₀.filter (fun l => l < 8191), B l ≤ B 31 * B 127 := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := B) hsub
      (fun i hi => hB0 i (Finset.mem_filter.mp hi).1)
      (fun i hi _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact B_ge_one (by decide))
    have heval : ∏ l ∈ ({31, 127} : Finset ℕ), B l = B 31 * B 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_singleton]
    rwa [heval] at h
  rw [← hsplit]
  calc
    (∏ l ∈ L₀.filter (fun l => l < 8191), B l) *
        (∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l)
        ≤ (B 31 * B 127) * (2048 / 2047) :=
          mul_le_mul hsmall htail htail0 (by dsimp only [B]; norm_num)
    _ = 2097152 / 1934415 := by dsimp only [B]; norm_num

private lemma graham_weight_ceiling_q3_exact {k₀ j a : ℕ} {S' : Finset ℕ}
    (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀) (ha_odd : Odd a)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤
      (if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
        then (2097152 : ℚ) / 1934415 else 8388608 / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1 - a.factorization 3))
          (∏ t ∈ Finset.Icc 1 (j - 1 - a.factorization 3), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) := by
  let g : ℕ → ℕ := fun p => Nat.minFac (ordCompl[3] (ordCompl[2] (p + 1)))
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hg_dvd : ∀ p : ℕ, g p ∣ p + 1 := fun p =>
    (Nat.minFac_dvd _).trans ((Nat.ordCompl_dvd _ 3).trans (Nat.ordCompl_dvd _ 2))
  have hg_eq_one : ∀ p : ℕ, g p = 1 → ∃ e, p + 1 = 2 ^ e * 3 ^ ((p + 1).factorization 3) := by
    intro p h1
    set m := ordCompl[2] (p + 1)
    have hcomp1 : ordCompl[3] m = 1 := Nat.minFac_eq_one_iff.mp h1
    have hsplit2 : 2 ^ (p + 1).factorization 2 * m = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hsplitq : 3 ^ m.factorization 3 * ordCompl[3] m = m :=
      Nat.ordProj_mul_ordCompl_eq_self m 3
    rw [hcomp1, mul_one] at hsplitq
    have hm_pos : m ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfacq : m.factorization 3 = (p + 1).factorization 3 := by
      have hf := congrArg (fun n : ℕ => n.factorization 3) hsplit2
      try dsimp only at hf
      rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2),
        zero_add] at hf
      exact hf
    refine ⟨(p + 1).factorization 2, ?_⟩
    have hqm : 3 ^ (p + 1).factorization 3 = m := by rw [← hfacq]; exact hsplitq
    rw [hqm]
    exact hsplit2.symm
  have hg_ne_one : ∀ p : ℕ, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 := by
    intro p hne
    have ho1 : ordCompl[3] (ordCompl[2] (p + 1)) ≠ 1 :=
      fun h => hne (Nat.minFac_eq_one_iff.mpr h)
    refine ⟨Nat.minFac_prime ho1, ?_, ?_⟩
    · intro h2
      have h3 : g p ∣ ordCompl[3] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [h2] at h3
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h3.trans (Nat.ordCompl_dvd _ 3))
    · intro hqeq
      have h3 : g p ∣ ordCompl[3] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [hqeq] at h3
      exact Nat.not_dvd_ordCompl Nat.prime_three (Nat.ordCompl_pos 2 (by omega)).ne' h3
  have hg_mem_of_ne_one : ∀ p ∈ S', g p ≠ 1 → g p ∈ S' := by
    intro p hp hne
    obtain ⟨hgp, hg2, hg3⟩ := hg_ne_one p hne
    have hgd : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
    exact mem_S'_of_dvd Nat.prime_three hS' hbal hgp hg2 hg3
      (dvd_mul_of_dvd_right (hgd.trans (Finset.dvd_prod_of_mem _ hp)) _)
  have hg_ne_one_of_mem : ∀ p ∈ S', g p ∈ S' → g p ≠ 1 := by
    intro p _ hmem h1
    have hprime := (hS' (g p) hmem).1
    rw [h1] at hprime
    exact Nat.not_prime_one hprime
  have hpath : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ S'.filter (fun l => g l ∉ S'), B l := by
    refine path_bound g B S'.card S' rfl
      (fun p hp => (hS' p hp).1.pos)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have h2m := two_mul_le hgp hg2 (hS' p hp).1 (hS' p hp).2.1 (hg_dvd p)
        have := hgp.two_le
        omega)
      (fun p hp p' hp' hgmem heq => by
        obtain ⟨hgp, hg2, hg3⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
        have hd2 : g p ∣ 1 + p' := by rw [heq, add_comm]; exact hg_dvd p'
        exact shift_dvd_inj Nat.prime_three hS' hbal hgp hg2 hg3 hp hp' hd1 hd2)
      (fun p hp => one_add_le_B (hS' p hp).1.two_le)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        exact B_step hgp.two_le (two_mul_le hgp hg2 (hS' p hp).1 (hS' p hp).2.1 (hg_dvd p)))
  set L := S'.filter (fun l => g l ∉ S')
  have hleaf_form : ∀ l ∈ L, ∃ e, l + 1 = 2 ^ e * 3 ^ ((l + 1).factorization 3) := by
    intro l hl
    obtain ⟨hlS, hgl⟩ := Finset.mem_filter.mp hl
    by_cases h1 : g l = 1
    · exact hg_eq_one l h1
    · exact absurd (hg_mem_of_ne_one l hlS h1) hgl
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun l => 3 ∣ l + 1) B
  set Lq := L.filter (fun l => 3 ∣ l + 1)
  set L₀ := L.filter (fun l => ¬ 3 ∣ l + 1)
  have hL0_le : ∏ l ∈ L₀, B l ≤
      if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
        then (2097152 : ℚ) / 1934415 else 8388608 / 5803245 := by
    split_ifs with hR87
    · refine prod_mersenne_leaves_no_seven_le fun l hl => ?_
      obtain ⟨hlL, hnq⟩ := Finset.mem_filter.mp hl
      have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
      obtain ⟨e, he⟩ := hleaf_form l hlL
      rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
      have hl7 : l ≠ 7 := by
        intro h7
        have hlt := one_add_inv_lt_ratio ha hk₀ hS' hbal l hlS
        rw [h7] at hlt
        norm_num at hlt
        linarith
      exact ⟨(hS' l hlS).1, (hS' l hlS).2.2, hl7, e, he⟩
    · have h := prod_mersenne_leaves_le (q := 3) (L₀ := L₀) fun l hl => by
        obtain ⟨hlL, hnq⟩ := Finset.mem_filter.mp hl
        have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
        obtain ⟨e, he⟩ := hleaf_form l hlL
        rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
        exact ⟨(hS' l hlS).1, (hS' l hlS).2.2, e, he⟩
      rw [if_pos rfl] at h
      exact h
  have hlte3 : (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
    have h := lte_two_pow_mul Nat.prime_three (by decide) (by decide : 3 ∣ 2 ^ 1 + 1) ha_odd
    rw [one_mul, show (2 ^ 1 + 1 : ℕ) = 3 by decide, Nat.prime_three.factorization,
      Finsupp.single_eq_same] at h
    exact h
  have hLq_sum : ∑ l ∈ Lq, (l + 1).factorization 3 ≤ j - 1 - a.factorization 3 := by
    have hsub : Lq ⊆ S' := fun l hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hsum1 : ∑ l ∈ Lq, (l + 1).factorization 3 ≤ ∑ p ∈ S', (1 + p).factorization 3 := by
      have hcongr : ∑ l ∈ Lq, (l + 1).factorization 3 = ∑ l ∈ Lq, (1 + l).factorization 3 :=
        Finset.sum_congr rfl fun l _ => by rw [add_comm]
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hbalq := factorization_q_balance Nat.prime_three (by decide) hS' hbal
    omega
  have hLq_le := prod_q_leaves_le (q := 3) (jrem := j - 1 - a.factorization 3) (Lq := Lq)
    Nat.prime_three (by decide)
    (fun l hl => by
      obtain ⟨hlL, hqd⟩ := Finset.mem_filter.mp hl
      have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
      exact ⟨(hS' l hlS).1, (hS' l hlS).2.1, hqd, hleaf_form l hlL⟩)
    hLq_sum
  have h32 : ((3 : ℕ) : ℚ) / (((3 : ℕ) : ℚ) - 1) = (3 : ℚ) / 2 := by norm_num
  have h3c : ((3 : ℕ) : ℚ) = (3 : ℚ) := by norm_num
  have hLq_le' : ∏ l ∈ Lq, B l ≤
      min (((3 : ℚ) / 2) ^ (j - 1 - a.factorization 3))
        (∏ t ∈ Finset.Icc 1 (j - 1 - a.factorization 3), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) := by
    rw [h32, h3c] at hLq_le
    exact hLq_le
  have hLq_nn : 0 ≤ ∏ l ∈ Lq, B l :=
    Finset.prod_nonneg fun l hl => by
      have hlS : l ∈ S' := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
      linarith [B_ge_one (hS' l hlS).1.two_le]
  have hbase_nn : (0 : ℚ) ≤
      if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
        then (2097152 : ℚ) / 1934415 else 8388608 / 5803245 := by
    split_ifs <;> norm_num
  calc
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ L, B l := hpath
    _ = (∏ l ∈ Lq, B l) * (∏ l ∈ L₀, B l) := hsplit.symm
    _ = (∏ l ∈ L₀, B l) * (∏ l ∈ Lq, B l) := mul_comm _ _
    _ ≤ (if (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ 8 / 7
          then (2097152 : ℚ) / 1934415 else 8388608 / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1 - a.factorization 3))
          (∏ t ∈ Finset.Icc 1 (j - 1 - a.factorization 3), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) :=
        mul_le_mul hL0_le hLq_le' hLq_nn hbase_nn

private lemma mod_three_odd_v2_of_boundary {k₀ j a : ℕ} {S' : Finset ℕ}
    (ha_odd : Odd a) (hfac : a.factorization 3 = j - 1) (hj : 2 ≤ j)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p) :
    ∀ p ∈ S', p % 3 = 1 ∧ Odd ((1 + p).factorization 2) := by
  have hlte3 : (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
    have h := lte_two_pow_mul Nat.prime_three (by decide) (by decide : 3 ∣ 2 ^ 1 + 1) ha_odd
    rw [one_mul, show (2 ^ 1 + 1 : ℕ) = 3 by decide, Nat.prime_three.factorization,
      Finsupp.single_eq_same] at h
    exact h
  have hbalq := factorization_q_balance Nat.prime_three (by decide) hS' hbal
  have hno3 : ∀ r ∈ S', ¬ 3 ∣ 1 + r := by
    intro r hrS h3r
    have hge1 : 1 ≤ (1 + r).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp h3r
    have hle := Finset.single_le_sum (f := fun x => (1 + x).factorization 3)
      (fun _ _ => Nat.zero_le _) hrS
    omega
  have hmod1 : ∀ r ∈ S', r % 3 = 1 := by
    intro r hrS
    have hnot3r : ¬ 3 ∣ r := fun h =>
      (hS' r hrS).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS' r hrS).1).mp h).symm
    have hnot3r1 : ¬ 3 ∣ 1 + r := hno3 r hrS
    omega
  intro p hpS
  have hp1 : p % 3 = 1 := hmod1 p hpS
  set e := (1 + p).factorization 2
  set c := ordCompl[2] (1 + p)
  have hc_pos : 0 < c := Nat.ordCompl_pos 2 (by omega)
  have hsplit : 2 ^ e * c = 1 + p := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hc_zmod : (c : ZMod 3) = 1 := by
    have hprod := Nat.prod_factorization_pow_eq_self hc_pos.ne'
    have hcast := congrArg (Nat.cast : ℕ → ZMod 3) hprod
    rw [← hcast, Finsupp.prod, Nat.cast_prod]
    refine Finset.prod_eq_one fun r hr => ?_
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrc : r ∣ c := Nat.dvd_of_mem_primeFactors hr
    have hr1p : r ∣ 1 + p := hrc.trans (Nat.ordCompl_dvd (1 + p) 2)
    have hr2 : r ≠ 2 := fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h ▸ hrc)
    have hr3 : r ≠ 3 := fun h => hno3 p hpS (h ▸ hr1p)
    have hrS : r ∈ S' := mem_S'_of_dvd Nat.prime_three hS' hbal hrp hr2 hr3
      (dvd_mul_of_dvd_right (hr1p.trans (Finset.dvd_prod_of_mem _ hpS)) _)
    have hr1 : r % 3 = 1 := hmod1 r hrS
    have hrz : (r : ZMod 3) = 1 := by
      rw [← Nat.mod_add_div r 3, hr1]
      push_cast
      have h30 : (3 : ZMod 3) = 0 := by decide
      rw [h30]
      ring
    rw [Nat.cast_pow, hrz, one_pow]
  have hz_eq : (-1 : ZMod 3) ^ e = -1 := by
    have hcast := congrArg (Nat.cast : ℕ → ZMod 3) hsplit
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
  refine ⟨hp1, ?_⟩
  rcases Nat.even_or_odd e with hev | hodd
  · rw [hev.neg_one_pow] at hz_eq
    exact absurd hz_eq (by decide)
  · exact hodd

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro h1 h2 k₀ j hk₀ hj hlt _hW_parent
  classical
  set R : ℚ := (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  set W_base : ℚ := if R ≤ 8 / 7 then (2097152 : ℚ) / 1934415 else 8388608 / 5803245
  have hstratum : ∀ r : ℕ, r < j → ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 = r →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      S'.card ≤ M := by
    intro r hrj
    set W_r : ℚ := W_base *
      min (((3 : ℚ) / 2) ^ (j - 1 - r))
        (∏ t ∈ Finset.Icc 1 (j - 1 - r), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2)))
    by_cases hWlt : W_r < R
    · refine ⟨Nat.ceil (W_r / (R - W_r)),
        fun a S' hka ha_odd ha_fac _ _ hSc2 hS' _ hbal => ?_⟩
      have hceil := graham_weight_ceiling_q3_exact hka hk₀ ha_odd hS' hbal
      rw [ha_fac] at hceil
      exact card_bound_of_weight_lt hka hk₀ hSc2 hS' hbal hceil hWlt
    · have hWle : R ≤ W_r := not_lt.mp hWlt
      by_cases hrb : r = j - 1
      · have hWr_eq : W_r = W_base := by
          dsimp only [W_r]
          rw [hrb, Nat.sub_self, pow_zero, show Finset.Icc 1 0 = ∅ by decide,
            Finset.prod_empty, min_self, mul_one]
        rw [hWr_eq] at hWle
        obtain ⟨M, hM⟩ := h1 k₀ j hk₀ hj hlt hWle
        refine ⟨M, fun a S' hka ha_odd ha_fac hsq hSc1 hSc2 hS' hord hbal => ?_⟩
        have ha_fac' : a.factorization 3 = j - 1 := ha_fac.trans hrb
        have hlock := mod_three_odd_v2_of_boundary ha_odd ha_fac' hj hS' hbal
        have hltp := one_add_inv_lt_ratio hka hk₀ hS' hbal
        exact hM a S' hka ha_odd ha_fac' hsq hSc1 hSc2
          (fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2,
            (hlock p hp).1, (hlock p hp).2, hltp p hp⟩)
          hord hbal
      · have hrlt : r < j - 1 := by omega
        obtain ⟨M, hM⟩ := h2 k₀ j r hk₀ hj hrlt hlt hWle
        refine ⟨M, fun a S' hka ha_odd ha_fac hsq hSc1 hSc2 hS' hord hbal => ?_⟩
        have hltp := one_add_inv_lt_ratio hka hk₀ hS' hbal
        have hsum3 : ∑ p ∈ S', (1 + p).factorization 3 = j - 1 - r := by
          have hlte3 : (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
            have h := lte_two_pow_mul Nat.prime_three (by decide)
              (by decide : 3 ∣ 2 ^ 1 + 1) ha_odd
            rw [one_mul, show (2 ^ 1 + 1 : ℕ) = 3 by decide, Nat.prime_three.factorization,
              Finsupp.single_eq_same] at h
            exact h
          have hbalq := factorization_q_balance Nat.prime_three (by decide) hS' hbal
          omega
        exact hM a S' hka ha_odd ha_fac hsq hSc1 hSc2
          (fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.1, (hS' p hp).2.2, hltp p hp⟩)
          hsum3 hord hbal
  let M_of : ℕ → ℕ := fun r => if hr : r < j then (hstratum r hr).choose else 0
  refine ⟨(Finset.range j).sup M_of,
    fun a S' hka ha_odd ha_fac hsq hSc1 hSc2 hS' hord hbal => ?_⟩
  have hrj : a.factorization 3 < j := by omega
  have hle_r : S'.card ≤ M_of (a.factorization 3) := by
    dsimp only [M_of]
    rw [dif_pos hrj]
    exact (hstratum (a.factorization 3) hrj).choose_spec a S'
      hka ha_odd rfl hsq hSc1 hSc2 hS' hord hbal
  exact hle_r.trans (Finset.le_sup (f := M_of) (Finset.mem_range.mpr hrj))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2
