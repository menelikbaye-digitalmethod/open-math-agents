import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1
-- Credit: @Narden91

/-!
# Bertrand 4-block prime-cyclic coloring embedding for multicolor van der Waerden bounds (k ≥ 4)

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H1` (the interval multicolor
van der Waerden bound `exp (c * (log N) ^ ε) ≤ B * q` for `k ≥ 4`) directly to prime-cyclic
multicolor van der Waerden bounds on `ZMod p`, split into:

1. `H1`: Prime-cyclic multicolor van der Waerden bound for `k = 4` on `ZMod p`.
2. `H2`: Prime-cyclic multicolor van der Waerden bound for all `k ≥ 5` on `ZMod p`.

Unlike density-based pigeonhole reductions through `r k N`, this reduction stays purely in the
Ramsey coloring setting via an unconditional Bertrand 4-block cyclic coloring embedding: given a
`q`-coloring `f` of `[1, N]` (`N ≥ 2`) with no monochromatic positive-step `k`-AP, we choose a
prime `2N < p ≤ 4N` via Bertrand's postulate and color `u : ZMod p` by
`g u = (u.val / N) * q + f (u.val % N + 1) < 4 * q`. Any monochromatic nonconstant `k`-AP mod `p`
is forced into a single block of length `N`, where `p > 2N` eliminates wrap-around on three-term
second differences and pulls back to a monochromatic positive-step `k`-AP in `[1, N]`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2

open Real

/-- Prime-cyclic multicolor van der Waerden bound for 4-term progressions on `ZMod p`. -/
def H1 : Prop :=
  ∃ B c ε : ℝ, 0 < B ∧ 0 < c ∧ 0 < ε ∧
    ∀ p q : ℕ, p.Prime → ∀ g : ZMod p → ℕ, (∀ u : ZMod p, g u < q) →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a + (i : ZMod p) * d) = g a) →
      exp (c * log (p : ℝ) ^ ε) ≤ B * (q : ℝ)

/-- Prime-cyclic multicolor van der Waerden bound for `k`-term progressions (`k ≥ 5`) on `ZMod p`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ B c ε : ℝ, 0 < B ∧ 0 < c ∧ 0 < ε ∧
    ∀ p q : ℕ, p.Prime → ∀ g : ZMod p → ℕ, (∀ u : ZMod p, g u < q) →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → g (a + (i : ZMod p) * d) = g a) →
      exp (c * log (p : ℝ) ^ ε) ≤ B * (q : ℝ)

section Helpers

private lemma block_eq_of_encode_eq {b₁ b₂ r₁ r₂ q : ℕ}
    (hr₁ : r₁ < q) (hr₂ : r₂ < q) (heq : b₁ * q + r₁ = b₂ * q + r₂) :
    b₁ = b₂ ∧ r₁ = r₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (b₁ + 1) * q ≤ b₂ * q := Nat.mul_le_mul_right q hlt
      rw [Nat.add_mul, one_mul] at h1
      omega
    · have h1 : (b₂ + 1) * q ≤ b₁ * q := Nat.mul_le_mul_right q hgt
      rw [Nat.add_mul, one_mul] at h1
      omega
  subst hb
  exact ⟨rfl, by omega⟩

/-- Bertrand 4-block cyclic coloring embedding: any `k`-AP-free `q`-coloring of `[1, N]` yields a
`k`-AP-free `(4 * q)`-coloring of `ZMod p` for every prime `2N < p ≤ 4N`. -/
private lemma cyclic_block_coloring {k N p q : ℕ} (hk : 4 ≤ k) (hN : 2 ≤ N)
    (hp2N : 2 * N < p) (hp4N : p ≤ 4 * N) (f : ℕ → ℕ)
    (hf_bd : ∀ x ∈ Finset.Icc 1 N, f x < q)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) :
    ∃ g : ZMod p → ℕ, (∀ u : ZMod p, g u < 4 * q) ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → g (a + (i : ZMod p) * d) = g a := by
  have : NeZero p := ⟨by omega⟩
  have hNpos : 0 < N := by omega
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by
    have h1 := hf_bd 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    omega)
  let g : ZMod p → ℕ := fun u => (u.val / N) * q + f (u.val % N + 1)
  have hmem_rem : ∀ u : ZMod p, u.val % N + 1 ∈ Finset.Icc 1 N := by
    intro u
    have hlt : u.val % N < N := Nat.mod_lt _ hNpos
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro u
    have hult : u.val < 4 * N := (ZMod.val_lt u).trans_le hp4N
    have hdiv : u.val / N < 4 := by
      have : u.val < N * 4 := by omega
      exact Nat.div_lt_of_lt_mul this
    have hfx : f (u.val % N + 1) < q := hf_bd _ (hmem_rem u)
    have hmul : (u.val / N + 1) * q ≤ 4 * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    dsimp [g]
    omega
  · rintro ⟨a, d, hd, hmono⟩
    let u : ℕ → ZMod p := fun i => a + (i : ZMod p) * d
    let b : ℕ := (u 0).val / N
    let r : ℕ → ℕ := fun i => (u i).val % N
    let x : ℕ → ℕ := fun i => r i + 1
    have hbr : ∀ i < k, (u i).val / N = b ∧ f (x i) = f (x 0) := by
      intro i hi
      have hgi : g (u i) = g (u 0) := by
        simpa [u] using hmono i hi
      exact block_eq_of_encode_eq (hf_bd _ (hmem_rem (u i))) (hf_bd _ (hmem_rem (u 0))) hgi
    have hu_val : ∀ i < k, (u i).val = b * N + r i := by
      intro i hi
      have hdm := Nat.div_add_mod (u i).val N
      have hbi := (hbr i hi).1
      rw [hbi, Nat.mul_comm] at hdm
      simpa [r] using hdm.symm
    have hx_mem : ∀ i < k, x i ∈ Finset.Icc 1 N := fun i _ => hmem_rem (u i)
    have hr_lt : ∀ i, r i < N := fun i => Nat.mod_lt _ hNpos
    have hx01 : x 0 ≠ x 1 := by
      intro heq
      have hr01 : r 0 = r 1 := by dsimp [x] at heq; omega
      have hval01 : (u 0).val = (u 1).val := by
        rw [hu_val 0 (by omega), hu_val 1 (by omega), hr01]
      have hu01 : u 0 = u 1 := ZMod.val_injective p hval01
      have hd0 : d = 0 := by
        have hsub : a + (0 : ℕ) * d = a + (1 : ℕ) * d := hu01
        exact (by simpa using add_left_cancel hsub : 0 = d).symm
      exact hd hd0
    have hmid : ∀ i, i + 1 + 1 < k → x (i + 1 + 1) + x i = 2 * x (i + 1) := by
      intro i hi2
      have hmod_u : u (i + 1 + 1) + u i = (2 : ZMod p) * u (i + 1) := by
        dsimp [u]; push_cast; ring
      have hmod_val : (((u (i + 1 + 1)).val + (u i).val : ℕ) : ZMod p) =
          ((2 * (u (i + 1)).val : ℕ) : ZMod p) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact hmod_u
      rw [hu_val (i + 1 + 1) hi2, hu_val i (by omega), hu_val (i + 1) (by omega)] at hmod_val
      have hmod_r : ((r (i + 1 + 1) + r i : ℕ) : ZMod p) = ((2 * r (i + 1) : ℕ) : ZMod p) := by
        have h1 : (((b * N + r (i + 1 + 1)) + (b * N + r i) : ℕ) : ZMod p) =
            ((2 * (b * N) : ℕ) : ZMod p) + ((r (i + 1 + 1) + r i : ℕ) : ZMod p) := by
          push_cast; ring
        have h2 : ((2 * (b * N + r (i + 1)) : ℕ) : ZMod p) =
            ((2 * (b * N) : ℕ) : ZMod p) + ((2 * r (i + 1) : ℕ) : ZMod p) := by
          push_cast; ring
        rw [h1, h2] at hmod_val
        exact add_left_cancel hmod_val
      have hltL : r (i + 1 + 1) + r i < p := by
        have := hr_lt (i + 1 + 1); have := hr_lt i; omega
      have hltR : 2 * r (i + 1) < p := by
        have := hr_lt (i + 1); omega
      have hv := congrArg ZMod.val hmod_r
      rw [ZMod.val_natCast_of_lt hltL, ZMod.val_natCast_of_lt hltR] at hv
      dsimp [x]
      omega
    rcases lt_or_gt_of_ne hx01 with hlt | hgt
    · let δ := x 1 - x 0
      have hstep : ∀ i, (i < k → x i = x 0 + i * δ) ∧
          (i + 1 < k → x (i + 1) = x 0 + (i + 1) * δ) := by
        intro i
        induction i with
        | zero =>
          refine ⟨fun _ => by simp, fun _ => ?_⟩
          dsimp [δ]; omega
        | succ i ih =>
          refine ⟨ih.2, fun hi2 => ?_⟩
          have e0 := ih.1 (by omega)
          have e1 := ih.2 (by omega)
          have em := hmid i hi2
          have hm1 : (i + 1) * δ = i * δ + δ := Nat.succ_mul i δ
          have hm2 : (i + 1 + 1) * δ = (i + 1) * δ + δ := Nat.succ_mul (i + 1) δ
          omega
      refine hfree ⟨x 0, δ, by omega, fun i hi => ?_⟩
      have heq := (hstep i).1 hi
      rw [← heq]
      exact ⟨hx_mem i hi, (hbr i hi).2⟩
    · let δ := x 0 - x 1
      have hstep : ∀ i, (i < k → x i + i * δ = x 0) ∧
          (i + 1 < k → x (i + 1) + (i + 1) * δ = x 0) := by
        intro i
        induction i with
        | zero =>
          refine ⟨fun _ => by simp, fun _ => ?_⟩
          dsimp [δ]; omega
        | succ i ih =>
          refine ⟨ih.2, fun hi2 => ?_⟩
          have e0 := ih.1 (by omega)
          have e1 := ih.2 (by omega)
          have em := hmid i hi2
          have hm1 : (i + 1) * δ = i * δ + δ := Nat.succ_mul i δ
          have hm2 : (i + 1 + 1) * δ = (i + 1) * δ + δ := Nat.succ_mul (i + 1) δ
          omega
      refine hfree ⟨x (k - 1), δ, by omega, fun j hj => ?_⟩
      have elast := (hstep (k - 1)).1 (by omega)
      have erev := (hstep (k - 1 - j)).1 (by omega)
      have hsplit : j * δ + (k - 1 - j) * δ = (k - 1) * δ := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega : j ≤ k - 1)]
      have heq : x (k - 1) + j * δ = x (k - 1 - j) := by omega
      rw [heq]
      refine ⟨hx_mem (k - 1 - j) (by omega), ?_⟩
      exact ((hbr (k - 1 - j) (by omega)).2).trans ((hbr (k - 1) (by omega)).2).symm

private lemma interval_vdw_of_cyclic {k : ℕ} (hk : 4 ≤ k)
    (hcyc : ∃ B c ε : ℝ, 0 < B ∧ 0 < c ∧ 0 < ε ∧
      ∀ p q : ℕ, p.Prime → ∀ g : ZMod p → ℕ, (∀ u : ZMod p, g u < q) →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → g (a + (i : ZMod p) * d) = g a) →
        exp (c * log (p : ℝ) ^ ε) ≤ B * (q : ℝ)) :
    ∃ B c ε : ℝ, 0 < B ∧ 0 < c ∧ 0 < ε ∧
      ∀ N q : ℕ, 2 ≤ N → ∀ f : ℕ → ℕ, (∀ x ∈ Finset.Icc 1 N, f x < q) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) →
        exp (c * log (N : ℝ) ^ ε) ≤ B * (q : ℝ) := by
  obtain ⟨B, c, ε, hB, hc, hε, hbound⟩ := hcyc
  refine ⟨4 * B, c, ε, by positivity, hc, hε, fun N q hN f hf_bd hfree => ?_⟩
  obtain ⟨p, hp, hp2N, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨g, hg_bd, hg_free⟩ := cyclic_block_coloring hk hN hp2N (by omega) f hf_bd hfree
  have hcyc_p := hbound p (4 * q) hp g hg_bd hg_free
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hlog : log (N : ℝ) ≤ log (p : ℝ) := log_le_log hNpos hNp
  have hpow : log (N : ℝ) ^ ε ≤ log (p : ℝ) ^ ε := rpow_le_rpow (log_nonneg hN1) hlog hε.le
  have hexp : exp (c * log (N : ℝ) ^ ε) ≤ exp (c * log (p : ℝ) ^ ε) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow hc.le)
  calc
    exp (c * log (N : ℝ) ^ ε) ≤ exp (c * log (p : ℝ) ^ ε) := hexp
    _ ≤ B * ((4 * q : ℕ) : ℝ) := hcyc_p
    _ = 4 * B * (q : ℝ) := by push_cast; ring

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H1 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact interval_vdw_of_cyclic hk h4
  · exact interval_vdw_of_cyclic hk (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2
