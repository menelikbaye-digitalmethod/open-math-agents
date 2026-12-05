import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2

/-!
# Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R1

Credit: @cipherianable

Reduces the prime-cyclic multicolor van der Waerden bound (`k ≥ 5`) on `ZMod p` directly to
pure integer `k`-AP-free density bounds on `Finset.range N`, split into `k = 5` (`H1`) and
`k ≥ 6` (`H2`):

1. By pigeonhole, any `q`-coloring `g : ZMod p → ℕ` (`g u < q`) has a monochromatic color class
   `U ⊆ ZMod p` with `p ≤ q * U.card`.
2. Pushing `U` forward along the injective canonical lift `ZMod.val : ZMod p → Finset.range p`
   produces a `k`-AP-free subset `A ⊆ Finset.range p` of cardinality `U.card`: any positive-step
   integer `k`-AP `a, a + d, ..., a + (k - 1) * d` in `A ⊆ Finset.range p` satisfies `0 < d < p`,
   so `(d : ZMod p) ≠ 0`, yielding a monochromatic non-constant `k`-AP in `ZMod p`.
3. Small primes `p < N₀` are absorbed into the constant `B = max 1 (exp (c * log (max 2 N₀) ^ ε))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1

open Real

private lemma exists_large_color_class {p q : ℕ} [NeZero p] (hq : 0 < q)
    (g : ZMod p → ℕ) (hg : ∀ u : ZMod p, g u < q) :
    ∃ r < q, p ≤ q * (Finset.univ.filter (fun u : ZMod p => g u = r)).card := by
  have hsum : ∑ r ∈ Finset.range q, (Finset.univ.filter (fun u : ZMod p => g u = r)).card = p := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod p)))
      (t := Finset.range q) (f := g) (fun u _ => Finset.mem_range.mpr (hg u))
    rw [Finset.card_univ, ZMod.card] at h1
    exact h1.symm
  by_contra! hlt
  have hbound : ∑ r ∈ Finset.range q, (Finset.univ.filter (fun u : ZMod p => g u = r)).card * q <
      ∑ _r ∈ Finset.range q, p := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) (fun r hr => ?_)
    rw [mul_comm]
    exact hlt r (Finset.mem_range.mp hr)
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hbound
  exact lt_irrefl _ hbound

private lemma lift_ap_free {p k r : ℕ} [NeZero p] (hp : p.Prime) (hk : 2 ≤ k)
    (g : ZMod p → ℕ)
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → g (a + (i : ZMod p) * d) = g a) :
    let U : Finset (ZMod p) := Finset.univ.filter (fun u => g u = r)
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ U.image ZMod.val := by
  intro U
  rintro ⟨a, d, hdpos, hap⟩
  have ha_mem : a ∈ U.image ZMod.val := by simpa using hap 0 (by omega)
  have had_mem : a + d ∈ U.image ZMod.val := by simpa using hap 1 (by omega)
  obtain ⟨u1, _, hu1⟩ := Finset.mem_image.mp had_mem
  have had_lt : a + d < p := hu1 ▸ ZMod.val_lt u1
  have hd_lt : d < p := by omega
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    have hdp : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
    have := Nat.le_of_dvd hdpos hdp
    omega
  have hval_eq : ∀ i : ℕ, i < k → g ((a : ZMod p) + (i : ZMod p) * (d : ZMod p)) = r := by
    intro i hi
    obtain ⟨u, huU, huval⟩ := Finset.mem_image.mp (hap i hi)
    have hcast : ((a + i * d : ℕ) : ZMod p) = u := by
      rw [← huval, ZMod.natCast_zmod_val]
    have hgr : g u = r := (Finset.mem_filter.mp huU).2
    rw [← hgr, ← hcast]
    push_cast
    rfl
  refine hfree ⟨(a : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
  rw [hval_eq i hi]
  have h0 := hval_eq 0 (by omega)
  simpa using h0.symm

private lemma main_of_density {k N₀ : ℕ} {c ε : ℝ} (hk : 2 ≤ k) (hc : 0 < c) (hε : 0 < ε)
    (hdens : ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) →
      (A.card : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)) :
    ∃ B c' ε' : ℝ, 0 < B ∧ 0 < c' ∧ 0 < ε' ∧
      ∀ p q : ℕ, p.Prime → ∀ g : ZMod p → ℕ, (∀ u : ZMod p, g u < q) →
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → g (a + (i : ZMod p) * d) = g a) →
        exp (c' * log (p : ℝ) ^ ε') ≤ B * (q : ℝ) := by
  let M : ℕ := max 2 N₀
  let B : ℝ := max 1 (exp (c * log (M : ℝ) ^ ε))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  refine ⟨B, c, ε, hBpos, hc, hε, ?_⟩
  intro p q hp g hg hfree
  have : NeZero p := ⟨hp.ne_zero⟩
  have hqpos : 0 < q := Nat.pos_of_ne_zero (by have := hg 0; omega)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
  by_cases hpN : N₀ ≤ p
  · obtain ⟨r, _, hpqU⟩ := exists_large_color_class hqpos g hg
    let U : Finset (ZMod p) := Finset.univ.filter (fun u => g u = r)
    let A : Finset ℕ := U.image ZMod.val
    have hAsub : A ⊆ Finset.range p := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (ZMod.val_lt u)
    have hAcard : A.card = U.card :=
      Finset.card_image_of_injective U (ZMod.val_injective p)
    have hAfree := lift_ap_free (r := r) hp hk g hfree
    have hbd : (U.card : ℝ) * exp (c * log (p : ℝ) ^ ε) ≤ (p : ℝ) := by
      rw [← hAcard]
      exact hdens p hpN A hAsub hAfree
    have hUpos : 0 < U.card := by
      have hppos : 0 < p := hp.pos
      by_contra hU0
      have : U.card = 0 := by omega
      rw [this, mul_zero] at hpqU
      omega
    have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
    have hpqR : (p : ℝ) ≤ (q : ℝ) * (U.card : ℝ) := by exact_mod_cast hpqU
    have hexp_le_q : exp (c * log (p : ℝ) ^ ε) ≤ (q : ℝ) := by
      have hmul : (U.card : ℝ) * exp (c * log (p : ℝ) ^ ε) ≤ (U.card : ℝ) * (q : ℝ) := by
        linarith
      exact le_of_mul_le_mul_left hmul hUposR
    calc exp (c * log (p : ℝ) ^ ε) ≤ (q : ℝ) := hexp_le_q
      _ = 1 * (q : ℝ) := (one_mul _).symm
      _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_right hB1 (by positivity)
  · have hpM : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show p ≤ max 2 N₀ by omega)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hlog_nn : 0 ≤ log (p : ℝ) := Real.log_nonneg hp1
    have hlog_le : log (p : ℝ) ≤ log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast hp.pos) hpM
    have hrpow_le : log (p : ℝ) ^ ε ≤ log (M : ℝ) ^ ε :=
      Real.rpow_le_rpow hlog_nn hlog_le (le_of_lt hε)
    have hexp_le : exp (c * log (p : ℝ) ^ ε) ≤ exp (c * log (M : ℝ) ^ ε) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hc))
    have hBM : exp (c * log (M : ℝ) ^ ε) ≤ B := le_max_right _ _
    calc exp (c * log (p : ℝ) ^ ε) ≤ B := hexp_le.trans hBM
      _ = B * 1 := (mul_one _).symm
      _ ≤ B * (q : ℝ) := mul_le_mul_of_nonneg_left hq1 (le_of_lt hBpos)

def H1 : Prop :=
  ∃ N₀ : ℕ, ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < 5 → a + i * d ∈ A) →
      (A.card : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ N₀ : ℕ, ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) →
      (A.card : ℝ) * exp (c * log (N : ℝ) ^ ε) ≤ (N : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2.H2 := by
  intro h1 h2 k hk
  by_cases hk5 : k = 5
  · subst hk5
    obtain ⟨N₀, c, ε, hc, hε, hdens⟩ := h1
    exact main_of_density (by omega) hc hε hdens
  · obtain ⟨N₀, c, ε, hc, hε, hdens⟩ := h2 k (by omega)
    exact main_of_density (by omega) hc hε hdens

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1
