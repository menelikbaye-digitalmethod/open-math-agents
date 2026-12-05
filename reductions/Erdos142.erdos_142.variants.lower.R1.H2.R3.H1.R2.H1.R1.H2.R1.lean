import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2
-- Credit: @cole-dexter

/-!
# Gowers-norm density-increment reduction for stretched-exponential k-AP bounds (k >= 5)

Reduces the stretched-exponential k-AP-free density bound
  `r k N <= C * N * exp (-c * (log N) ^ ε)` for all `k >= 5`
to the two canonical components of a quasipolynomial Gowers-norm density-increment proof:

1. `H1` (Generalized von Neumann / Gowers U^(k-1) obstruction on ZMod p):
   embedding a k-AP-free set S subseteq [1, N] into ZMod p for a Bertrand prime p in (2N, 4N]
   above the trivial-progression threshold forces polynomially large U^(k-1) norm of the
   balanced function g = 1_S - delta * 1_[1, N].
2. `H2` (Quasipolynomial Gowers U^(k-1) inverse to sub-progression density increment):
   polynomially large U^(k-1) norm of g on ZMod p with log N >= K * log(3/delta)^A + 1 yields
   an arithmetic sub-progression of length at least N * exp(-K * log(3/delta)^A) on which S
   gains a multiplicative density factor 1 + gamma / log(3/delta)^B.

In `main`, we formalize sub-progression restriction preservation, Bertrand prime embedding,
iterated density increment with explicit logarithmic length loss tracking, and asymptotic
inversion to derive `r k N <= 3 * N * exp (-c * (log N) ^ (1 / (A + B + 1)))` for all N >= 2.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1

open Erdos142 Real

/-- Generalized von Neumann / Gowers U^(k-1) obstruction on ZMod p: any k-AP-free subset
S of [1, N] embedded in ZMod p for a prime p in (2N, 4N] above the trivial-progression
threshold forces polynomially large Gowers U^(k-1) norm of its balanced function. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ (N p : ℕ) [NeZero p], p.Prime →
    k ≤ N → 2 * N < p → p ≤ 4 * N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (64 * (k : ℝ)) ≤ (N : ℝ) * ((S.card : ℝ) / (N : ℝ)) ^ (k - 1) →
      let δ : ℝ := (S.card : ℝ) / (N : ℝ)
      let g : ZMod p → ℝ := fun x =>
        (if x.val ∈ S then (1 : ℝ) else 0) -
          δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
      (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
        (1 / (p : ℝ) ^ k) *
          ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
            ∏ ω : Fin (k - 1) → Bool,
              g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0)

/-- Quasipolynomial Gowers U^(k-1) inverse to sub-progression density increment:
large U^(k-1) norm of the balanced function g of S subseteq [1, N] on ZMod p
with log N >= K * log(3/delta)^A + 1 produces an arithmetic sub-progression of length
at least N * exp(-K * log(3/delta)^A) on which S has density at least
delta * (1 + gamma / log(3/delta)^B). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ K A B γ : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ 0 ≤ B ∧ 0 < γ ∧
      ∀ (N p : ℕ) [NeZero p], p.Prime → k ≤ N → 2 * N < p → p ≤ 4 * N →
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
          let δ : ℝ := (S.card : ℝ) / (N : ℝ)
          let g : ZMod p → ℝ := fun x =>
            (if x.val ∈ S then (1 : ℝ) else 0) -
              δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
          (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
            (1 / (p : ℝ) ^ k) *
              ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
                ∏ ω : Fin (k - 1) → Bool,
                  g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
          K * log (3 / δ) ^ A + 1 ≤ log (N : ℝ) →
          ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
            (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
            (N : ℝ) * exp (-K * log (3 / δ) ^ A) ≤ (M : ℝ) ∧
            δ * (1 + γ / log (3 / δ) ^ B) ≤
              (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) / (M : ℝ)

/-- Pulling back a k-AP-free set along an arithmetic progression preserves k-AP-freeness. -/
lemma subprog_apFree {k a d M : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (hno : ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ S) :
    ¬ ∃ b e : ℕ, 0 < e ∧ ∀ i < k,
      b + i * e ∈ (Finset.Icc 1 M).filter (fun j => a + j * d ∈ S) := by
  rintro ⟨b, e, he, hmem⟩
  refine hno ⟨a + b * d, e * d, Nat.mul_pos he hd, fun i hi => ?_⟩
  have hji := (Finset.mem_filter.mp (hmem i hi)).2
  have heq : a + b * d + i * (e * d) = a + (b + i * e) * d := by ring
  rwa [heq]

/-- Since e < 3, log 3 strictly exceeds 1. -/
lemma log_three_gt_one : (1 : ℝ) < log 3 := by
  have h1 : exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

/-- Elementary lower bound exp(x / (1 + x)) <= 1 + x for all nonnegative reals x. -/
lemma exp_div_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    exp (x / (1 + x)) ≤ 1 + x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : -(x / (1 + x)) + 1 ≤ exp (-(x / (1 + x))) :=
    Real.add_one_le_exp (-(x / (1 + x)))
  have h3 : -(x / (1 + x)) + 1 = (1 + x)⁻¹ := by
    field_simp
    ring
  rw [h3, Real.exp_neg] at h2
  exact (inv_le_inv₀ h1 (Real.exp_pos _)).mp h2

/-- The supremum defining r k N is attained by a k-AP-free subset of [1, N]. -/
lemma exists_extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprog
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprog)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

/-- One full density-increment step using Bertrand prime embedding, H1, and H2. -/
lemma density_increment_step
    (h1 : H1) {k : ℕ} (hk : 5 ≤ k)
    {K A B γ : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hstep : ∀ (N p : ℕ) [NeZero p], p.Prime → k ≤ N → 2 * N < p → p ≤ 4 * N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
        let δ : ℝ := (S.card : ℝ) / (N : ℝ)
        let g : ZMod p → ℝ := fun x =>
          (if x.val ∈ S then (1 : ℝ) else 0) -
            δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
        (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
          (1 / (p : ℝ) ^ k) *
            ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
              ∏ ω : Fin (k - 1) → Bool,
                g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
        K * log (3 / δ) ^ A + 1 ≤ log (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
          (N : ℝ) * exp (-K * log (3 / δ) ^ A) ≤ (M : ℝ) ∧
          δ * (1 + γ / log (3 / δ) ^ B) ≤
            (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) / (M : ℝ))
    {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) (hSpos : 0 < S.card)
    (hSno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)
    {L₀ : ℝ} (hL₀ : log (3 / ((S.card : ℝ) / (N : ℝ))) ≤ L₀)
    (hlogN : log (64 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) * L₀ + K * L₀ ^ A + 1 ≤ log (N : ℝ)) :
    ∃ (M : ℕ) (S' : Finset ℕ),
      S' ⊆ Finset.Icc 1 M ∧ 0 < S'.card ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S') ∧
      log (N : ℝ) - K * L₀ ^ A ≤ log (M : ℝ) ∧
      ((S.card : ℝ) / (N : ℝ)) * (1 + γ / L₀ ^ B) ≤ (S'.card : ℝ) / (M : ℝ) := by
  have hcard_le_N : S.card ≤ N := by simpa using Finset.card_le_card hS
  have hNpos_nat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos_nat
  set δ : ℝ := (S.card : ℝ) / (N : ℝ)
  have hδpos : 0 < δ := div_pos (by exact_mod_cast hSpos) hNpos
  have hδle1 : δ ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hcard_le_N)
  have h3le : (3 : ℝ) ≤ 3 / δ := by
    rw [le_div_iff₀ hδpos]
    nlinarith
  have hlogδ_gt1 : (1 : ℝ) < log (3 / δ) :=
    log_three_gt_one.trans_le (Real.log_le_log (by norm_num) h3le)
  have hL₀_gt1 : (1 : ℝ) < L₀ := hlogδ_gt1.trans_le hL₀
  have hL₀_pos : 0 < L₀ := by linarith
  have hlogδ_pos : 0 < log (3 / δ) := by linarith
  have hpowA_le : log (3 / δ) ^ A ≤ L₀ ^ A :=
    Real.rpow_le_rpow hlogδ_pos.le hL₀ (by linarith)
  have hpowB_le : log (3 / δ) ^ B ≤ L₀ ^ B :=
    Real.rpow_le_rpow hlogδ_pos.le hL₀ hB
  have hpowA_pos : 0 ≤ L₀ ^ A := Real.rpow_nonneg hL₀_pos.le A
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog64k_nonneg : 0 ≤ log (64 * (k : ℝ)) :=
    Real.log_nonneg (by linarith [show (5 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hNk : k ≤ N := by
    have hlog_k_le : log (k : ℝ) ≤ log (N : ℝ) := by
      have h1 : log (k : ℝ) ≤ log (64 * (k : ℝ)) :=
        Real.log_le_log hkpos (by linarith)
      have h2 : 0 ≤ ((k - 1 : ℕ) : ℝ) * L₀ := by positivity
      have h3 : 0 ≤ K * L₀ ^ A := by positivity
      linarith
    have hkR : (k : ℝ) ≤ (N : ℝ) := (Real.log_le_log_iff hkpos hNpos).mp hlog_k_le
    exact_mod_cast hkR
  have hthresh : (64 * (k : ℝ)) ≤ (N : ℝ) * δ ^ (k - 1) := by
    have h1div_le : 1 / δ ≤ 3 / δ := by
      apply div_le_div_of_nonneg_right (by norm_num) hδpos.le
    have hlog1div_le : log (1 / δ) ≤ L₀ :=
      (Real.log_le_log (one_div_pos.mpr hδpos) h1div_le).trans hL₀
    have hsum_le : log (64 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) * log (1 / δ) ≤ log (N : ℝ) := by
      have hmul : ((k - 1 : ℕ) : ℝ) * log (1 / δ) ≤ ((k - 1 : ℕ) : ℝ) * L₀ :=
        mul_le_mul_of_nonneg_left hlog1div_le (Nat.cast_nonneg _)
      have hKpow : 0 ≤ K * L₀ ^ A := by positivity
      linarith
    have hexp_le := Real.exp_le_exp.mpr hsum_le
    rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul,
      Real.exp_log (one_div_pos.mpr hδpos), Real.exp_log hNpos, one_div_pow,
      mul_one_div] at hexp_le
    exact (div_le_iff₀ (pow_pos hδpos (k - 1))).mp hexp_le
  have hlog_step : K * log (3 / δ) ^ A + 1 ≤ log (N : ℝ) := by
    have hmul : K * log (3 / δ) ^ A ≤ K * L₀ ^ A :=
      mul_le_mul_of_nonneg_left hpowA_le (by linarith)
    have h2 : 0 ≤ ((k - 1 : ℕ) : ℝ) * L₀ := by positivity
    linarith
  obtain ⟨p, hp, h2Np, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hp4N' : p ≤ 4 * N := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have hgowers := h1 k hk N p hp hNk h2Np hp4N' S hS hSno hthresh
  obtain ⟨a, d, M, hd, hM1, _, hMlow, hδinc⟩ :=
    hstep N p hp hNk h2Np hp4N' S hS hSpos hgowers hlog_step
  let S' : Finset ℕ := (Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hlogM : log (N : ℝ) - K * L₀ ^ A ≤ log (M : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hMlow
    rw [Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    change log (N : ℝ) + -K * log (3 / δ) ^ A ≤ log (M : ℝ) at h1
    have h2 : K * log (3 / δ) ^ A ≤ K * L₀ ^ A :=
      mul_le_mul_of_nonneg_left hpowA_le (by linarith)
    linarith
  have hδinc' : δ * (1 + γ / L₀ ^ B) ≤ (S'.card : ℝ) / (M : ℝ) := by
    have hdiv : γ / L₀ ^ B ≤ γ / log (3 / δ) ^ B :=
      div_le_div_of_nonneg_left hγ.le (Real.rpow_pos_of_pos hlogδ_pos B) hpowB_le
    have hmul : δ * (1 + γ / L₀ ^ B) ≤ δ * (1 + γ / log (3 / δ) ^ B) :=
      mul_le_mul_of_nonneg_left (by linarith) hδpos.le
    exact hmul.trans hδinc
  have hS'pos : 0 < S'.card := by
    have hpos_rhs : 0 < (S'.card : ℝ) / (M : ℝ) := by
      have hpos_lhs : 0 < δ * (1 + γ / L₀ ^ B) :=
        mul_pos hδpos (by positivity)
      linarith
    have hpos_card : (0 : ℝ) < (S'.card : ℝ) := (div_pos_iff_of_pos_right hMpos).mp hpos_rhs
    exact_mod_cast hpos_card
  exact ⟨M, S', Finset.filter_subset _ _, hS'pos, subprog_apFree hd hSno, hlogM, hδinc'⟩

/-- Iterated density-increment induction tracking log-length loss and geometric density growth. -/
lemma iterate_density
    (h1 : H1) {k : ℕ} (hk : 5 ≤ k)
    {K A B γ : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ)
    (hstep : ∀ (N p : ℕ) [NeZero p], p.Prime → k ≤ N → 2 * N < p → p ≤ 4 * N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
        let δ : ℝ := (S.card : ℝ) / (N : ℝ)
        let g : ZMod p → ℝ := fun x =>
          (if x.val ∈ S then (1 : ℝ) else 0) -
            δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
        (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
          (1 / (p : ℝ) ^ k) *
            ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
              ∏ ω : Fin (k - 1) → Bool,
                g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
        K * log (3 / δ) ^ A + 1 ≤ log (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
          (N : ℝ) * exp (-K * log (3 / δ) ^ A) ≤ (M : ℝ) ∧
          δ * (1 + γ / log (3 / δ) ^ B) ≤
            (((Finset.Icc 1 M).filter (fun j => a + j * d ∈ S)).card : ℝ) / (M : ℝ))
    {N₀ : ℕ} {S₀ : Finset ℕ} (hS₀ : S₀ ⊆ Finset.Icc 1 N₀) (hS₀pos : 0 < S₀.card)
    (hS₀no : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S₀) :
    let δ₀ : ℝ := (S₀.card : ℝ) / (N₀ : ℝ)
    let L₀ : ℝ := log (3 / δ₀)
    ∀ t : ℕ,
      log (64 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) * L₀ + K * L₀ ^ A + 1 +
        (t : ℝ) * (K * L₀ ^ A) ≤ log (N₀ : ℝ) →
      ∃ (Nt : ℕ) (St : Finset ℕ),
        St ⊆ Finset.Icc 1 Nt ∧ 0 < St.card ∧
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ St) ∧
        log (N₀ : ℝ) - (t : ℝ) * (K * L₀ ^ A) ≤ log (Nt : ℝ) ∧
        δ₀ * (1 + γ / L₀ ^ B) ^ t ≤ (St.card : ℝ) / (Nt : ℝ) := by
  intro δ₀ L₀ t
  have hcard_le : S₀.card ≤ N₀ := by simpa using Finset.card_le_card hS₀
  have hN₀pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 0 < N₀ by omega)
  have hδ₀pos : 0 < δ₀ := div_pos (by exact_mod_cast hS₀pos) hN₀pos
  have hδ₀le1 : δ₀ ≤ 1 := (div_le_one hN₀pos).mpr (by exact_mod_cast hcard_le)
  have h3le : (3 : ℝ) ≤ 3 / δ₀ := by
    rw [le_div_iff₀ hδ₀pos]
    nlinarith
  have hL₀_gt1 : (1 : ℝ) < L₀ :=
    log_three_gt_one.trans_le (Real.log_le_log (by norm_num) h3le)
  have hL₀_pos : 0 < L₀ := by linarith
  have hΔ_nonneg : 0 ≤ K * L₀ ^ A := by positivity
  have hq_ge1 : 1 ≤ 1 + γ / L₀ ^ B := by
    have : 0 ≤ γ / L₀ ^ B := by positivity
    linarith
  induction t with
  | zero =>
    intro _
    exact ⟨N₀, S₀, hS₀, hS₀pos, hS₀no, by simp, by simp [δ₀]⟩
  | succ t ih =>
    intro hlog
    have hlog_prev :
        log (64 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) * L₀ + K * L₀ ^ A + 1 +
          (t : ℝ) * (K * L₀ ^ A) ≤ log (N₀ : ℝ) := by
      push_cast at hlog
      linarith
    obtain ⟨Nt, St, hSt, hStpos, hStno, hlogNt, hδt⟩ := ih hlog_prev
    have hlogNt_ge :
        log (64 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) * L₀ + K * L₀ ^ A + 1 ≤ log (Nt : ℝ) := by
      push_cast at hlog
      linarith
    have hδ₀_le_δt : δ₀ ≤ (St.card : ℝ) / (Nt : ℝ) := by
      have h1 : 1 ≤ (1 + γ / L₀ ^ B) ^ t := one_le_pow₀ hq_ge1
      have h2 : δ₀ ≤ δ₀ * (1 + γ / L₀ ^ B) ^ t := le_mul_of_one_le_right hδ₀pos.le h1
      exact h2.trans hδt
    have hL₀_ge : log (3 / ((St.card : ℝ) / (Nt : ℝ))) ≤ L₀ := by
      apply Real.log_le_log (div_pos (by norm_num) (hδ₀pos.trans_le hδ₀_le_δt))
      exact div_le_div_of_nonneg_left (by norm_num) hδ₀pos hδ₀_le_δt
    obtain ⟨N', S', hS', hS'pos, hS'no, hlogN', hδ'⟩ :=
      density_increment_step h1 hk hK hA hB hγ hstep hSt hStpos hStno hL₀_ge hlogNt_ge
    refine ⟨N', S', hS', hS'pos, hS'no, ?_, ?_⟩
    · push_cast
      linarith
    · calc
        δ₀ * (1 + γ / L₀ ^ B) ^ (t + 1)
            = (δ₀ * (1 + γ / L₀ ^ B) ^ t) * (1 + γ / L₀ ^ B) := by ring
        _ ≤ ((St.card : ℝ) / (Nt : ℝ)) * (1 + γ / L₀ ^ B) :=
            mul_le_mul_of_nonneg_right hδt (by linarith)
        _ ≤ (S'.card : ℝ) / (N' : ℝ) := hδ'

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨K, A, B, γ, hK, hA, hB, hγ, hstep⟩ := h2 k hk
  let M₀ : ℝ :=
    log (64 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) + K + 1 + K * ((1 + γ) / γ + 2)
  have hlog64k_nonneg : 0 ≤ log (64 * (k : ℝ)) :=
    Real.log_nonneg (by linarith [show (5 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hM₀_pos : 0 < M₀ := by
    dsimp [M₀]
    positivity
  let ε : ℝ := 1 / (A + B + 1)
  have hAB1_pos : 0 < A + B + 1 := by linarith
  have hε_pos : 0 < ε := one_div_pos.mpr hAB1_pos
  let c : ℝ := M₀ ^ (-ε)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hM₀_pos (-ε)
  refine ⟨3, c, ε, by norm_num, hc_pos, hε_pos, fun N hN => ?_⟩
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_extremizer (k := k) (by omega) N
  rw [← hScard]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hSempty : S.card = 0
  · rw [hSempty, Nat.cast_zero]
    positivity
  have hSpos : 0 < S.card := Nat.pos_of_ne_zero hSempty
  have hSno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S :=
    (OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1.apFree_iff (by omega)).mp hSfree
  have hcard_le : S.card ≤ N := by simpa using Finset.card_le_card hS
  let δ₀ : ℝ := (S.card : ℝ) / (N : ℝ)
  have hδ₀pos : 0 < δ₀ := div_pos (by exact_mod_cast hSpos) hNpos
  have hδ₀le1 : δ₀ ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hcard_le)
  have h3le : (3 : ℝ) ≤ 3 / δ₀ := by
    rw [le_div_iff₀ hδ₀pos]
    nlinarith
  let L₀ : ℝ := log (3 / δ₀)
  have hL₀_gt1 : (1 : ℝ) < L₀ :=
    log_three_gt_one.trans_le (Real.log_le_log (by norm_num) h3le)
  have hL₀_pos : 0 < L₀ := by linarith
  let T : ℕ := ⌈((1 + γ) / γ) * L₀ ^ (B + 1)⌉₊ + 1
  have hT_gt : ((1 + γ) / γ) * L₀ ^ (B + 1) < (T : ℝ) := by
    have hceil : ((1 + γ) / γ) * L₀ ^ (B + 1) ≤ (⌈((1 + γ) / γ) * L₀ ^ (B + 1)⌉₊ : ℝ) :=
      Nat.le_ceil _
    dsimp [T]
    push_cast
    linarith
  have hT_lt : (T : ℝ) < ((1 + γ) / γ) * L₀ ^ (B + 1) + 2 := by
    have hnonneg : 0 ≤ ((1 + γ) / γ) * L₀ ^ (B + 1) := by positivity
    have hceil := Nat.ceil_lt_add_one hnonneg
    dsimp [T]
    push_cast
    linarith
  have hgrow_gt1 : 1 < δ₀ * (1 + γ / L₀ ^ B) ^ T := by
    let x : ℝ := γ / L₀ ^ B
    have hx_pos : 0 < x := by positivity
    have hLB_ge1 : 1 ≤ L₀ ^ B := Real.one_le_rpow hL₀_gt1.le hB
    have hx_le_γ : x ≤ γ := by
      dsimp [x]
      exact div_le_self hγ.le hLB_ge1
    have hstep_rate : γ / ((1 + γ) * L₀ ^ B) ≤ x / (1 + x) := by
      have h1x_pos : 0 < 1 + x := by linarith
      have h1γ_pos : 0 < 1 + γ := by linarith
      have hLB_pos : 0 < L₀ ^ B := by positivity
      rw [div_le_div_iff₀ (mul_pos h1γ_pos hLB_pos) h1x_pos]
      dsimp [x]
      field_simp
      nlinarith
    have hexp_base : exp (γ / ((1 + γ) * L₀ ^ B)) ≤ 1 + x :=
      (Real.exp_le_exp.mpr hstep_rate).trans (exp_div_one_add_le hx_pos.le)
    have hexp_pow : exp ((T : ℝ) * (γ / ((1 + γ) * L₀ ^ B))) ≤ (1 + x) ^ T := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_base T
    have hprod_gt : L₀ < (T : ℝ) * (γ / ((1 + γ) * L₀ ^ B)) := by
      have hrate_pos : 0 < γ / ((1 + γ) * L₀ ^ B) := by positivity
      have hmul := mul_lt_mul_of_pos_right hT_gt hrate_pos
      have hsimp : (((1 + γ) / γ) * L₀ ^ (B + 1)) * (γ / ((1 + γ) * L₀ ^ B)) = L₀ := by
        rw [Real.rpow_add hL₀_pos B 1, Real.rpow_one]
        have hLB_ne : L₀ ^ B ≠ 0 := (Real.rpow_pos_of_pos hL₀_pos B).ne'
        have hγ_ne : γ ≠ 0 := hγ.ne'
        have h1γ_ne : (1 + γ) ≠ 0 := by linarith
        field_simp
      rwa [hsimp] at hmul
    have h3div_lt : 3 / δ₀ < (1 + x) ^ T := by
      have h1 : 3 / δ₀ = exp L₀ := (Real.exp_log (div_pos (by norm_num) hδ₀pos)).symm
      rw [h1]
      exact (Real.exp_lt_exp.mpr hprod_gt).trans_le hexp_pow
    have h3_lt : 3 < δ₀ * (1 + x) ^ T := by
      have := mul_lt_mul_of_pos_left h3div_lt hδ₀pos
      rwa [mul_div_cancel₀ _ hδ₀pos.ne'] at this
    linarith
  have hlogN_lt :
      log (N : ℝ) < log (64 * (k : ℝ)) + ((k - 1 : ℕ) : ℝ) * L₀ + K * L₀ ^ A + 1 +
        (T : ℝ) * (K * L₀ ^ A) := by
    by_contra! hge
    obtain ⟨NT, ST, hST, hSTpos, _, _, hδT⟩ :=
      iterate_density h1 hk hK hA hB hγ hstep hS hSpos hSno T hge
    have hSTcard : ST.card ≤ NT := by simpa using Finset.card_le_card hST
    have hNTpos : (0 : ℝ) < (NT : ℝ) := by exact_mod_cast (show 0 < NT by omega)
    have hδT_le1 : (ST.card : ℝ) / (NT : ℝ) ≤ 1 :=
      (div_le_one hNTpos).mpr (by exact_mod_cast hSTcard)
    change δ₀ * (1 + γ / L₀ ^ B) ^ T ≤ (ST.card : ℝ) / (NT : ℝ) at hδT
    linarith
  have hlogN_le_poly : log (N : ℝ) ≤ M₀ * L₀ ^ (A + B + 1) := by
    have h1_le : 1 ≤ L₀ ^ (A + B + 1) := Real.one_le_rpow hL₀_gt1.le (by linarith)
    have hL_le : L₀ ≤ L₀ ^ (A + B + 1) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL₀_gt1.le (by linarith : (1 : ℝ) ≤ A + B + 1)
    have hLA_le : L₀ ^ A ≤ L₀ ^ (A + B + 1) :=
      Real.rpow_le_rpow_of_exponent_le hL₀_gt1.le (by linarith : A ≤ A + B + 1)
    have h1_le_B1 : 1 ≤ L₀ ^ (B + 1) := Real.one_le_rpow hL₀_gt1.le (by linarith)
    have hT_le : (T : ℝ) ≤ ((1 + γ) / γ + 2) * L₀ ^ (B + 1) := by
      have : ((1 + γ) / γ) * L₀ ^ (B + 1) + 2 ≤ ((1 + γ) / γ + 2) * L₀ ^ (B + 1) := by
        nlinarith
      linarith
    have hTK_le : (T : ℝ) * (K * L₀ ^ A) ≤ K * ((1 + γ) / γ + 2) * L₀ ^ (A + B + 1) := by
      have hmul : (T : ℝ) * (K * L₀ ^ A) ≤
          (((1 + γ) / γ + 2) * L₀ ^ (B + 1)) * (K * L₀ ^ A) :=
        mul_le_mul_of_nonneg_right hT_le (by positivity)
      have hpow_combine : L₀ ^ (B + 1) * L₀ ^ A = L₀ ^ (A + B + 1) := by
        rw [← Real.rpow_add hL₀_pos, show B + 1 + A = A + B + 1 by ring]
      calc
        (T : ℝ) * (K * L₀ ^ A)
            ≤ (((1 + γ) / γ + 2) * L₀ ^ (B + 1)) * (K * L₀ ^ A) := hmul
        _ = K * ((1 + γ) / γ + 2) * (L₀ ^ (B + 1) * L₀ ^ A) := by ring
        _ = K * ((1 + γ) / γ + 2) * L₀ ^ (A + B + 1) := by rw [hpow_combine]
    have hterm1 : log (64 * (k : ℝ)) ≤ log (64 * (k : ℝ)) * L₀ ^ (A + B + 1) :=
      le_mul_of_one_le_right hlog64k_nonneg h1_le
    have hterm2 : ((k - 1 : ℕ) : ℝ) * L₀ ≤ ((k - 1 : ℕ) : ℝ) * L₀ ^ (A + B + 1) :=
      mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg _)
    have hterm3 : K * L₀ ^ A ≤ K * L₀ ^ (A + B + 1) :=
      mul_le_mul_of_nonneg_left hLA_le (by linarith)
    dsimp [M₀]
    nlinarith
  have hlogN_nonneg : 0 ≤ log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hrpow_le : log (N : ℝ) ^ ε ≤ M₀ ^ ε * L₀ := by
    have h1 := Real.rpow_le_rpow hlogN_nonneg hlogN_le_poly hε_pos.le
    rw [Real.mul_rpow hM₀_pos.le (Real.rpow_nonneg hL₀_pos.le _),
      ← Real.rpow_mul hL₀_pos.le] at h1
    have hcancel : (A + B + 1) * ε = 1 := by
      dsimp [ε]
      field_simp
    rwa [hcancel, Real.rpow_one] at h1
  have hclog_le : c * log (N : ℝ) ^ ε ≤ L₀ := by
    have h1 := mul_le_mul_of_nonneg_left hrpow_le hc_pos.le
    have hcancel : c * M₀ ^ ε = 1 := by
      dsimp [c]
      rw [← Real.rpow_add hM₀_pos, neg_add_cancel, Real.rpow_zero]
    linarith [show c * (M₀ ^ ε * L₀) = L₀ by rw [← mul_assoc, hcancel, one_mul]]
  have hexp_le : exp (c * log (N : ℝ) ^ ε) ≤ 3 / δ₀ := by
    have := Real.exp_le_exp.mpr hclog_le
    rwa [Real.exp_log (div_pos (by norm_num) hδ₀pos)] at this
  have hδ₀_le : δ₀ ≤ 3 * exp (-c * log (N : ℝ) ^ ε) := by
    have h1 : δ₀ * exp (c * log (N : ℝ) ^ ε) ≤ 3 := by
      have := mul_le_mul_of_nonneg_left hexp_le hδ₀pos.le
      rwa [mul_div_cancel₀ _ hδ₀pos.ne'] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * log (N : ℝ) ^ ε)).le
    have hcancel : exp (c * log (N : ℝ) ^ ε) * exp (-c * log (N : ℝ) ^ ε) = 1 := by
      rw [← Real.exp_add]
      simp
    linarith [show δ₀ * exp (c * log (N : ℝ) ^ ε) * exp (-c * log (N : ℝ) ^ ε) = δ₀ by
      rw [mul_assoc, hcancel, mul_one]]
  have hfinal := mul_le_mul_of_nonneg_right hδ₀_le hNpos.le
  have hS_eq : δ₀ * (N : ℝ) = (S.card : ℝ) := div_mul_cancel₀ _ hNpos.ne'
  linarith [show 3 * exp (-c * log (N : ℝ) ^ ε) * (N : ℝ) =
    3 * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) by ring]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1
