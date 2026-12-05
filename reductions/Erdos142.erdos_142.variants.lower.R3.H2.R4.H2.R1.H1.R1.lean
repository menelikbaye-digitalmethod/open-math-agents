import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1
import Mathlib

/-!
# Quasipolynomial Prime-Cyclic Reserve Descent for k-AP-Free Sets (k ≥ 5)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1.H1` (the uniform finite-set
quasipolynomial upper bound `(S.card : ℝ) ≤ C * N * exp (-c * (log N) ^ ε)` for `k`-AP-free
subsets `S ⊆ [1, N]` with `k ≥ 5` and `N ≥ 2`) to two prime-cyclic hypotheses:

- `H1`: Fixed positive density in a sufficiently large prime cyclic group `ZMod p` forces a
  nontrivial `k`-term arithmetic progression (`k ≥ 5`).
- `H2`: Quasipolynomial sparse density-increment step on prime cyclic groups `ZMod p`: below
  the terminal density threshold, any `k`-AP-free configuration preserving the polynomial
  log-scale reserve `D * t ^ K + C ≤ log p` (`K > 1`) admits a denser `k`-AP-free prime-cyclic
  configuration preserving the reserve and gaining at least one unit of log-density.

In `main` we establish four bridges:
1. Wraparound-free prime-cyclic embedding `[1, N] → ZMod p` (`2 * N < p`) for arbitrary `k ≥ 3`
   via local midpoint linearity `x_i + x_{i+2} = 2 * x_{i+1}` and progression reversal.
2. Strong-induction potential elimination (`no_invariant_of_descent`) against `H1` and `H2`.
3. Inversion of the polynomial log-scale reserve into a prime-cyclic quasipolynomial bound
   `|E| ≤ 2 * p * exp (-c₁ * (log p) ^ (1 / K))`.
4. Bertrand prime transfer (`2 * N < p ≤ 4 * N`) combined with uniform finite-scale calibration
   covering all `N ≥ 2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1_H1_R1

open Erdos142 Filter Real Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3 (apFree_iff)

/-- Fixed positive density in a large prime cyclic group forces a nontrivial k-term
arithmetic progression for every k ≥ 5. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∀ E : Finset (ZMod p), δ * (p : ℝ) ≤ (E.card : ℝ) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Quasipolynomial sparse density-increment step on prime cyclic groups: below the terminal
density threshold, a k-AP-free subset with polynomial log-density reserve D * t ^ K + C ≤ log p
admits a denser k-AP-free prime-cyclic configuration preserving the polynomial reserve and
gaining at least one unit of log-density. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ (K T D Cmin : ℝ),
    1 < K ∧ 0 < D ∧
    let t := fun (p : ℕ) (E : Finset (ZMod p)) =>
      max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ)))
    let valid := fun (p : ℕ) (E : Finset (ZMod p)) =>
      p.Prime ∧ E.Nonempty ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E
    ∀ C ≥ Cmin, ∀ (p : ℕ) (E : Finset (ZMod p)),
      valid p E → T < t p E →
      D * (t p E) ^ K + C ≤ Real.log (p : ℝ) →
      ∃ (q : ℕ) (F : Finset (ZMod q)),
        valid q F ∧ D * (t q F) ^ K + C ≤ Real.log (q : ℝ) ∧ t q F + 1 ≤ t p E

lemma cyclic_embed_card {S : Finset ℕ} {N p : ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hNp : N < p) :
    (S.image (fun x : ℕ => (x : ZMod p))).card = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hxp : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hx)).2 hNp
  have hyp : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hy)).2 hNp
  have hmod : x % p = y % p := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
  rwa [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt hyp] at hmod

lemma arith_step_forward {x : ℕ → ℕ} {k δ : ℕ}
    (hx1 : x 1 = x 0 + δ)
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1)) :
    ∀ i < k, x i = x 0 + i * δ := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hik
    match i with
    | 0 => simp
    | 1 => simpa using hx1
    | n + 2 =>
      have h0 := ih n (by omega) (by omega)
      have h1 := ih (n + 1) (by omega) (by omega)
      have hm := hmid n hik
      have hmul1 : (n + 1) * δ = n * δ + δ := by ring
      have hmul2 : (n + 2) * δ = n * δ + 2 * δ := by ring
      omega

lemma arith_step_backward {x : ℕ → ℕ} {k δ : ℕ}
    (hx1 : x 1 + δ = x 0)
    (hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1)) :
    ∀ i < k, x i + i * δ = x 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hik
    match i with
    | 0 => simp
    | 1 => simpa using hx1
    | n + 2 =>
      have h0 := ih n (by omega) (by omega)
      have h1 := ih (n + 1) (by omega) (by omega)
      have hm := hmid n hik
      have hmul1 : (n + 1) * δ = n * δ + δ := by ring
      have hmul2 : (n + 2) * δ = n * δ + 2 * δ := by ring
      omega

lemma cyclic_embed_apFree {S : Finset ℕ} {k N p : ℕ}
    (hk : 3 ≤ k) (hS : S ⊆ Finset.Icc 1 N) (h2Np : 2 * N < p)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
      a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
  rintro ⟨a, d, hd, hap⟩
  have hmem : ∀ i : ℕ, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d :=
    fun i hi => Finset.mem_image.mp (hap i hi)
  choose xf hxf using fun i : Fin k => hmem i.1 i.2
  let x : ℕ → ℕ := fun i => if h : i < k then xf ⟨i, h⟩ else 0
  have hxS : ∀ i < k, x i ∈ S := fun i hi => by
    simp only [x, hi, ↓reduceDIte]
    exact (hxf ⟨i, hi⟩).1
  have hxz : ∀ i < k, (x i : ZMod p) = a + (i : ZMod p) * d := fun i hi => by
    simp only [x, hi, ↓reduceDIte]
    exact (hxf ⟨i, hi⟩).2
  have hxN : ∀ i < k, x i ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hxS i hi))).2
  have hmid : ∀ i, i + 2 < k → x i + x (i + 2) = 2 * x (i + 1) := by
    intro i hi
    have hcast : ((x i + x (i + 2) : ℕ) : ZMod p) = ((2 * x (i + 1) : ℕ) : ZMod p) := by
      push_cast
      rw [hxz i (by omega), hxz (i + 1) (by omega), hxz (i + 2) hi]
      push_cast
      ring
    have hmod := (ZMod.natCast_eq_natCast_iff' (x i + x (i + 2)) (2 * x (i + 1)) p).mp hcast
    have hlt1 : x i + x (i + 2) < p := by
      have := hxN i (by omega)
      have := hxN (i + 2) hi
      omega
    have hlt2 : 2 * x (i + 1) < p := by
      have := hxN (i + 1) (by omega)
      omega
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  have hne01 : x 0 ≠ x 1 := by
    intro heq
    apply hd
    have hc : (x 0 : ZMod p) = (x 1 : ZMod p) := congrArg Nat.cast heq
    rw [hxz 0 (by omega), hxz 1 (by omega)] at hc
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hc
    linear_combination -hc
  have hno := (apFree_iff (A := (S : Set ℕ)) (by omega : 1 < k)).mp hfree
  rcases Nat.lt_or_gt_of_ne hne01 with hlt | hgt
  · have hstep := arith_step_forward (k := k) (δ := x 1 - x 0) (by omega) hmid
    refine hno ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    have heq := hstep i hi
    rw [← heq]
    exact hxS i hi
  · have hstep := arith_step_backward (k := k) (δ := x 0 - x 1) (by omega) hmid
    refine hno ⟨x (k - 1), x 0 - x 1, by omega, fun j hj => ?_⟩
    have hlast := hstep (k - 1) (by omega)
    have hcur := hstep (k - 1 - j) (by omega)
    have hmul : (k - 1) * (x 0 - x 1) = (k - 1 - j) * (x 0 - x 1) + j * (x 0 - x 1) := by
      rw [← Nat.add_mul, show k - 1 - j + j = k - 1 by omega]
    have heq : x (k - 1) + j * (x 0 - x 1) = x (k - 1 - j) := by omega
    rw [heq]
    exact hxS (k - 1 - j) (by omega)

lemma no_invariant_of_descent {α : Type*} (P : α → Prop) (potential : α → ℝ) (T : ℝ)
    (h_nonneg : ∀ x, P x → 0 ≤ potential x)
    (h_terminal : ∀ x, P x → potential x ≤ T → False)
    (h_step : ∀ x, P x → T < potential x → ∃ y, P y ∧ potential y + 1 ≤ potential x) :
    ∀ x, ¬ P x := by
  have h : ∀ n : ℕ, ∀ x, ⌊potential x⌋₊ = n → ¬ P x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hPx
      have hlarge : T < potential x := lt_of_not_ge (h_terminal x hPx)
      obtain ⟨y, hPy, hdec⟩ := h_step x hPx hlarge
      have hfloor := Nat.floor_mono hdec
      rw [Nat.floor_add_one (h_nonneg y hPy), hx] at hfloor
      exact ih ⌊potential y⌋₊ (by omega) y rfl hPy
  intro x
  exact h _ x rfl

lemma prime_quasipoly_bound (h1 : H1) (h2 : H2) {k : ℕ} (hk : 5 ≤ k) :
    ∃ B₀ c₁ ε : ℝ, 2 ≤ B₀ ∧ 0 < c₁ ∧ 0 < ε ∧
      ∀ (p : ℕ), p.Prime → B₀ ≤ Real.log (p : ℝ) →
        ∀ E : Finset (ZMod p),
          (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
          (E.card : ℝ) ≤ 2 * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) := by
  obtain ⟨K, T, D, Cmin, hK1, hD, hstep⟩ := h2 k hk
  have hKpos : 0 < K := by linarith
  let t := fun (p : ℕ) (E : Finset (ZMod p)) =>
    max 2 (Real.log (2 * (p : ℝ) / (E.card : ℝ)))
  let valid := fun (p : ℕ) (E : Finset (ZMod p)) =>
    p.Prime ∧ E.Nonempty ∧
    ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E
  obtain ⟨L, hL⟩ := eventually_atTop.mp (h1 k hk (Real.exp (-T)) (Real.exp_pos _))
  let M₀ : ℕ := max 2 L
  let C : ℝ := max Cmin (Real.log (M₀ : ℝ))
  let Inv : (Σ p : ℕ, Finset (ZMod p)) → Prop :=
    fun y => valid y.1 y.2 ∧ D * (t y.1 y.2) ^ K + C ≤ Real.log (y.1 : ℝ)
  have ht_ge2 : ∀ p E, 2 ≤ t p E := fun p E => le_max_left _ _
  have no_inv := no_invariant_of_descent Inv (fun y => t y.1 y.2) T
    (fun y _ => by linarith [ht_ge2 y.1 y.2])
    (by
      rintro ⟨p, E⟩ ⟨⟨hp, hEne, hfree⟩, hbud⟩ hsmall
      change t p E ≤ T at hsmall
      have hc_pos : 0 < (E.card : ℝ) := by exact_mod_cast hEne.card_pos
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have hM_pos : (0 : ℝ) < (M₀ : ℝ) := by
        exact_mod_cast (show 0 < M₀ by dsimp [M₀]; omega)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hrpow_nn : 0 ≤ (t p E) ^ K :=
        Real.rpow_nonneg (by linarith [ht_ge2 p E]) K
      have hlogM_le : Real.log (M₀ : ℝ) ≤ Real.log (p : ℝ) := calc
        Real.log (M₀ : ℝ) ≤ C := le_max_right _ _
        _ ≤ D * (t p E) ^ K + C := le_add_of_nonneg_left (mul_nonneg hD.le hrpow_nn)
        _ ≤ Real.log (p : ℝ) := hbud
      have hMp : (M₀ : ℝ) ≤ (p : ℝ) :=
        (Real.log_le_log_iff hM_pos hp_pos).mp hlogM_le
      have hpL : L ≤ p := (le_max_right 2 L).trans (by exact_mod_cast hMp)
      have hlog_le_T : Real.log (2 * (p : ℝ) / (E.card : ℝ)) ≤ T :=
        (le_max_right _ _).trans hsmall
      have hexp_T := (Real.log_le_iff_le_exp (by positivity : 0 < 2 * (p : ℝ) / (E.card : ℝ))).mp
        hlog_le_T
      rw [div_le_iff₀ hc_pos] at hexp_T
      have hden : Real.exp (-T) * (p : ℝ) ≤ (E.card : ℝ) := by
        rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos T)]
        linarith only [hexp_T, hp_gt1, mul_comm (Real.exp T) (E.card : ℝ)]
      exact hfree (hL p hpL hp E hden))
    (by
      rintro ⟨p, E⟩ ⟨hv, hbud⟩ hlarge
      obtain ⟨q, F, hvF, hbudF, hgain⟩ := hstep C (le_max_left _ _) p E hv hlarge hbud
      exact ⟨⟨q, F⟩, ⟨hvF, hbudF⟩, hgain⟩)
  let B₀ : ℝ := max (2 * max C 1) (2 * D * (2 : ℝ) ^ K)
  let ε : ℝ := 1 / K
  let c₁ : ℝ := (2 * D) ^ (-ε)
  have hB₀ : 2 ≤ B₀ := by
    have h1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have h2 : (2 : ℝ) ≤ 2 * max C 1 := by linarith
    exact h2.trans (le_max_left _ _)
  have hε : 0 < ε := one_div_pos.mpr hKpos
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B₀, c₁, ε, hB₀, hc₁, hε, ?_⟩
  intro p hp hlogp E hfree
  by_cases hE : E.Nonempty
  · have hnot : ¬ (D * (t p E) ^ K + C ≤ Real.log (p : ℝ)) :=
      fun hbud => no_inv ⟨p, E⟩ ⟨⟨hp, hE, hfree⟩, hbud⟩
    push Not at hnot
    have hC_half : 2 * max C 1 ≤ Real.log (p : ℝ) := (le_max_left _ _).trans hlogp
    have hC_le : C ≤ Real.log (p : ℝ) / 2 := by
      have : C ≤ max C 1 := le_max_left _ _
      linarith
    have hD2_half : 2 * D * (2 : ℝ) ^ K ≤ Real.log (p : ℝ) := (le_max_right _ _).trans hlogp
    have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
    have hhalf_lt : Real.log (p : ℝ) / 2 < D * (t p E) ^ K := by linarith
    have h2K_lt : (2 : ℝ) ^ K < (t p E) ^ K := by
      have : D * (2 : ℝ) ^ K < D * (t p E) ^ K := by linarith
      exact lt_of_mul_lt_mul_left this hD.le
    have ht_gt2 : 2 < t p E := by
      by_contra hle
      push Not at hle
      have hrle : (t p E) ^ K ≤ (2 : ℝ) ^ K :=
        Real.rpow_le_rpow (by linarith [ht_ge2 p E]) hle hKpos.le
      linarith
    have ht_eq : t p E = Real.log (2 * (p : ℝ) / (E.card : ℝ)) := by
      rcases max_choice (2 : ℝ) (Real.log (2 * (p : ℝ) / (E.card : ℝ))) with heq2 | heq
      · change t p E = 2 at heq2
        linarith
      · exact heq
    have hdiv_lt : Real.log (p : ℝ) / (2 * D) < (t p E) ^ K := by
      rw [div_lt_iff₀ (by positivity : 0 < 2 * D)]
      linarith
    have hrpow_lt : (Real.log (p : ℝ) / (2 * D)) ^ ε < ((t p E) ^ K) ^ ε :=
      Real.rpow_lt_rpow (by positivity) hdiv_lt hε
    have hrhs : ((t p E) ^ K) ^ ε = t p E := by
      rw [← Real.rpow_mul (by linarith [ht_ge2 p E]),
        show K * ε = 1 from mul_one_div_cancel hKpos.ne', Real.rpow_one]
    have hlhs : (Real.log (p : ℝ) / (2 * D)) ^ ε = c₁ * Real.log (p : ℝ) ^ ε := by
      rw [div_eq_mul_inv, Real.mul_rpow hlogp_pos.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
    rw [hrhs, hlhs, ht_eq] at hrpow_lt
    have hc_pos : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hexp_lt : Real.exp (c₁ * Real.log (p : ℝ) ^ ε) < 2 * (p : ℝ) / (E.card : ℝ) := by
      have := Real.exp_lt_exp.mpr hrpow_lt
      rwa [Real.exp_log (by positivity)] at this
    rw [lt_div_iff₀ hc_pos] at hexp_lt
    have hgoal : (E.card : ℝ) * Real.exp (c₁ * Real.log (p : ℝ) ^ ε) ≤ 2 * (p : ℝ) := by
      linarith
    calc (E.card : ℝ)
        = (E.card : ℝ) * Real.exp (c₁ * Real.log (p : ℝ) ^ ε) *
            Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) := by
          rw [mul_assoc, ← Real.exp_add, show c₁ * Real.log (p : ℝ) ^ ε +
            -c₁ * Real.log (p : ℝ) ^ ε = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (2 * (p : ℝ)) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right hgoal (Real.exp_pos _).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    subst hE
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨B₀, c₁, ε, hB₀, hc₁, hε, hprime_bd⟩ := prime_quasipoly_bound h1 h2 hk
  let N₁ : ℕ := max 2 (⌈Real.exp B₀⌉₊ + 1)
  let C_out : ℝ := max 8 (Real.exp (c₁ * Real.log (N₁ : ℝ) ^ ε))
  have hCout : 0 < C_out := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_left _ _)
  refine ⟨C_out, c₁, ε, hCout, hc₁, hε, ?_⟩
  intro N S hN2 hSsub hSfree
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_lt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_lt
  by_cases hNN₁ : N₁ ≤ N
  · have h2N_ne : 2 * N ≠ 0 := by omega
    obtain ⟨p, hp_prime, h2Np, hp4N⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) h2N_ne
    have hp_le_4N : p ≤ 4 * N := by omega
    have hNp : N < p := by omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hexpB_lt_p : Real.exp B₀ < (p : ℝ) := by
      have hceil : Real.exp B₀ ≤ (⌈Real.exp B₀⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : ⌈Real.exp B₀⌉₊ + 1 ≤ N := (le_max_right 2 _).trans hNN₁
      have hNR : (⌈Real.exp B₀⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnat
      have hpR : (N : ℝ) < (p : ℝ) := by exact_mod_cast hNp
      linarith
    have hB₀_logp : B₀ ≤ Real.log (p : ℝ) := by
      have := Real.log_le_log (Real.exp_pos B₀) hexpB_lt_p.le
      rwa [Real.log_exp] at this
    let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
    have hEcard : E.card = S.card := cyclic_embed_card hSsub hNp
    have hEfree := cyclic_embed_apFree (by omega : 3 ≤ k) hSsub h2Np hSfree
    have hEbd := hprime_bd p hp_prime hB₀_logp E hEfree
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hNpos (by exact_mod_cast hNp.le)
    have hrpow_le : Real.log (N : ℝ) ^ ε ≤ Real.log (p : ℝ) ^ ε :=
      Real.rpow_le_rpow hlogN_pos.le hlog_le hε.le
    have hexp_le : Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) ≤
        Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hrpow_le hc₁.le
      linarith
    have hp4NR : 2 * (p : ℝ) ≤ 8 * (N : ℝ) := by
      have : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp_le_4N
      linarith
    have h8_le : (8 : ℝ) ≤ C_out := le_max_left _ _
    calc (S.card : ℝ)
        = (E.card : ℝ) := by rw [hEcard]
      _ ≤ 2 * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε) := hEbd
      _ ≤ (8 * (N : ℝ)) * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) :=
          mul_le_mul hp4NR hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ (C_out * (N : ℝ)) * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) := by
          gcongr
  · push Not at hNN₁
    have hScard_N : S.card ≤ N := by
      calc S.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hSsub
        _ = N := by simp
    have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by
      exact_mod_cast (show 0 < N₁ by dsimp [N₁]; omega)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (N₁ : ℝ) :=
      Real.log_le_log hNpos (by exact_mod_cast hNN₁.le)
    have hrpow_le : Real.log (N : ℝ) ^ ε ≤ Real.log (N₁ : ℝ) ^ ε :=
      Real.rpow_le_rpow hlogN_pos.le hlog_le hε.le
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c₁ * Real.log (N₁ : ℝ) ^ ε) *
        Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have := mul_le_mul_of_nonneg_left hrpow_le hc₁.le
      linarith
    have hC_ge : Real.exp (c₁ * Real.log (N₁ : ℝ) ^ ε) ≤ C_out := le_max_right _ _
    calc (S.card : ℝ)
        ≤ (N : ℝ) := by exact_mod_cast hScard_N
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) * (Real.exp (c₁ * Real.log (N₁ : ℝ) ^ ε) *
            Real.exp (-c₁ * Real.log (N : ℝ) ^ ε)) :=
          mul_le_mul_of_nonneg_left hexp_ge1 hNpos.le
      _ = Real.exp (c₁ * Real.log (N₁ : ℝ) ^ ε) * (N : ℝ) *
            Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) := by ring
      _ ≤ C_out * (N : ℝ) * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε) := by
          gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R1_H1_R1
