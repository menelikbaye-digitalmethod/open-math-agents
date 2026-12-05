import OMAReductions.R_Erdos694_erdos_694_R1
import Mathlib

-- Reduction Erdos694.erdos_694.R1.H2.R1 of step Erdos694.erdos_694.R1.H2
-- Credit: @ennui2342

/-! Linnik's theorem for the residue class `1`, following the L-function-free proof of
K. Matomäki, J. Merikoski and J. Teräväinen, *Primes in arithmetic progressions and short
intervals without L-functions*, arXiv:2401.17570, Theorem 1.1 and Section 11
(there: a prime `p ≤ q^350` in every reduced class mod `q`, for `q` large; we use their argument
with `L = 1000` instead of `350`: this leaves a comfortable margin in their numerical check, and the
window ratio `L₂/L₁ = 8` of `H3` gives Proposition 11.5 a factor-two margin, so crude sieves suffice there).

For the class `a = 1` the class lies in every subgroup of `(ℤ/q)ˣ`, so their Proposition 11.4
is not needed. All sums below run over primes `p` with `q^u < p ≤ q^v`, weighted by `1/p`.

* `H1` (sharp Brun–Titchmarsh, their (11.1)): the mass of a reduced class in `(q^u, q^v]` is at
  most `(2/φ(q)) (log((v-1)/(u-1)) + ε)` for `1 < u < v` fixed and `q` large.
* `H2` (their sieve Theorem 1.4 for `G = (ℤ/q)ˣ`, with Lemmas 11.1, 11.3 and the computation
  `𝒞(0.249, κ_B, θ_B) > 0`): for `B ∈ [250, 1000]` and `q` large, if every subgroup of index `2`
  carries at least `0.249/2` of the mass of `(q^{B/6}, q^{B/3}]`, there is a prime
  `p ≡ 1 (mod q)` with `p ≤ q^B`.
* `H3` (their Proposition 11.5 at `(L₁, L₂) = (125/3, 1000/3) = (L/24, L/3)`, using `L(1,ψ) ≫ q^{-1/2}`; written
  relative to the total mass, which tends to `log 4`, and using `η⁺(L/12, L/3) ≥ 0.25`, which holds for these `(L₁, L₂)`: `η⁺ ≈ 0.48`):
  if an index-`2` subgroup carries less than `0.249/2` of the mass of `(q^{125/3}, q^{1000/3}]`,
  there is a prime `p ≡ 1 (mod q)` with `p ≤ q^{2000/3}`. (Their displayed product
  `∏_{ψ(p)=1}(1-2/p)` should read `∏ (1-h(p))`, which is positive; only the existence of a
  prime is used here.)
* `H4` (Mertens' second theorem with error term), proved e.g. as `sum_inv_prime_explicit` in the
  merged proof of `Erdos50.erdos_50_singular.R1.H2.R1.H2.R1.H1`.

`main` is their Section 11.1 case analysis: along `B_k = 250 + 5k/2` (`k ≤ 300`, consecutive
ratios `≤ 1.01`) either `H2` applies, or each `B_k` has a light subgroup `H_k`; if all `H_k` agree
the three light windows of `B_0, B_100, B_300` join and `H3` applies; otherwise two consecutive light subgroups differ,
and inclusion–exclusion over their four cosets contradicts `H1` and `H4`. Small `q` are handled
by Dirichlet's theorem. -/

open scoped Classical

namespace OMA.R_Erdos694_erdos_694_R1_H2_R1

open Finset

/-- Sharp Brun–Titchmarsh for the reciprocal-prime mass of a reduced class. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ u v : ℝ, 1 < u → u < v → ∃ q₀ : ℕ, ∀ q b : ℕ, q₀ ≤ q → b.Coprime q →
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ p ≡ b [MOD q]),
      (1 / p : ℝ)) ≤ 2 / (Nat.totient q : ℝ) * (Real.log ((v - 1) / (u - 1)) + ε)

/-- The sieve theorem of Matomäki–Merikoski–Teräväinen for the class `1` mod `q`. -/
def H2 : Prop :=
  ∀ B : ℝ, 250 ≤ B → B ≤ 1000 → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
    (∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
      (249 / 2000 : ℝ) * (∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ p.Coprime q), (1 / p : ℝ)) ≤
        ∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ (B / 6) < p ∧ ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p),
          (1 / p : ℝ)) →
    ∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ (p : ℝ) ≤ (q : ℝ) ^ B

/-- Few primes in an index-two subgroup force a prime `≡ 1 (mod q)` below `q^{2000/3}`. -/
def H3 : Prop :=
  ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p ∧
          ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p), (1 / p : ℝ)) <
      (249 / 2000 : ℝ) * (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((1000 : ℝ) / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((125 : ℝ) / 3) < p ∧ p.Coprime q), (1 / p : ℝ)) →
    ∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ (p : ℝ) ≤ (q : ℝ) ^ ((2000 : ℝ) / 3)

/-- Mertens' second theorem with an error term `O(1 / log x)`. -/
def H4 : Prop :=
  ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x

/-! ### Reciprocal-prime mass of windows `(q^u, q^v]` -/

section Windows

lemma win_ite (q : ℕ) (u v : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ P p),
      (1 / p : ℝ)) =
      ∑ p ∈ Iic ⌊(q : ℝ) ^ v⌋₊, if p.Prime ∧ (q : ℝ) ^ u < p ∧ P p then (1 / p : ℝ) else 0 :=
  Finset.sum_filter _ _

lemma win_nonneg (q : ℕ) (u v : ℝ) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ ∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ P p),
      (1 / p : ℝ) :=
  sum_nonneg fun _ _ => by positivity

lemma win_le_of_imp (q : ℕ) (u v : ℝ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ p : ℕ, p.Prime → P p → Q p) :
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ P p),
      (1 / p : ℝ)) ≤
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ Q p),
      (1 / p : ℝ) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, h p hp.2.1 hp.2.2.2⟩
  · intro _ _ _; positivity

lemma win_le_of_sub (q : ℕ) (hq : 1 ≤ (q : ℝ)) (u u' v v' : ℝ) (P : ℕ → Prop) [DecidablePred P]
    (hu : u ≤ u') (hv : v' ≤ v) :
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v'⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u' < p ∧ P p),
      (1 / p : ℝ)) ≤
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ P p),
      (1 / p : ℝ) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [mem_filter, mem_Iic] at hp ⊢
    refine ⟨hp.1.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hq hv)), hp.2.1,
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq hu) hp.2.2.1, hp.2.2.2⟩
  · intro _ _ _; positivity

lemma win_split (q : ℕ) (hq : 1 ≤ (q : ℝ)) (u v w : ℝ) (P : ℕ → Prop) [DecidablePred P] (huv : u ≤ v)
    (hvw : v ≤ w) :
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ P p),
      (1 / p : ℝ)) +
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ w⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ v < p ∧ P p),
      (1 / p : ℝ)) =
    ∑ p ∈ (Iic ⌊(q : ℝ) ^ w⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ P p),
      (1 / p : ℝ) := by
  have hv0 : (0 : ℝ) ≤ (q : ℝ) ^ v := Real.rpow_nonneg (by linarith) v
  have hNv : Iic ⌊(q : ℝ) ^ v⌋₊ = (Iic ⌊(q : ℝ) ^ w⌋₊).filter (fun p => p ≤ ⌊(q : ℝ) ^ v⌋₊) := by
    ext p
    simp only [mem_Iic, mem_filter]
    exact ⟨fun h => ⟨h.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hq hvw)), h⟩,
      fun h => h.2⟩
  rw [win_ite, win_ite, win_ite, hNv, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hpv : p ≤ ⌊(q : ℝ) ^ v⌋₊
  · have hpv' : (p : ℝ) ≤ (q : ℝ) ^ v := (Nat.le_floor_iff hv0).mp hpv
    have : ¬ ((q : ℝ) ^ v < p) := not_lt.mpr hpv'
    rw [if_pos hpv, if_neg (show ¬ (p.Prime ∧ (q : ℝ) ^ v < p ∧ P p) by tauto), add_zero]
  · have hpv' : (q : ℝ) ^ v < p := by
      by_contra hc
      exact hpv ((Nat.le_floor_iff hv0).mpr (not_lt.mp hc))
    have hu' : (q : ℝ) ^ u < p :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq huv) hpv'
    rw [if_neg hpv, zero_add]
    by_cases hP : p.Prime ∧ P p
    · rw [if_pos ⟨hP.1, hpv', hP.2⟩, if_pos ⟨hP.1, hu', hP.2⟩]
    · rw [if_neg (by tauto), if_neg (by tauto)]

lemma win_union3 (q : ℕ) (u v : ℝ) (A B C : ℕ → Prop) [DecidablePred A]
    [DecidablePred B] [DecidablePred C]
    (h : ∀ p : ℕ, p.Prime → p.Coprime q → A p ∨ B p ∨ C p) :
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ p.Coprime q),
      (1 / p : ℝ)) ≤
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ A p),
      (1 / p : ℝ)) +
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ B p),
      (1 / p : ℝ)) +
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ C p),
      (1 / p : ℝ)) := by
  rw [sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have h0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hA : (0 : ℝ) ≤ if p.Prime ∧ (q : ℝ) ^ u < p ∧ A p then (1 / p : ℝ) else 0 := by
    split_ifs <;> linarith
  have hB : (0 : ℝ) ≤ if p.Prime ∧ (q : ℝ) ^ u < p ∧ B p then (1 / p : ℝ) else 0 := by
    split_ifs <;> linarith
  have hC : (0 : ℝ) ≤ if p.Prime ∧ (q : ℝ) ^ u < p ∧ C p then (1 / p : ℝ) else 0 := by
    split_ifs <;> linarith
  by_cases hc : p.Prime ∧ (q : ℝ) ^ u < p ∧ p.Coprime q
  · rw [if_pos hc]
    rcases h p hc.1 hc.2.2 with hA' | hB' | hC'
    · rw [if_pos (show p.Prime ∧ (q : ℝ) ^ u < p ∧ A p from ⟨hc.1, hc.2.1, hA'⟩)]; linarith
    · rw [if_pos (show p.Prime ∧ (q : ℝ) ^ u < p ∧ B p from ⟨hc.1, hc.2.1, hB'⟩)]; linarith
    · rw [if_pos (show p.Prime ∧ (q : ℝ) ^ u < p ∧ C p from ⟨hc.1, hc.2.1, hC'⟩)]; linarith
  · rw [if_neg hc]; linarith

/-- A window above `q` consists of primes coprime to `q`; its mass is a difference of
Mertens sums. -/
lemma win_eq_diff (q : ℕ) (hq : 2 ≤ q) (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) :
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ p.Coprime q),
      (1 / p : ℝ)) =
    (∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ v⌋₊ with p.Prime, (1 / p : ℝ)) -
      ∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ u⌋₊ with p.Prime, (1 / p : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hu0 : (0 : ℝ) ≤ (q : ℝ) ^ u := Real.rpow_nonneg (by linarith) u
  have hqu : (q : ℝ) ≤ (q : ℝ) ^ u := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 hu
  have hIcc : ∀ n : ℕ, Finset.Icc 0 n = Iic n := fun n => by ext; simp
  rw [hIcc, hIcc, eq_sub_iff_add_eq]
  rw [← sum_filter_add_sum_filter_not ((Iic ⌊(q : ℝ) ^ v⌋₊).filter Nat.Prime)
    (fun p : ℕ => (q : ℝ) ^ u < p)]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Iic]
    constructor
    · rintro ⟨h1, h2, h3, -⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2, h3, (Nat.Prime.coprime_iff_not_dvd h2).mpr ?_⟩
      intro hd
      have : (p : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (by omega) hd
      linarith
  · apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Iic, not_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hq1 huv)), h2⟩,
        (Nat.le_floor_iff hu0).mp h1⟩
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨(Nat.le_floor_iff hu0).mpr h3, h2⟩

/-- Mertens windows: the mass of `(q^u, q^v]` is `log (v/u) + o(1)`, uniformly in
`u ≥ 175/6`. -/
lemma win_mertens (h4 : H4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ u v : ℝ, 175 / 6 ≤ u → u ≤ v →
      |(∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ p.Coprime q), (1 / p : ℝ)) -
        Real.log (v / u)| ≤ δ := by
  obtain ⟨B, K, hK, hBK⟩ := h4
  refine ⟨⌈Real.exp (2 * K / δ)⌉₊ + 2, fun q hq u v hu huv => ?_⟩
  have hq2 : 2 ≤ q := by omega
  have hq2' : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hexp : Real.exp (2 * K / δ) ≤ q := by
    have := Nat.le_ceil (Real.exp (2 * K / δ))
    have h' : (⌈Real.exp (2 * K / δ)⌉₊ : ℝ) ≤ q := by exact_mod_cast (by omega : ⌈Real.exp (2 * K / δ)⌉₊ ≤ q)
    linarith
  have hlqK : 2 * K / δ ≤ Real.log q := by
    rw [← Real.log_exp (2 * K / δ)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  have hqx : ∀ w : ℝ, 1 ≤ w → 2 ≤ (q : ℝ) ^ w ∧ Real.log ((q : ℝ) ^ w) = w * Real.log q := by
    intro w hw
    refine ⟨hq2'.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hq1 hw), ?_⟩
    exact Real.log_rpow (by linarith) w
  obtain ⟨hv2, hlv⟩ := hqx v (hu1.trans huv)
  obtain ⟨hu2, hlu⟩ := hqx u hu1
  have ev := hBK _ hv2
  have eu := hBK _ hu2
  rw [win_eq_diff q hq2 u v hu1 huv]
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hll : Real.log (Real.log ((q : ℝ) ^ v)) - Real.log (Real.log ((q : ℝ) ^ u)) =
      Real.log (v / u) := by
    rw [hlv, hlu, Real.log_mul hv0.ne' hlq.ne', Real.log_mul hu0.ne' hlq.ne',
      Real.log_div hv0.ne' hu0.ne']
    ring
  have hKv : K / Real.log ((q : ℝ) ^ v) ≤ δ / 2 := by
    rw [hlv, div_le_iff₀ (by positivity)]
    have : 2 * K ≤ δ * Real.log q := by have := (div_le_iff₀ hδ).mp hlqK; linarith
    nlinarith [hK, hu1, huv]
  have hKu : K / Real.log ((q : ℝ) ^ u) ≤ δ / 2 := by
    rw [hlu, div_le_iff₀ (by positivity)]
    have : 2 * K ≤ δ * Real.log q := by have := (div_le_iff₀ hδ).mp hlqK; linarith
    nlinarith [hK, hu1]
  rw [← hll]
  have := abs_sub ((∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ v⌋₊ with p.Prime, (1 / p : ℝ)) -
      Real.log (Real.log ((q : ℝ) ^ v)) - B)
    ((∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ u⌋₊ with p.Prime, (1 / p : ℝ)) -
      Real.log (Real.log ((q : ℝ) ^ u)) - B)
  calc _ = |((∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ v⌋₊ with p.Prime, (1 / p : ℝ)) -
      Real.log (Real.log ((q : ℝ) ^ v)) - B) -
      ((∑ p ∈ Finset.Icc 0 ⌊(q : ℝ) ^ u⌋₊ with p.Prime, (1 / p : ℝ)) -
      Real.log (Real.log ((q : ℝ) ^ u)) - B)| := by ring_nf
    _ ≤ _ := this
    _ ≤ δ / 2 + δ / 2 := add_le_add (ev.trans hKv) (eu.trans hKu)
    _ = δ := by ring

/-- The mass of a set `D` of reduced classes splits over the classes. -/
lemma win_classes (q : ℕ) [NeZero q] (u v : ℝ) (D : Finset (ZMod q)ˣ) :
    (∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ ∃ c ∈ D, ((c : (ZMod q)ˣ) : ZMod q) = p),
        (1 / p : ℝ)) =
      ∑ c ∈ D, ∑ p ∈ (Iic ⌊(q : ℝ) ^ v⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ u < p ∧ p ≡ ((c : (ZMod q)ˣ) : ZMod q).val [MOD q]),
        (1 / p : ℝ) := by
  have hmod : ∀ (p : ℕ) (c : (ZMod q)ˣ),
      p ≡ ((c : (ZMod q)ˣ) : ZMod q).val [MOD q] ↔ ((c : (ZMod q)ˣ) : ZMod q) = p := by
    intro p c
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, eq_comm]
  simp_rw [win_ite]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hpw : p.Prime ∧ (q : ℝ) ^ u < p
  · by_cases hex : ∃ c ∈ D, ((c : (ZMod q)ˣ) : ZMod q) = p
    · obtain ⟨c₀, hc₀D, hc₀⟩ := hex
      rw [if_pos ⟨hpw.1, hpw.2, c₀, hc₀D, hc₀⟩]
      have : ∀ c ∈ D, (if p.Prime ∧ (q : ℝ) ^ u < p ∧
          p ≡ ((c : (ZMod q)ˣ) : ZMod q).val [MOD q] then (1 / p : ℝ) else 0) =
          if c₀ = c then (1 / p : ℝ) else 0 := by
        intro c _
        by_cases hcc : c₀ = c
        · subst hcc; rw [if_pos ⟨hpw.1, hpw.2, (hmod p c₀).mpr hc₀⟩, if_pos rfl]
        · rw [if_neg hcc, if_neg]
          rintro ⟨-, -, h⟩
          apply hcc
          exact Units.ext (hc₀.trans ((hmod p c).mp h).symm)
      rw [sum_congr rfl this, sum_ite_eq D c₀, if_pos hc₀D]
    · rw [if_neg (fun h => hex h.2.2)]
      symm
      apply sum_eq_zero
      intro c hc
      rw [if_neg]
      rintro ⟨-, -, h⟩
      exact hex ⟨c, hc, (hmod p c).mp h⟩
  · rw [if_neg (by tauto)]
    symm
    apply sum_eq_zero
    intro c _
    rw [if_neg (by tauto)]

end Windows

/-! ### Two distinct subgroups of index two -/

lemma four_cosets {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (H₁ H₂ : Subgroup G)
    (h₁ : H₁.index = 2) (h₂ : H₂.index = 2) (hne : H₁ ≠ H₂) :
    (univ.filter (fun b => b ∉ H₁ ∧ b ∉ H₂)).card * 4 = Fintype.card G := by
  have hcard : ∀ H : Subgroup G, H.index = 2 → Nat.card H * 2 = Fintype.card G := by
    intro H hH
    rw [← hH, Subgroup.card_mul_index, Nat.card_eq_fintype_card]
  have hnot_le : ∀ H K : Subgroup G, H.index = 2 → K.index = 2 → H ≠ K → ¬ H ≤ K := by
    intro H K hH hK hHK hle
    apply hHK
    apply Subgroup.eq_of_le_of_card_ge hle
    have := hcard H hH
    have := hcard K hK
    omega
  obtain ⟨x, hx1, hx2⟩ := SetLike.not_le_iff_exists.mp (hnot_le H₁ H₂ h₁ h₂ hne)
  obtain ⟨y, hy2, hy1⟩ := SetLike.not_le_iff_exists.mp (hnot_le H₂ H₁ h₂ h₁ (Ne.symm hne))
  have m₁ := fun a b : G => Subgroup.mul_mem_iff_of_index_two h₁ (a := a) (b := b)
  have m₂ := fun a b : G => Subgroup.mul_mem_iff_of_index_two h₂ (a := a) (b := b)
  let S : Prop → Prop → Finset G := fun P Q =>
    univ.filter (fun b => (b ∈ H₁ ↔ P) ∧ (b ∈ H₂ ↔ Q))
  -- multiplication by `x` flips membership in `H₂` only, by `y` in `H₁` only
  have flip : ∀ (g : G) (P Q P' Q' : Prop),
      (∀ b, (g * b ∈ H₁ ↔ P') ↔ (b ∈ H₁ ↔ P)) → (∀ b, (g * b ∈ H₂ ↔ Q') ↔ (b ∈ H₂ ↔ Q)) →
      (S P Q).card = (S P' Q').card := by
    intro g P Q P' Q' e₁ e₂
    apply Finset.card_nbij' (g * ·) (g⁻¹ * ·)
    · intro b hb
      simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
      exact ⟨(e₁ b).mpr hb.1, (e₂ b).mpr hb.2⟩
    · intro b hb
      simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb ⊢
      have h1 := (e₁ (g⁻¹ * b)).mp (by simpa using hb.1)
      have h2 := (e₂ (g⁻¹ * b)).mp (by simpa using hb.2)
      exact ⟨h1, h2⟩
    · intro b _; simp
    · intro b _; simp
  have eTT_FT : (S True True).card = (S True False).card := by
    apply flip x
    · intro b; rw [m₁]; simp [hx1]
    · intro b; rw [m₂]; simp [hx2]
  have eFT_FF : (S False True).card = (S False False).card := by
    apply flip x
    · intro b; rw [m₁]; simp [hx1]
    · intro b; rw [m₂]; simp [hx2]
  have eTT_FT' : (S True True).card = (S False True).card := by
    apply flip y
    · intro b; rw [m₁]; simp [hy1]
    · intro b; rw [m₂]; simp [hy2]
  have hsum : (S True True).card + (S True False).card + (S False True).card +
      (S False False).card = Fintype.card G := by
    rw [← card_univ (α := G)]
    have : (univ : Finset G) = S True True ∪ S True False ∪ S False True ∪ S False False := by
      ext b; simp only [S, mem_union, mem_filter, mem_univ, true_and]; tauto
    rw [this, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
    · rw [disjoint_left]; intro b; simp only [S, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro b; simp only [S, mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro b; simp only [S, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hD : univ.filter (fun b => b ∉ H₁ ∧ b ∉ H₂) = S False False := by
    ext b; simp [S]
  rw [hD]
  omega

/-! ### Numerical facts for the chain `B ∈ [250, 998]` -/

lemma num_two (B : ℝ) (hB : 250 ≤ B) : Real.log (B / 3 / (B / 6)) = Real.log 2 := by
  congr 1; field_simp; ring

lemma num_two' (B : ℝ) (hB : 250 ≤ B) :
    Real.log ((B + 5 / 2) / 3 / ((B + 5 / 2) / 6)) = Real.log 2 := by
  congr 1; field_simp; ring

lemma num_lower (B : ℝ) (hB : 250 ≤ B) :
    Real.log 2 - 1 / 100 ≤ Real.log (B / 3 / ((B + 5 / 2) / 6)) := by
  have h0 : (2 : ℝ) / (101 / 100) ≤ B / 3 / ((B + 5 / 2) / 6) := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have := Real.log_le_log (by norm_num) h0
  rw [Real.log_div (by norm_num) (by norm_num)] at this
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 100 by norm_num)
  linarith

lemma num_upper (B : ℝ) (hB : 250 ≤ B) :
    Real.log ((B / 3 - 1) / ((B + 5 / 2) / 6 - 1)) ≤ Real.log 2 + 1 / 100 := by
  have hpos : 0 < (B / 3 - 1) / ((B + 5 / 2) / 6 - 1) := div_pos (by linarith) (by linarith)
  have h0 : (B / 3 - 1) / ((B + 5 / 2) / 6 - 1) ≤ 2 * (101 / 100) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have := Real.log_le_log hpos h0
  rw [Real.log_mul (by norm_num) (by norm_num)] at this
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 101 / 100 by norm_num)
  linarith

/-- For large `q` a prime `≡ 1 (mod q)` exists below `q^1000`. -/
lemma large_q (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → ∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ (p : ℝ) ≤ (q : ℝ) ^ (1000 : ℕ) := by
  have hB : ∀ k : ℕ, k ≤ 300 → (250 : ℝ) ≤ 250 + 5 / 2 * (k : ℝ) ∧ 250 + 5 / 2 * (k : ℝ) ≤ 1000 := by
    intro k hk
    have : (k : ℝ) ≤ 300 := by exact_mod_cast hk
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    constructor <;> linarith
  -- thresholds from the sieve theorem along the chain `B_k = 250 + 5k/2`
  have hS : ∀ k : ℕ, ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → k ≤ 300 →
      (∀ H : Subgroup (ZMod q)ˣ, H.index = 2 →
        (249 / 2000 : ℝ) * (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 3)⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 6) < p ∧ p.Coprime q),
            (1 / p : ℝ)) ≤
          ∑ p ∈ (Iic ⌊(q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 3)⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 6) < p ∧
              ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p), (1 / p : ℝ)) →
      ∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ (p : ℝ) ≤ (q : ℝ) ^ (250 + 5 / 2 * (k : ℝ)) := by
    intro k
    by_cases hk : k ≤ 300
    · obtain ⟨q₀, hq₀⟩ := h2 _ (hB k hk).1 (hB k hk).2
      exact ⟨q₀, fun q hq _ => hq₀ q hq⟩
    · exact ⟨0, fun q _ hk' => absurd hk' hk⟩
  choose qS hqS using hS
  -- Brun–Titchmarsh on the overlap windows `(q^{B_{k+1}/6}, q^{B_k/3}]`
  have hT : ∀ k : ℕ, ∃ q₀ : ℕ, ∀ q b : ℕ, q₀ ≤ q → b.Coprime q →
      (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ) + 5 / 2) / 6) < p ∧
            p ≡ b [MOD q]), (1 / p : ℝ)) ≤
        2 / (Nat.totient q : ℝ) * (Real.log (((250 + 5 / 2 * (k : ℝ)) / 3 - 1) /
          ((250 + 5 / 2 * (k : ℝ) + 5 / 2) / 6 - 1)) + 1 / 100) := by
    intro k
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    exact h1 (1 / 100) (by norm_num) _ _ (by linarith) (by linarith)
  choose qT hqT using hT
  obtain ⟨qE, hqE⟩ := h3
  obtain ⟨qM, hqM⟩ := win_mertens h4 (1 / 100) (by norm_num)
  refine ⟨(range 301).sup qS + (range 301).sup qT + qE + qM + 3, fun q hq => ?_⟩
  have hq3 : 3 ≤ q := by omega
  have hqS' : ∀ k ≤ 300, qS k ≤ q := fun k hk => by
    have := Finset.le_sup (f := qS) (mem_range.mpr (show k < 301 by omega))
    omega
  have hqT' : ∀ k ≤ 300, qT k ≤ q := fun k hk => by
    have := Finset.le_sup (f := qT) (mem_range.mpr (show k < 301 by omega))
    omega
  have hqE' : qE ≤ q := by omega
  have hqM' : qM ≤ q := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hle350 : ∀ x : ℝ, x ≤ 1000 → (q : ℝ) ^ x ≤ (q : ℝ) ^ (1000 : ℕ) := by
    intro x hx
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num; linarith)
  by_contra hno
  -- otherwise every `B_k` has a light subgroup of index two
  have hlight : ∀ k : ℕ, k ≤ 300 → ∃ H : Subgroup (ZMod q)ˣ, H.index = 2 ∧
      (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 6) < p ∧
            ∃ h ∈ H, ((h : (ZMod q)ˣ) : ZMod q) = p), (1 / p : ℝ)) <
        (249 / 2000 : ℝ) * (∑ p ∈ (Iic ⌊(q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 3)⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((250 + 5 / 2 * (k : ℝ)) / 6) < p ∧ p.Coprime q),
          (1 / p : ℝ)) := by
    intro k hk
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, hd, hle⟩ := hqS k q (hqS' k hk) hk hcon
    exact hno ⟨p, hp, hd, hle.trans (hle350 _ (hB k hk).2)⟩
  choose! Hk hHk2 hHkl using hlight
  by_cases hchain : ∀ k < 300, Hk k = Hk (k + 1)
  · -- all light subgroups agree: the windows of `B_0`, `B_100`, `B_300` join, and `H3` applies
    have hall : ∀ k ≤ 300, Hk k = Hk 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ n ih => intro hn; rw [← hchain n (by omega)]; exact ih (by omega)
    have l0 := hHkl 0 (by norm_num)
    have l100 := hHkl 100 (by norm_num)
    have l300 := hHkl 300 (by norm_num)
    rw [hall 100 (by norm_num)] at l100
    rw [hall 300 le_rfl] at l300
    have e0 : (250 : ℝ) + 5 / 2 * ((0 : ℕ) : ℝ) = 250 := by norm_num
    have e100 : (250 : ℝ) + 5 / 2 * ((100 : ℕ) : ℝ) = 500 := by norm_num
    have e300 : (250 : ℝ) + 5 / 2 * ((300 : ℕ) : ℝ) = 1000 := by norm_num
    rw [e0, show (250 : ℝ) / 6 = 125 / 3 by norm_num] at l0
    rw [e100, show (500 : ℝ) / 6 = 250 / 3 by norm_num] at l100
    rw [e300, show (1000 : ℝ) / 6 = 500 / 3 by norm_num] at l300
    have sH := win_split q hq1 (125 / 3) (250 / 3) (500 / 3)
      (fun p => ∃ h ∈ Hk 0, ((h : (ZMod q)ˣ) : ZMod q) = p) (by norm_num) (by norm_num)
    have sA := win_split q hq1 (125 / 3) (250 / 3) (500 / 3) (fun p => p.Coprime q)
      (by norm_num) (by norm_num)
    have sH' := win_split q hq1 (125 / 3) (500 / 3) (1000 / 3)
      (fun p => ∃ h ∈ Hk 0, ((h : (ZMod q)ˣ) : ZMod q) = p) (by norm_num) (by norm_num)
    have sA' := win_split q hq1 (125 / 3) (500 / 3) (1000 / 3) (fun p => p.Coprime q)
      (by norm_num) (by norm_num)
    beta_reduce at sH sA sH' sA'
    obtain ⟨p, hp, hd, hle⟩ := hqE q hqE' (Hk 0) (hHk2 0 (by norm_num)) (by linarith)
    exact hno ⟨p, hp, hd, hle.trans (hle350 _ (by norm_num))⟩
  · -- two consecutive light subgroups differ: inclusion–exclusion gives a contradiction
    push Not at hchain
    obtain ⟨k, hk, hne⟩ := hchain
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have hk100 : (k : ℝ) ≤ 299 := by exact_mod_cast (by omega : k ≤ 299)
    have lk := hHkl k (by omega)
    have lk1 := hHkl (k + 1) (by omega)
    have eB : (250 : ℝ) + 5 / 2 * ((k + 1 : ℕ) : ℝ) = 250 + 5 / 2 * (k : ℝ) + 5 / 2 := by
      push_cast; ring
    rw [eB] at lk1
    have hT' := hqT k
    have hB175 : (250 : ℝ) ≤ 250 + 5 / 2 * (k : ℝ) := by linarith
    have hB350 : (250 : ℝ) + 5 / 2 * (k : ℝ) ≤ 998 := by linarith
    generalize (250 : ℝ) + 5 / 2 * (k : ℝ) = B at lk lk1 hT' hB175 hB350
    -- the overlap window `(q^{(B+7/4)/6}, q^{B/3}]` lies in both light windows
    have iH1 := win_le_of_sub q hq1 (B / 6) ((B + 5 / 2) / 6) (B / 3) (B / 3)
      (fun p => ∃ h ∈ Hk k, ((h : (ZMod q)ˣ) : ZMod q) = p) (by linarith) le_rfl
    have iH2 := win_le_of_sub q hq1 ((B + 5 / 2) / 6) ((B + 5 / 2) / 6) ((B + 5 / 2) / 3) (B / 3)
      (fun p => ∃ h ∈ Hk (k + 1), ((h : (ZMod q)ˣ) : ZMod q) = p) le_rfl (by linarith)
    beta_reduce at iH1 iH2
    -- Mertens for the three windows
    have m1 := hqM q hqM' (B / 6) (B / 3) (by linarith) (by linarith)
    have m2 := hqM q hqM' ((B + 5 / 2) / 6) ((B + 5 / 2) / 3) (by linarith) (by linarith)
    have mI := hqM q hqM' ((B + 5 / 2) / 6) (B / 3) (by linarith) (by linarith)
    rw [num_two B hB175] at m1
    rw [num_two' B hB175] at m2
    have hvu := num_lower B hB175
    have hvu1 := num_upper B hB175
    -- the four cosets of `Hk k ⊓ Hk (k+1)` (the instance `NeZero q` is kept local so that
    -- the decidability instances of the window sums above are not changed)
    have hq0 : q ≠ 0 := by omega
    let D : Finset (ZMod q)ˣ := by
      haveI : NeZero q := ⟨hq0⟩
      exact univ.filter (fun b => b ∉ Hk k ∧ b ∉ Hk (k + 1))
    have hDmem : ∀ b : (ZMod q)ˣ, b ∉ Hk k → b ∉ Hk (k + 1) → b ∈ D := by
      intro b hb1 hb2
      haveI : NeZero q := ⟨hq0⟩
      simp [D, hb1, hb2]
    have hDcard : D.card * 4 = Nat.totient q := by
      haveI : NeZero q := ⟨hq0⟩
      have := four_cosets (Hk k) (Hk (k + 1)) (hHk2 k (by omega)) (hHk2 (k + 1) (by omega)) hne
      rw [ZMod.card_units_eq_totient] at this
      exact this
    have hunion := win_union3 q ((B + 5 / 2) / 6) (B / 3)
      (fun p => ∃ h ∈ Hk k, ((h : (ZMod q)ˣ) : ZMod q) = p)
      (fun p => ∃ h ∈ Hk (k + 1), ((h : (ZMod q)ˣ) : ZMod q) = p)
      (fun p => ∃ c ∈ D, ((c : (ZMod q)ˣ) : ZMod q) = p) (by
        intro p _ hcop
        let c := ZMod.unitOfCoprime p hcop
        have hc : ((c : (ZMod q)ˣ) : ZMod q) = p := ZMod.coe_unitOfCoprime p hcop
        by_cases h1' : c ∈ Hk k
        · exact Or.inl ⟨c, h1', hc⟩
        · by_cases h2' : c ∈ Hk (k + 1)
          · exact Or.inr (Or.inl ⟨c, h2', hc⟩)
          · exact Or.inr (Or.inr ⟨c, hDmem c h1' h2', hc⟩))
    beta_reduce at hunion
    -- the mass of `D` is at most a quarter of the Brun–Titchmarsh total
    have hDmass := @win_classes q ⟨hq0⟩ ((B + 5 / 2) / 6) (B / 3) D
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hDle : (∑ c ∈ D, ∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((B + 5 / 2) / 6) < p ∧
          p ≡ ((c : (ZMod q)ˣ) : ZMod q).val [MOD q]), (1 / p : ℝ)) ≤
        D.card * (2 / (Nat.totient q : ℝ) *
          (Real.log ((B / 3 - 1) / ((B + 5 / 2) / 6 - 1)) + 1 / 100)) := by
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro c _
      exact hT' q ((c : (ZMod q)ˣ) : ZMod q).val (hqT' k (by omega)) (ZMod.val_coe_unit_coprime c)
    have hDq : (D.card : ℝ) * (2 / (Nat.totient q : ℝ)) = 1 / 2 := by
      have : (D.card : ℝ) * 4 = Nat.totient q := by exact_mod_cast hDcard
      field_simp
      linarith
    have hDle' : (∑ c ∈ D, ∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((B + 5 / 2) / 6) < p ∧
          p ≡ ((c : (ZMod q)ˣ) : ZMod q).val [MOD q]), (1 / p : ℝ)) ≤
        1 / 2 * (Real.log ((B / 3 - 1) / ((B + 5 / 2) / 6 - 1)) + 1 / 100) := by
      calc _ ≤ _ := hDle
        _ = (D.card * (2 / (Nat.totient q : ℝ))) *
            (Real.log ((B / 3 - 1) / ((B + 5 / 2) / 6 - 1)) + 1 / 100) := by ring
        _ = _ := by rw [hDq]
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this; linarith
    have habs := (abs_le.mp mI).1
    have habs1 := (abs_le.mp m1).2
    have habs2 := (abs_le.mp m2).2
    have t1 := lt_of_le_of_lt iH1 lk
    have t2 := lt_of_le_of_lt iH2 lk1
    have t3 := hDmass.trans_le hDle'
    have t3' : (∑ p ∈ (Iic ⌊(q : ℝ) ^ (B / 3)⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ ((B + 5 / 2) / 6) < p ∧
          ∃ c ∈ D, ((c : (ZMod q)ˣ) : ZMod q) = p), (1 / p : ℝ)) ≤
        1 / 2 * (Real.log ((B / 3 - 1) / ((B + 5 / 2) / 6 - 1)) + 1 / 100) := by
      convert t3 using 3
    have t4 := add_le_add (add_le_add t1.le t2.le) t3'
    have t5 := le_trans hunion t4
    linarith only [t5, habs, hvu, hvu1, habs1, habs2, hlog2]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos694_erdos_694_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨Q₀, hQ₀⟩ := large_q h1 h2 h3 h4
  have hD : ∀ M : ℕ, 1 ≤ M → ∃ ℓ : ℕ, Nat.Prime ℓ ∧ M ∣ ℓ - 1 := by
    intro M hM
    obtain ⟨p, -, hp, hpm⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 0 (by omega : M ≠ 0) (Nat.coprime_one_left M)
    exact ⟨p, hp, (Nat.modEq_iff_dvd' hp.one_lt.le).mp hpm.symm⟩
  choose! ℓ hℓp hℓd using hD
  have hS : 0 ≤ ∑ M ∈ Finset.range Q₀, (ℓ M : ℝ) := sum_nonneg fun _ _ => by positivity
  refine ⟨1 + ∑ M ∈ Finset.range Q₀, (ℓ M : ℝ), 1000, by linarith, by norm_num, ?_⟩
  intro M hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ (1000 : ℕ) := one_le_pow₀ (by exact_mod_cast hM)
  by_cases hMQ : Q₀ ≤ M
  · obtain ⟨p, hp, hdvd, hle⟩ := hQ₀ M hMQ
    refine ⟨p, hp, hdvd, hle.trans ?_⟩
    have : (0 : ℝ) ≤ (M : ℝ) ^ (1000 : ℕ) := by positivity
    nlinarith
  · push Not at hMQ
    refine ⟨ℓ M, hℓp M hM, hℓd M hM, ?_⟩
    have hle : (ℓ M : ℝ) ≤ ∑ M ∈ Finset.range Q₀, (ℓ M : ℝ) :=
      Finset.single_le_sum (f := fun M => (ℓ M : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_range.mpr hMQ)
    nlinarith

end OMA.R_Erdos694_erdos_694_R1_H2_R1
