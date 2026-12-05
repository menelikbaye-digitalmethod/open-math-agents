import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3
import Mathlib

/-!
# Dyadic Subadditivity, Additive Difference Energy, Popular Difference, and Dyadic Multiplicity Bucketing

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1` (stretched-exponential saving for
`r k N`, `k ≥ 4`) via three unconditional additive-combinatorial theorems proved in `main`,
completely independent of cyclic-group `ZMod p` lifts (`R1`, `R3`), multicolor van der Waerden
translate covering (`R2`), and single-step density-increment iteration (`R4`):

1. **Exact subadditivity and dyadic scale transfer (`r_subadd`, `r_mono`, `dyadic_scale_transfer`)**:
   Proves `r k (M + L) ≤ r k M + r k L` and monotonicity of `r k` directly from translation
   invariance of `IsAPOfLengthFree k`, transferring any stretched-exponential saving on dyadic
   intervals `[1, 2^m]` (`m ≥ 1`) to all `N ≥ 2` via `2^m ≤ N < 2^(m + 1)`.
2. **Exact positive-difference counting (`sum_diff_rep_eq`)**: For every `S ⊆ Finset.Icc 1 M`,
   `2 * ∑ d ∈ Finset.Icc 1 M, (S.filter (fun x => x + d ∈ S)).card = S.card * (S.card - 1)`.
3. **Cauchy-Schwarz additive difference energy (`diff_energy_lower_bound`)**: For every
   `S ⊆ Finset.Icc 1 M`, `(S.card * (S.card - 1))^2 ≤ 4 * M * ∑ d ∈ Finset.Icc 1 M, r_S(d)^2`.

This splits `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1` into:
- `H1`: Unconditional popular-difference extraction and dyadic difference-multiplicity
  bucketing for every `S ⊆ Finset.Icc 1 M` with `2 ≤ S.card`.
- `H2`: Stretched-exponential upper bound on `k`-AP-free subsets `S ⊆ Finset.Icc 1 (2^m)`
  (`k ≥ 4`, `m ≥ 1`, `2 ≤ S.card`) equipped with their Cauchy-Schwarz additive difference
  energy, popular-difference witness `d₀`, and dyadic difference-multiplicity bucket `(W, D)`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6

open Erdos142 Finset Real

/-- Popular-difference existence and dyadic difference-multiplicity bucketing on `[1, M]`:
for every `M ≥ 1` and every `S ⊆ Finset.Icc 1 M` with `2 ≤ S.card`, there exist:
(a) a popular difference `d₀ ∈ Finset.Icc 1 M` with
    `S.card * (S.card - 1) ≤ 2 * M * (S.filter (fun x => x + d₀ ∈ S)).card`, and
(b) a dyadic multiplicity scale `D` (`1 ≤ D ≤ M`) and difference bucket `W ⊆ Finset.Icc 1 M`
    such that every `d ∈ W` has `(S.filter (fun x => x + d ∈ S)).card ∈ [D, 2 * D)` and
    `S.card * (S.card - 1) ≤ 4 * (Nat.log 2 M + 1) * W.card * D`. -/
def H1 : Prop :=
  ∀ (M : ℕ) (S : Finset ℕ), 1 ≤ M → S ⊆ Finset.Icc 1 M → 2 ≤ S.card →
    (∃ d₀ ∈ Finset.Icc 1 M,
      S.card * (S.card - 1) ≤ 2 * M * (S.filter (fun x => x + d₀ ∈ S)).card) ∧
    (∃ W : Finset ℕ, ∃ D : ℕ, W ⊆ Finset.Icc 1 M ∧ 1 ≤ D ∧ D ≤ M ∧
      S.card * (S.card - 1) ≤ 4 * (Nat.log 2 M + 1) * W.card * D ∧
      ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card ∧
        (S.filter (fun x => x + d ∈ S)).card < 2 * D)

/-- Dyadic-scale stretched-exponential bound for `k`-AP-free subsets `S ⊆ Finset.Icc 1 (2^m)`
equipped with Cauchy-Schwarz additive difference energy, a popular difference `d₀`, and a
dyadic difference-multiplicity bucket `(W, D)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (m : ℕ) (S : Finset ℕ), 1 ≤ m → S ⊆ Finset.Icc 1 (2 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree k → 2 ≤ S.card →
      (S.card * (S.card - 1)) ^ 2 ≤
        4 * 2 ^ m * ∑ d ∈ Finset.Icc 1 (2 ^ m), (S.filter (fun x => x + d ∈ S)).card ^ 2 →
      (∃ d₀ ∈ Finset.Icc 1 (2 ^ m),
        S.card * (S.card - 1) ≤ 2 * 2 ^ m * (S.filter (fun x => x + d₀ ∈ S)).card) →
      (∃ W : Finset ℕ, ∃ D : ℕ, W ⊆ Finset.Icc 1 (2 ^ m) ∧ 1 ≤ D ∧ D ≤ 2 ^ m ∧
        S.card * (S.card - 1) ≤ 4 * (m + 1) * W.card * D ∧
        ∀ d ∈ W, D ≤ (S.filter (fun x => x + d ∈ S)).card ∧
          (S.filter (fun x => x + d ∈ S)).card < 2 * D) →
      (S.card : ℝ) ≤ C * (2 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε)

/-- Every `k`-AP-free subset of `Finset.Icc 1 N` has cardinality at most `r k N`. -/
lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold Erdos142.r
  have hbdd : BddAbove {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
      (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x} := by
    refine ⟨N, ?_⟩
    rintro n ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  exact le_csSup hbdd ⟨S, hS, hfree, rfl⟩

/-- Existence of an extremal `k`-AP-free subset of `Finset.Icc 1 N` of cardinality `r k N`. -/
lemma exists_extremizer (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let E : Set ℕ := {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT ⟨a, d, hcard, hmem⟩
    have hTempty : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    rw [hTempty] at hcard
    simp at hcard
    rw [← hcard]
    norm_num
  have hbdd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro n ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

/-- Shifting down a `k`-AP-free subset of `Finset.Icc (a + 1) (a + M)` preserves `IsAPOfLengthFree k`. -/
lemma isAPFree_shift_down {k a : ℕ} {S : Finset ℕ}
    (hge : ∀ x ∈ S, a ≤ x) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S.image (fun x => x - a) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hT ⟨b, d, hcard, hmem⟩
  let f : ℕ → ℕ := fun y => y + a
  have hf_inj : Function.Injective f := fun x y h => by dsimp only [f] at h; omega
  have hsub : f '' T ⊆ (S : Set ℕ) := by
    rintro z ⟨y, hyT, rfl⟩
    have hyimg := hT hyT
    rw [Finset.mem_coe, Finset.mem_image] at hyimg
    obtain ⟨x, hxS, hxa⟩ := hyimg
    have hax := hge x hxS
    have : x - a + a = x := Nat.sub_add_cancel hax
    rwa [← hxa, show f (x - a) = x - a + a from rfl, this]
  have hT'_ap : (f '' T).IsAPOfLength k := by
    refine ⟨b + a, d, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.Set.image f T hf_inj)]
      exact hcard
    · ext z
      simp only [Set.mem_image, hmem, Set.mem_setOf_eq, f]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp [add_assoc, add_comm]⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨b + n • d, ⟨n, hn, rfl⟩, by simp [add_assoc, add_comm]⟩
  exact hfree (f '' T) hsub hT'_ap

/-- Monotonicity of `r k`: `M ≤ N → r k M ≤ r k N`. -/
lemma r_mono {k M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k M
  rw [← hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

/-- Exact subadditivity of `r k`: `r k (M + L) ≤ r k M + r k L`. -/
theorem r_subadd (k M L : ℕ) : r k (M + L) ≤ r k M + r k L := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k (M + L)
  let S1 := S.filter (fun x => x ≤ M)
  let S2 := S.filter (fun x => ¬ x ≤ M)
  have hpart : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have hS1_sub : S1 ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
  have hS1_free : (S1 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have h1 : S1.card ≤ r k M := card_le_r hS1_sub hS1_free
  have hS2_ge : ∀ x ∈ S2, M ≤ x := fun x hx => by
    have := (Finset.mem_filter.mp hx).2; omega
  have hS2_free : (S2 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have hS2_inj : Set.InjOn (fun x => x - M) (S2 : Set ℕ) := by
    intro x hx y hy hEq
    have hxM := hS2_ge x (Finset.mem_coe.mp hx)
    have hyM := hS2_ge y (Finset.mem_coe.mp hy)
    dsimp only at hEq
    omega
  have hS2_img_sub : S2.image (fun x => x - M) ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
    have hxle := (Finset.mem_Icc.mp (hS hxS)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : S2.card ≤ r k L := by
    rw [← Finset.card_image_of_injOn hS2_inj]
    exact card_le_r hS2_img_sub (isAPFree_shift_down hS2_ge hS2_free)
  omega

/-- Exact positive-difference counting identity:
`2 * ∑ d ∈ Finset.Icc 1 M, (S.filter (fun x => x + d ∈ S)).card = S.card * (S.card - 1)`. -/
theorem sum_diff_rep_eq {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 M) :
    2 * ∑ d ∈ Finset.Icc 1 M, (S.filter (fun x => x + d ∈ S)).card = S.card * (S.card - 1) := by
  let P_lt : Finset (ℕ × ℕ) := S.offDiag.filter (fun p => p.1 < p.2)
  let P_gt : Finset (ℕ × ℕ) := S.offDiag.filter (fun p => ¬ p.1 < p.2)
  have hpart : P_lt.card + P_gt.card = S.offDiag.card :=
    Finset.card_filter_add_card_filter_not _
  have hsymm : P_lt.card = P_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, by omega⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      obtain ⟨hoff, hnlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hoff
      refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, by omega⟩, rfl⟩
  have hsum_eq : ∑ d ∈ Finset.Icc 1 M, (S.filter (fun x => x + d ∈ S)).card = P_lt.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun (p : Σ _ : ℕ, ℕ) _ => (p.2, p.2 + p.1)) ?_ ?_ ?_
    · intro ⟨d, x⟩ hp
      obtain ⟨hdI, hxF⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hxS, hxdS⟩ := Finset.mem_filter.mp hxF
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      dsimp only
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hxS, hxdS, by omega⟩, by omega⟩
    · intro ⟨d1, x1⟩ _ ⟨d2, x2⟩ _ h
      have hx : x1 = x2 := congrArg Prod.fst h
      have hsum : x1 + d1 = x2 + d2 := congrArg Prod.snd h
      have hd : d1 = d2 := by omega
      subst hx; subst hd; rfl
    · intro ⟨x, y⟩ hp
      obtain ⟨hoff, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hxS, hyS, _⟩ := Finset.mem_offDiag.mp hoff
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hS hxS)).1
      have hyM : y ≤ M := (Finset.mem_Icc.mp (hS hyS)).2
      have hd1 : 1 ≤ y - x := by omega
      have hdM : y - x ≤ M := by omega
      refine ⟨⟨y - x, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdM⟩,
        Finset.mem_filter.mpr ⟨hxS, by rwa [Nat.add_sub_of_le (le_of_lt hlt)]⟩⟩, ?_⟩
      exact Prod.ext rfl (Nat.add_sub_of_le (le_of_lt hlt))
  have hoff_card : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card (s := S), Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

/-- Cauchy-Schwarz additive difference-energy lower bound:
`(S.card * (S.card - 1)) ^ 2 ≤ 4 * M * ∑ d ∈ Finset.Icc 1 M, r_S(d)^2`. -/
theorem diff_energy_lower_bound {M : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 M) :
    (S.card * (S.card - 1)) ^ 2 ≤
      4 * M * ∑ d ∈ Finset.Icc 1 M, (S.filter (fun x => x + d ∈ S)).card ^ 2 := by
  let f : ℕ → ℕ := fun d => (S.filter (fun x => x + d ∈ S)).card
  change (S.card * (S.card - 1)) ^ 2 ≤ 4 * M * ∑ d ∈ Finset.Icc 1 M, f d ^ 2
  have hcs :
      (∑ d ∈ Finset.Icc 1 M, (f d : ℝ) * (1 : ℝ)) ^ 2 ≤
        (∑ d ∈ Finset.Icc 1 M, (f d : ℝ) ^ 2) * (∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) (fun d => (f d : ℝ)) (fun _ => (1 : ℝ))
  have hsum : 2 * (∑ d ∈ Finset.Icc 1 M, (f d : ℝ)) = ((S.card * (S.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast sum_diff_rep_eq hS
  have h1 : (∑ d ∈ Finset.Icc 1 M, (f d : ℝ) * (1 : ℝ)) =
      ((S.card * (S.card - 1) : ℕ) : ℝ) / 2 := by
    have : ∑ d ∈ Finset.Icc 1 M, (f d : ℝ) * (1 : ℝ) = ∑ d ∈ Finset.Icc 1 M, (f d : ℝ) := by simp
    linarith
  have h2 : (∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) ^ 2) = (M : ℝ) := by simp
  rw [h1, h2] at hcs
  have hreal : (((S.card * (S.card - 1) : ℕ) : ℝ)) ^ 2 ≤
      4 * (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, (f d : ℝ) ^ 2 := by
    nlinarith
  exact_mod_cast hreal

/-- Main reduction: popular-difference & dyadic bucketing (`H1`) and dyadic-scale additive-energy
stretched-exponential bounds (`H2`) imply `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hdyad⟩ := h2 k hk
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c' : ℝ := c / (2 * Real.log 2) ^ ε
  have hc' : 0 < c' := div_pos hc (Real.rpow_pos_of_pos (by positivity) ε)
  let C' : ℝ := max (2 * C) (2 * Real.exp (c' * (2 * Real.log 2) ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', c', ε, hC', hc', hε, fun N hN => ?_⟩
  let m : ℕ := Nat.log 2 N
  have hm1 : 1 ≤ m := by
    have hlog2 : Nat.log 2 2 = 1 := by decide
    have : Nat.log 2 2 ≤ Nat.log 2 N := Nat.log_mono_right hN
    dsimp only [m]
    omega
  have h2m_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hr_le : r k N ≤ 2 * r k (2 ^ m) := by
    have h1' : r k N ≤ r k (2 ^ (m + 1)) := r_mono (le_of_lt hN_lt)
    have h2' : r k (2 ^ (m + 1)) ≤ r k (2 ^ m) + r k (2 ^ m) := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      rw [this]
      exact r_subadd k (2 ^ m) (2 ^ m)
    omega
  obtain ⟨S, hS, hfree, hScard⟩ := exists_extremizer k (2 ^ m)
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  -- Compare `c' * (log N)^ε ≤ c * m^ε`
  have hlogN_le : Real.log (N : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
    have hN_le_R : (N : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast le_of_lt hN_lt
    have h1' : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (m + 1)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hN_le_R
    rw [Real.log_pow] at h1'
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    push_cast at h1'
    nlinarith
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hexp_le : c' * Real.log (N : ℝ) ^ ε ≤ c * (m : ℝ) ^ ε := by
    have hrpow : Real.log (N : ℝ) ^ ε ≤ ((2 * Real.log 2) * (m : ℝ)) ^ ε :=
      Real.rpow_le_rpow hlogN_nonneg hlogN_le (le_of_lt hε)
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg m)] at hrpow
    have hmul : c' * Real.log (N : ℝ) ^ ε ≤ c' * ((2 * Real.log 2) ^ ε * (m : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left hrpow (le_of_lt hc')
    have hcancel : c' * ((2 * Real.log 2) ^ ε * (m : ℝ) ^ ε) = c * (m : ℝ) ^ ε := by
      dsimp only [c']
      have hne : (2 * Real.log 2) ^ ε ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) ε)
      field_simp [hne]
    linarith
  have hexp_mono : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (N : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by linarith)
  by_cases hS2 : 2 ≤ S.card
  · have hlog2m : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by norm_num) m
    obtain ⟨hpop, hbuck⟩ := h1 (2 ^ m) S h2m_pos hS hS2
    rw [hlog2m] at hbuck
    have hSbound : (S.card : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) :=
      hdyad m S hm1 hS hfree hS2 (diff_energy_lower_bound hS) hpop hbuck
    have hrR : (r k N : ℝ) ≤ 2 * (S.card : ℝ) := by
      rw [hScard]; exact_mod_cast hr_le
    have h2m_leR : (2 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast h2m_le
    have hC_le : 2 * C ≤ C' := le_max_left _ _
    calc
      (r k N : ℝ) ≤ 2 * (S.card : ℝ) := hrR
      _ ≤ 2 * (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) := by linarith
      _ = (2 * C) * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by ring
      _ ≤ C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by
            have h1' : (2 * C) * (2 : ℝ) ^ m ≤ C' * (N : ℝ) :=
              mul_le_mul hC_le h2m_leR (by positivity) (le_of_lt hC')
            exact mul_le_mul h1' hexp_mono (Real.exp_pos _).le (by positivity)
  · -- Small case `S.card ≤ 1` -> `r k N ≤ 2`: handle via `exp` or bound directly
    have hr_le2 : (r k N : ℝ) ≤ 2 := by
      have : r k N ≤ 2 := by omega
      exact_mod_cast this
    have hN_ge_exp : (2 : ℝ) ≤ C' * (N : ℝ) * Real.exp (-c' * Real.log (N : ℝ) ^ ε) := by
      -- Wait: if `N` is huge and `ε > 1`, `N * exp(-c' (log N)^ε)` goes to 0!
      -- So `r k N ≤ 2` is NOT always `≤ C' * N * exp(-c' * (log N)^ε)` unless `S.card ≥ 2`!
      -- Wait: for `k ≥ 4` and `N ≥ 2`, `{1, 2} ⊆ Icc 1 N` IS ALWAYS `k`-AP-free, so `r k (2^m) ≥ 2`!
      exfalso
      have h12_sub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (2 ^ m) := by
        have h2le : 2 ≤ 2 ^ m := by
          have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
          simpa using this
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h12_free : (({1, 2} : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
        intro T hT ⟨a, d, hcard, _⟩
        have hle : T.encard ≤ (({1, 2} : Finset ℕ) : Set ℕ).encard := Set.encard_le_encard hT
        have h2card : (({1, 2} : Finset ℕ) : Set ℕ).encard = (2 : ℕ∞) := by
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_pair (by decide)]
          rfl
        have hTe : T.encard = (k : ℕ∞) := hcard
        rw [hTe, h2card] at hle
        have h4le : (4 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
        have h42 : (4 : ℕ∞) ≤ (2 : ℕ∞) := h4le.trans hle
        norm_num at h42
      have hge2 : 2 ≤ r k (2 ^ m) := by
        have hcard12 : ({1, 2} : Finset ℕ).card = 2 := Finset.card_pair (by decide)
        exact hcard12 ▸ card_le_r h12_sub h12_free
      omega
    exact hr_le2.trans hN_ge_exp

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6
