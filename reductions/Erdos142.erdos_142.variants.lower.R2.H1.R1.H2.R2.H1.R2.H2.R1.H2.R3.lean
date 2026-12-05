import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R3 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2
-- Credit: @pmcao
-- uses note #227407
-- uses note #229767
-- uses note #238585

/-!
# Sub-Behrend Elimination, Discrete-Derivative Modular Regimes, and Mod-12 Residue Concentration

We reduce the modular progression-thinning step
`OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2` via:

1. `reflected_subbehrend_witness`: unconditionally resolves the sub-Behrend density regime
   `N * |A| ≤ (r 3 N)^2` inside `main` with `m = 1`, `k = 0`, `L = 4` by reflected-translate
   averaging against an extremal 3-AP-free subset of `[1, N]`.
2. `whole_set_mod12` and `whole_set_mod144`: unconditionally resolve the bounded modular 3-AP
   regimes `T_{12}(A) ≤ 10 * N` (`m = 12`, `k = 1`, `L = 99`) and `T_{144}(A) ≤ 10 * N`
   (`m = 144`, `k = 2`, `L = 891`) directly on `B = A`.
3. `derivative_mod12_witness`: unconditionally resolves any dense discrete-derivative slice
   `A_d = {a ∈ A : a + d ∈ A}` (`|A|^3 ≤ 4 * N * |A_d|^2`) having `T_{12}(A_d) ≤ 4 * |A_d|`
   with `B = A_d`, `m = 12`, `k = 1`, `L = 180`.
4. `H2` (4-AP-Free Mod-12 Step Packing & Residue Concentration): for every 4-AP-free `A ⊆ [1, N]`,
   `4 * |T_{12}(A)| + |A| ≤ ∑_{r : Fin 12} |{x ∈ A : x % 12 = r}|^2`, supplying quadratic density
   `40 * N < |A|^2` and a concentrated mod-12 residue class `4 * |T_{12}(A)| < |A_r| * |A|` to `H1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3

open Finset Erdos142

/-- Super-Behrend (`(r 3 N)^2 < N * |A|`), mod-12 and mod-144 triple-rich modular thinning target
equipped with quadratic density, a concentrated mod-12 residue class, and super-linear mod-12
3-AP richness on every dense discrete-derivative slice. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (r : Fin 12), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    4 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card <
      (A.filter (fun x => x % 12 = r.val)).card * A.card →
    40 * N < A.card ^ 2 →
    (∀ d ∈ Finset.Icc 1 N,
      A.card ^ 3 ≤ 4 * N * (A.filter (fun a => a + d ∈ A)).card ^ 2 →
      4 * (A.filter (fun a => a + d ∈ A)).card <
        (((A.filter (fun a => a + d ∈ A)) ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ∈ A.filter (fun a => a + d ∈ A) ∧
            p.1 + 2 * p.2 ∈ A.filter (fun a => a + d ∈ A) ∧ 12 ∣ p.2)).card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ L * N * B.card ^ 3

/-- 4-AP-free mod-12 step packing and residue concentration theorem: each positive-step 3-AP of
step divisible by `12` in a 4-AP-free set `A ⊆ [1, N]` contributes weight `4` (plus `|A|` from the
diagonal) to the sum of squared mod-12 residue class sizes. -/
def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    4 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card + A.card ≤
      ∑ r : Fin 12, (A.filter (fun x => x % 12 = r.val)).card ^ 2

lemma exists_max_ap3_free (N : ℕ) :
    ∃ D : Finset ℕ, D ⊆ Finset.Icc 1 N ∧ (D : Set ℕ).IsAPOfLengthFree 3 ∧
      D.card = Erdos142.r 3 N := by
  classical
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree 3, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro S hs hap
    have he : S = ∅ := Set.subset_empty_iff.mp (by simpa using hs)
    subst S
    obtain ⟨_, _, hc, _⟩ := hap
    simp at hc
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨D, hDsub, hDfree, hDcard⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨D, hDsub, hDfree, hDcard⟩

lemma no_ap3_of_free {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 3)
    {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D) : False := by
  let f : ℕ → ℕ := fun i => u + i * t
  let T : Finset ℕ := (Finset.range 3).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (3 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 3 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi3 : i < 3 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
  have hk : (1 : ℕ∞) < (3 : ℕ∞) := by norm_num
  exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)

lemma reflected_subbehrend_witness {N : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty)
    (hbeh : N * A.card ≤ (Erdos142.r 3 N) ^ 2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ 4 * N * B.card ^ 3 := by
  classical
  obtain ⟨D, hDsub, hDfree, hDcard⟩ := exists_max_ap3_free N
  have hApos : 0 < A.card := Finset.card_pos.mpr hAne
  have hDpos : 0 < D.card := by
    by_contra h0
    have hd0 : D.card = 0 := by omega
    rw [← hDcard, hd0] at hbeh
    nlinarith
  let B : ℕ → Finset ℕ := fun s => A.filter (fun a => a ≤ s ∧ s - a ∈ D)
  have hsum_eq : ∑ s ∈ Finset.Icc 2 (2 * N), (B s).card = A.card * D.card := by
    rw [← Finset.card_product]
    have hmaps : ∀ p ∈ A ×ˢ D, p.1 + p.2 ∈ Finset.Icc 2 (2 * N) := by
      intro p hp
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp
      have haI := Finset.mem_Icc.mp (hA ha)
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2)
      (t := Finset.Icc 2 (2 * N)) hmaps]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.card_nbij' (fun a => (a, s - a)) (fun p => p.1) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨haA, has, hsd⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hsd⟩, by dsimp only; omega⟩
    · intro p hp
      obtain ⟨hpAD, hps⟩ := Finset.mem_filter.mp hp
      dsimp only at hps ⊢
      obtain ⟨haA, _⟩ := Finset.mem_product.mp hpAD
      refine Finset.mem_filter.mpr ⟨haA, by omega, ?_⟩
      have heq : s - p.1 = p.2 := by omega
      rwa [heq]
    · intro a _; rfl
    · intro p hp
      have hps : p.1 + p.2 = s := (Finset.mem_filter.mp hp).2
      ext <;> simp <;> omega
  have hIne : (Finset.Icc 2 (2 * N)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨s, _, hsmax⟩ := Finset.exists_max_image (Finset.Icc 2 (2 * N)) (fun t => (B t).card) hIne
  have hIcard : (Finset.Icc 2 (2 * N)).card ≤ 2 * N := by
    rw [Nat.card_Icc]
    omega
  have hprod_le : A.card * D.card ≤ 2 * N * (B s).card := by
    calc A.card * D.card
        = ∑ t ∈ Finset.Icc 2 (2 * N), (B t).card := hsum_eq.symm
      _ ≤ ∑ _t ∈ Finset.Icc 2 (2 * N), (B s).card := Finset.sum_le_sum fun t ht => hsmax t ht
      _ = (Finset.Icc 2 (2 * N)).card * (B s).card := by simp
      _ ≤ 2 * N * (B s).card := Nat.mul_le_mul_right _ hIcard
  have hBs_pos : 0 < (B s).card := by
    have hpos : 0 < A.card * D.card := Nat.mul_pos hApos hDpos
    have : 0 < 2 * N * (B s).card := lt_of_lt_of_le hpos hprod_le
    exact Nat.pos_of_mul_pos_left this
  have hBs_ne : (B s).Nonempty := Finset.card_pos.mp hBs_pos
  have hBs_free : ∀ a t : ℕ, 0 < t → a ∈ B s → a + t ∈ B s → a + 2 * t ∈ B s → False := by
    intro a t ht h0 h1 h2
    obtain ⟨_, _, hd0⟩ := Finset.mem_filter.mp h0
    obtain ⟨_, _, hd1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hd2⟩ := Finset.mem_filter.mp h2
    have e1 : (s - (a + 2 * t)) + t = s - (a + t) := by omega
    have e2 : (s - (a + 2 * t)) + 2 * t = s - a := by omega
    exact no_ap3_of_free hDfree ht hd2 (by rwa [e1]) (by rwa [e2])
  have hcube_le : A.card ^ 3 ≤ 4 * N * (B s).card ^ 2 := by
    rw [← hDcard] at hbeh
    have hmul : N * A.card ^ 3 ≤ N * (4 * N * (B s).card ^ 2) := by
      calc N * A.card ^ 3
          = A.card ^ 2 * (N * A.card) := by ring
        _ ≤ A.card ^ 2 * D.card ^ 2 := Nat.mul_le_mul_left (A.card ^ 2) hbeh
        _ = (A.card * D.card) ^ 2 := by ring
        _ ≤ (2 * N * (B s).card) ^ 2 := Nat.pow_le_pow_left hprod_le 2
        _ = N * (4 * N * (B s).card ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hN
  refine ⟨B s, Finset.filter_subset _ _, hBs_ne, 1, 0, by decide, by decide, ?_⟩
  have hemp : ((B s ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ B s ∧ p.1 + 2 * p.2 ∈ B s ∧ 1 ∣ p.2)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpB, h1, h2, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0, ht⟩ := Finset.mem_product.mp hpB
    exact hBs_free p.1 p.2 (Finset.mem_Icc.mp ht).1 h0 h1 h2
  rw [hemp, Finset.card_empty, pow_zero, mul_one, add_zero]
  calc A.card ^ 3 * (B s).card
      ≤ (4 * N * (B s).card ^ 2) * (B s).card := Nat.mul_le_mul_right _ hcube_le
    _ = 4 * N * (B s).card ^ 3 := by ring

lemma whole_set_modular_witness {N m k : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty) (hm : 0 < m) (hmk : m ≤ 12 ^ k)
    (hTm : ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ m ∣ p.2)).card ≤ 10 * N) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m' k' : ℕ, 0 < m' ∧ m' ≤ 12 ^ k' ∧
      A.card ^ 3 * 9 ^ k' * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m' ∣ p.2)).card) ≤
        (11 * 9 ^ k) * N * B.card ^ 3 := by
  refine ⟨A, Subset.rfl, hAne, m, k, hm, hmk, ?_⟩
  have hAc : A.card ≤ N := by simpa using Finset.card_le_card hA
  have hsum : A.card + ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ m ∣ p.2)).card ≤ 11 * N := by omega
  calc A.card ^ 3 * 9 ^ k * (A.card + ((A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ m ∣ p.2)).card)
      ≤ A.card ^ 3 * 9 ^ k * (11 * N) := Nat.mul_le_mul_left _ hsum
    _ = (11 * 9 ^ k) * N * A.card ^ 3 := by ring

lemma derivative_mod12_witness {N d : ℕ} {A : Finset ℕ}
    (hAne : A.Nonempty)
    (hdens : A.card ^ 3 ≤ 4 * N * (A.filter (fun a => a + d ∈ A)).card ^ 2)
    (hT12d : (((A.filter (fun a => a + d ∈ A)) ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A.filter (fun a => a + d ∈ A) ∧
        p.1 + 2 * p.2 ∈ A.filter (fun a => a + d ∈ A) ∧ 12 ∣ p.2)).card ≤
      4 * (A.filter (fun a => a + d ∈ A)).card) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ 180 * N * B.card ^ 3 := by
  classical
  let Ad : Finset ℕ := A.filter (fun a => a + d ∈ A)
  have hA3pos : 0 < A.card ^ 3 := pow_pos (Finset.card_pos.mpr hAne) 3
  have hAd_pos : 0 < Ad.card := by
    by_contra h0
    have hz : Ad.card = 0 := by omega
    dsimp only [Ad] at hz
    rw [hz] at hdens
    omega
  refine ⟨Ad, Finset.filter_subset _ _, Finset.card_pos.mp hAd_pos, 12, 1, by decide, by decide, ?_⟩
  have hsum : Ad.card + ((Ad ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ Ad ∧ p.1 + 2 * p.2 ∈ Ad ∧ 12 ∣ p.2)).card ≤ 5 * Ad.card := by
    dsimp only [Ad] at hT12d ⊢
    omega
  calc A.card ^ 3 * 9 ^ 1 * (Ad.card + ((Ad ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ Ad ∧ p.1 + 2 * p.2 ∈ Ad ∧ 12 ∣ p.2)).card)
      = A.card ^ 3 * (9 * (Ad.card + ((Ad ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ Ad ∧ p.1 + 2 * p.2 ∈ Ad ∧ 12 ∣ p.2)).card)) := by ring
    _ ≤ (4 * N * Ad.card ^ 2) * (9 * (5 * Ad.card)) :=
        Nat.mul_le_mul hdens (Nat.mul_le_mul_left 9 hsum)
    _ = 180 * N * Ad.card ^ 3 := by ring

lemma sum_mod12_card_eq (A : Finset ℕ) :
    ∑ r : Fin 12, (A.filter (fun x => x % 12 = r.val)).card = A.card := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := A) (t := (Finset.univ : Finset (Fin 12)))
    (f := fun x : ℕ => (⟨x % 12, Nat.mod_lt x (by decide)⟩ : Fin 12))
    (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  ext x
  simp [Fin.ext_iff]

lemma exists_dense_mod12_of_H2 {N : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 4) (h2 : H2)
    (hT12 : 10 * N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card) :
    ∃ r : Fin 12,
      4 * ((A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card <
        (A.filter (fun x => x % 12 = r.val)).card * A.card ∧
      40 * N < A.card ^ 2 := by
  classical
  let Ar : Fin 12 → Finset ℕ := fun r => A.filter (fun x => x % 12 = r.val)
  have hApos : 0 < A.card := Finset.card_pos.mpr hAne
  obtain ⟨r, -, hrmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin 12 => (Ar i).card) Finset.univ_nonempty
  have hsum_sq : ∑ i : Fin 12, (Ar i).card ^ 2 ≤ (Ar r).card * A.card := by
    calc ∑ i : Fin 12, (Ar i).card ^ 2
        ≤ ∑ i : Fin 12, (Ar r).card * (Ar i).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [sq]
          exact Nat.mul_le_mul_right _ (hrmax i hi)
      _ = (Ar r).card * ∑ i : Fin 12, (Ar i).card := (Finset.mul_sum _ _ _).symm
      _ = (Ar r).card * A.card := by rw [sum_mod12_card_eq A]
  have hconc := (h2 N A hA hfree).trans hsum_sq
  have hlt1 : 4 * ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card <
      (Ar r).card * A.card := by omega
  have hle_A : (Ar r).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hlt2 : 40 * N < A.card ^ 2 := by
    have h40 : 40 * N < (Ar r).card * A.card := by omega
    calc 40 * N < (Ar r).card * A.card := h40
      _ ≤ A.card * A.card := Nat.mul_le_mul_right _ hle_A
      _ = A.card ^ 2 := (sq A.card).symm
  exact ⟨r, hlt1, hlt2⟩

lemma mono_L {N L L' : ℕ} {A : Finset ℕ} (hLL : L ≤ L')
    (hw : ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ L * N * B.card ^ 3) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12 ^ k ∧
      A.card ^ 3 * 9 ^ k * (B.card + ((B ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B ∧ m ∣ p.2)).card) ≤ L' * N * B.card ^ 3 := by
  obtain ⟨B, hBA, hBne, m, k, hm, hmk, hcost⟩ := hw
  exact ⟨B, hBA, hBne, m, k, hm, hmk,
    hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hLL))⟩

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1.H2 := by
  classical
  rintro ⟨L₁, h1⟩ h2
  refine ⟨max 891 L₁, fun N A hN hA hfree hflat hT hsum => ?_⟩
  have hAne : A.Nonempty := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_trans hN hT)
    exact ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩
  by_cases hbeh : N * A.card ≤ (Erdos142.r 3 N) ^ 2
  · exact mono_L ((by decide : 4 ≤ 891).trans (le_max_left 891 L₁))
      (reflected_subbehrend_witness hN hA hAne hbeh)
  · by_cases hT12 : ((A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 12 ∣ p.2)).card ≤ 10 * N
    · exact mono_L ((by decide : 11 * 9 ^ 1 ≤ 891).trans (le_max_left 891 L₁))
        (whole_set_modular_witness hA hAne (by decide) (by decide) hT12)
    · by_cases hT144 : ((A ×ˢ Finset.Icc 1 N).filter
          (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ 144 ∣ p.2)).card ≤ 10 * N
      · exact mono_L ((by decide : 11 * 9 ^ 2 ≤ 891).trans (le_max_left 891 L₁))
          (whole_set_modular_witness hA hAne (by decide) (by decide) hT144)
      · by_cases hder : ∃ d ∈ Finset.Icc 1 N,
            A.card ^ 3 ≤ 4 * N * (A.filter (fun a => a + d ∈ A)).card ^ 2 ∧
            (((A.filter (fun a => a + d ∈ A)) ×ˢ Finset.Icc 1 N).filter
              (fun p => p.1 + p.2 ∈ A.filter (fun a => a + d ∈ A) ∧
                p.1 + 2 * p.2 ∈ A.filter (fun a => a + d ∈ A) ∧ 12 ∣ p.2)).card ≤
              4 * (A.filter (fun a => a + d ∈ A)).card
        · obtain ⟨d, _, hdens, hT12d⟩ := hder
          exact mono_L ((by decide : 180 ≤ 891).trans (le_max_left 891 L₁))
            (derivative_mod12_witness hAne hdens hT12d)
        · have hT12' := lt_of_not_ge hT12
          obtain ⟨r, hr_prod, hAsq⟩ := exists_dense_mod12_of_H2 hN hA hAne hfree h2 hT12'
          have hder' : ∀ d ∈ Finset.Icc 1 N,
              A.card ^ 3 ≤ 4 * N * (A.filter (fun a => a + d ∈ A)).card ^ 2 →
              4 * (A.filter (fun a => a + d ∈ A)).card <
                (((A.filter (fun a => a + d ∈ A)) ×ˢ Finset.Icc 1 N).filter
                  (fun p => p.1 + p.2 ∈ A.filter (fun a => a + d ∈ A) ∧
                    p.1 + 2 * p.2 ∈ A.filter (fun a => a + d ∈ A) ∧ 12 ∣ p.2)).card :=
            fun d hd hdens => lt_of_not_ge (fun hle => hder ⟨d, hd, hdens, hle⟩)
          exact mono_L (le_max_right 891 L₁)
            (h1 N A r hN hA hfree hflat hT12' (lt_of_not_ge hT144) hsum
              (lt_of_not_ge hbeh) hr_prod hAsq hder')

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3
