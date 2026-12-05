import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R2.H1.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R2.H1
-- Credit: @pmcao

/-!
# Reflected-Translate Behrend Threshold, Additive Energy, and Lattice Shell Reduction

We reduce the moderate-doubling (`N * |A| < |A + A|^2 ≤ |A|^3`) piece-extraction step
`OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H1` by:

1. Unconditionally resolving the sub-Behrend density regime `N * |A| ≤ (r 3 N)^2` inside `main`
   with constant `K = 4`, `q = 1`, and `E = ∅`, via pigeonhole over reflected translates
   `B_s = {a ∈ A | a ≤ s ∧ s - a ∈ D}` (`s ∈ [2, 2N]`) of an extremal 3-AP-free set `D ⊆ [1, N]`.
2. Isolating `H2`: the Cauchy-Schwarz additive quadruple energy bound `|A|^5 ≤ E_4(A)^2`
   implied by moderate doubling `|A + A|^2 ≤ |A|^3`.
3. Converting an injective Freiman lattice model `(B, d, φ, E)` in the remaining super-Behrend
   high-energy regime `(r 3 N)^2 < N * |A|` (`H1`) into an explicit palette coloring via
   Euclidean squared-norm shell certificates (`Event142.shell_certificate_palette`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1

open Finset Erdos142

/-- Super-Behrend (`(r 3 N)^2 < N * |A|`), high-additive-energy (`|A|^5 ≤ E_4(A)^2`) injective
lattice-model extraction in the moderate-doubling regime. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N < A.card ^ 2 →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ A.card ^ 3 →
    (Erdos142.r 3 N) ^ 2 < N * A.card →
    A.card ^ 5 ≤
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card) ≤
        K * N * B.card ^ 3

/-- Cauchy-Schwarz additive quadruple energy lower bound under moderate sumset `|A + A|^2 ≤ |A|^3`. -/
def H2 : Prop :=
  ∀ A : Finset ℕ,
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ A.card ^ 3 →
    A.card ^ 5 ≤
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2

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

private lemma no_ap3_of_free {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 3)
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

private lemma reflected_translate_chart {N : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (hAne : A.Nonempty)
    (hbeh : N * A.card ≤ (Erdos142.r 3 N) ^ 2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ 4 * N * B.card ^ 3 := by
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
      obtain ⟨haA, hdD⟩ := Finset.mem_product.mp hpAD
      refine Finset.mem_filter.mpr ⟨haA, by omega, ?_⟩
      have heq : s - p.1 = p.2 := by omega
      rwa [heq]
    · intro a _; rfl
    · intro p hp
      have hps : p.1 + p.2 = s := (Finset.mem_filter.mp hp).2
      ext <;> simp <;> omega
  have hIne : (Finset.Icc 2 (2 * N)).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨s, hsI, hsmax⟩ := Finset.exists_max_image (Finset.Icc 2 (2 * N)) (fun t => (B t).card) hIne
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
  have hBs_free : ∀ a t : ℕ, 0 < t → a ∈ B s → a + t ∈ B s → a + 2 * t ∈ B s → False := by
    intro a t ht h0 h1 h2
    obtain ⟨_, _, hd0⟩ := Finset.mem_filter.mp h0
    obtain ⟨_, _, hd1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hle2, hd2⟩ := Finset.mem_filter.mp h2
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
  refine ⟨B s, Finset.filter_subset _ _, Finset.card_pos.mp hBs_pos, 1, fun _ => 0, ∅, ?_, ?_⟩
  · intro a t ht h0 h1 h2 _ _
    exact (hBs_free a t ht h0 h1 h2).elim
  · simp only [one_pow, mul_one, card_empty, add_zero]
    calc A.card ^ 3 * (B s).card
        ≤ (4 * N * (B s).card ^ 2) * (B s).card := Nat.mul_le_mul_right _ hcube_le
      _ = 4 * N * (B s).card ^ 3 := by ring

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2.H1 := by
  rintro ⟨K₁, h1⟩ h2
  refine ⟨max 4 K₁, fun N A hN hA hfree hflat hT hAsq hsum hmod => ?_⟩
  by_cases hbeh : N * A.card ≤ (Erdos142.r 3 N) ^ 2
  · have hAne : A.Nonempty := by
      have hpos : 0 < A.card ^ 2 := lt_trans hN hAsq
      exact Finset.card_pos.mp (Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos)
    obtain ⟨B, hBA, hBne, q, c, E, hcov, hcost⟩ := reflected_translate_chart hN hA hAne hbeh
    refine ⟨B, hBA, hBne, q, c, E, hcov, hcost.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left 4 K₁))
  · have hbeh' : (Erdos142.r 3 N) ^ 2 < N * A.card := lt_of_not_ge hbeh
    have henergy := h2 A hmod
    obtain ⟨B, hBA, hBne, d, φ, E, hinj, hbad, hcost⟩ :=
      h1 N A hN hA hfree hflat hT hAsq hsum hmod hbeh' henergy
    obtain ⟨c, hc⟩ := Event142.shell_certificate_palette B hBne E φ hinj hbad
    refine ⟨B, hBA, hBne, (B.image (fun x => ∑ i, (φ x i) ^ 2)).card, c, E, ?_, ?_⟩
    · intro a t ht h0 h1 h2 e0 e1
      exact hc a t ht h0 h1 h2 e0 (e0.trans e1)
    · exact hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right 4 K₁)))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2_H1_R1
