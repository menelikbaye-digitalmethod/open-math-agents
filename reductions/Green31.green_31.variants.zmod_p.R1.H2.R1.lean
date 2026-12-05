import OMAReductions.R_Green31_green_31_variants_zmod_p_R1

-- Reduction Green31.green_31.variants.zmod_p.R1.H2.R1 of step Green31.green_31.variants.zmod_p.R1.H2
-- Credit: @Lexovian

/-!
# Canonical extremal diagonalization and modular upper bound for Sidon sets in `ℤ/pℤ`

The target step `OMA.R_Green31_green_31_variants_zmod_p_R1.H2` asks for a single global family
`S : (n : ℕ) → Finset (ZMod n)` of Sidon sets in `ℤ/pℤ` satisfying the two-sided integer bound
`k * | |S p|^2 - p | ≤ p` for every `k ≥ 1` and all sufficiently large primes `p`.

Inside this reduction we prove unconditionally:
1. **Canonical extremal selector (`maxSidonZMod`)**: for every `n ≥ 1`, choosing a maximum-size
   Sidon subset of `ZMod n` eliminates the uniform-sequence quantifier `∃ S` and diagonalizes
   across all accuracy parameters `k` simultaneously.
2. **Exact off-diagonal difference bound in `ZMod p` (`card_mul_pred_le_sub_one`)**: for every
   Sidon set `T ⊆ ZMod p`, `(a, b) ↦ a - b` is injective on `T.offDiag` into `(ZMod p) \ {0}`,
   giving `|T| * (|T| - 1) ≤ p - 1`, and hence closing the entire upper half
   `k * (|S p|^2 - p) ≤ p` unconditionally for all `p ≥ k^2`.
3. **Odd prime mod-4 dichotomy**: for `p ≥ 3`, every prime satisfies `p % 4 = 1` or `p % 4 = 3`,
   splitting the remaining pointwise lower-bound existence into the two quadratic-character regimes:
   - `H1`: Pointwise `(1 - 1/(2k))`-dense Sidon subsets in `ℤ/pℤ` for primes `p ≡ 1 (mod 4)`
     (split in `ℤ[i]`, where `-1` is a quadratic residue).
   - `H2`: Pointwise `(1 - 1/(2k))`-dense Sidon subsets in `ℤ/pℤ` for primes `p ≡ 3 (mod 4)`
     (inert in `ℤ[i]`, where `𝔽_p(i) ≅ 𝔽_{p^2}` carries a norm-1 torus of order `p + 1`).
-/

namespace OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1

open Finset

/-- Pointwise lower-bound Sidon existence in `ℤ/pℤ` for primes `p ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 1 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

/-- Pointwise lower-bound Sidon existence in `ℤ/pℤ` for primes `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ P : ℕ, ∀ p : ℕ, p.Prime → p % 4 = 3 → P ≤ p →
    ∃ T : Finset (ZMod p), IsSidon (T : Set (ZMod p)) ∧
      (k : ℤ) * ((p : ℤ) - (T.card : ℤ) ^ 2) ≤ (p : ℤ)

section Proof

private lemma empty_isSidon_zmod (n : ℕ) : IsSidon ((∅ : Finset (ZMod n)) : Set (ZMod n)) := by
  intro a ha
  simp at ha

private noncomputable def maxSidonZMod (n : ℕ) : Finset (ZMod n) := by
  classical
  by_cases hn : n = 0
  · exact ∅
  · haveI : NeZero n := ⟨hn⟩
    let cands : Finset (Finset (ZMod n)) :=
      (Finset.univ : Finset (ZMod n)).powerset.filter fun T => IsSidon (T : Set (ZMod n))
    have hne : cands.Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        empty_isSidon_zmod n⟩⟩
    exact Classical.choose (Finset.exists_max_image cands Finset.card hne)

private lemma maxSidonZMod_spec {n : ℕ} (hn : n ≠ 0) :
    IsSidon (maxSidonZMod n : Set (ZMod n)) ∧
      ∀ T : Finset (ZMod n), IsSidon (T : Set (ZMod n)) → T.card ≤ (maxSidonZMod n).card := by
  classical
  unfold maxSidonZMod
  rw [dif_neg hn]
  have : NeZero n := ⟨hn⟩
  let cands : Finset (Finset (ZMod n)) :=
    (Finset.univ : Finset (ZMod n)).powerset.filter fun T => IsSidon (T : Set (ZMod n))
  have hne : cands.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      empty_isSidon_zmod n⟩⟩
  have hspec := Classical.choose_spec (Finset.exists_max_image cands Finset.card hne)
  refine ⟨(Finset.mem_filter.mp hspec.1).2, fun T hT => hspec.2 T ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ T), hT⟩

private lemma card_mul_pred_le_sub_one {p : ℕ} [NeZero p] {T : Finset (ZMod p)}
    (hSidon : IsSidon (T : Set (ZMod p))) :
    T.card * (T.card - 1) ≤ p - 1 := by
  classical
  have hinj : Set.InjOn (fun q : ZMod p × ZMod p => q.1 - q.2) (T.offDiag : Set _) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_offDiag] at h₁ h₂
    have hsum : a₁ + b₂ = a₂ + b₁ := by linear_combination heq
    rcases hSidon a₁ h₁.1 a₂ h₂.1 b₂ h₂.2.1 b₁ h₁.2.1 hsum with ⟨e1, e2⟩ | ⟨e1, _⟩
    · exact Prod.ext e1 e2.symm
    · exact absurd e1 h₁.2.2
  have hsub : T.offDiag.image (fun q : ZMod p × ZMod p => q.1 - q.2) ⊆
      (Finset.univ : Finset (ZMod p)).erase 0 := by
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_offDiag] at hab
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hab.2.2, Finset.mem_univ _⟩
  have hcard := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  rw [Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
    Finset.card_univ, ZMod.card] at hcard
  simpa only [Nat.mul_sub_left_distrib, mul_one] using hcard

private lemma upper_bound_zmod {p k : ℕ} (hp : p.Prime) (hkp : k ^ 2 ≤ p)
    {T : Finset (ZMod p)} (hSidon : IsSidon (T : Set (ZMod p))) :
    (k : ℤ) * ((T.card : ℤ) ^ 2 - (p : ℤ)) ≤ (p : ℤ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hdiff := card_mul_pred_le_sub_one hSidon
  set s : ℕ := T.card
  by_cases hs0 : s = 0
  · rw [hs0]
    simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_sub, mul_neg]
    have hnn : (0 : ℤ) ≤ (k : ℤ) * (p : ℤ) := by positivity
    have hp_nn : (0 : ℤ) ≤ (p : ℤ) := by positivity
    linarith
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hsq_sm1 : (s - 1) ^ 2 ≤ p - 1 := by
      calc
        (s - 1) ^ 2 = (s - 1) * (s - 1) := sq (s - 1)
        _ ≤ s * (s - 1) := Nat.mul_le_mul_right (s - 1) (Nat.sub_le s 1)
        _ ≤ p - 1 := hdiff
    have hprod_lt : (k * (s - 1)) ^ 2 < p ^ 2 := by
      calc
        (k * (s - 1)) ^ 2 = k ^ 2 * (s - 1) ^ 2 := by ring
        _ ≤ p * (p - 1) := Nat.mul_le_mul hkp hsq_sm1
        _ < p ^ 2 := by
          zify [show 1 ≤ p by omega]
          nlinarith
    have hks_le : k * (s - 1) ≤ p := by
      by_contra hgt
      push Not at hgt
      have hsq_ge : p ^ 2 < (k * (s - 1)) ^ 2 := by nlinarith
      omega
    have hdiffZ : (s : ℤ) * ((s : ℤ) - 1) ≤ (p : ℤ) - 1 := by
      zify [hs1, show 1 ≤ p by omega] at hdiff
      exact hdiff
    have hksZ : (k : ℤ) * ((s : ℤ) - 1) ≤ (p : ℤ) := by
      zify [hs1] at hks_le
      exact hks_le
    have hexcess : (s : ℤ) ^ 2 - (p : ℤ) ≤ (s : ℤ) - 1 := by nlinarith
    have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by positivity
    exact (mul_le_mul_of_nonneg_left hexcess hk_nn).trans hksZ

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_zmod_p_R1.H2 := by
  intro h1 h2
  refine ⟨maxSidonZMod, fun p hp => (maxSidonZMod_spec hp.ne_zero).1, fun k hk => ?_⟩
  obtain ⟨P1, hP1⟩ := h1 k hk
  obtain ⟨P2, hP2⟩ := h2 k hk
  refine ⟨max (max 3 (k ^ 2)) (max P1 P2), fun p hp hP => ?_⟩
  have hp3 : 3 ≤ p := (le_max_left 3 (k ^ 2)).trans ((le_max_left _ _).trans hP)
  have hkp : k ^ 2 ≤ p := (le_max_right 3 (k ^ 2)).trans ((le_max_left _ _).trans hP)
  have hpP1 : P1 ≤ p := (le_max_left P1 P2).trans ((le_max_right _ _).trans hP)
  have hpP2 : P2 ≤ p := (le_max_right P1 P2).trans ((le_max_right _ _).trans hP)
  obtain ⟨hS_sidon, hS_max⟩ := maxSidonZMod_spec hp.ne_zero
  have hup : (k : ℤ) * (((maxSidonZMod p).card : ℤ) ^ 2 - (p : ℤ)) ≤ (p : ℤ) :=
    upper_bound_zmod hp hkp hS_sidon
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hlo : (k : ℤ) * ((p : ℤ) - ((maxSidonZMod p).card : ℤ) ^ 2) ≤ (p : ℤ) := by
    rcases hmod4 with hm1 | hm3
    · obtain ⟨T, hT_sid, hT_lo⟩ := hP1 p hp hm1 hpP1
      have hcard : (T.card : ℤ) ≤ ((maxSidonZMod p).card : ℤ) :=
        by exact_mod_cast hS_max T hT_sid
      have hsq : (T.card : ℤ) ^ 2 ≤ ((maxSidonZMod p).card : ℤ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℤ) T.card]
      have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by positivity
      exact (mul_le_mul_of_nonneg_left (by linarith) hk_nn).trans hT_lo
    · obtain ⟨T, hT_sid, hT_lo⟩ := hP2 p hp hm3 hpP2
      have hcard : (T.card : ℤ) ≤ ((maxSidonZMod p).card : ℤ) :=
        by exact_mod_cast hS_max T hT_sid
      have hsq : (T.card : ℤ) ^ 2 ≤ ((maxSidonZMod p).card : ℤ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℤ) T.card]
      have hk_nn : (0 : ℤ) ≤ (k : ℤ) := by positivity
      exact (mul_le_mul_of_nonneg_left (by linarith) hk_nn).trans hT_lo
  rcases le_or_gt 0 (((maxSidonZMod p).card : ℤ) ^ 2 - (p : ℤ)) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    exact hup
  · rw [abs_of_neg hneg]
    simpa only [neg_sub] using hlo

end Proof

end OMA.R_Green31_green_31_variants_zmod_p_R1_H2_R1
