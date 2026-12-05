import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2

/-! Transfer monochromatic progression detection to a cyclic group. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1

open Filter Real

/-- Supersaturation in a cyclic group. Count ordered starting points and
differences, including the diagonal, at an inverse polylogarithmic density. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : Finset (ZMod (4 * N + 1)),
        (N : ℝ) ≤ A.card * log (N : ℝ) ^ (2 + η) →
        ∃ P : Finset (ZMod (4 * N + 1) × ZMod (4 * N + 1)),
          A.card < P.card ∧ ∀ p ∈ P, ∀ i < k, p.1 + i • p.2 ∈ A

/-- Rectify any nonconstant modular progression supported on the image of
an interval subset. The factor four leaves room to lift midpoint identities,
and reversing the order allows a positive natural difference. -/
def H2 : Prop :=
  ∀ N k : ℕ, 2 ≤ k → ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N →
    ∀ x d : ZMod (4 * N + 1), d ≠ 0 →
      (∀ i < k, x + i • d ∈ B.image (fun n : ℕ => (n : ZMod (4 * N + 1)))) →
      ∃ a t : ℕ, 0 < t ∧ ∀ i < k, a + i * t ∈ B

/-- The largest colour fibre retains its size under the modular embedding. -/
def H3 : Prop :=
  ∀ N q : ℕ, 0 < N → ∀ c : ℕ → Fin q,
    ∃ j : Fin q, ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
      (∀ n ∈ B, c n = j) ∧
      N ≤ q * (B.image (fun n : ℕ => (n : ZMod (4 * N + 1)))).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2.H1 := by
  classical
  intro hs hr hf k hk hres
  obtain ⟨η, hη, hs⟩ := hs k hk hres
  refine ⟨η, hη, ?_⟩
  filter_upwards [hs, eventually_gt_atTop 0] with N hcount hN
  intro q hq c
  obtain ⟨j, B, hB, hj, hsize⟩ := hf N q hN c
  let A := B.image (fun n : ℕ => (n : ZMod (4 * N + 1)))
  change N ≤ q * A.card at hsize
  have hs' : (N : ℝ) ≤ (q : ℝ) * A.card := by exact_mod_cast hsize
  obtain ⟨P, hcard, hP⟩ := hcount A (hs'.trans (by rw [mul_comm (A.card : ℝ)]; gcongr))
  obtain ⟨p, hp, hd⟩ : ∃ p ∈ P, p.2 ≠ 0 := by
    by_contra! hall
    have hsub : P ⊆ A.image (fun x => (x, (0 : ZMod (4 * N + 1)))) := by
      intro p hp
      refine Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩
      · simpa using hP p hp 0 (by omega)
      · exact Prod.ext rfl (hall p hp).symm
    exact hcard.not_ge ((Finset.card_le_card hsub).trans Finset.card_image_le)
  obtain ⟨a, t, ht, hterms⟩ := hr N k (by omega) B hB p.1 p.2 hd (hP p hp)
  have ha : a ∈ B := by simpa using hterms 0 (by omega)
  exact ⟨a, t, ht, fun i hi => ⟨hB (hterms i hi), (hj _ (hterms i hi)).trans (hj _ ha).symm⟩⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1
