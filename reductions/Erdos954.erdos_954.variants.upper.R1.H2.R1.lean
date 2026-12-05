import OMAReductions.R_Erdos954_erdos_954_variants_upper_R1

/-!
# Rosen's sequence and the two angular sectors of new pair sums

For a fixed integer J ≥ 1, count old pairs whose sum enters the interval
(aₖ, aₖ + ⌊k²/J⌋]. The ray i/j = √2−1 bisects the angle 0 ≤ i ≤ j.
In the model aᵢ = π i²/8, a sector of angle π/8 has area exactly half the
width of the band of sum values. The boundary j ≤ k removes a positive fraction
of the axial sector for every fixed J. The two hypotheses ask for the respective
upper densities of the actual discrete pairs. Their sum gives a strict deficit,
which puts the next Rosen term inside the interval.

The contact bound below uses the argument of @romechenko in #16341 and
the prefix recursion established by @LordMike in #11349.
-/

namespace OMA.R_Erdos954_erdos_954_variants_upper_R1_H2_R1

open Erdos954 Filter Finset
open OMA.R_Erdos954_erdos_954_variants_upper_R1 hiding H1 H2 main

/-- The diagonal sector has upper density at most one half of the width. -/
def H1 : Prop :=
  ∀ J : ℕ, 0 < J → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    let pairsAt (x : ℕ) := (range (k + 1) ×ˢ range (k + 1)).filter (fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)
    let w := k ^ 2 / J
    let band := pairsAt (rosen k + w) \ pairsAt (rosen k)
    ((band.filter (fun p => ¬ (p.1 ^ 2 + 2 * p.1 * p.2 ≤ p.2 ^ 2))).card : ℝ) ≤ (1 / 2 + δ) * (w : ℝ)

/-- The axial sector has a strict deficit at each fixed positive relative width. -/
def H2 : Prop :=
  ∀ J : ℕ, 0 < J → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
    let pairsAt (x : ℕ) := (range (k + 1) ×ˢ range (k + 1)).filter (fun p : ℕ × ℕ =>
      p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)
    let w := k ^ 2 / J
    let band := pairsAt (rosen k + w) \ pairsAt (rosen k)
    ((band.filter (fun p => p.1 ^ 2 + 2 * p.1 * p.2 ≤ p.2 ^ 2)).card : ℝ) ≤ (1 / 2 - δ) * (w : ℝ)

lemma contact_bound {k : ℕ} (hk : 2 ≤ k) : pairCount rosen k (rosen k) ≤ rosen k := by
  let prefixPairs (k x : ℕ) := (range (k+1) ×ˢ range (k+1)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)
  have mem_prefixPairs {k x : ℕ} {p : ℕ × ℕ} :
      p ∈ prefixPairs k x ↔ p.1 ≤ k ∧ p.2 ≤ k ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧
        rosen p.1 + rosen p.2 ≤ x := by simp [prefixPairs, and_assoc]
  change (prefixPairs k (rosen k)).card ≤ _
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  have hsub : prefixPairs (r + 2) (rosen (r + 2)) ⊆
      insert (0, r + 2) (prefixPairs (r + 1) (rosen (r + 2))) := by
    intro p hp
    obtain ⟨hi, hj, hij, hjpos, hsum⟩ := mem_prefixPairs.mp hp
    by_cases h : p.2 = r + 2
    · rw [h] at hsum
      have hz : rosen p.1 = rosen 0 := by rw [rosen_zero]; omega
      exact mem_insert.mpr (Or.inl (Prod.ext (rosen_strictMono.injective hz) h))
    · exact mem_insert_of_mem (mem_prefixPairs.mpr ⟨by omega, by omega, hij, hjpos, hsum⟩)
  have hsize := (card_le_card hsub).trans (card_insert_le ..)
  have he := rosen_spec r
  change (prefixPairs (r + 1) (rosen (r + 2))).card < rosen (r + 2) at he
  omega

theorem main : H1 → H2 → OMA.R_Erdos954_erdos_954_variants_upper_R1.H2 := by
  intro hdiag hax ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  let J := j + 1
  have hJ : 0 < J := Nat.succ_pos _
  have hcoef : 1 / (J : ℝ) < ε := by simpa [J] using hj
  obtain ⟨δ, hδ, ha⟩ := hax J hJ
  filter_upwards [hdiag J hJ (δ / 2) (by positivity), ha,
    eventually_ge_atTop (max 2 J)] with k hdiagk haxk hk
  have hk₂ := (le_max_left 2 J).trans hk
  have hkJ := (le_max_right 2 J).trans hk
  let pairsAt (x : ℕ) := (range (k+1) ×ˢ range (k+1)).filter (fun p : ℕ × ℕ =>
    p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ x)
  let w := k^2/J
  let band := pairsAt (rosen k + w) \ pairsAt (rosen k)
  let P (p : ℕ × ℕ) := p.1 ^ 2 + 2 * p.1 * p.2 ≤ p.2 ^ 2
  change (((band.filter (fun p => ¬ P p)).card : ℝ) ≤ (1/2+δ/2)*(w:ℝ)) at hdiagk
  change (((band.filter P).card : ℝ) ≤ (1/2-δ)*(w:ℝ)) at haxk
  have hwidth : 0 < w := Nat.div_pos (by nlinarith : J ≤ k^2) hJ
  have hw : (0 : ℝ) < w := by exact_mod_cast hwidth
  have hpartition := card_filter_add_card_filter_not (s := band) P
  have hshort : band.card < w := by
    rw [← hpartition, ← Nat.cast_lt (α := ℝ), Nat.cast_add]
    nlinarith [mul_pos hδ hw]
  have hsub : pairsAt (rosen k) ⊆ pairsAt (rosen k+w) := by
    intro p hp
    obtain ⟨hb, hij, hj, hsum⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hb, hij, hj, by omega⟩
  have htotal := card_sdiff_add_card_eq_card hsub
  change band.card + (pairsAt (rosen k)).card = (pairsAt (rosen k+w)).card at htotal
  have hcontact := contact_bound hk₂
  change (pairsAt (rosen k)).card ≤ _ at hcontact
  have hdef : pairCount rosen k (rosen k+w) < rosen k+w := by
    change (pairsAt (rosen k+w)).card < _
    omega
  have hnext : (rosen (k+1) : ℝ) ≤ rosen k + (w : ℝ) := by
    have hkform : ∃ r, k = r+1 := ⟨k-1, by omega⟩
    obtain ⟨r, hr⟩ := hkform
    have hn : rosen (k+1) ≤ rosen k+w := by
      apply le_of_not_gt
      intro hh
      have hm := rosen_min r (rosen k+w) (by simpa only [hr, Nat.add_assoc] using hh)
      rw [← hr] at hm
      omega
    exact_mod_cast hn
  have hcast : (w : ℝ) ≤ (k : ℝ)^2 / (J : ℝ) := by
    apply (le_div_iff₀ (show (0 : ℝ) < J by exact_mod_cast hJ)).mpr
    exact_mod_cast Nat.div_mul_le_self (k ^ 2) J
  have hcoef' := mul_le_mul_of_nonneg_left hcoef.le (sq_nonneg (k : ℝ))
  calc
    (rosen (k+1) : ℝ) ≤ rosen k + (w : ℝ) := hnext
    _ ≤ rosen k + (k : ℝ)^2 / (J : ℝ) := by linarith
    _ ≤ rosen k + ε * (k : ℝ)^2 := by
      rw [div_eq_mul_inv] at *
      nlinarith

end OMA.R_Erdos954_erdos_954_variants_upper_R1_H2_R1
