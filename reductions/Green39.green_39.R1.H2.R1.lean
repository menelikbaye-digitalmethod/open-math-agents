import OMAReductions.R_Green39_green_39_R1

/-!
# Green Problem 39: sumset-dichotomy and repair reduction of `R1.H2`

Reduces `OMA.R_Green39_green_39_R1.H2` (every `m ≥ 1` admits a prime threshold beyond which at most
`C(p, ⌊√p⌋)/m` subsets of size `⌊√p⌋` fail to cover `ℤ/pℤ` with `100⌊√p⌋` translates) to two
simpler statements by splitting on whether `|A + A| ≤ p / 2` and repairing near-covers:
- `H1`: almost all `⌊√p⌋`-subsets have `|A + A| > p / 2`.
- `H2`: almost all `⌊√p⌋`-subsets with `|A + A| > p / 2` can cover all but at most `⌊√p⌋`
  elements of `ℤ/pℤ` using at most `99⌊√p⌋` translates.

Any nonempty `A` with a `99⌊√p⌋`-translate partial cover missing at most `⌊√p⌋` elements extends
to a full cover with at most `100⌊√p⌋` translates by adding `x - a` for each missed `x` (where
`a ∈ A` is fixed).
-/

namespace OMA.R_Green39_green_39_R1_H2_R1

open scoped Pointwise

private lemma repair_cover {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A T : Finset G} (hA : A.Nonempty) :
    ∃ U : Finset G, U.card ≤ T.card + (Finset.univ \ (A + T)).card ∧ A + U = Finset.univ := by
  obtain ⟨a, ha⟩ := hA
  refine ⟨T ∪ (Finset.univ \ (A + T)).image (fun x => x - a), ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  · rw [Finset.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ A + T
    · rw [Finset.mem_add] at hx ⊢
      obtain ⟨b, hb, t, ht, rfl⟩ := hx
      exact ⟨b, hb, t, Finset.mem_union_left _ ht, rfl⟩
    · have hxR : x ∈ Finset.univ \ (A + T) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      have hxa : x - a ∈ T ∪ (Finset.univ \ (A + T)).image (fun y => y - a) :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxR)
      simpa [add_sub_cancel] using Finset.add_mem_add ha hxa

/-- Almost all `⌊√p⌋`-subsets of `ℤ/pℤ` have sumset of size strictly exceeding `p / 2`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ P : ℕ, ∀ p : ℕ, (hp : p.Prime) → P ≤ p →
    haveI : NeZero p := ⟨hp.ne_zero⟩
    m * ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
      (fun A => 2 * (A + A).card ≤ p)).card
      ≤ p.choose (Nat.sqrt p)

/-- Almost all `⌊√p⌋`-subsets of `ℤ/pℤ` with `2 * |A + A| > p` admit a `99⌊√p⌋`-translate partial
cover leaving at most `⌊√p⌋` uncovered elements. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ P : ℕ, ∀ p : ℕ, (hp : p.Prime) → P ≤ p →
    haveI : NeZero p := ⟨hp.ne_zero⟩
    m * ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
      (fun A => p < 2 * (A + A).card ∧
        ¬ ∃ T : Finset (ZMod p), T.card ≤ 99 * Nat.sqrt p ∧
          (Finset.univ \ (A + T)).card ≤ Nat.sqrt p)).card
      ≤ p.choose (Nat.sqrt p)

theorem main : H1 → H2 → OMA.R_Green39_green_39_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨P1, hP1⟩ := h1 (2 * m) (Nat.mul_pos (by decide) hm)
  obtain ⟨P2, hP2⟩ := h2 (2 * m) (Nat.mul_pos (by decide) hm)
  refine ⟨max 2 (max P1 P2), fun p hp hPp => ?_⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := le_trans (le_max_left _ _) hPp
  have hP1p : P1 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hPp
  have hP2p : P2 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hPp
  have hsqrt : 0 < Nat.sqrt p := Nat.sqrt_pos.mpr (by omega)
  let S := Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))
  let bad := S.filter (fun A => ¬ ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)
  let S1 := S.filter (fun A => 2 * (A + A).card ≤ p)
  let S2 := S.filter (fun A => p < 2 * (A + A).card ∧
    ¬ ∃ T : Finset (ZMod p), T.card ≤ 99 * Nat.sqrt p ∧
      (Finset.univ \ (A + T)).card ≤ Nat.sqrt p)
  have hsub : bad ⊆ S1 ∪ S2 := by
    intro A hA
    obtain ⟨hAS, hAbad⟩ := Finset.mem_filter.mp hA
    have hAcard : A.card = Nat.sqrt p := (Finset.mem_powersetCard.mp hAS).2
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hsum : 2 * (A + A).card ≤ p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAS, hsum⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hAS, Nat.lt_of_not_le hsum, ?_⟩)
      rintro ⟨T, hT1, hT2⟩
      obtain ⟨U, hU1, hU2⟩ := repair_cover hAne (T := T)
      exact hAbad ⟨U, by omega, hU2⟩
  have hcard : bad.card ≤ S1.card + S2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
  have hb1 : (2 * m) * S1.card ≤ p.choose (Nat.sqrt p) := hP1 p hp hP1p
  have hb2 : (2 * m) * S2.card ≤ p.choose (Nat.sqrt p) := hP2 p hp hP2p
  have hmul : 2 * (m * bad.card) ≤ 2 * p.choose (Nat.sqrt p) := by
    calc
      2 * (m * bad.card) = (2 * m) * bad.card := by ring
      _ ≤ (2 * m) * (S1.card + S2.card) := Nat.mul_le_mul_left _ hcard
      _ = (2 * m) * S1.card + (2 * m) * S2.card := by ring
      _ ≤ p.choose (Nat.sqrt p) + p.choose (Nat.sqrt p) := Nat.add_le_add hb1 hb2
      _ = 2 * p.choose (Nat.sqrt p) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

end OMA.R_Green39_green_39_R1_H2_R1
