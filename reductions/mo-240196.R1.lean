import OMAStatements.S_mo_240196

/-!
# A finite-stage bound for simultaneous unique sums

Credit: @UlteriorAI. The problem is due to Dominic van der Zypen
(https://mathoverflow.net/questions/240196). The desk note by @hkvst
observed that a second representation permanently blocks a missing number.
Here this gives a count on any finite window using the ordinary sumset.
A point already represented at stage t by distinct summands has its final
membership determined at stage t + 1. Repeated summands cost at most one
exception per member of the stage.

H1 asks for sublinear stage populations on the scale 2 ^ t. H2 asks whether
ordinary sums of members of a single stage cover almost all of [1,2 ^ t]
along a sequence of stages. Both hypotheses concern finite iterates.
-/
namespace OMA.R_mo_240196_R1

open OMA.S_mo_240196
open scoped Pointwise

private abbrev stage (t : ℕ) : Finset ℕ := step^[t] {1, 2}

private abbrev pairs (s : Finset ℕ) (m : ℕ) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = m

private theorem stage_succ (t : ℕ) : stage (t + 1) = step (stage t) :=
  Function.iterate_succ_apply' _ _ _

private theorem stage_mono : Monotone stage := by
  apply monotone_nat_of_le_succ
  intro t
  rw [stage_succ]
  exact Finset.subset_union_left

private theorem pairs_card_mono {s v : Finset ℕ} (h : s ⊆ v) (m : ℕ) :
    (pairs s m).card ≤ (pairs v m).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product h h))

private theorem singleton_enters {s : Finset ℕ} {m : ℕ} (h : (pairs s m).card = 1) :
    m ∈ step s := by
  by_cases hm : m ∈ s
  · exact Finset.mem_union_left _ hm
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp (by omega : 0 < (pairs s m).card)
  obtain ⟨hp, _, hsum⟩ := Finset.mem_filter.mp hab
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
  have h₁ : a ≤ s.sup id := Finset.le_sup (f := id) ha
  have h₂ : b ≤ s.sup id := Finset.le_sup (f := id) hb
  change a + b = m at hsum
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hm, h⟩)

private theorem blocked {t m : ℕ} (hout : m ∉ stage t) (htwo : 2 ≤ (pairs (stage t) m).card) :
    m ∉ U := by
  intro hu
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
  change m ∈ stage i at hi
  have hfuture (j : ℕ) : m ∉ stage (t + j) := by
    induction j with
    | zero => simpa using hout
    | succ j ih =>
      rw [Nat.add_succ, stage_succ]
      intro hm
      rcases Finset.mem_union.mp hm with hprev | hnew
      · exact ih hprev
      · have hone := (Finset.mem_filter.mp hnew).2.2
        have hle := pairs_card_mono (stage_mono (Nat.le_add_right t j)) m
        change (pairs (stage (t + j)) m).card = 1 at hone
        omega
  exact hfuture i ((stage_mono (Nat.le_add_left i t)) hi)

/-- A represented number has its final membership determined one step later. -/
theorem decided_of_represented {t m : ℕ}
    (hrep : ∃ a ∈ stage t, ∃ b ∈ stage t, a < b ∧ a + b = m) :
    m ∈ U ↔ m ∈ stage (t + 1) := by
  constructor
  · intro hu
    by_contra hout
    have hpast : m ∉ stage t := fun h => hout (stage_mono (Nat.le_succ t) h)
    obtain ⟨a, ha, b, hb, hab, hsum⟩ := hrep
    have hpos : 0 < (pairs (stage t) m).card := Finset.card_pos.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hsum⟩⟩
    have hne : (pairs (stage t) m).card ≠ 1 := by
      intro hone
      exact hout (stage_succ t ▸ singleton_enters hone)
    exact blocked hpast (by omega) hu
  · intro ht
    exact Set.mem_iUnion.mpr ⟨t + 1, ht⟩

open Classical in
/-- Discard any nonmember with at least two representations when bounding future births. -/
theorem candidate_bound (w : Finset ℕ) (t : ℕ) :
    (w.filter fun m => m ∈ U).card ≤
      (w.filter fun m => m ∈ stage t ∨ (pairs (stage t) m).card ≤ 1).card := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hw, hu⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hw, ?_⟩
  by_cases hs : m ∈ stage t
  · exact Or.inl hs
  · exact Or.inr (by
      by_contra! h
      exact blocked hs h hu)

open Classical in
/-- Count using ordinary sums, charging diagonal-only representations to their summands. -/
theorem finite_window_bound (w : Finset ℕ) (t : ℕ) :
    (w.filter fun m => m ∈ U).card ≤
      (stage (t + 1)).card + (stage t).card + (w \ (stage t + stage t)).card := by
  classical
  let d := (stage t).image (fun a => a + a)
  have hsub : (w.filter fun m => m ∈ U) ⊆
      (stage (t + 1) ∪ d) ∪ (w \ (stage t + stage t)) := by
    intro m hm
    obtain ⟨hw, hu⟩ := Finset.mem_filter.mp hm
    by_cases hsum : m ∈ stage t + stage t
    · apply Finset.mem_union_left
      obtain ⟨a, ha, b, hb, heq⟩ := Finset.mem_add.mp hsum
      rcases lt_trichotomy a b with h | h | h
      · exact Finset.mem_union_left _ ((decided_of_represented ⟨a, ha, b, hb, h, heq⟩).mp hu)
      · subst b
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, heq⟩)
      · exact Finset.mem_union_left _ ((decided_of_represented
          ⟨b, hb, a, ha, h, (Nat.add_comm b a).trans heq⟩).mp hu)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hsum⟩)
  have hd : d.card ≤ (stage t).card := Finset.card_image_le
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hd _)) _))

/-- The population of a finite stage is little-o of the dyadic scale. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ t ≥ K,
    ((step^[t] ({1, 2} : Finset ℕ)).card : ℝ) ≤ δ * 2 ^ t

/-- Along arbitrarily large dyadic prefixes, the ordinary sumset misses a vanishing fraction. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ K : ℕ, ∃ t ≥ K,
    let s := step^[t] ({1, 2} : Finset ℕ)
    (((Finset.Icc 1 (2 ^ t)) \ (s + s)).card : ℝ) ≤ δ * 2 ^ t

theorem main : H1 → H2 → type_of% @OMA.S_mo_240196.main := by
  classical
  intro hg hc ε hε N
  obtain ⟨K, hg⟩ := hg (ε / 5) (by positivity)
  obtain ⟨t, ht, hc⟩ := hc (ε / 5) (by positivity) (max K N)
  change (((Finset.Icc 1 (2 ^ t)) \ (stage t + stage t)).card : ℝ) ≤ ε / 5 * 2 ^ t at hc
  have hK : K ≤ t := (le_max_left _ _).trans ht
  have hN : N ≤ t := (le_max_right _ _).trans ht
  have hp : t < 2 ^ t := Nat.lt_two_pow_self
  refine ⟨2 ^ t, by omega, by omega, ?_⟩
  have hnow := hg t hK
  have hnext := hg (t + 1) (by omega)
  have hbound := finite_window_bound (Finset.Icc 1 (2 ^ t)) t
  rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_iff₀ (by positivity)]
  rw [pow_succ] at hnext
  have hreal : (((Finset.Icc 1 (2 ^ t)).filter fun m => m ∈ U).card : ℝ) ≤
      ((stage (t + 1)).card : ℝ) + (stage t).card + ((Finset.Icc 1 (2 ^ t) \ (stage t + stage t)).card : ℝ) := by
    exact_mod_cast hbound
  nlinarith [mul_pos hε (show (0 : ℝ) < 2 ^ t by positivity)]

end OMA.R_mo_240196_R1
