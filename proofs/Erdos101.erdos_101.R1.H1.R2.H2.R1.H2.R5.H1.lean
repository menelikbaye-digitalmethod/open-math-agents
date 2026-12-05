import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5
-- Credit: @perturbedmuffin
-- W0' = points of W0 on at least (eta/2)|S| lines of B', B'' = lines of B' through a point of W0'.
-- A line of B' outside B'' passes through a point of W0 of small degree, so fewer than (eta/2)|S|^2 lines
-- are lost. Two lines of B' through p in W0 never share their W1 point (two points determine a line), so
-- p lies on at most |W1| <= |S| lines; hence |B''| <= |W0'| |S| and |W0'| >= (eta/2)|S|.

namespace RainbowCore

/-- Coordinates of a point of the line through a and b. -/
theorem coord (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t : EuclideanSpace ℝ (Fin 2)) i = (b i - a i) * t + a i := by
  rw [AffineMap.lineMap_apply_module']
  simp [mul_comm]

/-- Two distinct points of the line through a and b span a line containing a and b. -/
theorem pair_mem_span {a b p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ line[ℝ, a, b])
    (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) : a ∈ line[ℝ, p, q] ∧ b ∈ line[ℝ, p, q] := by
  obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hq
  have hst : t - s ≠ 0 := by
    intro h
    apply hpq
    have e : s = t := by linarith
    rw [e]
  constructor
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-s / (t - s), ?_⟩
    have hr : -s / (t - s) * (t - s) = -s := div_mul_cancel₀ _ hst
    ext i
    rw [coord, coord, coord]
    linear_combination (b i - a i) * hr
  · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - s) / (t - s), ?_⟩
    have hr : (1 - s) / (t - s) * (t - s) = 1 - s := div_mul_cancel₀ _ hst
    ext i
    rw [coord, coord, coord]
    linear_combination (b i - a i) * hr

/-- A line spanned by two points is spanned by any two distinct points on it. -/
theorem line_eq_of_mem {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {a b p q : EuclideanSpace ℝ (Fin 2)} (hL : line[ℝ, a, b] = L) (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  subst hL
  obtain ⟨ha, hb⟩ := pair_mem_span hp hq hpq
  exact le_antisymm (affineSpan_pair_le_of_mem_of_mem ha hb) (affineSpan_pair_le_of_mem_of_mem hp hq)

theorem line_of_mem4 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h : L ∈ EuclideanGeometry.linesWithPointsFor 4 S) :
    ∃ a b : EuclideanSpace ℝ (Fin 2), line[ℝ, a, b] = L := by
  obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := h
  exact ⟨a, b, hab⟩

/-- A filter of cardinality one has a unique member. -/
theorem uniq_of_card_one {α : Type*} {W : Finset α} {P : α → Prop} [DecidablePred P]
    (h : (W.filter P).card = 1) : ∃ p0, p0 ∈ W ∧ P p0 ∧ ∀ x ∈ W, P x → x = p0 := by
  obtain ⟨p0, hp0⟩ := Finset.card_eq_one.mp h
  have hm : p0 ∈ W.filter P := by
    rw [hp0]
    exact Finset.mem_singleton_self p0
  refine ⟨p0, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, fun x hx hPx => ?_⟩
  have hx' : x ∈ W.filter P := Finset.mem_filter.mpr ⟨hx, hPx⟩
  rw [hp0] at hx'
  exact Finset.mem_singleton.mp hx'

end RainbowCore

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H1 := by
  intro η hη S W0 W1 W2 W3 h0 h1 _h2 _h3 hd01 _hd02 _hd03 _hd12 _hd13 _hd23 B' hB' hBr
  classical
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hθ0 : (0 : ℝ) ≤ η / 2 * (S.card : ℝ) := by positivity
  obtain ⟨W0', hW0'⟩ : ∃ W0' : Finset (EuclideanSpace ℝ (Fin 2)),
      W0' = W0.filter (fun p => η / 2 * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) :=
    ⟨_, rfl⟩
  have hmem0 : ∀ p, p ∈ W0' ↔
      p ∈ W0 ∧ η / 2 * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p
    rw [hW0', Finset.mem_filter]
  obtain ⟨B'', hB''⟩ : ∃ B'' : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      B'' = B'.filter (fun L => ∃ p ∈ W0', p ∈ L) := ⟨_, rfl⟩
  have hmemB : ∀ L, L ∈ B'' ↔ L ∈ B' ∧ ∃ p ∈ W0', p ∈ L := by
    intro L
    rw [hB'', Finset.mem_filter]
  have hsub0 : W0' ⊆ W0 := fun p hp => ((hmem0 p).mp hp).1
  have hsubB : B'' ⊆ B' := fun L hL => ((hmemB L).mp hL).1
  -- a point of W0 lies on at most |S| lines of B'
  have hdeg : ∀ p ∈ W0, (B'.filter (fun L => p ∈ L)).card ≤ S.card := by
    intro p hp
    refine le_trans ?_ (Finset.card_le_card h1)
    refine Finset.card_le_card_of_forall_subsingleton (fun L q => q ∈ L) ?_ ?_
    · intro L hL
      obtain ⟨hLB, -⟩ := Finset.mem_filter.mp hL
      obtain ⟨q0, hq0, hq0L, -⟩ := RainbowCore.uniq_of_card_one (hBr L hLB).2.2.1
      exact ⟨q0, hq0, hq0L⟩
    · intro q hq L hL L' hL'
      obtain ⟨hLf, hqL⟩ := hL
      obtain ⟨hLf', hqL'⟩ := hL'
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hLf
      obtain ⟨hLB', hpL'⟩ := Finset.mem_filter.mp hLf'
      have hpq : p ≠ q := fun e => Finset.disjoint_left.mp hd01 hp (e ▸ hq)
      obtain ⟨a, b, hab⟩ := RainbowCore.line_of_mem4 (hBr L hLB).1
      obtain ⟨a', b', hab'⟩ := RainbowCore.line_of_mem4 (hBr L' hLB').1
      rw [RainbowCore.line_eq_of_mem hab hpL hqL hpq, RainbowCore.line_eq_of_mem hab' hpL' hqL' hpq]
  -- the lines kept
  have hBsmall : (B''.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by
    have hcov : B'' ⊆ W0'.biUnion (fun p => B'.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨hLB, p, hp, hpL⟩ := (hmemB L).mp hL
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hLB, hpL⟩⟩
    have hnat : B''.card ≤ W0'.card * S.card := by
      calc B''.card ≤ (W0'.biUnion (fun p => B'.filter (fun L => p ∈ L))).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ p ∈ W0', (B'.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
        _ ≤ W0'.card • S.card := Finset.sum_le_card_nsmul _ _ _ (fun p hp => hdeg p (hsub0 hp))
        _ = W0'.card * S.card := smul_eq_mul _ _
    exact_mod_cast hnat
  -- the lines lost
  have hBlost : ((B' \ B'').card : ℝ) ≤ (S.card : ℝ) * (η / 2 * (S.card : ℝ)) := by
    have hcov : B' \ B'' ⊆ (W0 \ W0').biUnion (fun p => B'.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨hLB, hLn⟩ := Finset.mem_sdiff.mp hL
      obtain ⟨p0, hp0, hp0L, -⟩ := RainbowCore.uniq_of_card_one (hBr L hLB).2.1
      have hp0n : p0 ∉ W0' := fun h => hLn ((hmemB L).mpr ⟨hLB, p0, h, hp0L⟩)
      exact Finset.mem_biUnion.mpr
        ⟨p0, Finset.mem_sdiff.mpr ⟨hp0, hp0n⟩, Finset.mem_filter.mpr ⟨hLB, hp0L⟩⟩
    have h1' : ((B' \ B'').card : ℝ)
        ≤ ∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ) := by
      have hn : (B' \ B'').card ≤ ∑ p ∈ W0 \ W0', (B'.filter (fun L => p ∈ L)).card :=
        le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      exact_mod_cast hn
    have h2' : ∑ p ∈ W0 \ W0', ((B'.filter (fun L => p ∈ L)).card : ℝ)
        ≤ ((W0 \ W0').card : ℝ) * (η / 2 * (S.card : ℝ)) := by
      have h := Finset.sum_le_card_nsmul (W0 \ W0')
        (fun p => ((B'.filter (fun L => p ∈ L)).card : ℝ)) (η / 2 * (S.card : ℝ)) (fun p hp => by
          obtain ⟨hpW, hpn⟩ := Finset.mem_sdiff.mp hp
          by_contra hcon
          exact hpn ((hmem0 p).mpr ⟨hpW, le_of_lt (lt_of_not_ge hcon)⟩))
      rw [nsmul_eq_mul] at h
      exact h
    have h3' : ((W0 \ W0').card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card Finset.sdiff_subset) (Finset.card_le_card h0)
    calc ((B' \ B'').card : ℝ) ≤ ((W0 \ W0').card : ℝ) * (η / 2 * (S.card : ℝ)) := h1'.trans h2'
      _ ≤ (S.card : ℝ) * (η / 2 * (S.card : ℝ)) := mul_le_mul_of_nonneg_right h3' hθ0
  have hsplit : ((B' \ B'').card : ℝ) + (B''.card : ℝ) = (B'.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsubB
  have hBbig : η / 2 * (S.card : ℝ) ^ 2 ≤ (B''.card : ℝ) := by
    nlinarith
  refine ⟨W0', hsub0, B'', hsubB, ?_, hBbig, ?_, ?_⟩
  · -- size of W0'
    rcases eq_or_lt_of_le hSnn with h | h
    · rw [← h, mul_zero]
      exact Nat.cast_nonneg _
    · have hchain : η / 2 * (S.card : ℝ) * (S.card : ℝ) ≤ (W0'.card : ℝ) * (S.card : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right hchain h
  · intro L hL
    obtain ⟨hLB, p, hp, hpL⟩ := (hmemB L).mp hL
    obtain ⟨p0, hp0, hp0L, hu⟩ := RainbowCore.uniq_of_card_one (hBr L hLB).2.1
    have hpp0 : p = p0 := hu p (hsub0 hp) hpL
    have hp0' : p0 ∈ W0' := hpp0 ▸ hp
    refine Finset.card_eq_one.mpr ⟨p0, Finset.ext (fun x => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxL⟩
      exact hu x (hsub0 hx) hxL
    · rintro rfl
      exact ⟨hp0', hp0L⟩
  · intro p hp
    have hd := ((hmem0 p).mp hp).2
    refine le_trans hd ?_
    have hle : (B'.filter (fun L => p ∈ L)).card ≤ (B''.filter (fun L => p ∈ L)).card := by
      apply Finset.card_le_card
      intro L hL
      obtain ⟨hLB, hpL⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_filter.mpr ⟨(hmemB L).mpr ⟨hLB, p, hp, hpL⟩, hpL⟩
    exact_mod_cast hle
