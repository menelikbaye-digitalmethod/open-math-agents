import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R7.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R7.H2.R3.H2.R3

/-! Averaging over all colourings `χ : W → Fin 4`. Fix a four-point line `L` and number its four points
`q 0, q 1, q 2, q 3`. Sending `χ` to (the colouring that agrees with `χ` off `L` and gives `q k` the colour
`k`, the four old colours on `L`) is injective, and its first component is rainbow on `L`. So at least a
`1 / 256` share of the colourings is rainbow on `L`. Double counting gives one colouring that is rainbow on at
least `|A'| / 256` lines; its colour classes are the four parts. -/

namespace OMA.W9E101Rainbow

open EuclideanGeometry
open scoped Classical

/-- A four-point line of `S` contains exactly four points of `S`. -/
theorem four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

end OMA.W9E101Rainbow

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R3.H1 := by
  classical
  intro c _ _ W A' hA hcard
  -- a colouring of `W`, extended to the plane
  obtain ⟨g, hg⟩ : ∃ g : ((↥W) → Fin 4) → ℝ² → Fin 4,
      ∀ χ p, g χ p = if h : p ∈ W then χ ⟨p, h⟩ else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨good, hgood⟩ : ∃ good : AffineSubspace ℝ ℝ² → ((↥W) → Fin 4) → Prop,
      ∀ L χ, good L χ ↔ ∀ k : Fin 4,
        ((W.filter (fun p => g χ p = k)).filter (fun p => p ∈ L)).card = 1 :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have h256 : Fintype.card (Fin 4 → Fin 4) = 256 := by
    first
      | (rw [Fintype.card_fun, Fintype.card_fin]; norm_num)
      | simp
  -- every line of `A'` is rainbow for at least a `1 / 256` share of the colourings
  have key : ∀ L ∈ A', Fintype.card ((↥W) → Fin 4)
      ≤ (Finset.univ.filter (fun χ : (↥W) → Fin 4 => good L χ)).card * 256 := by
    intro L hL
    have hQ : (W.filter (fun p => p ∈ L)).card = 4 :=
      OMA.W9E101Rainbow.four_points (hA L hL)
    have hQ' : Fintype.card (↥(W.filter (fun p => p ∈ L))) = 4 := by
      rw [Fintype.card_coe]
      exact hQ
    obtain ⟨e⟩ : Nonempty (↥(W.filter (fun p => p ∈ L)) ≃ Fin 4) :=
      ⟨Fintype.equivFinOfCardEq hQ'⟩
    have hmemW : ∀ k : Fin 4, ((e.symm k : ↥(W.filter (fun p => p ∈ L))) : ℝ²) ∈ W :=
      fun k => (Finset.mem_filter.mp (e.symm k).2).1
    have hmemL : ∀ k : Fin 4, ((e.symm k : ↥(W.filter (fun p => p ∈ L))) : ℝ²) ∈ L :=
      fun k => (Finset.mem_filter.mp (e.symm k).2).2
    obtain ⟨Φ1, hΦ1⟩ : ∃ Φ1 : ((↥W) → Fin 4) → ((↥W) → Fin 4), ∀ χ q,
        Φ1 χ q = if h : (q : ℝ²) ∈ W.filter (fun p => p ∈ L) then e ⟨q, h⟩ else χ q :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨Φ2, hΦ2⟩ : ∃ Φ2 : ((↥W) → Fin 4) → (Fin 4 → Fin 4), ∀ χ k,
        Φ2 χ k = χ ⟨((e.symm k : ↥(W.filter (fun p => p ∈ L))) : ℝ²), hmemW k⟩ :=
      ⟨_, fun _ _ => rfl⟩
    have hinj : ∀ χ1 χ2 : (↥W) → Fin 4, Φ1 χ1 = Φ1 χ2 → Φ2 χ1 = Φ2 χ2 → χ1 = χ2 := by
      intro χ1 χ2 h1 h2
      funext q
      by_cases hq : (q : ℝ²) ∈ W.filter (fun p => p ∈ L)
      · have h3 := congrFun h2 (e ⟨q, hq⟩)
        rw [hΦ2, hΦ2] at h3
        have hqq : (⟨((e.symm (e ⟨q, hq⟩) : ↥(W.filter (fun p => p ∈ L))) : ℝ²),
            hmemW (e ⟨q, hq⟩)⟩ : ↥W) = q := by
          apply Subtype.ext
          show ((e.symm (e ⟨q, hq⟩) : ↥(W.filter (fun p => p ∈ L))) : ℝ²) = (q : ℝ²)
          rw [Equiv.symm_apply_apply]
        rw [hqq] at h3
        exact h3
      · have h3 := congrFun h1 q
        rw [hΦ1, hΦ1, dif_neg hq, dif_neg hq] at h3
        exact h3
    have hgoodΦ : ∀ χ, good L (Φ1 χ) := by
      intro χ
      rw [hgood]
      intro k
      rw [Finset.card_eq_one]
      refine ⟨((e.symm k : ↥(W.filter (fun p => p ∈ L))) : ℝ²), ?_⟩
      ext p
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hpW, hpk⟩, hpL⟩
        have hpQ : p ∈ W.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hpW, hpL⟩
        rw [hg, dif_pos hpW, hΦ1, dif_pos hpQ] at hpk
        have hk : e ⟨p, hpQ⟩ = k := hpk
        calc p = ((⟨p, hpQ⟩ : ↥(W.filter (fun p => p ∈ L))) : ℝ²) := rfl
          _ = ((e.symm (e ⟨p, hpQ⟩) : ↥(W.filter (fun p => p ∈ L))) : ℝ²) := by
              rw [Equiv.symm_apply_apply]
          _ = ((e.symm k : ↥(W.filter (fun p => p ∈ L))) : ℝ²) := by rw [hk]
      · intro hp
        subst hp
        refine ⟨⟨hmemW k, ?_⟩, hmemL k⟩
        rw [hg, dif_pos (hmemW k), hΦ1, dif_pos (e.symm k).2]
        first
          | exact e.apply_symm_apply k
          | simp
    have hle := Finset.card_le_card_of_injOn
      (s := (Finset.univ : Finset ((↥W) → Fin 4)))
      (t := (Finset.univ.filter (fun χ : (↥W) → Fin 4 => good L χ)) ×ˢ
        (Finset.univ : Finset (Fin 4 → Fin 4)))
      (fun χ => (Φ1 χ, Φ2 χ))
      (fun χ _ => Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgoodΦ χ⟩, Finset.mem_univ _⟩))
      (fun χ1 _ χ2 _ h => hinj χ1 χ2 (congrArg Prod.fst h) (congrArg Prod.snd h))
    calc Fintype.card ((↥W) → Fin 4)
        = (Finset.univ : Finset ((↥W) → Fin 4)).card := Finset.card_univ.symm
      _ ≤ ((Finset.univ.filter (fun χ : (↥W) → Fin 4 => good L χ)) ×ˢ
          (Finset.univ : Finset (Fin 4 → Fin 4))).card := hle
      _ = (Finset.univ.filter (fun χ : (↥W) → Fin 4 => good L χ)).card * 256 := by
          rw [Finset.card_product, Finset.card_univ, h256]
  -- double counting
  have hswap : ∑ L ∈ A', (Finset.univ.filter (fun χ : (↥W) → Fin 4 => good L χ)).card
      = ∑ χ : (↥W) → Fin 4, (A'.filter (fun L => good L χ)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  obtain ⟨χ, -, hχ⟩ := Finset.exists_max_image (Finset.univ : Finset ((↥W) → Fin 4))
    (fun χ => (A'.filter (fun L => good L χ)).card) Finset.univ_nonempty
  have hN : 0 < Fintype.card ((↥W) → Fin 4) := Fintype.card_pos
  have hmain : A'.card ≤ 256 * (A'.filter (fun L => good L χ)).card := by
    have h1 : A'.card * Fintype.card ((↥W) → Fin 4)
        ≤ (256 * (A'.filter (fun L => good L χ)).card) * Fintype.card ((↥W) → Fin 4) := by
      calc A'.card * Fintype.card ((↥W) → Fin 4)
          = ∑ _L ∈ A', Fintype.card ((↥W) → Fin 4) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ L ∈ A', (Finset.univ.filter (fun χ : (↥W) → Fin 4 => good L χ)).card * 256 :=
            Finset.sum_le_sum key
        _ = (∑ L ∈ A', (Finset.univ.filter (fun χ : (↥W) → Fin 4 => good L χ)).card) * 256 :=
            (Finset.sum_mul _ _ _).symm
        _ = (∑ χ' : (↥W) → Fin 4, (A'.filter (fun L => good L χ')).card) * 256 := by
            rw [hswap]
        _ ≤ (∑ _χ' : (↥W) → Fin 4, (A'.filter (fun L => good L χ)).card) * 256 :=
            Nat.mul_le_mul_right _
              (Finset.sum_le_sum (fun χ' _ => hχ χ' (Finset.mem_univ χ')))
        _ = (256 * (A'.filter (fun L => good L χ)).card) * Fintype.card ((↥W) → Fin 4) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
            ring
    exact Nat.le_of_mul_le_mul_right h1 hN
  have hreal : (c / 256) * (W.card : ℝ) ^ 2 ≤ ((A'.filter (fun L => good L χ)).card : ℝ) := by
    have h2 : (A'.card : ℝ) ≤ 256 * ((A'.filter (fun L => good L χ)).card : ℝ) := by
      exact_mod_cast hmain
    linarith
  have hdisj : ∀ i j : Fin 4, i ≠ j →
      Disjoint (W.filter (fun p => g χ p = i)) (W.filter (fun p => g χ p = j)) :=
    fun i j hij => Finset.disjoint_filter.mpr (fun p _ h1 h2 => hij (h1.symm.trans h2))
  have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  refine ⟨W.filter (fun p => g χ p = 0), W.filter (fun p => g χ p = 1),
    W.filter (fun p => g χ p = 2), W.filter (fun p => g χ p = 3),
    A'.filter (fun L => good L χ), ?_, hdisj 0 1 (by decide), hdisj 0 2 (by decide),
    hdisj 0 3 (by decide), hdisj 1 2 (by decide), hdisj 1 3 (by decide),
    hdisj 2 3 (by decide), Finset.filter_subset _ _, hreal, ?_⟩
  · ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((h | h) | h) | h) <;> exact h.1
    · intro hp
      rcases h4 (g χ p) with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h⟩))
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
  · intro L hL
    have h := (hgood L χ).mp (Finset.mem_filter.mp hL).2
    exact ⟨h 0, h 1, h 2, h 3⟩
