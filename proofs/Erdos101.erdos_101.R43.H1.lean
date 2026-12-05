import OMAReductions.R_Erdos101_erdos_101_R43
import Mathlib

/-!
# Erdos101.erdos_101.R43.H1: ordering four collinear points and Stewart's identity

A line of `B` is `line[a, b]` with `a ≠ b`; its four points of `S` are `lineMap a b t` for four
distinct parameters `t`. Sorting the parameters (`Finset.orderEmbOfFin`) gives the ordered points
and the ratios `lam₁ = (t₁ - t₀) / (t₃ - t₀)`, `lam₂ = (t₂ - t₀) / (t₃ - t₀)`. The Stewart identities
are polynomial identities once `q₁, q₂` are written as `lineMap q₀ q₃ lam`, and the syzygy is a
linear combination of them.
-/

namespace OMA.R43H1Proof

open EuclideanGeometry
open scoped Classical

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma stew (q₀ q₁ q₃ : EuclideanSpace ℝ (Fin 2)) (l : ℝ) (h : AffineMap.lineMap q₀ q₃ l = q₁)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (q₁ 0 - z 0) ^ 2 + (q₁ 1 - z 1) ^ 2 =
      (1 - l) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
        l * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
        l * (1 - l) * ((q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2) := by
  have h0 : q₁ 0 = q₀ 0 + l * (q₃ 0 - q₀ 0) := by rw [← h, lm]
  have h1 : q₁ 1 = q₀ 1 + l * (q₃ 1 - q₀ 1) := by rw [← h, lm]
  rw [h0, h1]
  ring

lemma order4 {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2), ∃ lam₁ lam₂ : ℝ,
      S.filter (fun p => p ∈ L) = {q₀, q₁, q₂, q₃} ∧
      0 < lam₁ ∧ lam₁ < lam₂ ∧ lam₂ < 1 ∧
      AffineMap.lineMap q₀ q₃ lam₁ = q₁ ∧
      AffineMap.lineMap q₀ q₃ lam₂ = q₂ ∧
      0 < (q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2 := by
  have h4 := OMA.R_Erdos101_erdos_101_R43.four_points hL
  obtain ⟨⟨a, _, b, _, hab, hLab⟩, _⟩ := hL
  have mem : ∀ p ∈ S.filter (fun p => p ∈ L), ∃ r : ℝ, AffineMap.lineMap a b r = p := by
    intro p hp
    have hpL : p ∈ L := (Finset.mem_filter.mp hp).2
    rw [← hLab] at hpL
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
  choose! r hr using mem
  have hinj : Set.InjOn r (S.filter (fun p => p ∈ L) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp q hq h
    rw [← hr p hp, ← hr q hq, h]
  have hT : ((S.filter (fun p => p ∈ L)).image r).card = 4 := by
    rw [Finset.card_image_of_injOn hinj, h4]
  have back : ∀ x ∈ (S.filter (fun p => p ∈ L)).image r,
      AffineMap.lineMap a b x ∈ S.filter (fun p => p ∈ L) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [hr p hp]
    exact hp
  set T := (S.filter (fun p => p ∈ L)).image r with hTdef
  set e := T.orderEmbOfFin hT with hedef
  have emem : ∀ i, e i ∈ T := fun i => Finset.orderEmbOfFin_mem T hT i
  have esurj : ∀ x ∈ T, ∃ i, e i = x := by
    intro x hx
    have hx' : x ∈ Set.range e := by
      rw [hedef, Finset.range_orderEmbOfFin]
      exact hx
    exact hx'
  have lt01 : e 0 < e 1 := e.strictMono (by decide)
  have lt12 : e 1 < e 2 := e.strictMono (by decide)
  have lt23 : e 2 < e 3 := e.strictMono (by decide)
  have hd : e 3 - e 0 ≠ 0 := by intro h; linarith
  have hw : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
    rcases (add_nonneg (sq_nonneg (b 0 - a 0)) (sq_nonneg (b 1 - a 1))).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hab
      have h0 : (b 0 - a 0) ^ 2 = 0 := by linarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      have h1 : (b 1 - a 1) ^ 2 = 0 := by linarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
      have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
      exact pt_eq (by linarith) (by linarith)
  refine ⟨AffineMap.lineMap a b (e 0), AffineMap.lineMap a b (e 1), AffineMap.lineMap a b (e 2),
    AffineMap.lineMap a b (e 3), (e 1 - e 0) / (e 3 - e 0), (e 2 - e 0) / (e 3 - e 0),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := esurj (r p) (Finset.mem_image_of_mem r hp)
      rw [← hr p hp, ← hi]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (h | h | h | h) <;> rw [h] <;> exact back _ (emem _)
  · exact div_pos (by linarith) (by linarith)
  · rw [div_lt_div_iff_of_pos_right (by linarith)]
    linarith
  · rw [div_lt_one (by linarith)]
    linarith
  · have hl : (e 1 - e 0) / (e 3 - e 0) * (e 3 - e 0) = e 1 - e 0 := div_mul_cancel₀ _ hd
    apply pt_eq
    · simp only [lm]
      linear_combination (b 0 - a 0) * hl
    · simp only [lm]
      linear_combination (b 1 - a 1) * hl
  · have hl : (e 2 - e 0) / (e 3 - e 0) * (e 3 - e 0) = e 2 - e 0 := div_mul_cancel₀ _ hd
    apply pt_eq
    · simp only [lm]
      linear_combination (b 0 - a 0) * hl
    · simp only [lm]
      linear_combination (b 1 - a 1) * hl
  · simp only [lm]
    have e1 : (a 0 + e 3 * (b 0 - a 0) - (a 0 + e 0 * (b 0 - a 0))) ^ 2 +
        (a 1 + e 3 * (b 1 - a 1) - (a 1 + e 0 * (b 1 - a 1))) ^ 2 =
        (e 3 - e 0) ^ 2 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by ring
    rw [e1]
    exact mul_pos (pow_pos (by linarith) 2) hw

lemma one {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2), ∃ lam₁ lam₂ : ℝ,
    S.filter (fun p => p ∈ L) = {q₀, q₁, q₂, q₃} ∧
    0 < lam₁ ∧ lam₁ < lam₂ ∧ lam₂ < 1 ∧
    AffineMap.lineMap (q₀) (q₃) (lam₁) = q₁ ∧
    AffineMap.lineMap (q₀) (q₃) (lam₂) = q₂ ∧
    0 < (q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2 ∧
    (∀ z : EuclideanSpace ℝ (Fin 2),
    ((q₁ 0 - z 0) ^ 2 + (q₁ 1 - z 1) ^ 2 =
    (1 - lam₁) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₁ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    lam₁ * (1 - lam₁) * ((q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2)) ∧
    ((q₂ 0 - z 0) ^ 2 + (q₂ 1 - z 1) ^ 2 =
    (1 - lam₂) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₂ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    lam₂ * (1 - lam₂) * ((q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2)) ∧
    (lam₂ * (1 - lam₂) *
    ((1 - lam₁) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₁ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    ((q₁ 0 - z 0) ^ 2 + (q₁ 1 - z 1) ^ 2)) =
    lam₁ * (1 - lam₁) *
    ((1 - lam₂) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₂ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    ((q₂ 0 - z 0) ^ 2 + (q₂ 1 - z 1) ^ 2)))) := by
  obtain ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, hF, h1, h2, h3, e1, e2, hpos⟩ := order4 hL
  refine ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, hF, h1, h2, h3, e1, e2, hpos,
    fun z => ⟨stew _ _ _ _ e1 z, stew _ _ _ _ e2 z, ?_⟩⟩
  linear_combination -(lam₂ * (1 - lam₂)) * stew _ _ _ _ e1 z + lam₁ * (1 - lam₁) * stew _ _ _ _ e2 z

end OMA.R43H1Proof

open scoped Classical in
open OMA.R43H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R43.H1 := by
  intro S B hB
  have key : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ∃ q₀ q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2), ∃ lam₁ lam₂ : ℝ, L ∈ B → S.filter (fun p => p ∈ L) = {q₀, q₁, q₂, q₃} ∧
    0 < lam₁ ∧ lam₁ < lam₂ ∧ lam₂ < 1 ∧
    AffineMap.lineMap (q₀) (q₃) (lam₁) = q₁ ∧
    AffineMap.lineMap (q₀) (q₃) (lam₂) = q₂ ∧
    0 < (q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2 ∧
    (∀ z : EuclideanSpace ℝ (Fin 2),
    ((q₁ 0 - z 0) ^ 2 + (q₁ 1 - z 1) ^ 2 =
    (1 - lam₁) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₁ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    lam₁ * (1 - lam₁) * ((q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2)) ∧
    ((q₂ 0 - z 0) ^ 2 + (q₂ 1 - z 1) ^ 2 =
    (1 - lam₂) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₂ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    lam₂ * (1 - lam₂) * ((q₃ 0 - q₀ 0) ^ 2 + (q₃ 1 - q₀ 1) ^ 2)) ∧
    (lam₂ * (1 - lam₂) *
    ((1 - lam₁) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₁ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    ((q₁ 0 - z 0) ^ 2 + (q₁ 1 - z 1) ^ 2)) =
    lam₁ * (1 - lam₁) *
    ((1 - lam₂) * ((q₀ 0 - z 0) ^ 2 + (q₀ 1 - z 1) ^ 2) +
    lam₂ * ((q₃ 0 - z 0) ^ 2 + (q₃ 1 - z 1) ^ 2) -
    ((q₂ 0 - z 0) ^ 2 + (q₂ 1 - z 1) ^ 2)))) := by
    intro L
    by_cases hL : L ∈ B
    · obtain ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, h⟩ := one (hB L hL)
      exact ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, 0, 0, fun h => absurd h hL⟩
  choose q₀ q₁ q₂ q₃ lam₁ lam₂ hq using key
  exact ⟨q₀, q₁, q₂, q₃, lam₁, lam₂, fun L hL => hq L hL⟩
