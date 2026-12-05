import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2
import Mathlib

/-!
# Cauchy–Schwarz Fibre-Image Compression Dual for Lifted Homogeneous Differences (`R2.H1.R4.H2.R2.H1.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2.H1` (cubic collision energy of lifted homogeneous
differences `(y, D(e))`) to its exact Cauchy–Schwarz dual: finding weights `a, c : V → ℝˣ` and a
positive-density subset `T' ⊆ T` (`ρ' * |V|^2 ≤ |T'|`) whose image under `e ↦ (e.2.1, D e)` has
linear size at most `C * |V|`.

We prove unconditionally:
1. **Quadratic upper cap on `T` (`card_T_le_sq`)**: because `V0` and `V1` are disjoint and
   `e ↦ line[ℝ, e.1, e.2.1]` is injective on `T`, the projection `e ↦ (e.1, e.2.1)` is injective
   on `T`, forcing `T.card ≤ V.card ^ 2`.
2. **Subset monotonicity of off-diagonal collisions (`offDiag_filter_mono`)**: any subset `T' ⊆ T`
   has at most as many off-diagonal fibre collisions as `T`.
3. **Asymptotic absorption of the diagonal term**: from `|T'|^2 ≤ |S| * (coll(T') + |T'|)` (`H1`)
   with `|S| ≤ C * |V|` and `|T'| ≤ |V|^2`, taking `N ≥ 2 * C / ρ' ^ 2 + 1` absorbs `|T'|` into
   half the main term and yields `δ * |V|^3 ≤ coll(T)` with `δ = ρ' ^ 2 / (2 * C)`.

Note that `H2` is logically equivalent to the parent step (conversely, keeping only fibres of
multiplicity `≥ (δ / 2) * |V|` yields `|T'| ≥ (δ / 2) * |V|^2` and `|S| ≤ (2 / δ) * |V|`).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Cauchy–Schwarz fibre-collision inequality: for any finite set `T'` and map `f : α → β`,
`|T'|^2 ≤ |f(T')| * (|{(e1, e2) ∈ T'.offDiag | f e1 = f e2}| + |T'|)`. -/
def H1 : Prop :=
  ∀ (α β : Type) [DecidableEq α] [DecidableEq β] (T' : Finset α) (f : α → β),
    (T'.card : ℝ) ^ 2 ≤
      ((T'.image f).card : ℝ) *
        (((T'.offDiag.filter (fun p => f p.1 = f p.2)).card : ℝ) + (T'.card : ℝ))

/-- Linear-image compression dual: from a dense `3`-partite family `T` of collinear triples on
four-point lines, find weights `a, c : V → ℝˣ` and a positive-density sub-family `T' ⊆ T`
(`ρ' * |V|^2 ≤ |T'|`) whose `(middle_vertex, lifted_difference)` image has size at most `C * |V|`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ ρ' C : ℝ, 0 < ρ' ∧ 0 < C ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∃ a c : V → ℝˣ, ∃ T' : Finset (V × V × V), T' ⊆ T ∧
          ρ' * (V.card : ℝ) ^ 2 ≤ (T'.card : ℝ) ∧
          let D := fun e : V × V × V =>
            ((c e.2.2 : ℝ) - (a e.1 : ℝ),
             (c e.2.2 : ℝ) • (e.2.2 : ℝ²) - (a e.1 : ℝ) • (e.1 : ℝ²))
          ((T'.image (fun e => (e.2.1, D e))).card : ℝ) ≤ C * (V.card : ℝ)

lemma card_T_le_sq {V : Finset ℝ²} {T : Finset (V × V × V)}
    (hi : (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])) :
    T.card ≤ V.card ^ 2 := by
  let g : V × V × V → ℝ² × ℝ² := fun e => ((e.1 : ℝ²), (e.2.1 : ℝ²))
  have hinj : Set.InjOn g (T : Set (V × V × V)) := by
    intro e1 he1 e2 he2 hEq
    have h1 : (e1.1 : ℝ²) = (e2.1 : ℝ²) := congrArg Prod.fst hEq
    have h2 : (e1.2.1 : ℝ²) = (e2.2.1 : ℝ²) := congrArg Prod.snd hEq
    apply hi he1 he2
    change line[ℝ, (e1.1 : ℝ²), (e1.2.1 : ℝ²)] = line[ℝ, (e2.1 : ℝ²), (e2.2.1 : ℝ²)]
    rw [h1, h2]
  have hmem : T.image g ⊆ V ×ˢ V := by
    intro xy hxy
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hxy
    exact Finset.mem_product.mpr ⟨e.1.property, e.2.1.property⟩
  calc
    T.card = (T.image g).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (V ×ˢ V).card := Finset.card_le_card hmem
    _ = V.card * V.card := Finset.card_product V V
    _ = V.card ^ 2 := (sq V.card).symm

lemma offDiag_filter_mono {α : Type} [DecidableEq α] {T' T : Finset α}
    (hsub : T' ⊆ T) (P : α × α → Prop) [DecidablePred P] :
    (T'.offDiag.filter P).card ≤ (T.offDiag.filter P).card := by
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hp_od, hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp_od
  exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hsub h1, hsub h2, hne⟩, hpP⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2.H1 := by
  intro hcs hcomp ρ hρ
  obtain ⟨ρ', C, hρ', hC, N0, hN0⟩ := hcomp ρ hρ
  refine ⟨ρ' ^ 2 / (2 * C), by positivity, max N0 (Nat.ceil (2 * C / ρ' ^ 2) + 1), ?_⟩
  intro V hV hNC V0 V1 V2 h0 h1 h2 h01 h02 h12 T hTcard hi hm
  obtain ⟨a, c, T', hT'sub, hT'card, hImgCard⟩ :=
    hN0 V ((le_max_left _ _).trans hV) hNC V0 V1 V2 h0 h1 h2 h01 h02 h12 T hTcard hi hm
  refine ⟨a, c, ?_⟩
  dsimp only
  set D : V × V × V → ℝ × ℝ² := fun e =>
    ((c e.2.2 : ℝ) - (a e.1 : ℝ),
     (c e.2.2 : ℝ) • (e.2.2 : ℝ²) - (a e.1 : ℝ) • (e.1 : ℝ²))
  set f : V × V × V → V × (ℝ × ℝ²) := fun e => (e.2.1, D e)
  have hcs_app := hcs (V × V × V) (V × (ℝ × ℝ²)) T' f
  have hfilter_eq :
      T'.offDiag.filter (fun p => f p.1 = f p.2) =
        T'.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2) := by
    ext p
    simp only [Finset.mem_filter, f, Prod.mk.injEq]
  rw [hfilter_eq] at hcs_app
  have hmono_nat :
      (T'.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card ≤
        (T.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card :=
    offDiag_filter_mono hT'sub _
  have hmono :
      ((T'.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card : ℝ) ≤
        ((T.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card : ℝ) :=
    Nat.cast_le.mpr hmono_nat
  have hT'_le_sq_nat : T'.card ≤ V.card ^ 2 :=
    (Finset.card_le_card hT'sub).trans (card_T_le_sq hi)
  have hT'_le_sq : (T'.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
    exact_mod_cast hT'_le_sq_nat
  have hVge_ceil : (Nat.ceil (2 * C / ρ' ^ 2) + 1 : ℕ) ≤ V.card := (le_max_right _ _).trans hV
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (by omega : 0 < V.card)
  have hVge_ratio : 2 * C / ρ' ^ 2 ≤ (V.card : ℝ) := by
    have h1' : 2 * C / ρ' ^ 2 ≤ (Nat.ceil (2 * C / ρ' ^ 2) : ℝ) := Nat.le_ceil _
    have h2' : (Nat.ceil (2 * C / ρ' ^ 2) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * C / ρ' ^ 2) ≤ V.card)
    exact h1'.trans h2'
  have h2C_le : 2 * C ≤ ρ' ^ 2 * (V.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hVge_ratio (by positivity : (0 : ℝ) ≤ ρ' ^ 2)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have hImg_nonneg : (0 : ℝ) ≤ ((T'.image f).card : ℝ) := Nat.cast_nonneg _
  have hsum_nonneg : (0 : ℝ) ≤
      ((T.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card : ℝ) +
        (V.card : ℝ) ^ 2 := by positivity
  have hsq_lo : (ρ' * (V.card : ℝ) ^ 2) ^ 2 ≤ (T'.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hT'card 2
  have hcs_chain : ρ' ^ 2 * (V.card : ℝ) ^ 4 ≤
      (C * (V.card : ℝ)) *
        (((T.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card : ℝ) +
          (V.card : ℝ) ^ 2) := by
    have hstep1 : ((T'.image f).card : ℝ) *
        (((T'.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card : ℝ) +
          (T'.card : ℝ)) ≤
        (C * (V.card : ℝ)) *
          (((T.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card : ℝ) +
            (V.card : ℝ) ^ 2) :=
      mul_le_mul hImgCard (add_le_add hmono hT'_le_sq) (by positivity) (by positivity)
    have hpow : (ρ' * (V.card : ℝ) ^ 2) ^ 2 = ρ' ^ 2 * (V.card : ℝ) ^ 4 := by ring
    linarith
  have hCV_pos : 0 < C * (V.card : ℝ) := mul_pos hC hVpos
  have hdiv : ρ' ^ 2 / C * (V.card : ℝ) ^ 3 ≤
      ((T.offDiag.filter (fun p => p.1.2.1 = p.2.2.1 ∧ D p.1 = D p.2)).card : ℝ) +
        (V.card : ℝ) ^ 2 := by
    apply le_of_mul_le_mul_left _ hCV_pos
    have hmul_eq : (C * (V.card : ℝ)) * (ρ' ^ 2 / C * (V.card : ℝ) ^ 3) =
        ρ' ^ 2 * (V.card : ℝ) ^ 4 := by field_simp
    linarith
  have habsorb : (V.card : ℝ) ^ 2 ≤ ρ' ^ 2 / (2 * C) * (V.card : ℝ) ^ 3 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * C by positivity)
    have hmul_eq : (2 * C) * (ρ' ^ 2 / (2 * C) * (V.card : ℝ) ^ 3) =
        (ρ' ^ 2 * (V.card : ℝ)) * (V.card : ℝ) ^ 2 := by field_simp
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right h2C_le (by positivity)
  have hhalf : ρ' ^ 2 / C * (V.card : ℝ) ^ 3 - ρ' ^ 2 / (2 * C) * (V.card : ℝ) ^ 3 =
      ρ' ^ 2 / (2 * C) * (V.card : ℝ) ^ 3 := by ring
  linarith

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1
