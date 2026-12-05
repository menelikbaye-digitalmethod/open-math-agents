import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7

/-! Transfer the finite sample and obtain one high crossing per critical value. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1

open Arxiv.«2607.27197» Filter MeasureTheory Set
open scoped BigOperators Topology

private theorem crossing_on_right (f : ℝ → ℝ) {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioc a b))
    (hlim : Tendsto f (𝓝[Ioi a] a) atTop) (hL : f b < L) :
    ∃ x ∈ Ioo a b, f x = L := by
  have hhigh : ∀ᶠ x in 𝓝[Ioi a] a, L < f x :=
    hlim.eventually (eventually_gt_atTop L)
  have hbelow : ∀ᶠ x in 𝓝[Ioi a] a, x < b :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hab)
  have habove : ∀ᶠ x in 𝓝[Ioi a] a, a < x := self_mem_nhdsWithin
  obtain ⟨y, hyHigh, hyBelow, hyAbove⟩ := (hhigh.and (hbelow.and habove)).exists
  have hclosed : ContinuousOn f (Icc y b) :=
    hcont.mono (fun _ hx => ⟨hyAbove.trans_le hx.1, hx.2⟩)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hyBelow.le hclosed
    (show L ∈ Icc (f b) (f y) from ⟨hL.le, hyHigh.le⟩)
  have hxb : x < b := lt_of_le_of_ne hx.2 (fun h => hL.ne (h ▸ hfx))
  exact ⟨x, ⟨hyAbove.trans_le hx.1, hxb⟩, hfx⟩

/-- A finite Morse sample is dominated by a sample with distinct critical values
in nonneutral data with only Morse equilibria. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q₀ : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a₀ → (∀ j, q₀ j ≠ 0) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ nondegenerateEquilibria q₀ a₀) →
      ∃ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
        Function.Injective a ∧ (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧
        (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) ∧
        Set.InjOn (potential q a) (equilibria q a) ∧
        ∃ S : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ S, x ∈ equilibria q a) ∧
          T.card ≤ S.card

/-- Right of each critical value, the third derivative has a continuous branch
that tends to positive infinity at the critical value. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    let f := deriv (deriv (deriv I))
    ∀ x ∈ equilibria q a, ∃ b : ℝ, potential q a x < b ∧
      ContinuousOn f (Ioc (potential q a x) b) ∧
      Tendsto f (𝓝[Ioi (potential q a x)] (potential q a x)) atTop

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7.H1 := by
  classical
  intro hTransfer hPeak n hn q₀ a₀ ha₀ hq₀ T hT
  obtain ⟨q, a, ha, hq, htotal, hmorse, hdistinct, S, hS, hsize⟩ :=
    hTransfer n hn q₀ a₀ ha₀ hq₀ T hT
  refine ⟨q, a, ha, hq, htotal, hmorse, hdistinct, ?_⟩
  let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
    let u := potential q a x
    let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
    if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
  let f := deriv (deriv (deriv I))
  change ∃ L : ℝ, ∀ M : ℝ, L < M → (T.card : ℕ∞) ≤ ({t : ℝ | f t = M}).encard
  let P := S.image (potential q a)
  have hPcard : P.card = S.card := Finset.card_image_of_injOn (fun _ hx _ hy h => hdistinct
    (hS _ hx) (hS _ hy) h)
  have hb (c : P) : ∃ b : ℝ, (c : ℝ) < b ∧ ContinuousOn f (Ioc c b) ∧
      Tendsto f (𝓝[Ioi (c : ℝ)] (c : ℝ)) atTop := by
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp c.property
    have hp := hPeak n hn q a ha hq htotal hmorse hdistinct x (hS x hx)
    rw [← heq]
    exact hp
  choose endpoint hlt hcont hlim using hb
  let candidates (c : P) := insert (endpoint c) (P.filter fun d => (c : ℝ) < d)
  have hne (c : P) : (candidates c).Nonempty := ⟨endpoint c, Finset.mem_insert_self _ _⟩
  let right (c : P) := (candidates c).min' (hne c)
  have hrmem (c : P) : right c ∈ candidates c := Finset.min'_mem _ _
  have hrlt (c : P) : (c : ℝ) < right c := by
    rcases Finset.mem_insert.mp (hrmem c) with h | h
    · exact h.symm ▸ hlt c
    · exact (Finset.mem_filter.mp h).2
  have hrle (c : P) : right c ≤ endpoint c :=
    Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hsep (c d : P) (h : (c : ℝ) < (d : ℝ)) : right c ≤ (d : ℝ) :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨d.property, h⟩))
  let L := ∑ c : P, |f (right c)|
  refine ⟨L, ?_⟩
  intro M hM
  have hlow (c : P) : f (right c) < M :=
    ((le_abs_self _).trans (Finset.single_le_sum
      (fun d _ => abs_nonneg (f (right d))) (Finset.mem_univ c))).trans_lt hM
  have hx (c : P) : ∃ x ∈ Ioo (c : ℝ) (right c), f x = M :=
    crossing_on_right f (hrlt c)
      ((hcont c).mono (fun _ hz => ⟨hz.1, hz.2.trans (hrle c)⟩)) (hlim c) (hlow c)
  choose cross hcross heq using hx
  have hinj : Function.Injective cross := by
    intro c d h
    apply Subtype.ext
    rcases lt_trichotomy (c : ℝ) (d : ℝ) with hcd | hcd | hdc
    · exact False.elim ((not_lt_of_ge (hsep c d hcd))
        (((hcross d).1.trans_le h.symm.le).trans (hcross c).2))
    · exact hcd
    · exact False.elim ((not_lt_of_ge (hsep d c hdc))
        (((hcross c).1.trans_le h.le).trans (hcross d).2))
  let X : Finset ℝ := Finset.univ.image cross
  have hX : (X : Set ℝ) ⊆ {t : ℝ | f t = M} := by
    intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact heq c
  have hXcard : X.card = S.card := by
    rw [show X = Finset.univ.image cross from rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_coe, hPcard]
  have hcount := Set.encard_mono hX
  rw [Set.encard_coe_eq_coe_finsetCard, hXcard] at hcount
  exact (by exact_mod_cast hsize : (T.card : ℕ∞) ≤ S.card).trans hcount

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1
