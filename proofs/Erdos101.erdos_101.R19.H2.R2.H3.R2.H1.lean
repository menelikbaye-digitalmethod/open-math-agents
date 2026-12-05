import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2
import Mathlib
namespace OMAProof78143H1
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma mem_line_iff {u v w : ℝ²} (h : u ≠ v) : w ∈ line[ℝ, u, v] ↔ ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lineMap_coord, lineMap_coord]; ring
  · intro hD
    have hne : u 0 ≠ v 0 ∨ u 1 ≠ v 1 := by
      by_contra hc; push Not at hc; exact h (r2_ext hc.1 hc.2)
    rcases hne with h0 | h1
    · have hne' : v 0 - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
      have hr : (w 0 - u 0) / (v 0 - u 0) * (v 0 - u 0) = w 0 - u 0 := div_mul_cancel₀ _ hne'
      refine ⟨(w 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]; linarith
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 1 - u 1) * hr - hD
    · have hne' : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
      have hr : (w 1 - u 1) / (v 1 - u 1) * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hne'
      refine ⟨(w 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
      · rw [lineMap_coord]
        apply mul_right_cancel₀ hne'
        linear_combination (v 0 - u 0) * hr + hD
      · rw [lineMap_coord]; linarith

lemma line_collinear (u v : ℝ²) : Collinear ℝ (line[ℝ, u, v] : Set ℝ²) := by
  rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ u v)]
  refine ⟨v -ᵥ u, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩

lemma cap5 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) (P : ℝ² → Prop) [DecidablePred P]
    (hP : ∀ u v w, u ∈ S → v ∈ S → w ∈ S → P u → P v → P w → u ≠ v → ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0) :
    (S.filter P).card ≤ 4 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter P).card by omega)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
  have hGS : ∀ x ∈ G, x ∈ S ∧ P x := fun x hx => Finset.mem_filter.mp (hG hx)
  apply hS (G : Set ℝ²) (fun x hx => (hGS x hx).1) G.finite_toSet (by rw [Set.ncard_coe_finset, hG5])
  apply (line_collinear u v).subset
  intro w hw
  exact (mem_line_iff huv).mpr (hP u v w (hGS u hu).1 (hGS v hv).1 (hGS w hw).1 (hGS u hu).2
    (hGS v hv).2 (hGS w hw).2 huv)

lemma zero_D (α β γ : ℝ) (hab : α ≠ 0 ∨ β ≠ 0) (u v w : ℝ²) (hu : α * u 0 + β * u 1 + γ = 0)
    (hv : α * v 0 + β * v 1 + γ = 0) (hw : α * w 0 + β * w 1 + γ = 0) : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
  have e1 : α * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (w 1 - u 1) * (hv - hu) - (v 1 - u 1) * (hw - hu)
  have e2 : β * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) = 0 := by
    linear_combination (v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)
  rcases hab with h | h
  · exact (mul_eq_zero.mp e1).resolve_left h
  · exact (mul_eq_zero.mp e2).resolve_left h

lemma line_D {u v x y z : ℝ²} (huv : u ≠ v) (hx : x ∈ line[ℝ, u, v]) (hy : y ∈ line[ℝ, u, v])
    (hz : z ∈ line[ℝ, u, v]) (hxy : x ≠ y) : ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) = 0 := by
  have e : line[ℝ, x, y] = line[ℝ, u, v] := affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  rw [← e] at hz
  exact (mem_line_iff hxy).mp hz

lemma line_cap4 {S : Finset ℝ²} (hS : NonCollinearFor 5 (S : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (S.filter (fun x => x ∈ line[ℝ, u, v])).card ≤ 4 :=
  cap5 hS _ (fun x y z _ _ _ hx hy hz hxy => line_D huv hx hy hz hxy)

lemma ncard_eq_filter (L : AffineSubspace ℝ ℝ²) (X : Finset ℝ²) :
    ((L : Set ℝ²) ∩ (X : Set ℝ²)).ncard = (X.filter (fun p => p ∈ L)).card := by
  have e : ((L : Set ℝ²) ∩ (X : Set ℝ²)) = ((X.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [e, Set.ncard_coe_finset]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma card_image_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (E : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y ↔ g x = g y) :
    (E.image f).card = (E.image g).card := by
  apply Finset.card_bij (fun b hb => g (Finset.mem_image.mp hb).choose)
  · intro b hb
    exact Finset.mem_image_of_mem g (Finset.mem_image.mp hb).choose_spec.1
  · intro b1 hb1 b2 hb2 heq
    have s1 := (Finset.mem_image.mp hb1).choose_spec
    have s2 := (Finset.mem_image.mp hb2).choose_spec
    rw [← s1.2, ← s2.2]
    exact (h _ s1.1 _ s2.1).mpr heq
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    refine ⟨f y, Finset.mem_image_of_mem f hy, ?_⟩
    have s := (Finset.mem_image.mp (Finset.mem_image_of_mem f hy)).choose_spec
    exact (h _ s.1 _ hy).mp s.2

lemma noncol_facts {p x y : ℝ²} (h : ¬ Collinear ℝ ({p, x, y} : Set ℝ²)) :
    x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ p ∉ line[ℝ, x, y] ∧
      (x 0 - p 0) * (y 1 - p 1) - (x 1 - p 1) * (y 0 - p 0) ≠ 0 := by
  have hxp : x ≠ p := by
    rintro rfl
    apply h
    have : ({x, x, y} : Set ℝ²) = {x, y} := by simp
    rw [this]; exact collinear_pair ℝ x y
  have hyp : y ≠ p := by
    rintro rfl
    apply h
    have : ({y, x, y} : Set ℝ²) = {y, x} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [this]; exact collinear_pair ℝ y x
  have hxy : x ≠ y := by
    rintro rfl
    apply h
    have : ({p, x, x} : Set ℝ²) = {p, x} := by simp
    rw [this]; exact collinear_pair ℝ p x
  refine ⟨hxp, hyp, hxy, ?_, ?_⟩
  · intro hp
    apply h
    apply (line_collinear x y).subset
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hp
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
  · intro hD
    apply h
    apply (line_collinear p x).subset
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact (mem_line_iff (Ne.symm hxp)).mpr hD

theorem main : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2.H1 := by
  intro S p hp h5 E hES hE
  obtain ⟨A, hA⟩ : ∃ A : ℝ² → ℝ, ∀ q, A q = q 0 - p 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ∉ ((S.erase p).filter (fun q => A q ≠ 0)).image
      (fun q => -(q 1 - p 1) / A q) := Infinite.exists_notMem_finset _
  obtain ⟨Yf, hYf⟩ : ∃ Yf : ℝ² → ℝ, ∀ q, Yf q = q 1 - p 1 + s * A q := ⟨_, fun _ => rfl⟩
  have hYne : ∀ q ∈ S.erase p, Yf q ≠ 0 := by
    intro q hq h
    obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq
    rw [hYf] at h
    by_cases hA0 : A q = 0
    · rw [hA0, mul_zero, add_zero] at h
      rw [hA] at hA0
      exact hqp (r2_ext (by linarith) (by linarith))
    · apply hs
      refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hA0⟩, ?_⟩
      rw [div_eq_iff hA0]
      linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ² → ℝ × ℝ, ∀ q, τ q = (A q / Yf q, 1 / Yf q) := ⟨_, fun _ => rfl⟩
  have hτinj : Set.InjOn τ ((S.erase p : Finset ℝ²) : Set ℝ²) := by
    intro q hq r hr h
    have hq' := Finset.mem_coe.mp hq
    have hr' := Finset.mem_coe.mp hr
    rw [hτ, hτ] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hY : Yf q = Yf r := by
      rw [one_div, one_div] at h2
      exact inv_inj.mp h2
    rw [hY] at h1
    have hAe : A q = A r := by
      have h' : A q / Yf r * Yf r = A r / Yf r * Yf r := by rw [h1]
      rwa [div_mul_cancel₀ _ (hYne r hr'), div_mul_cancel₀ _ (hYne r hr')] at h'
    rw [hA, hA] at hAe
    rw [hYf, hYf, hA, hA] at hY
    exact r2_ext (by linarith) (by rw [hAe] at hY; linarith)
  -- columns are lines through p
  have hcol : ∀ q ∈ S.erase p, ∀ r ∈ S.erase p, ((τ q).1 = (τ r).1 ↔ q ∈ line[ℝ, p, r]) := by
    intro q hq r hr
    rw [mem_line_iff (Ne.symm (Finset.mem_erase.mp hr).1), hτ, hτ]
    dsimp only
    rw [div_eq_div_iff (hYne q hq) (hYne r hr)]
    have e : (r 0 - p 0) * (q 1 - p 1) - (r 1 - p 1) * (q 0 - p 0) = A r * Yf q - Yf r * A q := by
      rw [hA, hA, hYf, hYf, hA, hA]; ring
    rw [e]
    constructor <;> intro h <;> linarith
  -- lines in the chart
  have hon : ∀ w ∈ S.erase p, ∀ c1 c2 : ℝ, ((τ w).2 = c1 * (τ w).1 + c2 ↔ c1 * A w + c2 * Yf w = 1) := by
    intro w hw c1 c2
    have hY := hYne w hw
    rw [hτ]
    simp only
    rw [show c1 * (A w / Yf w) + c2 = (c1 * A w + c2 * Yf w) / Yf w by field_simp, div_left_inj' hY]
    exact eq_comm
  have htrans : ∀ (Q : ℝ × ℝ → Prop) (R : ℝ² → Prop), (∀ q ∈ S.erase p, Q (τ q) ↔ R q) →
      (((S.erase p).image τ).filter Q).card = ((S.erase p).filter R).card := by
    intro Q R hQR
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · congr 1
      exact Finset.filter_congr (fun u hu => hQR u hu)
    · intro u hu v hv h
      exact hτinj (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1)
        (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1) h
  -- the marked lines
  have hEf : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S := fun e he => Finset.mem_product.mp (hES he)
  obtain ⟨dt, hdt⟩ : ∃ dt : ℝ² × ℝ² → ℝ, ∀ e, dt e = A e.1 * Yf e.2 - A e.2 * Yf e.1 := ⟨_, fun _ => rfl⟩
  have hdtne : ∀ e ∈ E, dt e ≠ 0 := by
    intro e he
    have := (noncol_facts (hE e he).1).2.2.2.2
    rw [hdt]
    have e' : A e.1 * Yf e.2 - A e.2 * Yf e.1 =
        (e.1 0 - p 0) * (e.2 1 - p 1) - (e.1 1 - p 1) * (e.2 0 - p 0) := by
      rw [hA, hA, hYf, hYf, hA, hA]; ring
    rw [e']; exact this
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ² × ℝ² → ℝ × ℝ, ∀ e, κ e = ((Yf e.2 - Yf e.1) / dt e, (A e.1 - A e.2) / dt e) :=
    ⟨_, fun _ => rfl⟩
  have hC : ∀ e ∈ E, ∀ w : ℝ², (w ∈ line[ℝ, e.1, e.2] ↔ (κ e).1 * A w + (κ e).2 * Yf w = 1) := by
    intro e he w
    have hd := hdtne e he
    have hxy := (noncol_facts (hE e he).1).2.2.1
    have hα : (κ e).1 * dt e = Yf e.2 - Yf e.1 := by rw [hκ]; exact div_mul_cancel₀ _ hd
    have hβ : (κ e).2 * dt e = A e.1 - A e.2 := by rw [hκ]; exact div_mul_cancel₀ _ hd
    rw [mem_line_iff hxy]
    have key : (e.2 0 - e.1 0) * (w 1 - e.1 1) - (e.2 1 - e.1 1) * (w 0 - e.1 0) =
        -dt e * ((κ e).1 * A w + (κ e).2 * Yf w - 1) := by
      simp only [hdt, hYf, hA] at hα hβ ⊢
      linear_combination (w 0 - p 0) * hα + (w 1 - p 1 + s * (w 0 - p 0)) * hβ
    rw [key]
    constructor
    · intro h
      have := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hd)
      linarith
    · intro h
      rw [h, sub_self, mul_zero]
  have huniq : ∀ e ∈ E, ∀ c1 c2 : ℝ, c1 * A e.1 + c2 * Yf e.1 = 1 → c1 * A e.2 + c2 * Yf e.2 = 1 →
      (c1, c2) = κ e := by
    intro e he c1 c2 h1 h2
    have hd := hdtne e he
    rw [hκ]
    refine Prod.ext ?_ ?_
    · show c1 = (Yf e.2 - Yf e.1) / dt e
      rw [eq_div_iff hd, hdt]
      linear_combination Yf e.2 * h1 - Yf e.1 * h2
    · show c2 = (A e.1 - A e.2) / dt e
      rw [eq_div_iff hd, hdt]
      linear_combination A e.1 * h2 - A e.2 * h1
  have hκline : ∀ x ∈ E, ∀ y ∈ E, κ x = κ y ↔ line[ℝ, x.1, x.2] = line[ℝ, y.1, y.2] := by
    intro x hx y hy
    have hyy := (noncol_facts (hE y hy).1).2.2.1
    constructor
    · intro h
      have m1 := (hC y hy y.1).mp (left_mem_affineSpan_pair ℝ _ _)
      have m2 := (hC y hy y.2).mp (right_mem_affineSpan_pair ℝ _ _)
      rw [← h] at m1 m2
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne ((hC x hx y.1).mpr m1)
        ((hC x hx y.2).mpr m2) hyy).symm
    · intro h
      have m1 : y.1 ∈ line[ℝ, x.1, x.2] := by rw [h]; exact left_mem_affineSpan_pair ℝ _ _
      have m2 : y.2 ∈ line[ℝ, x.1, x.2] := by rw [h]; exact right_mem_affineSpan_pair ℝ _ _
      exact huniq y hy _ _ ((hC x hx _).mp m1) ((hC x hx _).mp m2)
  have hSe : ∀ e ∈ E, e.1 ∈ S.erase p ∧ e.2 ∈ S.erase p := by
    intro e he
    obtain ⟨h1, h2, -⟩ := noncol_facts (hE e he).1
    exact ⟨Finset.mem_erase.mpr ⟨h1, (hEf e he).1⟩, Finset.mem_erase.mpr ⟨h2, (hEf e he).2⟩⟩
  -- full columns
  have hfull : ∀ r ∈ S.erase p, line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      ((((S.erase p).image τ)).filter (fun q => q.1 = (τ r).1)).card = 3 := by
    intro r hr h4
    rw [htrans _ (fun q => q ∈ line[ℝ, p, r]) (fun q hq => hcol q hq r hr), Finset.filter_erase,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ _ _⟩),
      l4_four h4]
  refine ⟨(S.erase p).image τ, E.image κ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hτinj, Finset.card_erase_of_mem hp]
    have : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  · exact card_image_congr E κ (fun e => line[ℝ, e.1, e.2]) hκline
  · intro x
    by_cases hx : ∃ r ∈ S.erase p, (τ r).1 = x
    · obtain ⟨r, hr, rfl⟩ := hx
      rw [htrans _ (fun q => q ∈ line[ℝ, p, r]) (fun q hq => hcol q hq r hr), Finset.filter_erase,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, left_mem_affineSpan_pair ℝ _ _⟩)]
      have h4 : (Finset.filter (Membership.mem line[ℝ, p, r]) S).card ≤ 4 :=
        line_cap4 h5 (Ne.symm (Finset.mem_erase.mp hr).1)
      omega
    · push Not at hx
      rw [htrans _ (fun _ => False) (fun q hq => by simp only [iff_false]; exact hx q hq)]
      simp
  · intro a b
    rw [htrans _ (fun q => a * A q + b * Yf q = 1) (fun q hq => hon q hq a b)]
    refine le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset p S))) ?_
    by_cases hab : a + b * s ≠ 0 ∨ b ≠ 0
    · apply cap5 h5
      intro u v w _ _ _ hu hv hw _
      have conv : ∀ q, a * A q + b * Yf q = 1 →
          (a + b * s) * q 0 + b * q 1 + (-(a + b * s) * p 0 - b * p 1 - 1) = 0 := by
        intro q hq
        rw [hA, hYf, hA] at hq
        linear_combination hq
      exact zero_D _ _ _ hab u v w (conv u hu) (conv v hv) (conv w hw)
    · push Not at hab
      have hb : b = 0 := hab.2
      have ha0 : a = 0 := by have := hab.1; rw [hb, zero_mul, add_zero] at this; exact this
      have : S.filter (fun q => a * A q + b * Yf q = 1) = ∅ := by
        apply Finset.filter_false_of_mem
        intro q _
        rw [ha0, hb]; norm_num
      rw [this]; simp
  · intro l hl
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hL1, hL2, hL3⟩ := (hE e he).2
    obtain ⟨h1, h2, hxy, hpn, -⟩ := noncol_facts (hE e he).1
    obtain ⟨he1, he2⟩ := hSe e he
    have hR : ∀ q ∈ S.erase p, ((τ q).2 = (κ e).1 * (τ q).1 + (κ e).2 ↔ q ∈ line[ℝ, e.1, e.2]) := by
      intro q hq; exact (hon q hq _ _).trans (hC e he q).symm
    refine ⟨?_, ?_⟩
    · rw [htrans _ (fun q => q ∈ line[ℝ, e.1, e.2]) hR, Finset.filter_erase,
        Finset.erase_eq_of_notMem (fun h => hpn (Finset.mem_filter.mp h).2), l4_four hL3]
    · set F := ((S.erase p).image τ).filter (fun q => q.2 = (κ e).1 * q.1 + (κ e).2 ∧
          (((S.erase p).image τ).filter (fun r => r.1 = q.1)).card = 3) with hF
      have m1 : τ e.1 ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem τ he1,
          (hR e.1 he1).mpr (left_mem_affineSpan_pair ℝ _ _), hfull e.1 he1 hL1⟩
      have m2 : τ e.2 ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem τ he2,
          (hR e.2 he2).mpr (right_mem_affineSpan_pair ℝ _ _), hfull e.2 he2 hL2⟩
      have hne : τ e.1 ≠ τ e.2 := fun h => hxy (hτinj (Finset.mem_coe.mpr he1) (Finset.mem_coe.mpr he2) h)
      have hsub : ({τ e.1, τ e.2} : Finset (ℝ × ℝ)) ⊆ F := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact m1
        · exact m2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this
      exact this

end OMAProof78143H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2.H1 := OMAProof78143H1.main
