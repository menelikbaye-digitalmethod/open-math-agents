import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1
import Mathlib
namespace OMAProof75795H2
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

lemma l4_ne {S : Finset ℝ²} {x y : ℝ²} (h : line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    x ≠ y := by
  rintro rfl
  have h4 := h.2
  rw [ncard_eq_filter] at h4
  have hsub : S.filter (fun q => q ∈ line[ℝ, x, x]) ⊆ {x} := by
    intro q hq
    have := (Finset.mem_filter.mp hq).2
    rw [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] at this
    exact Finset.mem_singleton.mpr this
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  omega

set_option maxHeartbeats 1600000 in
theorem main : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H2 := by
  intro S Q p a b d h5 hp ha hb hpa hboff hQS hQ
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ² → ℝ, ∀ x, L0 x = (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1 : ℝ² → ℝ, ∀ x, L1 x = (p 0 - a 0) * (x 1 - a 1) - (p 1 - a 1) * (x 0 - a 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L2 : ℝ² → ℝ, ∀ x, L2 x = (p 0 - b 0) * (x 1 - b 1) - (p 1 - b 1) * (x 0 - b 0) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ² → ℝ², ∀ x, φ x = WithLp.toLp 2 ![L1 x / L0 x, L2 x / L0 x] :=
    ⟨_, fun _ => rfl⟩
  have hφ0 : ∀ x, (φ x) 0 = L1 x / L0 x := fun x => by rw [hφ]; simp
  have hφ1 : ∀ x, (φ x) 1 = L2 x / L0 x := fun x => by rw [hφ]; simp
  have hab : a ≠ b := fun h => hboff (h ▸ right_mem_affineSpan_pair ℝ p a)
  have hΔ : L0 p ≠ 0 := by
    intro h
    apply hboff
    rw [mem_line_iff hpa]
    rw [hL0] at h
    linear_combination h
  have hL0a : L0 a = 0 := by rw [hL0]; ring
  have hL0b : L0 b = 0 := by rw [hL0]; ring
  have hL1a : L1 a = 0 := by rw [hL1]; ring
  have hL1p : L1 p = 0 := by rw [hL1]; ring
  have hL2p : L2 p = 0 := by rw [hL2]; ring
  have hL2b : L2 b = 0 := by rw [hL2]; ring
  have hφp : φ p = 0 := r2_ext (by rw [hφ0, hL1p]; simp) (by rw [hφ1, hL2p]; simp)
  -- projective identity
  have hid : ∀ u v w, L0 u ≠ 0 → L0 v ≠ 0 → L0 w ≠ 0 →
      L0 u * L0 v * L0 w * ((φ v 0 - φ u 0) * (φ w 1 - φ u 1) - (φ v 1 - φ u 1) * (φ w 0 - φ u 0)) = (L0 p) ^ 2 * ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) := by
    intro u v w hu hv hw
    rw [hφ0, hφ0, hφ0, hφ1, hφ1, hφ1]
    field_simp
    simp only [hL0, hL1, hL2]
    ring
  have hcolA : ∀ z s, L0 z * L1 s - L1 z * L0 s = L0 p * ((z 0 - a 0) * (s 1 - a 1) - (z 1 - a 1) * (s 0 - a 0)) := by
    intro z s; simp only [hL0, hL1]; ring
  have hcolB : ∀ z s, L0 z * L2 s - L2 z * L0 s = L0 p * ((z 0 - b 0) * (s 1 - b 1) - (z 1 - b 1) * (s 0 - b 0)) := by
    intro z s; simp only [hL0, hL2]; ring
  have hL0line : ∀ s, L0 s = 0 ↔ s ∈ line[ℝ, a, b] := by
    intro s
    rw [mem_line_iff hab, hL0]
  -- injectivity
  have hinj : ∀ u v, L0 u ≠ 0 → L0 v ≠ 0 → φ u = φ v → u = v := by
    intro u v hu hv he
    by_contra hne
    have hpos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
      by_contra hc
      push Not at hc
      have h0 : v 0 - u 0 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
      have h1 : v 1 - u 1 = 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
      exact hne (r2_ext (by linarith) (by linarith))
    have key : ∀ t : ℝ, t ≠ 0 →
        L0 (WithLp.toLp 2 ![u 0 - t * (v 1 - u 1), u 1 + t * (v 0 - u 0)]) ≠ 0 → False := by
      intro t ht hw
      obtain ⟨wt, hwt⟩ : ∃ wt : ℝ², wt = WithLp.toLp 2 ![u 0 - t * (v 1 - u 1), u 1 + t * (v 0 - u 0)] :=
        ⟨_, rfl⟩
      rw [← hwt] at hw
      have h := hid u v wt hu hv hw
      rw [he] at h
      simp only [sub_self, zero_mul, mul_zero, sub_zero] at h
      have hw0 : wt 0 = u 0 - t * (v 1 - u 1) := by rw [hwt]; simp
      have hw1 : wt 1 = u 1 + t * (v 0 - u 0) := by rw [hwt]; simp
      have hD : ((v 0 - u 0) * (wt 1 - u 1) - (v 1 - u 1) * (wt 0 - u 0)) = t * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by rw [hw0, hw1]; ring
      rw [hD] at h
      have : (L0 p) ^ 2 * (t * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hΔ) (mul_ne_zero ht hpos.ne')
      exact this h.symm
    have hlin : ∀ t : ℝ, L0 (WithLp.toLp 2 ![u 0 - t * (v 1 - u 1), u 1 + t * (v 0 - u 0)]) =
        L0 u + t * ((b 0 - a 0) * (v 0 - u 0) + (b 1 - a 1) * (v 1 - u 1)) := by
      intro t; simp only [hL0]; simp; ring
    by_cases h1 : L0 u + 1 * ((b 0 - a 0) * (v 0 - u 0) + (b 1 - a 1) * (v 1 - u 1)) = 0
    · apply key 2 two_ne_zero
      rw [hlin]
      intro h2
      apply hu
      linarith
    · exact key 1 one_ne_zero (by rw [hlin]; exact h1)
  -- the sets
  set S' := S.filter (fun s => L0 s ≠ 0) with hS'
  set C := S.filter (fun s => L0 s = 0) with hC
  set T := S'.image φ with hT
  have hS'mem : ∀ s ∈ S', s ∈ S ∧ L0 s ≠ 0 := fun s hs => Finset.mem_filter.mp hs
  have hinjS' : Set.InjOn φ (S' : Set ℝ²) := fun u hu v hv he =>
    hinj u v (hS'mem u hu).2 (hS'mem v hv).2 he
  have hTfilter : ∀ (P : ℝ² → Prop) [DecidablePred P], (T.filter P).card = (S'.filter (fun s => P (φ s))).card := by
    intro P _
    rw [hT, Finset.filter_image, Finset.card_image_of_injOn]
    exact hinjS'.mono (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
  have hTcard : T.card = S'.card := by rw [hT, Finset.card_image_of_injOn hinjS']
  have hCcard : C.card ≤ 4 := by
    apply cap5 h5
    intro u v w _ _ _ hu hv hw huv
    have hu' := hu; have hv' := hv; have hw' := hw
    rw [hL0] at hu' hv' hw'
    exact zero_D (-(b 1 - a 1)) (b 0 - a 0) ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)
      (by
        by_contra hc; push Not at hc
        exact hab (r2_ext (by linarith [hc.2]) (by linarith [hc.1])))
      u v w (by linear_combination hu') (by linear_combination hv') (by linear_combination hw')
  -- correspondence of lines
  have hcorr : ∀ u v w, L0 u ≠ 0 → L0 v ≠ 0 → L0 w ≠ 0 → u ≠ v →
      (w ∈ line[ℝ, u, v] ↔ φ w ∈ line[ℝ, φ u, φ v]) := by
    intro u v w hu hv hw huv
    have hφuv : φ u ≠ φ v := fun h => huv (hinj u v hu hv h)
    rw [mem_line_iff huv, mem_line_iff hφuv]
    have h := hid u v w hu hv hw
    have h3 : L0 u * L0 v * L0 w ≠ 0 := mul_ne_zero (mul_ne_zero hu hv) hw
    constructor
    · intro hD
      rw [hD, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h3
    · intro hD
      rw [hD, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero 2 hΔ)
  have htransfer : ∀ u v, u ∈ S → v ∈ S → line[ℝ, u, v] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (∀ s ∈ S, s ∈ line[ℝ, u, v] → L0 s ≠ 0) →
      line[ℝ, φ u, φ v] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    intro u v hu hv hL hgood
    have huv := l4_ne hL
    have hu0 := hgood u hu (left_mem_affineSpan_pair ℝ u v)
    have hv0 := hgood v hv (right_mem_affineSpan_pair ℝ u v)
    have huS' : u ∈ S' := Finset.mem_filter.mpr ⟨hu, hu0⟩
    have hvS' : v ∈ S' := Finset.mem_filter.mpr ⟨hv, hv0⟩
    refine ⟨⟨φ u, Finset.mem_coe.mpr (Finset.mem_image_of_mem φ huS'), φ v,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hvS'), fun h => huv (hinj u v hu0 hv0 h), rfl⟩, ?_⟩
    rw [ncard_eq_filter, hTfilter]
    have h4 := hL.2
    rw [ncard_eq_filter] at h4
    rw [← h4]
    congr 1
    ext s
    simp only [Finset.mem_filter, hS']
    constructor
    · rintro ⟨⟨hs, hs0⟩, hsl⟩
      exact ⟨hs, (hcorr u v s hu0 hv0 hs0 huv).mpr hsl⟩
    · rintro ⟨hs, hsl⟩
      have hs0 := hgood s hs hsl
      exact ⟨⟨hs, hs0⟩, (hcorr u v s hu0 hv0 hs0 huv).mp hsl⟩
  -- the column/row structure
  have hrowcap : ∀ (i : Fin 2) (c : ℝ), (T.filter (fun x => x i = c)).card ≤ 3 := by
    intro i c
    rw [hTfilter]
    fin_cases i
    · -- lines through a
      have hsub : S'.filter (fun s => (φ s) 0 = c) ⊆ (S.filter (fun s => L1 s - c * L0 s = 0)).erase a := by
        intro s hs
        obtain ⟨hsS', hsc⟩ := Finset.mem_filter.mp hs
        obtain ⟨hsS, hs0⟩ := hS'mem s hsS'
        refine Finset.mem_erase.mpr ⟨fun h => hs0 (h ▸ hL0a), Finset.mem_filter.mpr ⟨hsS, ?_⟩⟩
        rw [hφ0, div_eq_iff hs0] at hsc
        linarith
      have hcap : (S.filter (fun s => L1 s - c * L0 s = 0)).card ≤ 4 := by
        apply cap5 h5
        intro u v w _ _ _ hu hv hw huv
        rw [hL0, hL1] at hu hv hw
        refine zero_D (-(p 1 - a 1) + c * (b 1 - a 1)) ((p 0 - a 0) - c * (b 0 - a 0))
          ((p 1 - a 1) * a 0 - (p 0 - a 0) * a 1 - c * ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)) ?_
          u v w (by linear_combination hu) (by linear_combination hv) (by linear_combination hw)
        by_contra hc; push Not at hc
        apply hΔ
        rw [hL0]
        have e1 : p 1 - a 1 = c * (b 1 - a 1) := by linarith [hc.1]
        have e2 : p 0 - a 0 = c * (b 0 - a 0) := by linarith [hc.2]
        rw [e1, e2]; ring
      have haf : a ∈ S.filter (fun s => L1 s - c * L0 s = 0) :=
        Finset.mem_filter.mpr ⟨ha, by rw [hL1a, hL0a]; ring⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem haf] at this
      simp only [Fin.isValue, Fin.zero_eta] at this ⊢
      omega
    · have hsub : S'.filter (fun s => (φ s) 1 = c) ⊆ (S.filter (fun s => L2 s - c * L0 s = 0)).erase b := by
        intro s hs
        obtain ⟨hsS', hsc⟩ := Finset.mem_filter.mp hs
        obtain ⟨hsS, hs0⟩ := hS'mem s hsS'
        refine Finset.mem_erase.mpr ⟨fun h => hs0 (h ▸ hL0b), Finset.mem_filter.mpr ⟨hsS, ?_⟩⟩
        rw [hφ1, div_eq_iff hs0] at hsc
        linarith
      have hcap : (S.filter (fun s => L2 s - c * L0 s = 0)).card ≤ 4 := by
        apply cap5 h5
        intro u v w _ _ _ hu hv hw huv
        rw [hL0, hL2] at hu hv hw
        refine zero_D (-(p 1 - b 1) + c * (b 1 - a 1)) ((p 0 - b 0) - c * (b 0 - a 0))
          ((p 1 - b 1) * b 0 - (p 0 - b 0) * b 1 - c * ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)) ?_
          u v w (by linear_combination hu) (by linear_combination hv) (by linear_combination hw)
        by_contra hc; push Not at hc
        apply hΔ
        rw [hL0]
        have e1 : p 1 - b 1 = c * (b 1 - a 1) := by linarith [hc.1]
        have e2 : p 0 - b 0 = c * (b 0 - a 0) := by linarith [hc.2]
        have e3 : p 1 - a 1 = (c + 1) * (b 1 - a 1) := by linarith
        have e4 : p 0 - a 0 = (c + 1) * (b 0 - a 0) := by linarith
        rw [e3, e4]; ring
      have hbf : b ∈ S.filter (fun s => L2 s - c * L0 s = 0) :=
        Finset.mem_filter.mpr ⟨hb, by rw [hL2b, hL0b]; ring⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hbf] at this
      simp only [Fin.isValue, Fin.mk_one] at this ⊢
      omega
  have hT0 : (0 : ℝ²) ∈ T := by
    rw [← hφp]; exact Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨hp, hΔ⟩)
  have hT5 : NonCollinearFor 5 (T : Set ℝ²) := by
    intro G hGT hGfin hG5 hGcol
    have hG'card : (S'.filter (fun s => φ s ∈ G)).card = 5 := by
      have e1 : (T.filter (fun x => x ∈ G)).card = 5 := by
        rw [← hG5, ← Set.ncard_coe_finset]
        congr 1
        ext x
        simp only [Finset.coe_filter, Finset.mem_coe]
        exact ⟨fun h => h.2, fun h => ⟨hGT h, h⟩⟩
      rw [← e1, hTfilter]
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < (S'.filter (fun s => φ s ∈ G)).card by omega)
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    apply h5 ((S'.filter (fun s => φ s ∈ G) : Finset ℝ²) : Set ℝ²)
      (fun x hx => (hS'mem x (Finset.mem_filter.mp hx).1).1) (Finset.finite_toSet _)
      (by rw [Set.ncard_coe_finset, hG'card])
    apply (line_collinear u v).subset
    intro w hw
    have hw' := Finset.mem_filter.mp hw
    have hφuv : φ u ≠ φ v := fun h => huv (hinj u v (hS'mem u hu'.1).2 (hS'mem v hv'.1).2 h)
    have := hGcol.mem_affineSpan_of_mem_of_ne hu'.2 hv'.2 hw'.2 hφuv
    exact (hcorr u v w (hS'mem u hu'.1).2 (hS'mem v hv'.1).2 (hS'mem w hw'.1).2 huv).mpr this
  have hCne : ∀ c ∈ C, ∀ x, L0 x ≠ 0 → x ≠ c := by
    intro c hc x hx h
    rw [h] at hx
    exact hx (Finset.mem_filter.mp hc).2
  set Fp : ℝ² → Finset ℝ² := fun c => S.filter (fun x => x ∈ line[ℝ, p, c]) with hFp
  have hFpcard : ∀ c ∈ C, (Fp c).card ≤ 4 := fun c hc => line_cap4 h5 (hCne c hc p hΔ)
  have hFsum : ∀ F : ℝ² → Finset ℝ², (∀ c ∈ C, (F c).card ≤ 4) → (C.biUnion F).card ≤ 16 := by
    intro F hF
    have h1 := (Finset.card_biUnion_le (s := C) (t := F))
    have h2 : ∑ c ∈ C, (F c).card ≤ ∑ _c ∈ C, 4 := Finset.sum_le_sum hF
    rw [Finset.sum_const, smul_eq_mul] at h2
    have := hCcard
    nlinarith
  -- surviving marked points
  set Q' := Q.filter (fun z => L0 z ≠ 0 ∧ ∀ c ∈ C, c ∉ line[ℝ, p, z]) with hQ'
  have hQ'mem : ∀ z ∈ Q', z ∈ Q ∧ z ∈ S ∧ L0 z ≠ 0 ∧ ∀ c ∈ C, c ∉ line[ℝ, p, z] := fun z hz =>
    ⟨(Finset.mem_filter.mp hz).1, hQS (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  have hQloss : Q.card ≤ Q'.card + 20 := by
    have hsub : Q ⊆ Q' ∪ (C ∪ C.biUnion Fp) := by
      intro z hz
      by_cases hgood : L0 z ≠ 0 ∧ ∀ c ∈ C, c ∉ line[ℝ, p, z]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hgood⟩)
      · apply Finset.mem_union_right
        rw [not_and_or] at hgood
        rcases hgood with h | h
        · push Not at h
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQS hz, h⟩)
        · push Not at h
          obtain ⟨c, hc, hcl⟩ := h
          apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨c, hc, Finset.mem_filter.mpr ⟨hQS hz, ?_⟩⟩
          rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p z) hcl
            (hCne c hc p hΔ)]
          exact right_mem_affineSpan_pair ℝ p z
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le C (C.biUnion Fp)
    have h3 := hFsum Fp hFpcard
    have := hCcard
    omega
  set R := Q'.image φ with hR
  have hRcard : R.card = Q'.card := by
    rw [hR, Finset.card_image_of_injOn]
    intro u hu v hv h
    exact hinj u v (hQ'mem u hu).2.2.1 (hQ'mem v hv).2.2.1 h
  have hRT : R ⊆ T := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨-, hzS, hz0, -⟩ := hQ'mem z hz
    exact Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨hzS, hz0⟩)
  have hScard : S.card ≤ S'.card + C.card := by
    have hsub : S ⊆ S' ∪ C := by
      intro s hs
      by_cases h : L0 s = 0
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS'S : S'.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  -- pencil lines through a marked point
  have hpencil : ∀ z ∈ Q', ∀ (q : ℝ²) (Lq : ℝ² → ℝ), q ∈ S → L0 q = 0 →
      line[ℝ, q, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
      (∀ s, L0 s ≠ 0 → L0 z ≠ 0 → ((L0 z * Lq s - Lq z * L0 s = 0) ↔ s ∈ line[ℝ, q, z])) →
      (S'.filter (fun s => Lq s / L0 s = Lq z / L0 z)).card = 3 := by
    intro z hz q Lq hq hq0 hL hiff
    obtain ⟨-, hzS, hz0, -⟩ := hQ'mem z hz
    have hqz : q ≠ z := fun h => hz0 (h ▸ hq0)
    have e : S'.filter (fun s => Lq s / L0 s = Lq z / L0 z) = (S.filter (fun s => s ∈ line[ℝ, q, z])).erase q := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase, hS']
      constructor
      · rintro ⟨⟨hs, hs0⟩, hsq⟩
        refine ⟨fun h => hs0 (h ▸ hq0), hs, ?_⟩
        rw [div_eq_div_iff hs0 hz0] at hsq
        exact (hiff s hs0 hz0).mp (by linarith)
      · rintro ⟨hsq, hs, hsl⟩
        have hs0 : L0 s ≠ 0 := by
          intro h0
          have hsab := (hL0line s).mp h0
          have hqab := (hL0line q).mp hq0
          have e1 : line[ℝ, q, s] = line[ℝ, q, z] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ q z) hsl (Ne.symm hsq)
          have e2 : line[ℝ, q, s] = line[ℝ, a, b] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne hqab hsab (Ne.symm hsq)
          have hzab : z ∈ line[ℝ, a, b] := by
            rw [← e2, e1]; exact right_mem_affineSpan_pair ℝ q z
          exact hz0 ((hL0line z).mpr hzab)
        refine ⟨⟨hs, hs0⟩, ?_⟩
        rw [div_eq_div_iff hs0 hz0]
        have := (hiff s hs0 hz0).mpr hsl
        linarith
    rw [e, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hq, left_mem_affineSpan_pair ℝ q z⟩)]
    have h4 := hL.2
    rw [ncard_eq_filter] at h4
    rw [h4]
  refine ⟨T, R, hRT, by rw [hTcard]; exact hS'S, by rw [hTcard]; omega, by rw [hRcard]; exact hQloss,
    hT0, hT5, hrowcap, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hzQ, hzS, hz0, hzc⟩ := hQ'mem z hz
  obtain ⟨hLp, hLa, hLb, hdz⟩ := hQ z hzQ
  have hgoodp : ∀ s ∈ S, s ∈ line[ℝ, p, z] → L0 s ≠ 0 := by
    intro s hs hsl h0
    exact hzc s (Finset.mem_filter.mpr ⟨hs, h0⟩) hsl
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [hTfilter]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, hφ0]
      apply hpencil z hz a L1 ha hL0a hLa
      intro s hs0 hz0'
      rw [hcolA, mem_line_iff (fun h => hz0 (by rw [← h]; exact hL0a))]
      constructor
      · intro h; exact (mul_eq_zero.mp h).resolve_left hΔ
      · intro h; rw [h, mul_zero]
    · simp only [Fin.mk_one, Fin.isValue, hφ1]
      apply hpencil z hz b L2 hb hL0b hLb
      intro s hs0 hz0'
      rw [hcolB, mem_line_iff (fun h => hz0 (by rw [← h]; exact hL0b))]
      constructor
      · intro h; exact (mul_eq_zero.mp h).resolve_left hΔ
      · intro h; rw [h, mul_zero]
  · rw [← hφp]
    exact htransfer p z hp hzS hLp hgoodp
  · set Yz := S.filter (fun y => line[ℝ, p, y] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, y, z] ∈ linesWithPointsFor 4 (S : Set ℝ²)) with hYz
    set Yg := Yz.filter (fun y => L0 y ≠ 0 ∧ ∀ c ∈ C, c ∉ line[ℝ, p, y] ∧ c ∉ line[ℝ, y, z]) with hYg
    have hFzcard : ∀ c ∈ C, (S.filter (fun x => x ∈ line[ℝ, z, c])).card ≤ 4 := by
      intro c hc
      exact line_cap4 h5 (hCne c hc z hz0)
    have hloss : Yz.card ≤ Yg.card + 36 := by
      have hsub : Yz ⊆ Yg ∪ (C ∪ (C.biUnion Fp ∪ C.biUnion (fun c => S.filter (fun x => x ∈ line[ℝ, z, c])))) := by
        intro y hy
        obtain ⟨hyS, hy1, hy2⟩ := Finset.mem_filter.mp hy
        by_cases hgood : L0 y ≠ 0 ∧ ∀ c ∈ C, c ∉ line[ℝ, p, y] ∧ c ∉ line[ℝ, y, z]
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hgood⟩)
        · apply Finset.mem_union_right
          rw [not_and_or] at hgood
          rcases hgood with h | h
          · push Not at h
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyS, h⟩)
          · push Not at h
            obtain ⟨c, hc, hcl⟩ := h
            apply Finset.mem_union_right
            by_cases hcp : c ∈ line[ℝ, p, y]
            · apply Finset.mem_union_left
              rw [Finset.mem_biUnion]
              refine ⟨c, hc, Finset.mem_filter.mpr ⟨hyS, ?_⟩⟩
              rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p y) hcp
                (hCne c hc p hΔ)]
              exact right_mem_affineSpan_pair ℝ p y
            · apply Finset.mem_union_right
              rw [Finset.mem_biUnion]
              refine ⟨c, hc, Finset.mem_filter.mpr ⟨hyS, ?_⟩⟩
              rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ y z) (hcl hcp)
                (hCne c hc z hz0)]
              exact left_mem_affineSpan_pair ℝ y z
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le C (C.biUnion Fp ∪ C.biUnion (fun c => S.filter (fun x => x ∈ line[ℝ, z, c])))
      have h3 := Finset.card_union_le (C.biUnion Fp) (C.biUnion (fun c => S.filter (fun x => x ∈ line[ℝ, z, c])))
      have h4 := hFsum Fp hFpcard
      have h5' := hFsum (fun c => S.filter (fun x => x ∈ line[ℝ, z, c])) hFzcard
      have := hCcard
      omega
    have himg : Yg.image φ ⊆ T.filter (fun y => line[ℝ, (0 : ℝ²), y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        line[ℝ, y, φ z] ∈ linesWithPointsFor 4 (T : Set ℝ²)) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyYz, hy0, hyc⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyS, hy1, hy2⟩ := Finset.mem_filter.mp hyYz
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ (Finset.mem_filter.mpr ⟨hyS, hy0⟩), ?_, ?_⟩
      · rw [← hφp]
        refine htransfer p y hp hyS hy1 ?_
        intro s hs hsl h0
        exact (hyc s (Finset.mem_filter.mpr ⟨hs, h0⟩)).1 hsl
      · refine htransfer y z hyS hzS hy2 ?_
        intro s hs hsl h0
        exact (hyc s (Finset.mem_filter.mpr ⟨hs, h0⟩)).2 hsl
    have hYgcard : (Yg.image φ).card = Yg.card := by
      rw [Finset.card_image_of_injOn]
      intro u hu v hv h
      exact hinj u v (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1 h
    have h1 := Finset.card_le_card himg
    rw [hYgcard] at h1
    have h2 : (Yz.card : ℝ) ≤ Yg.card + 36 := by exact_mod_cast hloss
    have h3 : (Yg.card : ℝ) ≤ (T.filter (fun y => line[ℝ, (0 : ℝ²), y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        line[ℝ, y, φ z] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card := by exact_mod_cast h1
    linarith

end OMAProof75795H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1.H2 := OMAProof75795H2.main
