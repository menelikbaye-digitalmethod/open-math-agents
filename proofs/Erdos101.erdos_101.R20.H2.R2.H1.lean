import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2
import Mathlib

/-! Capped normalization for locally quadratic heights and the four-point-line degree. -/

-- Step Erdos101.erdos_101.R20.H2.R2.H1
-- Credit: @ubuwaits
-- The rank_geom argument is from GitHub PR 64762.

-- Erdos101FiniteClusterCap
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry Filter
open scoped Classical Topology
def wedge (v w : ℝ²) : ℝ := v 0 * w 1 - v 1 * w 0
private theorem exists_smul_of_wedge_zero {v w : ℝ²} (hv : v ≠ 0) (h : wedge v w = 0) :
    ∃ s : ℝ, w = s • v := by
  unfold wedge at h
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have hw : w 0 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left h1
    refine ⟨w 1 / v 1, ?_⟩
    ext i
    fin_cases i
    · change w 0 = w 1 / v 1 * v 0
      simp [h0, hw]
    · change w 1 = w 1 / v 1 * v 1
      field_simp
  · refine ⟨w 0 / v 0, ?_⟩
    ext i
    fin_cases i
    · change w 0 = w 0 / v 0 * v 0
      field_simp
    · change w 1 = w 0 / v 0 * v 1
      field_simp
      linarith only [h]
private theorem wedge_smul (a b : ℝ) (v w : ℝ²) :
    wedge (a • v) (b • w) = a * b * wedge v w := by
  change (a * v 0) * (b * w 1) - (a * v 1) * (b * w 0) = a * b * _
  unfold wedge
  ring
private theorem wedge_of_collinear {σ : Type*} {x : σ → ℝ²}
    (h : Collinear ℝ (Set.range x)) (i j k l : σ) :
    wedge (x i - x j) (x k - x l) = 0 := by
  obtain ⟨p,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mp h
  choose a ha using fun i => hv (x i) (Set.mem_range_self i)
  have diff (r s : σ) : x r - x s = (a r - a s) • v := by
    rw [ha r, ha s, sub_smul]
    simp [vadd_eq_add]
  rw [diff i j, diff k l, wedge_smul]
  simp [wedge, mul_comm]
private theorem collinear_of_parallel {x : Fin 5 → ℝ²} (inj : Function.Injective x)
    (h : ∀ i j k l, wedge (x i - x j) (x k - x l) = 0) : Collinear ℝ (Set.range x) := by
  refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr ⟨x 0, x 1 - x 0, ?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨t, ht⟩ := exists_smul_of_wedge_zero (sub_ne_zero.mpr (inj.ne (by decide : (1 : Fin 5) ≠ 0)))
    (h 1 0 i 0)
  exact ⟨t, by simpa only [vadd_eq_add] using sub_eq_iff_eq_add.mp ht⟩
def leading {ι : Type*} (c z : ι → ℝ²) (i j : ι) : ℝ² :=
  if c i = c j then z i - z j else c i - c j
def position {ι : Type*} (c : ι → ℝ²) (u : ℝ → ι → ℝ²) (ε : ℝ) (i : ι) : ℝ² :=
  c i + ε • u ε i
private def actualDiff {ι : Type*} (c : ι → ℝ²) (u : ℝ → ι → ℝ²) (ε : ℝ) (i j : ι) : ℝ² :=
  if c i = c j then u ε i - u ε j else position c u ε i - position c u ε j
private theorem actualDiff_smul {ι : Type*} (c : ι → ℝ²) (u : ℝ → ι → ℝ²)
    {ε : ℝ} (hε : 0 < ε) (i j : ι) :
    ∃ a : ℝ, actualDiff c u ε i j = a • (position c u ε i - position c u ε j) := by
  by_cases same : c i = c j
  · refine ⟨ε⁻¹, ?_⟩
    simp [actualDiff, same, position, ← smul_sub, smul_smul, hε.ne']
  · exact ⟨1, by simp [actualDiff, same]⟩
private theorem position_tendsto {ι : Type*} {c z : ι → ℝ²} {u : ℝ → ι → ℝ²}
    (lim : ∀ i, Tendsto (fun ε => u ε i) (𝓝[>] 0) (𝓝 (z i))) (i : ι) :
    Tendsto (fun ε => position c u ε i) (𝓝[>] 0) (𝓝 (c i)) := by
  have scale : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa [position] using (tendsto_const_nhds (x := c i)).add (scale.smul (lim i))
private theorem actualDiff_tendsto {ι : Type*} {c z : ι → ℝ²} {u : ℝ → ι → ℝ²}
    (lim : ∀ i, Tendsto (fun ε => u ε i) (𝓝[>] 0) (𝓝 (z i))) (i j : ι) :
    Tendsto (fun ε => actualDiff c u ε i j) (𝓝[>] 0) (𝓝 (leading c z i j)) := by
  by_cases same : c i = c j
  · simpa [actualDiff, leading, same] using (lim i).sub (lim j)
  · simpa [actualDiff, leading, same] using
      (position_tendsto (c := c) lim i).sub (position_tendsto (c := c) lim j)
private theorem wedge_tendsto {X : Type*} {l : Filter X} {f g : X → ℝ²} {a b : ℝ²}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => wedge (f x) (g x)) l (𝓝 (wedge a b)) := by
  have cf (i : Fin 2) (p : ℝ²) : Tendsto (fun v : ℝ² => v i) (𝓝 p) (𝓝 (p i)) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i).tendsto p
  exact (((cf 0 a).comp hf).mul ((cf 1 b).comp hg)).sub
    (((cf 1 a).comp hf).mul ((cf 0 b).comp hg))
private theorem cap_of_five {ι : Type*} (x : ι → ℝ²)
    (test : ∀ f : Fin 5 ↪ ι, ¬ Collinear ℝ (Set.range (x ∘ f))) :
    NonCollinearFor 5 (Set.range x) := by
  intro U hU hfin hcard col
  let : Fintype U := hfin.fintype
  have card : Fintype.card U = 5 := (Set.fintypeCard_eq_ncard (s := U)).trans hcard
  let e : Fin 5 ≃ U := (Fintype.equivFinOfCardEq card).symm
  choose f hf using fun i : Fin 5 => hU (e i).property
  have inj : Function.Injective f := by
    intro i j eq
    apply e.injective
    exact Subtype.ext ((hf i).symm.trans ((congrArg x eq).trans (hf j)))
  apply test ⟨f,inj⟩ (col.subset ?_)
  rintro _ ⟨i,rfl⟩
  change x (f i) ∈ U
  rw [hf i]
  exact (e i).property
theorem eventually_cap_of_leading {ι : Type*} [Finite ι] (c z : ι → ℝ²)
    (u : ℝ → ι → ℝ²) (lim : ∀ i, Tendsto (fun ε => u ε i) (𝓝[>] 0) (𝓝 (z i)))
    (distinct : ∀ i j, c i = c j → z i = z j → i = j)
    (test : ∀ f : Fin 5 ↪ ι, ∃ i j k l, wedge (leading c z (f i) (f j))
      (leading c z (f k) (f l)) ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Function.Injective (position c u ε) ∧
      NonCollinearFor 5 (Set.range (position c u ε)) := by
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have sep (i j : ι) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), position c u ε i = position c u ε j → i = j := by
    by_cases eq : i = j
    · exact Eventually.of_forall (fun _ _ => eq)
    have ne : leading c z i j ≠ 0 := by
      by_cases same : c i = c j
      · simpa [leading,same] using (sub_ne_zero.mpr fun h => eq (distinct i j same h))
      · simpa only [leading,if_neg same] using sub_ne_zero.mpr same
    filter_upwards [(actualDiff_tendsto (c := c) lim i j).eventually_ne ne, pos] with ε h hε
    obtain ⟨a,ha⟩ := actualDiff_smul c u hε i j
    intro meet
    exact (h (by simp [ha,meet])).elim
  have safe (f : Fin 5 ↪ ι) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ Collinear ℝ (Set.range (position c u ε ∘ f)) := by
    obtain ⟨i,j,k,l,h⟩ := test f
    have conv := wedge_tendsto (actualDiff_tendsto (c := c) lim (f i) (f j))
      (actualDiff_tendsto (c := c) lim (f k) (f l))
    filter_upwards [conv.eventually_ne h, pos] with ε hε he col
    obtain ⟨a,ha⟩ := actualDiff_smul c u he (f i) (f j)
    obtain ⟨b,hb⟩ := actualDiff_smul c u he (f k) (f l)
    apply hε
    rw [ha,hb,wedge_smul]
    have zero := wedge_of_collinear col i j k l
    simpa only [Function.comp_apply,zero,mul_zero] using congrArg (fun t : ℝ => a*b*t) zero
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (sep i),
    eventually_all.mpr safe] with ε hinj hcap
  exact ⟨fun _ _ h => hinj _ _ h, cap_of_five _ hcap⟩
private theorem no_five {S : Set ℝ²} (cap : NonCollinearFor 5 S) (f : Fin 5 → ℝ²)
    (inj : Function.Injective f) (sub : ∀ i, f i ∈ S) : ¬ Collinear ℝ (Set.range f) := by
  exact cap _ (Set.range_subset_iff.mpr sub) (Set.finite_range _)
    (by simpa using Set.ncard_range_of_injective inj)
structure MixedChordControl {ι : Type*} [Fintype ι] (c z : ι → ℝ²) : Prop where
  inside : ∀ i j k, i ≠ j → c j = c i → c k ≠ c i →
    wedge (z j - z i) (c k - c i) = 0 →
    (Finset.univ.filter (fun w => c w = c i ∧ wedge (z j - z i) (z w - z i) = 0)).card ≤ 3
  outside : ∀ i j k, i ≠ j → c j = c i → c k ≠ c i →
    wedge (z j - z i) (c k - c i) = 0 →
    ∀ w, c w ≠ c i → wedge (z j - z i) (c w - c i) = 0 → w = k
theorem mixedChordControl_of_pins {ι σ : Type*} [Fintype ι] (c z : ι → ℝ²)
    (dir : σ → ℝ²) (pins : ι → σ → Finset ι)
    (chord : ∀ i j k, i ≠ j → c j = c i → c k ≠ c i →
      wedge (z j - z i) (c k - c i) = 0 →
      ∃ s : σ, ∃ a : ℝ, a ≠ 0 ∧ z j - z i = a • dir s ∧ i ∈ pins i s)
    (three : ∀ i s, (pins i s).card ≤ 3)
    (onPin : ∀ i s, i ∈ pins i s → ∀ w, c w = c i →
      wedge (dir s) (z w - z i) = 0 → w ∈ pins i s)
    (mate : ∀ i s, i ∈ pins i s → ∀ k w, c k ≠ c i → c w ≠ c i →
      wedge (dir s) (c k - c i) = 0 → wedge (dir s) (c w - c i) = 0 → w = k) :
    MixedChordControl c z := by
  have transfer {v w d : ℝ²} {a : ℝ} (ha : a ≠ 0) (eq : v = a • d)
      (h : wedge v w = 0) : wedge d w = 0 := by
    have hw := wedge_smul a 1 d w
    simp only [mul_one,one_smul] at hw
    exact (mul_eq_zero.mp (hw.symm.trans (eq ▸ h))).resolve_left ha
  constructor
  · intro i j k ij same diff h
    obtain ⟨s,a,ha,eq,hi⟩ := chord i j k ij same diff h
    apply (Finset.card_le_card (t := pins i s) ?_).trans (three i s)
    intro w hw
    obtain ⟨_,hc,hw⟩ := Finset.mem_filter.mp hw
    exact onPin i s hi w hc (transfer ha eq hw)
  · intro i j k ij same diff h w hw hwdir
    obtain ⟨s,a,ha,eq,hi⟩ := chord i j k ij same diff h
    exact mate i s hi k w diff hw (transfer ha eq h) (transfer ha eq hwdir)
theorem leading_test_of_mixed_chords {ι : Type*} [Fintype ι] (c z : ι → ℝ²)
    (distinct : ∀ i j, c i = c j → z i = z j → i = j)
    (centers : NonCollinearFor 5 (Set.range c))
    (clusters : ∀ i, NonCollinearFor 5 (z '' {w | c w = c i}))
    (mixed : MixedChordControl c z) (f : Fin 5 ↪ ι) :
    ∃ i j k l, wedge (leading c z (f i) (f j)) (leading c z (f k) (f l)) ≠ 0 := by
  by_contra! parallel
  by_cases ci : Function.Injective (c ∘ f)
  · have h (i j : Fin 5) : leading c z (f i) (f j) = c (f i) - c (f j) := by
      by_cases same : c (f i) = c (f j)
      · have eq : i = j := ci same
        subst j
        simp [leading]
      · simp [leading,same]
    apply no_five centers (c ∘ f) ci (fun i => Set.mem_range_self (f i))
    apply collinear_of_parallel ci
    intro i j k l
    change wedge (c (f i) - c (f j)) (c (f k) - c (f l)) = 0
    simpa only [h] using parallel i j k l
  obtain ⟨i,j,hc,hij⟩ := Function.not_injective_iff.mp ci
  change c (f i) = c (f j) at hc
  by_cases one : ∀ w, c (f w) = c (f i)
  · have zi : Function.Injective (z ∘ f) :=
      fun a b hab => f.injective (distinct _ _ ((one a).trans (one b).symm) hab)
    apply no_five (clusters (f i)) (z ∘ f) zi (fun w => ⟨f w,one w,rfl⟩)
    apply collinear_of_parallel zi
    intro a b k l
    have eq (p q : Fin 5) : c (f p) = c (f q) := (one p).trans (one q).symm
    simpa only [leading, if_pos (eq _ _), Function.comp_apply] using parallel a b k l
  push Not at one
  obtain ⟨k,hk⟩ := one
  have mixedZero (w : Fin 5) (hw : c (f w) ≠ c (f i)) :
      wedge (z (f j) - z (f i)) (c (f w) - c (f i)) = 0 := by
    simpa only [leading,if_pos hc.symm,if_neg hw] using parallel j i w i
  have localZero (w : Fin 5) (hw : c (f w) = c (f i)) :
      wedge (z (f j) - z (f i)) (z (f w) - z (f i)) = 0 := by
    simpa only [leading,if_pos hc.symm,if_pos hw] using parallel j i w i
  let I := Finset.univ.filter (fun w => c w = c (f i) ∧
    wedge (z (f j) - z (f i)) (z w - z (f i)) = 0)
  have small : I.card ≤ 3 := mixed.inside _ _ _ (f.injective.ne hij) hc.symm hk (mixedZero k hk)
  have sub : Finset.univ.map f ⊆ insert (f k) I := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hx
    by_cases hw : c (f w) = c (f i)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw,localZero w hw⟩)
    · have eq := mixed.outside _ _ _ (f.injective.ne hij) hc.symm hk (mixedZero k hk) _ hw (mixedZero w hw)
      exact Finset.mem_insert.mpr (Or.inl eq)
  have hsize := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simp only [Finset.card_map,Finset.card_univ,Fintype.card_fin] at hsize
  omega
theorem exists_interval_injective_cap {ι : Type*} [Fintype ι] (c z : ι → ℝ²)
    (u : ℝ → ι → ℝ²) (lim : ∀ i, Tendsto (fun ε => u ε i) (𝓝[>] 0) (𝓝 (z i)))
    (distinct : ∀ i j, c i = c j → z i = z j → i = j)
    (centers : NonCollinearFor 5 (Set.range c))
    (clusters : ∀ i, NonCollinearFor 5 (z '' {w | c w = c i}))
    (mixed : MixedChordControl c z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ → Function.Injective (position c u ε) ∧
      NonCollinearFor 5 (Set.range (position c u ε)) := by
  obtain ⟨δ,hδ,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_cap_of_leading c z u lim distinct (leading_test_of_mixed_chords c z distinct centers clusters mixed))
  exact ⟨δ,hδ,fun ε hε hεδ => good ⟨hε,hεδ⟩⟩
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ReplicatedClusterCap
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry Filter
open scoped Topology Pointwise Classical
abbrev SumLabel (O B Z : Finset ℝ²) := O ⊕ (B × Z)
def sumCenter {O B Z : Finset ℝ²} (t : ℝ²) : SumLabel O B Z → ℝ²
  | .inl o => o.val
  | .inr (b,_) => t + b.val
def sumOffset {O B Z : Finset ℝ²} : SumLabel O B Z → ℝ²
  | .inl _ => 0
  | .inr (_,i) => i.val
def sumMotion {O B Z : Finset ℝ²} (u : ℝ → Z → ℝ²) (ε : ℝ) : SumLabel O B Z → ℝ²
  | .inl _ => 0
  | .inr (_,i) => u ε i
def centerSet (O B : Finset ℝ²) (t : ℝ²) : Set ℝ² :=
  (O : Set ℝ²) ∪ ((fun b : ℝ² => t+b) '' (B : Set ℝ²))
def actualSum (O B Z : Finset ℝ²) (t : ℝ²) (u : ℝ → Z → ℝ²) (ε : ℝ) : Finset ℝ² :=
  O ∪ (Finset.univ.image (fun z : Z => t + ε • u ε z) + B)
theorem sumLabelRange (O B Z : Finset ℝ²) (t : ℝ²) (u : ℝ → Z → ℝ²) (ε : ℝ) :
    Set.range (position (sumCenter (O := O) (B := B) (Z := Z) t) (sumMotion u) ε) =
      (actualSum O B Z t u ε : Set ℝ²) := by
  ext p
  constructor
  · rintro ⟨o | ⟨b,i⟩,rfl⟩
    · exact Finset.mem_union_left _ (by simp [position,sumMotion,sumCenter])
    · apply Finset.mem_union_right
      have h := Finset.add_mem_add
        (Finset.mem_image_of_mem (fun z : Z => t + ε • u ε z) (Finset.mem_univ i)) b.property
      simpa [position,sumMotion,sumCenter,add_right_comm] using h
  · rintro hp
    rcases Finset.mem_union.mp hp with ho|h
    · exact ⟨.inl ⟨p,ho⟩, by simp [position,sumMotion,sumCenter]⟩
    · obtain ⟨x,hx,b,hb,rfl⟩ := Finset.mem_add.mp h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨.inr (⟨b,hb⟩,i),by simp [position,sumMotion,sumCenter,add_right_comm]⟩
private theorem old_unique {O B Z : Finset ℝ²} {t : ℝ²}
    (sep : ∀ o : O, ∀ b : B, o.val ≠ t + b.val) {x : SumLabel O B Z} {o : O}
    (hc : sumCenter t x = o) : x = .inl o := by
  rcases x with a | ⟨b,i⟩
  · exact congrArg Sum.inl (Subtype.ext hc)
  · exact (sep o b hc.symm).elim
private theorem new_fiber {O B Z : Finset ℝ²} {t : ℝ²}
    (sep : ∀ o : O, ∀ b : B, o.val ≠ t + b.val) {x : SumLabel O B Z} {b : B}
    (hc : sumCenter t x = t + b.val) : ∃ i : Z, x = .inr (b,i) := by
  rcases x with o | ⟨w,i⟩
  · exact (sep o b hc).elim
  · have eq : w = b := Subtype.ext (add_left_cancel hc)
    exact ⟨i,eq ▸ rfl⟩
private def copyLabel {O B Z : Finset ℝ²} (b : B) : Z ↪ SumLabel O B Z :=
  ⟨fun i => .inr (b,i), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩
theorem replicated_sum_cap {σ : Type*} (O B Z : Finset ℝ²) (t : ℝ²)
    (u : ℝ → Z → ℝ²) (lim : ∀ i : Z, Tendsto (fun ε => u ε i) (𝓝[>] 0) (𝓝 i.val))
    (sep : ∀ o : O, ∀ b : B, o.val ≠ t + b.val)
    (centers : NonCollinearFor 5 (centerSet O B t)) (localCap : NonCollinearFor 5 (Z : Set ℝ²))
    (dir : σ → ℝ²) (pin : σ → Finset Z)
    (detect : ∀ (b : B) (i j : Z) (q : ℝ²), i ≠ j → q ∈ centerSet O B t → q ≠ t + b.val →
      wedge (j.val-i.val) (q-(t+b.val)) = 0 →
      ∃ s : σ, ∃ a : ℝ, a ≠ 0 ∧ j.val-i.val = a • dir s ∧ i ∈ pin s)
    (three : ∀ s, (pin s).card ≤ 3)
    (onPin : ∀ s (i : Z), i ∈ pin s → ∀ j : Z, wedge (dir s) (j.val-i.val) = 0 → j ∈ pin s)
    (mate : ∀ (b : B) (s : σ), ∃ o : O, ∀ q ∈ centerSet O B t, q ≠ t + b.val →
      wedge (dir s) (q-(t+b.val)) = 0 → q = o.val) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      Function.Injective (position (sumCenter (O := O) (B := B) (Z := Z) t) (sumMotion u) ε) ∧
      NonCollinearFor 5 (actualSum O B Z t u ε : Set ℝ²) := by
  let c : SumLabel O B Z → ℝ² := sumCenter t
  let z : SumLabel O B Z → ℝ² := sumOffset
  have cmem (x : SumLabel O B Z) : c x ∈ centerSet O B t := by
    rcases x with o | ⟨b,i⟩
    · exact Or.inl o.property
    · exact Or.inr ⟨b,b.property,rfl⟩
  have localLim (x : SumLabel O B Z) :
      Tendsto (fun ε => sumMotion u ε x) (𝓝[>] 0) (𝓝 (z x)) := by
    rcases x with o | ⟨b,i⟩
    · exact tendsto_const_nhds
    · exact lim i
  have distinct (x y : SumLabel O B Z) (hc : c x = c y) (hz : z x = z y) : x = y := by
    rcases x with o | ⟨b,i⟩
    · exact (old_unique sep hc.symm).symm
    · obtain ⟨j,rfl⟩ := new_fiber sep hc.symm
      exact congrArg (fun l : Z => Sum.inr (b,l)) (Subtype.ext hz)
  have clusters (x : SumLabel O B Z) : NonCollinearFor 5 (z '' {w | c w = c x}) := by
    rcases x with o | ⟨b,i⟩
    · intro S hS hFin hcard _
      have sub : S ⊆ ({0} : Set ℝ²) := by
        intro p hp
        obtain ⟨w,hw,rfl⟩ := hS hp
        rw [old_unique sep hw]
        rfl
      have hs := Set.ncard_le_ncard sub (Set.finite_singleton _)
      simp [hcard] at hs
    · apply NonCollinearFor.subset _ localCap
      rintro p ⟨w,hw,rfl⟩
      obtain ⟨j,rfl⟩ := new_fiber sep hw
      exact j.property
  let pins (x : SumLabel O B Z) (s : σ) : Finset (SumLabel O B Z) :=
    match x with
    | .inl _ => ∅
    | .inr (b,_) => (pin s).map (copyLabel b)
  have mixed : MixedChordControl c z := by
    apply mixedChordControl_of_pins c z dir pins
    · intro x y k xy same diff h
      rcases x with o | ⟨b,i⟩
      · exact (xy (old_unique sep same).symm).elim
      · obtain ⟨j,rfl⟩ := new_fiber sep same
        have ij : i ≠ j := fun e => xy (e ▸ rfl)
        obtain ⟨s,a,ha,hz,hi⟩ := detect b i j (c k) ij (cmem _) diff h
        exact ⟨s,a,ha,hz,Finset.mem_map_of_mem _ hi⟩
    · intro x s
      rcases x with o | ⟨b,i⟩
      · simp [pins]
      · simpa [pins] using three s
    · intro x s hi y same h
      rcases x with o | ⟨b,i⟩
      · simp [pins] at hi
      · obtain ⟨j,rfl⟩ := new_fiber sep same
        have lhs : copyLabel b i ∈ (pin s).map (copyLabel (O := O) b) := hi
        exact Finset.mem_map_of_mem _ (onPin s i ((Finset.mem_map' _).mp lhs) j h)
    · intro x s hi k w hk hw hkd hwd
      rcases x with o | ⟨b,i⟩
      · simp [pins] at hi
      · obtain ⟨o,ho⟩ := mate b s
        exact (old_unique sep (ho _ (cmem w) hw hwd)).trans
          (old_unique sep (ho _ (cmem k) hk hkd)).symm
  obtain ⟨δ,hδ,good⟩ := exists_interval_injective_cap c z (sumMotion u) localLim distinct
    (NonCollinearFor.subset (Set.range_subset_iff.mpr cmem) centers) clusters mixed
  refine ⟨δ,hδ,fun ε he hεδ => ⟨(good ε he hεδ).1,?_⟩⟩
  rw [← sumLabelRange]
  exact (good ε he hεδ).2
end Erdos101.FiniteClusterCap
end
end

-- Erdos101DivisionRatios
section
namespace Erdos101.DivisionRatios
open EuclideanGeometry
open scoped Classical Pointwise
section VectorSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
abbrev NoFiveCollinear (S : Set E) : Prop :=
  ∀ T : Set E, T ⊆ S → T.Finite → T.ncard = 5 → ¬ Collinear ℝ T
end VectorSpace
end Erdos101.DivisionRatios
end

-- Erdos101IncidenceProjection
section
noncomputable section
namespace Erdos101IncidenceProjection
open EuclideanGeometry Erdos101.DivisionRatios
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def coordinates (f g : V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] ℝ² where
  toFun x := !₂[f x,g x]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp
theorem finite_projection (S : Finset V) : ∃ L : V →ₗ[ℝ] ℝ²,
    (S : Set V).InjOn L ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y →
      L z ∈ line[ℝ,L x,L y] → z ∈ line[ℝ,x,y] := by
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : S.offDiag => p.val.1-p.val.2)
    (fun p => sub_ne_zero.mpr (Finset.mem_offDiag.mp p.property).2.2)
  have inj : (S : Set V).InjOn f := by
    intro x hx y hy eq
    by_contra ne
    exact hf ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,ne⟩⟩ (by simp [eq])
  let D (x y z : V) := (f y-f x) • (z-x)-(f z-f x) • (y-x)
  let W := ((S ×ˢ S ×ˢ S).image fun e => D e.1 e.2.1 e.2.2).erase 0
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun w : W => w.val) (fun w => (Finset.mem_erase.mp w.property).1)
  let L := coordinates f g
  refine ⟨L,fun x hx y hy he => inj hx hy (congrArg (fun p : ℝ² => p 0) he),?_⟩
  intro x hx y hy z hz hxy hline
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
  rw [AffineMap.lineMap_apply_module] at ht
  have h₀ := congrArg (fun p : ℝ² => p 0) ht
  have h₁ := congrArg (fun p : ℝ² => p 1) ht
  change (1-t)*f x+t*f y = f z at h₀
  change (1-t)*g x+t*g y = g z at h₁
  have v₀ : f z-f x = t*(f y-f x) := by linarith only [h₀]
  have v₁ : g z-g x = t*(g y-g x) := by linarith only [h₁]
  have zero : D x y z = 0 := by
    by_contra bad
    apply hg ⟨D x y z,Finset.mem_erase.mpr ⟨bad,Finset.mem_image.mpr
      ⟨(x,y,z),Finset.mem_product.mpr ⟨hx,Finset.mem_product.mpr ⟨hy,hz⟩⟩,rfl⟩⟩⟩
    change g (D x y z) = 0
    simp only [D,map_sub,map_smul,smul_eq_mul,v₀,v₁]
    ring
  have hn : f y-f x ≠ 0 := sub_ne_zero.mpr (fun e => hxy (inj hy hx e).symm)
  have he := sub_eq_zero.mp zero
  rw [v₀,mul_comm t,← smul_smul] at he
  have h := smul_right_injective V hn he
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,by
    simpa only [AffineMap.lineMap_apply_module',vadd_eq_add] using (eq_sub_iff_add_eq.mp h.symm)⟩
end Erdos101IncidenceProjection
end
end

-- Erdos101RelativeProjection
section
noncomputable section
namespace Erdos101RelativeProjection
open EuclideanGeometry Erdos101.DivisionRatios
open scoped Classical
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
def relativeMap (L : W →ₗ[ℝ] ℝ²) : (W × ℝ²) →ₗ[ℝ] ℝ² :=
  L.coprod LinearMap.id
@[simp] theorem relativeMap_apply (L : W →ₗ[ℝ] ℝ²) (p : W × ℝ²) :
    relativeMap L p = L p.1 + p.2 := rfl
def ReflectsLines (S : Finset V) (F : V →ₗ[ℝ] ℝ²) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y →
    F z ∈ line[ℝ, F x, F y] → z ∈ line[ℝ, x, y]
private abbrev basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
private def frame (j : ℝ² →ₗ[ℝ] V) : Finset V :=
  {0, j (basis 0), j (basis 1)}
private theorem injective_on_frame {S : Finset V} {F : V →ₗ[ℝ] ℝ²}
    (inj : (S : Set V).InjOn F) (lines : ReflectsLines S F)
    (j : ℝ² →ₗ[ℝ] V) (hj : Function.Injective j) (hs : frame j ⊆ S) :
    Function.Injective (F.comp j) := by
  have h₀ : 0 ∈ S := hs (by simp [frame])
  have hx : j (basis 1) ∈ S := hs (by simp [frame])
  have hy : j (basis 0) ∈ S := hs (by simp [frame])
  obtain ⟨one_ne, no_dep⟩ := linearIndependent_fin2.mp basis.linearIndependent
  have hn : j (basis 1) ≠ 0 := fun he => one_ne (hj (by simpa using he))
  apply LinearMap.injective_of_linearIndependent (v := basis) basis.span_eq
  apply linearIndependent_fin2.mpr
  refine ⟨fun he => hn (inj hx h₀ (by simpa using he)), ?_⟩
  intro t ht
  change t • F (j (basis 1)) = F (j (basis 0)) at ht
  have hit : F (j (basis 0)) ∈ line[ℝ, F 0, F (j (basis 1))] :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
      ⟨t, by simpa [AffineMap.lineMap_apply_module] using ht⟩
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (lines 0 h₀ _ hx _ hy hn.symm hit)
  apply no_dep u
  apply hj
  simpa [AffineMap.lineMap_apply_module] using hu
theorem finite_projection (S : Finset (W × ℝ²)) :
    ∃ L : W →ₗ[ℝ] ℝ², (S : Set (W × ℝ²)).InjOn (relativeMap L) ∧
      ReflectsLines S (relativeMap L) := by
  let j : ℝ² →ₗ[ℝ] W × ℝ² := LinearMap.inr ℝ W ℝ²
  let T := S ∪ frame j
  obtain ⟨F, inj, lines⟩ := Erdos101IncidenceProjection.finite_projection T
  have sj : frame j ⊆ T := Finset.subset_union_right
  have hF := injective_on_frame inj lines j (fun _ _ he => congrArg Prod.snd he) sj
  let e := LinearEquiv.ofBijective (F.comp j)
    ⟨hF, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hF⟩
  let L := e.symm.toLinearMap.comp (F.comp (LinearMap.inl ℝ W ℝ²))
  have agreed (p : W × ℝ²) : relativeMap L p = e.symm (F p) := by
    obtain ⟨w, z⟩ := p
    have hsum : (w, z) = (w, (0 : ℝ²)) + ((0 : W), z) := by simp
    have hz : e.symm (F (0, z)) = z := e.symm_apply_apply z
    change e.symm (F (w, 0)) + z = e.symm (F (w, z))
    conv_rhs => rw [hsum, map_add, map_add, hz]
  have sub : S ⊆ T := Finset.subset_union_left
  refine ⟨L, ?_, ?_⟩
  · intro x hx y hy he
    rw [agreed, agreed] at he
    exact inj (sub hx) (sub hy) (e.symm.injective he)
  · intro x hx y hy z hz ne line
    apply lines x (sub hx) y (sub hy) z (sub hz) ne
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp line
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module] at ht ⊢
    simpa only [agreed, map_add, map_smul, LinearEquiv.apply_symm_apply] using congrArg e ht
theorem finite_projection_with_blocks {ι : Type*} [Fintype ι]
    (S : Finset (W × ℝ²)) (B : ι → ℝ² →ₗ[ℝ] W)
    (hinj : ∀ i, Function.Injective (B i)) :
    ∃ L : W →ₗ[ℝ] ℝ², (S : Set (W × ℝ²)).InjOn (relativeMap L) ∧
      ReflectsLines S (relativeMap L) ∧ ∀ i, Function.Bijective (L.comp (B i)) := by
  let j (i : ι) := (LinearMap.inl ℝ W ℝ²).comp (B i)
  let T := S ∪ Finset.univ.biUnion (fun i => frame (j i))
  obtain ⟨L, inj, lines⟩ := finite_projection T
  have sub : S ⊆ T := Finset.subset_union_left
  refine ⟨L, inj.mono (Finset.coe_subset.mpr sub), ?_, ?_⟩
  · intro x hx y hy z hz
    exact lines x (sub hx) y (sub hy) z (sub hz)
  · intro i
    have hb : frame (j i) ⊆ T := by
      intro x hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
    have hi := injective_on_frame inj lines (j i)
      (fun _ _ he => hinj i (congrArg Prod.fst he)) hb
    have hie : Function.Injective (L.comp (B i)) := by
      intro x y he
      apply hi
      simpa [j] using he
    exact ⟨hie, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hie⟩
theorem cap_of_reflectsLines (S : Finset V) (F : V →ₗ[ℝ] ℝ²)
    (inj : (S : Set V).InjOn F) (lines : ReflectsLines S F)
    (cap : NoFiveCollinear (S : Set V)) :
    NonCollinearFor 5 (S.image F : Set ℝ²) := by
  intro A hA fin size col
  let Q := S.filter fun x => F x ∈ A
  have incl : Q ⊆ S := Finset.filter_subset ..
  have image_eq : Q.image F = fin.toFinset := by
    ext p
    rw [fin.mem_toFinset]
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hx).2
    · intro hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hA hp)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩, rfl⟩
  have qsize : Q.card = 5 := calc
    Q.card = (Q.image F).card :=
      (Finset.card_image_of_injOn (inj.mono (Finset.coe_subset.mpr incl))).symm
    _ = fin.toFinset.card := congrArg Finset.card image_eq
    _ = 5 := (Set.ncard_eq_toFinset_card A fin).symm.trans size
  obtain ⟨x, y, hx, hy, ne⟩ := Finset.one_lt_card_iff.mp (show 1 < Q.card by omega)
  apply cap (Q : Set V) (Finset.coe_subset.mpr incl) Q.finite_toSet (by simpa using qsize)
  apply (collinear_iff_of_mem hx).mpr
  refine ⟨y - x, ?_⟩
  intro z hz
  have proj := col.mem_affineSpan_of_mem_of_ne (Finset.mem_filter.mp hx).2
    (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
    (fun he => ne (inj (incl hx) (incl hy) he))
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (lines x (incl hx) y (incl hy) z (incl hz) ne proj)
  exact ⟨t, by simpa only [AffineMap.lineMap_apply_module', vadd_eq_add] using ht.symm⟩
theorem cap_projection_with_blocks {ι : Type*} [Fintype ι]
    (S : Finset (W × ℝ²)) (cap : NoFiveCollinear (S : Set (W × ℝ²)))
    (B : ι → ℝ² →ₗ[ℝ] W) (hinj : ∀ i, Function.Injective (B i)) :
    ∃ L : W →ₗ[ℝ] ℝ², (S : Set (W × ℝ²)).InjOn (relativeMap L) ∧
      ReflectsLines S (relativeMap L) ∧
      NonCollinearFor 5 (S.image (relativeMap L) : Set ℝ²) ∧
      ∀ i, Function.Bijective (L.comp (B i)) := by
  obtain ⟨L, inj, lines, blocks⟩ := finite_projection_with_blocks S B hinj
  exact ⟨L, inj, lines, cap_of_reflectsLines S _ inj lines cap, blocks⟩
end Erdos101RelativeProjection
end
end

-- Erdos101NormalizationAssembly
section
noncomputable section
namespace Erdos101.NormalizationAssembly
open EuclideanGeometry
open scoped Classical Pointwise
def DegreeAt (d : ℝ) (S : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ A : Finset (AffineSubspace ℝ ℝ²), d ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)
def MinDegree (d : ℝ) (S : Finset ℝ²) : Prop := ∀ p ∈ S, DegreeAt d S p
theorem fourLine_mono {S T : Finset ℝ²} (hST : S ⊆ T)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) :
    linesWithPointsFor 4 (S : Set ℝ²) ⊆ linesWithPointsFor 4 (T : Set ℝ²) := by
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, hfour⟩
  refine ⟨⟨p, hST hp, q, hST hq, hpq, rfl⟩, ?_⟩
  let l : Set ℝ² := (line[ℝ, p, q] : AffineSubspace ℝ ℝ²)
  have hf : (l ∩ (T : Set ℝ²)).Finite := T.finite_toSet.subset Set.inter_subset_right
  have low : 4 ≤ (l ∩ (T : Set ℝ²)).ncard := by
    rw [← hfour]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hST)) hf
  change (l ∩ (T : Set ℝ²)).ncard = 4
  by_contra ne
  obtain ⟨U, hU, size⟩ := Set.exists_subset_card_eq
    (show 5 ≤ (l ∩ (T : Set ℝ²)).ncard by omega)
  apply cap U (hU.trans Set.inter_subset_right) (hf.subset hU) size
  refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) U).2 ⟨p, q - p, ?_⟩
  intro z hz
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hU hz).1
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩
theorem degreeAt_mono {d : ℝ} {S T : Finset ℝ²} {p : ℝ²}
    (hST : S ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²)) (h : DegreeAt d S p) :
    DegreeAt d T p := by
  obtain ⟨A, hd, hA⟩ := h
  exact ⟨A, hd, fun L hL => ⟨(hA L hL).1, fourLine_mono hST cap (hA L hL).2⟩⟩
theorem fourLine_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    L.map e.toAffineMap ∈ linesWithPointsFor 4 (S.image e : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hc⟩ := h
  refine ⟨⟨e p, Finset.mem_image_of_mem _ hp, e q, Finset.mem_image_of_mem _ hq,
    e.injective.ne hpq, ?_⟩, ?_⟩
  · simp [AffineSubspace.map_span, Set.image_pair]
  · rw [AffineSubspace.coe_map, Finset.coe_image]
    change (e '' _ ∩ e '' _).ncard = 4
    rw [← Set.image_inter e.injective, e.injective.injOn.ncard_image]
    exact hc
theorem degreeAt_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {d : ℝ} {S : Finset ℝ²} {p : ℝ²}
    (h : DegreeAt d S p) : DegreeAt d (S.image e) (e p) := by
  obtain ⟨A, size, hA⟩ := h
  let f (L : AffineSubspace ℝ ℝ²) := L.map e.toAffineMap
  have fi : Function.Injective f := by
    intro L K hLK
    ext x
    have eq : (e x ∈ f L) ↔ (e x ∈ f K) := by rw [hLK]
    have ei : Function.Injective e.toAffineMap := e.injective
    exact (AffineSubspace.mem_map_iff_mem_of_injective ei).symm.trans
      (eq.trans (AffineSubspace.mem_map_iff_mem_of_injective ei))
  refine ⟨A.image f, ?_, ?_⟩
  · rwa [Finset.card_image_of_injective _ fi]
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    exact ⟨AffineSubspace.mem_map_of_mem _ (hA L hL).1, fourLine_affineEquiv e (hA L hL).2⟩
theorem degreeAt_translate_into {d : ℝ} {S T : Finset ℝ²} (a : ℝ²) {p : ℝ²}
    (fits : ∀ x ∈ S, a + x ∈ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (h : DegreeAt d S p) : DegreeAt d T (a + p) := by
  let e := AffineEquiv.constVAdd ℝ ℝ² a
  have sub : S.image e ⊆ T := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact fits x hx
  exact degreeAt_mono sub cap (degreeAt_affineEquiv e h)
def crossSum (GA GB UA UB IA IB : Finset ℝ²) : Finset ℝ² :=
  ((GA ∪ UA) + IB) ∪ (IA + (GB ∪ UB)) ∪ (GA + UB) ∪ (UA + GB)
theorem crossSum_subset {GA GB UA UB IA IB : Finset ℝ²} (hIA : IA ⊆ GA)
    (hIB : IB ⊆ GB) :
    crossSum GA GB UA UB IA IB ⊆ (GA ∪ UA) + (GB ∪ UB) := by
  apply Finset.union_subset
  · apply Finset.union_subset
    · apply Finset.union_subset
      · exact Finset.add_subset_add (fun _ h => h) (hIB.trans Finset.subset_union_left)
      · exact Finset.add_subset_add (hIA.trans Finset.subset_union_left) (fun _ h => h)
    · exact Finset.add_subset_add Finset.subset_union_left Finset.subset_union_right
  · exact Finset.add_subset_add Finset.subset_union_right Finset.subset_union_left
theorem crossSum_card (GA GB UA UB IA IB : Finset ℝ²) :
    (crossSum GA GB UA UB IA IB).card ≤
      (GA ∪ UA).card * IB.card + IA.card * (GB ∪ UB).card +
        GA.card * UB.card + UA.card * GB.card := by
  unfold crossSum
  calc
    _ ≤ (((GA ∪ UA) + IB) ∪ (IA + (GB ∪ UB)) ∪ (GA + UB)).card + (UA + GB).card :=
      Finset.card_union_le ..
    _ ≤ ((((GA ∪ UA) + IB) ∪ (IA + (GB ∪ UB))).card + (GA + UB).card) + (UA + GB).card :=
      Nat.add_le_add_right (Finset.card_union_le ..) _
    _ ≤ ((((GA ∪ UA) + IB).card + (IA + (GB ∪ UB)).card) + (GA + UB).card) + (UA + GB).card :=
      Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le ..) _) _
    _ ≤ _ := by gcongr <;> exact Finset.card_add_le
theorem crossSum_card_ge_left {GA GB UA UB IA IB : Finset ℝ²} (hIB : IB.Nonempty) :
    (GA ∪ UA).card ≤ (crossSum GA GB UA UB IA IB).card := by
  apply (Finset.card_le_card_add_right (s := GA ∪ UA) hIB).trans
  apply Finset.card_le_card
  exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
theorem crossSum_card_ge_right {GA GB UA UB IA IB : Finset ℝ²} (hIA : IA.Nonempty) :
    (GB ∪ UB).card ≤ (crossSum GA GB UA UB IA IB).card := by
  apply (Finset.card_le_card_add_left (t := GB ∪ UB) hIA).trans
  apply Finset.card_le_card
  exact fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
theorem crossSum_card_scaled {GA GB UA UB IA IB : Finset ℝ²} {η n : ℝ}
    (hη : 0 ≤ η) (hn : 0 ≤ n)
    (hA : ((GA ∪ UA).card : ℝ) ≤ 927 * n) (hB : ((GB ∪ UB).card : ℝ) ≤ 927 * n)
    (hGA : (GA.card : ℝ) ≤ 36 * n) (hGB : (GB.card : ℝ) ≤ 36 * n)
    (hIA : η * IA.card ≤ 144) (hIB : η * IB.card ≤ 144)
    (hUA : η * UA.card ≤ 3564) (hUB : η * UB.card ≤ 3564) :
    η * (crossSum GA GB UA UB IA IB).card ≤ 523584 * n := by
  have size : ((crossSum GA GB UA UB IA IB).card : ℝ) ≤
      (GA ∪ UA).card * (IB.card : ℝ) + IA.card * ((GB ∪ UB).card : ℝ) +
      GA.card * (UB.card : ℝ) + UA.card * (GB.card : ℝ) := by
    exact_mod_cast crossSum_card GA GB UA UB IA IB
  calc
    _ ≤ η * _ := mul_le_mul_of_nonneg_left size hη
    _ = (GA ∪ UA).card * (η * IB.card) + (GB ∪ UB).card * (η * IA.card) +
        GA.card * (η * UB.card) + GB.card * (η * UA.card) := by ring
    _ ≤ (927 * n) * 144 + (927 * n) * 144 + (36 * n) * 3564 + (36 * n) * 3564 := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul hA hIB (by positivity) (by positivity))
        (mul_le_mul hB hIA (by positivity) (by positivity)))
        (mul_le_mul hGA hUB (by positivity) (by positivity)))
        (mul_le_mul hGB hUA (by positivity) (by positivity))
    _ = 523584 * n := by ring
theorem crossSum_minDegree {d : ℝ} {GA GB UA UB IA IB : Finset ℝ²}
    (hIA : IA ⊆ GA) (hIB : IB ⊆ GB)
    (cap : NonCollinearFor 5 (((GA ∪ UA) + (GB ∪ UB) : Finset ℝ²) : Set ℝ²))
    (dgA : MinDegree d GA) (dgB : MinDegree d GB) :
    NonCollinearFor 5 (crossSum GA GB UA UB IA IB : Set ℝ²) ∧
      MinDegree d (crossSum GA GB UA UB IA IB) := by
  let S := crossSum GA GB UA UB IA IB
  have cs : NonCollinearFor 5 (S : Set ℝ²) :=
    NonCollinearFor.subset (Finset.coe_subset.mpr (crossSum_subset hIA hIB)) cap
  have fullA {a b : ℝ²} (ha : a ∈ GA) (fiber : ∀ x ∈ GA, x + b ∈ S) :
      DegreeAt d S (a + b) := by
    simpa only [add_comm b a] using degreeAt_translate_into b
      (fun x hx => (add_comm b x) ▸ fiber x hx) cs (dgA a ha)
  have fullB {a b : ℝ²} (hb : b ∈ GB) (fiber : ∀ y ∈ GB, a + y ∈ S) :
      DegreeAt d S (a + b) := degreeAt_translate_into a fiber cs (dgB b hb)
  have inj₁ {a b : ℝ²} (ha : a ∈ GA ∪ UA) (hb : b ∈ IB) : a + b ∈ S := by
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.add_mem_add ha hb)))
  have inj₂ {a b : ℝ²} (ha : a ∈ IA) (hb : b ∈ GB ∪ UB) : a + b ∈ S := by
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.add_mem_add ha hb)))
  have inj₃ {a b : ℝ²} (ha : a ∈ GA) (hb : b ∈ UB) : a + b ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.add_mem_add ha hb))
  have inj₄ {a b : ℝ²} (ha : a ∈ UA) (hb : b ∈ GB) : a + b ∈ S :=
    Finset.mem_union_right _ (Finset.add_mem_add ha hb)
  refine ⟨cs, ?_⟩
  intro p hp
  change p ∈ (((GA ∪ UA) + IB) ∪ (IA + (GB ∪ UB)) ∪ (GA + UB) ∪ (UA + GB)) at hp
  simp only [Finset.mem_union] at hp
  rcases hp with ((h|h)|h)|h
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h
    rcases Finset.mem_union.mp ha with ha|ha
    · exact fullA ha (fun x hx => inj₁ (Finset.mem_union_left _ hx) hb)
    · exact fullB (hIB hb) (fun y hy => inj₄ ha hy)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h
    rcases Finset.mem_union.mp hb with hb|hb
    · exact fullB hb (fun y hy => inj₂ ha (Finset.mem_union_left _ hy))
    · exact fullA (hIA ha) (fun x hx => inj₃ hx hb)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h
    exact fullA ha (fun x hx => inj₃ hx hb)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h
    exact fullB hb (fun y hy => inj₄ ha hy)
end Erdos101.NormalizationAssembly
end
end

-- Erdos101DensifyFiniteSums
section
noncomputable section
namespace Erdos101.DensifyFiniteSums
open EuclideanGeometry Erdos101.DivisionRatios Erdos101RelativeProjection
open Erdos101.NormalizationAssembly
open scoped Classical Pointwise
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
private theorem linear_translate_collinear (f : V →ₗ[ℝ] W) (b : W)
    {S : Set V} (hs : Collinear ℝ S) :
    Collinear ℝ ((fun x => f x + b) '' S) := by
  obtain ⟨p, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) S).mp hs
  apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) _).mpr
  refine ⟨f p + b, f v, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨t, ht⟩ := h x hx
  exact ⟨t, by rw [ht]; simp [vadd_eq_add, add_assoc]⟩
theorem cap_from_injection (S : Set V) (T : Set W) (f : V →ₗ[ℝ] W) (b : W)
    (inj : S.InjOn (fun x => f x + b)) (maps : S.MapsTo (fun x => f x + b) T)
    (cap : NoFiveCollinear T) : NoFiveCollinear S := by
  intro A sub fin card col
  exact cap _ ((maps.mono_left sub).image_subset) (fin.image _)
    ((inj.mono sub).ncard_image.trans card) (linear_translate_collinear f b col)
theorem cap_of_image_and_fibers (S : Set V) (T : Set W) (f : V →ₗ[ℝ] W)
    (maps : S.MapsTo f T) (cap : NoFiveCollinear T)
    (fibers : ∀ y, NoFiveCollinear {x ∈ S | f x = y}) : NoFiveCollinear S := by
  intro A sub fin card col
  obtain ⟨p, v, h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) A).mp col
  by_cases zero : f v = 0
  · apply fibers (f p) A _ fin card col
    intro x hx
    obtain ⟨t, ht⟩ := h x hx
    exact ⟨sub hx, by rw [ht]; simp [vadd_eq_add, zero]⟩
  · have inj : A.InjOn (fun x => f x + 0) := by
      intro x hx y hy eq
      obtain ⟨t, ht⟩ := h x hx
      obtain ⟨u, hu⟩ := h y hy
      rw [ht, hu] at eq
      simp only [vadd_eq_add, map_add, map_smul, add_zero, add_left_inj] at eq
      have same := smul_left_injective ℝ zero eq
      simp only [ht, hu, same]
    have maps' : A.MapsTo (fun x => f x + 0) T := by simpa using maps.mono_left sub
    exact cap_from_injection A T f 0 inj maps' cap A (by rfl) fin card col
def UniqueSums (A B : Finset ℝ²) : Prop :=
  Function.Injective (fun e : A × B => (e.1 : ℝ²) + (e.2 : ℝ²))
theorem uniqueSums_swap {A B : Finset ℝ²} (h : UniqueSums A B) : UniqueSums B A := by
  intro x y he
  have eq : (x.2, x.1) = (y.2, y.1) := h (by simpa only [add_comm] using he)
  exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
private abbrev Ambient (A : Finset ℝ²) := A → ℝ²
private noncomputable def block {A : Finset ℝ²} (i : A) : ℝ² →ₗ[ℝ] Ambient A :=
  LinearMap.single ℝ (fun _ : A => ℝ²) i
@[simp] private theorem block_self {A : Finset ℝ²} (i : A) (x : ℝ²) :
    block i x i = x := by simp [block, LinearMap.single_apply]
private theorem block_injective {A : Finset ℝ²} (i : A) : Function.Injective (block i) := by
  intro x y he
  simpa using congrFun he i
private def sourcePoint {A B G : Finset ℝ²} (g₀ : ℝ²) (e : (A × G) × B) :
    Ambient A × ℝ² :=
  (block e.1.1 ((e.1.2 : ℝ²) - g₀), (e.1.1 : ℝ²) + (e.2 : ℝ²))
private def source (A B G : Finset ℝ²) (g₀ : ℝ²) : Finset (Ambient A × ℝ²) :=
  Finset.univ.image (sourcePoint (A := A) (B := B) (G := G) g₀)
private theorem source_mem {A B G : Finset ℝ²} (g₀ : ℝ²) (e : (A × G) × B) :
    sourcePoint g₀ e ∈ source A B G g₀ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
private theorem source_injective {A B G : Finset ℝ²} (g₀ : ℝ²) (unique : UniqueSums A B) :
    Function.Injective (sourcePoint (A := A) (B := B) (G := G) g₀) := by
  rintro ⟨⟨i,x⟩,j⟩ ⟨⟨k,y⟩,l⟩ he
  have ij : (i,j) = (k,l) := unique (congrArg Prod.snd he)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ij
  have xy : (x : ℝ²) - g₀ = (y : ℝ²) - g₀ := block_injective i (congrArg Prod.fst he)
  have : x = y := Subtype.ext (sub_left_inj.mp xy)
  subst y
  rfl
private theorem source_cap {A B G : Finset ℝ²} (g₀ : ℝ²)
    (unique : UniqueSums A B) (capAB : NonCollinearFor 5 ((A + B : Finset ℝ²) : Set ℝ²))
    (capG : NonCollinearFor 5 (G : Set ℝ²)) :
    NoFiveCollinear (source A B G g₀ : Set (Ambient A × ℝ²)) := by
  refine cap_of_image_and_fibers (V := Ambient A × ℝ²) (W := ℝ²)
    (↑(source A B G g₀) : Set (Ambient A × ℝ²)) (↑(A + B) : Set ℝ²)
    (LinearMap.snd ℝ (Ambient A) ℝ²) ?_ capAB ?_
  · intro p hp
    obtain ⟨⟨⟨i,x⟩,j⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.add_mem_add i.2 j.2
  · intro z
    by_cases exists_label : ∃ e : A × B, (e.1 : ℝ²) + (e.2 : ℝ²) = z
    · obtain ⟨⟨i,j⟩, hsum⟩ := exists_label
      let F := (LinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ²) i).comp
        (LinearMap.fst ℝ (Ambient A) ℝ²)
      have fiber {p : Ambient A × ℝ²} (hp : p ∈ source A B G g₀) (hz : p.2 = z) :
          ∃ x : G, p = sourcePoint g₀ ((i,x),j) := by
        obtain ⟨⟨⟨k,x⟩,l⟩, _, rfl⟩ := Finset.mem_image.mp hp
        have kl : (k,l) = (i,j) := unique (hz.trans hsum.symm)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj kl
        exact ⟨x,rfl⟩
      have recover (x : G) : F (sourcePoint g₀ ((i,x),j)) + g₀ = x := by
        change block i ((x : ℝ²) - g₀) i + g₀ = _
        simp
      refine cap_from_injection (V := Ambient A × ℝ²) (W := ℝ²)
        {p ∈ (↑(source A B G g₀) : Set (Ambient A × ℝ²)) | p.2 = z}
        (G : Set ℝ²) F g₀ ?_ ?_ capG
      · rintro p ⟨hp,hzp⟩ q ⟨hq,hzq⟩ he
        obtain ⟨x,rfl⟩ := fiber hp hzp
        obtain ⟨y,rfl⟩ := fiber hq hzq
        have hxy : x = y := Subtype.ext (by simpa only [recover] using he)
        rw [hxy]
      · rintro p ⟨hp,hzp⟩
        obtain ⟨x,rfl⟩ := fiber hp hzp
        change F (sourcePoint g₀ ((i,x),j)) + g₀ ∈ G
        rw [recover]
        exact x.2
    · intro X sub fin card _
      have empty : X = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hs, hz⟩ := sub hp
        obtain ⟨⟨⟨i,x⟩,j⟩,_,rfl⟩ := Finset.mem_image.mp hs
        exact exists_label ⟨(i,j),hz⟩
      simp [empty] at card
structure CoreCopies (A G D : Finset ℝ²) (g₀ : ℝ²) where
  placement : A → ℝ² ≃ᵃ[ℝ] ℝ²
  anchor : ∀ i, placement i g₀ = i
  carrier : D = Finset.univ.image (fun e : A × G => placement e.1 e.2)
  card_eq : D.card = A.card * G.card
theorem CoreCopies.anchor_subset {A G D : Finset ℝ²} {g₀ : ℝ²}
    (C : CoreCopies A G D g₀) (hg : g₀ ∈ G) : A ⊆ D := by
  intro x hx
  rw [C.carrier]
  exact Finset.mem_image.mpr ⟨(⟨x,hx⟩,⟨g₀,hg⟩), Finset.mem_univ _, C.anchor _⟩
theorem CoreCopies.copy_subset {A G D : Finset ℝ²} {g₀ : ℝ²}
    (C : CoreCopies A G D g₀) (i : A) : G.image (C.placement i) ⊆ D := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_of_subset (le_of_eq C.carrier.symm)
    (Finset.mem_image.mpr ⟨(i,⟨x,hx⟩), Finset.mem_univ _, rfl⟩)
theorem CoreCopies.minDegree {A G D : Finset ℝ²} {g₀ : ℝ²} {d : ℝ}
    (C : CoreCopies A G D g₀) (cap : NonCollinearFor 5 (D : Set ℝ²))
    (degree : MinDegree d G) : MinDegree d D := by
  intro y hy
  rw [C.carrier] at hy
  obtain ⟨⟨i,x⟩, _, rfl⟩ := Finset.mem_image.mp hy
  exact degreeAt_mono (C.copy_subset i) cap (degreeAt_affineEquiv _ (degree x x.2))
theorem one_stage (A B G : Finset ℝ²) (g₀ : ℝ²) (bn : B.Nonempty)
    (unique : UniqueSums A B) (capAB : NonCollinearFor 5 ((A + B : Finset ℝ²) : Set ℝ²))
    (capG : NonCollinearFor 5 (G : Set ℝ²)) :
    ∃ D : Finset ℝ², Nonempty (CoreCopies A G D g₀) ∧ UniqueSums D B ∧
      NonCollinearFor 5 ((D + B : Finset ℝ²) : Set ℝ²) := by
  obtain ⟨L, inj, _, cap, bij⟩ := cap_projection_with_blocks (source A B G g₀)
    (source_cap g₀ unique capAB capG) (block (A := A)) (block_injective (A := A))
  let E (i : A) := LinearEquiv.ofBijective (L.comp (block i)) (bij i)
  let place (i : A) := ((AffineEquiv.constVAdd ℝ ℝ² (-g₀)).trans (E i).toAffineEquiv).trans
    (AffineEquiv.constVAdd ℝ ℝ² (i : ℝ²))
  have place_apply (i : A) (x : ℝ²) :
      place i x = L (block i (x - g₀)) + i := by
    change (i : ℝ²) + L (block i (-g₀ + x)) = _
    rw [sub_eq_add_neg, add_comm (-g₀) x, add_comm]
  let pt (e : A × G) := place e.1 e.2
  let D := Finset.univ.image pt
  have add_pt (e : (A × G) × B) :
      pt e.1 + (e.2 : ℝ²) = relativeMap L (sourcePoint g₀ e) := by
    simp [pt, place_apply, sourcePoint, add_assoc]
  have label_inj : Function.Injective (fun e : (A × G) × B => pt e.1 + (e.2 : ℝ²)) := by
    intro x y he
    apply source_injective g₀ unique
    apply inj (source_mem g₀ x) (source_mem g₀ y)
    simpa only [← add_pt] using he
  obtain ⟨b, hb⟩ := bn
  have pt_inj : Function.Injective pt := by
    intro x y he
    have eq : (x, (⟨b,hb⟩ : B)) = (y, ⟨b,hb⟩) := label_inj (congrArg (· + b) he)
    exact congrArg Prod.fst eq
  have card : D.card = A.card * G.card := by
    rw [show D = Finset.univ.image pt by rfl, Finset.card_image_of_injective _ pt_inj]
    simp
  refine ⟨D, ⟨⟨place, fun i => by simp [place_apply], rfl, card⟩⟩, ?_, ?_⟩
  · intro x y he
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp x.1.2
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp y.1.2
    have key : (u,x.2) = (v,y.2) := label_inj (by
      change pt u + (x.2 : ℝ²) = pt v + (y.2 : ℝ²)
      rw [hu,hv]
      exact he)
    have left_eq : x.1 = y.1 :=
      Subtype.ext (hu.symm.trans ((congrArg pt (congrArg Prod.fst key)).trans hv))
    have right_eq : x.2 = y.2 := (Prod.mk.inj key).2
    exact Prod.ext left_eq right_eq
  · apply NonCollinearFor.subset _ cap
    intro p hp
    obtain ⟨x, hx, b', hb', rfl⟩ := Finset.mem_add.mp hp
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    let e : (A × G) × B := (u,⟨b',hb'⟩)
    exact Finset.mem_image.mpr ⟨sourcePoint g₀ e, source_mem g₀ e, (add_pt e).symm⟩
theorem cap_of_sum {D B : Finset ℝ²} (bn : B.Nonempty)
    (cap : NonCollinearFor 5 ((D + B : Finset ℝ²) : Set ℝ²)) :
    NonCollinearFor 5 (D : Set ℝ²) := by
  obtain ⟨b,hb⟩ := bn
  exact cap_from_injection (V := ℝ²) (W := ℝ²) (D : Set ℝ²) (↑(D + B) : Set ℝ²)
    LinearMap.id b (fun _ _ _ _ he => add_right_cancel he)
    (fun _ hx => Finset.add_mem_add hx hb) cap
theorem two_stages (A B G : Finset ℝ²) (g₀ : ℝ²) (hg : g₀ ∈ G)
    (an : A.Nonempty) (bn : B.Nonempty) (d : ℝ) (degree : MinDegree d G)
    (unique : UniqueSums A B) (capAB : NonCollinearFor 5 ((A + B : Finset ℝ²) : Set ℝ²))
    (capG : NonCollinearFor 5 (G : Set ℝ²)) :
    ∃ DA DB : Finset ℝ², Nonempty (CoreCopies A G DA g₀) ∧
      Nonempty (CoreCopies B G DB g₀) ∧ A ⊆ DA ∧ B ⊆ DB ∧
      DA.card = A.card * G.card ∧ DB.card = B.card * G.card ∧
      UniqueSums DA DB ∧ NonCollinearFor 5 ((DA + DB : Finset ℝ²) : Set ℝ²) ∧
      MinDegree d DA ∧ MinDegree d DB := by
  obtain ⟨DA, ⟨CA⟩, unique₁, cap₁⟩ := one_stage A B G g₀ bn unique capAB capG
  have subA := CA.anchor_subset hg
  have na := an.mono subA
  obtain ⟨DB, ⟨CB⟩, unique₂, cap₂⟩ := one_stage B DA G g₀ na (uniqueSums_swap unique₁)
    (by simpa only [add_comm B DA] using cap₁) capG
  have subB := CB.anchor_subset hg
  refine ⟨DA, DB, ⟨CA⟩, ⟨CB⟩, subA, subB, CA.card_eq, CB.card_eq,
    uniqueSums_swap unique₂, ?_, CA.minDegree (cap_of_sum bn cap₁) degree,
    CB.minDegree (cap_of_sum na cap₂) degree⟩
  simpa only [add_comm DA DB] using cap₂
end Erdos101.DensifyFiniteSums
end
end

-- Erdos101ScaffoldTranslation
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry Polynomial Filter
open scoped Pointwise Classical Polynomial
def translationParabola (s : ℝ) : ℝ² := !₂[s, s ^ 2]
private theorem avoid_one (v w : ℝ²) (nonzero : w ≠ 0) :
    ∀ᶠ s : ℝ in cofinite, wedge (translationParabola s - v) w ≠ 0 := by
  let P : ℝ[X] := (X - C (v 0)) * C (w 1) - (X^2-C (v 1)) * C (w 0)
  have ev (s : ℝ) : P.eval s = wedge (translationParabola s - v) w := by
    change P.eval s = (s - v 0) * w 1 - (s^2 - v 1) * w 0
    simp [P]
  have nonzeroP : P ≠ 0 := by
    intro h
    have e (s : ℝ) : (s - v 0) * w 1 - (s^2 - v 1) * w 0 = 0 := by
      simpa [P] using congrArg (fun f : ℝ[X] => f.eval s) h
    have e0 := e 0
    have e1 := e 1
    have e2 := e (-1)
    apply nonzero
    ext j
    fin_cases j
    · change w 0 = 0
      linarith
    · change w 1 = 0
      linarith
  have co := (Polynomial.finite_setOfPred_isRoot (p := P) nonzeroP).compl_mem_cofinite
  filter_upwards [co] with s hs
  change P.eval s ≠ 0 at hs
  rwa [ev] at hs
theorem eventually_avoids_direction_list (V W : Finset ℝ²) :
    ∀ᶠ n : ℕ in cofinite, ∀ v ∈ V, ∀ w ∈ W, w ≠ 0 →
      wedge (translationParabola n - v) w ≠ 0 := by
  have h : ∀ᶠ s : ℝ in cofinite, ∀ v : V, ∀ w : W, (w : ℝ²) ≠ 0 →
      wedge (translationParabola s - v) w ≠ 0 := by
    apply eventually_all.mpr
    intro v
    apply eventually_all.mpr
    intro w
    by_cases eq : (w : ℝ²) = 0
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    · exact (avoid_one v w eq).mono fun _ ne _ => ne
  have inj : Function.Injective ((↑) : ℕ → ℝ) := Nat.cast_injective
  filter_upwards [inj.tendsto_cofinite.eventually h] with n hn v hv w hw
  exact hn ⟨v,hv⟩ ⟨w,hw⟩
private theorem wedge_collinear {S : Set ℝ²} (col : Collinear ℝ S)
    {p q r : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    wedge (q-p) (r-p) = 0 := by
  obtain ⟨a,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) S).mp col
  obtain ⟨s,hs⟩ := h p hp
  obtain ⟨t,ht⟩ := h q hq
  obtain ⟨u,hu⟩ := h r hr
  rw [hs,ht,hu]
  change ((t*v 0 + a 0)-(s*v 0 + a 0))*((u*v 1 + a 1)-(s*v 1 + a 1)) -
    ((t*v 1+a 1)-(s*v 1+a 1))*((u*v 0+a 0)-(s*v 0+a 0)) = 0
  ring
private theorem centers_cap {O B : Finset ℝ²} {t : ℝ²}
    (old : NonCollinearFor 5 (O : Set ℝ²))
    (new : NonCollinearFor 5 ((fun b : ℝ² => t+b) '' (B : Set ℝ²)))
    (oldPair : ∀ x y : O, x ≠ y → ∀ b : B, wedge (t+b.val-x.val) (y.val-x.val) ≠ 0)
    (newPair : ∀ x : O, ∀ b c : B, b ≠ c → wedge (x.val-(t+b.val)) (c.val-b.val) ≠ 0) :
    NonCollinearFor 5 (centerSet O B t) := by
  intro S sub fin card col
  by_cases allOld : S ⊆ (O : Set ℝ²)
  · exact old _ allOld fin card col
  by_cases allNew : S ⊆ (fun b : ℝ² => t+b) '' (B : Set ℝ²)
  · exact new _ allNew fin card col
  obtain ⟨p,hp,noNew⟩ := Set.not_subset.mp allNew
  have hpOld := (sub hp).resolve_right noNew
  obtain ⟨y,hy,noOld⟩ := Set.not_subset.mp allOld
  obtain ⟨b,hb,he⟩ := (sub hy).resolve_left noOld
  subst y
  have third : ∃ z ∈ S, z ≠ p ∧ z ≠ t+b := by
    by_contra! h
    have small : S ⊆ ({p,t+b} : Set ℝ²) := by
      intro z hz
      by_cases eq : z = p
      · exact Or.inl eq
      · exact Or.inr (h z hz eq)
    have bound := (Set.ncard_le_ncard small (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    rw [card, Set.ncard_singleton] at bound
    omega
  obtain ⟨z,hz,zp,zb⟩ := third
  rcases sub hz with zo | ⟨c,hc,rfl⟩
  · exact oldPair ⟨p,hpOld⟩ ⟨z,zo⟩ (fun eq => zp (congrArg Subtype.val eq.symm))
      ⟨b,hb⟩ (wedge_collinear col hp hy hz)
  · have bc : (⟨b,hb⟩ : B) ≠ ⟨c,hc⟩ := fun eq =>
      zb (congrArg (fun z : B => t+z.val) eq.symm)
    apply newPair ⟨p,hpOld⟩ ⟨b,hb⟩ ⟨c,hc⟩ bc
    simpa only [add_sub_add_left_eq_sub] using wedge_collinear col hy hp hz
structure TranslationCenters (O B I : Finset ℝ²) (t : ℝ²) : Prop where
  sep : ∀ o : O, ∀ b : B, o.val ≠ t+b.val
  oldPair : ∀ x y : O, x ≠ y → ∀ b : B, wedge (t+b.val-x.val) (y.val-x.val) ≠ 0
  newPair : ∀ x : O, ∀ b c : B, b ≠ c → wedge (x.val-(t+b.val)) (c.val-b.val) ≠ 0
  centers : NonCollinearFor 5 (centerSet O B t)
  pin_ne : ∀ i : I, t-i.val ≠ 0
  pin_pair : ∀ i j : I, i ≠ j → wedge (t-i.val) (t-j.val) ≠ 0
  mate_mem : ∀ (b : B) (i : I), i.val+b.val ∈ O
  mate_eq : ∀ (b : B) (i : I), ∀ q ∈ centerSet O B t, q ≠ t+b.val →
    wedge (t-i.val) (q-(t+b.val)) = 0 → q = i.val+b.val
theorem TranslationCenters.mate {O B I : Finset ℝ²} {t : ℝ²} (h : TranslationCenters O B I t)
    (b : B) (i : I) : ∃ o : O, ∀ q ∈ centerSet O B t, q ≠ t+b.val →
      wedge (t-i.val) (q-(t+b.val)) = 0 → q = o.val :=
  ⟨⟨i.val+b.val,h.mate_mem b i⟩,h.mate_eq b i⟩
private def unitX : ℝ² := !₂[1,0]
private theorem unitX_ne : unitX ≠ 0 := fun eq => by
  have eq' := congrArg (fun x : ℝ² => x 0) eq
  exact one_ne_zero (show (1:ℝ)=0 from eq')
theorem translation_centers_eventually (A B I : Finset ℝ²) (aNonempty : A.Nonempty)
    (pins : I ⊆ A) (cap : NonCollinearFor 5 (↑(A+B) : Set ℝ²)) :
    ∀ᶠ n : ℕ in cofinite, TranslationCenters (A+B) B I (translationParabola n) := by
  let O := A+B
  let V := (O-B) ∪ I
  let W := insert unitX ((O-O) ∪ (B-B) ∪ (I-I))
  filter_upwards [eventually_avoids_direction_list V W] with n hn
  let t := translationParabola n
  have good {v w : ℝ²} (hv : v ∈ V) (hw : w ∈ W) (ne : w ≠ 0) :
      wedge (t-v) w ≠ 0 := hn _ hv _ hw ne
  have oldBase (o : O) (b : B) : o.val-b.val ∈ V :=
    Finset.mem_union_left _ (Finset.sub_mem_sub o.property b.property)
  have pinBase (i : I) : i.val ∈ V := Finset.mem_union_right _ i.property
  have ov (o p : O) : o.val-p.val ∈ W := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.sub_mem_sub o.property p.property)))
  have bv (b c : B) : b.val-c.val ∈ W := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.sub_mem_sub b.property c.property)))
  have iv (i j : I) : i.val-j.val ∈ W := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.sub_mem_sub i.property j.property))
  have away {v : ℝ²} (hv : v ∈ V) : t ≠ v := by
    intro eq
    apply good hv (Finset.mem_insert_self _ _) unitX_ne
    simp [eq,wedge]
  have sep (o : O) (b : B) : o.val ≠ t+b.val :=
    fun eq => away (oldBase o b) (eq_sub_iff_add_eq.mpr eq.symm)
  have oldPair (x y : O) (xy : x ≠ y) (b : B) : wedge (t+b.val-x.val) (y.val-x.val) ≠ 0 := by
    have e : t+b.val-x.val = t-(x.val-b.val) := by abel
    rw [e]
    exact good (oldBase x b) (ov y x) (sub_ne_zero.mpr (fun eq => xy (Subtype.ext eq.symm)))
  have newPair (x : O) (b c : B) (bc : b ≠ c) : wedge (x.val-(t+b.val)) (c.val-b.val) ≠ 0 := by
    have e : x.val-(t+b.val) = -(t-(x.val-b.val)) := by abel
    rw [e]
    intro hz
    apply good (oldBase x b) (bv c b) (sub_ne_zero.mpr fun eq => bc (Subtype.ext eq.symm))
    simp only [wedge, PiLp.neg_apply] at hz
    unfold wedge
    linear_combination -hz
  obtain ⟨a,ha⟩ := aNonempty
  have newCap : NonCollinearFor 5 ((fun b : ℝ² => t+b) '' (B : Set ℝ²)) := by
    apply DensifyFiniteSums.cap_from_injection _ (O : Set ℝ²) (LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) (a-t)
    · exact fun _ _ _ _ he => add_right_cancel he
    · rintro _ ⟨b,hb,rfl⟩
      change t+b+(a-t) ∈ O
      rw [show t+b+(a-t) = a+b by abel]
      exact Finset.add_mem_add ha hb
    · exact cap
  have mat (b : B) (i : I) : i.val+b.val ∈ O := Finset.add_mem_add (pins i.property) b.property
  refine ⟨sep,oldPair,newPair,centers_cap cap newCap oldPair newPair,
    fun i => sub_ne_zero.mpr (away (pinBase i)),?_,mat,?_⟩
  · intro i j ij
    have w : wedge (t-i.val) (t-j.val) = wedge (t-i.val) (i.val-j.val) := by
      simp only [wedge, PiLp.sub_apply]
      ring
    rw [w]
    exact good (pinBase i) (iv i j) (sub_ne_zero.mpr (fun e => ij (Subtype.ext e)))
  · intro b i q hq diff eq
    rcases hq with ho | ⟨c,hc,rfl⟩
    · by_contra ne
      have obs : wedge (t-i.val) (q-(t+b.val)) = wedge (t-i.val) (q-(i.val+b.val)) := by
        simp only [wedge, PiLp.sub_apply, PiLp.add_apply]
        ring
      exact good (pinBase i) (ov ⟨q,ho⟩ ⟨_,mat b i⟩) (sub_ne_zero.mpr ne) (obs ▸ eq)
    · have ne : c ≠ b.val := fun he => diff (congrArg (t+·) he)
      exact (good (pinBase i) (bv ⟨c,hc⟩ b) (sub_ne_zero.mpr ne)
        (by simpa only [add_sub_add_left_eq_sub] using eq)).elim
theorem translation_centers (A B I : Finset ℝ²) (aNonempty : A.Nonempty) (pins : I ⊆ A)
    (cap : NonCollinearFor 5 (↑(A+B) : Set ℝ²)) :
    ∃ n : ℕ, TranslationCenters (A+B) B I (translationParabola n) :=
  (translation_centers_eventually A B I aNonempty pins cap).exists
def centerMarks (O B : Finset ℝ²) (t : ℝ²) : Finset ℝ² := O ∪ B.image (fun x => t+x)
@[simp] theorem coe_centerMarks (O B : Finset ℝ²) (t : ℝ²) :
    (centerMarks O B t : Set ℝ²) = centerSet O B t := by
  simp [centerMarks, centerSet]
def centerDirections (O B : Finset ℝ²) (t : ℝ²) : Finset ℝ² :=
  (centerMarks O B t - centerMarks O B t).erase 0
theorem centerDirections_ne {O B : Finset ℝ²} {t d : ℝ²}
    (h : d ∈ centerDirections O B t) : d ≠ 0 := (Finset.mem_erase.mp h).1
theorem center_difference_mem {O B : Finset ℝ²} {t x y : ℝ²}
    (hx : x ∈ centerSet O B t) (hy : y ∈ centerSet O B t) (hxy : x ≠ y) :
    x-y ∈ centerDirections O B t := by
  apply Finset.mem_erase.mpr
  refine ⟨sub_ne_zero.mpr hxy, Finset.sub_mem_sub ?_ ?_⟩
  · change x ∈ (centerMarks O B t : Set ℝ²)
    rwa [coe_centerMarks]
  · change y ∈ (centerMarks O B t : Set ℝ²)
    rwa [coe_centerMarks]
theorem TranslationCenters.pin_direction_mem {O B I : Finset ℝ²} {t : ℝ²}
    (h : TranslationCenters O B I t) (b : B) (i : I) : t-i.val ∈ centerDirections O B t := by
  have dir := center_difference_mem (O := O) (B := B) (t := t) (x := t+b.val)
    (y := i.val+b.val) (Or.inr ⟨b.val,b.property,rfl⟩) (Or.inl (h.mate_mem b i))
    (fun e => h.pin_ne i (sub_eq_zero.mpr (add_right_cancel e)))
  simpa only [add_sub_add_right_eq_sub] using dir
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ScaffoldRailIntersection
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry Filter
open scoped Topology
def railHit (r v w d : ℝ²) : ℝ² :=
  r + (wedge (w-r) d / wedge v d) • v
theorem railHit_rail (r v w d : ℝ²) : railHit r v w d ∈ line[ℝ, r, r+v] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨wedge (w-r) d / wedge v d, ?_⟩
  simp [railHit,AffineMap.lineMap_apply_module',add_comm]
theorem railHit_on_transversal (r v w d : ℝ²) (hd : wedge v d ≠ 0) :
    railHit r v w d = w + (wedge (w-r) v / wedge v d) • d := by
  ext i
  change r i + (wedge (w-r) d / wedge v d) * v i = w i + (wedge (w-r) v / wedge v d) * d i
  field_simp [hd]
  fin_cases i <;> simp [wedge] <;> ring
def pinDir (t a w : ℝ²) (ε : ℝ) : ℝ² := t-a + ε • w
theorem pinDir_tendsto (t a w : ℝ²) :
    Tendsto (pinDir t a w) (𝓝[>] 0) (𝓝 (t-a)) := by
  have scale : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  change Tendsto (fun ε : ℝ => t-a + ε • w) _ _
  simpa only [zero_smul, add_zero] using
    (tendsto_const_nhds (x := t-a)).add (scale.smul (tendsto_const_nhds (x := w)))
private theorem wedge_left_tendsto {X : Type*} {l : Filter X} {f : X → ℝ²} {b : ℝ²}
    (v : ℝ²) (hf : Tendsto f l (𝓝 b)) :
    Tendsto (fun x => wedge v (f x)) l (𝓝 (wedge v b)) := by
  have coord (i : Fin 2) : Tendsto (fun x => f x i) l (𝓝 (b i)) :=
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) i).tendsto b).comp hf
  exact ((tendsto_const_nhds (x := v 0)).mul (coord 1)).sub
    ((tendsto_const_nhds (x := v 1)).mul (coord 0))
theorem railHit_tendsto (r v w t a : ℝ²) (hd : wedge v (t-a) ≠ 0) :
    Tendsto (fun ε => railHit r v w (pinDir t a w ε)) (𝓝[>] 0)
      (𝓝 (railHit r v w (t-a))) := by
  have h := pinDir_tendsto t a w
  exact tendsto_const_nhds.add (((wedge_left_tendsto (w-r) h).div (wedge_left_tendsto v h) hd).smul
    tendsto_const_nhds)
theorem railHit_physical_transversal (r v w t a : ℝ²) (ε : ℝ)
    (hd : wedge v (pinDir t a w ε) ≠ 0) :
    t + ε • railHit r v w (pinDir t a w ε) ∈ line[ℝ, a, t + ε • w] := by
  rw [railHit_on_transversal r v w _ hd]
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨1 + ε * (wedge (w-r) v / wedge v (pinDir t a w ε)), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  unfold pinDir
  module
theorem eventually_railHit_incident (r v w t a : ℝ²) (hd : wedge v (t-a) ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (t + ε • railHit r v w (pinDir t a w ε) ∈ line[ℝ, a, t + ε • w]) ∧
      (t + ε • railHit r v w (pinDir t a w ε) ∈ line[ℝ, t+ε•r, t+ε•(r+v)]) := by
  filter_upwards [(wedge_left_tendsto v (pinDir_tendsto t a w)).eventually_ne hd] with ε hε
  refine ⟨railHit_physical_transversal r v w t a ε hε, ?_⟩
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨wedge (w-r) (pinDir t a w ε) / wedge v (pinDir t a w ε), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  unfold railHit
  module
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ScaffoldPinTransversal
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry Filter
open scoped Classical
abbrev railLine (r v : ℝ²) := line[ℝ, r, r+v]
theorem on_rail_iff {r v x : ℝ²} : x ∈ railLine r v ↔ ∃ s : ℝ, x = r+s•v := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_left]
  simp only [eq_comm, add_comm r]
theorem wedge_of_on_rail {r v x : ℝ²} (h : x ∈ railLine r v) : wedge (x-r) v = 0 := by
  obtain ⟨s,rfl⟩ := on_rail_iff.mp h
  simp only [add_sub_cancel_left, wedge, PiLp.smul_apply, smul_eq_mul]
  ring
theorem on_rail_of_wedge {r v x : ℝ²} (hv : v ≠ 0) (h : wedge (x-r) v = 0) :
    x ∈ railLine r v := by
  apply on_rail_iff.mpr
  simp only [wedge, PiLp.sub_apply] at h
  by_cases h₀ : v 0 = 0
  · have h₁ : v 1 ≠ 0 := by
      intro h₁
      apply hv
      ext i
      fin_cases i
      · exact h₀
      · exact h₁
    refine ⟨(x 1-r 1)/v 1, ?_⟩
    ext i
    fin_cases i
    · change x 0 = r 0 + _ * v 0
      rw [h₀, mul_zero, add_zero]
      rw [h₀, mul_zero, sub_zero] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h₁)
    · change x 1 = r 1 + (x 1-r 1)/v 1 * v 1
      rw [div_mul_cancel₀ _ h₁]
      ring
  · refine ⟨(x 0-r 0)/v 0, ?_⟩
    ext i
    fin_cases i
    · change x 0 = r 0 + (x 0-r 0)/v 0 * v 0
      rw [div_mul_cancel₀ _ h₀]
      ring
    · change x 1 = r 1 + (x 0-r 0)/v 0 * v 1
      field_simp [h₀]
      linear_combination -h
theorem rails_ne_of_transverse {r v p d : ℝ²} (hd : wedge v d ≠ 0) :
    railLine r v ≠ railLine p d := by
  intro eq
  have one : r ∈ railLine p d := eq ▸ left_mem_affineSpan_pair ℝ r (r+v)
  have two : r+v ∈ railLine p d := eq ▸ right_mem_affineSpan_pair ℝ r (r+v)
  have h := wedge_of_on_rail one
  have h' := wedge_of_on_rail two
  apply hd
  simp only [wedge,PiLp.sub_apply,PiLp.add_apply] at h h' ⊢
  linear_combination h'-h
private theorem pair_intersection_finite {a b c d : ℝ²}
    (ne : line[ℝ,a,b] ≠ line[ℝ,c,d]) :
    ((line[ℝ,a,b] : Set ℝ²) ∩ (line[ℝ,c,d] : Set ℝ²)).Finite := by
  apply Set.Subsingleton.finite
  intro x ⟨xa,xc⟩ y ⟨ya,yc⟩
  by_contra hxy
  exact ne ((affineSpan_pair_eq_of_mem_of_mem_of_ne xa ya hxy).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne xc yc hxy))
private theorem parabola_rail_misses (F : Set ℝ²) (fin : F.Finite) {u : ℝ²} (ne : u ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, ∀ p ∈ F, p ∉ railLine (translationParabola n) u := by
  filter_upwards [eventually_avoids_direction_list fin.toFinset {u}] with n hn p hp on
  apply hn p (fin.mem_toFinset.mpr hp) u (Finset.mem_singleton_self _) ne
  have bad := wedge_of_on_rail on
  simp only [wedge,PiLp.sub_apply] at bad ⊢
  linear_combination -bad
theorem eventually_transversal_avoids {ι : Type*} [Finite ι] (r v : ι → ℝ²) (u : ℝ²)
    (hu : u ≠ 0) (trans : ∀ i, wedge (v i) u ≠ 0)
    (P : Finset ℝ²) (F : Finset (ℝ² × ℝ²)) :
    ∀ᶠ n : ℕ in cofinite, let w := translationParabola n
      (∀ x ∈ P, x ∉ railLine w u) ∧
      (∀ i, ∀ f ∈ F, railLine (r i) (v i) ≠ line[ℝ,f.1,f.2] →
        railHit (r i) (v i) w u ∉ line[ℝ,f.1,f.2]) := by
  have one (i : ι) (f : F) : ∀ᶠ n : ℕ in cofinite,
      railLine (r i) (v i) ≠ line[ℝ,f.val.1,f.val.2] →
      railHit (r i) (v i) (translationParabola n) u ∉ line[ℝ,f.val.1,f.val.2] := by
    by_cases same : railLine (r i) (v i) = line[ℝ,f.val.1,f.val.2]
    · exact Eventually.of_forall fun _ ne => (ne same).elim
    filter_upwards [parabola_rail_misses _ (pair_intersection_finite same) hu] with n hn _ on
    apply hn _ ⟨railHit_rail _ _ _ _,on⟩
    exact on_rail_iff.mpr ⟨_, railHit_on_transversal _ _ _ _ (trans i)⟩
  filter_upwards [parabola_rail_misses _ P.finite_toSet hu,
    eventually_all.mpr fun i => eventually_all.mpr (one i)] with n p f
  exact ⟨p, fun i l hl => f i ⟨l,hl⟩⟩
structure PinTransversal (P D : Finset ℝ²) (r v : Fin 3 → ℝ²) (u w : ℝ²) : Prop where
  no_old : ∀ x ∈ P, x ∉ railLine w u
  on_own : ∀ i, railHit (r i) (v i) w u ∈ railLine (r i) (v i)
  on_new : ∀ i, railHit (r i) (v i) w u ∈ railLine w u
  off_other : ∀ i j, i ≠ j → railHit (r i) (v i) w u ∉ railLine (r j) (v j)
  injective : Function.Injective (fun i => railHit (r i) (v i) w u)
  off_old : ∀ i, railHit (r i) (v i) w u ∉ P
  pair_line : ∀ i, ∀ x ∈ P, ∀ y ∈ P, railHit (r i) (v i) w u ∈ line[ℝ,x,y] →
    line[ℝ,x,y] = railLine (r i) (v i)
  old_chord : ∀ i, ∀ x ∈ P, ∀ d ∈ D, wedge (railHit (r i) (v i) w u - x) d ≠ 0
theorem pin_transversal_eventually (P D : Finset ℝ²) (r v : Fin 3 → ℝ²) (u : ℝ²)
    (hu : u ≠ 0) (trans : ∀ i, wedge (v i) u ≠ 0)
    (different : Function.Injective (fun i => railLine (r i) (v i)))
    (clear : ∀ i, ∀ d ∈ D, wedge (v i) d ≠ 0) :
    ∀ᶠ n : ℕ in cofinite, PinTransversal P D r v u (translationParabola n) := by
  let railPairs := Finset.univ.image (fun j => (r j, r j + v j))
  let blocked := (P ×ˢ D).image (fun p => (p.1, p.1 + p.2))
  let F := railPairs ∪ (P ×ˢ P) ∪ blocked
  filter_upwards [eventually_transversal_avoids r v u hu trans P F] with n safe
  let w := translationParabola n
  let Z := fun i => railHit (r i) (v i) w u
  have own (i) : Z i ∈ railLine (r i) (v i) := railHit_rail _ _ _ _
  have on (i) : Z i ∈ railLine w u := on_rail_iff.mpr ⟨_,railHit_on_transversal _ _ _ _ (trans i)⟩
  have other (i j) (ij : i ≠ j) : Z i ∉ railLine (r j) (v j) :=
    safe.2 i (r j,r j+v j) (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) (different.ne ij)
  refine ⟨safe.1,own,on,other,?_,fun i hi => safe.1 _ hi (on i),?_,?_⟩
  · intro i j eq
    by_contra ne
    change Z i = Z j at eq
    exact other i j ne (by rw [eq]; exact own j)
  · intro i x hx y hy hit
    by_contra ne
    exact safe.2 i (x,y) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_product.mpr ⟨hx,hy⟩))) (Ne.symm ne) hit
  · intro i x hx d hd bad
    have wd := clear i d hd
    have dn : d ≠ 0 := fun eq => wd (by simp [eq,wedge])
    apply safe.2 i (x,x+d) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x,d),Finset.mem_product.mpr ⟨hx,hd⟩,rfl⟩)) (rails_ne_of_transverse wd)
    exact on_rail_of_wedge dn bad
theorem pin_transversal (P D : Finset ℝ²) (r v : Fin 3 → ℝ²) (u : ℝ²)
    (hu : u ≠ 0) (trans : ∀ i, wedge (v i) u ≠ 0)
    (different : Function.Injective (fun i => railLine (r i) (v i)))
    (clear : ∀ i, ∀ d ∈ D, wedge (v i) d ≠ 0) :
    ∃ n : ℕ, PinTransversal P D r v u (translationParabola n) :=
  (pin_transversal_eventually P D r v u hu trans different clear).exists
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ScaffoldPinCap
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry
open scoped Classical
def pinMarks (r v : Fin 3 → ℝ²) (u w : ℝ²) : Finset ℝ² :=
  Finset.univ.image (fun i => railHit (r i) (v i) w u)
variable {P D : Finset ℝ²} {r v : Fin 3 → ℝ²} {u w : ℝ²}
theorem PinTransversal.card (h : PinTransversal P D r v u w) : (pinMarks r v u w).card = 3 := by
  simp [pinMarks, Finset.card_image_of_injective _ h.injective]
theorem PinTransversal.disjoint (h : PinTransversal P D r v u w) : Disjoint P (pinMarks r v u w) := by
  apply Finset.disjoint_left.mpr
  rintro x hp hq
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
  exact h.off_old i hp
theorem PinTransversal.expandedCard (h : PinTransversal P D r v u w) :
    (P ∪ pinMarks r v u w).card = P.card+3 := by
  rw [Finset.card_union_of_disjoint h.disjoint,h.card]
theorem PinTransversal.other_pair_line (h : PinTransversal P D r v u w) {x y : ℝ²}
    (hx : x ∈ P) (hy : y ∈ P) (other : ∀ i, line[ℝ,x,y] ≠ railLine (r i) (v i)) :
    (P ∪ pinMarks r v u w).filter (fun p => p ∈ line[ℝ,x,y]) =
    P.filter (fun p => p ∈ line[ℝ,x,y]) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_union.mp hz with hP | hi
    · exact Finset.mem_filter.mpr ⟨hP,hp⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
      exact (other i (h.pair_line i x hx y hy hp)).elim
  · intro hp
    obtain ⟨hz,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hz,hp⟩
theorem PinTransversal.expandedCap (h : PinTransversal P D r v u w)
    (old : NonCollinearFor 5 (P : Set ℝ²))
    (railCount : ∀ i, (P.filter fun x => x ∈ railLine (r i) (v i)).card ≤ 3) :
    NonCollinearFor 5 (↑(P ∪ pinMarks r v u w) : Set ℝ²) := by
  intro S sub fin card col
  let T := fin.toFinset
  let N := pinMarks r v u w
  have sizeT : T.card = 5 := (Set.ncard_eq_toFinset_card S fin).symm.trans card
  have incl : T ⊆ P ∪ N := fun _ hx => sub (fin.mem_toFinset.mp hx)
  by_cases allOld : T ⊆ P
  · exact old _ (fun _ hx => allOld (fin.mem_toFinset.mpr hx)) fin card col
  obtain ⟨z,hz,nz⟩ := Finset.not_subset.mp allOld
  have zn := (Finset.mem_union.mp (incl hz)).resolve_left nz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp zn
  by_cases many : 1 < (T ∩ P).card
  · obtain ⟨x,y,hx,hy,diff⟩ := Finset.one_lt_card_iff.mp many
    obtain ⟨xT,xP⟩ := Finset.mem_inter.mp hx
    obtain ⟨yT,yP⟩ := Finset.mem_inter.mp hy
    have on {p} (hp : p ∈ T) : p ∈ line[ℝ,x,y] :=
      col.mem_affineSpan_of_mem_of_ne (fin.mem_toFinset.mp xT) (fin.mem_toFinset.mp yT)
        (fin.mem_toFinset.mp hp) diff
    have same := h.pair_line i x xP y yP (on hz)
    have subset : T ⊆ insert (railHit (r i) (v i) w u) (P.filter fun z => z ∈ railLine (r i) (v i)) := by
      intro p hp
      have po : p ∈ railLine (r i) (v i) := same ▸ on hp
      rcases Finset.mem_union.mp (incl hp) with op | np
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨op,po⟩)
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp np
        by_cases eq : j=i
        · subst j
          exact Finset.mem_insert_self _ _
        · exact (h.off_other j i eq po).elim
    have count := (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)
    have bound := railCount i
    omega
  · have subset : T ⊆ (T∩P) ∪ N := by
      intro p hp
      rcases Finset.mem_union.mp (incl hp) with op|np
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp,op⟩)
      · exact Finset.mem_union_right _ np
    have count := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
    have sizeN : N.card = 3 := h.card
    omega
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ScaffoldAllPins
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry
open scoped Classical
variable {σ : Type*}
private theorem wedge_swap (v w : ℝ²) : wedge w v = - wedge v w := by unfold wedge; ring
private theorem wedge_rev (x y d : ℝ²) : wedge (x-y) d = - wedge (y-x) d := by
  simp only [wedge,PiLp.sub_apply]
  ring
private theorem chord_parameter {x y w u : ℝ²} (hx : x ∈ railLine w u) (hy : y ∈ railLine w u)
    (ne : x ≠ y) : ∃ a : ℝ, a ≠ 0 ∧ y-x = a•u := by
  obtain ⟨s,rfl⟩ := on_rail_iff.mp hx
  obtain ⟨t,rfl⟩ := on_rail_iff.mp hy
  refine ⟨t-s, sub_ne_zero.mpr (fun eq => ne (eq ▸ rfl)), ?_⟩
  rw [sub_smul,add_sub_add_left_eq_sub]
structure PinSystem (P D : Finset ℝ²) (r v : σ → Fin 3 → ℝ²) (u : σ → ℝ²) : Prop where
  cap : NonCollinearFor 5 (P : Set ℝ²)
  clear : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ d ∈ D, wedge (y-x) d ≠ 0
  dir : ∀ s, u s ∈ D
  dir_ne : ∀ s, u s ≠ 0
  rail_clear : ∀ s j, ∀ d ∈ D, wedge (v s j) d ≠ 0
  rails : Function.Injective (fun e : σ × Fin 3 => railLine (r e.1 e.2) (v e.1 e.2))
  base : ∀ s j, r s j ∈ P
  endpt : ∀ s j, r s j + v s j ∈ P
  capacity : ∀ s j, (P.filter fun z => z ∈ railLine (r s j) (v s j)).card ≤ 3
structure PinStage (P D : Finset ℝ²) (r v : σ → Fin 3 → ℝ²) (u : σ → ℝ²)
    (A : Finset σ) (w : σ → ℝ²) (Z : Finset ℝ²) : Prop where
  old : P ⊆ Z
  mem : ∀ x, x ∈ Z ↔ x ∈ P ∨ ∃ s ∈ A, x ∈ pinMarks (r s) (v s) (u s) (w s)
  cap : NonCollinearFor 5 (Z : Set ℝ²)
  card : Z.card = P.card + 3*A.card
  unused : ∀ s, s ∉ A → ∀ j, (Z.filter fun x => x ∈ railLine (r s j) (v s j)) =
    P.filter fun x => x ∈ railLine (r s j) (v s j)
  geometry : ∀ s ∈ A, PinTransversal P D (r s) (v s) (u s) (w s)
  detect : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ∀ d ∈ D, wedge (y-x) d = 0 →
    ∃ s ∈ A, x ∈ pinMarks (r s) (v s) (u s) (w s) ∧
      ∃ a : ℝ, a ≠ 0 ∧ y-x = a•u s
  only : ∀ s ∈ A, ∀ x ∈ pinMarks (r s) (v s) (u s) (w s), ∀ y ∈ Z,
    wedge (u s) (y-x) = 0 → y ∈ pinMarks (r s) (v s) (u s) (w s)
private theorem sub_pin_transversal {P Z D : Finset ℝ²} {r v : Fin 3 → ℝ²} {w u : ℝ²}
    (h : PinTransversal Z D r v u w) (sub : P ⊆ Z) : PinTransversal P D r v u w :=
  ⟨fun _ hx => h.no_old _ (sub hx), h.on_own, h.on_new, h.off_other, h.injective,
   fun i hx => h.off_old i (sub hx), fun i x hx y hy => h.pair_line i x (sub hx) y (sub hy),
   fun i x hx => h.old_chord i x (sub hx)⟩
private theorem zeroStage {P D : Finset ℝ²} {r v : σ → Fin 3 → ℝ²} {u : σ → ℝ²}
    (base : PinSystem P D r v u) : PinStage P D r v u ∅ (fun _ => 0) P := by
  refine ⟨Finset.Subset.rfl,by simp,base.cap,by simp,fun _ _ _ => rfl,
    by simp,?_,by simp⟩
  intro x hx y hy ne d hd eq
  exact (base.clear x hx y hy ne d hd eq).elim
private theorem addStage {P D Z : Finset ℝ²} {r v : σ → Fin 3 → ℝ²} {u w : σ → ℝ²}
    (base : PinSystem P D r v u) {A : Finset σ} {s : σ} (fresh : s ∉ A)
    (prior : PinStage P D r v u A w Z) :
    ∃ w' Z', PinStage P D r v u (insert s A) w' Z' := by
  have diff : Function.Injective (fun j => railLine (r s j) (v s j)) := by
    intro i j eq
    exact (Prod.mk.inj (base.rails (a₁ := (s,i)) (a₂ := (s,j)) eq)).2
  obtain ⟨n,h⟩ := pin_transversal Z D (r s) (v s) (u s) (base.dir_ne s)
    (fun i => base.rail_clear s i _ (base.dir s)) diff (base.rail_clear s)
  let p := translationParabola n
  let N := pinMarks (r s) (v s) (u s) p
  let w' := Function.update w s p
  have peq : w' s = p := Function.update_self ..
  have weq {j} (hj : j ∈ A) : w' j = w j :=
    Function.update_of_ne (show j ≠ s from fun hit => fresh (hit ▸ hj)) ..
  have N_on {x} (hx : x ∈ N) : x ∈ railLine p (u s) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h.on_new i
  have avoid {x y d} (hx : x ∈ Z) (hy : y ∈ N) (hd : d ∈ D) : wedge (y-x) d ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact h.old_chord i x hx d hd
  have zs {x} {j} (hj : j ∈ A) (hx : x ∈ pinMarks (r j) (v j) (u j) (w j)) : x ∈ Z :=
    (prior.mem _).mpr (Or.inr ⟨_,hj,hx⟩)
  refine ⟨w',Z ∪ N,prior.old.trans Finset.subset_union_left,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hz|hn
      · rcases (prior.mem _).mp hz with op|⟨j,hj,hk⟩
        · exact Or.inl op
        · exact Or.inr ⟨j,Finset.mem_insert_of_mem hj,by rwa [weq hj]⟩
      · exact Or.inr ⟨s,Finset.mem_insert_self _ _,by rwa [peq]⟩
    · rintro (op|⟨j,hj,hx⟩)
      · exact Finset.mem_union_left _ (prior.old op)
      · rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [peq] at hx
          exact Finset.mem_union_right _ hx
        · rw [weq hj] at hx
          exact Finset.mem_union_left _ (zs hj hx)
  · apply h.expandedCap prior.cap
    intro j
    rw [prior.unused s fresh j]
    exact base.capacity s j
  · rw [h.expandedCard,prior.card,Finset.card_insert_of_notMem fresh]
    omega
  · intro j hj k
    have jn : j ≠ s ∧ j ∉ A := by simpa only [Finset.mem_insert,not_or] using hj
    have other (i : Fin 3) : railLine (r j k) (v j k) ≠ railLine (r s i) (v s i) := by
      intro eq
      exact jn.1 (Prod.mk.inj (base.rails (a₁ := (j,k)) (a₂ := (s,i)) eq)).1
    exact (h.other_pair_line (prior.old (base.base j k)) (prior.old (base.endpt j k)) other).trans
      (prior.unused j jn.2 k)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [peq]
      exact sub_pin_transversal h prior.old
    · rw [weq hj]
      exact prior.geometry j hj
  · intro x hx y hy ne d hd eq
    rcases Finset.mem_union.mp hx with ox|nx <;> rcases Finset.mem_union.mp hy with oy|ny
    · obtain ⟨j,hj,hh,hh'⟩ := prior.detect x ox y oy ne d hd eq
      exact ⟨j,Finset.mem_insert_of_mem hj,by rwa [weq hj],hh'⟩
    · exact (avoid ox ny hd eq).elim
    · exact (avoid oy nx hd (by rw [wedge_rev x y d,eq,neg_zero])).elim
    · exact ⟨s,Finset.mem_insert_self _ _,by rwa [peq],chord_parameter (N_on nx) (N_on ny) ne⟩
  · intro j hj x hx y hy hz
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [peq] at hx ⊢
      rcases Finset.mem_union.mp hy with oy|ny
      · apply False.elim
        apply avoid oy hx (base.dir j)
        rw [wedge_rev x y, wedge_swap (u j) (y-x),hz]
        simp
      · exact ny
    · rw [weq hj] at hx ⊢
      rcases Finset.mem_union.mp hy with oy|ny
      · exact prior.only _ hj x hx y oy hz
      · exact (avoid (zs hj hx) ny (base.dir j) (by rw [wedge_swap (u j) (y-x),hz,neg_zero])).elim
theorem all_pin_stages {P D : Finset ℝ²} {r v : σ → Fin 3 → ℝ²} {u : σ → ℝ²}
    (base : PinSystem P D r v u) (A : Finset σ) :
    ∃ w Z, PinStage P D r v u A w Z := by
  induction A using Finset.induction_on with
  | empty => exact ⟨_,_,zeroStage base⟩
  | insert s A fresh ih =>
    obtain ⟨w,Z,prior⟩ := ih
    exact addStage base fresh prior
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ScaffoldOrientation
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry Polynomial Filter
open scoped Classical Polynomial Pointwise
private def rotateMap (s : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun v := !₂[v 0 - s*v 1, v 1 + s*v 0]
  map_add' x y := by
    ext i
    fin_cases i
    · change (x 0+y 0)-s*(x 1+y 1) = (x 0-s*x 1)+(y 0-s*y 1)
      ring
    · change (x 1+y 1)+s*(x 0+y 0) = (x 1+s*x 0)+(y 1+s*y 0)
      ring
  map_smul' c x := by
    ext i
    fin_cases i
    · change c*x 0 - s*(c*x 1) = c*(x 0-s*x 1)
      ring
    · change c*x 1 + s*(c*x 0) = c*(x 1+s*x 0)
      ring
private theorem rotate_inj (s : ℝ) : Function.Injective (rotateMap s) := by
  intro x y eq
  have h0 : x 0-s*x 1 = y 0-s*y 1 := congrArg (fun p : ℝ² => p 0) eq
  have h1 : x 1+s*x 0 = y 1+s*y 0 := congrArg (fun p : ℝ² => p 1) eq
  have pos : 1+s^2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change x 0 = y 0
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left pos
    linear_combination h0+s*h1
  · change x 1 = y 1
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left pos
    linear_combination h1-s*h0
def orient (s : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² :=
  LinearEquiv.ofBijective (rotateMap s)
    ⟨rotate_inj s,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (rotate_inj s)⟩
theorem orient_zero (s : ℝ) (v : ℝ²) : orient s v 0 = v 0-s*v 1 := rfl
theorem orient_one (s : ℝ) (v : ℝ²) : orient s v 1 = v 1+s*v 0 := rfl
private theorem orient_one_chord (x d : ℝ²) (hx : x ≠ 0) (hd : d ≠ 0) :
    ∀ᶠ s : ℝ in cofinite, wedge (orient s x) d ≠ 0 := by
  let P : ℝ[X] := (C (x 0)-X*C (x 1))*C (d 1) - (C (x 1)+X*C (x 0))*C (d 0)
  have ev (s : ℝ) : P.eval s = wedge (orient s x) d := by
    simp [P,wedge,orient_zero,orient_one]
    ring
  have pn : P ≠ 0 := by
    intro e
    have each (s : ℝ) : (x 0-s*x 1)*d 1 - (x 1+s*x 0)*d 0 = 0 := by
      change wedge (orient s x) d = 0
      rw [← ev,e,Polynomial.eval_zero]
    have a := each 0
    have b := each 1
    have ss : x 0^2 + x 1^2 ≠ 0 := by
      intro z
      apply hx
      ext i
      fin_cases i
      · change x 0 = 0
        nlinarith [sq_nonneg (x 1)]
      · change x 1 = 0
        nlinarith [sq_nonneg (x 0)]
    apply hd
    ext i
    fin_cases i
    · change d 0 = 0
      apply (mul_eq_zero.mp ?_).resolve_left ss
      linear_combination (x 0)*(a-b)-(x 1)*a
    · change d 1 = 0
      apply (mul_eq_zero.mp ?_).resolve_left ss
      linear_combination (x 1)*(a-b)+(x 0)*a
  filter_upwards [(Polynomial.finite_setOfPred_isRoot (p := P) pn).compl_mem_cofinite] with s hs
  change P.eval s ≠ 0 at hs
  rwa [ev] at hs
theorem eventual_orientation (P D : Finset ℝ²) : ∀ᶠ n : ℕ in cofinite,
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ d ∈ D, d ≠ 0 →
      wedge (orient n x - orient n y) d ≠ 0 := by
  have one (x y : P) (d : D) : ∀ᶠ s : ℝ in cofinite, x ≠ y → (d : ℝ²) ≠ 0 →
      wedge (orient s (x.val-y.val)) d ≠ 0 := by
    by_cases xy : x=y
    · exact Eventually.of_forall (fun _ ne => (ne xy).elim)
    by_cases zd : (d : ℝ²)=0
    · exact Eventually.of_forall (fun _ _ ne => (ne zd).elim)
    exact (orient_one_chord _ _ (sub_ne_zero.mpr (fun h => xy (Subtype.ext h))) zd).mono fun _ hz _ _ => hz
  have all := eventually_all.mpr fun x => eventually_all.mpr fun y => eventually_all.mpr (one x y)
  have inj : Function.Injective ((↑) : ℕ → ℝ) := Nat.cast_injective
  filter_upwards [inj.tendsto_cofinite.eventually all] with n hu x hx y hy ne d hd nz
  simpa only [map_sub] using hu ⟨x,hx⟩ ⟨y,hy⟩ ⟨d,hd⟩ (fun h => ne (congrArg Subtype.val h)) nz
theorem orient_chords (P D : Finset ℝ²) : ∃ e : ℝ² ≃ₗ[ℝ] ℝ²,
    ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ d ∈ D, d ≠ 0 → wedge (e x - e y) d ≠ 0 := by
  obtain ⟨n,hn⟩ := (eventual_orientation P D).exists
  exact ⟨orient n, hn⟩
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ScaffoldOrientChain
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry
open scoped Pointwise Classical
variable {σ : Type*}
structure ReservedRails (P : Finset ℝ²) (r v : σ → Fin 3 → ℝ²) : Prop where
  cap : NonCollinearFor 5 (P : Set ℝ²)
  nonzero : ∀ s j, v s j ≠ 0
  rails : Function.Injective (fun e : σ × Fin 3 => railLine (r e.1 e.2) (v e.1 e.2))
  base : ∀ s j, r s j ∈ P
  endpt : ∀ s j, r s j + v s j ∈ P
  capacity : ∀ s j, (P.filter fun z => z ∈ railLine (r s j) (v s j)).card ≤ 3
theorem equiv_on_rail (e : ℝ² ≃ₗ[ℝ] ℝ²) (r v x : ℝ²) :
    e x ∈ railLine (e r) (e v) ↔ x ∈ railLine r v := by
  rw [on_rail_iff,on_rail_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,e.injective (by simpa using ha)⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a,by simp⟩
private theorem rail_filter_equiv (e : ℝ² ≃ₗ[ℝ] ℝ²) (P : Finset ℝ²) (r v : ℝ²) :
    (P.image e).filter (fun p => p ∈ railLine (e r) (e v)) =
    (P.filter fun p => p ∈ railLine r v).image e := by
  ext x
  constructor
  · intro hx
    obtain ⟨inImage,hr⟩ := Finset.mem_filter.mp hx
    obtain ⟨p,oldp,rfl⟩ := Finset.mem_image.mp inImage
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨oldp,(equiv_on_rail ..).mp hr⟩,rfl⟩
  · intro hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,(equiv_on_rail ..).mpr hr⟩
theorem ReservedRails.orient {P : Finset ℝ²} {r v : σ → Fin 3 → ℝ²} (pre : ReservedRails P r v)
    (D : Finset ℝ²) (nz : ∀ d ∈ D, d ≠ 0) (u : σ → ℝ²) (dir : ∀ s, u s ∈ D) :
    ∃ e : ℝ² ≃ₗ[ℝ] ℝ², PinSystem (P.image e) D (fun s j => e (r s j))
      (fun s j => e (v s j)) u := by
  obtain ⟨e,free⟩ := orient_chords P D
  refine ⟨e,?_,?_,dir,fun s => nz _ (dir s),?_,?_,fun s j => Finset.mem_image_of_mem _ (pre.base s j),
    ?_,?_⟩
  · apply DensifyFiniteSums.cap_from_injection _ (P : Set ℝ²) e.symm.toLinearMap 0
    · exact fun _ _ _ _ he => e.symm.injective (add_right_cancel he)
    · rintro _ hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      simpa using hp
    · exact pre.cap
  · intro x hx y hy ne d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact free q hq p hp (fun eq => ne (congrArg e eq.symm)) d hd (nz d hd)
  · intro s j d hd
    have neq : r s j+v s j ≠ r s j := fun eq => pre.nonzero s j (add_eq_left.mp eq)
    have ch := free _ (pre.endpt s j) _ (pre.base s j) neq d hd (nz d hd)
    simpa only [map_add,add_sub_cancel_left] using ch
  · intro i j eq
    apply pre.rails
    change railLine (e (r i.1 i.2)) (e (v i.1 i.2)) = railLine (e (r j.1 j.2)) (e (v j.1 j.2)) at eq
    ext x
    exact (equiv_on_rail e _ _ x).symm.trans ((show e x ∈ _ ↔ e x ∈ _ by rw [eq]).trans
      (equiv_on_rail e _ _ x))
  · intro s j
    rw [← map_add]
    exact Finset.mem_image_of_mem _ (pre.endpt s j)
  · intro s j
    rw [rail_filter_equiv,Finset.card_image_of_injective _ e.injective]
    exact pre.capacity s j
theorem ReservedRails.orient_relative {P O B I : Finset ℝ²} {r v : I → Fin 3 → ℝ²}
    (pre : ReservedRails P r v) {t : ℝ²} (h : TranslationCenters O B I t) (bn : B.Nonempty) :
    ∃ e : ℝ² ≃ₗ[ℝ] ℝ², PinSystem (P.image e) (centerDirections O B t)
      (fun s j => e (r s j)) (fun s j => e (v s j)) (fun s : I => t-s.val) := by
  obtain ⟨b,hb⟩ := bn
  exact pre.orient _ (fun _ hd => centerDirections_ne hd) _ (h.pin_direction_mem ⟨b,hb⟩)
end Erdos101.FiniteClusterCap
end
end

-- Erdos101TranslatedChainCompression
section
namespace Erdos101.TranslatedChain
abbrev Label (n : ℕ) := (Fin (n+1) × Fin 24) ⊕ (Fin n × Fin 6)
def site {n : ℕ} (l : Label n) (right : Bool) : ℕ :=
  match l with
  | .inl (i,_) => i.val
  | .inr (i,_) => if right then i.val+1 else i.val
def kind {n : ℕ} : Label n → Fin 24 ⊕ Fin 6
  | .inl (_,k) => .inl k
  | .inr (_,k) => .inr k
def support {n : ℕ} (l : Label n) : Finset ℕ := {site l false, site l true}
def sites {n : ℕ} (L : Finset (Label n)) : Finset ℕ := L.biUnion support
theorem site_mem {n : ℕ} (l : Label n) (b : Bool) : site l b ∈ support l := by
  cases b <;> simp [support]
theorem sites_card {n : ℕ} (L : Finset (Label n)) : (sites L).card ≤ 2 * L.card := by
  calc
    _ ≤ ∑ l ∈ L, (support l).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ L, 2 := Finset.sum_le_sum (fun l _ => Finset.card_le_two)
    _ = 2 * L.card := by simp [mul_comm]
def siteRank (S : Finset ℕ) (i : ℕ) : ℕ := (S.filter (· < i)).card
theorem siteRank_lt {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) : siteRank S i < S.card := by
  apply Finset.card_lt_card
  exact lt_of_le_of_ne (Finset.filter_subset _ _) (fun h => by
    have hmem : i ∈ S.filter (· < i) := h.symm ▸ hi
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp hmem).2)
theorem siteRank_strict {S : Finset ℕ} {i j : ℕ} (hi : i ∈ S) (h : i < j) :
    siteRank S i < siteRank S j := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne ?_ ?_
  · intro k hk
    obtain ⟨hs,hh⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hs,hh.trans h⟩
  · intro eq
    have p : i ∈ S.filter (· < i) := eq.symm ▸ Finset.mem_filter.mpr ⟨hi,h⟩
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp p).2
theorem siteRank_injOn (S : Finset ℕ) : Set.InjOn (siteRank S) S := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact ((siteRank_strict hi h).ne eq).elim
  · exact h
  · exact ((siteRank_strict hj h).ne eq.symm).elim
theorem siteRank_succ {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    siteRank S (i+1) = siteRank S i + 1 := by
  have eq : S.filter (· < i+1) = insert i (S.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨hj,hh⟩
      by_cases hji : j=i
      · exact Or.inl hji
      · exact Or.inr ⟨hj,by omega⟩
    · rintro (rfl|⟨hj,hh⟩)
      · exact ⟨hi,by omega⟩
      · exact ⟨hj,by omega⟩
  unfold siteRank
  rw [eq,Finset.card_insert_of_notMem (by simp)]
def compress {n : ℕ} (S : Finset ℕ) (hs : S.card ≤ 6) (l : Label n)
    (h : support l ⊆ S) : Label 5 :=
  match l with
  | .inl (i,k) => .inl (⟨siteRank S i.val,(siteRank_lt (h (site_mem (.inl (i,k)) false))).trans_le hs⟩,k)
  | .inr (i,k) => .inr (⟨siteRank S i.val,by
      have hl : i.val ∈ S := h (site_mem (.inr (i,k)) false)
      have hr : i.val + 1 ∈ S := h (site_mem (.inr (i,k)) true)
      have := siteRank_lt hr
      rw [siteRank_succ hl] at this
      omega⟩,k)
@[simp] theorem kind_compress {n : ℕ} (S : Finset ℕ) (hs : S.card ≤ 6) (l : Label n)
    (h : support l ⊆ S) : kind (compress S hs l h) = kind l := by
  rcases l with ⟨i,k⟩|⟨i,k⟩ <;> rfl
theorem site_compress {n : ℕ} (S : Finset ℕ) (hs : S.card ≤ 6) (l : Label n)
    (h : support l ⊆ S) (side : Bool) :
    site (compress S hs l h) side = siteRank S (site l side) := by
  rcases l with ⟨i,k⟩|⟨i,k⟩
  · rfl
  · cases side
    · rfl
    · exact (siteRank_succ (h (site_mem (.inr (i,k)) false))).symm
theorem site_eq_compress_iff {n : ℕ} {S : Finset ℕ} {hs : S.card ≤ 6} {l m : Label n}
    {hl : support l ⊆ S} {hm : support m ⊆ S} (a b : Bool) :
    site (compress S hs l hl) a = site (compress S hs m hm) b ↔ site l a = site m b := by
  rw [site_compress,site_compress]
  exact ⟨siteRank_injOn S (hl (site_mem l a)) (hm (site_mem m b)), congrArg _⟩
theorem label_ext {n : ℕ} {l m : Label n} (hk : kind l = kind m)
    (hi : site l false = site m false) : l = m := by
  rcases l with ⟨i,a⟩|⟨i,a⟩ <;> rcases m with ⟨j,b⟩|⟨j,b⟩ <;> simp [kind] at hk
  · subst b
    exact congrArg (fun s => Sum.inl (s,a)) (Fin.ext hi)
  · subst b
    exact congrArg (fun s => Sum.inr (s,a)) (Fin.ext hi)
theorem compress_injective {n : ℕ} {S : Finset ℕ} {hs : S.card ≤ 6} {l m : Label n}
    {hl : support l ⊆ S} {hm : support m ⊆ S} (h : compress S hs l hl = compress S hs m hm) :
    l = m := by
  apply label_ext
  · simpa only [kind_compress] using congrArg kind h
  · exact (site_eq_compress_iff false false).mp (congrArg (fun v => site v false) h)
def place {n : ℕ} {X Y : Type*} (patch : Fin 24 → X → Y) (joint : Fin 6 → X → X → Y)
    (shift : Fin (n+1) → X) : Label n → Y
  | .inl (i,k) => patch k (shift i)
  | .inr (i,k) => joint k (shift i.castSucc) (shift i.succ)
def specialize {n : ℕ} {X : Type*} (S : Finset ℕ) (v : Fin 6 → X) (i : Fin (n+1)) : X :=
  if h : siteRank S i.val < 6 then v ⟨siteRank S i.val,h⟩ else v 0
theorem place_compress {n : ℕ} {X Y : Type*} (patch : Fin 24 → X → Y)
    (joint : Fin 6 → X → X → Y) (S : Finset ℕ) (hs : S.card ≤ 6)
    (v : Fin 6 → X) (l : Label n) (h : support l ⊆ S) :
    place patch joint (specialize S v) l = place patch joint v (compress S hs l h) := by
  rcases l with ⟨i,k⟩|⟨i,k⟩
  · have lo : siteRank S i.val < 6 := (siteRank_lt (h (site_mem (.inl (i,k)) false))).trans_le hs
    simp [place,compress,specialize,lo]
  · have hl : i.val ∈ S := h (site_mem (.inr (i,k)) false)
    have hr : i.val+1 ∈ S := h (site_mem (.inr (i,k)) true)
    have lo := (siteRank_lt hl).trans_le hs
    have ro := (siteRank_lt hr).trans_le hs
    have ro' : siteRank S i.val+1 < 6 := (siteRank_succ hl) ▸ ro
    simp [place,compress,specialize,lo,siteRank_succ hl,ro']
theorem sites_of_three {n : ℕ} (x y z : Label n) : (sites {x,y,z}).card ≤ 6 := by
  have h := sites_card {x,y,z}
  have h3 : ({x,y,z} : Finset (Label n)).card ≤ 3 := by
    calc
      _ ≤ ({y,z} : Finset (Label n)).card + 1 := Finset.card_insert_le ..
      _ ≤ 2+1 := Nat.add_le_add_right Finset.card_le_two _
  omega
section
open scoped Classical
theorem simultaneous {K σ ι : Type*} [Field K] [Infinite K] [Fintype ι]
    (p : ι → MvPolynomial σ K) (witness : ∀ i, ∃ x, MvPolynomial.eval x (p i) ≠ 0) :
    ∃ x, ∀ i, MvPolynomial.eval x (p i) ≠ 0 := by
  classical
  have nz (i : ι) : p i ≠ 0 := by
    obtain ⟨x,hx⟩ := witness i
    exact fun h => hx (by rw [h,map_zero])
  have hprod : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nz i)
  by_contra! bad
  apply hprod
  apply MvPolynomial.funext
  intro x
  obtain ⟨i,hi⟩ := bad x
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi
end
end Erdos101.TranslatedChain
end

-- Erdos101TranslatedChainPlacement
section
namespace Erdos101.TranslatedChain
open Matrix
open scoped Classical
abbrev Coord (K : Type*) := K × K
structure AffineCoord (K : Type*) where
  c : K
  ax : K
  ay : K
  bx : K
  by' : K
def AffineCoord.apply {K : Type*} [CommSemiring K] (r : AffineCoord K) (a b : Coord K) : K :=
  r.c + r.ax*a.1 + r.ay*a.2 + r.bx*b.1 + r.by'*b.2
def AffineCoord.map {K K' : Type*} (f : K → K') (r : AffineCoord K) : AffineCoord K' :=
  ⟨f r.c,f r.ax,f r.ay,f r.bx,f r.by'⟩
abbrev Rule (K : Type*) := (Fin 24 ⊕ Fin 6) → AffineCoord K × AffineCoord K
def Rule.value {K : Type*} [CommSemiring K] (r : Rule K) (k : Fin 24 ⊕ Fin 6)
    (a b : Coord K) : Coord K := ((r k).1.apply a b,(r k).2.apply a b)
def Rule.map {K K' : Type*} (r : Rule K) (f : K → K') : Rule K' :=
  fun k => ((r k).1.map f, (r k).2.map f)
def point {K : Type*} [CommSemiring K] {n : ℕ} (r : Rule K)
    (s : Fin (n+1) → Coord K) : Label n → Coord K :=
  place (fun k a => r.value (.inl k) a a) (fun k => r.value (.inr k)) s
theorem point_compress {K : Type*} [CommSemiring K] {n : ℕ} (r : Rule K)
    (S : Finset ℕ) (hs : S.card ≤ 6) (s : Fin 6 → Coord K) (l : Label n) (hl : support l ⊆ S) :
    point r (specialize S s) l = point r s (compress S hs l hl) :=
  place_compress _ _ _ _ _ _ _
def orient {K : Type*} [CommRing K] (a b c : Coord K) : K :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)
def quadRow {K : Type*} [CommSemiring K] (p : Coord K) : Fin 6 → K :=
  ![1,p.1,p.2,p.1^2,p.1*p.2,p.2^2]
def jointEval {K : Type*} [CommRing K] {n : ℕ} (p : Label n → Coord K) (i : Fin n) :
    Matrix (Fin 6) (Fin 6) K := Matrix.of (fun j => quadRow (p (.inr (i,j))))
structure Generic {K : Type*} [Field K] {n : ℕ} (r : Rule K) (s : Fin (n+1) → Coord K) : Prop where
  coincidence : ∀ x y, point r s x = point r s y → ∀ a, point r a x = point r a y
  flat : ∀ x y z, orient (point r s x) (point r s y) (point r s z) = 0 →
    ∀ a, orient (point r a x) (point r a y) (point r a z) = 0
  bridge : ∀ i, (jointEval (point r s) i).det = 0 →
    ∀ a, (jointEval (point r a) i).det = 0
inductive Test (n : ℕ)
  | pair (x y : Label n) (coord : Bool)
  | triple (x y z : Label n)
  | bridge (i : Fin n)
  deriving Fintype, DecidableEq
def testValue {n : ℕ} {K : Type*} [CommRing K] (t : Test n) (p : Label n → Coord K) : K :=
  match t with
  | .pair x y b => if b then (p x).2 - (p y).2 else (p x).1 - (p y).1
  | .triple x y z => orient (p x) (p y) (p z)
  | .bridge i => (jointEval p i).det
private theorem test_natural {K E : Type*} [CommRing K] [CommRing E] {n : ℕ}
    (e : K →+* E) (p : Label n → Coord K) (t : Test n) :
    e (testValue t p) = testValue t (fun l => (e (p l).1,e (p l).2)) := by
  cases t with
  | pair x y b => cases b <;> simp [testValue]
  | triple x y z => simp [testValue,orient]
  | bridge i =>
    change e (jointEval p i).det = _
    rw [e.map_det]
    apply congrArg Matrix.det
    ext j k
    fin_cases k <;> simp [jointEval,quadRow,Matrix.map_apply]
private theorem point_natural {K E : Type*} [CommRing K] [CommRing E] {n : ℕ}
    (e : K →+* E) (r : Rule K) (y : Fin (n+1) → Coord K) (l : Label n) :
    (e (point r y l).1,e (point r y l).2) =
    point (r.map e) (fun i => (e (y i).1,e (y i).2)) l := by
  rcases l with ⟨i,k⟩|⟨i,k⟩ <;> simp [point,place,Rule.map,Rule.value,AffineCoord.map,AffineCoord.apply]
theorem exists_generic {K : Type*} [Field K] [Infinite K] (r : Rule K) (n : ℕ) :
    ∃ s : Fin (n+1) → Coord K, Generic r s := by
  classical
  let σ := Fin (n+1) × Bool
  let R := MvPolynomial σ K
  let var : Fin (n+1) → Coord R := fun i => (MvPolynomial.X (i,false),MvPolynomial.X (i,true))
  let symbolic := point (r.map MvPolynomial.C) var
  let p (t : Test n) : R := testValue t symbolic
  let specializeVars (y : Fin (n+1) → Coord K) : σ → K :=
    fun v => if v.2 then (y v.1).2 else (y v.1).1
  let extract (x : σ → K) (i : Fin (n+1)) : Coord K := (x (i,false), x (i,true))
  have evaluated (x : σ → K) (t : Test n) :
      MvPolynomial.eval x (p t) = testValue t (point r (extract x)) := by
    rw [show MvPolynomial.eval x (p t) =
        testValue t (fun l => (MvPolynomial.eval x (symbolic l).1,MvPolynomial.eval x (symbolic l).2)) from
      test_natural _ _ _]
    apply congrArg (testValue t)
    funext l
    rw [show (MvPolynomial.eval x (symbolic l).1,MvPolynomial.eval x (symbolic l).2) =
      point ((r.map MvPolynomial.C).map (MvPolynomial.eval x)) (fun i =>
        (MvPolynomial.eval x (var i).1,MvPolynomial.eval x (var i).2)) l from point_natural _ _ _ _]
    have rules : (r.map MvPolynomial.C).map (MvPolynomial.eval x) = r := by
      funext k
      rcases hz : r k with ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩⟩
      simp [Rule.map,AffineCoord.map,hz]
    simp [rules,extract,var]
  let Active := {t : Test n // ∃ x, MvPolynomial.eval x (p t) ≠ 0}
  obtain ⟨x,hx⟩ := simultaneous (fun t : Active => p t.val) (fun t => t.property)
  have reflects (t : Test n) (hz : testValue t (point r (extract x)) = 0)
      (y : Fin (n+1) → Coord K) : testValue t (point r y) = 0 := by
    by_contra hne
    have hxy : extract (specializeVars y) = y := by
      funext i
      simp [extract,specializeVars]
    have active : ∃e, MvPolynomial.eval e (p t) ≠ 0 :=
      ⟨specializeVars y, by simpa only [evaluated,hxy] using hne⟩
    exact (hx ⟨t,active⟩) ((evaluated x t).trans hz)
  refine ⟨extract x,?_,?_,?_⟩
  · intro a b h y
    exact Prod.ext (sub_eq_zero.mp (reflects (.pair a b false) (by simp [testValue,h]) y))
      (sub_eq_zero.mp (reflects (.pair a b true) (by simp [testValue,h]) y))
  · intro a b c
    exact reflects (.triple a b c)
  · intro i
    exact reflects (.bridge i)
end Erdos101.TranslatedChain
end

-- Erdos101TranslatedChainCap
section
namespace Erdos101.TranslatedChain
open scoped Classical
def IsJoint {n : ℕ} (l : Label n) : Prop := (kind l).isRight = true
def shrink {n : ℕ} (L : Finset (Label n)) (small : (sites L).card ≤ 6) : L ↪ Label 5 :=
  ⟨fun l => compress (sites L) small l (Finset.subset_biUnion_of_mem support l.property),
   fun _ _ h => Subtype.ext (compress_injective h)⟩
theorem shrink_joint_iff {n : ℕ} {L : Finset (Label n)} {small : (sites L).card ≤ 6} (l : L) :
    IsJoint (shrink L small l) ↔ IsJoint l.val := by
  change (kind (compress (sites L) small l.val _)).isRight = true ↔ (kind l.val).isRight = true
  exact iff_of_eq (congrArg (fun t : Fin 24 ⊕ Fin 6 => t.isRight = true)
    (kind_compress (sites L) small l.val (Finset.subset_biUnion_of_mem support l.property)))
theorem point_shrink {K : Type*} [CommSemiring K] {n : ℕ} (r : Rule K)
    (v : Fin 6 → Coord K) (L : Finset (Label n)) (small : (sites L).card ≤ 6) (l : L) :
    point r (specialize (sites L) v) l.val = point r v (shrink L small l) :=
  point_compress r (sites L) small v l.val (Finset.subset_biUnion_of_mem support l.property)
theorem grid_reflects_pair {K : Type*} [Field K] {n : ℕ} {r : Rule K}
    {s : Fin (n+1) → Coord K} (g : Generic r s) (v : Fin 6 → Coord K)
    (L : Finset (Label n)) (small : (sites L).card ≤ 6) (a b : L)
    (collide : point r s a = point r s b) :
    point r v (shrink L small a) = point r v (shrink L small b) := by
  have h := g.coincidence a b collide (specialize (sites L) v)
  exact ((point_shrink r v L small a).symm.trans h).trans (point_shrink r v L small b)
theorem grid_reflects_triple {K : Type*} [Field K] {n : ℕ} {r : Rule K}
    {s : Fin (n+1) → Coord K} (g : Generic r s) (v : Fin 6 → Coord K)
    (L : Finset (Label n)) (small : (sites L).card ≤ 6) (a b c : L)
    (flat : orient (point r s a) (point r s b) (point r s c) = 0) :
    orient (point r v (shrink L small a)) (point r v (shrink L small b))
      (point r v (shrink L small c)) = 0 := by
  have h := g.flat a b c flat (specialize (sites L) v)
  rw [← point_shrink,← point_shrink,← point_shrink]
  exact h
theorem generic_injective {K : Type*} [Field K] {n : ℕ} {r : Rule K}
    {s : Fin (n+1) → Coord K} (g : Generic r s) (v : Fin 6 → Coord K)
    (hi : Function.Injective (point r v)) : Function.Injective (point r s) := by
  intro a b h
  let L : Finset (Label n) := {a,b}
  have small : (sites L).card ≤ 6 := by
    have := sites_card L
    have : L.card ≤ 2 := Finset.card_le_two
    omega
  let a' : L := ⟨a,by simp [L]⟩
  let b' : L := ⟨b,by simp [L]⟩
  exact congrArg Subtype.val ((shrink L small).injective (hi (grid_reflects_pair g v L small a' b' h)))
def FiveCap {K : Type*} [CommRing K] {n : ℕ} (p : Label n → Coord K) : Prop :=
  ∀ f : Fin 5 ↪ Label n, ∃ i j k, orient (p (f i)) (p (f j)) (p (f k)) ≠ 0
def TwoJoints {K : Type*} [CommRing K] {n : ℕ} (p : Label n → Coord K) : Prop :=
  ∀ a b c, a ≠ b → b ≠ c → a ≠ c → IsJoint a → IsJoint b → orient (p a) (p b) (p c) ≠ 0
theorem five_sites {n : ℕ} (f : Fin 5 ↪ Label n)
    (unique : ∀ i j, IsJoint (f i) → IsJoint (f j) → i=j) :
    (sites (Finset.univ.map f)).card ≤ 6 := by
  obtain ⟨p,hp⟩ : ∃ p : Fin 5, ∀ i, IsJoint (f i) → i=p := by
    by_cases h : ∃ i, IsJoint (f i)
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun i hi => unique i p hi hp⟩
    · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩
  let S := Finset.univ.image (fun i => site (f i) false)
  have sub : sites (Finset.univ.map f) ⊆ insert (site (f p) true) S := by
    intro t ht
    obtain ⟨l,hl,ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hl
    have hin : site (f i) false ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_insert.mp ht with rfl|Ht
    · exact Finset.mem_insert_of_mem hin
    · obtain rfl := Finset.mem_singleton.mp Ht
      by_cases j : IsJoint (f i)
      · exact Finset.mem_insert.mpr (Or.inl ((hp i j) ▸ rfl))
      · have eq : site (f i) true = site (f i) false := by
          rcases e : f i with a|b
          · rfl
          · simp [e,IsJoint,kind] at j
        exact Finset.mem_insert_of_mem (eq ▸ hin)
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have hS : S.card ≤ 5 := by
    exact (Finset.card_image_le).trans (by simp)
  omega
theorem generic_two_joints {K : Type*} [Field K] {n : ℕ} {r : Rule K}
    {s : Fin (n+1) → Coord K} (g : Generic r s) (v : Fin 6 → Coord K)
    (ref : TwoJoints (point r v)) : TwoJoints (point r s) := by
  intro a b c hab hbc hac ja jb flat
  let L : Finset (Label n) := {a,b,c}
  have small := sites_of_three a b c
  let a' : L := ⟨a,by simp [L]⟩
  let b' : L := ⟨b,by simp [L]⟩
  let c' : L := ⟨c,by simp [L]⟩
  let sf := shrink L small
  exact ref (sf a') (sf b') (sf c') (sf.injective.ne fun h => hab (congrArg Subtype.val h))
    (sf.injective.ne fun h => hbc (congrArg Subtype.val h))
    (sf.injective.ne fun h => hac (congrArg Subtype.val h)) ((shrink_joint_iff _).mpr ja)
    ((shrink_joint_iff _).mpr jb) (grid_reflects_triple g v L small a' b' c' flat)
theorem generic_cap {K : Type*} [Field K] {n : ℕ} {r : Rule K}
    {s : Fin (n+1) → Coord K} (g : Generic r s) (v : Fin 6 → Coord K)
    (short : FiveCap (point r v)) (ref : TwoJoints (point r v)) :
    FiveCap (point r s) := by
  intro f
  by_cases h : ∃i j, IsJoint (f i) ∧ IsJoint (f j) ∧ i ≠ j
  · obtain ⟨i,j,ji,jj,hij⟩ := h
    obtain ⟨k,hki,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
    exact ⟨i,j,k,generic_two_joints g v ref _ _ _ (f.injective.ne hij) (f.injective.ne hkj.symm)
      (f.injective.ne hki.symm) ji jj⟩
  let L := Finset.univ.map f
  have small : (sites L).card ≤ 6 := five_sites f fun i j hi hj => by
    by_contra ne
    exact h ⟨i,j,hi,hj,ne⟩
  let pick : Fin 5 ↪ L := ⟨fun i => ⟨f i,Finset.mem_map_of_mem f (Finset.mem_univ _)⟩,
    fun i j eq => f.injective (congrArg Subtype.val eq)⟩
  obtain ⟨i,j,k,hijk⟩ := short (pick.trans (shrink L small))
  exact ⟨i,j,k,fun flat => hijk (grid_reflects_triple g v L small (pick i) (pick j) (pick k) flat)⟩
theorem generic_bridge {K : Type*} [Field K] {n : ℕ} {r : Rule K}
    {s : Fin (n+1) → Coord K} (g : Generic r s) (v : Fin 6 → Coord K)
    (cert : (jointEval (point r v) (0 : Fin 5)).det ≠ 0) (i : Fin n) :
    (jointEval (point r s) i).det ≠ 0 := by
  let y (l : Fin (n+1)) := if l = i.castSucc then v 0 else v 1
  have ine : i.succ ≠ i.castSucc := fun h => by have e := congrArg Fin.val h; simp at e
  have eq : jointEval (point r y) i = jointEval (point r v) (0 : Fin 5) := by
    apply Matrix.ext
    intro j k
    simp [jointEval,point,place,y,ine]
  exact fun h => cert (eq ▸ g.bridge i h y)
def RailsPure {K γ : Type*} [CommRing K] {n : ℕ} (p : Label n → Coord K)
    (a b : γ → Fin 24) (permitted : γ → Fin 24 → Prop) : Prop :=
  ∀ (i : Fin (n+1)) j l, orient (p (.inl (i,a j))) (p (.inl (i,b j))) (p l) = 0 →
    ∃ k, l = .inl (i,k) ∧ permitted j k
theorem generic_railsPure {K γ : Type*} [Field K] {n : ℕ} {r : Rule K}
    {s : Fin (n+1) → Coord K} (g : Generic r s) (v : Fin 6 → Coord K)
    (a b : γ → Fin 24) (permitted : γ → Fin 24 → Prop)
    (ref : RailsPure (point r v) a b permitted) : RailsPure (point r s) a b permitted := by
  intro i j l hz
  let x : Label n := .inl (i,a j)
  let y : Label n := .inl (i,b j)
  let L : Finset (Label n) := {x,y,l}
  have small : (sites L).card ≤ 6 := sites_of_three x y l
  let x' : L := ⟨x,by simp [L]⟩
  let y' : L := ⟨y,by simp [L]⟩
  let l' : L := ⟨l,by simp [L]⟩
  let sf := shrink L small
  have bound : i.val ∈ sites L :=
    Finset.subset_biUnion_of_mem support x'.property (site_mem x false)
  let u : Fin 6 := ⟨siteRank (sites L) i.val,(siteRank_lt bound).trans_le small⟩
  have qx : sf x' = .inl (u,a j) := rfl
  have qy : sf y' = .inl (u,b j) := rfl
  have hshort := grid_reflects_triple g v L small x' y' l' hz
  obtain ⟨k,hk,good⟩ := ref u j (sf l') (by rwa [← qx,← qy])
  refine ⟨k,label_ext ?_ ?_,good⟩
  · calc
      kind l = kind (sf l') :=
        (kind_compress _ small l (Finset.subset_biUnion_of_mem support l'.property)).symm
      _ = kind (.inl (i,k) : Label n) := by rw [hk]; rfl
  · apply (site_eq_compress_iff (S := sites L) (hs := small)
      (hl := Finset.subset_biUnion_of_mem support l'.property)
      (hm := Finset.subset_biUnion_of_mem support x'.property) false false).mp
    change site (sf l') false = site (sf x') false
    rw [hk,qx]
    rfl
theorem chains_of_six_sites {K : Type*} [Field K] [Infinite K] (r : Rule K) (v : Fin 6 → Coord K)
    (hi : Function.Injective (point r v)) (cap : FiveCap (point r v))
    (joints : TwoJoints (point r v)) (cert : (jointEval (point r v) (0 : Fin 5)).det ≠ 0)
    (n : ℕ) : ∃ s : Fin (n+1) → Coord K, Generic r s ∧ Function.Injective (point r s) ∧
    FiveCap (point r s) ∧ TwoJoints (point r s) ∧ ∀ i, (jointEval (point r s) i).det ≠ 0 := by
  obtain ⟨s,g⟩ := exists_generic r n
  exact ⟨s,g,generic_injective g v hi,generic_cap g v cap joints,generic_two_joints g v joints,
    generic_bridge g v cert⟩
end Erdos101.TranslatedChain
end

-- Erdos101QuadraticSumDescent
section
namespace Erdos101.QuadraticSumDescent
abbrev Plane := ℝ × ℝ
def IsQuad (f : Plane → ℝ) : Prop :=
  ∃ c l m a b d : ℝ, ∀ x : Plane,
    f x = c + l*x.1 + m*x.2 + a*x.1^2 + b*x.1*x.2 + d*x.2^2
theorem quad_translate {f : Plane → ℝ} (h : IsQuad f) (p : Plane) :
    IsQuad (fun x => f (x+p)) := by
  obtain ⟨c,l,m,a,b,d,hf⟩ := h
  refine ⟨f p, l+2*a*p.1+b*p.2, m+b*p.1+2*d*p.2, a,b,d,?_⟩
  intro x
  change f (x+p) = _
  rw [hf (x+p), hf p]
  simp only [Prod.fst_add, Prod.snd_add]
  ring
def Separate (f : Plane → Plane → ℝ) : Prop :=
  (∀ y, IsQuad (fun x => f x y)) ∧ ∀ x, IsQuad (f x)
theorem quad_sum {f : Plane → ℝ} (hf : IsQuad f) :
    Separate (fun x y => f (x+y)) := by
  exact ⟨quad_translate hf, fun x => by simpa only [add_comm x] using quad_translate hf x⟩
def Determines (V : Set (Plane → ℝ)) (S T : Set Plane) : Prop :=
  ∀ f ∈ V, ∀ g ∈ V, Set.EqOn f g S → Set.EqOn f g T
def Fits (V : Set (Plane → ℝ)) (S : Set Plane) (f : Plane → ℝ) : Prop :=
  ∃ g ∈ V, Set.EqOn f g S
theorem extend {S T : Set Plane} {V : Set (Plane → ℝ)} {f g : Plane → ℝ}
    (determines : Determines V S T) (sub : S ⊆ T) (hf : Fits V T f)
    (hg : g ∈ V) (agree : Set.EqOn f g S) : Set.EqOn f g T := by
  obtain ⟨u, hu, hfu⟩ := hf
  have hug := determines u hu g hg ((hfu.mono sub).symm.trans agree)
  exact hfu.trans hug
def Cross (A B GA GB IA IB : Set Plane) (x y : Plane) : Prop :=
  (x ∈ A ∧ y ∈ IB) ∨ (x ∈ IA ∧ y ∈ B) ∨
  (x ∈ GA ∧ y ∈ B \ GB) ∨ (x ∈ A \ GA ∧ y ∈ GB)
theorem interpolate_cross {A B GA GB IA IB JA JB : Set Plane}
    {VA VB : Set (Plane → ℝ)} {f w : Plane → Plane → ℝ}
    (ja : JA ⊆ IA) (ia : IA ⊆ GA) (ga : GA ⊆ A)
    (jb : JB ⊆ IB) (ib : IB ⊆ GB) (gb : GB ⊆ B)
    (qa : Determines {u | IsQuad u} JA A) (qb : Determines {u | IsQuad u} JB B)
    (va : Determines VA IA GA) (vb : Determines VB IB GB)
    (inclA : {u | IsQuad u} ⊆ VA) (inclB : {u | IsQuad u} ⊆ VB)
    (fullA : ∀ y ∈ IB, Fits {u | IsQuad u} A (fun x => f x y))
    (fullB : ∀ x ∈ IA, Fits {u | IsQuad u} B (f x))
    (origA : ∀ y ∈ B \ GB, Fits VA GA (fun x => f x y))
    (origB : ∀ x ∈ A \ GA, Fits VB GB (f x))
    (sep : Separate w) (grid : ∀ x ∈ JA, ∀ y ∈ JB, f x y = w x y) :
    ∀ x y, Cross A B GA GB IA IB x y → f x y = w x y := by
  have initial (x : Plane) (hx : x ∈ JA) : Set.EqOn (f x) (w x) B :=
    extend qb (jb.trans (ib.trans gb)) (fullB x (ja hx)) (sep.2 x)
      (fun _ hy => grid x hx _ hy)
  have row (y : Plane) (hy : y ∈ IB) : Set.EqOn (fun x => f x y) (fun x => w x y) A :=
    extend qa (ja.trans (ia.trans ga)) (fullA y hy) (sep.1 y)
      (fun x hx => initial x hx (gb (ib hy)))
  have col (x : Plane) (hx : x ∈ IA) : Set.EqOn (f x) (w x) B :=
    extend qb (jb.trans (ib.trans gb)) (fullB x hx) (sep.2 x)
      (fun y hy => row y (jb hy) (ga (ia hx)))
  intro x y hxy
  rcases hxy with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact row y hy hx
  · exact col x hx hy
  · exact extend va ia (origA y hy) (inclA (sep.1 y))
      (fun u hu => col u hu hy.1) hx
  · exact extend vb ib (origB x hx) (inclB (sep.2 x))
      (fun v hv => row v hv hx.1) hy
theorem descend {ι : Type*} (a b : ι → Plane) (f : Plane → ℝ)
    (w : Plane → Plane → ℝ) (covered : Set (Plane × Plane)) (q : Plane → ℝ)
    (unisolvent : ∀ u v, Separate u → Separate v →
      (∀ i, u (a i) (b i) = v (a i) (b i)) → u = v)
    (sep : Separate w) (hq : IsQuad q)
    (frame : ∀ i, (a i,b i) ∈ covered)
    (interpolates : ∀ x y, (x,y) ∈ covered → f (x+y) = w x y)
    (rigid : ∀ i, f (a i+b i) = q (a i+b i)) :
    ∀ x y, (x,y) ∈ covered → f (x+y) = q (x+y) := by
  have eq := unisolvent w (fun x y => q (x+y)) sep (quad_sum hq)
    (fun i => (interpolates _ _ (frame i)).symm.trans (rigid i))
  intro x y h
  simpa [eq] using interpolates x y h
end Erdos101.QuadraticSumDescent
end

-- Erdos101CrossCoordinates
section
noncomputable section
namespace Erdos101.NormalizationAssembly
open EuclideanGeometry
open scoped Classical Pointwise
def pairToPlane : (ℝ × ℝ) ≃ₗ[ℝ] ℝ² :=
  (LinearEquiv.finTwoArrow ℝ ℝ).symm.trans (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
@[simp] theorem pairToPlane_zero_coord (x : ℝ × ℝ) : pairToPlane x 0 = x.1 := rfl
@[simp] theorem pairToPlane_one_coord (x : ℝ × ℝ) : pairToPlane x 1 = x.2 := rfl
theorem pairToPlane_fourLine_iff {S : Finset (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) :
    line[ℝ, pairToPlane p, pairToPlane q] ∈
        linesWithPointsFor 4 (S.image pairToPlane : Set ℝ²) ↔
      ((line[ℝ, p, q] : Set (ℝ × ℝ)) ∩ (S : Set (ℝ × ℝ))).ncard = 4 := by
  let e := pairToPlane.toAffineEquiv
  have hmap : (line[ℝ, p, q]).map e.toAffineMap = line[ℝ, pairToPlane p, pairToPlane q] := by
    simp [AffineSubspace.map_span, Set.image_pair, e]
  have count : ((line[ℝ, pairToPlane p, pairToPlane q] : Set ℝ²) ∩
      (S.image pairToPlane : Set ℝ²)).ncard =
      ((line[ℝ, p, q] : Set (ℝ × ℝ)) ∩ (S : Set (ℝ × ℝ))).ncard := by
    rw [← hmap, AffineSubspace.coe_map, Finset.coe_image]
    change (pairToPlane '' _ ∩ pairToPlane '' _).ncard = _
    rw [← Set.image_inter pairToPlane.injective, pairToPlane.injective.injOn.ncard_image]
  exact ⟨fun h => count ▸ h.2, fun h => ⟨⟨pairToPlane p, Finset.mem_image_of_mem _ hp,
    pairToPlane q, Finset.mem_image_of_mem _ hq, pairToPlane.injective.ne hpq, rfl⟩, count.trans h⟩⟩
private theorem mem_pairSums {A B : Finset (ℝ × ℝ)} {p : ℝ²} :
    p ∈ A.image pairToPlane + B.image pairToPlane ↔
      ∃ x ∈ A, ∃ y ∈ B, pairToPlane (x + y) = p := by
  constructor
  · rintro hp
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, hx, y, hy, (map_add pairToPlane x y).trans huv⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [map_add]
    exact Finset.add_mem_add (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
theorem crossSum_pair_mem_iff {GA GB UA UB IA IB : Finset (ℝ × ℝ)}
    (disjA : Disjoint GA UA) (disjB : Disjoint GB UB) (p : ℝ²) :
    p ∈ crossSum (GA.image pairToPlane) (GB.image pairToPlane) (UA.image pairToPlane)
      (UB.image pairToPlane) (IA.image pairToPlane) (IB.image pairToPlane) ↔
    ∃ x y, QuadraticSumDescent.Cross ((GA ∪ UA : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
      ((GB ∪ UB : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) GA GB IA IB x y ∧
      pairToPlane (x + y) = p := by
  unfold crossSum
  rw [← Finset.image_union, ← Finset.image_union]
  simp only [Finset.mem_union, mem_pairSums, QuadraticSumDescent.Cross,
    Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_sdiff]
  have hA := Finset.disjoint_left.mp disjA
  have hB := Finset.disjoint_left.mp disjB
  constructor
  · rintro (((⟨x,hx,y,hy,e⟩ | ⟨x,hx,y,hy,e⟩) | ⟨x,hx,y,hy,e⟩) | ⟨x,hx,y,hy,e⟩)
    · exact ⟨x,y,Or.inl ⟨hx,hy⟩,e⟩
    · exact ⟨x,y,Or.inr (Or.inl ⟨hx,hy⟩),e⟩
    · exact ⟨x,y,Or.inr (Or.inr (Or.inl ⟨hx,Or.inr hy,fun hg => hB hg hy⟩)),e⟩
    · exact ⟨x,y,Or.inr (Or.inr (Or.inr ⟨⟨Or.inr hx,fun hg => hA hg hx⟩,hy⟩)),e⟩
  · rintro ⟨x,y,h,e⟩
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hg,hn⟩ | ⟨⟨hg,hn⟩,hy⟩
    · exact Or.inl (Or.inl (Or.inl ⟨x,hx,y,hy,e⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨x,hx,y,hy,e⟩))
    · exact Or.inl (Or.inr ⟨x,hx,y,hg.resolve_left hn,e⟩)
    · exact Or.inr ⟨x,hg.resolve_left hn,y,hy,e⟩
end Erdos101.NormalizationAssembly
end
end

-- Erdos101ReservedChainLabels
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry TranslatedChain NormalizationAssembly
open scoped Classical
variable {n : ℕ}
def chainMarks (p : Label n → Coord ℝ) : Finset ℝ² := Finset.univ.image (pairToPlane ∘ p)
def chainRailStart (p : Label n → Coord ℝ) (a : Fin 3 → Fin 24) (i : Fin (n+1)) (j : Fin 3) : ℝ² :=
  pairToPlane (p (.inl (i,a j)))
def chainRailStep (p : Label n → Coord ℝ) (a b : Fin 3 → Fin 24) (i : Fin (n+1)) (j : Fin 3) : ℝ² :=
  chainRailStart p b i j - chainRailStart p a i j
private theorem of_collinear {S : Set ℝ²} (col : Collinear ℝ S)
    {p q r : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    wedge (q-p) (r-p) = 0 := by
  obtain ⟨a,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) S).mp col
  obtain ⟨s,hs⟩ := h p hp
  obtain ⟨t,ht⟩ := h q hq
  obtain ⟨u,hu⟩ := h r hr
  rw [hs,ht,hu]
  change ((t*v 0 + a 0)-(s*v 0 + a 0))*((u*v 1 + a 1)-(s*v 1 + a 1)) -
    ((t*v 1+a 1)-(s*v 1+a 1))*((u*v 0+a 0)-(s*v 0+a 0)) = 0
  ring
theorem chainMarks_cap {p : Label n → Coord ℝ} (cap : FiveCap p) :
    NonCollinearFor 5 (chainMarks p : Set ℝ²) := by
  intro S sub fin sz col
  let : Fintype S := fin.fintype
  have card : Fintype.card S = 5 := (Set.fintypeCard_eq_ncard (s := S)).trans sz
  let e : Fin 5 ≃ S := (Fintype.equivFinOfCardEq card).symm
  have lift (i : Fin 5) : ∃ l : Label n, pairToPlane (p l) = (e i).val := by
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (sub (e i).property)
    exact ⟨l,hl⟩
  choose f hf using lift
  have inj : Function.Injective f := fun i j h =>
    e.injective (Subtype.ext ((hf i).symm.trans ((congrArg (pairToPlane ∘ p) h).trans (hf j))))
  obtain ⟨i,j,k,nonzero⟩ := cap ⟨f,inj⟩
  have h := of_collinear col (e i).property (e j).property (e k).property
  rw [← hf i,← hf j,← hf k] at h
  exact nonzero (by simpa [TranslatedChain.orient,wedge,PiLp.sub_apply] using h)
private theorem rail_origin {a b q : Coord ℝ}
    (h : pairToPlane q ∈ railLine (pairToPlane a) (pairToPlane b - pairToPlane a)) :
    TranslatedChain.orient a b q = 0 := by
  have g := wedge_of_on_rail h
  simp only [wedge,PiLp.sub_apply,pairToPlane_zero_coord,pairToPlane_one_coord] at g
  unfold TranslatedChain.orient
  linear_combination -g
theorem reservedRails_of_pure {σ : Type*} (p : Label n → Coord ℝ) (attach : σ ↪ Fin (n+1))
    (a b : Fin 3 → Fin 24) (allowed : Fin 3 → Finset (Fin 24))
    (inj : Function.Injective p) (cap : FiveCap p) (pure : RailsPure p a b (fun j k => k ∈ allowed j))
    (ab : ∀ j, a j ≠ b j) (sep : ∀ j k, a j ∈ allowed k → b j ∈ allowed k → j=k)
    (small : ∀ j, (allowed j).card ≤ 3) :
    ReservedRails (chainMarks p) (fun s => chainRailStart p a (attach s))
      (fun s => chainRailStep p a b (attach s)) := by
  let M (s : σ) (j : Fin 3) := railLine (chainRailStart p a (attach s) j) (chainRailStep p a b (attach s) j)
  have onA (s : σ) (j : Fin 3) : chainRailStart p a (attach s) j ∈ M s j :=
    left_mem_affineSpan_pair ..
  have bEnd (s : σ) (j : Fin 3) : chainRailStart p a (attach s) j + chainRailStep p a b (attach s) j =
      chainRailStart p b (attach s) j := by simp [chainRailStep]
  have onB (s : σ) (j : Fin 3) : chainRailStart p b (attach s) j ∈ M s j := by
    rw [← bEnd]
    exact right_mem_affineSpan_pair ..
  have allowed_of (s : σ) (j : Fin 3) (l : Label n) (h : pairToPlane (p l) ∈ M s j) :
      ∃ k, l = .inl (attach s,k) ∧ k ∈ allowed j := pure (attach s) j l (rail_origin h)
  have coremem (i : Fin (n+1)) (k : Fin 24) : pairToPlane (p (.inl (i,k))) ∈ chainMarks p :=
    Finset.mem_image_of_mem (pairToPlane ∘ p) (Finset.mem_univ _)
  refine ⟨chainMarks_cap cap,?_,?_,fun s j => coremem (attach s) (a j),?_,?_⟩
  · intro s j eq
    have same := inj (pairToPlane.injective (sub_eq_zero.mp eq))
    exact ab j (Prod.mk.inj (Sum.inl.inj same)).2.symm
  · rintro ⟨s,j⟩ ⟨t,k⟩ eq
    change M s j = M t k at eq
    obtain ⟨a',he,hA⟩ := allowed_of t k (.inl (attach s,a j)) (eq ▸ onA s j)
    obtain ⟨b',hf,hB⟩ := allowed_of t k (.inl (attach s,b j)) (eq ▸ onB s j)
    obtain ⟨sites,aa⟩ := Prod.mk.inj (Sum.inl.inj he)
    have bb := (Prod.mk.inj (Sum.inl.inj hf)).2
    exact Prod.ext (attach.injective sites) (sep j k (aa ▸ hA) (bb ▸ hB))
  · intro s j
    rw [bEnd]
    exact coremem _ _
  · intro s j
    let pts := (allowed j).image (fun k => pairToPlane (p (.inl (attach s,k))))
    have sub : ((chainMarks p).filter fun x => x ∈ M s j) ⊆ pts := by
      intro x hx
      obtain ⟨hp,ho⟩ := Finset.mem_filter.mp hx
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨k,rfl,hk⟩ := allowed_of s j l ho
      exact Finset.mem_image_of_mem _ hk
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (small j))
end Erdos101.FiniteClusterCap
end
end

-- Erdos101FrameInterpolation
section
namespace Erdos101.Fixed36
open Erdos101.QuadraticSumDescent
open scoped BigOperators
abbrev Axis := Fin 6
abbrev Index := Axis × Axis
def nodes : Axis → Plane := ![(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]
def weight {K : Type*} [CommRing K] (x y : K) : Axis → K :=
  ![2-2*x^2-2*y^2+2*x*y, x+x^2-2*x*y, x^2-x,
    y+y^2-2*x*y, y^2-y, 2*x*y]
private theorem interpolate_one (f : Plane → ℝ) (h : IsQuad f) (p : Plane) :
    2 * f p = ∑ i, weight p.1 p.2 i * f (nodes i) := by
  rcases h with ⟨c,l,m,a,b,d,spec⟩
  simp [Fin.sum_univ_succ, weight, nodes, spec]
  ring
def sample (f : Plane → Plane → ℝ) (k : Index) : ℝ := f (nodes k.1) (nodes k.2)
def tensor (p q : Plane) (k : Index) : ℝ := weight p.1 p.2 k.1 * weight q.1 q.2 k.2
theorem interpolate_separate (f : Plane → Plane → ℝ) (h : Separate f) (x y : Plane) :
    4 * f x y = ∑ k, tensor x y k * sample f k := by
  rw [Fintype.sum_prod_type]
  calc
    4*f x y = 2 * (2 * f x y) := by ring
    _ = 2 * (∑ i, weight x.1 x.2 i * f (nodes i) y) := by
      rw [interpolate_one (fun z => f z y) (h.1 y) x]
    _ = ∑ i, weight x.1 x.2 i * (2 * f (nodes i) y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ i, ∑ j, tensor x y (i,j) * sample f (i,j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [interpolate_one (f (nodes i)) (h.2 _) y, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [tensor, sample, mul_assoc]
theorem unisolvent_of_det (a b : Index → Plane)
    (hinv : (Matrix.of (fun i j => tensor (a i) (b i) j)).det ≠ 0) :
    ∀ u v, Separate u → Separate v →
      (∀ i, u (a i) (b i) = v (a i) (b i)) → u = v := by
  intro u v hu hv agree
  let M : Matrix Index Index ℝ := Matrix.of (fun i j => tensor (a i) (b i) j)
  have inject := Matrix.mulVec_injective_of_det_ne_zero (M:=M) hinv
  have heval : M.mulVec (sample u) = M.mulVec (sample v) := by
    funext i
    change (∑ j, tensor (a i) (b i) j * sample u j) =
      ∑ j, tensor (a i) (b i) j * sample v j
    rw [← interpolate_separate u hu, ← interpolate_separate v hv, agree]
  have same := inject heval
  funext x y
  have h1 := interpolate_separate u hu x y
  have h2 := interpolate_separate v hv x y
  rw [same] at h1
  linarith
end Erdos101.Fixed36
end

-- Erdos101Fixed36Certificate
section
namespace Erdos101.Fixed36
open Erdos101.QuadraticSumDescent
open scoped BigOperators
local instance : Fact (1 < 1009) := ⟨by decide⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def position (k : Index) : ℕ := 6*k.1.val+k.2.val
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def frameData : Array (ℤ × ℤ) :=
  #[(0,0),(0,1),(0,3),(0,4),(1,0),(1,2),(1,4),(1,5),(2,0),(2,1),(2,4),(2,5),(3,1),(3,2),(3,3),(3,4),(4,1),(4,2),(4,3),(4,5),(5,0),(5,2),(5,3),(5,5),(-11,-6),(-10,-5),(-10,-2),(-5,-5),(-16,-13),(12,-9),(13,-1),(15,-3),(11,-3),(-1,-7),(-3,-9),(-8,-16)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def frameZ (i : Index) : ℤ × ℤ := frameData[(position i)]!
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def firstZ (i : Index) : ℤ × ℤ :=
  let n : ℤ := (position i : ℤ) + 1
  (n^3, n^5)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def secondZ (i : Index) : ℤ × ℤ := frameZ i - firstZ i
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def realPoint (v : ℤ × ℤ) : Plane := (v.1, v.2)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def first (i : Index) : Plane := realPoint (firstZ i)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def second (i : Index) : Plane := realPoint (secondZ i)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def integerMatrix : Matrix Index Index ℤ := Matrix.of (fun i j =>
  weight (firstZ i).1 (firstZ i).2 j.1 * weight (secondZ i).1 (secondZ i).2 j.2)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def residueData : Array (Array ℕ) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1005,4,1005,4,4],
  #[420,764,407,127,2,1,796,881,608,750,417,713,871,585,1005,88,57,533,245,782,826,999,842,421,150,417,794,694,289,649,468,736,540,228,377,693],
  #[511,402,113,70,173,784,942,358,698,986,390,146,722,645,987,790,511,776,140,276,183,33,932,975,19,787,796,127,40,817,146,259,753,20,626,224],
  #[260,4,154,764,880,642,586,335,285,418,43,795,853,603,513,147,481,422,65,1,543,191,220,665,118,126,815,859,477,43,214,143,965,70,181,249],
  #[809,999,570,858,99,248,270,518,744,557,724,876,819,495,37,916,649,841,723,692,916,561,414,395,304,217,748,956,576,67,253,164,742,862,798,776],
  #[770,389,171,428,137,369,539,575,826,905,1004,561,253,517,676,919,636,78,852,74,87,678,52,825,906,974,327,252,439,387,425,693,992,459,187,813],
  #[951,528,110,85,326,558,634,352,746,393,890,372,295,759,32,942,847,676,622,670,560,341,192,731,271,386,669,838,460,385,418,22,425,466,434,780],
  #[328,697,785,406,266,215,60,632,402,911,910,470,270,826,800,568,59,97,412,371,137,67,531,873,666,154,628,123,11,172,914,681,877,996,409,433],
  #[814,647,139,343,31,265,693,619,841,442,340,921,573,241,228,265,980,696,187,135,291,856,348,729,185,835,903,399,695,473,156,895,696,331,177,797],
  #[600,979,158,712,453,825,604,777,751,932,678,326,875,713,819,702,30,68,999,505,31,459,951,743,433,836,373,608,897,217,96,197,106,235,355,132],
  #[699,856,592,191,654,559,256,901,774,669,521,632,630,18,880,393,754,231,328,240,298,195,636,53,429,560,359,455,475,460,906,343,737,594,354,534],
  #[44,799,355,215,625,30,421,238,943,429,637,975,607,451,655,283,940,368,16,474,496,812,319,653,275,201,453,587,627,692,376,40,557,920,938,715],
  #[139,592,600,778,183,805,106,691,414,557,96,505,355,953,625,390,569,292,437,707,812,878,510,854,356,950,172,519,113,668,287,148,150,699,298,958],
  #[871,904,13,424,330,812,814,400,479,643,905,270,664,242,537,51,825,12,469,642,7,694,721,282,435,660,639,506,232,950,698,224,914,239,305,353],
  #[2,478,570,363,955,322,10,372,832,806,739,601,935,476,99,695,989,194,643,309,626,165,801,605,640,601,780,125,882,122,785,950,736,713,1003,260],
  #[469,590,706,999,455,370,173,166,226,134,966,87,630,657,858,348,310,241,294,912,804,566,481,247,983,290,176,149,788,541,923,804,815,260,278,470],
  #[748,320,808,849,455,59,218,676,597,671,772,894,921,912,83,553,540,824,593,367,851,321,443,960,179,805,393,102,782,984,325,943,691,33,253,259],
  #[743,986,43,847,672,609,749,941,171,881,232,967,462,571,775,600,426,323,217,895,257,557,567,167,929,600,984,892,149,608,469,14,588,976,249,68],
  #[26,433,246,33,281,839,255,560,938,52,932,894,30,422,51,659,169,580,790,350,334,537,78,811,252,316,832,87,7,836,513,355,973,69,771,837],
  #[750,560,927,942,917,311,371,425,172,805,759,209,10,142,981,174,510,623,520,321,562,976,286,108,448,913,360,934,650,62,316,653,326,857,981,314],
  #[373,427,143,798,972,345,532,68,864,94,729,511,642,340,284,470,618,537,853,238,1006,329,29,275,39,445,253,170,245,688,213,490,528,618,950,32],
  #[877,648,408,307,919,141,630,26,988,140,613,15,78,993,401,690,787,146,784,279,512,959,718,355,613,935,215,921,739,423,287,976,764,288,425,175],
  #[923,23,912,347,191,599,103,782,738,699,440,186,988,252,692,73,645,158,519,835,339,358,924,996,499,66,950,908,241,666,258,940,291,977,436,221],
  #[998,480,721,992,34,892,367,955,436,292,425,51,521,289,432,530,958,680,119,953,639,826,366,165,965,911,866,941,136,541,44,98,143,68,873,468],
  #[141,118,411,188,488,420,616,79,164,485,207,418,259,274,390,9,603,428,71,453,851,431,625,877,941,902,1004,582,652,98,228,62,729,304,188,443],
  #[620,959,4,887,517,691,158,150,997,366,467,954,555,297,622,200,178,1001,325,283,946,408,686,468,998,245,384,396,191,751,567,947,570,777,520,90],
  #[417,838,811,846,350,458,109,115,558,918,573,819,668,677,837,368,355,724,183,767,835,560,277,5,442,22,291,316,250,183,66,227,847,417,745,283],
  #[409,980,608,182,633,373,214,794,402,897,309,469,664,59,955,256,591,946,970,770,766,143,137,221,834,454,850,978,563,319,751,825,100,946,363,453],
  #[880,829,217,411,669,639,568,159,296,91,973,495,675,848,906,149,817,622,877,27,926,796,51,560,93,646,219,173,996,431,854,605,644,48,358,627],
  #[739,951,690,448,692,960,343,126,693,836,967,350,727,926,48,154,364,330,334,864,716,111,721,382,261,796,342,845,71,81,866,627,926,28,800,60],
  #[585,82,340,675,536,245,285,635,295,96,287,999,832,296,932,960,852,909,150,228,527,794,629,632,998,64,856,453,566,142,409,97,919,860,511,499],
  #[914,546,308,983,409,787,669,892,943,438,561,480,115,826,52,297,567,906,467,959,334,627,188,231,890,514,885,456,45,168,169,898,15,726,377,533],
  #[228,71,740,980,315,139,551,592,443,14,509,420,1001,918,629,833,520,774,109,357,637,380,987,301,847,932,377,472,440,34,242,987,396,279,414,298],
  #[32,102,923,736,329,436,649,366,463,801,587,140,88,785,268,6,148,190,1002,293,208,848,401,283,640,22,298,594,526,648,108,92,971,466,732,967],
  #[350,816,749,619,115,361,27,357,643,460,744,221,402,943,941,907,651,824,24,990,11,521,325,757,140,730,905,853,46,548,43,8,314,471,288,53],
  #[1006,425,1003,581,112,972,299,356,598,952,609,997,980,745,951,235,410,315,857,8,705,849,966,816,355,831,710,533,200,6,731,705,453,26,625,271]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def inverseData : Array (Array ℕ) := #[
  #[526,810,419,303,912,755,128,87,715,5,439,316,6,29,290,294,18,967,390,410,801,103,846,835,376,652,435,842,723,548,995,876,409,448,232,970],
  #[473,722,363,775,314,849,842,536,55,950,736,574,620,366,955,625,594,685,944,962,255,484,520,46,167,223,390,542,316,67,465,401,125,328,365,276],
  #[311,878,201,959,17,709,35,165,327,206,361,816,530,566,221,556,98,233,73,393,234,84,674,905,653,608,727,550,621,298,415,990,431,75,446,526],
  #[544,986,54,456,818,357,968,61,651,563,996,260,883,517,53,335,760,379,150,203,501,626,695,948,844,987,227,493,812,903,138,171,956,826,454,353],
  #[930,388,495,488,233,232,726,934,663,873,915,986,411,178,1007,414,189,469,921,490,59,289,755,176,300,845,805,294,106,607,611,475,162,781,974,747],
  #[747,390,133,851,663,223,10,139,513,526,227,817,799,801,879,816,776,370,225,785,593,850,98,423,131,92,840,939,377,906,734,779,18,826,114,509],
  #[207,296,685,160,931,29,104,987,565,798,558,894,690,329,331,822,454,847,41,40,270,331,267,946,175,575,728,910,956,19,506,18,825,849,932,844],
  #[785,685,901,297,702,612,798,828,97,1001,151,326,792,83,120,99,102,644,35,15,877,258,750,100,903,148,699,128,139,371,282,863,370,579,152,200],
  #[336,872,481,23,884,488,688,808,243,626,738,647,2,268,720,195,990,752,134,39,391,1005,870,312,1004,839,542,166,467,925,740,848,363,240,598,684],
  #[856,743,587,694,218,338,903,795,542,824,761,187,788,650,643,901,123,170,997,251,894,874,455,188,987,965,744,942,680,101,572,853,685,202,654,179],
  #[414,509,316,466,713,919,901,327,672,587,123,984,825,937,705,206,184,326,264,587,35,396,698,272,338,335,754,156,225,341,360,110,343,27,1004,542],
  #[164,92,202,698,159,355,941,391,884,104,553,806,530,169,65,408,834,377,648,961,857,254,873,875,593,687,631,173,612,209,426,608,998,773,232,777],
  #[139,731,189,448,745,61,678,465,433,151,388,416,359,127,773,153,486,244,561,705,661,760,357,346,390,1001,656,110,754,984,780,565,970,411,207,706],
  #[26,428,19,645,487,117,187,417,819,85,646,378,640,338,865,908,320,321,515,979,878,221,691,2,398,744,427,312,280,72,842,791,63,339,214,478],
  #[264,599,462,872,99,340,316,843,458,2,925,824,122,85,371,590,770,610,268,791,481,134,562,899,855,569,893,590,1006,937,739,568,605,310,538,631],
  #[504,649,1000,838,256,365,712,69,355,149,774,1007,291,308,493,539,870,783,794,342,404,349,711,691,683,865,772,714,325,803,179,325,166,968,506,369],
  #[641,69,955,801,153,400,242,506,744,750,522,399,893,635,430,281,723,90,112,673,394,375,708,12,200,906,826,171,871,85,104,148,544,663,993,891],
  #[944,926,688,436,1,474,643,128,847,827,752,658,811,266,366,926,261,231,41,595,794,85,630,941,815,416,480,13,158,821,26,623,757,731,373,435],
  #[763,530,371,239,1001,33,596,558,757,962,851,882,173,739,57,299,838,928,994,749,446,617,471,185,23,707,593,585,862,263,299,489,902,520,413,233],
  #[889,844,1005,876,778,739,745,871,319,850,89,237,511,734,186,522,292,769,720,989,341,410,499,461,216,486,772,224,97,709,285,683,60,825,381,514],
  #[137,387,523,5,311,407,905,816,4,772,678,248,211,962,1003,26,297,14,936,1006,729,681,215,954,798,379,593,743,877,821,209,678,542,683,460,918],
  #[511,193,111,554,591,974,732,859,981,467,715,810,584,924,782,607,649,979,990,56,394,429,937,279,818,465,276,107,1008,310,201,485,57,801,492,809],
  #[398,532,329,689,814,422,831,603,674,993,467,356,471,269,446,149,64,638,221,770,206,958,179,91,323,754,693,631,159,87,469,292,968,829,200,935],
  #[774,629,61,622,929,359,776,12,42,466,346,562,853,910,806,231,925,524,760,196,653,74,1,234,850,968,615,799,169,665,848,317,805,388,174,576],
  #[367,280,719,817,900,298,844,73,692,266,909,717,775,905,703,850,691,242,994,801,665,248,961,540,406,451,219,118,889,785,560,869,725,989,832,855],
  #[475,647,798,520,847,132,700,232,885,434,70,957,24,59,22,462,288,572,469,854,19,907,887,123,792,490,978,981,512,740,53,82,146,736,794,223],
  #[87,954,1003,274,611,310,337,624,470,577,254,217,10,984,973,113,123,234,809,41,984,767,646,516,214,759,308,374,177,484,448,595,375,880,782,596],
  #[917,495,669,107,793,385,273,937,249,916,53,1001,877,938,373,927,955,928,885,985,711,0,457,741,478,608,965,593,492,938,809,173,705,312,209,92],
  #[394,55,395,752,942,115,377,901,291,251,170,214,383,384,253,777,512,975,5,948,968,810,947,781,383,764,795,749,191,83,815,500,170,921,501,447],
  #[307,164,245,676,229,95,78,858,694,1001,344,918,687,874,168,1001,252,118,456,483,270,962,297,3,650,158,286,324,758,95,861,52,495,457,299,277],
  #[295,490,501,287,85,16,195,460,514,210,857,663,990,315,966,554,283,290,565,1008,435,209,675,57,930,578,738,696,901,288,927,640,526,393,903,479],
  #[942,100,233,283,739,534,424,968,797,766,648,797,168,614,317,738,206,533,175,177,473,728,906,868,666,354,164,703,259,268,721,521,160,390,59,511],
  #[88,764,721,392,252,482,730,720,496,408,299,519,786,74,773,472,429,442,788,562,52,595,88,541,576,250,884,684,818,954,645,1004,507,157,934,33],
  #[443,547,269,685,295,693,799,672,190,267,439,385,268,718,475,993,809,919,829,907,190,766,772,506,500,490,423,796,533,761,468,589,393,594,678,876],
  #[286,298,965,190,249,648,426,639,743,375,1008,36,491,836,712,603,786,365,97,642,285,321,543,929,403,495,199,279,291,392,810,900,660,797,592,628],
  #[759,594,834,386,533,97,67,281,757,250,789,627,168,422,316,656,809,645,119,889,326,578,38,913,187,99,513,536,692,692,743,215,395,30,220,726]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def modular (data : Array (Array ℕ)) : Matrix Index Index (ZMod 1009) :=
  Matrix.of (fun i j => ((data.getD (position i) #[]).getD (position j) 0 : ℕ))
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def tableDecide {P : Index → Index → Prop}
    (one : ∀ i j, Decidable (P i j)) : Decidable (∀ i j, P i j) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (one i) _) _
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem residue_check : ∀ i j : Index,
    (integerMatrix i j : ZMod 1009) = modular residueData i j := by
  exact @of_decide_eq_true _ (tableDecide
    (P:=fun i j => (integerMatrix i j : ZMod 1009) = modular residueData i j)
    (fun i j => ZMod.decidableEq 1009 _ _)) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem inverse_check : ∀ i j : Index,
    ((modular inverseData) * (modular residueData)) i j =
      (1 : Matrix Index Index (ZMod 1009)) i j := by
  exact @of_decide_eq_true _ (tableDecide
    (P:=fun i j => (modular inverseData * modular residueData) i j =
    (1 : Matrix Index Index (ZMod 1009)) i j) (fun i j => ZMod.decidableEq 1009 _ _)) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem integer_det_ne_zero : integerMatrix.det ≠ 0 := by
  have mat : integerMatrix.map (fun z : ℤ => (z : ZMod 1009)) = modular residueData := by
    ext i j
    exact residue_check i j
  have inv : modular inverseData * modular residueData = 1 := Matrix.ext inverse_check
  have hu := Matrix.isUnit_det_of_left_inverse inv
  intro zero
  have h := Int.cast_det (R:=ZMod 1009) integerMatrix
  rw [zero, Int.cast_zero, mat] at h
  exact hu.ne_zero h.symm
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem weight_cast (x y : ℤ) (k : Axis) :
    ((weight x y k : ℤ) : ℝ) = weight (x : ℝ) (y : ℝ) k := by
  fin_cases k <;> simp [weight]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem real_det_ne_zero :
    (Matrix.of (fun i j => tensor (first i) (second i) j)).det ≠ 0 := by
  have e : integerMatrix.map (fun z : ℤ => (z : ℝ)) =
      Matrix.of (fun i j => tensor (first i) (second i) j) := by
    ext i j
    change (((weight (firstZ i).1 (firstZ i).2 j.1) *
      weight (secondZ i).1 (secondZ i).2 j.2 : ℤ) : ℝ) = _
    rw [Int.cast_mul, weight_cast, weight_cast]
    rfl
  rw [← e, ← Int.cast_det]
  exact_mod_cast integer_det_ne_zero
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem frame36_unisolvent : ∀ u v, Separate u → Separate v →
    (∀ i, u (first i) (second i) = v (first i) (second i)) → u = v :=
  unisolvent_of_det first second real_det_ne_zero
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem frame_sum (i : Index) : first i + second i = realPoint (frameZ i) := by
  ext <;> simp [first, second, realPoint, secondZ, Prod.fst_sub, Prod.snd_sub]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem frame_descent (f : Plane → ℝ) (w : Plane → Plane → ℝ) (covered : Set (Plane × Plane))
    (q : Plane → ℝ) (sep : Separate w) (hq : IsQuad q)
    (frame : ∀ i, (first i,second i) ∈ covered)
    (interpolates : ∀ x y, (x,y) ∈ covered → f (x+y) = w x y)
    (rigid : ∀ i, f (first i+second i) = q (first i+second i)) :
    ∀ x y, (x,y) ∈ covered → f (x+y) = q (x+y) :=
  descend first second f w covered q frame36_unisolvent sep hq frame interpolates rigid
end Erdos101.Fixed36
end

-- Erdos101QuadraticCoordinates
section
namespace Erdos101.QuadraticCoordinates
noncomputable section
open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators
abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Quad := MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2
noncomputable def ev (p : ℝ²) : Quad →ₗ[ℝ] ℝ :=
  (MvPolynomial.aeval (fun i => p i)).toLinearMap.comp Quad.subtype
def pt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]
@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl
@[simp] theorem pt_coords (p : ℝ²) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl
private noncomputable def monomials (j : Fin 6) : Quad :=
  ⟨(![(1 : Poly), X 0, X 1, X 0 ^ 2, X 0 * X 1, X 1 ^ 2] j), by
    apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    fin_cases j
    · simp
    · simp
    · simp
    · exact (totalDegree_pow _ 2).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_pow _ 2).trans (by simp)⟩
noncomputable def encode : (Fin 6 → ℝ) →ₗ[ℝ] Quad :=
  ∑ j, (LinearMap.proj j : (Fin 6 → ℝ) →ₗ[ℝ] ℝ).smulRight (monomials j)
theorem ev_encode (c : Fin 6 → ℝ) (p : ℝ²) :
    ev p (encode c) = c 0 + c 1 * p 0 + c 2 * p 1 +
      c 3 * p 0 ^ 2 + c 4 * p 0 * p 1 + c 5 * p 1 ^ 2 := by
  simp [encode, Fin.sum_univ_succ, ev, monomials]
  ring
theorem encode_injective : Function.Injective encode := by
  intro c d h
  have e (x y : ℝ) := congrArg (ev (pt x y)) h
  simp only [ev_encode, pt_zero, pt_one] at e
  have h₀ := e 0 0
  have h₁ := e 1 0
  have h₂ := e (-1) 0
  have h₃ := e 0 1
  have h₄ := e 0 (-1)
  have h₅ := e 1 1
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  funext i
  fin_cases i <;> dsimp <;> linarith
theorem encode_surjective : Function.Surjective encode := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := encode) ?_).mp
    encode_injective
  rw [OMA.R_Erdos101_erdos_101_R20_H2_R2.quadratic_finrank]
  simp
theorem coordinate_iff (f : ℝ² → ℝ) :
    (∃ q : Quad, ∀ p, f p = ev p q) ↔
      QuadraticSumDescent.IsQuad (fun x => f (pt x.1 x.2)) := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := encode_surjective q
    refine ⟨c 0, c 1, c 2, c 3, c 4, c 5, ?_⟩
    intro x
    simp only [hq, ev_encode, pt_zero, pt_one]
  · rintro ⟨c,l,m,a,b,d,h⟩
    refine ⟨encode ![c,l,m,a,b,d], ?_⟩
    intro p
    simpa [ev_encode] using h (p 0, p 1)
theorem translated (q : Quad) (t : ℝ²) : ∃ q' : Quad, ∀ x, ev (x + t) q = ev x q' := by
  apply (coordinate_iff _).mpr
  have g := (coordinate_iff (fun x => ev x q)).mp ⟨q, fun _ => rfl⟩
  convert QuadraticSumDescent.quad_translate g (t 0, t 1) using 1
  congr! 2 with z
  apply congrArg ev
  ext i
  fin_cases i <;> rfl
theorem ev_ext {q r : Quad} (h : ∀ p : ℝ², ev p q = ev p r) : q = r := by
  apply Subtype.ext
  apply MvPolynomial.funext
  intro x
  exact h (WithLp.toLp 2 x)
end
end Erdos101.QuadraticCoordinates
end

-- Erdos101QuadraticFibers
section
noncomputable section
namespace Erdos101.QuadraticFibers
open EuclideanGeometry MvPolynomial QuadraticCoordinates NormalizationAssembly
open scoped Classical BigOperators Pointwise
def Local (S : Finset ℝ²) (f : ℝ² → ℝ) : Prop :=
  ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²), ∃ q : Quad,
    ∀ p ∈ S, p ∈ L → f p = ev p q
def Rigid (S : Finset ℝ²) : Prop :=
  ∀ f, Local S f → ∃ q : Quad, ∀ p ∈ S, f p = ev p q
def Determines (I G : Finset ℝ²) : Prop :=
  ∀ f g, Local G f → Local G g →
    (∀ p ∈ I, f p = g p) → ∀ p ∈ G, f p = g p
theorem local_poly (q : Quad) (S : Finset ℝ²) : Local S (fun p => ev p q) :=
  fun _ _ => ⟨q, fun _ _ _ => rfl⟩
theorem local_mono {S T : Finset ℝ²} (sub : S ⊆ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    {f : ℝ² → ℝ} (h : Local T f) : Local S f := by
  intro L hL
  obtain ⟨q,hq⟩ := h L (fourLine_mono sub cap hL)
  exact ⟨q, fun p hp => hq p (sub hp)⟩
theorem local_on_translate {S T : Finset ℝ²} (t : ℝ²)
    (sub : ∀ x ∈ S, x + t ∈ T) (cap : NonCollinearFor 5 (T : Set ℝ²))
    {f : ℝ² → ℝ} (h : Local T f) : Local S (fun x => f (x + t)) := by
  let e := AffineEquiv.constVAdd ℝ ℝ² t
  have incl : S.image e ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    simpa [e, add_comm] using sub x hx
  intro L hL
  obtain ⟨q,hq⟩ := h (L.map e.toAffineMap) (fourLine_mono incl cap (fourLine_affineEquiv e hL))
  obtain ⟨r,hr⟩ := translated q t
  refine ⟨r, fun x hx hxl => ?_⟩
  have v := hq (e x) (incl (Finset.mem_image_of_mem e hx))
    (AffineSubspace.mem_map_of_mem e.toAffineMap hxl)
  simpa [e, add_comm t x] using v.trans (by simpa [e, add_comm t x] using hr x)
def Global (h : ℝ² → ℝ) : Prop := ∃ q : Quad, ∀ x, h x = ev x q
def Separate (w : ℝ² → ℝ² → ℝ) : Prop :=
  (∀ y, Global (fun x => w x y)) ∧ ∀ x, Global (w x)
def SplitFrame {ι : Type*} (a b : ι → ℝ²) : Prop :=
  ∀ w u, Separate w → Separate u →
    (∀ i, w (a i) (b i) = u (a i) (b i)) → ∀ x y, w x y = u x y
def framePoint (v : QuadraticSumDescent.Plane) : ℝ² := pt v.1 v.2
theorem concrete_frame :
    SplitFrame (fun i => framePoint (Fixed36.first i)) (fun i => framePoint (Fixed36.second i)) := by
  intro w u hw hu agree x y
  have sep (g : ℝ² → ℝ² → ℝ) (hg : Separate g) :
      QuadraticSumDescent.Separate (fun s t => g (framePoint s) (framePoint t)) :=
    ⟨fun t => (coordinate_iff _).mp (hg.1 (framePoint t)),
     fun s => (coordinate_iff _).mp (hg.2 (framePoint s))⟩
  have eq := Fixed36.frame36_unisolvent _ _ (sep w hw) (sep u hu) agree
  simpa [framePoint] using congrFun (congrFun eq (x 0, x 1)) (y 0, y 1)
private theorem constant_global (c : ℝ) : Global (fun _ => c) := by
  refine ⟨⟨C c, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩, ?_⟩
  intro x
  simp [ev]
private theorem sum_separate (q : Quad) : Separate (fun x y => ev (x + y) q) :=
  ⟨fun y => translated q y, fun x => by simpa only [Global, add_comm x] using translated q x⟩
def samples {ι : Type*} (a : ι → ℝ²) : Quad →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => ev (a i)
theorem injective_samples {ι : Type*} {a b : ι → ℝ²} (fr : SplitFrame a b) :
    Function.Injective (samples a) ∧ Function.Injective (samples b) := by
  constructor
  · intro q r eq
    have s (v : Quad) : Separate (fun x _ => ev x v) :=
      ⟨fun _ => ⟨v, fun _ => rfl⟩, fun x => constant_global (ev x v)⟩
    exact ev_ext (fun x => fr _ _ (s q) (s r) (congrFun eq) x 0)
  · intro q r eq
    have s (v : Quad) : Separate (fun _ y => ev y v) :=
      ⟨fun y => constant_global (ev y v), fun _ => ⟨v, fun _ => rfl⟩⟩
    exact ev_ext (fun y => fr _ _ (s q) (s r) (congrFun eq) 0 y)
private theorem expand_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →ₗ[ℝ] Quad) (v : ι → ℝ) :
    (∑ i, v i • L (Pi.single i 1)) = L v := by
  calc
    _ = ∑ i, L (v i • Pi.single i (1 : ℝ)) := by simp
    _ = L (∑ i, v i • Pi.single i (1 : ℝ)) := (map_sum _ _ _).symm
    _ = L v := by
      congr 1
      ext j
      simp [Pi.single_apply, mul_ite]
theorem rigid_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ²} {GA GB UA UB IA IB : Finset ℝ²}
    (fr : SplitFrame a b) (ha : ∀ i, a i ∈ IA) (hb : ∀ i, b i ∈ IB)
    (iA : IA ⊆ GA) (iB : IB ⊆ GB)
    (infoA : Determines IA GA) (infoB : Determines IB GB)
    (rigidA : Rigid (GA ∪ UA)) (rigidB : Rigid (GB ∪ UB))
    (rigidF : Rigid (Finset.univ.image fun i => a i + b i))
    (cap : NonCollinearFor 5 (crossSum GA GB UA UB IA IB : Set ℝ²)) :
    ∀ f, Local (crossSum GA GB UA UB IA IB) f →
      ∃! q : Quad, ∀ p ∈ crossSum GA GB UA UB IA IB, f p = ev p q := by
  let A := GA ∪ UA
  let B := GB ∪ UB
  let S := crossSum GA GB UA UB IA IB
  have row {x y : ℝ²} (hx : x ∈ A) (hy : y ∈ IB) : x+y ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.add_mem_add hx hy)))
  have col {x y : ℝ²} (hx : x ∈ IA) (hy : y ∈ B) : x+y ∈ S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.add_mem_add hx hy)))
  have ga {x : ℝ²} (h : x ∈ GA) : x ∈ A := Finset.mem_union_left _ h
  have gb {y : ℝ²} (h : y ∈ GB) : y ∈ B := Finset.mem_union_left _ h
  have sumFrame (i : ι) : a i + b i ∈ S := row (ga (iA (ha i))) (hb i)
  intro f h
  have onA (y : ℝ²) (hy : y ∈ IB) := rigidA _ (local_on_translate y
    (fun _ hx => row hx hy) cap h)
  have onB (x : ℝ²) (hx : x ∈ IA) :
      ∃ q : Quad, ∀ y ∈ B, f (x+y) = ev y q := by
    simpa only [add_comm _ x] using rigidB _ (local_on_translate x
      (fun y hy => by simpa only [add_comm _ x] using col hx hy) cap h)
  choose R hR using fun i => onB (a i) (ha i)
  obtain ⟨L,hL⟩ := (samples a).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_samples fr).1)
  let P (y : ℝ²) : Quad := L (fun i => ev y (R i))
  let W (x y : ℝ²) := ev x (P y)
  have sepW : Separate W := by
    refine ⟨fun y => ⟨P y, fun _ => rfl⟩, fun x => ?_⟩
    refine ⟨∑ i, ev x (L (Pi.single i 1)) • R i, fun y => ?_⟩
    change ev x (L (fun i => ev y (R i))) = _
    rw [← expand_linear L]
    simp [mul_comm]
  have rows {y : ℝ²} (hy : y ∈ IB) : ∀ x ∈ A, f (x+y) = W x y := by
    obtain ⟨q,hq⟩ := onA y hy
    have values : (fun i => ev y (R i)) = samples a q := by
      funext i
      exact (hR i y (gb (iB hy))).symm.trans (hq _ (ga (iA (ha i))))
    have same : P y = q := by
      unfold P
      rw [values]
      exact LinearMap.congr_fun hL q
    intro x hx
    simpa only [W, same] using hq x hx
  have cols {x : ℝ²} (hx : x ∈ IA) : ∀ y ∈ B, f (x+y) = W x y := by
    obtain ⟨q,hq⟩ := onB x hx
    obtain ⟨w,hw⟩ := sepW.2 x
    have eq : q = w := (injective_samples fr).2 (funext fun i =>
      (hq _ (gb (iB (hb i)))).symm.trans ((rows (hb i) _ (ga (iA hx))).trans (hw _)))
    intro y hy
    rw [hq _ hy, hw, eq]
  have agreement {x y : ℝ²} :
      (x ∈ A ∧ y ∈ IB ∨ x ∈ IA ∧ y ∈ B ∨ x ∈ GA ∧ y ∈ UB ∨ x ∈ UA ∧ y ∈ GB) →
      f (x+y) = W x y := by
    rintro (⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact rows hy x hx
    · exact cols hx y hy
    · have h₁ := local_on_translate y (S := GA) (T := S) (fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.add_mem_add hz hy))) cap h
      exact infoA _ _ h₁ (local_poly (P y) GA)
        (fun u hu => cols hu y (Finset.mem_union_right _ hy)) x hx
    · have h₁ : Local GB (fun z => f (x+z)) := by
        have last (z : ℝ²) (hz : z ∈ GB) : z + x ∈ S := by
          rw [add_comm z x]
          exact Finset.mem_union_right _ (Finset.add_mem_add hx hz)
        simpa only [add_comm _ x] using local_on_translate x last cap h
      obtain ⟨w,hw⟩ := sepW.2 x
      exact (infoB _ _ h₁ (local_poly w GB)
        (fun u hu => (rows hu x (Finset.mem_union_right _ hx)).trans (hw u)) y hy).trans (hw y).symm
  have sub : (Finset.univ.image fun i => a i + b i) ⊆ S := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact sumFrame i
  obtain ⟨q,hq⟩ := rigidF f (local_mono sub cap h)
  have interpolates := fr W (fun x y => ev (x+y) q) sepW (sum_separate q) (fun i =>
    (rows (hb i) (a i) (ga (iA (ha i)))).symm.trans
      (hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨q, ?_, ?_⟩
  · intro p hp
    simp only [crossSum, Finset.mem_union, Finset.mem_add] at hp
    rcases hp with ((⟨x,hx,y,hy,rfl⟩ | ⟨x,hx,y,hy,rfl⟩) | ⟨x,hx,y,hy,rfl⟩) |
      ⟨x,hx,y,hy,rfl⟩
    · exact (agreement (Or.inl ⟨Finset.mem_union.mpr hx,hy⟩)).trans (interpolates x y)
    · exact (agreement (Or.inr (Or.inl ⟨hx,Finset.mem_union.mpr hy⟩))).trans (interpolates x y)
    · exact (agreement (Or.inr (Or.inr (Or.inl ⟨hx,hy⟩)))).trans (interpolates x y)
    · exact (agreement (Or.inr (Or.inr (Or.inr ⟨hx,hy⟩)))).trans (interpolates x y)
  · intro r hr
    have all := fr _ _ (sum_separate r) (sum_separate q) (fun i =>
      (hr _ (sumFrame i)).symm.trans (hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    exact ev_ext (fun x => by simpa only [add_zero] using all x 0)
end Erdos101.QuadraticFibers
end
end

-- Erdos101FiniteInformationSet
section
noncomputable section
namespace Erdos101.NormalizationAssembly
open scoped Classical
theorem exists_informationSet {ι : Type*} [Fintype ι] (V : Submodule ℝ (ι → ℝ)) :
    ∃ I : Finset ι, I.card = Module.finrank ℝ V ∧
      ∀ f g : V, (∀ i ∈ I, f.val i = g.val i) → f = g := by
  let E (i : ι) : Module.Dual ℝ V := (LinearMap.proj i).comp V.subtype
  have span : Submodule.span ℝ (Set.range E) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f hf
    have h : ∃ i, f.val i ≠ 0 := by
      by_contra! hall
      exact hf (Subtype.ext (funext hall))
    obtain ⟨i, hi⟩ := h
    exact ⟨E i, Set.mem_range_self i, hi⟩
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℝ E
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite _
  have htop : Submodule.span ℝ (Set.range (E ∘ a)) = ⊤ := hs.trans span
  let basis : Module.Basis κ ℝ (Module.Dual ℝ V) := Module.Basis.mk hi htop.ge
  let I := Finset.univ.image a
  have icard : I.card = Module.finrank ℝ V := by
    rw [show I.card = Fintype.card κ by
      simp [I, Finset.card_image_of_injective _ ha]]
    rw [← Module.finrank_eq_card_basis basis, Subspace.dual_finrank_eq]
  refine ⟨I, icard, ?_⟩
  intro f g hfg
  have all (φ : Module.Dual ℝ V) : φ f = φ g := by
    have hφ : φ ∈ Submodule.span ℝ (Set.range (E ∘ a)) := htop ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun l _ => l f = l g) ?_ (by simp) ?_ ?_ hφ
    · rintro l ⟨i, rfl⟩
      exact hfg _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
    · intro l k _ _ hl hk
      simp [hl, hk]
    · intro r l _ hl
      simp [hl]
  exact Subtype.ext (funext fun i => all (E i))
theorem exists_informationSet_with {ι : Type*} [Fintype ι] (V : Submodule ℝ (ι → ℝ))
    (B : Finset ι) :
    ∃ I : Finset ι, B ⊆ I ∧ I.card ≤ B.card + Module.finrank ℝ V ∧
      ∀ f g : V, (∀ i ∈ I, f.val i = g.val i) → f = g := by
  obtain ⟨J, hj, det⟩ := exists_informationSet V
  refine ⟨B ∪ J, Finset.subset_union_left, (Finset.card_union_le ..).trans ?_, ?_⟩
  · rw [hj]
  · intro f g h
    exact det f g (fun i hi => h i (Finset.mem_union_right _ hi))
theorem finrank_le_of_global_rank {α : Type*} {P : Finset α}
    (V : Submodule ℝ (P → ℝ)) (Good : (α → ℝ) → Prop) {D : ℝ}
    (lift : ∀ f : V, ∃ F : α → ℝ, Good F ∧ ∀ i : P, F i = f.val i)
    (rank : ∀ (m : ℕ) (F : Fin m → α → ℝ), (∀ j, Good (F j)) → D < m →
      ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ P, ∑ j, a j * F j p = 0) :
    (Module.finrank ℝ V : ℝ) ≤ D := by
  by_contra! hD
  let b := Module.finBasis ℝ V
  choose F hF agree using fun i => lift (b i)
  obtain ⟨a, ha, vanish⟩ := rank _ F hF hD
  have hz : ∑ j, a j • b j = (0 : V) := by
    apply Subtype.ext
    funext p
    have h := vanish p p.property
    simp only [agree] at h
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] using h
  exact ha (funext fun j => linearIndependent_iff'.mp b.linearIndependent
    Finset.univ a hz j (Finset.mem_univ _))
theorem informationSet_of_global_rank {α : Type*} {P B : Finset α} (hB : B ⊆ P)
    (V : Submodule ℝ (P → ℝ)) (Good : (α → ℝ) → Prop) {D : ℝ}
    (lift : ∀ f : V, ∃ F : α → ℝ, Good F ∧ ∀ i : P, F i = f.val i)
    (rank : ∀ (m : ℕ) (F : Fin m → α → ℝ), (∀ j, Good (F j)) → D < m →
      ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ P, ∑ j, a j * F j p = 0) :
    ∃ I : Finset α, B ⊆ I ∧ I ⊆ P ∧ (I.card : ℝ) ≤ B.card + D ∧
      ∀ f g : V, (∀ p : P, p.val ∈ I → f.val p = g.val p) → f = g := by
  obtain ⟨J, hj, det⟩ := exists_informationSet V
  let E : P ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have hJP : J.map E ⊆ P := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    exact i.property
  refine ⟨B ∪ J.map E, Finset.subset_union_left, Finset.union_subset hB hJP, ?_, ?_⟩
  · have hcard : (B ∪ J.map E).card ≤ B.card + Module.finrank ℝ V := by
      simpa only [Finset.card_map, hj] using Finset.card_union_le B (J.map E)
    have hreal : ((B ∪ J.map E).card : ℝ) ≤ B.card + (Module.finrank ℝ V : ℝ) := by
      exact_mod_cast hcard
    exact hreal.trans (add_le_add_right (finrank_le_of_global_rank V Good lift rank) _)
  · intro f g h
    exact det f g (fun p hp => h p (Finset.mem_union_right _ (Finset.mem_map_of_mem E hp)))
open EuclideanGeometry in
theorem informationSet_of_plane_rank {P B : Finset ℝ²} (hB : B ⊆ P)
    (V : Submodule ℝ (P → ℝ)) {D : ℝ}
    (onLines : ∀ f : V, ∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²),
      ∃ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 ∧ ∀ p : P, p.val ∈ L →
        f.val p = MvPolynomial.eval (fun i => p.val i) Q)
    (rank : ∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
      (∀ j, ∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ P, p ∈ L →
          F j p = MvPolynomial.eval (fun i => p i) Q) →
      D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ P, ∑ j, a j * F j p = 0) :
    ∃ I : Finset ℝ², B ⊆ I ∧ I ⊆ P ∧ (I.card : ℝ) ≤ B.card + D ∧
      ∀ f g : V, (∀ p : P, p.val ∈ I → f.val p = g.val p) → f = g := by
  let Good (F : ℝ² → ℝ) : Prop :=
    ∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ 2 ∧ ∀ p ∈ P, p ∈ L → F p = MvPolynomial.eval (fun i => p i) Q
  apply informationSet_of_global_rank hB V Good _ rank
  intro f
  let F (p : ℝ²) : ℝ := if hp : p ∈ P then f.val ⟨p, hp⟩ else 0
  have restricts (p : P) : F p.val = f.val p := by simp [F, p.property]
  refine ⟨F, ?_, restricts⟩
  intro L hL
  obtain ⟨Q, hQ, hLQ⟩ := onLines f L hL
  exact ⟨Q, hQ, fun p hp hpl => (restricts ⟨p, hp⟩).trans (hLQ ⟨p, hp⟩ hpl)⟩
end Erdos101.NormalizationAssembly
end
end

-- R20H1
section
open Matrix Finset
open scoped Classical
namespace OMA101R20H1
lemma layer {ι : Type*} (s : Finset ι) (y x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h : ∀ t : ℝ, 0 ≤ ∑ i ∈ s with t ≤ x i, y i) : 0 ≤ ∑ i ∈ s, x i * y i := by
  induction' hk : (s.filter (fun i => 0 < x i)).card using Nat.strong_induction_on with k ih generalizing x
  by_cases he : (s.filter (fun i => 0 < x i)).Nonempty
  · obtain ⟨j, hj, hm⟩ := Finset.exists_min_image _ x he
    rw [mem_filter] at hj
    set x' : ι → ℝ := fun i => if 0 < x i then x i - x j else 0 with hx'
    have pos : ∀ i ∈ s, 0 < x i → x j ≤ x i := fun i hi hp => hm i (mem_filter.2 ⟨hi, hp⟩)
    have h1 : ∑ i ∈ s, x i * y i = ∑ i ∈ s, x' i * y i + x j * ∑ i ∈ s with x j ≤ x i, y i := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hp : 0 < x i
      · simp only [hx', hp, pos i hi hp, if_true]; ring
      · have : x i = 0 := le_antisymm (not_lt.1 hp) (hx i hi)
        have : ¬ x j ≤ x i := by linarith
        simp [hx', hp, this, *]
    have h2 : 0 ≤ ∑ i ∈ s, x' i * y i := by
      refine ih _ ?_ x' ?_ ?_ rfl
      · rw [← hk]
        apply Finset.card_lt_card
        refine ⟨fun i hi => ?_, fun hc => ?_⟩
        · rw [mem_filter] at hi ⊢
          refine ⟨hi.1, ?_⟩
          by_contra hp
          simp [hx', hp] at hi
        · have := hc (mem_filter.2 hj)
          rw [mem_filter] at this
          simp [hx', hj.2] at this
      · intro i hi
        by_cases hp : 0 < x i
        · simp only [hx', hp, if_true]; linarith [pos i hi hp]
        · simp [hx', hp]
      · intro t
        by_cases ht : t ≤ 0
        · have := h 0
          have e : ∀ i ∈ s, (t ≤ x' i ↔ 0 ≤ x i) := by
            intro i hi
            refine ⟨fun _ => hx i hi, fun _ => le_trans ht ?_⟩
            by_cases hp : 0 < x i
            · simp only [hx', hp, if_true]; linarith [pos i hi hp]
            · simp [hx', hp]
          rwa [Finset.filter_congr e]
        · have := h (t + x j)
          have e : ∀ i ∈ s, (t ≤ x' i ↔ t + x j ≤ x i) := by
            intro i hi
            by_cases hp : 0 < x i
            · simp only [hx', hp, if_true]; constructor <;> intro <;> linarith
            · simp only [hx', hp, if_false]
              constructor <;> intro <;> linarith
          rwa [Finset.filter_congr e]
    rw [h1]
    have := mul_nonneg hj.2.le (h (x j))
    linarith
  · refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_).symm
    have : x i = 0 := le_antisymm (not_lt.1 fun hp => he ⟨i, mem_filter.2 ⟨hi, hp⟩⟩) (hx i hi)
    simp [this]
lemma layer' {ι : Type*} (s : Finset ι) (y x : ι → ℝ) (h0 : ∑ i ∈ s, y i = 0)
    (h : ∀ t : ℝ, 0 ≤ ∑ i ∈ s with t ≤ x i, y i) : 0 ≤ ∑ i ∈ s, x i * y i := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ i ∈ s, b ≤ x i := by
    refine ⟨-∑ i ∈ s, |x i|, fun i hi => ?_⟩
    have h1 : |x i| ≤ ∑ i ∈ s, |x i| :=
      Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) hi
    linarith [neg_abs_le (x i)]
  have := layer s y (fun i => x i - b) (fun i hi => by linarith [hb i hi]) (fun t => by
    have := h (t + b)
    have e : ∀ i ∈ s, (t ≤ x i - b ↔ t + b ≤ x i) := fun i _ => by constructor <;> intro <;> linarith
    rwa [Finset.filter_congr e])
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0] at this
  simpa using this
variable {κ : Type*} [Fintype κ] {m : ℕ}
noncomputable def G (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Bᵀ * diagonal (fun i => Real.exp (x i)) * B
lemma quad (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (u : Fin m → ℝ) :
    u ⬝ᵥ (G B x *ᵥ u) = ∑ i, Real.exp (x i) * (B *ᵥ u) i ^ 2 := by
  have : G B x *ᵥ u = Bᵀ *ᵥ (diagonal (fun i => Real.exp (x i)) *ᵥ (B *ᵥ u)) := by
    simp [G, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [this, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma Gsymm (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) : (G B x)ᵀ = G B x := by
  simp [G, Matrix.mul_assoc]
lemma det_formula (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) : (m.factorial : ℝ) * (G B x).det =
      ∑ τ : Fin m → κ, (∏ j, Real.exp (x (τ j))) * (B.submatrix τ id).det ^ 2 := by
  have h1 : (G B x).det = ∑ τ : Fin m → κ, (∏ j, Real.exp (x (τ j)) * B (τ j) j) * (B.submatrix τ id).det := by
    have hrow : G B x = Matrix.of fun j => ∑ i, (Real.exp (x i) * B i j) • B i := by
      ext a b
      simp [G, Matrix.mul_apply, Matrix.diagonal, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrow]
    have := (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap.map_sum
      (fun (j : Fin m) (i : κ) => (Real.exp (x i) * B i j) • B i)
    change (Matrix.detRowAlternating (n := Fin m) (R := ℝ)).toMultilinearMap _ = _
    refine this.trans (Finset.sum_congr rfl fun τ _ => ?_)
    rw [MultilinearMap.map_smul_univ]
    rfl
  have h2 : ∀ π : Equiv.Perm (Fin m), (G B x).det = ∑ τ : Fin m → κ,
      (∏ j, Real.exp (x (τ j))) * ((Equiv.Perm.sign π : ℤ) : ℝ) * (∏ j, B (τ (π j)) j) * (B.submatrix τ id).det := by
    intro π
    rw [h1, ← Equiv.sum_comp (Equiv.arrowCongr π (Equiv.refl κ)).symm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have e : ((Equiv.arrowCongr π (Equiv.refl κ)).symm τ) = τ ∘ π := by
      ext j; simp [Equiv.arrowCongr]
    rw [e]
    have d : (B.submatrix (τ ∘ π) id).det = ((Equiv.Perm.sign π : ℤ) : ℝ) * (B.submatrix τ id).det := by
      have := Matrix.det_permute π (B.submatrix τ id)
      simpa [Matrix.submatrix_submatrix] using this
    rw [d, Finset.prod_mul_distrib]
    have p : ∏ j, Real.exp (x ((τ ∘ π) j)) = ∏ j, Real.exp (x (τ j)) :=
      Equiv.prod_comp π (fun j => Real.exp (x (τ j)))
    rw [p]
    simp only [Function.comp]
    ring
  calc (m.factorial : ℝ) * (G B x).det = ∑ π : Equiv.Perm (Fin m), (G B x).det := by
        simp [Fintype.card_perm]
    _ = ∑ π : Equiv.Perm (Fin m), ∑ τ : Fin m → κ,
      (∏ j, Real.exp (x (τ j))) * ((Equiv.Perm.sign π : ℤ) : ℝ) * (∏ j, B (τ (π j)) j) * (B.submatrix τ id).det :=
        Finset.sum_congr rfl fun π _ => h2 π
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [sq]
        nth_rewrite 2 [Matrix.det_apply']
        simp only [Matrix.submatrix_apply, id]
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ => by ring
lemma det_lower (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (σ : Fin m → κ) :
    Real.exp (∑ j, x (σ j)) * (B.submatrix σ id).det ^ 2 ≤ (m.factorial : ℝ) * (G B x).det := by
  rw [det_formula, Real.exp_sum]
  exact Finset.single_le_sum (f := fun τ : Fin m → κ => (∏ j, Real.exp (x (τ j))) * (B.submatrix τ id).det ^ 2)
    (fun τ _ => by positivity) (Finset.mem_univ σ)
lemma Gpos (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) : (G B x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact Gsymm B x
  · intro u hu
    simp only [star_trivial]
    rw [quad]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => by positivity) fun h => hu (hinj u ?_)
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm
    ext i
    have := this i (Finset.mem_univ i)
    simpa [(Real.exp_pos _).ne'] using this
lemma greedy (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (hn : 0 < Fintype.card κ)
    (hst : ∀ U : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ U * Fintype.card κ ≤
      m * (univ.filter fun i => ∃ u ∈ U, (B *ᵥ u) i ≠ 0).card) (x : κ → ℝ) :
    ∃ σ : Fin m → κ, (B.submatrix σ id).det ≠ 0 ∧
      (m : ℝ) / Fintype.card κ * ∑ i, x i ≤ ∑ j, x (σ j) := by
  have hne : (univ.filter fun σ : Fin m → κ => (B.submatrix σ id).det ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h' : ∀ σ : Fin m → κ, (B.submatrix σ id).det = 0 := by
      intro σ; by_contra hs
      have : σ ∈ (univ.filter fun σ : Fin m → κ => (B.submatrix σ id).det ≠ 0) := by simp [hs]
      simp [h] at this
    have := det_formula B x
    simp only [h'] at this
    have p := (Gpos B hinj x).det_pos
    have : (m.factorial : ℝ) * (G B x).det = 0 := by simpa using this
    have q : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    nlinarith [mul_pos q p]
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image _ (fun σ : Fin m → κ => ∑ j, x (σ j)) hne
  have hd : (B.submatrix σ id).det ≠ 0 := by simpa using hσ
  refine ⟨σ, hd, ?_⟩
  set n := Fintype.card κ
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set y : κ → ℝ := fun i => ((univ.filter fun j => σ j = i).card : ℝ) - m / n
  have cnt : ∀ f : κ → ℝ, ∑ i, f i * ((univ.filter fun j => σ j = i).card : ℝ) = ∑ j, f (σ j) := by
    intro f
    rw [← Finset.sum_fiberwise univ σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => f i) (fun j hj => by rw [(mem_filter.1 hj).2])]
    simp [mul_comm]
  have := layer' univ y x ?_ ?_
  · simp only [y, mul_sub, Finset.sum_sub_distrib, cnt, ← Finset.sum_mul] at this
    linarith
  · have := cnt (fun _ => 1)
    simp only [one_mul] at this
    simp only [y, Finset.sum_sub_distrib, this]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (m:ℝ) - n * (m / n) = 0
    field_simp; ring
  · intro t
    set J := univ.filter fun j => t ≤ x (σ j)
    set A := univ.filter fun i => t ≤ x i
    let φ : (Fin m → ℝ) →ₗ[ℝ] (J → ℝ) := LinearMap.pi fun j => (LinearMap.proj (σ j)).comp (Matrix.toLin' B)
    have hφ : ∀ u, u ∈ LinearMap.ker φ ↔ ∀ j, t ≤ x (σ j) → (B *ᵥ u) (σ j) = 0 := by
      intro u
      rw [LinearMap.mem_ker]
      constructor
      · intro h j hj
        have := congrFun h ⟨j, by simp [J, hj]⟩
        simpa [φ] using this
      · intro h
        ext j
        have hj : t ≤ x (σ j) := (mem_filter.1 j.2).2
        simpa [φ] using h j hj
    have hrk : m ≤ Module.finrank ℝ (LinearMap.ker φ) + J.card := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 := Submodule.finrank_le (LinearMap.range φ)
      simp at h1 h2
      omega
    have hz : ∀ u ∈ LinearMap.ker φ, ∀ i, t ≤ x i → (B *ᵥ u) i = 0 := by
      intro u hu i hi
      rw [hφ] at hu
      set M := B.submatrix σ id with hM
      have hc := Matrix.mulVec_cramer Mᵀ (B i)
      have h2 : (Mᵀ *ᵥ (Mᵀ.cramer (B i))) ⬝ᵥ u = Mᵀ.cramer (B i) ⬝ᵥ (M *ᵥ u) := by
        rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
      rw [hc, Matrix.det_transpose, smul_dotProduct] at h2
      have h3 : Mᵀ.cramer (B i) ⬝ᵥ (M *ᵥ u) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases ha : Mᵀ.cramer (B i) j = 0
        · simp [ha]
        · have hj : t ≤ x (σ j) := by
            refine le_trans hi ?_
            rw [Matrix.cramer_transpose_apply] at ha
            have e : M.updateRow j (B i) = B.submatrix (Function.update σ j i) id := by
              ext a b
              by_cases hab : a = j
              · subst hab; simp
              · simp [hab, hM]
            rw [e] at ha
            have := hmax (Function.update σ j i) (by simpa using ha)
            have s1 : ∑ a, x (Function.update σ j i a) = x i + ∑ a ∈ univ.erase j, x (σ a) := by
              rw [← Finset.add_sum_erase _ _ (mem_univ j)]
              simp only [Function.update_self]
              congr 1
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]
            have s2 : ∑ a, x (σ a) = x (σ j) + ∑ a ∈ univ.erase j, x (σ a) :=
              (Finset.add_sum_erase _ _ (mem_univ j)).symm
            linarith
          have : (M *ᵥ u) j = 0 := hu j hj
          simp [this]
      rw [h3] at h2
      rcases smul_eq_zero.1 h2 with h | h
      · exact absurd h hd
      · exact h
    have hs := hst (LinearMap.ker φ)
    have hcard : (univ.filter fun i => ∃ u ∈ LinearMap.ker φ, (B *ᵥ u) i ≠ 0).card + A.card ≤ n := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]
        rintro i hi hA
        obtain ⟨u, hu, hne⟩ := (mem_filter.1 hi).2
        exact hne (hz u hu i (mem_filter.1 hA).2)
    have hy : ∑ i with t ≤ x i, y i = J.card - m / n * A.card := by
      simp only [y, Finset.sum_sub_distrib]
      have := cnt (fun i => if t ≤ x i then 1 else 0)
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter] at this
      rw [this]
      simp [J, A, Finset.sum_boole, mul_comm]
    rw [hy]
    have r1 : (m:ℝ) ≤ Module.finrank ℝ (LinearMap.ker φ) + J.card := by exact_mod_cast hrk
    have r2 : (Module.finrank ℝ (LinearMap.ker φ) : ℝ) * n ≤ m * (n - A.card) := by
      have a1 : (Module.finrank ℝ (LinearMap.ker φ) : ℝ) * n ≤ m * ((univ.filter fun i => ∃ u ∈ LinearMap.ker φ, (B *ᵥ u) i ≠ 0).card : ℝ) := by exact_mod_cast hs
      have a2 : ((univ.filter fun i => ∃ u ∈ LinearMap.ker φ, (B *ᵥ u) i ≠ 0).card : ℝ) + A.card ≤ n := by exact_mod_cast hcard
      exact a1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m))
    have : (m:ℝ) / n * A.card ≤ J.card := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn']
      nlinarith
    linarith
noncomputable def lev (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i : κ) : ℝ :=
  Real.exp (x i) * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B i))
lemma Gupdate (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i : κ) (h : ℝ) :
    G B (Function.update x i (x i + h)) = G B x + replicateCol Unit ((Real.exp (x i) * (Real.exp h - 1)) • B i) * replicateRow Unit (B i) := by
  ext a b
  simp only [G, Matrix.mul_apply, Matrix.diagonal, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
    Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => B j a * Real.exp (x j) * B j b) (mem_univ i)]
  have : ∑ j ∈ univ.erase i, B j a * Real.exp (Function.update x i (x i + h) j) * B j b = ∑ j ∈ univ.erase i, B j a * Real.exp (x j) * B j b := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, Function.update_self, Real.exp_add]
  ring
lemma det_update (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) (i : κ) (h : ℝ) :
    (G B (Function.update x i (x i + h))).det = (G B x).det * (1 + (Real.exp h - 1) * lev B x i) := by
  rw [Gupdate, Matrix.det_add_replicateCol_mul_replicateRow (Gpos B hinj x).det_pos.ne'.isUnit]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, lev]
  congr 1
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
lemma weights (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (hn : 0 < Fintype.card κ)
    (hst : ∀ U : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ U * Fintype.card κ ≤
      m * (univ.filter fun i => ∃ u ∈ U, (B *ᵥ u) i ≠ 0).card) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : κ → ℝ, ∀ i, |lev B x i - (m : ℝ) / Fintype.card κ| ≤ δ := by
  set β : ℝ := (m : ℝ) / Fintype.card κ
  set f : (κ → ℝ) → ℝ := fun x => Real.log (G B x).det - β * ∑ i, x i
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, C ≤ f x := by
    refine ⟨-∑ σ : Fin m → κ, |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)|, fun x => ?_⟩
    obtain ⟨σ, hd, hs⟩ := greedy B hinj hn hst x
    have hl := det_lower B x σ
    have q : (0:ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    have d2 : 0 < (B.submatrix σ id).det ^ 2 := by positivity
    have hl2 : Real.exp (∑ j, x (σ j)) * ((B.submatrix σ id).det ^ 2 / m.factorial) ≤ (G B x).det := by
      rw [← mul_div_assoc, div_le_iff₀ q]; linarith
    have hl3 := Real.log_le_log (by positivity) hl2
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hl3
    have hl4 : |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)| ≤ ∑ σ : Fin m → κ, |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)| :=
      Finset.single_le_sum (f := fun σ : Fin m → κ => |Real.log ((B.submatrix σ id).det ^ 2 / m.factorial)|) (fun _ _ => abs_nonneg _) (mem_univ σ)
    have := neg_abs_le (Real.log ((B.submatrix σ id).det ^ 2 / m.factorial))
    simp only [f]
    linarith
  set D : ℝ := f 0 - C + 1
  have hD : 0 < D := by have := hC 0; simp only [D]; linarith
  set ε : ℝ := δ ^ 2 / (4 * D)
  have hε : 0 < ε := by positivity
  set F : (κ → ℝ) → ℝ := fun x => f x + ε * ∑ i, x i ^ 2
  have hcont : Continuous F := by
    have hG : Continuous fun x : κ → ℝ => (G B x).det := by
      unfold G
      fun_prop
    have : Continuous fun x : κ → ℝ => Real.log (G B x).det := hG.log fun x => (Gpos B hinj x).det_pos.ne'
    simp only [F, f]
    fun_prop
  have hlim : Filter.Tendsto F (Filter.cocompact _) Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : κ → ℝ => C + ε * ‖x‖ ^ 2) (Filter.cocompact _) Filter.atTop := by
      refine Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.const_mul_atTop hε ?_)
      exact (Filter.tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop)
    refine Filter.tendsto_atTop_mono (fun x => ?_) h1
    have : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
      have hs : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        rw [Real.norm_eq_abs]
        exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
      calc ‖x‖ ^ 2 ≤ (Real.sqrt (∑ i, x i ^ 2)) ^ 2 := by gcongr
        _ = _ := Real.sq_sqrt hs
    have := hC x
    simp only [F]
    nlinarith
  obtain ⟨x, hx⟩ := hcont.exists_forall_le hlim
  refine ⟨x, fun i => ?_⟩
  have hder : lev B x i - β + ε * (2 * x i) = 0 := by
    set g : ℝ → ℝ := fun h => Real.log (G B x).det + Real.log (1 + (Real.exp h - 1) * lev B x i) - β * (∑ j, x j + h) + ε * (∑ j, x j ^ 2 + 2 * x i * h + h ^ 2)
    have hg : ∀ h, g h = F (Function.update x i (x i + h)) := by
      intro h
      have p1 := (Gpos B hinj x).det_pos
      have p2 := (Gpos B hinj (Function.update x i (x i + h))).det_pos
      rw [det_update B hinj] at p2
      have p3 : 0 < 1 + (Real.exp h - 1) * lev B x i := (mul_pos_iff_of_pos_left p1).1 p2
      have s1 : ∑ j, Function.update x i (x i + h) j = ∑ j, x j + h := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ x (mem_univ i), Function.update_self,
          Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) (x i + h) x)]
        ring
      have s2 : ∑ j, Function.update x i (x i + h) j ^ 2 = ∑ j, x j ^ 2 + 2 * x i * h + h ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ (fun j => x j ^ 2) (mem_univ i), Function.update_self,
          Finset.sum_congr rfl (g := fun j => x j ^ 2) (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
        ring
      simp only [g, F, f]
      rw [det_update B hinj, Real.log_mul p1.ne' p3.ne', s1, s2]
    have hmin : IsLocalMin g 0 := by
      refine Filter.Eventually.of_forall fun h => ?_
      rw [hg, hg]
      simpa using hx _
    have hd : HasDerivAt g (lev B x i - β + ε * (2 * x i)) 0 := by
      have e1 : HasDerivAt (fun h => 1 + (Real.exp h - 1) * lev B x i) (lev B x i) 0 := by
        have := (((Real.hasDerivAt_exp 0).sub_const 1).mul_const (lev B x i)).const_add 1
        simpa using this
      have e2 := e1.log (by simp)
      have e3 := ((hasDerivAt_id (0:ℝ)).const_add (∑ j, x j)).const_mul β
      have e4 := ((((hasDerivAt_id (0:ℝ)).const_mul (2 * x i)).const_add (∑ j, x j ^ 2)).add ((hasDerivAt_id (0:ℝ)).pow 2)).const_mul ε
      have := ((e2.const_add (Real.log (G B x).det)).sub e3).add e4
      exact HasDerivAt.congr_deriv (f := g) this (by simp)
    exact hmin.hasDerivAt_eq_zero hd
  have hb : (ε * (2 * x i)) ^ 2 ≤ δ ^ 2 := by
    have h0 := hx 0
    have h1 := hC x
    have h2 : x i ^ 2 ≤ ∑ j, x j ^ 2 := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
    have h3 : ε * x i ^ 2 ≤ D := by
      have : F 0 = f 0 := by simp [F]
      rw [this] at h0
      simp only [F] at h0
      have := mul_le_mul_of_nonneg_left h2 hε.le
      simp only [D]; linarith
    have h4 : ε * (4 * D) = δ ^ 2 := by simp only [ε]; field_simp
    calc (ε * (2 * x i)) ^ 2 = 4 * ε * (ε * x i ^ 2) := by ring
      _ ≤ 4 * ε * D := by gcongr
      _ = δ ^ 2 := by rw [← h4]; ring
  have : lev B x i - β = -(ε * (2 * x i)) := by linarith
  rw [this, abs_neg]
  exact abs_le_of_sq_le_sq hb hδ.le
noncomputable def Pm (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i j : κ) : ℝ :=
  Real.exp (x i / 2) * Real.exp (x j / 2) * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j))
lemma exp_half (a : ℝ) : Real.exp (a / 2) * Real.exp (a / 2) = Real.exp a := by
  rw [← Real.exp_add]; congr 1; ring
lemma Pm_diag (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i : κ) : Pm B x i i = lev B x i := by
  rw [Pm, exp_half, lev]
lemma Pm_symm (B : Matrix κ (Fin m) ℝ) (x : κ → ℝ) (i j : κ) : Pm B x i j = Pm B x j i := by
  have : B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j) = B j ⬝ᵥ ((G B x)⁻¹ *ᵥ B i) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_nonsing_inv, Gsymm, dotProduct_comm]
  rw [Pm, Pm, this]; ring
lemma Pm_sq (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) (i : κ) :
    ∑ j, Pm B x i j ^ 2 = lev B x i := by
  have hdet : IsUnit (G B x).det := (Gpos B hinj x).det_pos.ne'.isUnit
  have q := quad B x ((G B x)⁻¹ *ᵥ B i)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, dotProduct_comm] at q
  rw [lev, q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pm_symm, Pm, ← exp_half (x i), ← exp_half (x j)]
  change _ = _ * (_ * (B j ⬝ᵥ _) ^ 2)
  ring
lemma lev_sum (B : Matrix κ (Fin m) ℝ) (hinj : ∀ u, B *ᵥ u = 0 → u = 0) (x : κ → ℝ) :
    ∑ i, lev B x i = m := by
  have hdet : IsUnit (G B x).det := (Gpos B hinj x).det_pos.ne'.isUnit
  have h : (G B x * (G B x)⁻¹).trace = m := by
    rw [Matrix.mul_nonsing_inv _ hdet]; simp
  rw [← h, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply (M := G B x)]
  have hG : ∀ a b, G B x a b = ∑ i, Real.exp (x i) * (B i a * B i b) := by
    intro a b
    simp [G, Matrix.mul_apply, Matrix.diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hG, lev, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
  have hsy : ∀ a b, (G B x)⁻¹ a b = (G B x)⁻¹ b a := by
    intro a b
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (G B x)) a) b
    rw [Gsymm, Matrix.transpose_apply] at this
    exact this.symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsy a b]; ring
lemma block (s : Finset κ) (hs : s.card ≤ 4) (P : κ → κ → ℝ) (c : κ → ℝ)
    (hc : ∃ i ∈ s, c i ≠ 0) (hk : ∀ j ∈ s, ∑ i ∈ s, c i * P i j = 0) :
    (∑ i ∈ s, P i i) ^ 2 ≤ ((s.card : ℝ) - 1) * ∑ i ∈ s, ∑ j ∈ s, P i j ^ 2 := by
  set N : ℝ := ∑ i ∈ s, c i ^ 2
  have hN : 0 < N := by
    obtain ⟨i, hi, h⟩ := hc
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => c i ^ 2) (fun i _ => sq_nonneg _) hi)
  set Q : κ → κ → ℝ := fun i j => (if i = j then 1 else 0) - c i * c j / N
  have h1 : ∑ i ∈ s, ∑ j ∈ s, P i j * Q i j = ∑ i ∈ s, P i i := by
    simp only [Q, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i ∈ s, ∑ j ∈ s, P i j * (if i = j then 1 else 0) = ∑ i ∈ s, P i i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]
    have e2 : ∑ i ∈ s, ∑ j ∈ s, P i j * (c i * c j / N) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ∑ i ∈ s, P i j * (c i * c j / N) = (c j / N) * ∑ i ∈ s, c i * P i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hk j hj, mul_zero]
    rw [e1, e2, sub_zero]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, Q i j ^ 2 = (s.card : ℝ) - 1 := by
    have : ∀ i ∈ s, ∑ j ∈ s, Q i j ^ 2 = 1 - c i ^ 2 / N := by
      intro i hi
      have e : ∀ j ∈ s, Q i j ^ 2 = (if i = j then 1 - 2 * (c i * c j / N) else 0) + c i ^ 2 / N ^ 2 * c j ^ 2 := by
        intro j _
        simp only [Q]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, hi, if_true]
      change _ + _ * N = _
      field_simp; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_div]
    change _ - N / N = _
    rw [div_self hN.ne']; simp
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s) (fun p => P p.1 p.2) (fun p => Q p.1 p.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at cs
  simp only at cs
  rw [h1, h2] at cs
  linarith
theorem stable (B : Matrix κ (Fin m) ℝ) (hm : 0 < m) (hinj : ∀ u, B *ᵥ u = 0 → u = 0)
    (hrow : ∀ i, B i ≠ 0)
    (hst : ∀ U : Submodule ℝ (Fin m → ℝ), Module.finrank ℝ U * Fintype.card κ ≤
      m * (univ.filter fun i => ∃ u ∈ U, (B *ᵥ u) i ≠ 0).card)
    {Λ : Type*} [Fintype Λ] (s : Λ → Finset κ) (c : Λ → κ → ℝ) (h4 : ∀ l, (s l).card ≤ 4)
    (hpair : ∀ l l', l ≠ l' → (s l ∩ s l').card ≤ 1)
    (hc : ∀ l, ∀ i ∈ s l, c l i ≠ 0) (hrel : ∀ l, ∑ i ∈ s l, c l i • B i = 0)
    (k : ℕ) (hdeg : ∀ i, k ≤ (univ.filter fun l => i ∈ s l).card) :
    m * (k + 3) ≤ 3 * Fintype.card κ := by
  have hn : 0 < Fintype.card κ := by
    by_contra h
    have h0 : Fintype.card κ = 0 := by omega
    have : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
    have := hinj (fun _ => 1) (by ext i; exact isEmptyElim i)
    have := congrFun this ⟨0, hm⟩
    simp at this
  set n := Fintype.card κ with hnd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set β : ℝ := (m : ℝ) / n with hβ
  have hβ0 : 0 < β := by positivity
  have hs2 : ∀ l, (s l).Nonempty → 2 ≤ (s l).card := by
    intro l hne
    by_contra h
    have h1 : (s l).card = 1 := by have := hne.card_pos; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h1
    have := hrel l
    rw [hi, Finset.sum_singleton] at this
    rcases smul_eq_zero.1 this with h | h
    · exact hc l i (by simp [hi]) h
    · exact hrow i h
  have main : ∀ δ : ℝ, 0 < δ → δ < β / 100 →
      (n : ℝ) * k * (4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2) ≤ m - n * (β - δ) ^ 2 := by
    intro δ hδ hδ2
    obtain ⟨x, hx⟩ := weights B hinj hn hst δ hδ
    have hlo : ∀ i, β - δ ≤ lev B x i := fun i => by have := (abs_le.1 (hx i)).1; linarith
    have hhi : ∀ i, lev B x i ≤ β + δ := fun i => by have := (abs_le.1 (hx i)).2; linarith
    set γ : ℝ := 4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2
    have hoff : ∀ l, (s l).card * γ ≤ ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 := by
      intro l
      by_cases hne : (s l).Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne]
      have c2 := hs2 l hne
      have bl := block (s l) (h4 l) (Pm B x) (fun i => c l i * Real.exp (-(x i / 2)))
        (by obtain ⟨i, hi⟩ := hne; exact ⟨i, hi, mul_ne_zero (hc l i hi) (Real.exp_pos _).ne'⟩)
        (by
          intro j _
          have r := congrArg (fun v => v ⬝ᵥ ((G B x)⁻¹ *ᵥ B j)) (hrel l)
          simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] at r
          have : ∀ i ∈ s l, c l i * Real.exp (-(x i / 2)) * Pm B x i j = Real.exp (x j / 2) * (c l i * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j))) := by
            intro i _
            have : Real.exp (-(x i / 2)) * Real.exp (x i / 2) = 1 := by rw [← Real.exp_add]; simp
            rw [Pm]
            linear_combination (c l i * Real.exp (x j / 2) * (B i ⬝ᵥ ((G B x)⁻¹ *ᵥ B j))) * this
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, r, mul_zero])
      have split : ∑ i ∈ s l, ∑ j ∈ s l, Pm B x i j ^ 2 = ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 + ∑ i ∈ s l, lev B x i ^ 2 := by
        rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag, add_comm]
        simp only [Pm_diag]
      rw [split] at bl
      simp only [Pm_diag] at bl
      have c2' : (2:ℝ) ≤ (s l).card := by exact_mod_cast c2
      have c4' : ((s l).card : ℝ) ≤ 4 := by exact_mod_cast h4 l
      have b1 : (s l).card * (β - δ) ≤ ∑ i ∈ s l, lev B x i := by
        have := Finset.card_nsmul_le_sum (s l) (lev B x) (β - δ) (fun i _ => hlo i)
        simpa using this
      have b2 : ∑ i ∈ s l, lev B x i ^ 2 ≤ (s l).card * (β + δ) ^ 2 := by
        have := Finset.sum_le_card_nsmul (s l) (fun i => lev B x i ^ 2) ((β + δ) ^ 2) (fun i _ => by
          have := hlo i; have := hhi i; gcongr; linarith)
        simpa using this
      have b3 : ((s l).card * (β - δ)) ^ 2 ≤ (∑ i ∈ s l, lev B x i) ^ 2 := by
        have : 0 ≤ (s l).card * (β - δ) := mul_nonneg (by linarith) (by linarith)
        gcongr
      set q : ℝ := ((s l).card : ℝ)
      set O := ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2
      set E2 := ∑ i ∈ s l, lev B x i ^ 2
      have b4 : (q * (β - δ)) ^ 2 ≤ (q - 1) * (O + E2) := b3.trans bl
      have b5 : q * (4 / 3 * (β - δ) ^ 2) ≤ O + E2 := by
        have : (q - 1) * (q * (4 / 3 * (β - δ) ^ 2)) ≤ (q - 1) * (O + E2) := by
          refine le_trans ?_ b4
          have : 0 ≤ (β - δ) ^ 2 * q * (4 - q) := by
            have : 0 ≤ 4 - q := by linarith
            have : 0 ≤ q := by linarith
            positivity
          nlinarith
        exact le_of_mul_le_mul_left this (by linarith)
      simp only [γ]
      linarith
    have hγ : 0 ≤ γ := by simp only [γ]; nlinarith
    have hdisj : ∑ l, ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 ≤ ∑ p ∈ (univ : Finset κ).offDiag, Pm B x p.1 p.2 ^ 2 := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => sq_nonneg _)
        obtain ⟨l, _, h⟩ := Finset.mem_biUnion.1 hp
        rw [Finset.mem_offDiag] at h ⊢
        exact ⟨mem_univ _, mem_univ _, h.2.2⟩
      · intro l _ l' _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro p hp hp'
        rw [Finset.mem_offDiag] at hp hp'
        have := hpair l l' hne
        have : 1 < (s l ∩ s l').card := Finset.one_lt_card.2 ⟨p.1, mem_inter.2 ⟨hp.1, hp'.1⟩, p.2, mem_inter.2 ⟨hp.2.1, hp'.2.1⟩, hp.2.2⟩
        omega
    have htot : ∑ p ∈ (univ : Finset κ).offDiag, Pm B x p.1 p.2 ^ 2 = m - ∑ i, lev B x i ^ 2 := by
      have e : ∑ i, ∑ j, Pm B x i j ^ 2 = m := by
        rw [Finset.sum_congr rfl fun i _ => Pm_sq B hinj x i, lev_sum B hinj x]
      rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag] at e
      simp only [Pm_diag] at e
      linarith
    have hl2 : n * (β - δ) ^ 2 ≤ ∑ i, lev B x i ^ 2 := by
      have := Finset.card_nsmul_le_sum univ (fun i => lev B x i ^ 2) ((β - δ) ^ 2) (fun i _ => by
        have := hlo i; have : 0 ≤ β - δ := by linarith
        gcongr)
      simpa [hnd] using this
    have hcount : (n : ℝ) * k ≤ ∑ l, ((s l).card : ℝ) := by
      have : n * k ≤ ∑ l, (s l).card := by
        have e : ∑ l, (s l).card = ∑ i, (univ.filter fun l => i ∈ s l).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_filter]; simp
        rw [e, hnd, ← Finset.card_univ, ← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun i _ => hdeg i
      exact_mod_cast this
    calc (n : ℝ) * k * γ ≤ (∑ l, ((s l).card : ℝ)) * γ := by gcongr
      _ = ∑ l, ((s l).card : ℝ) * γ := Finset.sum_mul _ _ _
      _ ≤ ∑ l, ∑ p ∈ (s l).offDiag, Pm B x p.1 p.2 ^ 2 := Finset.sum_le_sum fun l _ => hoff l
      _ ≤ _ := hdisj
      _ = _ := htot
      _ ≤ _ := by linarith
  have lim : (n : ℝ) * k * (4 / 3 * (β - 0) ^ 2 - (β + 0) ^ 2) ≤ m - n * (β - 0) ^ 2 := by
    have t1 : Filter.Tendsto (fun δ : ℝ => (n : ℝ) * k * (4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((n : ℝ) * k * (4 / 3 * (β - 0) ^ 2 - (β + 0) ^ 2))) :=
      ((by fun_prop : Continuous fun δ : ℝ => (n : ℝ) * k * (4 / 3 * (β - δ) ^ 2 - (β + δ) ^ 2)).tendsto 0).mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto (fun δ : ℝ => (m : ℝ) - n * (β - δ) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((m : ℝ) - n * (β - 0) ^ 2)) :=
      ((by fun_prop : Continuous fun δ : ℝ => (m : ℝ) - n * (β - δ) ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < β / 100 by positivity)] with δ hδ
    exact main δ hδ.1 hδ.2
  have hmb : (m : ℝ) = n * β := by rw [hβ]; field_simp
  have h1 : (n : ℝ) * β * (β * (k + 3)) ≤ n * β * 3 := by
    rw [hmb] at lim
    nlinarith
  have h2 : β * (k + 3) ≤ 3 := le_of_mul_le_mul_left h1 (by positivity)
  have h3 : (m : ℝ) * (k + 3) ≤ 3 * n := by
    rw [hmb]
    nlinarith
  exact_mod_cast h3
theorem rank_bound {ι : Type} [Fintype ι] (K : Submodule ℝ (ι → ℝ))
    {Λ : Type*} [Fintype Λ] (s : Λ → Finset ι) (c : Λ → ι → ℝ) (h4 : ∀ l, (s l).card ≤ 4)
    (hpair : ∀ l l', l ≠ l' → (s l ∩ s l').card ≤ 1)
    (hc : ∀ l, ∀ i ∈ s l, c l i ≠ 0) (hrel : ∀ l, ∀ f ∈ K, ∑ i ∈ s l, c l i * f i = 0)
    (k : ℕ) (hdeg : ∀ i, k ≤ (univ.filter fun l => i ∈ s l).card) :
    Module.finrank ℝ K * (k + 3) ≤ 3 * Fintype.card ι := by
  by_cases hK : Module.finrank ℝ K = 0
  · simp [hK]
  let supp : Submodule ℝ (ι → ℝ) → Finset ι := fun U => univ.filter fun i => ∃ f ∈ U, f i ≠ 0
  let S : Finset (ℕ × ℕ) := ((range (Fintype.card ι + 1)) ×ˢ (range (Module.finrank ℝ K + 1))).filter
    fun p => ∃ U : Submodule ℝ (ι → ℝ), U ≤ K ∧ 0 < Module.finrank ℝ U ∧ (supp U).card = p.1 ∧ Module.finrank ℝ U = p.2
  have mem : ∀ U : Submodule ℝ (ι → ℝ), U ≤ K → 0 < Module.finrank ℝ U → ((supp U).card, Module.finrank ℝ U) ∈ S := by
    intro U hU hp
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ _)), mem_range.2 (Nat.lt_succ_of_le (Submodule.finrank_mono hU))⟩, U, hU, hp, rfl, rfl⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S (fun p => (p.1 : ℝ) / p.2) ⟨_, mem K le_rfl (Nat.pos_of_ne_zero hK)⟩
  obtain ⟨K', hK', hpos, hp1, hp2⟩ := (mem_filter.1 hp).2
  have slope : ∀ U : Submodule ℝ (ι → ℝ), U ≤ K → Module.finrank ℝ U * (supp K').card ≤ Module.finrank ℝ K' * (supp U).card := by
    intro U hU
    by_cases h0 : Module.finrank ℝ U = 0
    · simp [h0]
    have h0' := Nat.pos_of_ne_zero h0
    have := hmin _ (mem U hU h0')
    simp only [← hp1, ← hp2] at this
    rw [div_le_div_iff₀ (by exact_mod_cast hpos) (by exact_mod_cast h0')] at this
    have : (supp K').card * Module.finrank ℝ U ≤ (supp U).card * Module.finrank ℝ K' := by exact_mod_cast this
    linarith
  let b := Module.finBasis ℝ K'
  obtain ⟨κ, iκ, e, he⟩ : ∃ (κ : Type) (_ : Fintype κ) (e : κ ↪ ι), univ.map e = supp K' :=
    ⟨{i // i ∈ supp K'}, inferInstance, Function.Embedding.subtype _, by ext i; simp⟩
  have hin : ∀ i : κ, e i ∈ supp K' := fun i => he ▸ Finset.mem_map_of_mem e (mem_univ i)
  have hex : ∀ i ∈ supp K', ∃ a, e a = i := fun i hi => by
    rw [← he] at hi; obtain ⟨a, _, h⟩ := Finset.mem_map.1 hi; exact ⟨a, h⟩
  let B : Matrix κ (Fin (Module.finrank ℝ K')) ℝ := fun i j => (b j : ι → ℝ) (e i)
  let Φ : (Fin (Module.finrank ℝ K') → ℝ) →ₗ[ℝ] (ι → ℝ) := K'.subtype.comp b.equivFun.symm.toLinearMap
  have hΦinj : Function.Injective Φ := (Subtype.val_injective).comp b.equivFun.symm.injective
  have hΦ : ∀ u, ∀ i : κ, (B *ᵥ u) i = Φ u (e i) := by
    intro u i
    simp [Φ, B, mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have hΦm : ∀ u, Φ u ∈ K' := fun u => (b.equivFun.symm u).2
  have hκ : Fintype.card κ = (supp K').card := by rw [← he, Finset.card_map, Finset.card_univ]
  have st := stable B hpos ?_ ?_ ?_ (fun l => univ.filter fun i : κ => e i ∈ s l) (fun l i => c l (e i)) ?_ ?_ ?_ ?_ k ?_
  · rw [hκ] at st
    have h1 := slope K le_rfl
    have h2 : (supp K).card ≤ Fintype.card ι := Finset.card_le_univ _
    have h3 : Module.finrank ℝ K * Module.finrank ℝ K' * (k + 3) ≤ Module.finrank ℝ K' * (3 * Fintype.card ι) := by
      calc _ = Module.finrank ℝ K * (Module.finrank ℝ K' * (k + 3)) := by ring
        _ ≤ Module.finrank ℝ K * (3 * (supp K').card) := by gcongr
        _ = 3 * (Module.finrank ℝ K * (supp K').card) := by ring
        _ ≤ 3 * (Module.finrank ℝ K' * (supp K).card) := by gcongr
        _ ≤ 3 * (Module.finrank ℝ K' * Fintype.card ι) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left (by linarith) hpos
  · intro u hu
    refine hΦinj ?_
    rw [map_zero]
    ext i
    by_cases hi : i ∈ supp K'
    · obtain ⟨a, rfl⟩ := hex i hi
      have := congrFun hu a
      rw [hΦ] at this
      exact this
    · by_contra hne
      exact hi (mem_filter.2 ⟨mem_univ _, Φ u, hΦm u, hne⟩)
  · intro i hi
    obtain ⟨f, hf, hne⟩ := (mem_filter.1 (hin i)).2
    apply hne
    have e' : Φ (b.equivFun ⟨f, hf⟩) = f := by simp [Φ]
    rw [← e', ← hΦ]
    simp [mulVec, hi]
  · intro U
    have := slope (U.map Φ) (by
      rintro _ ⟨u, _, rfl⟩
      exact hK' (hΦm u))
    have hfr : Module.finrank ℝ (U.map Φ) = Module.finrank ℝ U :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Φ hΦinj U)).symm
    rw [hfr] at this
    rw [hκ]
    refine this.trans (Nat.mul_le_mul_left _ ?_)
    rw [← Finset.card_map e]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hne⟩ := (mem_filter.1 hi).2
    have hi' : i ∈ supp K' := mem_filter.2 ⟨mem_univ _, Φ u, hΦm u, hne⟩
    obtain ⟨a, rfl⟩ := hex i hi'
    refine Finset.mem_map_of_mem e (mem_filter.2 ⟨mem_univ _, u, hu, ?_⟩)
    rw [hΦ]; exact hne
  · intro l
    refine le_trans ?_ (h4 l)
    rw [← Finset.card_map e]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    exact (mem_filter.1 ha).2
  · intro l l' hne
    refine le_trans ?_ (hpair l l' hne)
    rw [← Finset.card_map e]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    have ha' := Finset.mem_inter.1 ha
    exact Finset.mem_inter.2 ⟨(mem_filter.1 ha'.1).2, (mem_filter.1 ha'.2).2⟩
  · intro l i hi
    exact hc l (e i) (mem_filter.1 hi).2
  · intro l
    ext j
    have hr := hrel l (b j) (hK' (b j).2)
    have e' : ∑ i : κ with e i ∈ s l, c l (e i) * (b j : ι → ℝ) (e i) = ∑ i ∈ s l, c l i * (b j : ι → ℝ) i := by
      rw [← Finset.sum_map _ e (fun i => c l i * (b j : ι → ℝ) i)]
      refine Finset.sum_subset (fun i hi => ?_) (fun i hi hn => ?_)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
        exact (mem_filter.1 ha).2
      · by_contra hne
        have hi' : i ∈ supp K' := mem_filter.2 ⟨mem_univ _, b j, (b j).2, right_ne_zero_of_mul hne⟩
        obtain ⟨a, rfl⟩ := hex i hi'
        exact hn (Finset.mem_map_of_mem e (mem_filter.2 ⟨mem_univ _, hi⟩))
    rw [hr] at e'
    simpa [Finset.sum_apply, B] using e'
  · intro i
    refine (hdeg (e i)).trans (Finset.card_le_card fun l hl => ?_)
    exact mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2⟩⟩
open EuclideanGeometry
lemma dd {ι : Type} (s : Finset ι) (hs : s.card = 4) (t : ι → ℝ) (ht : Set.InjOn t s) :
    ∃ c : ι → ℝ, (∀ i ∈ s, c i ≠ 0) ∧ ∀ α β γ : ℝ, ∑ i ∈ s, c i * (α + β * t i + γ * t i ^ 2) = 0 := by
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_four.1 hs
  have ne : ∀ a ∈ ({w, x, y, z} : Finset ι), ∀ b ∈ ({w, x, y, z} : Finset ι), a ≠ b → t a - t b ≠ 0 :=
    fun a ha b hb hab h => hab (ht ha hb (sub_eq_zero.1 h))
  have h1 := ne w (by simp) x (by simp) hwx
  have h2 := ne w (by simp) y (by simp) hwy
  have h3 := ne w (by simp) z (by simp) hwz
  have h4 := ne x (by simp) y (by simp) hxy
  have h5 := ne x (by simp) z (by simp) hxz
  have h6 := ne y (by simp) z (by simp) hyz
  refine ⟨fun i => if i = w then (t x - t y) * (t x - t z) * (t y - t z)
    else if i = x then -((t w - t y) * (t w - t z) * (t y - t z))
    else if i = y then (t w - t x) * (t w - t z) * (t x - t z)
    else -((t w - t x) * (t w - t y) * (t x - t y)), ?_, ?_⟩
  · intro i _
    simp only
    split_ifs
    · exact mul_ne_zero (mul_ne_zero h4 h5) h6
    · exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h2 h3) h6)
    · exact mul_ne_zero (mul_ne_zero h1 h3) h5
    · exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h1 h2) h4)
  · intro α β γ
    rw [Finset.sum_insert (by simp [hwx, hwy, hwz]), Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    simp only [if_true, if_neg hwx.symm, if_neg hwy.symm, if_neg hwz.symm, if_neg hxy.symm, if_neg hxz.symm, if_neg hyz.symm]
    ring
lemma quad_restrict (Q : MvPolynomial (Fin 2) ℝ) (hQ : Q.totalDegree ≤ 2) (a d : Fin 2 → ℝ) :
    ∃ α β γ : ℝ, ∀ t : ℝ, MvPolynomial.eval (fun i => a i + t * d i) Q = α + β * t + γ * t ^ 2 := by
  let f : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (d i)
  have hf : ∀ i, (f i).natDegree ≤ 1 := by
    intro i; simp only [f]; compute_degree
  have hdeg := MvPolynomial.aeval_natDegree_le Q hQ f hf
  have hev : ∀ t, MvPolynomial.eval (fun i => a i + t * d i) Q = Polynomial.eval t (MvPolynomial.aeval f Q) := by
    intro t
    have h : (MvPolynomial.eval (fun i => a i + t * d i)) = (Polynomial.evalRingHom t).comp (MvPolynomial.aeval f : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · change _ = Polynomial.eval t (MvPolynomial.aeval f (MvPolynomial.X i))
        rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
        simp [f]
        ring
    rw [h]; rfl
  refine ⟨(MvPolynomial.aeval f Q).coeff 0, (MvPolynomial.aeval f Q).coeff 1, (MvPolynomial.aeval f Q).coeff 2, fun t => ?_⟩
  rw [hev, Polynomial.eval_eq_sum_range' (n := 3) (by omega)]
  simp [Finset.sum_range_succ]
lemma line_eq {S : Set ℝ²} {k : ℕ} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor k S)
    {a b : ℝ²} (hab : a ≠ b) (ha : a ∈ L) (hb : b ∈ L) : line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hle : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact ha
    · exact hb
  have hdir : (line[ℝ, a, b]).direction = (line[ℝ, p, q]).direction := by
    refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) ?_
    rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hab), finrank_span_singleton (vsub_ne_zero.mpr hpq)]
  exact AffineSubspace.ext_of_direction_eq hdir ⟨a, left_mem_affineSpan_pair ℝ a b, ha⟩
lemma lines_fin (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩
noncomputable def Ls (T : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) := (lines_fin T).toFinset
lemma mem_Ls {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} : L ∈ Ls T ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  simp [Ls]
lemma card_on {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (· ∈ L)).card = 4 := by
  have hset : ((T.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x; simp [and_comm]
  have hnc := hL.2
  rwa [← hset, Set.ncard_coe_finset] at hnc
lemma Ls_sq (T : Finset ℝ²) : (Ls T).card ≤ T.card ^ 2 := by
  have : Ls T ⊆ (T ×ˢ T).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) := by
    intro L hL
    obtain ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩ := mem_Ls.1 hL
    exact Finset.mem_image.2 ⟨(p, q), Finset.mem_product.2 ⟨hp, hq⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card this
    _ ≤ _ := Finset.card_image_le
    _ = _ := by rw [Finset.card_product, sq]
lemma Ls_erase (T : Finset ℝ²) (p : ℝ²) : (Ls T).card ≤ (Ls (T.erase p)).card + ((Ls T).filter (p ∈ ·)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Ls T) (p ∈ ·), add_comm]
  gcongr
  intro L hL
  obtain ⟨h1, hp⟩ := mem_filter.1 hL
  have h1 := mem_Ls.1 h1
  have hcap : (L : Set ℝ²) ∩ ((T.erase p : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase, SetLike.mem_coe]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hp (e ▸ h.1), h.2⟩⟩
  have hc := card_on h1
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter (· ∈ L)).card)
  rw [mem_filter] at ha hb
  refine mem_Ls.2 ⟨⟨a, ?_, b, ?_, hab, line_eq h1 hab ha.2 hb.2⟩, ?_⟩
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hp (e ▸ ha.2), ha.1⟩)
  · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => hp (e ▸ hb.2), hb.1⟩)
  · rw [hcap]; exact h1.2
lemma rank_geom (T : Finset ℝ²) (k : ℕ) (hk : ∀ p ∈ T, k ≤ ((Ls T).filter (p ∈ ·)).card)
    (m : ℕ) (F : Fin m → ℝ² → ℝ)
    (hF : ∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q)
    (hlin : ∀ a : Fin m → ℝ, (∀ p ∈ T, ∑ j, a j * F j p = 0) → a = 0) :
    m * (k + 3) ≤ 3 * T.card := by
  obtain ⟨ι, iι, e, he⟩ : ∃ (ι : Type) (_ : Fintype ι) (e : ι ↪ ℝ²), univ.map e = T :=
    ⟨{i // i ∈ T}, inferInstance, Function.Embedding.subtype _, by ext i; simp⟩
  have hin : ∀ i, e i ∈ T := fun i => he ▸ Finset.mem_map_of_mem e (mem_univ i)
  have hcardι : Fintype.card ι = T.card := by rw [← he, Finset.card_map, Finset.card_univ]
  obtain ⟨Λ, iΛ, g, hg⟩ : ∃ (Λ : Type) (_ : Fintype Λ) (g : Λ ↪ AffineSubspace ℝ ℝ²), univ.map g = Ls T :=
    ⟨{i // i ∈ Ls T}, inferInstance, Function.Embedding.subtype _, by ext i; simp⟩
  have hgl : ∀ l, g l ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun l => mem_Ls.1 (hg ▸ Finset.mem_map_of_mem g (mem_univ l))
  let s : Λ → Finset ι := fun l => univ.filter fun i => e i ∈ g l
  have hs : ∀ l, (s l).card = 4 := by
    intro l
    rw [← card_on (hgl l), ← Finset.card_map e]
    congr 1
    ext p
    simp only [s, Finset.mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hin i, hi⟩
    · rintro ⟨hp, hpl⟩
      rw [← he] at hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hp
      exact ⟨i, hpl, rfl⟩
  have hc : ∀ l, ∃ c : ι → ℝ, (∀ i ∈ s l, c i ≠ 0) ∧ ∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 2 →
      ∑ i ∈ s l, c i * MvPolynomial.eval (fun j => e i j) Q = 0 := by
    intro l
    obtain ⟨⟨a, _, b, _, hab, hL⟩, _⟩ := hgl l
    have ht : ∀ i, ∃ t : ℝ, i ∈ s l → AffineMap.lineMap a b t = e i := by
      intro i
      by_cases hi : i ∈ s l
      · have hm : e i ∈ g l := (mem_filter.1 hi).2
        rw [← hL] at hm
        obtain ⟨t, h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hm
        exact ⟨t, fun _ => h⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose t ht using ht
    obtain ⟨c, hc0, hc⟩ := dd (s l) (hs l) t (fun i hi j hj hij => e.injective (by
      rw [← ht i hi, ← ht j hj, hij]))
    refine ⟨c, hc0, fun Q hQ => ?_⟩
    obtain ⟨α, β, γ, hq⟩ := quad_restrict Q hQ (fun j => a j) (fun j => b j - a j)
    rw [← hc α β γ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hq (t i)]
    congr 3
    ext j
    rw [← ht i hi, AffineMap.lineMap_apply]
    simp
    ring
  choose c hc0 hc using hc
  let f : Fin m → ι → ℝ := fun j i => F j (e i)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have : a = 0 := hlin a fun p hp => by
      rw [← he] at hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hp
      have := congrFun ha i
      simpa [f, Finset.sum_apply] using this
    intro j; rw [this]; rfl
  have key := rank_bound (Submodule.span ℝ (Set.range f)) s c (fun l => (hs l).le) ?_ hc0 ?_ k ?_
  · rwa [finrank_span_eq_card hli, Fintype.card_fin, hcardι] at key
  · intro l l' hne
    by_contra h
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (not_le.1 h)
    have hi := Finset.mem_inter.1 hi
    have hj := Finset.mem_inter.1 hj
    have hij' : e i ≠ e j := fun h => hij (e.injective h)
    apply hne
    apply g.injective
    rw [← line_eq (hgl l) hij' (mem_filter.1 hi.1).2 (mem_filter.1 hj.1).2,
      ← line_eq (hgl l') hij' (mem_filter.1 hi.2).2 (mem_filter.1 hj.2).2]
  · intro l v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      obtain ⟨Q, hQ, hq⟩ := hF j _ (hgl l)
      rw [← hc l Q hQ]
      exact Finset.sum_congr rfl fun i hi => by rw [← hq (e i) (hin i) (mem_filter.1 hi).2]
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
    | smul a x _ hx =>
      have : ∑ i ∈ s l, c l i * (a • x) i = a * ∑ i ∈ s l, c l i * x i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
      rw [this, hx, mul_zero]
  · intro i
    refine (hk (e i) (hin i)).trans ?_
    rw [← Finset.card_map g]
    refine Finset.card_le_card fun L hL => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hL
    rw [← hg] at h1
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.1 h1
    exact Finset.mem_map_of_mem g (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, h2⟩⟩)
theorem core (δ : ℝ) (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ S : Finset ℝ², 1 ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    ∃ T : Finset ℝ², T ⊆ S ∧ η * (S.card : ℝ) ≤ T.card ∧
      (∀ p ∈ T, η * (T.card : ℝ) ≤ ((Ls T).filter (p ∈ ·)).card) := by
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun S hS hd => ?_⟩
  set η := min (δ / 2) 1
  have h0 : 0 < η := lt_min (by linarith) one_pos
  have h1 : η ≤ δ / 2 := min_le_left _ _
  have h2 : η ≤ 1 := min_le_right _ _
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = (S.card : ℝ) := ⟨_, rfl⟩
  rw [← hnd] at hd ⊢
  have hn : 1 ≤ n := by rw [hnd]; exact_mod_cast hS
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image S.powerset (fun T => ((Ls T).card : ℝ) - δ / 2 * n * T.card) ⟨S, by simp⟩
  have hTS := Finset.mem_powerset.1 hT
  have hTn : (T.card : ℝ) ≤ n := by rw [hnd]; exact_mod_cast Finset.card_le_card hTS
  have hLs : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) = (Ls S).card := by
    rw [Set.ncard_eq_toFinset_card _ (lines_fin S)]; rfl
  refine ⟨T, hTS, ?_, fun p hp => ?_⟩
  · have a1 := hmax S (by simp)
    have a2 : ((Ls T).card : ℝ) ≤ (T.card : ℝ) ^ 2 := by exact_mod_cast Ls_sq T
    have a3 : 0 ≤ δ / 2 * n * T.card := by positivity
    rw [hLs] at hd
    have a4 : δ / 2 * n ^ 2 ≤ (T.card : ℝ) ^ 2 := by
      simp only [← hnd] at a1
      nlinarith
    refine abs_le_of_sq_le_sq' (a := η * n) ?_ (Nat.cast_nonneg _) |>.2
    calc (η * n) ^ 2 = η * η * n ^ 2 := by ring
      _ ≤ δ / 2 * 1 * n ^ 2 := by gcongr
      _ ≤ _ := by linarith
  · have a1 := hmax (T.erase p) (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hTS))
    have a2 : ((Ls T).card : ℝ) ≤ (Ls (T.erase p)).card + ((Ls T).filter (p ∈ ·)).card := by exact_mod_cast Ls_erase T p
    have a3 : (((T.erase p).card : ℕ) : ℝ) = T.card - 1 := by
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.2 ⟨p, hp⟩)]; simp
    simp only [a3] at a1
    have a4 : η * (T.card : ℝ) ≤ δ / 2 * n := by gcongr
    linarith
end OMA101R20H1
end

-- Erdos101HeightInformation
section
namespace Erdos101.HeightInformation
noncomputable section
open EuclideanGeometry MvPolynomial NormalizationAssembly QuadraticCoordinates QuadraticFibers
open scoped Classical BigOperators
def heights (P : Finset ℝ²) : Submodule ℝ (P → ℝ) where
  carrier := {v | ∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∃ q : Quad,
    ∀ p : P, (p : ℝ²) ∈ L → v p = ev p q}
  zero_mem' := fun _ _ => ⟨0, fun _ _ => (map_zero _).symm⟩
  add_mem' := by
    intro f g hf hg L hL
    obtain ⟨q,hq⟩ := hf L hL
    obtain ⟨r,hr⟩ := hg L hL
    exact ⟨q+r, fun p hp => by simp [hq p hp, hr p hp]⟩
  smul_mem' := by
    intro s f hf L hL
    obtain ⟨q,hq⟩ := hf L hL
    exact ⟨s • q, fun p hp => by simp [hq p hp]⟩
theorem degree_le_card {d : ℝ} {P : Finset ℝ²} (hP : P.Nonempty) (deg : MinDegree d P) :
    d ≤ P.card := by
  obtain ⟨p,hp⟩ := hP
  obtain ⟨A,hA,inc⟩ := deg p hp
  have sub : A ⊆ P.image (fun z => line[ℝ,p,z]) := by
    intro L hL
    obtain ⟨hpL,hl⟩ := inc L hL
    obtain ⟨a,ha,b,hb,hab,he⟩ := hl.1
    have al : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
    have bl : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
    by_cases e : p = a
    · exact Finset.mem_image.mpr ⟨b,hb,OMA101R20H1.line_eq hl (e ▸ hab) hpL bl⟩
    · exact Finset.mem_image.mpr ⟨a,ha,OMA101R20H1.line_eq hl e hpL al⟩
  exact hA.trans (by exact_mod_cast (Finset.card_le_card sub).trans Finset.card_image_le)
theorem from_degree {P B : Finset ℝ²} (sub : B ⊆ P) {d : ℝ} (hd : 0 < d)
    (deg : MinDegree d P) :
    ∃ I : Finset ℝ², B ⊆ I ∧ I ⊆ P ∧
      (I.card : ℝ) ≤ B.card + 3 * (P.card : ℝ) / d ∧ Determines I P := by
  have rank (m : ℕ) (F : Fin m → ℝ² → ℝ)
      (hF : ∀ j, ∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∃ Q : Poly,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ P, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q)
      (hm : 3 * (P.card : ℝ) / d < m) :
      ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ P, ∑ j, a j * F j p = 0 := by
    by_contra bad
    let k := ⌈d⌉₊
    have hk (p : ℝ²) (hp : p ∈ P) : k ≤ ((OMA101R20H1.Ls P).filter (p ∈ ·)).card := by
      obtain ⟨A,hA,inc⟩ := deg p hp
      exact (Nat.ceil_le.mpr hA).trans (Finset.card_le_card fun L hL =>
        Finset.mem_filter.mpr ⟨OMA101R20H1.mem_Ls.mpr (inc L hL).2, (inc L hL).1⟩)
    have bound := OMA101R20H1.rank_geom P k hk m F hF (fun a ha =>
      Classical.byContradiction fun hn => bad ⟨a,hn,ha⟩)
    have realBound : (m : ℝ) * ((k : ℝ)+3) ≤ 3 * (P.card : ℝ) := by exact_mod_cast bound
    have lower : d ≤ (k : ℝ) := Nat.le_ceil d
    have strict := (div_lt_iff₀ hd).mp hm
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (sub_nonneg.mpr lower)]
  have lines (v : heights P) (L : AffineSubspace ℝ ℝ²)
      (hL : L ∈ linesWithPointsFor 4 (P : Set ℝ²)) :
      ∃ Q : Poly, Q.totalDegree ≤ 2 ∧ ∀ p : P, p.val ∈ L →
        v.val p = MvPolynomial.eval (fun i => p.val i) Q := by
    obtain ⟨q,hq⟩ := v.property L hL
    exact ⟨q.val, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,hq⟩
  obtain ⟨I,hB,hP,card,det⟩ := informationSet_of_plane_rank sub (heights P) lines rank
  refine ⟨I,hB,hP,card,?_⟩
  intro f g hf hg eq p hp
  have lift (u : ℝ² → ℝ) (hu : Local P u) : (fun z : P => u z) ∈ heights P := by
    intro L hL
    obtain ⟨q,hq⟩ := hu L hL
    exact ⟨q,fun z hz => hq z z.property hz⟩
  exact congrFun (congrArg Subtype.val (det ⟨_,lift f hf⟩ ⟨_,lift g hg⟩
    (fun z hz => eq z hz))) ⟨p,hp⟩
end
end Erdos101.HeightInformation
end

-- Erdos101RelativePolynomialProjection
section
noncomputable section
namespace Erdos101RelativeProjection
open EuclideanGeometry Polynomial Filter
open scoped Classical Polynomial
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
private def cross {R : Type*} [CommRing R] (a b c : Fin 2 → R) : R :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
private theorem zero_of_line {a b c : ℝ²} (h : c ∈ line[ℝ,a,b]) : cross a b c = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp [cross, AffineMap.lineMap_apply_module]
  ring
private theorem line_of_zero {a b c : ℝ²} (ne : a ≠ b) (h : cross a b c = 0) :
    c ∈ line[ℝ,a,b] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  dsimp [cross] at h
  by_cases h₀ : b 0 - a 0 = 0
  · have h₁ : b 1 - a 1 ≠ 0 := by
      intro h₁
      apply ne
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp h₀).symm
      · exact (sub_eq_zero.mp h₁).symm
    have hc : c 0 - a 0 = 0 := by
      rw [h₀, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₁
    refine ⟨(c 1 - a 1)/(b 1 - a 1), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    ext i
    fin_cases i
    · change _ * (b 0 - a 0) + a 0 = _
      rw [h₀, mul_zero, zero_add]
      exact (sub_eq_zero.mp hc).symm
    · change _ / _ * (b 1 - a 1) + a 1 = c 1
      rw [div_mul_cancel₀ _ h₁, sub_add_cancel]
  · refine ⟨(c 0 - a 0)/(b 0 - a 0), ?_⟩
    rw [AffineMap.lineMap_apply_module']
    ext i
    fin_cases i
    · change _ / _ * (b 0 - a 0) + a 0 = c 0
      rw [div_mul_cancel₀ _ h₀, sub_add_cancel]
    · change _ / _ * (b 1 - a 1) + a 1 = c 1
      field_simp [h₀]
      linear_combination -h
theorem eventually_eval_ne_zero {p : ℝ[X]} {t₀ : ℝ} (h : p.eval t₀ ≠ 0) :
    ∀ᶠ t : ℝ in cofinite, p.eval t ≠ 0 :=
  (Polynomial.finite_setOfPred_isRoot (p := p) (fun e => h (by simp [e]))).compl_mem_cofinite
private def pathCoord (L : W →ₗ[ℝ] ℝ²) (p : W × ℝ²) (i : Fin 2) : ℝ[X] :=
  X * C ((L p.1) i) + C (p.2 i)
@[simp] private theorem pathCoord_eval (L : W →ₗ[ℝ] ℝ²) (x : W × ℝ²)
    (i : Fin 2) (t : ℝ) :
    (pathCoord L x i).eval t = (relativeMap (t • L) x) i := by
  simp [pathCoord, relativeMap_apply]
  ring
private theorem cross_eval (L : W →ₗ[ℝ] ℝ²) (a b c : W × ℝ²) (t : ℝ) :
    (cross (pathCoord L a) (pathCoord L b) (pathCoord L c)).eval t =
      cross (relativeMap (t • L) a) (relativeMap (t • L) b) (relativeMap (t • L) c) := by
  simp [cross]
theorem cofinite_along (S : Finset (W × ℝ²)) (L : W →ₗ[ℝ] ℝ²)
    (inj : (S : Set (W × ℝ²)).InjOn (relativeMap L))
    (lines : ReflectsLines S (relativeMap L)) :
    ∀ᶠ t : ℝ in cofinite, (S : Set (W × ℝ²)).InjOn (relativeMap (t • L)) ∧
      ReflectsLines S (relativeMap (t • L)) := by
  have pi : ∀ᶠ t : ℝ in cofinite, ∀ p q : S, (p : W × ℝ²) ≠ q →
      relativeMap (t • L) p ≠ relativeMap (t • L) q := by
    apply eventually_all.mpr
    intro p
    apply eventually_all.mpr
    intro q
    by_cases same : (p : W × ℝ²) = q
    · exact Eventually.of_forall fun _ h => False.elim (h same)
    have distinct := fun he => same (inj p.2 q.2 he)
    obtain ⟨i, neq⟩ : ∃ i : Fin 2, (relativeMap L p) i ≠ (relativeMap L q) i := by
      by_contra! h
      exact distinct (by ext i; exact h i)
    have one : ((pathCoord L p i) - (pathCoord L q i)).eval 1 ≠ 0 := by
      simpa using sub_ne_zero.mpr neq
    filter_upwards [eventually_eval_ne_zero one] with t ht _
    intro he
    exact ht (by simp [he])
  have li : ∀ᶠ t : ℝ in cofinite, ∀ x y z : S, (x : W × ℝ²) ≠ y →
      relativeMap (t • L) z ∈ line[ℝ,relativeMap (t • L) x,relativeMap (t • L) y] →
      (z : W × ℝ²) ∈ line[ℝ,(x : W × ℝ²),(y : W × ℝ²)] := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    apply eventually_all.mpr
    intro z
    by_cases same : (x : W × ℝ²) = y
    · exact Eventually.of_forall fun _ h => False.elim (h same)
    by_cases old : (z : W × ℝ²) ∈ line[ℝ,(x : W × ℝ²),(y : W × ℝ²)]
    · exact Eventually.of_forall fun _ _ _ => old
    have ne : relativeMap L x ≠ relativeMap L y := fun he => same (inj x.2 y.2 he)
    have one : (cross (pathCoord L x) (pathCoord L y) (pathCoord L z)).eval 1 ≠ 0 := by
      rw [cross_eval, one_smul]
      exact fun he => old (lines _ x.2 _ y.2 _ z.2 same (line_of_zero ne he))
    filter_upwards [eventually_eval_ne_zero one] with t ht _ hit
    exact False.elim (ht (by rw [cross_eval]; exact zero_of_line hit))
  filter_upwards [pi, li] with t h₁ h₂
  refine ⟨fun x hx y hy he => by
    by_contra h
    exact h₁ ⟨x,hx⟩ ⟨y,hy⟩ h he, ?_⟩
  exact fun x hx y hy z hz => h₂ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
end Erdos101RelativeProjection
end
end

-- Erdos101SplitFrame
section
noncomputable section
namespace Erdos101.SplitFrame
open EuclideanGeometry Erdos101.DivisionRatios Erdos101.DensifyFiniteSums
open Erdos101RelativeProjection Filter
open scoped Classical Pointwise
variable {ι : Type*}
private def tag (i : ι) : ι → ℝ := fun k => if k = i then 1 else 0
private def code (e : ι × ι) : ι → ℝ := tag e.1 - tag e.2
private def alpha : Finset ℝ := {-1,0,1}
private theorem code_mem (e : ι × ι) (k : ι) : code e k ∈ alpha := by
  simp only [code, Pi.sub_apply, tag, alpha]
  split_ifs <;> norm_num
private theorem code_pos (i j k : ι) : code (i,j) k = 1 ↔ k = i ∧ i ≠ j := by
  simp only [code, Pi.sub_apply, tag]
  split_ifs <;> simp_all
  norm_num
private theorem code_zero (i j : ι) : code (i,j) = 0 ↔ i = j := by
  constructor
  · intro he
    by_contra hn
    have v := (code_pos i j i).2 ⟨rfl,hn⟩
    rw [he] at v
    norm_num at v
  · rintro rfl
    simp [code]
private theorem code_unique {e f : ι × ι} (hn : code e ≠ 0) (eq : code e = code f) :
    e = f := by
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := f
  have diff := fun he => hn ((code_zero i j).2 he)
  have v := (code_pos i j i).2 ⟨rfl,diff⟩
  rw [eq] at v
  obtain ⟨rfl,_⟩ := (code_pos k l i).1 v
  have eqtag : tag j = tag l := sub_right_inj.mp eq
  have xy : j = l := by
    by_contra h
    have h' := congrFun eqtag j
    simp [tag,h] at h'
  rw [xy]
private theorem alphabet_cap : NoFiveCollinear {x : ι → ℝ | ∀ i, x i ∈ alpha} := by
  intro X sub fin size col
  have count : 1 < fin.toFinset.card := by rw [← Set.ncard_eq_toFinset_card X fin, size]; decide
  obtain ⟨p,q,hp,hq,hpq⟩ := Finset.one_lt_card_iff.mp count
  obtain ⟨i, ne⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hpq (funext h)
  have pX := fin.mem_toFinset.mp hp
  have qX := fin.mem_toFinset.mp hq
  have inj : X.InjOn (fun x : ι → ℝ => x i) := by
    intro x hx y hy he
    obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (col.mem_affineSpan_of_mem_of_ne pX qX hx hpq)
    obtain ⟨u,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
      (col.mem_affineSpan_of_mem_of_ne pX qX hy hpq)
    simp [AffineMap.lineMap_apply_module] at he
    have hprod : (t-u)*(q i-p i)=0 := by linear_combination he
    rw [sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr ne.symm))]
  have incl : (fun x : ι → ℝ => x i) '' X ⊆ (alpha : Set ℝ) := by
    rintro _ ⟨x,hx,rfl⟩
    exact sub hx i
  have le := Set.ncard_le_ncard incl alpha.finite_toSet
  rw [inj.ncard_image, size] at le
  norm_num [alpha] at le
private def original (a b : ι → ℝ²) (e : ι × ι) : (ι → ℝ) × ℝ² :=
  (code e, a e.1 + b e.2)
variable [Fintype ι]
private def cloud (a b : ι → ℝ²) := Finset.univ.image (original a b)
omit [Fintype ι] in
private theorem original_injective (a b : ι → ℝ²)
    (diag : Function.Injective (fun i => a i + b i)) : Function.Injective (original a b) := by
  intro e f eq
  have first : code e = code f := congrArg Prod.fst eq
  by_cases hn : code e = 0
  · obtain ⟨i,j⟩ := e
    obtain ⟨k,l⟩ := f
    obtain rfl := (code_zero i j).1 hn
    obtain rfl := (code_zero k l).1 (first.symm.trans hn)
    have h : i = k := diag (congrArg Prod.snd eq)
    rw [h]
  · exact code_unique hn first
private theorem cloud_cap (a b : ι → ℝ²) (diagcap : NonCollinearFor 5 (Set.range fun i => a i+b i)) :
    NoFiveCollinear (cloud a b : Set ((ι → ℝ) × ℝ²)) := by
  let S := (↑(cloud a b) : Set ((ι → ℝ) × ℝ²))
  refine cap_of_image_and_fibers S {v : ι → ℝ | ∀ i, v i ∈ alpha}
    (LinearMap.fst ℝ (ι → ℝ) ℝ²) ?_ alphabet_cap ?_
  · rintro p hp k
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    exact code_mem e k
  · intro v
    by_cases h : v = 0
    · subst v
      refine cap_from_injection {p ∈ S | p.1 = 0} (Set.range fun i => a i + b i)
        (LinearMap.snd ℝ (ι → ℝ) ℝ²) 0 ?_ ?_ diagcap
      · rintro x ⟨_,hx⟩ y ⟨_,hy⟩ eq
        exact Prod.ext (hx.trans hy.symm) (add_right_cancel eq)
      · rintro p ⟨hp,hz⟩
        obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hp
        obtain rfl := (code_zero i j).1 hz
        exact ⟨i, by simp [original]⟩
    · intro X sub fin size _
      have small : X.Subsingleton := by
        intro x hx y hy
        obtain ⟨hxc,hxv⟩ := sub hx
        obtain ⟨hyc,hyv⟩ := sub hy
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hxc
        obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hyc
        have ef := code_unique (e := e) (f := f) (fun e₀ => h (hxv.symm.trans e₀))
          (hxv.trans hyv.symm)
        rw [ef]
      have bound := (Set.ncard_le_one fin).mpr small
      omega
theorem split_family (a b : ι → ℝ²) (diag : Function.Injective (fun i => a i + b i))
    (diagcap : NonCollinearFor 5 (Set.range fun i => a i + b i)) :
    ∃ h : ι → ℝ², ∀ᶠ t : ℝ in cofinite,
      let p := fun e : ι × ι => (a e.1 + t • h e.1) + (b e.2 - t • h e.2)
      Function.Injective p ∧ NonCollinearFor 5 (Set.range p) := by
  obtain ⟨L,inj,lines⟩ := finite_projection (cloud a b)
  refine ⟨fun i => L (tag i), ?_⟩
  filter_upwards [cofinite_along _ L inj lines] with t ht
  let p := fun e : ι × ι => (a e.1 + t • L (tag e.1)) + (b e.2 - t • L (tag e.2))
  have agrees (e : ι × ι) : p e = relativeMap (t • L) (original a b e) := by
    simp [p, original, code, smul_sub]
    abel
  have mem (e : ι × ι) : original a b e ∈ cloud a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨fun x y hj => original_injective a b diag
    (ht.1 (mem x) (mem y) ((agrees x).symm.trans (hj.trans (agrees y)))), ?_⟩
  apply NonCollinearFor.subset _ (cap_of_reflectsLines _ _ ht.1 ht.2 (cloud_cap a b diagcap))
  rintro x ⟨e, rfl⟩
  exact Finset.mem_image.mpr ⟨original a b e, mem e, (agrees e).symm⟩
end Erdos101.SplitFrame
end
end

-- Erdos101SplitTensorFrame
section
noncomputable section
namespace Erdos101.SplitTensorFrame
open EuclideanGeometry Erdos101.Fixed36 Erdos101.QuadraticSumDescent
open Erdos101.DensifyFiniteSums Erdos101RelativeProjection Filter Polynomial
open scoped Classical Pointwise Polynomial
def coordinates (x : ℝ²) : Plane := (x 0, x 1)
def euclid (x : Plane) : ℝ² := !₂[x.1,x.2]
@[simp] theorem coordinates_euclid (x : Plane) : coordinates (euclid x) = x := by
  cases x
  rfl
private def coordPoly (p h : ℝ²) (j : Fin 2) : ℝ[X] :=
  C (p j) + X * C (h j)
private theorem evCoord (p h : ℝ²) (j : Fin 2) (t : ℝ) :
    (coordPoly p h j).eval t = (p + t • h) j := by
  simp [coordPoly]
  ring
private theorem evWeight (x y : ℝ[X]) (j : Axis) (t : ℝ) :
    (weight x y j).eval t = weight (x.eval t) (y.eval t) j := by
  fin_cases j <;> simp [weight]
def TensorGood (a b : Index → ℝ²) : Prop :=
  (Matrix.of (fun i j => tensor (coordinates (a i)) (coordinates (b i)) j)).det ≠ 0
private theorem determinant_cofinite (a b h : Index → ℝ²) (base : TensorGood a b) :
    ∀ᶠ t : ℝ in cofinite, TensorGood (fun i => a i + t • h i) (fun i => b i - t • h i) := by
  let mat : Matrix Index Index ℝ[X] := Matrix.of fun i j =>
    weight (coordPoly (a i) (h i) 0) (coordPoly (a i) (h i) 1) j.1 *
    weight (coordPoly (b i) (-h i) 0) (coordPoly (b i) (-h i) 1) j.2
  have ev (t : ℝ) : mat.det.eval t =
      (Matrix.of (fun i j => tensor (coordinates (a i + t • h i))
         (coordinates (b i - t • h i)) j)).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change (weight (coordPoly (a i) (h i) 0) (coordPoly (a i) (h i) 1) j.1 *
      weight (coordPoly (b i) (-h i) 0) (coordPoly (b i) (-h i) 1) j.2).eval t =
      tensor (coordinates (a i + t • h i)) (coordinates (b i - t • h i)) j
    rw [Polynomial.eval_mul, evWeight, evWeight]
    simp only [evCoord, smul_neg, ← sub_eq_add_neg]
    rfl
  have h₀ : mat.det.eval 0 ≠ 0 := by simpa [ev, TensorGood] using base
  filter_upwards [eventually_eval_ne_zero h₀] with t ht
  exact fun hzero => ht ((ev t).trans hzero)
theorem perturb (a b : Index → ℝ²) (diag : Function.Injective (fun i => a i + b i))
    (diagcap : NonCollinearFor 5 (Set.range fun i => a i+b i)) (base : TensorGood a b) :
    ∃ A B : Index → ℝ², (∀ i, A i + B i = a i + b i) ∧ TensorGood A B ∧
      Function.Injective (fun e : Index × Index => A e.1 + B e.2) ∧
      NonCollinearFor 5 (Set.range fun e : Index × Index => A e.1 + B e.2) := by
  obtain ⟨h, family⟩ := Erdos101.SplitFrame.split_family a b diag diagcap
  obtain ⟨t,geometry,det⟩ := (family.and (determinant_cofinite a b h base)).exists
  exact ⟨fun i => a i + t • h i, fun i => b i - t • h i,
    fun i => by
      ext j
      change a i j + t * h i j + (b i j - t * h i j) = a i j + b i j
      ring, det, geometry⟩
theorem fixed_base : TensorGood (euclid ∘ first) (euclid ∘ second) := by
  simpa [TensorGood] using real_det_ne_zero
theorem finite_anchors {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ²)
    (inj : Function.Injective (fun e : ι × ι => a e.1 + b e.2))
    (cap : NonCollinearFor 5 (Set.range fun e : ι × ι => a e.1 + b e.2)) :
    let A := Finset.univ.image a
    let B := Finset.univ.image b
    A.Nonempty ∧ B.Nonempty ∧ A.card = Fintype.card ι ∧ B.card = Fintype.card ι ∧
    UniqueSums A B ∧ NonCollinearFor 5 (↑(A + B) : Set ℝ²) := by
  let u : ι := Classical.arbitrary ι
  have ia : Function.Injective a := by
    intro i j he
    have h : (i,u) = (j,u) := inj (congrArg (· + b u) he)
    exact (Prod.mk.inj h).1
  have ib : Function.Injective b := by
    intro i j he
    have h : (u,i) = (u,j) := inj (congrArg (a u + ·) he)
    exact (Prod.mk.inj h).2
  refine ⟨Finset.univ_nonempty.image _, Finset.univ_nonempty.image _, ?_, ?_, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ ia]
  · simp [Finset.card_image_of_injective _ ib]
  · intro x y he
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.1.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.2.2
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp y.1.2
    obtain ⟨l, _, hl⟩ := Finset.mem_image.mp y.2.2
    have eq : (i,j) = (k,l) := inj (by simpa only [← hi,← hj,← hk,← hl] using he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact Prod.ext (Subtype.ext (hi.symm.trans hk)) (Subtype.ext (hj.symm.trans hl))
  · apply NonCollinearFor.subset _ cap
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(i,j),rfl⟩
end Erdos101.SplitTensorFrame
end
end

-- Erdos101RigidityMatrix
section
namespace Erdos101.RigidityMatrix
open Matrix
open scoped BigOperators
theorem unique_fit {n m : ℕ} (E : Matrix (Fin n) (Fin 6) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (K : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin 6) (Fin n) ℝ) (d : ℝ) (hd : d ≠ 0)
    (ce : C * E = 0) (se : S * E = d • 1) (split : K * C + E * S = d • 1)
    (f : Fin n → ℝ)
    (localFit : ∀ r, ∃ u : Fin 6 → ℝ, ∀ i, C r i ≠ 0 → f i = (E *ᵥ u) i) :
    ∃! u : Fin 6 → ℝ, E *ᵥ u = f := by
  have cf : C *ᵥ f = 0 := by
    funext r
    obtain ⟨u, hu⟩ := localFit r
    calc
      (C *ᵥ f) r = (C *ᵥ (E *ᵥ u)) r := by
        change (∑ i, C r i * f i) = ∑ i, C r i * (E *ᵥ u) i
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : C r i = 0
        · simp [h]
        · rw [hu i h]
      _ = 0 := by rw [Matrix.mulVec_mulVec, ce, Matrix.zero_mulVec]; rfl
  have recover := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ f) split
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, cf, Matrix.mulVec_zero, zero_add,
    Matrix.smul_mulVec, Matrix.one_mulVec] at recover
  refine ⟨d⁻¹ • (S *ᵥ f), ?_, ?_⟩
  · change E *ᵥ (d⁻¹ • (S *ᵥ f)) = f
    rw [Matrix.mulVec_smul, recover, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · intro y ey
    have sy := congrArg (fun R : Matrix (Fin 6) (Fin 6) ℝ => R *ᵥ y) se
    simp only [← Matrix.mulVec_mulVec, ey, Matrix.smul_mulVec, Matrix.one_mulVec] at sy
    rw [sy, smul_smul, inv_mul_cancel₀ hd, one_smul]
def realMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  M.map (fun z => (z : ℝ))
theorem cast_mul {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (N : Matrix (Fin n) (Fin k) ℤ) :
    realMat (M*N) = realMat M * realMat N := by
  ext i j
  simp [realMat, Matrix.mul_apply]
theorem cast_add {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℤ) :
    realMat (M+N) = realMat M + realMat N := by ext; simp [realMat]
theorem cast_scaled_one {n : ℕ} (d : ℤ) :
    realMat (d • (1 : Matrix (Fin n) (Fin n) ℤ)) = (d : ℝ) • 1 := by
  ext i j
  change (((d • (1 : Matrix (Fin n) (Fin n) ℤ)) i j : ℤ) : ℝ) =
    ((d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j
  rw [Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem unique_fit_integer {n m : ℕ} (E : Matrix (Fin n) (Fin 6) ℤ)
    (C : Matrix (Fin m) (Fin n) ℤ) (K : Matrix (Fin n) (Fin m) ℤ)
    (S : Matrix (Fin 6) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (ce : C * E = 0) (se : S * E = d • 1) (split : K * C + E * S = d • 1)
    (f : Fin n → ℝ)
    (localFit : ∀ r, ∃ u : Fin 6 → ℝ, ∀ i, C r i ≠ 0 → f i = (realMat E *ᵥ u) i) :
    ∃! u : Fin 6 → ℝ, realMat E *ᵥ u = f := by
  apply unique_fit (realMat E) (realMat C) (realMat K) (realMat S) (d : ℝ) (by exact_mod_cast hd)
  · rw [← cast_mul, ce]; ext; simp [realMat]
  · rw [← cast_mul, se, cast_scaled_one]
  · rw [← cast_mul, ← cast_mul, ← cast_add, split, cast_scaled_one]
  · intro r
    obtain ⟨u, hu⟩ := localFit r
    exact ⟨u, fun i hi => hu i (fun h => hi (by simp [realMat,h]))⟩
end Erdos101.RigidityMatrix
end

-- Erdos101FrameCoordinateFacts
section
namespace Erdos101.FrameCoordinateFacts
open Matrix EuclideanGeometry
theorem verify2 {m n : ℕ} {P : Fin m → Fin n → Prop} (tests : ∀ i j, Decidable (P i j))
    (h : @decide (∀ i j, P i j) (@Fintype.decidableForallFintype _ _ (fun i =>
      @Fintype.decidableForallFintype _ _ (tests i) _) _) = true) : ∀ i j, P i j :=
  @of_decide_eq_true _ (@Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (tests i) _) _) h
def entries {m n : ℕ} (a : Array (Array ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => (a.getD i.val #[]).getD j.val 0
def values {R : Type*} [CommRing R] (x y : R) : Fin 6 → R :=
  ![1,x,y,x^2,x*y,y^2]
def evalInt {n : ℕ} (p : Fin n → ℤ × ℤ) : Matrix (Fin n) (Fin 6) ℤ :=
  Matrix.of fun i => values (p i).1 (p i).2
def detZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def onLine {n : ℕ} (p : Fin n → ℤ × ℤ) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k => detZ (p i) (p j) (p k) = 0
def point (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]
theorem point_inj : Function.Injective point := by
  intro a b h
  have h₀ := congrArg (fun v : ℝ² => v 0) h
  have h₁ := congrArg (fun v : ℝ² => v 1) h
  change (a.1 : ℝ) = b.1 at h₀
  change (a.2 : ℝ) = b.2 at h₁
  apply Prod.ext
  · exact_mod_cast h₀
  · exact_mod_cast h₁
end Erdos101.FrameCoordinateFacts
end

-- Erdos101FrameData24
section
namespace Erdos101.FixedGeometry.N24
open Matrix Erdos101.RigidityMatrix Erdos101.FrameCoordinateFacts
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def data : Array (ℤ × ℤ) := #[(0,0),(0,1),(0,3),(0,4),(1,0),(1,2),(1,4),(1,5),(2,0),(2,1),(2,4),(2,5),(3,1),(3,2),(3,3),(3,4),(4,1),(4,2),(4,3),(4,5),(5,0),(5,2),(5,3),(5,5)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def mark (i : Fin 24) : ℤ × ℤ := data.getD i.val (0,0)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def pairData : Array (Fin 24 × Fin 24) := #[(7,11),(3,6),(2,14),(5,13),(1,9),(0,4),(8,12),(4,9),(1,5),(20,21),(16,17),(12,13),(8,9),(4,5),(0,1),(11,15),(7,10),(6,13)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def pair (r : Fin 18) : Fin 24 × Fin 24 := pairData.getD r.val (0,0)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def E := evalInt mark
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def cData : Array (Array ℤ) := #[
  #[0,0,0,0,0,0,0,1,0,0,0,-2,0,0,0,0,0,0,0,2,0,0,0,-1],
  #[0,0,0,1,0,0,-3,0,0,0,3,0,0,0,0,-1,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,-10,0,0,0,15,0,0,0,-6,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0,0,-6,0,0,0,8,0,0,0,-3,0,0],
  #[0,1,0,0,0,0,0,0,0,-6,0,0,8,0,0,0,-3,0,0,0,0,0,0,0],
  #[6,0,0,0,-15,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0,0,-3,0,0,0,0,3,0,0,0,0,-1,0],
  #[0,0,0,0,1,0,0,0,0,-3,0,0,0,3,0,0,0,0,-1,0,0,0,0,0],
  #[0,1,0,0,0,-2,0,0,0,0,0,0,0,0,0,2,0,0,0,-1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-5,5,-1],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,-8,6,-1,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1,-3,3,-1,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,3,-5,5,-3,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,3,-10,15,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,-2,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,-3,0,0,3,0,0,-1,0,0],
  #[0,0,0,0,0,0,0,1,0,0,-3,0,0,0,3,0,0,-1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0,0,-6,0,0,8,0,0,0,-3,0,0,0]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def kData : Array (Array ℤ) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-840,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[44352,24976,-51072,57456,53424,-4536,84672,-85008,-112,-44352,88816,-173376,-13104,5936,24976,49392,3136,-13272],
  #[83160,46830,-95760,107730,100170,-8505,158760,-159390,-210,-83160,166530,-325080,-24570,11025,46830,92610,5880,-24885],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[3176,1928,-3576,4088,3632,-368,5576,-6024,224,-3176,6128,-12328,-912,448,1928,3616,408,-936],
  #[88832,50936,-102432,115136,107444,-9236,170432,-171048,-532,-88832,178196,-348256,-26304,11956,50936,98752,6816,-26532],
  #[142760,81680,-164760,185080,173020,-14780,274760,-275040,-1260,-142760,286780,-559880,-42600,19180,81680,158560,10680,-42660],
  #[11724,6942,-13464,15162,14178,-1437,22164,-22626,126,-11724,23322,-46092,-3438,1617,6942,13134,1212,-3429],
  #[40608,23704,-46848,52584,49256,-4464,78048,-78552,-168,-40608,81384,-159904,-11976,5544,23704,45288,3744,-12048],
  #[81180,47070,-93720,105210,98550,-8685,156420,-157050,-630,-81180,162990,-319140,-24030,11025,47070,90270,7020,-24165],
  #[133440,77040,-154080,173040,162060,-14100,257280,-258120,-1260,-133440,268140,-524640,-39600,18060,77040,148080,11040,-39780],
  #[24912,14656,-28752,32256,30264,-3096,47952,-48288,-112,-24912,49936,-98256,-7344,3416,14656,27792,2416,-7272],
  #[60204,35232,-69624,77952,73488,-6852,116724,-117396,-504,-60204,120912,-237732,-17748,8232,35232,67164,5652,-17784],
  #[112296,65328,-129816,145488,136872,-12288,217416,-218424,-1176,-112296,225768,-442728,-33192,15288,65328,125016,10008,-33336],
  #[266880,154080,-308160,346080,324120,-28200,514560,-516240,-3360,-266880,536280,-1049280,-79200,36120,154080,296160,22080,-79560],
  #[0,0,0,0,0,-840,0,0,0,0,0,0,0,0,0,0,0,0],
  #[79328,46544,-91968,102424,97456,-9344,155168,-155952,-1008,-79328,159664,-314144,-23376,10864,46544,88528,7584,-23328],
  #[145440,84870,-168480,188370,177930,-16245,282840,-284310,-1890,-145440,292770,-574920,-42930,19845,84870,162090,13320,-43065],
  #[330560,191630,-382560,429730,402370,-35345,638360,-641790,-4410,-331400,665530,-1303880,-97770,44905,191630,367810,28680,-98685]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def sData : Array (Array ℤ) := #[
  #[840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1260,0,0,0,1680,0,0,0,-420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1120,1260,-140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[420,0,0,0,-840,0,0,0,420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[560,-420,-140,0,-420,420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[280,-420,140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def C : Matrix (Fin 18) (Fin 24) ℤ := entries cData
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def K : Matrix (Fin 24) (Fin 18) ℤ := entries kData
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def S : Matrix (Fin 6) (Fin 24) ℤ := entries sData
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem ceCheck : ∀ i j, (C * E) i j = (0 : Matrix (Fin 18) (Fin 6) ℤ) i j :=
  verify2 (fun _ _ => Int.decEq _ _) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem seCheck : ∀ i j, (S * E) i j = ((840 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)) i j :=
  verify2 (fun _ _ => Int.decEq _ _) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem splitCheck : ∀ i j, (K*C + E*S) i j = ((840 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ)) i j :=
  verify2 (fun _ _ => Int.decEq _ _) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem mark_injective : Function.Injective mark := by
  change ∀ i j, mark i = mark j → i = j
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem pair_cap : ∀ i j : Fin 24, i ≠ j → (onLine mark i j).card ≤ 4 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem fourCheck : ∀ (r : Fin 18) (i : Fin 24), (pair r).1 ≠ (pair r).2 ∧
    (onLine mark (pair r).1 (pair r).2).card = 4 ∧
    (C r i ≠ 0 → i ∈ onLine mark (pair r).1 (pair r).2) :=
  verify2 (fun _ _ => inferInstance) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem four_support (r : Fin 18) : (pair r).1 ≠ (pair r).2 ∧
    (onLine mark (pair r).1 (pair r).2).card = 4 ∧
    ∀ i, C r i ≠ 0 → i ∈ onLine mark (pair r).1 (pair r).2 :=
  ⟨(fourCheck r 0).1, (fourCheck r 0).2.1, fun i => (fourCheck r i).2.2⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem unique_interpolation (f : Fin 24 → ℝ)
    (localFit : ∀ i j : Fin 24, i ≠ j → (onLine mark i j).card = 4 →
      ∃ u : Fin 6 → ℝ, ∀ k ∈ onLine mark i j, f k = (realMat E *ᵥ u) k) :
    ∃! u : Fin 6 → ℝ, realMat E *ᵥ u = f := by
  apply unique_fit_integer E C K S 840 (by decide) (Matrix.ext ceCheck)
    (Matrix.ext seCheck) (Matrix.ext splitCheck)
  intro r
  obtain ⟨ne, size, support⟩ := four_support r
  obtain ⟨u, hu⟩ := localFit _ _ ne size
  exact ⟨u, fun k hk => hu k (support k hk)⟩
end Erdos101.FixedGeometry.N24
end

-- Erdos101FrameData36
section
namespace Erdos101.FixedGeometry.N36
open Matrix Erdos101.RigidityMatrix Erdos101.FrameCoordinateFacts
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def data : Array (ℤ × ℤ) := #[(0,0),(0,1),(0,3),(0,4),(1,0),(1,2),(1,4),(1,5),(2,0),(2,1),(2,4),(2,5),(3,1),(3,2),(3,3),(3,4),(4,1),(4,2),(4,3),(4,5),(5,0),(5,2),(5,3),(5,5),(-11,-6),(-10,-5),(-10,-2),(-5,-5),(-16,-13),(12,-9),(13,-1),(15,-3),(11,-3),(-1,-7),(-3,-9),(-8,-16)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def mark (i : Fin 36) : ℤ × ℤ := data.getD i.val (0,0)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def pairData : Array (Fin 36 × Fin 36) := #[(7,11),(3,6),(2,14),(5,13),(1,9),(0,4),(4,12),(0,9),(2,10),(8,12),(4,9),(0,14),(1,5),(2,6),(20,21),(16,17),(12,13),(8,9),(4,5),(0,1),(11,15),(7,10),(6,13),(2,5),(7,15),(6,14),(5,12),(12,18),(9,14),(0,5)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def pair (r : Fin 30) : Fin 36 × Fin 36 := pairData.getD r.val (0,0)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def E := evalInt mark
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def cData : Array (Array ℤ) := #[
  #[0,0,0,0,0,0,0,1,0,0,0,-2,0,0,0,0,0,0,0,2,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,1,0,0,-3,0,0,0,3,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,1,0,0,0,0,0,0,0,0,0,0,0,-10,0,0,0,15,0,0,0,-6,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,1,0,0,0,0,0,0,0,-6,0,0,0,8,0,0,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,0,0,0,0,-6,0,0,8,0,0,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[6,0,0,0,-15,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,28,0,0,0,0,0,0,0,-48,0,0,0,0,0,0,0,0,21,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
  #[21,0,0,0,0,0,0,0,0,-35,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],
  #[0,0,21,0,0,0,0,0,0,0,-35,0,0,0,0,0,0,0,0,15,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,1,0,0,0,-3,0,0,0,0,3,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,1,0,0,0,0,-3,0,0,0,3,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[16,0,0,0,0,0,0,0,0,0,0,0,0,0,-25,0,0,0,0,0,0,0,0,12,0,0,0,-3,0,0,0,0,0,0,0,0],
  #[0,1,0,0,0,-2,0,0,0,0,0,0,0,0,0,2,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,153,0,0,0,-288,0,0,0,0,136,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-5,5,-1,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,-8,6,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1,-3,3,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,3,-5,5,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,3,-10,15,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1,-2,2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,-3,0,0,3,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,1,0,0,-3,0,0,0,3,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,1,0,0,0,0,0,0,-6,0,0,8,0,0,0,-3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,55,0,0,-120,0,0,0,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,-24,0,0,0,0,0,0,15,0,0,0,0,0,0,0,-1,0,0,0,0,0],
  #[0,0,0,0,0,0,15,0,0,0,0,0,0,0,-35,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
  #[0,0,0,0,0,6,0,0,0,0,0,0,-15,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,15,0,0,0,0,0,-24,0,0,0,0,10,0,0,0,0,0,0,0,0,0,-1,0,0],
  #[0,0,0,0,0,0,0,0,0,21,0,0,0,0,-35,0,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
  #[45,0,0,0,0,-80,0,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def kData : Array (Array ℤ) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-840,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[44352,24976,-51072,57456,53424,-4536,0,0,0,84672,-85008,0,-112,0,-44352,88816,-173376,-13104,5936,24976,49392,3136,-13272,0,0,0,0,0,0,0],
  #[83160,46830,-95760,107730,100170,-8505,0,0,0,158760,-159390,0,-210,0,-83160,166530,-325080,-24570,11025,46830,92610,5880,-24885,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[3176,1928,-3576,4088,3632,-368,0,0,0,5576,-6024,0,224,0,-3176,6128,-12328,-912,448,1928,3616,408,-936,0,0,0,0,0,0,0],
  #[88832,50936,-102432,115136,107444,-9236,0,0,0,170432,-171048,0,-532,0,-88832,178196,-348256,-26304,11956,50936,98752,6816,-26532,0,0,0,0,0,0,0],
  #[142760,81680,-164760,185080,173020,-14780,0,0,0,274760,-275040,0,-1260,0,-142760,286780,-559880,-42600,19180,81680,158560,10680,-42660,0,0,0,0,0,0,0],
  #[11724,6942,-13464,15162,14178,-1437,0,0,0,22164,-22626,0,126,0,-11724,23322,-46092,-3438,1617,6942,13134,1212,-3429,0,0,0,0,0,0,0],
  #[40608,23704,-46848,52584,49256,-4464,0,0,0,78048,-78552,0,-168,0,-40608,81384,-159904,-11976,5544,23704,45288,3744,-12048,0,0,0,0,0,0,0],
  #[81180,47070,-93720,105210,98550,-8685,0,0,0,156420,-157050,0,-630,0,-81180,162990,-319140,-24030,11025,47070,90270,7020,-24165,0,0,0,0,0,0,0],
  #[133440,77040,-154080,173040,162060,-14100,0,0,0,257280,-258120,0,-1260,0,-133440,268140,-524640,-39600,18060,77040,148080,11040,-39780,0,0,0,0,0,0,0],
  #[24912,14656,-28752,32256,30264,-3096,0,0,0,47952,-48288,0,-112,0,-24912,49936,-98256,-7344,3416,14656,27792,2416,-7272,0,0,0,0,0,0,0],
  #[60204,35232,-69624,77952,73488,-6852,0,0,0,116724,-117396,0,-504,0,-60204,120912,-237732,-17748,8232,35232,67164,5652,-17784,0,0,0,0,0,0,0],
  #[112296,65328,-129816,145488,136872,-12288,0,0,0,217416,-218424,0,-1176,0,-112296,225768,-442728,-33192,15288,65328,125016,10008,-33336,0,0,0,0,0,0,0],
  #[266880,154080,-308160,346080,324120,-28200,0,0,0,514560,-516240,0,-3360,0,-266880,536280,-1049280,-79200,36120,154080,296160,22080,-79560,0,0,0,0,0,0,0],
  #[0,0,0,0,0,-840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[79328,46544,-91968,102424,97456,-9344,0,0,0,155168,-155952,0,-1008,0,-79328,159664,-314144,-23376,10864,46544,88528,7584,-23328,0,0,0,0,0,0,0],
  #[145440,84870,-168480,188370,177930,-16245,0,0,0,282840,-284310,0,-1890,0,-145440,292770,-574920,-42930,19845,84870,162090,13320,-43065,0,0,0,0,0,0,0],
  #[330560,191630,-382560,429730,402370,-35345,0,0,0,638360,-641790,0,-4410,0,-331400,665530,-1303880,-97770,44905,191630,367810,28680,-98685,0,0,0,0,0,0,0],
  #[1103136,644208,-1285056,1423128,1366032,-127248,-840,0,0,2194656,-2188944,0,-27216,0,-1103136,2233488,-4384608,-325872,150528,644208,1228656,101088,-325296,0,0,0,0,0,0,0],
  #[791900,461000,-919200,1026200,975200,-89900,0,-840,0,1555700,-1550100,0,-15400,0,-791900,1599200,-3134500,-234300,107800,461000,880900,70500,-234000,0,0,0,0,0,0,0],
  #[894080,528440,-1037280,1161440,1101260,-99740,0,0,-840,1753280,-1756920,0,-31780,0,-894080,1807340,-3550240,-267360,123340,528440,986080,92640,-264780,0,0,0,0,0,0,0],
  #[645740,374270,-749240,842170,788230,-69005,0,0,0,1249940,-1258410,-280,-12390,0,-649100,1303870,-2556020,-190830,87745,374270,718990,56220,-193365,0,0,0,0,0,0,0],
  #[6641984,3915392,-7698624,8623552,8144608,-703712,0,0,0,12981824,-12923136,0,-139104,-840,-6641984,13423072,-26211392,-2019648,898912,3915392,7339264,549312,-1979424,0,0,0,0,0,0,0],
  #[209616,127248,-236016,269808,239712,-24288,0,0,0,368016,-397584,0,14784,0,-209616,404448,-813648,-60192,29568,127248,238656,26928,-61776,-840,0,0,0,0,0,0],
  #[-189360,-107610,213120,-250110,-218790,9675,0,0,0,-344520,336330,0,-210,0,189360,-378510,716760,60750,-25515,-107610,-196470,-6360,59895,0,-840,0,0,0,0,0],
  #[-510132,-295386,582792,-669606,-601314,39711,0,0,0,-946092,946638,0,-798,0,510132,-1019466,1972236,153594,-68691,-295386,-559482,-39396,156807,0,0,-840,0,0,0,0],
  #[-175860,-104130,201960,-227430,-212670,13155,0,0,0,-332460,339390,0,-1890,0,175860,-349830,691380,51570,-24255,-104130,-197010,-18180,51435,0,0,0,-840,0,0,0],
  #[786356,452558,-911976,1033018,951442,-80093,0,0,0,1498076,-1515114,0,-13986,0,-794756,1586698,-3104708,-232662,106393,452558,874726,64788,-238221,0,0,0,0,-840,0,0],
  #[1228596,704238,-1417296,1594698,1488822,-126753,0,0,0,2360796,-2373354,0,-23646,0,-1228596,2468238,-4828188,-366102,165333,704238,1358886,94068,-367281,0,0,0,0,0,-840,0],
  #[3197952,1833696,-3687552,4144896,3867984,-332496,0,0,0,6135552,-6157728,0,-19152,0,-3197952,6415056,-12537216,-946944,430416,1833696,3555072,245376,-955152,0,0,0,0,0,0,-840]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def sData : Array (Array ℤ) := #[
  #[840,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1260,0,0,0,1680,0,0,0,-420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[-1120,1260,-140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[420,0,0,0,-840,0,0,0,420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[560,-420,-140,0,-420,420,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[280,-420,140,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def C : Matrix (Fin 30) (Fin 36) ℤ := entries cData
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def K : Matrix (Fin 36) (Fin 30) ℤ := entries kData
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private def S : Matrix (Fin 6) (Fin 36) ℤ := entries sData
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem ceCheck : ∀ i j, (C * E) i j = (0 : Matrix (Fin 30) (Fin 6) ℤ) i j :=
  verify2 (fun _ _ => Int.decEq _ _) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem seCheck : ∀ i j, (S * E) i j = ((840 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)) i j :=
  verify2 (fun _ _ => Int.decEq _ _) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem splitCheck : ∀ i j, (K*C + E*S) i j = ((840 : ℤ) • (1 : Matrix (Fin 36) (Fin 36) ℤ)) i j :=
  verify2 (fun _ _ => Int.decEq _ _) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem mark_injective : Function.Injective mark := by
  change ∀ i j, mark i = mark j → i = j
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem pair_cap : ∀ i j : Fin 36, i ≠ j → (onLine mark i j).card ≤ 4 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem fourCheck : ∀ (r : Fin 30) (i : Fin 36), (pair r).1 ≠ (pair r).2 ∧
    (onLine mark (pair r).1 (pair r).2).card = 4 ∧
    (C r i ≠ 0 → i ∈ onLine mark (pair r).1 (pair r).2) :=
  verify2 (fun _ _ => inferInstance) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem four_support (r : Fin 30) : (pair r).1 ≠ (pair r).2 ∧
    (onLine mark (pair r).1 (pair r).2).card = 4 ∧
    ∀ i, C r i ≠ 0 → i ∈ onLine mark (pair r).1 (pair r).2 :=
  ⟨(fourCheck r 0).1, (fourCheck r 0).2.1, fun i => (fourCheck r i).2.2⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem unique_interpolation (f : Fin 36 → ℝ)
    (localFit : ∀ i j : Fin 36, i ≠ j → (onLine mark i j).card = 4 →
      ∃ u : Fin 6 → ℝ, ∀ k ∈ onLine mark i j, f k = (realMat E *ᵥ u) k) :
    ∃! u : Fin 6 → ℝ, realMat E *ᵥ u = f := by
  apply unique_fit_integer E C K S 840 (by decide) (Matrix.ext ceCheck)
    (Matrix.ext seCheck) (Matrix.ext splitCheck)
  intro r
  obtain ⟨ne, size, support⟩ := four_support r
  obtain ⟨u, hu⟩ := localFit _ _ ne size
  exact ⟨u, fun k hk => hu k (support k hk)⟩
end Erdos101.FixedGeometry.N36
end

-- Erdos101IntegerFrameGeometry
section
namespace Erdos101.FrameCoordinateFacts
open Matrix EuclideanGeometry
open scoped BigOperators
private theorem lineMap_coordinates (a b c : ℤ × ℤ) (t : ℝ) :
    AffineMap.lineMap (point a) (point b) t = point c ↔
    t * ((b.1 : ℝ) - a.1) + a.1 = c.1 ∧ t * ((b.2 : ℝ) - a.2) + a.2 = c.2 := by
  rw [AffineMap.lineMap_apply]
  constructor
  · intro h
    exact ⟨congrArg (fun v : ℝ² => v 0) h, congrArg (fun v : ℝ² => v 1) h⟩
  · rintro ⟨h₀,h₁⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
theorem detZ_iff (a b c : ℤ × ℤ) (hn : a ≠ b) :
    detZ a b c = 0 ↔ point c ∈ line[ℝ, point a, point b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  let x : ℝ := (b.1 : ℝ) - a.1
  let y : ℝ := (b.2 : ℝ) - a.2
  let u : ℝ := (c.1 : ℝ) - a.1
  let v : ℝ := (c.2 : ℝ) - a.2
  have hdet : detZ a b c = 0 ↔ x * v - y * u = 0 := by
    dsimp [x,y,u,v,detZ]
    exact_mod_cast Iff.rfl
  rw [hdet]
  constructor
  · intro cross
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        apply hn
        apply Prod.ext
        · have hh := (sub_eq_zero.mp hx).symm
          exact_mod_cast hh
        · have hh := (sub_eq_zero.mp hy).symm
          exact_mod_cast hh
      have hu : u = 0 := by
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at cross
        exact (mul_eq_zero.mp cross).resolve_left hy
      refine ⟨v/y, (lineMap_coordinates _ _ _ _).2 ⟨?_, ?_⟩⟩
      · change v / y * x + _ = _
        rw [hx, mul_zero, zero_add]
        exact (sub_eq_zero.mp hu).symm
      · change v / y * y + _ = _
        rw [div_mul_cancel₀ _ hy]
        dsimp [v]; ring
    · refine ⟨u/x, (lineMap_coordinates _ _ _ _).2 ⟨?_, ?_⟩⟩
      · change u / x * x + _ = _
        rw [div_mul_cancel₀ _ hx]
        dsimp [u]; ring
      · have e : u / x * y = v := by
          field_simp [hx]
          linarith
        change u / x * y + _ = _
        rw [e]; dsimp [v]; ring
  · rintro ⟨t,ht⟩
    obtain ⟨h₀,h₁⟩ := (lineMap_coordinates _ _ _ _).1 ht
    have e₀ : t*x=u := by dsimp [x,u]; linarith
    have e₁ : t*y=v := by dsimp [y,v]; linarith
    rw [← e₀, ← e₁]; ring
def cloud {n : ℕ} (p : Fin n → ℤ × ℤ) : Set ℝ² := Set.range (point ∘ p)
theorem cloud_ncard {n : ℕ} (p : Fin n → ℤ × ℤ) (hp : Function.Injective p) :
    (cloud p).ncard = n := by
  rw [cloud, Set.ncard_range_of_injective (point_inj.comp hp)]
  simp
theorem mem_onLine {n : ℕ} {p : Fin n → ℤ × ℤ} (hp : Function.Injective p)
    {i j : Fin n} (ne : i ≠ j) (k : Fin n) :
    k ∈ onLine p i j ↔ point (p k) ∈ line[ℝ, point (p i), point (p j)] := by
  simpa [onLine] using detZ_iff (p i) (p j) (p k) (hp.ne ne)
theorem pair_intersection {n : ℕ} (p : Fin n → ℤ × ℤ) (hp : Function.Injective p)
    {i j : Fin n} (ne : i ≠ j) :
    ((line[ℝ, point (p i), point (p j)] : Set ℝ²) ∩ cloud p).ncard =
      (onLine p i j).card := by
  have eqSet : (line[ℝ, point (p i), point (p j)] : Set ℝ²) ∩ cloud p =
      (point ∘ p) '' (↑(onLine p i j) : Set (Fin n)) := by
    ext q
    constructor
    · rintro ⟨hs, k, rfl⟩
      exact ⟨k, (mem_onLine hp ne k).2 hs, rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨(mem_onLine hp ne k).1 hk, ⟨k,rfl⟩⟩
  rw [eqSet, Set.ncard_image_of_injective _ (point_inj.comp hp)]
  exact Set.ncard_coe_finset _
theorem real_four {n : ℕ} {p : Fin n → ℤ × ℤ} (hp : Function.Injective p)
    {i j : Fin n} (ne : i ≠ j) (h : (onLine p i j).card = 4) :
    line[ℝ, point (p i), point (p j)] ∈ linesWithPointsFor 4 (cloud p) := by
  exact ⟨⟨point (p i), ⟨i,rfl⟩, point (p j), ⟨j,rfl⟩, (point_inj.comp hp).ne ne, rfl⟩,
    (pair_intersection p hp ne).trans h⟩
theorem real_cap {n : ℕ} {p : Fin n → ℤ × ℤ} (hp : Function.Injective p)
    (cap : ∀ i j : Fin n, i ≠ j → (onLine p i j).card ≤ 4) :
    NonCollinearFor 5 (cloud p) := by
  intro A sub finite card coll
  obtain ⟨a,b,ha,hb,ne⟩ := (Set.one_lt_ncard_iff finite).1 (by omega)
  obtain ⟨i, rfl⟩ := sub ha
  obtain ⟨j, rfl⟩ := sub hb
  have hij : i ≠ j := fun e => ne (congrArg (point ∘ p) e)
  have incl : A ⊆ (line[ℝ, point (p i), point (p j)] : Set ℝ²) ∩ cloud p := by
    intro q hq
    exact ⟨coll.mem_affineSpan_of_mem_of_ne ha hb hq ne, sub hq⟩
  have fm : (cloud p).Finite := Set.finite_range _
  have h := Set.ncard_le_ncard incl (fm.inter_of_right _)
  rw [pair_intersection p hp hij, card] at h
  exact (by omega : ¬ 5 ≤ 4) (h.trans (cap i j hij))
end Erdos101.FrameCoordinateFacts
end

-- Erdos101FramePolynomialBridge
section
namespace Erdos101.FrameCoordinateFacts
open Matrix EuclideanGeometry Erdos101.RigidityMatrix Erdos101.QuadraticCoordinates
open scoped BigOperators
def GlobalExact (P : Set ℝ²) : Prop :=
  ∀ f : ℝ² → ℝ, (∀ L ∈ linesWithPointsFor 4 P, ∃ Q : MvPolynomial (Fin 2) ℝ,
    Q.totalDegree ≤ 2 ∧ ∀ p ∈ P, p ∈ L → f p = MvPolynomial.eval (fun i => p i) Q) →
    ∃! Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ 2 ∧ ∀ p ∈ P, f p = MvPolynomial.eval (fun i => p i) Q
theorem eval_coordinate {n : ℕ} (p : Fin n → ℤ × ℤ) (u : Fin 6 → ℝ) (i : Fin n) :
    (realMat (evalInt p) *ᵥ u) i = ev (point (p i)) (encode u) := by
  rw [ev_encode]
  change (∑ k, ((values (p i).1 (p i).2 k : ℤ) : ℝ) * u k) = _
  simp only [Fin.sum_univ_succ, values, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero, Int.cast_mul, Int.cast_pow, Int.cast_one, one_mul]
  change _ = u 0 + u 1 * ((p i).1 : ℝ) + u 2 * ((p i).2 : ℝ) +
    u 3 * ((p i).1 : ℝ)^2 + u 4 * ((p i).1 : ℝ) * ((p i).2 : ℝ) + u 5 * ((p i).2 : ℝ)^2
  change u 0 + (_ * u 1 + (_ * u 2 + (_ * u 3 + (_ * u 4 + _ * u 5)))) = _
  ring
theorem exact_of_certificate {n : ℕ} (p : Fin n → ℤ × ℤ) (hp : Function.Injective p)
    (cert : ∀ f : Fin n → ℝ,
      (∀ i j : Fin n, i ≠ j → (onLine p i j).card = 4 →
        ∃ u : Fin 6 → ℝ, ∀ k ∈ onLine p i j, f k = (realMat (evalInt p) *ᵥ u) k) →
      ∃! u : Fin 6 → ℝ, realMat (evalInt p) *ᵥ u = f) : GlobalExact (cloud p) := by
  intro f hf
  obtain ⟨c, fit, uniq⟩ := cert (fun i => f (point (p i))) (by
    intro i j ne sz
    obtain ⟨Q,hdeg,hQ⟩ := hf _ (real_four hp ne sz)
    let q : Quad := ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdeg⟩
    obtain ⟨u, hu⟩ := encode_surjective q
    refine ⟨u, ?_⟩
    intro k hk
    rw [eval_coordinate, hu]
    exact hQ _ ⟨k,rfl⟩ ((mem_onLine hp ne k).1 hk))
  refine ⟨(encode c).val,
    ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).mp (encode c).property, ?_⟩, ?_⟩
  · rintro _ ⟨i,rfl⟩
    change f (point (p i)) = ev (point (p i)) (encode c)
    rw [← eval_coordinate, fit]
  · rintro Q ⟨hdeg, hQ⟩
    let q : Quad := ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdeg⟩
    obtain ⟨u, hu⟩ := encode_surjective q
    have ufit : realMat (evalInt p) *ᵥ u = fun i => f (point (p i)) := by
      funext i
      rw [eval_coordinate, hu]
      exact (hQ _ ⟨i,rfl⟩).symm
    have e : q = encode c := hu.symm.trans (congrArg encode (uniq u ufit))
    exact congrArg Subtype.val e
end Erdos101.FrameCoordinateFacts
end

-- Erdos101FixedFrameGeometry
section
namespace Erdos101.FixedGeometry
open FrameCoordinateFacts Erdos101.QuadraticCoordinates EuclideanGeometry
abbrev patch : Set ℝ² := cloud N24.mark
abbrev frame : Set ℝ² := cloud N36.mark
theorem patch_card : patch.ncard = 24 := cloud_ncard _ N24.mark_injective
theorem frame_card : frame.ncard = 36 := cloud_ncard _ N36.mark_injective
theorem patch_cap : NonCollinearFor 5 patch := real_cap N24.mark_injective N24.pair_cap
theorem frame_cap : NonCollinearFor 5 frame := real_cap N36.mark_injective N36.pair_cap
theorem patch_rigid : GlobalExact patch :=
  exact_of_certificate _ N24.mark_injective N24.unique_interpolation
theorem frame_rigid : GlobalExact frame :=
  exact_of_certificate _ N36.mark_injective N36.unique_interpolation
private def number (i : Fixed36.Index) : Fin 36 :=
  ⟨Fixed36.position i, by unfold Fixed36.position; have := i.1.isLt; have := i.2.isLt; omega⟩
theorem frame_label (i : Fixed36.Index) : N36.mark (number i) = Fixed36.frameZ i := by
  have h : ∀ j : Fixed36.Index, N36.mark (number j) = Fixed36.frameZ j := by decide +kernel
  exact h i
def sumPoint (i : Fixed36.Index) : ℝ² :=
  pt (Fixed36.first i + Fixed36.second i).1 (Fixed36.first i + Fixed36.second i).2
theorem sumPoint_eq (i : Fixed36.Index) : sumPoint i = point (N36.mark (number i)) := by
  have e : Fixed36.first i + Fixed36.second i = Fixed36.realPoint (Fixed36.frameZ i) := by
    ext <;> simp [Fixed36.first, Fixed36.second, Fixed36.realPoint, Fixed36.secondZ,
      Prod.fst_sub, Prod.snd_sub]
  rw [sumPoint, e, frame_label]
  rfl
theorem frame_eq_sum_range : frame = Set.range sumPoint := by
  have allIndex : ∀ k : Fin 36, ∃ j : Fixed36.Index, number j = k := by decide +kernel
  ext p
  constructor
  · rintro ⟨k,rfl⟩
    obtain ⟨i,rfl⟩ := allIndex k
    exact ⟨i,sumPoint_eq i⟩
  · rintro ⟨i,rfl⟩
    exact ⟨number i,(sumPoint_eq i).symm⟩
theorem sum_frame_geometry :
    (Set.range sumPoint).ncard = 36 ∧ NonCollinearFor 5 (Set.range sumPoint) ∧
      GlobalExact (Set.range sumPoint) := by
  rw [← frame_eq_sum_range]
  exact ⟨frame_card,frame_cap,frame_rigid⟩
end Erdos101.FixedGeometry
end

-- Erdos101DensifiedFrame36
section
noncomputable section
namespace Erdos101.DensifiedFrame36
open EuclideanGeometry Erdos101.Fixed36 Erdos101.QuadraticSumDescent
open Erdos101.FixedGeometry Erdos101.SplitTensorFrame Erdos101.DensifyFiniteSums
open Erdos101.NormalizationAssembly
open scoped Classical Pointwise
private theorem index_card : Fintype.card Index = 36 := by decide +kernel
private theorem sum_eq (i : Index) : euclid (first i) + euclid (second i) = sumPoint i := by
  ext j
  fin_cases j <;> rfl
private theorem sum_injective : Function.Injective sumPoint := by
  apply Set.injOn_univ.mp
  apply Set.injOn_of_ncard_image_eq
  · rw [Set.image_univ, sum_frame_geometry.1, Set.ncard_univ, Nat.card_eq_fintype_card, index_card]
  · exact Set.finite_univ
theorem split36 :
    ∃ a b : Index → ℝ², (∀ i, a i + b i = sumPoint i) ∧ TensorGood a b ∧
      Function.Injective (fun e : Index × Index => a e.1 + b e.2) ∧
      NonCollinearFor 5 (Set.range fun e : Index × Index => a e.1 + b e.2) := by
  have eq : (fun i => (euclid ∘ first) i + (euclid ∘ second) i) = sumPoint := funext sum_eq
  obtain ⟨a,b,diag,tensor,inj,cap⟩ := perturb (euclid ∘ first) (euclid ∘ second)
    (eq ▸ sum_injective) (eq ▸ sum_frame_geometry.2.1) fixed_base
  exact ⟨a,b,fun i => (diag i).trans (sum_eq i),tensor,inj,cap⟩
theorem densify_fixed36 (G : Finset ℝ²) (g₀ : ℝ²) (hg : g₀ ∈ G)
    (d : ℝ) (degree : MinDegree d G) (capG : NonCollinearFor 5 (G : Set ℝ²)) :
    ∃ a b : Index → ℝ², ∃ DA DB : Finset ℝ²,
      (∀ i, a i + b i = sumPoint i) ∧ TensorGood a b ∧
      (∀ i, a i ∈ DA ∧ b i ∈ DB) ∧
      Nonempty (CoreCopies (Finset.univ.image a) G DA g₀) ∧
      Nonempty (CoreCopies (Finset.univ.image b) G DB g₀) ∧
      DA.card = 36 * G.card ∧ DB.card = 36 * G.card ∧
      UniqueSums DA DB ∧ NonCollinearFor 5 (↑(DA + DB) : Set ℝ²) ∧
      MinDegree d DA ∧ MinDegree d DB := by
  obtain ⟨a,b,diagonal,tensor,inj,cap⟩ := split36
  obtain ⟨an,bn,asize,bsize,unique,cap₀⟩ := finite_anchors a b inj cap
  obtain ⟨DA,DB,CA,CB,subA,subB,sizeA,sizeB,good,fullcap,dA,dB⟩ :=
    two_stages _ _ G g₀ hg an bn d degree unique cap₀ capG
  exact ⟨a,b,DA,DB,diagonal,tensor,fun i => ⟨subA (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
    subB (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,CA,CB,
    by simpa only [asize,index_card] using sizeA,
    by simpa only [bsize,index_card] using sizeB,good,fullcap,dA,dB⟩
end Erdos101.DensifiedFrame36
end
end

-- Erdos101DensifiedFrameBridge
section
noncomputable section
namespace Erdos101.DensifiedFrame36
open EuclideanGeometry Fixed36 QuadraticCoordinates SplitTensorFrame
open scoped Classical
theorem frame_of_tensor {a b : Index → ℝ²} (h : TensorGood a b) :
    QuadraticFibers.SplitFrame a b := by
  intro w u hw hu agree x y
  have sep (g : ℝ² → ℝ² → ℝ) (hg : QuadraticFibers.Separate g) :
      QuadraticSumDescent.Separate (fun s t => g (pt s.1 s.2) (pt t.1 t.2)) :=
    ⟨fun t => (coordinate_iff _).mp (hg.1 (pt t.1 t.2)),
     fun s => (coordinate_iff _).mp (hg.2 (pt s.1 s.2))⟩
  have eq := unisolvent_of_det (coordinates ∘ a) (coordinates ∘ b) h _ _
    (sep w hw) (sep u hu) (by simpa [coordinates] using agree)
  simpa using congrFun (congrFun eq (x 0, x 1)) (y 0, y 1)
theorem rigid_of_exact {S : Finset ℝ²} (h : FrameCoordinateFacts.GlobalExact (S : Set ℝ²)) :
    QuadraticFibers.Rigid S := by
  intro f hf
  obtain ⟨Q,⟨hdeg,agree⟩,_⟩ := h f (by
    intro l hl
    obtain ⟨q,hq⟩ := hf l hl
    exact ⟨q.val, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,
      fun p hp hlp => hq p hp hlp⟩)
  exact ⟨⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdeg⟩, agree⟩
theorem rigid_diagonal {a b : Index → ℝ²} (hs : ∀ i, a i + b i = FixedGeometry.sumPoint i) :
    QuadraticFibers.Rigid (Finset.univ.image fun i => a i + b i) := by
  apply rigid_of_exact
  simpa only [funext hs, Finset.coe_image, Finset.coe_univ, Set.image_univ] using
    FixedGeometry.sum_frame_geometry.2.2
end Erdos101.DensifiedFrame36
end
end

-- Erdos101NormalizationFromExtension
section
noncomputable section
namespace Erdos101.NormalizationFromExtension
open EuclideanGeometry MvPolynomial QuadraticCoordinates QuadraticFibers NormalizationAssembly
open DensifyFiniteSums DensifiedFrame36 Fixed36
open scoped Classical Pointwise
def RelativeExtension : Prop :=
  ∀ G B I : Finset ℝ², B.Nonempty → I.Nonempty → I ⊆ G → Determines I G →
    UniqueSums G B → NonCollinearFor 5 ((G+B : Finset ℝ²) : Set ℝ²) →
    ∃ U : Finset ℝ², U.card ≤ 33 * I.card ∧
      UniqueSums (G ∪ U) B ∧ NonCollinearFor 5 (((G ∪ U) + B : Finset ℝ²) : Set ℝ²) ∧
      Rigid (G ∪ U)
private theorem info_size {P I B : Finset ℝ²} {η n : ℝ} (hn : 0 < n)
    (hη : 0 < η) (hη₁ : η ≤ 1) (sizeP : (P.card : ℝ) = 36*n)
    (sizeB : B.card ≤ 36) (hI : (I.card : ℝ) ≤ B.card + 3*(P.card : ℝ)/(η*n)) :
    η * I.card ≤ 144 := by
  have sB : (B.card : ℝ) ≤ 36 := by exact_mod_cast sizeB
  have r : η * (3 * (P.card : ℝ)/(η*n)) = 108 := by
    rw [sizeP]
    field_simp
    ring
  calc
    _ ≤ η * (B.card + 3*(P.card : ℝ)/(η*n)) := mul_le_mul_of_nonneg_left hI hη.le
    _ = η * B.card + 108 := by rw [mul_add,r]
    _ ≤ 1 * 36 + 108 := add_le_add (mul_le_mul hη₁ sB (by positivity) (by norm_num)) (le_refl _)
    _ = 144 := by norm_num
private theorem union_size {G I U : Finset ℝ²} {n : ℝ} (sG : (G.card : ℝ) = 36*n)
    (sub : I ⊆ G) (sU : U.card ≤ 33*I.card) : ((G∪U).card : ℝ) ≤ 1224*n := by
  have h : (G∪U).card ≤ G.card + 33 * G.card := (Finset.card_union_le ..).trans
    (Nat.add_le_add_left (sU.trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))) _)
  have hr : ((G∪U).card : ℝ) ≤ G.card + 33 * (G.card : ℝ) := by exact_mod_cast h
  rw [sG] at hr
  linarith
private theorem aux_size {I U : Finset ℝ²} {η : ℝ} (hη : 0 ≤ η)
    (sI : η * I.card ≤ 144) (sU : U.card ≤ 33*I.card) : η * U.card ≤ 4752 := by
  have sb : (U.card : ℝ) ≤ 33*(I.card : ℝ) := by exact_mod_cast sU
  linarith [mul_le_mul_of_nonneg_left sb hη]
private theorem cost {GA GB UA UB IA IB : Finset ℝ²} {η n : ℝ}
    (hη : 0 ≤ η) (hn : 0 ≤ n)
    (hA : ((GA ∪ UA).card : ℝ) ≤ 1224 * n) (hB : ((GB ∪ UB).card : ℝ) ≤ 1224 * n)
    (hGA : (GA.card : ℝ) = 36 * n) (hGB : (GB.card : ℝ) = 36 * n)
    (hIA : η * IA.card ≤ 144) (hIB : η * IB.card ≤ 144)
    (hUA : η * UA.card ≤ 4752) (hUB : η * UB.card ≤ 4752) :
    η * (crossSum GA GB UA UB IA IB).card ≤ 694656 * n := by
  have size : ((crossSum GA GB UA UB IA IB).card : ℝ) ≤
      (GA ∪ UA).card * (IB.card : ℝ) + IA.card * ((GB ∪ UB).card : ℝ) +
      GA.card * (UB.card : ℝ) + UA.card * (GB.card : ℝ) := by
    exact_mod_cast crossSum_card GA GB UA UB IA IB
  calc
    _ ≤ η * _ := mul_le_mul_of_nonneg_left size hη
    _ = (GA ∪ UA).card * (η * IB.card) + (GB ∪ UB).card * (η * IA.card) +
        GA.card * (η * UB.card) + GB.card * (η * UA.card) := by ring
    _ ≤ (1224 * n) * 144 + (1224 * n) * 144 + (36 * n) * 4752 + (36 * n) * 4752 := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul hA hIB (by positivity) (by positivity))
        (mul_le_mul hB hIA (by positivity) (by positivity)))
        (mul_le_mul hGA.le hUB (by positivity) (by positivity)))
        (mul_le_mul hGB.le hUA (by positivity) (by positivity))
    _ = 694656 * n := by ring
private theorem exact_of_unique {S : Finset ℝ²}
    (rigid : ∀ f, Local S f → ∃! q : Quad, ∀ p ∈ S, f p = ev p q) :
    ∀ f : ℝ² → ℝ,
      (∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²), ∃ Q : Poly, Q.totalDegree ≤ 2 ∧
        ∀ p ∈ S, p ∈ L → f p = MvPolynomial.eval (fun i => p i) Q) →
      ∃! Q : Poly, Q.totalDegree ≤ 2 ∧ ∀ p ∈ S, f p = MvPolynomial.eval (fun i => p i) Q := by
  intro f hf
  obtain ⟨q,eq,uniq⟩ := rigid f (by
    intro L hL
    obtain ⟨Q,h,fit⟩ := hf L hL
    exact ⟨⟨Q,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr h⟩,fit⟩)
  refine ⟨q.val, ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,eq⟩, ?_⟩
  rintro R ⟨hR,fit⟩
  exact congrArg Subtype.val (uniq ⟨R,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hR⟩ fit)
theorem normalization_of_relativeExtension (extend : RelativeExtension) :
    OMA.R_Erdos101_erdos_101_R20_H2_R2.H1 := by
  refine ⟨694656,by norm_num,?_⟩
  intro η hη D T hT capT degT _rank
  have nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g,hg⟩ := nonempty
  have hn : 0 < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hd := mul_pos hη hn
  have hd' := HeightInformation.degree_le_card (show T.Nonempty from ⟨g,hg⟩) degT
  have ηone : η ≤ 1 := (mul_le_mul_iff_of_pos_right hn).mp (by simpa only [one_mul] using hd')
  obtain ⟨a,b,GA,GB,diag,tensor,anchors,_ca,_cb,szA,szB,uniq,cap,dA,dB⟩ :=
    densify_fixed36 T g hg _ degT capT
  let A₀ := Finset.univ.image a
  let B₀ := Finset.univ.image b
  have ins (f : Index → ℝ²) (i : Index) : f i ∈ Finset.univ.image f :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have non (f : Index → ℝ²) : (Finset.univ.image f).Nonempty :=
    ⟨_,ins f (Classical.arbitrary Index)⟩
  have bound (f : Index → ℝ²) : (Finset.univ.image f).card ≤ 36 :=
    Finset.card_image_le.trans (by decide +kernel)
  have a₀ : A₀ ⊆ GA := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (anchors i).1
  have b₀ : B₀ ⊆ GB := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (anchors i).2
  obtain ⟨IA,inA,subA,nA,detA⟩ := HeightInformation.from_degree a₀ hd dA
  obtain ⟨IB,inB,subB,nB,detB⟩ := HeightInformation.from_degree b₀ hd dB
  obtain ⟨UA,sUA,uniqA,capA,rigA⟩ := extend GA GB IA ((non b).mono b₀)
    ((non a).mono inA) subA detA uniq cap
  have gnA : (GA ∪ UA).Nonempty := ((non a).mono a₀).mono Finset.subset_union_left
  obtain ⟨UB,sUB,_uniqB,revCap,rigB⟩ := extend GB (GA ∪ UA) IB gnA ((non b).mono inB)
    subB detB (uniqueSums_swap uniqA) (by simpa only [add_comm GB] using capA)
  have fullCap : NonCollinearFor 5 (((GA ∪ UA)+(GB ∪ UB) : Finset ℝ²) : Set ℝ²) := by
    simpa only [add_comm (GA ∪ UA)] using revCap
  obtain ⟨capFinal,degFinal⟩ := crossSum_minDegree subA subB fullCap dA dB
  have rA : (GA.card : ℝ) = 36 * (T.card : ℝ) := by exact_mod_cast szA
  have rB : (GB.card : ℝ) = 36 * (T.card : ℝ) := by exact_mod_cast szB
  have iA := info_size hn hη ηone rA (bound a) nA
  have iB := info_size hn hη ηone rB (bound b) nB
  have low : (GA ∪ UA).card ≤ (crossSum GA GB UA UB IA IB).card :=
    crossSum_card_ge_left ((non b).mono inB)
  refine ⟨_,(show T.card ≤ GA.card by omega).trans ((Finset.card_le_card Finset.subset_union_left).trans low),
    cost hη.le hn.le (union_size rA subA sUA) (union_size rB subB sUB) rA rB iA iB
      (aux_size hη.le iA sUA) (aux_size hη.le iB sUB),capFinal,degFinal,?_⟩
  exact exact_of_unique (rigid_cross (frame_of_tensor tensor) (fun i => inA (ins a i))
    (fun i => inB (ins b i)) subA subB detA detB rigA rigB (rigid_diagonal diag) capFinal)
end Erdos101.NormalizationFromExtension
end
end

-- Erdos101PatchPorts
section
namespace Erdos101.FixedGeometry.Ports
open FrameCoordinateFacts Erdos101.RigidityMatrix EuclideanGeometry Matrix
open scoped BigOperators
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
abbrev H3 := ℤ × ℤ × ℤ
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def dot (l p : H3) : ℤ := l.1*p.1 + l.2.1*p.2.1 + l.2.2*p.2.2
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def cross (a b : H3) : H3 :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def det3 (a b c : H3) : ℤ := dot a (cross b c)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def affineZ (p : ℤ × ℤ) : H3 := (p.1,p.2,1)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def port : Fin 15 → H3 := ![(1,-2,-1),(1,-2,0),(1,-2,6),(1,-1,0),(1,-1,3),
  (1,1,-3),(1,2,-11),(1,2,-9),(1,2,-5),(2,-1,-5),(2,-1,-3),(2,-1,0),
  (2,1,-10),(2,1,-9),(2,1,-4)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def pair : Fin 15 → Fin 24 × Fin 24 := ![(4,12),(0,9),(2,10),(0,14),(2,6),
  (2,5),(7,15),(6,14),(5,12),(12,18),(9,14),(0,5),(15,17),(11,14),(3,5)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def portMarks (i : Fin 15) := Finset.univ.filter fun k => dot (port i) (affineZ (N24.mark k)) = 0
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def outgoing : Fin 6 → Fin 15 := ![0,1,3,4,5,6]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def incoming : Fin 6 → Fin 15 := ![2,7,8,9,10,12]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def incomingT : Fin 6 → Fin 15 := ![7,8,2,9,10,12]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def reserved : Fin 3 → Fin 15 := ![11,13,14]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem port_data : ∀ s : Fin 15, (pair s).1 ≠ (pair s).2 ∧ (portMarks s).card = 3 ∧
    portMarks s = onLine N24.mark (pair s).1 (pair s).2 ∧
    (N24.mark (pair s).1).1 ≠ (N24.mark (pair s).2).1 ∧ (port s).2.1 ≠ 0 := by decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem port_mark_sets_injective : Function.Injective portMarks := by
  change ∀ i j, portMarks i = portMarks j → i = j
  exact verify2 (fun _ _ => inferInstance) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem all_triple_ports : ∀ i j : Fin 24, i ≠ j → (onLine N24.mark i j).card = 3 →
    ∃ s : Fin 15, portMarks s = onLine N24.mark i j := by
  exact verify2 (fun _ _ => inferInstance) rfl
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
noncomputable def portLine (s : Fin 15) :=
  line[ℝ, point (N24.mark (pair s).1), point (N24.mark (pair s).2)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem port_rich (s : Fin 15) : portLine s ∈ linesWithPointsFor 3 (cloud N24.mark) := by
  obtain ⟨hne,hcard,heq,_,_⟩ := port_data s
  exact ⟨⟨_, ⟨(pair s).1,rfl⟩, _, ⟨(pair s).2,rfl⟩, (point_inj.comp N24.mark_injective).ne hne, rfl⟩,
    (pair_intersection _ N24.mark_injective hne).trans (heq ▸ hcard)⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem mem_port (s : Fin 15) (k : Fin 24) :
    k ∈ portMarks s ↔ point (N24.mark k) ∈ portLine s := by
  rw [(port_data s).2.2.1]
  exact mem_onLine N24.mark_injective (port_data s).1 k
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem portLine_injective : Function.Injective portLine := by
  intro i j e
  apply port_mark_sets_injective
  ext k
  rw [mem_port, mem_port, e]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def independentTriples {n : ℕ} (a : Fin n → H3) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → det3 (a i) (a j) (a k) ≠ 0
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem rail_determinants :
    independentTriples (port ∘ outgoing) ∧ independentTriples (port ∘ incoming) ∧
    independentTriples (port ∘ incomingT) ∧ independentTriples (port ∘ reserved) := by
  unfold independentTriples
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def moved (l : H3) : H3 := (l.1+l.2.1+2*l.2.2, l.2.1+l.2.2, l.1+2*l.2.2)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def translated (l : H3) : H3 := (l.1,l.2.1,l.2.2-l.1-2*l.2.1)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def projectiveJoint : Fin 6 → H3 :=
  ![(11,12,-13),(34,17,-37),(9,9,-10),(26,-19,-15),(16,-19,-1),(27,-41,-5)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def translationJoint : Fin 6 → H3 :=
  ![(30,13,4),(10,5,2),(9,9,1),(8,11,1),(2,1,1),(17,8,3)]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def intersectionCertificate (js left right : Fin 6 → H3) : Prop :=
  ∀ i, (js i).2.2 ≠ 0 ∧ (cross (left i) (right i)).2.2 ≠ 0 ∧
    dot (left i) (js i) = 0 ∧ dot (right i) (js i) = 0
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem intersection_checks :
    intersectionCertificate projectiveJoint (port ∘ outgoing) (moved ∘ port ∘ incoming) ∧
    intersectionCertificate translationJoint (port ∘ outgoing) (translated ∘ port ∘ incomingT) ∧
    independentTriples translationJoint := by
  unfold intersectionCertificate independentTriples
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def homEvaluation (points : Fin 6 → H3) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i =>
    let q := points i
    ![q.1^2,q.2.1^2,q.2.2^2,q.1*q.2.1,q.1*q.2.2,q.2.1*q.2.2]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def laplace : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n+1, A => ∑ j : Fin (n+1), (-1 : ℤ)^(j : ℕ) * A 0 j *
      laplace n (A.submatrix Fin.succ j.succAbove)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem laplace_spec (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : laplace n A = A.det := by
  induction n with
  | zero => exact Matrix.det_fin_zero.symm
  | succ n ih =>
    rw [Matrix.det_succ_row_zero, laplace]
    exact Finset.sum_congr rfl (fun j _ => by rw [ih])
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem projective_joint_det : (homEvaluation projectiveJoint).det = 80219250360 := by
  rw [← laplace_spec]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem translation_joint_det : (homEvaluation translationJoint).det = 1319532 := by
  rw [← laplace_spec]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem joint_weight_injective (points : Fin 6 → H3) (h : (homEvaluation points).det ≠ 0) :
    Function.Injective (realMat (homEvaluation points)).mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  change ((homEvaluation points).map (fun x : ℤ => (x : ℝ))).det ≠ 0
  rw [← Int.cast_det]
  exact_mod_cast h
end Erdos101.FixedGeometry.Ports
end

-- Erdos101PatchJointGeometry
section
namespace Erdos101.FixedGeometry.Ports
open FrameCoordinateFacts Erdos101.QuadraticCoordinates Erdos101.RigidityMatrix Matrix EuclideanGeometry
open scoped BigOperators
def equation (l : H3) (v : ℝ²) : ℝ := l.1 * v 0 + l.2.1 * v 1 + l.2.2
theorem port_equation (i : Fin 15) (v : ℝ²) : v ∈ portLine i ↔ equation (port i) v = 0 := by
  let l := port i
  let a := N24.mark (pair i).1
  let b := N24.mark (pair i).2
  have evals : ∀ j : Fin 15, dot (port j) (affineZ (N24.mark (pair j).1)) = 0 ∧
      dot (port j) (affineZ (N24.mark (pair j).2)) = 0 := by decide +kernel
  have ha : (l.1 : ℝ)*a.1+(l.2.1 : ℝ)*a.2+l.2.2=0 := by
    exact_mod_cast (by simpa [dot,affineZ,l,a] using (evals i).1 :
        l.1*a.1+l.2.1*a.2+l.2.2=0)
  have hb : (l.1 : ℝ)*b.1+(l.2.1 : ℝ)*b.2+l.2.2=0 := by
    exact_mod_cast (by simpa [dot,affineZ,l,b] using (evals i).2 :
        l.1*b.1+l.2.1*b.2+l.2.2=0)
  have hx : ((b.1 : ℝ)-a.1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (port_data i).2.2.2.1.symm)
  have hy : (l.2.1 : ℝ) ≠ 0 := by exact_mod_cast (port_data i).2.2.2.2
  have along (t : ℝ) : equation l (AffineMap.lineMap (point a) (point b) t) = 0 := by
    rw [AffineMap.lineMap_apply]
    change (l.1 : ℝ) * (t*((b.1 : ℝ)-a.1)+a.1) +
      (l.2.1 : ℝ) * (t*((b.2 : ℝ)-a.2)+a.2) + l.2.2 = 0
    linear_combination (1-t)*ha + t*hb
  change v ∈ line[ℝ, point a, point b] ↔ equation l v = 0
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    exact along t
  · intro hv
    let t := (v 0-a.1)/((b.1 : ℝ)-a.1)
    let w := AffineMap.lineMap (point a) (point b) t
    have h₀ : w 0 = v 0 := by
      dsimp [w]
      rw [AffineMap.lineMap_apply]
      change ((v 0-a.1)/((b.1 : ℝ)-a.1))*((b.1 : ℝ)-a.1)+a.1 = v 0
      rw [div_mul_cancel₀ _ hx]; ring
    have hw : equation l w = 0 := along t
    dsimp only [equation] at hv hw
    rw [h₀] at hw
    have h₁ : (l.2.1 : ℝ)*(w 1-v 1) = 0 := by linarith
    have h₁' := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hy)
    refine ⟨t, ?_⟩
    ext j
    fin_cases j
    · exact h₀
    · exact h₁'
noncomputable def normalized (z : H3) : ℝ² :=
  pt ((z.1 : ℝ)/z.2.2) ((z.2.1 : ℝ)/z.2.2)
theorem normalized_on {l z : H3} (hz : z.2.2 ≠ 0) (h : dot l z = 0) :
    equation l (normalized z) = 0 := by
  have hz' : (z.2.2 : ℝ) ≠ 0 := by exact_mod_cast hz
  have h' : (l.1 : ℝ)*z.1+(l.2.1 : ℝ)*z.2.1+(l.2.2 : ℝ)*z.2.2=0 := by
    exact_mod_cast h
  simp only [equation, normalized, pt_zero, pt_one]
  field_simp [hz']
  linarith
theorem translated_equation (l : H3) (x : ℝ²) :
    equation l (x-pt 1 2) = equation (translated l) x := by
  change (l.1 : ℝ)*(x 0-1)+(l.2.1 : ℝ)*(x 1-2)+l.2.2 =
    (l.1 : ℝ)*x 0+(l.2.1 : ℝ)*x 1+((l.2.2-l.1-2*l.2.1 : ℤ) : ℝ)
  push_cast
  ring
theorem translation_incidence (i : Fin 6) :
    normalized (translationJoint i) ∈ portLine (outgoing i) ∧
    normalized (translationJoint i) - pt 1 2 ∈ portLine (incomingT i) := by
  obtain ⟨hz,_,ha,hb⟩ := intersection_checks.2.1 i
  rw [port_equation, port_equation, translated_equation]
  exact ⟨normalized_on hz ha, normalized_on hz hb⟩
theorem two_lines_determine {a b : H3} (ne : (cross a b).2.2 ≠ 0) {p q : ℝ²}
    (ap : equation a p = 0) (bp : equation b p = 0)
    (aq : equation a q = 0) (bq : equation b q = 0) : p = q := by
  have det : (a.1 : ℝ)*b.2.1-(b.1 : ℝ)*a.2.1 ≠ 0 := by
    exact_mod_cast (by simpa [cross,mul_comm] using ne : a.1*b.2.1-b.1*a.2.1 ≠ 0)
  dsimp only [equation] at ap bp aq bq
  have h₀ : ((a.1 : ℝ)*b.2.1-(b.1 : ℝ)*a.2.1)*(p 0-q 0)=0 := by
    linear_combination (b.2.1 : ℝ)*(ap-aq) - (a.2.1 : ℝ)*(bp-bq)
  have h₁ : ((a.1 : ℝ)*b.2.1-(b.1 : ℝ)*a.2.1)*(p 1-q 1)=0 := by
    linear_combination (a.1 : ℝ)*(bp-bq) - (b.1 : ℝ)*(ap-aq)
  ext j
  fin_cases j
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left det)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left det)
theorem translation_intersection_unique (i : Fin 6) (p : ℝ²)
    (a : p ∈ portLine (outgoing i)) (b : p-pt 1 2 ∈ portLine (incomingT i)) :
    p = normalized (translationJoint i) := by
  obtain ⟨hz, n, h₁, h₂⟩ := intersection_checks.2.1 i
  rw [port_equation] at a
  rw [port_equation, translated_equation] at b
  exact two_lines_determine n a b (normalized_on hz h₁) (normalized_on hz h₂)
def homogeneous (u : Fin 6 → ℝ) : Fin 6 → ℝ := ![u 3,u 5,u 0,u 4,u 1,u 2]
theorem homogeneous_inj : Function.Injective homogeneous := by
  intro u v e
  funext i
  fin_cases i
  · exact congrFun e 2
  · exact congrFun e 4
  · exact congrFun e 5
  · exact congrFun e 0
  · exact congrFun e 3
  · exact congrFun e 1
theorem normalized_evaluation (zs : Fin 6 → H3) (i : Fin 6) (u : Fin 6 → ℝ)
    (nz : (zs i).2.2 ≠ 0) :
    (realMat (homEvaluation zs) *ᵥ homogeneous u) i =
      ((zs i).2.2 : ℝ)^2 * ev (normalized (zs i)) (encode u) := by
  have h : ((zs i).2.2 : ℝ) ≠ 0 := by exact_mod_cast nz
  rw [ev_encode]
  simp [realMat, Matrix.mulVec, dotProduct, homEvaluation, homogeneous, Fin.sum_univ_succ,
    normalized, pt_zero, pt_one]
  field_simp [h]
  ring
theorem determines_quadratic {zs : Fin 6 → H3} (nonzero : (homEvaluation zs).det ≠ 0)
    (finite : ∀ i, (zs i).2.2 ≠ 0) {q r : Quad}
    (agree : ∀ i, ev (normalized (zs i)) q = ev (normalized (zs i)) r) : q = r := by
  obtain ⟨u,rfl⟩ := encode_surjective q
  obtain ⟨v,rfl⟩ := encode_surjective r
  apply congrArg encode
  apply homogeneous_inj
  apply joint_weight_injective zs nonzero
  funext i
  rw [normalized_evaluation _ _ _ (finite i), normalized_evaluation _ _ _ (finite i), agree i]
theorem translation_determines {q r : Quad}
    (agree : ∀ i, ev (normalized (translationJoint i)) q = ev (normalized (translationJoint i)) r) :
    q = r :=
  determines_quadratic (by rw [translation_joint_det]; decide) (fun i => (intersection_checks.2.1 i).1) agree
theorem projective_determines {q r : Quad}
    (agree : ∀ i, ev (normalized (projectiveJoint i)) q = ev (normalized (projectiveJoint i)) r) :
    q = r :=
  determines_quadratic (by rw [projective_joint_det]; decide) (fun i => (intersection_checks.1 i).1) agree
end Erdos101.FixedGeometry.Ports
end

-- Erdos101PatchPropagation
section
noncomputable section
namespace Erdos101.PatchPropagation
open EuclideanGeometry QuadraticCoordinates QuadraticFibers
open scoped Classical BigOperators
theorem quadratic_along (q : Quad) (a b : ℝ²) : ∃ A B C : ℝ, ∀ t : ℝ,
    ev (AffineMap.lineMap a b t) q = A*t^2+B*t+C := by
  obtain ⟨v,rfl⟩ := encode_surjective q
  let dx := b 0 - a 0
  let dy := b 1 - a 1
  refine ⟨v 3*dx^2+v 4*dx*dy+v 5*dy^2,
    v 1*dx+v 2*dy+2*v 3*a 0*dx+v 4*(a 0*dy+a 1*dx)+2*v 5*a 1*dy,
    ev a (encode v), ?_⟩
  intro t
  rw [ev_encode, ev_encode, AffineMap.lineMap_apply]
  change v 0 + v 1*(t*dx+a 0) + v 2*(t*dy+a 1) + v 3*(t*dx+a 0)^2 +
    v 4*(t*dx+a 0)*(t*dy+a 1) + v 5*(t*dy+a 1)^2 = _
  ring
theorem three_determine {a b c z : ℝ²} {q r : Quad}
    (ac : a ≠ c) (bc : b ≠ c) (hc : c ∈ line[ℝ,a,b]) (hz : z ∈ line[ℝ,a,b])
    (eqA : ev a q = ev a r) (eqB : ev b q = ev b r) (eqC : ev c q = ev c r) :
    ev z q = ev z r := by
  obtain ⟨v,hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc
  obtain ⟨u,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have vn : v ≠ 0 := by
    rintro rfl
    exact ac (by simpa only [AffineMap.lineMap_apply_zero] using hv)
  have vo : v ≠ 1 := by
    rintro rfl
    exact bc (by simpa only [AffineMap.lineMap_apply_one] using hv)
  obtain ⟨A,B,C,hq⟩ := quadratic_along q a b
  obtain ⟨D,E,F,hr⟩ := quadratic_along r a b
  have eq0 : ev (AffineMap.lineMap a b (0:ℝ)) q = ev (AffineMap.lineMap a b (0:ℝ)) r := by
    simpa only [AffineMap.lineMap_apply_zero] using eqA
  have eq1 : ev (AffineMap.lineMap a b (1:ℝ)) q = ev (AffineMap.lineMap a b (1:ℝ)) r := by
    simpa only [AffineMap.lineMap_apply_one] using eqB
  have zs := (hq 0).symm.trans (eq0.trans (hr 0))
  have os := (hq 1).symm.trans (eq1.trans (hr 1))
  have vs := (hq v).symm.trans ((by rw [hv]; exact eqC :
    ev (AffineMap.lineMap a b v) q = ev (AffineMap.lineMap a b v) r).trans (hr v))
  norm_num at zs os
  have leading : (A-D)*(v*(v-1))=0 := by linear_combination vs - v*os + (v-1)*zs
  have e := sub_eq_zero.mp ((mul_eq_zero.mp leading).resolve_right (mul_ne_zero vn (sub_ne_zero.mpr vo)))
  have be : B=E := by linarith
  rw [hq, hr, e, be, zs]
def Reach (S A : Finset ℝ²) (x : ℝ²) : Prop :=
  x ∈ S ∧ ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), x ∈ L ∧
    3 ≤ (A.filter (fun y => y ∈ L)).card
theorem reach_of_triple_line {S A : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {x : ℝ²}
    (sub : A ⊆ S) (cap : NonCollinearFor 5 (S : Set ℝ²)) (hL : L ∈ linesWithPointsFor 3 (A : Set ℝ²))
    (xs : x ∈ S) (fresh : x ∉ A) (on : x ∈ L) : Reach S A x := by
  have eq : (↑(A.filter (fun y => y ∈ L)) : Set ℝ²) = (L : Set ℝ²) ∩ (A : Set ℝ²) := by
    ext y
    simp [and_comm]
  have h4 : L ∈ linesWithPointsFor 4 (↑(insert x A) : Set ℝ²) := by
    obtain ⟨⟨a,ha,b,hb,ab,er⟩,h3⟩ := hL
    refine ⟨⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, ab, er⟩, ?_⟩
    rw [Finset.coe_insert, Set.inter_insert_of_mem on,
      Set.ncard_insert_of_notMem (fun h => fresh h.2) (A.finite_toSet.subset Set.inter_subset_right), h3]
  refine ⟨xs,L,NormalizationAssembly.fourLine_mono (Finset.insert_subset xs sub) cap h4, on, ?_⟩
  rw [← Set.ncard_coe_finset,eq,hL.2]
theorem interpolate_reach {S A : Finset ℝ²} {f : ℝ² → ℝ} {q : Quad} {x : ℝ²}
    (hf : Local S f) (sub : A ⊆ S) (known : ∀ p ∈ A, f p = ev p q)
    (reach : Reach S A x) : f x = ev x q := by
  obtain ⟨xs,L,hL,xL,size⟩ := reach
  obtain ⟨r,hr⟩ := hf L hL
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp size
  obtain ⟨aA,aL⟩ := Finset.mem_filter.mp ha
  obtain ⟨bA,bL⟩ := Finset.mem_filter.mp hb
  obtain ⟨cA,cL⟩ := Finset.mem_filter.mp hc
  have eqL : line[ℝ,a,b] = L := by
    obtain ⟨⟨_,_,_,_,_,rfl⟩,_⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne aL bL ab
  exact (hr x xs xL).trans <| three_determine ac bc (eqL ▸ cL) (eqL ▸ xL)
    ((hr a (sub aA) aL).symm.trans (known a aA))
    ((hr b (sub bA) bL).symm.trans (known b bA))
    ((hr c (sub cA) cL).symm.trans (known c cA))
theorem rigid_translate {P T : Finset ℝ²} (t : ℝ²) (place : T=P.image (fun p => p+t))
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (rigid : Rigid P) : Rigid T := by
  intro f hf
  have sub (p : ℝ²) (hp : p ∈ P) : p+t∈T := by rw [place]; exact Finset.mem_image_of_mem _ hp
  obtain ⟨q,hq⟩ := rigid _ (local_on_translate t sub cap hf)
  obtain ⟨r,hr⟩ := translated q (-t)
  refine ⟨r, ?_⟩
  intro x hx
  rw [place] at hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact (hq p hp).trans (by simpa using hr (p+t))
theorem chain_and_pins {n : ℕ} {S G I : Finset ℝ²} (P : Fin (n+1) → Finset ℝ²)
    (J : Fin n → Finset ℝ²) (pin : ℝ² → Finset ℝ²)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (gsub : G ⊆ S) (psub : ∀ i, P i ⊆ S)
    (rigid : ∀ i, Rigid (P i)) (info : Determines I G)
    (jreach : ∀ i, ∀ x ∈ J i, Reach S (P i.castSucc) x ∧ Reach S (P i.succ) x)
    (jdet : ∀ i, ∀ q r : Quad, (∀ x ∈ J i, ev x q = ev x r) → q=r)
    (rails : ∀ p ∈ I, ∀ x ∈ pin p, ∃ i, Reach S (P i) x)
    (completePin : ∀ p ∈ I, Reach S (pin p) p)
    (cover : ∀ x ∈ S, x ∈ G ∨ (∃ i, x ∈ P i) ∨ (∃ i, x ∈ J i) ∨ ∃ p ∈ I, x ∈ pin p) :
    Rigid S := by
  intro f hf
  choose q hq using fun i => rigid i f (local_mono (psub i) cap hf)
  have step (i : Fin n) : q i.castSucc = q i.succ := by
    apply jdet i
    intro x hx
    obtain ⟨left,right⟩ := jreach i x hx
    exact (interpolate_reach hf (psub _) (hq _) left).symm.trans
      (interpolate_reach hf (psub _) (hq _) right)
  have flat : ∀ i, q i = q 0 :=
    Fin.induction rfl (fun i ih => (step i).symm.trans ih)
  have patchVal (i) (x) (hx : x ∈ P i) : f x = ev x (q 0) := by
    rw [← flat i]; exact hq i x hx
  have jointVal (i) (x) (hx : x ∈ J i) : f x = ev x (q 0) :=
    interpolate_reach hf (psub _) (patchVal _) (jreach i x hx).1
  have pinVal (p) (hp : p ∈ I) (x) (hx : x ∈ pin p) : f x = ev x (q 0) := by
    obtain ⟨i, reach⟩ := rails p hp x hx
    exact interpolate_reach hf (psub i) (patchVal i) reach
  have onInfo (p) (hp : p ∈ I) : f p = ev p (q 0) := by
    apply interpolate_reach hf _ (pinVal p hp) (completePin p hp)
    intro x hx
    obtain ⟨_, reach⟩ := rails p hp x hx
    exact reach.1
  have onG := info f (fun x => ev x (q 0)) (local_mono gsub cap hf) (local_poly _ _) onInfo
  refine ⟨q 0, ?_⟩
  intro x hx
  rcases cover x hx with hg | ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨p,hp,hi⟩
  · exact onG x hg
  · exact patchVal i x hi
  · exact jointVal i x hi
  · exact pinVal p hp x hi
end Erdos101.PatchPropagation
end
end

-- Erdos101PatchApplications
section
noncomputable section
namespace Erdos101.PatchPropagation
open Matrix EuclideanGeometry QuadraticCoordinates QuadraticFibers FrameCoordinateFacts
open scoped Classical BigOperators
theorem rigid_of_globalExact {T : Finset ℝ²} (h : GlobalExact (T:Set ℝ²)) : Rigid T := by
  intro f hf
  obtain ⟨Q,⟨hd,hQ⟩,_⟩ := h f (by
    intro L hL
    obtain ⟨q,hq⟩ := hf L hL
    exact ⟨q.val, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property, hq⟩)
  exact ⟨⟨Q,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hd⟩,hQ⟩
def patchFinset : Finset ℝ² := Finset.univ.image (fun i => point (FixedGeometry.N24.mark i))
theorem patchFinset_set : (patchFinset:Set ℝ²) = FixedGeometry.patch := by
  ext p
  simp [patchFinset, FixedGeometry.patch, cloud, Function.comp_def]
theorem patchFinset_rigid : Rigid patchFinset :=
  rigid_of_globalExact (patchFinset_set.symm ▸ FixedGeometry.patch_rigid)
theorem rigid_sum_frame : Rigid (Finset.univ.image (fun i =>
    framePoint (Fixed36.first i) + framePoint (Fixed36.second i))) := by
  have eq (i : Fixed36.Index) : FixedGeometry.sumPoint i =
      framePoint (Fixed36.first i) + framePoint (Fixed36.second i) := by
    ext j
    fin_cases j <;> rfl
  apply rigid_of_globalExact
  have es : (↑(Finset.univ.image (fun i => framePoint (Fixed36.first i) +
      framePoint (Fixed36.second i))) : Set ℝ²) = Set.range FixedGeometry.sumPoint := by
    ext p
    simp [eq]
  rw [es]
  exact FixedGeometry.sum_frame_geometry.2.2
theorem cap_subset {A S : Finset ℝ²} (sub : A ⊆ S) (cap : NonCollinearFor 5 (S:Set ℝ²)) :
    NonCollinearFor 5 (A:Set ℝ²) :=
  fun U hU => cap U (hU.trans (Finset.coe_subset.mpr sub))
theorem placed_patch_rigid {T S : Finset ℝ²} (t : ℝ²)
    (place : T = patchFinset.image (fun p => p+t)) (sub : T ⊆ S)
    (cap : NonCollinearFor 5 (S:Set ℝ²)) : Rigid T :=
  rigid_translate t place (cap_subset sub cap) patchFinset_rigid
theorem richLine_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {s : ℕ} {S : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor s (S : Set ℝ²)) :
    L.map e.toAffineMap ∈ linesWithPointsFor s (S.image e : Set ℝ²) := by
  obtain ⟨⟨p,hp,q,hq,hpq,rfl⟩,hc⟩ := h
  refine ⟨⟨e p,Finset.mem_image_of_mem _ hp,e q,Finset.mem_image_of_mem _ hq,
    e.injective.ne hpq,?_⟩,?_⟩
  · simp [AffineSubspace.map_span,Set.image_pair]
  · rw [AffineSubspace.coe_map,Finset.coe_image]
    change (e '' _ ∩ e '' _).ncard = s
    rw [← Set.image_inter e.injective,e.injective.injOn.ncard_image]
    exact hc
theorem reach_on_placed_port (e : ℝ² ≃ᵃ[ℝ] ℝ²) (j : Fin 15) {S : Finset ℝ²} {x : ℝ²}
    (sub : patchFinset.image e ⊆ S) (cap : NonCollinearFor 5 (S:Set ℝ²))
    (xs : x ∈ S) (fresh : x ∉ patchFinset.image e)
    (on : x ∈ (FixedGeometry.Ports.portLine j).map e.toAffineMap) :
    Reach S (patchFinset.image e) x := by
  apply reach_of_triple_line sub cap _ xs fresh on
  apply richLine_affineEquiv e
  rw [patchFinset_set]
  exact FixedGeometry.Ports.port_rich j
def realEvaluation (p : Fin 6 → ℝ²) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i => values ((p i) 0) ((p i) 1)
theorem realEvaluation_mulVec (p : Fin 6 → ℝ²) (u : Fin 6 → ℝ) (i : Fin 6) :
    (realEvaluation p *ᵥ u) i = ev (p i) (encode u) := by
  rw [ev_encode]
  simp [realEvaluation, Matrix.mulVec, dotProduct, values, Fin.sum_univ_succ]
  ring
theorem determines_of_real_det {p : Fin 6 → ℝ²} (nonsingular : (realEvaluation p).det ≠ 0)
    {q r : Quad} (h : ∀ i, ev (p i) q = ev (p i) r) : q=r := by
  obtain ⟨u,rfl⟩ := encode_surjective q
  obtain ⟨v,rfl⟩ := encode_surjective r
  apply congrArg encode
  apply Matrix.mulVec_injective_of_det_ne_zero nonsingular
  funext i
  rw [realEvaluation_mulVec, realEvaluation_mulVec, h i]
end Erdos101.PatchPropagation
end
end

-- Erdos101AffinePatchRigidity
section
noncomputable section
namespace Erdos101.PatchPropagation
open QuadraticCoordinates QuadraticFibers EuclideanGeometry
open scoped Classical
private theorem decompose_point (p : ℝ²) : p = (p 0) • pt 1 0 + (p 1) • pt 0 1 := by
  ext i
  fin_cases i
  · change p 0 = p 0 * 1 + p 1 * 0
    ring
  · change p 1 = p 0 * 0 + p 1 * 1
    ring
theorem affine_coordinate (g : ℝ² →ᵃ[ℝ] ℝ²) (p : ℝ²) (i : Fin 2) :
    g p i = g 0 i + g.linear (pt 1 0) i * p 0 + g.linear (pt 0 1) i * p 1 := by
  have gl : g.linear p = p 0 • g.linear (pt 1 0) + p 1 • g.linear (pt 0 1) := by
    calc
      _ = g.linear (p 0 • pt 1 0 + p 1 • pt 0 1) := congrArg g.linear (decompose_point p)
      _ = _ := by rw [map_add,map_smul,map_smul]
  have eq : g p = p 0 • g.linear (pt 1 0) + p 1 • g.linear (pt 0 1) + g 0 := by
    calc
      _ = g.linear p + g 0 := by simpa only [vadd_eq_add,add_zero] using g.map_vadd (0:ℝ²) p
      _ = _ := by rw [gl]
  have h := congrArg (fun x : ℝ² => x i) eq
  change (g p) i = p 0 * (g.linear (pt 1 0)) i + p 1 * (g.linear (pt 0 1)) i + (g 0) i at h
  rw [h]
  ring
private def pullCoeffs (u : Fin 6 → ℝ) (a b c d e f : ℝ) : Fin 6 → ℝ :=
  ![u 0 + u 1*a + u 2*d + u 3*a^2 + u 4*a*d + u 5*d^2,
    u 1*b + u 2*e + 2*u 3*a*b + u 4*(a*e+d*b) + 2*u 5*d*e,
    u 1*c + u 2*f + 2*u 3*a*c + u 4*(a*f+d*c) + 2*u 5*d*f,
    u 3*b^2 + u 4*b*e + u 5*e^2,
    2*u 3*b*c + u 4*(b*f+c*e) + 2*u 5*e*f,
    u 3*c^2 + u 4*c*f + u 5*f^2]
theorem affine_pullback (g : ℝ² →ᵃ[ℝ] ℝ²) (q : Quad) :
    ∃ r : Quad, ∀ p, ev (g p) q = ev p r := by
  obtain ⟨u,rfl⟩ := encode_surjective q
  let coeff := pullCoeffs u (g 0 0) (g.linear (pt 1 0) 0) (g.linear (pt 0 1) 0)
    (g 0 1) (g.linear (pt 1 0) 1) (g.linear (pt 0 1) 1)
  refine ⟨encode coeff,?_⟩
  intro p
  rw [ev_encode, ev_encode, affine_coordinate g p 0, affine_coordinate g p 1]
  simp [coeff, pullCoeffs]
  ring
theorem rigid_affineEquiv (e : ℝ² ≃ᵃ[ℝ] ℝ²) {P : Finset ℝ²} (rigid : Rigid P) :
    Rigid (P.image e) := by
  intro f hf
  obtain ⟨q,hq⟩ := rigid (fun x => f (e x)) (by
    intro L hL
    obtain ⟨q,hq⟩ := hf _ (richLine_affineEquiv e hL)
    obtain ⟨r,hr⟩ := affine_pullback e.toAffineMap q
    refine ⟨r,?_⟩
    intro x hx on
    exact (hq _ (Finset.mem_image_of_mem e hx) (AffineSubspace.mem_map_of_mem e.toAffineMap on)).trans
      (hr x))
  obtain ⟨r,hr⟩ := affine_pullback e.symm.toAffineMap q
  refine ⟨r,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact (hq x hx).trans (by simpa using hr (e x))
theorem affine_patch_rigid (e : ℝ² ≃ᵃ[ℝ] ℝ²) : Rigid (patchFinset.image e) :=
  rigid_affineEquiv e patchFinset_rigid
end Erdos101.PatchPropagation
end
end

-- Erdos101RelativeScaffold
section
noncomputable section
namespace Erdos101.RelativeScaffold
open EuclideanGeometry Filter QuadraticCoordinates QuadraticFibers DensifyFiniteSums
open PatchPropagation FiniteClusterCap NormalizationFromExtension
open scoped Classical Topology Pointwise
def additions (Z : Finset ℝ²) (t : ℝ²) (u : ℝ → Z → ℝ²) (ε : ℝ) : Finset ℝ² :=
  Finset.univ.image (fun z : Z => t + ε • u ε z)
theorem enlarged_sum (G B Z : Finset ℝ²) (t : ℝ²) (u : ℝ → Z → ℝ²) (ε : ℝ) :
    (G ∪ additions Z t u ε) + B = actualSum (G+B) B Z t u ε := Finset.union_add
private theorem unique_labels {G B Z : Finset ℝ²} {t : ℝ²} {u : ℝ → Z → ℝ²} {ε : ℝ}
    (old : UniqueSums G B)
    (inj : Function.Injective
      (position (sumCenter (O := G+B) (B := B) (Z := Z) t) (sumMotion u) ε)) :
    UniqueSums (G ∪ additions Z t u ε) B := by
  let O := G+B
  let mark (i : Z) := t + ε • u ε i
  let pos := position (sumCenter (O := O) (B := B) (Z := Z) t) (sumMotion u) ε
  let oldLabel (x : G) (b : B) : SumLabel O B Z :=
    .inl ⟨x.val+b.val,Finset.add_mem_add x.property b.property⟩
  let newLabel (i : Z) (b : B) : SumLabel O B Z := .inr (b,i)
  have posOld (x : G) (b : B) : pos (oldLabel x b) = x.val+b.val := by
    simp [pos,oldLabel,position,sumCenter,sumMotion]
  have posNew (i : Z) (b : B) : pos (newLabel i b) = mark i+b.val := by
    simp [pos,newLabel,mark,position,sumCenter,sumMotion,add_right_comm]
  have cross_ne (x : G) (b : B) (i : Z) (c : B) : x.val+b.val ≠ mark i+c.val := by
    intro e
    have bad := inj ((posOld x b).trans (e.trans (posNew i c).symm))
    cases bad
  rintro ⟨x,b⟩ ⟨y,c⟩ e
  change x.val + b.val = y.val+c.val at e
  have both : x.val=y.val ∧ b=c := by
    rcases Finset.mem_union.mp x.property with hx | hx
    · rcases Finset.mem_union.mp y.property with hy | hy
      · have eq : ((⟨x.val,hx⟩ : G),b) = ((⟨y.val,hy⟩ : G),c) := old e
        exact ⟨congrArg (fun w : G × B => w.1.val) eq,congrArg Prod.snd eq⟩
      · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hy
        exact (cross_ne ⟨x.val,hx⟩ b i c (e.trans (congrArg (· + c.val) hi.symm))).elim
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp y.property with hy | hy
      · exact (cross_ne ⟨y.val,hy⟩ c i b (e.symm.trans (congrArg (· + b.val) hi.symm))).elim
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
        have eq : newLabel i b = newLabel j c := inj ((posNew i b).trans <|
          (congrArg (· + b.val) hi).trans <| e.trans <|
          (congrArg (· + c.val) hj.symm).trans (posNew j c).symm)
        have bi : (b,i) = (c,j) := Sum.inr.inj eq
        exact ⟨hi.symm.trans ((congrArg mark (congrArg Prod.snd bi)).trans hj),congrArg Prod.fst bi⟩
  exact Prod.ext (Subtype.ext both.1) both.2
def Placed (G I S : Finset ℝ²) : Prop :=
  ∃ (n : ℕ) (e : Fin (n+1) → ℝ² ≃ᵃ[ℝ] ℝ²) (J : Fin n → Finset ℝ²)
    (pin : ℝ² → Finset ℝ²), let P := fun i => patchFinset.image (e i);
    (∀ i, P i ⊆ S) ∧
    (∀ i, ∀ x ∈ J i, Reach S (P i.castSucc) x ∧ Reach S (P i.succ) x) ∧
    (∀ i, ∀ q r : Quad, (∀ x ∈ J i, ev x q = ev x r) → q=r) ∧
    (∀ p ∈ I, ∀ x ∈ pin p, ∃ i, Reach S (P i) x) ∧
    (∀ p ∈ I, Reach S (pin p) p) ∧
    (∀ x ∈ S, x ∈ G ∨ (∃ i, x ∈ P i) ∨ (∃ i, x ∈ J i) ∨ ∃ p ∈ I, x ∈ pin p)
theorem placed_rigid {G I S : Finset ℝ²} (placed : Placed G I S)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) (inc : G ⊆ S) (info : Determines I G) :
    Rigid S := by
  obtain ⟨n,e,J,pin,psub,jreach,jdet,rails,done,cover⟩ := placed
  exact chain_and_pins (fun i => patchFinset.image (e i)) J pin cap inc psub
    (fun i => affine_patch_rigid (e i)) info jreach jdet rails done cover
structure Placement (G B I : Finset ℝ²) (t : ℝ²) where
  labels : Finset ℝ²
  size : labels.card ≤ 33 * I.card
  localCap : NonCollinearFor 5 (labels : Set ℝ²)
  motion : ℝ → labels → ℝ²
  lim : ∀ i, Tendsto (fun ε => motion ε i) (𝓝[>] 0) (𝓝 i.val)
  pin : I → Finset labels
  detect : ∀ (b : B) (i j : labels) (q : ℝ²), i ≠ j → q ∈ centerSet (G+B) B t →
    q ≠ t+b.val → wedge (j.val-i.val) (q-(t+b.val)) = 0 →
      ∃ s : I, ∃ a : ℝ, a ≠ 0 ∧ j.val-i.val = a • (t-s.val) ∧ i ∈ pin s
  three : ∀ s, (pin s).card ≤ 3
  onPin : ∀ s (i : labels), i ∈ pin s → ∀ j : labels,
    wedge (t-s.val) (j.val-i.val) = 0 → j ∈ pin s
  placed : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
    (Function.Injective (position (sumCenter (O := G+B) (B := B) (Z := labels) t)
      (sumMotion motion) ε) →
      NonCollinearFor 5 ((G ∪ additions labels t motion ε : Finset ℝ²) : Set ℝ²) →
      Placed G I (G ∪ additions labels t motion ε))
def HasPlacement : Prop :=
  ∀ G B I : Finset ℝ², B.Nonempty → I.Nonempty → I ⊆ G →
    ∀ t : ℝ², TranslationCenters (G+B) B I t → Nonempty (Placement G B I t)
theorem extension_of_placement (place : HasPlacement) : RelativeExtension := by
  intro G B I bpos ipos inc info old cap
  obtain ⟨n,h⟩ := translation_centers G B I (ipos.mono inc) inc cap
  let t := translationParabola n
  obtain ⟨data⟩ := place G B I bpos ipos inc t h
  obtain ⟨δ,hd,small⟩ := replicated_sum_cap (G+B) B data.labels t data.motion data.lim h.sep
    h.centers data.localCap (fun i : I => t-i.val) data.pin data.detect data.three data.onPin h.mate
  obtain ⟨ε,ep,less,realized⟩ := data.placed δ hd
  obtain ⟨inj,hcap⟩ := small ε ep less
  have finalCap : NonCollinearFor 5 (((G ∪ additions data.labels t data.motion ε)+B : Finset ℝ²) :
      Set ℝ²) := (enlarged_sum ..) ▸ hcap
  have localCap := cap_of_sum bpos finalCap
  refine ⟨_,?_,unique_labels old inj,finalCap,
    placed_rigid (realized inj localCap) localCap Finset.subset_union_left info⟩
  exact Finset.card_image_le.trans (by simpa using data.size)
theorem normalization_of_placement (place : HasPlacement) :
    OMA.R_Erdos101_erdos_101_R20_H2_R2.H1 :=
  normalization_of_relativeExtension (extension_of_placement place)
end Erdos101.RelativeScaffold
end
end

-- Erdos101MovingPinReach
section
noncomputable section
namespace Erdos101.PatchPropagation
open EuclideanGeometry FiniteClusterCap Filter
open scoped Classical Topology
def threePortLabels (s : Fin 15) : Fin 3 ↪o Fin 24 :=
  (FixedGeometry.Ports.portMarks s).orderEmbOfFin (FixedGeometry.Ports.port_data s).2.1
theorem threePortLabels_on (s : Fin 15) (j : Fin 3) :
    FrameCoordinateFacts.point (FixedGeometry.N24.mark (threePortLabels s j)) ∈ FixedGeometry.Ports.portLine s :=
  (FixedGeometry.Ports.mem_port s _).mp ((FixedGeometry.Ports.portMarks s).orderEmbOfFin_mem _ j)
theorem reach_mono_source {S A B : Finset ℝ²} {x : ℝ²} (sub : A ⊆ B)
    (h : Reach S A x) : Reach S B x := by
  obtain ⟨hx,L,hL,on,size⟩ := h
  refine ⟨hx,L,hL,on,size.trans (Finset.card_le_card ?_)⟩
  intro y hy
  exact Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
theorem reach_of_four_on {S A : Finset ℝ²} {x a b : ℝ²} (u : Fin 3 → ℝ²)
    (inj : Function.Injective u) (distinct : ∀ j, x ≠ u j)
    (sub : A ⊆ S) (cap : NonCollinearFor 5 (S:Set ℝ²)) (xs : x ∈ S)
    (source : ∀ j, u j ∈ A) (on : ∀ j, u j ∈ line[ℝ,a,b]) (xon : x ∈ line[ℝ,a,b]) :
    Reach S A x := by
  let B := Finset.univ.image u
  have bu (j) : u j ∈ B := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have inB {p} (hp : p ∈ B) : ∃ j, u j = p := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hp
    exact ⟨j,e⟩
  have bsub : B ⊆ A := by
    intro p hp
    obtain ⟨j,rfl⟩ := inB hp
    exact source j
  have bline : (B:Set ℝ²) ⊆ (line[ℝ,a,b] : Set ℝ²) := by
    intro p hp
    obtain ⟨j,rfl⟩ := inB hp
    exact on j
  have neq : u 0 ≠ u 1 := inj.ne (by decide)
  have L : line[ℝ,a,b] ∈ linesWithPointsFor 3 (B:Set ℝ²) := by
    refine ⟨⟨u 0,bu 0,u 1,bu 1,neq,affineSpan_pair_eq_of_mem_of_mem_of_ne (on 0) (on 1) neq⟩,?_⟩
    rw [Set.inter_eq_right.mpr bline, Set.ncard_coe_finset]
    simp [B, Finset.card_image_of_injective _ inj]
  apply reach_mono_source bsub
  apply reach_of_triple_line (bsub.trans sub) cap L xs _ xon
  intro hx
  obtain ⟨j,eq⟩ := inB hx
  exact distinct j eq.symm
theorem reach_of_labelled_four {ι : Type*} {loc : ι → ℝ²} (inj : Function.Injective loc)
    {S A : Finset ℝ²} {x : ι} (u : Fin 3 → ι) (ui : Function.Injective u) (fresh : ∀ j, x ≠ u j)
    {a b : ℝ²} (sub : A ⊆ S) (cap : NonCollinearFor 5 (S:Set ℝ²)) (xs : loc x ∈ S)
    (source : ∀ j, loc (u j) ∈ A) (on : ∀ j, loc (u j) ∈ line[ℝ,a,b])
    (xon : loc x ∈ line[ℝ,a,b]) : Reach S A (loc x) :=
  reach_of_four_on _ (inj.comp ui) (fun j => inj.ne (fresh j)) sub cap xs source on xon
theorem scale_mem_line {u r s : ℝ²} (t : ℝ²) (ε : ℝ) (h : u ∈ line[ℝ,r,s]) :
    t + ε • u ∈ line[ℝ,t+ε•r,t+ε•s] := by
  obtain ⟨c,hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨c,?_⟩
  rw [← hc, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
  module
theorem eventually_pin_reaches {ι : Type*} (loc : ℝ → ι → ℝ²)
    (base : ι) (hit : Fin 3 → ι) (rail : Fin 3 → Fin 3 → ι)
    (hi : Function.Injective hit) (baseNe : ∀ j, base ≠ hit j)
    (ri : ∀ i, Function.Injective (rail i)) (hitNe : ∀ i j, hit i ≠ rail i j)
    (r v : Fin 3 → ℝ²) (z : Fin 3 → Fin 3 → ℝ²) (w t a : ℝ²)
    (trans : ∀ i, wedge (v i) (t-a) ≠ 0)
    (aligned : ∀ i j, z i j ∈ line[ℝ,r i,r i+v i])
    (atBase : ∀ ε, loc ε base = a)
    (atHit : ∀ ε i, loc ε (hit i) = t + ε • railHit (r i) (v i) w (pinDir t a w ε))
    (atRail : ∀ ε i j, loc ε (rail i j) = t + ε • z i j) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (S : Finset ℝ²) (A : Fin 3 → Finset ℝ²),
      NonCollinearFor 5 (S:Set ℝ²) → Function.Injective (loc ε) →
      loc ε base ∈ S → (∀ i, loc ε (hit i) ∈ S) → (∀ i, A i ⊆ S) →
      (∀ i j, loc ε (rail i j) ∈ A i) →
      (∀ i, Reach S (A i) (loc ε (hit i))) ∧
      Reach S (Finset.univ.image (fun i => loc ε (hit i))) (loc ε base) := by
  have inc := eventually_all.mpr (fun i : Fin 3 => eventually_railHit_incident (r i) (v i) w t a (trans i))
  filter_upwards [inc] with ε both
  intro S A cap inj right inHits sub source
  constructor
  · intro i
    apply reach_of_labelled_four inj (rail i) (ri i) (hitNe i) (sub i) cap (inHits i) (source i)
      (a := t + ε • r i) (b := t + ε • (r i+v i))
    · intro j
      rw [atRail]
      exact scale_mem_line t ε (aligned i j)
    · rw [atHit]
      exact (both i).2
  · have hsub : Finset.univ.image (fun i => loc ε (hit i)) ⊆ S := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact inHits i
    apply reach_of_labelled_four inj hit hi baseNe (a := a) (b := t+ε•w) hsub cap right
    · exact fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · intro i
      rw [atHit]
      exact (both i).1
    · rw [atBase]
      exact left_mem_affineSpan_pair _ _ _
end Erdos101.PatchPropagation
end
end

-- Erdos101ScaffoldArrangement
section
noncomputable section
namespace Erdos101.ScaffoldArrangement
open EuclideanGeometry QuadraticCoordinates QuadraticFibers NormalizationAssembly
open RelativeScaffold PatchPropagation FiniteClusterCap
open scoped Classical Pointwise
def Patch (e : ℝ² ≃ᵃ[ℝ] ℝ²) := patchFinset.image e
theorem patch_trans (a e : ℝ² ≃ᵃ[ℝ] ℝ²) : Patch (a.trans e) = (Patch a).image e := by
  simp [Patch, Finset.image_image, Function.comp_def]
theorem reach_ambient {P A T : Finset ℝ²} {x : ℝ²} (sub : P ⊆ T)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (h : Reach P A x) : Reach T A x := by
  obtain ⟨hx,L,hL,on,sz⟩ := h
  exact ⟨sub hx,L,fourLine_mono sub cap hL,on,sz⟩
theorem reach_affine (e : ℝ² ≃ᵃ[ℝ] ℝ²) {P A : Finset ℝ²} {x : ℝ²} (h : Reach P A x) :
    Reach (P.image e) (A.image e) (e x) := by
  obtain ⟨hx,L,hL,on,sz⟩ := h
  let L' := L.map e.toAffineMap
  have eq : (A.image e).filter (fun z => z ∈ L') = (A.filter (fun z => z ∈ L)).image e := by
    ext p
    constructor
    · intro hp
      obtain ⟨mem,on'⟩ := Finset.mem_filter.mp hp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp mem
      have ei : Function.Injective e.toAffineMap := e.injective
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,
        (AffineSubspace.mem_map_iff_mem_of_injective ei).mp on'⟩,rfl⟩
    · intro hp
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ha,hl⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha,AffineSubspace.mem_map_of_mem _ hl⟩
  refine ⟨Finset.mem_image_of_mem _ hx,L',fourLine_affineEquiv e hL,
    AffineSubspace.mem_map_of_mem _ on,?_⟩
  rwa [eq,Finset.card_image_of_injective _ e.injective]
def DeterminesPlane (J : Finset ℝ²) : Prop :=
  ∀ q r : Quad, (∀ p ∈ J, ev p q = ev p r) → q=r
theorem determines_affine (e : ℝ² ≃ᵃ[ℝ] ℝ²) {J : Finset ℝ²} (h : DeterminesPlane J) :
    DeterminesPlane (J.image e) := by
  intro q r eq
  obtain ⟨u,hu⟩ := affine_pullback e.toAffineMap q
  obtain ⟨v,hv⟩ := affine_pullback e.toAffineMap r
  have same : u=v := h _ _ (fun x hx => (hu x).symm.trans
    ((eq (e x) (Finset.mem_image_of_mem _ hx)).trans (hv x)))
  apply ev_ext
  intro p
  obtain ⟨x,rfl⟩ := e.surjective p
  exact (hu x).trans (same ▸ (hv x).symm)
structure Arrangement (n : ℕ) (P : Finset ℝ²) where
  site : Fin (n+1) → ℝ² ≃ᵃ[ℝ] ℝ²
  joints : Fin n → Finset ℝ²
  patch_subset : ∀ i, Patch (site i) ⊆ P
  joint_subset : ∀ i, joints i ⊆ P
  reach : ∀ i, ∀ x ∈ joints i,
    Reach P (Patch (site i.castSucc)) x ∧ Reach P (Patch (site i.succ)) x
  determine : ∀ i, DeterminesPlane (joints i)
  cover : ∀ x ∈ P, (∃ i, x ∈ Patch (site i)) ∨ ∃ i, x ∈ joints i
def Arrangement.map {n : ℕ} {P : Finset ℝ²} (a : Arrangement n P)
    (e : ℝ² ≃ᵃ[ℝ] ℝ²) : Arrangement n (P.image e) where
  site := fun i => (a.site i).trans e
  joints := fun i => (a.joints i).image e
  patch_subset := fun i => (patch_trans ..).symm ▸ Finset.image_mono e (a.patch_subset i)
  joint_subset := fun i => Finset.image_mono e (a.joint_subset i)
  reach := by
    intro i y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    simpa only [patch_trans] using And.intro (reach_affine e (a.reach i x hx).1)
      (reach_affine e (a.reach i x hx).2)
  determine := fun i => determines_affine e (a.determine i)
  cover := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rcases a.cover x hx with ⟨i,h⟩|⟨i,h⟩
    · exact Or.inl ⟨i,(patch_trans ..).symm ▸ Finset.mem_image_of_mem e h⟩
    · exact Or.inr ⟨i,Finset.mem_image_of_mem e h⟩
def physical (t : ℝ²) (ε : ℝ) (hε : ε ≠ 0) : ℝ² ≃ᵃ[ℝ] ℝ² :=
  ((LinearEquiv.smulOfNeZero ℝ ℝ² ε hε).toAffineEquiv).trans (AffineEquiv.constVAdd ℝ ℝ² t)
@[simp] theorem physical_apply (t : ℝ²) (ε : ℝ) (hε : ε ≠ 0) (x : ℝ²) :
    physical t ε hε x = t+ε•x := rfl
structure ReservedArrangement (I : Finset ℝ²) where
  P : Finset ℝ²
  n : ℕ
  a : Arrangement n P
  size : P.card ≤ 30*I.card
  attach : I → Fin (n+1)
  r : I → Fin 3 → ℝ²
  v : I → Fin 3 → ℝ²
  reserve : ReservedRails P r v
  rail : I → Fin 3 → Fin 3 ↪ P
  source : ∀ s j k, (rail s j k).val ∈ Patch (a.site (attach s))
  aligned : ∀ s j k, (rail s j k).val ∈ railLine (r s j) (v s j)
end Erdos101.ScaffoldArrangement
end
end

-- Erdos101LabelledArrangement
section
noncomputable section
namespace Erdos101.ScaffoldArrangement
open EuclideanGeometry QuadraticCoordinates PatchPropagation TranslatedChain FrameCoordinateFacts
open scoped Classical
def labelImage {n : ℕ} (x : Label n → ℝ²) := Finset.univ.image x
def edgeImage {n : ℕ} (x : Label n → ℝ²) (i : Fin n) :=
  Finset.univ.image (fun j : Fin 6 => x (.inr (i,j)))
theorem card_labelImage {n : ℕ} {x : Label n → ℝ²} (hi : Function.Injective x) :
    (labelImage x).card = (n+1)*24+n*6 := by
  simp [labelImage,Finset.card_image_of_injective _ hi,Label]
theorem card_labelImage_le {n : ℕ} {x : Label n → ℝ²} (hi : Function.Injective x) :
    (labelImage x).card ≤ 30*(n+1) := by
  rw [card_labelImage hi]
  omega
theorem in_patch_iff {n : ℕ} {x : Label n → ℝ²} {e : Fin (n+1) → ℝ² ≃ᵃ[ℝ] ℝ²}
    (hs : ∀ i k, x (.inl (i,k)) = e i (point (FixedGeometry.N24.mark k))) (i : Fin (n+1)) (y : ℝ²) :
    y ∈ Patch (e i) ↔ ∃ k, x (.inl (i,k))=y := by
  constructor
  · intro hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨k,hs i k⟩
  · rintro ⟨k,rfl⟩
    rw [hs]
    exact Finset.mem_image_of_mem (e i) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
def of_labelled {n : ℕ} (x : Label n → ℝ²) (e : Fin (n+1) → ℝ² ≃ᵃ[ℝ] ℝ²)
    (inj : Function.Injective x) (cap : NonCollinearFor 5 (labelImage x : Set ℝ²))
    (hs : ∀ i k, x (.inl (i,k)) = e i (point (FixedGeometry.N24.mark k)))
    (bridge : ∀ i j, x (.inr (i,j)) ∈ (FixedGeometry.Ports.portLine (FixedGeometry.Ports.outgoing j)).map
      (e i.castSucc).toAffineMap ∧
      x (.inr (i,j)) ∈ (FixedGeometry.Ports.portLine (FixedGeometry.Ports.incomingT j)).map
      (e i.succ).toAffineMap)
    (det : ∀ i : Fin n, (realEvaluation (fun j => x (.inr (i,j)))).det ≠ 0) :
    Arrangement n (labelImage x) := by
  have mem (l : Label n) : x l ∈ labelImage x := Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have patchSub (i : Fin (n+1)) : Patch (e i) ⊆ labelImage x := by
    intro y hy
    obtain ⟨k,rfl⟩ := (in_patch_iff hs i y).mp hy
    exact mem _
  have fresh (i : Fin n) (j : Fin 6) (t : Fin (n+1)) : x (.inr (i,j)) ∉ Patch (e t) := by
    intro h
    obtain ⟨k,eq⟩ := (in_patch_iff hs t _).mp h
    cases inj eq
  refine ⟨e,edgeImage x,patchSub,?_,?_,?_,?_⟩
  · intro i y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact mem _
  · intro i y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨reach_on_placed_port (e i.castSucc) (FixedGeometry.Ports.outgoing j)
        (patchSub _) cap (mem _) (fresh _ _ _) (bridge i j).1,
      reach_on_placed_port (e i.succ) (FixedGeometry.Ports.incomingT j)
        (patchSub _) cap (mem _) (fresh _ _ _) (bridge i j).2⟩
  · intro i q r agree
    exact determines_of_real_det (det i) (fun j => agree _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · intro y hy
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hy
    rcases l with ⟨i,k⟩|⟨i,j⟩
    · exact Or.inl ⟨i,(in_patch_iff hs i _).mpr ⟨k,rfl⟩⟩
    · exact Or.inr ⟨i,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
end Erdos101.ScaffoldArrangement
end
end

-- Erdos101TranslatedPatchRules
section
namespace Erdos101.TranslatedChain.Patch
open Matrix
open scoped BigOperators
local instance : Fact (1 < 101) := ⟨by decide⟩
def core (i : Fin 24) : Coord ℤ :=
  (#[(0,0),(0,1),(0,3),(0,4),(1,0),(1,2),(1,4),(1,5),(2,0),(2,1),(2,4),(2,5),
      (3,1),(3,2),(3,3),(3,4),(4,1),(4,2),(4,3),(4,5),(5,0),(5,2),(5,3),(5,5)]
      : Array (Coord ℤ)).getD i.val (0,0)
def jointRule : Fin 6 → AffineCoord ℤ × AffineCoord ℤ :=
  ![(⟨60,6,-12,6,12⟩,⟨24,-3,6,3,6⟩),(⟨30,6,-12,6,12⟩,⟨15,-3,6,3,6⟩),
    (⟨72,24,-24,-12,24⟩,⟨72,12,-12,-12,24⟩),(⟨96,-12,12,24,-12⟩,⟨132,-24,24,24,-12⟩),
    (⟨24,4,4,8,-4⟩,⟨12,8,8,-8,4⟩),(⟨36,-4,-8,16,8⟩,⟨48,8,16,-8,-4⟩)]
def rules : Rule ℤ
  | .inl k => (⟨12*(core k).1,12,0,0,0⟩,⟨12*(core k).2,0,12,0,0⟩)
  | .inr k => jointRule k
def shifts : Fin 6 → Coord ℤ := ![(0,0),(60,350),(122,1028),(114,792),(69,237),(224,2372)]
def labelIndex : Label 5 → Fin 174
  | .inl (s,k) => ⟨24*s.val+k.val,by omega⟩
  | .inr (e,j) => ⟨144+6*e.val+j.val,by omega⟩
theorem index_inj : Function.Injective labelIndex := by
  rintro (⟨s,k⟩|⟨s,k⟩) (⟨t,h⟩|⟨t,h⟩) eq <;> have he := congrArg Fin.val eq <;> dsimp [labelIndex] at he
  · have hs : s = t := Fin.ext (by omega)
    have hk : k = h := Fin.ext (by omega)
    simp [hs,hk]
  · omega
  · omega
  · have hs : s = t := Fin.ext (by omega)
    have hk : k = h := Fin.ext (by omega)
    simp [hs,hk]
theorem index_joint (l : Label 5) : IsJoint l ↔ 144 ≤ (labelIndex l).val := by
  rcases l with ⟨s,k⟩|⟨s,k⟩ <;> simp [IsJoint,kind,labelIndex] <;> omega
def outgoing : Fin 6 → ℤ × ℤ × ℤ :=
  ![(1,-2,-1),(1,-2,0),(1,-1,0),(1,-1,3),(1,1,-3),(1,2,-11)]
def incoming : Fin 6 → ℤ × ℤ × ℤ :=
  ![(1,2,-9),(1,2,-5),(1,-2,6),(2,-1,-5),(2,-1,-3),(2,1,-10)]
def onRail {K : Type*} [CommRing K] (line : ℤ × ℤ × ℤ) (shift p : Coord K) : Prop :=
  (line.1 : K)*(p.1-12*shift.1)+(line.2.1 : K)*(p.2-12*shift.2)+12*(line.2.2 : K)=0
theorem core_formula {K : Type*} [CommRing K] (k : Fin 24) (a b : Coord K) :
    (rules.map (Int.castRingHom K)).value (.inl k) a b =
      (12*((core k).1+a.1),12*((core k).2+a.2)) := by
  simp [rules,Rule.map,Rule.value,AffineCoord.apply,AffineCoord.map,Int.cast_mul,mul_add]
theorem joint_incidence {K : Type*} [CommRing K] (k : Fin 6) (a b : Coord K) :
    onRail (outgoing k) a ((rules.map (Int.castRingHom K)).value (.inr k) a b) ∧
    onRail (incoming k) b ((rules.map (Int.castRingHom K)).value (.inr k) a b) := by
  fin_cases k <;> constructor <;>
    norm_num [outgoing,incoming,onRail,rules,Rule.map,Rule.value,AffineCoord.apply,AffineCoord.map,jointRule] <;> ring
def first : Matrix (Fin 6) (Fin 6) ℤ := jointEval (point rules shifts) 0
private def inv101 : Matrix (Fin 6) (Fin 6) (ZMod 101) :=
  ![![85,57,71,66,85,41],![58,91,0,37,33,84],![46,4,3,44,79,26],
    ![20,33,64,86,50,50],![45,2,1,36,91,27],![78,87,15,13,71,39]]
private theorem inverse_check :
    (first.map (Int.castRingHom (ZMod 101))) * inv101 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> exact @of_decide_eq_true _ (ZMod.decidableEq 101 _ _) rfl
theorem first_joint_det_ne : (jointEval (point rules shifts) (0 : Fin 5)).det ≠ 0 := by
  change first.det ≠ 0
  intro hz
  have h := Int.cast_det (R := ZMod 101) first
  rw [hz,Int.cast_zero] at h
  exact (Matrix.isUnit_det_of_right_inverse inverse_check).ne_zero h.symm
end Erdos101.TranslatedChain.Patch
end

-- Six-site coordinates and the exact sorted order at every pivot.
section
namespace Erdos101.SixSite

private def points : Array (ℤ × ℤ) := #[(0,0),(0,12),(0,36),(0,48),(12,0),(12,24),(12,48),(12,60),(24,0),(24,12),(24,48),(24,60),(36,12),(36,24),(36,36),(36,48),(48,12),(48,24),(48,36),(48,60),(60,0),(60,24),(60,36),(60,60),(720,4200),(720,4212),(720,4236),(720,4248),(732,4200),(732,4224),(732,4248),(732,4260),(744,4200),(744,4212),(744,4248),(744,4260),(756,4212),(756,4224),(756,4236),(756,4248),(768,4212),(768,4224),(768,4236),(768,4260),(780,4200),(780,4224),(780,4236),(780,4260),(1464,12336),(1464,12348),(1464,12372),(1464,12384),(1476,12336),(1476,12360),(1476,12384),(1476,12396),(1488,12336),(1488,12348),(1488,12384),(1488,12396),(1500,12348),(1500,12360),(1500,12372),(1500,12384),(1512,12348),(1512,12360),(1512,12372),(1512,12396),(1524,12336),(1524,12360),(1524,12372),(1524,12396),(1368,9504),(1368,9516),(1368,9540),(1368,9552),(1380,9504),(1380,9528),(1380,9552),(1380,9564),(1392,9504),(1392,9516),(1392,9552),(1392,9564),(1404,9516),(1404,9528),(1404,9540),(1404,9552),(1416,9516),(1416,9528),(1416,9540),(1416,9564),(1428,9504),(1428,9528),(1428,9540),(1428,9564),(828,2844),(828,2856),(828,2880),(828,2892),(840,2844),(840,2868),(840,2892),(840,2904),(852,2844),(852,2856),(852,2892),(852,2904),(864,2856),(864,2868),(864,2880),(864,2892),(876,2856),(876,2868),(876,2880),(876,2904),(888,2844),(888,2868),(888,2880),(888,2904),(2688,28464),(2688,28476),(2688,28500),(2688,28512),(2700,28464),(2700,28488),(2700,28512),(2700,28524),(2712,28464),(2712,28476),(2712,28512),(2712,28524),(2724,28476),(2724,28488),(2724,28500),(2724,28512),(2736,28476),(2736,28488),(2736,28500),(2736,28524),(2748,28464),(2748,28488),(2748,28500),(2748,28524),(4620,2304),(4590,2295),(7752,7752),(-2664,-2628),(-896,932),(3796,-1832),(9288,8478),(9258,8469),(16320,19800),(-5832,-2316),(-1472,6428),(7172,1040),(-1356,10920),(-1386,10911),(-4032,6840),(4200,15108),(2368,11468),(-516,13392),(-5502,6063),(-5532,6054),(-11340,-3204),(7044,15216),(3252,7656),(-3756,12132),(27438,16143),(27408,16134),(50280,52296),(-20976,-18924),(-6448,10156),(20424,-6888)]

def mark (i : Fin 174) : ℤ × ℤ := points.getD i.val (0,0)
def joint (i : Fin 174) : Bool := decide (144 ≤ i.val)

private def packedByte (a : Array Nat) (i k : Fin 174) : Fin 174 :=
  Fin.ofNat 174 (((a.getD i.val 0) >>> (8*k.val)) % 256)

private def packedRows : Array Nat := #[
0xad9594a3a2ac9ea79a9d9ca10302017b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2c07a0069f636267616660656b6a64696f686e6d736c727177707675740ba6a50a050f1398aa92170e939796ab120d16a9a89111099015990ca4109b14080400,
0x14ad95080494a3a2ac9ea79a9d9ca10302007b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca0079f636267616660656b6a64696f686e6d736c7271777076757406a6a50b0a98aa130f0592939796ab170ea9a812919016990da411159b100c0901,
0x15110dad9510140c940905a3a208ac9e04a79a9d9ca10301007b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca09f636267616660656b6a64696f686e6d736c72717770767574a6a50798aa930b06929796aba9a8130a919099170fa49b16120e02,
0x16120ead1595110d1014940ca3a209ac9e0805a7049a9d9ca10201007b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca09f636267616660656b6a64696f686e6d736c72717770767574a6a598aa9307929796aba9a80b919099a413179b0f0a0603,
0xad950194a3a2ac9e02a7039a9d9ca10706057b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2c0ba00a9f636267616660656b6a64696f686e6d736c72717770767574a6a50f130e1798aa92120d09939796ab1611a9a89190150c9910a49b14080004,
0x10ad95140c940902a3a2ac9e0803a79a9d9ca10706047b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca09f636267616660656b6a64696f686e6d736c727177707675740ba6a50a0098aa130f0192939796ab17a9a80e91909912a4169b15110d05,
0x1612ad95150e119414100da3a20cac9e09a7089a9d9ca10705047b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca0009f636267616660656b6a64696f686e6d736c7271777076757401a6a598aa930b02929796aba9a891909913a4179b0f0a0306,
0xad95160f121594110e0aa3a214100dac9e0ca7099a089d9ca10605047b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2c00a0019f636267616660656b6a64696f686e6d736c72717770767574a6a50298aa9303929796aba9a8919099a49b17130b07,
0xad950194a3a202ac9e0503a7069a079d9ca10b0a097b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca00f9f636267616660656b6a64696f686e6d736c727177707675740e13a6a50d171298aa9216110c939796ab15a9a891901099a49b14040008,
0x14ad95940502a3a203ac9e06a7079a9d9ca10b0a087b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca09f636267616660656b6a64696f686e6d736c727177707675740fa6a5130e1798aa92120d04939796ab16a9a8911100909915a49b100c0109,
0x16ad95121594110e07a3a21410ac9e0d0ca79a9d9ca10b09087b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca0049f636267616660656b6a64696f686e6d736c72717770767574a6a505000198aa92939796aba9a8130291909917a49b0f06030a,
0xad95169415120fa3a211ac149e100e0da70c9a9d9ca10a09087b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2c04a09f636267616660656b6a64696f686e6d736c727177707675740500a6a50198aa930602929796aba9a803919099a49b1713070b,
0xad951405029403a3a206ac9e070aa70b9a9d9ca10f0e0d7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca013639f6267616660656b6a64696f686e6d736c72717770767574a6a5171298aa92161108939796aba9a8919015049900a49b1009010c,
0x02ad950394141006a3a207ac9e0a0ba79a9d9ca10f0e0c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca09f636267616660656b6a64696f686e6d736c7271777076757413a6a5081798aa92120904939796ab00a9a81691909901a49b1511050d,
0x03ad95150694110a07a3a214ac9e100ba79a9d9ca10f0d0c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca09f636267616660656b6a64696f686e6d736c7271777076757408a6a513090498aa921700939796ab01a9a805919099a49b1612020e,
0xad9516079415120ba3a2ac9e141110a79a9d9ca10e0d0c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca0089f636267616660656b6a64696f686e6d736c7271777076757409a6a5040098aa13050192939796aba9a81791909902a49b0a06030f,
0x05ad95020394140d06a3a2070aac9e0e0b0fa79a9d9ca11312117b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca01763626761669f60656b6a64696f686e6d736c72717770767574a6a51698aa9215939796aba9a89190089904a4009b0c090110,
0x02ad950306940e0a07a3a20bac9e140fa79a9d9ca11312107b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca06362679f616660656b6a64696f686e6d736c7271777076757417a6a598aa92160c08939796ab04a9a89109009099a4019b150d0511,
0x0306ad950a0794150f0ba3a2ac9e14a79a9d9ca11311107b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca063629f67616660656b6a64696f686e6d736c72717770767574a6a5170c0898aa920d0904939796ab00a9a80191909905a49b160e0212,
0xad9594a3a2ac9e1615a79a149d9ca11211107b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca00c639f6267616660656b6a64696f686e6d736c727177707675740d08a6a50e09040098aa0f050192939796aba9a80a0291909906a4039b170b0713,
0x0109ad950c05020394100d06a3a2070a0eac0b9e110f12a79a139d9ca11716157b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca0636267616660656b6a9f64696f686e6d736c72717770767574a6a598aa92939796aba9a8919099a49b08040014,
0x02ad03950e060a0794120f0ba3a2ac9e13a79a9d9ca11716147b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca0636267616660659f6b6a64696f686e6d736c72717770767574a6a598aa9210939796ab08a9a891900c04009909a4019b110d0515,
0x03060aad950f070b94a3a2ac9e13a79a9d9ca11715147b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca06362676166609f656b6a64696f686e6d736c72717770767574a6a51098aa92110c08939796ab040900a9a80d91900199a4059b120e0216,
0xad9594a3a2ac9ea79a9d9ca11615147b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c1b1a19181f1e1d1c23222120272625242b2a29282f2e2d2ca010636267619f6660656b6a64696f686e6d736c7271777076757411a6a5120c080d090498aa920e00939796ab0105a9a80f919099020aa406039b130b0717,
0xa3a2909b919eadac9aa7959d9ca177767574737271706f6e6d6c6b6a696867666564636261601b1a197b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b04050607000102031fa01e9f239493221da5a6272bab982f2699aa2a25a42e9297292196a9a82d24282c201c18,
0x2ca3a2909b91209eadac1c9aa7959d9ca177767574737271706f6e6d6c6b6a696867666564636261601b1a187b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a01f9f1e949323a522a6ab2b271d9899aa2f26a4922a9796a9a82e25292d28242119,
0x2d29a3a2259b9028919ead2c24ac9a211d20a7951c9d9ca177767574737271706f6e6d6c6b6a696867666564636261601b19187b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f94931fa5a6ab99231e98aaa4922b229796a9a82f272e2a261a,
0x2e2aa3a2262d9b9029919ead25282cac9a2421a795201d9d9c1ca177767574737271706f6e6d6c6b6a696867666564636261601a19187b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f9493a5a6ab991f98aaa423929796a9a82b2f27221e1b,
0xa3a2909b919eadac199aa7951a9d9c1ba177767574737271706f6e6d6c6b6a696867666564636261601f1e1d7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b040506070001020323a0229f939427a52b26a62fab982a252199aa2e29a49297962d24a9a8282c20181c,
0xa3a228909b912c249eadac9a211aa795201b9d9ca177767574737271706f6e6d6c6b6a696867666564636261601f1e1c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f2394932218a5a6ab2b27199899aa2fa492269796a9a82a2e2d29251d,
0x2ea3a22a9b902d26919ead29ac9a2c282524a795219d9c20a177767574737271706f6e6d6c6b6a696867666564636261601f1d1c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a0189f199493a5a6ab99231a98aaa4929796a9a82b2f27221b1e,
0xa3a29b2e2790919ead2a2dac9a2926222c2825a795249d9c2120a177767574737271706f6e6d6c6b6a696867666564636261601e1d1c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b040506070001020318a0199f94931aa5a6ab991b98aaa4929796a9a82f2b231f,
0xa3a2909b91199eadac9a1aa7951d1b9d9c1e1fa177767574737271706f6e6d6c6b6a696867666564636261602322217b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a0279f262b932594a52f2aa6ab982e292499aa2da492979628a9a82c1c1820,
0xa3a22c909b919eadac9a1d1a1ba7951e9d9c1fa177767574737271706f6e6d6c6b6a696867666564636261602322207b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f2793942b26a5a62fab982a251c99aa2ea49297291896a9a82d28241921,
0xa3a22e9b2a90919ead2dac9a29261f2c28a79525249d9ca177767574737271706f6e6d6c6b6a696867666564636261602321207b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a01c9f94931d18a519a6ab9899aaa4922b1a9796a9a82f271e1b22,
0xa3a29b90919ead2eac9a2d2a27292ca7952826259d9c24a177767574737271706f6e6d6c6b6a696867666564636261602221207b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b04050607000102031ca09f1d18949319a5a6ab991e1a98aaa41b929796a9a82f2b1f23,
0xa3a2909b912c1d9ead1aac9a1b1ea7951f229d9c23a177767574737271706f6e6d6c6b6a696867666564636261602726257b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a02b9f932f2a94a5a6ab982e292099aaa49297962d1ca9a81828211924,
0xa3a21a9b90919ead1bac9a2c281e1fa79522239d9ca177767574737271706f6e6d6c6b6a696867666564636261602726247b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f2b932094a52fa6ab982a211c99aa18a4922e9796a9a8192d291d25,
0xa3a21b9b902d1e919eadac9a29221f2ca79528239d9ca177767574737271706f6e6d6c6b6a696867666564636261602725247b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f2093942b21a51ca6ab982f1899aa19a4921d9796a9a82e2a1a26,
0xa3a29b2e1f90919eadac9a2d2a23a7952c29289d9ca177767574737271706f6e6d6c6b6a696867666564636261602625247b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a0209f2193941ca5a618ab2b1d199899aaa4922f9796a9a81a221e1b27,
0xa3a21d9b901a919ead1bac9a2c251e1f22a7952623279d9ca177767574737271706f6e6d6c6b6a696867666564636261602b2a297b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a02f9f2e9394a5a6ab982d99aaa492979620a9a81c1824211928,
0x1aa3a29b901b919ead1eac9a26221f23a7952c279d9ca177767574737271706f6e6d6c6b6a696867666564636261602b2a287b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f2f9394a5a6ab982e242099aa1ca49297211896a9a8192d251d29,
0x1ba3a21e9b2290919ead1fac9a2d2723a7952c9d9ca177767574737271706f6e6d6c6b6a696867666564636261602b29287b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f932f2494a520a6ab9825211c99aa18a492199796a9a81d2e261a2a,
0xa3a29b90919eadac9aa72e952d9d9c2ca177767574737271706f6e6d6c6b6a696867666564636261602a29287b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a0249f252093942621a51ca618ab271d199899aaa492221a9796a9a81e1b2f231f2b,
0x19a3a221909b91241d9ead1a1bac9a28251e1f222623a79529272a9d9c2ba177767574737271706f6e6d6c6b6a696867666564636261602f2e2d7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f9394a5a6ab9899aaa4929796a9a8201c182c,
0x1aa3a21b9b90261e919ead221fac9a2a2723a7952b9d9ca177767574737271706f6e6d6c6b6a696867666564636261602f2e2c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f9394a5a6ab982899aa20a4929796241ca9a818211929251d2d,
0x1b1ea3a2229b271f90919ead23ac9aa72b959d9ca177767574737271706f6e6d6c6b6a696867666564636261602f2d2c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a09f289394a5a6ab9829242099aa1c21a41892259796a9a8191d2a261a2e,
0xa3a29b90919eadac9aa7959d9ca177767574737271706f6e6d6c6b6a696867666564636261602e2d2c7b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c14151617101112130c0d0e0f08090a0b0405060700010203a0289f29932a2494a52025a6211cab98261899aa191da492279796a9a81a221e1b2b231f2f,
0x9697a192a0ad9ba69091953332315c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203379436933b9a993a35ab3f43a49f9e473ea2a3aa423d46a5989c9d4139453cac40a8a9a744383430,
0x44969738a192a034ad9ba69091953332305c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203943793369a993b3aaba49f9e433f35a2a3aa473ea59c9d9842463dac4145a8a9a7403c3931,
0x45413d964097a1443c92a03935ad389ba6349091953331305c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939a9937aba49e9f3b36a2a3aa9c9da598433a473faca8a9a746423e32,
0x46423e45964197a13d9240443ca0ad399b3835a6909134953231305c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939a99aba49e379fa2a3aa9c9da53b98ac4347a8a9a73f3a3633,
0x9697a192a031ad9ba632909133953736355c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102033b943a93999a3f433eab47a49f423d399ea2a3aa4641a5989c453c9d40aca8a9a744383034,
0x409697443ca192a03932ad9b3833a69091953736345c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394933b9a993a30aba49f9e433f31a2a3aa47a59c9d983e42ac46a8a9a745413d35,
0x464296453e97a1419244403dada03c9ba639909138953735345c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203943093319a99aba49e9f3b32a2a3aa9c9da59843ac47a8a9a73f3a3336,
0xa1463f9697429245413e3aada044403d9b3ca690913938953635345c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203309431939a9932aba49e339fa2a3aa9c9da598aca8a9a747433b37,
0x969731a192a0ad329b3533a690913637953b3a395c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203943f933e43993d9a4742aba49f46413c9ea2a3aa45a598409c9daca8a9a744343038,
0x449697a192a03532ad339ba636909137953b3a385c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394933f999a433eab47a49f423d349ea2a3aa46a5989c9d413045aca8a9a7403c3139,
0x464296a1974592413e37ada044409b3da63c9091953b39385c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039434939a99353031aba49f9ea2a3aa9c9da598433247aca8a9a73f36333a,
0xa19697469245423fada041449b403ea63d90913c953a39385c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020334949335309a9931aba49e9f3632a2a3aa9c9da53398aca8a9a74743373b,
0x96974435a1329233a0ad369b37a63a90913b953f3e3d5c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039443939947429aaba49f4641389ea2a3aaa5989c45349d30aca8a9a74039313c,
0x329697a13392444036ada0379b3aa63b9091953f3e3c5c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394934399389a47aba49f4239349ea2a3aa30a59c9d984631aca8a9a74541353d,
0x3396453697a192413a37ada0449b403ba69091953f3d3c5c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203949338999a433934aba49f9e4730a2a3aa31a59c9d9835aca8a9a74642323e,
0xa1463796979245423bada09b4441a6409091953e3d3c5c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394389339999a34ab30a49f9e433531a2a3aa9ca59d984732aca8a9a73a36333f,
0x35963297a19233443d36ada0373a9b3e3ba63f9091954342415c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394479346999aaba49f459ea2a3aaa598389c9d34ac30a8a9a73c393140,
0x32963397a136923e3a37ada03b9b443fa69091954342405c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203949347999aaba49f463c389ea2a3aa34a5989c9d3930ac31a8a9a7453d3541,
0x33363a96a1973792453f3bada09ba6449091954341405c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203949399473c9a38aba49f3d39349ea2a3aa30a59c9d983135aca8a9a7463e3242,
0xa1969792ada0469ba645909144954241405c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64656667606162637b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203943c933d38999a3e3934ab30a49f9e3f3531a2a3aa9c9da5983a3236ac33a8a9a7473b3743,
0x313996973c35a1329233403d36ada0373a3e3b9b413fa642909143954746455c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b7b7a6479786566677f7e7d7c6083618262818063878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039493999aaba49f9ea2a3aaa5989c9daca8a9a738343044,
0x3233963e3697a13a9237423f3bada09ba6439091954746445c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64657b7a796678677f7e7d7c6061628363828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039493999aaba49f409ea2a3aa38a5989c3c349d3039ac31a8a9a7413d3545,
0x33363aa13f3796973b92ada0439ba69091954745445c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b64657b667a6779787f7e7d607c61626383828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203949340999aaba49f413c389ea2a3aa343930a59c9d983d31ac35a8a9a7423e3246,
0xa1969792ada09ba69091954645445c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566677b7a7978607f617e7d627c6383828180878685848b8a89888f8e8d8c2c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039440934199423c9a383dab3934a49f9e3e30a2a3aa31359ca59d983f323aac3633a8a9a7433b3747,
0x929da79cada69ba19091954b4a4933323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89748875768f8e8d778c707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102034f4e949353524d9fa09957ab5b9aa5a45f56aa5a98555ea2a359519e5d54a8a9585c504cac969748,
0x5c92509da79cada64c9ba19091954b4a4833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c8382818087868584748b8a89887576778f8e8d8c707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102034f94934e539fa09952ab9aa5a45b574daa5f9856a2a35a9e5e55a8a9595d585451ac969749,
0x5d5992559d58a79c5c54ada6514d9b50a190914c954b494833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c838281808786858474758b768a8988778f8e8d8c707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394934f9fa099ab9aa4a5534eaa98a2a39e5b525f57a8a95e5a56ac96974a,
0x5e5a92565d9d599ca755585cad54a69b51504da190914c954a494833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180877486858475768b8a7789888f8e8d8c707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939fa099ab9aa44fa5aa98a2a39e53a8a95b5f57524eac96974b,
0x929da79cada6499ba190914a4b954f4e4d33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102035352949357a09f5b9956ab5f9aa55a5551a4aa5e9859a25d54a39e58a8a95c5048ac96974c,
0x92589d5c54a79cada6514a9b504ba19091954f4e4c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394935352489fa099ab9aa5a45b5749aa5f98a2a3569e5aa8a95e5d5955ac96974d,
0x5e925a9d9c5d56a759ad5c5855a69b54a190915150954f4d4c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203489493499fa099ab9aa4a5534aaa98a2a39e5ba8a95f57524bac96974e,
0x929d9ca75e575a5dad595652a65c589b5554a190915195504e4d4c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203484994934a9fa099ab9aa44ba5aa98a2a39ea8a95f5b53ac96974f,
0x92499da79cada69b4a4d4ba190914e954f53525133323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203579456935ba0559f5f995aab9aa55e5954a4aa985d58a2a39ea8a95c4c48ac969750,
0x925c9da79cada64d4a9b4ba190914e4f9553525033323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203945793a05b569f995fab9aa55a554ca4aa985ea2a359489e5da8a9585449ac969751,
0x925e9d9c5aa75dad59564fa65c9b5855a19091549553515033323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102034c94934d489fa09949ab9aa5a4aa98a2a39e5b4a5fa8a9574e4bac969752,
0x929d9ca75ead5d5a57a69b595c5856a1909155549552515033323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102034c94934d48499fa099ab9aa4a54e4aaa98a2a39e4ba8a95f5b4fac969753,
0x929d5c4da79c4aad4ba69b4e4fa1909152539557565533323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102035b9493a09f5f5a99ab9aa55e5950a4aa98a25d4ca39e48a8a9585149ac969754,
0x924a9d9ca74bad5c584ea69b4f52a19091539557565433323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203945b93a0509f995fab9aa55a514ca4aa9848a2a35e9e49a8a95d594dac969755,
0x924b9d9c5d4ea7ad59524fa69b5c5853a190919557555433323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203945093a05b519f994cab9aa5a45f48aa9849a2a34d9ea8a95e5a4aac969756,
0x929d9ca75e4fad5d5a53a69ba15c599091589556555433323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203509451934ca09f9948ab9aa5a45b4d49aa98a2a35f9e4aa8a9524e4bac969757,
0x924d9d4aa79c4bad5c554ea64f9b525653a1909157955b5a5933323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102035f9493a09f5e99ab9aa55da4aa9850a2a39e4ca8a948545149ac969758,
0x4a929d4b9ca74ead56524fa69b53a15c579091955b5a5833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b0405060700010203945f93a09f99ab9aa55e5450a4aa984ca2a351489ea8a9495d554dac969759,
0x4b924e9d9c52a74fad5d5753a69ba190915c955b595833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039493a09f5f549950ab9aa555514ca4aa4898a2a3499e4da8a95e564aac96975a,
0x929d9ca7ada69ba15e90915d955c5a595833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102035494559350a056519f4c99ab489aa5a4574d49aa98a2a39e524a4ea8a94b5f534fac96975b,
0x4992519d544da79c4a4bad58554ea64f529b5653a1595790915a955b5f5e5d33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039493a09f99ab9aa5a4aa98a2a39ea8a9504c48ac96975c,
0x4a924b9d9c564ea7524fad5a5753a69ba190915b955f5e5c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039493a09f99ab9aa558a4aa9850a2544ca39e4851a8a94959554dac96975d,
0x4b4e92529d9ca7574f53ada69ba15b9091955f5d5c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b04050607000102039493a09f5899ab9aa5595450a4aa4c985148a2a3559e49a8a94d5a564aac96975e,
0x929d9ca7ada69ba19091955e5d5c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b64656667606162632c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020358945993a09f5a5450995551ab4c9aa5a45648aa494d98a2a3579e4a52a8a94e4b5b534fac96975f,
0x9bada3a29eac9a95a79d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f63626133323130373635343b3a39383f3e3d3c434241407b7a7978477f7e7d467c454483828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca067661415169f101711120c130d0e080f09040a0b050006010702036b6a65a5a6936f739498aa776eab997292976d9676a97169a8a4756c70746864909160,
0x749bad68a3a29e64ac9a95a79d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f63626033323130373635343b3a39383f3e3d3c434241407b7a79787f477e7d7c46458344828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca06714151610179f11120c130d0e080f09040a0b05000601070203666ba5a6936a9498736f65aaab7799926e979672a9a8a4766d7175706c69909161,
0x75719b6dada370a2746c9eac6965689a95a7649d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f63616033323130373635343b3a39383f3e3d3c434241407b7a79787f7e7d477c46458382448180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca0141516101711129f0c130d0e080f09040a0b0500060107020367a5a6939498ab6b66aa99929796a4736aa9a8776f76726e909162,
0x76729b6e75a3ad71a26d70749eac6c699a956865a79d9c64a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f62616033323130373635343b3a39383f3e3d3c434241407b7a79787f7e7d7c4746834582818044878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca0141516101711120c139f0d0e080f09040a0b05000601070203a5a6939498ab67aa99929796a46ba9a873776f6a66909163,
0x9bada3a29e61ac9a95a7629d9c63a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f67666533323130373635343b3a39383f3e3d3c434241404746457b7a4479787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca06b6a9f141516101711120c130d0e080f09040a0b050006010702036fa6a573936e779498aa726d69ab997692979671a9a8756ca470746860909164,
0x9b70ada3746ca29eac69629a956863a79d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f67666433323130373635343b3a39383f3e3d3c434241404746457b7a7978447f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca014159f16101711120c130d0e080f09040a0b050006010702036b6a60a5a6939498736f61aaab99779297966ea9a8a4727675716d909165,
0x769b72a3ada2756e719eac74706d6c9a95a7699d9c68a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f67656433323130373635343b3a39383f3e3d3c43424140477b467a794578447f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca060141516109f1711120c130d0e080f09040a0b0500060107020361a5a6939498ab6b62aa99929796a4a9a873776f6a63909166,
0x9ba3a2ad766f72759eac716e6a74706d9a956ca79d9c6968a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f66656433323130373635343b3a39383f3e3d3c43424140477b7a46797845447f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca060611415161017119f120c130d0e080f09040a0b0500060107020362a5a6939498ab63aa99929796a4a9a877736b909167,
0x9bad61a3a29eac629a956563a79d9c6667a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6b6a6933323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca06f9f141516101711120c130d0e080f09040a0b050006010702036e73a66da57793729894aa76716cab9992979675a9a870a4746460909168,
0x9b74ada3a29eac6562639a95a7669d9c67a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6b6a6833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b050006010702036fa6736ea593779498aa726d64ab9992977696a97160a8a475706c61909169,
0x9b76a3a2ad72759eac716e6774709a956da76c9d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6b696833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca064149f1516101711120c130d0e080f09040a0b050006010702036560a5a693619498aaab99929796a47362a9a8776f666390916a,
0x9ba3a2ad769eac75726f719a9574706ea76d9d9c6ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6a696833323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca064149f1516101711120c130d0e080f09040a0b05000601070203656061a5a6939498ab6662aa99929796a463a9a877736790916b,
0x9bada37465a2629eac63669a9567a76a9d9c6ba118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6f6e6d33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca0739f141516101711120c130d0e080f09040a0b05000601070203a6a57772939894aa767168ab99929796a9a87564a46070696190916c,
0x9b62a3ada2639eac747066679a956aa76b9d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6f6e6c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b0500060107020373a668a593779498aa726964ab999297609676a9a8a46175716590916d,
0x9b63a3ada275669eac716a67749a95706ba79d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6f6d6c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b0500060107020368a67369a593649498aa7760ab999261979665a9a8a476726290916e,
0x9ba3a2ad76679eac75726b9a95a77471709d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f6e6d6c33323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca0689f141516101711120c130d0e080f09040a0b050006010702036964a6a593609498736561aaab9992979677a4a9a8626a666390916f,
0x9b65ada362a2639eac746d66676a9a956e6ba76f9d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f73727133323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca0779f141516101711120c130d0e080f09040a0b05000601070203a6a576939894aa75ab99929796a9a868a464606c6961909170,
0x629ba3ad63a2669eac6e6a676b9a95a7746f9d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f73727033323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b0500060107020377a6a5939894aa766c68ab9992979664a96960a8a461756d65909171,
0x639b66a3a2ad6a679eac756f6b9a95a7749d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f73717033323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b05000601070203a6a5776c93689498aa6d6964ab996092979661a9a8a465766e62909172,
0x9ba3a2ad9eac9a95a776759d9c74a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f72717033323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c4b4a49484f4e4d4c53525150575655545b5a59585f5e5d5ca06c9f141516101711120c130d0e080f09040a0b050006010702036d68a66e69a564936094986f6561aaab99929796a46a62a9a86663776b67909173,
0x619b69ada36c65a262639eac706d66676a6e9a956ba7716f729d9c73a118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f77767533323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180874b8685844a498b8a8948888f8e8d8c4f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b05000601070203a6a5939894aaab99929796a9a8a4686460909174,
0x629b63a3ada26e666a679eac726f6b9a95a7739d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f77767433323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685844b4a8b8a898849488f8e8d8c4f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b05000601070203a6a5939894aa70ab9992979668a9a86c64a4606961716d65909175,
0x63669b6aa3a2ad6f676b9eac9a95a7739d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f77757433323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685844b8b4a8a898849488f8e8d8c4f4e4d4c53525150575655545b5a59585f5e5d5ca09f141516101711120c130d0e080f09040a0b05000601070203a6a570939894aa716c68ab996492976996606da9a8a46165726e62909176,
0x9ba3a2ad9eac9a95a79d9ca118191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f76757433323130373635343b3a39383f3e3d3c43424140474645447b7a79787f7e7d7c83828180878685848b8a4b89884a498f8e8d488c4f4e4d4c53525150575655545b5a59585f5e5d5ca0709f141516101711120c130d0e080f09040a0b0500060107020371a6a5726c68936d69649498aa6e60ab6199659297966fa4a9a8626a6663736b67909177,
0xa8a998ad96a597929b9f909195a67b7a79a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b644465664567464760616263404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939a7fa19c9d7e999ea2a3a783a4acab827d878b8f868a858eaa89818d84888c807c78,
0x8ca8a980987cad96a597929b9f909195a67b7a78a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b644465456667464760616263404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d7f999e7ea2a3a7a4acab83828b877d8f86aa8a8e85898d88848179,
0x8d8985a888a98c9884817d80ad7c9697a5929b9f909195a67b7978a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b446465456646674760616263404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999ea2a3a7a4acab7f837eaa8b828f878e8a867a,
0x8e8a868da889a99885888c8481ad807d9697a57c929b9f909195a67a7978a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b446465454666674760616263404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999ea2a3a7a4acab7f83aa8b8f87827e7b,
0xa8a99879ad7a9697a57b929b9f909195a67f7e7da05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566674445604661624763404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939a83a19c9d82999ea2a3a7a4abac878b868f8a85818e89aa8d84888c80787c,
0x88a8a98c8498817aad807b9697a5929b9f909195a67f7e7ca05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566674445466061476263404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999e83a2a3a7a4acab82788b87798faa868a8e8d89857d,
0x8e8aa88d86a998898c888584ad819697a580929b9f909195a67f7d7ca05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566674445466061476263404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d78999e79a2a3a7a4acab837aaa8b8f87827b7e,
0x8e87a8a9988a8d8986828c8885ad849697a58192809b9f909195a67e7d7ca05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566674445466047616263404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939a78a19c9d79999ea2a3a7a4acab7a7baa8f8b837f,
0xa8a979987aad7d7b9697a57e927f9b9f909195a6838281a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566676061624463454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d87999e86a2a3a78ba4ab85ac8f8a8e89848daa888c7c7880,
0x8ca8a9987d7a7bad7e9697a57f929b9f909195a6838280a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566676061624463454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999e87a2a3a7a4abac8b868f8a857c8eaa89788d88847981,
0x8e8aa8a9988d89867f8c88ad85849697a5929b9f909195a6838180a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566676061446263454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d7c999ea2a3a7a4acab7d7879aa8b7a8f877e7b82,
0xa8a9988e8d8a87898cad8886859697a584929b9f909195a6828180a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566676044616245634647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939a7ca19c9d999e7da2a3a778a4acab797e7a7baa8f8b7f83,
0xa8a98c7d987a7b7ead7f829697a583929b9f909195a6878685a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a744b757677707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d8b999ea2a3a7a4ab8f8aac8e8980aa8d7c7888817984,
0x7aa8a9987b8c887e7fad82839697a5929b9f909195a6878684a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a744b757677707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999e8ba2a3a7a4ab80ac8f8a817c78aa8e798d897d85,
0x7ba88d7ea99889827f8cad88839697a5929b9f909195a6878584a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a744b757677707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999e80a2a3a7a4abac8b817c8f7879aa7d8e8a7a86,
0x8e7fa8a9988d8a83ad8c89889697a5929b9f909195a6868584a05c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b74757677707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d80999e81a2a3a7a4abac7c788b7d79aa8f7a827e7b87,
0x7da87aa9987b8c857e7f82ad8683879697a5929b9f909195a68b8a89a05c5d5e5f58595a5b54555657505152534c4d4e4f74484975764a774b707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d8f999ea2a3a7a48eabac8daa807c7884817988,
0x7aa87ba9987e86827f83ad8c879697a5929b9f909195a68b8a88a05c5d5e5f58595a5b54555657505152534c4d4e4f48744975764a774b707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999e8fa2a3a7a4abac8e84807caa8178798d857d89,
0x7b7e82a8a9987f8d8783ad8c9697a5929b9f909195a68b8988a05c5d5e5f58595a5b54555657505152534c4d4e4f48744975764a4b77707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999ea2a3a7a4ab8f84ac8085817c78aa797d8e867a8a,
0xa8a9988ead8d9697a5928c9b9f909195a68a8988a05c5d5e5f58595a5b54555657505152534c4d4e4f487449754a764b77707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d84999e85a2a3a780a4abac86817c78877d79aa827a7e7b8f837f8b,
0x7981a8a9847d7a987b88857e7f828683ad89878a9697a5928b9b9f909195a68f8e8da05c5d5e5f58595a5b54555657505152534c4d4e4f7475767748494a4b707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999ea2a3a7a4abacaa807c788c,
0x7a7ba8867ea998827f8a8783ad8b9697a5929b9f909195a68f8e8ca05c5d5e5f58595a5b54555657505152534c4d4e4f7475764877494a4b707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999ea2a3a7a4abac8880aa847c78817989857d8d,
0x7b7e82877fa8a998838bad9697a5929b9f909195a68f8d8ca05c5d5e5f58595a5b54555657505152534c4d4e4f7475764877494a4b707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d999ea2a3a7a488abac8984807c8178aa85797d8a867a8e,
0xa8a998ad9697a5929b9f909195a68e8d8ca05c5d5e5f58595a5b54555657505152534c4d4e4f7475764877494a4b707172736c6d6e6f68696a6b646566676061626344454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b14151617101112130c0d0e0f08090a0b040506070001020394939aa19c9d88999e89a2a3a7a4ab8a84ac8085817c8678797daa877a827e7b8b837f8f,
0xa3a2181c2019212c241d9b281a25291b2d261e222a1f272e232b2f9ead9aaca79d9ca148494c4a4b4d50514e4f54525553565857595c5a5d5b5e5f303132343335383639373a3c3b3d3e3f4041424443454647a6a078797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f9fa59592989796aaab93a9a8141008150c040009110d160112050e0f17020a1306030b0799a491946064687461696c70656d7175626e727663666a6f676b737790,
0xa3a29b181c2019212c241d1a28251b291e262d222a1f272e232b2f9ead9aaca79d9ca148494c4a4b4d50514e4f54525553565857595c5a5d5b5e5f303132343335383639373a3c3b3d3e3f4041424443454647a6a078797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f9fa59592989796aaab93a9a8141008150c041109000d160112050e0f17020a1306030b0799a490946064687461696c70656d7175626e727663666a6f676b737791,
0xac484c50495c5154584d554a595d564b5a4e5e52574f535b5f9d9ca7a1a0303431383935323c4440333d36413e3a4537423f3b464347ad9f78797a7b7c7d7e807f8182838485868788898a8c8b8d8e8fa59b95909198aa14151016110c08120d0904170e0001050f130a9302060b0307ab9499747075686c716476696d60726e6165776f736a62666b6367a42c28202d241c2921182e252a19261d2f272b221a1e1b231f9796a9a89aa3a29ea692,
0xada3a2ac9ea79d9c9aa17b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c333237313630353b3a34393f383e3d433c424147404645444b4a4f494e484d53524c575156505b55545a5f59585e5d5ca09f1b1a1f1e1923181d22941c2721262b20252f2a24292e282d2ca5a6636762666b616a65606f73646e696d7768726c717670757498aa03070b0602920a130f0501170e00120d090416110c081510149796ab9190a9a89b95a49993,
0xad951713160b0f1215070a0e11060d1014030c09050208040100a3a2ac9ea79a9d9ca17b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c333231373036353b343a39383f3e3d3c43424140474645444b4a4f494e484d53524c51575056555b545a595f585e5d5ca09f1b1a1f1e1923181d22931c272b262125202f2a24292e282d2ca5a6636762666b6a61656f73606e7764696d7298686c7176707574aaab92979699a9a8a490919b94,
0xad0004080109140c0510020d1103150e06120a160f070b131794a3a29eac9a6061646268656369666c676d6a706e746b716f7275767377a718191c1a201d1b211e241f25222826232c29272a2d2b2e2f9d9ca148494a4b4c4d4e504f5152535455565758595a5c5b5d5e5f303132333435363738393a3b3c3d3e3f4041424344454647a0a678797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f9fa5919092979698aa9ba9a8ab93a49995,
0x9d9ca7a03034383139443c3540323d4133453e363a42a1373f463b43479fada578797a7c7b7d807e817f82848385868788898a8c8b8d8e8f9b95989091aa93141015080c111604090d12000e1701050f130a02060b0307ab9499747075686c71646976606d72616e65776f736a62666b6367a42c28202d241c182129252e192a1d26272f1a222b1e1b231f92a9a8979aa3a2a69eac484c505c495154584d55595d4a565a5e4b4e52574f535b5f96,
0x9d9ca7a03034383139443c3532403d3341363e45a13a42373f463b43479fad7879a57a7c7b7d807e817f82848385868788898a8c8b8d8e8f9b95989091aa93141015080c111604090d12000e1701050f130a02060b0307ab9499747075686c716476696d6072616e65776f736a62666b6367a42c28202d241c292118252e192a1d26272f1a222b1e1b231f92a9a8969aa3a2a69eac484c505c495154584d55595d4a565a5e4b4e52574f535b5f97,
0xa8a9787c7980817d847a8c88857b897e868d828a7f878e838b8fad9b95969790919214151016110c08120d0904170e00130f05010a0b060207039374757076716c6894726d6964776e60736f65616a6b66626763ab2c2d282e2924202a25211c2f2618191d272b22991a1e231b1faaa6a49a5c585d5054594c5e5155485a56494d5f575b524a4e534b4f9ea2a3a0444038453c344139309c9d463d42313e35473f433a3236333b37a5ac9fa7a198,
0xadaca3a2a79e7b7a7f797e787d83827c81878086858b848a898f888e8d8c9d9ca133323736313b30353a9a343f393e43383d47423c41464045449fa04b4f4a4e5349524d48575b4c5651555f505a54595e585d5ca5a6ab1b1f231e1a98222b271d192f26182a25211c2e2924202d282caa67636b66626a736f6577616e60726d696476716c6875707492979694a9a89190070b0306130a02170f0e051216010d110915000c041008149ba4959399,
0xad9b9091ac2f2b2e23272a2d1f2226291e25282c1b24211d1a201c191877737675726f716b746e706a6d676c66696365686264616095a717161513141211100f0e0d0c0b0a09070806050403020100949d9c93a17b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c33323736313b30353a99343f433e393d3847423c41464045449fa0ab4b4f4a4e5352494d575b48565f4c51555a5054595e585d5ca5a4aa98a9a8a6969792a3a29e9a,
0x6064686174696c70656d6271756e637266766a6f676b7377a3a291181c2019212c241d90281a25291b2d261e2a222e271f232b2f9ead9aaca79d9c48494c504a4d514b544e554f58525c565953575a5d5e5b5fa1a63031343238353339363c373d3a403e3b44413f4245434647a09f78797a7b7c7d7e7f808182838485868788898a8b8c8d8e8fa592979698aa95a9a8ab9399a414080400100c090115110d0516120e020f0a060317130b07949b,
0x9697925f5b534f575e525a5d564e594b55a7584a5c544d5150494c48a6ad9b9091952f2e2d2b2c2a29282726252324221f211e201d1b1c1a191877767573747271706f6e6d6b6c6a6769666865636462616017161514131211100f0e0d0c0b0a09080706050403020100949a937b7a797f787e7d837c828180878685848b8a89888f8e8d8c99a19eaba4a2a3aa9f37333b36323a433f47a5353e31423d4698303941453c344038449da8a9aca09c,
0x9697925f5b534f575e525a4e565d4b59554a585c544d5150494c48a7a6ad9b9091952f2e2d2b2c2a29282726252324221f211e201d1b1c1a191877767573747271706f6e6d6b6c6a6769666865636462616017161514131211100f0e0d0c0b0a09080706050403020100949a937b7a797f787e7d837c828180878685848b8a89888f8e8d8c99a19eaba4a2a3aa9f37333b36323a43a53f47353e31423d4698413930453c344038449ca8a9aca09d,
0x9b90912f2b232e271f2a222d261e291b25281a2c241d2120191c18ad7773766b6f7275676a6e71666d7074636c6265696861646095ac17131615120f11140b0e100a0d070c0609030508020401009493a7997b7a7f797e787d83827c81878086858b848a898f888e8d8ca19d9caba4333732363b9f3a31353f43473e30423d393446413c38454044aaa5a098a2a34f4b534e5b524a5f57564d5a495e555951485d544c58505ca8a99697a6929a9e,
0x9697ad929b78797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909195a6747576707771726c736d6e686f6964146a6b1565166010661761116712620c13630d0e080f09040a0b050006010702032c2d2e282f292a242b25262027211c22231d181e191f1a1b94935c5d5e58595f5a54505551565b4c57a0484d5249534e4a4f4b999aaba444454046413c38423d3934473e30433f35313a9e3b36323337a2a3aa9c9dac98a7a1a8a9a59f,
0x9697a19230343138393532333cad363d4044373a3e413b3f42454643479b9091a6957b7a79787f7e7d7c83828180878685848b8a89888f8e8d8c74757677707172736c6d6e6f68696a6b646566676061626314151617101112130c0d0e0f08090a040b050600070102032c2d2e2f28292a2b242526272021221c231d1e181f191a1b94935c5d5e58595f5a5455505b56514c579f484d5249534e4a4f4b999aaba4aaa59ea2a398a8a9ac9d9ca7a0,
0x47433b463f3796423a97453e3641333d4032443c353938313430a092ada69b5f5b5e5d5a5c59575856535552544f4e51504d4b4a4c49489091952f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191877767574737271706f6e6d6c6b6a6968676665646362616017161514131211100f0e0d0c0b0a0908070605040302010094939a7b7a797f787e7d837c828180878685848b8a89888f8e8d8c999c9d9eaba4a2a3aaaca7989fa5a8a9a1,
0x2f2b231f27222e1e2a1b262d291a251d2824212c19201c1890919b77736b676f766a72ad756e6671636d7062746c6569686164609517131615120f0b110e0a0714100d060c03090502080401009493ac99a77b7a7f7e7978837d827c878186808b85848a8f89888e8d8caba4a19d9c9f37333b36323a433f3531473e30423d393446413c38454044aaa5a0989e4f4b534e4a525b575f4d56495a555e4851595d544c58505ca9a8a3a69697929aa2,
0x2f2b231f27222e1e2a1b262d291a251d2824212c19201c1890919b77736b676f766a72666e7563716dad6270746c6569686164609517131615120f0b110e0a0714100d060c03090502080401009493ac99a77b7a7f7e7978837d827c878186808b85848a8f89888e8d8caba4a19d9c9f37333b36323a433f3531473e30423d393446413c38454044aaa5a0989e4f4b534e4a525b575f4d56495a555e5951485d544c58505ca9a8a2a69697929aa3,
0xac7b7a7f7e7983787d827c8781868b8085848a8f89888e8d8ca7aba3a2a19d9c9e333732363b3a31353f43303e4734393d42383c41464045449fa04b4f4a4e53a552494d575b5f56485a55514c5e5954505d585c9aaa98a61f1b231e1a222b272f1d26192a25182e21291c242d20282c92979667636b66736a62776fa9a86e657261766d716960756c64706874949190070b031306170a0f020e1205160d011115090c00100408149b999593ada4,
0xad967879977a7c7b7d807e817f82848385868788898a8c8b8d8e8f929b909195141516101117120c0d08130e090f040a05000b0106070203747576707177726c686d696e73646fa660656a616b6662676393942c2d282e29242a2f202521262b1c27181d2219231e1a1f1b99ab9a5c5d585e5954505a55514c5f56485b574d4952a4534e4a4b4faaa09ea2a3444038453c34413930463d42313e359c473f9d433a32363b333798aca7a1a8a99fa5,
0xaca79d9cad484c4950514d4a4b544e55585c4f52565953575a5d5e5b5fa19b303134323335383936373c3a3d3b3e403f414442454346479091a09578797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f9f141516101117120c0d08130e090f040a05000b0106070203747576707177726c6d68736e69646fa560656a616b6662676393942c2d282e2924202a252f211c262b27181d1922231e1a1f1b99abaa98a4a9a89aa3a296979e92a6,
0x9697925f5b535e574f5a525d564e594b559c584a5c544d5150494c489da6ad9b90912f2b2e2d2a27292c23262822251f241e211b1d201a1c191895777376757274716f706e6b6d6a6c676669686563626461609a17161513141211100f0e0d0b0c0a0709060805030402010094939e99a2a37b7a7f7e7978837d827c878186808b85848a8f89888e8d8ca4abaaaca1989fa5a8a9373b434733363a3f323e4246353d414531393c4030343844a0a7,
0x98787c8079818c847d887a85897b8d867e828a7f878e838b8fadaa959bab939091141008150c04110900160d12010e05170f130a02060b03079994747068756c646069716d766172656ea46f77626a7366636b672c20281c242d182129252e192a1d26272f1a222b1e1b231f929697a69aa2a3a99e5c504c584854515d5949555e4d5a564a57525f4e5b4b534fa09d9cac44383430403c393145413d3546423e323f3a363347433b37a7a1a59fa8,
0x98787c8079818c847d7a88857b897e868d828a7f878e838b8fadaa959bab939091141008150c04110900160d12010e05170f130a02060b03079994747068756c647169606d766172656ea46f77626a7366636b672c20281c242d182129252e192a1d26272f1a222b1e1b231f929697a69aa2a3a89e5c504c584854515d5949555e4d5a564a57525f4e5b4b534fa09d9cac44383430403c393145413d3546423e323f3a363347433b37a7a1a59fa9,
0xada8a99b95909196979214151016110c08120d0904170e00130f05010a0b06020703939474757076716c68726d6964776e6061656f736aab62666b6367992c282d2024292e1c21252a18262f191d272b221a1e231b1f98a6a49a5c585d5054595e4c51555a48565f494d575b524a4e534b4fa5a09ea2a3444045383c414634393d42303e4731353f433a32363b33379f9c9da1a7ac8c88808d847c8981788e858a79867d8f878b827a7e7b837faa,
0x7b7a7f7e7983787d82ac7c8781868b80858f8a84898e888d8ca7a4a3a2a19d9c9e333732363b3a3135303f433e3439473d42383c41464045449fa09a4b4f4a4e5352494d57485b564c5f51555a5054595e585d5ca5a6991b1f1a1e2322191d272b18262f1c21252a2024292e282d2c9863676b6662aa6a736f6561776e60726d696476716c687570749492979607030b06020a130f0501170e00120d090416110c08151014939190a9a89b95adab,
0x92a6ad9b90919a2f2b2e23272a2d1f2226291e25282c1b241a1d2120191c187773766b6f7275676a6e71666d7074636c69656268646160959e17131615120f110b140e100a0d070c0609030508020401009493a2a399a47b7a7f7e7983787d82ab7c878b868185808f8a84898e888d8caaa7a19f98a5373b334336473a3f323e4235463d314145393c3040343844a8a99c9da05f5b534f57524e4b5e5a564a5d59554d585451495c504c489697ac,
0x9993950004080109140c0510020d1115030e06120a160f070b1317946064686169746c657062a36d7163756e66a2726a766f676b73779e181c1920211d242c1a28251b291e262d222a1f272e232b2f91909b9aaca79d9ca6484c4950514d4a544b5c58554e5956524f5d5a57535e5b5fa130313438323539333ca0363d4044373a3e413b3f4245464347929f9796a578797c7a807d7b817e847f85828886838c89878a8d8b8e8f98a9a8aaaba4ad]

def row := packedByte packedRows
private def packedInv : Array Nat := #[
0xada8131a0f0ea6212006aaa9a23d3ba7a4a304a5081b1514acab16190d0a8a8988878e8d8c8b9291908f969594939a9998979e9d9c9b272524232b2928262f2d2c2a3332302e383634313a3937355a5958575e5d5c5b6261605f666564636a6968676e6d6c6b7271706f767574737a7978777e7d7c7b8281807f868584834241403f464544434a4948474e4d4c4b5251504f56555453181009031c120c051d171107221f0b023e3c1e01a1a09f00,
0xaca5121a0f0ea31f1e07a7a69f3b39a4a1a004a2091b1413aba815160c0b878685848b8a89888f8e8d8c93929190979695949b9a999825232221292726242d2b2a2831302e2c3634322f38373533575655545b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c838281803f3e3d3c43424140474645444b4a49484f4e4d4c53525150110a05ad190d0603181008021d1c01aa3a2017a99e9d009c,
0xaa9f0f160e0d9c1a1905a2a19834339e9a99049b08171110a9a515120a09807f7e7d84838281888786858c8b8a89908f8e8d949392911f1d1c1b2321201e272524222b2a2826302e2c2932312f2d504f4e4d54535251585756555c5b5a59605f5e5d64636261686766656c6b6a69706f6e6d74737271787776757c7b7a79383736353c3b3a39403f3e3d44434241484746454c4b4a490703ada70c02aca80601aba6140ba4a01813a39d97009695,
0xaa9e0e140d0c9a171607a1a09531309d979604980815100fa8a313110a097d7c7b7a81807f7e85848382898887868d8c8b8a91908f8e1c1a1918201e1d1b2422211f282725232d2b29262f2e2c2a4d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e65646362696867666d6c6b6a71706f6e757473727978777635343332393837363d3c3b3a41403f3e454443424948474605ada9a406aca7a503aba6a20b029f9c12019b9900949392,
0xada710180d0ca41f1e05a9a89f3a38a6a1a004a207191211acaa13170b0a878685848b8a89888f8e8d8c93929190979695949b9a999824222120282625232c2a2927302f2d2b3533312e37363432575655545b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c838281803f3e3d3c43424140474645444b4a49484f4e4d4c535251501a0f09031c160e061d1b15083b3914029e9d9c00a3a5ab01,
0xaca30f170d0c9f1c1b06a5a49b3736a29d9c049e08181110aba812130a0983828180878685848b8a89888f8e8d8c939291909796959422201f1e262423212a2827252e2d2b2933312f2c3534323053525150575655545b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c3b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c0e0503aa160702ad150b01a91d1aa7a19a990098a0a61419,
0xab9f0d140c0b9c171606a2a19733319e9998049a08150f0eaaa613100a097f7e7d7c83828180878685848b8a89888f8e8d8c939291901d1b1a19211f1e1c25232220292826242e2c2a27302f2d2b4f4e4d4c53525150575655545b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c73727170777675747b7a7978373635343b3a39383f3e3d3c43424140474645444b4a494805ada9a507aca7a403a8a3a012029d9b9600959401111832,
0xad9e0b110a099b151405a3a295302e9d9796049906120d0caca7100e08077d7c7b7a81807f7e85848382898887868d8c8b8a91908f8e1a1817161e1c1b1922201f1d262523212b2927242d2c2a284d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e65646362696867666d6c6b6a71706f6e757473727978777635343332393837363d3c3b3a41403f3e454443424948474603aba8a102a9a6a0aaa59f9c01a49a98009493920f132f31,
0xada60d150b0aa21b1a05a9a89c3836a59e9d04a006160f0eacaa1014090884838281888786858c8b8a89908f8e8d949392919897969522201f1e262423212a2827252e2d2b2933312f2c3534323054535251585756555c5b5a59605f5e5d64636261686766656c6b6a69706f6e6d74737271787776757c7b7a79807f7e7d3c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d18130c031c171207371d19119b9a99009fa1a402a3a7ab01,
0xaca40f170d0ca11d1c05a7a69c3837a39e9d049f07181110abaa12160b0884838281888786858c8b8a89908f8e8d94939291989796952321201f272524222b2928262f2e2c2a3432302d3635333154535251585756555c5b5a59605f5e5d64636261686766656c6b6a69706f6e6d74737271787776757c7b7a79807f7e7d3c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d190e06ad1b150a031e1a14029b9a0099a0a2a913a5a80109,
0xaca00e130d0c9c191805a4a39834329f9a99049b0714100faba811120908807f7e7d84838281888786858c8b8a89908f8e8d949392911e1c1b1a22201f1d262423212a2927252f2d2b2831302e2c504f4e4d54535251585756555c5b5a59605f5e5d64636261686766656c6b6a69706f6e6d74737271787776757c7b7a79383736353c3b3a39403f3e3d44434241484746454c4b4a4906ada9a20baaa7a103a69e9d97009695a5021733010a1516,
0xada30c130b0a9d171605a6a5983332a19a99049b06140e0dacaa120f0807807f7e7d84838281888786858c8b8a89908f8e8d949392911e1c1b1a22201f1d262423212a2927252f2d2b2831302e2c504f4e4d54535251585756555c5b5a59605f5e5d64636261686766656c6b6a69706f6e6d74737271787776757c7b7a79383736353c3b3a39403f3e3d44434241484746454c4b4a4903aba9a202a8a4a0a79f9e9c009796950111193409101518,
0xada30e160d0c9f1b1a05a6a59a3633a29c9b049d0717100faca811150b0a8281807f868584838a8988878e8d8c8b9291908f96959493201e1d1c2422211f282625232c2b2927312f2d2a3432302e5251504f565554535a5958575e5d5c5b6261605f666564636a6968676e6d6c6b7271706f767574737a7978777e7d7c7b3a3938373e3d3c3b4241403f464544434a4948474e4d4c4b191409ab35181303999897009ea00212a1a4aa08a7a90106,
0xaca20e160c0b9e1b1a05a5a49a3635a19c9b049d0717100faba9111509088281807f868584838a8988878e8d8c8b9291908f96959493211f1e1d25232220292726242d2c2a2832302e2b3433312f5251504f565554535a5958575e5d5c5b6261605f666564636a6968676e6d6c6b7271706f767574737a7978777e7d7c7b3a3938373e3d3c3b4241403f464544434a4948474e4d4c4b180a03a81c1402a7999800979fa01319a3a60112aaad060d,
0xaca10d140b0a9d1a1905a4a3993534a09b9a049c06150f0eaba81013080781807f7e85848382898887868d8c8b8a91908f8e95949392201e1d1c2422211f282625232c2b2927312f2d2a3332302e51504f4e55545352595857565d5c5b5a61605f5e65646362696867666d6c6b6a71706f6e75747372797877767d7c7b7a393837363d3c3b3a41403f3e45444342494847464d4c4b4a1203aaa21802a79f980097969ea6171ba5a90916ad010c11,
0xada30d150c0b9e1a1905a5a49a3634a29c9b049d07160f0eaca9101109088281807f868584838a8988878e8d8c8b9291908f96959493201e1d1c2422211f282625232c2b2927312f2d2a3332302e5251504f565554535a5958575e5d5c5b6261605f666564636a6968676e6d6c6b7271706f767574737a7978777e7d7c7b3a3938373e3d3c3b4241403f464544434a4948474e4d4c4b0aaba8a114a7a09f00999897a6031b35aa02131801061217,
0xaca00e140d0c9b181706a4a397332c9f9998049a0815100faba811130b0a7f7e7d7c83828180878685848b8a89888f8e8d8c939291901d1b1a19211f1e1c25232220292826242f2d2a2731302e2b4f4e4d4c53525150575655545b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c73727170777675747b7a7978373635343b3a39383f3e3d3c43424140474645444b4a4948321612a7969594009c9ea6039da10209a2a5ad07a9aa0105,
0xaca10f170d0c9d1a1906a4a3993531a09b9a049c07181110aba812160b0881807f7e85848382898887868d8c8b8a91908f8e95949392201e1d1c2422211f282625232c2b2927322f2d2a3433302e51504f4e55545352595857565d5c5b5a61605f5e65646362696867666d6c6b6a71706f6e75747372797877767d7c7b7a393837363d3c3b3a41403f3e45444342494847464d4c4b4a1b15039f989700969ea70214a2a60a13a5a9010eaaad0509,
0xaba10e160c0b9e1c1b05a3a29a3633a09c9b049d0717100faaa7111509088281807f868584838a8988878e8d8c8b9291908f96959493211f1e1d25232220292726242d2c2a2832302e2b3534312f5251504f565554535a5958575e5d5c5b6261605f666564636a6968676e6d6c6b7271706f767574737a7978777e7d7c7b3a3938373e3d3c3b4241403f464544434a4948474e4d4c4b1a03a69f99009897a5021419a4a91318a8ac0612ad010a0d,
0xada80f170e0da41e1d06aaa99f3b38a7a1a004a308181110acab12130a09878685848b8a89888f8e8d8c93929190979695949b9a999825232221292726242d2b2a2831302e2c3634322f39373533575655545b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c838281803f3e3d3c43424140474645444b4a49484f4e4d4c5352515003a6a5a2009e9d9c161c203a020c1b1f0107151a050b1419,
0xab9c0b100a0996131205a1a0912d239a9392049506110d0caaa50e0f0807797877767d7c7b7a81807f7e85848382898887868d8c8b8a181615141c1a1917201e1d1b2524211f2a2826222c2b2927494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e65646362696867666d6c6b6a71706f6e7574737231302f2e35343332393837363d3c3b3a41403f3e45444342908f8e00949799a4989da3a99b9eac039fa2a802a6a7ad01,
0xac9f11170f0e9c1a1906a1a098342c9e9a99049b08181312aaa514160d0c807f7e7d84838281888786858c8b8a89908f8e8d949392911f1d1c1b2321201e272524222b2a2826312f2d293332302e504f4e4d54535251585756555c5b5a59605f5e5d64636261686766656c6b6a69706f6e6d74737271787776757c7b7a79383736353c3b3a39403f3e3d44434241484746454c4b4a49979600959da40315a3a9020ba2a70710a6a8010aabad0509,
0xaaa211190d0c9f1d1c06a4a39b3730a19d9c049e071a1312a9a514180a0983828180878685848b8a89888f8e8d8c939291909796959422201f1e262423212a2827252e2d2b2934322f2c3635333153525150575655545b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c3b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c9a009998a003171ba8020b16a6ab0f15a7ac0510ad01080e,
0xada812190f0ea6222107aaa9a23e38a7a4a304a50a1a1413acab15180c0b8a8988878e8d8c8b9291908f969594939a9998979e9d9c9b282625242c2a2927302e2d2b3433312f3a3735323c3b39365a5958575e5d5c5b6261605f666564636a6968676e6d6c6b7271706f767574737a7978777e7d7c7b8281807f868584834241403f464544434a4948474e4d4c4b5251504f5655545300a1a09f0320233d0d171d1f02081c1e0106101b05091116,
0xa7a617120807a41a1b0fadaca02321a8a2a1aaa513160c09a31f1e0da9ab706f6e6d74737271787776757c7b7a79807f7e7d848382819f9e9d9c9b9a999897969594939291908f8e8d8c8b8a8988403f3e3d44434241484746454c4b4a49504f4e4d54535251585756555c5b5a59605f5e5d64636261686766656c6b6a69150e060318110b0419141005201d0a0224221c0187868500393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa5a417110908a1181a0eacab9d211fa69f9ea9a212130b0aa01d1c0da8aa6d6c6b6a71706f6e75747372797877767d7c7b7a81807f7e9c9b9a999897969594939291908f8e8d8c8b8a89888786853d3c3b3a41403f3e45444342494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e6564636269686766100704ad160c0503150f06021b1901a7201e14a38483008236373839323334352e2f30312a2b2c2d2627282922232425,
0xa3a0130e07069b14150dabaa961a19a49897a89f120f09089a18170ca5a7666564636a6968676e6d6c6b7271706f767574737a7978779594939291908f8e8d8c8b8a898887868584838281807f7e363534333a3938373e3d3c3b4241403f464544434a4948474e4d4c4b5251504f565554535a5958575e5d5c5b6261605f0503ada20b02aca60401a9a1110a9e9c16109d997d007c7b2f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa29e110d07069a12130cabaa931716a39695a79d100e09089915140aa4a663626160676665646b6a69686f6e6d6c73727170777675749291908f8e8d8c8b8a898887868584838281807f7e7d7c7b33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c04ada89f05aca5a003a9a19c0b029b980f019794007a79782c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b,
0xa7a6150f0605a3171a0cadac9d201ea8a09faaa410140a09a21c1d0ba9ab6d6c6b6a71706f6e75747372797877767d7c7b7a81807f7e9c9b9a999897969594939291908f8e8d8c8b8a89888786853d3c3b3a41403f3e45444342494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e6564636269686766160e080319130d041b181207211f1102848382009ea1a50136373839323334352e2f30312a2b2c2d2627282922232425,
0xa4a3140e07069f15160cadac991d1ca59b9aa9a20f1009089e1a190ba8aa696867666d6c6b6a71706f6e75747372797877767d7c7b7a9897969594939291908f8e8d8c8b8a898887868584838281393837363d3c3b3a41403f3e45444342494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e656463620d0403a7130502ab120a01a61b18a19d807f007e9ca01117323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa3a1110c07069b12130bacab951917a49897a9a0100d09089a15140aa5a865646362696867666d6c6b6a71706f6e757473727978777694939291908f8e8d8c8b8a898887868584838281807f7e7d35343332393837363d3c3b3a41403f3e45444342494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e04ada79f05aaa29e03a69d9c0f0299967c007b7a010e16182e2f30312a2b2c2d26272829222324251e1f20211a1b1c1d,
0xa5a20e0a05049a0f1009adac931614a69796aba10d0b070699131208a7a863626160676665646b6a69686f6e6d6c73727170777675749291908f8e8d8c8b8a898887868584838281807f7e7d7c7b33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c03aaa39d02a4a09ca99f9b98019e9594007a79780c1115172c2d2e2f28292a2b24252627202122231c1d1e1f18191a1b,
0xa6a5120c0504a213160aadac9a1e1ca79e9daaa40d110807a1171909a9ab6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b999897969594939291908f8e8d8c8b8a89888786858483823a3938373e3d3c3b4241403f464544434a4948474e4d4c4b5251504f565554535a5958575e5d5c5b6261605f6665646315100b031a140f061d1b180e81807f009b9ca0029fa3a801333435362f3031322b2c2d2e2728292a232425261f202122,
0xa6a5140e0605a016170cadac9a1e1da79d9ca9a40f130a079f1a1b0ba8aa6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b999897969594939291908f8e8d8c8b8a89888786858483823a3938373e3d3c3b4241403f464544434a4948474e4d4c4b5251504f565554535a5958575e5d5c5b6261605f66656463150d04ab191209031c1811028180007f9b9ea310a1a20108333435362f3031322b2c2d2e2728292a232425261f202122,
0xa5a3100d06059c11130cadac961a18a69897aaa20e0f08079b17160ba7a8666564636a6968676e6d6c6b7271706f767574737a7978779594939291908f8e8d8c8b8a898887868584838281807f7e363534333a3938373e3d3c3b4241403f464544434a4948474e4d4c4b5251504f565554535a5958575e5d5c5b6261605f04aba49e0aa9a19d03a09a997d007c7b9f021519010912142f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa7a5100b05049e11120aadac961918a89998aba40f0c07069d151408a9aa666564636a6968676e6d6c6b7271706f767574737a7978779594939291908f8e8d8c8b8a898887868584838281807f7e363534333a3938373e3d3c3b4241403f464544434a4948474e4d4c4b5251504f565554535a5958575e5d5c5b6261605f03a6a39f02a2a09ca19b9a97007d7c7b010e171a090d13162f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa5a3130d06059f14150cadac981c1aa69b9aaaa20e120a099e16190ba9ab686766656c6b6a69706f6e6d74737271787776757c7b7a7997969594939291908f8e8d8c8b8a89888786858483828180383736353c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d54535251585756555c5b5a59605f5e5d64636261181108a81b1710037f7e7d00999c020f9da0a707a1a40104313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa6a4130d06059e14160badac981c1ba79a99aaa30e1208079d17190aa8a9686766656c6b6a69706f6e6d74737271787776757c7b7a7997969594939291908f8e8d8c8b8a89888786858483828180383736353c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d54535251585756555c5b5a59605f5e5d64636261150903a21a1102a17f7e007d9b9c10189fa0010fa5ab040c313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa4a3110c05049d12140aadac971b1aa59998aaa20d1007069c171809a6a9676665646b6a69686f6e6d6c73727170777675747b7a7978969594939291908f8e8d8c8b8a898887868584838281807f373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c636261600f03a89e1602a19b7e007d7c9aa015199fa70813ab010b0e303132332c2d2e2f28292a2b24252627202122231c1d1e1f,
0xa5a4120c06059f14150badac981c1aa69a99aba30d0e08079e17180aa7a8686766656c6b6a69706f6e6d74737271787776757c7b7a7997969594939291908f8e8d8c8b8a89888786858483828180383736353c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d54535251585756555c5b5a59605f5e5d6463626109aaa29d11a19c9b007f7e7da003191ba902101601040f13313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa5a3110d07069c12130cadac951917a69796aaa20e100a099b14150ba7a965646362696867666d6c6b6a71706f6e757473727978777694939291908f8e8d8c8b8a898887868584838281807f7e7d35343332393837363d3c3b3a41403f3e45444342494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e18160fa17c7b7a00989aa003999d02089e9fab05a4a801042e2f30312a2b2c2d26272829222324251e1f20211a1b1c1d,
0xa5a3140e06059d15160cacab971b1aa69998aaa20f130a079c17180ba7a9676665646b6a69686f6e6d6c73727170777675747b7a7978969594939291908f8e8d8c8b8a898887868584838281807f373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a59585f5e5d5c636261601912039b7e7d007c9aa102119ea009109fa4010da8ad0408303132332c2d2e2f28292a2b24252627202122231c1d1e1f,
0xa4a2130d06059d14160bacab981c1ba59a99a9a10e1208079c171a0aa6a7686766656c6b6a69706f6e6d74737271787776757c7b7a7997969594939291908f8e8d8c8b8a89888786858483828180383736353c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d54535251585756555c5b5a59605f5e5d646362611903a09b7f007e7d9f0211189ea81015a3aa040fad01090c313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa7a6140e0706a416180dadac9d211fa8a09faba50f100908a21b1c0ca9aa6d6c6b6a71706f6e75747372797877767d7c7b7a81807f7e9c9b9a999897969594939291908f8e8d8c8b8a89888786853d3c3b3a41403f3e45444342494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e656463626968676603a3a19e00848382131a1e20020b191d01051217040a111536373839323334352e2f30312a2b2c2d2627282922232425,
0xa3a00d0a0504970e0f09acab8f1312a49291a89f0b0c070696101108a7a95f5e5d5c63626160676665646b6a69686f6e6d6c737271708e8d8c8b8a898887868584838281807f7e7d7c7b7a7978772f2e2d2c33323130373635343b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c53525150575655545b5a5958767574009093959e94999da6989aaa039b9ca502a1a2ad0128292a2b24252627202122231c1d1e1f18191a1b14151617,
0xa3a0141008079b15160eacab961a19a49897a99f11130c0b9a17180da5a8666564636a6968676e6d6c6b7271706f767574737a7978779594939291908f8e8d8c8b8a898887868584838281807f7e363534333a3938373e3d3c3b4241403f464544434a4948474e4d4c4b5251504f565554535a5958575e5d5c5b6261605f7d7c007b999e03129da7020a9ca2050fa1a60109aaad04062f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa2a0161007069e17180dabaa991d1ca39b9aa89f111509089c191a0ba4a5696867666d6c6b6a71706f6e75747372797877767d7c7b7a9897969594939291908f8e8d8c8b8a898887868584838281393837363d3c3b3a41403f3e45444342494847464d4c4b4a51504f4e55545352595857565d5c5b5a61605f5e6564636280007f7e9d03141ba7020a13a1a90e12a6ac040fad01050c323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa7a616110908a4191c0eadaca02422a8a2a1aba512150b0aa31d200da9aa706f6e6d74737271787776757c7b7a79807f7e7d848382819f9e9d9c9b9a999897969594939291908f8e8d8c8b8a8988403f3e3d44434241484746454c4b4a49504f4e4d54535251585756555c5b5a59605f5e5d64636261686766656c6b6a6900878685031f21230c141a1e0206181b01050f1704071013393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa8081e14050604a6101b1516aba91a190d0ea722210facada32624aaa4a55b5a59585f5e5d5c63626160676665646b6a69686f6e6d6c84858687808182837c7d7e7f78797a7b74757677707172739c9d9e9f98999a9b94959697909192938c8d8e8f88898a8b18110a031c130c071d17120923200b0227251f01a2a1a00054555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b,
0xa5091c13050604a3101b1415a9a71a190e0fa4201f0dabaca02422a8a1a2585756555c5b5a59605f5e5d64636261686766656c6b6a69818283847d7e7f80797a7b7c75767778717273746d6e6f70999a9b9c95969798919293948d8e8f90898a8b8c85868788120b07ad180c080317110a021e1d01aa232116a69f9e009d515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa00718100506049d0d171112a7a315160e0f9e1b1a0ca8aa991d1ca49a9b51504f4e55545352595857565d5c5b5a61605f5e656463627a7b7c7d76777879727374756e6f70716a6b6c6d66676869929394958e8f90918a8b8c8d86878889828384857e7f80810903ada60b02aca90801aba5140aa29f1913a19c980097964a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0x9f09160f0506049a0c151011a6a012140d0e9d18170aa7a9961a19a498994e4d4c4b5251504f565554535a5958575e5d5c5b6261605f7778797a737475766f7071726b6c6d6e6768696a636465668f9091928b8c8d8e8788898a838485867f8081827b7c7d7e07adaaa208aca8a303aba5a10b029e9c13019b97009594934748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa7071b11050604a50e191213aba91814090ca61f200dacada02321aaa2a3585756555c5b5a59605f5e5d64636261686766656c6b6a69818283847d7e7f80797a7b7c75767778717273746d6e6f70999a9b9c95969798919293948d8e8f90898a8b8c858687881a100b031d170f081e1c160a242215029f9e9d00a1a4a801515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa30819100506049f0e181112a8a617160c0da21d1c0babac9c201fa79d9e54535251585756555c5b5a59605f5e5d64636261686766657d7e7f80797a7b7c75767778717273746d6e6f70696a6b6c95969798919293948d8e8f90898a8b8c85868788818283840f0703aa150902ad140a01a91e1ba5a19b9a0099a0a4131a4d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c2526272821222324,
0xa108160e0506049d0b150f10a7a013140c0d9e18170aa8ab981c1aa59a9b504f4e4d54535251585756555c5b5a59605f5e5d64636261797a7b7c75767778717273746d6e6f70696a6b6c65666768919293948d8e8f90898a8b8c85868788818283847d7e7f8007adaaa409aca6a303a9a29f12029c99970096950111191b494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa207130c0506049b09120d0eada10f110a0b9d161508a9aa961917a7999a4e4d4c4b5251504f565554535a5958575e5d5c5b6261605f7778797a737475766f7071726b6c6d6e6768696a636465668f9091928b8c8d8e8788898a838485867f8081827b7c7d7e03aca6a002a8a59faba49e9c01a39897009594931014181a4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa707170e050604a20c160f10aaa815110809a51a1c0bacad9d211fa9a0a155545352595857565d5c5b5a61605f5e65646362696867667e7f80817a7b7c7d76777879727374756e6f70716a6b6c6d96979899929394958e8f90918a8b8c8d868788898283848519140d031d18130a201e1b129c9b9a009e9fa402a3a6ab014e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d2627282922232425,
0xa5071a10050604a20e181112aaa817130b0ca31d1e0dabac9d2120a99fa055545352595857565d5c5b5a61605f5e65646362696867667e7f80817a7b7c7d76777879727374756e6f70716a6b6c6d96979899929394958e8f90918a8b8c8d8687888982838485190f08ad1c160a031f1b15029c9b009a9ea1a714a4a601094e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d2627282922232425,
0xa307150f0506049d0c141011aaa213120d0e9f1a190ba9ab991d1ba79a9b51504f4e55545352595857565d5c5b5a61605f5e656463627a7b7c7d76777879727374756e6f70716a6b6c6d66676869929394958e8f90918a8b8c8d86878889828384857e7f808108ada8a10aaca6a003a59e9c98009796a402181c010916174a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa507150d0506049e0a140e0fada412130b0ca1181708abac991c1ba99b9c51504f4e55545352595857565d5c5b5a61605f5e656463627a7b7c7d76777879727374756e6f70716a6b6c6d66676869929394958e8f90918a8b8c8d86878889828384857e7f808103aaa8a202a7a3a0a69f9d9a0098979601111a1d091016194a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa407180f050604a00e171011a9a51612090ca2191c0dacad9b1f1da79d9e53525150575655545b5a59585f5e5d5c63626160676665647c7d7e7f78797a7b74757677707172736c6d6e6f68696a6b94959697909192938c8d8e8f88898a8b84858687808182831b150bab1e1a14039a9998009c9f0213a1a3aa0aa6a801084c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa407180f0506049f0d171011aaa316120b0ca11a1c0aabac9b1f1ea89c9d53525150575655545b5a59585f5e5d5c63626160676665647c7d7e7f78797a7b74757677707172736c6d6e6f68696a6b94959697909192938c8d8e8f88898a8b8485868780818283190903a71d1502a69a9900989ea0141ba2a50113a9ad080e4c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa307160e0506049d0c150f10a8a214130a0ba01a1b09a9ac9a1e1da79b9c5251504f565554535a5958575e5d5c5b6261605f666564637b7c7d7e7778797a737475766f7071726b6c6d6e6768696a939495968f9091928b8c8d8e8788898a838485867f8081821203aba11902a69f990098979ea5181ca4aa0817ad010d114b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f202122,
0xa407180e0506049f0c160f10ada315140b0da21a1b0aa9aa9b1f1da89c9d53525150575655545b5a59585f5e5d5c63626160676665647c7d7e7f78797a7b74757677707172736c6d6e6f68696a6b94959697909192938c8d8e8f88898a8b848586878081828309aca7a113a6a09e009a9998a5031c1eab021219010811174c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa308160f0506049c0e151011a9a214120a0b9f17180daaac981c1aa8999a504f4e4d54535251585756555c5b5a59605f5e5d64636261797a7b7c75767778717273746d6e6f70696a6b6c65666768919293948d8e8f90898a8b8c85868788818283847d7e7f801b1913a6979695009b9ea5039da0020ca1a4ad09a7ab0107494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa30819100506049d0e181112a9a217130b0ca01a1b0daaac9a1e1da79b9c5251504f565554535a5958575e5d5c5b6261605f666564637b7c7d7e7778797a737475766f7071726b6c6d6e6768696a939495968f9091928b8c8d8e8788898a838485867f8081821c16039f999800979ea60215a1a50a14a4a8010fabad07094b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f202122,
0xa207180f0506049f0d171011a9a116120b0ca01a1d0aa8aa9b1f1ea69c9d53525150575655545b5a59585f5e5d5c63626160676665647c7d7e7f78797a7b74757677707172736c6d6e6f68696a6b94959697909192938c8d8e8f88898a8b84858687808182831c03a59e9a009998a402151ba3ab1419a7ac0813ad01090e4c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa9081a10050604a50d181112ada817160e0fa61e1f0cabaca02422aaa2a3585756555c5b5a59605f5e5d64636261686766656c6b6a69818283847d7e7f80797a7b7c75767778717273746d6e6f70999a9b9c95969798919293948d8e8f90898a8b8c8586878803a7a4a1009f9e9d151d2123020b1c200109141b070a1319515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa007120c050604970b110d0ea79f100f08099a13140aaaab921615a594954a4948474e4d4c4b5251504f595755545e5d5c5b66656362737475766f7071726b6c6d6e6768696a5f6061645356585a8b8c8d8e8788898a838485867f8081827b7c7d7e7778797a91908f00939699a3989ca2a99b9dac039ea1a802a4a6ad01434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e1718191a,
0xa00819120506049d10181314a79f17150b0e9e1a1b0fa8ab991d1ca59a9b51504f4e55545352595857565e5c5b5a656463626b6a69677a7b7c7d76777879727374756e6f707166686c6d5d5f6061929394958e8f90918a8b8c8d86878889828384857e7f8081989700969ca30316a2aa020da1a60911a4a9010cacad070a4a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa3081b120506049f0e1a1314aaa219150c0da01c1d0ba6a79c201fa49d9e54535251585756555c5b5a59605f5e5d686766646e6c6a697d7e7f80797a7b7c75767778717273746b6d6f706162636595969798919293948d8e8f90898a8b8c85868788818283849b009a99a103181ea9020a17a5ab1016a8ac0711ad01090f4d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c2526272821222324,
0xa9091d13050604a60f1a1415ada819180e10a720230dabaca32725aaa4a55b5a59585f5e5d5c63626160676665646e6c6b697372717084858687808182837c7d7e7f78797a7b74757677686a6d6f9c9d9e9f98999a9b94959697909192938c8d8e8f88898a8b00a2a1a0032224260c171e21020a1c1f0108111b070b121654555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b,
0xa9031c150809aba819180f10a61f200cacaaa71a1e130102a32524ada4a5706f6e6c777675737b7a79787f7e7d7c83828180878685846d71727468696a6b64656667606162635c5d5e5f58595a5b17110b061b140e071d16120a23220d0527262104a2a1a0008b8a89888f8e8d8c93929190979695949b9a99989f9e9d9c54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b,
0xa7031b14090aa9a619180f10a31e1f0daaa8a41a1d120102a02322aca1a26c6b6a6973727170787776757c7b7a79807f7e7d848382816d6e6f7465666768616263645d5e5f60595a5b5c55565758130c07ad170e080616110b05201c04ab242115a59f9e009d888786858c8b8a89908f8e8d94939291989796959c9b9a99515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa30317110708a7a214150e0f9d191a0da9a69f1618100102991d1cab9b9c656463626b69686771706f6e75747372797877767d7c7b7a666a6c6d5e5f60615a5b5c5d56575859525354554e4f50510a06ada50c05aca80904aaa4130ba19e1b12a09a9800979681807f7e85848382898887868d8c8b8a91908f8e959493924a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa1031510090aa59f11130d0e9a17180ca8a69e14160f0102961a19ab98996261605f676664636e6c6b6a7271706f767574737a7978776568696d5b5c5d5e5758595a535455564f5051524b4c4d4e07ada9a208aca7a306aaa4a00b059d9c12049b97009594937e7d7c7b8281807f868584838a8988878e8d8c8b9291908f4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa9031a120708aba817130b0ea51f1e0aacaaa6181c100102a02221ada3a4706f6e6d74737271787776757c7b7a79807f7e7d84838281696a6b6c65666768616263645d5e5f60595a5b5c5556575819110d061d160f09201b150c242314059f9e9d00a1a2a704888786858c8b8a89908f8e8d94939291989796959c9b9a99515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa60318110809a8a516150d0e9f1a1b0baba7a217190f01029c201fad9d9e6c6b6a69706f6e6d74737271787776757c7b7a79807f7e7d65666768616263645d5e5f60595a5b5c5556575851525354100706aa140a05ac130c04a91e1da4a19b9a0099a0a3121c84838281888786858c8b8a89908f8e8d94939291989796954d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c2526272821222324,
0xa403150f0809a6a012130c0d9d17180baaa99f14160e0102981b1aac9b9c686766656c6b6a69706f6e6d74737271787776757c7b7a79616263645d5e5f60595a5b5c55565758515253544d4e4f5007ada8a30aaba5a206a7a19e11059a99970096950410191c807f7e7d84838281888786858c8b8a89908f8e8d94939291494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa503120d0708aaa10e100a0b9b141509acab9e11130c0102971817ad999a666564636a6968676e6d6c6b7271706f767574737a7978775f6061625b5c5d5e5758595a535455564f5051524b4c4d4e06a9a6a005a7a49fa8a39d9c04a29896009594930f16191a7e7d7c7b8281807f868584838a8988878e8d8c8b9291908f4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa803160f0708aaa714100a0ba21c1a09aba9a615180e01029e201eada0a16d6c6b6a71706f6e75747372797877767d7c7b7a81807f7e66676869626364655e5f60615a5b5c5d565758595253545519130d061d17120c211f1b119c9b9a009d9fa405a3a5ac0485848382898887868d8c8b8a91908f8e95949392999897964e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d2627282922232425,
0xa80318110708aaa716120d0ea21e1b0aaba9a4171a1001029d211fada0a16d6c6b6a71706f6e75747372797877767d7c7b7a81807f7e66676869626364655e5f60615a5b5c5d5657585952535455190f09ac1d150c06201c14059c9b009a9e9fa613a3a5040b85848382898887868d8c8b8a91908f8e95949392999897964e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d2627282922232425,
0xa60314100708a8a212110d0e9d17180cabaaa013160f0102991c1bad9b9c696867666d6c6b6a71706f6e75747372797877767d7c7b7a626364655e5f60615a5b5c5d56575859525354554e4f505109aca7a10ba9a59f06a49e9a98009796a3051a1d040a151981807f7e85848382898887868d8c8b8a91908f8e959493924a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa803140e0708aaa411120b0c9e16170aacaba313150d0102991c1bad9c9d696867666d6c6b6a71706f6e75747372797877767d7c7b7a626364655e5f60615a5b5c5d56575859525354554e4f505106a9a7a105a6a2a0a59f9b9a0098979604101a1d090f181981807f7e85848382898887868d8c8b8a91908f8e959493924a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa60317100708a9a415110b0ea01c1b0aaca8a316180f01029b1e1dad9e9f6b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c64656667606162635c5d5e5f58595a5b54555657505152531a140dab1f1913069a9998009c9d0512a1a2aa0ca5a7040983828180878685848b8a89888f8e8d8c93929190979695944c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa70317100708a9a315110c0d9f1c1a0aabaaa216190f01029b1f1dad9d9e6b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c64656667606162635c5d5e5f58595a5b5455565750515253180b06a61e1405a59a9900989ca0131ba1a40412a8ac090e83828180878685848b8a89888f8e8d8c93929190979695944c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa603150f0708a7a213120b0c9d1b1809abaaa114170e01029a1e1cad9b9c6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b636465665f6061625b5c5d5e5758595a535455564f5051521106a9a01a05a59f990098979ea4191da3a80a16ac040d108281807f868584838a8988878e8d8c8b9291908f969594934b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f202122,
0xa703160f0708aaa314130c0da11a190aacaba215180e01029b1e1cad9d9e6b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c64656667606162635c5d5e5f58595a5b54555657505152530ba9a6a012a59f9c009a9998a4061d1fa805111b0409101783828180878685848b8a89888f8e8d8c93929190979695944c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa60315100809a9a213110c0d9c19180baba8a014160f0102981b1aad9a9b686766656c6b6a69706f6e6d74737271787776757c7b7a79616263645d5e5f60595a5b5c55565758515253544d4e4f501c1712a597969500999ea4069d9f050ea1a3ac0aa7aa0407807f7e7d84838281888786858c8b8a89908f8e8d94939291494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa60318110809a8a216120d0e9f1b1a0aaba9a117191001029a1e1cac9b9c6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b636465665f6061625b5c5d5e5758595a535455564f5051521d15069e999800979da50514a0a40c13a3a7040faaad070b8281807f868584838a8988878e8d8c8b9291908f969594934b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f202122,
0xa50317100708a7a115110c0d9f1d1c0aaaa9a016190e01029b1f1eac9d9e6b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c64656667606162635c5d5e5f58595a5b54555657505152531b06a49c9a009998a305141aa2a81318a6ab0912ad040b0f83828180878685848b8a89888f8e8d8c93929190979695944c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b2425262720212223,
0xa90319110809aaa816150e0fa61f1c0dacaba7171a100102a12321ada3a4706f6e6d74737271787776757c7b7a79807f7e7d84838281696a6b6c65666768616263645d5e5f60595a5b5c5556575806a5a2a0009f9e9d141e2224050c1d20040a131b070b1218888786858c8b8a89908f8e8d94939291989796959c9b9a99515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728,
0xa303110d0708a79f0f0e0a0b99141309aaa69c10120c0102931615ac95966261605f666564636a6968676e6d6c6b7271706f767574735b5c5d5e5758595a535455564f5051524b4c4d4e4748494a91908f00929498a2979ba1a99a9dab069ea0a805a4a5ad047a7978777e7d7c7b8281807f868584838a8988878e8d8c8b434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e1718191a,
0xa30318130809a69f16140d109d1b1a0caaa99e1719120102991d1cac9b9c696867666d6c6b6a71706f6e75747372797877767d7c7b7a626364655e5f60615a5b5c5d56575859525354554e4f5051989700969aa20615a1a8050fa0a50a11a4a7040eabad070b81807f7e85848382898887868d8c8b8a91908f8e959493924a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa3031a130809a7a218140d0ea01e1d0ba9a8a1191b1101029c201fab9d9e6c6b6a69706f6e6d74737271787776757c7b7a79807f7e7d65666768616263645d5e5f60595a5b5c55565758515253549b009a999f06171ca6050c16a4aa1015a5ac0712ad040a0f84838281888786858c8b8a89908f8e8d94939291989796954d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c2526272821222324,
0xa9031b14090aaaa818170f10a623220dacaba7191e110102a32624ada4a573727170777675747b7a79787f7e7d7c83828180878685846c6d6e6f68696a6b64656667606162635c5d5e5f58595a5b00a2a1a0062125270e161d20050b1c1f0408121a070c13158b8a89888f8e8d8c93929190979695949b9a99989f9e9d9c54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b,
0xaca815180d0aa51e1f09abaaa23e38a9a4a3ada71419110fa61a1d1201025a5958575e5d5c5b6261605f666564636d6c6b697271706f170e08051b130c061c16100722210b043d3c2003898887004241403f464544434a4948474e4d4c4b5251504f565554536e6a6867767574737a7978777e7d7c7b8281807f868584838a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a136393a3b323435372e3031332a2b2d2f2527292c23242628,
0xaba514150c0ba21d1e0aa9a89f3b34a7a1a0aca412190f0ea31a1c110102575655545b5a59585f5e5d5c646261606b6968676f6e6d6c130906ad180d0705171008041f1b03aa3a2016a6868500843f3e3d3c43424140474645444b4a49484f4e4d4c535251506a66656373727170777675747b7a79787f7e7d7c838281808788898a8b8c8d8e8f909192939495969798999a9b9c9d9e35373839303233362c2e2f3128292b2d2325272a21222426,
0xa9a2141109089c18190ca8a698342ca39a99ab9e10150e0d9d16170f0102504f4e4d54535251585756555d5c5a5964636260686766650705ada50b04aca70603aaa4130aa19f1a12a09b7f007e7d383736353c3b3a39403f3e3d44434241484746454c4b4a49615f5e5b6c6b6a69706f6e6d74737271787776757c7b7a79808182838485868788898a8b8c8d8e8f90919293949596972f3132332a2d2e302628292b222325271d1f21241b1c1e20,
0xa7a0121009089916170ba8a5953127a19897ab9d0f130d0c9c14150e01024d4c4b4a51504f4e555453525b59585761605f5e6564636206ada9a207aca6a305aaa49f0a049e9b11039a96007c7b7a35343332393837363d3c3b3a41403f3e45444342494847465d5c5a56696867666d6c6b6a71706f6e75747372797877767d7e7f808182838485868788898a8b8c8d8e8f90919293942c2e2f30282a2b2d232526291f2022241a1c1e2118191b1d,
0xaca712160b0aa41e1d07abaa9f3b38a9a2a1ada611170e0da5181b0f0102575655545b5a59585f5e5d5c63626160676665646c6b6968191009051c150c061f1a14083a39130486858400a0a3a8033f3e3d3c43424140474645444b4a49484f4e4d4c535251506f6e6d6a73727170777675747b7a79787f7e7d7c838281808788898a8b8c8d8e8f909192939495969798999a9b9c9d9e333536372f3132342b2d2e3027282a2c2224262920212325,
0xaba511120a099e191a08aaa79b3734a69d9cada210160d0ca117180e010253525150575655545b5a59585f5e5d5c63626160686766650f0605a9150704ac140b03a81d1ca4a0828100809fa3131b3b3a39383f3e3d3c43424140474645444b4a49484f4e4d4c6b6a69646f6e6d6c73727170777675747b7a79787f7e7d7c838485868788898a8b8c8d8e8f909192939495969798999a313335362d2f3032292b2c2e2526282a202224271e1f2123,
0xa9a3120f09089c16170aaaa897332da49a99ac9e0e130c0b9d14150d01024f4e4d4c53525150575655545b5a59585f5e5d5c6664636106ada7a207aba5a105a6a09f11049b987e007d7c03101832373635343b3a39383f3e3d3c43424140474645444b4a4948676562606b6a69686f6e6d6c73727170777675747b7a79787f808182838485868788898a8b8c8d8e8f909192939495962c2f3031282a2b2e24262729202123251b1d1f22191a1c1e,
0xaaa40f0d07069a131408acab953128a59998ad9d0c100a099c11120b01024d4c4b4a51504f4e55545352595857565d5c5b5a6463616005a9a6a004a7a39fa8a29e9b03a19796007c7b7a0e152f3035343332393837363d3c3b3a41403f3e454443424948474665625f5e696867666d6c6b6a71706f6e75747372797877767d7e7f808182838485868788898a8b8c8d8e8f90919293942a2c2d2e2527292b212324261d1e2022181a1c1f1617191b,
0xaca70f130908a11b1906aaa99c3836a8a09fada50e150c0ba414170d010254535251585756555c5b5a59605f5e5d646362616867666518120a051c161107371d1a10838281009d9ea304a2a6ab033c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d6c6b6a69706f6e6d74737271787776757c7b7a79807f7e7d8485868788898a8b8c8d8e8f909192939495969798999a9b313334352d2f3032292b2c2e2526282a202224271e1f2123,
0xaba711150b08a11d1a07aaa99c3837a89f9eada310160e0ca217190f010254535251585756555c5b5a59605f5e5d6463626168676665180d06ac1c140a051e1b1304838200819da0a612a4a503093c3b3a39403f3e3d44434241484746454c4b4a49504f4e4d6c6b6a69706f6e6d74737271787776757c7b7a79807f7e7d8485868788898a8b8c8d8e8f909192939495969798999a9b323435362e3031332a2c2d2f2627292b212325281f202224,
0xa9a5101108079c16170babaa983431a69a99ad9f0f120d0c9e13150e0102504f4e4d54535251585756555c5b5a59605f5e5d6463626106aca7a10aa8a4a005a39d9b7f007e7da204193303091418383736353c3b3a39403f3e3d44434241484746454c4b4a49686766656c6b6a69706f6e6d74737271787776757c7b7a79808182838485868788898a8b8c8d8e8f90919293949596972d2f3032292b2c2e2527282a212224261c1e20231a1b1d1f,
0xaaa7110e07069d151609acab983431a89b9aada20d120b0aa113140c0102504f4e4d54535251585756555c5b5a59605f5e5d6463626105a9a6a004a5a39fa49e9c99007f7e7d03101933080f1718383736353c3b3a39403f3e3d44434241484746454c4b4a49686766656c6b6a69706f6e6d74737271787776757c7b7a79808182838485868788898a8b8c8d8e8f90919293949596972d2f3032292b2c2e2527282a212224261c1e20231a1b1d1f,
0xaca510140b0a9f1b1a07aba89a3634a69d9cada20f160d0ca115170e01025251504f565554535a5958575e5d5c5b6261605f66656463191309aa3518120581807f009b9e0411a0a3a908a4a703063a3938373e3d3c3b4241403f464544434a4948474e4d4c4b6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b82838485868788898a8b8c8d8e8f909192939495969798992f3132332b2d2e3027292a2c232426281e2022251c1d1f21,
0xaaa6101409089e1b1907aba99a3635a79c9bada10f150d0ba016180e01025251504f565554535a5958575e5d5c5b6261605f66656463170a05a51c1304a48180007f9d9f121aa2a30311a8ac060c3a3938373e3d3c3b4241403f464544434a4948474e4d4c4b6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b82838485868788898a8b8c8d8e8f90919293949596979899303233342c2e2f31282a2b2d242527291f2123261d1e2022,
0xaaa50f1208079c1a1706aba9993534a69b9aada00e130b0a9f14160d010251504f4e55545352595857565d5c5b5a61605f5e656463621105a8a11904a49e80007f7e9da3181ba2a70915ac030c10393837363d3c3b3a41403f3e45444342494847464d4c4b4a696867666d6c6b6a71706f6e75747372797877767d7c7b7a8182838485868788898a8b8c8d8e8f9091929394959697982f3132332b2d2e3027292a2c232426281e2022251c1d1f21,
0xaaa60f100807a0191809acab9a3634a79c9bada20e140c0ba115170d01025251504f565554535a5958575e5d5c5b6261605f666564630aa9a59f13a49e9d0081807fa3051b35a804121a030611163a3938373e3d3c3b4241403f464544434a4948474e4d4c4b6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b82838485868788898a8b8c8d8e8f909192939495969798992f3132332b2d2e3027292a2c232426281e2022251c1d1f21,
0xaba510120b0a9b181708aaa8973331a69998ad9f0f140d0c9e13150e01024f4e4d4c53525150575655545b5a59585f5e5d5c63626160321611a47e7d7c009a9da3059ca00409a1a2ac07a7a90306373635343b3a39383f3e3d3c43424140474645444b4a4948676665646b6a69686f6e6d6c73727170777675747b7a79787f808182838485868788898a8b8c8d8e8f909192939495962c2e2f30282a2b2d24262729202123251b1d1f22191a1c1e,
0xaaa511150b089e1a1907aba8993534a69b9aaca010170e0d9f16180f010251504f4e55545352595857565d5c5b5a61605f5e656463621b14059d807f007e9ca40413a1a30a12a2a7030ca9ad0609393837363d3c3b3a41403f3e45444342494847464d4c4b4a696867666d6c6b6a71706f6e75747372797877767d7c7b7a8182838485868788898a8b8c8d8e8f9091929394959697982f3132332b2d2e3027292a2c232426281e2022251c1d1f21,
0xa8a4101409089e1c1b07aaa99a3635a59c9baca00f150c0b9f16180d01025251504f565554535a5958575e5d5c5b6261605f666564631a05a39d8100807fa2041319a1a71217a6ab0611ad030a0e3a3938373e3d3c3b4241403f464544434a4948474e4d4c4b6a6968676e6d6c6b7271706f767574737a7978777e7d7c7b82838485868788898a8b8c8d8e8f90919293949596979899303233342c2e2f31282a2b2d242527291f2123261d1e2022,
0xaaa811120908a51e1b0cacab9f3b39a9a2a1ada710160e0da617190f0102575655545b5a59585f5e5d5c63626160676665646b6a696805a4a3a000868584151d203a040b1c1f0307141a060a13183f3e3d3c43424140474645444b4a49484f4e4d4c535251506f6e6d6c73727170777675747b7a79787f7e7d7c838281808788898a8b8c8d8e8f909192939495969798999a9b9c9d9e34363738303233352c2e2f3128292b2d2325272a21222426,
0xaaa20d0e080798131206a9a6912d2ca39493ac9b0c100a099a0f110b0102454443424a494846514f4e4d55545352595857565d5c5b5a78777600929597a1969ca0a8999dab059e9fa704a4a5ad0331302f2e35343332393837363d3c3b3a41403f3e504c4b4761605f5e65646362696867666d6c6b6a71706f6e75747372797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f9027292a2b232526281f2122241b1c1e2016181a1d14151719,
0xa9a213150d0c9c1a1909aaa8983433a39a99ac9e1217100f9d16181101024c4b4a495251504f585756555c5b5a59605f5e5d646362617f7e007d9ba10514a0a7040b9fa5070ea4a6030aabad0608383736353c3b3a39403f3e3d444342414847464554534e4d686766656c6b6a69706f6e6d74737271787776757c7b7a79808182838485868788898a8b8c8d8e8f90919293949596972e3031322a2c2d2f2628292b222325271d1f21241b1c1e20,
0xa7a213170a099f1d1c08a9a89b3736a39d9caba112190f0da0181a1001024f4e4d4c565453525b5a59585f5e5d5c6362616067666564820081809e05161ba6040b15a4aa0e14a5ac0611ad03070c3b3a39383f3e3d3c43424140474645444b4a4948575551506b6a69686f6e6d6c73727170777675747b7a79787f7e7d7c838485868788898a8b8c8d8e8f909192939495969798999a313334352d2f3032292b2c2e2526282a202224271e1f2123,
0xaaa814170b0aa522210cacaba23e3ca9a4a3ada712180f0ea6191d100102575655535e5d5b5a6261605f666564636a6968676e6d6c6b008988870520233d0d161c1f04081b1e0307111a060913154241403f464544434a4948474e4d4c4b5251504f5c5958547271706f767574737a7978777e7d7c7b8281807f868584838a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a137393a3b333536382f3132342b2c2e3026282a2d24252729,
0xaa141309acad17a0a81518191f9ca41a1d1ea5211baba7a9a12322a6a2a30e0a06030f0c0804100d0b0516120702201c11019f9e9d00808182837c7d7e7f78797a7b747576776e70717368696a6b98999a9b94959697909192938c8d8e8f88898a8b848586876c6d6f7264656667606162635c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627,
0xa7121109abac149da51315161d99a1181b1ca21e19a9a4a69e201fa39fa00b0704ad0e0805030d0a0602100f01aa1a170ca89c9b009a7d7e7f80797a7b7c75767778717273746b6c6e706566676895969798919293948d8e8f90898a8b8c8586878881828384696a6d6f616263645d5e5f60595a5b5c55565758515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c2526272821222324,
0xa10d0c08a8aa0f969d0e101116929a1214159b1713a69e9f9719189c98990503ada70702aca90401aba50a06a4a20b09a3a09500949376777879727374756e6f70716a6b6c6d636567685e5f60618e8f90918a8b8c8d86878889828384857e7f80817a7b7c7d626466695a5b5c5d56575859525354554e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f20211a1b1c1d,
0xa00a0906a7a90c939b0b0d0e138f970f1112981410a69c9d94161599959604adaaa305aca8a403aba5a20702a19f08019e9a00929190737475766f7071726b6c6d6e6768696a606164655b5c5d5e8b8c8d8e8788898a838485867f8081827b7c7d7e7778797a5f6263665758595a535455564f5051524b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e1718191a,
0xa9111207acad149da51315161c99a1171a1ba21e18aba6a79e201fa39fa00d0906030f0c0804100e0b051d190a029c9b9a00a4a8aa017d7e7f80797a7b7c75767778717273746d6e6f706567686a95969798919293948d8e8f90898a8b8c858687888182838466696b6c616263645d5e5f60595a5b5c55565758515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c2526272821222324,
0xa50f0e07abac1199a010121319959d1517189e1a16a8a1a29a1c1b9f9b9c080403aa0b0502ad0a0601a9140da7a498970096a3a6090c797a7b7c75767778717273746d6e6f70696a6b6c61626465919293948d8e8f90898a8b8c85868788818283847d7e7f80636667685d5e5f60595a5b5c55565758515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xa10a0906a8ab0c959d0b0d0e1591991013149a1611a79e9f9618179b979804adaaa505aca6a403a9a3a20802a09c9400939201070f1275767778717273746d6e6f70696a6b6c656667685d5e60618d8e8f90898a8b8c85868788818283847d7e7f80797a7b7c5f626364595a5b5c55565758515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20191a1b1c,
0xa0080704aaab0a939c090b0c128f970d101198140ea99d9e9416159a959603ada7a302a8a6a2aca5a19f01a49b990092919005060f13737475766f7071726b6c6d6e6768696a636465665b5c5d5f8b8c8d8e8788898a838485867f8081827b7c7d7e7778797a5e6061625758595a535455564f5051524b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e1718191a,
0xa80c0e05acad119aa30f12131a969e1518199f1b16aaa4a59b1d1ca19c9d0b090603100a080417140d0799989700a0a2a702a6a9ab017a7b7c7d76777879727374756e6f70716a6b6c6d65676869929394958e8f90918a8b8c8d86878889828384857e7f8081626364665e5f60615a5b5c5d56575859525354554e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa60f1007abac129aa21113141a969e1618199f1b17aaa3a49b1d1ca09c9d0c0804ad0e0b0603150d0a0299980097a1a5a909a7a801057a7b7c7d76777879727374756e6f70716a6b6c6d65676869929394958e8f90918a8b8c8d86878889828384857e7f8081626364665e5f60615a5b5c5d56575859525354554e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f2021,
0xa20c0b07aaab0e969d0d0f1016929a1114159b1712a99e9f9719189c989904ada8a406aca7a303a6a1a095009493a5020a130105080976777879727374756e6f70716a6b6c6d66676869616264658e8f90918a8b8c8d86878889828384857e7f80817a7b7c7d5e5f60635a5b5c5d56575859525354554e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f20211a1b1c1d,
0xa40a0904acad0d969e0b0e0f15929a1113149b1712ab9fa09719189c989903aaa9a502a8a6a3a7a2a19d00959493010710160506080c76777879727374756e6f70716a6b6c6d66676869606263658e8f90918a8b8c8d86878889828384857e7f80817a7b7c7d5e5f61645a5b5c5d56575859525354554e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f20211a1b1c1d,
0xa50b0e07acad1098a00f111218949c1316179d1914a9a1a2991b1a9e9a9b0d0a06ab150c0903979695009fa30208a4a6aa05a7a8010478797a7c74757677707172736c6d6e6f68696a6b64656667909192938c8d8e8f88898a8b84858687808182837b7d7e7f606162635c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f,
0xa40c0e06abac10989f0f111218949c1416179d1915aaa0a1991b1a9e9a9b0b0503a8130a02a797960095a2a3090da5a60108a9ad040778797a7c74757677707172736c6d6e6f68696a6b64656667909192938c8d8e8f88898a8b84858687808182837b7d7e7f606162635c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f,
0xa30c0d05a9ac0f979e0e101117939b1315169c1814a89fa0981a199d999a0803aba40b02a7a296009594a1a60a12a5aa0409ad0106077778797b737475766f7071726b6c6d6e6768696a636465668f9091928b8c8d8e8788898a838485867f8081827a7c7d7e5f6061625b5c5d5e5758595a535455564f5051524b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa50c0d06aaab0f989f0e101118949c1316179d1914a9a0a1991b1a9e9a9b05ada8a409a7a3a200979695a6031215ac02080b0104070a78797a7b74757677707172736c6d6e6f68696a6b64656667909192938c8d8e8f88898a8b84858687808182837c7d7e7f606162635c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f,
0xa2090a07aaac0d959c0c0e0f1591991013149a1611a99d9e9618179b9798120b08a7949392009fa1a603a0a30206a4a5ad05a8ab01047678797c717273746d6e6f70696a6b6c65666768616263648d8e8f90898a8b8c85868788818283847d7e7f8075777a7b5d5e5f60595a5b5c55565758515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20191a1b1c,
0xa30c0d07aaac0f979e0e101117939b1315169c1814a99fa0981a199d999a120b03a296950094a1a7020aa4a60609a5a80108abad0405787a7b7d737475766f7071726b6c6d6e6768696a636465668f9091928b8c8d8e8788898a838485867f80818277797c7e5f6061625b5c5d5e5758595a535455564f5051524b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e,
0xa30c0f06a9aa11989f10121318949c1416179d1915a8a0a1991b1a9e9a9b0e03a6a297009695a5020a0da4ab090ba7ac0408ad010507787b7c7e74757677707172736c6d6e6f68696a6b64656667909192938c8d8e8f88898a8b8485868780818283797a7d7f606162635c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627202122231c1d1e1f,
0xa9101108acad149da51215161d99a1181b1ca21e19aba6a79e201fa49fa003aaa8a3009c9b9a0b0f171a02070e1301050a0d0406090c7d7f8183797a7b7c75767778717273746d6e6f70696a6b6c95969798919293948d8e8f90898a8b8c858687887e80828465666768616263645d5e5f60595a5b5c55565758515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c2526272821222324,
0x9d050604aaab088f9707090a0f8b930b0d0e94100ca698999012119691928e8d8c00959a9ca49b9fa3a99ea0ac03a1a2a802a5a7ad01737475766b6c6d6e6768696a636465665f6061625b5c5d5e8788898a838485867f8081827b7c7d7e7778797a6f7071725758595a535455564f5051524b4c4d4e4748494a434445463f4041423b3c3d3e3738393a333435362f3031322b2c2d2e2728292a232425261f2021221b1c1d1e1718191a13141516,
0xa10c0d09a8ab0f969d0e101116929a1214159b1713a79e9f9719189c989995940093a0a4030ba3aa0208a2a6050aa5a90107acad0406797b7c7d727374756e6f70716a6b6c6d66676869626364658e8f90918a8b8c8d86878889828384857e7f80817677787a5e5f60615a5b5c5d56575859525354554e4f50514a4b4c4d46474849424344453e3f40413a3b3c3d36373839323334352e2f30312a2b2c2d26272829222324251e1f20211a1b1c1d,
0xa30e0f07a7a81299a011131419959d1517189e1a16a6a1a29a1c1b9f9b9c98009796a4030d10aa02060ca5ab090ba9ac040aad0105087c7e7f8075767778717273746d6e6f70696a6b6c65666768919293948d8e8f90898a8b8c8586878881828384797a7b7d616263645d5e5f60595a5b5c55565758515253544d4e4f50494a4b4c45464748414243443d3e3f40393a3b3c35363738313233342d2e2f30292a2b2c25262728212223241d1e1f20,
0xaa121509acad17a0a7161819209ca41b1e1fa5211caba8a9a12322a6a2a3009f9e9d03141a1d080d101302060f1101050a0e04070b0c838586877c7d7e7f78797a7b74757677707172736c6d6e6f98999a9b94959697909192938c8d8e8f88898a8b8081828468696a6b64656667606162635c5d5e5f58595a5b54555657505152534c4d4e4f48494a4b44454647404142433c3d3e3f38393a3b34353637303132332c2d2e2f28292a2b24252627,
0x918f383936358e5a3f1badac8b5940928d8ca3901c3c3b3a3e19373d1a004142434445464748494a4b4c4d4e4f50515253545556575801090d15020a0e11050b0f120306131604071017080c1418737476787577797b7a7c7e807d7f8384818285888687898a5b5c5d5f5e6061626364656766686a6c696b6d6f6e70717293969da694999fa2979ca0a5959aa7a9989ba4aa9ea1a8ab242a313421282c3325262b301e222d321d20272f1f23292e,
0x918f383936358e5a3f1badac8b5940928d8cab901c3c3b3a3e19373d001a4142434445464748494a4b4c4d4e4f50515253545556575801090d15020a0e11050b0f120306131604071017080c1418737476787577797b7a7c7e807d7f8384818285888687898a5b5c5d5f5e6061626364656766686a6c696b6d6f6e70717293969ba594999ea1979ca0a4959aa6a8989da3a99fa2a7aa242a313421282e3325262b301e222d321d20272f1f23292c,
0x77ad3d57070692015d2204039190760294935c053b5809085b3c4300595a5e5f606261636465666768696a6b6c6e6d6f7071727374752b33383a292f35392a2e31362528323723262c3424272d30959ba0a8969da1a5999fa3a6979aa7aa989ca4ab9ea2a9ac787a7f87797d82867c8184887b808b8c7e838a8e85898d8f12181e2110161b201114171d0b0f1a1f0a0d131c0c0e15194b535556454f5254464a4e5140444d503e41474c3f424849,
0xadaa09250605a83f4002acaba45b5aa9a7a604a501260b0a0350001f08078f8e8d8c93929190979695949b9a99989f9e9d9ca3a2a1a02f2a2827342d2b293532302c3a38312e3d3b37333e3c3936615e5d5c6562605f696764636c6b6866716f6d6a7372706e787675747c7a7977807e7d7b8483817f898785828b8a8886484442414b4745434e4c494654514d4a5756524f5958555319120e0c1d16110d1c181510221e140f23211b1324201a17,
0xad910b0c06058f26270493928b4241908d8c018e07140908ac00370a0203767574737a7978777e7d7c7b8281807f868584838a89888719100e0d1c15110f1d1a16122120171324221e1825231f1b474544434b4948464f4d4c4a5352504e585654515a5957555e5d5c5b6261605f666564636b6968676f6d6c6a7271706e2f2b2928342e2c2a3533312d3b3832303e3d3936403f3c3aaba9a59daaa6a19ea7a29f9ba8a39a97a4a099969c989594,
0xad900408060576290f0293925b2a10915d5c078f01090b0a0094030c0e0d1112131415161718191a1b1c1d1e1f20212223242526272877797a7f787b7d817c8083857e82878a8486898c888b8d8e434445474648494a4b4c4d4e4f505153525455565758595a2b2c2d2e2f303132333435363738393a3b3c3d3e3f4041425e5f61656062646863676a6c66696e716b6d70736f727475959a9fa7969ca1a4999ea2a6979ba8aa989da5aba0a3a9ac,
0x8f1956702120ab1b8e3b1d1c97aa901aadac751e54731f0074556f2271727677787a797b7c7d7e7f8082818385878486888a898b8c8d444b515342484e524346494f3e414c503c3f454d3d40474a01090d15020a0e11050b0f120306131604071017080c141891949ca492989ea1959b9fa39399a5a7969aa2a89da0a6a92a30373a272e32392b2c31362428333823262d3525292f3461686c6e5d64696d5e62656a595c666b575a5f67585b6063,
0x8f1956702120ab1b8c3b1d1c99aa901aadac751e5473001f74556f2271727677787a797b7c7d7e7f8082818385878486888a898b8d8e444c515342484e5243464a4f3e414b503c3f454d3d40474901090d15020a0e11050b0f120306131604071017080c141891949aa492979da0959b9fa39398a5a7969ca2a89ea1a6a92a30373a272e34392b2c31362428333823262d3525292f3261686c6e5d64696d5e62656a595c666b575a5f67585b6063,
0x9304593facad023e053d2122012003231516923c45008f90916b738c8d8e94979ca3959a9fa2989da1a5969ba7a8999ea6aaa0a4a9ab666f7172636a6e706265696d5e5f686c5b5d61675a5c60642c34393b2a30363a2b2f32372629333824272d3525282e310e141c1f0c12191e0d10131b070b181d06090f1a080a11174d55575847515456484c505342464f524043494e41444a4b80888a8b7d8487897c7f83867879828575777b8174767a7e,
0xadac573d201fa9585903abaa8d7273a88f8e048300512322022101241e1d94929190989695939c9a9997a09f9d9ba5a3a19ea7a6a4a2332b2725362f2a2635312e293a372d283c39342c3b383230625d5b5a67605e5c6865635f6d6b6461706e6a66716f6c697b7775747e7a7876817f7c798784807d8a8985828c8b88864b44403e4f48433f4e4a47425450464155534d4556524c4915100b0518110d0714130e091b170c061c1912081a160f0a,
0xada9260b090877070d0c03025a2728015d5cac00380a0506785e5b04aaab45444342494847464d4c4b4a51504f4e5554535259585756908e8d888f8c8a868b8784828985807d83817e7b7f7c7a7919110f0e1c1512101d1a16132120171424221e1825231f1b302c2a29352f2d2b3634322e3c3933313f3e3a3741403d3ba8a6a29aa7a39e9ba49f9c98a5a09794a19d969399959291767574727371706f6e6d6c6b6a696866676564636261605f,
0x78761d211f1e7559261a95945a403f79747300771b22242320011c25938a2728292a2b2c2d2e2f303132333435363738393a3b3c3d3e969ca1a9979ea2a69aa0a4a7989ba8ab999da5ac9fa3aaad5b5d5e645c5f62666063686a61656c6f67696d706b6e7172414244484345474b464a4d4f494c51544e505356525557587a7f848d7b8186897e83878c7c808e907d828b9185888f92050d1119040c1015090b0f140308131802070e17060a1216,
0x9002252103049c91162422232701202605008f42280facad8c4341ab8d8e2c2b2a29302f2e2d34333231393736353d3b3a38403f3e3c7372716f706e6d6c6b6a6967686664626563615f605e5d5caaa5a299a9a39f9ba6a19d98a8a49695a7a097939e9a949217100b0619120c081814110a1d1a0d071f1c15091e1b130e8b8a8987888685848382817f807e7c7a7d7b7977787675745b5a595857565554535251504f4e4d4c4b4a494847464544,
0x9002252103049291182422232701202600058f42280facad8c4341ab8d8e2c2b2a29302f2e2d34333231393736353d3b3a38403f3e3c7372716f706e6d6c6b6a6967686664626563615f605e5d5caaa5a09aa9a39e9ba6a19d99a8a49796a7a298949f9c959316100b0619120e081714110a1d1a0d071f1c15091e1b130c8b8a8987888685848382817f807e7c7a7d7b7977787675745b5a595857565554535251504f4e4d4c4b4a494847464544,
0x9278402506075d03243f2021432339004241ad015c220405795f5e02abac484645444c4a4947504e4d4b5453514f595755525b5a5856918f8b83908c87848d8885818e897e7d8a867f7b82807c7a18120d081b14100a1716110c1d1a0f091f1c150b1e19130e332c282634302b2735322f2a3a382e293d3b362d3e3c3731aaa7a29aa9a49f9ca6a19d99a8a39796a5a098949e9b9593777574707673716d726e6b696f6c67646a68656266636160,
0xab07270a0203058d01260b0c043300120809a9282906acad8e4443aa8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8888a8b8c84868789808283857b7c7f817175797e6c6f73773d404142363c3e3f3437393b2e30383a2b2d31352a2c2f321a222425171e212316191d2011131c1f0d10151b0e0f1418585a5b5c54565759505253554c4d4f5147494b4e4546484a74787a7d6d707276686a6b6e646567695f6163665d5e6062,
0xa0040e0c0506018d0b0d0809ab001a0a0302900f1007acad8c2b2aaa8e8f777675747b7a79787f7e7d7c83828180878685848b8a8988707172736c6d6e6f68696a6b64656667606162635c5d5e5f242728291f2325261b1e212215171d201214181c111316199193949c9295989d96999ea1979aa5a69b9fa4a8a2a3a7a9404142433c3d3e3f38393a3b333536372f3132342c2d2e3058595a5b54555657505152534b4d4e4f47494a4c44454648,
0x91070c0801020690030b090a0093040d0e0f8f291005a4a7742b2a92757614131211181716151c1b1a19211f1e1d25232220282726245b5a595857565554535251504f4e4d4c4b4a4948474645448e8c8b898d8a88868785838184827e7d807f7c797b7a7877adaaa39baca6a09da9a29e9aaba59897a8a199959f9c9694737271706f6e6d6c6b6a696867666564636261605f5e5d5c434241403f3e3d3c3b3a393837363534333231302f2e2d2c,
0x8a5e432508075c052442060041233e21403f93015d22030479605f029495494645444d4a4847514f4c4b5553504e595854525b5a5756928d8981918b86838e888480908c7e7d8f877f7b85827c7a18120e091a140f0b1916130d1e1b100a201d170c1f1c1511332c282637302b2736322f2a3b382e293d3a352d3c393431ada7a29aaca5a19da9a39f9caba89b98aaa69e97a4a099967876756d7774716c73706b69726f67646e6a666368656261,
0x845e432508075c052442000641233e21403f93015d22030479605f029495494645444d4a4847514f4c4b5553504e595854525b5a5756928d8881918b86828e898580908c7e7d8f8a7f7b87837c7a18120e091a14110b1916130d1e1b100a201d170c1f1c150f332c282637302b2736322f2a3b382e293d3a352d3c393431ada7a29aaca5a19da9a39f9caba89b98aaa69e97a4a099967876756d7774716c73706b69726f67646e6a666368656261,
0x01ad9358313094566d0092919073748d8f8e055904573c3b0320023d1f1e9a9796959f9b9998a2a09d9ca7a4a19eaaa9a5a3acaba8a6332b2621362d2923322f2a25383528223a372e2439342c2767605c5a68645f5b6966635e6e6c625d716f6a6172706b6580787675837c797784817d7a88877e7b8b89857f8c8a86824d46413e4f49443f4e4b48425350454055524c4354514a4718110d061a130e091614100b1c170c071d1912081b150f0a,
0xad06412602030566002c2223042501240f1291404207a9ac8e5b5c928f90939495979698999a9b9c9d9f9ea0a2a4a1a3a5a7a6a8aaab70737475696f7172676a6c6e61636b6d5e6064685d5f6265343c3e3f31383b3d3033373a2b2d3639272a2f3528292e3211181e210e161b201014171d0a0d1a1f080b131c090c15195357595a4e5456584c4f51554749505244464a4d4345484b888b8c8d8387898a808285867b7e818478797d7f76777a7c,
0xa9ad0d0c0908ac00320a060590745a02abaa8f070e0b03047327280175765b5c5d5e5f606162636465666768696a6b6c6d6e6f7071723c3f4041373b3d3e3336393a2d2f35382a2c3034292b2e319193949c9295989d96999ea0979aa4a59b9fa3a7a1a2a6a877787a7c797b7d7f7e808284818387888586898c8a8b8d8e1d232526191f2224181a1e2113141c201012161b0f111517545758594f5355564c4e5152474a4d504445494b42434648,
0x8f2022211a1b00901c233c3d1f011d3f919c8e5a3e1eacad734140ab8c8d292625242d2a2827312f2c2b3533302e393834323b3a373672706f6d716e6c6a6b696765686662616463605d5f5e5c5baaa7a299a9a49f9ba6a19d98a8a39695a5a097939e9a9492160e0a02170f0b0612100c071813080319140d04151109058b8988848a87858186827f7d83807b787e7c79767a777574595857555654535251504f4d4e4c4a484b49474546444342,
0x941d90933a00043e02633b3c032001391f1e913d74ad3f4092738f418d8e95989fa7969ba1a4999ea2a6979ca8aa9a9da5aba0a3a9ac61686f725e666a716264696e5b5f6b705a5d656d5c60676c262d3138242b3035282a2e332227323721252c3623292f340810141c070f13180c0e1217060b161b050a111a090d1519494f5459464d51574a4b50554347525842454c5644484e537d83898c7b81868b7c7f8288777a858a75787e8776798084,
0x941d9093003a043e02633b3c032001391f1e913d74ad3f4092738f418d8e95989da7969ba0a3999ea2a6979ca8aa9a9fa5aba1a4a9ac61686f725e666c716264696e5b5f6b705a5d656d5c60676a262d3138242b3035282a2e332227323721252c3623292f340810141c070f13180c0e1217060b161b050a111a090d1519494f5459464d51574a4b50554347525842454c5644484e537d83898c7b81868b7c7f8288777a858a75787e8776798084,
0xad197600abac1a563b5537381b3a1e391c1daa547057a5a6a98a8ba4a7a8090f1518070d1217080b0e140206111601040a1303050c107e86888978828587797d81847377808371747a7f72757b7c464d515342494e5243474a4f3e414b503c3f444c3d40454829303436252c3135262a2d3221242e331f22272f2023282b62696d6f5e656a6e5f63666b5a5d676c585b6068595c616498a0a2a3959c9fa194979b9e90919a9d8d8f93998c8e9296,
0x01a4003805049458599392919073748d8f8e0372573e22210224082307069c9896959f9b9997a2a09d9aa8a5a19eabaaa6a3adaca9a7322b2725362f2a2635312e293b372d283c3a342c3d393330645d5b5a67615e5c6966625f6d6c6360706e6a65716f6b687e787675827c797783817d7a88877f7b8b8985808c8a86844a42403f4d4643414e4b47445251484555534f495654504c160f0b091a130e0a1915120d1e1b110c201d18101f1c1714,
0xab004d3d1e1f3cac3857595a3b1b3a751c1daaa758390102765c5bada8a945413f3e4a4442404b494743514e484654534f4c565552508e8c88808d8984818a85827e8b867d7a87837c797f7b78771a120e0619110d0a16100c091815080517140b04130f0703322b2720342d2823302e2a253631262137332c22352f2924a6a4a098a5a19c99a29d9a96a39e93929f9b94909795918f7472716c73706e6a6f6b68666d6964616765625f63605e5d,
0x005a0203050459561f0187803d33227758575c5bad062120ab92ac235e5d07080a0e090b0d110c1013150f12171a1416191c181b1d1e787d838c797f85897c82868b7a7e8d8f7b818a9084888e913e40444c3f43484b42474a4e41465152454950544d4f53552426272f25282b30292c31342a2d36392e32373a35383b3c5f62676f60656a6d63686c7061667273646971756b6e747693989ea5949a9fa2979ca0a49599a6a8969ba3a99da1a7aa]

def inv := packedByte packedInv

end Erdos101.SixSite

end

-- Erdos101SixSitePorts
section
namespace Erdos101.SixSite
open FixedGeometry.Ports TranslatedChain
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def patchIndex (i : Fin 6) (k : Fin 24) : Fin 174 := ⟨24*i.val+k.val,by omega⟩
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
def portExpected (i : Fin 6) (h : Fin 3) (z : Fin 174) : Prop :=
  z.val / 24 = i.val ∧ (⟨z.val%24,Nat.mod_lt _ (by decide)⟩ : Fin 24) ∈ portMarks (reserved h)
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
instance (i : Fin 6) (h : Fin 3) (z : Fin 174) : Decidable (portExpected i h z) := by
  unfold portExpected
  infer_instance
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem reserved_iff : ∀ (i : Fin 6) (h : Fin 3) (z : Fin 174),
    orient (mark (patchIndex i (pair (reserved h)).1))
      (mark (patchIndex i (pair (reserved h)).2)) (mark z) = 0 ↔ portExpected i h z := by
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem portExpected_iff {i : Fin 6} {h : Fin 3} {z : Fin 174} :
    portExpected i h z ↔ ∃ k ∈ portMarks (reserved h), z = patchIndex i k := by
  constructor
  · rintro ⟨eq,inside⟩
    refine ⟨_,inside,Fin.ext ?_⟩
    simp only [patchIndex, ←eq]
    omega
  · rintro ⟨k,hk,rfl⟩
    unfold portExpected patchIndex
    constructor
    · change (24*i.val+k.val)/24=i.val
      omega
    · convert hk using 2
      change (24*i.val+k.val)%24=k.val
      omega
end Erdos101.SixSite
end

-- Erdos101TranslatedTableAgreement
section
namespace Erdos101.TranslatedChain.Patch
open FixedGeometry.Ports
theorem six_table : ∀ l : Label 5, point rules shifts l = SixSite.mark (labelIndex l) := by
  rintro (⟨i,k⟩|⟨i,k⟩)
  · have checked : ∀ (i : Fin 6) (k : Fin 24),
        point rules shifts (.inl (i,k)) = SixSite.mark (labelIndex (.inl (i,k))) := by decide +kernel
    exact checked i k
  · have checked : ∀ (i : Fin 5) (k : Fin 6),
        point rules shifts (.inr (i,k)) = SixSite.mark (labelIndex (.inr (i,k))) := by decide +kernel
    exact checked i k
def rail1 (h : Fin 3) := (pair (reserved h)).1
def rail2 (h : Fin 3) := (pair (reserved h)).2
def portPermitted (h : Fin 3) (k : Fin 24) : Prop := k ∈ portMarks (reserved h)
theorem six_rails_pure : RailsPure (point rules shifts) rail1 rail2 portPermitted := by
  intro i h l hz
  simp only [six_table] at hz
  obtain ⟨k,hk,eq⟩ := SixSite.portExpected_iff.mp ((SixSite.reserved_iff i h (labelIndex l)).mp hz)
  exact ⟨k,index_inj eq,hk⟩
def castCoord (K : Type*) [CommRing K] (p : Coord ℤ) : Coord K := ((p.1 : K),(p.2 : K))
theorem point_cast {K : Type*} [CommRing K] {n : ℕ} (s : Fin (n+1) → Coord ℤ) (l : Label n) :
    point (rules.map (Int.castRingHom K)) (castCoord K ∘ s) l = castCoord K (point rules s l) := by
  rcases l with ⟨i,k⟩ | ⟨i,k⟩ <;>
    simp [point,place,Rule.value,Rule.map,AffineCoord.apply,AffineCoord.map,castCoord]
theorem orient_cast {K : Type*} [CommRing K] (a b c : Coord ℤ) :
    orient (castCoord K a) (castCoord K b) (castCoord K c) = ((orient a b c : ℤ) : K) := by
  simp [orient,castCoord]
theorem reference_rails_pure {K : Type*} [Field K] [CharZero K] :
    RailsPure (point (rules.map (Int.castRingHom K)) (castCoord K ∘ shifts)) rail1 rail2 portPermitted := by
  intro i h l hz
  simp only [point_cast,orient_cast,Int.cast_eq_zero] at hz
  exact six_rails_pure i h l hz
theorem chain_rails_pure {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {s : Fin (n+1) → Coord K} (g : Generic (rules.map (Int.castRingHom K)) s) :
    RailsPure (point (rules.map (Int.castRingHom K)) s) rail1 rail2 portPermitted :=
  generic_railsPure g (castCoord K ∘ shifts) rail1 rail2 portPermitted reference_rails_pure
theorem first_reference_det_ne {K : Type*} [Field K] [CharZero K] :
    (jointEval (point (rules.map (Int.castRingHom K)) (castCoord K ∘ shifts)) (0 : Fin 5)).det ≠ 0 := by
  have eq : jointEval (point (rules.map (Int.castRingHom K)) (castCoord K ∘ shifts)) (0 : Fin 5) =
      first.map (fun z : ℤ => (z : K)) := by
    ext j k
    change quadRow (point (rules.map (Int.castRingHom K)) (castCoord K ∘ shifts) (.inr (0,j))) k =
      ((quadRow (point rules shifts (.inr ((0 : Fin 5),j))) k : ℤ) : K)
    rw [point_cast]
    fin_cases k <;> simp [quadRow,castCoord]
  rw [eq,← Int.cast_det]
  exact_mod_cast first_joint_det_ne
theorem all_bridge_determinants {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {s : Fin (n+1) → Coord K} (g : Generic (rules.map (Int.castRingHom K)) s) (i : Fin n) :
    (jointEval (point (rules.map (Int.castRingHom K)) s) i).det ≠ 0 :=
  generic_bridge g (castCoord K ∘ shifts) first_reference_det_ne i
end Erdos101.TranslatedChain.Patch
end

-- Erdos101TranslatedPatchGeometry
section
noncomputable section
namespace Erdos101.TranslatedChain.Patch
open EuclideanGeometry NormalizationAssembly
def frameMap (a : Coord ℝ) : ℝ² ≃ᵃ[ℝ] ℝ² :=
  (AffineEquiv.constVAdd ℝ ℝ² (pairToPlane a)).trans
    ((LinearEquiv.smulOfNeZero ℝ ℝ² 12 (by norm_num)).toAffineEquiv)
@[simp] theorem frameMap_apply (a : Coord ℝ) (x : ℝ²) :
    frameMap a x = (12 : ℝ) • (pairToPlane a + x) := rfl
def physical {n : ℕ} (s : Fin (n+1) → Coord ℝ) (l : Label n) : ℝ² :=
  pairToPlane (point (rules.map (Int.castRingHom ℝ)) s l)
theorem label_card (n : ℕ) : Fintype.card (Label n) = 24*(n+1) + 6*n := by
  simp [Label,mul_comm]
theorem physical_card {n : ℕ} (s : Fin (n+1) → Coord ℝ)
    (hi : Function.Injective (point (rules.map (Int.castRingHom ℝ)) s)) :
    (Finset.univ.image (physical s)).card = 24*(n+1)+6*n := by
  classical
  have inj : Function.Injective (physical s) := pairToPlane.injective.comp hi
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,label_card]
theorem core_agrees : ∀ k, core k = FixedGeometry.N24.mark k := by decide +kernel
theorem physical_site {n : ℕ} (s : Fin (n+1) → Coord ℝ) (i : Fin (n+1)) (k : Fin 24) :
    physical s (.inl (i,k)) =
      frameMap (s i) (FrameCoordinateFacts.point (FixedGeometry.N24.mark k)) := by
  change pairToPlane ((rules.map (Int.castRingHom ℝ)).value (.inl k) (s i) (s i)) = _
  rw [core_formula,frameMap_apply,core_agrees]
  ext t
  fin_cases t
  · change 12 * (((FixedGeometry.N24.mark k).1 : ℝ) + (s i).1) =
      12 * ((s i).1 + ((FixedGeometry.N24.mark k).1 : ℝ))
    ring
  · change 12 * (((FixedGeometry.N24.mark k).2 : ℝ) + (s i).2) =
      12 * ((s i).2 + ((FixedGeometry.N24.mark k).2 : ℝ))
    ring
def pull (s p : Coord ℝ) : ℝ² := pairToPlane (p.1/12-s.1,p.2/12-s.2)
theorem frameMap_pull (s p : Coord ℝ) : frameMap s (pull s p) = pairToPlane p := by
  ext i
  fin_cases i
  · change 12*(s.1+(p.1/12-s.1)) = p.1
    ring
  · change 12*(s.2+(p.2/12-s.2)) = p.2
    ring
theorem placed_port_iff (j : Fin 15) (s p : Coord ℝ) :
    pairToPlane p ∈ (FixedGeometry.Ports.portLine j).map (frameMap s).toAffineMap ↔
      onRail (FixedGeometry.Ports.port j) s p := by
  have inj : Function.Injective (frameMap s).toAffineMap := (frameMap s).injective
  rw [← frameMap_pull s p]
  refine (show (frameMap s) (pull s p) ∈ (FixedGeometry.Ports.portLine j).map (frameMap s).toAffineMap ↔
    pull s p ∈ FixedGeometry.Ports.portLine j from AffineSubspace.mem_map_iff_mem_of_injective inj).trans ?_
  rw [FixedGeometry.Ports.port_equation]
  let l := FixedGeometry.Ports.port j
  change ((l.1 : ℝ)*(p.1/12-s.1)+(l.2.1 : ℝ)*(p.2/12-s.2)+(l.2.2 : ℝ)=0) ↔
    ((l.1 : ℝ)*(p.1-12*s.1)+(l.2.1 : ℝ)*(p.2-12*s.2)+12*(l.2.2 : ℝ)=0)
  constructor
  · intro h
    linear_combination 12*h
  · intro h
    linear_combination h/12
theorem rail_coefficients : ∀ k, outgoing k = FixedGeometry.Ports.port (FixedGeometry.Ports.outgoing k) ∧
    incoming k = FixedGeometry.Ports.port (FixedGeometry.Ports.incomingT k) := by decide +kernel
theorem physical_joint {n : ℕ} (s : Fin (n+1) → Coord ℝ) (i : Fin n) (j : Fin 6) :
    physical s (.inr (i,j)) ∈ (FixedGeometry.Ports.portLine (FixedGeometry.Ports.outgoing j)).map
      (frameMap (s i.castSucc)).toAffineMap ∧
    physical s (.inr (i,j)) ∈ (FixedGeometry.Ports.portLine (FixedGeometry.Ports.incomingT j)).map
      (frameMap (s i.succ)).toAffineMap := by
  unfold physical
  rw [placed_port_iff,placed_port_iff,← (rail_coefficients j).1,← (rail_coefficients j).2]
  exact joint_incidence j (s i.castSucc) (s i.succ)
theorem physical_bridge_det {n : ℕ} {s : Fin (n+1) → Coord ℝ}
    (g : Generic (rules.map (Int.castRingHom ℝ)) s) (i : Fin n) :
    (PatchPropagation.realEvaluation (fun j => physical s (.inr (i,j)))).det ≠ 0 := by
  have eq : PatchPropagation.realEvaluation (fun j => physical s (.inr (i,j))) =
      jointEval (point (rules.map (Int.castRingHom ℝ)) s) i := by
    ext j k
    fin_cases k <;> rfl
  rw [eq]
  exact all_bridge_determinants g i
end Erdos101.TranslatedChain.Patch
end
end

-- Erdos101TranslatedArrangement
section
noncomputable section
namespace Erdos101.ScaffoldArrangement
open EuclideanGeometry NormalizationAssembly TranslatedChain
open scoped Classical
abbrev rawCoords {n : ℕ} (s : Fin (n+1) → Coord ℝ) :=
  TranslatedChain.point (TranslatedChain.Patch.rules.map (Int.castRingHom ℝ)) s
abbrev ChainPlane {n : ℕ} (s : Fin (n+1) → Coord ℝ) :=
  labelImage (TranslatedChain.Patch.physical s)
theorem physical_injective {n : ℕ} {s : Fin (n+1) → Coord ℝ}
    (inj : Function.Injective (rawCoords s)) : Function.Injective (TranslatedChain.Patch.physical s) :=
  pairToPlane.injective.comp inj
def translated_arrangement_cap {n : ℕ} {s : Fin (n+1) → Coord ℝ}
    (g : Generic (TranslatedChain.Patch.rules.map (Int.castRingHom ℝ)) s)
    (injective : Function.Injective (rawCoords s)) (cap : NonCollinearFor 5 (ChainPlane s : Set ℝ²)) :
    Arrangement n (ChainPlane s) :=
  of_labelled (TranslatedChain.Patch.physical s) (fun i => TranslatedChain.Patch.frameMap (s i))
    (physical_injective injective) cap (TranslatedChain.Patch.physical_site s)
    (TranslatedChain.Patch.physical_joint s) (TranslatedChain.Patch.physical_bridge_det g)
theorem translated_cap {n : ℕ} {s : Fin (n+1) → Coord ℝ} (hc : FiveCap (rawCoords s)) :
    NonCollinearFor 5 (ChainPlane s : Set ℝ²) := FiniteClusterCap.chainMarks_cap hc
def translated_arrangement {n : ℕ} {s : Fin (n+1) → Coord ℝ}
    (g : Generic (TranslatedChain.Patch.rules.map (Int.castRingHom ℝ)) s)
    (injective : Function.Injective (rawCoords s)) (hc : FiveCap (rawCoords s)) :
    Arrangement n (ChainPlane s) :=
  translated_arrangement_cap g injective (translated_cap hc)
@[simp] theorem translated_arrangement_site {n : ℕ} {s : Fin (n+1) → Coord ℝ}
    (g : Generic (TranslatedChain.Patch.rules.map (Int.castRingHom ℝ)) s)
    (injective : Function.Injective (rawCoords s)) (cap : NonCollinearFor 5 (ChainPlane s : Set ℝ²))
    (i : Fin (n+1)) : (translated_arrangement_cap g injective cap).site i =
      TranslatedChain.Patch.frameMap (s i) := rfl
theorem translated_site_mem {n : ℕ} (s : Fin (n+1) → Coord ℝ) (i : Fin (n+1)) (k : Fin 24) :
    TranslatedChain.Patch.physical s (.inl (i,k)) ∈ Patch (TranslatedChain.Patch.frameMap (s i)) :=
  (in_patch_iff (TranslatedChain.Patch.physical_site s) i _).mpr ⟨k,rfl⟩
theorem translated_size {n : ℕ} {s : Fin (n+1) → Coord ℝ}
    (injective : Function.Injective (rawCoords s)) : (ChainPlane s).card = (n+1)*24+n*6 :=
  card_labelImage (physical_injective injective)
theorem translated_size_le {n : ℕ} {s : Fin (n+1) → Coord ℝ}
    (injective : Function.Injective (rawCoords s)) : (ChainPlane s).card ≤ 30*(n+1) :=
  card_labelImage_le (physical_injective injective)
end Erdos101.ScaffoldArrangement
end
end

-- Erdos101ReservedArrangementFromTable
section
noncomputable section
namespace Erdos101.ScaffoldArrangement
open EuclideanGeometry TranslatedChain FiniteClusterCap
open scoped Classical
private abbrev Rail1 := TranslatedChain.Patch.rail1
private abbrev Rail2 := TranslatedChain.Patch.rail2
private abbrev Allowed (j : Fin 3) := FixedGeometry.Ports.portMarks (FixedGeometry.Ports.reserved j)
private theorem port_sep : ∀ j k, Rail1 j ∈ Allowed k → Rail2 j ∈ Allowed k → j = k := by
  decide +kernel
theorem reservedArrangement_of_table {I : Finset ℝ²} {n : ℕ} (len : I.card = n+1)
    {s : Fin (n+1) → Coord ℝ} (g : Generic (TranslatedChain.Patch.rules.map (Int.castRingHom ℝ)) s)
    (inj : Function.Injective (rawCoords s)) (cap : FiveCap (rawCoords s)) :
    Nonempty (ReservedArrangement I) := by
  let atSite : I ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using len)
  let A := translated_arrangement_cap g inj (chainMarks_cap cap)
  let r (i : I) := chainRailStart (rawCoords s) Rail1 (atSite i)
  let v (i : I) := chainRailStep (rawCoords s) Rail1 Rail2 (atSite i)
  have reserve : ReservedRails (ChainPlane s) r v := reservedRails_of_pure _ atSite.toEmbedding Rail1 Rail2
    Allowed inj cap (TranslatedChain.Patch.chain_rails_pure g)
    (fun j => (FixedGeometry.Ports.port_data (FixedGeometry.Ports.reserved j)).1)
    port_sep (fun j => (FixedGeometry.Ports.port_data (FixedGeometry.Ports.reserved j)).2.1.le)
  let ids (j : Fin 3) := PatchPropagation.threePortLabels (FixedGeometry.Ports.reserved j)
  let rail (i : I) (j : Fin 3) : Fin 3 ↪ ChainPlane s := {
    toFun := fun k => ⟨TranslatedChain.Patch.physical s (.inl (atSite i,ids j k)),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    inj' := fun k l eq => (ids j).injective
      (Prod.mk.inj (Sum.inl.inj ((physical_injective inj) (congrArg Subtype.val eq)))).2 }
  refine ⟨⟨ChainPlane s,n,A,by rw [len]; exact translated_size_le inj,atSite,r,v,reserve,rail,
    fun i j k => translated_site_mem s _ _,?_⟩⟩
  intro i j k
  let whereSite := atSite i
  let f := TranslatedChain.Patch.frameMap (s whereSite)
  let raw := fun l => FrameCoordinateFacts.point (FixedGeometry.N24.mark l)
  have mapped := AffineSubspace.mem_map_of_mem f.toAffineMap
    (PatchPropagation.threePortLabels_on (FixedGeometry.Ports.reserved j) k)
  change f (raw (ids j k)) ∈ (FixedGeometry.Ports.portLine (FixedGeometry.Ports.reserved j)).map f.toAffineMap at mapped
  have lineEq : (FixedGeometry.Ports.portLine (FixedGeometry.Ports.reserved j)).map f.toAffineMap =
      line[ℝ, f (raw (Rail1 j)),f (raw (Rail2 j))] := by
    simp only [FixedGeometry.Ports.portLine,AffineSubspace.map_span,Set.image_pair]
    rfl
  rw [lineEq] at mapped
  change TranslatedChain.Patch.physical s (.inl (whereSite,ids j k)) ∈
    line[ℝ, TranslatedChain.Patch.physical s (.inl (whereSite,Rail1 j)),
      TranslatedChain.Patch.physical s (.inl (whereSite,Rail1 j)) +
      (TranslatedChain.Patch.physical s (.inl (whereSite,Rail2 j)) -
       TranslatedChain.Patch.physical s (.inl (whereSite,Rail1 j)))]
  simpa only [add_sub_cancel,TranslatedChain.Patch.physical_site] using mapped
end Erdos101.ScaffoldArrangement
end
end

-- Erdos101SortedLineChecks
section
namespace Erdos101.SixSite
def key (M : ℤ) (a b : ℤ × ℤ) : ℤ × ℤ :=
  let u := b.2-a.2
  let d := b.1-a.1+M*u
  if d<0 then (-u,-d) else (u,d)
def crossLE (s t : ℤ × ℤ) : Prop := s.1*t.2 ≤ t.1*s.2
def crossLT (s t : ℤ × ℤ) : Prop := s.1*t.2 < t.1*s.2
instance (s t : ℤ × ℤ) : Decidable (crossLE s t) := Int.decLe _ _
instance (s t : ℤ × ℤ) : Decidable (crossLT s t) := Int.decLt _ _
def rowKey {N : ℕ} (p : Fin N → ℤ × ℤ) (M : ℤ) (row : Fin N → Fin N → Fin N)
    (i k : Fin N) := key M (p i) (p (row i k))
def nextCheck {N : ℕ} (p : Fin N → ℤ × ℤ) (M : ℤ) (joint : Fin N → Bool)
    (row : Fin N → Fin N → Fin N) (i k : Fin N) : Prop :=
  if h : k.val+1<N then
    let l : Fin N := ⟨k.val+1,h⟩
    crossLE (rowKey p M row i k) (rowKey p M row i l) ∧
      (joint i=true → (joint (row i k)=true ∨ joint (row i l)=true) →
        crossLT (rowKey p M row i k) (rowKey p M row i l))
  else True
def farCheck {N : ℕ} (p : Fin N → ℤ × ℤ) (M : ℤ) (row : Fin N → Fin N → Fin N)
    (i k : Fin N) : Prop :=
  if h : k.val+3<N then crossLT (rowKey p M row i k) (rowKey p M row i ⟨k.val+3,h⟩) else True
instance {N : ℕ} (p : Fin N → ℤ × ℤ) (M : ℤ) (joint : Fin N → Bool)
    (row : Fin N → Fin N → Fin N) (i k : Fin N) : Decidable (nextCheck p M joint row i k) := by
  unfold nextCheck; infer_instance
instance {N : ℕ} (p : Fin N → ℤ × ℤ) (M : ℤ) (row : Fin N → Fin N → Fin N) (i k : Fin N) :
    Decidable (farCheck p M row i k) := by unfold farCheck; infer_instance
def RowCheck {N : ℕ} (p : Fin N → ℤ × ℤ) (M : ℤ) (joint : Fin N → Bool)
    (row inv : Fin N → Fin N → Fin N) (i k : Fin N) : Prop :=
  inv i (row i k)=k ∧ (if k.val=0 then row i k=i else
    0<(rowKey p M row i k).2 ∧ nextCheck p M joint row i k ∧ farCheck p M row i k)
instance {N : ℕ} (p : Fin N → ℤ × ℤ) (M : ℤ) (joint : Fin N → Bool)
    (row inv : Fin N → Fin N → Fin N) (i k : Fin N) :
    Decidable (RowCheck p M joint row inv i k) := by
  unfold RowCheck
  infer_instance
end Erdos101.SixSite
end

-- Erdos101SortedLineCertificate
section
namespace Erdos101.SixSite
open TranslatedChain
private def frac (s : ℤ × ℤ) : ℚ := (s.1:ℚ) / s.2
private theorem frac_le {s t : ℤ × ℤ} (hs : 0<s.2) (ht : 0<t.2) (h : crossLE s t) :
    frac s ≤ frac t := by
  apply (div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast ht)).mpr
  exact_mod_cast h
private theorem frac_lt {s t : ℤ × ℤ} (hs : 0<s.2) (ht : 0<t.2) (h : crossLT s t) :
    frac s < frac t := by
  apply (div_lt_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast ht)).mpr
  exact_mod_cast h
private theorem frac_of_flat (M : ℤ) (a b c : ℤ × ℤ)
    (hb : 0<(key M a b).2) (hc : 0<(key M a c).2) (h : orient a b c = 0) :
    frac (key M a b) = frac (key M a c) := by
  have raw : (key M a b).1*(key M a c).2=(key M a c).1*(key M a b).2 := by
    unfold orient at h
    by_cases bneg : b.1-a.1+M*(b.2-a.2)<0 <;> by_cases cneg : c.1-a.1+M*(c.2-a.2)<0 <;>
      simp only [key,bneg,cneg,if_true,if_false] <;> first | linear_combination h | linear_combination -h
  apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hc.ne')).mpr
  exact_mod_cast raw
private theorem interval_mono {N : ℕ} (s : Fin N → ℚ)
    (step : ∀ (k : Fin N) (h : k.val+1<N), 0<k.val → s k ≤ s ⟨k.val+1,h⟩)
    {a b : Fin N} (pos : 0<a.val) (le : a.val ≤ b.val) : s a ≤ s b := by
  have aux (j : ℕ) (h : a.val≤j) : ∀ hj : j<N, s a ≤ s ⟨j,hj⟩ := by
    induction j,h using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih =>
      intro hN
      have jN : j<N := by omega
      exact (ih jN).trans (step ⟨j,jN⟩ hN (pos.trans_le hj))
  exact aux b.val le b.isLt
private theorem four_spread {N : ℕ} (g : Fin 4 → Fin N) (inj : Function.Injective g) :
    ∃ a b : Fin 4, (g a).val+3 ≤ (g b).val := by
  classical
  let U := Finset.univ.image g
  have nonempty : U.Nonempty := Finset.univ_nonempty.image g
  let lo := U.min' nonempty
  let hi := U.max' nonempty
  have low : lo ∈ U := U.min'_mem nonempty
  have high : hi ∈ U := U.max'_mem nonempty
  have sz : U.card=4 := by simp [U,Finset.card_image_of_injective _ inj]
  have sub : U ⊆ Finset.Icc lo hi := fun x hx => Finset.mem_Icc.mpr ⟨U.min'_le x hx,U.le_max' x hx⟩
  have bound := Finset.card_le_card sub
  rw [sz,Fin.card_Icc] at bound
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp low
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp high
  exact ⟨a,b,by rw [ha,hb]; omega⟩
theorem of_rowChecks {N : ℕ} {p : Fin N → ℤ × ℤ} {M : ℤ} {joint : Fin N → Bool}
    {row inv : Fin N → Fin N → Fin N} (ck : ∀ i k, RowCheck p M joint row inv i k) :
    Function.Injective p ∧
    (∀ g : Fin 5 ↪ Fin N, ∃ i j k, orient (p (g i)) (p (g j)) (p (g k)) ≠ 0) ∧
    (∀ a b c, a ≠ b → b ≠ c → a ≠ c → joint a=true → joint b=true →
      orient (p a) (p b) (p c) ≠ 0) := by
  classical
  let s (i k : Fin N) := frac (rowKey p M row i k)
  have zero (i k : Fin N) (h : k.val=0) : row i k=i := by simpa [RowCheck,h] using (ck i k).2
  have rest (i k : Fin N) (h : 0<k.val) :
      0<(rowKey p M row i k).2 ∧ nextCheck p M joint row i k ∧ farCheck p M row i k := by
    simpa [Nat.ne_of_gt h] using (ck i k).2
  have sur (i : Fin N) : Function.Surjective (row i) :=
    Finite.surjective_of_injective (Function.LeftInverse.injective fun k => (ck i k).1)
  have prePos {i k y : Fin N} (e : row i k = y) (diff : i ≠ y) : 0<k.val := by
    by_contra! h
    exact diff ((zero i k (by omega)).symm.trans e)
  have next (i k : Fin N) (pos : 0<k.val) (hn : k.val+1<N) :
      s i k ≤ s i ⟨k.val+1,hn⟩ ∧
      (joint i=true → (joint (row i k)=true ∨ joint (row i ⟨k.val+1,hn⟩)=true) →
        s i k < s i ⟨k.val+1,hn⟩) := by
    have raw := (rest i k pos).2.1
    rw [nextCheck,dif_pos hn] at raw
    have h₁ := (rest i k pos).1
    have h₂ := (rest i ⟨k.val+1,hn⟩ (by simp)).1
    exact ⟨frac_le h₁ h₂ raw.1,fun hi hq => frac_lt h₁ h₂ (raw.2 hi hq)⟩
  have mono (i : Fin N) {a b : Fin N} (pos : 0<a.val) (le : a.val ≤ b.val) : s i a ≤ s i b :=
    interval_mono (s i) (fun k hn pk => (next i k pk hn).1) pos le
  have gap (i k : Fin N) (pos : 0<k.val) (hn : k.val+3<N) : s i k < s i ⟨k.val+3,hn⟩ := by
    have raw := (rest i k pos).2.2
    rw [farCheck,dif_pos hn] at raw
    exact frac_lt (rest i k pos).1 (rest i ⟨k.val+3,hn⟩ (by simp)).1 raw
  have equalSlope (i a b : Fin N) (pa : 0<a.val) (pb : 0<b.val)
      (h : orient (p i) (p (row i a)) (p (row i b))=0) : s i a = s i b :=
    frac_of_flat M _ _ _ (rest i a pa).1 (rest i b pb).1 h
  refine ⟨?_,?_,?_⟩
  · intro a b eq
    by_contra ab
    obtain ⟨k,hk⟩ := sur a b
    have pos := (rest a k (prePos hk ab)).1
    unfold rowKey at pos
    simp [hk,eq,key] at pos
  · intro f
    by_contra! flat
    let i := f 0
    choose k hk using fun j : Fin 4 => sur i (f j.succ)
    have pk (j) : 0<(k j).val := prePos (hk j) (f.injective.ne (Fin.succ_ne_zero j).symm)
    have ki : Function.Injective k := by
      intro a b he
      exact Fin.succ_injective _ (f.injective ((hk a).symm.trans ((congrArg (row i) he).trans (hk b))))
    obtain ⟨a,b,dist⟩ := four_spread k ki
    have hn : (k a).val+3<N := dist.trans_lt (k b).isLt
    have ne := (gap i (k a) (pk a) hn).trans_le (mono i (a:=⟨(k a).val+3,hn⟩) (by simp) dist)
    apply ne.ne (equalSlope i _ _ (pk a) (pk b) ?_)
    rw [hk,hk]
    exact flat 0 a.succ b.succ
  · intro a b c ab bc ac ja jb flat
    obtain ⟨j,ej⟩ := sur a b
    obtain ⟨k,ek⟩ := sur a c
    have pj := prePos ej ab
    have pk := prePos ek ac
    have eq := equalSlope a j k pj pk (by rwa [ej,ek])
    have ji : joint (row a j)=true := ej ▸ jb
    have jk : j≠k := fun h => bc (ej.symm.trans ((congrArg (row a) h).trans ek))
    rcases lt_or_gt_of_ne jk with lt|gt
    · have hn : j.val+1<N := by have := k.isLt; change j.val<k.val at lt; omega
      have near := (next a j pj hn).2 ja (Or.inl ji)
      exact (near.trans_le (mono a (a:=⟨j.val+1,hn⟩) (by simp) lt)).ne eq
    · let u : Fin N := ⟨j.val-1,by have hj := j.isLt; omega⟩
      have hu : u.val+1=j.val := by dsimp [u]; omega
      have hn : u.val+1<N := hu ▸ j.isLt
      have succ_eq : (⟨u.val+1,hn⟩ : Fin N)=j := Fin.ext hu
      have ku : k.val ≤ u.val := by change k.val<j.val at gt; dsimp [u]; omega
      have near := (next a u (pk.trans_le ku) hn).2 ja (Or.inr (succ_eq ▸ ji))
      rw [succ_eq] at near
      exact ((mono a pk ku).trans_lt near).ne eq.symm
theorem labelled_of_rowChecks {N n : ℕ} {p : Fin N → ℤ × ℤ} {M : ℤ} {joint : Fin N → Bool}
    {row inv : Fin N → Fin N → Fin N} (ck : ∀ i k, RowCheck p M joint row inv i k)
    (code : Label n ↪ Fin N) (jointCode : ∀ a, IsJoint a → joint (code a)=true)
    {K : Type*} [CommRing K] [CharZero K] (q : Label n → Coord K) (scale : K)
    (coords : ∀ a, ((p (code a)).1:K) = scale*(q a).1 ∧ ((p (code a)).2:K) = scale*(q a).2) :
    Function.Injective q ∧ FiveCap q ∧ TwoJoints q := by
  obtain ⟨pinj,five,two⟩ := of_rowChecks ck
  have reflect (a b c : Label n) (h : orient (q a) (q b) (q c)=0) :
      orient (p (code a)) (p (code b)) (p (code c))=0 := by
    have calcEq : ((orient (p (code a)) (p (code b)) (p (code c)) : ℤ) : K) =
        scale^2*orient (q a) (q b) (q c) := by
      simp only [orient,Int.cast_sub,Int.cast_mul,(coords a).1,(coords a).2,
        (coords b).1,(coords b).2,(coords c).1,(coords c).2]
      ring
    rw [h,mul_zero] at calcEq
    exact_mod_cast calcEq
  refine ⟨?_,?_,?_⟩
  · intro a b ab
    apply code.injective
    apply pinj
    apply Prod.ext
    · have ex : ((p (code a)).1:K) = (p (code b)).1 :=
        (coords a).1.trans (by simpa only [ab] using (coords b).1.symm)
      exact_mod_cast ex
    · have ex : ((p (code a)).2:K) = (p (code b)).2 :=
        (coords a).2.trans (by simpa only [ab] using (coords b).2.symm)
      exact_mod_cast ex
  · intro f
    obtain ⟨i,j,k,h⟩ := five (f.trans code)
    exact ⟨i,j,k,fun flat => h (reflect _ _ _ flat)⟩
  · intro a b c ab bc ac ja jb flat
    exact two _ _ _ (code.injective.ne ab) (code.injective.ne bc) (code.injective.ne ac)
      (jointCode a ja) (jointCode b jb) (reflect a b c flat)
end Erdos101.SixSite
end

-- Erdos101TranslatedChainRowBridge
section
namespace Erdos101.TranslatedChain.Patch
theorem reference_of_rows {K : Type*} [Field K] [CharZero K]
    (ck : ∀ i k, SixSite.RowCheck SixSite.mark 6 SixSite.joint SixSite.row SixSite.inv i k) :
    let p := point (rules.map (Int.castRingHom K)) (castCoord K ∘ shifts)
    Function.Injective p ∧ FiveCap p ∧ TwoJoints p := by
  refine SixSite.labelled_of_rowChecks ck ⟨labelIndex,index_inj⟩ ?_ _ (1 : K) ?_
  · intro l h
    exact decide_eq_true ((index_joint l).mp h)
  · intro l
    change ((SixSite.mark (labelIndex l)).1 : K) = 1*(point _ _ l).1 ∧
      ((SixSite.mark (labelIndex l)).2 : K) = 1*(point _ _ l).2
    rw [point_cast, six_table]
    simp [castCoord]
theorem arbitrary_of_rows {K : Type*} [Field K] [CharZero K]
    (ck : ∀ i k, SixSite.RowCheck SixSite.mark 6 SixSite.joint SixSite.row SixSite.inv i k)
    (n : ℕ) : ∃ s : Fin (n+1) → Coord K, let p := point (rules.map (Int.castRingHom K)) s
      Generic (rules.map (Int.castRingHom K)) s ∧ Function.Injective p ∧ FiveCap p ∧
      TwoJoints p ∧ RailsPure p rail1 rail2 portPermitted ∧ ∀ i, (jointEval p i).det ≠ 0 := by
  obtain ⟨hi,cap,two⟩ := reference_of_rows (K := K) ck
  obtain ⟨s,g,hs,hc,hj,det⟩ := chains_of_six_sites (rules.map (Int.castRingHom K))
    (castCoord K ∘ shifts) hi cap two first_reference_det_ne n
  exact ⟨s,g,hs,hc,hj,chain_rails_pure g,det⟩
end Erdos101.TranslatedChain.Patch
end

-- Erdos101ScaffoldPinMotion
section
noncomputable section
namespace Erdos101.FiniteClusterCap
open EuclideanGeometry Filter
open scoped Topology Pointwise Classical
variable {σ : Type*} [Fintype σ]
variable {P D Z : Finset ℝ²} {r v : σ → Fin 3 → ℝ²} {u w : σ → ℝ²}
def PinStage.labelMap (stage : PinStage P D r v u Finset.univ w Z) :
    P ⊕ (σ × Fin 3) → Z
  | .inl p => ⟨p.val, stage.old p.property⟩
  | .inr (s,j) => ⟨railHit (r s j) (v s j) (w s) (u s),
      (stage.mem _).mpr (Or.inr ⟨s,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)⟩
def PinStage.labelEquiv (stage : PinStage P D r v u Finset.univ w Z) : P ⊕ (σ × Fin 3) ≃ Z :=
  Equiv.ofBijective stage.labelMap ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨by
    intro z
    rcases (stage.mem _).mp z.property with op|⟨s,_,hn⟩
    · exact ⟨.inl ⟨z.val,op⟩,rfl⟩
    · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hn
      exact ⟨.inr (s,j),Subtype.ext eq⟩,by
    simp [stage.card,Nat.mul_comm]⟩)
def PinStage.motion (stage : PinStage P D r v u Finset.univ w Z)
    (a : σ → ℝ²) (t : ℝ²) (ε : ℝ) (z : Z) : ℝ² :=
  match stage.labelEquiv.symm z with
  | .inl old => old.val
  | .inr (s,j) => railHit (r s j) (v s j) (w s) (pinDir t (a s) (w s) ε)
theorem PinStage.motion_base (stage : PinStage P D r v u Finset.univ w Z)
    (a : σ → ℝ²) (t : ℝ²) (ε : ℝ) (x : P) :
    stage.motion a t ε (stage.labelEquiv (.inl x)) = x.val := by simp [PinStage.motion]
theorem PinStage.motion_hit (stage : PinStage P D r v u Finset.univ w Z)
    (a : σ → ℝ²) (t : ℝ²) (ε : ℝ) (s : σ) (j : Fin 3) :
    stage.motion a t ε (stage.labelEquiv (.inr (s,j))) =
      railHit (r s j) (v s j) (w s) (pinDir t (a s) (w s) ε) := by
  simp [PinStage.motion]
theorem PinStage.motion_limit (stage : PinStage P D r v u Finset.univ w Z)
    (system : PinSystem P D r v u) (a : σ → ℝ²) (t : ℝ²) (eq : ∀ s, u s = t-a s) (z : Z) :
    Tendsto (fun ε => stage.motion a t ε z) (𝓝[>] 0) (𝓝 z.val) := by
  obtain ⟨l,rfl⟩ := stage.labelEquiv.surjective z
  rcases l with x|⟨s,j⟩
  · simp only [PinStage.motion_base]
    exact tendsto_const_nhds
  · simp only [PinStage.motion_hit]
    change Tendsto _ _ (𝓝 (railHit (r s j) (v s j) (w s) (u s)))
    rw [eq s]
    exact railHit_tendsto _ _ _ _ _ (eq s ▸ system.rail_clear s j (u s) (system.dir s))
def pinLabels (Z : Finset ℝ²) (r v : σ → Fin 3 → ℝ²) (u w : σ → ℝ²) (s : σ) : Finset Z :=
  Finset.univ.filter (fun z => z.val ∈ pinMarks (r s) (v s) (u s) (w s))
theorem PinStage.three (stage : PinStage P D r v u Finset.univ w Z) (s : σ) :
    (pinLabels Z r v u w s).card ≤ 3 := by
  rw [← (stage.geometry s (Finset.mem_univ _)).card]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun _ h => (Finset.mem_filter.mp h).2) Subtype.val_injective.injOn
theorem PinStage.onPin (stage : PinStage P D r v u Finset.univ w Z) (s : σ) (i : Z)
    (hi : i ∈ pinLabels Z r v u w s) (j : Z) (h : wedge (u s) (j.val-i.val) = 0) :
    j ∈ pinLabels Z r v u w s :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,stage.only s (Finset.mem_univ _) i.val
    (Finset.mem_filter.mp hi).2 j.val j.property h⟩
theorem PinStage.center_detect {O B : Finset ℝ²} {t : ℝ²}
    (stage : PinStage P (centerDirections O B t) r v u Finset.univ w Z)
    (b : B) (i j : Z) (q : ℝ²) (ne : i ≠ j) (hq : q ∈ centerSet O B t)
    (diff : q ≠ t+b.val) (eq : wedge (j.val-i.val) (q-(t+b.val)) = 0) :
    ∃ s : σ, ∃ a : ℝ, a ≠ 0 ∧ j.val-i.val = a•u s ∧ i ∈ pinLabels Z r v u w s := by
  have d := center_difference_mem hq (Or.inr ⟨b.val,b.property,rfl⟩) diff
  obtain ⟨s,_,hi,a,nonzero,param⟩ := stage.detect i.val i.property j.val j.property
    (fun e => ne (Subtype.ext e)) _ d eq
  exact ⟨s,a,nonzero,param,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
theorem PinStage.actual_cap {G B I : Finset ℝ²} {t : ℝ²} {r v : I → Fin 3 → ℝ²}
    {w : I → ℝ²} (center : TranslationCenters (G+B) B I t)
    (system : PinSystem P (centerDirections (G+B) B t) r v (fun s : I => t-s.val))
    (stage : PinStage P (centerDirections (G+B) B t) r v (fun s : I => t-s.val) Finset.univ w Z) :
    let mot := stage.motion Subtype.val t
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      Function.Injective (position (sumCenter (O := G+B) (B := B) (Z := Z) t) (sumMotion mot) ε) ∧
      NonCollinearFor 5 (actualSum (G+B) B Z t mot ε : Set ℝ²) :=
  replicated_sum_cap _ _ _ t _ (stage.motion_limit system _ _ (fun _ => rfl)) center.sep
    center.centers stage.cap _ _ stage.center_detect stage.three stage.onPin center.mate
end Erdos101.FiniteClusterCap
end
end

-- Erdos101ScaffoldPhysicalPinReach
section
noncomputable section
namespace Erdos101.RelativeScaffold
open EuclideanGeometry Filter FiniteClusterCap PatchPropagation
open scoped Pointwise Topology Classical
def physicalLoc {G Z : Finset ℝ²} (t : ℝ²) (mot : ℝ → Z → ℝ²)
    (ε : ℝ) : G ⊕ Z → ℝ²
  | .inl x => x.val
  | .inr z => t+ε•mot ε z
theorem physicalLoc_injective {G B Z : Finset ℝ²} {t : ℝ²} {mot : ℝ → Z → ℝ²} {ε : ℝ}
    (bn : B.Nonempty) (inj : Function.Injective (position
      (sumCenter (O := G+B) (B := B) (Z := Z) t) (sumMotion mot) ε)) :
    Function.Injective (physicalLoc (G := G) t mot ε) := by
  obtain ⟨b,hb⟩ := bn
  let lift : G ⊕ Z → SumLabel (G+B) B Z
    | .inl x => .inl ⟨x.val+b, Finset.add_mem_add x.property hb⟩
    | .inr z => .inr (⟨b,hb⟩,z)
  have lift_inj : Function.Injective lift := by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (Subtype.ext (add_right_cancel (congrArg Subtype.val (Sum.inl.inj eq))))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj eq)).2
  have pos (a : G ⊕ Z) : position (sumCenter t) (sumMotion mot) ε (lift a) =
      physicalLoc t mot ε a+b := by
    cases a <;> simp [position,lift,physicalLoc,sumCenter,sumMotion,add_right_comm]
  intro x y eq
  exact lift_inj (inj ((pos x).trans ((congrArg (·+b) eq).trans (pos y).symm)))
def movedHit {I : Finset ℝ²} (r v : I → Fin 3 → ℝ²) (w : I → ℝ²) (t : ℝ²)
    (ε : ℝ) (s : I) (j : Fin 3) : ℝ² :=
  t+ε•railHit (r s j) (v s j) (w s) (pinDir t s.val (w s) ε)
def movedPins {I : Finset ℝ²} (r v : I → Fin 3 → ℝ²) (w : I → ℝ²) (t : ℝ²)
    (ε : ℝ) (s : I) : Finset ℝ² := Finset.univ.image (movedHit r v w t ε s)
theorem stage_base_mem {G I P Z D : Finset ℝ²} {r v : I → Fin 3 → ℝ²} {t : ℝ²} {w : I → ℝ²}
    (stage : PinStage P D r v (fun s : I => t-s.val) Finset.univ w Z)
    (ε : ℝ) (x : ℝ²) (hx : x ∈ P) :
    t+ε•x ∈ G ∪ additions Z t (stage.motion Subtype.val t) ε := by
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨stage.labelEquiv (.inl ⟨x,hx⟩),Finset.mem_univ _,by rw [stage.motion_base]⟩
theorem stage_hit_mem {G I P Z D : Finset ℝ²} {r v : I → Fin 3 → ℝ²} {t : ℝ²} {w : I → ℝ²}
    (stage : PinStage P D r v (fun s : I => t-s.val) Finset.univ w Z)
    (ε : ℝ) (s : I) (j : Fin 3) :
    movedHit r v w t ε s j ∈ G ∪ additions Z t (stage.motion Subtype.val t) ε := by
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  exact ⟨stage.labelEquiv (.inr (s,j)),Finset.mem_univ _,by rw [stage.motion_hit]; rfl⟩
theorem eventually_stage_pin_reach {G B I P Z D : Finset ℝ²} {r v : I → Fin 3 → ℝ²}
    {t : ℝ²} {w : I → ℝ²} (bn : B.Nonempty) (inc : I ⊆ G)
    (sys : PinSystem P D r v (fun s : I => t-s.val))
    (stage : PinStage P D r v (fun s : I => t-s.val) Finset.univ w Z)
    (A : I → Finset ℝ²) (sub : ∀ s, A s ⊆ P) (rail : I → Fin 3 → Fin 3 ↪ P)
    (source : ∀ s i j, (rail s i j).val ∈ A s)
    (aligned : ∀ s i j, (rail s i j).val ∈ railLine (r s i) (v s i)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), let mot := stage.motion Subtype.val t
      let S := G ∪ additions Z t mot ε
      Function.Injective (position (sumCenter (O := G+B) (B := B) (Z := Z) t) (sumMotion mot) ε) →
      NonCollinearFor 5 (S : Set ℝ²) → ∀ s : I,
        (∀ i, Reach S ((A s).image fun x => t+ε•x) (movedHit r v w t ε s i)) ∧
        Reach S (movedPins r v w t ε s) s.val := by
  let mot := stage.motion Subtype.val t
  let loc := physicalLoc (G := G) t mot
  let base (s : I) : G ⊕ Z := .inl ⟨s.val,inc s.property⟩
  let hit (s : I) (i : Fin 3) : G ⊕ Z := .inr (stage.labelEquiv (.inr (s,i)))
  let aux (s : I) (i j : Fin 3) : G ⊕ Z := .inr (stage.labelEquiv (.inl (rail s i j)))
  have hHit (s : I) (ε : ℝ) (i : Fin 3) : loc ε (hit s i) = movedHit r v w t ε s i := by
    exact congrArg (fun x => t+ε•x) (stage.motion_hit Subtype.val t ε s i)
  have hAux (s : I) (ε : ℝ) (i j : Fin 3) : loc ε (aux s i j) = t+ε•(rail s i j).val :=
    congrArg (fun x => t+ε•x) (stage.motion_base Subtype.val t ε _)
  have body (s : I) := eventually_pin_reaches loc (base s) (hit s) (aux s)
    (fun i j eq => (Prod.mk.inj (Sum.inr.inj (stage.labelEquiv.injective (Sum.inr.inj eq)))).2)
    (fun j h => by cases h)
    (fun i _ _ eq => (rail s i).injective (Sum.inl.inj (stage.labelEquiv.injective (Sum.inr.inj eq))))
    (fun i j eq => by cases stage.labelEquiv.injective (Sum.inr.inj eq))
    (r s) (v s) (fun i j => (rail s i j).val) (w s) t s.val
    (fun i => sys.rail_clear s i _ (sys.dir s)) (aligned s)
    (fun _ => rfl) (hHit s) (hAux s)
  filter_upwards [eventually_all.mpr body] with ε all
  dsimp only
  intro inj cap s
  let S := G ∪ additions Z t mot ε
  let A' := (A s).image fun x => t+ε•x
  have hbase : loc ε (base s) ∈ S := Finset.mem_union_left _ (inc s.property)
  have hhit (i) : loc ε (hit s i) ∈ S := (hHit s ε i) ▸ stage_hit_mem stage ε s i
  have hsub : A' ⊆ S := by
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact stage_base_mem stage ε y (sub s hy)
  have hsource (i j) : loc ε (aux s i j) ∈ A' := by
    rw [hAux]
    exact Finset.mem_image_of_mem (fun x => t+ε•x) (source s i j)
  have result := all s S (fun _ => A') cap (physicalLoc_injective bn inj) hbase hhit
    (fun _ => hsub) hsource
  have hb : loc ε (base s) = s.val := rfl
  change (∀ i, Reach S A' (movedHit r v w t ε s i)) ∧ Reach S (movedPins r v w t ε s) s.val
  simpa only [hHit,hb,movedPins] using result
end Erdos101.RelativeScaffold
end
end

-- Erdos101PlacementFromChain
section
noncomputable section
namespace Erdos101.ScaffoldArrangement
open EuclideanGeometry Filter QuadraticCoordinates QuadraticFibers NormalizationAssembly
open RelativeScaffold PatchPropagation FiniteClusterCap NormalizationFromExtension
open scoped Classical Pointwise Topology
theorem placed_at_scale {G B I P Z : Finset ℝ²} {n : ℕ}
    {r v : I → Fin 3 → ℝ²} {t : ℝ²} {w : I → ℝ²}
    (bn : B.Nonempty) (inc : I ⊆ G)
    (a : Arrangement n P) (attach : I → Fin (n+1))
    (sys : PinSystem P (centerDirections (G+B) B t) r v (fun s : I => t-s.val))
    (stage : PinStage P (centerDirections (G+B) B t) r v (fun s : I => t-s.val) Finset.univ w Z)
    (rail : I → Fin 3 → Fin 3 ↪ P)
    (source : ∀ s i j, (rail s i j).val ∈ Patch (a.site (attach s)))
    (aligned : ∀ s i j, (rail s i j).val ∈ railLine (r s i) (v s i)) :
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
      (Function.Injective (position (sumCenter (O := G+B) (B := B) (Z := Z) t)
        (sumMotion (stage.motion Subtype.val t)) ε) →
       NonCollinearFor 5 ((G ∪ additions Z t (stage.motion Subtype.val t) ε : Finset ℝ²) : Set ℝ²) →
       Placed G I (G ∪ additions Z t (stage.motion Subtype.val t) ε)) := by
  intro δ hδ
  have small := eventually_stage_pin_reach bn inc sys stage (fun s => Patch (a.site (attach s)))
    (fun s => a.patch_subset (attach s)) rail source aligned
  have interval : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε ∧ ε<δ :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0<ε from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
  obtain ⟨ε,he,ep,less⟩ := (small.and interval).exists
  refine ⟨ε,ep,less,?_⟩
  intro inj cap
  let S := G ∪ additions Z t (stage.motion Subtype.val t) ε
  let e := physical t ε ep.ne'
  let b := a.map e
  have pinR := he inj cap
  have sub : P.image e ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact stage_base_mem stage ε x hx
  let pins (p : ℝ²) := if h : p ∈ I then movedPins r v w t ε ⟨p,h⟩ else ∅
  have pins_on (s : I) : pins s.val = movedPins r v w t ε s := by simp [pins,s.property]
  refine ⟨n,b.site,b.joints,pins,fun i => (b.patch_subset i).trans sub,?_,
    fun i => b.determine i,?_,?_,?_⟩
  · intro i x hx
    exact ⟨reach_ambient sub cap (b.reach i x hx).1,reach_ambient sub cap (b.reach i x hx).2⟩
  · intro p hp x hx
    let s : I := ⟨p,hp⟩
    rw [show pins p = _ from pins_on s] at hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨attach s,?_⟩
    have equal : Patch (b.site (attach s)) =
        (Patch (a.site (attach s))).image (fun x => t+ε•x) := patch_trans _ e
    change Reach S (Patch (b.site (attach s))) (movedHit r v w t ε s j)
    rw [equal]
    exact (pinR s).1 j
  · intro p hp
    let s : I := ⟨p,hp⟩
    exact (pins_on s).symm ▸ (pinR s).2
  · intro x hx
    rcases Finset.mem_union.mp hx with hg|hadd
    · exact Or.inl hg
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hadd
    obtain ⟨l,rfl⟩ := stage.labelEquiv.surjective l
    rcases l with p | ⟨s,j⟩
    · rw [stage.motion_base]
      have h := b.cover (e p.val) (Finset.mem_image_of_mem _ p.property)
      rcases h with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rw [stage.motion_hit]
      refine Or.inr (Or.inr (Or.inr ⟨s.val,s.property,?_⟩))
      rw [pins_on]
      exact Finset.mem_image_of_mem (movedHit r v w t ε s) (Finset.mem_univ j)
theorem placement_from_reserved {G B I : Finset ℝ²} {t : ℝ²}
    (a : ReservedArrangement I) (bn : B.Nonempty) (inc : I ⊆ G)
    (h : TranslationCenters (G+B) B I t) : Nonempty (Placement G B I t) := by
  obtain ⟨e,system⟩ := a.reserve.orient_relative h bn
  let b := a.a.map e.toAffineEquiv
  let P := a.P.image e
  let r' := fun s j => e (a.r s j)
  let v' := fun s j => e (a.v s j)
  let u := fun s : I => t-s.val
  obtain ⟨w,Z,stage⟩ := all_pin_stages system Finset.univ
  let rail (s : I) (j : Fin 3) : Fin 3 ↪ P := {
    toFun := fun k => ⟨e (a.rail s j k).val,Finset.mem_image_of_mem _ (a.rail s j k).property⟩
    inj' := fun _ _ eq => (a.rail s j).injective (Subtype.ext (e.injective (congrArg Subtype.val eq))) }
  have source (s : I) (i j : Fin 3) : (rail s i j).val ∈ Patch (b.site (a.attach s)) := by
    change e (a.rail s i j).val ∈ Patch ((a.a.site (a.attach s)).trans e.toAffineEquiv)
    rw [patch_trans]
    exact Finset.mem_image_of_mem _ (a.source s i j)
  have aligned (s : I) (i j : Fin 3) : (rail s i j).val ∈ railLine (r' s i) (v' s i) :=
    (equiv_on_rail ..).mpr (a.aligned s i j)
  have sizeP : P.card = a.P.card := Finset.card_image_of_injective _ e.injective
  have sizeZ : Z.card ≤ 33*I.card := by
    have eq := stage.card
    change Z.card = P.card + 3 * (Finset.univ : Finset I).card at eq
    rw [sizeP,Finset.card_univ,Fintype.card_coe] at eq
    have hP := a.size
    omega
  exact ⟨{
    labels := Z, size := sizeZ, localCap := stage.cap, motion := stage.motion Subtype.val t
    lim := stage.motion_limit system _ _ (fun _ => rfl)
    pin := pinLabels Z r' v' u w
    detect := stage.center_detect
    three := stage.three
    onPin := stage.onPin
    placed := placed_at_scale bn inc b a.attach system stage rail source aligned }⟩
theorem normalize_from_chains
    (chains : ∀ I : Finset ℝ², I.Nonempty → Nonempty (ReservedArrangement I)) :
    OMA.R_Erdos101_erdos_101_R20_H2_R2.H1 :=
  normalization_of_placement (fun _ _ I bn inn inc _ h =>
    (chains I inn).elim (fun c => placement_from_reserved c bn inc h))
end Erdos101.ScaffoldArrangement
end
end

-- Erdos101NormalizationFromExactRows
section
namespace Erdos101.ScaffoldArrangement
open EuclideanGeometry TranslatedChain
theorem reserved_arrangements_of_rows
    (checks : ∀ i k, SixSite.RowCheck SixSite.mark 6 SixSite.joint SixSite.row SixSite.inv i k)
    (I : Finset ℝ²) (ne : I.Nonempty) : Nonempty (ReservedArrangement I) := by
  let n := I.card-1
  have size : I.card = n+1 := by
    have pos := Finset.card_pos.mpr ne
    dsimp [n]
    omega
  obtain ⟨s,g,inj,cap,_⟩ := TranslatedChain.Patch.arbitrary_of_rows (K := ℝ) checks n
  exact reservedArrangement_of_table size g inj cap
theorem normalize_of_exact_rows
    (checks : ∀ i k, SixSite.RowCheck SixSite.mark 6 SixSite.joint SixSite.row SixSite.inv i k) :
    OMA.R_Erdos101_erdos_101_R20_H2_R2.H1 :=
  normalize_from_chains (reserved_arrangements_of_rows checks)
end Erdos101.ScaffoldArrangement
end

namespace Erdos101.SixSite
private abbrev ValidRow (i : Fin 174) : Prop := ∀ k : Fin 174, RowCheck mark 6 joint row inv i k
set_option maxRecDepth 25000 in
private theorem row_0 : ValidRow 0 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_1 : ValidRow 1 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_2 : ValidRow 2 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_3 : ValidRow 3 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_4 : ValidRow 4 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_5 : ValidRow 5 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_6 : ValidRow 6 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_7 : ValidRow 7 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_8 : ValidRow 8 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_9 : ValidRow 9 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_10 : ValidRow 10 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_11 : ValidRow 11 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_12 : ValidRow 12 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_13 : ValidRow 13 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_14 : ValidRow 14 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_15 : ValidRow 15 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_16 : ValidRow 16 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_17 : ValidRow 17 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_18 : ValidRow 18 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_19 : ValidRow 19 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_20 : ValidRow 20 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_21 : ValidRow 21 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_22 : ValidRow 22 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_23 : ValidRow 23 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_24 : ValidRow 24 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_25 : ValidRow 25 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_26 : ValidRow 26 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_27 : ValidRow 27 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_28 : ValidRow 28 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_29 : ValidRow 29 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_30 : ValidRow 30 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_31 : ValidRow 31 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_32 : ValidRow 32 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_33 : ValidRow 33 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_34 : ValidRow 34 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_35 : ValidRow 35 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_36 : ValidRow 36 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_37 : ValidRow 37 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_38 : ValidRow 38 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_39 : ValidRow 39 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_40 : ValidRow 40 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_41 : ValidRow 41 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_42 : ValidRow 42 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_43 : ValidRow 43 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_44 : ValidRow 44 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_45 : ValidRow 45 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_46 : ValidRow 46 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_47 : ValidRow 47 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_48 : ValidRow 48 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_49 : ValidRow 49 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_50 : ValidRow 50 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_51 : ValidRow 51 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_52 : ValidRow 52 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_53 : ValidRow 53 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_54 : ValidRow 54 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_55 : ValidRow 55 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_56 : ValidRow 56 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_57 : ValidRow 57 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_58 : ValidRow 58 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_59 : ValidRow 59 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_60 : ValidRow 60 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_61 : ValidRow 61 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_62 : ValidRow 62 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_63 : ValidRow 63 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_64 : ValidRow 64 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_65 : ValidRow 65 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_66 : ValidRow 66 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_67 : ValidRow 67 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_68 : ValidRow 68 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_69 : ValidRow 69 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_70 : ValidRow 70 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_71 : ValidRow 71 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_72 : ValidRow 72 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_73 : ValidRow 73 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_74 : ValidRow 74 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_75 : ValidRow 75 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_76 : ValidRow 76 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_77 : ValidRow 77 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_78 : ValidRow 78 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_79 : ValidRow 79 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_80 : ValidRow 80 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_81 : ValidRow 81 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_82 : ValidRow 82 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_83 : ValidRow 83 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_84 : ValidRow 84 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_85 : ValidRow 85 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_86 : ValidRow 86 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_87 : ValidRow 87 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_88 : ValidRow 88 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_89 : ValidRow 89 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_90 : ValidRow 90 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_91 : ValidRow 91 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_92 : ValidRow 92 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_93 : ValidRow 93 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_94 : ValidRow 94 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_95 : ValidRow 95 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_96 : ValidRow 96 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_97 : ValidRow 97 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_98 : ValidRow 98 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_99 : ValidRow 99 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_100 : ValidRow 100 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_101 : ValidRow 101 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_102 : ValidRow 102 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_103 : ValidRow 103 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_104 : ValidRow 104 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_105 : ValidRow 105 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_106 : ValidRow 106 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_107 : ValidRow 107 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_108 : ValidRow 108 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_109 : ValidRow 109 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_110 : ValidRow 110 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_111 : ValidRow 111 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_112 : ValidRow 112 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_113 : ValidRow 113 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_114 : ValidRow 114 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_115 : ValidRow 115 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_116 : ValidRow 116 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_117 : ValidRow 117 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_118 : ValidRow 118 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_119 : ValidRow 119 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_120 : ValidRow 120 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_121 : ValidRow 121 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_122 : ValidRow 122 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_123 : ValidRow 123 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_124 : ValidRow 124 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_125 : ValidRow 125 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_126 : ValidRow 126 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_127 : ValidRow 127 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_128 : ValidRow 128 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_129 : ValidRow 129 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_130 : ValidRow 130 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_131 : ValidRow 131 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_132 : ValidRow 132 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_133 : ValidRow 133 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_134 : ValidRow 134 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_135 : ValidRow 135 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_136 : ValidRow 136 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_137 : ValidRow 137 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_138 : ValidRow 138 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_139 : ValidRow 139 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_140 : ValidRow 140 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_141 : ValidRow 141 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_142 : ValidRow 142 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_143 : ValidRow 143 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_144 : ValidRow 144 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_145 : ValidRow 145 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_146 : ValidRow 146 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_147 : ValidRow 147 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_148 : ValidRow 148 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_149 : ValidRow 149 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_150 : ValidRow 150 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_151 : ValidRow 151 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_152 : ValidRow 152 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_153 : ValidRow 153 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_154 : ValidRow 154 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_155 : ValidRow 155 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_156 : ValidRow 156 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_157 : ValidRow 157 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_158 : ValidRow 158 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_159 : ValidRow 159 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_160 : ValidRow 160 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_161 : ValidRow 161 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_162 : ValidRow 162 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_163 : ValidRow 163 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_164 : ValidRow 164 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_165 : ValidRow 165 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_166 : ValidRow 166 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_167 : ValidRow 167 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_168 : ValidRow 168 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_169 : ValidRow 169 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_170 : ValidRow 170 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_171 : ValidRow 171 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_172 : ValidRow 172 := by decide +kernel
set_option maxRecDepth 25000 in
private theorem row_173 : ValidRow 173 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 25000 in
theorem row_checks (i k : Fin 174) : RowCheck mark 6 joint row inv i k := by
  fin_cases i
  · exact row_0 k
  · exact row_1 k
  · exact row_2 k
  · exact row_3 k
  · exact row_4 k
  · exact row_5 k
  · exact row_6 k
  · exact row_7 k
  · exact row_8 k
  · exact row_9 k
  · exact row_10 k
  · exact row_11 k
  · exact row_12 k
  · exact row_13 k
  · exact row_14 k
  · exact row_15 k
  · exact row_16 k
  · exact row_17 k
  · exact row_18 k
  · exact row_19 k
  · exact row_20 k
  · exact row_21 k
  · exact row_22 k
  · exact row_23 k
  · exact row_24 k
  · exact row_25 k
  · exact row_26 k
  · exact row_27 k
  · exact row_28 k
  · exact row_29 k
  · exact row_30 k
  · exact row_31 k
  · exact row_32 k
  · exact row_33 k
  · exact row_34 k
  · exact row_35 k
  · exact row_36 k
  · exact row_37 k
  · exact row_38 k
  · exact row_39 k
  · exact row_40 k
  · exact row_41 k
  · exact row_42 k
  · exact row_43 k
  · exact row_44 k
  · exact row_45 k
  · exact row_46 k
  · exact row_47 k
  · exact row_48 k
  · exact row_49 k
  · exact row_50 k
  · exact row_51 k
  · exact row_52 k
  · exact row_53 k
  · exact row_54 k
  · exact row_55 k
  · exact row_56 k
  · exact row_57 k
  · exact row_58 k
  · exact row_59 k
  · exact row_60 k
  · exact row_61 k
  · exact row_62 k
  · exact row_63 k
  · exact row_64 k
  · exact row_65 k
  · exact row_66 k
  · exact row_67 k
  · exact row_68 k
  · exact row_69 k
  · exact row_70 k
  · exact row_71 k
  · exact row_72 k
  · exact row_73 k
  · exact row_74 k
  · exact row_75 k
  · exact row_76 k
  · exact row_77 k
  · exact row_78 k
  · exact row_79 k
  · exact row_80 k
  · exact row_81 k
  · exact row_82 k
  · exact row_83 k
  · exact row_84 k
  · exact row_85 k
  · exact row_86 k
  · exact row_87 k
  · exact row_88 k
  · exact row_89 k
  · exact row_90 k
  · exact row_91 k
  · exact row_92 k
  · exact row_93 k
  · exact row_94 k
  · exact row_95 k
  · exact row_96 k
  · exact row_97 k
  · exact row_98 k
  · exact row_99 k
  · exact row_100 k
  · exact row_101 k
  · exact row_102 k
  · exact row_103 k
  · exact row_104 k
  · exact row_105 k
  · exact row_106 k
  · exact row_107 k
  · exact row_108 k
  · exact row_109 k
  · exact row_110 k
  · exact row_111 k
  · exact row_112 k
  · exact row_113 k
  · exact row_114 k
  · exact row_115 k
  · exact row_116 k
  · exact row_117 k
  · exact row_118 k
  · exact row_119 k
  · exact row_120 k
  · exact row_121 k
  · exact row_122 k
  · exact row_123 k
  · exact row_124 k
  · exact row_125 k
  · exact row_126 k
  · exact row_127 k
  · exact row_128 k
  · exact row_129 k
  · exact row_130 k
  · exact row_131 k
  · exact row_132 k
  · exact row_133 k
  · exact row_134 k
  · exact row_135 k
  · exact row_136 k
  · exact row_137 k
  · exact row_138 k
  · exact row_139 k
  · exact row_140 k
  · exact row_141 k
  · exact row_142 k
  · exact row_143 k
  · exact row_144 k
  · exact row_145 k
  · exact row_146 k
  · exact row_147 k
  · exact row_148 k
  · exact row_149 k
  · exact row_150 k
  · exact row_151 k
  · exact row_152 k
  · exact row_153 k
  · exact row_154 k
  · exact row_155 k
  · exact row_156 k
  · exact row_157 k
  · exact row_158 k
  · exact row_159 k
  · exact row_160 k
  · exact row_161 k
  · exact row_162 k
  · exact row_163 k
  · exact row_164 k
  · exact row_165 k
  · exact row_166 k
  · exact row_167 k
  · exact row_168 k
  · exact row_169 k
  · exact row_170 k
  · exact row_171 k
  · exact row_172 k
  · exact row_173 k
end Erdos101.SixSite

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R2.H1 :=
  Erdos101.ScaffoldArrangement.normalize_of_exact_rows Erdos101.SixSite.row_checks
