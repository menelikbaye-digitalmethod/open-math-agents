import OMAStatements.S_mo_468398

namespace OMA.P_mo_468398

open OMA.S_mo_468398 Classical

noncomputable section

abbrev I := unitInterval
abbrev E := C(I, ℝ)

def p0 : I := 0
def pm : I := ⟨1 / 2, by norm_num⟩
def p1 : I := 1

def oneMap : E := 1
def tMap : E := ⟨Subtype.val, continuous_subtype_val⟩

def g1 : E := ⟨fun t => Real.sin (2 * Real.pi * (t : ℝ)), by fun_prop⟩
def g2 : E := ⟨fun t => Real.sin (4 * Real.pi * (t : ℝ)), by fun_prop⟩

lemma lattice_norm_E (x y : E) (h : x ⊔ (-x) ≤ y ⊔ (-y)) : ‖x‖ ≤ ‖y‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg y)]
  intro t
  have ht : max (x t) (-x t) ≤ max (y t) (-y t) := h t
  rw [← abs_eq_max_neg, ← abs_eq_max_neg, ← Real.norm_eq_abs, ← Real.norm_eq_abs] at ht
  rw [Real.norm_eq_abs]
  rw [← Real.norm_eq_abs]
  exact ht.trans (ContinuousMap.norm_coe_le_norm y t)

def F2 : ClosedSublattice E where
  carrier := Set.univ
  isClosed' := isClosed_univ
  zero_mem' := Set.mem_univ _
  add_mem' _ _ := Set.mem_univ _
  smul_mem' _ _ _ := Set.mem_univ _
  sup_mem' _ _ := Set.mem_univ _
  inf_mem' _ _ := Set.mem_univ _

lemma F2_gen' : IsGenerator F2 (({oneMap, tMap} : Finset E) : Set E) := by
  refine ⟨Set.subset_univ _, Set.Subset.antisymm ?_ ?_⟩
  · intro f _
    rw [Set.mem_iInter₂]
    intro H hH
    have h1 : oneMap ∈ H.carrier := hH (by simp)
    have ht : tMap ∈ H.carrier := hH (by simp)
    have hsep : H.carrier.SeparatesPointsStrongly := by
      intro φ x y
      by_cases hxy : x = y
      · subst hxy
        exact ⟨φ x • oneMap, H.smul_mem' _ h1, by simp [oneMap], by simp [oneMap]⟩
      · have hne : (y : ℝ) - (x : ℝ) ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy).symm
        let c : ℝ := (φ y - φ x) / ((y : ℝ) - (x : ℝ))
        let d : ℝ := φ x - c * (x : ℝ)
        refine ⟨c • tMap + d • oneMap, H.add_mem' (H.smul_mem' c ht) (H.smul_mem' d h1), ?_, ?_⟩
        · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, tMap,
            oneMap, ContinuousMap.coe_mk, ContinuousMap.coe_one, Pi.one_apply, mul_one]
          dsimp [d]
          ring
        · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, tMap,
            oneMap, ContinuousMap.coe_mk, ContinuousMap.coe_one, Pi.one_apply, mul_one]
          dsimp [c, d]
          field_simp [hne]
          ring
    have htop : closure H.carrier = ⊤ :=
      ContinuousMap.sublattice_closure_eq_top H.carrier ⟨0, H.zero_mem'⟩
        (fun _ hx _ hy => H.inf_mem' hx hy) (fun _ hx _ hy => H.sup_mem' hx hy) hsep
    rw [H.isClosed'.closure_eq] at htop
    change H.carrier = Set.univ at htop
    rw [htop]
    trivial
  · refine Set.iInter₂_subset F2 (Set.subset_univ _)

lemma F2_fg_and_rank : IsFinitelyGenerated F2 ∧ rank F2 ≤ 2 := by
  refine ⟨⟨{oneMap, tMap}, F2_gen'⟩, ?_⟩
  refine (Nat.sInf_le (s := {k : ℕ | ∃ G : Finset E, G.card = k ∧ IsGenerator F2 (G : Set E)})
    ⟨{oneMap, tMap}, rfl, F2_gen'⟩).trans Finset.card_le_two

def F1 : ClosedSublattice E where
  carrier := {f : E | f p0 = f pm ∧ f pm = f p1}
  isClosed' := IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_eq (by fun_prop) (by fun_prop))
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' := fun c _ hx => ⟨by simp [hx.1], by simp [hx.2]⟩
  sup_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  inf_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩

lemma g1_mem_F1 : g1 ∈ F1.carrier := by
  have h0 : g1 p0 = 0 := by simp [g1, p0]
  have hm : g1 pm = 0 := by
    have : 2 * Real.pi * ((pm : ℝ)) = Real.pi := by simp [pm]; ring
    simp [g1, this]
  have h1 : g1 p1 = 0 := by
    have : 2 * Real.pi * ((p1 : ℝ)) = 2 * Real.pi := by simp [p1]
    simp [g1, this]
  exact ⟨h0.trans hm.symm, hm.trans h1.symm⟩

lemma g2_mem_F1 : g2 ∈ F1.carrier := by
  have h0 : g2 p0 = 0 := by simp [g2, p0]
  have hm : g2 pm = 0 := by
    have : 4 * Real.pi * ((pm : ℝ)) = 2 * Real.pi := by simp [pm]; ring
    simp [g2, this]
  have h1 : g2 p1 = 0 := by
    have : 4 * Real.pi * ((p1 : ℝ)) = ((4 : ℕ) : ℝ) * Real.pi := by simp [p1]
    change Real.sin (4 * Real.pi * ((p1 : ℝ))) = 0
    rw [this]
    exact Real.sin_nat_mul_pi 4
  exact ⟨h0.trans hm.symm, hm.trans h1.symm⟩

lemma one_mem_F1 : oneMap ∈ F1.carrier := ⟨rfl, rfl⟩

lemma g_pair_inj_on_pos (x y : I) (hx0 : (0 : ℝ) < x) (hx1 : (x : ℝ) < 1 / 2)
    (hy0 : (0 : ℝ) < y) (hy1 : (y : ℝ) < 1 / 2)
    (h1 : g1 x = g1 y) (h2 : g2 x = g2 y) : x = y := by
  have hsin_pos : 0 < Real.sin (2 * Real.pi * (x : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_eq : Real.sin (2 * Real.pi * (x : ℝ)) = Real.sin (2 * Real.pi * (y : ℝ)) := h1
  have h2x : Real.sin (4 * Real.pi * (x : ℝ)) =
      2 * Real.sin (2 * Real.pi * (x : ℝ)) * Real.cos (2 * Real.pi * (x : ℝ)) := by
    rw [show 4 * Real.pi * (x : ℝ) = 2 * (2 * Real.pi * (x : ℝ)) by ring, Real.sin_two_mul]
  have h2y : Real.sin (4 * Real.pi * (y : ℝ)) =
      2 * Real.sin (2 * Real.pi * (y : ℝ)) * Real.cos (2 * Real.pi * (y : ℝ)) := by
    rw [show 4 * Real.pi * (y : ℝ) = 2 * (2 * Real.pi * (y : ℝ)) by ring, Real.sin_two_mul]
  have hcos_eq : Real.cos (2 * Real.pi * (x : ℝ)) = Real.cos (2 * Real.pi * (y : ℝ)) := by
    have hmul : 2 * Real.sin (2 * Real.pi * (x : ℝ)) * Real.cos (2 * Real.pi * (x : ℝ)) =
        2 * Real.sin (2 * Real.pi * (x : ℝ)) * Real.cos (2 * Real.pi * (y : ℝ)) := by
      rw [← h2x, hsin_eq, ← h2y]
      exact h2
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_pos.ne') hmul
  have hinj := Real.injOn_cos
    (⟨by positivity, by nlinarith [Real.pi_pos]⟩ : 2 * Real.pi * (x : ℝ) ∈ Set.Icc 0 Real.pi)
    (⟨by positivity, by nlinarith [Real.pi_pos]⟩ : 2 * Real.pi * (y : ℝ) ∈ Set.Icc 0 Real.pi)
    hcos_eq
  exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hinj)

lemma g_pair_inj_on_neg (x y : I) (hx0 : (1 / 2 : ℝ) < x) (hx1 : (x : ℝ) < 1)
    (hy0 : (1 / 2 : ℝ) < y) (hy1 : (y : ℝ) < 1)
    (h1 : g1 x = g1 y) (h2 : g2 x = g2 y) : x = y := by
  have hx' : 2 * Real.pi * (x : ℝ) - Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hy' : 2 * Real.pi * (y : ℝ) - Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin_neg : Real.sin (2 * Real.pi * (x : ℝ)) < 0 := by
    rw [show 2 * Real.pi * (x : ℝ) = (2 * Real.pi * (x : ℝ) - Real.pi) + Real.pi by ring,
      Real.sin_add_pi]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hx'.1 hx'.2)
  have hsin_eq : Real.sin (2 * Real.pi * (x : ℝ)) = Real.sin (2 * Real.pi * (y : ℝ)) := h1
  have h2x : Real.sin (4 * Real.pi * (x : ℝ)) =
      2 * Real.sin (2 * Real.pi * (x : ℝ)) * Real.cos (2 * Real.pi * (x : ℝ)) := by
    rw [show 4 * Real.pi * (x : ℝ) = 2 * (2 * Real.pi * (x : ℝ)) by ring, Real.sin_two_mul]
  have h2y : Real.sin (4 * Real.pi * (y : ℝ)) =
      2 * Real.sin (2 * Real.pi * (y : ℝ)) * Real.cos (2 * Real.pi * (y : ℝ)) := by
    rw [show 4 * Real.pi * (y : ℝ) = 2 * (2 * Real.pi * (y : ℝ)) by ring, Real.sin_two_mul]
  have hcos_eq : Real.cos (2 * Real.pi * (x : ℝ)) = Real.cos (2 * Real.pi * (y : ℝ)) := by
    have hmul : 2 * Real.sin (2 * Real.pi * (x : ℝ)) * Real.cos (2 * Real.pi * (x : ℝ)) =
        2 * Real.sin (2 * Real.pi * (x : ℝ)) * Real.cos (2 * Real.pi * (y : ℝ)) := by
      rw [← h2x, hsin_eq, ← h2y]
      exact h2
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsin_neg.ne) hmul
  have hcos2 : Real.cos (2 * Real.pi - 2 * Real.pi * (x : ℝ)) =
      Real.cos (2 * Real.pi - 2 * Real.pi * (y : ℝ)) := by
    simpa [Real.cos_two_pi_sub] using hcos_eq
  have hinj := Real.injOn_cos
    (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
      2 * Real.pi - 2 * Real.pi * (x : ℝ) ∈ Set.Icc 0 Real.pi)
    (⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ :
      2 * Real.pi - 2 * Real.pi * (y : ℝ) ∈ Set.Icc 0 Real.pi)
    hcos2
  have hmul : 2 * Real.pi * (x : ℝ) = 2 * Real.pi * (y : ℝ) := by linarith
  exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul)

lemma F1_eq_of_g_pair_eq (f : E) (hf : f ∈ F1.carrier) (x y : I)
    (h1 : g1 x = g1 y) (h2 : g2 x = g2 y) : f x = f y := by
  have hmem_zero : ∀ z : I, g1 z = 0 → z = p0 ∨ z = pm ∨ z = p1 := by
    intro z hz
    have h0le : (0 : ℝ) ≤ z := z.2.1
    have hle1 : (z : ℝ) ≤ 1 := z.2.2
    rcases lt_trichotomy (z : ℝ) (1 / 2) with hlt | heq | hgt
    · rcases h0le.eq_or_lt with hz0 | hzpos
      · left; exact Subtype.ext hz0.symm
      · exfalso
        have : 0 < g1 z := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
        linarith
    · right; left; exact Subtype.ext heq
    · rcases hle1.eq_or_lt with hz1 | hzlt1
      · right; right; exact Subtype.ext hz1
      · exfalso
        have hz' : 2 * Real.pi * (z : ℝ) - Real.pi ∈ Set.Ioo 0 Real.pi :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hs : g1 z < 0 := by
          change Real.sin (2 * Real.pi * (z : ℝ)) < 0
          rw [show 2 * Real.pi * (z : ℝ) = (2 * Real.pi * (z : ℝ) - Real.pi) + Real.pi by ring,
            Real.sin_add_pi]
          exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hz'.1 hz'.2)
        linarith
  rcases lt_trichotomy (g1 x) 0 with hxneg | hx0 | hxpos
  · have hyneg : g1 y < 0 := h1 ▸ hxneg
    have hxr : (1 / 2 : ℝ) < x ∧ (x : ℝ) < 1 := by
      have h0le : (0 : ℝ) ≤ x := x.2.1
      have hle1 : (x : ℝ) ≤ 1 := x.2.2
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have : 0 ≤ Real.sin (2 * Real.pi * (x : ℝ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        linarith [show g1 x = Real.sin (2 * Real.pi * (x : ℝ)) from rfl]
      · by_contra hge
        have : (x : ℝ) = 1 := le_antisymm hle1 (not_lt.mp hge)
        have : g1 x = 0 := by
          change Real.sin (2 * Real.pi * (x : ℝ)) = 0
          rw [this, mul_one, Real.sin_two_pi]
        linarith
    have hyr : (1 / 2 : ℝ) < y ∧ (y : ℝ) < 1 := by
      have h0le : (0 : ℝ) ≤ y := y.2.1
      have hle1 : (y : ℝ) ≤ 1 := y.2.2
      refine ⟨?_, ?_⟩
      · by_contra hle
        push Not at hle
        have : 0 ≤ Real.sin (2 * Real.pi * (y : ℝ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        linarith [show g1 y = Real.sin (2 * Real.pi * (y : ℝ)) from rfl]
      · by_contra hge
        have : (y : ℝ) = 1 := le_antisymm hle1 (not_lt.mp hge)
        have : g1 y = 0 := by
          change Real.sin (2 * Real.pi * (y : ℝ)) = 0
          rw [this, mul_one, Real.sin_two_pi]
        linarith
    rw [g_pair_inj_on_neg x y hxr.1 hxr.2 hyr.1 hyr.2 h1 h2]
  · have hy0 : g1 y = 0 := h1.symm.trans hx0
    have hfx : f x = f pm := by
      rcases hmem_zero x hx0 with rfl | rfl | rfl
      · exact hf.1
      · rfl
      · exact hf.2.symm
    have hfy : f y = f pm := by
      rcases hmem_zero y hy0 with rfl | rfl | rfl
      · exact hf.1
      · rfl
      · exact hf.2.symm
    exact hfx.trans hfy.symm
  · have hypos : 0 < g1 y := h1 ▸ hxpos
    have hxr : (0 : ℝ) < x ∧ (x : ℝ) < 1 / 2 := by
      have h0le : (0 : ℝ) ≤ x := x.2.1
      have hle1 : (x : ℝ) ≤ 1 := x.2.2
      refine ⟨?_, ?_⟩
      · by_contra hle
        have : (x : ℝ) = 0 := le_antisymm (not_lt.mp hle) h0le
        have : g1 x = 0 := by simp [g1, this]
        linarith
      · by_contra hge
        push Not at hge
        have hx' : 2 * Real.pi * (x : ℝ) - Real.pi ∈ Set.Icc 0 Real.pi :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have : g1 x ≤ 0 := by
          change Real.sin (2 * Real.pi * (x : ℝ)) ≤ 0
          rw [show 2 * Real.pi * (x : ℝ) = (2 * Real.pi * (x : ℝ) - Real.pi) + Real.pi by ring,
            Real.sin_add_pi]
          exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)
        linarith
    have hyr : (0 : ℝ) < y ∧ (y : ℝ) < 1 / 2 := by
      have h0le : (0 : ℝ) ≤ y := y.2.1
      have hle1 : (y : ℝ) ≤ 1 := y.2.2
      refine ⟨?_, ?_⟩
      · by_contra hle
        have : (y : ℝ) = 0 := le_antisymm (not_lt.mp hle) h0le
        have : g1 y = 0 := by simp [g1, this]
        linarith
      · by_contra hge
        push Not at hge
        have hy' : 2 * Real.pi * (y : ℝ) - Real.pi ∈ Set.Icc 0 Real.pi :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have : g1 y ≤ 0 := by
          change Real.sin (2 * Real.pi * (y : ℝ)) ≤ 0
          rw [show 2 * Real.pi * (y : ℝ) = (2 * Real.pi * (y : ℝ) - Real.pi) + Real.pi by ring,
            Real.sin_add_pi]
          exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hy'.1 hy'.2)
        linarith
    rw [g_pair_inj_on_pos x y hxr.1 hxr.2 hyr.1 hyr.2 h1 h2]

lemma F1_fg : IsFinitelyGenerated F1 := by
  classical
  refine ⟨{oneMap, g1, g2}, ⟨?_, Set.Subset.antisymm ?_ ?_⟩⟩
  · intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact one_mem_F1
    · exact g1_mem_F1
    · exact g2_mem_F1
  · intro f hf
    rw [Set.mem_iInter₂]
    intro H hH
    have h1 : oneMap ∈ H.carrier := hH (by simp)
    have hg1 : g1 ∈ H.carrier := hH (by simp)
    have hg2 : g2 ∈ H.carrier := hH (by simp)
    let ψ : I → ℝ × ℝ := fun t => (g1 t, g2 t)
    have hψ_cont : Continuous ψ := g1.continuous.prodMk g2.continuous
    let K := Set.range ψ
    have hK_comp : IsCompact K := isCompact_range hψ_cont
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    let ψ0 : C(I, K) := ⟨fun t => ⟨ψ t, Set.mem_range_self t⟩, hψ_cont.subtype_mk _⟩
    have hψ0_surj : Function.Surjective ψ0 := fun ⟨_, t, rfl⟩ => ⟨t, rfl⟩
    let L : Set C(K, ℝ) := {h : C(K, ℝ) | ContinuousMap.comp h ψ0 ∈ H.carrier}
    have hL_nonempty : L.Nonempty := ⟨0, H.zero_mem'⟩
    have hL_inf : ∀ᵉ (u ∈ L) (v ∈ L), u ⊓ v ∈ L := fun u hu v hv => by
      change ContinuousMap.comp (u ⊓ v) ψ0 ∈ H.carrier
      rw [show ContinuousMap.comp (u ⊓ v) ψ0 =
        ContinuousMap.comp u ψ0 ⊓ ContinuousMap.comp v ψ0 by ext t; simp]
      exact H.inf_mem' hu hv
    have hL_sup : ∀ᵉ (u ∈ L) (v ∈ L), u ⊔ v ∈ L := fun u hu v hv => by
      change ContinuousMap.comp (u ⊔ v) ψ0 ∈ H.carrier
      rw [show ContinuousMap.comp (u ⊔ v) ψ0 =
        ContinuousMap.comp u ψ0 ⊔ ContinuousMap.comp v ψ0 by ext t; simp]
      exact H.sup_mem' hu hv
    have hL_sep : L.SeparatesPointsStrongly := by
      intro φ a b
      by_cases hab : a = b
      · subst hab
        refine ⟨φ a • (1 : C(K, ℝ)), ?_, by simp, by simp⟩
        change ContinuousMap.comp (φ a • (1 : C(K, ℝ))) ψ0 ∈ H.carrier
        rw [show ContinuousMap.comp (φ a • (1 : C(K, ℝ))) ψ0 = φ a • oneMap by ext t; simp [oneMap]]
        exact H.smul_mem' (φ a) h1
      · let c1 : C(K, ℝ) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
        let c2 : C(K, ℝ) := ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩
        have hc1 : c1 ∈ L := by
          change ContinuousMap.comp c1 ψ0 ∈ H.carrier
          rw [show ContinuousMap.comp c1 ψ0 = g1 by ext t; rfl]
          exact hg1
        have hc2 : c2 ∈ L := by
          change ContinuousMap.comp c2 ψ0 ∈ H.carrier
          rw [show ContinuousMap.comp c2 ψ0 = g2 by ext t; rfl]
          exact hg2
        have hcone : (1 : C(K, ℝ)) ∈ L := by
          change ContinuousMap.comp (1 : C(K, ℝ)) ψ0 ∈ H.carrier
          rw [show ContinuousMap.comp (1 : C(K, ℝ)) ψ0 = oneMap by ext t; rfl]
          exact h1
        have hadd : ∀ {u v : C(K, ℝ)}, u ∈ L → v ∈ L → u + v ∈ L := fun {u v} hu hv => by
          change ContinuousMap.comp (u + v) ψ0 ∈ H.carrier
          rw [show ContinuousMap.comp (u + v) ψ0 =
            ContinuousMap.comp u ψ0 + ContinuousMap.comp v ψ0 by ext t; simp]
          exact H.add_mem' hu hv
        have hsmul : ∀ (r : ℝ) {u : C(K, ℝ)}, u ∈ L → r • u ∈ L := fun r {u} hu => by
          change ContinuousMap.comp (r • u) ψ0 ∈ H.carrier
          rw [show ContinuousMap.comp (r • u) ψ0 = r • ContinuousMap.comp u ψ0 by ext t; simp]
          exact H.smul_mem' r hu
        have hne_val : (a : ℝ × ℝ) ≠ (b : ℝ × ℝ) := Subtype.coe_ne_coe.mpr hab
        by_cases hfst : (a : ℝ × ℝ).1 = (b : ℝ × ℝ).1
        · have hsnd : (a : ℝ × ℝ).2 ≠ (b : ℝ × ℝ).2 := fun h => hne_val (Prod.ext hfst h)
          have hdiff : (b : ℝ × ℝ).2 - (a : ℝ × ℝ).2 ≠ 0 := sub_ne_zero.mpr hsnd.symm
          let s : ℝ := (φ b - φ a) / ((b : ℝ × ℝ).2 - (a : ℝ × ℝ).2)
          let d : ℝ := φ a - s * (a : ℝ × ℝ).2
          refine ⟨s • c2 + d • 1, hadd (hsmul s hc2) (hsmul d hcone), ?_, ?_⟩
          · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
              ContinuousMap.coe_one, Pi.one_apply, mul_one, c2, ContinuousMap.coe_mk]
            dsimp [d]; ring
          · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
              ContinuousMap.coe_one, Pi.one_apply, mul_one, c2, ContinuousMap.coe_mk]
            dsimp [s, d]; field_simp [hdiff]; ring
        · have hdiff : (b : ℝ × ℝ).1 - (a : ℝ × ℝ).1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hfst)
          let s : ℝ := (φ b - φ a) / ((b : ℝ × ℝ).1 - (a : ℝ × ℝ).1)
          let d : ℝ := φ a - s * (a : ℝ × ℝ).1
          refine ⟨s • c1 + d • 1, hadd (hsmul s hc1) (hsmul d hcone), ?_, ?_⟩
          · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
              ContinuousMap.coe_one, Pi.one_apply, mul_one, c1, ContinuousMap.coe_mk]
            dsimp [d]; ring
          · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
              ContinuousMap.coe_one, Pi.one_apply, mul_one, c1, ContinuousMap.coe_mk]
            dsimp [s, d]; field_simp [hdiff]; ring
    have hL_top : closure L = ⊤ :=
      ContinuousMap.sublattice_closure_eq_top L hL_nonempty hL_inf hL_sup hL_sep
    have hf_fib : ∀ x y : I, ψ0 x = ψ0 y → f x = f y := by
      intro x y hxy
      have hxy' : g1 x = g1 y ∧ g2 x = g2 y := by
        have := congr_arg Subtype.val hxy
        exact Prod.ext_iff.mp this
      exact F1_eq_of_g_pair_eq f hf x y hxy'.1 hxy'.2
    let ftilde_fun : K → ℝ := fun z => f (Classical.choose (hψ0_surj z))
    have hftilde_eq : ∀ t : I, ftilde_fun (ψ0 t) = f t := by
      intro t
      exact hf_fib _ t (Classical.choose_spec (hψ0_surj (ψ0 t)))
    have hquot : Topology.IsQuotientMap ψ0 :=
      (ContinuousMap.continuous ψ0).isClosedMap.isQuotientMap (ContinuousMap.continuous ψ0)
        hψ0_surj
    have hftilde_cont : Continuous ftilde_fun := by
      rw [hquot.continuous_iff]
      convert f.continuous using 1
      ext t
      exact hftilde_eq t
    let ftilde : C(K, ℝ) := ⟨ftilde_fun, hftilde_cont⟩
    have hftilde_cl : ftilde ∈ closure L := by rw [hL_top]; trivial
    have hf_cl : f ∈ closure H.carrier := by
      rw [Metric.mem_closure_iff] at hftilde_cl ⊢
      intro ε hε
      obtain ⟨h, hhL, hdist⟩ := hftilde_cl ε hε
      refine ⟨ContinuousMap.comp h ψ0, hhL, ?_⟩
      rw [ContinuousMap.dist_lt_iff hε] at hdist ⊢
      intro t
      have := hdist (ψ0 t)
      simpa [ftilde, hftilde_eq t] using this
    rwa [H.isClosed'.closure_eq] at hf_cl
  · exact Set.iInter₂_subset F1 (by
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact one_mem_F1
      · exact g1_mem_F1
      · exact g2_mem_F1)

def coneSublattice (x y : I) (lam : ℝ) (hlam : 0 ≤ lam) : ClosedSublattice E where
  carrier := {f : E | f x = lam * f y}
  isClosed' := isClosed_eq (by fun_prop) (by fun_prop)
  zero_mem' := by simp
  add_mem' := fun hf hg => by simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply]; rw [hf, hg]; ring
  smul_mem' := fun c _ hf => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul]; rw [hf]; ring
  sup_mem' := fun hf hg => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.sup_apply]
    rw [hf, hg, mul_max_of_nonneg _ _ hlam]
  inf_mem' := fun hf hg => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.inf_apply]
    rw [hf, hg, mul_min_of_nonneg _ _ hlam]

lemma cone_eval_of_gen {G : Set E} (hG : IsGenerator F1 G) (x y : I) (lam : ℝ) (hlam : 0 ≤ lam)
    (hGsub : ∀ u ∈ G, u x = lam * u y) (f : E) (hf : f ∈ F1.carrier) : f x = lam * f y := by
  have hf_int : f ∈ ⋂ (H : ClosedSublattice E) (_ : G ⊆ H.carrier), H.carrier := by
    rw [← hG.2]; exact hf
  rw [Set.mem_iInter₂] at hf_int
  exact hf_int (coneSublattice x y lam hlam) (fun u hu => hGsub u hu)

lemma ivt_circle_contradiction {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc 0 (1 / 2)))
    (hend : h 0 = h (1 / 2))
    (hinj : Set.InjOn h (Set.Ico 0 (1 / 2))) : False := by
  have hc_ne : h (1 / 4) ≠ h 0 := by
    intro heq
    have : (1 / 4 : ℝ) = 0 := hinj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ heq
    norm_num at this
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (1 / 2)) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) (1 / 2)).Nonempty := ⟨0, le_rfl, by norm_num⟩
  obtain ⟨cmax, hcmax_mem, hcmax⟩ := hcomp.exists_isMaxOn hne hcont
  obtain ⟨cmin, hcmin_mem, hcmin⟩ := hcomp.exists_isMinOn hne hcont
  have hex : ∃ c ∈ Set.Ioo (0 : ℝ) (1 / 2), h c ≠ h 0 := by
    by_cases h1 : h cmax = h 0
    · by_cases h2 : h cmin = h 0
      · exfalso
        have hle : h (1 / 4) ≤ h cmax := hcmax ⟨by norm_num, by norm_num⟩
        have hge : h cmin ≤ h (1 / 4) := hcmin ⟨by norm_num, by norm_num⟩
        exact hc_ne (le_antisymm (h1 ▸ hle) (h2 ▸ hge))
      · refine ⟨cmin, ⟨lt_of_le_of_ne hcmin_mem.1 ?_, lt_of_le_of_ne hcmin_mem.2 ?_⟩, h2⟩
        · rintro rfl; exact h2 rfl
        · rintro rfl; exact h2 hend.symm
    · refine ⟨cmax, ⟨lt_of_le_of_ne hcmax_mem.1 ?_, lt_of_le_of_ne hcmax_mem.2 ?_⟩, h1⟩
      · rintro rfl; exact h1 rfl
      · rintro rfl; exact h1 hend.symm
  obtain ⟨c, hc_mem, hc_ne0⟩ := hex
  let m : ℝ := (h 0 + h c) / 2
  rcases lt_or_gt_of_ne hc_ne0 with hlt | hgt
  · have hm_mem : m ∈ Set.Icc (h c) (h 0) := by dsimp [m]; constructor <;> linarith
    have h1 := intermediate_value_Icc' hc_mem.1.le
      (hcont.mono (Set.Icc_subset_Icc le_rfl hc_mem.2.le)) hm_mem
    obtain ⟨t1, ht1_mem, ht1⟩ := h1
    have h2 := intermediate_value_Icc hc_mem.2.le
      (hcont.mono (Set.Icc_subset_Icc hc_mem.1.le le_rfl)) (hend ▸ hm_mem)
    obtain ⟨t2, ht2_mem, ht2⟩ := h2
    have ht1_lt : t1 < c := lt_of_le_of_ne ht1_mem.2
      (fun heq => by subst heq; dsimp [m] at ht1; linarith)
    have ht2_gt : c < t2 := lt_of_le_of_ne ht2_mem.1
      (fun heq => by subst heq; dsimp [m] at ht2; linarith)
    have ht2_lt : t2 < 1 / 2 := lt_of_le_of_ne ht2_mem.2
      (fun heq => by subst heq; dsimp [m] at ht2; linarith [hend])
    have heq : t1 = t2 := hinj ⟨ht1_mem.1, ht1_lt.trans hc_mem.2⟩
      ⟨(hc_mem.1.trans ht2_gt).le, ht2_lt⟩ (ht1.trans ht2.symm)
    linarith
  · have hm_mem : m ∈ Set.Icc (h 0) (h c) := by dsimp [m]; constructor <;> linarith
    have h1 := intermediate_value_Icc hc_mem.1.le
      (hcont.mono (Set.Icc_subset_Icc le_rfl hc_mem.2.le)) hm_mem
    obtain ⟨t1, ht1_mem, ht1⟩ := h1
    have h2 := intermediate_value_Icc' hc_mem.2.le
      (hcont.mono (Set.Icc_subset_Icc hc_mem.1.le le_rfl)) (hend ▸ hm_mem)
    obtain ⟨t2, ht2_mem, ht2⟩ := h2
    have ht1_lt : t1 < c := lt_of_le_of_ne ht1_mem.2
      (fun heq => by subst heq; dsimp [m] at ht1; linarith)
    have ht2_gt : c < t2 := lt_of_le_of_ne ht2_mem.1
      (fun heq => by subst heq; dsimp [m] at ht2; linarith)
    have ht2_lt : t2 < 1 / 2 := lt_of_le_of_ne ht2_mem.2
      (fun heq => by subst heq; dsimp [m] at ht2; linarith [hend])
    have heq : t1 = t2 := hinj ⟨ht1_mem.1, ht1_lt.trans hc_mem.2⟩
      ⟨(hc_mem.1.trans ht2_gt).le, ht2_lt⟩ (ht1.trans ht2.symm)
    linarith

lemma stereo_inj {z1 z2 w1 w2 v1 v2 : ℝ} (hz : z1 ^ 2 + z2 ^ 2 = 1)
    (hw : w1 ^ 2 + w2 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 = 1)
    (hw_ne : 1 - (z1 * w1 + z2 * w2) ≠ 0) (hv_ne : 1 - (z1 * v1 + z2 * v2) ≠ 0)
    (heq : (z1 * w2 - z2 * w1) / (1 - (z1 * w1 + z2 * w2)) =
      (z1 * v2 - z2 * v1) / (1 - (z1 * v1 + z2 * v2))) :
    w1 = v1 ∧ w2 = v2 := by
  let a := z1 * w1 + z2 * w2
  let b := z1 * w2 - z2 * w1
  let a' := z1 * v1 + z2 * v2
  let b' := z1 * v2 - z2 * v1
  let s := b / (1 - a)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    calc a ^ 2 + b ^ 2 = (z1 ^ 2 + z2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by dsimp [a, b]; ring
    _ = 1 := by rw [hz, hw, mul_one]
  have ha'b' : a' ^ 2 + b' ^ 2 = 1 := by
    calc a' ^ 2 + b' ^ 2 = (z1 ^ 2 + z2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by dsimp [a', b']; ring
    _ = 1 := by rw [hz, hv, mul_one]
  have hbs : b = s * (1 - a) := (div_eq_iff hw_ne).mp rfl
  have hb's : b' = s * (1 - a') := (div_eq_iff hv_ne).mp heq.symm
  have hspos : s ^ 2 + 1 ≠ 0 := by positivity
  have ha_eq : a = (s ^ 2 - 1) / (s ^ 2 + 1) := by
    have hquad : (1 - a) * (1 + a - s ^ 2 * (1 - a)) = 0 := by
      calc (1 - a) * (1 + a - s ^ 2 * (1 - a))
          = 1 - a ^ 2 - (s * (1 - a)) ^ 2 := by ring
      _ = 1 - (a ^ 2 + b ^ 2) := by rw [← hbs]; ring
      _ = 0 := by rw [hab, sub_self]
    have hfac := (mul_eq_zero.mp hquad).resolve_left hw_ne
    field_simp [hspos]
    linarith
  have ha'_eq : a' = (s ^ 2 - 1) / (s ^ 2 + 1) := by
    have hquad : (1 - a') * (1 + a' - s ^ 2 * (1 - a')) = 0 := by
      calc (1 - a') * (1 + a' - s ^ 2 * (1 - a'))
          = 1 - a' ^ 2 - (s * (1 - a')) ^ 2 := by ring
      _ = 1 - (a' ^ 2 + b' ^ 2) := by rw [← hb's]; ring
      _ = 0 := by rw [ha'b', sub_self]
    have hfac := (mul_eq_zero.mp hquad).resolve_left hv_ne
    field_simp [hspos]
    linarith
  have haa' : a = a' := ha_eq.trans ha'_eq.symm
  have hbb' : b = b' := by rw [hbs, hb's, haa']
  constructor
  · have h1 : z1 * a - z2 * b = w1 := by
      calc z1 * a - z2 * b = (z1 ^ 2 + z2 ^ 2) * w1 := by dsimp [a, b]; ring
      _ = w1 := by rw [hz, one_mul]
    have h2 : z1 * a' - z2 * b' = v1 := by
      calc z1 * a' - z2 * b' = (z1 ^ 2 + z2 ^ 2) * v1 := by dsimp [a', b']; ring
      _ = v1 := by rw [hz, one_mul]
    rw [← h1, ← h2, haa', hbb']
  · have h1 : z2 * a + z1 * b = w2 := by
      calc z2 * a + z1 * b = (z1 ^ 2 + z2 ^ 2) * w2 := by dsimp [a, b]; ring
      _ = w2 := by rw [hz, one_mul]
    have h2 : z2 * a' + z1 * b' = v2 := by
      calc z2 * a' + z1 * b' = (z1 ^ 2 + z2 ^ 2) * v2 := by dsimp [a', b']; ring
      _ = v2 := by rw [hz, one_mul]
    rw [← h1, ← h2, haa', hbb']

lemma F1_rank_ge_three : 3 ≤ rank F1 := by
  classical
  by_contra hlt
  push Not at hlt
  have hmem : rank F1 ∈ {k : ℕ | ∃ G : Finset E, G.card = k ∧ IsGenerator F1 (G : Set E)} := by
    apply Nat.sInf_mem
    obtain ⟨G, hG⟩ := F1_fg
    exact ⟨G.card, G, rfl, hG⟩
  obtain ⟨G, hGcard, hG⟩ := hmem
  have hG_le2 : G.card ≤ 2 := by omega
  have hex_pq : ∃ p q : E, p ∈ F1.carrier ∧ q ∈ F1.carrier ∧ (G : Set E) ⊆ {p, q} := by
    interval_cases hcard : G.card
    · refine ⟨0, 0, F1.zero_mem', F1.zero_mem', ?_⟩
      simp [Finset.card_eq_zero.mp hcard]
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have haF : a ∈ F1.carrier := hG.1 (by simp [ha])
      refine ⟨a, a, haF, haF, ?_⟩
      simp [ha]
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hcard
      have haF : a ∈ F1.carrier := hG.1 (by simp [hab])
      have hbF : b ∈ F1.carrier := hG.1 (by simp [hab])
      refine ⟨a, b, haF, hbF, ?_⟩
      simp [hab]
  obtain ⟨p, q, hpF, hqF, hGsub⟩ := hex_pq
  have hnorm_pos : ∀ x : I, 0 < Real.sqrt (p x ^ 2 + q x ^ 2) := by
    intro x
    apply Real.sqrt_pos.mpr
    by_contra hle
    have h0 : p x ^ 2 + q x ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hpx : p x = 0 := by nlinarith [sq_nonneg (p x), sq_nonneg (q x)]
    have hqx : q x = 0 := by nlinarith [sq_nonneg (p x), sq_nonneg (q x)]
    have h1 := cone_eval_of_gen hG x x 0 le_rfl (fun u hu => by
      rcases hGsub hu with rfl | rfl <;> simp [hpx, hqx]) oneMap one_mem_F1
    simp [oneMap] at h1
  let N : I → ℝ := fun x => Real.sqrt (p x ^ 2 + q x ^ 2)
  let phi1 : I → ℝ := fun x => p x / N x
  let phi2 : I → ℝ := fun x => q x / N x
  have hunit : ∀ x : I, phi1 x ^ 2 + phi2 x ^ 2 = 1 := by
    intro x
    have hN : N x ≠ 0 := (hnorm_pos x).ne'
    dsimp [phi1, phi2, N]
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self]
    exact ne_of_gt (Real.sqrt_pos.mp (hnorm_pos x))
  have hphi1_cont : Continuous phi1 :=
    p.continuous.div (Continuous.sqrt (by fun_prop)) fun x => (hnorm_pos x).ne'
  have hphi2_cont : Continuous phi2 :=
    q.continuous.div (Continuous.sqrt (by fun_prop)) fun x => (hnorm_pos x).ne'
  have hphi_eq_implies : ∀ x y : I, phi1 x = phi1 y → phi2 x = phi2 y →
      ∀ f ∈ F1.carrier, f x = f y := by
    intro x y h1 h2 f hf
    let lam : ℝ := N x / N y
    have hlam : 0 ≤ lam := div_nonneg (hnorm_pos x).le (hnorm_pos y).le
    have hpx : p x = lam * p y := by
      have hNx := (hnorm_pos x).ne'
      calc
        p x = (p x / N x) * N x := (div_mul_cancel₀ _ hNx).symm
        _ = (phi1 x) * N x := rfl
        _ = (phi1 y) * N x := by rw [h1]
        _ = (p y / N y) * N x := rfl
        _ = lam * p y := by dsimp [lam]; ring
    have hqx : q x = lam * q y := by
      have hNx := (hnorm_pos x).ne'
      calc
        q x = (q x / N x) * N x := (div_mul_cancel₀ _ hNx).symm
        _ = (phi2 x) * N x := rfl
        _ = (phi2 y) * N x := by rw [h2]
        _ = (q y / N y) * N x := rfl
        _ = lam * q y := by dsimp [lam]; ring
    have hlam1 : (1 : ℝ) = lam * 1 := cone_eval_of_gen hG x y lam hlam
      (fun u hu => by rcases hGsub hu with rfl | rfl <;> assumption) oneMap one_mem_F1
    have heq1 : lam = 1 := by linarith
    have hres := cone_eval_of_gen hG x y lam hlam
      (fun u hu => by rcases hGsub hu with rfl | rfl <;> assumption) f hf
    simpa [heq1] using hres
  have hphi_end : phi1 p0 = phi1 pm ∧ phi2 p0 = phi2 pm := by
    have hN : N p0 = N pm := by simp [N, hpF.1, hqF.1]
    exact ⟨by simp [phi1, hpF.1, hN], by simp [phi2, hqF.1, hN]⟩
  let p34 : I := ⟨3 / 4, by norm_num⟩
  let z1 : ℝ := phi1 p34
  let z2 : ℝ := phi2 p34
  have hz_unit : z1 ^ 2 + z2 ^ 2 = 1 := hunit p34
  have havoid : ∀ x : I, (x : ℝ) ≤ 1 / 2 → phi1 x ≠ z1 ∨ phi2 x ≠ z2 := by
    intro x hx
    by_contra hboth
    push Not at hboth
    have hg1_eq := hphi_eq_implies x p34 hboth.1 hboth.2 g1 g1_mem_F1
    have hx_nonneg : 0 ≤ g1 x :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) x.2.1)
        (by nlinarith [Real.pi_pos])
    have hp34_neg : g1 p34 = -1 := by
      have : 2 * Real.pi * (p34 : ℝ) = 3 * (Real.pi / 2) := by simp [p34]; ring
      change Real.sin (2 * Real.pi * (p34 : ℝ)) = -1
      rw [this, show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    linarith
  have hden_ne : ∀ x : I, (x : ℝ) ≤ 1 / 2 → 1 - (z1 * phi1 x + z2 * phi2 x) ≠ 0 := by
    intro x hx h0
    have hsq : (z1 - phi1 x) ^ 2 + (z2 - phi2 x) ^ 2 = 0 := by
      calc
        (z1 - phi1 x) ^ 2 + (z2 - phi2 x) ^ 2
            = (z1 ^ 2 + z2 ^ 2) + (phi1 x ^ 2 + phi2 x ^ 2) - 2 * (z1 * phi1 x + z2 * phi2 x) := by
              ring
        _ = 0 := by rw [hz_unit, hunit x]; linarith
    have h1 : z1 = phi1 x := by nlinarith [sq_nonneg (z1 - phi1 x), sq_nonneg (z2 - phi2 x)]
    have h2 : z2 = phi2 x := by nlinarith [sq_nonneg (z1 - phi1 x), sq_nonneg (z2 - phi2 x)]
    rcases havoid x hx with hne1 | hne2
    · exact hne1 h1.symm
    · exact hne2 h2.symm
  let clamp : ℝ → I := fun t => ⟨max 0 (min (1 / 2) t),
    ⟨le_max_left _ _, max_le zero_le_one ((min_le_left _ _).trans (by norm_num))⟩⟩
  have hclamp_cont : Continuous clamp := Continuous.subtype_mk
    (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_le : ∀ t : ℝ, (clamp t : ℝ) ≤ 1 / 2 := fun t =>
    max_le (by norm_num) (min_le_left _ _)
  have hclamp_mem : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), (clamp t : ℝ) = t := fun t ht => by
    dsimp [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let h : ℝ → ℝ := fun t =>
    (z1 * phi2 (clamp t) - z2 * phi1 (clamp t)) /
      (1 - (z1 * phi1 (clamp t) + z2 * phi2 (clamp t)))
  have hh_cont : ContinuousOn h (Set.Icc 0 (1 / 2)) := by
    refine Continuous.continuousOn ?_
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => hden_ne (clamp t) (hclamp_le t)
  have hh_end : h 0 = h (1 / 2) := by
    have hc0 : clamp 0 = p0 := Subtype.ext (by simp [clamp, p0])
    have hcm : clamp (1 / 2) = pm := Subtype.ext (by simp [clamp, pm])
    dsimp [h]
    rw [hc0, hcm, hphi_end.1, hphi_end.2]
  have hh_inj : Set.InjOn h (Set.Ico 0 (1 / 2)) := by
    intro t1 ht1 t2 ht2 heq
    let c1 : I := ⟨t1, ht1.1, ht1.2.le.trans (by norm_num)⟩
    let c2 : I := ⟨t2, ht2.1, ht2.2.le.trans (by norm_num)⟩
    have h1m : clamp t1 = c1 := Subtype.ext (hclamp_mem t1 ⟨ht1.1, ht1.2.le⟩)
    have h2m : clamp t2 = c2 := Subtype.ext (hclamp_mem t2 ⟨ht2.1, ht2.2.le⟩)
    have heq' : (z1 * phi2 c1 - z2 * phi1 c1) / (1 - (z1 * phi1 c1 + z2 * phi2 c1)) =
        (z1 * phi2 c2 - z2 * phi1 c2) / (1 - (z1 * phi1 c2 + z2 * phi2 c2)) := by
      dsimp [h] at heq
      rwa [h1m, h2m] at heq
    obtain ⟨hwv1, hwv2⟩ := stereo_inj hz_unit (hunit c1) (hunit c2)
      (hden_ne c1 ht1.2.le) (hden_ne c2 ht2.2.le) heq'
    have hg1_eq := hphi_eq_implies c1 c2 hwv1 hwv2 g1 g1_mem_F1
    have hg2_eq := hphi_eq_implies c1 c2 hwv1 hwv2 g2 g2_mem_F1
    rcases ht1.1.eq_or_lt with rfl | ht1_pos
    · rcases ht2.1.eq_or_lt with rfl | ht2_pos
      · rfl
      · exfalso
        have h0 : g1 c1 = 0 := by simp [g1, c1]
        have hpos : 0 < g1 c2 :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, ht2.2])
        rw [← hg1_eq, h0] at hpos
        exact lt_irrefl 0 hpos
    · rcases ht2.1.eq_or_lt with rfl | ht2_pos
      · exfalso
        have h0 : g1 c2 = 0 := by simp [g1, c2]
        have hpos : 0 < g1 c1 :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, ht1.2])
        rw [hg1_eq, h0] at hpos
        exact lt_irrefl 0 hpos
      · have hceq := g_pair_inj_on_pos c1 c2 ht1_pos ht1.2 ht2_pos ht2.2 hg1_eq hg2_eq
        exact congr_arg Subtype.val hceq
  exact ivt_circle_contradiction hh_cont hh_end hh_inj

end

end OMA.P_mo_468398

open OMA.S_mo_468398 Classical OMA.P_mo_468398 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468398.main) := by
  intro hmain
  have hle : rank F1 ≤ rank F2 :=
    hmain E lattice_norm_E F1 F2 F1_fg F2_fg_and_rank.1 (Set.subset_univ _)
  have h2 := F2_fg_and_rank.2
  have h3 := F1_rank_ge_three
  omega
