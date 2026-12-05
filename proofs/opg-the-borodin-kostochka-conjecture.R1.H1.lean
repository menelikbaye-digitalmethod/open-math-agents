import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R1
import Mathlib

/-!
# Brooks theorem for the Borodin-Kostochka boundary case

Proves Brooks theorem for finite graphs with `3 ≤ Δ`, maximum degree at most `Δ`, and
clique number at most `Δ` (via Lovasz 1975):
1. Reduces to connected components, then splits into:
   - a component containing a vertex of degree strictly less than `Δ` (greedy coloring in
     decreasing distance from that root),
   - a `Δ`-regular component with a cut-vertex `x` (greedy coloring each block `B ∪ {x}`
     rooted at `x`, aligning the color of `x` across blocks),
   - a 2-connected `Δ`-regular non-clique component (choosing a non-universal vertex `x` and
     either a neighbor-nonneighbor cherry when `C \ {x}` is 2-connected, or two minimal
     end-blocks of `C \ {x}` whose neighbors of `x` form a cherry `(x, y₁, y₂)` with
     `C \ {y₁, y₂}` connected, then greedy-coloring in decreasing distance from the cherry root).
2. Specializes to `9 ≤ G.maxDegree`, `G.cliqueNum = G.maxDegree` to obtain
   `G.chromaticNumber ≤ G.maxDegree`.
-/

namespace OMA.P_opg_the_borodin_kostochka_conjecture_R1_H1

open Classical SimpleGraph Finset

variable {V : Type}

private def ReachIn (G : SimpleGraph V) (U : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ U

private def ConnIn (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ReachIn G U u v

private lemma reachIn_refl {G : SimpleGraph V} {U : Finset V} {u : V} (hu : u ∈ U) :
    ReachIn G U u u :=
  ⟨.nil, by simp [hu]⟩

private lemma reachIn_symm {G : SimpleGraph V} {U : Finset V} {u v : V}
    (h : ReachIn G U u v) : ReachIn G U v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun w hw => hp w (by simpa [Walk.support_reverse] using hw)⟩

private lemma reachIn_trans {G : SimpleGraph V} {U : Finset V} {u v w : V}
    (h₁ : ReachIn G U u v) (h₂ : ReachIn G U v w) : ReachIn G U u w := by
  obtain ⟨p, hp⟩ := h₁
  obtain ⟨q, hq⟩ := h₂
  refine ⟨p.append q, ?_⟩
  induction p with
  | nil => exact hq
  | @cons a b c hab r ih =>
    intro z hz
    simp only [Walk.cons_append, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hp z (by simp)
    · exact ih (fun t ht => hp t (by simp [ht])) q hq z hz'

private lemma reachIn_of_adj {G : SimpleGraph V} {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) (h : G.Adj u v) : ReachIn G U u v :=
  ⟨.cons h .nil, by simp [hu, hv]⟩

private lemma reachIn_mono {G : SimpleGraph V} {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂)
    {u v : V} (h : ReachIn G U₁ u v) : ReachIn G U₂ u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun w hw => hsub (hp w hw)⟩

private noncomputable def distIn (G : SimpleGraph V) (U : Finset V) (r v : V) : ℕ :=
  if h : ∃ n : ℕ, ∃ p : G.Walk r v, p.length = n ∧ ∀ w ∈ p.support, w ∈ U then
    Nat.find h
  else 0

private lemma exists_adj_distIn_lt {G : SimpleGraph V} {U : Finset V} {r v : V}
    (hconn : ConnIn G U) (hr : r ∈ U) (hv : v ∈ U) (hvr : v ≠ r) :
    ∃ w ∈ U, G.Adj v w ∧ distIn G U r w < distIn G U r v := by
  have hex : ∃ n : ℕ, ∃ p : G.Walk r v, p.length = n ∧ ∀ w ∈ p.support, w ∈ U := by
    obtain ⟨p, hp⟩ := hconn r hr v hv
    exact ⟨p.length, p, rfl, hp⟩
  have hdv : distIn G U r v = Nat.find hex := dif_pos hex
  obtain ⟨p, hplen, hpsupp⟩ := Nat.find_spec hex
  cases hrev : p.reverse with
  | nil =>
    exact absurd rfl hvr
  | @cons _ w _ hvw q =>
    have hwU : w ∈ U := by
      have hwmem : w ∈ p.reverse.support := by rw [hrev]; simp
      exact hpsupp w (by simpa [Walk.support_reverse] using hwmem)
    have hqsupp : ∀ z ∈ q.reverse.support, z ∈ U := by
      intro z hz
      have hz' : z ∈ q.support := by simpa [Walk.support_reverse] using hz
      have hz'' : z ∈ p.reverse.support := by rw [hrev]; simp [hz']
      exact hpsupp z (by simpa [Walk.support_reverse] using hz'')
    have hexw : ∃ n : ℕ, ∃ p' : G.Walk r w, p'.length = n ∧ ∀ z ∈ p'.support, z ∈ U :=
      ⟨q.reverse.length, q.reverse, rfl, hqsupp⟩
    have hdw : distIn G U r w = Nat.find hexw := dif_pos hexw
    have hlen_lt : q.reverse.length < Nat.find hex := by
      have h1 : p.reverse.length = p.length := Walk.length_reverse p
      have h2 : p.reverse.length = q.length + 1 := by rw [hrev]; rfl
      have h3 : q.reverse.length = q.length := Walk.length_reverse q
      omega
    have hle : Nat.find hexw ≤ q.reverse.length :=
      Nat.find_min' hexw ⟨q.reverse, rfl, hqsupp⟩
    refine ⟨w, hwU, hvw, ?_⟩
    rw [hdw, hdv]
    omega

private def ProperOn (G : SimpleGraph V) (S : Finset V) {Δ : ℕ} (c : V → Fin Δ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v

private lemma greedy_extend [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (r : V) (dist : V → ℕ) :
    ∀ (k : ℕ) (P S : Finset V), S.card = k →
      r ∉ P → r ∉ S → Disjoint P S →
      (∀ v ∈ S, G.degree v ≤ Δ) →
      (∀ v ∈ S, ∃ w ∈ insert r S, G.Adj v w ∧ dist w < dist v) →
      ∀ c₀ : V → Fin Δ, ProperOn G P c₀ →
        ∃ c : V → Fin Δ, ProperOn G (S ∪ P) c ∧ ∀ x ∈ P, c x = c₀ x := by
  intro k
  induction k with
  | zero =>
    intro P S hcard _ _ _ _ _ c₀ hc₀
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨c₀, by simpa using hc₀, fun _ _ => rfl⟩
  | succ k ih =>
    intro P S hcard hrP hrS hdisj hdeg hstep c₀ hc₀
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S dist hSne
    obtain ⟨w, hwmem, hvw, hdw⟩ := hstep v hvS
    have hw_not_P : w ∉ P := by
      rcases mem_insert.mp hwmem with rfl | hwS
      · exact hrP
      · exact Finset.disjoint_right.mp hdisj hwS
    have hv_not_P : v ∉ P := Finset.disjoint_right.mp hdisj hvS
    have hsub : G.neighborFinset v ∩ P ⊆ (G.neighborFinset v).erase w := by
      intro u hu
      obtain ⟨huN, huP⟩ := mem_inter.mp hu
      exact mem_erase.mpr ⟨fun heq => hw_not_P (heq ▸ huP), huN⟩
    have hwN : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
    have hused_lt : ((G.neighborFinset v ∩ P).image c₀).card <
        (Finset.univ : Finset (Fin Δ)).card := by
      have h1 : ((G.neighborFinset v ∩ P).image c₀).card ≤ (G.neighborFinset v ∩ P).card :=
        Finset.card_image_le
      have h2 : (G.neighborFinset v ∩ P).card ≤ ((G.neighborFinset v).erase w).card :=
        Finset.card_le_card hsub
      have h3 : ((G.neighborFinset v).erase w).card = G.degree v - 1 := by
        rw [Finset.card_erase_of_mem hwN, G.card_neighborFinset_eq_degree]
      have h4 : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, hwN⟩
      have h5 : G.degree v ≤ Δ := hdeg v hvS
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
    let c₁ : V → Fin Δ := Function.update c₀ v col
    have hc₁ : ProperOn G (insert v P) c₁ := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hxP <;> rcases mem_insert.mp hy with rfl | hyP
      · exact absurd rfl (G.ne_of_adj hxy)
      · have hyne : y ≠ x := fun h => hv_not_P (h ▸ hyP)
        simp only [c₁, Function.update_self, Function.update_of_ne hyne]
        intro heq
        apply hcol_not
        exact mem_image.mpr ⟨y, mem_inter.mpr ⟨(mem_neighborFinset G x y).mpr hxy, hyP⟩, heq.symm⟩
      · have hxne : x ≠ y := fun h => hv_not_P (h ▸ hxP)
        simp only [c₁, Function.update_self, Function.update_of_ne hxne]
        intro heq
        apply hcol_not
        exact mem_image.mpr ⟨x, mem_inter.mpr ⟨(mem_neighborFinset G y x).mpr hxy.symm, hxP⟩, heq⟩
      · have hxne : x ≠ v := fun h => hv_not_P (h ▸ hxP)
        have hyne : y ≠ v := fun h => hv_not_P (h ▸ hyP)
        simp only [c₁, Function.update_of_ne hxne, Function.update_of_ne hyne]
        exact hc₀ x hxP y hyP hxy
    have hrP' : r ∉ insert v P := by
      rw [mem_insert]
      rintro (rfl | h)
      · exact hrS hvS
      · exact hrP h
    have hrS' : r ∉ S.erase v := fun h => hrS (mem_of_mem_erase h)
    have hdisj' : Disjoint (insert v P) (S.erase v) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_insert.mp hx1 with rfl | hxP
      · exact (mem_erase.mp hx2).1 rfl
      · exact Finset.disjoint_left.mp hdisj hxP (mem_of_mem_erase hx2)
    have hcard' : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hvS, hcard]
      omega
    have hstep' : ∀ u ∈ S.erase v, ∃ z ∈ insert r (S.erase v), G.Adj u z ∧ dist z < dist u := by
      intro u hu
      have huS : u ∈ S := mem_of_mem_erase hu
      obtain ⟨z, hzmem, huz, hdz⟩ := hstep u huS
      have hzv : z ≠ v := by
        rintro rfl
        have hle : dist u ≤ dist z := hvmax u huS
        omega
      refine ⟨z, ?_, huz, hdz⟩
      rcases mem_insert.mp hzmem with rfl | hzS
      · exact mem_insert_self z _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨hzv, hzS⟩)
    obtain ⟨c, hc_prop, hc_agree⟩ := ih (insert v P) (S.erase v) hcard' hrP' hrS' hdisj'
      (fun u hu => hdeg u (mem_of_mem_erase hu)) hstep' c₁ hc₁
    have hunion : S.erase v ∪ insert v P = S ∪ P := by
      ext x
      simp only [mem_union, mem_erase, mem_insert]
      by_cases hxv : x = v
      · subst hxv; simp [hvS]
      · simp [hxv]
    rw [hunion] at hc_prop
    refine ⟨c, hc_prop, fun x hxP => ?_⟩
    rw [hc_agree x (mem_insert_of_mem hxP)]
    have hxv : x ≠ v := fun h => hv_not_P (h ▸ hxP)
    simp only [c₁, Function.update_of_ne hxv]

private lemma color_of_low_degree_root [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (U : Finset V) (r : V) (hr : r ∈ U) (hconn : ConnIn G U)
    (hdeg : ∀ v ∈ U, v ≠ r → G.degree v ≤ Δ)
    (hrdeg : (G.neighborFinset r ∩ U).card < Δ) :
    ∃ c : V → Fin Δ, ProperOn G U c := by
  have hΔpos : 0 < Δ := Nat.lt_of_le_of_lt (Nat.zero_le _) hrdeg
  have hstep : ∀ v ∈ U.erase r, ∃ w ∈ insert r (U.erase r), G.Adj v w ∧
      distIn G U r w < distIn G U r v := by
    intro v hv
    obtain ⟨hvr, hvU⟩ := mem_erase.mp hv
    obtain ⟨w, hwU, hvw, hdw⟩ := exists_adj_distIn_lt hconn hr hvU hvr
    refine ⟨w, ?_, hvw, hdw⟩
    rw [Finset.insert_erase hr]
    exact hwU
  obtain ⟨c, hc_prop, _⟩ := greedy_extend G r (distIn G U r) (U.erase r).card ∅ (U.erase r) rfl
    (Finset.notMem_empty r) (Finset.notMem_erase r U) (Finset.disjoint_empty_left _)
    (fun v hv => hdeg v (mem_of_mem_erase hv) (mem_erase.mp hv).1) hstep
    (fun _ => ⟨0, hΔpos⟩) (by simp [ProperOn])
  rw [Finset.union_empty] at hc_prop
  have hused_lt : ((G.neighborFinset r ∩ U.erase r).image c).card <
      (Finset.univ : Finset (Fin Δ)).card := by
    have h1 : ((G.neighborFinset r ∩ U.erase r).image c).card ≤ (G.neighborFinset r ∩ U.erase r).card :=
      Finset.card_image_le
    have h2 : (G.neighborFinset r ∩ U.erase r).card ≤ (G.neighborFinset r ∩ U).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset r U))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  refine ⟨Function.update c r col, ?_⟩
  intro x hx y hy hxy
  by_cases hxr : x = r <;> by_cases hyr : y = r
  · subst hxr; subst hyr; exact absurd rfl (G.ne_of_adj hxy)
  · subst hxr
    simp only [Function.update_self, Function.update_of_ne hyr]
    intro heq
    apply hcol_not
    exact mem_image.mpr ⟨y, mem_inter.mpr ⟨(mem_neighborFinset G x y).mpr hxy,
      mem_erase.mpr ⟨hyr, hy⟩⟩, heq.symm⟩
  · subst hyr
    simp only [Function.update_self, Function.update_of_ne hxr]
    intro heq
    apply hcol_not
    exact mem_image.mpr ⟨x, mem_inter.mpr ⟨(mem_neighborFinset G y x).mpr hxy.symm,
      mem_erase.mpr ⟨hxr, hx⟩⟩, heq⟩
  · simp only [Function.update_of_ne hxr, Function.update_of_ne hyr]
    exact hc_prop x (mem_erase.mpr ⟨hxr, hx⟩) y (mem_erase.mpr ⟨hyr, hy⟩) hxy

private lemma color_of_cherry [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 0 < Δ)
    (C : Finset V) (r y₁ y₂ : V) (hr : r ∈ C) (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    (hne : y₁ ≠ y₂) (hnadj : ¬ G.Adj y₁ y₂) (hry₁ : G.Adj r y₁) (hry₂ : G.Adj r y₂)
    (hdeg : ∀ v ∈ C, G.degree v ≤ Δ)
    (hconn : ConnIn G ((C.erase y₁).erase y₂)) :
    ∃ c : V → Fin Δ, ProperOn G C c := by
  let U := (C.erase y₁).erase y₂
  have hry₁_ne : r ≠ y₁ := G.ne_of_adj hry₁
  have hry₂_ne : r ≠ y₂ := G.ne_of_adj hry₂
  have hrU : r ∈ U := mem_erase.mpr ⟨hry₂_ne, mem_erase.mpr ⟨hry₁_ne, hr⟩⟩
  let P : Finset V := {y₁, y₂}
  let S : Finset V := U.erase r
  have hrP : r ∉ P := by simp [P, hry₁_ne, hry₂_ne]
  have hrS : r ∉ S := Finset.notMem_erase r U
  have hdisj : Disjoint P S := by
    rw [Finset.disjoint_left]
    intro x hxP hxS
    have hxU : x ∈ U := mem_of_mem_erase hxS
    simp only [P, mem_insert, mem_singleton] at hxP
    rcases hxP with rfl | rfl
    · exact (mem_erase.mp (mem_of_mem_erase hxU)).1 rfl
    · exact (mem_erase.mp hxU).1 rfl
  have hc₀ : ProperOn G P (fun _ => ⟨0, hΔ⟩) := by
    intro u hu v hv huv
    simp only [P, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl (G.ne_of_adj huv)
    · exact absurd huv hnadj
    · exact absurd huv.symm hnadj
    · exact absurd rfl (G.ne_of_adj huv)
  have hstep : ∀ v ∈ S, ∃ w ∈ insert r S, G.Adj v w ∧ distIn G U r w < distIn G U r v := by
    intro v hv
    obtain ⟨hvr, hvU⟩ := mem_erase.mp hv
    obtain ⟨w, hwU, hvw, hdw⟩ := exists_adj_distIn_lt hconn hrU hvU hvr
    refine ⟨w, ?_, hvw, hdw⟩
    rw [Finset.insert_erase hrU]
    exact hwU
  obtain ⟨c, hc_prop, hc_agree⟩ := greedy_extend G r (distIn G U r) S.card P S rfl
    hrP hrS hdisj (fun v hv => hdeg v (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv))))
    hstep (fun _ => ⟨0, hΔ⟩) hc₀
  have hSP : S ∪ P = C.erase r := by
    ext x
    simp only [S, U, P, mem_union, mem_erase, mem_insert, mem_singleton]
    by_cases hx1 : x = y₁
    · subst hx1; simp [hy₁, hry₁_ne.symm]
    · by_cases hx2 : x = y₂
      · subst hx2; simp [hy₂, hry₂_ne.symm]
      · simp [hx1, hx2]
  rw [hSP] at hc_prop
  have hcy₁ : c y₁ = ⟨0, hΔ⟩ := hc_agree y₁ (by simp [P])
  have hcy₂ : c y₂ = ⟨0, hΔ⟩ := hc_agree y₂ (by simp [P])
  have hy₁_mem : y₁ ∈ G.neighborFinset r ∩ C.erase r :=
    mem_inter.mpr ⟨(mem_neighborFinset G r y₁).mpr hry₁, mem_erase.mpr ⟨hry₁_ne.symm, hy₁⟩⟩
  have hy₂_mem : y₂ ∈ G.neighborFinset r ∩ C.erase r :=
    mem_inter.mpr ⟨(mem_neighborFinset G r y₂).mpr hry₂, mem_erase.mpr ⟨hry₂_ne.symm, hy₂⟩⟩
  have himg_eq : (G.neighborFinset r ∩ C.erase r).image c =
      ((G.neighborFinset r ∩ C.erase r).erase y₁).image c := by
    ext col
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hwy₁ : w = y₁
      · subst hwy₁
        exact ⟨y₂, ⟨hne.symm, hy₂_mem⟩, hcy₂.trans hcy₁.symm⟩
      · exact ⟨w, ⟨hwy₁, hw⟩, rfl⟩
    · rintro ⟨w, ⟨_, hw⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  have hused_lt : ((G.neighborFinset r ∩ C.erase r).image c).card <
      (Finset.univ : Finset (Fin Δ)).card := by
    rw [himg_eq, Finset.card_univ, Fintype.card_fin]
    have h1 : (((G.neighborFinset r ∩ C.erase r).erase y₁).image c).card ≤
        ((G.neighborFinset r ∩ C.erase r).erase y₁).card := Finset.card_image_le
    have h2 : ((G.neighborFinset r ∩ C.erase r).erase y₁).card =
        (G.neighborFinset r ∩ C.erase r).card - 1 := Finset.card_erase_of_mem hy₁_mem
    have h3 : (G.neighborFinset r ∩ C.erase r).card ≤ G.degree r := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card Finset.inter_subset_left
    have h4 : 1 ≤ (G.neighborFinset r ∩ C.erase r).card := Finset.card_pos.mpr ⟨y₁, hy₁_mem⟩
    have h5 : G.degree r ≤ Δ := hdeg r hr
    omega
  obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
  refine ⟨Function.update c r col, ?_⟩
  intro x hx y hy hxy
  by_cases hxr : x = r <;> by_cases hyr : y = r
  · subst hxr; subst hyr; exact absurd rfl (G.ne_of_adj hxy)
  · subst hxr
    simp only [Function.update_self, Function.update_of_ne hyr]
    intro heq
    apply hcol_not
    exact mem_image.mpr ⟨y, mem_inter.mpr ⟨(mem_neighborFinset G x y).mpr hxy,
      mem_erase.mpr ⟨hyr, hy⟩⟩, heq.symm⟩
  · subst hyr
    simp only [Function.update_self, Function.update_of_ne hxr]
    intro heq
    apply hcol_not
    exact mem_image.mpr ⟨x, mem_inter.mpr ⟨(mem_neighborFinset G y x).mpr hxy.symm,
      mem_erase.mpr ⟨hxr, hx⟩⟩, heq⟩
  · simp only [Function.update_of_ne hxr, Function.update_of_ne hyr]
    exact hc_prop x (mem_erase.mpr ⟨hxr, hx⟩) y (mem_erase.mpr ⟨hyr, hy⟩) hxy

-- Component-exit lemmas for a cut-vertex c in a connected subgraph U
section CompExit
variable [DecidableEq V]

private def IsCompOf (G : SimpleGraph V) (U : Finset V) (c : V) (B : Finset V) : Prop :=
  B.Nonempty ∧ B ⊆ U.erase c ∧ ∀ u ∈ B, ∀ v ∈ U.erase c, G.Adj u v → v ∈ B

private lemma adj_out_of_comp {G : SimpleGraph V} {U : Finset V} {c : V} {B : Finset V}
    (hB : IsCompOf G U c B) {u v : V} (hu : u ∈ B) (hvU : v ∈ U) (hvB : v ∉ B)
    (huv : G.Adj u v) : v = c := by
  by_contra hvc
  exact hvB (hB.2.2 u hu v (mem_erase.mpr ⟨hvc, hvU⟩) huv)

private lemma walk_avoid_comp {G : SimpleGraph V} {U : Finset V} {c : V} {B : Finset V}
    (hB : IsCompOf G U c B) (hcU : c ∈ U) :
    ∀ {u : V} (p : G.Walk u c), (∀ w ∈ p.support, w ∈ U) → u ∉ B →
      ReachIn G (U \ B) u c := by
  intro u p
  induction p with
  | nil =>
    intro _ huB
    exact reachIn_refl (mem_sdiff.mpr ⟨hcU, huB⟩)
  | @cons u v w huv q ih =>
    intro hp huB
    by_cases hvB : v ∈ B
    · have huU : u ∈ U := hp u (by simp)
      have huw : u = w := adj_out_of_comp hB hvB huU huB huv.symm
      subst huw
      exact reachIn_refl (mem_sdiff.mpr ⟨hcU, huB⟩)
    · have hq : ∀ z ∈ q.support, z ∈ U := fun z hz => hp z (by simp [hz])
      obtain ⟨q', hq'⟩ := ih hB hcU hq hvB
      exact ⟨.cons huv q', fun z hz => by
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact mem_sdiff.mpr ⟨hp z (by simp), huB⟩
        · exact hq' z hz'⟩

private lemma walk_inside_comp {G : SimpleGraph V} {U W : Finset V} {c : V} {B : Finset V}
    (hB : IsCompOf G U c B) (hWU : W ⊆ U) (hcW : c ∈ W) :
    ∀ {u : V} (p : G.Walk u c), (∀ w ∈ p.support, w ∈ W) → u ∈ B →
      ReachIn G (insert c B ∩ W) u c := by
  intro u p
  induction p with
  | nil =>
    intro _ huB
    exact absurd rfl (mem_erase.mp (hB.2.1 huB)).1
  | @cons u v w huv q ih =>
    intro hp huB
    have huW : u ∈ W := hp u (by simp)
    have hvW : v ∈ W := hp v (by simp)
    by_cases hvB : v ∈ B
    · obtain ⟨q', hq'⟩ := ih hB hcW (fun z hz => hp z (by simp [hz])) hvB
      exact ⟨.cons huv q', fun z hz => by
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact mem_inter.mpr ⟨mem_insert_of_mem huB, huW⟩
        · exact hq' z hz'⟩
    · have hvw : v = w := adj_out_of_comp hB huB (hWU hvW) hvB huv
      subst hvw
      exact reachIn_of_adj (mem_inter.mpr ⟨mem_insert_of_mem huB, huW⟩)
        (mem_inter.mpr ⟨mem_insert_self v B, hcW⟩) huv

private lemma walk_exit_comp_suffix {G : SimpleGraph V} {U W : Finset V} {c : V} {B : Finset V}
    (hB : IsCompOf G U c B) (hWU : W ⊆ U) :
    ∀ {u w : V} (p : G.Walk u w), (∀ z ∈ p.support, z ∈ W) → u ∈ B → w ∉ B →
      ∃ q : G.Walk c w, q.length < p.length ∧ ∀ z ∈ q.support, z ∈ W := by
  intro u w p
  induction p with
  | nil =>
    intro _ huB hwB
    exact absurd huB hwB
  | @cons u v w huv q ih =>
    intro hp huB hwB
    have hq : ∀ z ∈ q.support, z ∈ W := fun z hz => hp z (by simp [hz])
    by_cases hvB : v ∈ B
    · obtain ⟨q', hlen, hsupp⟩ := ih hq hvB hwB
      exact ⟨q', by simp; omega, hsupp⟩
    · have hvW : v ∈ W := hp v (by simp)
      have hvc : v = c := adj_out_of_comp hB huB (hWU hvW) hvB huv
      subst hvc
      exact ⟨q, by simp, hq⟩

private lemma walk_avoid_comp_in {G : SimpleGraph V} {U W : Finset V} {c : V} {B : Finset V}
    (hB : IsCompOf G U c B) (hWU : W ⊆ U) :
    ∀ (n : ℕ) {u w : V} (p : G.Walk u w), p.length ≤ n →
      (∀ z ∈ p.support, z ∈ W) → u ∉ B → w ∉ B →
      ReachIn G (W \ B) u w := by
  intro n
  induction n with
  | zero =>
    intro u w p hlen hp huB _
    cases p with
    | nil => exact reachIn_refl (mem_sdiff.mpr ⟨hp u (by simp), huB⟩)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro u w p hlen hp huB hwB
    cases p with
    | nil => exact reachIn_refl (mem_sdiff.mpr ⟨hp u (by simp), huB⟩)
    | @cons _ v _ huv q =>
      have hq : ∀ z ∈ q.support, z ∈ W := fun z hz => hp z (by simp [hz])
      have hqlen : q.length ≤ n := by simp at hlen; omega
      by_cases hvB : v ∈ B
      · have huW : u ∈ W := hp u (by simp)
        have huc : u = c := adj_out_of_comp hB hvB (hWU huW) huB huv.symm
        subst huc
        obtain ⟨q', hq'len, hq'supp⟩ := walk_exit_comp_suffix hB hWU q hq hvB hwB
        exact ih q' (by omega) hq'supp huB hwB
      · obtain ⟨q', hq'⟩ := ih q hqlen hq hvB hwB
        exact ⟨.cons huv q', fun z hz => by
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact mem_sdiff.mpr ⟨hp z (by simp), huB⟩
          · exact hq' z hz'⟩

private lemma comp_of_vertex (G : SimpleGraph V) (U : Finset V) (c b : V)
    (hb : b ∈ U.erase c) :
    IsCompOf G U c ((U.erase c).filter (ReachIn G (U.erase c) b)) := by
  refine ⟨⟨b, mem_filter.mpr ⟨hb, reachIn_refl hb⟩⟩, Finset.filter_subset _ _, ?_⟩
  intro u hu v hv huv
  obtain ⟨huU, hbu⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hv, reachIn_trans hbu (reachIn_of_adj huU hv huv)⟩

private lemma exists_edge_across_partition {G : SimpleGraph V} {U A : Finset V}
    (hconn : ConnIn G U) (hAU : A ⊆ U) (hAne : A.Nonempty) (hBne : (U \ A).Nonempty) :
    ∃ u ∈ A, ∃ v ∈ U \ A, G.Adj u v := by
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨p, hp⟩ := hconn a (hAU ha) b (mem_sdiff.mp hb).1
  have hwalk : ∀ {x y : V} (q : G.Walk x y), (∀ z ∈ q.support, z ∈ U) → x ∈ A → y ∉ A →
      ∃ u ∈ A, ∃ v ∈ U \ A, G.Adj u v := by
    intro x y q
    induction q with
    | nil => intro _ hx hy; exact absurd hx hy
    | @cons x z y hxz r ih =>
      intro hq hx hy
      by_cases hzA : z ∈ A
      · exact ih (fun w hw => hq w (by simp [hw])) hzA hy
      · exact ⟨x, hx, z, mem_sdiff.mpr ⟨hq z (by simp), hzA⟩, hxz⟩
  exact hwalk p hp ha (mem_sdiff.mp hb).2

end CompExit

section BrooksMain
variable [Fintype V] [DecidableEq V]

private lemma exists_cherry_of_2conn (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 3 ≤ Δ) (C : Finset V) (_hCne : C.Nonempty)
    (hCclosed : ∀ u ∈ C, ∀ v : V, G.Adj u v → v ∈ C)
    (hreg : ∀ v ∈ C, G.degree v = Δ)
    (h2conn : ∀ x ∈ C, ConnIn G (C.erase x))
    (hno_clique : ¬ G.IsClique (C : Set V)) :
    ∃ r ∈ C, ∃ y₁ ∈ C, ∃ y₂ ∈ C,
      y₁ ≠ y₂ ∧ ¬ G.Adj y₁ y₂ ∧ G.Adj r y₁ ∧ G.Adj r y₂ ∧
      ConnIn G ((C.erase y₁).erase y₂) := by
  have hex_nonadj : ∃ x ∈ C, ∃ z ∈ C, x ≠ z ∧ ¬ G.Adj x z := by
    by_contra h
    push Not at h
    apply hno_clique
    intro u hu v hv huv
    exact h u hu v hv huv
  obtain ⟨x, hxC, z, hzC, hxz_ne, hxz_nadj⟩ := hex_nonadj
  let H : Finset V := C.erase x
  have hHconn : ConnIn G H := h2conn x hxC
  by_cases hH2conn : ∀ y ∈ H, ConnIn G (H.erase y)
  · -- Subcase (i): H = C.erase x is 2-connected
    let A : Finset V := G.neighborFinset x
    have hAH : A ⊆ H := by
      intro u hu
      have hxu : G.Adj x u := (mem_neighborFinset G x u).mp hu
      exact mem_erase.mpr ⟨(G.ne_of_adj hxu).symm, hCclosed x hxC u hxu⟩
    have hAne : A.Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg x hxC]
      omega
    have hBne : (H \ A).Nonempty :=
      ⟨z, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxz_ne.symm, hzC⟩,
        fun hzA => hxz_nadj ((mem_neighborFinset G x z).mp hzA)⟩⟩
    obtain ⟨r, hrA, y₂, hy₂B, hry₂⟩ := exists_edge_across_partition hHconn hAH hAne hBne
    obtain ⟨hy₂H, hy₂notA⟩ := mem_sdiff.mp hy₂B
    have hxr : G.Adj x r := (mem_neighborFinset G x r).mp hrA
    have hrC : r ∈ C := hCclosed x hxC r hxr
    have hy₂C : y₂ ∈ C := mem_of_mem_erase hy₂H
    have hxy₂_ne : x ≠ y₂ := (mem_erase.mp hy₂H).1.symm
    have hxy₂_nadj : ¬ G.Adj x y₂ := fun h => hy₂notA ((mem_neighborFinset G x y₂).mpr h)
    exact ⟨r, hrC, x, hxC, y₂, hy₂C, hxy₂_ne, hxy₂_nadj, hxr.symm, hry₂, hH2conn y₂ hy₂H⟩
  · -- Subcase (ii): H = C.erase x has a cut-vertex
    push Not at hH2conn
    -- Existence of a pair (c, B) where B is a strict component of H.erase c
    let ValidPair (p : V × Finset V) : Prop :=
      p.1 ∈ H ∧ IsCompOf G H p.1 p.2 ∧ (H.erase p.1 \ p.2).Nonempty
    have hex_pair : ∃ p : V × Finset V, ValidPair p := by
      obtain ⟨c, hcH, hdisc⟩ := hH2conn
      simp only [ConnIn] at hdisc
      push Not at hdisc
      obtain ⟨u, hu, v, hv, huv⟩ := hdisc
      let B := (H.erase c).filter (ReachIn G (H.erase c) u)
      refine ⟨(c, B), hcH, comp_of_vertex G H c u hu, ?_⟩
      exact ⟨v, mem_sdiff.mpr ⟨hv, fun hvB => huv (mem_filter.mp hvB).2⟩⟩
    -- Pick a minimal pair (c₁, B₁)
    let allPairs : Finset (V × Finset V) :=
      (H.product H.powerset).filter (fun p => ValidPair p)
    have hall_ne : allPairs.Nonempty := by
      obtain ⟨⟨c, B⟩, hvp⟩ := hex_pair
      refine ⟨(c, B), mem_filter.mpr ⟨mem_product.mpr ⟨hvp.1, ?_⟩, hvp⟩⟩
      exact mem_powerset.mpr (hvp.2.1.2.1.trans (Finset.erase_subset c H))
    obtain ⟨⟨c₁, B₁⟩, hp₁_mem, hp₁_min⟩ :=
      Finset.exists_min_image allPairs (fun p => p.2.card) hall_ne
    have hvp₁ : ValidPair (c₁, B₁) := (mem_filter.mp hp₁_mem).2
    have hc₁H : c₁ ∈ H := hvp₁.1
    have hB₁ : IsCompOf G H c₁ B₁ := hvp₁.2.1
    -- Pick another component B' of H.erase c₁ disjoint from B₁
    obtain ⟨b', hb'⟩ := hvp₁.2.2
    obtain ⟨hb'Hc₁, hb'notB₁⟩ := mem_sdiff.mp hb'
    let B' : Finset V := (H.erase c₁).filter (ReachIn G (H.erase c₁) b')
    have hB' : IsCompOf G H c₁ B' := comp_of_vertex G H c₁ b' hb'Hc₁
    have hB₁B'_disj : Disjoint B₁ B' := by
      rw [Finset.disjoint_left]
      intro w hwB₁ hwB'
      have hwb' : ReachIn G (H.erase c₁) w b' := reachIn_symm (mem_filter.mp hwB').2
      obtain ⟨p, hp⟩ := hwb'
      have hmem : ∀ {a b : V} (q : G.Walk a b), (∀ z ∈ q.support, z ∈ H.erase c₁) →
          a ∈ B₁ → b ∈ B₁ := by
        intro a b q
        induction q with
        | nil => intro _ ha; exact ha
        | @cons a d b had r ih =>
          intro hq ha
          exact ih (fun z hz => hq z (by simp [hz]))
            (hB₁.2.2 a ha d (hq d (by simp)) had)
      exact hb'notB₁ (hmem p hp hwB₁)
    -- Pick a minimal pair (c₂, B₂) with B₂ ⊆ B'
    let subPairs : Finset (V × Finset V) := allPairs.filter (fun p => p.2 ⊆ B')
    have hsub_ne : subPairs.Nonempty := by
      refine ⟨(c₁, B'), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hc₁H, ?_⟩, ?_⟩,
        Finset.Subset.refl B'⟩⟩
      · exact mem_powerset.mpr (hB'.2.1.trans (Finset.erase_subset c₁ H))
      · refine ⟨hc₁H, hB', ?_⟩
        obtain ⟨b₁, hb₁⟩ := hB₁.1
        exact ⟨b₁, mem_sdiff.mpr ⟨hB₁.2.1 hb₁, Finset.disjoint_left.mp hB₁B'_disj hb₁⟩⟩
    obtain ⟨⟨c₂, B₂⟩, hp₂_mem, hp₂_min⟩ :=
      Finset.exists_min_image subPairs (fun p => p.2.card) hsub_ne
    have hvp₂ : ValidPair (c₂, B₂) := (mem_filter.mp (mem_filter.mp hp₂_mem).1).2
    have hB₂_sub : B₂ ⊆ B' := (mem_filter.mp hp₂_mem).2
    have hc₂H : c₂ ∈ H := hvp₂.1
    have hB₂ : IsCompOf G H c₂ B₂ := hvp₂.2.1
    -- Helper: any minimal component B contains no cut-vertex of H
    have hno_cut : ∀ (c : V) (B : Finset V), c ∈ H → IsCompOf G H c B →
        (∀ p : V × Finset V, ValidPair p → p.2 ⊆ B → B.card ≤ p.2.card) →
        ∀ y ∈ B, ConnIn G (H.erase y) := by
      intro c B hcH hB hmin y hyB
      by_contra hdisc
      simp only [ConnIn] at hdisc
      push Not at hdisc
      obtain ⟨u, hu, v, hv, huv⟩ := hdisc
      -- H \ B is connected inside H.erase y (since y ∈ B)
      have hHB_conn : ∀ a ∈ H \ B, ∀ b ∈ H \ B, ReachIn G (H.erase y) a b := by
        intro a ha b hb
        have hsub : H \ B ⊆ H.erase y := by
          intro z hz
          obtain ⟨hzH, hznotB⟩ := mem_sdiff.mp hz
          exact mem_erase.mpr ⟨fun heq => hznotB (heq ▸ hyB), hzH⟩
        obtain ⟨pa, hpa⟩ := hHconn a (mem_sdiff.mp ha).1 c hcH
        obtain ⟨pb, hpb⟩ := hHconn b (mem_sdiff.mp hb).1 c hcH
        have h1 : ReachIn G (H \ B) a c := walk_avoid_comp hB hcH pa hpa (mem_sdiff.mp ha).2
        have h2 : ReachIn G (H \ B) b c := walk_avoid_comp hB hcH pb hpb (mem_sdiff.mp hb).2
        exact reachIn_mono hsub (reachIn_trans h1 (reachIn_symm h2))
      have hcHB : c ∈ H \ B := mem_sdiff.mpr ⟨hcH, fun hcB => (mem_erase.mp (hB.2.1 hcB)).1 rfl⟩
      -- At least one of u, v cannot reach c in H.erase y
      have hbad : ∃ w ∈ H.erase y, ¬ ReachIn G (H.erase y) w c := by
        by_cases huc : ReachIn G (H.erase y) u c
        · refine ⟨v, hv, fun hvc => huv (reachIn_trans huc (reachIn_symm hvc))⟩
        · exact ⟨u, hu, huc⟩
      obtain ⟨w, hwHy, hwc⟩ := hbad
      let D : Finset V := (H.erase y).filter (ReachIn G (H.erase y) w)
      have hD : IsCompOf G H y D := comp_of_vertex G H y w hwHy
      have hD_sub_B : D ⊆ B := by
        intro z hzD
        by_contra hznotB
        have hzHB : z ∈ H \ B := mem_sdiff.mpr ⟨mem_of_mem_erase (hD.2.1 hzD), hznotB⟩
        exact hwc (reachIn_trans (mem_filter.mp hzD).2 (hHB_conn z hzHB c hcHB))
      have hyH : y ∈ H := mem_of_mem_erase (hB.2.1 hyB)
      have hy_not_D : y ∉ D := fun hyD => (mem_erase.mp (hD.2.1 hyD)).1 rfl
      have hD_lt : D.card < B.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD_sub_B, fun heq => hy_not_D (heq ▸ hyB)⟩)
      have hcHy : c ∈ H.erase y := mem_erase.mpr ⟨(mem_erase.mp (hB.2.1 hyB)).1.symm, hcH⟩
      have hvpD : ValidPair (y, D) := ⟨hyH, hD, ⟨c, mem_sdiff.mpr ⟨hcHy, fun hcD =>
        (mem_erase.mp (hB.2.1 (hD_sub_B hcD))).1 rfl⟩⟩⟩
      have hle := hmin (y, D) hvpD hD_sub_B
      dsimp only at hle
      omega
    have hB₁_nocut : ∀ y ∈ B₁, ConnIn G (H.erase y) := by
      refine hno_cut c₁ B₁ hc₁H hB₁ (fun p hvp _ => ?_)
      have hpmem : p ∈ allPairs := mem_filter.mpr ⟨mem_product.mpr ⟨hvp.1,
        mem_powerset.mpr (hvp.2.1.2.1.trans (Finset.erase_subset p.1 H))⟩, hvp⟩
      exact hp₁_min p hpmem
    have hB₂_nocut : ∀ y ∈ B₂, ConnIn G (H.erase y) := by
      refine hno_cut c₂ B₂ hc₂H hB₂ (fun p hvp hpsub => ?_)
      have hpmem : p ∈ subPairs := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hvp.1,
        mem_powerset.mpr (hvp.2.1.2.1.trans (Finset.erase_subset p.1 H))⟩, hvp⟩,
        hpsub.trans hB₂_sub⟩
      exact hp₂_min p hpmem
    -- x has a neighbor y₁ ∈ B₁ and a neighbor y₂ ∈ B₂ (since C is 2-connected)
    have hx_adj_comp : ∀ (c : V) (B : Finset V), c ∈ H → IsCompOf G H c B →
        ∃ y ∈ B, G.Adj x y := by
      intro c B hcH hB
      have hcC : c ∈ C := mem_of_mem_erase hcH
      have hCc : ConnIn G (C.erase c) := h2conn c hcC
      have hB_sub_Cc : B ⊆ C.erase c := fun w hw =>
        mem_erase.mpr ⟨(mem_erase.mp (hB.2.1 hw)).1, mem_of_mem_erase (mem_of_mem_erase (hB.2.1 hw))⟩
      have hxCc : x ∈ C.erase c := mem_erase.mpr ⟨(mem_erase.mp hcH).1.symm, hxC⟩
      have hx_not_B : x ∉ B := fun hxB => (mem_erase.mp (mem_of_mem_erase (hB.2.1 hxB))).1 rfl
      obtain ⟨y, hyB, w, hwDiff, hyw⟩ := exists_edge_across_partition hCc hB_sub_Cc hB.1
        ⟨x, mem_sdiff.mpr ⟨hxCc, hx_not_B⟩⟩
      obtain ⟨hwCc, hwnotB⟩ := mem_sdiff.mp hwDiff
      have hwx : w = x := by
        by_contra hne
        have hwHc : w ∈ H.erase c :=
          mem_erase.mpr ⟨(mem_erase.mp hwCc).1, mem_erase.mpr ⟨hne, mem_of_mem_erase hwCc⟩⟩
        exact hwnotB (hB.2.2 y hyB w hwHc hyw)
      subst hwx
      exact ⟨y, hyB, hyw.symm⟩
    obtain ⟨y₁, hy₁B₁, hxy₁⟩ := hx_adj_comp c₁ B₁ hc₁H hB₁
    obtain ⟨y₂, hy₂B₂, hxy₂⟩ := hx_adj_comp c₂ B₂ hc₂H hB₂
    have hy₂B' : y₂ ∈ B' := hB₂_sub hy₂B₂
    have hy₁_ne_y₂ : y₁ ≠ y₂ := fun heq => Finset.disjoint_left.mp hB₁B'_disj hy₁B₁ (heq ▸ hy₂B')
    have hy₁y₂_nadj : ¬ G.Adj y₁ y₂ := by
      intro hadj
      have hy₂Hc₁ : y₂ ∈ H.erase c₁ := hB'.2.1 hy₂B'
      have hy₂B₁ : y₂ ∈ B₁ := hB₁.2.2 y₁ hy₁B₁ y₂ hy₂Hc₁ hadj
      exact Finset.disjoint_left.mp hB₁B'_disj hy₂B₁ hy₂B'
    -- c₂ ∉ B₁ (because c₂ has a neighbor in B₂ ⊆ B', and B₁ has no edges to B')
    have hc₂_not_B₁ : c₂ ∉ B₁ := by
      intro hc₂B₁
      have hB₂_sub_H : B₂ ⊆ H := hB₂.2.1.trans (Finset.erase_subset c₂ H)
      have hc₂_not_B₂ : c₂ ∉ B₂ := fun h => (mem_erase.mp (hB₂.2.1 h)).1 rfl
      obtain ⟨u, huB₂, v, hvDiff, huv⟩ := exists_edge_across_partition hHconn hB₂_sub_H hB₂.1
        ⟨c₂, mem_sdiff.mpr ⟨hc₂H, hc₂_not_B₂⟩⟩
      obtain ⟨hvH, hvnotB₂⟩ := mem_sdiff.mp hvDiff
      have hvc₂ : v = c₂ := adj_out_of_comp hB₂ huB₂ hvH hvnotB₂ huv
      rw [hvc₂] at huv
      have huHc₁ : u ∈ H.erase c₁ := hB'.2.1 (hB₂_sub huB₂)
      have huB₁ : u ∈ B₁ := hB₁.2.2 c₂ hc₂B₁ u huHc₁ huv.symm
      exact Finset.disjoint_left.mp hB₁B'_disj huB₁ (hB₂_sub huB₂)
    have hc₁_not_B₂ : c₁ ∉ B₂ := fun h => (mem_erase.mp (hB'.2.1 (hB₂_sub h))).1 rfl
    have hc₁_not_B₁ : c₁ ∉ B₁ := fun h => (mem_erase.mp (hB₁.2.1 h)).1 rfl
    have hc₂_not_B₂ : c₂ ∉ B₂ := fun h => (mem_erase.mp (hB₂.2.1 h)).1 rfl
    have hy₁_not_B₂ : y₁ ∉ B₂ := fun h => Finset.disjoint_left.mp hB₁B'_disj hy₁B₁ (hB₂_sub h)
    have hy₂_not_B₁ : y₂ ∉ B₁ := fun h => Finset.disjoint_left.mp hB₁B'_disj h hy₂B'
    -- Show H \ {y₁, y₂} is connected by showing every vertex reaches c₂ inside H \ {y₁, y₂}
    let H' : Finset V := (H.erase y₁).erase y₂
    have hH'_sub_H : H' ⊆ H := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hbase_sub : (H \ B₂) \ B₁ ⊆ H' := by
      intro w hw
      obtain ⟨hw1, hw_not_B₁⟩ := mem_sdiff.mp hw
      obtain ⟨hwH, hw_not_B₂⟩ := mem_sdiff.mp hw1
      exact mem_erase.mpr ⟨fun heq => hw_not_B₂ (heq ▸ hy₂B₂),
        mem_erase.mpr ⟨fun heq => hw_not_B₁ (heq ▸ hy₁B₁), hwH⟩⟩
    have hreach_base : ∀ w ∈ H, w ∉ B₁ → w ∉ B₂ → ReachIn G H' w c₂ := by
      intro w hwH hw1 hw2
      obtain ⟨p, hp⟩ := hHconn w hwH c₂ hc₂H
      obtain ⟨q, hq⟩ := walk_avoid_comp hB₂ hc₂H p hp hw2
      have hq' := walk_avoid_comp_in hB₁ Finset.sdiff_subset q.length q le_rfl hq hw1 hc₂_not_B₁
      exact reachIn_mono hbase_sub hq'
    have hc₁_to_c₂ : ReachIn G H' c₁ c₂ := hreach_base c₁ hc₁H hc₁_not_B₁ hc₁_not_B₂
    have hreach_all_H' : ∀ w ∈ H', ReachIn G H' w c₂ := by
      intro w hwH'
      have hwH : w ∈ H := hH'_sub_H hwH'
      have hwy₂ : w ≠ y₂ := (mem_erase.mp hwH').1
      have hwy₁ : w ≠ y₁ := (mem_erase.mp (mem_of_mem_erase hwH')).1
      by_cases hwB₁ : w ∈ B₁
      · have hconn1 : ConnIn G (H.erase y₁) := hB₁_nocut y₁ hy₁B₁
        have hc₁Hy₁ : c₁ ∈ H.erase y₁ := mem_erase.mpr ⟨fun h => hc₁_not_B₁ (h ▸ hy₁B₁), hc₁H⟩
        obtain ⟨p, hp⟩ := hconn1 w (mem_erase.mpr ⟨hwy₁, hwH⟩) c₁ hc₁Hy₁
        have hw_c₁ : ReachIn G (insert c₁ B₁ ∩ H.erase y₁) w c₁ :=
          walk_inside_comp hB₁ (Finset.erase_subset y₁ H) hc₁Hy₁ p hp hwB₁
        have hsub1 : insert c₁ B₁ ∩ H.erase y₁ ⊆ H' := by
          intro z hz
          obtain ⟨hz1, hzHy₁⟩ := mem_inter.mp hz
          refine mem_erase.mpr ⟨?_, hzHy₁⟩
          rintro rfl
          rcases mem_insert.mp hz1 with heq | hzB₁
          · exact hc₁_not_B₂ (heq ▸ hy₂B₂)
          · exact hy₂_not_B₁ hzB₁
        exact reachIn_trans (reachIn_mono hsub1 hw_c₁) hc₁_to_c₂
      · by_cases hwB₂ : w ∈ B₂
        · have hconn2 : ConnIn G (H.erase y₂) := hB₂_nocut y₂ hy₂B₂
          have hc₂Hy₂ : c₂ ∈ H.erase y₂ := mem_erase.mpr ⟨fun h => hc₂_not_B₂ (h ▸ hy₂B₂), hc₂H⟩
          obtain ⟨p, hp⟩ := hconn2 w (mem_erase.mpr ⟨hwy₂, hwH⟩) c₂ hc₂Hy₂
          have hw_c₂ : ReachIn G (insert c₂ B₂ ∩ H.erase y₂) w c₂ :=
            walk_inside_comp hB₂ (Finset.erase_subset y₂ H) hc₂Hy₂ p hp hwB₂
          have hsub2 : insert c₂ B₂ ∩ H.erase y₂ ⊆ H' := by
            intro z hz
            obtain ⟨hz2, hzHy₂⟩ := mem_inter.mp hz
            have hzy₁ : z ≠ y₁ := by
              rintro rfl
              rcases mem_insert.mp hz2 with heq | hzB₂
              · exact hc₂_not_B₁ (heq ▸ hy₁B₁)
              · exact hy₁_not_B₂ hzB₂
            exact mem_erase.mpr ⟨(mem_erase.mp hzHy₂).1,
              mem_erase.mpr ⟨hzy₁, mem_of_mem_erase hzHy₂⟩⟩
          exact reachIn_mono hsub2 hw_c₂
        · exact hreach_base w hwH hwB₁ hwB₂
    -- x has a neighbor w₀ ∈ H' because G.degree x = Δ ≥ 3
    have hx_third_nbr : ∃ w₀ ∈ H', G.Adj x w₀ := by
      have hcard_lt : ({y₁, y₂} : Finset V).card < (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree, hreg x hxC]
        have hle : ({y₁, y₂} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨w₀, hw₀N, hw₀not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hxw₀ : G.Adj x w₀ := (mem_neighborFinset G x w₀).mp hw₀N
      simp only [mem_insert, mem_singleton, not_or] at hw₀not
      refine ⟨w₀, mem_erase.mpr ⟨hw₀not.2, mem_erase.mpr ⟨hw₀not.1,
        mem_erase.mpr ⟨(G.ne_of_adj hxw₀).symm, hCclosed x hxC w₀ hxw₀⟩⟩⟩, hxw₀⟩
    obtain ⟨w₀, hw₀H', hxw₀⟩ := hx_third_nbr
    let C' : Finset V := (C.erase y₁).erase y₂
    have hH'_sub_C' : H' ⊆ C' := by
      intro w hw
      exact mem_erase.mpr ⟨(mem_erase.mp hw).1,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hw)).1,
          mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hw))⟩⟩
    have hxC' : x ∈ C' :=
      mem_erase.mpr ⟨(G.ne_of_adj hxy₂), mem_erase.mpr ⟨(G.ne_of_adj hxy₁), hxC⟩⟩
    have hreach_C' : ∀ u ∈ C', ReachIn G C' u c₂ := by
      intro u huC'
      by_cases hux : u = x
      · subst hux
        exact reachIn_trans (reachIn_of_adj hxC' (hH'_sub_C' hw₀H') hxw₀)
          (reachIn_mono hH'_sub_C' (hreach_all_H' w₀ hw₀H'))
      · have huH' : u ∈ H' := mem_erase.mpr ⟨(mem_erase.mp huC').1,
          mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase huC')).1,
            mem_erase.mpr ⟨hux, mem_of_mem_erase (mem_of_mem_erase huC')⟩⟩⟩
        exact reachIn_mono hH'_sub_C' (hreach_all_H' u huH')
    have hC'_conn : ConnIn G C' := fun u hu v hv =>
      reachIn_trans (hreach_C' u hu) (reachIn_symm (hreach_C' v hv))
    have hy₁C : y₁ ∈ C := mem_of_mem_erase (mem_of_mem_erase (hB₁.2.1 hy₁B₁))
    have hy₂C : y₂ ∈ C := mem_of_mem_erase (mem_of_mem_erase (hB₂.2.1 hy₂B₂))
    exact ⟨x, hxC, y₁, hy₁C, y₂, hy₂C, hy₁_ne_y₂, hy₁y₂_nadj, hxy₁, hxy₂, hC'_conn⟩

private lemma color_component (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 3 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hω : G.cliqueNum ≤ Δ)
    (C : Finset V) (hCne : C.Nonempty) (hCconn : ConnIn G C)
    (hCclosed : ∀ u ∈ C, ∀ v : V, G.Adj u v → v ∈ C) :
    ∃ c : V → Fin Δ, ProperOn G C c := by
  by_cases hlow : ∃ r ∈ C, G.degree r < Δ
  · obtain ⟨r, hrC, hrdeg⟩ := hlow
    have hlt : (G.neighborFinset r ∩ C).card < Δ := by
      have hle : (G.neighborFinset r ∩ C).card ≤ G.degree r := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card Finset.inter_subset_left
      omega
    exact color_of_low_degree_root G C r hrC hCconn (fun v _ _ => hdeg v) hlt
  · push Not at hlow
    have hreg : ∀ v ∈ C, G.degree v = Δ := fun v hv => le_antisymm (hdeg v) (hlow v hv)
    by_cases h2conn : ∀ x ∈ C, ConnIn G (C.erase x)
    · have hno_clique : ¬ G.IsClique (C : Set V) := by
        intro hclq
        obtain ⟨v₀, hv₀⟩ := hCne
        have hsub : G.neighborFinset v₀ ⊆ C.erase v₀ := by
          intro w hw
          have hv₀w : G.Adj v₀ w := (mem_neighborFinset G v₀ w).mp hw
          exact mem_erase.mpr ⟨(G.ne_of_adj hv₀w).symm, hCclosed v₀ hv₀ w hv₀w⟩
        have hcard : Δ + 1 ≤ C.card := by
          have h1 : Δ ≤ (C.erase v₀).card := by
            rw [← hreg v₀ hv₀, ← G.card_neighborFinset_eq_degree]
            exact Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv₀] at h1
          have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
          omega
        have hle : C.card ≤ G.cliqueNum := hclq.card_le_cliqueNum
        omega
      obtain ⟨r, hr, y₁, hy₁, y₂, hy₂, hne, hnadj, hry₁, hry₂, hconn'⟩ :=
        exists_cherry_of_2conn G hΔ C hCne hCclosed hreg h2conn hno_clique
      exact color_of_cherry G (by omega) C r y₁ y₂ hr hy₁ hy₂ hne hnadj hry₁ hry₂
        (fun v _ => hdeg v) hconn'
    · -- C has a cut-vertex x: color each block B ∪ {x} rooted at x and align color(x) = 0
      push Not at h2conn
      obtain ⟨x, hxC, hdisc⟩ := h2conn
      simp only [ConnIn] at hdisc
      push Not at hdisc
      obtain ⟨u₀, hu₀, v₀, hv₀, hu₀v₀⟩ := hdisc
      have hblock_color : ∀ b ∈ C.erase x,
          ∃ c : V → Fin Δ,
            ProperOn G (insert x ((C.erase x).filter (ReachIn G (C.erase x) b))) c ∧
            c x = ⟨0, by omega⟩ := by
        intro b hb
        let B : Finset V := (C.erase x).filter (ReachIn G (C.erase x) b)
        have hB : IsCompOf G C x B := comp_of_vertex G C x b hb
        have hBx_conn : ConnIn G (insert x B) := by
          -- Every vertex of B is reachable from b in B, and B has a neighbor of x
          have hBsub : B ⊆ C := hB.2.1.trans (Finset.erase_subset x C)
          have hx_not_B : x ∉ B := fun h => (mem_erase.mp (hB.2.1 h)).1 rfl
          obtain ⟨y, hyB, w, hwDiff, hyw⟩ := exists_edge_across_partition hCconn hBsub hB.1
            ⟨x, mem_sdiff.mpr ⟨hxC, hx_not_B⟩⟩
          obtain ⟨hwC, hwnotB⟩ := mem_sdiff.mp hwDiff
          have hwx : w = x := adj_out_of_comp hB hyB hwC hwnotB hyw
          rw [hwx] at hyw
          have hB_reach : ∀ z ∈ B, ReachIn G (insert x B) z b := by
            intro z hzB
            obtain ⟨p, hp⟩ := reachIn_symm (mem_filter.mp hzB).2
            refine ⟨p, fun t ht => mem_insert_of_mem (mem_filter.mpr ⟨hp t ht, ?_⟩)⟩
            have hprefix : ∀ {a d : V} (q : G.Walk a d), (∀ s ∈ q.support, s ∈ C.erase x) →
                ReachIn G (C.erase x) b a → ∀ s ∈ q.support, ReachIn G (C.erase x) b s := by
              intro a d q
              induction q with
              | nil =>
                intro _ hba s hs
                simp only [Walk.support_nil, List.mem_singleton] at hs
                exact hs ▸ hba
              | @cons a e d hae r ih =>
                intro hq hba s hs
                simp only [Walk.support_cons, List.mem_cons] at hs
                rcases hs with rfl | hs'
                · exact hba
                · exact ih (fun s' hs' => hq s' (by simp [hs']))
                    (reachIn_trans hba (reachIn_of_adj (hq a (by simp)) (hq e (by simp)) hae)) s hs'
            exact hprefix p hp (mem_filter.mp hzB).2 t ht
          have hxb : ReachIn G (insert x B) x b :=
            reachIn_trans (reachIn_of_adj (mem_insert_self x B) (mem_insert_of_mem hyB) hyw.symm)
              (hB_reach y hyB)
          intro s hs t ht
          have hs_b : ReachIn G (insert x B) s b := by
            rcases mem_insert.mp hs with rfl | hsB
            · exact hxb
            · exact hB_reach s hsB
          have ht_b : ReachIn G (insert x B) t b := by
            rcases mem_insert.mp ht with rfl | htB
            · exact hxb
            · exact hB_reach t htB
          exact reachIn_trans hs_b (reachIn_symm ht_b)
        -- x has a neighbor OUTSIDE insert x B (in another component of C.erase x)
        have hother_ne : (C.erase x \ B).Nonempty := by
          by_cases huB : u₀ ∈ B
          · refine ⟨v₀, mem_sdiff.mpr ⟨hv₀, fun hvB => ?_⟩⟩
            exact hu₀v₀ (reachIn_trans (reachIn_symm (mem_filter.mp huB).2) (mem_filter.mp hvB).2)
          · exact ⟨u₀, mem_sdiff.mpr ⟨hu₀, huB⟩⟩
        obtain ⟨b₂, hb₂⟩ := hother_ne
        obtain ⟨hb₂Cx, hb₂notB⟩ := mem_sdiff.mp hb₂
        let B₂ : Finset V := (C.erase x).filter (ReachIn G (C.erase x) b₂)
        have hB₂ : IsCompOf G C x B₂ := comp_of_vertex G C x b₂ hb₂Cx
        have hB₂_disj : Disjoint B B₂ := by
          rw [Finset.disjoint_left]
          intro z hzB hzB₂
          exact hb₂notB (mem_filter.mpr ⟨hb₂Cx,
            reachIn_trans (mem_filter.mp hzB).2 (reachIn_symm (mem_filter.mp hzB₂).2)⟩)
        have hx_not_B₂ : x ∉ B₂ := fun h => (mem_erase.mp (hB₂.2.1 h)).1 rfl
        obtain ⟨y₂, hy₂B₂, w₂, hw₂Diff, hy₂w₂⟩ := exists_edge_across_partition hCconn
          (hB₂.2.1.trans (Finset.erase_subset x C)) hB₂.1 ⟨x, mem_sdiff.mpr ⟨hxC, hx_not_B₂⟩⟩
        obtain ⟨hw₂C, hw₂notB₂⟩ := mem_sdiff.mp hw₂Diff
        have hw₂x : w₂ = x := adj_out_of_comp hB₂ hy₂B₂ hw₂C hw₂notB₂ hy₂w₂
        rw [hw₂x] at hy₂w₂
        have hy₂_not_Bx : y₂ ∉ insert x B := by
          rw [mem_insert]
          rintro (rfl | hy₂B)
          · exact hx_not_B₂ hy₂B₂
          · exact Finset.disjoint_left.mp hB₂_disj hy₂B hy₂B₂
        have hrdeg : (G.neighborFinset x ∩ insert x B).card < Δ := by
          have hsub : G.neighborFinset x ∩ insert x B ⊆ (G.neighborFinset x).erase y₂ := by
            intro z hz
            obtain ⟨hzN, hzBx⟩ := mem_inter.mp hz
            exact mem_erase.mpr ⟨fun heq => hy₂_not_Bx (heq ▸ hzBx), hzN⟩
          have hy₂N : y₂ ∈ G.neighborFinset x := (mem_neighborFinset G x y₂).mpr hy₂w₂.symm
          have h1 : (G.neighborFinset x ∩ insert x B).card ≤ ((G.neighborFinset x).erase y₂).card :=
            Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hy₂N, G.card_neighborFinset_eq_degree, hreg x hxC] at h1
          omega
        obtain ⟨c, hc⟩ := color_of_low_degree_root G (insert x B) x (mem_insert_self x B)
          hBx_conn (fun v _ _ => hdeg v) hrdeg
        let σ : Equiv.Perm (Fin Δ) := Equiv.swap (c x) ⟨0, by omega⟩
        refine ⟨fun v => σ (c v), ?_, ?_⟩
        · intro u hu v hv huv heq
          exact hc u hu v hv huv (σ.injective heq)
        · simp [σ]
      -- Glue all aligned block colorings by canonical component Finset
      let compOf (v : V) : Finset V := (C.erase x).filter (ReachIn G (C.erase x) v)
      have hcomp_color : ∀ S : Finset V, (∃ b ∈ C.erase x, compOf b = S) →
          ∃ c : V → Fin Δ, ProperOn G (insert x S) c ∧ c x = ⟨0, by omega⟩ := by
        rintro S ⟨b, hb, rfl⟩
        exact hblock_color b hb
      choose fCol hfProp hfZero using hcomp_color
      let c : V → Fin Δ := fun v =>
        if hv : v ∈ C.erase x then
          fCol (compOf v) ⟨v, hv, rfl⟩ v
        else ⟨0, by omega⟩
      refine ⟨c, ?_⟩
      intro u hu v hv huv
      by_cases hux : u = x
      · subst hux
        have hvx : v ≠ u := (G.ne_of_adj huv).symm
        have hvCx : v ∈ C.erase u := mem_erase.mpr ⟨hvx, hv⟩
        have huNot : u ∉ C.erase u := Finset.notMem_erase u C
        simp only [c, dif_neg huNot, dif_pos hvCx]
        rw [← hfZero (compOf v) ⟨v, hvCx, rfl⟩]
        exact hfProp (compOf v) ⟨v, hvCx, rfl⟩ u (mem_insert_self _ _) v
          (mem_insert_of_mem (mem_filter.mpr ⟨hvCx, reachIn_refl hvCx⟩)) huv
      · by_cases hvx : v = x
        · subst hvx
          have huCx : u ∈ C.erase v := mem_erase.mpr ⟨hux, hu⟩
          have hvNot : v ∉ C.erase v := Finset.notMem_erase v C
          simp only [c, dif_pos huCx, dif_neg hvNot]
          rw [← hfZero (compOf u) ⟨u, huCx, rfl⟩]
          exact hfProp (compOf u) ⟨u, huCx, rfl⟩ u
            (mem_insert_of_mem (mem_filter.mpr ⟨huCx, reachIn_refl huCx⟩)) v
            (mem_insert_self _ _) huv
        · have huCx : u ∈ C.erase x := mem_erase.mpr ⟨hux, hu⟩
          have hvCx : v ∈ C.erase x := mem_erase.mpr ⟨hvx, hv⟩
          have hsame : compOf u = compOf v := by
            ext z
            simp only [compOf, mem_filter]
            refine and_congr_right fun hz => ⟨fun h => ?_, fun h => ?_⟩
            · exact reachIn_trans (reachIn_of_adj hvCx huCx huv.symm) h
            · exact reachIn_trans (reachIn_of_adj huCx hvCx huv) h
          simp only [c, dif_pos huCx, dif_pos hvCx]
          have harg : fCol (compOf v) ⟨v, hvCx, rfl⟩ v = fCol (compOf u) ⟨u, huCx, rfl⟩ v := by
            congr 1
            exact hsame.symm
          rw [harg]
          exact hfProp (compOf u) ⟨u, huCx, rfl⟩ u
            (mem_insert_of_mem (mem_filter.mpr ⟨huCx, reachIn_refl huCx⟩)) v
            (mem_insert_of_mem (mem_filter.mpr ⟨hvCx, reachIn_of_adj huCx hvCx huv⟩)) huv

private lemma brooks_colorable (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : 3 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hω : G.cliqueNum ≤ Δ) :
    G.Colorable Δ := by
  let comp (v : V) : Finset V := Finset.univ.filter (G.Reachable v)
  have hcomp_col : ∀ S : Finset V, (∃ v : V, comp v = S) →
      ∃ c : V → Fin Δ, ProperOn G S c := by
    rintro S ⟨v, rfl⟩
    have hne : (comp v).Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ v, Reachable.refl v⟩⟩
    have hclosed : ∀ u ∈ comp v, ∀ w : V, G.Adj u w → w ∈ comp v := by
      intro u hu w huw
      exact mem_filter.mpr ⟨mem_univ w, (mem_filter.mp hu).2.trans huw.reachable⟩
    have hconn : ConnIn G (comp v) := by
      intro a ha b hb
      obtain ⟨p⟩ := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
      refine ⟨p, fun z hz => ?_⟩
      have hwalk_mem : ∀ {x y : V} (q : G.Walk x y), x ∈ comp v → ∀ z ∈ q.support, z ∈ comp v := by
        intro x y q
        induction q with
        | nil =>
          intro hx z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact hz ▸ hx
        | @cons x d y hxd r ih =>
          intro hx z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hx
          · exact ih (hclosed x hx d hxd) z hz'
      exact hwalk_mem p ha z hz
    exact color_component G hΔ hdeg hω (comp v) hne hconn hclosed
  choose fCol hfProp using hcomp_col
  refine ⟨Coloring.mk (fun v => fCol (comp v) ⟨v, rfl⟩ v) ?_⟩
  intro u v huv
  have hsame : comp u = comp v := by
    ext w
    simp only [comp, mem_filter, mem_univ, true_and]
    exact ⟨fun h => huv.symm.reachable.trans h, fun h => huv.reachable.trans h⟩
  have harg : fCol (comp v) ⟨v, rfl⟩ v = fCol (comp u) ⟨u, rfl⟩ v := by
    congr 1
    exact hsame.symm
  rw [harg]
  exact hfProp (comp u) ⟨u, rfl⟩ u (mem_filter.mpr ⟨mem_univ u, Reachable.refl u⟩)
    v (mem_filter.mpr ⟨mem_univ v, huv.reachable⟩) huv

end BrooksMain

end OMA.P_opg_the_borodin_kostochka_conjecture_R1_H1

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R1.H1 := by
  classical
  intro V _ G _ hΔ hω _
  exact (OMA.P_opg_the_borodin_kostochka_conjecture_R1_H1.brooks_colorable G
    (by omega) (fun v => G.degree_le_maxDegree v) hω.le).chromaticNumber_le
