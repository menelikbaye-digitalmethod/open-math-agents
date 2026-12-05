import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2
import Mathlib

/-!
Gallai's Three-Longest-Paths Problem in the Gutiérrez–Valqui Regime (`OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2.H1`):
pairwise intersection of longest paths, complete `≤ 1`-overlap common-vertex proof, and `2`-overlap vs `{3, 4, 5}`-overlap split.

-- Credit: @LAPRAI

Proves `OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2.H1`
unconditionally whenever any pair among the three longest paths `(p, q, r)` shares at most `1` vertex:
1. any two longest paths in a finite connected graph intersect (`Set.ncard = 0` impossible), and
2. if two longest paths meet in a single vertex `v₀`, `v₀` bisects both paths and must also lie on `r`
   (otherwise a minimal `r`-bridge between `p \ {v₀}` and `q \ {v₀}` yields two simple paths of total
   length `2 * L + 2 * ℓ ≥ 2 * L + 2`),
and splits remaining `2 ≤ min_overlap ≤ 5` instances into minimum pairwise overlap `2` (`H1`) and
minimum pairwise overlap in `{3, 4, 5}` (`H2`).
-/

namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2_H1_R1

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

private lemma mem_append_or {V : Type} {G : SimpleGraph V} {u v w z : V}
    {p₁ : G.Walk u v} {p₂ : G.Walk v w} (hz : z ∈ (p₁.append p₂).support) :
    z ∈ p₁.support ∨ z ∈ p₂.support :=
  (SimpleGraph.Walk.mem_support_append_iff p₁ p₂).mp hz

private lemma isPath_append_of_inter {V : Type} {G : SimpleGraph V} {u v w : V}
    {p₁ : G.Walk u v} {p₂ : G.Walk v w} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = v) :
    (p₁.append p₂).IsPath := by
  induction p₁ with
  | nil => exact hp₂
  | cons hadj q ih =>
    rcases (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp₁ with ⟨hq, ha_not_q⟩
    have hq_p₂ : (q.append p₂).IsPath :=
      ih hq hp₂ (fun z hzq hzp₂ => hinter z (List.mem_cons_of_mem _ hzq) hzp₂)
    rw [SimpleGraph.Walk.cons_append]
    refine (SimpleGraph.Walk.cons_isPath_iff hadj (q.append p₂)).mpr ⟨hq_p₂, ?_⟩
    intro ha_mem
    rcases mem_append_or ha_mem with haq | hap₂
    · exact ha_not_q haq
    · have hac := hinter _ List.mem_cons_self hap₂
      rw [hac] at ha_not_q
      exact ha_not_q q.end_mem_support

private lemma eq_of_mem_takeUntil_and_dropUntil {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b x z : V} {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support)
    (hz₁ : z ∈ (p.takeUntil x hx).support) (hz₂ : z ∈ (p.dropUntil x hx).support) :
    z = x := by
  by_contra hzx
  have hpq : ((p.takeUntil x hx).append (p.dropUntil x hx)).IsPath := by
    rwa [p.take_spec hx]
  exact hpq.ne_of_mem_support_of_append hzx hz₁ hz₂ rfl

private lemma walk_length_pos_of_ne {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hab : a ≠ b) : 1 ≤ p.length := by
  cases p with
  | nil => exact (hab rfl).elim
  | cons _ _ => simp

private lemma exists_minimal_bridge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hdisj : Disjoint A B) {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    {w₀ : G.Walk u v} (hw₀ : w₀.IsPath) :
    ∃ (x y : V) (br : G.Walk x y),
      x ∈ A ∧ y ∈ B ∧ br.IsPath ∧ 1 ≤ br.length ∧
      (∀ z ∈ br.support, z ∈ w₀.support) ∧
      (∀ z ∈ br.support, z ∈ A → z = x) ∧
      (∀ z ∈ br.support, z ∈ B → z = y) := by
  have hB_ne : (B.filter (fun z => z ∈ w₀.support)).Nonempty :=
    ⟨v, Finset.mem_filter.mpr ⟨hv, w₀.end_mem_support⟩⟩
  obtain ⟨y, hyB, hy_mem, hy_only⟩ :=
    w₀.exists_mem_support_forall_mem_support_imp_eq B hB_ne
  let w₁ : G.Walk u y := w₀.takeUntil y hy_mem
  have hw₁ : w₁.IsPath := hw₀.takeUntil hy_mem
  have hA_ne : (A.filter (fun z => z ∈ w₁.reverse.support)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨hu, w₁.reverse.end_mem_support⟩⟩
  obtain ⟨x, hxA, hx_mem, hx_only⟩ :=
    w₁.reverse.exists_mem_support_forall_mem_support_imp_eq A hA_ne
  let w₂' : G.Walk y x := w₁.reverse.takeUntil x hx_mem
  let br : G.Walk x y := w₂'.reverse
  have hxy : x ≠ y := by
    intro heq
    rw [heq] at hxA
    exact Finset.disjoint_left.mp hdisj hxA hyB
  have hzw₂' : ∀ {z : V}, z ∈ br.support → z ∈ w₂'.support := by
    intro z hz
    dsimp only [br] at hz
    rw [SimpleGraph.Walk.support_reverse] at hz
    exact List.mem_reverse.mp hz
  have hzw₁ : ∀ {z : V}, z ∈ br.support → z ∈ w₁.support := by
    intro z hz
    have hz1 := w₁.reverse.support_takeUntil_subset_support hx_mem (hzw₂' hz)
    rw [SimpleGraph.Walk.support_reverse] at hz1
    exact List.mem_reverse.mp hz1
  refine ⟨x, y, br, hxA, hyB, (hw₁.reverse.takeUntil hx_mem).reverse,
    walk_length_pos_of_ne br hxy,
    fun z hz => w₀.support_takeUntil_subset_support hy_mem (hzw₁ hz),
    fun z hz hzA => hx_only z hzA (hzw₂' hz),
    fun z hz hzB => hy_only z hzB (hzw₁ hz)⟩

private lemma longer_arm_ending_at {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b x : V} {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) :
    ∃ (u : V) (arm : G.Walk u x),
      arm.IsPath ∧ p.length ≤ 2 * arm.length ∧ ∀ z ∈ arm.support, z ∈ p.support := by
  let arm₁ : G.Walk a x := p.takeUntil x hx
  let arm₂ : G.Walk b x := (p.dropUntil x hx).reverse
  have hsum : arm₁.length + arm₂.length = p.length := by
    have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hx)
    rw [SimpleGraph.Walk.length_append] at hspec
    dsimp only [arm₁, arm₂]
    rw [SimpleGraph.Walk.length_reverse]
    exact hspec
  by_cases hle : arm₂.length ≤ arm₁.length
  · exact ⟨a, arm₁, hp.takeUntil hx, by omega,
      fun z hz => p.support_takeUntil_subset_support hx hz⟩
  · refine ⟨b, arm₂, (hp.dropUntil hx).reverse, by omega, fun z hz => ?_⟩
    dsimp only [arm₂] at hz
    rw [SimpleGraph.Walk.support_reverse] at hz
    exact p.support_dropUntil_subset_support hx (List.mem_reverse.mp hz)

private lemma two_longest_paths_intersect {V : Type} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {a b c d : V} {p : G.Walk a b} {q : G.Walk c d}
    (hp : IsLongestPath p) (hq : IsLongestPath q) :
    ∃ v : V, v ∈ p.support ∧ v ∈ q.support := by
  classical
  by_contra hno
  let A : Finset V := p.support.toFinset
  let B : Finset V := q.support.toFinset
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr (fun v hvA hvB =>
      hno ⟨v, List.mem_toFinset.mp hvA, List.mem_toFinset.mp hvB⟩)
  obtain ⟨w_raw⟩ := hconn.preconnected a c
  have haA : a ∈ A := List.mem_toFinset.mpr p.start_mem_support
  have hcB : c ∈ B := List.mem_toFinset.mpr q.start_mem_support
  obtain ⟨x, y, br, hxA, hyB, hbr_path, hbr_len, _, hbr_A, hbr_B⟩ :=
    exists_minimal_bridge hdisj haA hcB w_raw.toPath.isPath
  have hx : x ∈ p.support := List.mem_toFinset.mp hxA
  have hy : y ∈ q.support := List.mem_toFinset.mp hyB
  have hq_len : q.length = p.length :=
    Nat.le_antisymm (hp.2 c d q hq.1) (hq.2 a b p hp.1)
  obtain ⟨u', arm_p, harm_p_path, harm_p_len, harm_p_sub⟩ := longer_arm_ending_at hp.1 hx
  obtain ⟨v', arm_q', harm_q'_path, harm_q'_len, harm_q'_sub⟩ := longer_arm_ending_at hq.1 hy
  let arm_q : G.Walk y v' := arm_q'.reverse
  have harm_q_path : arm_q.IsPath := harm_q'_path.reverse
  have harm_q_sub : ∀ z ∈ arm_q.support, z ∈ q.support := by
    intro z hz
    dsimp only [arm_q] at hz
    rw [SimpleGraph.Walk.support_reverse] at hz
    exact harm_q'_sub z (List.mem_reverse.mp hz)
  have hP1 : (arm_p.append br).IsPath :=
    isPath_append_of_inter harm_p_path hbr_path
      (fun z hzp hzbr => hbr_A z hzbr (List.mem_toFinset.mpr (harm_p_sub z hzp)))
  have hP : ((arm_p.append br).append arm_q).IsPath := by
    refine isPath_append_of_inter hP1 harm_q_path (fun z hz1 hzq => ?_)
    have hzq_supp : z ∈ q.support := harm_q_sub z hzq
    rcases mem_append_or hz1 with hzp | hzbr
    · exact (hno ⟨z, harm_p_sub z hzp, hzq_supp⟩).elim
    · exact hbr_B z hzbr (List.mem_toFinset.mpr hzq_supp)
  have hP_le : ((arm_p.append br).append arm_q).length ≤ p.length :=
    hp.2 u' v' ((arm_p.append br).append arm_q) hP
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append] at hP_le
  have harm_q_eq : arm_q.length = arm_q'.length := SimpleGraph.Walk.length_reverse arm_q'
  omega

private lemma walk_between_mem_support {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {e f x₀ y₀ : V} {r : G.Walk e f} (hr : r.IsPath)
    (hx₀ : x₀ ∈ r.support) (hy₀ : y₀ ∈ r.support) :
    ∃ w₀ : G.Walk x₀ y₀, w₀.IsPath ∧ ∀ z ∈ w₀.support, z ∈ r.support := by
  have hy₀' : y₀ ∈ ((r.takeUntil x₀ hx₀).append (r.dropUntil x₀ hx₀)).support := by
    rwa [r.take_spec hx₀]
  rcases mem_append_or hy₀' with hy_take | hy_drop
  · have hy_rev : y₀ ∈ (r.takeUntil x₀ hx₀).reverse.support := by
      rw [SimpleGraph.Walk.support_reverse]
      exact List.mem_reverse.mpr hy_take
    refine ⟨(r.takeUntil x₀ hx₀).reverse.takeUntil y₀ hy_rev,
      ((hr.takeUntil hx₀).reverse).takeUntil hy_rev, fun z hz => ?_⟩
    have hz1 := (r.takeUntil x₀ hx₀).reverse.support_takeUntil_subset_support hy_rev hz
    rw [SimpleGraph.Walk.support_reverse] at hz1
    exact r.support_takeUntil_subset_support hx₀ (List.mem_reverse.mp hz1)
  · refine ⟨(r.dropUntil x₀ hx₀).takeUntil y₀ hy_drop,
      (hr.dropUntil hx₀).takeUntil hy_drop, fun z hz => ?_⟩
    exact r.support_dropUntil_subset_support hx₀
      ((r.dropUntil x₀ hx₀).support_takeUntil_subset_support hy_drop hz)

private lemma split_at_noncenter {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {a b v₀ x : V} {p : G.Walk a b} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxv₀ : x ≠ v₀) :
    ∃ (u₁ u₂ : V) (p_out : G.Walk u₁ x) (p_in : G.Walk u₂ x),
      p_out.IsPath ∧ p_in.IsPath ∧
      p_out.length + p_in.length = p.length ∧
      (∀ z ∈ p_out.support, z ∈ p.support ∧ z ≠ v₀) ∧
      (∀ z ∈ p_in.support, z ∈ p.support) := by
  let arm₁ : G.Walk a x := p.takeUntil x hx
  let arm₂ : G.Walk b x := (p.dropUntil x hx).reverse
  have harm₁_path : arm₁.IsPath := hp.takeUntil hx
  have harm₂_path : arm₂.IsPath := (hp.dropUntil hx).reverse
  have hlen_sum : arm₁.length + arm₂.length = p.length := by
    have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hx)
    rw [SimpleGraph.Walk.length_append] at hspec
    dsimp only [arm₁, arm₂]
    rw [SimpleGraph.Walk.length_reverse]
    exact hspec
  have harm₁_sub : ∀ z ∈ arm₁.support, z ∈ p.support :=
    fun z hz => p.support_takeUntil_subset_support hx hz
  have harm₂_sub : ∀ z ∈ arm₂.support, z ∈ p.support := by
    intro z hz
    dsimp only [arm₂] at hz
    rw [SimpleGraph.Walk.support_reverse] at hz
    exact p.support_dropUntil_subset_support hx (List.mem_reverse.mp hz)
  by_cases hv₀₁ : v₀ ∈ arm₁.support
  · have hv₀_not_arm₂ : v₀ ∉ arm₂.support := by
      intro hv₀₂
      dsimp only [arm₂] at hv₀₂
      rw [SimpleGraph.Walk.support_reverse] at hv₀₂
      have heq := eq_of_mem_takeUntil_and_dropUntil hp hx hv₀₁ (List.mem_reverse.mp hv₀₂)
      exact hxv₀ heq.symm
    refine ⟨b, a, arm₂, arm₁, harm₂_path, harm₁_path, by omega, ?_, harm₁_sub⟩
    exact fun z hz => ⟨harm₂_sub z hz, fun hzv₀ => hv₀_not_arm₂ (hzv₀ ▸ hz)⟩
  · refine ⟨a, b, arm₁, arm₂, harm₁_path, harm₂_path, hlen_sum, ?_, harm₂_sub⟩
    exact fun z hz => ⟨harm₁_sub z hz, fun hzv₀ => hv₀₁ (hzv₀ ▸ hz)⟩

private lemma single_overlap_common {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) {a b c d e f : V}
    {p : G.Walk a b} {q : G.Walk c d} {r : G.Walk e f}
    (hp : IsLongestPath p) (hq : IsLongestPath q) (hr : IsLongestPath r)
    (hcard : (p.support.toFinset ∩ q.support.toFinset).card ≤ 1) :
    ∃ v : V, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support := by
  obtain ⟨v₀, hv₀p, hv₀q⟩ := two_longest_paths_intersect hconn hp hq
  by_cases hv₀r : v₀ ∈ r.support
  · exact ⟨v₀, hv₀p, hv₀q, hv₀r⟩
  · exfalso
    have hv₀_inter : v₀ ∈ p.support.toFinset ∩ q.support.toFinset :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hv₀p, List.mem_toFinset.mpr hv₀q⟩
    have hpq_uniq : ∀ z, z ∈ p.support → z ∈ q.support → z = v₀ := by
      intro z hzp hzq
      by_contra hzv₀
      have hz_inter : z ∈ p.support.toFinset ∩ q.support.toFinset :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzp, List.mem_toFinset.mpr hzq⟩
      have hpair : ({z, v₀} : Finset V) ⊆ p.support.toFinset ∩ q.support.toFinset := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hz_inter
        · exact hv₀_inter
      have h2 := Finset.card_le_card hpair
      rw [Finset.card_pair hzv₀] at h2
      omega
    obtain ⟨x₀, hx₀p, hx₀r⟩ := two_longest_paths_intersect hconn hp hr
    obtain ⟨y₀, hy₀q, hy₀r⟩ := two_longest_paths_intersect hconn hq hr
    have hx₀_ne : x₀ ≠ v₀ := fun h => hv₀r (h ▸ hx₀r)
    have hy₀_ne : y₀ ≠ v₀ := fun h => hv₀r (h ▸ hy₀r)
    obtain ⟨w₀, hw₀_path, hw₀_sub⟩ := walk_between_mem_support hr.1 hx₀r hy₀r
    let A : Finset V := p.support.toFinset.erase v₀
    let B : Finset V := q.support.toFinset.erase v₀
    have hdisj : Disjoint A B := by
      refine Finset.disjoint_left.mpr (fun z hzA hzB => ?_)
      rcases Finset.mem_erase.mp hzA with ⟨hz_ne, hzp⟩
      rcases Finset.mem_erase.mp hzB with ⟨_, hzq⟩
      exact hz_ne (hpq_uniq z (List.mem_toFinset.mp hzp) (List.mem_toFinset.mp hzq))
    have hx₀A : x₀ ∈ A := Finset.mem_erase.mpr ⟨hx₀_ne, List.mem_toFinset.mpr hx₀p⟩
    have hy₀B : y₀ ∈ B := Finset.mem_erase.mpr ⟨hy₀_ne, List.mem_toFinset.mpr hy₀q⟩
    obtain ⟨x, y, br, hxA, hyB, hbr_path, hbr_len, hbr_w₀, hbr_A, hbr_B⟩ :=
      exists_minimal_bridge hdisj hx₀A hy₀B hw₀_path
    rcases Finset.mem_erase.mp hxA with ⟨hx_ne, hx_pfin⟩
    rcases Finset.mem_erase.mp hyB with ⟨hy_ne, hy_qfin⟩
    have hxp : x ∈ p.support := List.mem_toFinset.mp hx_pfin
    have hyq : y ∈ q.support := List.mem_toFinset.mp hy_qfin
    have hbr_ne_v₀ : ∀ z ∈ br.support, z ≠ v₀ :=
      fun z hz hzv₀ => hv₀r (hzv₀ ▸ hw₀_sub z (hbr_w₀ z hz))
    have hbr_p : ∀ z ∈ br.support, z ∈ p.support → z = x :=
      fun z hz hzp => hbr_A z hz (Finset.mem_erase.mpr ⟨hbr_ne_v₀ z hz, List.mem_toFinset.mpr hzp⟩)
    have hbr_q : ∀ z ∈ br.support, z ∈ q.support → z = y :=
      fun z hz hzq => hbr_B z hz (Finset.mem_erase.mpr ⟨hbr_ne_v₀ z hz, List.mem_toFinset.mpr hzq⟩)
    obtain ⟨u₁, u₂, p_out, p_in, hp_out, hp_in, hp_sum, hp_out_sub, hp_in_sub⟩ :=
      split_at_noncenter hp.1 hxp hx_ne
    obtain ⟨w₁, w₂, q_out', q_in', hq_out', hq_in', hq_sum, hq_out'_sub, hq_in'_sub⟩ :=
      split_at_noncenter hq.1 hyq hy_ne
    let q_out : G.Walk y w₁ := q_out'.reverse
    let q_in : G.Walk y w₂ := q_in'.reverse
    have hq_out_sub : ∀ z ∈ q_out.support, z ∈ q.support ∧ z ≠ v₀ := by
      intro z hz
      dsimp only [q_out] at hz
      rw [SimpleGraph.Walk.support_reverse] at hz
      exact hq_out'_sub z (List.mem_reverse.mp hz)
    have hq_in_sub : ∀ z ∈ q_in.support, z ∈ q.support := by
      intro z hz
      dsimp only [q_in] at hz
      rw [SimpleGraph.Walk.support_reverse] at hz
      exact hq_in'_sub z (List.mem_reverse.mp hz)
    have hP₁_left : (p_in.append br).IsPath :=
      isPath_append_of_inter hp_in hbr_path (fun z hzp hzbr => hbr_p z hzbr (hp_in_sub z hzp))
    have hP₁_path : ((p_in.append br).append q_out).IsPath := by
      refine isPath_append_of_inter hP₁_left hq_out'.reverse (fun z hz1 hzq => ?_)
      rcases hq_out_sub z hzq with ⟨hzq_supp, hzv₀⟩
      rcases mem_append_or hz1 with hzp | hzbr
      · exact (hzv₀ (hpq_uniq z (hp_in_sub z hzp) hzq_supp)).elim
      · exact hbr_q z hzbr hzq_supp
    have hP₂_left : (p_out.append br).IsPath :=
      isPath_append_of_inter hp_out hbr_path
        (fun z hzp hzbr => hbr_p z hzbr (hp_out_sub z hzp).1)
    have hP₂_path : ((p_out.append br).append q_in).IsPath := by
      refine isPath_append_of_inter hP₂_left hq_in'.reverse (fun z hz1 hzq => ?_)
      have hzq_supp : z ∈ q.support := hq_in_sub z hzq
      rcases mem_append_or hz1 with hzp | hzbr
      · rcases hp_out_sub z hzp with ⟨hzp_supp, hzv₀⟩
        exact (hzv₀ (hpq_uniq z hzp_supp hzq_supp)).elim
      · exact hbr_q z hzbr hzq_supp
    have hq_len : q.length = p.length :=
      Nat.le_antisymm (hp.2 c d q hq.1) (hq.2 a b p hp.1)
    have hP₁_le := hp.2 u₂ w₁ ((p_in.append br).append q_out) hP₁_path
    have hP₂_le := hp.2 u₁ w₂ ((p_out.append br).append q_in) hP₂_path
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append] at hP₁_le hP₂_le
    have hq_out_len : q_out.length = q_out'.length := SimpleGraph.Walk.length_reverse q_out'
    have hq_in_len : q_in.length = q_in'.length := SimpleGraph.Walk.length_reverse q_in'
    omega

private lemma ncard_inter_support {V : Type} [Fintype V] [DecidableEq V] (P Q : List V) :
    Set.ncard {v : V | v ∈ P ∧ v ∈ Q} = (P.toFinset ∩ Q.toFinset).card := by
  have hset : ({v : V | v ∈ P ∧ v ∈ Q} : Set V) = ↑(P.toFinset ∩ Q.toFinset) := by
    ext v
    simp
  rw [hset, Set.ncard_coe_finset]

/-- Gutiérrez–Valqui common-vertex theorem when all pairs of longest paths share `≥ 2` vertices and some pair shares exactly `2` vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ (a b c d e f : V) (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
      IsLongestPath p → IsLongestPath q → IsLongestPath r →
      2 ≤ Set.ncard {v : V | v ∈ p.support ∧ v ∈ q.support} →
      2 ≤ Set.ncard {v : V | v ∈ q.support ∧ v ∈ r.support} →
      2 ≤ Set.ncard {v : V | v ∈ r.support ∧ v ∈ p.support} →
      (Set.ncard {v : V | v ∈ p.support ∧ v ∈ q.support} = 2 ∨
       Set.ncard {v : V | v ∈ q.support ∧ v ∈ r.support} = 2 ∨
       Set.ncard {v : V | v ∈ r.support ∧ v ∈ p.support} = 2) →
      ∃ v : V, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support

/-- Gutiérrez–Valqui common-vertex theorem when all pairs of longest paths share `≥ 3` vertices and some pair shares `≤ 5` vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ (a b c d e f : V) (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
      IsLongestPath p → IsLongestPath q → IsLongestPath r →
      3 ≤ Set.ncard {v : V | v ∈ p.support ∧ v ∈ q.support} →
      3 ≤ Set.ncard {v : V | v ∈ q.support ∧ v ∈ r.support} →
      3 ≤ Set.ncard {v : V | v ∈ r.support ∧ v ∈ p.support} →
      (Set.ncard {v : V | v ∈ p.support ∧ v ∈ q.support} ≤ 5 ∨
       Set.ncard {v : V | v ∈ q.support ∧ v ∈ r.support} ≤ 5 ∨
       Set.ncard {v : V | v ∈ r.support ∧ v ∈ p.support} ≤ 5) →
      ∃ v : V, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support

theorem main :
    H1 → H2 →
      OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2.H1 := by
  intro h1 h2 V _ G hconn a b c d e f p q r hp hq hr hnot_large
  classical
  change ¬ (6 ≤ (p.support.toFinset ∩ q.support.toFinset).card ∧
            6 ≤ (q.support.toFinset ∩ r.support.toFinset).card ∧
            6 ≤ (r.support.toFinset ∩ p.support.toFinset).card) at hnot_large
  change ∃ v : V, v ∈ p.support ∧ v ∈ q.support ∧ v ∈ r.support
  let cpq := (p.support.toFinset ∩ q.support.toFinset).card
  let cqr := (q.support.toFinset ∩ r.support.toFinset).card
  let crp := (r.support.toFinset ∩ p.support.toFinset).card
  have hnpq : Set.ncard {v : V | v ∈ p.support ∧ v ∈ q.support} = cpq :=
    ncard_inter_support p.support q.support
  have hnqr : Set.ncard {v : V | v ∈ q.support ∧ v ∈ r.support} = cqr :=
    ncard_inter_support q.support r.support
  have hnrp : Set.ncard {v : V | v ∈ r.support ∧ v ∈ p.support} = crp :=
    ncard_inter_support r.support p.support
  by_cases hpq1 : cpq ≤ 1
  · exact single_overlap_common hconn hp hq hr hpq1
  · by_cases hqr1 : cqr ≤ 1
    · obtain ⟨v, hvq, hvr, hvp⟩ := single_overlap_common hconn hq hr hp hqr1
      exact ⟨v, hvp, hvq, hvr⟩
    · by_cases hrp1 : crp ≤ 1
      · obtain ⟨v, hvr, hvp, hvq⟩ := single_overlap_common hconn hr hp hq hrp1
        exact ⟨v, hvp, hvq, hvr⟩
      · by_cases heq2 : cpq = 2 ∨ cqr = 2 ∨ crp = 2
        · refine h1 V G hconn a b c d e f p q r hp hq hr ?_ ?_ ?_ ?_
          · rw [hnpq]; omega
          · rw [hnqr]; omega
          · rw [hnrp]; omega
          · rw [hnpq, hnqr, hnrp]; exact heq2
        · refine h2 V G hconn a b c d e f p q r hp hq hr ?_ ?_ ?_ ?_
          · rw [hnpq]; omega
          · rw [hnqr]; omega
          · rw [hnrp]; omega
          · rw [hnpq, hnqr, hnrp]
            have hnot6 : ¬ (6 ≤ cpq ∧ 6 ≤ cqr ∧ 6 ≤ crp) := hnot_large
            omega

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R2_H1_R1
