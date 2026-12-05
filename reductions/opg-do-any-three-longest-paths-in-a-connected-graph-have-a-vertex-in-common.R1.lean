import OMAStatements.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1

open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common
open Classical

private lemma path_between_in_support {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) {u v : V} (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∃ q : G.Walk u v, q.IsPath ∧ ∀ x ∈ q.support, x ∈ p.support := by
  let p₁ := p.takeUntil u hu
  let p₂ := p.dropUntil u hu
  have hp₁ : p₁.IsPath := hp.takeUntil hu
  have hp₂ : p₂.IsPath := hp.dropUntil hu
  have hsub₁ : p₁.support ⊆ p.support := SimpleGraph.Walk.support_takeUntil_subset_support p hu
  have hsub₂ : p₂.support ⊆ p.support := SimpleGraph.Walk.support_dropUntil_subset_support p hu
  have hcov : v ∈ p₁.support ∨ v ∈ p₂.support := by
    have heq : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hu
    rw [← heq] at hv
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv
  rcases hcov with hv₁ | hv₂
  · refine ⟨(p₁.dropUntil v hv₁).reverse, (hp₁.dropUntil hv₁).reverse, ?_⟩
    intro x hx
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
    exact hsub₁ (SimpleGraph.Walk.support_dropUntil_subset_support p₁ hv₁ hx)
  · refine ⟨p₂.takeUntil v hv₂, hp₂.takeUntil hv₂, ?_⟩
    intro x hx
    exact hsub₂ (SimpleGraph.Walk.support_takeUntil_subset_support p₂ hv₂ hx)

private lemma append_isPath_of_disjoint_tail {V : Type} {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (hp : p.IsPath) (q : G.Walk b c) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = b) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  rw [List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hxq heq
  subst heq
  have hxq_mem : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxb : x = b := hinter x hxp hxq_mem
  subst hxb
  have hnd := hq.support_nodup
  have hq_sup : q.support = x :: q.support.tail := by cases q <;> rfl
  rw [hq_sup, List.nodup_cons] at hnd
  exact hnd.1 hxq

private lemma two_longest_paths_inter {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {a₁ b₁ a₂ b₂ : V} (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂)
    (hp₁ : IsLongestPath p₁) (hp₂ : IsLongestPath p₂) :
    ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support := by
  by_contra hdisj
  have hdisj' : ∀ x, x ∈ p₁.support → x ∉ p₂.support := fun x hx1 hx2 => hdisj ⟨x, hx1, hx2⟩
  have hex_k : ∃ k : ℕ, ∃ u ∈ p₁.support, ∃ v ∈ p₂.support,
      ∃ q : G.Walk u v, q.IsPath ∧ q.length = k := by
    obtain ⟨q₀⟩ := hconn a₁ a₂
    exact ⟨(q₀.toPath : G.Walk a₁ a₂).length, a₁, p₁.start_mem_support, a₂, p₂.start_mem_support,
      q₀.toPath, q₀.toPath.2, rfl⟩
  let k₀ := Nat.find hex_k
  obtain ⟨u, hu, v, hv, q, hq_path, hq_len⟩ := Nat.find_spec hex_k
  have hq_min1 : ∀ x ∈ q.support, x ∈ p₁.support → x = u := by
    intro x hxq hxp1
    by_contra hxu
    let q' := q.dropUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : (q.takeUntil x hxq).length + q'.length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.takeUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.takeUntil x hxq).length = 0 := by omega
        exact hxu (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
      omega
    exact Nat.find_min hex_k hq'_lt ⟨x, hxp1, v, hv, q', hq_path.dropUntil hxq, rfl⟩
  have hq_min2 : ∀ x ∈ q.support, x ∈ p₂.support → x = v := by
    intro x hxq hxp2
    by_contra hxv
    let q' := q.takeUntil x hxq
    have hq'_lt : q'.length < k₀ := by
      have hsum : q'.length + (q.dropUntil x hxq).length = k₀ := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q hxq)
        rw [SimpleGraph.Walk.length_append, hq_len] at h
        exact h
      have hpos : 0 < (q.dropUntil x hxq).length := by
        by_contra h0
        have hlen0 : (q.dropUntil x hxq).length = 0 := by omega
        exact hxv (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
      omega
    exact Nat.find_min hex_k hq'_lt ⟨u, hu, x, hxp2, q', hq_path.takeUntil hxq, rfl⟩
  have huv_ne : u ≠ v := fun heq => hdisj' u hu (heq ▸ hv)
  have hq_pos : 1 ≤ q.length := by
    by_contra h0
    have hlen0 : q.length = 0 := by omega
    exact huv_ne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
  have hsum1 : (p₁.takeUntil u hu).length + (p₁.dropUntil u hu).length = p₁.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₁ hu]
  have hsum2 : (p₂.takeUntil v hv).length + (p₂.dropUntil v hv).length = p₂.length := by
    rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec p₂ hv]
  obtain ⟨a₁', p₁', hp₁'_path, hp₁'_sub, hp₁'_len⟩ :
      ∃ (a₁' : V) (p₁' : G.Walk a₁' u),
        p₁'.IsPath ∧ p₁'.support ⊆ p₁.support ∧ p₁.length ≤ 2 * p₁'.length := by
    by_cases hle : (p₁.dropUntil u hu).length ≤ (p₁.takeUntil u hu).length
    · exact ⟨a₁, p₁.takeUntil u hu, hp₁.1.takeUntil hu,
        SimpleGraph.Walk.support_takeUntil_subset_support p₁ hu, by omega⟩
    · exact ⟨b₁, (p₁.dropUntil u hu).reverse, (hp₁.1.dropUntil hu).reverse,
        fun x hx => SimpleGraph.Walk.support_dropUntil_subset_support p₁ hu
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
  obtain ⟨b₂', p₂', hp₂'_path, hp₂'_sub, hp₂'_len⟩ :
      ∃ (b₂' : V) (p₂' : G.Walk v b₂'),
        p₂'.IsPath ∧ p₂'.support ⊆ p₂.support ∧ p₂.length ≤ 2 * p₂'.length := by
    by_cases hle : (p₂.dropUntil v hv).length ≤ (p₂.takeUntil v hv).length
    · exact ⟨a₂, (p₂.takeUntil v hv).reverse, (hp₂.1.takeUntil hv).reverse,
        fun x hx => SimpleGraph.Walk.support_takeUntil_subset_support p₂ hv
          (by simpa [SimpleGraph.Walk.support_reverse] using hx),
        by simp [SimpleGraph.Walk.length_reverse]; omega⟩
    · exact ⟨b₂, p₂.dropUntil v hv, hp₂.1.dropUntil hv,
        SimpleGraph.Walk.support_dropUntil_subset_support p₂ hv, by omega⟩
  have h1q : (p₁'.append q).IsPath :=
    append_isPath_of_disjoint_tail p₁' hp₁'_path q hq_path
      (fun x hxp hxq => hq_min1 x hxq (hp₁'_sub hxp))
  have h1q2 : ((p₁'.append q).append p₂').IsPath := by
    apply append_isPath_of_disjoint_tail (p₁'.append q) h1q p₂' hp₂'_path
    intro x hx1q hxp2
    have hxp2' : x ∈ p₂.support := hp₂'_sub hxp2
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx1q with hxp1 | hxq
    · exact absurd hxp2' (hdisj' x (hp₁'_sub hxp1))
    · exact hq_min2 x hxq hxp2'
  have hle1 : ((p₁'.append q).append p₂').length ≤ p₁.length := hp₁.2 _ _ _ h1q2
  have hlen_eq : p₁.length = p₂.length :=
    le_antisymm (hp₂.2 _ _ _ hp₁.1) (hp₁.2 _ _ _ hp₂.1)
  simp only [SimpleGraph.Walk.length_append] at hle1
  omega

private lemma tree_helly_three {V : Type} (G : SimpleGraph V) (hG : G.IsTree)
    {a₁ b₁ a₂ b₂ a₃ b₃ : V}
    (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃)
    (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hp₃ : p₃.IsPath)
    (h12 : ∃ u, u ∈ p₁.support ∧ u ∈ p₂.support)
    (h23 : ∃ u, u ∈ p₂.support ∧ u ∈ p₃.support)
    (h13 : ∃ u, u ∈ p₁.support ∧ u ∈ p₃.support) :
    ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support := by
  by_contra hnone
  obtain ⟨u₁₂, hu12_1, hu12_2⟩ := h12
  obtain ⟨u₂₃, hu23_2, hu23_3⟩ := h23
  obtain ⟨u₁₃, hu13_1, hu13_3⟩ := h13
  obtain ⟨r, hr_path, hr_sub⟩ := path_between_in_support p₂ hp₂ hu12_2 hu23_2
  have hex_k : ∃ k : ℕ, ∃ w ∈ p₁.support, ∃ w' ∈ p₃.support,
      ∃ r' : G.Walk w w', r'.IsPath ∧ r'.support ⊆ r.support ∧ r'.length = k :=
    ⟨r.length, u₁₂, hu12_1, u₂₃, hu23_3, r, hr_path, (fun _ hx => hx), rfl⟩
  obtain ⟨w, hw1, w', hw'3, r', hr'_path, hr'_sub, hr'_len⟩ := Nat.find_spec hex_k
  have hw_not3 : w ∉ p₃.support := fun hw3 => hnone ⟨w, hw1, hr_sub _ (hr'_sub r'.start_mem_support), hw3⟩
  have hw'_not1 : w' ∉ p₁.support := fun hw'1 => hnone ⟨w', hw'1, hr_sub _ (hr'_sub r'.end_mem_support), hw'3⟩
  have hww'_ne : w ≠ w' := fun heq => hw_not3 (heq ▸ hw'3)
  have hr'_min1 : ∀ x ∈ r'.support, x ∈ p₁.support → x = w := by
    intro x hxr hx1
    by_contra hxw
    let r'' := r'.dropUntil x hxr
    have hlt : r''.length < Nat.find hex_k := by
      have hsum : (r'.takeUntil x hxr).length + r''.length = Nat.find hex_k := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec r' hxr)
        rw [SimpleGraph.Walk.length_append, hr'_len] at h
        exact h
      have hpos : 0 < (r'.takeUntil x hxr).length := by
        by_contra h0
        have hlen0 : (r'.takeUntil x hxr).length = 0 := by omega
        exact hxw (SimpleGraph.Walk.eq_of_length_eq_zero hlen0).symm
      omega
    exact Nat.find_min hex_k hlt ⟨x, hx1, w', hw'3, r'', hr'_path.dropUntil hxr,
      fun y hy => hr'_sub (SimpleGraph.Walk.support_dropUntil_subset_support r' hxr hy), rfl⟩
  have hr'_min3 : ∀ x ∈ r'.support, x ∈ p₃.support → x = w' := by
    intro x hxr hx3
    by_contra hxw'
    let r'' := r'.takeUntil x hxr
    have hlt : r''.length < Nat.find hex_k := by
      have hsum : r''.length + (r'.dropUntil x hxr).length = Nat.find hex_k := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec r' hxr)
        rw [SimpleGraph.Walk.length_append, hr'_len] at h
        exact h
      have hpos : 0 < (r'.dropUntil x hxr).length := by
        by_contra h0
        have hlen0 : (r'.dropUntil x hxr).length = 0 := by omega
        exact hxw' (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
      omega
    exact Nat.find_min hex_k hlt ⟨w, hw1, x, hx3, r'', hr'_path.takeUntil hxr,
      fun y hy => hr'_sub (SimpleGraph.Walk.support_takeUntil_subset_support r' hxr hy), rfl⟩
  obtain ⟨s₁, hs1_path, hs1_sub⟩ := path_between_in_support p₁ hp₁ hw1 hu13_1
  obtain ⟨s₃, hs3_path, hs3_sub⟩ := path_between_in_support p₃ hp₃ hu13_3 hw'3
  let s : G.Walk w w' := (s₁.append s₃).toPath
  have hs_path : s.IsPath := (s₁.append s₃).toPath.2
  have hs_sub : ∀ x ∈ s.support, x ∈ p₁.support ∨ x ∈ p₃.support := by
    intro x hx
    have hx' := SimpleGraph.Walk.support_toPath_subset_support (s₁.append s₃) hx
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hx' with h | h
    · exact Or.inl (hs1_sub x h)
    · exact Or.inr (hs3_sub x h)
  have hs_eq : s = r' := (hG.existsUnique_path w w').unique hs_path hr'_path
  have hr'_in : ∀ x ∈ r'.support, x ∈ p₁.support ∨ x ∈ p₃.support := by
    intro x hx
    rw [← hs_eq] at hx
    exact hs_sub x hx
  have hadj_or : ∀ x ∈ r'.support, x = w ∨ x = w' := by
    intro x hx
    rcases hr'_in x hx with hx1 | hx3
    · exact Or.inl (hr'_min1 x hx hx1)
    · exact Or.inr (hr'_min3 x hx hx3)
  have hr'_len1 : r'.length = 1 := by
    cases r' with
    | nil => exact absurd rfl hww'_ne
    | @cons a b c hab r_tail =>
      have hb_mem : b ∈ (SimpleGraph.Walk.cons hab r_tail).support := by simp
      rcases hadj_or b hb_mem with hbw | hbw'
      · subst hbw; exact absurd hab (G.loopless.irrefl _)
      · subst hbw'
        cases r_tail with
        | nil => rfl
        | @cons b' c' d' hbc r_tail2 =>
          have hnd := hr'_path.support_nodup
          simp at hnd
  have hs_len1 : s.length = 1 := hs_eq ▸ hr'_len1
  have hadj_ww' : G.Adj w w' := by
    cases hs_cases : s with
    | nil => rw [hs_cases] at hs_len1; simp at hs_len1
    | @cons a b c hab st =>
      cases st with
      | nil => exact hab
      | cons _ _ => rw [hs_cases] at hs_len1; simp at hs_len1
  -- Actually `w` and `w'` are adjacent in `s`, which is `toPath (s₁ ++ s₃)`, so `(w, w')` is an edge in `s₁` or `s₃`!
  have hs_edge : s(w, w') ∈ s.edges := by
    rw [hs_eq]
    cases r' with
    | nil => exact absurd rfl hww'_ne
    | @cons a b c hab rt =>
      cases rt with
      | nil => simp
      | cons _ _ => simp at hr'_len1
  have hs_edge' : s(w, w') ∈ (s₁.append s₃).edges :=
    SimpleGraph.Walk.edges_toPath_subset_edges (s₁.append s₃) hs_edge
  rw [SimpleGraph.Walk.edges_append, List.mem_append] at hs_edge'
  rcases hs_edge' with he1 | he3
  · have hw'1 : w' ∈ p₁.support := hs1_sub w' (SimpleGraph.Walk.snd_mem_support_of_mem_edges s₁ he1)
    exact hw'_not1 hw'1
  · have hw3 : w ∈ p₃.support := hs3_sub w (SimpleGraph.Walk.fst_mem_support_of_mem_edges s₃ he3)
    exact hw_not3 hw3

private lemma tree_case {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃)
    (hp₁ : IsLongestPath p₁) (hp₂ : IsLongestPath p₂) (hp₃ : IsLongestPath p₃) :
    ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support :=
  tree_helly_three G hG p₁ p₂ p₃ hp₁.1 hp₂.1 hp₃.1
    (two_longest_paths_inter G hG.connected p₁ p₂ hp₁ hp₂)
    (two_longest_paths_inter G hG.connected p₂ p₃ hp₂ hp₃)
    (two_longest_paths_inter G hG.connected p₁ p₃ hp₁ hp₃)

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → ¬ G.IsTree → G.IsBipartite →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected → ¬ G.IsTree → ¬ G.IsBipartite →
    ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : V) (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (p₃ : G.Walk a₃ b₃),
      IsLongestPath p₁ → IsLongestPath p₂ → IsLongestPath p₃ →
      ∃ v, v ∈ p₁.support ∧ v ∈ p₂.support ∧ v ∈ p₃.support

theorem main : H1 → H2 → type_of% @OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common.main := by
  intro h1 h2 V _ G hconn a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃
  by_cases htree : G.IsTree
  · exact tree_case G htree a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃
  · by_cases hbip : G.IsBipartite
    · exact h1 V G hconn htree hbip a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃
    · exact h2 V G hconn htree hbip a₁ b₁ a₂ b₂ a₃ b₃ p₁ p₂ p₃ hp₁ hp₂ hp₃

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R1
