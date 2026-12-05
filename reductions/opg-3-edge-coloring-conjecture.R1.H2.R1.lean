import OMAReductions.R_opg_3_edge_coloring_conjecture_R1
import Mathlib

/-!
`3`-edge-coloring conjecture (`4`-flow form): triangle circulation reduction and `C₄` vs girth `≥ 5` split.

-- Credit: @lzvxck

Proves `OMA.R_opg_3_edge_coloring_conjecture_R1.H2` unconditionally for all connected simple cubic multigraphs
containing a triangle (`3`-cycle), by proving looplessness of `4`-flow cubic multigraphs and pushing the signed
flow of one triangle edge around the `3`-cycle (where cubic conservation bounds the two adjacent triangle edges
by the flows of the incident external edges), and splits triangle-free instances into `4`-cycle-containing (`H1`)
and girth `≥ 5` (`H2`, Tutte/Kochol core).
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1

open OMA.S_opg_3_edge_coloring_conjecture

-- Credit: @lzvxck
lemma isConservative_iff (V E : Type) [Fintype E] [DecidableEq V]
    (src tgt : E → V) (f : E → ℤ) :
    IsConservative src tgt f ↔
      ∀ v : V, (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) -
        (if src e = v then (1 : ℤ) else 0)) * f e) = 0 := by
  unfold IsConservative
  constructor
  · intro hcons v
    have htgt : (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e) =
        ∑ e : E, (if tgt e = v then (1 : ℤ) else 0) * f e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hsrc : (∑ e ∈ Finset.univ.filter (fun e => src e = v), f e) =
        ∑ e : E, (if src e = v then (1 : ℤ) else 0) * f e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have heq : (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) -
        (if src e = v then (1 : ℤ) else 0)) * f e) =
        (∑ e : E, (if tgt e = v then (1 : ℤ) else 0) * f e) -
          (∑ e : E, (if src e = v then (1 : ℤ) else 0) * f e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [heq, ← htgt, ← hsrc, hcons v, sub_self]
  · intro hzero v
    have h := hzero v
    have htgt : (∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e) =
        ∑ e : E, (if tgt e = v then (1 : ℤ) else 0) * f e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have hsrc : (∑ e ∈ Finset.univ.filter (fun e => src e = v), f e) =
        ∑ e : E, (if src e = v then (1 : ℤ) else 0) * f e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    have heq : (∑ e : E, ((if tgt e = v then (1 : ℤ) else 0) -
        (if src e = v then (1 : ℤ) else 0)) * f e) =
        (∑ e : E, (if tgt e = v then (1 : ℤ) else 0) * f e) -
          (∑ e : E, (if src e = v then (1 : ℤ) else 0) * f e) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      ring
    rw [heq] at h
    rw [htgt, hsrc]
    linarith

lemma no_loops (V E : Type) [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (f : E → ℤ) (hf : ∀ d : E, 0 < |f d| ∧ |f d| < 4)
    (hcons : IsConservative src tgt f) :
    ∀ e : E, src e ≠ tgt e := by
  classical
  intro e₀ hloop
  let v : V := src e₀
  have hsrc₀ : e₀ ∈ Finset.univ.filter (fun e : E => src e = v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, rfl⟩
  have htgt₀ : e₀ ∈ Finset.univ.filter (fun e : E => tgt e = v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, hloop.symm⟩
  let A : Finset E := (Finset.univ.filter (fun e : E => src e = v)).erase e₀
  let B : Finset E := (Finset.univ.filter (fun e : E => tgt e = v)).erase e₀
  have hA_card : A.card + 1 = (Finset.univ.filter (fun e : E => src e = v)).card :=
    Finset.card_erase_add_one hsrc₀
  have hB_card : B.card + 1 = (Finset.univ.filter (fun e : E => tgt e = v)).card :=
    Finset.card_erase_add_one htgt₀
  have hdeg_v := hdeg v
  have hAB : A.card + B.card = 1 := by omega
  have hcv := hcons v
  rw [← Finset.insert_erase htgt₀, ← Finset.insert_erase hsrc₀,
    Finset.sum_insert (Finset.notMem_erase e₀ _),
    Finset.sum_insert (Finset.notMem_erase e₀ _)] at hcv
  have hsum_eq : (∑ e ∈ B, f e) = ∑ e ∈ A, f e := by linarith
  rcases (show (A.card = 1 ∧ B.card = 0) ∨ (A.card = 0 ∧ B.card = 1) by omega) with
    ⟨hA1, hB0⟩ | ⟨hA0, hB1⟩
  · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hA1
    have hB_emp : B = ∅ := Finset.card_eq_zero.mp hB0
    rw [hB_emp, he₁, Finset.sum_empty, Finset.sum_singleton] at hsum_eq
    have hpos := (hf e₁).1
    rw [← hsum_eq, abs_zero] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨e₁, he₁⟩ := Finset.card_eq_one.mp hB1
    have hA_emp : A = ∅ := Finset.card_eq_zero.mp hA0
    rw [hA_emp, he₁, Finset.sum_empty, Finset.sum_singleton] at hsum_eq
    have hpos := (hf e₁).1
    rw [hsum_eq, abs_zero] at hpos
    exact lt_irrefl 0 hpos

lemma cubic_two_edge_diff (V E : Type) [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (f : E → ℤ) (hf : ∀ d : E, 0 < |f d| ∧ |f d| < 4)
    (hcons : IsConservative src tgt f)
    (p₁ q p₂ : V) (hp₁ : p₁ ≠ q) (hp₂ : q ≠ p₂)
    (ea eb : E) (hab : ea ≠ eb)
    (ha : (src ea = p₁ ∧ tgt ea = q) ∨ (src ea = q ∧ tgt ea = p₁))
    (hb : (src eb = q ∧ tgt eb = p₂) ∨ (src eb = p₂ ∧ tgt eb = q)) :
    0 < |(if src eb = q then 1 else -1) * f eb - (if src ea = p₁ then 1 else -1) * f ea| ∧
      |(if src eb = q then 1 else -1) * f eb - (if src ea = p₁ then 1 else -1) * f ea| < 4 := by
  classical
  have hnoloop := no_loops V E src tgt hdeg f hf hcons
  let S_src : Finset E := Finset.univ.filter (fun e : E => src e = q)
  let S_tgt : Finset E := Finset.univ.filter (fun e : E => tgt e = q)
  have hdisj : Disjoint S_src S_tgt := by
    refine Finset.disjoint_left.mpr fun e hs ht => ?_
    exact hnoloop e ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)
  let Inc : Finset E := S_src ∪ S_tgt
  have hInc_card : Inc.card = 3 := by
    rw [Finset.card_union_of_disjoint hdisj]
    exact hdeg q
  have hea_mem : ea ∈ Inc := by
    rcases ha with ⟨_, ht⟩ | ⟨hs, _⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ea, ht⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ ea, hs⟩)
  have heb_mem : eb ∈ Inc := by
    rcases hb with ⟨hs, _⟩ | ⟨_, ht⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ eb, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ eb, ht⟩)
  have heb_erase : eb ∈ Inc.erase ea := Finset.mem_erase.mpr ⟨hab.symm, heb_mem⟩
  have hrem_card : ((Inc.erase ea).erase eb).card = 1 := by
    have h1 : (Inc.erase ea).card + 1 = Inc.card := Finset.card_erase_add_one hea_mem
    have h2 : ((Inc.erase ea).erase eb).card + 1 = (Inc.erase ea).card :=
      Finset.card_erase_add_one heb_erase
    omega
  obtain ⟨dq, hdq_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hdq_mem_rem : dq ∈ (Inc.erase ea).erase eb := hdq_eq ▸ Finset.mem_singleton_self dq
  have hdq_ne_eb : dq ≠ eb := (Finset.mem_erase.mp hdq_mem_rem).1
  have hdq_ne_ea : dq ≠ ea := (Finset.mem_erase.mp (Finset.mem_erase.mp hdq_mem_rem).2).1
  have hdq_mem : dq ∈ Inc := (Finset.mem_erase.mp (Finset.mem_erase.mp hdq_mem_rem).2).2
  have hInc_eq : Inc = insert ea (insert eb {dq}) := by
    rw [← hdq_eq, Finset.insert_erase heb_erase, Finset.insert_erase hea_mem]
  let inc_q : E → ℤ := fun e =>
    (if tgt e = q then (1 : ℤ) else 0) - (if src e = q then (1 : ℤ) else 0)
  have hzero_sum : (∑ e : E, inc_q e * f e) = 0 :=
    (isConservative_iff V E src tgt f).mp hcons q
  have hsub_sum : (∑ e : E, inc_q e * f e) = ∑ e ∈ Inc, inc_q e * f e := by
    refine (Finset.sum_subset (Finset.subset_univ Inc) (fun e _ he => ?_)).symm
    have hns : src e ≠ q := fun hs =>
      he (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hs⟩))
    have hnt : tgt e ≠ q := fun ht =>
      he (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ht⟩))
    simp [inc_q, hns, hnt]
  have hea_not : ea ∉ insert eb ({dq} : Finset E) := by
    simp [hab, hdq_ne_ea.symm]
  have heb_not : eb ∉ ({dq} : Finset E) := by
    simp [hdq_ne_eb.symm]
  rw [hsub_sum, hInc_eq, Finset.sum_insert hea_not, Finset.sum_insert heb_not,
    Finset.sum_singleton] at hzero_sum
  have hinc_ea : inc_q ea = if src ea = p₁ then 1 else -1 := by
    dsimp only [inc_q]
    rcases ha with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht, if_pos rfl, if_neg hp₁, if_pos rfl]; ring
    · rw [hs, ht, if_neg hp₁, if_pos rfl, if_neg hp₁.symm]; ring
  have hinc_eb : inc_q eb = -(if src eb = q then (1 : ℤ) else -1) := by
    dsimp only [inc_q]
    rcases hb with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht, if_neg hp₂.symm, if_pos rfl, if_pos rfl]; ring
    · rw [hs, ht, if_pos rfl, if_neg hp₂.symm, if_neg hp₂.symm]; ring
  have hinc_dq : inc_q dq = 1 ∨ inc_q dq = -1 := by
    dsimp only [inc_q]
    rcases Finset.mem_union.mp hdq_mem with hs | ht
    · have hsq : src dq = q := (Finset.mem_filter.mp hs).2
      have htq : tgt dq ≠ q := fun h => hnoloop dq (hsq.trans h.symm)
      exact Or.inr (by simp [hsq, htq])
    · have htq : tgt dq = q := (Finset.mem_filter.mp ht).2
      have hsq : src dq ≠ q := fun h => hnoloop dq (h.trans htq.symm)
      exact Or.inl (by simp [hsq, htq])
  rw [hinc_ea, hinc_eb] at hzero_sum
  have habs_eq : |(if src eb = q then (1 : ℤ) else -1) * f eb -
      (if src ea = p₁ then (1 : ℤ) else -1) * f ea| = |f dq| := by
    rcases hinc_dq with hd1 | hd_1
    · rw [hd1] at hzero_sum
      have heq : (if src eb = q then (1 : ℤ) else -1) * f eb -
          (if src ea = p₁ then (1 : ℤ) else -1) * f ea = f dq := by linarith
      rw [heq]
    · rw [hd_1] at hzero_sum
      have heq : (if src eb = q then (1 : ℤ) else -1) * f eb -
          (if src ea = p₁ then (1 : ℤ) else -1) * f ea = -f dq := by linarith
      rw [heq, abs_neg]
  rw [habs_eq]
  exact hf dq

lemma dir_edge_net (V E : Type) [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (a b : V) (hab : a ≠ b) (e₀ : E)
    (he₀ : (src e₀ = a ∧ tgt e₀ = b) ∨ (src e₀ = b ∧ tgt e₀ = a)) (z : V) :
    (∑ d : E,
      ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) *
        (if d = e₀ then (if src e₀ = a then (1 : ℤ) else -1) else 0)) =
      (if b = z then 1 else 0) - (if a = z then 1 else 0) := by
  have hterm : ∀ d : E,
      ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) *
        (if d = e₀ then (if src e₀ = a then (1 : ℤ) else -1) else 0) =
      if d = e₀ then
        ((if tgt e₀ = z then (1 : ℤ) else 0) - (if src e₀ = z then (1 : ℤ) else 0)) *
          (if src e₀ = a then (1 : ℤ) else -1)
      else 0 := by
    intro d
    by_cases hd : d = e₀
    · subst hd; simp
    · simp [hd]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ e₀ _, if_pos (Finset.mem_univ e₀)]
  rcases he₀ with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · simp [hs, ht]
  · simp [hs, ht, hab.symm]

lemma triangle_case (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3)
    (hnot_cf : ¬ (underlying src tgt).CliqueFree 3)
    (f : E → ℤ) (hf : ∀ d : E, 0 < |f d| ∧ |f d| < 4)
    (hcons : IsConservative src tgt f) :
    ∃ e : E, ∃ f' : E → ℤ, f' e = 0 ∧ (∀ d : E, d ≠ e → 0 < |f' d| ∧ |f' d| < 4) ∧
      IsConservative src tgt f' := by
  classical
  have hex_clique : ∃ t : Finset V, (underlying src tgt).IsNClique 3 t := by
    by_contra hno
    exact hnot_cf fun t ht => hno ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hex_clique
  have hclique := ht.isClique
  have hcard3 := ht.card_eq
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcard3
  have hadj_uv : (underlying src tgt).Adj u v := hclique (by simp) (by simp) huv
  have hadj_vw : (underlying src tgt).Adj v w := hclique (by simp) (by simp) hvw
  have hadj_wu : (underlying src tgt).Adj w u := hclique (by simp) (by simp) huw.symm
  have hex_edge : ∀ a b : V, (underlying src tgt).Adj a b →
      ∃ e : E, (src e = a ∧ tgt e = b) ∨ (src e = b ∧ tgt e = a) := by
    intro a b hadj
    rcases (SimpleGraph.fromRel_adj _ a b).mp hadj with ⟨_, ⟨e, h1⟩ | ⟨e, h2⟩⟩
    · exact ⟨e, Or.inl h1⟩
    · exact ⟨e, Or.inr h2⟩
  obtain ⟨e₁, he₁⟩ := hex_edge u v hadj_uv
  obtain ⟨e₂, he₂⟩ := hex_edge v w hadj_vw
  obtain ⟨e₃, he₃⟩ := hex_edge w u hadj_wu
  have he₁₂ : e₁ ≠ e₂ := by
    intro h
    rw [h] at he₁
    rcases he₁ with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases he₂ with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
    · exact huv (hs1.symm.trans hs2)
    · exact huw (hs1.symm.trans hs2)
    · exact huw (ht1.symm.trans ht2)
    · exact huv (ht1.symm.trans ht2)
  have he₂₃ : e₂ ≠ e₃ := by
    intro h
    rw [h] at he₂
    rcases he₂ with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩ <;> rcases he₃ with ⟨hs3, ht3⟩ | ⟨hs3, ht3⟩
    · exact hvw (hs2.symm.trans hs3)
    · exact huv.symm (hs2.symm.trans hs3)
    · exact huv.symm (ht2.symm.trans ht3)
    · exact hvw (ht2.symm.trans ht3)
  have he₁₃ : e₁ ≠ e₃ := by
    intro h
    rw [h] at he₁
    rcases he₁ with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases he₃ with ⟨hs3, ht3⟩ | ⟨hs3, ht3⟩
    · exact huv.symm (ht1.symm.trans ht3)
    · exact hvw (ht1.symm.trans ht3)
    · exact hvw (hs1.symm.trans hs3)
    · exact huv.symm (hs1.symm.trans hs3)
  let s₁ : ℤ := if src e₁ = u then 1 else -1
  let s₂ : ℤ := if src e₂ = v then 1 else -1
  let s₃ : ℤ := if src e₃ = w then 1 else -1
  let x₁ : ℤ := s₁ * f e₁
  let x₂ : ℤ := s₂ * f e₂
  let x₃ : ℤ := s₃ * f e₃
  have hdiff_v := cubic_two_edge_diff V E src tgt hdeg f hf hcons u v w huv hvw e₁ e₂ he₁₂ he₁ he₂
  have hdiff_u :=
    cubic_two_edge_diff V E src tgt hdeg f hf hcons w u v huw.symm huv e₃ e₁ he₁₃.symm he₃ he₁
  have hx₂₁ : 0 < |x₂ - x₁| ∧ |x₂ - x₁| < 4 := hdiff_v
  have hx₃₁ : 0 < |x₃ - x₁| ∧ |x₃ - x₁| < 4 := by
    rw [abs_sub_comm]
    exact hdiff_u
  let δ₁ : E → ℤ := fun d => if d = e₁ then s₁ else 0
  let δ₂ : E → ℤ := fun d => if d = e₂ then s₂ else 0
  let δ₃ : E → ℤ := fun d => if d = e₃ then s₃ else 0
  let f' : E → ℤ := fun d => f d - x₁ * (δ₁ d + δ₂ d + δ₃ d)
  refine ⟨e₁, f', ?_, ?_, ?_⟩
  · dsimp only [f', δ₁, δ₂, δ₃, x₁]
    rw [if_pos rfl, if_neg he₁₂, if_neg he₁₃]
    have hs₁_sq : s₁ * s₁ = 1 := by dsimp only [s₁]; split_ifs <;> decide
    calc
      f e₁ - s₁ * f e₁ * (s₁ + 0 + 0) = f e₁ - (s₁ * s₁) * f e₁ := by ring
      _ = f e₁ - 1 * f e₁ := by rw [hs₁_sq]
      _ = 0 := by ring
  · intro d hd_ne₁
    by_cases hd₂ : d = e₂
    · subst d
      have hf'_e₂ : f' e₂ = s₂ * (x₂ - x₁) := by
        dsimp only [f', δ₁, δ₂, δ₃, x₂]
        rw [if_neg he₁₂.symm, if_pos rfl, if_neg he₂₃]
        have hs₂_sq : s₂ * s₂ = 1 := by dsimp only [s₂]; split_ifs <;> decide
        calc
          f e₂ - x₁ * (0 + s₂ + 0) = 1 * f e₂ - x₁ * s₂ := by ring
          _ = (s₂ * s₂) * f e₂ - x₁ * s₂ := by rw [← hs₂_sq]
          _ = s₂ * (s₂ * f e₂ - x₁) := by ring
      have hs₂_abs : |s₂| = 1 := by dsimp only [s₂]; split_ifs <;> decide
      rw [hf'_e₂, abs_mul, hs₂_abs, one_mul]
      exact hx₂₁
    · by_cases hd₃ : d = e₃
      · subst d
        have hf'_e₃ : f' e₃ = s₃ * (x₃ - x₁) := by
          dsimp only [f', δ₁, δ₂, δ₃, x₃]
          rw [if_neg he₁₃.symm, if_neg he₂₃.symm, if_pos rfl]
          have hs₃_sq : s₃ * s₃ = 1 := by dsimp only [s₃]; split_ifs <;> decide
          calc
            f e₃ - x₁ * (0 + 0 + s₃) = 1 * f e₃ - x₁ * s₃ := by ring
            _ = (s₃ * s₃) * f e₃ - x₁ * s₃ := by rw [← hs₃_sq]
            _ = s₃ * (s₃ * f e₃ - x₁) := by ring
        have hs₃_abs : |s₃| = 1 := by dsimp only [s₃]; split_ifs <;> decide
        rw [hf'_e₃, abs_mul, hs₃_abs, one_mul]
        exact hx₃₁
      · have hf'_d : f' d = f d := by
          dsimp only [f', δ₁, δ₂, δ₃]
          rw [if_neg hd_ne₁, if_neg hd₂, if_neg hd₃]
          ring
        rw [hf'_d]
        exact hf d
  · rw [isConservative_iff]
    intro z
    have hf_z : (∑ d : E,
        ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) * f d) = 0 :=
      (isConservative_iff V E src tgt f).mp hcons z
    have h₁ := dir_edge_net V E src tgt u v huv e₁ he₁ z
    have h₂ := dir_edge_net V E src tgt v w hvw e₂ he₂ z
    have h₃ := dir_edge_net V E src tgt w u huw.symm e₃ he₃ z
    have hexpand : (∑ d : E,
        ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) * f' d) =
      (∑ d : E,
        ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) * f d) -
      x₁ * ((∑ d : E,
          ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) * δ₁ d) +
        (∑ d : E,
          ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) * δ₂ d) +
        (∑ d : E,
          ((if tgt d = z then (1 : ℤ) else 0) - (if src d = z then (1 : ℤ) else 0)) * δ₃ d)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [f']
      ring
    rw [hexpand, hf_z]
    dsimp only [δ₁, δ₂, δ₃, s₁, s₂, s₃]
    rw [h₁, h₂, h₃]
    ring

/-- `3`-edge-coloring conjecture (`4`-flow form) for triangle-free connected simple cubic multigraphs containing a `4`-cycle. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    ¬ (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (underlying src tgt).CliqueFree 3 →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- `3`-edge-coloring conjecture (`4`-flow form) for connected simple cubic multigraphs of girth at least `5` (triangle-free and `4`-cycle-free). -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    ¬ (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ src e₁ ≠ tgt e₁ ∧
      ((src e₂ = src e₁ ∧ tgt e₂ = tgt e₁) ∨ (src e₂ = tgt e₁ ∧ tgt e₂ = src e₁))) →
    (underlying src tgt).CliqueFree 3 →
    ¬ (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
      (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧ (underlying src tgt).Adj d a) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

theorem main : H1 → H2 → OMA.R_opg_3_edge_coloring_conjecture_R1.H2 := by
  intro h1 h2 V E _ _ _ src tgt hconn hcard hdeg hnopar hex_flow
  by_cases hcf : (underlying src tgt).CliqueFree 3
  · by_cases hc4 : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ (underlying src tgt).Adj a b ∧
        (underlying src tgt).Adj b c ∧ (underlying src tgt).Adj c d ∧
        (underlying src tgt).Adj d a
    · exact h1 V E src tgt hconn hcard hdeg hnopar hcf hc4 hex_flow
    · exact h2 V E src tgt hconn hcard hdeg hnopar hcf hc4 hex_flow
  · rcases hex_flow with ⟨f, hf, hcons⟩
    exact triangle_case V E src tgt hdeg hcf f hf hcons

end OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1
