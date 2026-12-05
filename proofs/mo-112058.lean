import OMAStatements.S_mo_112058
import Mathlib

open Classical in
theorem OMA.S_mo_112058.ncard_sum {V : Type*} [Fintype V] (s : Set V) :
    (s.ncard : ℤ) = ∑ v, if v ∈ s then (1 : ℤ) else 0 := by
  classical
  rw [Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2
  ext v; simp

open Classical in
theorem OMA.S_mo_112058.lower {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V)
    (h : G.IsBipartiteWith A B) (hU : A ∪ B = Set.univ) (X : Set V) (hX : X ⊆ A) :
    ((X.ncard : ℤ) - ((OMA.S_mo_112058.Gam G X).ncard : ℤ)) * 2 + (B.ncard : ℤ) - A.ncard
      ∈ OMA.S_mo_112058.defVals' G := by
  classical
  set Γ := OMA.S_mo_112058.Gam G X with hΓ
  have hΓB : Γ ⊆ B := by
    rintro w ⟨x, hx, hxw⟩
    exact h.mem_of_mem_adj (hX hx) hxw
  have hdis := h.disjoint
  set S : Set V := (A \ X) ∪ Γ with hS
  refine ⟨S, ?_⟩
  -- the induced graph has no edges
  have hbot : ∀ a b : ↥Sᶜ, ¬ (G.induce Sᶜ).Adj a b := by
    intro a b hab
    have hab' : G.Adj a.1 b.1 := hab
    have ha := a.2; have hb := b.2
    simp only [Set.mem_compl_iff, hS, Set.mem_union, Set.mem_diff, not_or, not_and, not_not] at ha hb
    rcases h.mem_of_adj hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hb.2 ⟨a.1, ha.1 h1, hab'⟩
    · exact ha.2 ⟨b.1, hb.1 h2, hab'.symm⟩
  have hreach : ∀ a b : ↥Sᶜ, (G.induce Sᶜ).Reachable a b → a = b := by
    intro a b ⟨p⟩
    cases p with
    | nil => rfl
    | cons hh _ => exact absurd hh (hbot _ _)
  have hodd : ((G.induce Sᶜ).oddComponents).ncard = Sᶜ.ncard := by
    have h1 : (G.induce Sᶜ).oddComponents = Set.univ := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      induction c using SimpleGraph.ConnectedComponent.ind with | h a => ?_
      have : ((G.induce Sᶜ).connectedComponentMk a).supp = {a} := by
        ext b
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff,
          SimpleGraph.ConnectedComponent.eq]
        exact ⟨fun hr => (hreach _ _ hr), fun e => e ▸ SimpleGraph.Reachable.refl _⟩
      rw [this, Set.ncard_singleton]; exact odd_one
    rw [h1, Set.ncard_univ, ← Nat.card_coe_set_eq]
    apply Nat.card_congr
    refine (Equiv.ofBijective (G.induce Sᶜ).connectedComponentMk ⟨?_, ?_⟩).symm
    · intro a b e
      exact hreach _ _ (SimpleGraph.ConnectedComponent.eq.mp e)
    · intro c; exact c.exists_rep
  rw [hodd, OMA.S_mo_112058.ncard_sum X, OMA.S_mo_112058.ncard_sum Sᶜ, OMA.S_mo_112058.ncard_sum S,
    OMA.S_mo_112058.ncard_sum Γ, OMA.S_mo_112058.ncard_sum B, OMA.S_mo_112058.ncard_sum A,
    ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hv : v ∈ A ∪ B := hU ▸ Set.mem_univ v
  have hAB : v ∈ A → v ∉ B := fun ha hb => Set.disjoint_left.mp hdis ha hb
  have h1 := @hX v
  have h2 := @hΓB v
  simp only [hS, Set.mem_compl_iff, Set.mem_union, Set.mem_diff] at hv ⊢
  by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases x : v ∈ X <;> by_cases g : v ∈ Γ <;>
    simp_all

open Classical in
theorem OMA.S_mo_112058.upper {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Set V)
    (h : G.IsBipartiteWith A B) (hU : A ∪ B = Set.univ) (S : Set V) :
    ∃ X ⊆ A, (((G.induce Sᶜ).oddComponents).ncard : ℤ) - (S.ncard : ℤ) ≤
      ((X.ncard : ℤ) - ((OMA.S_mo_112058.Gam G X).ncard : ℤ)) * 2 + (B.ncard : ℤ) - A.ncard := by
  classical
  set H := G.induce Sᶜ with hH
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let f : V → ℤ := fun v => if v ∈ A then 1 else -1
  let D : H.ConnectedComponent → ℤ := fun c =>
    ∑ t : {t : ↥Sᶜ // H.connectedComponentMk t = c}, f t.1.1
  let κ : V → ℤ := fun v => if hv : v ∈ Sᶜ then D (H.connectedComponentMk ⟨v, hv⟩) else 0
  let X : Set V := {v | v ∈ A ∧ v ∉ S ∧ 0 < κ v}
  let Y : Set V := {v | v ∈ B ∧ v ∉ S ∧ 0 < κ v}
  have hdis := h.disjoint
  refine ⟨X, fun v hv => hv.1, ?_⟩
  -- Gamma X is covered
  have hΓ : OMA.S_mo_112058.Gam G X ⊆ (B ∩ S) ∪ Y := by
    rintro w ⟨x, ⟨hxA, hxS, hxk⟩, hxw⟩
    have hwB : w ∈ B := h.mem_of_mem_adj hxA hxw
    by_cases hwS : w ∈ S
    · exact Or.inl ⟨hwB, hwS⟩
    · refine Or.inr ⟨hwB, hwS, ?_⟩
      have hx' : x ∈ Sᶜ := hxS
      have hw' : w ∈ Sᶜ := hwS
      have hadj : H.Adj ⟨x, hx'⟩ ⟨w, hw'⟩ := hxw
      have := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      simp only [κ, dif_pos hx', dif_pos hw'] at hxk ⊢
      rw [← this]; exact hxk
  have hΓle : ((OMA.S_mo_112058.Gam G X).ncard : ℤ) ≤ ((B ∩ S).ncard : ℤ) + (Y.ncard : ℤ) := by
    have := (Set.ncard_le_ncard hΓ).trans (Set.ncard_union_le _ _)
    exact_mod_cast this
  -- parity of D
  have hpar : ∀ c : H.ConnectedComponent, Odd c.supp.ncard → D c ≠ 0 := by
    intro c hc
    have hcard : c.supp.ncard = Fintype.card {t : ↥Sᶜ // H.connectedComponentMk t = c} := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight
        (fun t => SimpleGraph.ConnectedComponent.mem_supp_iff c t))
    have hD : D c = (c.supp.ncard : ℤ) -
        2 * ∑ t : {t : ↥Sᶜ // H.connectedComponentMk t = c}, (if t.1.1 ∈ A then (0 : ℤ) else 1) := by
      rw [hcard, Finset.mul_sum]
      simp only [D, Fintype.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      simp only [f]; split_ifs <;> norm_num
    obtain ⟨j, hj⟩ := hc
    intro h0
    rw [hD, hj] at h0
    push_cast at h0
    omega
  -- odd count bounded by Q
  let q : V → ℤ := fun v => if v ∈ S then 0 else (if 0 < κ v then f v else - f v)
  have hQ : (((G.induce Sᶜ).oddComponents).ncard : ℤ) ≤ ∑ v, q v := by
    let g : ↥Sᶜ → ℤ := fun t => if 0 < D (H.connectedComponentMk t) then f t.1 else - f t.1
    have e1 : ∑ v, q v = ∑ t, g t := by
      have h1 : ∀ t : ↥Sᶜ, g t = q t.1 := by
        intro t
        simp only [q, g, κ, dif_pos t.2, if_neg (show t.1 ∉ S from t.2)]
      rw [Finset.sum_congr rfl (fun t _ => h1 t),
        ← Finset.sum_subtype (Finset.univ.filter (· ∈ Sᶜ)) (by simp) q, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ S <;> simp [q, hv]
    have e2 : ∑ t, g t = ∑ c, (if 0 < D c then D c else - D c) := by
      rw [← Fintype.sum_fiberwise H.connectedComponentMk g]
      apply Finset.sum_congr rfl
      intro c _
      have : ∀ t : {t : ↥Sᶜ // H.connectedComponentMk t = c},
          g t.1 = if 0 < D c then f t.1.1 else - f t.1.1 := by
        intro t; simp only [g, t.2]
      rw [Finset.sum_congr rfl (fun t _ => this t)]
      split_ifs <;> simp [D]
    rw [e1, e2, OMA.S_mo_112058.ncard_sum]
    push_cast
    apply Finset.sum_le_sum
    intro c _
    have := hpar c
    by_cases hc : c ∈ (G.induce Sᶜ).oddComponents
    · have h0 := this hc
      rw [if_pos hc]
      split_ifs with hp <;> omega
    · rw [if_neg hc]
      split_ifs with hp <;> omega
  have key : ∑ v, q v - (S.ncard : ℤ) ≤
      ((X.ncard : ℤ) - (((B ∩ S).ncard : ℤ) + (Y.ncard : ℤ))) * 2 + (B.ncard : ℤ) - A.ncard := by
    rw [OMA.S_mo_112058.ncard_sum X, OMA.S_mo_112058.ncard_sum (B ∩ S),
      OMA.S_mo_112058.ncard_sum Y, OMA.S_mo_112058.ncard_sum S, OMA.S_mo_112058.ncard_sum B,
      OMA.S_mo_112058.ncard_sum A, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro v _
    have hv : v ∈ A ∪ B := hU ▸ Set.mem_univ v
    have hAB : v ∈ A → v ∉ B := fun ha hb => Set.disjoint_left.mp hdis ha hb
    simp only [q, f, X, Y, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_union] at hv ⊢
    by_cases a : v ∈ A <;> by_cases b : v ∈ B <;> by_cases s : v ∈ S <;> by_cases k : 0 < κ v <;>
      simp [a, b, s, k] <;> first | exact hAB a b | (rcases hv with hv | hv <;> contradiction)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_112058.main := by
  intro V _ G A B h hU d d' hd hd'
  have _inst : Fintype V := Fintype.ofFinite V
  obtain ⟨⟨X, hXA, rfl⟩, hdmax⟩ := hd
  obtain ⟨⟨S, rfl⟩, hd'max⟩ := hd'
  apply le_antisymm
  · obtain ⟨Y, hY, hle⟩ := OMA.S_mo_112058.upper G A B h hU S
    have := hdmax ⟨Y, hY, rfl⟩
    linarith
  · have := hd'max (OMA.S_mo_112058.lower G A B h hU X hXA)
    linarith
