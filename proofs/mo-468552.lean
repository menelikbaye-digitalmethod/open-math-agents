import OMAStatements.S_mo_468552

namespace OMA.S_mo_468552.Pf

open OMA.S_mo_468552 Configuration Configuration.Nondegenerate

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

theorem line_eq {p q : P} {m n : L} (hpq : p ≠ q) (hpm : p ∈ m) (hqm : q ∈ m) (hpn : p ∈ n)
    (hqn : q ∈ n) : m = n :=
  (eq_or_eq hpm hqm hpn hqn).resolve_left hpq

theorem pt_eq {p q : P} {m n : L} (hmn : m ≠ n) (hpm : p ∈ m) (hqm : q ∈ m) (hpn : p ∈ n)
    (hqn : q ∈ n) : p = q :=
  (eq_or_eq hpm hqm hpn hqn).resolve_right hmn

omit [ProjectivePlane P L] in
theorem ne_of_mem {p q : P} {n : L} (hp : p ∈ n) (hq : q ∉ n) : p ≠ q := fun h => hq (h ▸ hp)

omit [ProjectivePlane P L] in
theorem lne_of_mem {p : P} {m n : L} (hp : p ∈ m) (hq : p ∉ n) : m ≠ n := fun h => hq (h ▸ hp)

theorem persp_spec (o : P) {l l' : L} (hl : o ∉ l) (hl' : o ∉ l') (x : {p : P // p ∈ l}) :
    ∃ n : L, o ∈ n ∧ x.1 ∈ n ∧ (persp o hl hl' x).1 ∈ n := by
  unfold persp
  exact ⟨_, (HasLines.mkLine_ax _).1, (HasLines.mkLine_ax _).2, (HasPoints.mkPoint_ax _).2⟩

theorem persp_eq (o : P) {l l' : L} (hl : o ∉ l) (hl' : o ∉ l') (x : {p : P // p ∈ l}) {y : P}
    {n : L} (hon : o ∈ n) (hxn : x.1 ∈ n) (hyn : y ∈ n) (hy : y ∈ l') :
    persp o hl hl' x = ⟨y, hy⟩ := by
  obtain ⟨n', ho', hx', hz'⟩ := persp_spec o hl hl' x
  have hnn : n' = n := line_eq (ne_of_mem x.2 hl).symm ho' hx' hon hxn
  subst hnn
  exact Subtype.ext (pt_eq (lne_of_mem hon hl').symm (persp o hl hl' x).2 hy hz' hyn)

theorem three_of_centre {o : P} {k n1 n2 n3 : L} (hok : o ∉ k) (h1 : o ∈ n1) (h2 : o ∈ n2)
    (h3 : o ∈ n3) (h12 : n1 ≠ n2) (h13 : n1 ≠ n3) (h23 : n2 ≠ n3) :
    ∃ z1 z2 z3 : P, z1 ∈ k ∧ z2 ∈ k ∧ z3 ∈ k ∧ z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 := by
  have key : ∀ {n n' : L}, o ∈ n → o ∈ n' → n ≠ n' → ∀ (hn : k ≠ n) (hn' : k ≠ n'),
      HasPoints.mkPoint (P := P) hn ≠ HasPoints.mkPoint (P := P) hn' := by
    intro n n' ho ho' hnn' hn hn' h
    have a := HasPoints.mkPoint_ax (P := P) hn
    have b := HasPoints.mkPoint_ax (P := P) hn'
    rw [← h] at b
    have e : o = HasPoints.mkPoint (P := P) hn := pt_eq hnn' ho a.2 ho' b.2
    exact hok (e ▸ a.1)
  exact ⟨_, _, _, (HasPoints.mkPoint_ax (P := P) (lne_of_mem h1 hok).symm).1,
    (HasPoints.mkPoint_ax (P := P) (lne_of_mem h2 hok).symm).1,
    (HasPoints.mkPoint_ax (P := P) (lne_of_mem h3 hok).symm).1,
    key h1 h2 h12 _ _, key h1 h3 h13 _ _, key h2 h3 h23 _ _⟩

theorem three_points (k : L) :
    ∃ z1 z2 z3 : P, z1 ∈ k ∧ z2 ∈ k ∧ z3 ∈ k ∧ z1 ≠ z2 ∧ z1 ≠ z3 ∧ z2 ≠ z3 := by
  obtain ⟨p1, p2, p3, l1, l2, l3, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  have hp12 : p1 ≠ p2 := (ne_of_mem h22 h12).symm
  have hp23 : p2 ≠ p3 := ne_of_mem h23 h33
  have hp13 : p1 ≠ p3 := (ne_of_mem h32 h12).symm
  obtain ⟨m12, hm1, hm2⟩ : ∃ n : L, p1 ∈ n ∧ p2 ∈ n := ⟨_, HasLines.mkLine_ax (L := L) hp12⟩
  by_cases hk2 : p2 ∈ k
  · obtain ⟨p4, h41, h43⟩ : ∃ p : P, p ∈ l1 ∧ p ∈ l3 :=
      ⟨_, HasPoints.mkPoint_ax (P := P) (lne_of_mem h23 h21).symm⟩
    by_cases hk4 : p4 ∈ k
    · have hkl3 : k = l3 := line_eq (ne_of_mem h41 h21).symm hk2 hk4 h23 h43
      subst hkl3
      obtain ⟨r, hr1, hr2⟩ : ∃ p : P, p ∈ l1 ∧ p ∈ l2 :=
        ⟨_, HasPoints.mkPoint_ax (P := P) (lne_of_mem h22 h21).symm⟩
      have hp1r : p1 ≠ r := (ne_of_mem hr2 h12).symm
      obtain ⟨m13, hn1, hn3⟩ : ∃ n : L, p1 ∈ n ∧ p3 ∈ n := ⟨_, HasLines.mkLine_ax (L := L) hp13⟩
      obtain ⟨m1r, hq1, hqr⟩ : ∃ n : L, p1 ∈ n ∧ r ∈ n := ⟨_, HasLines.mkLine_ax (L := L) hp1r⟩
      refine three_of_centre h13 hm1 hn1 hq1 ?_ ?_ ?_
      · intro h
        subst h
        exact h12 (line_eq hp23 hm2 hn3 h22 h32 ▸ hm1)
      · intro h
        subst h
        exact h12 (line_eq (ne_of_mem hr1 h21).symm hm2 hqr h22 hr2 ▸ hm1)
      · intro h
        subst h
        exact h12 (line_eq (ne_of_mem hr1 h31).symm hn3 hqr h32 hr2 ▸ hn1)
    · obtain ⟨m43, hk4', hk3'⟩ : ∃ n : L, p4 ∈ n ∧ p3 ∈ n :=
        ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem h43 h33)⟩
      exact three_of_centre hk4 h41 h43 hk4' (lne_of_mem h23 h21).symm
        (lne_of_mem hk3' h31).symm (lne_of_mem hk3' h33).symm
  · exact three_of_centre hk2 h22 h23 hm2 (lne_of_mem h32 h33) (lne_of_mem hm1 h12).symm
      (lne_of_mem hm1 h13).symm

theorem third_point (k : L) (x y : P) : ∃ z : P, z ∈ k ∧ z ≠ x ∧ z ≠ y := by
  obtain ⟨z1, z2, z3, h1, h2, h3, h12, h13, h23⟩ := three_points (P := P) k
  by_cases a1 : z1 ≠ x ∧ z1 ≠ y
  · exact ⟨z1, h1, a1⟩
  by_cases a2 : z2 ≠ x ∧ z2 ≠ y
  · exact ⟨z2, h2, a2⟩
  refine ⟨z3, h3, ?_⟩
  grind

theorem swap4 (l : L) (A B C D : P) (hA : A ∈ l) (hB : B ∈ l) (hC : C ∈ l) (hD : D ∈ l)
    (_hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (_hCD : C ≠ D) :
    ∃ f : {p : P // p ∈ l} → {p : P // p ∈ l}, IsProjectivity f ∧
      f ⟨A, hA⟩ = ⟨B, hB⟩ ∧ f ⟨B, hB⟩ = ⟨A, hA⟩ ∧ f ⟨C, hC⟩ = ⟨D, hD⟩ ∧
        f ⟨D, hD⟩ = ⟨C, hC⟩ := by
  obtain ⟨Q, hQl⟩ := exists_point (P := P) l
  obtain ⟨qa, hQqa, hAqa⟩ : ∃ n : L, Q ∈ n ∧ A ∈ n :=
    ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem hA hQl).symm⟩
  obtain ⟨qb, hQqb, hBqb⟩ : ∃ n : L, Q ∈ n ∧ B ∈ n :=
    ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem hB hQl).symm⟩
  obtain ⟨qc, hQqc, hCqc⟩ : ∃ n : L, Q ∈ n ∧ C ∈ n :=
    ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem hC hQl).symm⟩
  obtain ⟨qd, hQqd, hDqd⟩ : ∃ n : L, Q ∈ n ∧ D ∈ n :=
    ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem hD hQl).symm⟩
  have hqal : qa ≠ l := lne_of_mem hQqa hQl
  have hqbl : qb ≠ l := lne_of_mem hQqb hQl
  have hqdl : qd ≠ l := lne_of_mem hQqd hQl
  obtain ⟨S, hSqa, hSQ, hSA⟩ := third_point qa Q A
  have hSl : S ∉ l := fun h => hSA (pt_eq hqal hSqa hAqa h hA)
  obtain ⟨m, hCm, hSm⟩ : ∃ n : L, C ∈ n ∧ S ∈ n :=
    ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem hC hSl)⟩
  have hml : m ≠ l := lne_of_mem hSm hSl
  have hQm : Q ∉ m := by
    intro h
    have e : m = qa := line_eq hSQ.symm h hSm hQqa hSqa
    rw [e] at hCm
    exact hAC (pt_eq hqal hAqa hCm hA hC)
  have hAm : A ∉ m := fun h => hAC (pt_eq hml h hCm hA hC)
  have hAqd : A ∉ qd := fun h => hAD (pt_eq hqdl h hDqd hA hD)
  obtain ⟨x, hx⟩ : ∃ x, persp Q hQl hQm ⟨B, hB⟩ = x := ⟨_, rfl⟩
  have hRm : x.1 ∈ m := x.2
  have hRqb : x.1 ∈ qb := by
    obtain ⟨n, hQn, hBn, hRn⟩ := persp_spec Q hQl hQm ⟨B, hB⟩
    rw [hx] at hRn
    exact line_eq (ne_of_mem hB hQl).symm hQn hBn hQqb hBqb ▸ hRn
  have hqbqd : qb ≠ qd := fun h => hBD (pt_eq hqbl hBqb (h ▸ hDqd) hB hD)
  have hRqd : x.1 ∉ qd := fun h => ne_of_mem hRm hQm (pt_eq hqbqd hRqb hQqb h hQqd)
  have hRl : x.1 ∉ l := by
    intro h
    have e : x.1 = C := pt_eq hml hRm hCm h hC
    rw [e] at hRqb
    exact hBC (pt_eq hqbl hBqb hRqb hB hC)
  obtain ⟨w, hw⟩ : ∃ w, persp Q hQl hQm ⟨D, hD⟩ = w := ⟨_, rfl⟩
  have hWm : w.1 ∈ m := w.2
  have hWqd : w.1 ∈ qd := by
    obtain ⟨n, hQn, hDn, hWn⟩ := persp_spec Q hQl hQm ⟨D, hD⟩
    rw [hw] at hWn
    exact line_eq (ne_of_mem hD hQl).symm hQn hDn hQqd hDqd ▸ hWn
  obtain ⟨aw, hAaw, hWaw⟩ : ∃ n : L, A ∈ n ∧ w.1 ∈ n :=
    ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem hWm hAm).symm⟩
  obtain ⟨rd, hRrd, hDrd⟩ : ∃ n : L, x.1 ∈ n ∧ D ∈ n :=
    ⟨_, HasLines.mkLine_ax (L := L) (ne_of_mem hD hRl).symm⟩
  refine ⟨persp x.1 hRqd hRl ∘ persp A hAm hAqd ∘ persp Q hQl hQm,
    IsProjectivity.comp (IsProjectivity.comp (IsProjectivity.of_persp _ _ _)
      (IsProjectivity.of_persp _ _ _)) (IsProjectivity.of_persp _ _ _), ?_, ?_, ?_, ?_⟩
  · show persp x.1 hRqd hRl (persp A hAm hAqd (persp Q hQl hQm ⟨A, hA⟩)) = _
    rw [persp_eq Q hQl hQm ⟨A, hA⟩ hQqa hAqa hSqa hSm,
      persp_eq A hAm hAqd ⟨S, hSm⟩ hAqa hSqa hQqa hQqd,
      persp_eq x.1 hRqd hRl ⟨Q, hQqd⟩ hRqb hQqb hBqb hB]
  · show persp x.1 hRqd hRl (persp A hAm hAqd (persp Q hQl hQm ⟨B, hB⟩)) = _
    rw [hx]
    obtain ⟨n2, hAn2, hRn2, hTn2⟩ := persp_spec A hAm hAqd x
    exact persp_eq x.1 hRqd hRl _ hRn2 hTn2 hAn2 hA
  · show persp x.1 hRqd hRl (persp A hAm hAqd (persp Q hQl hQm ⟨C, hC⟩)) = _
    rw [persp_eq Q hQl hQm ⟨C, hC⟩ hQqc hCqc hCqc hCm,
      persp_eq A hAm hAqd ⟨C, hCm⟩ hA hC hD hDqd,
      persp_eq x.1 hRqd hRl ⟨D, hDqd⟩ hRrd hDrd hDrd hD]
  · show persp x.1 hRqd hRl (persp A hAm hAqd (persp Q hQl hQm ⟨D, hD⟩)) = _
    rw [hw, persp_eq A hAm hAqd w hAaw hWaw hWaw hWqd,
      persp_eq x.1 hRqd hRl ⟨w.1, hWqd⟩ hRm hWm hCm hC]

end OMA.S_mo_468552.Pf

theorem OMA.solution : type_of% @OMA.S_mo_468552.main := by
  intro P L _ _ l a b c d ha hb hc hd hab hac had hbc hbd hcd
  obtain ⟨f, hf, h1, h2, h3, h4⟩ :=
    OMA.S_mo_468552.Pf.swap4 l a d b c ha hd hb hc had hab hac hbd.symm hcd.symm hbc
  exact ⟨f, hf, h1, h3, h4, h2⟩
