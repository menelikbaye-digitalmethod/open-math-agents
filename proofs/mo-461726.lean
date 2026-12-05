import OMAStatements.S_mo_461726

/-!
Proof of the existence claim: an explicit witness.

The 8 points have integer coordinates. Orientation determinants are computed in the integers
and checked by the kernel; a lemma transfers them to the real plane. The 28 edges are coloured by
the table `tbl` (the 5 classes are the 5 star forests).
-/

namespace OMA.P_mo_461726

open OMA.S_mo_461726

/-! ### Geometry: orientation determinant -/

/-- Twice the signed area of the triangle `A B C`. -/
def orient (A B C : ℝ × ℝ) : ℝ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

theorem not_collinear_of_orient (A B C : ℝ × ℝ) (h : orient A B C ≠ 0) :
    ¬ Collinear ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
  intro hc
  have hA : A ∈ ({A, B, C} : Set (ℝ × ℝ)) := by simp
  rw [collinear_iff_of_mem hA] at hc
  obtain ⟨v, hv⟩ := hc
  obtain ⟨r, hr⟩ := hv B (by simp)
  obtain ⟨s, hs⟩ := hv C (by simp)
  apply h
  have e1 : B.1 - A.1 = r * v.1 := by
    have := congrArg Prod.fst hr
    simp at this
    linarith
  have e2 : B.2 - A.2 = r * v.2 := by
    have := congrArg Prod.snd hr
    simp at this
    linarith
  have e3 : C.1 - A.1 = s * v.1 := by
    have := congrArg Prod.fst hs
    simp at this
    linarith
  have e4 : C.2 - A.2 = s * v.2 := by
    have := congrArg Prod.snd hs
    simp at this
    linarith
  unfold orient
  rw [e1, e2, e3, e4]
  ring

theorem orient_comb (A B C D : ℝ × ℝ) (s t : ℝ) (hst : s + t = 1) :
    orient A B (s • C + t • D) = s * orient A B C + t * orient A B D := by
  have ht : t = 1 - s := by linarith
  subst ht
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem aux_ne (s t u v : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h : 0 < u * v) :
    s * u + t * v ≠ 0 := by
  intro h0
  have hpos : 0 < s ∨ 0 < t := by
    by_contra hh
    rw [not_or, not_lt, not_lt] at hh
    linarith [hh.1, hh.2]
  rcases mul_pos_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rcases hpos with hs' | ht'
    · nlinarith [mul_pos hs' hu, mul_nonneg ht hv.le]
    · nlinarith [mul_pos ht' hv, mul_nonneg hs hu.le]
  · rcases hpos with hs' | ht'
    · nlinarith [mul_pos hs' (neg_pos.2 hu), mul_nonneg ht (neg_nonneg.2 hv.le)]
    · nlinarith [mul_pos ht' (neg_pos.2 hv), mul_nonneg hs (neg_nonneg.2 hu.le)]

/-- If `C` and `D` lie strictly on the same side of the line `A B`, the segments `A B` and
`C D` are disjoint. -/
theorem disjoint_of_same_side (A B C D : ℝ × ℝ) (h : 0 < orient A B C * orient A B D) :
    Disjoint (segment ℝ A B) (segment ℝ C D) := by
  rw [Set.disjoint_left]
  rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨s, t, hs, ht, hst, hz⟩
  have e1 : orient A B (a • A + b • B) = 0 := by
    rw [orient_comb A B A B a b hab]
    simp only [orient]
    ring
  have e2 := orient_comb A B C D s t hst
  rw [hz, e1] at e2
  exact aux_ne s t (orient A B C) (orient A B D) hs ht hst h e2.symm

/-! ### Integer points and the transfer to the real plane -/

/-- The integer point as a point of the real plane. -/
def ip (z : ℤ × ℤ) : ℝ × ℝ := ((z.1 : ℝ), (z.2 : ℝ))

/-- The orientation determinant over the integers. -/
def orientZ (A B C : ℤ × ℤ) : ℤ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

theorem orient_ip (A B C : ℤ × ℤ) :
    orient (ip A) (ip B) (ip C) = (orientZ A B C : ℝ) := by
  simp only [orient, ip, orientZ]
  push_cast
  ring

/-! ### The witness -/

def ptsL : List (ℤ × ℤ) :=
  [(49, 9), (52, 19), (11, 40), (54, 0), (31, 26), (24, 33), (38, 18), (7, 43)]

def pts (i : Fin 8) : ℤ × ℤ := ptsL.getD i.val (0, 0)

/-- The 8 points in the real plane. -/
def pt (i : Fin 8) : ℝ × ℝ := ip (pts i)

/-- Symmetric table of the colour (class number) of each edge; the diagonal is not used. -/
def tbl : List (List ℕ) :=
  [[0, 0, 1, 1, 4, 3, 2, 1],
   [0, 0, 0, 3, 4, 1, 2, 0],
   [1, 0, 0, 4, 3, 4, 2, 4],
   [1, 3, 4, 0, 0, 0, 0, 2],
   [4, 4, 3, 0, 0, 1, 4, 2],
   [3, 1, 4, 0, 1, 0, 1, 2],
   [2, 2, 2, 0, 4, 1, 0, 3],
   [1, 0, 4, 2, 2, 2, 3, 0]]

def colN (i j : Fin 8) : ℕ := (tbl.getD i.val []).getD j.val 0

def col (i j : Fin 8) : Fin 5 := ⟨colN i j % 5, Nat.mod_lt _ (by norm_num)⟩

/-! ### Finite checks, run by the kernel -/

theorem col_symm : ∀ i j : Fin 8, col i j = col j i := by decide +kernel

theorem gp_check : ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k →
    orientZ (pts i) (pts j) (pts k) ≠ 0 := by decide +kernel

theorem leaf_check : ∀ u w : Fin 8, u ≠ w →
    (∀ x : Fin 8, x ≠ u → col u x = col u w → x = w) ∨
    (∀ x : Fin 8, x ≠ w → col w x = col u w → x = u) := by decide +kernel

theorem side_check : ∀ a b c d : Fin 8, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    col a b = col c d →
    0 < orientZ (pts a) (pts b) (pts c) * orientZ (pts a) (pts b) (pts d) ∨
    0 < orientZ (pts c) (pts d) (pts a) * orientZ (pts c) (pts d) (pts b) := by decide +kernel

/-! ### Controls -/

/-! ### The graphs of the five classes -/

def G (k : Fin 5) : SimpleGraph (Fin 8) := SimpleGraph.fromRel (fun i j => col i j = k)

theorem G_adj (k : Fin 5) (i j : Fin 8) : (G k).Adj i j ↔ i ≠ j ∧ col i j = k := by
  unfold G
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, h1 | h2⟩
    · exact ⟨h, h1⟩
    · exact ⟨h, by rw [col_symm]; exact h2⟩
  · rintro ⟨h, h1⟩
    exact ⟨h, Or.inl h1⟩

theorem part_ok (i j : Fin 8) (h : i ≠ j) : ∃! k, (G k).Adj i j :=
  ⟨col i j, (G_adj _ _ _).2 ⟨h, rfl⟩, fun _ hk => ((G_adj _ _ _).1 hk).2.symm⟩

theorem gp : GeneralPosition pt := by
  intro i j k hij hik hjk
  apply not_collinear_of_orient
  have h1 : orient (pt i) (pt j) (pt k) = (orientZ (pts i) (pts j) (pts k) : ℝ) :=
    orient_ip _ _ _
  rw [h1]
  exact Int.cast_ne_zero.mpr (gp_check i j k hij hik hjk)

theorem plane_ok (k : Fin 5) : IsPlane pt (G k) := by
  intro a b c d hab hcd hac had hbc hbd
  rw [G_adj] at hab hcd
  have hk : col a b = col c d := hab.2.trans hcd.2.symm
  rcases side_check a b c d hab.1 hcd.1 hac had hbc hbd hk with h | h
  · apply disjoint_of_same_side
    show 0 < orient (ip (pts a)) (ip (pts b)) (ip (pts c)) *
      orient (ip (pts a)) (ip (pts b)) (ip (pts d))
    rw [orient_ip, orient_ip, ← Int.cast_mul]
    exact_mod_cast h
  · apply Disjoint.symm
    apply disjoint_of_same_side
    show 0 < orient (ip (pts c)) (ip (pts d)) (ip (pts a)) *
      orient (ip (pts c)) (ip (pts d)) (ip (pts b))
    rw [orient_ip, orient_ip, ← Int.cast_mul]
    exact_mod_cast h

/-! ### Star forests: every edge has an endpoint whose only neighbour is the other endpoint -/

theorem closed_walk (H : SimpleGraph (Fin 8)) (S : Fin 8 → Prop)
    (hS : ∀ a b, S a → H.Adj a b → S b) :
    ∀ {a b : Fin 8}, H.Walk a b → S a → S b := by
  intro a b p
  induction p with
  | nil => exact id
  | cons h p ih => exact fun ha => ih (hS _ _ ha h)

theorem star_of_leaf (H : SimpleGraph (Fin 8))
    (hleaf : ∀ u w, H.Adj u w → (∀ x, H.Adj u x → x = w) ∨ (∀ x, H.Adj w x → x = u)) :
    IsStarForest H := by
  intro C
  refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) C
  have key : ∃ c, H.Reachable x c ∧ (x = c ∨ H.Adj c x) ∧
      ∀ z, H.Adj c z → ∀ t, H.Adj z t → t = c := by
    by_cases hx : ∃ y, H.Adj x y
    · obtain ⟨y, hy⟩ := hx
      rcases hleaf x y hy with h1 | h2
      · refine ⟨y, hy.reachable, Or.inr hy.symm, ?_⟩
        intro z hz t hzt
        by_cases hzx : z = x
        · rw [hzx] at hzt
          exact h1 t hzt
        · rcases hleaf y z hz with h3 | h4
          · exact absurd (h3 x hy.symm).symm hzx
          · exact h4 t hzt
      · refine ⟨x, SimpleGraph.Reachable.refl x, Or.inl rfl, ?_⟩
        intro z hz t hzt
        by_cases hzy : z = y
        · rw [hzy] at hzt
          exact h2 t hzt
        · rcases hleaf x z hz with h3 | h4
          · exact absurd (h3 y hy).symm hzy
          · exact h4 t hzt
    · rw [not_exists] at hx
      exact ⟨x, SimpleGraph.Reachable.refl x, Or.inl rfl, fun z hz => absurd hz (hx z)⟩
  obtain ⟨c, hxc, hxc2, hc⟩ := key
  have hS : ∀ a b, (a = c ∨ H.Adj c a) → H.Adj a b → (b = c ∨ H.Adj c b) := by
    intro a b ha hab
    rcases ha with ha | ha
    · rw [ha] at hab
      exact Or.inr hab
    · exact Or.inl (hc a ha b hab)
  refine ⟨c, ?_, ?_⟩
  · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
      (SimpleGraph.ConnectedComponent.eq.2 hxc.symm)
  · intro u hu w _ huw
    have hu' : H.Reachable x u :=
      (SimpleGraph.ConnectedComponent.eq.1 ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hu)).symm
    obtain ⟨p⟩ := hu'
    have hmem : u = c ∨ H.Adj c u := closed_walk H (fun u => u = c ∨ H.Adj c u) hS p hxc2
    rcases hmem with h | h
    · exact Or.inl h
    · exact Or.inr (hc u h w huw)

theorem star_ok (k : Fin 5) : IsStarForest (G k) := by
  apply star_of_leaf
  intro u w huw
  rw [G_adj] at huw
  rcases leaf_check u w huw.1 with h | h
  · left
    intro x hx
    rw [G_adj] at hx
    exact h x hx.1.symm (hx.2.trans huw.2.symm)
  · right
    intro x hx
    rw [G_adj] at hx
    exact h x hx.1.symm (hx.2.trans huw.2.symm)

/-! ### Controls on the definitions of the statement -/

/-- Converse of `star_of_leaf`: in a star forest every edge has an endpoint whose only neighbour
is the other endpoint. So `IsStarForest` is exactly the condition that every edge has a pendant
endpoint. -/
theorem leaf_of_star (H : SimpleGraph (Fin 8)) (hH : IsStarForest H) (u w : Fin 8)
    (huw : H.Adj u w) :
    (∀ x, H.Adj u x → x = w) ∨ (∀ x, H.Adj w x → x = u) := by
  obtain ⟨c, _, hall⟩ := hH (H.connectedComponentMk u)
  have hu : u ∈ (H.connectedComponentMk u).supp := rfl
  have hw : w ∈ (H.connectedComponentMk u).supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
      (SimpleGraph.ConnectedComponent.eq.2 huw.symm.reachable)
  have hne : u ≠ w := huw.ne
  rcases hall u hu w hw huw with h | h
  · right
    intro x hx
    have hxs : x ∈ (H.connectedComponentMk u).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hx).1 hw
    rcases hall w hw x hxs hx with h' | h'
    · exact absurd (h'.trans h.symm) hne.symm
    · exact h'.trans h.symm
  · left
    intro x hx
    have hxs : x ∈ (H.connectedComponentMk u).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ hx).1 hu
    rcases hall u hu x hxs hx with h' | h'
    · exact absurd (h'.trans h.symm) hne
    · exact h'.trans h.symm

end OMA.P_mo_461726

theorem OMA.solution : type_of% @OMA.S_mo_461726.main :=
  ⟨OMA.P_mo_461726.pt, OMA.P_mo_461726.gp, OMA.P_mo_461726.G, OMA.P_mo_461726.part_ok,
    fun k => ⟨OMA.P_mo_461726.star_ok k, OMA.P_mo_461726.plane_ok k⟩⟩
