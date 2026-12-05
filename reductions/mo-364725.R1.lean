import OMAStatements.S_mo_364725

/-!
# Completing the edge skeleton of an acyclic complex

Attaching the missing edge of a two-edge path together with its triangle preserves
the dimension and integral acyclicity. A maximal extension of this kind has transitive
adjacency. Reduced acyclicity in degree zero then forces every pair of vertices to span
an edge. This proves the requested extension in dimensions one and two.

In higher dimensions H1 asks for completion through codimension two, starting from
a complete edge skeleton. H2 asks for the final completion in codimension one.
-/

namespace OMA.R_mo_364725_R1

open OMA.S_mo_364725

/-- Complete the next lower skeleton in dimensions at least four. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 4 ≤ n → IsComplex X → HasDim X n →
    (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Finset (Fin m), s.card = 2 → s ∈ X) →
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n - 1 → s ∈ Y

/-- Complete the codimension-one skeleton when the codimension-two skeleton is present. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 3 ≤ n → IsComplex X → HasDim X n →
    (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Finset (Fin m), s.card = n - 1 → s ∈ X) →
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n → s ∈ Y

theorem dimension_one {m : ℕ} (X : Finset (Finset (Fin m)))
    (hX : IsComplex X) (hd : HasDim X 1) (hv : ∀ v : Fin m, {v} ∈ X)
    (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y 1 ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = 1 → s ∈ Y := by
  refine ⟨X, Finset.Subset.rfl, hX, hd, ha, ?_⟩
  intro s hs
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
  exact hv v

theorem bd_add_mul {m : ℕ} (c d : Finset (Fin m) → ℤ) (a : ℤ) (s : Finset (Fin m)) :
    bd (fun t => c t + a * d t) s = bd c s + a * bd d s := by
  simp only [bd, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  ac_rfl

theorem sgn_self_insert {m : ℕ} (s : Finset (Fin m)) (v : Fin m) :
    sgn (insert v s) v = sgn s v := by simp [sgn, Finset.filter_insert]

theorem sgn_insert_before {m : ℕ} (s : Finset (Fin m)) {u v : Fin m} (hu : u ∉ s) (hlt : u < v) :
    sgn (insert u s) v = -sgn s v := by
  simp [sgn, Finset.filter_insert, hlt, hu, pow_succ]

theorem sgn_insert_after {m : ℕ} (s : Finset (Fin m)) {u v : Fin m} (h : ¬ u < v) :
    sgn (insert u s) v = sgn s v := by simp [sgn, Finset.filter_insert, h]

theorem sgn_square {m : ℕ} (s : Finset (Fin m)) (v : Fin m) :
    sgn s v * sgn s v = 1 := by
  simp only [sgn, ←mul_pow]
  simp

/-- The two possible deletion orders of two different vertices have opposite signs. -/
theorem bd_bd {m : ℕ} (c : Finset (Fin m) → ℤ) (t : Finset (Fin m)) : bd (bd c) t = 0 := by
  classical
  let S := Finset.univ \ t
  let F (v w : Fin m) : ℤ :=
    if w = v then 0 else sgn (insert v t) v * (sgn (insert w (insert v t)) w * c (insert w (insert v t)))
  have hanti (v : Fin m) (hv : v ∈ S) (w : Fin m) (hw : w ∈ S) : F v w = - F w v := by
    have hv' : v ∉ t := (Finset.mem_sdiff.mp hv).2
    have hw' : w ∉ t := (Finset.mem_sdiff.mp hw).2
    rcases lt_trichotomy v w with h | rfl | h
    · simp only [F, if_neg h.ne', if_neg h.ne, sgn_self_insert,
        sgn_insert_before t hv' h, sgn_insert_after t (not_lt.mpr h.le),
        Finset.insert_comm w v t]
      ring
    · simp [F]
    · simp only [F, if_neg h.ne, if_neg h.ne', sgn_self_insert,
        sgn_insert_before t hw' h, sgn_insert_after t (not_lt.mpr h.le),
        Finset.insert_comm w v t]
      ring
  have hex : bd (bd c) t = ∑ v ∈ S, ∑ w ∈ S, F v w := by
    simp only [bd, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    have hu : Finset.univ \ insert v t = S.erase v := by
      ext w
      simp [S]
    rw [hu, ← Finset.sum_erase_add _ (F v) hv]
    simp only [F, if_pos rfl, add_zero]
    apply Finset.sum_congr rfl
    intro w hw
    rw [if_neg (Finset.ne_of_mem_erase hw)]
  have hzero : (∑ v ∈ S, ∑ w ∈ S, F v w) = -(∑ v ∈ S, ∑ w ∈ S, F v w) := by
    calc
      _ = ∑ v ∈ S, ∑ w ∈ S, -F w v := by
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        exact fun w hw => hanti v hv w hw
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  omega



theorem bd_unit_support {m : ℕ} {f s : Finset (Fin m)} (h : bd (fun s => if f = s then (1 : ℤ) else 0) s ≠ 0) :
    s ⊆ f ∧ f.card = s.card + 1 := by
  classical
  have hx : ∃ v ∈ Finset.univ \ s, f = insert v s := by
    by_contra! no
    apply h
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    simp [no v hv]
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2⟩

theorem bd_unit_insert {m : ℕ} (e : Finset (Fin m)) {u : Fin m} (hu : u ∉ e) :
    bd (fun s => if insert u e = s then (1 : ℤ) else 0) e = sgn (insert u e) u := by
  classical
  unfold bd
  rw [Finset.sum_eq_single u]
  · simp 
  · intro v hv hne
    have hvt : v ∉ e := (Finset.mem_sdiff.mp hv).2
    have hd : insert u e ≠ insert v e := by
      intro eq
      have hm : v ∈ insert u e := eq ▸ Finset.mem_insert_self v e
      exact (Finset.mem_insert.mp hm).elim hne hvt
    simp [hd]
  · simp [hu]

/-- At a free face the boundary has exactly one possibly nonzero summand. -/
theorem bd_at_free {m p : ℕ} {X : Finset (Finset (Fin m))} {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e)
    (c : Finset (Fin m) → ℤ) (hc : IsChain (insert (insert u e) (insert e X)) p c) :
    bd c e = sgn (insert u e) u * c (insert u e) := by
  classical
  unfold bd
  apply Finset.sum_eq_single u
  · intro v hv hne
    have hve : v ∉ e := (Finset.mem_sdiff.mp hv).2
    have hzero : c (insert v e) = 0 := by
      by_contra h
      rcases Finset.mem_insert.mp (hc _ h).1 with hf | hrest
      · have hm : v ∈ insert u e := hf ▸ Finset.mem_insert_self _ _
        exact (Finset.mem_insert.mp hm).elim hne hve
      rcases Finset.mem_insert.mp hrest with hsame | hmem
      · exact hve (hsame ▸ Finset.mem_insert_self _ _)
      · exact hx (hX.2 _ hmem _ he (Finset.subset_insert _ _))
    simp [hzero]
  · simp [hu]

/-- Attaching a free face and a coface whose other facets belong to X preserves acyclicity. -/
theorem acyclic_free_pair {m : ℕ} {X : Finset (Finset (Fin m))} {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (ha : Acyclic X) (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e)
    (hfacets : ∀ s : Finset (Fin m), s ⊆ insert u e → s.card = e.card → s ≠ e → s ∈ X) :
    Acyclic (insert (insert u e) (insert e X)) := by
  classical
  let f := insert u e
  let Y := insert f (insert e X)
  let B := bd (fun s => if f = s then (1 : ℤ) else 0)
  let sign := sgn f u
  have hsign : sign * sign = 1 := sgn_square _ _
  have hbe : B e = sign := bd_unit_insert e hu
  have hfcard : f.card = e.card + 1 := Finset.card_insert_of_notMem hu
  intro p c hc hz
  have hcf : c f = 0 := by
    have hv := bd_at_free hX he hx hu c hc
    rw [hz] at hv
    change 0 = sign * c f at hv
    have h := congrArg (sign * ·) hv
    simpa [←mul_assoc, hsign] using h.symm
  let a := sign * c e
  let c' := fun s => c s + (-a) * B s
  have hcancel : c' e = 0 := by
    change c e + -(sign * c e) * B e = 0
    rw [hbe]
    calc
      _ = c e - (sign * sign) * c e := by ring
      _ = 0 := by rw [hsign]; ring
  have hcycle : ∀ s, bd c' s = 0 := by
    intro s
    change bd (fun t => c t + (-a) * B t) s = 0
    rw [bd_add_mul, hz, bd_bd, mul_zero, add_zero]
  have hsupp : IsChain X p c' := by
    intro s hs
    have hse : s ≠ e := fun h => hs (h ▸ hcancel)
    by_cases hcs : c s = 0
    · have hbs : B s ≠ 0 := fun h => hs (by simp [c', hcs, h])
      have hce : c e ≠ 0 := fun h => hs (by simp [c', a, hcs, h])
      obtain ⟨hsub, hcard⟩ := bd_unit_support hbs
      have hecard := (hc e hce).2
      have hscard : s.card = e.card := by omega
      exact ⟨hfacets s hsub hscard hse, hscard.trans hecard⟩
    · obtain ⟨hmem, hdim⟩ := hc s hcs
      rcases Finset.mem_insert.mp hmem with h | h
      · exact (hcs (h ▸ hcf)).elim
      · exact ⟨(Finset.mem_insert.mp h).resolve_left hse, hdim⟩
  obtain ⟨d, hd, hbd⟩ := ha p c' hsupp hcycle
  refine ⟨fun s => d s + a * (if f = s then (1 : ℤ) else 0), ?_, ?_⟩
  · intro s hs
    by_cases hds : d s = 0
    · have hec : c e ≠ 0 := fun h => hs (by simp [hds, a, h])
      have hf : f = s := by
        by_contra h
        exact hs (by simp [hds, h])
      subst s
      exact ⟨Finset.mem_insert_self _ _, by rw [hfcard, (hc e hec).2]⟩
    · obtain ⟨hmem, hcard⟩ := hd _ hds
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem), hcard⟩
  · intro s
    rw [bd_add_mul, hbd]
    change c s + (-a) * B s + a * B s = c s
    ring

/-- Every nonempty subface of the triangle is old, or is the new edge or triangle. -/
theorem path_subface {m : ℕ} {X : Finset (Finset (Fin m))} {u v w : Fin m}
    (hX : IsComplex X) (huv : {u, v} ∈ X) (hvw : {v, w} ∈ X)
    {s : Finset (Fin m)} (hs : s.Nonempty) (hsub : s ⊆ insert v {u, w}) :
    s ∈ X ∨ s = {u, w} ∨ s = insert v {u, w} := by
  by_cases hsu : u ∈ s
  · by_cases hsw : w ∈ s
    · by_cases hsv : v ∈ s
      · right; right
        apply Finset.Subset.antisymm hsub
        simp [Finset.insert_subset_iff, hsv, hsu, hsw]
      · right; left
        apply Finset.Subset.antisymm
        · intro x hx
          exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun h => hsv (h ▸ hx))
        · simp [Finset.insert_subset_iff, hsu, hsw]
    · left; apply hX.2 _ huv _ hs
      intro x hx
      have hmem := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
      rcases hmem with h|h|h
      · exact Or.inr h
      · exact Or.inl h
      · exact (hsw (h ▸ hx)).elim
  · left; apply hX.2 _ hvw _ hs
    intro x hx
    have hmem := hsub hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h|h|h
    · exact Or.inl h
    · exact (hsu (h ▸ hx)).elim
    · exact Or.inr h

/-- Add the missing edge of a length-two path and its filled triangle at once. -/
theorem add_edge_triangle {m n : ℕ} (hn : 2 ≤ n) {X : Finset (Finset (Fin m))}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    {u v w : Fin m} (huv : {u, v} ∈ X) (hvw : {v, w} ∈ X) (huw : {u, w} ∉ X)
    (huv' : u ≠ v) (hvw' : v ≠ w) (huw' : u ≠ w) :
    let Y := insert (insert v {u, w}) (insert {u, w} X)
    X ⊆ Y ∧ {u, w} ∈ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y := by
  classical
  let e : Finset (Fin m) := {u, w}
  let f : Finset (Fin m) := insert v e
  let Y := insert f (insert e X)
  have hec : e.card = 2 := by simp [e, huw']
  have he : e.Nonempty := Finset.insert_nonempty _ _
  have hv : v ∉ e := by simp [e, Ne.symm huv', hvw']
  have hfc : f.card = 3 := by simp [f, hv, hec]
  have hsf : X ⊆ Y := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hey : e ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfy : f ∈ Y := Finset.mem_insert_self _ _
  have hs {t : Finset (Fin m)} (ht : t.Nonempty) (htf : t ⊆ f) : t ∈ Y := by
    rcases path_subface hX huv hvw ht htf with h | h | h
    · exact hsf h
    · exact h ▸ hey
    · exact h ▸ hfy
  refine ⟨hsf, hey, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro s h
    simp only [Finset.mem_insert] at h
    rcases h with rfl | rfl | h
    · exact Finset.insert_nonempty _ _
    · exact he
    · exact hX.1 _ h
  · intro s h t ht hts
    simp only [Finset.mem_insert] at h
    rcases h with rfl | rfl | h
    · exact hs ht hts
    · exact hs ht (hts.trans (Finset.subset_insert _ _))
    · exact hsf (hX.2 _ h _ ht hts)
  · obtain ⟨s, h, hcard⟩ := hd.1
    exact ⟨s, hsf h, hcard⟩
  · intro s h
    simp only [Finset.mem_insert] at h
    rcases h with h | h | h
    · change s = f at h
      rw [h, hfc]
      omega
    · change s = e at h
      rw [h, hec]
      omega
    · exact hd.2 _ h
  · apply acyclic_free_pair hX ha he huw hv
    intro s hsub hcard hne
    have hsn : s.Nonempty := Finset.card_pos.mp (by omega)
    rcases path_subface hX huv hvw hsn hsub with h | h | h
    · exact h
    · exact (hne h).elim
    · change s = f at h
      rw [h, hfc, hec] at hcard
      omega


/-- An acyclic complex whose edge relation is transitive contains all edges. -/
theorem complete_of_transitive {m : ℕ} {X : Finset (Finset (Fin m))}
    (hv : ∀ v : Fin m, {v} ∈ X) (ha : Acyclic X)
    (ht : ∀ u v w : Fin m, {u, v} ∈ X → {v, w} ∈ X → {u, w} ∈ X) :
    ∀ u w : Fin m, {u, w} ∈ X := by
  classical
  intro u w
  by_contra huw
  have hwu : w ≠ u := by
    intro eq
    subst w
    exact huw (by simpa using hv u)
  let f : Finset (Fin m) := {w, u}
  let c := bd (fun s => if f = s then (1 : ℤ) else 0)
  have hfc : f.card = 2 := by simp [f, hwu]
  have hc : IsChain X 0 c := by
    intro s hs
    have h := (bd_unit_support hs).2
    have hh : s.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hh
    exact ⟨hv v, hh⟩
  obtain ⟨d, hd, hbd⟩ := ha 0 c hc (bd_bd (fun s => if f = s then (1 : ℤ) else 0))
  let P (x : Fin m) := ({u, x} : Finset (Fin m)) ∈ X
  let d' (s : Finset (Fin m)) := if ∀ z ∈ s, P z then d s else 0
  have hpu : P u := by simpa [P] using hv u
  have hp {x y : Fin m} (hx : P x) (h : d (insert y {x}) ≠ 0) : P y := by
    have hxy := (hd (insert y {x}) h).1
    rw [Finset.pair_comm] at hxy
    exact ht u x y hx hxy
  have hrestrict (x : Fin m) : bd d' {x} = if P x then c {x} else 0 := by
    by_cases hx : P x
    · rw [if_pos hx, ←hbd]
      unfold bd
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : d (insert y {x}) = 0
      · simp [d', hy]
      · simp [d', hx, hp hx hy]
    · rw [if_neg hx]
      unfold bd
      apply Finset.sum_eq_zero
      intro y _
      simp [d', hx]
  have htot := bd_bd d' ∅
  rw [bd] at htot
  simp only [Finset.sdiff_empty, Finset.insert_empty] at htot
  have hs0 (x : Fin m) : sgn {x} x = 1 := by
    change sgn (insert x ∅) x = 1
    rw [sgn_self_insert]
    simp [sgn]
  simp_rw [hs0, one_mul, hrestrict] at htot
  have hone : (∑ x, if P x then c {x} else 0) = c {u} := by
    rw [Finset.sum_eq_single u]
    · simp [hpu]
    · intro x _ hxu
      by_cases hx : P x
      · rw [if_pos hx]
        by_contra h
        have hsub := (bd_unit_support h).1
        have hxmem : x ∈ f := hsub (Finset.mem_singleton_self x)
        rcases Finset.mem_insert.mp hxmem with h | h
        · exact huw (h ▸ hx)
        · exact hxu (Finset.mem_singleton.mp h)
      · simp [hx]
    · simp
  rw [hone] at htot
  have hsign : c {u} = sgn f w := bd_unit_insert {u} (by simpa using hwu)
  have hsq := sgn_square f w
  rw [← hsign, htot] at hsq
  norm_num at hsq

/-- In every dimension at least two one can first complete the edge skeleton. -/
theorem complete_edges {m n : ℕ} (hn : 2 ≤ n) {X : Finset (Finset (Fin m))}
    (hX : IsComplex X) (hd : HasDim X n) (hv : ∀ x : Fin m, {x} ∈ X) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ u w : Fin m, {u, w} ∈ Y := by
  classical
  let S := Finset.univ.filter (fun Y : Finset (Finset (Fin m)) =>
    X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have hx : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, hx⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  have hyv (x : Fin m) : {x} ∈ Y := hXY (hv x)
  refine ⟨Y, hXY, hY, hyd, hya, complete_of_transitive hyv hya ?_⟩
  intro u v w huv hvw
  by_contra huw
  have huv' : u ≠ v := by
    intro eq
    exact huw (eq ▸ hvw)
  have hvw' : v ≠ w := by
    intro eq
    exact huw (eq ▸ huv)
  have huw' : u ≠ w := by
    intro eq
    subst w
    exact huw (by simpa using hyv u)
  let Z := insert (insert v {u, w}) (insert {u, w} Y)
  obtain ⟨hYZ, heZ, hZ, hzd, hza⟩ := add_edge_triangle hn hY hyd hya huv hvw huw huv' hvw' huw'
  have hz : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY.trans hYZ, hZ, hzd, hza⟩
  have hl : Y ⊂ Z := Finset.ssubset_iff_subset_ne.mpr ⟨hYZ, fun eq => huw (eq ▸ heZ)⟩
  exact (not_le_of_gt (Finset.card_lt_card hl)) (hmax Z hz)

/-- The original extension assertion in dimension two. -/
theorem dimension_two {m : ℕ} (X : Finset (Finset (Fin m)))
    (hX : IsComplex X) (hd : HasDim X 2) (hv : ∀ x : Fin m, {x} ∈ X) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y 2 ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = 2 → s ∈ Y := by
  obtain ⟨Y, hXY, hY, hdd, hya, hpair⟩ := complete_edges (le_refl 2) hX hd hv ha
  refine ⟨Y, hXY, hY, hdd, hya, ?_⟩
  intro s hs
  obtain ⟨u, w, _, rfl⟩ := Finset.card_eq_two.mp hs
  exact hpair u w

theorem main : H1 → H2 → type_of% @OMA.S_mo_364725.main := by
  intro h1 h2 n m X hn hX hd hv ha
  by_cases hn1 : n = 1
  · subst n
    exact dimension_one X hX hd hv ha
  by_cases hn2 : n = 2
  · subst n
    exact dimension_two X hX hd hv ha
  have hn3 : 3 ≤ n := by omega
  obtain ⟨Y, hXY, hY, hyd, hya, hpair⟩ := complete_edges (by omega) hX hd hv ha
  have hyv (v : Fin m) : {v} ∈ Y := hXY (hv v)
  have hedges (s : Finset (Fin m)) (hs : s.card = 2) : s ∈ Y := by
    obtain ⟨u, w, _, rfl⟩ := Finset.card_eq_two.mp hs
    exact hpair u w
  by_cases hthree : n = 3
  · obtain ⟨Z, hYZ, hZ, hzd, hza, hzs⟩ :=
      h2 n m Y hn3 hY hyd hyv hya (fun s hs => hedges s (by omega))
    exact ⟨Z, hXY.trans hYZ, hZ, hzd, hza, hzs⟩
  · obtain ⟨U, hYU, hU, hud, hua, hus⟩ := h1 n m Y (by omega) hY hyd hyv hya hedges
    obtain ⟨Z, hUZ, hZ, hzd, hza, hzs⟩ :=
      h2 n m U hn3 hU hud (fun v => hYU (hyv v)) hua hus
    exact ⟨Z, (hXY.trans hYU).trans hUZ, hZ, hzd, hza, hzs⟩

end OMA.R_mo_364725_R1
