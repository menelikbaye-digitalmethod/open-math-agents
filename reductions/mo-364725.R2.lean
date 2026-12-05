import OMAStatements.S_mo_364725
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Completing the remaining skeleta of an integral-acyclic complex

On at most n+3 vertices the extension follows from a cone construction and a
cut argument in augmented integral simplicial chains. A second construction
handles at most 3(m−n)−1 missing n-vertex faces. The remaining steps concern
larger complexes where at least 3(m−n) of these faces are absent.

In dimensions at least four the first step starts from a complete edge skeleton
and fills through codimension two. The second fills codimension one when the
codimension-two skeleton is present. Elementary edge expansions, followed by
a fresh count of the missing n-vertex faces, connect the two steps.
-/

namespace OMA.R_mo_364725_R2

open OMA.S_mo_364725

/-- Complete the codimension-two skeleton, starting with all edges. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 4 ≤ n → n + 4 ≤ m →
    3 * (m - n) ≤ (Finset.univ.filter (fun s : Finset (Fin m) => s.card = n ∧ s ∉ X)).card →
    IsComplex X → HasDim X n → (∀ v : Fin m, {v} ∈ X) → Acyclic X →
    (∀ s : Finset (Fin m), s.card = 2 → s ∈ X) →
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n - 1 → s ∈ Y

/-- Complete the codimension-one skeleton after the next lower skeleton is present. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X : Finset (Finset (Fin m))), 3 ≤ n → n + 4 ≤ m →
    3 * (m - n) ≤ (Finset.univ.filter (fun s : Finset (Fin m) => s.card = n ∧ s ∉ X)).card →
    IsComplex X → HasDim X n → (∀ v : Fin m, {v} ∈ X) → Acyclic X →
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

/-- When a chain is supported on faces containing a, its boundary on any
face avoiding a has a single possible contribution. -/
theorem bd_apex_supported {m : ℕ} (a : Fin m) (c : Finset (Fin m) → ℤ)
    (hs : ∀ s : Finset (Fin m), a ∉ s → c s = 0)
    {r : Finset (Fin m)} (hr : a ∉ r) :
    bd c r = sgn (insert a r) a * c (insert a r) := by
  classical
  unfold bd
  apply Finset.sum_eq_single a
  · intro v _ hne
    have hn : a ∉ insert v r := fun h => (Finset.mem_insert.mp h).elim hne.symm hr
    simp [hs _ hn]
  · simp [hr]

/-- Every complex closed under adjoining a fixed apex is integrally acyclic. -/
theorem acyclic_cone {m : ℕ} {X : Finset (Finset (Fin m))}
    (a : Fin m) (hcone : ∀ s ∈ X, insert a s ∈ X) : Acyclic X := by
  classical
  intro p c hc hz
  let d : Finset (Fin m) → ℤ := fun s => if a ∈ s then sgn s a * c (s.erase a) else 0
  have hdout (s : Finset (Fin m)) (hs : a ∉ s) : d s = 0 := by simp [d,hs]
  have hdoff (r : Finset (Fin m)) (hr : a ∉ r) : bd d r = c r := by
    rw [bd_apex_supported a d hdout hr]
    simp only [d,Finset.mem_insert_self,ite_true,Finset.erase_insert hr,←mul_assoc,sgn_square,one_mul]
  refine ⟨d, ?_, ?_⟩
  · intro s hs
    have has : a ∈ s := by by_contra h; exact hs (hdout s h)
    have hcs : c (s.erase a) ≠ 0 := fun h => hs (by simp [d,has,h])
    obtain ⟨hm,hcard⟩ := hc _ hcs
    have hne := Finset.card_pos.mpr (show s.Nonempty from ⟨a,has⟩)
    rw [Finset.card_erase_of_mem has] at hcard
    exact ⟨by simpa [Finset.insert_erase has] using hcone _ hm, by omega⟩
  · intro s
    by_cases has : a ∈ s
    · let z : Finset (Fin m) → ℤ := fun r => bd d r + (-1) * c r
      have hzs (r : Finset (Fin m)) (hr : a ∉ r) : z r = 0 := by simp [z,hdoff r hr]
      have hcl (r : Finset (Fin m)) : bd z r = 0 := by
        change bd (fun t => bd d t + (-1) * c t) r = 0
        rw [bd_add_mul,bd_bd,hz]; ring
      have h := bd_apex_supported a z hzs (Finset.notMem_erase a s)
      rw [hcl,Finset.insert_erase has] at h
      have hh := congrArg (sgn s a * ·) h
      have hz0 : z s = 0 := by simpa [←mul_assoc,sgn_square] using hh.symm
      change bd d s + (-1) * c s = 0 at hz0
      omega
    · exact hdoff s has

/-- An integral filling supported in an elementary expansion can be pulled back
by subtracting the signed boundary of the newly introduced coface. -/
theorem acyclic_of_free_pair {m : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m} (hX : IsComplex X)
    (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e)
    (hfacets : ∀ s : Finset (Fin m), s ⊆ insert u e → s.card = e.card → s ≠ e → s ∈ X)
    (ha : Acyclic (insert (insert u e) (insert e X))) : Acyclic X := by
  classical
  let f := insert u e
  let B := bd (fun s => if f = s then (1 : ℤ) else 0)
  let sign := sgn f u
  have hsign : sign * sign = 1 := sgn_square _ _
  have hbe : B e = sign := bd_unit_insert e hu
  have hfcard : f.card = e.card+1 := Finset.card_insert_of_notMem hu
  intro p c hc hz
  have hcin : IsChain (insert f (insert e X)) p c := fun s hs =>
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hc s hs).1), (hc s hs).2⟩
  obtain ⟨d,hd,hdb⟩ := ha p c hcin hz
  have hce : c e = 0 := by by_contra h; exact hx (hc e h).1
  have hdf : d f = 0 := by
    have h := bd_at_free hX he hx hu d hd
    rw [hdb,hce] at h
    change 0 = sign * d f at h
    have hh := congrArg (sign * ·) h
    simpa [←mul_assoc,hsign] using hh.symm
  let k := -(sign * d e)
  let d' := fun s => d s + k * B s
  have hde : d' e = 0 := by
    change d e + -(sign * d e) * B e = 0
    rw [hbe]
    calc
      _ = d e - (sign * sign) * d e := by ring
      _ = 0 := by rw [hsign]; ring
  refine ⟨d', ?_, ?_⟩
  · intro s hs
    have hse : s ≠ e := fun h => hs (h ▸ hde)
    by_cases hds : d s = 0
    · have hB : B s ≠ 0 := fun h => hs (by simp [d',hds,h])
      have hdE : d e ≠ 0 := fun h => hs (by simp [d',k,hds,h])
      obtain ⟨hsub,hcard⟩ := bd_unit_support hB
      have hec := (hd e hdE).2
      have hsc : s.card = e.card := by omega
      exact ⟨hfacets s hsub hsc hse,hsc.trans hec⟩
    · obtain ⟨hm,hsc⟩ := hd s hds
      rcases Finset.mem_insert.mp hm with hsf | hm
      · exact False.elim (hds (hsf ▸ hdf))
      · exact ⟨(Finset.mem_insert.mp hm).resolve_left hse,hsc⟩
  · intro s
    change bd (fun t => d t + k * B t) s = c s
    rw [bd_add_mul,hdb,bd_bd,mul_zero,add_zero]

/-- Removing a free pair from a finite integral-acyclic complex preserves its
nonempty-face convention and integral acyclicity. -/
theorem collapse_free_pair {m : ℕ} {Y : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m} (hY : IsComplex Y) (ha : Acyclic Y)
    (he : e.Nonempty) (hu : u ∉ e) (hf : insert u e ∈ Y)
    (hco : ∀ t ∈ Y, e ⊆ t → t=e ∨ t=insert u e) :
    IsComplex ((Y.erase e).erase (insert u e)) ∧ Acyclic ((Y.erase e).erase (insert u e)) := by
  classical
  let f := insert u e
  let X := (Y.erase e).erase f
  have hfy : f ∈ Y := hf
  have hey : e ∈ Y := hY.2 _ hf _ he (Finset.subset_insert _ _)
  have hX : IsComplex X := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact hY.1 s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
    · intro s hs t ht hts
      obtain ⟨hsf,hse,hsy⟩ := (by simpa only [X,Finset.mem_erase] using hs :
        s ≠ f ∧ s ≠ e ∧ s ∈ Y)
      have hno : ¬ e ⊆ s := fun h => (hco s hsy h).elim hse hsf
      have hte : t ≠ e := fun eq => hno (eq ▸ hts)
      have htf : t ≠ f := by
        intro eq
        have hfs : f ⊆ s := eq ▸ hts
        exact hno ((Finset.subset_insert u e).trans hfs)
      exact Finset.mem_erase.mpr ⟨htf,Finset.mem_erase.mpr ⟨hte, hY.2 _ hsy _ ht hts⟩⟩
  have hx : e ∉ X := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hfc : f.card = e.card+1 := Finset.card_insert_of_notMem hu
  have hfacets (s : Finset (Fin m)) (hs : s ⊆ insert u e) (hc : s.card=e.card) (hne : s≠e) : s∈X := by
    have hneF : s ≠ f := fun eq => by have := congrArg Finset.card eq; omega
    have hpos := Finset.card_pos.mpr he
    exact Finset.mem_erase.mpr ⟨hneF, Finset.mem_erase.mpr ⟨hne,
      hY.2 _ hf _ (Finset.card_pos.mp (by omega)) hs⟩⟩
  have hrev : insert f (insert e X) = Y := by
    ext s
    by_cases hsf : s=f
    · subst s; simp [hfy]
    by_cases hse : s=e
    · subst s; simp [hey]
    simp [X,hsf,hse]
  refine ⟨hX, acyclic_of_free_pair hX he hx hu hfacets ?_⟩
  change Acyclic (insert f (insert e X))
  rwa [hrev]

theorem mem_pairComplement {m : ℕ} {u v x : Fin m} :
    x ∈ ((Finset.univ.erase u).erase v) ↔ x ≠ v ∧ x ≠ u := by simp

theorem pairComplement_card {m : ℕ} {u v : Fin m} (hne : u ≠ v) :
    (((Finset.univ.erase u).erase v)).card = m-2 := by
  classical
  have hv : v ∈ Finset.univ.erase u := by simp [hne.symm]
  simp only [Finset.card_erase_of_mem hv,Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ,Fintype.card_fin]
  omega

theorem add_second {m : ℕ} {u v : Fin m} (hne : u ≠ v) :
    insert v (((Finset.univ.erase u).erase v)) = Finset.univ.erase u := by
  classical
  exact Finset.insert_erase (by simp [hne.symm])

theorem add_first {m : ℕ} {u v : Fin m} (hne : u ≠ v) :
    insert u (((Finset.univ.erase u).erase v)) = Finset.univ.erase v := by
  classical
  ext x
  by_cases hx : x = u
  · subst x; simp [hne]
  · simp [hx]

theorem sign_ne_zero {m : ℕ} (s : Finset (Fin m)) (v : Fin m) : sgn s v ≠ 0 := by
  intro h
  have eq := sgn_square s v
  rw [h] at eq
  norm_num at eq

/-- Every nontrivial cut crosses a pair whose complementary top simplex is
absent. Otherwise the cut coboundary gives a nonzero integral top cycle. -/
theorem missing_pair_across {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+3) (hd : HasDim X n) (ha : Acyclic X) (S : Finset (Fin m))
    (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    ∃ u ∈ S, ∃ v : Fin m, v ∉ S ∧ ((Finset.univ.erase u).erase v) ∉ X := by
  classical
  by_contra h
  push Not at h
  let U : Finset (Fin m) := Finset.univ
  let b : Finset (Fin m) → ℤ := fun t => if U=t then 1 else 0
  let d : Finset (Fin m) → ℤ := fun t => if Sᶜ ⊆ t then bd b t else 0
  have hU : U.card=m := by simp [U]
  have hds {s : Finset (Fin m)} (hds : d s ≠ 0) : s.card+1=m := by
    have hfull : bd b s ≠ 0 := by
      intro he
      exact hds (by simp [d,he])
    have hsupp := (bd_unit_support hfull).2
    omega
  have hdsup {s : Finset (Fin m)} (hnz : bd d s ≠ 0) : s.card=n+1 := by
    have hex : ∃ v ∈ Finset.univ \ s, d (insert v s) ≠ 0 := by
      by_contra! hall
      apply hnz
      unfold bd
      apply Finset.sum_eq_zero
      intro v hv
      simp [hall v hv]
    obtain ⟨v,hv,hvs⟩ := hex
    have hh := hds hvs
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at hh
    omega
  have hchain : IsChain X n (bd d) := by
    intro s hnz
    have hsc := hdsup hnz
    refine ⟨?_,hsc⟩
    by_contra hnx
    have homog : S ⊆ s ∨ Sᶜ ⊆ s := by
      by_contra! bad
      obtain ⟨u,hu,hus⟩ := Finset.not_subset.mp bad.1
      obtain ⟨v,hv,hvs⟩ := Finset.not_subset.mp bad.2
      have hnv := Finset.mem_compl.mp hv
      have hne : u ≠ v := fun eq => hnv (eq ▸ hu)
      have heq : s=((Finset.univ.erase u).erase v) := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          exact mem_pairComplement.mpr ⟨fun eq => hvs (eq ▸ hx), fun eq => hus (eq ▸ hx)⟩
        · rw [pairComplement_card hne]; omega
      exact hnx (heq ▸ h u hu v hnv)
    rcases homog with hleft | hright
    · apply hnz
      unfold bd
      apply Finset.sum_eq_zero
      intro v hv
      have hzero : d (insert v s)=0 := by
        by_cases ht : Sᶜ ⊆ insert v s
        · have htop : insert v s=U := by
            apply Finset.Subset.antisymm (Finset.subset_univ _)
            intro x _
            by_cases hx : x∈S
            · exact Finset.mem_insert_of_mem (hleft hx)
            · exact ht (Finset.mem_compl.mpr hx)
          by_contra hn
          have cc := hds hn
          rw [htop,hU] at cc
          omega
        · simp [d,ht]
      simp [hzero]
    · apply hnz
      rw [←bd_bd b s]
      change (∑ v ∈ Finset.univ \ s, sgn (insert v s) v * d (insert v s)) =
        ∑ v ∈ Finset.univ \ s, sgn (insert v s) v * bd b (insert v s)
      apply Finset.sum_congr rfl
      intro v _
      simp [d,hright.trans (Finset.subset_insert v s)]
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := hc
  have hnv := Finset.mem_compl.mp hv
  have hne : u≠v := fun eq => hnv (eq ▸ hu)
  let e := ((Finset.univ.erase u).erase v)
  have hve : v ∉ e := fun h => (mem_pairComplement.mp h).1 rfl
  have hce : Sᶜ ⊆ insert v e := by
    rw [show insert v e = Finset.univ.erase u from add_second hne]
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => Finset.mem_compl.mp hx (eq ▸ hu),Finset.mem_univ _⟩
  have hvd : d (insert v e) = sgn U u := by
    simp only [d,if_pos hce]
    rw [show insert v e=Finset.univ.erase u from add_second hne]
    have hu' : u ∉ U.erase u := Finset.notMem_erase _ _
    have hi : insert u (U.erase u)=U := Finset.insert_erase (Finset.mem_univ _)
    have hval := bd_unit_insert (U.erase u) hu'
    rw [hi] at hval
    exact hval
  have hbd : bd d e ≠ 0 := by
    unfold bd
    rw [Finset.sum_eq_single v]
    · rw [hvd]
      exact mul_ne_zero (sign_ne_zero _ _) (sign_ne_zero _ _)
    · intro w hw hwv
      have hwe : w ∉ e := (Finset.mem_sdiff.mp hw).2
      have hwu : w = u := by
        by_contra hn
        exact hwe (mem_pairComplement.mpr ⟨hwv,hn⟩)
      have hbad : ¬ Sᶜ ⊆ insert w e := by
        intro hsub
        exact (Finset.mem_insert.mp (hsub hv)).elim (fun eq => hwv eq.symm) hve
      simp [d,hbad]
    · simp [hve]
  obtain ⟨z,hz,hzbd⟩ := ha n (bd d) hchain (bd_bd d)
  have hzero (s : Finset (Fin m)) : z s=0 := by
    by_contra hn
    obtain ⟨hmX,hsize⟩ := hz s hn
    have hh := hd.2 s hmX
    omega
  apply hbd
  rw [←hzbd e]
  simp [bd,hzero]

theorem opposite_eq {m : ℕ} {x y : Fin m} :
    Finset.univ.erase x = Finset.univ.erase y ↔ x=y := by
  constructor
  · intro h
    by_contra hn
    have hx : x ∈ Finset.univ.erase y := by simp [hn]
    exact Finset.notMem_erase x Finset.univ (h ▸ hx)
  · rintro rfl; rfl

theorem supersets_pair {m : ℕ} {u v : Fin m} {t : Finset (Fin m)}
    (h : ((Finset.univ.erase u).erase v) ⊆ t) :
    t=((Finset.univ.erase u).erase v) ∨ t=Finset.univ.erase u ∨ t=Finset.univ.erase v ∨ t=Finset.univ := by
  classical
  have hx {x : Fin m} (hu : x ≠ u) (hv : x ≠ v) : x∈t := h (mem_pairComplement.mpr ⟨hv,hu⟩)
  by_cases hu : u ∈ t <;> by_cases hv : v ∈ t
  · right; right; right
    apply Finset.eq_univ_of_forall
    intro x
    by_cases ex : x=u
    · exact ex ▸ hu
    by_cases ey : x=v
    · exact ey ▸ hv
    exact hx ex ey
  · right; right; left
    ext x
    constructor
    · intro hxt; exact Finset.mem_erase.mpr ⟨fun eq => hv (eq ▸ hxt),Finset.mem_univ _⟩
    · intro hxe
      by_cases ex : x=u
      · exact ex ▸ hu
      exact hx ex (Finset.ne_of_mem_erase hxe)
  · right; left
    ext x
    constructor
    · intro hxt; exact Finset.mem_erase.mpr ⟨fun eq => hu (eq ▸ hxt),Finset.mem_univ _⟩
    · intro hxe
      by_cases ex : x=v
      · exact ex ▸ hv
      exact hx (Finset.ne_of_mem_erase hxe) ex
  · left
    exact Finset.Subset.antisymm (fun _ ht => mem_pairComplement.mpr
      ⟨fun eq => hv (eq ▸ ht),fun eq => hu (eq ▸ ht)⟩) h

theorem initial_stage {m n : ℕ} {X : Finset (Finset (Fin m))} (hn : 0<n) (hm : m=n+3)
    (hX : IsComplex X) (hd : HasDim X n) (r : Fin m) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ Acyclic Y ∧
      (∀ s : Finset (Fin m), s.card=n → s∈Y) ∧ Finset.univ ∉ Y ∧
      (∀ j : Fin m, Finset.univ.erase j ∈ Y ↔ j ∉ ({r} : Finset (Fin m))) := by
  classical
  let Y := Finset.univ.filter (fun s : Finset (Fin m) => s.Nonempty ∧ (s.erase r).card ≤ n+1)
  have herase (x : Fin m) : (Finset.univ.erase x).card=m-1 := by simp
  refine ⟨Y,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX.1 s hs, (show (s.erase r).card ≤ s.card from Finset.card_erase_le).trans (hd.2 s hs)⟩
  · refine ⟨fun s hs => (Finset.mem_filter.mp hs).2.1,?_⟩
    intro s hs t ht hts
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,
      (Finset.card_le_card (Finset.erase_subset_erase r hts)).trans (Finset.mem_filter.mp hs).2.2⟩
  · apply acyclic_cone r
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_nonempty _ _,?_⟩
    by_cases hr : r ∈ s
    · rw [Finset.insert_eq_of_mem hr]
      exact (Finset.mem_filter.mp hs).2.2
    · rw [Finset.erase_insert hr]
      simpa only [Finset.erase_eq_of_notMem hr] using (Finset.mem_filter.mp hs).2.2
  · intro s hsc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mp (by omega),
      (show (s.erase r).card ≤ s.card from Finset.card_erase_le).trans (by omega)⟩
  · intro hs
    have h := (Finset.mem_filter.mp hs).2.2
    rw [herase] at h
    omega
  · intro x
    constructor
    · intro hx hrx
      have heq := Finset.mem_singleton.mp hrx
      subst x
      have hc := (Finset.mem_filter.mp hx).2.2
      rw [Finset.erase_idem,herase] at hc
      omega
    · intro hx
      have hne : x ≠ r := fun eq => hx (Finset.mem_singleton.mpr eq)
      have hc := pairComplement_card hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp (by rw [herase]; omega),
        by omega⟩

/-- A crossing missing pair allows the next opposite simplex to collapse. -/
theorem grow_stage {m n : ℕ} {X Y : Finset (Finset (Fin m))} {S : Finset (Fin m)}
    (hm : m=n+3) (hd : HasDim X n) (ha : Acyclic X) (hS : X ⊆ Y ∧ IsComplex Y ∧ Acyclic Y ∧
      (∀ s : Finset (Fin m), s.card=n → s∈Y) ∧ Finset.univ ∉ Y ∧
      (∀ j : Fin m, Finset.univ.erase j ∈ Y ↔ j ∉ S))
    (hs : S.Nonempty) (hc : Sᶜ.Nonempty) :
    ∃ v : Fin m, v ∉ S ∧ ∃ Z : Finset (Finset (Fin m)), X ⊆ Z ∧ IsComplex Z ∧ Acyclic Z ∧
      (∀ s : Finset (Fin m), s.card=n → s∈Z) ∧ Finset.univ ∉ Z ∧
      (∀ j : Fin m, Finset.univ.erase j ∈ Z ↔ j ∉ (insert v S)) := by
  classical
  obtain ⟨hcontains,hstageComplex,hstageAcyclic,hfullRidges,hproperStage,hopposite⟩ := hS
  obtain ⟨u,hu,v,hv,hmiss⟩ := missing_pair_across hm hd ha S hs hc
  have hne : u≠v := fun eq => hv (eq ▸ hu)
  let e := ((Finset.univ.erase u).erase v)
  change e ∉ X at hmiss
  let f := Finset.univ.erase v
  let Z := (Y.erase e).erase f
  have hec : e.card = n+1 := by change (((Finset.univ.erase u).erase v)).card=n+1; rw [pairComplement_card hne]; omega
  have hfc : f.card = n+2 := by simp [f,hm]
  have he : e.Nonempty := Finset.card_pos.mp (by omega)
  have hue : u ∉ e := fun h => (mem_pairComplement.mp h).2 rfl
  have hfeq : insert u e=f := add_first hne
  have hf : f ∈ Y := (hopposite v).2 hv
  have hco (t : Finset (Fin m)) (ht : t∈Y) (hes : e ⊆ t) : t=e ∨ t=insert u e := by
    rcases supersets_pair hes with eq | eq | eq | eq
    · exact Or.inl eq
    · exact ((hopposite u).1 (eq ▸ ht) hu).elim
    · exact Or.inr (eq.trans hfeq.symm)
    · exact (hproperStage (eq ▸ ht)).elim
  obtain ⟨hcomplex,hacyclic⟩ := collapse_free_pair hstageComplex hstageAcyclic he hue (hfeq ▸ hf) hco
  rw [hfeq] at hcomplex hacyclic
  refine ⟨v,hv,Z,?_,hcomplex,hacyclic,?_,?_,?_⟩
  · intro t ht
    have hte : t ≠ e := fun eq => hmiss (eq ▸ ht)
    have htf : t ≠ f := by
      intro eq
      have hsize := hd.2 t ht
      rw [eq,hfc] at hsize
      omega
    exact Finset.mem_erase.mpr ⟨htf,Finset.mem_erase.mpr ⟨hte,hcontains ht⟩⟩
  · intro s hsc
    have hse : s≠e := fun eq => by have := congrArg Finset.card eq; omega
    have hsf : s≠f := fun eq => by have := congrArg Finset.card eq; omega
    exact Finset.mem_erase.mpr ⟨hsf,Finset.mem_erase.mpr ⟨hse,hfullRidges s hsc⟩⟩
  · exact fun h => hproperStage (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  · intro x
    have hxc : (Finset.univ.erase x).card=n+2 := by simp [hm]
    have hxe : Finset.univ.erase x ≠ e := fun eq => by have := congrArg Finset.card eq; omega
    change Finset.univ.erase x ∈ (Y.erase e).erase (Finset.univ.erase v) ↔ x ∉ insert v S
    constructor
    · intro hx hxin
      obtain ⟨hxv, hxrest⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp hxin with eq | xs
      · exact hxv (opposite_eq.mpr eq)
      · exact (hopposite x).1 (Finset.mem_of_mem_erase hxrest) xs
    · intro hx
      have hxv : x ≠ v := fun eq => hx (Finset.mem_insert.mpr (Or.inl eq))
      have hxs : x ∉ S := fun h => hx (Finset.mem_insert_of_mem h)
      exact Finset.mem_erase.mpr ⟨fun eq => hxv (opposite_eq.mp eq),
        Finset.mem_erase.mpr ⟨hxe,(hopposite x).2 hxs⟩⟩

/-- The integral-acyclic extension conjecture on every vertex set with n+3
vertices, in every positive dimension n. -/
theorem codim_three_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+3) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  classical
  let r : Fin m := ⟨0, by omega⟩
  let candidates := Finset.univ.filter (fun S : Finset (Fin m) =>
    S.Nonempty ∧ ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ Acyclic Y ∧
      (∀ s : Finset (Fin m), s.card=n → s∈Y) ∧ Finset.univ ∉ Y ∧
      (∀ j : Fin m, Finset.univ.erase j ∈ Y ↔ j ∉ S))
  have hinit : {r} ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.singleton_nonempty _,
    initial_stage hn hm hX hd r⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨_,hinit⟩
  obtain ⟨hs,Y,hY⟩ := (Finset.mem_filter.mp hS).2
  have hfull (v : Fin m) : v ∈ S := by
    by_contra hv
    obtain ⟨w,hw,Z,hZ⟩ := grow_stage hm hd ha hY hs ⟨v,Finset.mem_compl.mpr hv⟩
    have hmem : insert w S ∈ candidates := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Z,hZ⟩
    have hlt := hmax _ hmem
    rw [Finset.card_insert_of_notMem hw] at hlt
    omega
  obtain ⟨hcontains,hstageComplex,hstageAcyclic,hfullRidges,hproperStage,hopposite⟩ := hY
  refine ⟨Y,hcontains,hstageComplex,?_,hstageAcyclic,hfullRidges⟩
  obtain ⟨t,ht,htc⟩ := hd.1
  refine ⟨⟨t,hcontains ht,htc⟩,?_⟩
  intro s hsY
  by_contra hbig
  have hproper : s ≠ Finset.univ := fun eq => hproperStage (eq ▸ hsY)
  have hout : ∃ v : Fin m, v ∉ s := by
    by_contra! hall
    exact hproper (Finset.eq_univ_of_forall hall)
  obtain ⟨v,hv⟩ := hout
  have hsub : s ⊆ Finset.univ.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => hv (eq ▸ hx),Finset.mem_univ _⟩
  have hvc : (Finset.univ.erase v).card = n+2 := by simp [hm]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact (hopposite v).1 (heq ▸ hsY) (hfull v)

/-- With just n+1 vertices, a face of dimension n already contains every vertex. -/
theorem codim_one_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+1) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  classical
  refine ⟨X,Finset.Subset.rfl,hX,hd,ha,?_⟩
  obtain ⟨f,hf,hfc⟩ := hd.1
  have hfull : f=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hm,hfc])
  intro s hs
  exact hX.2 _ (hfull ▸ hf) s (Finset.card_pos.mp (by omega)) (Finset.subset_univ _)

/-- Acyclicity rules out the whole oriented boundary of the (n+1)-simplex. -/
theorem missing_opposite {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+2) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ r : Fin m, Finset.univ.erase r ∉ X := by
  classical
  by_contra! hall
  let U : Finset (Fin m) := Finset.univ
  let b : Finset (Fin m) → ℤ := fun s => if U=s then 1 else 0
  have hU : U.card=m := by simp [U]
  have hchain : IsChain X n (bd b) := by
    intro t ht
    have hsize := (bd_unit_support ht).2
    have htc : t.card=n+1 := by omega
    refine ⟨?_,htc⟩
    have hex : ∃ r : Fin m, r ∉ t := by
      by_contra! all
      have heq := Finset.eq_univ_of_forall all
      have hc := congrArg Finset.card heq
      simp only [Finset.card_univ,Fintype.card_fin] at hc
      omega
    obtain ⟨r,hr⟩ := hex
    have heq : t=Finset.univ.erase r := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun eq => hr (eq ▸ hx),Finset.mem_univ _⟩
      · simp [hm,htc]
    exact heq ▸ hall r
  obtain ⟨z,hz,hzb⟩ := ha n (bd b) hchain (bd_bd b)
  have hzero (s : Finset (Fin m)) : z s=0 := by
    by_contra h
    obtain ⟨hs,hc⟩ := hz s h
    have hdim := hd.2 s hs
    omega
  let r : Fin m := ⟨0,by omega⟩
  have hval := bd_unit_insert (U.erase r) (Finset.notMem_erase r U)
  have hir : insert r (U.erase r)=U := Finset.insert_erase (Finset.mem_univ _)
  rw [hir] at hval
  change bd b (U.erase r)=sgn U r at hval
  have hvan : bd b (U.erase r)=0 := by rw [←hzb]; simp [bd,hzero]
  exact sign_ne_zero U r (hval.symm.trans hvan)

/-- When m=n+2, take the cone over the boundary of an absent n-simplex. -/
theorem codim_two_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+2) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  classical
  obtain ⟨r,hr⟩ := missing_opposite hm hd ha
  let Y := Finset.univ.filter (fun s : Finset (Fin m) => s.Nonempty ∧ insert r s ≠ Finset.univ)
  have hsub : X ⊆ Y := by
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX.1 s hs,?_⟩
    intro hfull
    apply hr
    have hc : (Finset.univ.erase r).card = n+1 := by simp [hm]
    apply hX.2 s hs _ (Finset.card_pos.mp (by omega))
    intro x hx
    have hxi : x ∈ insert r s := hfull ▸ Finset.mem_univ x
    exact (Finset.mem_insert.mp hxi).resolve_left (Finset.ne_of_mem_erase hx)
  refine ⟨Y,hsub,?_,?_,?_,?_⟩
  · refine ⟨fun s hs => (Finset.mem_filter.mp hs).2.1,?_⟩
    intro s hs t hne hts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,?_⟩
    intro h
    apply (Finset.mem_filter.mp hs).2.2
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    rw [←h]
    exact Finset.insert_subset_insert _ hts
  · obtain ⟨s,hs,hc⟩ := hd.1
    refine ⟨⟨s,hsub hs,hc⟩,?_⟩
    intro t ht
    have hi := (Finset.mem_filter.mp ht).2.2
    have hne : t ≠ Finset.univ := by
      intro he
      exact hi (by rw [he,Finset.insert_eq_of_mem (Finset.mem_univ r)])
    have hlt : t.card < (Finset.univ : Finset (Fin m)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
    simp only [Finset.card_univ,Fintype.card_fin] at hlt
    omega
  · apply acyclic_cone r
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_nonempty _ _,
      by simpa only [Finset.insert_idem] using (Finset.mem_filter.mp hs).2.2⟩
  · intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mp (by omega),?_⟩
    intro eq
    have hc := Finset.card_insert_le r t
    rw [eq,Finset.card_univ,Fintype.card_fin,ht] at hc
    omega

/-- The full integral extension theorem for at most n+3 vertices. -/
theorem small_codimension_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m≤n+3) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  obtain ⟨s,_,hsc⟩ := hd.1
  have hlow : n+1 ≤ m := by simpa [hsc] using Finset.card_le_univ s
  by_cases h1 : m=n+1
  · exact codim_one_extension h1 hn hX hd ha
  by_cases h2 : m=n+2
  · exact codim_two_extension h2 hn hX hd ha
  exact codim_three_extension (by omega) hn hX hd ha

/-! ## Elementary face expansions -/

theorem old_subface {m : ℕ} {X : Finset (Finset (Fin m))}
    {e t : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hfacets : ∀ v ∈ e, (insert u e).erase v ∈ X)
    (ht : t.Nonempty) (hsub : t ⊆ insert u e) (hne : t ≠ e) (hnf : t ≠ insert u e) :
    t ∈ X := by
  classical
  by_cases h : e ⊆ t
  · by_cases hut : u ∈ t
    · exact (hnf (Finset.Subset.antisymm hsub (Finset.insert_subset hut h))).elim
    · apply (hne _).elim
      apply Finset.Subset.antisymm _ h
      intro x hxt
      exact (Finset.mem_insert.mp (hsub hxt)).resolve_left (fun hxu => hut (hxu ▸ hxt))
  · obtain ⟨v, hve, hvt⟩ := Finset.not_subset.mp h
    apply hX.2 _ (hfacets v hve) _ ht
    intro x hxt
    exact Finset.mem_erase.mpr ⟨fun hxv => hvt (hxv ▸ hxt), hsub hxt⟩

theorem expand_free_pair {m n : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e) (hcard : e.card ≤ n)
    (hfacets : ∀ v ∈ e, (insert u e).erase v ∈ X) :
    let f := insert u e
    let Y := insert f (insert e X)
    X ⊂ Y ∧ e ∈ Y ∧ Y.card = X.card + 2 ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      (2 ≤ e.card → ∀ v : Fin m, {v} ∈ Y ↔ {v} ∈ X) := by
  classical
  let f := insert u e
  let Y := insert f (insert e X)
  have hfc : f.card = e.card + 1 := Finset.card_insert_of_notMem hu
  have hef : e ⊆ f := Finset.subset_insert _ _
  have hfe : f ≠ e := fun eq => hu (eq ▸ Finset.mem_insert_self u e)
  have hfx : f ∉ X := fun hf => hx (hX.2 _ hf _ he hef)
  have hsub : X ⊆ Y := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hey : e ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfy : f ∈ Y := Finset.mem_insert_self _ _
  have hsc {t : Finset (Fin m)} (ht : t.Nonempty) (htf : t ⊆ f) : t ∈ Y := by
    by_cases es : t = e
    · exact es ▸ hey
    by_cases fs : t = f
    · exact fs ▸ hfy
    exact hsub (old_subface hX hfacets ht htf es fs)
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hx (eq ▸ hey)⟩, hey, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hf : f ∉ insert e X := by simp [hfe, hfx]
    change (insert f (insert e X)).card = X.card + 2
    rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem hx]
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.insert_nonempty _ _
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact he
    exact hX.1 _ hs
  · intro s hs t ht hts
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hsc ht hts
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hsc ht (hts.trans hef)
    exact hsub (hX.2 _ hs _ ht hts)
  · obtain ⟨s, hs, hscard⟩ := hd.1
    exact ⟨s, hsub hs, hscard⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · change f.card ≤ n + 1
      omega
    rcases Finset.mem_insert.mp hs with rfl | hs
    · omega
    exact hd.2 _ hs
  · apply acyclic_free_pair hX ha he hx hu
    intro t ht hc hne
    have htpos : t.Nonempty := Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr he)
    apply old_subface hX hfacets htpos ht hne
    intro eq
    change t = f at eq
    rw [eq, hfc] at hc
    omega
  · intro htwo v
    refine ⟨?_, fun hv => hsub hv⟩
    intro hv
    rcases Finset.mem_insert.mp hv with h | hv
    · have hcardeq := congrArg Finset.card h
      change ({v} : Finset (Fin m)).card = f.card at hcardeq
      rw [Finset.card_singleton, hfc] at hcardeq
      omega
    rcases Finset.mem_insert.mp hv with h | hv
    · have hcardeq := congrArg Finset.card h
      rw [Finset.card_singleton] at hcardeq
      omega
    exact hv

theorem expand_missing_ridge {m n : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (hn : 2 ≤ n) (he : e.card = n) (hx : e ∉ X) (hu : u ∉ e)
    (hother : ∀ t : Finset (Fin m), t ⊆ insert u e → t.card = n → t ≠ e → t ∈ X) :
    let Y := insert (insert u e) (insert e X)
    X ⊂ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      (∀ v : Fin m, {v} ∈ Y ↔ {v} ∈ X) ∧
      Finset.univ.filter (fun t : Finset (Fin m) => t.card = n ∧ t ∉ Y) =
        (Finset.univ.filter (fun t : Finset (Fin m) => t.card = n ∧ t ∉ X)).erase e := by
  classical
  let f := insert u e
  have hfc : f.card = n + 1 := by rw [Finset.card_insert_of_notMem hu, he]
  have hepos : e.Nonempty := Finset.card_pos.mp (by omega)
  have hfacets (v : Fin m) (hv : v ∈ e) : f.erase v ∈ X := by
    apply hother _ (Finset.erase_subset _ _)
    · have hvf : v ∈ f := Finset.mem_insert_of_mem hv
      rw [Finset.card_erase_of_mem hvf, hfc]
      omega
    · have huv : u ≠ v := fun eq => hu (eq ▸ hv)
      have hum : u ∈ f.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_insert_self _ _⟩
      exact fun eq => hu (eq ▸ hum)
  obtain ⟨hsub, _, _, hy, hyd, hya, hverts⟩ :=
    expand_free_pair hX hd ha hepos hx hu he.le hfacets
  refine ⟨hsub, hy, hyd, hya, hverts (by omega), ?_⟩
  ext t
  by_cases hs : t.card = n
  · have htf : t ≠ insert u e := fun eq => by
      change t = f at eq
      rw [eq, hfc] at hs
      omega
    simp [hs, htf, not_or]
  · simp [hs]

/-! ## Binary parity from augmented integral acyclicity -/

theorem sum_face_pairs {m : ℕ} (F : Finset (Fin m) → Fin m → ZMod 2) :
    (∑ t : Finset (Fin m), ∑ v ∈ Finset.univ \ t, F t v) =
    ∑ s : Finset (Fin m), ∑ v ∈ s, F (s.erase v) v := by
  classical
  have left (t : Finset (Fin m)) : (∑ v ∈ Finset.univ \ t, F t v) =
      ∑ v : Fin m, if v ∈ t then 0 else F t v := by
    have heq : Finset.univ \ t = Finset.univ.filter (fun v => v ∉ t) := by ext; simp
    rw [heq, Finset.sum_filter]
    simp
  have right (s : Finset (Fin m)) : (∑ v ∈ s, F (s.erase v) v) =
      ∑ v : Fin m, if v ∈ s then F (s.erase v) v else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [left, right]
  calc
    _ = ∑ v : Fin m, ∑ t : Finset (Fin m), if v ∈ t then 0 else F t v := Finset.sum_comm
    _ = ∑ v : Fin m, ∑ s : Finset (Fin m), if v ∈ s then F (s.erase v) v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      calc
        _ = ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin m) => v ∉ t), F t v := by
          rw [Finset.sum_filter]; simp
        _ = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin m) => v ∈ s), F (s.erase v) v := by
          refine Finset.sum_bij' (fun t _ => insert v t) (fun s _ => s.erase v) ?_ ?_ ?_ ?_ ?_
          · simp
          · simp
          · intro t ht; exact Finset.erase_insert (Finset.mem_filter.mp ht).2
          · intro s hs; exact Finset.insert_erase (Finset.mem_filter.mp hs).2
          · intro t ht; rw [Finset.erase_insert (Finset.mem_filter.mp ht).2]
        _ = _ := Finset.sum_filter _ _
    _ = _ := Finset.sum_comm

theorem pair_boundary {m : ℕ} (w : Finset (Fin m) → ZMod 2) (c : Finset (Fin m) → ℤ) :
    (∑ t : Finset (Fin m), w t * (bd c t : ZMod 2)) =
    ∑ s : Finset (Fin m), (∑ v ∈ s, w (s.erase v)) * (c s : ZMod 2) := by
  classical
  have hsgn (t : Finset (Fin m)) (v : Fin m) : (sgn t v : ZMod 2) = 1 := by
    simp [sgn, show (-1 : ZMod 2) = 1 by decide]
  simp only [bd, Int.cast_sum, Int.cast_mul, hsgn, one_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum_face_pairs (fun t v => w t * (c (insert v t) : ZMod 2))]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.insert_erase hv]

theorem missing_facet_count {m n : ℕ} (X : Finset (Finset (Fin m)))
    (T : Finset (Fin m)) (hT : T.card = n+1) :
    (((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ X))).filter (· ⊆ T)).card = (T.filter (fun v => T.erase v ∉ X)).card := by
  classical
  symm
  refine Finset.card_bij (fun v _ => T.erase v) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hvT, hx⟩ := Finset.mem_filter.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hx⟩, Finset.erase_subset _ _⟩
    rw [Finset.card_erase_of_mem hvT, hT]; omega
  · intro v hv w hw heq
    by_contra h
    have hmem : v ∈ T.erase w := Finset.mem_erase.mpr ⟨h, (Finset.mem_filter.mp hv).1⟩
    exact Finset.notMem_erase v T (heq ▸ hmem)
  · intro s hs
    obtain ⟨hmiss, hsub⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, hc, hx⟩ := Finset.mem_filter.mp hmiss
    have hnot : ¬ T ⊆ s := fun h => by have hh := Finset.card_le_card h; omega
    obtain ⟨v, hvT, hvs⟩ := Finset.not_subset.mp hnot
    have heq : T.erase v = s := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hxs
        exact Finset.mem_erase.mpr ⟨fun h => hvs (h ▸ hxs), hsub hxs⟩
      · rw [Finset.card_erase_of_mem hvT]; omega
    exact ⟨v, Finset.mem_filter.mpr ⟨hvT, heq ▸ hx⟩, heq⟩

theorem cone_coboundary {m n : ℕ} {X : Finset (Finset (Fin m))} (a : Fin m)
    (hall : ∀ T : Finset (Fin m), T.card = n+1 → Even ((((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ X))).filter (· ⊆ T)).card))
    {s : Finset (Fin m)} (hs : s.card = n) :
    (∑ v ∈ s, (if a ∉ s.erase v ∧ insert a (s.erase v) ∉ X then (1 : ZMod 2) else 0)) = if s ∉ X then (1 : ZMod 2) else 0 := by
  classical
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single a]
    · simp [Finset.insert_erase ha]
    · intro v hv hva
      have ham : a ∈ s.erase v := Finset.mem_erase.mpr ⟨hva.symm, ha⟩
      simp [ham]
    · exact fun h => (h ha).elim
  · let T := insert a s
    have hT : T.card = n+1 := by rw [Finset.card_insert_of_notMem ha, hs]
    have hzero := (hall T hT).natCast_zmod_two
    rw [missing_facet_count X T hT] at hzero
    have hsum : (∑ v ∈ T, if T.erase v ∉ X then (1 : ZMod 2) else 0) = 0 := by
      rw [← Finset.sum_filter]
      simpa using hzero
    have hrow (v : Fin m) (hv : v ∈ s) :
        (if T.erase v ∉ X then (1 : ZMod 2) else 0) = (if a ∉ s.erase v ∧ insert a (s.erase v) ∉ X then (1 : ZMod 2) else 0) := by
      have hav : a ≠ v := fun h => ha (h ▸ hv)
      have hnot : a ∉ s.erase v := fun h => ha (Finset.mem_of_mem_erase h)
      simp [T, Finset.erase_insert_of_ne hav, hnot]
    change (∑ v ∈ insert a s, if T.erase v ∉ X then (1 : ZMod 2) else 0) = 0 at hsum
    rw [Finset.sum_insert ha, Finset.sum_congr rfl hrow] at hsum
    have herase : T.erase a = s := Finset.erase_insert ha
    rw [herase] at hsum
    by_cases sx : s ∈ X
    · simpa [sx] using hsum
    · rw [if_pos sx] at hsum ⊢
      exact (show ∀ z : ZMod 2, 1 + z = 0 → z = 1 by decide) _ hsum

theorem evaluate_missing {m n : ℕ} {X : Finset (Finset (Fin m))} (a : Fin m)
    (hall : ∀ T : Finset (Fin m), T.card = n+1 → Even ((((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ X))).filter (· ⊆ T)).card))
    (c : Finset (Fin m) → ℤ) (hc : ∀ s, c s ≠ 0 → s.card = n) :
    (∑ t : Finset (Fin m), (if a ∉ t ∧ insert a t ∉ X then (1 : ZMod 2) else 0) * (bd c t : ZMod 2)) =
      ∑ s : Finset (Fin m), if s ∉ X then (c s : ZMod 2) else 0 := by
  classical
  rw [pair_boundary]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hcs : c s = 0
  · simp [hcs]
  rw [cone_coboundary a hall (hc s hcs)]
  by_cases hs : s ∈ X <;> simp [hs]

theorem exists_odd_missing_coface {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (ha : Acyclic X)
    (hlower : ∀ s : Finset (Fin m), s.card = n-1 → s ∈ X)
    {e : Finset (Fin m)} (he : e.card = n) (hmiss : e ∉ X) :
    ∃ T : Finset (Fin m), T.card = n+1 ∧ Odd ((((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ X))).filter (· ⊆ T)).card) := by
  classical
  by_contra hno
  have hall (T : Finset (Fin m)) (hc : T.card = n+1) : Even ((((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ X))).filter (· ⊆ T)).card) :=
    Nat.not_odd_iff_even.mp (fun ho => hno ⟨T, hc, ho⟩)
  let b : Finset (Fin m) → ℤ := fun s => if e = s then 1 else 0
  have hchain : IsChain X (n-2) (bd b) := by
    intro t ht
    have hcard := (bd_unit_support ht).2
    exact ⟨hlower t (by omega), by omega⟩
  obtain ⟨d, hd, hdb⟩ := ha (n-2) (bd b) hchain (bd_bd b)
  obtain ⟨a, _⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  have hdc (s : Finset (Fin m)) (hds : d s ≠ 0) : s.card = n := by
    have hc := (hd s hds).2
    omega
  have hbc (s : Finset (Fin m)) (hbs : b s ≠ 0) : s.card = n := by
    by_contra hne
    have hes : e ≠ s := fun h => hne (h ▸ he)
    exact hbs (by simp [b, hes])
  have hsame : (∑ t : Finset (Fin m), (if a ∉ t ∧ insert a t ∉ X then (1 : ZMod 2) else 0) * (bd d t : ZMod 2)) =
      ∑ t : Finset (Fin m), (if a ∉ t ∧ insert a t ∉ X then (1 : ZMod 2) else 0) * (bd b t : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [hdb]
  rw [evaluate_missing a hall d hdc, evaluate_missing a hall b hbc] at hsame
  have hleft : (∑ s : Finset (Fin m), if s ∉ X then (d s : ZMod 2) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases sx : s ∈ X
    · simp [sx]
    · have hzero : d s = 0 := by by_contra h; exact sx (hd s h).1
      simp [hzero]
  have hright : (∑ s : Finset (Fin m), if s ∉ X then (b s : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single e]
    · simp [b, hmiss]
    · intro t _ hte
      simp [b, hte.symm]
    · simp
  rw [hleft, hright] at hsame
  exact zero_ne_one hsame

/-! ## Missing lower faces and complete stars -/

theorem card_enlargements {m : ℕ} (s : Finset (Fin m)) :
    ((sᶜ.image (fun vertex => insert vertex s))).card = m - s.card := by
  classical
  rw [Finset.card_image_of_injOn, Finset.card_compl, Fintype.card_fin]
  intro x hx y _ heq
  change insert x s = insert y s at heq
  have hmem : x ∈ insert y s := heq ▸ Finset.mem_insert_self x s
  exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_compl.mp hx)

theorem at_most_one_overlap {m : ℕ} {a b : Finset (Fin m)} (hc : a.card = b.card)
    (hne : a ≠ b) : ((aᶜ.image (fun vertex => insert vertex a)) ∩ (bᶜ.image (fun vertex => insert vertex b))).card ≤ 1 := by
  classical
  obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp (show ¬ a ⊆ b from
    fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge))
  have hsub : (aᶜ.image (fun vertex => insert vertex a)) ∩ (bᶜ.image (fun vertex => insert vertex b)) ⊆ {insert x b} := by
    intro t ht
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ht
    obtain ⟨v, _, hav⟩ := Finset.mem_image.mp ha
    obtain ⟨w, _, hbw⟩ := Finset.mem_image.mp hb
    have hxt : x ∈ t := hav ▸ Finset.mem_insert_of_mem hxa
    have hxw : x = w := (Finset.mem_insert.mp (hbw ▸ hxt : x ∈ insert w b)).resolve_right hxb
    exact Finset.mem_singleton.mpr (by rw [hxw, hbw])
  simpa using Finset.card_le_card hsub

theorem no_missing_star {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (ha : Acyclic X)
    (hl : ∀ s : Finset (Fin m), s.card = n - 1 → s ∈ X)
    {r : Finset (Fin m)} (hr : r.card = n - 1) (hroom : n ≤ m) :
    ∃ v : Fin m, v ∉ r ∧ insert v r ∈ X := by
  classical
  have hout : 0 < rᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hr]; omega
  obtain ⟨u, hu'⟩ := Finset.card_pos.mp hout
  have hu := Finset.mem_compl.mp hu'
  let f := insert u r
  let b : Finset (Fin m) → ℤ := fun s => if f = s then 1 else 0
  have hfc : f.card = n := by
    dsimp [f]; rw [Finset.card_insert_of_notMem hu, hr]; omega
  have hchain : IsChain X (n - 2) (bd b) := by
    intro s hs
    have hcard := (bd_unit_support hs).2
    exact ⟨hl s (by omega), by omega⟩
  obtain ⟨d, hd, hfill⟩ := ha (n - 2) (bd b) hchain (bd_bd b)
  by_contra hno
  have hzero : bd d r = 0 := by
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    have hvr := (Finset.mem_sdiff.mp hv).2
    have hdz : d (insert v r) = 0 := by
      by_contra hne
      exact hno ⟨v, hvr, (hd _ hne).1⟩
    rw [hdz, mul_zero]
  have hcoef := hfill r
  have hsgn : sgn (insert u r) u = 0 := by
    rw [hzero] at hcoef
    simpa [b, f, bd_unit_insert r hu] using hcoef.symm
  have hsq := sgn_square (insert u r) u
  rw [hsgn] at hsq
  norm_num at hsq

theorem three_lower_count {m n : ℕ} {Y : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (hroom : n ≤ m) (hY : IsComplex Y)
    {a b c : Finset (Fin m)} (hac : a.card = n - 1) (hbc : b.card = n - 1)
    (hcc : c.card = n - 1) (ha : a ∉ Y) (hb : b ∉ Y) (hc : c ∉ Y)
    (hab : a ≠ b) (hac' : a ≠ c) (hbc' : b ≠ c) :
    3 * (m - n) ≤ ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))).card := by
  classical
  have hstar (s : Finset (Fin m)) (hs : s.card = n - 1) (hx : s ∉ Y) :
      (sᶜ.image (fun vertex => insert vertex s)) ⊆ (Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y)) := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    have hvn := Finset.mem_compl.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvn, hs]; omega
    · intro hy
      exact hx (hY.2 _ hy _ (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))
  let A := (aᶜ.image (fun vertex => insert vertex a))
  let B := (bᶜ.image (fun vertex => insert vertex b))
  let C := (cᶜ.image (fun vertex => insert vertex c))
  have hab1 : (A ∩ B).card ≤ 1 := at_most_one_overlap (hac.trans hbc.symm) hab
  have hac1 : (A ∩ C).card ≤ 1 := at_most_one_overlap (hac.trans hcc.symm) hac'
  have hbc1 : (B ∩ C).card ≤ 1 := at_most_one_overlap (hbc.trans hcc.symm) hbc'
  have hsub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro t ht
    obtain ⟨htab, htc⟩ := Finset.mem_inter.mp ht
    rcases Finset.mem_union.mp htab with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, htc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, htc⟩)
  have hi := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) C
  have htotal : (A ∪ B ∪ C).card ≤ ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))).card :=
    Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (hstar a hac ha) (hstar b hbc hb)) (hstar c hcc hc))
  have haC : A.card = m - (n - 1) := (card_enlargements a).trans (by rw [hac])
  have hbC : B.card = m - (n - 1) := (card_enlargements b).trans (by rw [hbc])
  have hcC : C.card = m - (n - 1) := (card_enlargements c).trans (by rw [hcc])
  omega

theorem lower_face_of_maximal_three {m n : ℕ} {Y : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (hbound : ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))).card ≤ 3 * (m - n) - 1)
    (hmax : ∀ Z : Finset (Finset (Fin m)), Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (e : Finset (Fin m)) (he : e.card = n - 1) : e ∈ Y := by
  classical
  by_contra hx
  obtain ⟨t, _, ht⟩ := hd.1
  have hroom : n + 1 ≤ m := by simpa [ht] using Finset.card_le_univ t
  have hout : 1 < eᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, he]; omega
  obtain ⟨u, hu', v, hv', huv⟩ := Finset.one_lt_card.mp hout
  have hu := Finset.mem_compl.mp hu'
  have hv := Finset.mem_compl.mp hv'
  have hbad (w : Fin m) (hw : w ∉ e) :
      ∃ s : Finset (Fin m), s.card = n - 1 ∧ s ∉ Y ∧ w ∈ s ∧ s ⊆ insert w e := by
    by_contra hnone
    have hfacets (x : Fin m) (hxe : x ∈ e) : (insert w e).erase x ∈ Y := by
      by_contra hmiss
      have hcard : ((insert w e).erase x).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hxe),
          Finset.card_insert_of_notMem hw, he]
        omega
      exact hnone ⟨_, hcard, hmiss, Finset.mem_erase.mpr
        ⟨fun h => hw (h ▸ hxe), Finset.mem_insert_self _ _⟩, Finset.erase_subset _ _⟩
    obtain ⟨hss, _, _, hcomplex, hdim, hacyclic, _⟩ :=
      expand_free_pair hY hd ha (Finset.card_pos.mp (by omega)) hx hw (by omega) hfacets
    exact hmax _ hss hcomplex hdim hacyclic
  obtain ⟨a, hac, ham, hua, _⟩ := hbad u hu
  obtain ⟨b, hbc, hbm, hvb, hbs⟩ := hbad v hv
  have hneA : e ≠ a := fun h => hu (h ▸ hua)
  have hneB : e ≠ b := fun h => hv (h ▸ hvb)
  have hab : a ≠ b := by
    intro h
    exact (Finset.mem_insert.mp (hbs (h ▸ hua))).elim huv hu
  have hcount := three_lower_count hn (by omega) hY he hac hbc hx ham hbm hneA hneB hab
  omega

/-! ## Incidences outside an odd coface -/

theorem layer_tally {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (_hn : 2 ≤ n) (_hT : T.card = n + 1) (_hcard : ∀ t ∈ M, t.card = n) :
    (M.filter (· ⊆ T)).card + (∑ w ∈ Tᶜ, (((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))).card) +
      (((M.filter (fun face => (face \ T).card = 2)).image (fun face => face \ T))).card ≤ M.card := by
  classical
  let A := M.filter (· ⊆ T)
  let V (w : Fin m) := M.filter (fun t => t \ T = {w})
  let B := Tᶜ.biUnion V
  let C := M.filter (fun t => (t \ T).card = 2)
  have hsingle (w : Fin m) (hw : w ∉ T) : (((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))).card ≤ (V w).card := by
    apply Finset.card_le_card_of_injOn (fun r => insert w r)
    · intro r hr
      obtain ⟨hr', hrm⟩ := Finset.mem_filter.mp hr
      have hrt := (Finset.mem_powersetCard.mp hr').1
      exact Finset.mem_filter.mpr ⟨hrm, by
        rw [Finset.insert_sdiff_of_notMem _ hw, Finset.sdiff_eq_empty_iff_subset.mpr hrt]
        rfl⟩
    · intro r hr s hs heq
      have hrt := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1).1
      have hst := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1
      have hwr : w ∉ r := fun h => hw (hrt h)
      have hws : w ∉ s := fun h => hw (hst h)
      have h := congrArg (fun t : Finset (Fin m) => t.erase w) heq
      simpa only [Finset.erase_insert hwr, Finset.erase_insert hws] using h
  have hvpair : (↑(Tᶜ) : Set (Fin m)).PairwiseDisjoint V := by
    intro v _ w _ hvw
    apply Finset.disjoint_left.mpr
    intro t ht₁ ht₂
    have eq : ({v} : Finset (Fin m)) = {w} :=
      (Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2
    exact hvw (Finset.singleton_inj.mp eq)
  have hsum := Finset.sum_le_sum (s := Tᶜ)
    (fun w hw => hsingle w (Finset.mem_compl.mp hw))
  rw [← Finset.card_biUnion hvpair] at hsum
  change _ ≤ B.card at hsum
  have hB (t : Finset (Fin m)) (ht : t ∈ B) : t ∈ M ∧ (t \ T).card = 1 := by
    obtain ⟨w, _, h⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp h
    exact ⟨hm, by rw [hs, Finset.card_singleton]⟩
  have hA (t : Finset (Fin m)) (ht : t ∈ A) : t ∈ M ∧ (t \ T).card = 0 := by
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp ht
    exact ⟨hm, by rw [Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty]⟩
  have hdAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro t ha hb
    have := (hA t ha).2
    have := (hB t hb).2
    omega)
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr (by
    intro t ht hc
    have htwo : (t \ T).card = 2 := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp ht with h | h
    · have := (hA t h).2; omega
    · have := (hB t h).2; omega)
  have htotal : (A ∪ B ∪ C).card ≤ M.card := by
    apply Finset.card_le_card
    apply Finset.union_subset _ (Finset.filter_subset _ _)
    exact Finset.union_subset (Finset.filter_subset _ _) (fun _ ht => (hB _ ht).1)
  rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB] at htotal
  have hpairs : (((M.filter (fun face => (face \ T).card = 2)).image (fun face => face \ T))).card ≤ C.card := Finset.card_image_le
  change A.card + _ + _ ≤ M.card
  omega

theorem unlike_forces_pair {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (hn : 2 ≤ n) (_hT : T.card = n + 1) (hcard : ∀ t ∈ M, t.card = n)
    (hstop : (∀ s ∈ M, ∀ v : Fin m, v ∉ s → ∃ t ∈ M, t ≠ s ∧ t ⊆ insert v s)) {v w : Fin m} (hv : v ∉ T) (hw : w ∉ T)
    (hne : ((T.powersetCard (n-1)).filter (fun trace => insert v trace ∈ M)) ≠ ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))) :
    ({v,w} : Finset (Fin m)) ∈ ((M.filter (fun face => (face \ T).card = 2)).image (fun face => face \ T)) := by
  classical
  have directed (a b : Fin m) (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b)
      (hnsub : ¬ ((T.powersetCard (n-1)).filter (fun trace => insert a trace ∈ M)) ⊆ ((T.powersetCard (n-1)).filter (fun trace => insert b trace ∈ M))) :
      ({a,b} : Finset (Fin m)) ∈ ((M.filter (fun face => (face \ T).card = 2)).image (fun face => face \ T)) := by
    obtain ⟨r, hra, hrb⟩ := Finset.not_subset.mp hnsub
    obtain ⟨hrpow, hrM⟩ := Finset.mem_filter.mp hra
    obtain ⟨hrt, hrc⟩ := Finset.mem_powersetCard.mp hrpow
    have hnot : insert b r ∉ M := fun hm => hrb (Finset.mem_filter.mpr ⟨hrpow, hm⟩)
    have hbr : b ∉ r := fun h => hb (hrt h)
    have hba : b ∉ insert a r := fun h => (Finset.mem_insert.mp h).elim hab.symm hbr
    obtain ⟨s, hsM, hsne, hs⟩ := hstop (insert a r) hrM b hba
    have hsc := hcard s hsM
    have hbs : b ∈ s := by
      by_contra hno
      apply hsne
      apply Finset.eq_of_subset_of_card_le _ (by rw [hcard _ hrM, hsc])
      intro x hx
      exact (Finset.mem_insert.mp (hs hx)).resolve_left (fun h => hno (h ▸ hx))
    have has : a ∈ s := by
      by_contra hno
      apply hnot
      suffices eq : s = insert b r by exact eq ▸ hsM
      apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_insert_of_notMem hbr, hrc, hsc]; omega)
      intro x hx
      rcases Finset.mem_insert.mp (hs hx) with hxb | hxr
      · exact Finset.mem_insert.mpr (Or.inl hxb)
      · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp hxr).resolve_left (fun h => hno (h ▸ hx)))
    have hsd : s \ T = {a,b} := by
      ext x
      constructor
      · intro h
        obtain ⟨hxs, hxT⟩ := Finset.mem_sdiff.mp h
        rcases Finset.mem_insert.mp (hs hxs) with hxb | hxr
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hxb)
        · exact Finset.mem_insert.mpr (Or.inl
            ((Finset.mem_insert.mp hxr).resolve_right (fun h => hxT (hrt h))))
      · intro h
        rcases Finset.mem_insert.mp h with hxa | hxb
        · exact hxa ▸ Finset.mem_sdiff.mpr ⟨has, ha⟩
        · exact (Finset.mem_singleton.mp hxb) ▸ Finset.mem_sdiff.mpr ⟨hbs, hb⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsM, by rw [hsd, Finset.card_pair hab]⟩, hsd⟩
  have hvw : v ≠ w := fun h => hne (h ▸ rfl)
  by_cases hsub : ((T.powersetCard (n-1)).filter (fun trace => insert v trace ∈ M)) ⊆ ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))
  · have rev := directed w v hw hv hvw.symm (fun h => hne (Finset.Subset.antisymm hsub h))
    simpa only [Finset.pair_comm w v] using rev
  · exact directed v w hv hw hvw hsub

theorem label_pairs {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {W : Finset ι} (f : ι → α) (P : Finset (Finset ι))
    (hP : ∀ x ∈ W, ∀ y ∈ W, f x ≠ f y → {x, y} ∈ P)
    {a b : ι} (ha : a ∈ W) (hb : b ∈ W) (hab : f a ≠ f b) :
    W.card - 1 ≤ P.card ∧
    ((∃ c ∈ W, f c ≠ f a ∧ f c ≠ f b) → W.card ≤ P.card) := by
  classical
  let g (x : ι) : Finset ι := if f x = f a then {x,b} else {x,a}
  have hab' : a ≠ b := fun h => hab (congrArg f h)
  have hmaps : Set.MapsTo g (W.erase a) P := by
    intro x hx
    have hxw := Finset.mem_of_mem_erase hx
    by_cases he : f x = f a
    · simpa [g, he] using hP x hxw b hb (fun h => hab (he.symm.trans h))
    · simpa [g, he] using hP x hxw a ha he
  have hcross {x y : ι} (hya : y ≠ a) (hxa : x ≠ a) (eq : ({x,b} : Finset ι) = {y,a}) :
      False := by
    have h : a ∈ ({x,b} : Finset ι) := eq ▸ (by simp)
    simp [hxa.symm, hab'] at h
  have hinj : Set.InjOn g (W.erase a) := by
    intro x hx y hy eq
    have hxa := Finset.ne_of_mem_erase hx
    have hya := Finset.ne_of_mem_erase hy
    by_cases ex : f x = f a <;> by_cases ey : f y = f a
    · have hxb : x ≠ b := fun h => hab (ex ▸ congrArg f h)
      have hmem : x ∈ g y := eq ▸ (show x ∈ g x by simp [g, ex])
      simpa [g, ey, hxb] using hmem
    · exact (hcross hya hxa (by simpa [g, ex, ey] using eq)).elim
    · exact (hcross hxa hya (by simpa [g, ex, ey] using eq.symm)).elim
    · have hmem : x ∈ g y := eq ▸ (show x ∈ g x by simp [g, ex])
      simpa [g, ey, hxa] using hmem
  have hsize := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_erase_of_mem ha] at hsize
  refine ⟨hsize, ?_⟩
  rintro ⟨c, hc, hca, hcb⟩
  have habs : ({b,c} : Finset ι) ∈ P := hP b hb c hc hcb.symm
  have hba := hab'.symm
  have hca' : c ≠ a := fun h => hca (congrArg f h)
  have hcb' : c ≠ b := fun h => hcb (congrArg f h)
  have hmaps' : Set.MapsTo g (W.erase a) (P.erase {b,c}) := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, hmaps hx⟩
    intro eq
    by_cases ex : f x = f a
    · have hmem : c ∈ g x := eq ▸ (by simp)
      have hcx : c = x := by simpa [g, ex, hcb'] using hmem
      exact hca ((congrArg f hcx).trans ex)
    · have hmem : a ∈ ({b,c} : Finset ι) := eq ▸ (show a ∈ g x by simp [g, ex])
      simp [hab', hca'.symm] at hmem
  have hh := Finset.card_le_card_of_injOn g hmaps' hinj
  rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem habs] at hh
  have hpos := Finset.card_pos.mpr (show P.Nonempty from ⟨_, habs⟩)
  omega

theorem pattern_cost {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (W : Finset ι) (F : ι → Finset α) (Q : Finset α) (P : Finset (Finset ι))
    (hW : W.Nonempty) (hQ : Q.card ≤ 3)
    (hmin : ∀ w ∈ W, 2 ≤ (F w).card)
    (hsmall : ∀ w ∈ W, (F w).card = 2 → F w ⊆ Q)
    (hnotall : ∀ x ∈ Q, ¬ ∀ w ∈ W, x ∈ F w)
    (hP : ∀ x ∈ W, ∀ y ∈ W, F x ≠ F y → {x,y} ∈ P) :
    3 * W.card ≤ (∑ w ∈ W, (F w).card) + P.card := by
  classical
  obtain ⟨a, ha⟩ := hW
  have hsum : 2 * W.card ≤ ∑ w ∈ W, (F w).card := by
    simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using Finset.sum_le_sum hmin
  by_cases hvar : ∃ b ∈ W, F a ≠ F b
  · obtain ⟨b, hb, hab⟩ := hvar
    obtain ⟨hbase, hthird⟩ := label_pairs F P hP ha hb hab
    by_cases hbig : ∃ w ∈ W, 2 < (F w).card
    · obtain ⟨w, hw, hlarge⟩ := hbig
      have hrest : 2 * (W.erase w).card ≤ ∑ x ∈ W.erase w, (F x).card := by
        simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using
          Finset.sum_le_sum (s := W.erase w) (fun x hx => hmin x (Finset.mem_of_mem_erase hx))
      rw [Finset.card_erase_of_mem hw] at hrest
      have heq := Finset.sum_erase_add W (fun x => (F x).card) hw
      omega
    · push Not at hbig
      have hc (w : ι) (hw : w ∈ W) : (F w).card = 2 := Nat.le_antisymm (hbig w hw) (hmin w hw)
      have hun : F a ∪ F b ⊆ Q := Finset.union_subset (hsmall a ha (hc a ha)) (hsmall b hb (hc b hb))
      have hi := Finset.card_union_add_card_inter (F a) (F b)
      have huk := (Finset.card_le_card hun).trans hQ
      rw [hc a ha, hc b hb] at hi
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (F a ∩ F b).card by omega)
      have hqa := (Finset.mem_inter.mp hq).1
      have hqb := (Finset.mem_inter.mp hq).2
      have h := hnotall q (hsmall a ha (hc a ha) hqa)
      push Not at h
      obtain ⟨c, hc', hqc⟩ := h
      have hp := hthird ⟨c, hc', fun eq => hqc (eq ▸ hqa), fun eq => hqc (eq ▸ hqb)⟩
      omega
  · push Not at hvar
    have hthree (w : ι) (hw : w ∈ W) : 3 ≤ (F w).card := by
      by_contra hh
      have hm := hmin w hw
      have h2 : (F w).card = 2 := by omega
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (F w).card by omega)
      apply hnotall q (hsmall w hw h2 hq)
      intro v hv
      rwa [←hvar v hv, hvar w hw]
    have hs : 3 * W.card ≤ ∑ w ∈ W, (F w).card := by
      simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using Finset.sum_le_sum hthree
    omega

theorem parent_card {m n : ℕ} {T r : Finset (Fin m)} (hT : T.card = n+1)
    (hr : r.card+1=n) (hrt : r ⊆ T) : (((T.powersetCard n).filter (r ⊆ ·))).card = 2 := by
  classical
  have heq : ((T.powersetCard n).filter (r ⊆ ·)) = (T \ r).image (fun x => insert x r) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsT, hrs⟩ := Finset.mem_filter.mp hs
      obtain ⟨hst, hsc⟩ := Finset.mem_powersetCard.mp hsT
      have hd : (s \ r).card = 1 := by rw [Finset.card_sdiff_of_subset hrs]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (s \ r).card by omega)
      obtain ⟨hxs, hxr⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hst hxs, hxr⟩,
        Finset.eq_of_subset_of_card_le (Finset.insert_subset hxs hrs) (by rw [Finset.card_insert_of_notMem hxr]; omega)⟩
    · intro hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hxt, hxr⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hxt hrt, by rw [Finset.card_insert_of_notMem hxr, hr]⟩, Finset.subset_insert _ _⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_sdiff_of_subset hrt, hT]
  · omega
  · intro x hx y _ heq
    change insert x r = insert y r at heq
    have hmem : x ∈ insert y r := heq ▸ Finset.mem_insert_self x r
    exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp hx).2

theorem child_subface {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (_hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : (∀ s ∈ M, ∀ v : Fin m, v ∉ s → ∃ t ∈ M, t ≠ s ∧ t ⊆ insert v s)) (hw : w ∉ T)
    {s : Finset (Fin m)} (hs : s ∈ M) (hst : s ⊆ T) :
    ∃ r ∈ ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M)), r ⊆ s := by
  classical
  have hws : w ∉ s := fun h => hw (hst h)
  obtain ⟨t, htM, hne, hts⟩ := hstop s hs w hws
  have hwt : w ∈ t := by
    by_contra hno
    apply hne
    apply Finset.eq_of_subset_of_card_le _ ((hcard s hs).trans (hcard t htM).symm).le
    intro x hx
    exact (Finset.mem_insert.mp (hts hx)).resolve_left (fun eq => hno (eq ▸ hx))
  have hrs : t.erase w ⊆ s := by
    intro x hx
    exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
  refine ⟨t.erase w, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hrs.trans hst, ?_⟩, ?_⟩, hrs⟩
  · rw [Finset.card_erase_of_mem hwt, hcard t htM]
  · simpa [Finset.insert_erase hwt] using htM

theorem second_child {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : (∀ s ∈ M, ∀ v : Fin m, v ∉ s → ∃ t ∈ M, t ≠ s ∧ t ⊆ insert v s)) (hw : w ∉ T)
    {r s : Finset (Fin m)} (hr : r ∈ ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))) (hs : s ∈ ((T.powersetCard n).filter (r ⊆ ·))) (hsm : s ∉ M) :
    ∃ r' ∈ ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M)), r' ≠ r ∧ r' ⊆ s := by
  classical
  obtain ⟨hrT, hwr⟩ := Finset.mem_filter.mp hr
  obtain ⟨hrt, hrc⟩ := Finset.mem_powersetCard.mp hrT
  obtain ⟨hsT, hrs⟩ := Finset.mem_filter.mp hs
  obtain ⟨hst, hsc⟩ := Finset.mem_powersetCard.mp hsT
  have hdiff : (s \ r).card=1 := by rw [Finset.card_sdiff_of_subset hrs, hsc, hrc]; omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (s \ r).card by omega)
  obtain ⟨hvs,hvr⟩ := Finset.mem_sdiff.mp hv
  have hws : w ∉ s := fun h => hw (hst h)
  have hvw : v ≠ w := fun eq => hws (eq ▸ hvs)
  have heq : insert v r = s := Finset.eq_of_subset_of_card_le (Finset.insert_subset hvs hrs)
    (by rw [Finset.card_insert_of_notMem hvr, hrc, hsc]; omega)
  obtain ⟨t,htM,hne,hts⟩ := hstop (insert w r) hwr v (by simp [hvw,hvr])
  rw [Finset.insert_comm, heq] at hts
  have hwt : w ∈ t := by
    by_contra hno
    apply hsm
    have eq : t = s := Finset.eq_of_subset_of_card_le (fun x hx =>
      (Finset.mem_insert.mp (hts hx)).resolve_left (fun e => hno (e ▸ hx))) ((hsc.trans (hcard t htM).symm).le)
    exact eq ▸ htM
  have hsub : t.erase w ⊆ s := by
    intro x hx
    exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
  refine ⟨t.erase w, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub.trans hst, ?_⟩, ?_⟩, ?_, hsub⟩
  · rw [Finset.card_erase_of_mem hwt, hcard t htM]
  · simpa [Finset.insert_erase hwt] using htM
  · intro eq
    apply hne
    rw [←eq, Finset.insert_erase hwt]

theorem cover_count {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : (∀ s ∈ M, ∀ v : Fin m, v ∉ s → ∃ t ∈ M, t ≠ s ∧ t ⊆ insert v s)) (hw : w ∉ T) (hT : T.card=n+1) :
    (M.filter (· ⊆ T)).card ≤ 2 * (((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))).card := by
  classical
  let D := ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))
  have hsub : M.filter (· ⊆ T) ⊆ D.biUnion (fun face : Finset (Fin m) => (T.powersetCard n).filter (face ⊆ ·)) := by
    intro s hs
    obtain ⟨hm,hst⟩ := Finset.mem_filter.mp hs
    obtain ⟨r, hr, hrs⟩ := child_subface hn hcard hstop hw hm hst
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hst,hcard s hm⟩,hrs⟩⟩
  have hv (r : Finset (Fin m)) (hr : r ∈ D) : (((T.powersetCard n).filter (r ⊆ ·))).card=2 := by
    obtain ⟨hrt,hrc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1
    exact parent_card hT (by omega) hrt
  have k := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [Finset.sum_congr rfl hv] at k
  simpa [Nat.nsmul_eq_mul,Nat.mul_comm] using k

theorem parents_selected {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)} {w : Fin m}
    (hn : 2 ≤ n) (hcard : ∀ s ∈ M, s.card=n) (hstop : (∀ s ∈ M, ∀ v : Fin m, v ∉ s → ∃ t ∈ M, t ≠ s ∧ t ⊆ insert v s)) (hw : w ∉ T) (hT : T.card=n+1)
    (hthree : (M.filter (· ⊆ T)).card=3) (htwo : (((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))).card=2)
    {r : Finset (Fin m)} (hr : r ∈ ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))) :
    ((T.powersetCard n).filter (r ⊆ ·)) ⊆ M.filter (· ⊆ T) := by
  classical
  intro s hs
  obtain ⟨hsT,_⟩ := Finset.mem_filter.mp hs
  have hst := (Finset.mem_powersetCard.mp hsT).1
  refine Finset.mem_filter.mpr ⟨?_,hst⟩
  by_contra hsm
  obtain ⟨q,hq,hqr,hqs⟩ := second_child hn hcard hstop hw hr hs hsm
  have hd : ({r,q} : Finset (Finset (Fin m))).card=2 := Finset.card_pair hqr.symm
  have heq : ({r,q} : Finset (Finset (Fin m))) = ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M)) :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hq)) (by omega)
  let A := M.filter (· ⊆ T)
  let U := ((T.powersetCard n).filter (r ⊆ ·)) ∪ ((T.powersetCard n).filter (q ⊆ ·))
  have hsub : insert s A ⊆ U := by
    apply Finset.insert_subset (Finset.mem_union_left _ hs)
    intro t ht
    obtain ⟨htM,htt⟩ := Finset.mem_filter.mp ht
    obtain ⟨r',hr',hrt⟩ := child_subface hn hcard hstop hw htM htt
    have hmem : r' ∈ ({r,q} : Finset (Finset (Fin m))) := heq ▸ hr'
    have hp : t ∈ ((T.powersetCard n).filter (r' ⊆ ·)) := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨htt,hcard t htM⟩,hrt⟩
    rcases Finset.mem_insert.mp hmem with e | e
    · exact Finset.mem_union_left _ (e ▸ hp)
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mp e ▸ hp)
  have hrc (x : Finset (Fin m)) (hx : x ∈ ((T.powersetCard (n-1)).filter (fun trace => insert w trace ∈ M))) : (((T.powersetCard n).filter (x ⊆ ·))).card=2 := by
    obtain ⟨hxt,hxc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hx).1
    exact parent_card hT (by omega) hxt
  have hsi : s ∈ ((T.powersetCard n).filter (r ⊆ ·)) ∩ ((T.powersetCard n).filter (q ⊆ ·)) :=
    Finset.mem_inter.mpr ⟨hs, Finset.mem_filter.mpr ⟨hsT,hqs⟩⟩
  have hpos : 0 < (((T.powersetCard n).filter (r ⊆ ·)) ∩ ((T.powersetCard n).filter (q ⊆ ·))).card := Finset.card_pos.mpr ⟨s,hsi⟩
  have hcnt := Finset.card_union_add_card_inter (((T.powersetCard n).filter (r ⊆ ·))) (((T.powersetCard n).filter (q ⊆ ·)))
  change U.card + _ = _ at hcnt
  rw [hrc r hr, hrc q hq] at hcnt
  have hsA : s ∉ A := fun h => hsm (Finset.mem_filter.mp h).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hsA] at hle
  change A.card=3 at hthree
  omega

theorem marked_card {m n : ℕ} {A : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (hn : 2 ≤ n) (hT : T.card=n+1) (hA : A.card=3) : (((T.powersetCard (n-1)).filter (fun face => ((T.powersetCard n).filter (face ⊆ ·)) ⊆ A))).card ≤ 3 := by
  classical
  have hgeom (r : Finset (Fin m)) (hr : r ∈ ((T.powersetCard (n-1)).filter (fun face => ((T.powersetCard n).filter (face ⊆ ·)) ⊆ A))) : r ⊆ T ∧ r.card=n-1 :=
    Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1
  have hmap : Set.MapsTo (fun face : Finset (Fin m) => (T.powersetCard n).filter (face ⊆ ·)) (((T.powersetCard (n-1)).filter (fun face => ((T.powersetCard n).filter (face ⊆ ·)) ⊆ A))) (A.powersetCard 2) := by
    intro r hr
    obtain ⟨hrt,hrc⟩ := hgeom r hr
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hr).2,parent_card hT (by omega) hrt⟩
  have hinj : Set.InjOn (fun face : Finset (Fin m) => (T.powersetCard n).filter (face ⊆ ·)) (((T.powersetCard (n-1)).filter (fun face => ((T.powersetCard n).filter (face ⊆ ·)) ⊆ A))) := by
    intro r hr q hq e
    obtain ⟨a,b,hab,hp⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (hmap hr)).2
    have hrp (x : Finset (Fin m)) (hx : x ∈ ((T.powersetCard (n-1)).filter (fun face => ((T.powersetCard n).filter (face ⊆ ·)) ⊆ A))) (hxp : ((T.powersetCard n).filter (x ⊆ ·))={a,b}) : x=a∩b := by
      have ha : a ∈ ((T.powersetCard n).filter (x ⊆ ·)) := by rw [hxp]; simp
      have hb : b ∈ ((T.powersetCard n).filter (x ⊆ ·)) := by rw [hxp]; simp
      have hxa := (Finset.mem_filter.mp ha).2
      have hxb := (Finset.mem_filter.mp hb).2
      have hca := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ha).1).2
      have hcb := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
      have hlt : (a∩b).card < a.card := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
        intro hi
        have hsub : a ⊆ b := hi ▸ Finset.inter_subset_right
        exact hab (Finset.eq_of_subset_of_card_le hsub (by omega))
      exact Finset.eq_of_subset_of_card_le (Finset.subset_inter hxa hxb) (by have := (hgeom x hx).2; omega)
    exact (hrp r hr hp).trans (hrp q hq (e.symm.trans hp)).symm
  have hh := Finset.card_le_card_of_injOn (fun face : Finset (Fin m) => (T.powersetCard n).filter (face ⊆ ·)) hmap hinj
  rw [Finset.card_powersetCard,hA] at hh
  exact hh

/-! ## Completing a complex with few missing ridges -/

theorem cost_of_odd {m n : ℕ} {Y : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (hn : 2 ≤ n) (hu : 2 ≤ m-n) (ha : Acyclic Y)
    (hl : ∀ s : Finset (Fin m), s.card=n-1 → s∈Y)
    (hstop : (∀ s ∈ ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))), ∀ v : Fin m, v ∉ s → ∃ t ∈ ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))), t ≠ s ∧ t ⊆ insert v s)) (hT : T.card=n+1)
    (ho : Odd ((((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))).filter (· ⊆ T)).card)) :
    3*(m-n) ≤ ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))).card := by
  classical
  let M := (Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))
  let A := M.filter (· ⊆ T)
  let F := fun vertex : Fin m => (T.powersetCard (n-1)).filter (fun trace => insert vertex trace ∈ M)
  let P := ((M.filter (fun face => (face \ T).card = 2)).image (fun face => face \ T))
  let W := Tᶜ
  have hcard (s : Finset (Fin m)) (hs : s ∈ M) : s.card=n := (Finset.mem_filter.mp hs).2.1
  have hwc : W.card = m-(n+1) := by simp [W,Finset.card_compl,hT]
  have hwne : W.Nonempty := Finset.card_pos.mp (by omega)
  have htally : A.card + (∑ w ∈ W, (F w).card) + P.card ≤ M.card := layer_tally hn hT hcard
  have hodd : Odd A.card := ho
  have hate : A.card ≠ 1 := by
    intro hone
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
    have hsm : s ∈ A := hs ▸ Finset.mem_singleton_self s
    obtain ⟨hsM,hst⟩ := Finset.mem_filter.mp hsm
    have hsT : 0 < (T \ s).card := by rw [Finset.card_sdiff_of_subset hst,hT,hcard s hsM]; omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hsT
    obtain ⟨hwt,hws⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨t,htM,htne,hts⟩ := hstop s hsM w hws
    have htm : t ∈ A := Finset.mem_filter.mpr ⟨htM,hts.trans (Finset.insert_subset hwt hst)⟩
    exact htne (Finset.mem_singleton.mp (hs ▸ htm))
  have hcover (w : Fin m) (hw : w ∈ W) : A.card ≤ 2*(F w).card :=
    cover_count hn hcard hstop (Finset.mem_compl.mp hw) hT
  by_cases hthree : A.card=3
  · let Q := ((T.powersetCard (n-1)).filter (fun face => ((T.powersetCard n).filter (face ⊆ ·)) ⊆ A))
    have hQ : Q.card ≤ 3 := marked_card hn hT hthree
    have hmin (w : Fin m) (hw : w ∈ W) : 2 ≤ (F w).card := by have := hcover w hw; omega
    have hsmall (w : Fin m) (hw : w ∈ W) (hc : (F w).card=2) : F w ⊆ Q := by
      intro r hr
      have hpow := (Finset.mem_filter.mp hr).1
      exact Finset.mem_filter.mpr ⟨hpow, parents_selected hn hcard hstop (Finset.mem_compl.mp hw) hT hthree hc hr⟩
    have hnot (r : Finset (Fin m)) (hr : r ∈ Q) : ¬ ∀ w ∈ W, r ∈ F w := by
      intro hall
      obtain ⟨hpow,hpar⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrt,hrc⟩ := Finset.mem_powersetCard.mp hpow
      obtain ⟨v,hvr,hyes⟩ := no_missing_star hn ha hl hrc (by omega)
      by_cases hvt : v ∈ T
      · have hp : insert v r ∈ ((T.powersetCard n).filter (r ⊆ ·)) := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hvt hrt,
            by rw [Finset.card_insert_of_notMem hvr,hrc]; omega⟩, Finset.subset_insert _ _⟩
        have hmiss : insert v r ∈ M := (Finset.mem_filter.mp (hpar hp)).1
        exact (Finset.mem_filter.mp hmiss).2.2 hyes
      · have hchild := hall v (Finset.mem_compl.mpr hvt)
        have hmiss : insert v r ∈ M := (Finset.mem_filter.mp hchild).2
        exact (Finset.mem_filter.mp hmiss).2.2 hyes
    have hpair (v : Fin m) (hv : v ∈ W) (w : Fin m) (hw : w ∈ W) (hne : F v ≠ F w) : {v,w} ∈ P :=
      unlike_forces_pair hn hT hcard hstop (Finset.mem_compl.mp hv) (Finset.mem_compl.mp hw) hne
    have hcost := pattern_cost W F Q P hwne hQ hmin hsmall hnot hpair
    change 3*(m-n) ≤ M.card
    omega
  · obtain ⟨k,hk⟩ := hodd
    have hfive : 5 ≤ A.card := by omega
    have hlarge (w : Fin m) (hw : w ∈ W) : 3 ≤ (F w).card := by have := hcover w hw; omega
    have hsum : 3*W.card ≤ ∑ w ∈ W, (F w).card := by
      simpa [Nat.nsmul_eq_mul,Nat.mul_comm] using Finset.sum_le_sum hlarge
    change 3*(m-n) ≤ M.card
    omega

theorem three_dense_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hu : 2 ≤ m - n)
    (hn : 0 < n) (hX : IsComplex X) (hd : HasDim X n)
    (hv : ∀ v : Fin m, {v} ∈ X) (ha : Acyclic X)
    (hbound : ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ X))).card ≤ 3 * (m - n) - 1) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n → s ∈ Y := by
  classical
  by_cases hdim : n = 1
  · subst n
    refine ⟨X, Finset.Subset.rfl, hX, hd, ha, ?_⟩
    intro s hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
    exact hv v
  have hn2 : 2 ≤ n := by omega
  let S := Finset.univ.filter (fun Y : Finset (Finset (Fin m)) =>
    X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have hinit : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, hinit⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  have hstrict (Z : Finset (Finset (Fin m))) (hs : Y ⊂ Z)
      (hc : IsComplex Z) (hz : HasDim Z n) (haZ : Acyclic Z) : False := by
    have hzS : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hXY.trans (Finset.ssubset_iff_subset_ne.mp hs).1, hc, hz, haZ⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (hmax Z hzS)
  have hsub : (Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y)) ⊆ (Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ X)) := by
    intro t ht
    obtain ⟨hu, hc, hy⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hu, hc, fun hx => hy (hXY hx)⟩
  have hle := (Finset.card_le_card hsub).trans hbound
  have hlower := lower_face_of_maximal_three hn2 hY hyd hya hle hstrict
  have hstop : (∀ s ∈ ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))), ∀ v : Fin m, v ∉ s → ∃ t ∈ ((Finset.univ.filter (fun face : Finset (Fin m) => face.card = n ∧ face ∉ Y))), t ≠ s ∧ t ⊆ insert v s) := by
    intro s hs v hvs
    obtain ⟨_, hsc, hsm⟩ := Finset.mem_filter.mp hs
    by_contra hno
    have hother (t : Finset (Fin m)) (hts : t ⊆ insert v s) (htc : t.card = n) (hne : t ≠ s) :
        t ∈ Y := by
      by_contra hmiss
      exact hno ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc, hmiss⟩, hne, hts⟩
    obtain ⟨hss, hc, hzd, hza, _, _⟩ := expand_missing_ridge hY hyd hya hn2 hsc hsm hvs hother
    exact hstrict _ hss hc hzd hza
  refine ⟨Y, hXY, hY, hyd, hya, ?_⟩
  intro e he
  by_contra hmiss
  obtain ⟨T, hT, hodd⟩ := exists_odd_missing_coface hn2 hya hlower he hmiss
  have hcost := cost_of_odd hn2 hu hya hlower hstop hT hodd
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_364725.main := by
  intro h1 h2 n m X hn hX hd hv ha
  by_cases hsmall : m ≤ n + 3
  · exact small_codimension_extension hsmall hn hX hd ha
  have hlarge : n + 4 ≤ m := by omega
  have hu : 2 ≤ m - n := by omega
  by_cases hn1 : n = 1
  · subst n
    exact dimension_one X hX hd hv ha
  by_cases hn2 : n = 2
  · subst n
    exact dimension_two X hX hd hv ha
  have hn3 : 3 ≤ n := by omega
  let missingCount (W : Finset (Finset (Fin m))) :=
    (Finset.univ.filter (fun s : Finset (Fin m) => s.card = n ∧ s ∉ W)).card
  by_cases hdense : missingCount X ≤ 3 * (m - n) - 1
  · exact three_dense_extension hu hn hX hd hv ha hdense
  have finish (W : Finset (Finset (Fin m))) (hc : IsComplex W) (hw : HasDim W n)
      (hvw : ∀ v : Fin m, {v} ∈ W) (haw : Acyclic W)
      (hl : ∀ s : Finset (Fin m), s.card = n-1 → s ∈ W) :
      ∃ Z : Finset (Finset (Fin m)), W ⊆ Z ∧ IsComplex Z ∧ HasDim Z n ∧ Acyclic Z ∧
        ∀ s : Finset (Fin m), s.card = n → s ∈ Z := by
    by_cases hremaining : 3 * (m - n) ≤ missingCount W
    · exact h2 n m W hn3 hlarge hremaining hc hw hvw haw hl
    · exact three_dense_extension hu hn hc hw hvw haw (by change missingCount W ≤ 3*(m-n)-1; omega)
  obtain ⟨Y, hXY, hY, hyd, hya, hpair⟩ := complete_edges (by omega) hX hd hv ha
  have hyv (v : Fin m) : {v} ∈ Y := hXY (hv v)
  have hedges (s : Finset (Fin m)) (hs : s.card=2) : s∈Y := by
    obtain ⟨u,v,_,rfl⟩ := Finset.card_eq_two.mp hs
    exact hpair u v
  by_cases hthree : n=3
  · obtain ⟨Z,hYZ,hZ,hzd,hza,hzs⟩ := finish Y hY hyd hyv hya (fun s hs => hedges s (by omega))
    exact ⟨Z,hXY.trans hYZ,hZ,hzd,hza,hzs⟩
  · by_cases hremaining : 3*(m-n) ≤ missingCount Y
    · obtain ⟨U,hYU,hU,hud,hua,hus⟩ := h1 n m Y (by omega) hlarge hremaining hY hyd hyv hya hedges
      obtain ⟨Z,hUZ,hZ,hzd,hza,hzs⟩ := finish U hU hud (fun v => hYU (hyv v)) hua hus
      exact ⟨Z,(hXY.trans hYU).trans hUZ,hZ,hzd,hza,hzs⟩
    · obtain ⟨Z,hYZ,hZ,hzd,hza,hzs⟩ := three_dense_extension hu hn hY hyd hyv hya
        (by change missingCount Y ≤ 3*(m-n)-1; omega)
      exact ⟨Z,hXY.trans hYZ,hZ,hzd,hza,hzs⟩

end OMA.R_mo_364725_R2
