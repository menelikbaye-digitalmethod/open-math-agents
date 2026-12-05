import OMAReductions.R_arxiv_1908_11300_R1_H1_R1
import Mathlib

/-!
Sorting the list of circuits only renames the vertices. For every sorted
list with at most 24 vertices, the checked table provides a permutation of
the vertex labels with distinct directed differences. The check compares
each table entry against the complete enumeration of sorted odd shapes.
The two-triangle case also has a uniform construction: alternate the small
and large labels on the odd circuit and adjust the last three or five
positions, leaving two small signed differences for the triangles.
The cardinality argument follows the parent reduction.
-/

namespace OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R1

open OMA.S_arxiv_1908_11300

private theorem circuit_equiv {xs ys : List ℕ} (h : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i : Fin xs.length, xs[i] = ys[e i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _,fun i => Fin.elim0 i⟩
  | @cons a xs ys _ ih =>
    obtain ⟨e,he⟩ := ih
    let ee := (finSuccEquiv xs.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv ys.length).symm)
    refine ⟨ee,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [ee]
    · simpa [ee] using he j
  | swap a b l =>
    let e : Equiv.Perm (Fin (l.length+2)) := Equiv.swap 0 1
    refine ⟨e,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [e]
    · change (b::a::l)[(1 : Fin (l.length+2))] = (a::b::l)[e 1]
      simp [e]
    · have h0 : k.succ.succ ≠ (0 : Fin (l.length+2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : k.succ.succ ≠ (1 : Fin (l.length+2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      change (a::b::l).get k.succ.succ = (a::b::l).get (e k.succ.succ)
      exact congrArg (a::b::l).get (Equiv.swap_apply_of_ne_of_ne h0 h1).symm
  | trans _ _ ihab ihbc =>
    obtain ⟨e,he⟩ := ihab
    obtain ⟨f,hf⟩ := ihbc
    exact ⟨e.trans f,fun i => (he i).trans (hf (e i))⟩

private theorem rotate_cast {m n : ℕ} (h : m = n) (x : Fin m) :
    finCongr h (finRotate m x) = finRotate n (finCongr h x) := by
  subst n
  rfl

private theorem labeling_of_perm {xs ys : List ℕ} (h : xs.Perm ys) (hy : HasGDL ys) : HasGDL xs := by
  obtain ⟨e,he⟩ := circuit_equiv h
  let v : Vert xs ≃ Vert ys := Equiv.sigmaCongr e (fun i => finCongr (he i))
  have comm (t : Vert xs) : v (next t) = next (v t) := by
    rcases t with ⟨i,j⟩
    change (⟨e i, finCongr (he i) (finRotate _ j)⟩ : Vert ys) =
      ⟨e i, finRotate _ (finCongr (he i) j)⟩
    rw [rotate_cast]
  obtain ⟨g,hg⟩ := hy
  let result := (v.trans g).trans (finCongr (Fintype.card_congr v).symm)
  refine ⟨result,?_⟩
  intro x y hxy
  apply v.injective
  apply hg
  change ((g (v (next x)) : ℕ) : ℤ) - (g (v x) : ℕ) =
    ((g (v (next y)) : ℕ) : ℤ) - (g (v y) : ℕ) at hxy
  simpa only [comm] using hxy

private def vertices (ks : List ℕ) : List (Vert ks) :=
  (List.finRange ks.length).flatMap (fun i => (List.finRange ks[i]).map (fun j => ⟨i,j⟩))

private theorem mem_vertices {ks : List ℕ} (v : Vert ks) : v ∈ vertices ks := by
  rcases v with ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩

private def label (ks : List ℕ) (packed : ℕ) (v : Vert ks) : ℕ :=
  (packed >>> (6*((ks.take v.1.val).sum+v.2.val))) &&& 63

private def offsetDifference (ks : List ℕ) (packed : ℕ) (v : Vert ks) : ℕ :=
  ks.sum + label ks packed (next v) - label ks packed v

private def uniqueFrom (seen : ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => !(seen.testBit x) && uniqueFrom (seen ||| (1 <<< x)) xs

private theorem uniqueFrom_sound {seen : ℕ} {xs : List ℕ}
    (h : uniqueFrom seen xs = true) : xs.Nodup ∧ ∀ x ∈ xs, seen.testBit x = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons x xs ih =>
    simp only [uniqueFrom, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn,hr⟩ := ih h.2
    have hnot : x ∉ xs := by
      intro hx
      have hh := hr x hx
      simp [Nat.testBit_or, Nat.testBit_shiftLeft] at hh
    refine ⟨List.nodup_cons.mpr ⟨hnot,hn⟩,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · have hh := hr y hy
      simpa only [Nat.testBit_or, Bool.or_eq_false_iff] using
        (Bool.or_eq_false_iff.mp (by rwa [Nat.testBit_or] at hh)).1

private def checkRow (ks : List ℕ) (packed : ℕ) : Bool :=
  let vs := vertices ks
  vs.all (fun v => decide (label ks packed v < ks.sum)) &&
    uniqueFrom 0 (vs.map (label ks packed)) &&
    uniqueFrom 0 (vs.map (offsetDifference ks packed))

private theorem card_vertices (ks : List ℕ) : Fintype.card (Vert ks) = ks.sum := by
  simp only [Vert, Fintype.card_sigma, Fintype.card_fin]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.sum_cons, ← ih]
    simp [Fin.sum_univ_succ]

private theorem checkRow_sound {ks : List ℕ} {packed : ℕ}
    (h : checkRow ks packed = true) : HasGDL ks := by
  simp only [checkRow, Bool.and_eq_true] at h
  obtain ⟨⟨hbound, hnodup⟩, hdif⟩ := h
  have bound (v : Vert ks) : label ks packed v < ks.sum :=
    of_decide_eq_true (List.all_eq_true.mp hbound v (mem_vertices v))
  have inj : Function.Injective (label ks packed) := fun _ _ hv =>
    List.inj_on_of_nodup_map (uniqueFrom_sound hnodup).1 (mem_vertices _) (mem_vertices _) hv
  have diffinj : Function.Injective (offsetDifference ks packed) := fun _ _ hv =>
    List.inj_on_of_nodup_map (uniqueFrom_sound hdif).1 (mem_vertices _) (mem_vertices _) hv
  let f : Vert ks → Fin (Fintype.card (Vert ks)) := fun v => ⟨label ks packed v, by
    rw [card_vertices]; exact bound v⟩
  have hf : Function.Injective f := fun _ _ he => inj (congrArg Fin.val he)
  have hf' := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simp⟩
  refine ⟨Equiv.ofBijective f hf',?_⟩
  intro v w he
  apply diffinj
  change ((label ks packed (next v) : ℕ):ℤ) - (label ks packed v : ℕ) =
    ((label ks packed (next w) : ℕ):ℤ) - (label ks packed w : ℕ) at he
  have hv := bound v
  have hw := bound w
  unfold offsetDifference
  omega

private def oddShapes : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel+1, budget, low => [] ::
    ((List.range (budget+1)).filter (fun k => decide (low ≤ k ∧ k%2 = 1))).flatMap
      (fun k => (oddShapes fuel (budget-k) k).map (List.cons k))

private theorem mem_oddShapes {fuel budget low : ℕ} {ks : List ℕ}
    (hlen : ks.length ≤ fuel) (hsum : ks.sum ≤ budget) (hord : ks.Pairwise (· ≤ ·))
    (hodd : ∀ k ∈ ks, low ≤ k ∧ k % 2 = 1) : ks ∈ oddShapes fuel budget low := by
  induction fuel generalizing ks budget low with
  | zero =>
    have h : ks = [] := List.length_eq_zero_iff.mp (by omega)
    subst ks
    simp [oddShapes]
  | succ fuel ih =>
    cases ks with
    | nil => simp [oddShapes]
    | cons k ks =>
      have hk := hodd k (by simp)
      have hs : k + ks.sum ≤ budget := hsum
      obtain ⟨hle,hor⟩ := List.pairwise_cons.mp hord
      have ht := ih (ks := ks) (budget := budget-k) (low := k)
        (by simpa using hlen) (by omega) hor
        (fun d hd => ⟨hle d hd,(hodd d (List.mem_cons_of_mem _ hd)).2⟩)
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simpa using hk⟩, ?_⟩
      exact List.mem_map.mpr ⟨ks,ht,rfl⟩

private theorem lower_sum (ks : List ℕ) (h : ∀ k ∈ ks, 3 ≤ k) : 3*ks.length ≤ ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hfirst := h k (by simp)
    have htail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons, List.sum_cons]
    omega

private def casesOfSum (n : ℕ) : List (List ℕ) :=
  (oddShapes (n/3) n 3).filter fun ks =>
    decide (ks.sum=n ∧ 3 ≤ ks.length) && ks.any (fun k => decide (5 ≤ k))

private def checkTable (n : ℕ) (rows : Array ℕ) : Bool :=
  (casesOfSum n).zipIdx |>.all fun (ks,i) =>
    match rows[i]? with
    | some packed => checkRow ks packed
    | none => false

private theorem checkTable_sound {n : ℕ} {rows : Array ℕ} (h : checkTable n rows = true)
    {ks : List ℕ} (hs : ks.sum = n) (hlen : 3 ≤ ks.length) (hord : ks.Pairwise (· ≤ ·))
    (hodd : ∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) (h5 : ∃ k ∈ ks, 5 ≤ k) : HasGDL ks := by
  have hlength : ks.length ≤ n/3 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 3), Nat.mul_comm, ← hs]
    exact lower_sum ks (fun k hk => (hodd k hk).1)
  have hraw := mem_oddShapes hlength hs.le hord hodd
  have hsome : ks.any (fun k => decide (5 ≤ k)) = true := by
    rw [List.any_eq_true]
    obtain ⟨k,hk,hk5⟩ := h5
    exact ⟨k,hk,decide_eq_true hk5⟩
  have hmem : ks ∈ casesOfSum n := List.mem_filter.mpr ⟨hraw, by simp [hs,hlen,hsome]⟩
  obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hmem
  have hp : (ks,i) ∈ (casesOfSum n).zipIdx := by
    rw [← Nat.zero_add i, List.mk_add_mem_zipIdx_iff_getElem?]
    rw [List.getElem?_eq_getElem hi, hi']
  have hc := List.all_eq_true.mp h _ hp
  cases ht : rows[i]? with
  | none => simp [ht] at hc
  | some packed => exact checkRow_sound (by simpa only [ht] using hc)

private def zig (m j : ℕ) : ℕ := if j%2=0 then j/2 else 2*m-j/2

private def reorder (m j : ℕ) : ℕ :=
  if m%2=0 then
    if j=2*m-4 then 2*m-2 else
    if j=2*m-3 then 2*m-1 else
    if j=2*m-2 then 2*m-4 else
    if j=2*m-1 then 2*m-3 else j
  else
    if j=2*m-2 then 2*m else
    if j=2*m-1 then 2*m-2 else
    if j=2*m then 2*m-1 else j

private def longLabel (m j : ℕ) := zig m (reorder m j)

private theorem reorder_le {m j : ℕ} (hj : j ≤ 2*m) : reorder m j ≤ 2*m := by
  unfold reorder
  split_ifs <;> omega

private theorem reorder_inj {m j k : ℕ} (hm : 6 ≤ m) (h : reorder m j = reorder m k) : j = k := by
  unfold reorder at h
  split_ifs at h <;> omega

private theorem longLabel_le {m j : ℕ} (hj : j ≤ 2*m) : longLabel m j ≤ 2*m := by
  have hx := reorder_le hj
  unfold longLabel zig
  split_ifs <;> omega

private theorem longLabel_inj {m j k : ℕ} (hm : 6 ≤ m) (hj : j ≤ 2*m) (hk : k ≤ 2*m)
    (h : longLabel m j = longLabel m k) : j = k := by
  apply reorder_inj hm
  have hx := reorder_le hj
  have hy := reorder_le hk
  unfold longLabel zig at h
  split_ifs at h <;> omega

private def nextIndex (m j : ℕ) : ℕ := if j=2*m then 0 else j+1

private def zigDifference (m j : ℕ) : ℤ :=
  if j%2=0 then 2*(m:ℤ)-(j:ℤ) else (j:ℤ)-2*(m:ℤ)

private theorem zig_step {m j : ℕ} (hj : j < 2*m) :
    (zig m (j+1):ℤ) - (zig m j:ℤ) = zigDifference m j := by
  unfold zig zigDifference
  split_ifs <;> omega

private def longDifference (m j : ℕ) : ℤ :=
  if m%2=0 then
    if j<2*m-5 then zigDifference m j else
    if j=2*m-5 then -4 else
    if j=2*m-4 then 2 else
    if j=2*m-3 then -3 else
    if j=2*m-2 then 4 else
    if j=2*m-1 then -2 else -(m:ℤ)
  else
    if j<2*m-3 then zigDifference m j else
    if j=2*m-3 then -2 else
    if j=2*m-2 then -1 else
    if j=2*m-1 then 2 else -((m:ℤ)+1)

private theorem even_tail {m : ℕ} (hm : 6 ≤ m) (hm0 : m%2=0) :
    longLabel m (2*m-5) = m+3 ∧
    longLabel m (2*m-4) = m-1 ∧
    longLabel m (2*m-3) = m+1 ∧
    longLabel m (2*m-2) = m-2 ∧
    longLabel m (2*m-1) = m+2 ∧
    longLabel m (2*m) = m ∧
    longLabel m (0) = 0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold longLabel zig reorder <;>
    simp only [if_pos hm0] <;> split_ifs <;> omega

private theorem odd_tail {m : ℕ} (hm : 6 ≤ m) (hm0 : m%2≠0) :
    longLabel m (2*m-3) = m+2 ∧
    longLabel m (2*m-2) = m ∧
    longLabel m (2*m-1) = m-1 ∧
    longLabel m (2*m) = m+1 ∧
    longLabel m (0) = 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> unfold longLabel zig reorder <;>
    simp only [if_neg hm0] <;> split_ifs <;> omega
private theorem long_step {m j : ℕ} (hm : 6 ≤ m) (hj : j ≤ 2*m) :
    (longLabel m (nextIndex m j):ℤ) - (longLabel m j:ℤ) = longDifference m j := by
  by_cases hm0 : m%2=0
  · by_cases h : j<2*m-5
    · have h₁ : reorder m j = j := by
        unfold reorder
        simp only [if_pos hm0]
        split_ifs <;> omega
      have h₂ : reorder m (j+1) = j+1 := by
        unfold reorder
        simp only [if_pos hm0]
        split_ifs <;> omega
      simpa [longLabel,nextIndex,show j ≠ 2*m by omega,h₁,h₂,longDifference,hm0,h] using
        (zig_step (m:=m) (j:=j) (by omega))
    · obtain ⟨hv0,hv1,hv2,hv3,hv4,hv5,hv6⟩ := even_tail hm hm0
      have hs : j=2*m-5 ∨ j=2*m-4 ∨ j=2*m-3 ∨ j=2*m-2 ∨ j=2*m-1 ∨ j=2*m := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · have hnext : nextIndex m (2*m-5) = 2*m-4 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv0,hv1]
        unfold longDifference
        simp only [if_pos hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m-4) = 2*m-3 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv1,hv2]
        unfold longDifference
        simp only [if_pos hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m-3) = 2*m-2 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv2,hv3]
        unfold longDifference
        simp only [if_pos hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m-2) = 2*m-1 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv3,hv4]
        unfold longDifference
        simp only [if_pos hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m-1) = 2*m := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv4,hv5]
        unfold longDifference
        simp only [if_pos hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m) = 0 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv5,hv6]
        unfold longDifference
        simp only [if_pos hm0]
        split_ifs <;> omega
  · by_cases h : j<2*m-3
    · have h₁ : reorder m j = j := by
        unfold reorder
        simp only [if_neg hm0]
        split_ifs <;> omega
      have h₂ : reorder m (j+1) = j+1 := by
        unfold reorder
        simp only [if_neg hm0]
        split_ifs <;> omega
      simpa [longLabel,nextIndex,show j ≠ 2*m by omega,h₁,h₂,longDifference,hm0,h] using
        (zig_step (m:=m) (j:=j) (by omega))
    · obtain ⟨hv0,hv1,hv2,hv3,hv4⟩ := odd_tail hm hm0
      have hs : j=2*m-3 ∨ j=2*m-2 ∨ j=2*m-1 ∨ j=2*m := by omega
      rcases hs with rfl | rfl | rfl | rfl
      · have hnext : nextIndex m (2*m-3) = 2*m-2 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv0,hv1]
        unfold longDifference
        simp only [if_neg hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m-2) = 2*m-1 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv1,hv2]
        unfold longDifference
        simp only [if_neg hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m-1) = 2*m := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv2,hv3]
        unfold longDifference
        simp only [if_neg hm0]
        split_ifs <;> omega
      · have hnext : nextIndex m (2*m) = 0 := by
          unfold nextIndex
          split_ifs <;> omega
        rw [hnext,hv3,hv4]
        unfold longDifference
        simp only [if_neg hm0]
        split_ifs <;> omega

private theorem longDifference_inj {m j k : ℕ} (hm : 6 ≤ m) (hj : j ≤ 2*m) (hk : k ≤ 2*m)
    (h : longDifference m j = longDifference m k) : j = k := by
  unfold longDifference zigDifference at h
  split_ifs at h <;> omega

private theorem longDifference_bounds {m j : ℕ} (hm : 6 ≤ m) (hj : j ≤ 2*m) :
    -2*(m:ℤ) ≤ longDifference m j ∧ longDifference m j ≤ 2*(m:ℤ) := by
  unfold longDifference zigDifference
  split_ifs <;> omega

private theorem longDifference_avoid {m j : ℕ} (hm : 6 ≤ m) (hj : j ≤ 2*m) :
    longDifference m j ≠ (if m%2=0 then 3 else 1) ∧
    longDifference m j ≠ (if m%2=0 then -1 else -3) := by
  unfold longDifference zigDifference
  split_ifs <;> omega

private def triangleLabel (m i j : ℕ) : ℕ :=
  let n := 2*m+1
  if i=0 then
    if j=0 then 0 else if j=1 then (if m%2=0 then n+2 else n+3)
    else if m%2=0 then n+5 else n+4
  else
    if j=0 then 1 else if j=1 then (if m%2=0 then n+4 else n+5)
    else if m%2=0 then n+3 else n+2

private def triangleDifference (m i j : ℕ) : ℤ :=
  let n := 2*(m:ℤ)+1
  if i=0 then
    if j=0 then (if m%2=0 then n+2 else n+3) else if j=1 then (if m%2=0 then 3 else 1)
    else if m%2=0 then -(n+5) else -(n+4)
  else
    if j=0 then (if m%2=0 then n+3 else n+4) else if j=1 then (if m%2=0 then -1 else -3)
    else if m%2=0 then -(n+2) else -(n+1)

private theorem triangle_label_range {m i j : ℕ} (hi : i < 2) (hj : j < 3) :
    triangleLabel m i j < 2*m+7 ∧
    (triangleLabel m i j < 2 ∨ 2*m+3 ≤ triangleLabel m i j) := by
  by_cases he : m%2=0 <;> interval_cases i <;> interval_cases j <;>
    simp [triangleLabel,he]

private theorem triangle_labels_inj {m i j k l : ℕ}
    (hi : i < 2) (hj : j < 3) (hk : k < 2) (hl : l < 3)
    (h : triangleLabel m i j = triangleLabel m k l) : i = k ∧ j = l := by
  by_cases he : m%2=0 <;> interval_cases i <;> interval_cases j <;>
    interval_cases k <;> interval_cases l <;> simp [triangleLabel,he] at h ⊢

private theorem triangle_step {m i j : ℕ} (hi : i < 2) (hj : j < 3) :
    (triangleLabel m i ((j+1)%3):ℤ) - (triangleLabel m i j:ℤ) = triangleDifference m i j := by
  by_cases he : m%2=0 <;> interval_cases i <;> interval_cases j <;>
    norm_num [triangleLabel,triangleDifference,he] <;> ring

private theorem triangle_differences_inj {m i j k l : ℕ} (hm : 6 ≤ m)
    (hi : i < 2) (hj : j < 3) (hk : k < 2) (hl : l < 3)
    (h : triangleDifference m i j = triangleDifference m k l) : i = k ∧ j = l := by
  by_cases he : m%2=0 <;> interval_cases i <;> interval_cases j <;>
    interval_cases k <;> interval_cases l <;> simp [triangleDifference,he] at h ⊢ <;> omega

private theorem different_edges {m i j k : ℕ} (hm : 6 ≤ m)
    (hi : i < 2) (hj : j < 3) (hk : k ≤ 2*m) :
    triangleDifference m i j ≠ longDifference m k := by
  obtain ⟨hlo,hhi⟩ := longDifference_bounds hm hk
  obtain ⟨hpos,hneg⟩ := longDifference_avoid hm hk
  intro heq
  by_cases he : m%2=0 <;> interval_cases i <;> interval_cases j <;>
    simp [triangleDifference,he] at heq <;> simp [he] at hpos hneg <;> omega

private abbrev TripleVertices (m : ℕ) := Vert [3,3,2*m+1]

private theorem component_width (m : ℕ) (i : Fin ([3,3,2*m+1] : List ℕ).length) :
    ([3,3,2*m+1] : List ℕ)[i] = if i.val < 2 then 3 else 2*m+1 := by
  fin_cases i <;> rfl

private theorem vertex_in_small {m : ℕ} (v : TripleVertices m) (h : v.1.val < 2) : v.2.val < 3 := by
  exact v.2.isLt.trans_le (by rw [component_width, if_pos h])

private theorem vertex_in_long {m : ℕ} (v : TripleVertices m) (h : ¬ v.1.val < 2) : v.2.val ≤ 2*m := by
  exact Nat.lt_succ_iff.mp (v.2.isLt.trans_le (by rw [component_width, if_neg h]))

private def forestLabel (m : ℕ) (v : TripleVertices m) : ℕ :=
  if v.1.val < 2 then triangleLabel m v.1.val v.2.val else 2 + longLabel m v.2.val

private def forestDifference (m : ℕ) (v : TripleVertices m) : ℤ :=
  if v.1.val < 2 then triangleDifference m v.1.val v.2.val else longDifference m v.2.val

private theorem vertex_ext {m : ℕ} {v w : TripleVertices m}
    (hi : v.1.val = w.1.val) (hj : v.2.val = w.2.val) : v = w := by
  obtain ⟨i,j⟩ := v
  obtain ⟨k,l⟩ := w
  obtain rfl : i=k := Fin.ext hi
  exact congrArg (Sigma.mk i) (Fin.ext hj)

private theorem successor_value {ks : List ℕ} (v : Vert ks) :
    (next v).2.val = (v.2.val+1) % ks[v.1] := by
  let _ := v.2.neZero
  change (finRotate _ v.2).val = _
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem forest_step {m : ℕ} (hm : 6 ≤ m) (v : TripleVertices m) :
    (forestLabel m (next v):ℤ)-(forestLabel m v:ℤ) = forestDifference m v := by
  have first : (next v).1 = v.1 := rfl
  simp only [forestLabel,forestDifference,first,successor_value,component_width]
  by_cases h : v.1.val < 2
  · simp only [if_pos h]
    exact triangle_step h (vertex_in_small v h)
  · simp only [if_neg h, Nat.cast_add, Nat.cast_ofNat, add_sub_add_left_eq_sub]
    have hv := vertex_in_long v h
    have hnext : (v.2.val+1)%(2*m+1) = nextIndex m v.2.val := by
      unfold nextIndex
      split_ifs with hlast
      · rw [hlast, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hnext]
    exact long_step hm hv

/-- Two triangles and a long odd circuit admit a labeling extending the alternating-extremes
ordering on the large circuit. The last few labels leave two small differences free for
the triangles. Their other differences lie outside the range of the large circuit. -/
private theorem two_triangles (m : ℕ) (hm : 6 ≤ m) : HasGDL [3,3,2*m+1] := by
  have bound (v : TripleVertices m) : forestLabel m v < 2*m+7 := by
    unfold forestLabel
    split_ifs with h
    · exact (triangle_label_range (m := m) h (vertex_in_small v h)).1
    · have hh := longLabel_le (vertex_in_long v h)
      omega
  let f : TripleVertices m → Fin (Fintype.card (TripleVertices m)) := fun v =>
    ⟨forestLabel m v, by rw [card_vertices]; have := bound v; simp; omega⟩
  have inj : Function.Injective f := by
    intro v w he
    have heq : forestLabel m v = forestLabel m w := congrArg Fin.val he
    have iv : v.1.val < 3 := v.1.isLt
    have iw : w.1.val < 3 := w.1.isLt
    unfold forestLabel at heq
    by_cases hv : v.1.val < 2 <;> by_cases hw : w.1.val < 2
    · rw [if_pos hv,if_pos hw] at heq
      obtain ⟨h1,h2⟩ := triangle_labels_inj hv (vertex_in_small v hv) hw (vertex_in_small w hw) heq
      exact vertex_ext h1 h2
    · rw [if_pos hv,if_neg hw] at heq
      have hl := longLabel_le (vertex_in_long w hw)
      have ht := (triangle_label_range (m := m) hv (vertex_in_small v hv)).2
      omega
    · rw [if_neg hv,if_pos hw] at heq
      have hl := longLabel_le (vertex_in_long v hv)
      have ht := (triangle_label_range (m := m) hw (vertex_in_small w hw)).2
      omega
    · rw [if_neg hv,if_neg hw] at heq
      exact vertex_ext (by omega) (longLabel_inj hm (vertex_in_long v hv) (vertex_in_long w hw) (by omega))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp⟩)
  refine ⟨e,?_⟩
  intro v w he
  change (forestLabel m (next v):ℤ)-(forestLabel m v:ℤ) =
    (forestLabel m (next w):ℤ)-(forestLabel m w:ℤ) at he
  rw [forest_step hm v,forest_step hm w] at he
  have iv : v.1.val < 3 := v.1.isLt
  have iw : w.1.val < 3 := w.1.isLt
  unfold forestDifference at he
  by_cases hv : v.1.val < 2 <;> by_cases hw : w.1.val < 2
  · rw [if_pos hv,if_pos hw] at he
    obtain ⟨h1,h2⟩ := triangle_differences_inj hm hv (vertex_in_small v hv) hw (vertex_in_small w hw) he
    exact vertex_ext h1 h2
  · rw [if_pos hv,if_neg hw] at he
    exact False.elim (different_edges hm hv (vertex_in_small v hv) (vertex_in_long w hw) he)
  · rw [if_neg hv,if_pos hw] at he
    exact False.elim (different_edges hm hw (vertex_in_small w hw) (vertex_in_long v hv) he.symm)
  · rw [if_neg hv,if_neg hw] at he
    exact vertex_ext (by omega) (longDifference_inj hm (vertex_in_long v hv) (vertex_in_long w hw) he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_0 : ∃ rows : Array ℕ, checkTable 0 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_1 : ∃ rows : Array ℕ, checkTable 1 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_2 : ∃ rows : Array ℕ, checkTable 2 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_3 : ∃ rows : Array ℕ, checkTable 3 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_4 : ∃ rows : Array ℕ, checkTable 4 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_5 : ∃ rows : Array ℕ, checkTable 5 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_6 : ∃ rows : Array ℕ, checkTable 6 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_7 : ∃ rows : Array ℕ, checkTable 7 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_8 : ∃ rows : Array ℕ, checkTable 8 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_9 : ∃ rows : Array ℕ, checkTable 9 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_10 : ∃ rows : Array ℕ, checkTable 10 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_11 : ∃ rows : Array ℕ, checkTable 11 rows = true := by
  refine ⟨#[
  0x62840872400480c5], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_12 : ∃ rows : Array ℕ, checkTable 12 rows = true := by
  refine ⟨#[
  ], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_13 : ∃ rows : Array ℕ, checkTable 13 rows = true := by
  refine ⟨#[
  0x510804a1870893002c3,
  0x728010908b18c0c8141], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_14 : ∃ rows : Array ℕ, checkTable 14 rows = true := by
  refine ⟨#[
  0x20710d00504b24218a303], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_15 : ∃ rows : Array ℕ, checkTable 15 rows = true := by
  refine ⟨#[
  0x314838710d00c24108a18b,
  0xa04c00324810534738608b,
  0xc00e1872892c4043348085], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_16 : ∃ rows : Array ℕ, checkTable 16 rows = true := by
  refine ⟨#[
  0x24e1832cd0081c510f282301,
  0xe08a34f18824330714b101], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_17 : ∃ rows : Array ℕ, checkTable 17 rows = true := by
  refine ⟨#[
  0xb3c61c43002500ce14134808a,
  0x4033c12ce18534424220a1cc,
  0x3c50480c710d3062ce09024a,
  0x418a08825014e3400cb1cc04f,
  0xd2c620f24040510730a083381], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_18 : ∃ rows : Array ℕ, checkTable 18 rows = true := by
  refine ⟨#[
  0xcc10b40f09118e24d008285047,
  0x30700b0500cd24628f385204442,
  0x1c82ca0043cd44914118340e08c], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_19 : ∃ rows : Array ℕ, checkTable 19 rows = true := by
  refine ⟨#[
  0x934e1c62c304f285488010302444,
  0x70854493c428b2120ce341010306,
  0x100833472884413092c400f14e486,
  0x31c030e21014624f2ca09104d112,
  0xa00331214408f40934144620738b,
  0x12920803844484031cd3c914c2c6,
  0x22c41520ca24c2101811c03cd44e], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_20 : ∃ rows : Array ℕ, checkTable 20 rows = true := by
  refine ⟨#[
  0x1024070403c838a4cd44324b306152,
  0x3103c40881523400434ca38624744b,
  0x492902cf18444d3004880ce1c24c5,
  0x21330e00a3414870d010b44f246142,
  0x18744038408948d30f4052c34ca048,
  0x28d08b1434010114cf18e1c4488309], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_21 : ∃ rows : Array ℕ, checkTable 21 rows = true := by
  refine ⟨#[
  0x51930d100a09234b50f10c248387050,
  0x214334a40048650f2ce049113308447,
  0xd04b18f0d328e00c205507084491250,
  0x200e1cf2904c95081112d218314d301,
  0x44c13d11d42c321240900c34a185382,
  0x11142473462921513c308b30e010213,
  0x101053803493d13141c11920ca2024cb,
  0xb3404c148850328e14608740944c10f,
  0x22845052034533803cd0521d02462cc,
  0xc08828950404b0c741315138f346480], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_22 : ∃ rows : Array ℕ, checkTable 22 rows = true := by
  refine ⟨#[
  0x1482442c35003412930953c640c48e1d1,
  0x14e20f0d42861131d104b01240234954c,
  0x29104e20b3151c24901095133c60cd005,
  0x10918a00d51314740254839148c0433cb,
  0x1901443c91cc35154b5034ca200092381,
  0x28844240b3d515350c1890ce3401d2101,
  0x2c300a5453134461cd3c148808e254404,
  0x2c83d315104054428c4890870d019438d], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_23 : ∃ rows : Array ℕ, checkTable 23 rows = true := by
  refine ⟨#[
  0x133c338654a41608010b34720c454149481,
  0x1104a3451162d219038050f087213303255,
  0x758130e0d100d2d32522821445483c6414,
  0x335318809454a1d02c414c44900f381496,
  0x138651501244f1133084032960852c9347,
  0x45900541894853d30ce54c20700d2c244a,
  0x5920c854f14d08c2c910a0513874d0506,
  0x1009548624058c04e2850cb3c8453107354,
  0x1321430e3490d01cb5840521550063d108a,
  0x41d220f39628c0514d008334550b180255,
  0x91475032d619534c08e48040405128f4c8,
  0x1030e2015800d52910923452474c62d410f,
  0x628c04e01535215440f0882511c34c42d6,
  0xb3110520063492934042151c550f08e0d6], ?_⟩
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked_24 : ∃ rows : Array ℕ, checkTable 24 rows = true := by
  refine ⟨#[
  0x3835c548150845024c1d534a00b4cf096184,
  0x4d538f58d00730814945008605250428b5c3,
  0x1432875c825218c5413511104c23963d42c0,
  0x5c14c54061ce5120cf2ca089300348595111,
  0x31615401211539320a24d4474010cb18f097,
  0x18921301158f08450138334531540a4872d7,
  0x1892c05ca2105433844824cd3161d43c5051,
  0x44d0d70424d610e19001214c2885092cf547,
  0x4552962422d30d710e3c0347312406048154,
  0x3455114870460882972505834ce31510f00b,
  0x943d25c32404043062912151474cd04b58e,
  0x4881574001c135550230f3890d62932d1106], ?_⟩
  decide +kernel


private theorem small_certificates (n : ℕ) (hn : n ≤ 24) :
    ∃ rows : Array ℕ, checkTable n rows = true := by
  interval_cases n
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24

/-- Sorted lists containing both a triangle and a longer odd circuit. -/
def H1 : Prop :=
  ∀ ks : List ℕ, ks.Pairwise (· ≤ ·) → 3 ≤ ks.length → 24 < ks.sum →
    (∀ k ∈ ks, 3 ≤ k ∧ k % 2 = 1) → 3 ∈ ks → (∃ k ∈ ks, 5 ≤ k) →
    (∀ m : ℕ, 6 ≤ m → ks ≠ [3,3,2*m+1]) → HasGDL ks

/-- Sorted lists whose circuits all have odd length at least five. -/
def H2 : Prop :=
  ∀ ks : List ℕ, ks.Pairwise (· ≤ ·) → 3 ≤ ks.length → 24 < ks.sum →
    (∀ k ∈ ks, 5 ≤ k ∧ k % 2 = 1) → HasGDL ks

theorem main : H1 → H2 → OMA.R_arxiv_1908_11300_R1_H1_R1.H2 := by
  intro triangles longer ks hlen hodd hlong
  let sorted := ks.mergeSort (fun a b => decide (a ≤ b))
  have hp : sorted.Perm ks := List.mergeSort_perm _ _
  have ho : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) ks
  have hl : 3 ≤ sorted.length := by rwa [hp.length_eq]
  have hd : ∀ k ∈ sorted, 3 ≤ k ∧ k % 2 = 1 := fun k hk => hodd k (hp.mem_iff.mp hk)
  have h5 : ∃ k ∈ sorted, 5 ≤ k := by
    obtain ⟨k,hk,hk5⟩ := hlong
    exact ⟨k,hp.mem_iff.mpr hk,hk5⟩
  apply labeling_of_perm hp.symm
  by_cases hsmall : sorted.sum ≤ 24
  · obtain ⟨rows,hrows⟩ := small_certificates sorted.sum hsmall
    exact checkTable_sound hrows rfl hl ho hd h5
  by_cases ht : 3 ∈ sorted
  · by_cases hfamily : ∃ m : ℕ, 6 ≤ m ∧ sorted = [3,3,2*m+1]
    · obtain ⟨m,hm,he⟩ := hfamily
      rw [he]
      exact two_triangles m hm
    · exact triangles sorted ho hl (by omega) hd ht h5 (fun m hm he => hfamily ⟨m,hm,he⟩)
  · apply longer sorted ho hl (by omega)
    intro k hk
    obtain ⟨hk3,hodd⟩ := hd k hk
    have hne : k ≠ 3 := fun h => ht (h ▸ hk)
    exact ⟨by omega,hodd⟩

end OMA.R_arxiv_1908_11300_R1_H1_R1_H2_R1
