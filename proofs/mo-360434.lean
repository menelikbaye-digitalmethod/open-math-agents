import OMAStatements.S_mo_360434
import Mathlib

open OMA.S_mo_360434
open scoped BigOperators

namespace Mo360434Proof

/-! ### 1. Walks from lists and properties of `pathTo` -/

private lemma getElem_congr_list {α : Type*} {L₁ L₂ : List α} {i₁ i₂ : ℕ}
    (hL : L₁ = L₂) (hi : i₁ = i₂) (h₁ : i₁ < L₁.length) (h₂ : i₂ < L₂.length) :
    L₁[i₁]'h₁ = L₂[i₂]'h₂ := by
  subst hL
  subst hi
  rfl

private def walkOfList {V : Type*} {G : SimpleGraph V} :
    (L : List V) → (hL : L ≠ []) →
    (∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) →
    G.Walk (L.head hL) (L.getLast hL)
  | [a], _, _ => .nil
  | a :: b :: t, _, hadj =>
    .cons (show G.Adj a b from hadj 0 (by simp))
      (walkOfList (b :: t) (List.cons_ne_nil _ _) fun i hi =>
        hadj (i + 1) (by simpa using hi))

private lemma walkOfList_support {V : Type*} {G : SimpleGraph V}
    (L : List V) (hL : L ≠ [])
    (hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]) :
    (walkOfList L hL hadj).support = L := by
  match L with
  | [a] => rfl
  | a :: b :: t =>
    exact congrArg (a :: ·) (walkOfList_support (b :: t) _ _)

private lemma walkOfList_isPath {V : Type*} {G : SimpleGraph V}
    (L : List V) (hL : L ≠ [])
    (hadj : ∀ i (hi : i + 1 < L.length), G.Adj L[i] L[i + 1])
    (hnodup : L.Nodup) :
    (walkOfList L hL hadj).IsPath :=
  (SimpleGraph.Walk.isPath_def _).mpr (by rw [walkOfList_support]; exact hnodup)

private lemma pathTo_isPath {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    (pathTo T r w).IsPath :=
  (T.property.existsUnique_path r w).exists.choose_spec

private lemma pathTo_eq_of_isPath {n : ℕ} (T : LabelledTree n) {r w : Fin n}
    (p : T.val.Walk r w) (hp : p.IsPath) :
    p = pathTo T r w :=
  (T.property.existsUnique_path r w).unique hp (pathTo_isPath T r w)

private lemma pathTo_support_nodup {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    (pathTo T r w).support.Nodup :=
  (pathTo_isPath T r w).support_nodup

private lemma pathTo_support_adj {n : ℕ} (T : LabelledTree n) (r w : Fin n)
    {i : ℕ} (hi : i + 1 < (pathTo T r w).support.length) :
    T.val.Adj ((pathTo T r w).support[i]'(by omega))
      ((pathTo T r w).support[i + 1]'hi) := by
  have hlen : i < (pathTo T r w).length := by
    have := (pathTo T r w).length_support
    omega
  rw [SimpleGraph.Walk.support_getElem_eq_getVert, SimpleGraph.Walk.support_getElem_eq_getVert]
  exact (pathTo T r w).adj_getVert_succ hlen

private noncomputable def nextToward {n : ℕ} (T : LabelledTree n) (r x : Fin n) : Fin n :=
  (pathTo T x r).snd

private lemma nextToward_adj {n : ℕ} (T : LabelledTree n) {r x : Fin n} (hxr : x ≠ r) :
    T.val.Adj x (nextToward T r x) := by
  unfold nextToward
  have hnil : ¬(pathTo T x r).Nil := by
    intro h
    exact hxr (SimpleGraph.Walk.Nil.eq h)
  exact SimpleGraph.Walk.adj_snd hnil

private lemma nextToward_length_lt {n : ℕ} (T : LabelledTree n) {r x : Fin n} (hxr : x ≠ r) :
    (pathTo T (nextToward T r x) r).length < (pathTo T x r).length := by
  have hpath := pathTo_isPath T x r
  generalize hp : pathTo T x r = p at hpath
  cases p with
  | nil => exact absurd rfl hxr
  | @cons _ y _ hadj q =>
    have hq : q.IsPath := hpath.of_cons
    have hnext : nextToward T r x = y := by
      simp [nextToward, hp]
    rw [hnext, ← pathTo_eq_of_isPath T q hq]
    simp

/-! ### 2. Periodic points of endofunctions on `Fin n` -/

private noncomputable def periodicSet {n : ℕ} (f : Fin n → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ∃ j : ℕ, f^[j + 1] x = x

private lemma mem_periodicSet {n : ℕ} {f : Fin n → Fin n} {x : Fin n} :
    x ∈ periodicSet f ↔ ∃ j : ℕ, f^[j + 1] x = x := by
  classical
  simp only [periodicSet, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma periodicSet_mapsTo {n : ℕ} {f : Fin n → Fin n} {x : Fin n}
    (hx : x ∈ periodicSet f) : f x ∈ periodicSet f := by
  rw [mem_periodicSet] at hx ⊢
  obtain ⟨j, hj⟩ := hx
  refine ⟨j, ?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hj]

private lemma periodicSet_injOn {n : ℕ} (f : Fin n → Fin n) :
    Set.InjOn f (periodicSet f : Set (Fin n)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, mem_periodicSet] at hx hy
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hxa : f^[(a + 1) * (b + 1)] x = x := by
    rw [Function.iterate_mul]
    exact Function.IsFixedPt.iterate ha (b + 1)
  have hyb : f^[(a + 1) * (b + 1)] y = y := by
    rw [mul_comm, Function.iterate_mul]
    exact Function.IsFixedPt.iterate hb (a + 1)
  have hpos : 0 < (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [← hxa, ← hyb, hm, Function.iterate_succ_apply, Function.iterate_succ_apply, hxy]

private lemma periodicSet_image_eq {n : ℕ} (f : Fin n → Fin n) :
    (periodicSet f).image f = periodicSet f := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact periodicSet_mapsTo hx
  · rw [Finset.card_image_of_injOn (periodicSet_injOn f)]

private lemma exists_iterate_mem_periodicSet {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    ∃ m : ℕ, f^[m] x ∈ periodicSet f := by
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] x)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, mem_periodicSet.mpr ⟨b - a - 1, ?_⟩⟩
    have hba : b - a - 1 + 1 + a = b := by omega
    rw [← Function.iterate_add_apply, hba, ← hfab]
  · refine ⟨b, mem_periodicSet.mpr ⟨a - b - 1, ?_⟩⟩
    have hab' : a - b - 1 + 1 + b = a := by omega
    rw [← Function.iterate_add_apply, hab', hfab]

private lemma periodicSet_nonempty {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    (periodicSet f).Nonempty := by
  obtain ⟨m, hm⟩ := exists_iterate_mem_periodicSet f ⟨0, hn⟩
  exact ⟨f^[m] ⟨0, hn⟩, hm⟩

private noncomputable def distToPer {n : ℕ} (f : Fin n → Fin n) (x : Fin n) : ℕ := by
  classical
  exact Nat.find (exists_iterate_mem_periodicSet f x)

private lemma iterate_distToPer_mem {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    f^[distToPer f x] x ∈ periodicSet f := by
  classical
  exact Nat.find_spec (exists_iterate_mem_periodicSet f x)

private lemma iterate_not_mem_of_lt_distToPer {n : ℕ} (f : Fin n → Fin n) (x : Fin n)
    {i : ℕ} (hi : i < distToPer f x) :
    f^[i] x ∉ periodicSet f := by
  classical
  exact Nat.find_min (exists_iterate_mem_periodicSet f x) hi

private lemma distToPer_pos_of_not_mem {n : ℕ} {f : Fin n → Fin n} {x : Fin n}
    (hx : x ∉ periodicSet f) : 0 < distToPer f x := by
  by_contra h
  have h0 : distToPer f x = 0 := by omega
  have hmem := iterate_distToPer_mem f x
  rw [h0] at hmem
  exact hx hmem

private lemma iterate_inj_lt_distToPer {n : ℕ} (f : Fin n → Fin n) (x : Fin n)
    {a b : ℕ} (ha : a < distToPer f x) (hb : b < distToPer f x)
    (heq : f^[a] x = f^[b] x) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply iterate_not_mem_of_lt_distToPer f x ha
    rw [mem_periodicSet]
    refine ⟨b - a - 1, ?_⟩
    have hba : b - a - 1 + 1 + a = b := by omega
    rw [← Function.iterate_add_apply, hba, ← heq]
  · apply iterate_not_mem_of_lt_distToPer f x hb
    rw [mem_periodicSet]
    refine ⟨a - b - 1, ?_⟩
    have hab : a - b - 1 + 1 + b = a := by omega
    rw [← Function.iterate_add_apply, hab, heq]

/-! ### 3. Joyal's Bijection -/

private noncomputable def joyalToFun {n : ℕ} (x : LabelledTree n × Fin n × Fin n) :
    Fin n → Fin n := by
  classical
  let T := x.1
  let r := x.2.1
  let w := x.2.2
  let P := (pathTo T r w).support
  let S := P.toFinset
  let sortedS := S.sort (· ≤ ·)
  exact fun v =>
    if hv : v ∈ S then
      have hlen : sortedS.length = P.length := by
        rw [Finset.length_sort, List.toFinset_card_of_nodup (pathTo_support_nodup T r w)]
      have hmem : v ∈ sortedS := (Finset.mem_sort (· ≤ ·)).mpr hv
      P[sortedS.idxOf v]'(hlen ▸ List.idxOf_lt_length_of_mem hmem)
    else
      nextToward T r v

private lemma joyalToFun_mem_of_mem {n : ℕ} (T : LabelledTree n) (r w : Fin n)
    {v : Fin n} (hv : v ∈ (pathTo T r w).support.toFinset) :
    joyalToFun (T, r, w) v ∈ (pathTo T r w).support.toFinset := by
  classical
  rw [joyalToFun]
  dsimp only
  rw [dif_pos hv, List.mem_toFinset]
  exact List.getElem_mem _

private lemma joyalToFun_injOn {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    Set.InjOn (joyalToFun (T, r, w)) ((pathTo T r w).support.toFinset : Set (Fin n)) := by
  classical
  intro u hu v hv heq
  rw [Finset.mem_coe] at hu hv
  rw [joyalToFun] at heq
  dsimp only at heq
  rw [dif_pos hu, dif_pos hv] at heq
  have hidx := (List.Nodup.getElem_inj_iff (pathTo_support_nodup T r w)).mp heq
  have hu' : u ∈ (pathTo T r w).support.toFinset.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hu
  have hv' : v ∈ (pathTo T r w).support.toFinset.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hv
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hu'),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv')]
  congr 1

private lemma joyalToFun_iterate_mem {n : ℕ} (T : LabelledTree n) (r w : Fin n)
    {v : Fin n} (hv : v ∈ (pathTo T r w).support.toFinset) (k : ℕ) :
    (joyalToFun (T, r, w))^[k] v ∈ (pathTo T r w).support.toFinset := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact joyalToFun_mem_of_mem T r w ih

private lemma joyalToFun_periodicSet {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    periodicSet (joyalToFun (T, r, w)) = (pathTo T r w).support.toFinset := by
  classical
  let f := joyalToFun (T, r, w)
  let S := (pathTo T r w).support.toFinset
  ext v
  constructor
  · intro hv
    by_contra hvS
    rw [mem_periodicSet] at hv
    obtain ⟨j, hj⟩ := hv
    have hnotS : ∀ k ≤ j + 1, f^[k] v ∉ S := by
      intro k hk hmem
      have h1 : f^[j + 1] v ∈ S := by
        have : j + 1 = (j + 1 - k) + k := by omega
        rw [this, Function.iterate_add_apply]
        exact joyalToFun_iterate_mem T r w hmem (j + 1 - k)
      rw [hj] at h1
      exact hvS h1
    have hdec : ∀ k ≤ j + 1, (pathTo T (f^[k] v) r).length + k ≤ (pathTo T v r).length := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hfk : f^[k] v ∉ S := hnotS k (by omega)
        have hne : f^[k] v ≠ r := by
          intro heq
          apply hfk
          rw [heq, List.mem_toFinset]
          exact SimpleGraph.Walk.start_mem_support _
        have hstep : f^[k + 1] v = nextToward T r (f^[k] v) := by
          rw [Function.iterate_succ_apply']
          change joyalToFun (T, r, w) (f^[k] v) = nextToward T r (f^[k] v)
          rw [joyalToFun]
          dsimp only
          exact dif_neg hfk
        have hlt := nextToward_length_lt T hne
        rw [← hstep] at hlt
        omega
    have hcontr := hdec (j + 1) le_rfl
    rw [hj] at hcontr
    omega
  · intro hvS
    obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] v)
    have hcancel : ∀ m d, f^[m + d] v = f^[m] v → f^[d] v = v := by
      intro m
      induction m with
      | zero => intro d hd; simpa using hd
      | succ m ih =>
        intro d hd
        apply ih d
        apply joyalToFun_injOn T r w
        · exact joyalToFun_iterate_mem T r w hvS (m + d)
        · exact joyalToFun_iterate_mem T r w hvS m
        · change f (f^[m + d] v) = f (f^[m] v)
          rw [← Function.iterate_succ_apply' f, ← Function.iterate_succ_apply' f]
          change f^[m + d + 1] v = f^[m + 1] v
          have h1 : m + d + 1 = m + 1 + d := by omega
          rw [h1]
          exact hd
    rw [mem_periodicSet]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a - 1, ?_⟩
      apply hcancel a (b - a - 1 + 1)
      have h1 : a + (b - a - 1 + 1) = b := by omega
      rw [h1, hfab]
    · refine ⟨a - b - 1, ?_⟩
      apply hcancel b (a - b - 1 + 1)
      have h1 : b + (a - b - 1 + 1) = a := by omega
      rw [h1, hfab.symm]

private lemma joyalToFun_map_sort {n : ℕ} (T : LabelledTree n) (r w : Fin n) :
    ((pathTo T r w).support.toFinset.sort (· ≤ ·)).map (joyalToFun (T, r, w)) =
      (pathTo T r w).support := by
  classical
  let P := (pathTo T r w).support
  let S := P.toFinset
  let sortedS := S.sort (· ≤ ·)
  have hlen : sortedS.length = P.length := by
    rw [Finset.length_sort, List.toFinset_card_of_nodup (pathTo_support_nodup T r w)]
  refine List.ext_getElem (by rw [List.length_map, hlen]) fun i hi _ => ?_
  have hiS : i < sortedS.length := by rwa [List.length_map] at hi
  have hmem : sortedS[i]'hiS ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hiS)
  rw [List.getElem_map]
  unfold joyalToFun
  dsimp only
  rw [dif_pos hmem]
  have hidx : sortedS.idxOf (sortedS[i]'hiS) = i :=
    List.Nodup.idxOf_getElem (S.sort_nodup (· ≤ ·)) i hiS
  congr 1

private noncomputable def joyalPath {n : ℕ} (f : Fin n → Fin n) : List (Fin n) :=
  ((periodicSet f).sort (· ≤ ·)).map f

private lemma joyalPath_length {n : ℕ} (f : Fin n → Fin n) :
    (joyalPath f).length = (periodicSet f).card := by
  simp [joyalPath, Finset.length_sort]

private lemma joyalPath_nodup {n : ℕ} (f : Fin n → Fin n) :
    (joyalPath f).Nodup := by
  refine List.Nodup.map_on ?_ ((periodicSet f).sort_nodup (· ≤ ·))
  intro x hx y hy hxy
  exact periodicSet_injOn f ((Finset.mem_sort (· ≤ ·)).mp hx) ((Finset.mem_sort (· ≤ ·)).mp hy) hxy

private lemma mem_joyalPath_iff {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    x ∈ joyalPath f ↔ x ∈ periodicSet f := by
  classical
  simp only [joyalPath, List.mem_map, Finset.mem_sort]
  conv_rhs => rw [← periodicSet_image_eq f]
  rw [Finset.mem_image]

private lemma joyalPath_ne_nil {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    joyalPath f ≠ [] := by
  intro h
  have hcard : (periodicSet f).card = 0 := by
    rw [← joyalPath_length, h, List.length_nil]
  exact (periodicSet_nonempty hn f).ne_empty (Finset.card_eq_zero.mp hcard)

private noncomputable def pathEdgeFinset {n : ℕ} (P : List (Fin n)) : Finset (Sym2 (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin (P.length - 1))).image fun i =>
    s(P[i.val]'(by omega), P[i.val + 1]'(by omega))

private noncomputable def nonPerEdgeFinset {n : ℕ} (f : Fin n → Fin n) : Finset (Sym2 (Fin n)) := by
  classical
  exact (Finset.univ \ periodicSet f).image fun x => s(x, f x)

private noncomputable def joyalGraph {n : ℕ} (f : Fin n → Fin n) : SimpleGraph (Fin n) := by
  classical
  exact SimpleGraph.fromEdgeSet
    ((pathEdgeFinset (joyalPath f) ∪ nonPerEdgeFinset f : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n)))

private lemma joyalGraph_adj_path {n : ℕ} (f : Fin n → Fin n)
    {i : ℕ} (hi : i + 1 < (joyalPath f).length) :
    (joyalGraph f).Adj ((joyalPath f)[i]'(by omega)) ((joyalPath f)[i + 1]'hi) := by
  classical
  rw [joyalGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_union]
    left
    rw [pathEdgeFinset, Finset.mem_image]
    exact ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩
  · intro heq
    have := (List.Nodup.getElem_inj_iff (joyalPath_nodup f)).mp heq
    omega

private lemma joyalGraph_adj_nonPer {n : ℕ} (f : Fin n → Fin n)
    {x : Fin n} (hx : x ∉ periodicSet f) :
    (joyalGraph f).Adj x (f x) := by
  classical
  rw [joyalGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_union]
    right
    rw [nonPerEdgeFinset, Finset.mem_image]
    exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  · intro heq
    exact hx (mem_periodicSet.mpr ⟨0, by simpa using heq.symm⟩)

private lemma joyalGraph_exists_path_to_head {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) (x : Fin n) :
    ∃ (L : List (Fin n)) (hL : L ≠ []),
      L.head hL = x ∧
      L.getLast hL = (joyalPath f).head (joyalPath_ne_nil hn f) ∧
      L.Nodup ∧
      (∀ i (hi : i + 1 < L.length), (joyalGraph f).Adj L[i] L[i + 1]) ∧
      (x ∉ periodicSet f → ∃ h1 : 1 < L.length, L[1]'h1 = f x) := by
  classical
  let P := joyalPath f
  have hPne : P ≠ [] := joyalPath_ne_nil hn f
  let m := distToPer f x
  have hfm_mem : f^[m] x ∈ P := (mem_joyalPath_iff f _).mpr (iterate_distToPer_mem f x)
  let k := P.idxOf (f^[m] x)
  have hk_lt : k < P.length := List.idxOf_lt_length_of_mem hfm_mem
  have hPk : P[k]'hk_lt = f^[m] x := List.getElem_idxOf hk_lt
  let L₁ : List (Fin n) := (List.range m).map (fun i => f^[i] x)
  let L₂ : List (Fin n) := (P.take (k + 1)).reverse
  let L : List (Fin n) := L₁ ++ L₂
  have hL₂_len : L₂.length = k + 1 := by
    simp [L₂, Nat.min_eq_left (Nat.succ_le_of_lt hk_lt)]
  have hL₂_ne : L₂ ≠ [] := by
    intro h
    have : L₂.length = 0 := by simp [h]
    omega
  have hL_ne : L ≠ [] := by
    simp [L, hL₂_ne]
  have hL₂_get : ∀ j (hj : j < k + 1), L₂[j]'(by omega) = P[k - j]'(by omega) := by
    intro j hj
    simp only [L₂, List.getElem_reverse, List.getElem_take]
    congr 1
    simp [Nat.min_eq_left (Nat.succ_le_of_lt hk_lt)]
  have hL₁_len : L₁.length = m := by simp [L₁]
  have hL_len : L.length = m + (k + 1) := by simp [L, hL₁_len, hL₂_len]
  have hL_head : L.head hL_ne = x := by
    rw [List.head_eq_getElem_zero]
    by_cases hm : m = 0
    · have : L₁ = [] := by simp [L₁, hm]
      simp only [L, this, List.nil_append]
      rw [hL₂_get 0 (Nat.succ_pos k)]
      simp only [Nat.sub_zero, hPk, m, hm, Function.iterate_zero, id_eq]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      rw [List.getElem_append_left (by omega)]
      simp [L₁]
  have hL_last : L.getLast hL_ne = P.head hPne := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    have hge : L₁.length ≤ L.length - 1 := by omega
    rw [List.getElem_append_right hge]
    have hidx : L.length - 1 - L₁.length = k := by omega
    simp only [hidx]
    rw [hL₂_get k (Nat.lt_succ_self k)]
    simp
  have hL₁_nodup : L₁.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    exact iterate_inj_lt_distToPer f x ha hb heq
  have hL₂_nodup : L₂.Nodup :=
    List.nodup_reverse.mpr ((joyalPath_nodup f).sublist (List.take_sublist _ _))
  have hdisj : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := by
    intro a ha b hb hab
    subst hab
    simp only [L₁, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    have hv₂' : f^[i] x ∈ P := List.mem_of_mem_take (List.mem_reverse.mp hb)
    exact iterate_not_mem_of_lt_distToPer f x hi ((mem_joyalPath_iff f _).mp hv₂')
  have hL_nodup : L.Nodup := List.nodup_append.mpr ⟨hL₁_nodup, hL₂_nodup, hdisj⟩
  have hL_adj : ∀ i (hi : i + 1 < L.length), (joyalGraph f).Adj L[i] L[i + 1] := by
    intro i hi
    by_cases h1 : i + 1 < m
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      simp only [L₁, List.getElem_map, List.getElem_range]
      rw [Function.iterate_succ_apply']
      exact joyalGraph_adj_nonPer f (iterate_not_mem_of_lt_distToPer f x (by omega))
    · by_cases h2 : i < m
      · have him : i + 1 = m := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [L₁, List.getElem_map, List.getElem_range]
        have hzero : i + 1 - L₁.length = 0 := by omega
        have hget0 : L₂[i + 1 - L₁.length]'(by omega) = P[k]'hk_lt := by
          rw [getElem_congr_list rfl hzero (by omega) (by omega), hL₂_get 0 (Nat.succ_pos k)]
          simp
        rw [hget0, hPk, ← him, Function.iterate_succ_apply']
        exact joyalGraph_adj_nonPer f (iterate_not_mem_of_lt_distToPer f x h2)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hj₁ : i - L₁.length < k + 1 := by omega
        have hj₂ : i + 1 - L₁.length < k + 1 := by omega
        rw [hL₂_get (i - L₁.length) hj₁, hL₂_get (i + 1 - L₁.length) hj₂]
        have hsub : k - (i - L₁.length) = (k - (i + 1 - L₁.length)) + 1 := by omega
        have hPlen : (joyalPath f).length = P.length := rfl
        have hbound : k - (i + 1 - L₁.length) + 1 < (joyalPath f).length := by omega
        rw [getElem_congr_list rfl hsub (by omega) hbound]
        exact (joyalGraph_adj_path f hbound).symm
  refine ⟨L, hL_ne, hL_head, hL_last, hL_nodup, hL_adj, ?_⟩
  intro hx
  have hmpos : 0 < m := distToPer_pos_of_not_mem hx
  refine ⟨by omega, ?_⟩
  by_cases hm1 : 1 < m
  · rw [List.getElem_append_left (by omega)]
    simp [L₁]
  · have hm_eq : m = 1 := by omega
    rw [List.getElem_append_right (by omega)]
    have hzero : 1 - L₁.length = 0 := by omega
    rw [getElem_congr_list rfl hzero (by omega) (by omega), hL₂_get 0 (Nat.succ_pos k)]
    simp [hPk, m, hm_eq]

private lemma joyalGraph_connected {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    (joyalGraph f).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let r := (joyalPath f).head (joyalPath_ne_nil hn f)
  have hreach : ∀ x : Fin n, (joyalGraph f).Reachable x r := by
    intro x
    obtain ⟨L, hL, hhead, hlast, _, hadj, _⟩ := joyalGraph_exists_path_to_head hn f x
    exact ⟨(walkOfList L hL hadj).copy hhead hlast⟩
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

private lemma joyalGraph_isTree {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    (joyalGraph f).IsTree := by
  classical
  have hconn := joyalGraph_connected hn f
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsub : (joyalGraph f).edgeFinset ⊆ pathEdgeFinset (joyalPath f) ∪ nonPerEdgeFinset f := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset, joyalGraph, SimpleGraph.edgeSet_fromEdgeSet] at he
    exact Finset.mem_coe.mp he.1
  have hcard1 : (pathEdgeFinset (joyalPath f)).card ≤ (periodicSet f).card - 1 := by
    calc (pathEdgeFinset (joyalPath f)).card
        ≤ (Finset.univ : Finset (Fin ((joyalPath f).length - 1))).card := Finset.card_image_le
      _ = (joyalPath f).length - 1 := by simp
      _ = (periodicSet f).card - 1 := by rw [joyalPath_length]
  have hcard2 : (nonPerEdgeFinset f).card ≤ n - (periodicSet f).card := by
    calc (nonPerEdgeFinset f).card
        ≤ (Finset.univ \ periodicSet f).card := Finset.card_image_le
      _ = n - (periodicSet f).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hcard_le : (joyalGraph f).edgeFinset.card ≤
      ((periodicSet f).card - 1) + (n - (periodicSet f).card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hcard1 hcard2))
  have hpos : 1 ≤ (periodicSet f).card := Finset.one_le_card.mpr (periodicSet_nonempty hn f)
  have hle_n : (periodicSet f).card ≤ n := by
    simpa using Finset.card_le_univ (periodicSet f)
  rw [← SimpleGraph.edgeFinset_card]
  omega

private noncomputable def joyalInvFun {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    LabelledTree n × Fin n × Fin n :=
  (⟨joyalGraph f, joyalGraph_isTree hn f⟩,
   (joyalPath f).head (joyalPath_ne_nil hn f),
   (joyalPath f).getLast (joyalPath_ne_nil hn f))

private lemma joyal_left_inv {n : ℕ} (hn : 1 ≤ n) (x : LabelledTree n × Fin n × Fin n) :
    joyalInvFun hn (joyalToFun x) = x := by
  classical
  rcases x with ⟨T, r, w⟩
  let f := joyalToFun (T, r, w)
  have hper : periodicSet f = (pathTo T r w).support.toFinset := joyalToFun_periodicSet T r w
  have hP : joyalPath f = (pathTo T r w).support := by
    simp only [joyalPath, hper]
    exact joyalToFun_map_sort T r w
  have hle : joyalGraph f ≤ T.val := by
    intro u v huv
    rw [joyalGraph, SimpleGraph.fromEdgeSet_adj] at huv
    rcases huv with ⟨hmem, _⟩
    simp only [Finset.mem_coe, Finset.mem_union] at hmem
    rcases hmem with hpath | hnonper
    · rw [pathEdgeFinset, Finset.mem_image] at hpath
      obtain ⟨i, _, hi⟩ := hpath
      have hadj : T.val.Adj ((joyalPath f)[i.val]'(by omega))
          ((joyalPath f)[i.val + 1]'(by omega)) := by
        simp only [hP]
        exact pathTo_support_adj T r w (by rw [← hP]; omega)
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · rw [nonPerEdgeFinset, Finset.mem_image] at hnonper
      obtain ⟨z, hz, hzeq⟩ := hnonper
      rw [Finset.mem_sdiff] at hz
      have hzS : z ∉ (pathTo T r w).support.toFinset := hper ▸ hz.2
      have hzr : z ≠ r := by
        intro heq
        apply hzS
        rw [heq, List.mem_toFinset]
        exact SimpleGraph.Walk.start_mem_support _
      have hfz : f z = nextToward T r z := by
        change joyalToFun (T, r, w) z = nextToward T r z
        rw [joyalToFun]
        dsimp only
        exact dif_neg hzS
      have hadj : T.val.Adj z (f z) := hfz ▸ nextToward_adj T hzr
      rcases Sym2.eq_iff.mp hzeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  have hGeq : joyalGraph f = T.val :=
    le_antisymm hle
      ((SimpleGraph.isTree_iff_minimal_connected.mp T.property).2 (joyalGraph_connected hn f) hle)
  have hr : (joyalPath f).head (joyalPath_ne_nil hn f) = r := by
    have h1 := SimpleGraph.Walk.head_support (pathTo T r w)
    grind
  have hw : (joyalPath f).getLast (joyalPath_ne_nil hn f) = w := by
    have h1 := SimpleGraph.Walk.getLast_support (pathTo T r w)
    grind
  exact Prod.ext (Subtype.ext hGeq) (Prod.ext hr hw)

private lemma joyal_right_inv {n : ℕ} (hn : 1 ≤ n) (f : Fin n → Fin n) :
    joyalToFun (joyalInvFun hn f) = f := by
  classical
  let T : LabelledTree n := ⟨joyalGraph f, joyalGraph_isTree hn f⟩
  let P := joyalPath f
  have hPne : P ≠ [] := joyalPath_ne_nil hn f
  let r := P.head hPne
  let w := P.getLast hPne
  have hwalk_isPath : (walkOfList P hPne (fun i hi => joyalGraph_adj_path f hi)).IsPath :=
    walkOfList_isPath P hPne _ (joyalPath_nodup f)
  have hpath_eq : pathTo T r w = walkOfList P hPne (fun i hi => joyalGraph_adj_path f hi) :=
    (pathTo_eq_of_isPath T _ hwalk_isPath).symm
  have hsupp : (pathTo T r w).support = P := by
    rw [hpath_eq, walkOfList_support]
  have htoFinset : (pathTo T r w).support.toFinset = periodicSet f := by
    ext v
    rw [hsupp, List.mem_toFinset, mem_joyalPath_iff]
  funext v
  change joyalToFun (T, r, w) v = f v
  rw [joyalToFun]
  dsimp only
  by_cases hv : v ∈ periodicSet f
  · have hv' : v ∈ (pathTo T r w).support.toFinset := htoFinset.symm ▸ hv
    rw [dif_pos hv']
    have hsort_mem : v ∈ (periodicSet f).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hv
    have hidx_lt : ((periodicSet f).sort (· ≤ ·)).idxOf v < ((periodicSet f).sort (· ≤ ·)).length :=
      List.idxOf_lt_length_of_mem hsort_mem
    have hidx_eq : ((pathTo T r w).support.toFinset.sort (· ≤ ·)).idxOf v =
        ((periodicSet f).sort (· ≤ ·)).idxOf v := by
      rw [htoFinset]
    have hP_lt : ((periodicSet f).sort (· ≤ ·)).idxOf v < P.length := by
      simpa [P, joyalPath] using hidx_lt
    rw [getElem_congr_list hsupp hidx_eq _ hP_lt]
    simp only [P, joyalPath, List.getElem_map]
    rw [List.getElem_idxOf hidx_lt]
  · have hv' : v ∉ (pathTo T r w).support.toFinset := htoFinset.symm ▸ hv
    rw [dif_neg hv']
    obtain ⟨L, hL, hhead, hlast, hnodup, hadj, hsecond⟩ := joyalGraph_exists_path_to_head hn f v
    obtain ⟨h1, hL1⟩ := hsecond hv
    let q : T.val.Walk v r := (walkOfList L hL hadj).copy hhead hlast
    have hq_path : q.IsPath := by
      simpa [q] using walkOfList_isPath L hL hadj hnodup
    have hq_eq : pathTo T v r = q := (pathTo_eq_of_isPath T q hq_path).symm
    have hq_supp : (pathTo T v r).support = L := by
      rw [hq_eq]
      simp [q, walkOfList_support]
    have hvr : v ≠ r := by
      intro heq
      apply hv
      rw [heq, ← mem_joyalPath_iff]
      exact List.head_mem hPne
    have hnil : ¬(pathTo T v r).Nil := fun h => hvr (SimpleGraph.Walk.Nil.eq h)
    unfold nextToward
    rw [SimpleGraph.Walk.snd_eq_support_getElem_one hnil]
    rw [getElem_congr_list hq_supp rfl _ h1, hL1]

private noncomputable def joyalEquiv {n : ℕ} (hn : 1 ≤ n) :
    (LabelledTree n × Fin n × Fin n) ≃ (Fin n → Fin n) where
  toFun := joyalToFun
  invFun := joyalInvFun hn
  left_inv := joyal_left_inv hn
  right_inv := joyal_right_inv hn

/-! ### 4. Counting periodic pairs -/

private noncomputable def perAt {n : ℕ} (x : Fin n) (j : ℕ) : Finset (Fin n → Fin n) := by
  classical
  exact Finset.univ.filter fun f => f^[j + 1] x = x ∧ ∀ i < j, f^[i + 1] x ≠ x

private lemma perAt_iterate_inj {n : ℕ} {x : Fin n} {j : ℕ} {f : Fin n → Fin n}
    (hf : f ∈ perAt x j) {a b : ℕ} (ha : a ≤ j) (hb : b ≤ j)
    (heq : f^[a] x = f^[b] x) : a = b := by
  classical
  rw [perAt, Finset.mem_filter] at hf
  obtain ⟨hper, hmin⟩ := hf.2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : f^[j + 1 - b + a] x = x := by
      rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply]
      have : j + 1 - b + b = j + 1 := by omega
      rw [this, hper]
    have hidx : j + 1 - b + a = (j - (b - a)) + 1 := by omega
    rw [hidx] at hstep
    exact hmin (j - (b - a)) (by omega) hstep
  · have hstep : f^[j + 1 - a + b] x = x := by
      rw [Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
      have : j + 1 - a + a = j + 1 := by omega
      rw [this, hper]
    have hidx : j + 1 - a + b = (j - (a - b)) + 1 := by omega
    rw [hidx] at hstep
    exact hmin (j - (a - b)) (by omega) hstep

private def orbitExt {n j : ℕ} (x : Fin n) (e : Fin j ↪ {y : Fin n // y ≠ x}) :
    Fin (j + 1) → Fin n :=
  fun k => if hk : k.val = 0 then x else (e ⟨k.val - 1, by omega⟩).val

private lemma orbitExt_injective {n j : ℕ} (x : Fin n) (e : Fin j ↪ {y : Fin n // y ≠ x}) :
    Function.Injective (orbitExt x e) := by
  intro a b hab
  simp only [orbitExt] at hab
  split_ifs at hab with ha hb hb
  · exact Fin.ext (ha.trans hb.symm)
  · exact absurd hab.symm (e ⟨b.val - 1, by omega⟩).property
  · exact absurd hab (e ⟨a.val - 1, by omega⟩).property
  · have hinj := e.injective (Subtype.ext hab)
    have hval := congrArg Fin.val hinj
    dsimp at hval
    exact Fin.ext (by omega)

private def orbitSet {n j : ℕ} (x : Fin n) (e : Fin j ↪ {y : Fin n // y ≠ x}) :
    Finset (Fin n) :=
  Finset.univ.image (orbitExt x e)

private lemma orbitSet_card {n j : ℕ} (x : Fin n) (e : Fin j ↪ {y : Fin n // y ≠ x}) :
    (orbitSet x e).card = j + 1 := by
  rw [orbitSet, Finset.card_image_of_injective _ (orbitExt_injective x e)]
  simp

private lemma sigma_ext_subtype_fun {α β γ : Type*} {p : α → β → Prop}
    {a₁ a₂ : α} (ha : a₁ = a₂)
    {g₁ : {b : β // p a₁ b} → γ} {g₂ : {b : β // p a₂ b} → γ}
    (hg : ∀ b (h₁ : p a₁ b) (h₂ : p a₂ b), g₁ ⟨b, h₁⟩ = g₂ ⟨b, h₂⟩) :
    (⟨a₁, g₁⟩ : Σ a, {b : β // p a b} → γ) = ⟨a₂, g₂⟩ := by
  subst ha
  congr 1
  funext ⟨b, hb⟩
  exact hg b hb hb

private noncomputable def perAtToSigma {n : ℕ} (x : Fin n) (j : ℕ)
    (f : {f : Fin n → Fin n // f ∈ perAt x j}) :
    Σ e : (Fin j ↪ {y : Fin n // y ≠ x}), ({z : Fin n // z ∉ orbitSet x e} → Fin n) := by
  classical
  have hf' := (Finset.mem_filter.mp f.property).2
  let e : Fin j ↪ {y : Fin n // y ≠ x} :=
    ⟨fun i => ⟨f.val^[i.val + 1] x, hf'.2 i.val i.isLt⟩, fun a b hab => by
      have hval : f.val^[a.val + 1] x = f.val^[b.val + 1] x := congrArg Subtype.val hab
      have := perAt_iterate_inj f.property (Nat.succ_le_of_lt a.isLt) (Nat.succ_le_of_lt b.isLt) hval
      exact Fin.ext (by omega)⟩
  exact ⟨e, fun z => f.val z.val⟩

private lemma perAtToSigma_fst_apply {n : ℕ} (x : Fin n) (j : ℕ)
    (f : {f : Fin n → Fin n // f ∈ perAt x j}) (i : Fin j) :
    ((perAtToSigma x j f).1 i).val = f.val^[i.val + 1] x := rfl

private noncomputable def sigmaToFun {n : ℕ} (x : Fin n) (j : ℕ)
    (p : Σ e : (Fin j ↪ {y : Fin n // y ≠ x}), ({z : Fin n // z ∉ orbitSet x e} → Fin n)) :
    Fin n → Fin n := by
  classical
  exact fun z =>
    if hz : z ∈ orbitSet x p.1 then
      let k := (Finset.mem_image.mp hz).choose
      orbitExt x p.1 ⟨(k.val + 1) % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩
    else
      p.2 ⟨z, hz⟩

private lemma sigmaToFun_orbit {n : ℕ} (x : Fin n) (j : ℕ)
    (p : Σ e : (Fin j ↪ {y : Fin n // y ≠ x}), ({z : Fin n // z ∉ orbitSet x e} → Fin n))
    (k : Fin (j + 1)) :
    sigmaToFun x j p (orbitExt x p.1 k) =
      orbitExt x p.1 ⟨(k.val + 1) % (j + 1), Nat.mod_lt _ (Nat.succ_pos j)⟩ := by
  classical
  have hmem : orbitExt x p.1 k ∈ orbitSet x p.1 :=
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  rw [sigmaToFun]
  dsimp only
  rw [dif_pos hmem]
  have hkeq : (Finset.mem_image.mp hmem).choose = k :=
    orbitExt_injective x p.1 (Finset.mem_image.mp hmem).choose_spec.2
  congr 1
  apply Fin.ext
  dsimp only
  rw [hkeq]

private lemma sigmaToFun_iterate {n : ℕ} (x : Fin n) (j : ℕ)
    (p : Σ e : (Fin j ↪ {y : Fin n // y ≠ x}), ({z : Fin n // z ∉ orbitSet x e} → Fin n))
    {m : ℕ} (hm : m ≤ j) :
    (sigmaToFun x j p)^[m] x = orbitExt x p.1 ⟨m, by omega⟩ := by
  induction m with
  | zero => simp [orbitExt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (by omega), sigmaToFun_orbit]
    congr 1
    apply Fin.ext
    dsimp only
    exact Nat.mod_eq_of_lt (by omega)

private lemma sigmaToFun_mem_perAt {n : ℕ} (x : Fin n) (j : ℕ)
    (p : Σ e : (Fin j ↪ {y : Fin n // y ≠ x}), ({z : Fin n // z ∉ orbitSet x e} → Fin n)) :
    sigmaToFun x j p ∈ perAt x j := by
  classical
  rw [perAt, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', sigmaToFun_iterate x j p le_rfl, sigmaToFun_orbit]
    simp [orbitExt]
  · intro i hi
    rw [sigmaToFun_iterate x j p (by omega)]
    simp only [orbitExt, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    exact (p.1 ⟨i, hi⟩).property

private noncomputable def perAtEquiv {n : ℕ} (x : Fin n) (j : ℕ) :
    {f : Fin n → Fin n // f ∈ perAt x j} ≃
      Σ e : (Fin j ↪ {y : Fin n // y ≠ x}), ({z : Fin n // z ∉ orbitSet x e} → Fin n) where
  toFun := perAtToSigma x j
  invFun := fun p => ⟨sigmaToFun x j p, sigmaToFun_mem_perAt x j p⟩
  left_inv := fun ⟨f, hf⟩ => by
    classical
    apply Subtype.ext
    funext z
    have hf' := (Finset.mem_filter.mp hf).2
    let p := perAtToSigma x j ⟨f, hf⟩
    have hext : ∀ k : Fin (j + 1), orbitExt x p.1 k = f^[k.val] x := by
      intro k
      unfold orbitExt
      split_ifs with hk
      · simp [hk]
      · rw [perAtToSigma_fst_apply]
        dsimp only
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)]
    change sigmaToFun x j p z = f z
    rw [sigmaToFun]
    dsimp only
    by_cases hz : z ∈ orbitSet x p.1
    · rw [dif_pos hz]
      set k := (Finset.mem_image.mp hz).choose
      have hk : orbitExt x p.1 k = z := (Finset.mem_image.mp hz).choose_spec.2
      rw [hext]
      change f^[(k.val + 1) % (j + 1)] x = f z
      conv_rhs => rw [← hk, hext]
      by_cases hkj : k.val < j
      · have hmod : (k.val + 1) % (j + 1) = k.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Function.iterate_succ_apply']
      · have hkeq : k.val = j := by omega
        rw [hkeq, Nat.mod_self, Function.iterate_zero_apply, ← Function.iterate_succ_apply' f, hf'.1]
    · rw [dif_neg hz]
      rfl
  right_inv := fun ⟨e, g⟩ => by
    classical
    have he : (perAtToSigma x j ⟨sigmaToFun x j ⟨e, g⟩, sigmaToFun_mem_perAt x j ⟨e, g⟩⟩).1 = e := by
      ext i
      apply congrArg Fin.val
      change ((perAtToSigma x j ⟨sigmaToFun x j ⟨e, g⟩, sigmaToFun_mem_perAt x j ⟨e, g⟩⟩).1 i).val =
        (e i).val
      rw [perAtToSigma_fst_apply]
      dsimp only
      rw [sigmaToFun_iterate x j ⟨e, g⟩ (Nat.succ_le_of_lt i.isLt)]
      simp [orbitExt]
    refine sigma_ext_subtype_fun (p := fun e' z => z ∉ orbitSet x e') he ?_
    intro z h₁ h₂
    change sigmaToFun x j ⟨e, g⟩ z = g ⟨z, h₂⟩
    rw [sigmaToFun]
    dsimp only
    exact dif_neg h₂

private lemma card_perAt {n : ℕ} (x : Fin n) (j : ℕ) :
    (perAt x j).card = (n - 1).descFactorial j * n ^ (n - 1 - j) := by
  classical
  have h1 : (perAt x j).card = Fintype.card {f : Fin n → Fin n // f ∈ perAt x j} :=
    (Fintype.card_coe (perAt x j)).symm
  rw [h1, Fintype.card_congr (perAtEquiv x j), Fintype.card_sigma]
  have hfiber : ∀ e : (Fin j ↪ {y : Fin n // y ≠ x}),
      Fintype.card ({z : Fin n // z ∉ orbitSet x e} → Fin n) = n ^ (n - 1 - j) := by
    intro e
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hcard : Fintype.card {z : Fin n // z ∉ orbitSet x e} =
        (Finset.univ \ orbitSet x e).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => by simp)
    rw [hcard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      orbitSet_card]
    omega
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]
  have hne : Fintype.card {y : Fin n // y ≠ x} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hne]

private lemma card_periodic_at {n : ℕ} (x : Fin n) :
    (Finset.univ.filter fun f : Fin n → Fin n => x ∈ periodicSet f).card =
      ∑ j ∈ Finset.range n, (n - 1).descFactorial j * n ^ (n - 1 - j) := by
  classical
  have hunion : (Finset.univ.filter fun f : Fin n → Fin n => x ∈ periodicSet f) =
      (Finset.range n).biUnion (perAt x) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      mem_periodicSet, perAt]
    constructor
    · intro hex
      let j₀ := Nat.find hex
      have hj₀ : f^[j₀ + 1] x = x := Nat.find_spec hex
      have hmin : ∀ i < j₀, f^[i + 1] x ≠ x := fun i hi => Nat.find_min hex hi
      have hmem : f ∈ perAt x j₀ := by
        rw [perAt, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hj₀, hmin⟩
      have hinj : Function.Injective (fun k : Fin (j₀ + 1) => f^[k.val] x) := by
        intro a b hab
        exact Fin.ext (perAt_iterate_inj hmem (by omega) (by omega) hab)
      have hle : j₀ + 1 ≤ n := by
        have := Fintype.card_le_of_injective _ hinj
        simpa using this
      exact ⟨j₀, by omega, hj₀, hmin⟩
    · rintro ⟨j, _, hj, _⟩
      exact ⟨j, hj⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ) (perAt x) := by
    intro a _ b _ hab
    change Disjoint (perAt x a) (perAt x b)
    rw [Finset.disjoint_left]
    intro f hfa hfb
    rw [perAt, Finset.mem_filter] at hfa hfb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hfb.2.2 a hlt hfa.2.1
    · exact hfa.2.2 b hgt hfb.2.1
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ => card_perAt x j

private lemma sum_card_periodicSet (n : ℕ) :
    ∑ f : Fin n → Fin n, (periodicSet f).card =
      ∑ j ∈ Finset.range n, n * (n - 1).descFactorial j * n ^ (n - 1 - j) := by
  classical
  have hswap : ∑ f : Fin n → Fin n, (periodicSet f).card =
      ∑ x : Fin n, (Finset.univ.filter fun f : Fin n → Fin n => x ∈ periodicSet f).card := by
    calc ∑ f : Fin n → Fin n, (periodicSet f).card
        = ∑ f : Fin n → Fin n, ∑ x : Fin n, if x ∈ periodicSet f then 1 else 0 := by
            refine Finset.sum_congr rfl fun f _ => ?_
            simp
      _ = ∑ x : Fin n, ∑ f : Fin n → Fin n, if x ∈ periodicSet f then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ x : Fin n, (Finset.univ.filter fun f : Fin n → Fin n => x ∈ periodicSet f).card := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp
  rw [hswap]
  simp_rw [card_periodic_at, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-! ### 5. Double counting and rational identity -/

private lemma sum_subtreeSize_eq {n : ℕ} (T : LabelledTree n) (r : Fin n) :
    ∑ v : Fin n, subtreeSize T r v =
      ∑ w : Fin n, (pathTo T r w).support.toFinset.card := by
  classical
  calc ∑ v : Fin n, subtreeSize T r v
      = ∑ v : Fin n, ∑ w : Fin n, if v ∈ (pathTo T r w).support then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp [subtreeSize]
    _ = ∑ w : Fin n, ∑ v : Fin n, if v ∈ (pathTo T r w).support then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ w : Fin n, (pathTo T r w).support.toFinset.card := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext v
          simp

private lemma term_div_eq_prod {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j < n) :
    ((n * (n - 1).descFactorial j * n ^ (n - 1 - j) : ℕ) : ℚ) / (n : ℚ) ^ n =
      ∏ i ∈ Finset.range j, (1 - ((i + 1 : ℕ) : ℚ) / (n : ℚ)) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction j with
  | zero =>
    simp only [Nat.descFactorial_zero, mul_one, Nat.sub_zero, Finset.range_zero, Finset.prod_empty]
    have hpow : n * n ^ (n - 1) = n ^ n := by
      calc n * n ^ (n - 1) = n ^ (n - 1 + 1) := (pow_succ' n (n - 1)).symm
        _ = n ^ n := by rw [Nat.sub_add_cancel hn]
    rw [hpow, Nat.cast_pow, div_self (pow_ne_zero n hn0)]
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    rw [Nat.descFactorial_succ]
    have hexp : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
    have hsub_cast : ((n - 1 - j : ℕ) : ℚ) = (n : ℚ) - ((j + 1 : ℕ) : ℚ) := by
      have hle : j + 1 ≤ n := by omega
      have h1 : n - 1 - j = n - (j + 1) := by omega
      rw [h1, Nat.cast_sub hle]
    have hfrac : 1 - ((j + 1 : ℕ) : ℚ) / (n : ℚ) = ((n - 1 - j : ℕ) : ℚ) / (n : ℚ) := by
      rw [hsub_cast, sub_div, div_self hn0]
    rw [hfrac]
    push_cast
    rw [hexp, pow_succ]
    field_simp [hn0]

end Mo360434Proof

theorem OMA.solution : type_of% @OMA.S_mo_360434.main := by
  intro n hn
  classical
  let : Fintype (LabelledTree n) := Fintype.ofFinite (LabelledTree n)
  unfold expectedSubtreeSize candidate
  have hcard : Fintype.card (LabelledTree n) * n * n = n ^ n := by
    have h := Fintype.card_congr (Mo360434Proof.joyalEquiv hn)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at h
    linarith
  have hnum_nat :
      (∑ T : LabelledTree n, ∑ r : Fin n, ∑ v : Fin n, subtreeSize T r v) =
        ∑ j ∈ Finset.range n, n * (n - 1).descFactorial j * n ^ (n - 1 - j) := by
    calc (∑ T : LabelledTree n, ∑ r : Fin n, ∑ v : Fin n, subtreeSize T r v)
        = ∑ T : LabelledTree n, ∑ r : Fin n, ∑ w : Fin n,
            (pathTo T r w).support.toFinset.card := by
            refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun r _ => ?_
            exact Mo360434Proof.sum_subtreeSize_eq T r
      _ = ∑ x : LabelledTree n × Fin n × Fin n,
            (pathTo x.1 x.2.1 x.2.2).support.toFinset.card := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Fintype.sum_prod_type]
      _ = ∑ x : LabelledTree n × Fin n × Fin n,
            (Mo360434Proof.periodicSet (Mo360434Proof.joyalEquiv hn x)).card := by
            refine Finset.sum_congr rfl fun ⟨T, r, w⟩ _ => ?_
            exact congrArg Finset.card (Mo360434Proof.joyalToFun_periodicSet T r w).symm
      _ = ∑ f : Fin n → Fin n, (Mo360434Proof.periodicSet f).card :=
            Fintype.sum_equiv (Mo360434Proof.joyalEquiv hn) _ _ (fun _ => rfl)
      _ = ∑ j ∈ Finset.range n, n * (n - 1).descFactorial j * n ^ (n - 1 - j) :=
            Mo360434Proof.sum_card_periodicSet n
  have hnum_q :
      (∑ T : LabelledTree n, ∑ r : Fin n, ∑ v : Fin n, (subtreeSize T r v : ℚ)) =
        ∑ j ∈ Finset.range n, ((n * (n - 1).descFactorial j * n ^ (n - 1 - j) : ℕ) : ℚ) := by
    have hcast : ((∑ T : LabelledTree n, ∑ r : Fin n, ∑ v : Fin n, subtreeSize T r v : ℕ) : ℚ) =
        ((∑ j ∈ Finset.range n, n * (n - 1).descFactorial j * n ^ (n - 1 - j) : ℕ) : ℚ) :=
      congrArg Nat.cast hnum_nat
    simpa [Nat.cast_sum] using hcast
  have hden_q : ((Fintype.card (LabelledTree n) : ℚ) * n * n) = (n : ℚ) ^ n := by
    have hcast : ((Fintype.card (LabelledTree n) * n * n : ℕ) : ℚ) = ((n ^ n : ℕ) : ℚ) :=
      congrArg Nat.cast hcard
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  rw [hnum_q, hden_q, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact Mo360434Proof.term_div_eq_prod hn (Finset.mem_range.mp hj)
