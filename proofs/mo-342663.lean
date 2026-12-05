import OMAStatements.S_mo_342663
import Mathlib

-- Disproof in type B3: for w = (1,-3,-2), x = s0, y = s2 s0 one has #{r : r x <= w} = 7 = l(w)
-- but #{r : r y <= w} = 8. All facts are reduced to finite checks on the 48 group elements.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_342663
open OMA.S_mo_342663 Equiv

/-- A permutation of Fin 6 as its list of values. -/
def tab (g : Perm (Fin 6)) : List (Fin 6) := [g 0, g 1, g 2, g 3, g 4, g 5]

/-- The product of the generators along a word. -/
def wp (l : List (Fin 3)) : Perm (Fin 6) := (l.map gen).prod

/-- The 48 elements of W as value lists, each with a reduced word. -/
def LT : List (List (Fin 6) × List (Fin 3)) :=
  [([0, 1, 2, 3, 4, 5], []),
    ([0, 1, 3, 2, 4, 5], [0]),
    ([0, 2, 1, 4, 3, 5], [1]),
    ([1, 0, 2, 3, 5, 4], [2]),
    ([0, 3, 1, 4, 2, 5], [0, 1]),
    ([0, 2, 4, 1, 3, 5], [1, 0]),
    ([2, 0, 1, 4, 5, 3], [1, 2]),
    ([1, 0, 3, 2, 5, 4], [2, 0]),
    ([1, 2, 0, 5, 3, 4], [2, 1]),
    ([0, 3, 4, 1, 2, 5], [0, 1, 0]),
    ([3, 0, 1, 4, 5, 2], [0, 1, 2]),
    ([0, 4, 2, 3, 1, 5], [1, 0, 1]),
    ([2, 0, 4, 1, 5, 3], [1, 2, 0]),
    ([2, 1, 0, 5, 4, 3], [1, 2, 1]),
    ([1, 3, 0, 5, 2, 4], [2, 0, 1]),
    ([1, 2, 5, 0, 3, 4], [2, 1, 0]),
    ([3, 0, 4, 1, 5, 2], [0, 1, 2, 0]),
    ([3, 1, 0, 5, 4, 2], [0, 1, 2, 1]),
    ([0, 4, 3, 2, 1, 5], [1, 0, 1, 0]),
    ([4, 0, 2, 3, 5, 1], [1, 0, 1, 2]),
    ([2, 4, 0, 5, 1, 3], [1, 2, 0, 1]),
    ([2, 1, 5, 0, 4, 3], [1, 2, 1, 0]),
    ([1, 3, 5, 0, 2, 4], [2, 0, 1, 0]),
    ([1, 5, 2, 3, 0, 4], [2, 1, 0, 1]),
    ([3, 4, 0, 5, 1, 2], [0, 1, 2, 0, 1]),
    ([3, 1, 5, 0, 4, 2], [0, 1, 2, 1, 0]),
    ([4, 0, 3, 2, 5, 1], [1, 0, 1, 2, 0]),
    ([4, 2, 0, 5, 3, 1], [1, 0, 1, 2, 1]),
    ([2, 4, 5, 0, 1, 3], [1, 2, 0, 1, 0]),
    ([2, 5, 1, 4, 0, 3], [1, 2, 1, 0, 1]),
    ([1, 5, 3, 2, 0, 4], [2, 1, 0, 1, 0]),
    ([5, 1, 2, 3, 4, 0], [2, 1, 0, 1, 2]),
    ([3, 4, 5, 0, 1, 2], [0, 1, 2, 0, 1, 0]),
    ([3, 5, 1, 4, 0, 2], [0, 1, 2, 1, 0, 1]),
    ([4, 3, 0, 5, 2, 1], [1, 0, 1, 2, 0, 1]),
    ([4, 2, 5, 0, 3, 1], [1, 0, 1, 2, 1, 0]),
    ([2, 5, 4, 1, 0, 3], [1, 2, 1, 0, 1, 0]),
    ([5, 1, 3, 2, 4, 0], [2, 1, 0, 1, 2, 0]),
    ([5, 2, 1, 4, 3, 0], [2, 1, 0, 1, 2, 1]),
    ([3, 5, 4, 1, 0, 2], [0, 1, 2, 1, 0, 1, 0]),
    ([4, 3, 5, 0, 2, 1], [1, 0, 1, 2, 0, 1, 0]),
    ([4, 5, 2, 3, 0, 1], [1, 0, 1, 2, 1, 0, 1]),
    ([5, 3, 1, 4, 2, 0], [2, 1, 0, 1, 2, 0, 1]),
    ([5, 2, 4, 1, 3, 0], [2, 1, 0, 1, 2, 1, 0]),
    ([4, 5, 3, 2, 0, 1], [1, 0, 1, 2, 1, 0, 1, 0]),
    ([5, 3, 4, 1, 2, 0], [2, 1, 0, 1, 2, 0, 1, 0]),
    ([5, 4, 2, 3, 1, 0], [2, 1, 0, 1, 2, 1, 0, 1]),
    ([5, 4, 3, 2, 1, 0], [2, 1, 0, 1, 2, 1, 0, 1, 0])]

/-- Length read off the table. -/
def f (u : List (Fin 6)) : ℕ := ((LT.lookup u).map List.length).getD 0

/-- Conjugating words for the nine reflections. -/
def TW : List (List (Fin 3) × Fin 3) := [([], 0), ([1], 0), ([2, 1], 0), ([], 1), ([1], 2), ([], 2), ([0], 1), ([0, 1], 2), ([1, 0, 1], 2)]

/-- The nine reflections. -/
def T9 : List (Perm (Fin 6)) := TW.map fun q => wp q.1 * gen q.2 * (wp q.1)⁻¹

/-- The nine reflections as value lists. -/
def T9t : List (List (Fin 6)) := [[0, 1, 3, 2, 4, 5], [0, 4, 2, 3, 1, 5], [5, 1, 2, 3, 4, 0], [0, 2, 1, 4, 3, 5], [2, 1, 0, 5, 4, 3], [1, 0, 2, 3, 5, 4], [0, 3, 4, 1, 2, 5], [3, 1, 5, 0, 4, 2], [4, 5, 2, 3, 0, 1]]

/-- The k-th reflection. -/
def tr (k : ℕ) : Perm (Fin 6) := T9.getD k 1

/-- Left action of the k-th reflection on value lists. -/
def act (k : ℕ) (u : List (Fin 6)) : List (Fin 6) :=
  u.map fun a : Fin 6 => (T9t.getD k []).getD a.val 0

/-- The witness: x = s0, y = s2 s0, w = s1 s0 s1 s2 s1 s0 s1. -/
def X : Perm (Fin 6) := wp [0]
def Y : Perm (Fin 6) := wp [2, 0]
def Wd : Perm (Fin 6) := wp [1, 0, 1, 2, 1, 0, 1]

/-- Reflections r with r x <= w, each with a chain of reflections from r x up to w. -/
def FX : List (ℕ × List ℕ) := [(0, [0, 3, 0, 3, 4, 5, 6]), (1, [4, 5, 6]), (3, [0, 3, 4, 5, 6]), (4, [0, 3, 7]), (5, [3, 0, 3, 4, 7]), (6, [1, 3, 4, 5, 6]), (7, [1, 3, 4])]

/-- Reflections r with r y <= w, each with a chain from r y up to w. -/
def FY : List (ℕ × List ℕ) := [(0, [0, 3, 0, 3, 4, 7]), (1, [4, 7]), (2, [3, 6]), (3, [0, 3, 4, 7]), (4, [0, 3, 5, 6]), (5, [3, 0, 3, 4, 5, 6]), (6, [1, 3, 4, 7]), (7, [2, 3, 5, 6])]

/-- The other reflections, each with an up-closed set containing r x but not w. -/
def GX : List (ℕ × List (List (Fin 6))) := [(2, [[5, 1, 3, 2, 4, 0], [5, 3, 1, 4, 2, 0], [5, 2, 4, 1, 3, 0], [5, 3, 4, 1, 2, 0], [5, 4, 2, 3, 1, 0], [5, 4, 3, 2, 1, 0]]), (8, [[4, 5, 3, 2, 0, 1], [5, 4, 3, 2, 1, 0]])]

/-- The other reflection, with an up-closed set containing r y but not w. -/
def GY : List (ℕ × List (List (Fin 6))) := [(8, [[5, 4, 3, 2, 1, 0]])]

/-- A chain of reflections (by index) applied on the left, each step raising the length. -/
def chk : List ℕ → List (Fin 6) → List (Fin 6) → Bool
  | [], u, v => decide (u = v)
  | k :: ks, u, v => decide (k < 9) && decide (f u < f (act k u)) && chk ks (act k u) v

lemma tab_mul (h g : Perm (Fin 6)) : tab (h * g) = (tab g).map h := rfl

lemma tab_inj {g h : Perm (Fin 6)} (e : tab g = tab h) : g = h := by
  ext a
  simp only [tab, List.cons.injEq] at e
  obtain ⟨e0, e1, e2, e3, e4, e5, -⟩ := e
  fin_cases a <;> simp_all

lemma wp_cons (i : Fin 3) (l : List (Fin 3)) : wp (i :: l) = gen i * wp l := by
  simp [wp]

lemma gen_inv : ∀ i : Fin 3, (gen i)⁻¹ = gen i := by decide

lemma wp_inv (l : List (Fin 3)) : (wp l)⁻¹ = wp l.reverse := by
  have h : (fun x : Perm (Fin 6) => x⁻¹) ∘ gen = gen := funext gen_inv
  simp only [wp, List.prod_inv_reverse, List.map_map, h, List.map_reverse]

lemma wp_mem : ∀ l : List (Fin 3), wp l ∈ W
  | [] => by simp [wp, W, one_mem]
  | i :: l => by
    rw [wp_cons]
    exact mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) (wp_mem l)

lemma word_of_mem {g : Perm (Fin 6)} (hg : g ∈ W) : ∃ l, wp l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨[i], by simp [wp]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨l1, rfl⟩ := ihx
    obtain ⟨l2, rfl⟩ := ihy
    exact ⟨l1 ++ l2, by simp [wp]⟩
  | inv x _ ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨l.reverse, (wp_inv l).symm⟩

set_option maxRecDepth 20000 in
lemma D1 : ∀ p ∈ LT, tab (wp p.2) = p.1 ∧ f p.1 = p.2.length := by decide

set_option maxRecDepth 20000 in
lemma D2a : ∀ p ∈ LT, p.1.map (gen 0) ∈ LT.map Prod.fst ∧
    f (p.1.map (gen 0)) ≤ f p.1 + 1 := by decide

set_option maxRecDepth 20000 in
lemma D2b : ∀ p ∈ LT, p.1.map (gen 1) ∈ LT.map Prod.fst ∧
    f (p.1.map (gen 1)) ≤ f p.1 + 1 := by decide

set_option maxRecDepth 20000 in
lemma D2c : ∀ p ∈ LT, p.1.map (gen 2) ∈ LT.map Prod.fst ∧
    f (p.1.map (gen 2)) ≤ f p.1 + 1 := by decide

lemma D2 : ∀ p ∈ LT, ∀ i : Fin 3, p.1.map (gen i) ∈ LT.map Prod.fst ∧
    f (p.1.map (gen i)) ≤ f p.1 + 1 := by
  intro p hp i
  fin_cases i
  exacts [D2a p hp, D2b p hp, D2c p hp]

set_option maxRecDepth 20000 in
lemma D3 : tab 1 ∈ LT.map Prod.fst ∧ f (tab 1) = 0 := by decide

set_option maxRecDepth 20000 in
lemma hT9 : T9.map tab = T9t := by decide

lemma hlen9 : T9.length = 9 := rfl

set_option maxRecDepth 20000 in
lemma D4 : ∀ k < 9, ∀ a : Fin 6, (T9t.getD k []).getD a.val 0 = tr k a := by decide

set_option maxRecDepth 20000 in
lemma D6 : ∀ k < 9, ∀ j : Fin 3,
    (tab (gen j)).map (fun b : Fin 6 => gen j ((T9t.getD k []).getD b.val 0)) ∈ T9t := by decide

set_option maxRecDepth 20000 in
lemma D6b : ∀ i : Fin 3, tab (gen i) ∈ T9t := by decide

lemma lemA : ∀ l : List (Fin 3), tab (wp l) ∈ LT.map Prod.fst ∧ f (tab (wp l)) ≤ l.length
  | [] => ⟨D3.1, D3.2.le⟩
  | i :: l => by
    obtain ⟨hm, hle⟩ := lemA l
    obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
    have h2 := D2 p hp i
    rw [hpe] at h2
    rw [wp_cons, tab_mul]
    refine ⟨h2.1, ?_⟩
    simp only [List.length_cons]
    omega

lemma len_eq {g : Perm (Fin 6)} (hg : g ∈ W) : len g = f (tab g) := by
  obtain ⟨l, rfl⟩ := word_of_mem hg
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (lemA l).1
    obtain ⟨h1, h2⟩ := D1 p hp
    unfold len
    apply Nat.sInf_le
    refine ⟨p.2, ?_, ?_⟩
    · rw [← h2, hpe]
    · exact tab_inj (h1.trans hpe)
  · have hne : {n | ∃ l' : List (Fin 3), l'.length = n ∧ (l'.map gen).prod = wp l}.Nonempty :=
      ⟨_, l, rfl, rfl⟩
    obtain ⟨l', hl', hw'⟩ := Nat.sInf_mem hne
    have h3 := (lemA l').2
    rw [show wp l' = wp l from hw', hl'] at h3
    exact h3

lemma mem_T9_of_tab {t : Perm (Fin 6)} (ht : tab t ∈ T9t) : t ∈ T9 := by
  rw [← hT9] at ht
  obtain ⟨t', h', e⟩ := List.mem_map.1 ht
  rwa [← tab_inj e]

lemma tr_mem {k : ℕ} (hk : k < 9) : tr k ∈ T9 := by
  rw [tr, List.getD_eq_getElem _ _ (by rw [hlen9]; exact hk)]
  exact List.getElem_mem _

lemma T9_tr {t : Perm (Fin 6)} (ht : t ∈ T9) : ∃ k < 9, tr k = t := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 ht
  refine ⟨k, hlen9 ▸ hk, ?_⟩
  rw [tr, List.getD_eq_getElem _ _ hk, e]

lemma act_tab {k : ℕ} (hk : k < 9) (a : Perm (Fin 6)) : act k (tab a) = tab (tr k * a) := by
  rw [tab_mul, act]
  exact List.map_congr_left fun b _ => D4 k hk b

lemma conj_T9 {t : Perm (Fin 6)} (ht : t ∈ T9) (j : Fin 3) : gen j * t * (gen j)⁻¹ ∈ T9 := by
  obtain ⟨k, hk, rfl⟩ := T9_tr ht
  apply mem_T9_of_tab
  have e : tab (gen j * tr k * (gen j)⁻¹) =
      (tab (gen j)).map (fun b : Fin 6 => gen j ((T9t.getD k []).getD b.val 0)) := by
    rw [gen_inv, tab_mul]
    refine List.map_congr_left fun b _ => ?_
    rw [Perm.mul_apply, D4 k hk b]
  rw [e]
  exact D6 k hk j

lemma conj_mem : ∀ (l : List (Fin 3)) (i : Fin 3), wp l * gen i * (wp l)⁻¹ ∈ T9
  | [], i => by simpa [wp] using mem_T9_of_tab (D6b i)
  | j :: l, i => by
    have h := conj_T9 (conj_mem l i) j
    rw [wp_cons]
    have e : gen j * wp l * gen i * (gen j * wp l)⁻¹ =
        gen j * (wp l * gen i * (wp l)⁻¹) * (gen j)⁻¹ := by group
    rw [e]
    exact h

lemma refl_sub {r : Perm (Fin 6)} (hr : r ∈ refl) : r ∈ T9 := by
  obtain ⟨g, hg, i, rfl⟩ := hr
  obtain ⟨l, rfl⟩ := word_of_mem hg
  exact conj_mem l i

lemma T9_sub {t : Perm (Fin 6)} (ht : t ∈ T9) : t ∈ refl := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 ht
  exact ⟨wp q.1, wp_mem _, q.2, rfl⟩

lemma T9_W {t : Perm (Fin 6)} (ht : t ∈ T9) : t ∈ W := by
  obtain ⟨g, hg, i, rfl⟩ := T9_sub ht
  exact mul_mem (mul_mem hg (Subgroup.subset_closure ⟨i, rfl⟩)) (inv_mem hg)

/-- An up-closed set of value lists contains everything above its members. -/
lemma up_sound (U : List (List (Fin 6)))
    (hU : ∀ v ∈ U, ∀ k < 9, f v < f (act k v) → act k v ∈ U)
    {a b : Perm (Fin 6)} (ha : a ∈ W) (h0 : tab a ∈ U) (h : bruhat a b) : b ∈ W ∧ tab b ∈ U := by
  induction h with
  | refl => exact ⟨ha, h0⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hbU⟩ := ih
    obtain ⟨t, ht, rfl, hlt⟩ := hbc
    obtain ⟨k, hk, rfl⟩ := T9_tr (refl_sub ht)
    have hcW : tr k * _ ∈ W := mul_mem (T9_W (tr_mem hk)) hb
    rw [len_eq hb, len_eq hcW, ← act_tab hk] at hlt
    exact ⟨hcW, by rw [← act_tab hk]; exact hU _ hbU k hk hlt⟩

lemma chk_sound : ∀ (ks : List ℕ) (a b : Perm (Fin 6)), a ∈ W →
    chk ks (tab a) (tab b) = true → bruhat a b
  | [], a, b, _, h => by
    have e : tab a = tab b := of_decide_eq_true h
    rw [tab_inj e]
    exact Relation.ReflTransGen.refl
  | k :: ks, a, b, ha, h => by
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, hlt⟩, hr⟩ := h
    have hcW : tr k * a ∈ W := mul_mem (T9_W (tr_mem hk)) ha
    rw [act_tab hk] at hlt hr
    refine Relation.ReflTransGen.head ⟨tr k, T9_sub (tr_mem hk), rfl, ?_⟩
      (chk_sound ks (tr k * a) b hcW hr)
    rw [len_eq ha, len_eq hcW]
    exact hlt

lemma count {Z : Perm (Fin 6)} (hZ : Z ∈ W) (F : List (ℕ × List ℕ))
    (G : List (ℕ × List (List (Fin 6))))
    (hF : ∀ q ∈ F, q.1 < 9 ∧ chk q.2 (act q.1 (tab Z)) (tab Wd) = true)
    (hG : ∀ q ∈ G, q.1 < 9 ∧ act q.1 (tab Z) ∈ q.2 ∧ tab Wd ∉ q.2 ∧
      ∀ v ∈ q.2, ∀ k < 9, f v < f (act k v) → act k v ∈ q.2)
    (hN : ∀ k < 9, k ∈ F.map Prod.fst ∨ k ∈ G.map Prod.fst)
    (hnd : ((F.map Prod.fst).map fun k => act k (tab Z)).Nodup) :
    {r | r ∈ refl ∧ bruhat (r * Z) Wd}.ncard = F.length := by
  have hS : {r | r ∈ refl ∧ bruhat (r * Z) Wd} = ↑((F.map Prod.fst).map tr).toFinset := by
    ext r
    simp only [Set.mem_ofPred_eq, List.coe_toFinset]
    constructor
    · rintro ⟨hr, hb⟩
      obtain ⟨k, hk, rfl⟩ := T9_tr (refl_sub hr)
      rcases hN k hk with h | h
      · exact List.mem_map.2 ⟨k, h, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
        obtain ⟨-, h1, h2, h3⟩ := hG q hq
        rw [act_tab hk] at h1
        exact absurd (up_sound q.2 h3 (mul_mem (T9_W (tr_mem hk)) hZ) h1 hb).2 h2
    · intro hr
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
      obtain ⟨h1, h2⟩ := hF q hq
      rw [act_tab h1] at h2
      exact ⟨T9_sub (tr_mem h1), chk_sound _ _ _ (mul_mem (T9_W (tr_mem h1)) hZ) h2⟩
  have hnd' : ((F.map Prod.fst).map tr).Nodup := by
    refine List.Nodup.of_map (fun r => tab (r * Z)) ?_
    have e : ((F.map Prod.fst).map tr).map (fun r => tab (r * Z)) =
        (F.map Prod.fst).map fun k => act k (tab Z) := by
      rw [List.map_map]
      refine List.map_congr_left fun k hk => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hk
      exact (act_tab (hF q hq).1 Z).symm
    rw [e]
    exact hnd
  rw [hS, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd', List.length_map, List.length_map]

set_option maxRecDepth 20000 in
lemma CX : ∀ q ∈ FX, q.1 < 9 ∧ chk q.2 (act q.1 (tab X)) (tab Wd) = true := by decide

set_option maxRecDepth 20000 in
lemma CY : ∀ q ∈ FY, q.1 < 9 ∧ chk q.2 (act q.1 (tab Y)) (tab Wd) = true := by decide

set_option maxRecDepth 20000 in
lemma UX : ∀ q ∈ GX, q.1 < 9 ∧ act q.1 (tab X) ∈ q.2 ∧ tab Wd ∉ q.2 ∧
    ∀ v ∈ q.2, ∀ k < 9, f v < f (act k v) → act k v ∈ q.2 := by decide

set_option maxRecDepth 20000 in
lemma UY : ∀ q ∈ GY, q.1 < 9 ∧ act q.1 (tab Y) ∈ q.2 ∧ tab Wd ∉ q.2 ∧
    ∀ v ∈ q.2, ∀ k < 9, f v < f (act k v) → act k v ∈ q.2 := by decide

theorem solution : ¬ (∀ x y w : Perm (Fin 6), x ∈ W → y ∈ W → w ∈ W →
    bruhat x y → bruhat y w →
    {r | r ∈ refl ∧ bruhat (r * x) w}.ncard = len w →
    {r | r ∈ refl ∧ bruhat (r * y) w}.ncard = len w) := by
  intro h
  have hx : X ∈ W := wp_mem _
  have hy : Y ∈ W := wp_mem _
  have hw : Wd ∈ W := wp_mem _
  have hlen : len Wd = 7 := by rw [len_eq hw]; decide
  have hcx := count hx FX GX CX UX (by decide) (by decide)
  have hcy := count hy FY GY CY UY (by decide) (by decide)
  have := h X Y Wd hx hy hw (chk_sound [5] X Y hx (by decide))
    (chk_sound [3, 0, 3, 4, 7] Y Wd hy (by decide)) (by rw [hcx, hlen]; rfl)
  rw [hcy, hlen] at this
  exact absurd this (by decide)

end OMA.P_mo_342663

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342663.main) := OMA.P_mo_342663.solution
