import OMAStatements.S_arxiv_2204_07928

/-!
Disproof of the List Colouring Reconfiguration Conjecture of arXiv:2204.07928.

The counterexample is the graph G_5 of W. Cames van Batenburg, Large diameter for
(Δ+2)-colouring reconfiguration, arXiv:2611.17022, Theorem 3, for t = 5: vertices x_i
(i < 5) and y_ij (i ≠ j), where y_ij is adjacent to x_i and x_j. It has 25 vertices, maximum
degree 8 and matching number 5 (every edge meets X = {x_i}). All lists are {0, ..., 9}, which
has 10 >= d(v) + 2 colours at every vertex. With a_i = i and b_i = 5 + i, the colourings
α(x_i) = a_i, α(y_ij) = b_i and β(x_i) = b_i, β(y_ij) = a_j are at distance at least 31 > 25 + 5.

The argument follows the proof of Theorem 3 there: every vertex is recoloured at least once;
a vertex x_i recoloured exactly twice has a repeated neighbour y_ij or y_ji (Claim 1); two
vertices x_i, x_j recoloured exactly once force y_ij or y_ji to be repeated (Claim 2); and a
finite count finishes the bound. A walk in the reconfiguration graph is read as the sequence of
colourings along it.
-/

namespace OMA.P_arxiv_2204_07928

open OMA.S_arxiv_2204_07928

/-- The vertices of `G_5`: `x_i = inl i`, and `inr (i, r)` is `y_ij` with `j = skip i r`. -/
abbrev V := Fin 5 ⊕ (Fin 5 × Fin 4)

/-- The second index `j ≠ i` of the vertex `inr (i, r)`. -/
def skip (i : Fin 5) (r : Fin 4) : ℕ := if r.val < i.val then r.val else r.val + 1

/-- Adjacency of `G_5`: `x_k` is adjacent to `y_ij` exactly when `k = i` or `k = j`. -/
def adj : V → V → Prop
  | Sum.inl k, Sum.inr (i, r) => k.val = i.val ∨ k.val = skip i r
  | Sum.inr (i, r), Sum.inl k => k.val = i.val ∨ k.val = skip i r
  | _, _ => False

instance : DecidableRel adj := fun u v => by
  rcases u with u | ⟨i, r⟩ <;> rcases v with v | ⟨j, s⟩ <;> unfold adj <;> infer_instance

/-- The graph `G_5` of arXiv:2611.17022, Theorem 3. -/
def G : SimpleGraph V where
  Adj := adj
  symm := ⟨fun u v h => by
    rcases u with u | ⟨i, r⟩ <;> rcases v with v | ⟨j, s⟩ <;> simp_all [adj]⟩
  loopless := ⟨fun u h => by
    rcases u with u | ⟨i, r⟩ <;> simp_all [adj]⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)

/-- All lists are the ten colours `0, ..., 9` (`a_i = i`, `b_i = 5 + i`). -/
def L : V → Finset ℕ := fun _ => Finset.range 10

/-- The colouring `α`: `α(x_i) = a_i`, `α(y_ij) = b_i`. -/
def α : V → ℕ
  | Sum.inl i => i.val
  | Sum.inr (i, _) => 5 + i.val

/-- The colouring `β`: `β(x_i) = b_i`, `β(y_ij) = a_j`. -/
def β : V → ℕ
  | Sum.inl i => 5 + i.val
  | Sum.inr (i, r) => skip i r

theorem α_col : IsLColouring G L α := by
  refine ⟨fun v => ?_, ?_⟩
  · simp only [L, Finset.mem_range]
    rcases v with v | ⟨i, r⟩ <;> simp [α] <;> omega
  · decide

theorem β_col : IsLColouring G L β := by
  refine ⟨fun v => ?_, ?_⟩
  · simp only [L, Finset.mem_range]
    rcases v with v | ⟨i, r⟩ <;> simp only [β, skip] <;> (try split) <;> omega
  · decide

theorem α_ne_β : ∀ v, α v ≠ β v := by decide

theorem α_x (i : Fin 5) : α (Sum.inl i) = i.val := rfl
theorem β_x (i : Fin 5) : β (Sum.inl i) = 5 + i.val := rfl

/-- The position code of `j` among the indices different from `i`. -/
def code (i j : Fin 5) : Fin 4 :=
  ⟨if j.val < i.val then j.val else j.val - 1, by split <;> omega⟩

/-- The vertex `y_ij`. -/
def yv (i j : Fin 5) : V := Sum.inr (i, code i j)

theorem adj_x_y1 : ∀ i j : Fin 5, i ≠ j → G.Adj (Sum.inl i) (yv i j) := by decide
theorem adj_x_y2 : ∀ i j : Fin 5, i ≠ j → G.Adj (Sum.inl j) (yv i j) := by decide
theorem α_y : ∀ i j : Fin 5, α (yv i j) = 5 + i.val := by decide
theorem β_y : ∀ i j : Fin 5, i ≠ j → β (yv i j) = j.val := by decide
theorem x_ne_y : ∀ i j k : Fin 5, (Sum.inl k : V) ≠ yv i j := by decide

theorem y_0_1 : yv 0 1 = Sum.inr (0, 0) := rfl
theorem y_0_2 : yv 0 2 = Sum.inr (0, 1) := rfl
theorem y_0_3 : yv 0 3 = Sum.inr (0, 2) := rfl
theorem y_0_4 : yv 0 4 = Sum.inr (0, 3) := rfl
theorem y_1_0 : yv 1 0 = Sum.inr (1, 0) := rfl
theorem y_1_2 : yv 1 2 = Sum.inr (1, 1) := rfl
theorem y_1_3 : yv 1 3 = Sum.inr (1, 2) := rfl
theorem y_1_4 : yv 1 4 = Sum.inr (1, 3) := rfl
theorem y_2_0 : yv 2 0 = Sum.inr (2, 0) := rfl
theorem y_2_1 : yv 2 1 = Sum.inr (2, 1) := rfl
theorem y_2_3 : yv 2 3 = Sum.inr (2, 2) := rfl
theorem y_2_4 : yv 2 4 = Sum.inr (2, 3) := rfl
theorem y_3_0 : yv 3 0 = Sum.inr (3, 0) := rfl
theorem y_3_1 : yv 3 1 = Sum.inr (3, 1) := rfl
theorem y_3_2 : yv 3 2 = Sum.inr (3, 2) := rfl
theorem y_3_4 : yv 3 4 = Sum.inr (3, 3) := rfl
theorem y_4_0 : yv 4 0 = Sum.inr (4, 0) := rfl
theorem y_4_1 : yv 4 1 = Sum.inr (4, 1) := rfl
theorem y_4_2 : yv 4 2 = Sum.inr (4, 2) := rfl
theorem y_4_3 : yv 4 3 = Sum.inr (4, 3) := rfl

/-- The counting step of arXiv:2611.17022 for `t = 5`, with `s_i` the number of
recolourings of `x_i` and `p_ij` the number of recolourings of `y_ij` and `y_ji`. -/
theorem arith (s0 s1 s2 s3 s4 : ℕ)
    (p01 p02 p03 p04 p12 p13 p14 p23 p24 p34 : ℕ)
    (hs0 : 1 ≤ s0) (hs1 : 1 ≤ s1) (hs2 : 1 ≤ s2) (hs3 : 1 ≤ s3) (hs4 : 1 ≤ s4)
    (hp01 : 2 ≤ p01) (c01 : 5 ≤ p01 + s0 + s1)
    (hp02 : 2 ≤ p02) (c02 : 5 ≤ p02 + s0 + s2)
    (hp03 : 2 ≤ p03) (c03 : 5 ≤ p03 + s0 + s3)
    (hp04 : 2 ≤ p04) (c04 : 5 ≤ p04 + s0 + s4)
    (hp12 : 2 ≤ p12) (c12 : 5 ≤ p12 + s1 + s2)
    (hp13 : 2 ≤ p13) (c13 : 5 ≤ p13 + s1 + s3)
    (hp14 : 2 ≤ p14) (c14 : 5 ≤ p14 + s1 + s4)
    (hp23 : 2 ≤ p23) (c23 : 5 ≤ p23 + s2 + s3)
    (hp24 : 2 ≤ p24) (c24 : 5 ≤ p24 + s2 + s4)
    (hp34 : 2 ≤ p34) (c34 : 5 ≤ p34 + s3 + s4)
    (d0 : s0 = 2 → 9 ≤ p01 + p02 + p03 + p04)
    (d1 : s1 = 2 → 9 ≤ p01 + p12 + p13 + p14)
    (d2 : s2 = 2 → 9 ≤ p02 + p12 + p23 + p24)
    (d3 : s3 = 2 → 9 ≤ p03 + p13 + p23 + p34)
    (d4 : s4 = 2 → 9 ≤ p04 + p14 + p24 + p34)
    : 31 ≤ s0 + s1 + s2 + s3 + s4 + p01 + p02 + p03 + p04 + p12 + p13 + p14 + p23 + p24 + p34 := by
  all_goals rcases (show s0 = 1 ∨ s0 = 2 ∨ 3 ≤ s0 by omega) with x0 | x0 | x0
  all_goals (try have e0 := d0 x0)
  all_goals clear d0
  all_goals rcases (show s1 = 1 ∨ s1 = 2 ∨ 3 ≤ s1 by omega) with x1 | x1 | x1
  all_goals (try have e1 := d1 x1)
  all_goals clear d1
  all_goals rcases (show s2 = 1 ∨ s2 = 2 ∨ 3 ≤ s2 by omega) with x2 | x2 | x2
  all_goals (try have e2 := d2 x2)
  all_goals clear d2
  all_goals rcases (show s3 = 1 ∨ s3 = 2 ∨ 3 ≤ s3 by omega) with x3 | x3 | x3
  all_goals (try have e3 := d3 x3)
  all_goals clear d3
  all_goals rcases (show s4 = 1 ∨ s4 = 2 ∨ 3 ≤ s4 by omega) with x4 | x4 | x4
  all_goals (try have e4 := d4 x4)
  all_goals clear d4
  all_goals omega

theorem lin2 {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : 2 ≤ p)
    (h : a = 1 → b = 1 → 3 ≤ p) : 5 ≤ p + a + b := by
  by_cases h1 : a = 1 <;> by_cases h2 : b = 1 <;> simp_all <;> omega

section Core

variable (m : ℕ) (f : ℕ → V → ℕ)
  (hp : ∀ k u v, G.Adj u v → f k u ≠ f k v)
  (hc : ∀ k v, f k v < 10)
  (hs : ∀ k < m, ∃ v, f k v ≠ f (k + 1) v ∧ ∀ u, u ≠ v → f k u = f (k + 1) u)
  (h0 : f 0 = α) (hm : f m = β)

/-- The steps at which the vertex `v` is recoloured. -/
def S (v : V) : Finset ℕ := (Finset.range m).filter (fun k => f k v ≠ f (k + 1) v)

/-- The number of recolourings of `v`. -/
def cnt (v : V) : ℕ := (S m f v).card

include hs in
theorem uniq {k : ℕ} (hk : k < m) {u v : V} (hu : f k u ≠ f (k + 1) u)
    (hv : f k v ≠ f (k + 1) v) : u = v := by
  obtain ⟨w, -, hw⟩ := hs k hk
  by_contra huv
  by_cases h : u = w
  · subst h
    exact hv (hw v (Ne.symm huv))
  · exact hu (hw u h)

theorem stable (v : V) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ j, a ≤ j → j < b → f j v = f (j + 1) v) : f a v = f b v := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [ih (fun j h1 h2 => h j h1 (by omega))]
    exact h n hn (by omega)

theorem notin {v : V} {j : ℕ} (hj : j < m) (h : j ∉ S m f v) : f j v = f (j + 1) v := by
  simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_not] at h
  exact h hj

include hs in
theorem sum_cnt : ∑ v, cnt m f v = m := by
  simp only [cnt, S, Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ k ∈ Finset.range m, (∑ v : V, if f k v ≠ f (k + 1) v then 1 else 0) = 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Finset.card_filter]
    obtain ⟨w, hw, -⟩ := hs k hk
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hu
      exact uniq m f hs hk hu hw
    · rintro rfl
      exact hw
  rw [Finset.sum_congr rfl this]
  simp

include h0 hm in
theorem cnt_pos (v : V) : 1 ≤ cnt m f v := by
  by_contra h
  have h' : S m f v = ∅ := by
    rw [← Finset.card_eq_zero]
    simp only [cnt] at h
    omega
  have := stable f v (Nat.zero_le m) (fun j _ hj => notin m f hj (by rw [h']; simp))
  rw [h0, hm] at this
  exact α_ne_β v this

theorem once {v : V} (h : cnt m f v = 1) : ∃ p < m, f p v ≠ f (p + 1) v ∧
    (∀ k ≤ p, f k v = f 0 v) ∧ (∀ k, p < k → k ≤ m → f k v = f m v) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hmem : p ∈ S m f v := by rw [hp]; simp
  simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
  have hno : ∀ j, j < m → j ≠ p → f j v = f (j + 1) v := fun j hj hjp =>
    notin m f hj (by rw [hp]; simpa using hjp)
  refine ⟨p, hmem.1, hmem.2, fun k hk => ?_, fun k hk hkm => ?_⟩
  · exact (stable f v (Nat.zero_le k) (fun j _ hj => hno j (by omega) (by omega))).symm
  · exact stable f v hkm (fun j hj hj' => hno j hj' (by omega))

theorem twice {v : V} (h : cnt m f v = 2) : ∃ p q, p < q ∧ q < m ∧
    f p v ≠ f (p + 1) v ∧ f q v ≠ f (q + 1) v ∧
    (∀ k ≤ p, f k v = f 0 v) ∧ (∀ k, p < k → k ≤ q → f k v = f (p + 1) v) ∧
    (∀ k, q < k → k ≤ m → f k v = f m v) := by
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp h
  have key : ∀ p q, p < q → S m f v = {p, q} → ∃ p q, p < q ∧ q < m ∧
      f p v ≠ f (p + 1) v ∧ f q v ≠ f (q + 1) v ∧
      (∀ k ≤ p, f k v = f 0 v) ∧ (∀ k, p < k → k ≤ q → f k v = f (p + 1) v) ∧
      (∀ k, q < k → k ≤ m → f k v = f m v) := by
    intro p q hpq hS
    have hp : p ∈ S m f v := by rw [hS]; simp
    have hq : q ∈ S m f v := by rw [hS]; simp
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp hq
    have hno : ∀ j, j < m → j ≠ p → j ≠ q → f j v = f (j + 1) v := fun j hj h1 h2 =>
      notin m f hj (by rw [hS]; simp [h1, h2])
    refine ⟨p, q, hpq, hq.1, hp.2, hq.2, fun k hk => ?_, fun k hk hkq => ?_,
      fun k hk hkm => ?_⟩
    · exact (stable f v (Nat.zero_le k) (fun j _ hj => hno j (by omega) (by omega)
        (by omega))).symm
    · exact (stable f v (show p + 1 ≤ k by omega) (fun j hj hj' => hno j (by omega)
        (by omega) (by omega))).symm
    · exact stable f v hkm (fun j hj hj' => hno j hj' (by omega) (by omega))
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1
  · exact key a b h1 hS
  · exact key b a h1 (by rw [hS, Finset.pair_comm])

include hp hs h0 hm in
/-- Claim 2 of arXiv:2611.17022: two once-recoloured `x_i, x_j` force a repeated `y`. -/
theorem claim2 (i j : Fin 5) (hij : i ≠ j) (hi : cnt m f (Sum.inl i) = 1)
    (hj : cnt m f (Sum.inl j) = 1) :
    3 ≤ cnt m f (yv i j) + cnt m f (yv j i) := by
  have p1 := cnt_pos m f h0 hm (yv i j)
  have p2 := cnt_pos m f h0 hm (yv j i)
  by_contra hcon
  have e1 : cnt m f (yv i j) = 1 := by omega
  have e2 : cnt m f (yv j i) = 1 := by omega
  obtain ⟨pi, hpim, hpi, hpi1, hpi2⟩ := once m f hi
  obtain ⟨pj, hpjm, hpj, hpj1, hpj2⟩ := once m f hj
  obtain ⟨q, hqm, hq, hq1, hq2⟩ := once m f e1
  obtain ⟨q', hqm', hq', hq1', hq2'⟩ := once m f e2
  simp only [h0, hm, α_x, β_x] at hpi1 hpi2 hpj1 hpj2
  simp only [h0, hm, α_y, β_y _ _ hij, β_y _ _ (Ne.symm hij)] at hq1 hq2 hq1' hq2'
  have hji : j.val ≠ i.val := fun h => hij (Fin.ext h).symm
  -- p_j ≤ q
  have a1 : pj ≤ q := by
    by_contra hh
    have := hp (q + 1) _ _ (adj_x_y2 i j hij)
    rw [hpj1 (q + 1) (by omega), hq2 (q + 1) (by omega) (by omega)] at this
    exact this rfl
  -- q ≤ p_i
  have a2 : q ≤ pi := by
    by_contra hh
    have := hp (pi + 1) _ _ (adj_x_y1 i j hij)
    rw [hpi2 (pi + 1) (by omega) (by omega), hq1 (pi + 1) (by omega)] at this
    exact this rfl
  have a3 : pi ≤ q' := by
    by_contra hh
    have := hp (q' + 1) _ _ (adj_x_y2 j i (Ne.symm hij))
    rw [hpi1 (q' + 1) (by omega), hq2' (q' + 1) (by omega) (by omega)] at this
    exact this rfl
  have a4 : q' ≤ pj := by
    by_contra hh
    have := hp (pj + 1) _ _ (adj_x_y1 j i (Ne.symm hij))
    rw [hpj2 (pj + 1) (by omega) (by omega), hq1' (pj + 1) (by omega)] at this
    exact this rfl
  have heq : pi = pj := by omega
  subst heq
  exact hij (Sum.inl_injective (uniq m f hs hpim hpi hpj))

include hp hc hs h0 hm in
/-- Claim 1 of arXiv:2611.17022: a twice-recoloured `x_i` has a repeated neighbour. -/
theorem claim1 (i : Fin 5) (hi : cnt m f (Sum.inl i) = 2) :
    ∃ j, j ≠ i ∧ 3 ≤ cnt m f (yv i j) + cnt m f (yv j i) := by
  obtain ⟨p, q, hpq, hqm, hp', hq', h1, h2, h3⟩ := twice m f hi
  simp only [h0, hm, α_x, β_x] at h1 h3
  set c := f (p + 1) (Sum.inl i) with hcdef
  have hc10 : c < 10 := hc _ _
  have hci : c ≠ i.val := by
    intro h; apply hp'; rw [h1 p le_rfl]; exact h.symm
  have hci' : c ≠ 5 + i.val := by
    intro h; apply hq'; rw [h2 q hpq le_rfl, h3 (q + 1) (by omega) (by omega)]; exact h
  by_cases hc5 : c < 5
  · -- c = a_j: the vertex y_ij is repeated
    set j : Fin 5 := ⟨c, hc5⟩
    have hji : j ≠ i := fun h => hci (by rw [← h])
    refine ⟨j, hji, ?_⟩
    have p1 := cnt_pos m f h0 hm (yv i j)
    have p2 := cnt_pos m f h0 hm (yv j i)
    by_contra hcon
    have e1 : cnt m f (yv i j) = 1 := by omega
    obtain ⟨r, hrm, hr, hr1, hr2⟩ := once m f e1
    simp only [h0, hm, α_y, β_y _ _ (Ne.symm hji)] at hr1 hr2
    have b1 : p + 1 ≤ r := by
      by_contra hh
      have := hp (p + 1) _ _ (adj_x_y1 i j (Ne.symm hji))
      rw [hr2 (p + 1) (by omega) (by omega)] at this
      exact this rfl
    have b2 : q ≤ r := by
      by_contra hh
      have := hp (r + 1) _ _ (adj_x_y1 i j (Ne.symm hji))
      rw [h2 (r + 1) (by omega) (by omega), hr2 (r + 1) (by omega) (by omega)] at this
      exact this rfl
    have b3 : r ≤ q := by
      by_contra hh
      have := hp (q + 1) _ _ (adj_x_y1 i j (Ne.symm hji))
      rw [h3 (q + 1) (by omega) (by omega), hr1 (q + 1) (by omega)] at this
      exact this rfl
    have hrq : r = q := by omega
    subst hrq
    exact x_ne_y i j i (uniq m f hs hqm hq' hr)
  · -- c = b_j: the vertex y_ji is repeated
    set j : Fin 5 := ⟨c - 5, by omega⟩
    have hji : j ≠ i := fun h => hci' (by
      have : (j : ℕ) = i.val := by rw [h]
      simp only [j] at this
      omega)
    refine ⟨j, hji, ?_⟩
    have p1 := cnt_pos m f h0 hm (yv i j)
    have p2 := cnt_pos m f h0 hm (yv j i)
    by_contra hcon
    have e2 : cnt m f (yv j i) = 1 := by omega
    obtain ⟨r, hrm, hr, hr1, hr2⟩ := once m f e2
    simp only [h0, hm, α_y, β_y _ _ hji] at hr1 hr2
    have hjc : 5 + j.val = c := by simp only [j]; omega
    have b1 : r ≤ p := by
      by_contra hh
      have := hp (p + 1) _ _ (adj_x_y2 j i hji)
      rw [hr1 (p + 1) (by omega), hjc] at this
      exact this rfl
    have b2 : p ≤ r := by
      by_contra hh
      have := hp (r + 1) _ _ (adj_x_y2 j i hji)
      rw [h1 (r + 1) (by omega), hr2 (r + 1) (by omega) (by omega)] at this
      exact this rfl
    have hrp : r = p := by omega
    subst hrp
    exact x_ne_y j i i (uniq m f hs (by omega) hp' hr)

include hp hc hs h0 hm in
/-- The recolouring sequence from `α` to `β` has at least `31` steps. -/
theorem bound : 31 ≤ m := by
  have q0 := cnt_pos m f h0 hm (Sum.inl 0)
  have q00 := cnt_pos m f h0 hm (Sum.inr (0, 0))
  have q01 := cnt_pos m f h0 hm (Sum.inr (0, 1))
  have q02 := cnt_pos m f h0 hm (Sum.inr (0, 2))
  have q03 := cnt_pos m f h0 hm (Sum.inr (0, 3))
  have q1 := cnt_pos m f h0 hm (Sum.inl 1)
  have q10 := cnt_pos m f h0 hm (Sum.inr (1, 0))
  have q11 := cnt_pos m f h0 hm (Sum.inr (1, 1))
  have q12 := cnt_pos m f h0 hm (Sum.inr (1, 2))
  have q13 := cnt_pos m f h0 hm (Sum.inr (1, 3))
  have q2 := cnt_pos m f h0 hm (Sum.inl 2)
  have q20 := cnt_pos m f h0 hm (Sum.inr (2, 0))
  have q21 := cnt_pos m f h0 hm (Sum.inr (2, 1))
  have q22 := cnt_pos m f h0 hm (Sum.inr (2, 2))
  have q23 := cnt_pos m f h0 hm (Sum.inr (2, 3))
  have q3 := cnt_pos m f h0 hm (Sum.inl 3)
  have q30 := cnt_pos m f h0 hm (Sum.inr (3, 0))
  have q31 := cnt_pos m f h0 hm (Sum.inr (3, 1))
  have q32 := cnt_pos m f h0 hm (Sum.inr (3, 2))
  have q33 := cnt_pos m f h0 hm (Sum.inr (3, 3))
  have q4 := cnt_pos m f h0 hm (Sum.inl 4)
  have q40 := cnt_pos m f h0 hm (Sum.inr (4, 0))
  have q41 := cnt_pos m f h0 hm (Sum.inr (4, 1))
  have q42 := cnt_pos m f h0 hm (Sum.inr (4, 2))
  have q43 := cnt_pos m f h0 hm (Sum.inr (4, 3))
  have d0 : cnt m f (Sum.inl 0) = 2 → 9 ≤
      (cnt m f (Sum.inr (0, 0)) + cnt m f (Sum.inr (1, 0))) +
      (cnt m f (Sum.inr (0, 1)) + cnt m f (Sum.inr (2, 0))) +
      (cnt m f (Sum.inr (0, 2)) + cnt m f (Sum.inr (3, 0))) +
      (cnt m f (Sum.inr (0, 3)) + cnt m f (Sum.inr (4, 0))) := by
    intro h
    obtain ⟨j, hj, hh⟩ := claim1 m f hp hc hs h0 hm 0 h
    rcases (by decide : ∀ j : Fin 5, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) j hj with
      rfl | rfl | rfl | rfl <;> simp only [y_0_1, y_0_2, y_0_3, y_0_4, y_1_0, y_1_2,
        y_1_3, y_1_4, y_2_0, y_2_1, y_2_3, y_2_4, y_3_0, y_3_1, y_3_2, y_3_4, y_4_0, y_4_1,
        y_4_2, y_4_3] at hh <;> omega
  have d1 : cnt m f (Sum.inl 1) = 2 → 9 ≤
      (cnt m f (Sum.inr (0, 0)) + cnt m f (Sum.inr (1, 0))) +
      (cnt m f (Sum.inr (1, 1)) + cnt m f (Sum.inr (2, 1))) +
      (cnt m f (Sum.inr (1, 2)) + cnt m f (Sum.inr (3, 1))) +
      (cnt m f (Sum.inr (1, 3)) + cnt m f (Sum.inr (4, 1))) := by
    intro h
    obtain ⟨j, hj, hh⟩ := claim1 m f hp hc hs h0 hm 1 h
    rcases (by decide : ∀ j : Fin 5, j ≠ 1 → j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4) j hj with
      rfl | rfl | rfl | rfl <;> simp only [y_0_1, y_0_2, y_0_3, y_0_4, y_1_0, y_1_2,
        y_1_3, y_1_4, y_2_0, y_2_1, y_2_3, y_2_4, y_3_0, y_3_1, y_3_2, y_3_4, y_4_0, y_4_1,
        y_4_2, y_4_3] at hh <;> omega
  have d2 : cnt m f (Sum.inl 2) = 2 → 9 ≤
      (cnt m f (Sum.inr (0, 1)) + cnt m f (Sum.inr (2, 0))) +
      (cnt m f (Sum.inr (1, 1)) + cnt m f (Sum.inr (2, 1))) +
      (cnt m f (Sum.inr (2, 2)) + cnt m f (Sum.inr (3, 2))) +
      (cnt m f (Sum.inr (2, 3)) + cnt m f (Sum.inr (4, 2))) := by
    intro h
    obtain ⟨j, hj, hh⟩ := claim1 m f hp hc hs h0 hm 2 h
    rcases (by decide : ∀ j : Fin 5, j ≠ 2 → j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4) j hj with
      rfl | rfl | rfl | rfl <;> simp only [y_0_1, y_0_2, y_0_3, y_0_4, y_1_0, y_1_2,
        y_1_3, y_1_4, y_2_0, y_2_1, y_2_3, y_2_4, y_3_0, y_3_1, y_3_2, y_3_4, y_4_0, y_4_1,
        y_4_2, y_4_3] at hh <;> omega
  have d3 : cnt m f (Sum.inl 3) = 2 → 9 ≤
      (cnt m f (Sum.inr (0, 2)) + cnt m f (Sum.inr (3, 0))) +
      (cnt m f (Sum.inr (1, 2)) + cnt m f (Sum.inr (3, 1))) +
      (cnt m f (Sum.inr (2, 2)) + cnt m f (Sum.inr (3, 2))) +
      (cnt m f (Sum.inr (3, 3)) + cnt m f (Sum.inr (4, 3))) := by
    intro h
    obtain ⟨j, hj, hh⟩ := claim1 m f hp hc hs h0 hm 3 h
    rcases (by decide : ∀ j : Fin 5, j ≠ 3 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4) j hj with
      rfl | rfl | rfl | rfl <;> simp only [y_0_1, y_0_2, y_0_3, y_0_4, y_1_0, y_1_2,
        y_1_3, y_1_4, y_2_0, y_2_1, y_2_3, y_2_4, y_3_0, y_3_1, y_3_2, y_3_4, y_4_0, y_4_1,
        y_4_2, y_4_3] at hh <;> omega
  have d4 : cnt m f (Sum.inl 4) = 2 → 9 ≤
      (cnt m f (Sum.inr (0, 3)) + cnt m f (Sum.inr (4, 0))) +
      (cnt m f (Sum.inr (1, 3)) + cnt m f (Sum.inr (4, 1))) +
      (cnt m f (Sum.inr (2, 3)) + cnt m f (Sum.inr (4, 2))) +
      (cnt m f (Sum.inr (3, 3)) + cnt m f (Sum.inr (4, 3))) := by
    intro h
    obtain ⟨j, hj, hh⟩ := claim1 m f hp hc hs h0 hm 4 h
    rcases (by decide : ∀ j : Fin 5, j ≠ 4 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j hj with
      rfl | rfl | rfl | rfl <;> simp only [y_0_1, y_0_2, y_0_3, y_0_4, y_1_0, y_1_2,
        y_1_3, y_1_4, y_2_0, y_2_1, y_2_3, y_2_4, y_3_0, y_3_1, y_3_2, y_3_4, y_4_0, y_4_1,
        y_4_2, y_4_3] at hh <;> omega
  have c01 := claim2 m f hp hs h0 hm 0 1 (by decide)
  rw [y_0_1, y_1_0] at c01
  have l01 := lin2 q0 q1 (by omega) c01
  have c02 := claim2 m f hp hs h0 hm 0 2 (by decide)
  rw [y_0_2, y_2_0] at c02
  have l02 := lin2 q0 q2 (by omega) c02
  have c03 := claim2 m f hp hs h0 hm 0 3 (by decide)
  rw [y_0_3, y_3_0] at c03
  have l03 := lin2 q0 q3 (by omega) c03
  have c04 := claim2 m f hp hs h0 hm 0 4 (by decide)
  rw [y_0_4, y_4_0] at c04
  have l04 := lin2 q0 q4 (by omega) c04
  have c12 := claim2 m f hp hs h0 hm 1 2 (by decide)
  rw [y_1_2, y_2_1] at c12
  have l12 := lin2 q1 q2 (by omega) c12
  have c13 := claim2 m f hp hs h0 hm 1 3 (by decide)
  rw [y_1_3, y_3_1] at c13
  have l13 := lin2 q1 q3 (by omega) c13
  have c14 := claim2 m f hp hs h0 hm 1 4 (by decide)
  rw [y_1_4, y_4_1] at c14
  have l14 := lin2 q1 q4 (by omega) c14
  have c23 := claim2 m f hp hs h0 hm 2 3 (by decide)
  rw [y_2_3, y_3_2] at c23
  have l23 := lin2 q2 q3 (by omega) c23
  have c24 := claim2 m f hp hs h0 hm 2 4 (by decide)
  rw [y_2_4, y_4_2] at c24
  have l24 := lin2 q2 q4 (by omega) c24
  have c34 := claim2 m f hp hs h0 hm 3 4 (by decide)
  rw [y_3_4, y_4_3] at c34
  have l34 := lin2 q3 q4 (by omega) c34
  have key := arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q0 q1 q2 q3 q4
    (by omega) l01
    (by omega) l02
    (by omega) l03
    (by omega) l04
    (by omega) l12
    (by omega) l13
    (by omega) l14
    (by omega) l23
    (by omega) l24
    (by omega) l34
    d0 d1 d2 d3 d4
  have hsum := sum_cnt m f hs
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_five,
    Fin.sum_univ_four] at hsum
  clear d0 d1 d2 d3 d4 c01 c02 c03 c04 c12 c13 c14 c23 c24 c34
  omega

end Core

/-- The `X`-endpoint of an edge of `G_5`. -/
def xend : V × V → Fin 5
  | (Sum.inl i, _) => i
  | (_, Sum.inl i) => i
  | _ => 0

theorem matching_le : matchingNumber G ≤ 5 := by
  unfold matchingNumber
  apply csSup_le'
  rintro k ⟨e, he, hd⟩
  have hinj : Function.Injective (fun t => xend (e t)) := by
    intro s t hst
    by_contra hne
    obtain ⟨d1, d2, d3, d4⟩ := hd s t hne
    have hs := he s
    have ht := he t
    simp only at hst
    revert hst d1 d2 d3 d4 hs ht
    generalize e s = P
    generalize e t = Q
    rcases P with ⟨a | a, b | b⟩ <;> rcases Q with ⟨c | c, d | d⟩ <;>
      simp [xend, G, adj]
    all_goals tauto
  simpa using Fintype.card_le_of_injective _ hinj

theorem deg8 : ∀ v : V, (Finset.univ.filter (fun u => adj v u)).card ≤ 8 := by decide

theorem dist_ge {a b : {c : V → ℕ // IsLColouring G L c}} (w : (recolGraph G L).Walk a b)
    (ha : a.1 = α) (hb : b.1 = β) : 31 ≤ w.length :=
  bound w.length (fun k => (w.getVert k).1) (fun k u v huv => (w.getVert k).2.2 u v huv)
    (fun k v => by simpa [L] using (w.getVert k).2.1 v) (fun k hk => w.adj_getVert_succ hk)
    (by show (w.getVert 0).1 = α; rw [w.getVert_zero]; exact ha)
    (by show (w.getVert w.length).1 = β; rw [w.getVert_length]; exact hb)

theorem main_proof : ¬ ListColouringReconfigurationConjecture := by
  intro h
  have h1 := h V G L (by
    intro v
    refine le_trans (Nat.add_le_add_right
      (Finset.card_le_card (t := Finset.univ.filter (fun u => adj v u)) ?_) 2) ?_
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · have h2 := deg8 v
      simp only [L, Finset.card_range]
      omega)
  let a : {c : V → ℕ // IsLColouring G L c} := ⟨α, α_col⟩
  let b : {c : V → ℕ // IsLColouring G L c} := ⟨β, β_col⟩
  have hd : (31 : ℕ∞) ≤ (recolGraph G L).edist a b :=
    le_iInf fun w => by exact_mod_cast dist_ge w rfl rfl
  have h2 : (recolGraph G L).edist a b ≤ (recolGraph G L).ediam := SimpleGraph.edist_le_ediam
  have h3 : (31 : ℕ∞) ≤ ((Fintype.card V + matchingNumber G : ℕ) : ℕ∞) := hd.trans (h2.trans h1)
  have h4 : 31 ≤ Fintype.card V + matchingNumber G := by exact_mod_cast h3
  have h5 := matching_le
  have h6 : Fintype.card V = 25 := by simp
  omega

end OMA.P_arxiv_2204_07928

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_07928.main :=
  OMA.P_arxiv_2204_07928.main_proof
