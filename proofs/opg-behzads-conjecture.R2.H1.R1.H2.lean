import OMAReductions.R_opg_behzads_conjecture_R2_H1_R1
import Mathlib

-- Credit: @carterleffen

/-!
# Total Colouring for Connected Graphs with `3 ≤ δ` and `Δ = 4`

This file proves `OMA.R_opg_behzads_conjecture_R2_H1_R1.H2`: every connected finite simple graph
on `Fin n` with minimum degree at least `3` and maximum degree `4` admits a `6`-total colouring
(Kostochka 1977).

Proof outline:
1. If `n = 5`, colour vertices by `2 v mod 5` and edges `{u, v}` by `(u + v) mod 5`. Otherwise,
   either `G` is already `4`-regular on `n ≥ 6` vertices, or its simple double cover linking
   degree-`3` twins is connected and `4`-regular on `2 n ≥ 10` vertices, so it suffices to
   `6`-total-colour any connected `4`-regular graph on at least `6` vertices.
2. Construct a `2`-factor `H₁ ⊆ G` by cycle-deletion balanced orientation followed by
   `2`-edge-colouring of the resulting `2`-regular simple bipartite graph.
3. On each cycle of `H₁`, omit one edge and alternate the remaining `k - 1 ≥ 2` edges into two
   disjoint matchings `M₄⁰, M₅⁰`; every vertex then lies on a `2`-edge path in `M₄⁰ ∪ M₅⁰`.
   Extend `(M₄⁰, M₅⁰)` to disjoint matchings `(M₄, M₅)` in `G` maximizing `|M₄| + |M₅|`. Then
   the unmatched sets `S₄, S₅` are disjoint and each is independent in `G`.
4. Properly `4`-colour the vertices of `G[V \ (S₄ ∪ S₅)]`: greedily towards a vertex of degree
   at most `3` per component when `S₄ ∪ S₅` is nonempty, and via Brooks' theorem for connected
   `4`-regular graphs on at least `6` vertices (cut-vertex block gluing plus minimal-end-component
   cherry extraction) when `S₄ ∪ S₅` is empty.
5. Assign colours `4, 5` to `(S₄, M₄)` and `(S₅, M₅)`, and complete the edge colouring of
   `G - (M₄ ∪ M₅)` using the `q = 4` forbidden-colour edge-colouring lemma (`lem2`) adapted from
   the cubic total-colouring proof.
-/

namespace OMA.BehzadDeltaFour

open SimpleGraph OMA.S_opg_behzads_conjecture

-- ============================================================================
-- Section 1: Cycle list colouring (`q = 4`), `leaf_or_cycle`, and `lem2`
-- ============================================================================

/-- A colour in `0..3` avoiding three given values. -/
private def pick4 (u v w : ℕ) : ℕ :=
  if 0 ≠ u ∧ 0 ≠ v ∧ 0 ≠ w then 0
  else if 1 ≠ u ∧ 1 ≠ v ∧ 1 ≠ w then 1
  else if 2 ≠ u ∧ 2 ≠ v ∧ 2 ≠ w then 2 else 3

private lemma pick4_spec (u v w : ℕ) :
    pick4 u v w < 4 ∧ pick4 u v w ≠ u ∧ pick4 u v w ≠ v ∧ pick4 u v w ≠ w := by
  unfold pick4
  split_ifs <;> omega

private lemma per_mul {α : Type*} {a : ℕ → α} {k : ℕ} (ha : ∀ i, a (i + k) = a i) (n i : ℕ) :
    a (i + k * n) = a i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, ha, ih]

private lemma per_mod {α : Type*} {a : ℕ → α} {k : ℕ} (ha : ∀ i, a (i + k) = a i) (i : ℕ) :
    a i = a (i % k) := by
  conv_lhs => rw [← Nat.mod_add_div i k]
  exact per_mul ha _ _

private lemma per_mod_add {k : ℕ} {a : ℕ → ℕ} (ha : ∀ i, a (i + k) = a i) (i j : ℕ) :
    a (i + j) = a (i % k + j) := by
  have h := Nat.mod_add_div i k
  rw [← per_mul ha (i / k) (i % k + j)]
  congr 1
  omega

private lemma succ_mod_cases {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (i % k = k - 1 ∧ (i + 1) % k = 0) ∨ (i % k < k - 1 ∧ (i + 1) % k = i % k + 1) := by
  have hlt := Nat.mod_lt i (by omega : 0 < k)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  rcases Nat.lt_or_ge (i % k + 1) k with h | h
  · right; exact ⟨by omega, Nat.mod_eq_of_lt h⟩
  · left; refine ⟨by omega, ?_⟩
    rw [show i % k + 1 = k by omega, Nat.mod_self]

private lemma mod_succ' {i k : ℕ} (hk : 2 ≤ k) :
    (i + 1) % k = if i % k + 1 < k then i % k + 1 else 0 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega)]
  have hr := Nat.mod_lt i (show 0 < k by omega)
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i % k + 1 = k by omega, Nat.mod_self]

private lemma mod_pred' {p k : ℕ} (hk : 2 ≤ k) (hp : p < k) :
    (p + k - 1) % k = if p = 0 then k - 1 else p - 1 := by
  split_ifs with h
  · subst h; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show p + k - 1 = (p - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyc_three (k : ℕ) (hk : 2 ≤ k) (P : ℕ → Prop) (c1 c2 c3 : ℕ)
    (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3) (p1 : P c1) (p2 : P c2) (p3 : P c3) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧ ∀ i, P (f i) ∧ f i ≠ f (i + 1) := by
  refine ⟨fun i => if i % k = k - 1 then c3 else if i % k % 2 = 0 then c1 else c2, ?_, ?_⟩
  · intro i; simp only [Nat.add_mod_right]
  · intro i
    refine ⟨by dsimp only; split_ifs <;> assumption, ?_⟩
    dsimp only
    rcases succ_mod_cases hk i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; split_ifs <;> omega
    · rw [h2]; split_ifs <;> omega

private lemma cyc_two (k : ℕ) (hk : k % 2 = 0) (P : ℕ → Prop) (c1 c2 : ℕ) (h12 : c1 ≠ c2)
    (p1 : P c1) (p2 : P c2) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧ ∀ i, P (f i) ∧ f i ≠ f (i + 1) := by
  refine ⟨fun i => if i % 2 = 0 then c1 else c2, ?_, ?_⟩
  · intro i; dsimp only
    rw [show (i + k) % 2 = i % 2 by omega]
  · intro i
    refine ⟨by dsimp only; split_ifs <;> assumption, ?_⟩
    dsimp only; split_ifs <;> omega

private def pathGreedy (a : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j + 1 => pick4 (a (j + 1)) (a (j + 2)) (pathGreedy a x j)

private lemma cyc_caseA0 (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i)
    (hx : a (k - 1) < 4 ∧ a (k - 1) ≠ a 0 ∧ a (k - 1) ≠ a 1) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  have hg : ∀ j, pathGreedy a (a (k - 1)) j < 4 ∧ pathGreedy a (a (k - 1)) j ≠ a j ∧
      pathGreedy a (a (k - 1)) j ≠ a (j + 1) := by
    intro j
    cases j with
    | zero => exact hx
    | succ j =>
      have := pick4_spec (a (j + 1)) (a (j + 2)) (pathGreedy a (a (k - 1)) j)
      exact ⟨this.1, this.2.1, this.2.2.1⟩
  refine ⟨fun i => pathGreedy a (a (k - 1)) (i % k), ?_, ?_⟩
  · intro i; simp only [Nat.add_mod_right]
  · intro i
    dsimp only
    have e0 : a i = a (i % k) := per_mod ha i
    have e1 := per_mod_add ha i 1
    obtain ⟨g1, g2, g3⟩ := hg (i % k)
    refine ⟨g1, by rw [e0]; exact g2, by rw [e1]; exact g3, ?_⟩
    rcases succ_mod_cases hk i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1]; rw [h1] at g2; exact g2
    · rw [h2]; exact (pick4_spec _ _ (pathGreedy a (a (k - 1)) (i % k))).2.2.2.symm

private lemma cyc_caseA (k : ℕ) (hk : 2 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i) (s : ℕ)
    (hx : a (s + k - 1) < 4 ∧ a (s + k - 1) ≠ a s ∧ a (s + k - 1) ≠ a (s + 1)) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  obtain ⟨f, hf1, hf2⟩ := cyc_caseA0 k hk (fun j => a (j + s))
    (fun i => by rw [show i + k + s = i + s + k by omega, ha])
    (by rw [show k - 1 + s = s + k - 1 by omega, Nat.zero_add,
      show 1 + s = s + 1 by omega]; exact hx)
  have hts : ∀ i, i + (k - s % k) + s = i + k * (s / k + 1) := by
    intro i
    have h := Nat.mod_add_div s k
    have := Nat.mod_lt s (by omega : 0 < k)
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨fun i => f (i + (k - s % k)), ?_, ?_⟩
  · intro i; dsimp only
    rw [show i + k + (k - s % k) = i + (k - s % k) + k by omega, hf1]
  · intro i; simp only
    obtain ⟨h1, h2, h3, h4⟩ := hf2 (i + (k - s % k))
    rw [hts, per_mul ha] at h2
    rw [show i + (k - s % k) + 1 + s = (i + 1) + k * (s / k + 1) by rw [← hts]; omega,
      per_mul ha] at h3
    rw [show i + 1 + (k - s % k) = i + (k - s % k) + 1 by omega]
    exact ⟨h1, h2, h3, h4⟩

private def cycValid (a : ℕ → ℕ) (i c : ℕ) : Prop := c < 4 ∧ c ≠ a i ∧ c ≠ a (i + 1)

private lemma cyc_caseB (k : ℕ) (hk : 3 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i)
    (hB : ∀ i, a i < 4 → a i ≠ a (i + 1) → a i = a (i + 2)) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  have step : ∀ m i c, cycValid a (i + m) c → cycValid a i c := by
    intro m
    induction m with
    | zero => intro i c h; exact h
    | succ m ih =>
      intro i c h
      have h' := ih (i + 1) c (by rw [show i + 1 + m = i + (m + 1) by omega]; exact h)
      have := hB i
      unfold cycValid at h' ⊢
      rw [show i + 1 + 1 = i + 2 by omega] at h'
      omega
  have up : ∀ c, cycValid a 0 c → ∀ i, cycValid a i c := by
    intro c h i
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i ≤ k * (i + 1) by nlinarith)
    apply step m i c
    rw [← hm]
    have e0 : a (k * (i + 1)) = a 0 := by simpa using per_mul ha (i + 1) 0
    have e1 : a (k * (i + 1) + 1) = a 1 := by rw [Nat.add_comm]; exact per_mul ha (i + 1) 1
    unfold cycValid at h ⊢
    rw [e0, e1]; exact h
  have fin : ∀ f : ℕ → ℕ, (∀ i, f (i + k) = f i) →
      (∀ i, (∀ j, cycValid a j (f i)) ∧ f i ≠ f (i + 1)) →
      ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
        ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
    intro f hf hf2
    refine ⟨f, hf, fun i => ?_⟩
    obtain ⟨hp, hne⟩ := hf2 i
    obtain ⟨x1, x2, x3⟩ := hp i
    exact ⟨x1, x2, x3, hne⟩
  obtain ⟨p1, p11, p12, _⟩ := pick4_spec (a 0) (a 1) (a 0)
  obtain ⟨p2, p21, p22, p23⟩ := pick4_spec (a 0) (a 1) (pick4 (a 0) (a 1) (a 0))
  have q1 : cycValid a 0 (pick4 (a 0) (a 1) (a 0)) := ⟨p1, p11, p12⟩
  have q2 : cycValid a 0 (pick4 (a 0) (a 1) (pick4 (a 0) (a 1) (a 0))) := ⟨p2, p21, p22⟩
  by_cases hpar : k % 2 = 0
  · obtain ⟨f, hf, hf2⟩ := cyc_two k hpar (fun c => ∀ j, cycValid a j c) _ _ (Ne.symm p23)
      (up _ q1) (up _ q2)
    exact fin f hf hf2
  by_cases h3 : ∃ c3, cycValid a 0 c3 ∧ c3 ≠ pick4 (a 0) (a 1) (a 0) ∧
      c3 ≠ pick4 (a 0) (a 1) (pick4 (a 0) (a 1) (a 0))
  · obtain ⟨c3, hc3, n1, n2⟩ := h3
    obtain ⟨f, hf, hf2⟩ := cyc_three k (by omega) (fun c => ∀ j, cycValid a j c) _ _ _
      (Ne.symm p23) (Ne.symm n1) (Ne.symm n2) (up _ q1) (up _ q2) (up _ hc3)
    exact fin f hf hf2
  exfalso
  have hno : ∀ c, cycValid a 0 c → c = pick4 (a 0) (a 1) (a 0) ∨
      c = pick4 (a 0) (a 1) (pick4 (a 0) (a 1) (a 0)) := fun c hc => by
    by_contra hh
    exact h3 ⟨c, hc, fun e => hh (Or.inl e), fun e => hh (Or.inr e)⟩
  have hne : a 0 < 4 ∧ a 1 < 4 ∧ a 0 ≠ a 1 := by
    have t0 := hno 0; have t1 := hno 1; have t2 := hno 2; have t3 := hno 3
    unfold cycValid at t0 t1 t2 t3
    simp only [imp_iff_not_or, not_and_or, not_not, Nat.zero_add] at t0 t1 t2 t3
    omega
  have hn : ∀ i, ¬ cycValid a i (a 0) ∧ ¬ cycValid a i (a 1) := fun i =>
    ⟨fun h => (step i 0 _ (by rwa [Nat.zero_add])).2.1 rfl,
     fun h => (step i 0 _ (by rwa [Nat.zero_add])).2.2 rfl⟩
  have h2 : ∀ i, a (i + 2) = a i := by
    intro i
    have u := hn i; have v := hn (i + 1)
    unfold cycValid at u v
    rw [show i + 1 + 1 = i + 2 by omega] at v
    omega
  have hev : ∀ j, a (2 * j) = a 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ, h2, ih]
  have e := ha 1
  rw [show 1 + k = 2 * ((k + 1) / 2) by omega, hev] at e
  exact hne.2.2 e

private theorem cyc_col4 (k : ℕ) (hk : 3 ≤ k) (a : ℕ → ℕ) (ha : ∀ i, a (i + k) = a i) :
    ∃ f : ℕ → ℕ, (∀ i, f (i + k) = f i) ∧
      ∀ i, f i < 4 ∧ f i ≠ a i ∧ f i ≠ a (i + 1) ∧ f i ≠ f (i + 1) := by
  by_cases hA : ∃ s, a (s + k - 1) < 4 ∧ a (s + k - 1) ≠ a s ∧ a (s + k - 1) ≠ a (s + 1)
  · obtain ⟨s, hs⟩ := hA
    exact cyc_caseA k (by omega) a ha s hs
  · apply cyc_caseB k hk a ha
    intro i u1 u2
    by_contra u4
    apply hA
    refine ⟨i + 1, ?_⟩
    rw [show i + 1 + k - 1 = i + k by omega, ha, show i + 1 + 1 = i + 2 by omega]
    exact ⟨u1, u2, u4⟩

private lemma lc_cycle {V : Type} (H : SimpleGraph V) (l : List V) (hnd : l.Nodup)
    (hc : l.IsChain H.Adj) (j : ℕ) (hj2 : 2 ≤ j) (hjl : j < l.length)
    (hadj : H.Adj l[j] l[0]) :
    ∃ (k : ℕ) (z : ℕ → V), 3 ≤ k ∧ (∀ i, z (i + k) = z i) ∧
      (∀ i j, i < k → j < k → z i = z j → i = j) ∧ ∀ i, H.Adj (z i) (z (i + 1)) := by
  have hl0 : 0 < l.length := by omega
  refine ⟨j + 1, fun i => l.getD (i % (j + 1)) l[0], by omega, ?_, ?_, ?_⟩
  · intro i; simp only [Nat.add_mod_right]
  · intro a b ha hb hab
    simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
    exact (hnd.getElem_inj_iff).1 hab
  · intro i
    have hr : i % (j + 1) < j + 1 := Nat.mod_lt _ (by omega)
    simp only
    rcases succ_mod_cases (k := j + 1) (by omega) i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      have hij : j + 1 - 1 = j := by omega
      rw [hij, List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ hl0]
      exact hadj
    · rw [h2, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact hc.getElem _ (by omega)

/-- Every finite simple graph with an edge has either a leaf or a simple cycle. -/
private theorem leaf_or_cycle {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) {u v : V}
    (huv : H.Adj u v) :
    (∃ l x : V, H.Adj l x ∧ ∀ y, H.Adj l y → y = x) ∨
    (∃ (k : ℕ) (z : ℕ → V), 3 ≤ k ∧ (∀ i, z (i + k) = z i) ∧
      (∀ i j, i < k → j < k → z i = z j → i = j) ∧ ∀ i, H.Adj (z i) (z (i + 1))) := by
  classical
  let P : ℕ → Prop := fun m => ∃ l : List V, l.Nodup ∧ l.IsChain H.Adj ∧ l.length = m
  let n := Fintype.card V
  have h2 : P 2 := ⟨[u, v], by simp [H.ne_of_adj huv], by simp [huv], rfl⟩
  have h2n : 2 ≤ n := by
    have := List.Nodup.length_le_card (show [u, v].Nodup by simp [H.ne_of_adj huv])
    simpa using this
  obtain ⟨l, hnd, hc, hlen⟩ := Nat.findGreatest_spec (P := P) h2n h2
  have hN : 2 ≤ Nat.findGreatest P n := Nat.le_findGreatest h2n h2
  match l, hnd, hc, hlen with
  | a :: b :: t, hnd, hc, hlen =>
    have hmem : ∀ y, H.Adj a y → y ∈ a :: b :: t := by
      intro y hy
      by_contra hy'
      have hnd' : (y :: a :: b :: t).Nodup := List.nodup_cons.2 ⟨hy', hnd⟩
      have hle := hnd'.length_le_card
      have hP : P (Nat.findGreatest P n + 1) :=
        ⟨y :: a :: b :: t, hnd', List.IsChain.cons_cons hy.symm hc, by simp [← hlen]⟩
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _)
        (by rw [← hlen]; simpa [n] using hle) hP
    by_cases hcyc : ∃ j, ∃ hj : j < (a :: b :: t).length, 2 ≤ j ∧
        H.Adj (a :: b :: t)[j] a
    · obtain ⟨j, hj, hj2, hadj⟩ := hcyc
      exact Or.inr (lc_cycle H _ hnd hc j hj2 hj hadj)
    · refine Or.inl ⟨a, b, List.rel_of_isChain_cons_cons hc, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem y hy)
      match j, hj with
      | 0, _ => exact absurd hy (by simp)
      | 1, _ => rfl
      | j + 2, hj => exact absurd ⟨j + 2, hj, by omega, hy.symm⟩ hcyc
  | [], _, _, hlen => simp at hlen; omega
  | [_], _, _, hlen => simp at hlen; omega

section EdgeCore

variable {V : Type} [Fintype V]

open Classical in
/-- Degree of a vertex with classical decidability. -/
private noncomputable def dg (H : SimpleGraph V) (z : V) : ℕ :=
  (Finset.univ.filter (H.Adj z)).card

open Classical in
/-- Number of ordered adjacent pairs (twice the number of edges). -/
private noncomputable def em (H : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).card

/-- Indicator that `b` is a forbidden colour in `{0, 1, 2, 3}`. -/
private def ind4 (b : ℕ) : ℕ := if b < 4 then 1 else 0

private lemma ind4_le (b : ℕ) : ind4 b ≤ 1 := by unfold ind4; split_ifs <;> omega

/-- Proper edge colouring of `H` with colours `< 4` avoiding `b x` at each endpoint `x`. -/
private def GoodE4 (H : SimpleGraph V) (b : V → ℕ) (φ : Sym2 V → ℕ) : Prop :=
  (∀ x y, H.Adj x y → φ s(x, y) < 4 ∧ φ s(x, y) ≠ b x) ∧
  (∀ x y w, H.Adj x y → H.Adj x w → y ≠ w → φ s(x, y) ≠ φ s(x, w))

private lemma exists_avoid4 (S : Finset ℕ) (h : (S.filter (· < 4)).card < 4) :
    ∃ c, c < 4 ∧ c ∉ S := by
  by_contra hc
  push Not at hc
  have : Finset.range 4 ⊆ S.filter (· < 4) := by
    intro c hc'
    rw [Finset.mem_range] at hc'
    exact Finset.mem_filter.mpr ⟨hc c hc', hc'⟩
  have := Finset.card_le_card this
  simp at this
  omega

private lemma card_pair_filter4 (a c : ℕ) :
    (({a, c} : Finset ℕ).filter (· < 4)).card ≤ ind4 a + ind4 c := by
  unfold ind4
  by_cases ha : a < 4 <;> by_cases hc : c < 4
  · rw [if_pos ha, if_pos hc]
    exact (Finset.card_filter_le _ _).trans (Finset.card_insert_le _ _)
  · rw [if_pos ha, if_neg hc]
    have : ({a, c} : Finset ℕ).filter (· < 4) ⊆ {a} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, h⟩
      · simp
      · exact absurd h hc
    exact (Finset.card_le_card this).trans (by simp)
  · rw [if_neg ha, if_pos hc]
    have : ({a, c} : Finset ℕ).filter (· < 4) ⊆ {c} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨rfl | rfl, h⟩
      · exact absurd h ha
      · simp
    exact (Finset.card_le_card this).trans (by simp)
  · rw [if_neg ha, if_neg hc]
    have : ({a, c} : Finset ℕ).filter (· < 4) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [this]; simp

private lemma card_single_filter4 (a : ℕ) : (({a} : Finset ℕ).filter (· < 4)).card ≤ ind4 a := by
  unfold ind4
  by_cases ha : a < 4
  · rw [if_pos ha]; exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [if_neg ha]
    have : ({a} : Finset ℕ).filter (· < 4) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact ha
    rw [this]; simp

private lemma dg_eq_card {H : SimpleGraph V} (z : V) [DecidablePred (H.Adj z)] :
    dg H z = (Finset.univ.filter (H.Adj z)).card := by
  unfold dg; congr 1; ext; simp

private lemma dg_mono {H H' : SimpleGraph V} (h : H' ≤ H) (z : V) : dg H' z ≤ dg H z := by
  classical
  unfold dg
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  convert h hy

private lemma em_lt {H H' : SimpleGraph V} (h : H' ≤ H) {x y : V} (hxy : H.Adj x y)
    (hn : ¬ H'.Adj x y) : em H' < em H := by
  classical
  unfold em
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(x, y), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hxy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hn
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    convert h hp

private lemma dg_pos {H : SimpleGraph V} {x y : V} (h : H.Adj x y) : 1 ≤ dg H x := by
  classical
  unfold dg
  apply Finset.card_pos.mpr
  exact ⟨y, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert h⟩

variable [DecidableEq V]

private lemma dg_erase_one {H H' : SimpleGraph V} (h : H' ≤ H) {z a : V} (ha : H.Adj z a)
    (hna : ¬ H'.Adj z a) : dg H' z + 1 ≤ dg H z := by
  classical
  unfold dg
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ (Finset.univ.filter (H.Adj z)).erase a := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    have hy' : H'.Adj z y := by convert hy
    refine ⟨fun e => hna (e ▸ hy'), ?_⟩
    convert h hy'
  have h1 := Finset.card_le_card hsub
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert ha
  rw [Finset.card_erase_of_mem hma] at h1
  have : 1 ≤ (Finset.univ.filter (H.Adj z)).card := Finset.card_pos.mpr ⟨a, hma⟩
  omega

private lemma dg_erase_two {H H' : SimpleGraph V} (h : H' ≤ H) {z a c : V} (ha : H.Adj z a)
    (hc : H.Adj z c) (hac : a ≠ c) (hna : ¬ H'.Adj z a) (hnc : ¬ H'.Adj z c) :
    dg H' z + 2 ≤ dg H z := by
  classical
  unfold dg
  have hsub : Finset.univ.filter (H'.Adj z) ⊆ ((Finset.univ.filter (H.Adj z)).erase a).erase c := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hy ⊢
    have hy' : H'.Adj z y := by convert hy
    refine ⟨fun e => hnc (e ▸ hy'), fun e => hna (e ▸ hy'), ?_⟩
    convert h hy'
  have h1 := Finset.card_le_card hsub
  have hmc : c ∈ (Finset.univ.filter (H.Adj z)).erase a := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun e => hac e.symm, by convert hc⟩
  have hma : a ∈ Finset.univ.filter (H.Adj z) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert ha
  rw [Finset.card_erase_of_mem hmc, Finset.card_erase_of_mem hma] at h1
  have : 2 ≤ (Finset.univ.filter (H.Adj z)).card := by
    have := Finset.card_le_card (show {a, c} ⊆ Finset.univ.filter (H.Adj z) by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hma
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; convert hc)
    rwa [Finset.card_pair hac] at this
  omega

omit [Fintype V] [DecidableEq V] in
/-- Basic incidence facts for a simple cycle `z : ℕ → V` of length `k ≥ 3`. -/
private lemma cycle_nb {k : ℕ} {z : ℕ → V} (hk : 3 ≤ k)
    (hper : ∀ i, z (i + k) = z i) (hinj : ∀ i j, i < k → j < k → z i = z j → i = j)
    {p : ℕ} (hp : p < k) {y : V} (hy : ∃ i, s(z p, y) = s(z i, z (i + 1))) :
    y = z (p + 1) ∨ y = z (p + k - 1) := by
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  have zeq : ∀ a c, z a = z c → a % k = c % k := by
    intro a c h
    rw [zm a, zm c] at h
    exact hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h
  have zs : ∀ i, z (i + 1) = z (i % k + 1) := by
    intro i
    rw [zm (i + 1), zm (i % k + 1)]
    congr 1
    rw [Nat.add_mod i 1 k, Nat.add_mod (i % k) 1 k, Nat.mod_mod]
  obtain ⟨i, hi⟩ := hy
  rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have := zeq _ _ h1
    rw [Nat.mod_eq_of_lt hp] at this
    rw [h2, zs i, ← this]
  · right
    have := zeq _ _ h1
    rw [Nat.mod_eq_of_lt hp, mod_succ' (by omega)] at this
    have key : i % k = (p + k - 1) % k := by
      rw [mod_pred' (by omega) hp]
      have hr := Nat.mod_lt i hk0
      split_ifs at this ⊢ <;> omega
    rw [h2, zm i, zm (p + k - 1), key]

/-- Exact degree change when deleting the edges of a simple cycle from `H`. -/
private lemma dg_delete_cycle {H : SimpleGraph V} {k : ℕ} {z : ℕ → V} (hk : 3 ≤ k)
    (hper : ∀ i, z (i + k) = z i) (hinj : ∀ i j, i < k → j < k → z i = z j → i = j)
    (hadj : ∀ i, H.Adj (z i) (z (i + 1))) (w : V) :
    (∃ p, p < k ∧ w = z p) ∧ dg (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) w + 2 = dg H w ∨
    (¬ ∃ p, p < k ∧ w = z p) ∧ dg (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) w = dg H w := by
  classical
  set CE : Set (Sym2 V) := {e | ∃ i, e = s(z i, z (i + 1))} with hCE
  set H' := H.deleteEdges CE with hH'
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  have zeq : ∀ a c, z a = z c → a % k = c % k := by
    intro a c h; rw [zm a, zm c] at h
    exact hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h
  by_cases hw : ∃ p, p < k ∧ w = z p
  · left
    refine ⟨hw, ?_⟩
    obtain ⟨p, hp, rfl⟩ := hw
    have zk : z (p + k - 1 + 1) = z p := by rw [show p + k - 1 + 1 = p + k by omega, hper]
    have nne : z (p + 1) ≠ z (p + k - 1) := by
      intro h
      have := zeq _ _ h
      rw [mod_pred' (by omega) hp, mod_succ' (by omega), Nat.mod_eq_of_lt hp] at this
      split_ifs at this <;> omega
    have h1 : H.Adj (z p) (z (p + 1)) := hadj p
    have h2 : H.Adj (z p) (z (p + k - 1)) := by
      have := hadj (p + k - 1); rw [zk] at this; exact this.symm
    have hset : Finset.univ.filter (H'.Adj (z p)) =
        ((Finset.univ.filter (H.Adj (z p))).erase (z (p + 1))).erase (z (p + k - 1)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hH',
        deleteEdges_adj, hCE, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hnot⟩
        refine ⟨?_, ?_, hy⟩
        · rintro rfl; exact hnot ⟨p + k - 1, by rw [zk, Sym2.eq_swap]⟩
        · rintro rfl; exact hnot ⟨p, rfl⟩
      · rintro ⟨hn2, hn1, hy⟩
        refine ⟨hy, fun ⟨i, hi⟩ => ?_⟩
        rcases cycle_nb hk hper hinj hp ⟨i, hi⟩ with rfl | rfl
        · exact hn1 rfl
        · exact hn2 rfl
    have hm1 : z (p + 1) ∈ Finset.univ.filter (H.Adj (z p)) := by simp [h1]
    have hm2 : z (p + k - 1) ∈ (Finset.univ.filter (H.Adj (z p))).erase (z (p + 1)) := by
      simp [nne.symm, h2]
    have hcard2 : 2 ≤ (Finset.univ.filter (H.Adj (z p))).card := by
      have hsub : {z (p + 1), z (p + k - 1)} ⊆ Finset.univ.filter (H.Adj (z p)) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [h1, h2]
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair nne] at this
    rw [dg_eq_card, dg_eq_card, hset, Finset.card_erase_of_mem hm2,
      Finset.card_erase_of_mem hm1]
    omega
  · right
    refine ⟨hw, ?_⟩
    have hset : Finset.univ.filter (H'.Adj w) = Finset.univ.filter (H.Adj w) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hH', deleteEdges_adj, hCE,
        Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ ⟨i, hi⟩
      apply hw
      rcases Sym2.eq_iff.mp hi with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨i % k, Nat.mod_lt _ hk0, h1.trans (zm i)⟩
      · exact ⟨(i + 1) % k, Nat.mod_lt _ hk0, h1.trans (zm (i + 1))⟩
    rw [dg_eq_card, dg_eq_card, hset]

private lemma leaf_step {H : SimpleGraph V} {b : V → ℕ}
    (hb : ∀ z, dg H z + ind4 (b z) ≤ 3) {l x : V} (hlx : H.Adj l x)
    (hl : ∀ y, H.Adj l y → y = x) {φ' : Sym2 V → ℕ}
    (hφ' : GoodE4 (H.deleteEdges {s(l, x)}) b φ') : ∃ φ, GoodE4 H b φ := by
  classical
  set H' := H.deleteEdges {s(l, x)} with hH'
  have adj' : ∀ a c, H'.Adj a c ↔ H.Adj a c ∧ s(a, c) ≠ s(l, x) := by
    intro a c; simp [hH', deleteEdges_adj]
  set N := Finset.univ.filter (fun y => H.Adj x y ∧ y ≠ l) with hN
  set S := N.image (fun y => φ' s(x, y)) ∪ {b l, b x} with hS
  have hNc : N.card + 1 ≤ dg H x := by
    have hsub : N ⊆ (Finset.univ.filter (H.Adj x)).erase l := by
      intro y hy
      simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hy.2, hy.1⟩
    have hm : l ∈ Finset.univ.filter (H.Adj x) := by simp [hlx.symm]
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hm] at this
    have h1 : 1 ≤ (Finset.univ.filter (H.Adj x)).card := Finset.card_pos.mpr ⟨l, hm⟩
    have hd := dg_eq_card (H := H) x
    omega
  have hSc : (S.filter (· < 4)).card < 4 := by
    rw [hS, Finset.filter_union]
    have e1 := Finset.card_union_le ((N.image (fun y => φ' s(x, y))).filter (· < 4))
      (({b l, b x} : Finset ℕ).filter (· < 4))
    have e2 := (Finset.card_filter_le (N.image (fun y => φ' s(x, y))) (· < 4)).trans
      (Finset.card_image_le (s := N) (f := fun y => φ' s(x, y)))
    have e3 := card_pair_filter4 (b l) (b x)
    have h1 := hb l; have h2 := hb x; have hl1 := dg_pos hlx; have := ind4_le (b l)
    omega
  obtain ⟨c, hcq, hcS⟩ := exists_avoid4 S hSc
  have cne : ∀ y, H.Adj x y → y ≠ l → c ≠ φ' s(x, y) := by
    intro y hy hyl h
    exact hcS (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, by simp [hN, hy, hyl], h.symm⟩))
  have cbl : c ≠ b l := fun h => hcS (Finset.mem_union_right _ (by simp [h]))
  have cbx : c ≠ b x := fun h => hcS (Finset.mem_union_right _ (by simp [h]))
  refine ⟨fun e => if e = s(l, x) then c else φ' e, ?_, ?_⟩
  · intro a d had
    by_cases he : s(a, d) = s(l, x)
    · simp only [he, if_true]
      refine ⟨hcq, ?_⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cbl
      · exact cbx
    · simp only [he, if_false]
      exact hφ'.1 a d ((adj' a d).mpr ⟨had, he⟩)
  · intro a d w had haw hdw
    by_cases h1 : s(a, d) = s(l, x) <;> by_cases h2 : s(a, w) = s(l, x)
    · exact absurd (h1.trans h2.symm) (fun h => hdw (Sym2.congr_right.mp h))
    · simp only [h1, h2, if_true, if_false]
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hl w haw) (fun h => hdw h.symm)
      · exact cne w haw (fun h => hdw h.symm)
    · simp only [h1, h2, if_true, if_false]
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (hl d had) hdw
      · exact (cne d had hdw).symm
    · simp only [h1, h2, if_false]
      exact hφ'.2 a d w ((adj' a d).mpr ⟨had, h1⟩) ((adj' a w).mpr ⟨haw, h2⟩) hdw

private lemma cycle_step {H : SimpleGraph V} {b : V → ℕ}
    (hb : ∀ z, dg H z + ind4 (b z) ≤ 3) {k : ℕ} {z : ℕ → V} (hk : 3 ≤ k)
    (hper : ∀ i, z (i + k) = z i) (hinj : ∀ i j, i < k → j < k → z i = z j → i = j)
    (hadj : ∀ i, H.Adj (z i) (z (i + 1))) {φ' : Sym2 V → ℕ}
    (hφ' : GoodE4 (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) b φ') :
    ∃ φ, GoodE4 H b φ := by
  classical
  set CE : Set (Sym2 V) := {e | ∃ i, e = s(z i, z (i + 1))} with hCE
  set H' := H.deleteEdges CE with hH'
  have adj' : ∀ a c, H'.Adj a c ↔ H.Adj a c ∧ s(a, c) ∉ CE := by
    intro a c; simp only [hH', deleteEdges_adj]
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  have zeq : ∀ a c, z a = z c → a % k = c % k := by
    intro a c h; rw [zm a, zm c] at h
    exact hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h
  have zs : ∀ i, z (i + 1) = z (i % k + 1) := by
    intro i
    rw [zm (i + 1), zm (i % k + 1)]
    congr 1
    rw [Nat.add_mod i 1 k, Nat.add_mod (i % k) 1 k, Nat.mod_mod]
  have zk : ∀ p, z (p + k - 1 + 1) = z p := by
    intro p; rw [show p + k - 1 + 1 = p + k by omega, hper]
  set A : V → Finset ℕ := fun w =>
    ((Finset.univ.filter (H'.Adj w)).image (fun y => φ' s(w, y)) ∪ {b w}).filter (· < 4) with hA
  have hAc : ∀ i, (A (z i)).card ≤ 1 := by
    intro i
    rw [zm i]
    set p := i % k
    have hp : p < k := Nat.mod_lt _ hk0
    have hd : dg H' (z p) + 2 = dg H (z p) := by
      rcases dg_delete_cycle hk hper hinj hadj (z p) with ⟨-, heq⟩ | ⟨hno, -⟩
      · exact heq
      · exact absurd ⟨p, hp, rfl⟩ hno
    have e1 : (A (z p)).card ≤ dg H' (z p) + ind4 (b (z p)) := by
      simp only [hA, Finset.filter_union]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (card_single_filter4 _))
      refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
      unfold dg; apply le_of_eq; congr 1; ext; simp
    have := hb (z p)
    omega
  set aa : ℕ → ℕ := fun i => if h : (A (z i)).Nonempty then (A (z i)).min' h else 4 with haa
  have aa_per : ∀ i, aa (i + k) = aa i := by intro i; simp only [haa, hper]
  have aa_eq : ∀ i, ∀ c ∈ A (z i), c = aa i := by
    intro i c hc
    have hne : (A (z i)).Nonempty := ⟨c, hc⟩
    simp only [haa, dif_pos hne]
    exact Finset.card_le_one.mp (hAc i) _ hc _ (Finset.min'_mem _ _)
  obtain ⟨f, fper, hf⟩ := cyc_col4 k hk aa aa_per
  have fm : ∀ i, f i = f (i % k) := per_mod fper
  let φ : Sym2 V → ℕ := fun e =>
    if h : ∃ i, i < k ∧ e = s(z i, z (i + 1)) then f (Nat.find h) else φ' e
  have φc : ∀ i, φ s(z i, z (i + 1)) = f i := by
    intro i
    have h : ∃ j, j < k ∧ s(z i, z (i + 1)) = s(z j, z (j + 1)) :=
      ⟨i % k, Nat.mod_lt _ hk0, by rw [zm i, zs i, ← zm i]⟩
    simp only [φ, dif_pos h]
    obtain ⟨hj, he⟩ := Nat.find_spec h
    set j := Nat.find h
    rw [fm i]; congr 1
    rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have := zeq _ _ h1; rw [Nat.mod_eq_of_lt hj] at this; exact this.symm
    · exfalso
      have e1 := zeq _ _ h1; have e2 := zeq _ _ h2
      rw [mod_succ' (i := j) (by omega), Nat.mod_eq_of_lt hj] at e1
      rw [mod_succ' (i := i) (by omega), Nat.mod_eq_of_lt hj] at e2
      have hr := Nat.mod_lt i hk0
      split_ifs at e1 e2 <;> omega
  have φo : ∀ e, e ∉ CE → φ e = φ' e := by
    intro e he
    have h : ¬ ∃ i, i < k ∧ e = s(z i, z (i + 1)) := fun ⟨i, _, hi⟩ => he ⟨i, hi⟩
    simp only [φ, dif_neg h]
  have onc : ∀ x y, s(x, y) ∈ CE → ∃ p, p < k ∧ x = z p := by
    intro x y ⟨i, hi⟩
    rcases Sym2.eq_iff.mp hi with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨i % k, Nat.mod_lt _ hk0, h1.trans (zm i)⟩
    · exact ⟨(i + 1) % k, Nat.mod_lt _ hk0, h1.trans (zm (i + 1))⟩
  have cyc_val : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE →
      (y = z (p + 1) ∧ φ s(z p, y) = f p) ∨ (y = z (p + k - 1) ∧ φ s(z p, y) = f (p + k - 1)) := by
    intro p hp y hy
    rcases cycle_nb hk hper hinj hp hy with rfl | rfl
    · exact Or.inl ⟨rfl, φc p⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rw [Sym2.eq_swap, ← zk p, φc]
  have memA : ∀ w y, H'.Adj w y → φ' s(w, y) ∈ A w := by
    intro w y hy
    simp only [hA, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨Or.inl ⟨y, hy, rfl⟩, (hφ'.1 w y hy).1⟩
  have memB : ∀ w, b w < 4 → b w ∈ A w := by intro w hw; simp [hA, hw]
  have cav : ∀ p, p < k → ∀ y, s(z p, y) ∈ CE → ∀ c ∈ A (z p), φ s(z p, y) ≠ c := by
    intro p hp y hy c hc
    rcases cyc_val p hp y hy with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, aa_eq p c hc]; exact (hf p).2.1
    · rw [h]
      have : c = aa (p + k - 1 + 1) := by rw [aa_eq _ c (by rw [zk]; exact hc)]
      rw [this]; exact (hf _).2.2.1
  refine ⟨φ, ?_, ?_⟩
  · intro x y hxy
    by_cases he : s(x, y) ∈ CE
    · obtain ⟨p, hp, rfl⟩ := onc x y he
      refine ⟨?_, ?_⟩
      · rcases cyc_val p hp y he with ⟨-, h⟩ | ⟨-, h⟩
        · rw [h]; exact (hf p).1
        · rw [h]; exact (hf (p + k - 1)).1
      · by_cases hbq : b (z p) < 4
        · exact cav p hp y he _ (memB _ hbq)
        · intro h
          rcases cyc_val p hp y he with ⟨-, h'⟩ | ⟨-, h'⟩
          · have := (hf p).1; omega
          · have := (hf (p + k - 1)).1; omega
    · rw [φo _ he]; exact hφ'.1 x y ((adj' x y).mpr ⟨hxy, he⟩)
  · intro x y w hxy hxw hyw
    by_cases h1 : s(x, y) ∈ CE <;> by_cases h2 : s(x, w) ∈ CE
    · obtain ⟨p, hp, rfl⟩ := onc x y h1
      rcases cyc_val p hp y h1 with ⟨ry, cy⟩ | ⟨ry, cy⟩ <;>
        rcases cyc_val p hp w h2 with ⟨rw', cw⟩ | ⟨rw', cw⟩
      · exact absurd (ry.trans rw'.symm) hyw
      · rw [cy, cw]
        have := (hf (p + k - 1)).2.2.2
        rw [show p + k - 1 + 1 = p + k by omega, fm (p + k), Nat.add_mod_right, ← fm p] at this
        exact fun h => this h.symm
      · rw [cy, cw]
        have := (hf (p + k - 1)).2.2.2
        rw [show p + k - 1 + 1 = p + k by omega, fm (p + k), Nat.add_mod_right, ← fm p] at this
        exact this
      · exact absurd (ry.trans rw'.symm) hyw
    · obtain ⟨p, hp, rfl⟩ := onc x y h1
      rw [φo _ h2]
      exact cav p hp y h1 _ (memA _ _ ((adj' _ _).mpr ⟨hxw, h2⟩))
    · obtain ⟨p, hp, rfl⟩ := onc x w h2
      rw [φo _ h1]
      exact fun h => cav p hp w h2 _ (memA _ _ ((adj' _ _).mpr ⟨hxy, h1⟩)) h.symm
    · rw [φo _ h1, φo _ h2]
      exact hφ'.2 x y w ((adj' x y).mpr ⟨hxy, h1⟩) ((adj' x w).mpr ⟨hxw, h2⟩) hyw

/-- Edge-colouring lemma (`q = 4`): if `dg H z + [b z < 4] ≤ 3` everywhere, then `H` admits a
proper `4`-edge-colouring avoiding `b x` at every endpoint `x`. -/
private theorem lem2_four :
    ∀ (m : ℕ) (H : SimpleGraph V), em H = m → ∀ b : V → ℕ,
      (∀ z, dg H z + ind4 (b z) ≤ 3) → ∃ φ, GoodE4 H b φ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro H hm b hb
  by_cases hE : ∃ u v, H.Adj u v
  swap
  · push Not at hE
    exact ⟨fun _ => 0, fun x y h => absurd h (hE x y), fun x y _ h => absurd h (hE x y)⟩
  obtain ⟨u, v, huv⟩ := hE
  rcases leaf_or_cycle H huv with ⟨l, x, hlx, hl⟩ | ⟨k, z, hk, hper, hinj, hadj⟩
  · have hlt : em (H.deleteEdges {s(l, x)}) < m := by
      rw [← hm]
      exact em_lt (deleteEdges_le _) hlx (by simp [deleteEdges_adj])
    obtain ⟨φ', hφ'⟩ := ih _ hlt _ rfl b (fun z =>
      (Nat.add_le_add_right (dg_mono (deleteEdges_le _) z) _).trans (hb z))
    exact leaf_step hb hlx hl hφ'
  · have hlt : em (H.deleteEdges {e | ∃ i, e = s(z i, z (i + 1))}) < m := by
      rw [← hm]
      exact em_lt (deleteEdges_le _) (hadj 0)
        (by simp only [deleteEdges_adj]; exact fun h => h.2 ⟨0, rfl⟩)
    obtain ⟨φ', hφ'⟩ := ih _ hlt _ rfl b (fun z =>
      (Nat.add_le_add_right (dg_mono (deleteEdges_le _) z) _).trans (hb z))
    exact cycle_step hb hk hper hinj hadj hφ'

end EdgeCore

-- ============================================================================
-- Section 2: 2-factor existence in 4-regular simple graphs
-- ============================================================================

section TwoFactor

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An even-degree graph with an edge contains a simple cycle (since it has no leaves). -/
private lemma even_deg_cycle {H : SimpleGraph V} (heven : ∀ v, dg H v % 2 = 0)
    {u v : V} (huv : H.Adj u v) :
    ∃ (k : ℕ) (z : ℕ → V), 3 ≤ k ∧ (∀ i, z (i + k) = z i) ∧
      (∀ i j, i < k → j < k → z i = z j → i = j) ∧ ∀ i, H.Adj (z i) (z (i + 1)) := by
  classical
  rcases leaf_or_cycle H huv with ⟨l, x, hlx, hl⟩ | hcyc
  · exfalso
    have hset : Finset.univ.filter (H.Adj l) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hl y, fun h => h ▸ hlx⟩
    have hdg : dg H l = 1 := by
      rw [dg_eq_card, hset, Finset.card_singleton]
    have := heven l
    omega
  · exact hcyc

open Classical in
/-- Every finite simple graph with all degrees even admits a balanced orientation. -/
private lemma even_balanced_orient :
    ∀ (m : ℕ) (H : SimpleGraph V), em H = m → (∀ v, dg H v % 2 = 0) →
      ∃ D : V → V → Prop,
        (∀ u v, D u v → H.Adj u v) ∧
        (∀ u v, D u v → ¬ D v u) ∧
        (∀ u v, H.Adj u v → D u v ∨ D v u) ∧
        (∀ v, (Finset.univ.filter (fun u => D v u)).card =
              (Finset.univ.filter (fun u => D u v)).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro H hm heven
  by_cases hE : ∃ u v, H.Adj u v
  swap
  · push Not at hE
    exact ⟨fun _ _ => False, fun _ _ h => h.elim, fun _ _ h => h.elim,
      fun u v h => absurd h (hE u v), fun _ => by simp⟩
  obtain ⟨u, v, huv⟩ := hE
  obtain ⟨k, z, hk, hper, hinj, hadj⟩ := even_deg_cycle heven huv
  set CE : Set (Sym2 V) := {e | ∃ i, e = s(z i, z (i + 1))} with hCE
  set H' := H.deleteEdges CE with hH'
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  have zeq : ∀ a c, z a = z c → a % k = c % k := by
    intro a c h; rw [zm a, zm c] at h
    exact hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h
  have hlt : em H' < m := by
    rw [← hm]
    exact em_lt (deleteEdges_le _) (hadj 0)
      (by simp only [hH', deleteEdges_adj, hCE, Set.mem_ofPred_eq]; exact fun h => h.2 ⟨0, rfl⟩)
  have heven' : ∀ w, dg H' w % 2 = 0 := by
    intro w
    have h1 := heven w
    have h2 := dg_delete_cycle hk hper hinj hadj w
    rw [← hCE, ← hH'] at h2
    rcases h2 with ⟨-, heq⟩ | ⟨-, heq⟩ <;> omega
  obtain ⟨D', hD'adj, hD'anti, hD'cov, hD'bal⟩ := ih _ hlt H' rfl heven'
  let Cdir : V → V → Prop := fun a b => ∃ i, i < k ∧ a = z i ∧ b = z (i + 1)
  let D : V → V → Prop := fun a b => D' a b ∨ Cdir a b
  have hD'_not_CE : ∀ a b, D' a b → s(a, b) ∉ CE := fun a b h =>
    (deleteEdges_adj.mp (hD'adj a b h)).2
  have hCdir_CE : ∀ a b, Cdir a b → s(a, b) ∈ CE := by
    rintro a b ⟨i, _, rfl, rfl⟩; exact ⟨i, rfl⟩
  have hCdir_anti : ∀ a b, Cdir a b → ¬ Cdir b a := by
    rintro a b ⟨i, hi, rfl, rfl⟩ ⟨j, hj, h1, h2⟩
    have e1 := zeq _ _ h1; have e2 := zeq _ _ h2
    rw [mod_succ' (i := i) (by omega), Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e1
    rw [mod_succ' (i := j) (by omega), Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e2
    split_ifs at e1 e2 <;> omega
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · rintro a b (h | ⟨i, _, rfl, rfl⟩)
    · exact deleteEdges_le _ (hD'adj a b h)
    · exact hadj i
  · rintro a b (h1 | h1) (h2 | h2)
    · exact hD'anti a b h1 h2
    · exact hD'_not_CE a b h1 (by rw [Sym2.eq_swap]; exact hCdir_CE b a h2)
    · exact hD'_not_CE b a h2 (by rw [Sym2.eq_swap]; exact hCdir_CE a b h1)
    · exact hCdir_anti a b h1 h2
  · intro a b hab
    by_cases hmem : s(a, b) ∈ CE
    · obtain ⟨i, hi⟩ := hmem
      have hi' : s(a, b) = s(z (i % k), z (i % k + 1)) := by
        rw [hi, ← zm i]
        congr 1
        rw [zm (i + 1), zm (i % k + 1)]
        congr 1
        rw [Nat.add_mod i 1 k, Nat.add_mod (i % k) 1 k, Nat.mod_mod]
      rcases Sym2.eq_iff.mp hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨i % k, Nat.mod_lt _ hk0, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨i % k, Nat.mod_lt _ hk0, rfl, rfl⟩)
    · have hab' : H'.Adj a b := by simp [hH', deleteEdges_adj, hab, hmem]
      rcases hD'cov a b hab' with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  · intro w
    have hdisj_out : Disjoint (Finset.univ.filter (fun u => D' w u))
        (Finset.univ.filter (fun u => Cdir w u)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      exact hD'_not_CE w u hu1 (hCdir_CE w u hu2)
    have hdisj_in : Disjoint (Finset.univ.filter (fun u => D' u w))
        (Finset.univ.filter (fun u => Cdir u w)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      exact hD'_not_CE u w hu1 (hCdir_CE u w hu2)
    have hout_card : (Finset.univ.filter (fun u => D w u)).card =
        (Finset.univ.filter (fun u => D' w u)).card +
        (Finset.univ.filter (fun u => Cdir w u)).card := by
      rw [← Finset.card_union_of_disjoint hdisj_out]
      congr 1; ext u; simp [D]
    have hin_card : (Finset.univ.filter (fun u => D u w)).card =
        (Finset.univ.filter (fun u => D' u w)).card +
        (Finset.univ.filter (fun u => Cdir u w)).card := by
      rw [← Finset.card_union_of_disjoint hdisj_in]
      congr 1; ext u; simp [D]
    have hgoal : (Finset.univ.filter (fun u => D w u)).card =
        (Finset.univ.filter (fun u => D u w)).card := by
      rw [hout_card, hin_card, hD'bal w]
      congr 1
      by_cases hw : ∃ p, p < k ∧ w = z p
      · obtain ⟨p, hp, rfl⟩ := hw
        have h1 : Finset.univ.filter (fun u => Cdir (z p) u) = {z (p + 1)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Cdir]
          constructor
          · rintro ⟨i, hi, hzi, rfl⟩
            have : p = i := hinj p i hp hi hzi
            rw [this]
          · rintro rfl; exact ⟨p, hp, rfl, rfl⟩
        have h2 : Finset.univ.filter (fun u => Cdir u (z p)) = {z ((p + k - 1) % k)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Cdir]
          constructor
          · rintro ⟨i, hi, rfl, hzp⟩
            have e := zeq _ _ hzp
            rw [Nat.mod_eq_of_lt hp, mod_succ' (by omega), Nat.mod_eq_of_lt hi] at e
            have key : i = (p + k - 1) % k := by
              rw [mod_pred' (by omega) hp]
              split_ifs at e ⊢ <;> omega
            rw [key]
          · rintro rfl
            refine ⟨(p + k - 1) % k, Nat.mod_lt _ hk0, rfl, ?_⟩
            rw [zm ((p + k - 1) % k + 1), zm p]
            congr 1
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show p + k - 1 + 1 = p + k by omega, Nat.add_mod_right]
        rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
      · have h1 : Finset.univ.filter (fun u => Cdir w u) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Cdir]
          rintro ⟨i, hi, rfl, -⟩; exact hw ⟨i, hi, rfl⟩
        have h2 : Finset.univ.filter (fun u => Cdir u w) = ∅ := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Cdir]
          rintro ⟨i, _, -, rfl⟩; exact hw ⟨(i + 1) % k, Nat.mod_lt _ hk0, zm (i + 1)⟩
        rw [h1, h2]
    convert hgoal using 2 <;> congr 1

/-- Every bipartite graph on `V ⊕ V` with degrees in `{0, 2}` has a subgraph halving every degree. -/
private lemma bip_half_factor :
    ∀ (m : ℕ) (B : SimpleGraph (V ⊕ V)), em B = m →
      (∀ u v, ¬ B.Adj (Sum.inl u) (Sum.inl v)) →
      (∀ u v, ¬ B.Adj (Sum.inr u) (Sum.inr v)) →
      (∀ x, dg B x = 0 ∨ dg B x = 2) →
      ∃ B₀ : SimpleGraph (V ⊕ V), B₀ ≤ B ∧ ∀ x, 2 * dg B₀ x = dg B x := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro B hm hll hrr hdeg
  by_cases hE : ∃ x y, B.Adj x y
  swap
  · push Not at hE
    refine ⟨⊥, bot_le, fun x => ?_⟩
    have h0 : dg B x = 0 := by
      unfold dg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _; exact hE x y
    have hbot : dg (⊥ : SimpleGraph (V ⊕ V)) x = 0 := by
      unfold dg; simp
    omega
  obtain ⟨x₀, y₀, hxy⟩ := hE
  have heven : ∀ x, dg B x % 2 = 0 := by
    intro x; rcases hdeg x with h | h <;> omega
  obtain ⟨k, z, hk, hper, hinj, hadj⟩ := even_deg_cycle heven hxy
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  have zeq : ∀ a c, z a = z c → a % k = c % k := by
    intro a c h; rw [zm a, zm c] at h
    exact hinj _ _ (Nat.mod_lt _ hk0) (Nat.mod_lt _ hk0) h
  -- Bipartiteness forces `k` to be even.
  let isL : V ⊕ V → Bool := fun x => match x with | Sum.inl _ => true | Sum.inr _ => false
  have hflip : ∀ i, isL (z (i + 1)) = !(isL (z i)) := by
    intro i
    have h := hadj i
    cases h1 : z i <;> cases h2 : z (i + 1)
    · rw [h1, h2] at h; exact absurd h (hll _ _)
    · simp [isL]
    · simp [isL]
    · rw [h1, h2] at h; exact absurd h (hrr _ _)
  have halt : ∀ j, isL (z j) = if j % 2 = 0 then isL (z 0) else !(isL (z 0)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [hflip j, ihj]
      by_cases h : j % 2 = 0
      · have h' : (j + 1) % 2 ≠ 0 := by omega
        simp [h, h']
      · have h' : (j + 1) % 2 = 0 := by omega
        simp [h, h']
  have hkeven : k % 2 = 0 := by
    have hzk : isL (z k) = isL (z 0) := by rw [show k = 0 + k by omega, hper]
    rw [halt k] at hzk
    by_contra hodd
    rw [if_neg hodd] at hzk
    cases h0 : isL (z 0) <;> simp [h0] at hzk
  set CE : Set (Sym2 (V ⊕ V)) := {e | ∃ i, e = s(z i, z (i + 1))} with hCE
  set B' := B.deleteEdges CE with hB'
  have hlt : em B' < m := by
    rw [← hm]
    exact em_lt (deleteEdges_le _) (hadj 0)
      (by simp only [hB', deleteEdges_adj, hCE, Set.mem_ofPred_eq]; exact fun h => h.2 ⟨0, rfl⟩)
  have hdeg' : ∀ x, dg B' x = 0 ∨ dg B' x = 2 := by
    intro x
    have h2 := dg_delete_cycle hk hper hinj hadj x
    rw [← hCE, ← hB'] at h2
    rcases h2 with ⟨-, heq⟩ | ⟨-, heq⟩ <;> (rcases hdeg x with h | h <;> omega)
  have hon0 : ∀ p, p < k → dg B' (z p) = 0 := by
    intro p hp
    have h2 := dg_delete_cycle hk hper hinj hadj (z p)
    rw [← hCE, ← hB'] at h2
    rcases h2 with ⟨-, heq⟩ | ⟨hno, -⟩
    · rcases hdeg (z p) with h | h <;> omega
    · exact absurd ⟨p, hp, rfl⟩ hno
  obtain ⟨B₀', hB₀'le, hB₀'deg⟩ := ih _ hlt B' rfl
    (fun u v h => hll u v (deleteEdges_le _ h))
    (fun u v h => hrr u v (deleteEdges_le _ h)) hdeg'
  let Eev : Sym2 (V ⊕ V) → Prop := fun e => ∃ i, i < k ∧ i % 2 = 0 ∧ e = s(z i, z (i + 1))
  let B₀ : SimpleGraph (V ⊕ V) := {
    Adj := fun a b => B₀'.Adj a b ∨ Eev s(a, b)
    symm := ⟨by
      rintro a b (h | ⟨i, hi, hev, he⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨i, hi, hev, by rw [Sym2.eq_swap]; exact he⟩⟩
    loopless := ⟨by
      rintro a (h | ⟨i, _, _, he⟩)
      · exact B₀'.loopless.irrefl a h
      · rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact B.ne_of_adj (hadj i) (h1.symm.trans h2)
        · exact B.ne_of_adj (hadj i) (h2.symm.trans h1)⟩
  }
  refine ⟨B₀, ?_, ?_⟩
  · rintro a b (h | ⟨i, _, _, he⟩)
    · exact deleteEdges_le _ (hB₀'le h)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj i
      · exact (hadj i).symm
  · intro x
    by_cases hx : ∃ p, p < k ∧ x = z p
    · obtain ⟨p, hp, rfl⟩ := hx
      have hBdeg2 : dg B (z p) = 2 := by
        have hpos := dg_pos (hadj p)
        rcases hdeg (z p) with h | h <;> omega
      have hnoB₀' : ∀ y, ¬ B₀'.Adj (z p) y := by
        intro y hy
        have hpos := dg_pos hy
        have := hB₀'deg (z p)
        have := hon0 p hp
        omega
      have hB₀1 : dg B₀ (z p) = 1 := by
        by_cases hpev : p % 2 = 0
        · have hset : Finset.univ.filter (B₀.Adj (z p)) = {z (p + 1)} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, B₀,
              Eev, hnoB₀', false_or]
            constructor
            · rintro ⟨i, hi, hiev, he⟩
              rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := hinj p i hp hi h1; subst this; exact h2
              · exfalso
                have e := zeq _ _ h1
                rw [Nat.mod_eq_of_lt hp, mod_succ' (by omega), Nat.mod_eq_of_lt hi] at e
                split_ifs at e <;> omega
            · rintro rfl; exact ⟨p, hp, hpev, rfl⟩
          rw [dg_eq_card, hset, Finset.card_singleton]
        · have hset : Finset.univ.filter (B₀.Adj (z p)) = {z (p - 1)} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, B₀,
              Eev, hnoB₀', false_or]
            constructor
            · rintro ⟨i, hi, hiev, he⟩
              rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, h2⟩
              · have := hinj p i hp hi h1; omega
              · have e := zeq _ _ h1
                rw [Nat.mod_eq_of_lt hp, mod_succ' (by omega), Nat.mod_eq_of_lt hi] at e
                have : i = p - 1 := by split_ifs at e <;> omega
                rw [h2, this]
            · rintro rfl
              refine ⟨p - 1, by omega, by omega, ?_⟩
              rw [show p - 1 + 1 = p by omega, Sym2.eq_swap]
          rw [dg_eq_card, hset, Finset.card_singleton]
      omega
    · have hnoE : ∀ y, ¬ Eev s(x, y) := by
        rintro y ⟨i, hi, _, he⟩
        apply hx
        rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact ⟨i, hi, h1⟩
        · exact ⟨(i + 1) % k, Nat.mod_lt _ hk0, h1.trans (zm (i + 1))⟩
      have hdg0 : dg B₀ x = dg B₀' x := by
        rw [dg_eq_card, dg_eq_card]
        congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B₀, hnoE, or_false]
      have hdgB : dg B' x = dg B x := by
        have h2 := dg_delete_cycle hk hper hinj hadj x
        rw [← hCE, ← hB'] at h2
        rcases h2 with ⟨hyes, -⟩ | ⟨-, heq⟩
        · exact absurd hyes hx
        · exact heq
      rw [hdg0, hB₀'deg x, hdgB]

/-- Every `4`-regular finite simple graph contains a `2`-factor (spanning `2`-regular subgraph). -/
private theorem exists_two_factor (G : SimpleGraph V) (hreg : ∀ v, dg G v = 4) :
    ∃ H₁ : SimpleGraph V, H₁ ≤ G ∧ ∀ v, dg H₁ v = 2 := by
  classical
  have heven : ∀ v, dg G v % 2 = 0 := fun v => by rw [hreg v]
  obtain ⟨D, hDG, hDanti, hDcov, hDbal⟩ := even_balanced_orient (em G) G rfl heven
  have hdeg2 : ∀ v, (Finset.univ.filter (fun u => D v u)).card = 2 ∧
      (Finset.univ.filter (fun u => D u v)).card = 2 := by
    intro v
    have hdisj : Disjoint (Finset.univ.filter (fun u => D v u))
        (Finset.univ.filter (fun u => D u v)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hDanti v u h1 h2
    have hunion : Finset.univ.filter (fun u => D v u) ∪ Finset.univ.filter (fun u => D u v) =
        Finset.univ.filter (G.Adj v) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact hDG v u h
        · exact (hDG u v h).symm
      · exact hDcov v u
    have hsum : (Finset.univ.filter (fun u => D v u)).card +
        (Finset.univ.filter (fun u => D u v)).card = 4 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, ← dg_eq_card, hreg v]
    have hb := hDbal v
    omega
  let B : SimpleGraph (V ⊕ V) := {
    Adj := fun x y => match x, y with
      | Sum.inl u, Sum.inr v => D u v
      | Sum.inr v, Sum.inl u => D u v
      | Sum.inl _, Sum.inl _ => False
      | Sum.inr _, Sum.inr _ => False
    symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
    loopless := ⟨by rintro (u | u) h <;> exact h⟩
  }
  have hBdeg : ∀ x, dg B x = 2 := by
    rintro (u | v)
    · have hbij : Finset.univ.filter (B.Adj (Sum.inl u)) =
          (Finset.univ.filter (fun v => D u v)).image Sum.inr := by
        ext (w | w) <;> simp [B]
      rw [dg_eq_card, hbij, Finset.card_image_of_injective _ Sum.inr_injective]
      exact (hdeg2 u).1
    · have hbij : Finset.univ.filter (B.Adj (Sum.inr v)) =
          (Finset.univ.filter (fun u => D u v)).image Sum.inl := by
        ext (w | w) <;> simp [B]
      rw [dg_eq_card, hbij, Finset.card_image_of_injective _ Sum.inl_injective]
      exact (hdeg2 v).2
  obtain ⟨B₀, hB₀le, hB₀deg⟩ := bip_half_factor (em B) B rfl
    (fun _ _ h => h) (fun _ _ h => h) (fun x => Or.inr (hBdeg x))
  let D₀ : V → V → Prop := fun u v => B₀.Adj (Sum.inl u) (Sum.inr v)
  have hD₀D : ∀ u v, D₀ u v → D u v := fun u v h => hB₀le h
  have hD₀G : ∀ u v, D₀ u v → G.Adj u v := fun u v h => hDG u v (hD₀D u v h)
  have hD₀anti : ∀ u v, D₀ u v → ¬ D₀ v u := fun u v h1 h2 =>
    hDanti u v (hD₀D u v h1) (hD₀D v u h2)
  have hD₀out : ∀ u, (Finset.univ.filter (fun v => D₀ u v)).card = 1 := by
    intro u
    have hbij : Finset.univ.filter (B₀.Adj (Sum.inl u)) =
        (Finset.univ.filter (fun v => D₀ u v)).image Sum.inr := by
      ext (w | w)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h; exact hB₀le h
      · simp [D₀]
    have h1 : dg B₀ (Sum.inl u) = 1 := by
      have := hB₀deg (Sum.inl u); rw [hBdeg] at this; omega
    rw [dg_eq_card, hbij, Finset.card_image_of_injective _ Sum.inr_injective] at h1
    exact h1
  have hD₀in : ∀ v, (Finset.univ.filter (fun u => D₀ u v)).card = 1 := by
    intro v
    have hbij : Finset.univ.filter (B₀.Adj (Sum.inr v)) =
        (Finset.univ.filter (fun u => D₀ u v)).image Sum.inl := by
      ext (w | w)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Sum.inl.injEq, exists_eq_right, D₀]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro h; exact hB₀le h
    have h1 : dg B₀ (Sum.inr v) = 1 := by
      have := hB₀deg (Sum.inr v); rw [hBdeg] at this; omega
    rw [dg_eq_card, hbij, Finset.card_image_of_injective _ Sum.inl_injective] at h1
    exact h1
  let H₁ : SimpleGraph V := {
    Adj := fun u v => D₀ u v ∨ D₀ v u
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun u h => by rcases h with h | h <;> exact G.loopless.irrefl u (hD₀G u u h)⟩
  }
  refine ⟨H₁, ?_, ?_⟩
  · rintro u v (h | h)
    · exact hD₀G u v h
    · exact (hD₀G v u h).symm
  · intro v
    have hdisj : Disjoint (Finset.univ.filter (fun u => D₀ v u))
        (Finset.univ.filter (fun u => D₀ u v)) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hD₀anti v u h1 h2
    have hunion : Finset.univ.filter (H₁.Adj v) =
        Finset.univ.filter (fun u => D₀ v u) ∪ Finset.univ.filter (fun u => D₀ u v) := by
      ext u; simp [H₁]
    rw [dg_eq_card, hunion, Finset.card_union_of_disjoint hdisj, hD₀out v, hD₀in v]

end TwoFactor

-- ============================================================================
-- Section 3: Disjoint maximal matchings covering all vertices
-- ============================================================================

section DisjointMatchings

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A finite set of edges of `G` with pairwise disjoint endpoints. -/
private def IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ (∀ e ∈ M, ∀ e' ∈ M, ∀ v, v ∈ e → v ∈ e' → e = e')

/-- `v` belongs to a `2`-edge path `a - b - c` inside `F`. -/
private def HasThreePath (F : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ a b c : V, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (v = a ∨ v = b ∨ v = c) ∧
    s(a, b) ∈ F ∧ s(b, c) ∈ F

/-- From a graph with degrees in `{0, 2}`, extract disjoint matchings `M₄, M₅` whose union
contains a `2`-edge path through every degree-`2` vertex. -/
private lemma two_factor_init_matchings :
    ∀ (m : ℕ) (H : SimpleGraph V), em H = m → (∀ v, dg H v = 0 ∨ dg H v = 2) →
      ∃ M₄ M₅ : Finset (Sym2 V),
        IsMatching H M₄ ∧ IsMatching H M₅ ∧ Disjoint M₄ M₅ ∧
        ∀ v, dg H v = 2 → HasThreePath (M₄ ∪ M₅) v := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro H hm hdeg
  by_cases hE : ∃ u v, H.Adj u v
  swap
  · push Not at hE
    refine ⟨∅, ∅, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simp, fun v hv => ?_⟩
    have h0 : dg H v = 0 := by
      rw [dg_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _; exact hE v y
    omega
  obtain ⟨u₀, v₀, huv⟩ := hE
  have heven : ∀ v, dg H v % 2 = 0 := by
    intro v; rcases hdeg v with h | h <;> omega
  obtain ⟨k, z, hk, hper, hinj, hadj⟩ := even_deg_cycle heven huv
  have hk0 : 0 < k := by omega
  have zm : ∀ i, z i = z (i % k) := per_mod hper
  set CE : Set (Sym2 V) := {e | ∃ i, e = s(z i, z (i + 1))} with hCE
  set H' := H.deleteEdges CE with hH'
  have hlt : em H' < m := by
    rw [← hm]
    exact em_lt (deleteEdges_le _) (hadj 0)
      (by simp only [hH', deleteEdges_adj, hCE, Set.mem_ofPred_eq]; exact fun h => h.2 ⟨0, rfl⟩)
  have hdeg' : ∀ x, dg H' x = 0 ∨ dg H' x = 2 := by
    intro x
    have h2 := dg_delete_cycle hk hper hinj hadj x
    rw [← hCE, ← hH'] at h2
    rcases h2 with ⟨-, heq⟩ | ⟨-, heq⟩ <;> (rcases hdeg x with h | h <;> omega)
  have hon0 : ∀ p, p < k → dg H' (z p) = 0 := by
    intro p hp
    have h2 := dg_delete_cycle hk hper hinj hadj (z p)
    rw [← hCE, ← hH'] at h2
    rcases h2 with ⟨-, heq⟩ | ⟨hno, -⟩
    · rcases hdeg (z p) with h | h <;> omega
    · exact absurd ⟨p, hp, rfl⟩ hno
  obtain ⟨M₄', M₅', hM₄', hM₅', hdisj', hpath'⟩ := ih _ hlt H' rfl hdeg'
  let C₄ : Finset (Sym2 V) :=
    ((Finset.range (k - 1)).filter (fun i => i % 2 = 0)).image (fun i => s(z i, z (i + 1)))
  let C₅ : Finset (Sym2 V) :=
    ((Finset.range (k - 1)).filter (fun i => i % 2 = 1)).image (fun i => s(z i, z (i + 1)))
  have hno_touch : ∀ e, e ∈ H'.edgeSet → ∀ p, p < k → z p ∉ e := by
    intro e he p hp hmem
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hmem
    have hpos := dg_pos (show H'.Adj (z p) y from he)
    have := hon0 p hp
    omega
  have hmem_path : ∀ i, i < k - 1 → ∀ w, w ∈ s(z i, z (i + 1)) → ∃ p, p < k ∧ w = z p := by
    intro i hi w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨i + 1, by omega, rfl⟩
  have hC_match : ∀ r, (∀ e ∈ ((Finset.range (k - 1)).filter (fun i => i % 2 = r)).image
      (fun i => s(z i, z (i + 1))), e ∈ H.edgeSet) ∧
      (∀ e ∈ ((Finset.range (k - 1)).filter (fun i => i % 2 = r)).image
      (fun i => s(z i, z (i + 1))),
       ∀ e' ∈ ((Finset.range (k - 1)).filter (fun i => i % 2 = r)).image
      (fun i => s(z i, z (i + 1))),
       ∀ v, v ∈ e → v ∈ e' → e = e') := by
    intro r
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hadj i
    · intro e he e' he' v hv hv'
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp he' with ⟨j, hj, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi hj
      have hij : i = j := by
        rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
          rcases Sym2.mem_iff.mp hv' with h | h
        · exact hinj i j (by omega) (by omega) h
        · have := hinj i (j + 1) (by omega) (by omega) h; omega
        · have := hinj (i + 1) j (by omega) (by omega) h; omega
        · have := hinj (i + 1) (j + 1) (by omega) (by omega) h; omega
      rw [hij]
  have hunion_match : ∀ M' r, IsMatching H' M' →
      IsMatching H (M' ∪ ((Finset.range (k - 1)).filter (fun i => i % 2 = r)).image
        (fun i => s(z i, z (i + 1)))) := by
    intro M' r hM'
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact edgeSet_mono (deleteEdges_le _) (hM'.1 e he)
      · exact (hC_match r).1 e he
    · intro e he e' he' v hv hv'
      rcases Finset.mem_union.mp he with he | he <;>
        rcases Finset.mem_union.mp he' with he' | he'
      · exact hM'.2 e he e' he' v hv hv'
      · rcases Finset.mem_image.mp he' with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨p, hp, rfl⟩ := hmem_path i hi.1 v hv'
        exact absurd hv (hno_touch e (hM'.1 e he) p hp)
      · rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨p, hp, rfl⟩ := hmem_path i hi.1 v hv
        exact absurd hv' (hno_touch e' (hM'.1 e' he') p hp)
      · exact (hC_match r).2 e he e' he' v hv hv'
  refine ⟨M₄' ∪ C₄, M₅' ∪ C₅, hunion_match M₄' 0 hM₄', hunion_match M₅' 1 hM₅', ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_union.mp he1 with h1 | h1 <;>
      rcases Finset.mem_union.mp he2 with h2 | h2
    · exact Finset.disjoint_left.mp hdisj' h1 h2
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact hno_touch _ (hM₄'.1 _ h1) i (by omega) (Sym2.mem_mk_left _ _)
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact hno_touch _ (hM₅'.1 _ h2) i (by omega) (Sym2.mem_mk_left _ _)
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hi hj
      rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', h2'⟩
      · have := hinj j i (by omega) (by omega) h1'; omega
      · have := hinj j (i + 1) (by omega) (by omega) h1'
        have := hinj (j + 1) i (by omega) (by omega) h2'
        omega
  · intro v hv2
    have hedge_in : ∀ i, i < k - 1 → s(z i, z (i + 1)) ∈ (M₄' ∪ C₄) ∪ (M₅' ∪ C₅) := by
      intro i hi
      by_cases hev : i % 2 = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hev⟩, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hi, by omega⟩, rfl⟩))
    by_cases hv : ∃ p, p < k ∧ v = z p
    · obtain ⟨p, hp, rfl⟩ := hv
      by_cases hp2 : p + 2 < k
      · refine ⟨z p, z (p + 1), z (p + 2),
          fun h => by have := hinj p (p + 1) (by omega) (by omega) h; omega,
          fun h => by have := hinj (p + 1) (p + 2) (by omega) (by omega) h; omega,
          fun h => by have := hinj p (p + 2) (by omega) (by omega) h; omega,
          Or.inl rfl, hedge_in p (by omega), hedge_in (p + 1) (by omega)⟩
      · refine ⟨z (k - 3), z (k - 2), z (k - 1),
          fun h => by have := hinj (k - 3) (k - 2) (by omega) (by omega) h; omega,
          fun h => by have := hinj (k - 2) (k - 1) (by omega) (by omega) h; omega,
          fun h => by have := hinj (k - 3) (k - 1) (by omega) (by omega) h; omega,
          ?_, ?_, ?_⟩
        · rcases (show p = k - 2 ∨ p = k - 1 by omega) with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rw [show k - 2 = (k - 3) + 1 by omega]
          exact hedge_in (k - 3) (by omega)
        · rw [show k - 1 = (k - 2) + 1 by omega]
          exact hedge_in (k - 2) (by omega)
    · have hv2' : dg H' v = 2 := by
        have h2 := dg_delete_cycle hk hper hinj hadj v
        rw [← hCE, ← hH'] at h2
        rcases h2 with ⟨hyes, -⟩ | ⟨-, heq⟩
        · exact absurd hyes hv
        · omega
      obtain ⟨a, b, c, hab, hbc, hac, hvmem, h1, h2⟩ := hpath' v hv2'
      refine ⟨a, b, c, hab, hbc, hac, hvmem, ?_, ?_⟩
      · rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
      · rcases Finset.mem_union.mp h2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)

omit [Fintype V] in
/-- If `(M₁, M₂)` are maximal disjoint matchings whose union contains a `2`-edge path through
every vertex, then the vertices missed by `M₁` form an independent set. -/
private lemma unmatched_indep {G : SimpleGraph V} {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsMatching G M₁) (hM₂ : IsMatching G M₂) (hdisj : Disjoint M₁ M₂)
    (hmax : ∀ M₁', IsMatching G M₁' → Disjoint M₁' M₂ → M₁ ⊆ M₁' → M₁'.card ≤ M₁.card)
    (hthree : ∀ v, HasThreePath (M₁ ∪ M₂) v) :
    ∀ u v, G.Adj u v → (∃ e ∈ M₁, u ∈ e) ∨ (∃ e ∈ M₁, v ∈ e) := by
  intro u v huv
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hv⟩ := hcon
  have hnot1 : s(u, v) ∉ M₁ := fun h => hu _ h (Sym2.mem_mk_left u v)
  have hnot2 : s(u, v) ∉ M₂ := by
    intro h2
    obtain ⟨a, b, c, hab, hbc, hac, humem, he1, he2⟩ := hthree u
    have hene : s(a, b) ≠ s(b, c) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hac h1
    have hsplit : (s(a, b) ∈ M₁ ∧ s(b, c) ∈ M₂) ∨ (s(a, b) ∈ M₂ ∧ s(b, c) ∈ M₁) := by
      rcases Finset.mem_union.mp he1 with h1a | h1b <;>
        rcases Finset.mem_union.mp he2 with h2a | h2b
      · exact absurd (hM₁.2 _ h1a _ h2a b (Sym2.mem_mk_right a b) (Sym2.mem_mk_left b c)) hene
      · exact Or.inl ⟨h1a, h2b⟩
      · exact Or.inr ⟨h1b, h2a⟩
      · exact absurd (hM₂.2 _ h1b _ h2b b (Sym2.mem_mk_right a b) (Sym2.mem_mk_left b c)) hene
    rcases humem with hua | hub | huc
    · subst hua
      rcases hsplit with ⟨h1, _⟩ | ⟨h1, h2'⟩
      · exact hu _ h1 (Sym2.mem_mk_left u b)
      · have heq : s(u, v) = s(u, b) :=
          hM₂.2 _ h2 _ h1 u (Sym2.mem_mk_left u v) (Sym2.mem_mk_left u b)
        have hvb : v = b := Sym2.congr_right.mp heq
        exact hv _ h2' (hvb ▸ Sym2.mem_mk_left b c)
    · subst hub
      rcases hsplit with ⟨h1, _⟩ | ⟨_, h2'⟩
      · exact hu _ h1 (Sym2.mem_mk_right a u)
      · exact hu _ h2' (Sym2.mem_mk_left u c)
    · subst huc
      rcases hsplit with ⟨h1, h2'⟩ | ⟨_, h2'⟩
      · have heq : s(u, v) = s(b, u) :=
          hM₂.2 _ h2 _ h2' u (Sym2.mem_mk_left u v) (Sym2.mem_mk_right b u)
        rw [Sym2.eq_swap (a := b) (b := u)] at heq
        have hvb : v = b := Sym2.congr_right.mp heq
        exact hv _ h1 (hvb ▸ Sym2.mem_mk_right a b)
      · exact hu _ h2' (Sym2.mem_mk_right b u)
  have hM₁' : IsMatching G (insert s(u, v) M₁) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact huv
      · exact hM₁.1 e he
    · intro e he e' he' w hw hw'
      rcases Finset.mem_insert.mp he with h1 | h1 <;>
        rcases Finset.mem_insert.mp he' with h2 | h2
      · rw [h1, h2]
      · exfalso
        rw [h1] at hw
        rcases Sym2.mem_iff.mp hw with hwu | hwv
        · exact hu e' h2 (hwu ▸ hw')
        · exact hv e' h2 (hwv ▸ hw')
      · exfalso
        rw [h2] at hw'
        rcases Sym2.mem_iff.mp hw' with hwu | hwv
        · exact hu e h1 (hwu ▸ hw)
        · exact hv e h1 (hwv ▸ hw)
      · exact hM₁.2 e h1 e' h2 w hw hw'
  have hdisj' : Disjoint (insert s(u, v) M₁) M₂ := Finset.disjoint_insert_left.mpr ⟨hnot2, hdisj⟩
  have hcard := hmax (insert s(u, v) M₁) hM₁' hdisj' (Finset.subset_insert _ _)
  rw [Finset.card_insert_of_notMem hnot1] at hcard
  omega

/-- Every `4`-regular graph admits disjoint matchings `(M₄, M₅)` covering all vertices such that
both unmatched sets `S₄, S₅` are independent. -/
private theorem exists_good_matchings (G : SimpleGraph V) (hreg : ∀ v, dg G v = 4) :
    ∃ M₄ M₅ : Finset (Sym2 V),
      IsMatching G M₄ ∧ IsMatching G M₅ ∧ Disjoint M₄ M₅ ∧
      (∀ v, (∃ e ∈ M₄, v ∈ e) ∨ (∃ e ∈ M₅, v ∈ e)) ∧
      (∀ u v, G.Adj u v → (∃ e ∈ M₄, u ∈ e) ∨ (∃ e ∈ M₄, v ∈ e)) ∧
      (∀ u v, G.Adj u v → (∃ e ∈ M₅, u ∈ e) ∨ (∃ e ∈ M₅, v ∈ e)) := by
  classical
  obtain ⟨H₁, hH₁le, hH₁deg⟩ := exists_two_factor G hreg
  obtain ⟨M₄0, M₅0, hM₄0, hM₅0, hdisj0, hpath0⟩ :=
    two_factor_init_matchings (em H₁) H₁ rfl (fun v => Or.inr (hH₁deg v))
  have hM₄0G : IsMatching G M₄0 := ⟨fun e he => edgeSet_mono hH₁le (hM₄0.1 e he), hM₄0.2⟩
  have hM₅0G : IsMatching G M₅0 := ⟨fun e he => edgeSet_mono hH₁le (hM₅0.1 e he), hM₅0.2⟩
  let P : Finset (Finset (Sym2 V) × Finset (Sym2 V)) := Finset.univ.filter (fun p =>
    IsMatching G p.1 ∧ IsMatching G p.2 ∧ Disjoint p.1 p.2 ∧ M₄0 ⊆ p.1 ∧ M₅0 ⊆ p.2)
  have hne : P.Nonempty := ⟨(M₄0, M₅0), by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hM₄0G, hM₅0G, hdisj0, Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
  obtain ⟨⟨M₄, M₅⟩, hmem, hmax⟩ := Finset.exists_max_image P (fun p => p.1.card + p.2.card) hne
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hM₄, hM₅, hdisj, hsub4, hsub5⟩ := hmem
  have hthree : ∀ v, HasThreePath (M₄ ∪ M₅) v := by
    intro v
    obtain ⟨a, b, c, hab, hbc, hac, hv, h1, h2⟩ := hpath0 v (hH₁deg v)
    exact ⟨a, b, c, hab, hbc, hac, hv,
      Finset.union_subset_union hsub4 hsub5 h1, Finset.union_subset_union hsub4 hsub5 h2⟩
  have hcov : ∀ v, (∃ e ∈ M₄, v ∈ e) ∨ (∃ e ∈ M₅, v ∈ e) := by
    intro v
    obtain ⟨a, b, c, _, _, _, hv, h1, h2⟩ := hthree v
    rcases hv with hva | hvb | hvc
    · subst hva
      rcases Finset.mem_union.mp h1 with h | h
      · exact Or.inl ⟨s(v, b), h, Sym2.mem_mk_left v b⟩
      · exact Or.inr ⟨s(v, b), h, Sym2.mem_mk_left v b⟩
    · subst hvb
      rcases Finset.mem_union.mp h1 with h | h
      · exact Or.inl ⟨s(a, v), h, Sym2.mem_mk_right a v⟩
      · exact Or.inr ⟨s(a, v), h, Sym2.mem_mk_right a v⟩
    · subst hvc
      rcases Finset.mem_union.mp h2 with h | h
      · exact Or.inl ⟨s(b, v), h, Sym2.mem_mk_right b v⟩
      · exact Or.inr ⟨s(b, v), h, Sym2.mem_mk_right b v⟩
  have hmax4 : ∀ M₄', IsMatching G M₄' → Disjoint M₄' M₅ → M₄ ⊆ M₄' → M₄'.card ≤ M₄.card := by
    intro M₄' h1 h2 h3
    have hP : (M₄', M₅) ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h1, hM₅, h2, hsub4.trans h3, hsub5⟩
    have := hmax (M₄', M₅) hP
    dsimp only at this
    omega
  have hmax5 : ∀ M₅', IsMatching G M₅' → Disjoint M₅' M₄ → M₅ ⊆ M₅' → M₅'.card ≤ M₅.card := by
    intro M₅' h1 h2 h3
    have hP : (M₄, M₅') ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hM₄, h1, h2.symm, hsub4, hsub5.trans h3⟩
    have := hmax (M₄, M₅') hP
    dsimp only at this
    omega
  refine ⟨M₄, M₅, hM₄, hM₅, hdisj, hcov,
    unmatched_indep hM₄ hM₅ hdisj hmax4 hthree,
    unmatched_indep hM₅ hM₄ hdisj.symm hmax5 (fun v => by rw [Finset.union_comm]; exact hthree v)⟩

end DisjointMatchings

-- ============================================================================
-- Section 4: 4-vertex colouring & Brooks' theorem for 4-regular N ≥ 6
-- ============================================================================

section VertexFourColoring

private lemma induce_reachable_of_walk {W : Type} {H : SimpleGraph W} {P Q : Set W}
    {a b : P} (p : (H.induce P).Walk a b) (hQ : ∀ v ∈ p.support, v.1 ∈ Q) :
    (H.induce Q).Reachable ⟨a.1, hQ a (Walk.start_mem_support p)⟩
      ⟨b.1, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x.1 ∈ Q := hQ x (by simp)
    have hy : y.1 ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

private lemma induce_reachable_of_base_walk {W : Type} {H : SimpleGraph W} {Q : Set W}
    {a b : W} (p : H.Walk a b) (hQ : ∀ v ∈ p.support, v ∈ Q) :
    (H.induce Q).Reachable ⟨a, hQ a (Walk.start_mem_support p)⟩
      ⟨b, hQ b (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hx : x ∈ Q := hQ x (by simp)
    have hy : y ∈ Q := hQ y (by simp)
    exact Reachable.trans (Adj.reachable (show (H.induce Q).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
      (ih fun v hv => hQ v (by simp [hv]))

private lemma dg_induce_eq {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (v : (S : Set V)) [DecidablePred (G.Adj v.1)] :
    dg (G.induce (S : Set V)) v = (S.filter (G.Adj v.1)).card := by
  classical
  rw [dg_eq_card]
  have hbij : (Finset.univ.filter ((G.induce (S : Set V)).Adj v)).image Subtype.val =
      S.filter (G.Adj v.1) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      comap_adj, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, hadj, rfl⟩; exact ⟨hy, hadj⟩
    · rintro ⟨hx, hadj⟩; exact ⟨⟨x, hx⟩, hadj, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Reverse-distance greedy `4`-colouring of a connected subset `T` towards root `r ∈ T`,
extending any proper colouring `c₀` on `V \ T` to all of `V \ {r}`. -/
private lemma color_connected_to_root {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) :
    ∀ (n : ℕ) (T : Finset V), T.card = n → ∀ (hr : r ∈ T),
      (∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩) →
      (∀ v ∈ T, v ≠ r → dg G v ≤ 4) →
      ∀ c₀ : V → ℕ, (∀ u ∉ T, ∀ v ∉ T, G.Adj u v → c₀ u ≠ c₀ v) →
      ∃ c : V → ℕ,
        (∀ v ∉ T, c v = c₀ v) ∧
        (∀ v ∈ T, v ≠ r → c v < 4) ∧
        (∀ u v, G.Adj u v → u ≠ r → v ≠ r → c u ≠ c v) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hcard hr hreach hdeg c₀ hc₀
  by_cases hall : ∀ w ∈ T, w = r
  · refine ⟨c₀, fun _ _ => rfl, fun v hv hne => absurd (hall v hv) hne, ?_⟩
    intro u v huv hur hvr
    have hu : u ∉ T := fun h => hur (hall u h)
    have hv : v ∉ T := fun h => hvr (hall v h)
    exact hc₀ u hu v hv huv
  push Not at hall
  obtain ⟨w₀, hw₀T, hw₀ne⟩ := hall
  set GT := G.induce (T : Set V) with hGT
  have hexw : ∀ v (hv : v ∈ T), ∃ k, ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = k := by
    intro v hv
    obtain ⟨p⟩ := hreach v hv
    exact ⟨p.length, p, rfl⟩
  let distT : V → ℕ := fun v => if hv : v ∈ T then Nat.find (hexw v hv) else 0
  have hdist_spec : ∀ v (hv : v ∈ T), ∃ p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩, p.length = distT v := by
    intro v hv; simp only [distT, dif_pos hv]; exact Nat.find_spec (hexw v hv)
  have hdist_min : ∀ v (hv : v ∈ T) (p : GT.Walk ⟨r, hr⟩ ⟨v, hv⟩), distT v ≤ p.length := by
    intro v hv p; simp only [distT, dif_pos hv]; exact Nat.find_min' (hexw v hv) ⟨p, rfl⟩
  have hdist_r : distT r = 0 :=
    Nat.eq_zero_of_le_zero (hdist_min r hr Walk.nil)
  have hdist_pos : ∀ v (hv : v ∈ T), v ≠ r → 1 ≤ distT v := by
    intro v hv hne
    obtain ⟨p, hp⟩ := hdist_spec v hv
    cases p with
    | nil => exact absurd rfl hne
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  obtain ⟨u, huT, humax⟩ := Finset.exists_max_image T distT ⟨r, hr⟩
  have hdu1 : 1 ≤ distT u := (hdist_pos w₀ hw₀T hw₀ne).trans (humax w₀ hw₀T)
  have hune : u ≠ r := fun h => by rw [h, hdist_r] at hdu1; omega
  set T' := T.erase u with hT'
  have hr' : r ∈ T' := Finset.mem_erase.mpr ⟨hune.symm, hr⟩
  have hcard' : T'.card < n := by
    rw [← hcard, hT', Finset.card_erase_of_mem huT]
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨u, huT⟩
    omega
  -- `u` has a neighbour in `T'`, obtained from the last step of a shortest walk `r → u`.
  have hu_nb : ∃ w ∈ T', G.Adj u w := by
    obtain ⟨pu, _⟩ := hdist_spec u huT
    cases pu.reverse with
    | nil => exact absurd rfl hune
    | @cons _ w _ hadj _ =>
      have hwu : w.1 ≠ u := (G.ne_of_adj hadj).symm
      exact ⟨w.1, Finset.mem_erase.mpr ⟨hwu, w.2⟩, hadj⟩
  -- Every `v ∈ T'` remains reachable from `r` inside `G[T']`.
  have hreach' : ∀ v (hv : v ∈ T'), (G.induce (T' : Set V)).Reachable ⟨r, hr'⟩ ⟨v, hv⟩ := by
    intro v hv'
    have hvT : v ∈ T := Finset.mem_of_mem_erase hv'
    have hvu : v ≠ u := (Finset.mem_erase.mp hv').1
    obtain ⟨pv, hpv⟩ := hdist_spec v hvT
    have hnot_u : ⟨u, huT⟩ ∉ pv.support := by
      intro hmem
      have hspec := Walk.take_spec pv hmem
      have hlen := congrArg Walk.length hspec
      rw [Walk.length_append] at hlen
      have hdrop_pos : 1 ≤ (pv.dropUntil ⟨u, huT⟩ hmem).length := by
        cases pv.dropUntil ⟨u, huT⟩ hmem with
        | nil => exact absurd rfl hvu
        | cons _ _ => simp
      have hle_take : distT u ≤ (pv.takeUntil ⟨u, huT⟩ hmem).length :=
        hdist_min u huT (pv.takeUntil ⟨u, huT⟩ hmem)
      have hmax_v : distT v ≤ distT u := humax v hvT
      omega
    have hQ : ∀ x ∈ pv.support, x.1 ∈ (T' : Set V) := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, x.2⟩
      intro hxu
      have hxe : x = ⟨u, huT⟩ := Subtype.ext hxu
      exact hnot_u (hxe ▸ hx)
    exact induce_reachable_of_walk pv hQ
  -- Colour `u` avoiding already-coloured neighbours in `V \ T`.
  obtain ⟨w, hwT', huw⟩ := hu_nb
  have hwT : w ∈ T := Finset.mem_of_mem_erase hwT'
  set Nout := Finset.univ.filter (fun v => G.Adj u v ∧ v ∉ T) with hNout
  have hNout_card : Nout.card ≤ 3 := by
    have hsub : Nout ⊆ (Finset.univ.filter (G.Adj u)).erase w := by
      intro v hv
      simp only [hNout, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hv.2 (h ▸ hwT), hv.1⟩
    have hmw : w ∈ Finset.univ.filter (G.Adj u) := by simp [huw]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmw] at h1
    have hd := hdeg u huT hune
    rw [dg_eq_card] at hd
    have hpos : 1 ≤ (Finset.univ.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨w, hmw⟩
    omega
  set Forb := Nout.image c₀ with hForb
  have hForb_card : (Forb.filter (· < 4)).card < 4 := by
    have h1 := (Finset.card_filter_le Forb (· < 4)).trans (Finset.card_image_le (s := Nout) (f := c₀))
    omega
  obtain ⟨col, hcol4, hcol_not⟩ := exists_avoid4 Forb hForb_card
  have hcol_ne : ∀ v, v ∉ T → G.Adj u v → col ≠ c₀ v := by
    intro v hv huv h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNout, huv, hv], h.symm⟩)
  let c₁ : V → ℕ := Function.update c₀ u col
  have hc₁ : ∀ a ∉ T', ∀ b ∉ T', G.Adj a b → c₁ a ≠ c₁ b := by
    intro a ha b hb hab
    have ha' : a = u ∨ a ∉ T := by
      by_cases h : a = u
      · exact Or.inl h
      · exact Or.inr (fun hT => ha (Finset.mem_erase.mpr ⟨h, hT⟩))
    have hb' : b = u ∨ b ∉ T := by
      by_cases h : b = u
      · exact Or.inl h
      · exact Or.inr (fun hT => hb (Finset.mem_erase.mpr ⟨h, hT⟩))
    rcases ha' with rfl | haT <;> rcases hb' with rfl | hbT
    · exact absurd hab (G.loopless.irrefl _)
    · have hbu : b ≠ a := fun h => hbT (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne hbu]
      exact hcol_ne b hbT hab
    · have hau : a ≠ b := fun h => haT (h ▸ huT)
      simp only [c₁, Function.update_self, Function.update_of_ne hau]
      exact (hcol_ne a haT hab.symm).symm
    · have hau : a ≠ u := fun h => haT (h ▸ huT)
      have hbu : b ≠ u := fun h => hbT (h ▸ huT)
      simp only [c₁, Function.update_of_ne hau, Function.update_of_ne hbu]
      exact hc₀ a haT b hbT hab
  obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := ih T'.card hcard' T' rfl hr' hreach'
    (fun v hv => hdeg v (Finset.mem_of_mem_erase hv)) c₁ hc₁
  refine ⟨c, ?_, ?_, hc_prop⟩
  · intro v hv
    have hvu : v ≠ u := fun h => hv (h ▸ huT)
    have hv' : v ∉ T' := fun h => hv (Finset.mem_of_mem_erase h)
    rw [hc_out v hv']
    dsimp only [c₁]
    rw [Function.update_of_ne hvu]
  · intro v hv hvr
    by_cases hvu : v = u
    · subst hvu
      have hu' : v ∉ T' := Finset.notMem_erase v T
      rw [hc_out v hu']
      dsimp only [c₁]
      rw [Function.update_self]
      exact hcol4
    · exact hc_lt v (Finset.mem_erase.mpr ⟨hvu, hv⟩) hvr

open Classical in
/-- A connected induced subgraph with max degree `≤ 4` and a root of degree `≤ 3` is `4`-colourable. -/
private lemma color_induced_low_root {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (r : V) (hr : r ∈ S)
    (hreach : ∀ v (hv : v ∈ S), (G.induce (S : Set V)).Reachable ⟨r, hr⟩ ⟨v, hv⟩)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 4)
    (hrdeg : (S.filter (G.Adj r)).card ≤ 3) :
    ∃ c : V → ℕ, (∀ v ∈ S, c v < 4) ∧
      ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  let SV := {v : V // v ∈ S}
  set GS : SimpleGraph SV := G.induce (S : Set V) with hGS
  have hreach_univ : ∀ v (hv : v ∈ (Finset.univ : Finset SV)),
      (GS.induce ((Finset.univ : Finset SV) : Set SV)).Reachable
        ⟨⟨r, hr⟩, Finset.mem_univ _⟩ ⟨v, hv⟩ := by
    intro v _
    obtain ⟨p⟩ := hreach v.1 v.2
    exact induce_reachable_of_base_walk p (fun _ _ => Finset.mem_univ _)
  have hdeg_GS : ∀ v : SV, dg GS v ≤ 4 := by
    intro v; rw [hGS, dg_induce_eq]; exact hdeg v.1 v.2
  obtain ⟨c, _, hc_lt, hc_prop⟩ := color_connected_to_root GS ⟨r, hr⟩ _ Finset.univ rfl
    (Finset.mem_univ _) hreach_univ (fun v _ _ => hdeg_GS v) (fun _ => 0)
    (fun u hu => absurd (Finset.mem_univ u) hu)
  set N := Finset.univ.filter (GS.Adj ⟨r, hr⟩) with hN
  have hNc : ((N.image c).filter (· < 4)).card < 4 := by
    have h1 := (Finset.card_filter_le (N.image c) (· < 4)).trans (Finset.card_image_le (s := N) (f := c))
    have h2 : N.card = dg GS ⟨r, hr⟩ := (dg_eq_card (H := GS) ⟨r, hr⟩).symm
    have h3 : dg GS ⟨r, hr⟩ ≤ 3 := by rw [hGS, dg_induce_eq]; exact hrdeg
    omega
  obtain ⟨col, hcol4, hcol_not⟩ := exists_avoid4 (N.image c) hNc
  have hcol_ne : ∀ v, GS.Adj ⟨r, hr⟩ v → col ≠ c v := by
    intro v hv h
    exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hN, hv], h.symm⟩)
  let cS : SV → ℕ := Function.update c ⟨r, hr⟩ col
  refine ⟨fun v => if hv : v ∈ S then cS ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv, cS]
    by_cases hvr : (⟨v, hv⟩ : SV) = ⟨r, hr⟩
    · rw [hvr, Function.update_self]; exact hcol4
    · rw [Function.update_of_ne hvr]; exact hc_lt ⟨v, hv⟩ (Finset.mem_univ _) hvr
  · intro u hu v hv huv
    simp only [dif_pos hu, dif_pos hv, cS]
    have huvS : GS.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    by_cases hur : (⟨u, hu⟩ : SV) = ⟨r, hr⟩ <;> by_cases hvr : (⟨v, hv⟩ : SV) = ⟨r, hr⟩
    · rw [hur, hvr] at huvS; exact absurd huvS (GS.loopless.irrefl _)
    · rw [hur, Function.update_self, Function.update_of_ne hvr]
      exact hcol_ne ⟨v, hv⟩ (hur ▸ huvS)
    · rw [hvr, Function.update_self, Function.update_of_ne hur]
      exact (hcol_ne ⟨u, hu⟩ (hvr ▸ huvS.symm)).symm
    · rw [Function.update_of_ne hur, Function.update_of_ne hvr]
      exact hc_prop ⟨u, hu⟩ ⟨v, hv⟩ huvS hur hvr

/-- Case 4a: If `U` is a proper subset of vertices in a connected `4`-regular graph `G`
(i.e. some vertex lies outside `U`), then `G[U]` is `4`-vertex-colourable. -/
private lemma four_color_proper_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hreg : ∀ v, dg G v = 4)
    (U : Set V) (hproper : ∃ w : V, w ∉ U) :
    ∃ c : V → ℕ, (∀ v ∈ U, c v < 4) ∧ ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → c u ≠ c v := by
  classical
  obtain ⟨w₀, hw₀⟩ := hproper
  set GU := G.induce U with hGU
  -- Every component of `G[U]` has a vertex adjacent in `G` to some vertex outside `U`.
  have hcomp_col : ∀ comp : GU.ConnectedComponent,
      ∃ c : V → ℕ,
        (∀ v (hv : v ∈ U), GU.connectedComponentMk ⟨v, hv⟩ = comp → c v < 4) ∧
        (∀ u (hu : u ∈ U) v (hv : v ∈ U),
          GU.connectedComponentMk ⟨u, hu⟩ = comp → GU.connectedComponentMk ⟨v, hv⟩ = comp →
          G.Adj u v → c u ≠ c v) := by
    intro comp
    let S : Finset V := Finset.univ.filter (fun v => ∃ hv : v ∈ U, GU.connectedComponentMk ⟨v, hv⟩ = comp)
    have hSne : S.Nonempty := by
      obtain ⟨⟨v, hv⟩, hcomp⟩ := comp.exists_rep
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hcomp⟩⟩
    obtain ⟨v₀, hv₀S⟩ := hSne
    have hv₀U : v₀ ∈ U := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀S; exact hv₀S.1
    -- Walk from `v₀ ∈ S` to `w₀ ∉ U` must exit `S` along some edge `r — y` with `r ∈ S, y ∉ U`.
    have hexit : ∃ r ∈ S, ∃ y, y ∉ U ∧ G.Adj r y := by
      have aux : ∀ a b : V, (p : G.Walk a b) → a ∈ S → b ∉ U →
          ∃ r ∈ S, ∃ y, y ∉ U ∧ G.Adj r y := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact absurd (by simp [S] at ha; exact ha.1) hb
        | @cons x y z hxy rest ih =>
          intro hxS hzU
          by_cases hyU : y ∈ U
          · have hyS : y ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS ⊢
              obtain ⟨hxU, hxcomp⟩ := hxS
              refine ⟨hyU, ?_⟩
              rw [← hxcomp]
              exact ConnectedComponent.eq.mpr (Adj.reachable (show GU.Adj ⟨y, hyU⟩ ⟨x, hxU⟩ from hxy.symm))
            exact ih hyS hzU
          · exact ⟨x, hxS, y, hyU, hxy⟩
      obtain ⟨p⟩ := hconn v₀ w₀
      exact aux v₀ w₀ p hv₀S hw₀
    obtain ⟨r, hrS, y₀, hy₀U, hry₀⟩ := hexit
    have hy₀S : y₀ ∉ S := fun h => by simp [S] at h; exact hy₀U h.1
    have hrdeg : (S.filter (G.Adj r)).card ≤ 3 := by
      have hsub : S.filter (G.Adj r) ⊆ (Finset.univ.filter (G.Adj r)).erase y₀ := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨fun h => hy₀S (h ▸ hv.1), hv.2⟩
      have hmy : y₀ ∈ Finset.univ.filter (G.Adj r) := by simp [hry₀]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmy] at h1
      have h4 := hreg r; rw [dg_eq_card] at h4
      omega
    have hdegS : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 4 := by
      intro v _
      have h1 : (S.filter (G.Adj v)).card ≤ (Finset.univ.filter (G.Adj v)).card :=
        Finset.card_le_card (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2)
      have h4 := hreg v; rw [dg_eq_card] at h4
      omega
    have hreachS : ∀ v (hv : v ∈ S), (G.induce (S : Set V)).Reachable ⟨r, hrS⟩ ⟨v, hv⟩ := by
      intro v hvS
      have hr' := hrS; have hv' := hvS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr' hv'
      obtain ⟨hrU, hrcomp⟩ := hr'
      obtain ⟨hvU, hvcomp⟩ := hv'
      have hreach_GU : GU.Reachable ⟨r, hrU⟩ ⟨v, hvU⟩ :=
        ConnectedComponent.eq.mp (hrcomp.trans hvcomp.symm)
      obtain ⟨p⟩ := hreach_GU
      have hQ : ∀ x ∈ p.support, x.1 ∈ (S : Set V) := by
        intro x hx
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨x.2, ?_⟩
        rw [← hrcomp]
        have hrx : GU.Reachable ⟨r, hrU⟩ x := ⟨p.takeUntil x hx⟩
        exact (ConnectedComponent.eq.mpr hrx).symm
      exact induce_reachable_of_walk p hQ
    obtain ⟨cS, hcS_lt, hcS_prop⟩ := color_induced_low_root G S r hrS hreachS hdegS hrdeg
    refine ⟨cS, ?_, ?_⟩
    · intro v hvU hvcomp
      exact hcS_lt v (by simp [S, hvU, hvcomp])
    · intro u huU v hvU hucomp hvcomp huv
      exact hcS_prop u (by simp [S, huU, hucomp]) v (by simp [S, hvU, hvcomp]) huv
  choose f hf_lt hf_prop using hcomp_col
  refine ⟨fun v => if hv : v ∈ U then f (GU.connectedComponentMk ⟨v, hv⟩) v else 0, ?_, ?_⟩
  · intro v hvU
    simp only [dif_pos hvU]
    exact hf_lt _ v hvU rfl
  · intro u huU v hvU huv
    simp only [dif_pos huU, dif_pos hvU]
    have hcomp : GU.connectedComponentMk ⟨u, huU⟩ = GU.connectedComponentMk ⟨v, hvU⟩ :=
      ConnectedComponent.eq.mpr (Adj.reachable (show GU.Adj ⟨u, huU⟩ ⟨v, hvU⟩ from huv))
    rw [hcomp]
    exact hf_prop _ u huU v hvU hcomp rfl huv

/-- In a connected graph `G`, every vertex `u ≠ x` reaches in `G - x` some neighbour of `x`. -/
private lemma exists_adj_in_comp_of_connected {W : Type} {H : SimpleGraph W}
    (hconn : H.Connected) (x u : W) (hu : u ≠ x) :
    ∃ (w : W) (hw : w ≠ x),
      (H.induce {v | v ≠ x}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ ∧ H.Adj w x := by
  have aux : ∀ a c (p : H.Walk a c) (hc : c = x) (ha : a ≠ x),
      ∃ (w : W) (hw : w ≠ x),
        (H.induce {v | v ≠ x}).Reachable ⟨a, ha⟩ ⟨w, hw⟩ ∧ H.Adj w x := by
    intro a c p
    induction p with
    | nil => intro hc ha; exact absurd hc ha
    | @cons a b c hab rest ih =>
      intro hc ha
      by_cases hb : b = x
      · subst hb
        exact ⟨a, ha, Reachable.refl _, hab⟩
      · obtain ⟨w, hw, hreach, hwx⟩ := ih hc hb
        exact ⟨w, hw, Reachable.trans
          (Adj.reachable (show (H.induce {v | v ≠ x}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)) hreach, hwx⟩
  obtain ⟨p⟩ := hconn u x
  exact aux u x p rfl hu

/-- Subcase 4b(i): A connected `4`-regular graph with a cut-vertex `x` is `4`-vertex-colourable. -/
private lemma brooks_four_cut_vertex {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hreg : ∀ v, dg G v = 4)
    (x : V) (hcut : ¬ (G.induce {v | v ≠ x}).Connected) :
    ∃ c : V → ℕ, (∀ v, c v < 4) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  set Hx := G.induce {v : V | v ≠ x} with hHx
  have hne_Hx : Nonempty {v : V | v ≠ x} := by
    have h4 := hreg x; rw [dg_eq_card] at h4
    have hpos : (Finset.univ.filter (G.Adj x)).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨⟨y, (G.ne_of_adj hy).symm⟩⟩
  have hdisconn : ∃ a b : {v : V | v ≠ x}, ¬ Hx.Reachable a b := by
    by_contra hall
    push Not at hall
    exact hcut ⟨hall⟩
  have hcomp_col : ∀ comp : Hx.ConnectedComponent,
      ∃ c : V → ℕ,
        c x = 0 ∧
        (∀ v (hv : v ≠ x), Hx.connectedComponentMk ⟨v, hv⟩ = comp → c v < 4) ∧
        (∀ v (hv : v ≠ x), Hx.connectedComponentMk ⟨v, hv⟩ = comp → G.Adj x v → c v ≠ 0) ∧
        (∀ u (hu : u ≠ x) v (hv : v ≠ x),
          Hx.connectedComponentMk ⟨u, hu⟩ = comp → Hx.connectedComponentMk ⟨v, hv⟩ = comp →
          G.Adj u v → c u ≠ c v) := by
    intro comp
    let S : Finset V := Finset.univ.filter (fun v =>
      v = x ∨ ∃ hv : v ≠ x, Hx.connectedComponentMk ⟨v, hv⟩ = comp)
    have hxS : x ∈ S := by simp [S]
    -- Find another component `comp' ≠ comp` to witness a neighbour of `x` outside `S`.
    obtain ⟨a, b, hab⟩ := hdisconn
    have hother : ∃ u : {v : V | v ≠ x}, Hx.connectedComponentMk u ≠ comp := by
      by_cases ha : Hx.connectedComponentMk a = comp
      · refine ⟨b, fun hb => hab (ConnectedComponent.eq.mp (ha.trans hb.symm))⟩
      · exact ⟨a, ha⟩
    obtain ⟨⟨u₀, hu₀⟩, hu₀comp⟩ := hother
    obtain ⟨w₀, hw₀, hreach_w₀, hwx⟩ := exists_adj_in_comp_of_connected hconn x u₀ hu₀
    have hw₀S : w₀ ∉ S := by
      intro hmem
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with rfl | ⟨_, hwcomp⟩
      · exact hw₀ rfl
      · exact hu₀comp ((ConnectedComponent.eq.mpr hreach_w₀).trans hwcomp)
    have hxdeg : (S.filter (G.Adj x)).card ≤ 3 := by
      have hsub : S.filter (G.Adj x) ⊆ (Finset.univ.filter (G.Adj x)).erase w₀ := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨fun h => hw₀S (h ▸ hv.1), hv.2⟩
      have hmw : w₀ ∈ Finset.univ.filter (G.Adj x) := by simp [hwx.symm]
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmw] at h1
      have h4 := hreg x; rw [dg_eq_card] at h4
      omega
    have hdegS : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ 4 := by
      intro v _
      have h1 : (S.filter (G.Adj v)).card ≤ (Finset.univ.filter (G.Adj v)).card :=
        Finset.card_le_card (fun y hy => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2)
      have h4 := hreg v; rw [dg_eq_card] at h4
      omega
    have hreachS : ∀ v (hv : v ∈ S), (G.induce (S : Set V)).Reachable ⟨x, hxS⟩ ⟨v, hv⟩ := by
      intro v hvS
      by_cases hvx : v = x
      · subst hvx; exact Reachable.refl _
      · have hvcomp : Hx.connectedComponentMk ⟨v, hvx⟩ = comp := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
          rcases hvS with rfl | ⟨_, h⟩
          · exact absurd rfl hvx
          · exact h
        obtain ⟨w, hw, hreach_vw, hwx'⟩ := exists_adj_in_comp_of_connected hconn x v hvx
        have hwcomp : Hx.connectedComponentMk ⟨w, hw⟩ = comp :=
          (ConnectedComponent.eq.mpr hreach_vw).symm.trans hvcomp
        have hwS : w ∈ S := by simp [S, hw, hwcomp]
        obtain ⟨p⟩ := hreach_vw
        have hQ : ∀ y ∈ p.support, y.1 ∈ (S : Set V) := by
          intro y hy
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine Or.inr ⟨y.2, ?_⟩
          have hry : Hx.Reachable ⟨v, hvx⟩ y := ⟨p.takeUntil y hy⟩
          exact (ConnectedComponent.eq.mpr hry).symm.trans hvcomp
        have hvwS : (G.induce (S : Set V)).Reachable ⟨v, hvS⟩ ⟨w, hwS⟩ :=
          induce_reachable_of_walk p hQ
        have hwxS : (G.induce (S : Set V)).Reachable ⟨w, hwS⟩ ⟨x, hxS⟩ :=
          Adj.reachable (show (G.induce (S : Set V)).Adj ⟨w, hwS⟩ ⟨x, hxS⟩ from hwx')
        exact (hvwS.trans hwxS).symm
    obtain ⟨cS, hcS_lt, hcS_prop⟩ := color_induced_low_root G S x hxS hreachS hdegS hxdeg
    let k0 : ℕ := cS x
    let perm : ℕ → ℕ := fun k => if k = k0 then 0 else if k = 0 then k0 else k
    have hperm_lt : ∀ k < 4, perm k < 4 := by
      intro k hk; dsimp only [perm]; have := hcS_lt x hxS; split_ifs <;> omega
    have hperm_inj : ∀ a b, perm a = perm b → a = b := by
      intro a b h; dsimp only [perm] at h; split_ifs at h <;> omega
    refine ⟨fun v => perm (cS v), ?_, ?_, ?_, ?_⟩
    · simp only [perm, k0, if_true]
    · intro v hv hvcomp
      exact hperm_lt _ (hcS_lt v (by simp [S, hv, hvcomp]))
    · intro v hv hvcomp hxv h0
      dsimp only at h0
      have hne := hcS_prop x hxS v (by simp [S, hv, hvcomp]) hxv
      have heq : perm (cS v) = perm (cS x) := by rw [h0]; simp [perm, k0]
      exact hne (hperm_inj _ _ heq).symm
    · intro u hu v hv hucomp hvcomp huv heq
      exact hcS_prop u (by simp [S, hu, hucomp]) v (by simp [S, hv, hvcomp]) huv (hperm_inj _ _ heq)
  choose f hf_x hf_lt hf_adjx hf_prop using hcomp_col
  refine ⟨fun v => if hv : v = x then 0 else f (Hx.connectedComponentMk ⟨v, hv⟩) v, ?_, ?_⟩
  · intro v
    by_cases hv : v = x
    · simp [hv]
    · simp only [dif_neg hv]; exact hf_lt _ v hv rfl
  · intro u v huv
    by_cases hu : u = x <;> by_cases hv : v = x
    · subst hu; subst hv; exact absurd huv (G.loopless.irrefl _)
    · subst hu; simp only [dif_neg hv, ↓reduceDIte]
      exact (hf_adjx _ v hv rfl huv).symm
    · subst hv; simp only [dif_neg hu, ↓reduceDIte]
      exact hf_adjx _ u hu rfl huv.symm
    · simp only [dif_neg hu, dif_neg hv]
      have hcomp : Hx.connectedComponentMk ⟨u, hu⟩ = Hx.connectedComponentMk ⟨v, hv⟩ :=
        ConnectedComponent.eq.mpr (Adj.reachable (show Hx.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))
      rw [hcomp]
      exact hf_prop _ u hu v hv hcomp rfl huv

/-- A proper cut-component pair `(c, C)` of a graph `H`: `c ∉ C`, `C` is a nonempty proper
union of components of `H - c` (in fact connected), with no edges between `C` and `W \ (C ∪ {c})`. -/
private def IsCutComp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (c : W) (C : Finset W) : Prop :=
  c ∉ C ∧ C.Nonempty ∧ ((Finset.univ.erase c) \ C).Nonempty ∧
  (∀ u ∈ C, ∀ v, H.Adj u v → v ∈ C ∨ v = c)

/-- If `c` is a cut-vertex of `H` and `u₀ ≠ c`, the connected component of `u₀` in `H - c`
forms a cut-component pair `(c, C)` with `u₀ ∈ C`. -/
private lemma cutComp_of_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (c : W) (hcut : ¬ (H.induce {w | w ≠ c}).Connected)
    (u₀ : W) (hu₀ : u₀ ≠ c) :
    ∃ C : Finset W, IsCutComp H c C ∧ u₀ ∈ C ∧
      ∀ v, v ∈ C ↔ ∃ hv : v ≠ c, (H.induce {w | w ≠ c}).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩ := by
  classical
  set Hc := H.induce {w : W | w ≠ c} with hHc
  have hne : Nonempty {w : W | w ≠ c} := ⟨⟨u₀, hu₀⟩⟩
  have hdis : ∃ w₀ : {w : W | w ≠ c}, ¬ Hc.Reachable ⟨u₀, hu₀⟩ w₀ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).symm.trans (hall b)⟩
  obtain ⟨⟨w₀, hw₀⟩, hw₀_not⟩ := hdis
  let C : Finset W := Finset.univ.filter (fun v => ∃ hv : v ≠ c, Hc.Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩)
  refine ⟨C, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]; rintro ⟨h, _⟩; exact h rfl
  · exact ⟨u₀, by simp [C, hu₀]⟩
  · refine ⟨w₀, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hw₀, Finset.mem_univ _⟩, ?_⟩⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨_, hr⟩; exact hw₀_not hr
  · intro u hu v huv
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨huc, hreach_u⟩ := hu
    by_cases hvc : v = c
    · exact Or.inr hvc
    · refine Or.inl ?_
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hvc, hreach_u.trans (Adj.reachable (show Hc.Adj ⟨u, huc⟩ ⟨v, hvc⟩ from huv))⟩
  · simp [C, hu₀]
  · intro v; simp [C]

/-- Minimal cut-component lemma (Lovász): if `(c, C)` is a cut-component pair of connected `H`
with no cut-component pair `(c', C')` having `C' ⊂ C`, then no vertex of `C` is a cut-vertex of `H`. -/
private lemma minimal_cutComp_no_cutVertex {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected) {c : W} {C : Finset W}
    (hCC : IsCutComp H c C)
    (hmin : ∀ c' C', IsCutComp H c' C' → ¬ (C' ⊂ C)) :
    ∀ x ∈ C, (H.induce {w | w ≠ x}).Connected := by
  classical
  intro x hxC
  by_contra hcut
  have hcx : c ≠ x := fun h => hCC.1 (h ▸ hxC)
  set Hx := H.induce {w : W | w ≠ x} with hHx
  -- Every vertex `w ∉ C` reaches `c` in `H - x`.
  have hout_reach : ∀ w (hw : w ∉ C), Hx.Reachable ⟨w, fun h => hw (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
    intro w hw
    have aux : ∀ a d (p : H.Walk a d) (hd : d = c) (ha : a ∉ C),
        Hx.Reachable ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨c, hcx⟩ := by
      intro a d p
      induction p with
      | nil =>
        intro hd ha
        subst hd
        exact Reachable.refl _
      | @cons a b d hab rest ih =>
        intro hd ha
        by_cases hac : a = c
        · subst hac; exact Reachable.refl _
        · have hb : b ∉ C := by
            intro hbC
            rcases hCC.2.2.2 b hbC a hab.symm with haC | rfl
            · exact ha haC
            · exact hac rfl
          have hstep : Hx.Adj ⟨a, fun h => ha (h ▸ hxC)⟩ ⟨b, fun h => hb (h ▸ hxC)⟩ := hab
          exact (Adj.reachable hstep).trans (ih hd hb)
    obtain ⟨p⟩ := hconn w c
    exact aux w c p rfl hw
  -- Since `H - x` is disconnected, some `u₀ ≠ x` cannot reach `c` in `H - x`.
  have hne_x : Nonempty {w : W | w ≠ x} := ⟨⟨c, hcx⟩⟩
  have hdis : ∃ u₀ : {w : W | w ≠ x}, ¬ Hx.Reachable u₀ ⟨c, hcx⟩ := by
    by_contra hall
    push Not at hall
    exact hcut ⟨fun a b => (hall a).trans (hall b).symm⟩
  obtain ⟨⟨u₀, hu₀⟩, hu₀_not⟩ := hdis
  obtain ⟨C', hC', _, hC'_iff⟩ := cutComp_of_cutVertex x hcut u₀ hu₀
  have hsub : C' ⊆ C := by
    intro w hw
    by_contra hwC
    obtain ⟨hwx, hreach_u₀w⟩ := (hC'_iff w).mp hw
    exact hu₀_not (hreach_u₀w.trans (hout_reach w hwC))
  have hssub : C' ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hC'.1 (heq ▸ hxC)⟩
  exact hmin x C' hC' hssub

/-- Every `2`-connected `4`-regular graph on `N ≥ 6` vertices has a cherry `x - y - z` with
`¬ G.Adj x z` and `G - {x, z}` connected. -/
private lemma exists_good_cherry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hreg : ∀ v, dg G v = 4) (h2conn : ∀ x : V, (G.induce {v | v ≠ x}).Connected) :
    ∃ y x z : V, x ≠ z ∧ G.Adj y x ∧ G.Adj y z ∧ ¬ G.Adj x z ∧
      (G.induce {v | v ≠ x ∧ v ≠ z}).Connected := by
  classical
  -- Subcase (ii): `G` is 3-connected.
  by_cases h3conn : ∀ a b : V, (G.induce {v | v ≠ a ∧ v ≠ b}).Connected
  · by_contra hno
    push Not at hno
    have hcl : ∀ y x z, x ≠ z → G.Adj y x → G.Adj y z → G.Adj x z := by
      intro y x z hxz hyx hyz
      by_contra hnot
      exact hno y x z hxz hyx hyz hnot (h3conn x z)
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hneV
    let K : Finset V := insert v₀ (Finset.univ.filter (G.Adj v₀))
    have hv₀_not : v₀ ∉ Finset.univ.filter (G.Adj v₀) := by simp
    have hKcard : K.card = 5 := by
      rw [Finset.card_insert_of_notMem hv₀_not]
      have h4 := hreg v₀; rw [dg_eq_card] at h4; omega
    have hclosed : ∀ u ∈ K, ∀ w, G.Adj u w → w ∈ K := by
      intro u hu w huw
      rcases Finset.mem_insert.mp hu with rfl | huN
      · exact Finset.mem_insert_of_mem (by simp [huw])
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huN
        have hsub : K.erase u ⊆ Finset.univ.filter (G.Adj u) := by
          intro t ht
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases Finset.mem_insert.mp ht.2 with rfl | htN
          · exact huN.symm
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htN
            exact hcl v₀ u t ht.1.symm huN htN
        have hcard_eq : (K.erase u).card = (Finset.univ.filter (G.Adj u)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (by simp [huN])), hKcard]
          have h4 := hreg u; rw [dg_eq_card] at h4; omega
        have heq : K.erase u = Finset.univ.filter (G.Adj u) :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hw_mem : w ∈ K.erase u := by rw [heq]; simp [huw]
        exact Finset.mem_of_mem_erase hw_mem
    have hex_out : ∃ w : V, w ∉ K := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ K := fun x _ => hall x
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, hKcard] at this
      omega
    obtain ⟨w, hw⟩ := hex_out
    have hstay : ∀ a b : V, G.Walk a b → a ∈ K → b ∈ K := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hxy _ ih => intro hx; exact ih (hclosed x hx y hxy)
    obtain ⟨p⟩ := hconn v₀ w
    exact hw (hstay v₀ w p (Finset.mem_insert_self _ _))
  -- Subcase (iii): `G` is 2-connected with a 2-cut `{a, b}`.
  push Not at h3conn
  obtain ⟨a, b, hab_cut⟩ := h3conn
  have hab : a ≠ b := by
    rintro rfl
    have heq : {v : V | v ≠ a ∧ v ≠ a} = {v : V | v ≠ a} := by ext v; simp
    rw [heq] at hab_cut
    exact hab_cut (h2conn a)
  let W := {v : V | v ≠ a}
  set H : SimpleGraph W := G.induce W with hH
  have hHconn : H.Connected := h2conn a
  let bW : W := ⟨b, hab.symm⟩
  have hbW_cut : ¬ (H.induce {w : W | w ≠ bW}).Connected := by
    intro hconn_Hb
    apply hab_cut
    have hne : Nonempty {v : V | v ≠ a ∧ v ≠ b} := by
      obtain ⟨⟨⟨v, hva⟩, hvb⟩⟩ := hconn_Hb.nonempty
      exact ⟨⟨v, hva, fun h => hvb (Subtype.ext h)⟩⟩
    refine ⟨fun u v => ?_⟩
    have hu : (⟨u.1, u.2.1⟩ : W) ≠ bW := fun h => u.2.2 (congrArg Subtype.val h)
    have hv : (⟨v.1, v.2.1⟩ : W) ≠ bW := fun h => v.2.2 (congrArg Subtype.val h)
    obtain ⟨p⟩ := hconn_Hb ⟨⟨u.1, u.2.1⟩, hu⟩ ⟨⟨v.1, v.2.1⟩, hv⟩
    have hwalk : ∀ x y : {w : W | w ≠ bW}, (H.induce {w : W | w ≠ bW}).Walk x y →
        (G.induce {v : V | v ≠ a ∧ v ≠ b}).Reachable
          ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
          ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩ := by
      intro x y q
      induction q with
      | nil => exact Reachable.refl _
      | @cons x' y' z' hxy _ ih =>
        have hGadj : G.Adj x'.1.1 y'.1.1 := by simpa [hH] using hxy
        exact (Adj.reachable (show (G.induce {v : V | v ≠ a ∧ v ≠ b}).Adj
          ⟨x'.1.1, x'.1.2, fun h => x'.2 (Subtype.ext h)⟩
          ⟨y'.1.1, y'.1.2, fun h => y'.2 (Subtype.ext h)⟩ from hGadj)).trans ih
    exact hwalk _ _ p
  -- Pick a cut-component pair `(c₁, C₁)` of `H` of minimum cardinality.
  have hex_pair : ∃ p : W × Finset W, IsCutComp H p.1 p.2 := by
    have h4 := hreg b; rw [dg_eq_card] at h4
    have hex_u : ∃ u : W, u ≠ bW := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ {a, b} := by
        intro v _
        by_cases hva : v = a
        · simp [hva]
        · have := hall ⟨v, hva⟩
          have hvb : v = b := congrArg Subtype.val this
          simp [hvb]
      have := (Finset.card_le_card hsub).trans (Finset.card_le_two)
      rw [Finset.card_univ] at this; omega
    obtain ⟨u₀, hu₀⟩ := hex_u
    obtain ⟨C₀, hC₀, _, _⟩ := cutComp_of_cutVertex bW hbW_cut u₀ hu₀
    exact ⟨(bW, C₀), hC₀⟩
  let Pairs1 : Finset (W × Finset W) := Finset.univ.filter (fun p => IsCutComp H p.1 p.2)
  have hP1ne : Pairs1.Nonempty := by
    obtain ⟨p, hp⟩ := hex_pair
    exact ⟨p, by simp [Pairs1, hp]⟩
  obtain ⟨⟨c₁, C₁⟩, hP1mem, hP1min⟩ := Finset.exists_min_image Pairs1 (fun p => p.2.card) hP1ne
  simp only [Pairs1, Finset.mem_filter, Finset.mem_univ, true_and] at hP1mem
  have hC₁_nocut : ∀ x ∈ C₁, (H.induce {w | w ≠ x}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hP1mem fun c' C' hCC' hss => by
      have hmem : (c', C') ∈ Pairs1 := by simp [Pairs1, hCC']
      have hle := hP1min (c', C') hmem
      have hlt := Finset.card_lt_card hss
      dsimp only at hle; omega
  -- Pick a second cut-component pair `(c₂, C₂)` disjoint from `C₁` of minimum cardinality.
  have hc₁_cut : ¬ (H.induce {w : W | w ≠ c₁}).Connected := by
    intro hconn1
    obtain ⟨u₁, hu₁⟩ := hP1mem.2.1
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    have hu₁ne : u₁ ≠ c₁ := fun h => hP1mem.1 (h ▸ hu₁)
    obtain ⟨p⟩ := hconn1 ⟨u₁, hu₁ne⟩ ⟨w₁, hw₁.1⟩
    have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
        x.1 ∈ C₁ → y.1 ∈ C₁ := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        intro hxC
        rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
        · exact ih hyC
        · exact absurd hyc y'.2
    exact hw₁.2 (hstay _ _ p hu₁)
  let Pairs2 : Finset (W × Finset W) :=
    Finset.univ.filter (fun p => IsCutComp H p.1 p.2 ∧ Disjoint p.2 C₁)
  have hP2ne : Pairs2.Nonempty := by
    obtain ⟨w₁, hw₁⟩ := hP1mem.2.2.1
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hw₁
    obtain ⟨C₀, hC₀, _, hC₀_iff⟩ := cutComp_of_cutVertex c₁ hc₁_cut w₁ hw₁.1
    have hdisj : Disjoint C₀ C₁ := by
      rw [Finset.disjoint_left]
      intro u hu0 hu1
      obtain ⟨huc, hreach⟩ := (hC₀_iff u).mp hu0
      obtain ⟨p⟩ := hreach.symm
      have hstay : ∀ x y : {w : W | w ≠ c₁}, (H.induce {w : W | w ≠ c₁}).Walk x y →
          x.1 ∈ C₁ → y.1 ∈ C₁ := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x' y' _ hxy _ ih =>
          intro hxC
          rcases hP1mem.2.2.2 x'.1 hxC y'.1 hxy with hyC | hyc
          · exact ih hyC
          · exact absurd hyc y'.2
      exact hw₁.2 (hstay _ _ p hu1)
    exact ⟨(c₁, C₀), by simp [Pairs2, hC₀, hdisj]⟩
  obtain ⟨⟨c₂, C₂⟩, hP2mem, hP2min⟩ := Finset.exists_min_image Pairs2 (fun p => p.2.card) hP2ne
  simp only [Pairs2, Finset.mem_filter, Finset.mem_univ, true_and] at hP2mem
  obtain ⟨hC₂_cc, hdisj21⟩ := hP2mem
  have hC₂_nocut : ∀ z ∈ C₂, (H.induce {w | w ≠ z}).Connected :=
    minimal_cutComp_no_cutVertex hHconn hC₂_cc fun c' C' hCC' hss => by
      have hdisj' : Disjoint C' C₁ := Finset.disjoint_of_subset_left hss.subset hdisj21
      have hmem : (c', C') ∈ Pairs2 := by simp [Pairs2, hCC', hdisj']
      have hle := hP2min (c', C') hmem
      have hlt := Finset.card_lt_card hss
      dsimp only at hle; omega
  have hc₁_not_C₂ : c₁ ∉ C₂ := fun h => hc₁_cut (hC₂_nocut c₁ h)
  -- Each of `C₁, C₂` contains a neighbour of `a` in `G` (by 2-connectivity of `G`).
  have hex_adj_a : ∀ c C, IsCutComp H c C → ∃ u ∈ C, G.Adj a u.1 := by
    intro c C hCC
    by_contra hno
    push Not at hno
    obtain ⟨u₀, hu₀⟩ := hCC.2.1
    have hu₀ne : u₀.1 ≠ c.1 := fun h => hCC.1 (Subtype.ext h ▸ hu₀)
    have hane : a ≠ c.1 := c.2.symm
    obtain ⟨p⟩ := (h2conn c.1) ⟨u₀.1, hu₀ne⟩ ⟨a, hane⟩
    have hstay : ∀ x y : {v : V | v ≠ c.1}, (G.induce {v : V | v ≠ c.1}).Walk x y →
        (∃ hxa : x.1 ≠ a, (⟨x.1, hxa⟩ : W) ∈ C) →
        (∃ hya : y.1 ≠ a, (⟨y.1, hya⟩ : W) ∈ C) := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' y' _ hxy _ ih =>
        rintro ⟨hxa, hxC⟩
        have hya : y'.1 ≠ a := fun h => hno ⟨x'.1, hxa⟩ hxC (h ▸ hxy.symm)
        have hHad : H.Adj ⟨x'.1, hxa⟩ ⟨y'.1, hya⟩ := hxy
        rcases hCC.2.2.2 _ hxC _ hHad with hyC | hyc
        · exact ih ⟨hya, hyC⟩
        · exact absurd (congrArg Subtype.val hyc) y'.2
    obtain ⟨haa, _⟩ := hstay _ _ p ⟨u₀.2, hu₀⟩
    exact haa rfl
  obtain ⟨x, hxC₁, hax⟩ := hex_adj_a c₁ C₁ hP1mem
  obtain ⟨z, hzC₂, haz⟩ := hex_adj_a c₂ C₂ hC₂_cc
  have hxz : x ≠ z := fun h => Finset.disjoint_left.mp hdisj21 (h ▸ hzC₂) hxC₁
  have hxz_val : x.1 ≠ z.1 := fun h => hxz (Subtype.ext h)
  have hnot_adj : ¬ G.Adj x.1 z.1 := by
    intro hadj
    rcases hP1mem.2.2.2 x hxC₁ z hadj with hz1 | hzc1
    · exact Finset.disjoint_left.mp hdisj21 hzC₂ hz1
    · exact hc₁_not_C₂ (hzc1 ▸ hzC₂)
  -- Show `H - {x, z}` is connected (every `w ∈ W \ {x, z}` reaches `c₁`).
  have hc₁x : c₁ ≠ x := fun h => hP1mem.1 (h ▸ hxC₁)
  have hc₁z : c₁ ≠ z := fun h => hc₁_not_C₂ (h ▸ hzC₂)
  have hH_xz_reach : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
      (H.induce {u : W | u ≠ x ∧ u ≠ z}).Reachable ⟨w, hwx, hwz⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
    intro w hwx hwz
    by_cases hwC₁ : w ∈ C₁
    · -- Walk in `H - x` from `w ∈ C₁` to `c₁` stays in `C₁ ∪ {c₁}`, hence avoids `z`.
      obtain ⟨p⟩ := (hC₁_nocut x hxC₁) ⟨w, hwx⟩ ⟨c₁, hc₁x⟩
      have hne_z_of_in : ∀ t : W, (t ∈ C₁ ∨ t = c₁) → t ≠ z := by
        intro t ht htz
        rcases ht with h1 | h1
        · exact Finset.disjoint_left.mp hdisj21 hzC₂ (htz ▸ h1)
        · exact hc₁z (h1.symm.trans htz)
      have aux : ∀ u v : {t : W | t ≠ x}, (q : (H.induce {t : W | t ≠ x}).Walk u v) →
          v = ⟨c₁, hc₁x⟩ → (hu : u.1 ∈ C₁ ∨ u.1 = c₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, u.2, hne_z_of_in u.1 hu⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, u.2, hne_z_of_in u.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have huC : u'.1 ∈ C₁ := hu.resolve_right huc
            have hv : v'.1 ∈ C₁ ∨ v'.1 = c₁ := hP1mem.2.2.2 u'.1 huC v'.1 huv
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, u'.2, hne_z_of_in u'.1 hu⟩ ⟨v'.1, v'.2, hne_z_of_in v'.1 hv⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwx⟩ ⟨c₁, hc₁x⟩ p rfl (Or.inl hwC₁)
    · -- Walk in `H - z` from `w ∉ C₁` to `c₁` never enters `C₁` before hitting `c₁`, hence avoids `x`.
      obtain ⟨p⟩ := (hC₂_nocut z hzC₂) ⟨w, hwz⟩ ⟨c₁, hc₁z⟩
      have hne_x_of_out : ∀ t : W, t ∉ C₁ → t ≠ x := fun t ht htx => ht (htx ▸ hxC₁)
      have aux : ∀ u v : {t : W | t ≠ z}, (q : (H.induce {t : W | t ≠ z}).Walk u v) →
          v = ⟨c₁, hc₁z⟩ → (hu : u.1 ∉ C₁) →
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Reachable
            ⟨u.1, hne_x_of_out u.1 hu, u.2⟩ ⟨c₁, hc₁x, hc₁z⟩ := by
        intro u v q
        induction q with
        | @nil u =>
          intro hv hu
          have huc : u.1 = c₁ := congrArg Subtype.val hv
          have hsub : (⟨u.1, hne_x_of_out u.1 hu, u.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
              ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
          rw [hsub]
        | @cons u' v' w' huv rest ih =>
          intro hw' hu
          by_cases huc : u'.1 = c₁
          · have hsub : (⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ : {t : W | t ≠ x ∧ t ≠ z}) =
                ⟨c₁, hc₁x, hc₁z⟩ := Subtype.ext huc
            rw [hsub]
          · have hv : v'.1 ∉ C₁ := by
              intro hvC
              rcases hP1mem.2.2.2 v'.1 hvC u'.1 huv.symm with huC | rfl
              · exact hu huC
              · exact huc rfl
            exact (Adj.reachable (show (H.induce {t : W | t ≠ x ∧ t ≠ z}).Adj
              ⟨u'.1, hne_x_of_out u'.1 hu, u'.2⟩ ⟨v'.1, hne_x_of_out v'.1 hv, v'.2⟩ from huv)).trans
              (ih hw' hv)
      exact aux ⟨w, hwz⟩ ⟨c₁, hc₁z⟩ p rfl hwC₁
  -- Lift connectedness from `H - {x, z}` to `G - {x.1, z.1}` using `deg(a) = 4 > 2`.
  refine ⟨a, x.1, z.1, hxz_val, hax, haz, hnot_adj, ?_⟩
  have hc₁_mem : c₁.1 ≠ x.1 ∧ c₁.1 ≠ z.1 :=
    ⟨fun h => hc₁x (Subtype.ext h), fun h => hc₁z (Subtype.ext h)⟩
  have hne_Gxz : Nonempty {v : V | v ≠ x.1 ∧ v ≠ z.1} := ⟨⟨c₁.1, hc₁_mem⟩⟩
  have hreach_c₁ : ∀ v : {v : V | v ≠ x.1 ∧ v ≠ z.1},
      (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable v ⟨c₁.1, hc₁_mem⟩ := by
    have hlift : ∀ w : W, (hwx : w ≠ x) → (hwz : w ≠ z) →
        (G.induce {v : V | v ≠ x.1 ∧ v ≠ z.1}).Reachable
          ⟨w.1, fun h => hwx (Subtype.ext h), fun h => hwz (Subtype.ext h)⟩ ⟨c₁.1, hc₁_mem⟩ := by
      intro w hwx hwz
      obtain ⟨p⟩ := hH_xz_reach w hwx hwz
      have aux : ∀ u v : {t : W | t ≠ x ∧ t ≠ z},
          (H.induce {t : W | t ≠ x ∧ t ≠ z}).Walk u v →
          (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Reachable
            ⟨u.1.1, fun h => u.2.1 (Subtype.ext h), fun h => u.2.2 (Subtype.ext h)⟩
            ⟨v.1.1, fun h => v.2.1 (Subtype.ext h), fun h => v.2.2 (Subtype.ext h)⟩ := by
        intro u v q
        induction q with
        | nil => exact Reachable.refl _
        | @cons u' v' _ huv _ ih =>
          have hGadj : G.Adj u'.1.1 v'.1.1 := by simpa [hH] using huv
          exact (Adj.reachable (show (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
            ⟨u'.1.1, fun h => u'.2.1 (Subtype.ext h), fun h => u'.2.2 (Subtype.ext h)⟩
            ⟨v'.1.1, fun h => v'.2.1 (Subtype.ext h), fun h => v'.2.2 (Subtype.ext h)⟩
            from hGadj)).trans ih
      exact aux _ _ p
    intro ⟨v, hvx, hvz⟩
    by_cases hva : v = a
    · subst hva
      have hex_nb : ∃ u, G.Adj v u ∧ u ≠ x.1 ∧ u ≠ z.1 := by
        by_contra hno
        push Not at hno
        have hsub : Finset.univ.filter (G.Adj v) ⊆ {x.1, z.1} := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          by_cases h1 : u = x.1
          · simp [h1]
          · simp [hno u hu h1]
        have h1 := (Finset.card_le_card hsub).trans Finset.card_le_two
        have h4 := hreg v; rw [dg_eq_card] at h4
        omega
      obtain ⟨u, hvu, hux, huz⟩ := hex_nb
      have hua : u ≠ v := (G.ne_of_adj hvu).symm
      have hstep : (G.induce {t : V | t ≠ x.1 ∧ t ≠ z.1}).Adj
          ⟨v, hvx, hvz⟩ ⟨u, hux, huz⟩ := hvu
      exact (Adj.reachable hstep).trans
        (hlift ⟨u, hua⟩ (fun h => hux (congrArg Subtype.val h))
          (fun h => huz (congrArg Subtype.val h)))
    · exact hlift ⟨v, hva⟩ (fun h => hvx (congrArg Subtype.val h))
        (fun h => hvz (congrArg Subtype.val h))
  exact ⟨fun u v => (hreach_c₁ u).trans (hreach_c₁ v).symm⟩

/-- Brooks' theorem for connected `4`-regular graphs on at least `6` vertices. -/
private theorem brooks_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hreg : ∀ v, dg G v = 4) :
    ∃ c : V → ℕ, (∀ v, c v < 4) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  by_cases h2conn : ∀ x : V, (G.induce {v | v ≠ x}).Connected
  · obtain ⟨y, x, z, hxz, hyx, hyz, hnot_adj, hconn_xz⟩ :=
      exists_good_cherry G hconn hcard hreg h2conn
    set T : Finset V := (Finset.univ.erase x).erase z with hT
    have hyx' : y ≠ x := G.ne_of_adj hyx
    have hyz' : y ≠ z := G.ne_of_adj hyz
    have hyT : y ∈ T := Finset.mem_erase.mpr ⟨hyz', Finset.mem_erase.mpr ⟨hyx', Finset.mem_univ _⟩⟩
    have hT_eq : (T : Set V) = {v : V | v ≠ x ∧ v ≠ z} := by
      ext v; simp [hT]
    have hreachT : ∀ v (hv : v ∈ T), (G.induce (T : Set V)).Reachable ⟨y, hyT⟩ ⟨v, hv⟩ := by
      intro v hv
      have hv' : v ≠ x ∧ v ≠ z := by
        have h1 : v ∈ (T : Set V) := hv
        rw [hT_eq] at h1; exact h1
      have hy' : y ≠ x ∧ y ≠ z := ⟨hyx', hyz'⟩
      obtain ⟨p⟩ := hconn_xz ⟨y, hy'⟩ ⟨v, hv'⟩
      have hQ : ∀ t ∈ p.support, t.1 ∈ (T : Set V) := fun t _ => by
        rw [hT_eq]; exact t.2
      exact induce_reachable_of_walk p hQ
    have hc₀ : ∀ u ∉ T, ∀ v ∉ T, G.Adj u v → (0 : ℕ) ≠ 0 := by
      intro u hu v hv huv
      exfalso
      have hu' : u = x ∨ u = z := by
        by_contra h; push Not at h
        exact hu (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
      have hv' : v = x ∨ v = z := by
        by_contra h; push Not at h
        exact hv (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩)
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact G.loopless.irrefl _ huv
      · exact hnot_adj huv
      · exact hnot_adj huv.symm
      · exact G.loopless.irrefl _ huv
    obtain ⟨c, hc_out, hc_lt, hc_prop⟩ := color_connected_to_root G y T.card T rfl hyT hreachT
      (fun v _ _ => (hreg v).le) (fun _ => 0) hc₀
    have hxT : x ∉ T := by simp [hT]
    have hzT : z ∉ T := by simp [hT]
    have hcx : c x = 0 := hc_out x hxT
    have hcz : c z = 0 := hc_out z hzT
    set Ny := Finset.univ.filter (G.Adj y) with hNy
    have himg_eq : (Ny.erase z).image c = Ny.image c := by
      apply Finset.Subset.antisymm
      · exact Finset.image_subset_image (Finset.erase_subset z Ny)
      · intro k hk
        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
        by_cases hvz : v = z
        · subst hvz
          exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxz, by simp [hNy, hyx]⟩,
            hcx.trans hcz.symm⟩
        · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvz, hv⟩, rfl⟩
    have hforb : ((Ny.image c).filter (· < 4)).card < 4 := by
      have h1 : ((Ny.image c).filter (· < 4)).card ≤ ((Ny.erase z).image c).card := by
        rw [← himg_eq]; exact Finset.card_filter_le _ _
      have h2 := h1.trans (Finset.card_image_le (s := Ny.erase z) (f := c))
      have hmz : z ∈ Ny := by simp [hNy, hyz]
      rw [Finset.card_erase_of_mem hmz] at h2
      have h4 := hreg y; rw [dg_eq_card, ← hNy] at h4
      omega
    obtain ⟨col, hcol4, hcol_not⟩ := exists_avoid4 (Ny.image c) hforb
    have hcol_ne : ∀ v, G.Adj y v → col ≠ c v := by
      intro v hv h
      exact hcol_not (Finset.mem_image.mpr ⟨v, by simp [hNy, hv], h.symm⟩)
    refine ⟨Function.update c y col, ?_, ?_⟩
    · intro v
      by_cases hvy : v = y
      · subst hvy; simp [hcol4]
      · simp only [Function.update_of_ne hvy]
        by_cases hvT : v ∈ T
        · exact hc_lt v hvT hvy
        · rw [hc_out v hvT]; omega
    · intro u v huv
      by_cases hu : u = y <;> by_cases hv : v = y
      · subst hu; subst hv; exact absurd huv (G.loopless.irrefl _)
      · subst hu; simp only [Function.update_self, Function.update_of_ne hv]; exact hcol_ne v huv
      · subst hv; simp only [Function.update_self, Function.update_of_ne hu]
        exact (hcol_ne u huv.symm).symm
      · simp only [Function.update_of_ne hu, Function.update_of_ne hv]
        exact hc_prop u v huv hu hv
  · push Not at h2conn
    obtain ⟨x, hcut⟩ := h2conn
    exact brooks_four_cut_vertex G hconn hreg x hcut

/-- Unified Step 4: for any subset `U` of vertices in a connected `4`-regular graph on `N ≥ 6`
vertices, `G[U]` is properly `4`-vertex-colourable. -/
private theorem four_color_subset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (hcard : 6 ≤ Fintype.card V)
    (hreg : ∀ v, dg G v = 4) (U : Set V) :
    ∃ c : V → ℕ, (∀ v ∈ U, c v < 4) ∧ ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → c u ≠ c v := by
  by_cases hproper : ∃ w : V, w ∉ U
  · exact four_color_proper_subset G hconn hreg U hproper
  · obtain ⟨c, hc_lt, hc_prop⟩ := brooks_four G hconn hcard hreg
    exact ⟨c, fun v _ => hc_lt v, fun u _ v _ huv => hc_prop u v huv⟩

end VertexFourColoring

-- ============================================================================
-- Section 5: 6-total colouring of connected 4-regular graphs on N ≥ 6 vertices
-- ============================================================================

section FourRegularTotal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every connected `4`-regular finite simple graph on at least `6` vertices admits a `6`-total
colouring. -/
private theorem four_regular_total_col (G : SimpleGraph V) (hconn : G.Connected)
    (hcard : 6 ≤ Fintype.card V) (hreg : ∀ v, dg G v = 4) :
    ∃ (cv : V → Fin 6) (ce : G.edgeSet → Fin 6), IsTotalColoring G cv ce := by
  classical
  obtain ⟨M₄, M₅, hM₄, hM₅, hdisj, hcov, hind4, hind5⟩ := exists_good_matchings G hreg
  let U : Set V := {v : V | (∃ e ∈ M₄, v ∈ e) ∧ (∃ e ∈ M₅, v ∈ e)}
  obtain ⟨c4, hc4_lt, hc4_prop⟩ := four_color_subset G hconn hcard hreg U
  let b : V → ℕ := fun v =>
    if ¬ (∃ e ∈ M₄, v ∈ e) then 4
    else if ¬ (∃ e ∈ M₅, v ∈ e) then 5
    else c4 v
  have hb6 : ∀ v, b v < 6 := by
    intro v; dsimp only [b]
    by_cases h4 : ∃ e ∈ M₄, v ∈ e
    · rw [if_neg (not_not.mpr h4)]
      by_cases h5 : ∃ e ∈ M₅, v ∈ e
      · rw [if_neg (not_not.mpr h5)]
        have := hc4_lt v ⟨h4, h5⟩; omega
      · rw [if_pos h5]; omega
    · rw [if_pos h4]; omega
  set H := G.deleteEdges ((M₄ ∪ M₅ : Finset (Sym2 V)) : Set (Sym2 V)) with hH
  have adjH : ∀ x y, H.Adj x y ↔ G.Adj x y ∧ s(x, y) ∉ M₄ ∧ s(x, y) ∉ M₅ := by
    intro x y
    simp only [hH, deleteEdges_adj, Finset.mem_coe, Finset.mem_union, not_or]
  have hb : ∀ z, dg H z + ind4 (b z) ≤ 3 := by
    intro z
    by_cases hz4 : ∃ e ∈ M₄, z ∈ e
    · by_cases hz5 : ∃ e ∈ M₅, z ∈ e
      · obtain ⟨e4, he4, hze4⟩ := hz4
        obtain ⟨e5, he5, hze5⟩ := hz5
        obtain ⟨w4, rfl⟩ := Sym2.mem_iff_exists.mp hze4
        obtain ⟨w5, rfl⟩ := Sym2.mem_iff_exists.mp hze5
        have hzw4 : G.Adj z w4 := hM₄.1 _ he4
        have hzw5 : G.Adj z w5 := hM₅.1 _ he5
        have hwne : w4 ≠ w5 := fun h =>
          Finset.disjoint_left.mp hdisj he4 (h ▸ he5)
        have hlt := dg_erase_two (show H ≤ G from deleteEdges_le _) hzw4 hzw5 hwne
          (fun h => ((adjH z w4).mp h).2.1 he4) (fun h => ((adjH z w5).mp h).2.2 he5)
        have h4 := hreg z
        have hi := ind4_le (b z)
        omega
      · obtain ⟨e4, he4, hze4⟩ := hz4
        obtain ⟨w4, rfl⟩ := Sym2.mem_iff_exists.mp hze4
        have hzw4 : G.Adj z w4 := hM₄.1 _ he4
        have hlt := dg_erase_one (show H ≤ G from deleteEdges_le _) hzw4
          (fun h => ((adjH z w4).mp h).2.1 he4)
        have hz4' : ∃ e ∈ M₄, z ∈ e := ⟨s(z, w4), he4, Sym2.mem_mk_left _ _⟩
        have hi : ind4 (b z) = 0 := by
          simp only [ind4, b, if_neg (not_not.mpr hz4'), if_pos hz5]
          decide
        have h4 := hreg z
        omega
    · have hz5 : ∃ e ∈ M₅, z ∈ e := (hcov z).resolve_left hz4
      obtain ⟨e5, he5, hze5⟩ := hz5
      obtain ⟨w5, rfl⟩ := Sym2.mem_iff_exists.mp hze5
      have hzw5 : G.Adj z w5 := hM₅.1 _ he5
      have hlt := dg_erase_one (show H ≤ G from deleteEdges_le _) hzw5
        (fun h => ((adjH z w5).mp h).2.2 he5)
      have hi : ind4 (b z) = 0 := by
        simp only [ind4, b, if_pos hz4]
        decide
      have h4 := hreg z
      omega
  obtain ⟨φ, hφ1, hφ2⟩ := lem2_four (em H) H rfl b hb
  have hφ4 : ∀ e : G.edgeSet, (e : Sym2 V) ∉ M₄ → (e : Sym2 V) ∉ M₅ → φ e.1 < 4 := by
    rintro ⟨e, he⟩ h4 h5
    induction e using Sym2.ind with
    | _ x y => exact (hφ1 x y ((adjH x y).mpr ⟨he, h4, h5⟩)).1
  let ecol : Sym2 V → ℕ := fun e => if e ∈ M₄ then 4 else if e ∈ M₅ then 5 else φ e
  have he6 : ∀ e : G.edgeSet, ecol e.1 < 6 := by
    intro e; dsimp only [ecol]
    split_ifs with h4 h5
    · omega
    · omega
    · have := hφ4 e h4 h5; omega
  refine ⟨fun v => ⟨b v, hb6 v⟩, fun e => ⟨ecol e.1, he6 e⟩, ?_, ?_, ?_⟩
  · intro u v huv hcol
    have h' : b u = b v := congrArg Fin.val hcol
    dsimp only [b] at h'
    by_cases hu4 : ∃ e ∈ M₄, u ∈ e <;> by_cases hv4 : ∃ e ∈ M₄, v ∈ e
    · rw [if_neg (not_not.mpr hu4), if_neg (not_not.mpr hv4)] at h'
      by_cases hu5 : ∃ e ∈ M₅, u ∈ e <;> by_cases hv5 : ∃ e ∈ M₅, v ∈ e
      · rw [if_neg (not_not.mpr hu5), if_neg (not_not.mpr hv5)] at h'
        exact hc4_prop u ⟨hu4, hu5⟩ v ⟨hv4, hv5⟩ huv h'
      · rw [if_neg (not_not.mpr hu5), if_pos hv5] at h'
        have := hc4_lt u ⟨hu4, hu5⟩; omega
      · rw [if_pos hu5, if_neg (not_not.mpr hv5)] at h'
        have := hc4_lt v ⟨hv4, hv5⟩; omega
      · rcases hind5 u v huv with h | h
        · exact hu5 h
        · exact hv5 h
    · rw [if_neg (not_not.mpr hu4), if_pos hv4] at h'
      by_cases hu5 : ∃ e ∈ M₅, u ∈ e
      · rw [if_neg (not_not.mpr hu5)] at h'
        have := hc4_lt u ⟨hu4, hu5⟩; omega
      · rw [if_pos hu5] at h'; omega
    · rw [if_pos hu4, if_neg (not_not.mpr hv4)] at h'
      by_cases hv5 : ∃ e ∈ M₅, v ∈ e
      · rw [if_neg (not_not.mpr hv5)] at h'
        have := hc4_lt v ⟨hv4, hv5⟩; omega
      · rw [if_pos hv5] at h'; omega
    · rcases hind4 u v huv with h | h
      · exact hu4 h
      · exact hv4 h
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ hcol
    have h' : ecol e = ecol f := congrArg Fin.val hcol
    have hef' : e ≠ f := fun h => hef (Subtype.ext h)
    dsimp only [ecol] at h'
    by_cases he4 : e ∈ M₄ <;> by_cases hf4 : f ∈ M₄
    · exact hef' (hM₄.2 e he4 f hf4 v hve hvf)
    · rw [if_pos he4, if_neg hf4] at h'
      split_ifs at h' with hf5
      · omega
      · have := hφ4 ⟨f, hf⟩ hf4 hf5; dsimp only at this; omega
    · rw [if_neg he4, if_pos hf4] at h'
      split_ifs at h' with he5
      · omega
      · have := hφ4 ⟨e, he⟩ he4 he5; dsimp only at this; omega
    · rw [if_neg he4, if_neg hf4] at h'
      by_cases he5 : e ∈ M₅ <;> by_cases hf5 : f ∈ M₅
      · exact hef' (hM₅.2 e he5 f hf5 v hve hvf)
      · rw [if_pos he5, if_neg hf5] at h'
        have := hφ4 ⟨f, hf⟩ hf4 hf5; dsimp only at this; omega
      · rw [if_neg he5, if_pos hf5] at h'
        have := hφ4 ⟨e, he⟩ he4 he5; dsimp only at this; omega
      · rw [if_neg he5, if_neg hf5] at h'
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
        have hyw : y ≠ w := fun h => hef' (by rw [h])
        exact hφ2 v y w ((adjH v y).mpr ⟨he, he4, he5⟩) ((adjH v w).mpr ⟨hf, hf4, hf5⟩) hyw h'
  · rintro ⟨e, he⟩ v hve hcol
    have h' : ecol e = b v := congrArg Fin.val hcol
    dsimp only [ecol] at h'
    by_cases he4 : e ∈ M₄
    · rw [if_pos he4] at h'
      have hv4 : ∃ e' ∈ M₄, v ∈ e' := ⟨e, he4, hve⟩
      dsimp only [b] at h'
      rw [if_neg (not_not.mpr hv4)] at h'
      by_cases hv5 : ∃ e' ∈ M₅, v ∈ e'
      · rw [if_neg (not_not.mpr hv5)] at h'
        have := hc4_lt v ⟨hv4, hv5⟩; omega
      · rw [if_pos hv5] at h'; omega
    · rw [if_neg he4] at h'
      by_cases he5 : e ∈ M₅
      · rw [if_pos he5] at h'
        have hv5 : ∃ e' ∈ M₅, v ∈ e' := ⟨e, he5, hve⟩
        dsimp only [b] at h'
        by_cases hv4 : ∃ e' ∈ M₄, v ∈ e'
        · rw [if_neg (not_not.mpr hv4), if_neg (not_not.mpr hv5)] at h'
          have := hc4_lt v ⟨hv4, hv5⟩; omega
        · rw [if_pos hv4] at h'; omega
      · rw [if_neg he5] at h'
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hve
        exact (hφ1 v y ((adjH v y).mpr ⟨he, he4, he5⟩)).2 h'

end FourRegularTotal

-- ============================================================================
-- Section 6: `K₅`, 4-regularizing double cover, and `OMA.solution`
-- ============================================================================

section ReductionToFourRegular

/-- Explicit `5`-total colouring (cast into `Fin 6`) for any simple graph on `Fin 5`. -/
private lemma fin5_total_col (G : SimpleGraph (Fin 5)) :
    ∃ (cv : Fin 5 → Fin 6) (ce : G.edgeSet → Fin 6), IsTotalColoring G cv ce := by
  let cv : Fin 5 → Fin 6 := fun v => ⟨(2 * v.val) % 5, by omega⟩
  let ce : G.edgeSet → Fin 6 := fun e =>
    Sym2.lift ⟨fun u v : Fin 5 => (⟨(u.val + v.val) % 5, by omega⟩ : Fin 6),
      fun u v => by apply Fin.ext; dsimp only; rw [Nat.add_comm]⟩ e.1
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v huv hcol
    have hne : u.val ≠ v.val := fun h => G.ne_of_adj huv (Fin.ext h)
    have hval : (2 * u.val) % 5 = (2 * v.val) % 5 := congrArg Fin.val hcol
    omega
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨v, hve, hvf⟩ hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have huw : u.val ≠ w.val := fun h =>
      hef (Subtype.ext (congrArg (fun t => s(v, t)) (Fin.ext h)))
    have hval : (v.val + u.val) % 5 = (v.val + w.val) % 5 := congrArg Fin.val hcol
    omega
  · rintro ⟨e, he⟩ v hve hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hvu : v.val ≠ u.val := fun h => G.ne_of_adj he (Fin.ext h)
    have hval : (v.val + u.val) % 5 = (2 * v.val) % 5 := congrArg Fin.val hcol
    omega

/-- Simple double cover linking twins of degree `3` to turn a `3 ≤ δ, Δ = 4` graph into a
connected `4`-regular graph on `2 n` vertices. -/
private def doubleCover {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => G.Adj u v
    | Sum.inl u, Sum.inr v => u = v ∧ G.degree u = 3
    | Sum.inr u, Sum.inl v => u = v ∧ G.degree u = 3
  symm := ⟨by
    rintro (u | u) (v | v) h
    · exact h.symm
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact ⟨h.1.symm, h.1 ▸ h.2⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | u) h
    · exact G.loopless.irrefl u h
    · exact G.loopless.irrefl u h⟩

private lemma dg_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    dg G v = G.degree v := by
  rw [dg_eq_card, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

private lemma doubleCover_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) {v₀ : Fin n} (hv₀ : G.degree v₀ = 3) :
    (doubleCover G).Connected := by
  have hne : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl v₀⟩
  have hlift_l : ∀ u v : Fin n, (doubleCover G).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      exact (Adj.reachable (show (doubleCover G).Adj (Sum.inl a) (Sum.inl b) from hab)).trans ih
  have hlift_r : ∀ u v : Fin n, (doubleCover G).Reachable (Sum.inr u) (Sum.inr v) := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      exact (Adj.reachable (show (doubleCover G).Adj (Sum.inr a) (Sum.inr b) from hab)).trans ih
  have hbridge : (doubleCover G).Reachable (Sum.inl v₀) (Sum.inr v₀) :=
    Adj.reachable (show (doubleCover G).Adj (Sum.inl v₀) (Sum.inr v₀) from ⟨rfl, hv₀⟩)
  refine ⟨fun x y => ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl v => exact hlift_l u v
    | inr v => exact ((hlift_l u v₀).trans hbridge).trans (hlift_r v₀ v)
  | inr u =>
    cases y with
    | inl v => exact ((hlift_r u v₀).trans hbridge.symm).trans (hlift_l v₀ v)
    | inr v => exact hlift_r u v

private lemma doubleCover_regular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v : Fin n, 3 ≤ G.degree v ∧ G.degree v ≤ 4) :
    ∀ x : Fin n ⊕ Fin n, dg (doubleCover G) x = 4 := by
  classical
  rintro (u | u)
  · rw [dg_eq_card]
    let A : Finset (Fin n ⊕ Fin n) := (Finset.univ.filter (G.Adj u)).image Sum.inl
    let B : Finset (Fin n ⊕ Fin n) := if G.degree u = 3 then {Sum.inr u} else ∅
    have heq : Finset.univ.filter ((doubleCover G).Adj (Sum.inl u)) = A ∪ B := by
      ext (v | v)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Sum.inl.injEq, exists_eq_right, A, B]
        change G.Adj u v ↔ G.Adj u v ∨ Sum.inl v ∈ (if G.degree u = 3 then {Sum.inr u} else ∅)
        split_ifs <;> simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or, A, B]
        change (u = v ∧ G.degree u = 3) ↔ Sum.inr v ∈ (if G.degree u = 3 then {Sum.inr u} else ∅)
        split_ifs with h3 <;> simp [h3, eq_comm]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨w, _, rfl⟩
      dsimp only [B] at hxB
      split_ifs at hxB <;> simp at hxB
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective, ← dg_eq_card, dg_eq_degree]
    have ⟨hlo, hhi⟩ := hdeg u
    dsimp only [B]
    split_ifs <;> simp <;> omega
  · rw [dg_eq_card]
    let A : Finset (Fin n ⊕ Fin n) := (Finset.univ.filter (G.Adj u)).image Sum.inr
    let B : Finset (Fin n ⊕ Fin n) := if G.degree u = 3 then {Sum.inl u} else ∅
    have heq : Finset.univ.filter ((doubleCover G).Adj (Sum.inr u)) = A ∪ B := by
      ext (v | v)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or, A, B]
        change (u = v ∧ G.degree u = 3) ↔ Sum.inl v ∈ (if G.degree u = 3 then {Sum.inl u} else ∅)
        split_ifs with h3 <;> simp [h3, eq_comm]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Sum.inr.injEq, exists_eq_right, A, B]
        change G.Adj u v ↔ G.Adj u v ∨ Sum.inr v ∈ (if G.degree u = 3 then {Sum.inl u} else ∅)
        split_ifs <;> simp
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxA with ⟨w, _, rfl⟩
      dsimp only [B] at hxB
      split_ifs at hxB <;> simp at hxB
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inr_injective, ← dg_eq_card, dg_eq_degree]
    have ⟨hlo, hhi⟩ := hdeg u
    dsimp only [B]
    split_ifs <;> simp <;> omega

private lemma doubleCover_pullback {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ∃ (cv : Fin n ⊕ Fin n → Fin 6) (ce : (doubleCover G).edgeSet → Fin 6),
      IsTotalColoring (doubleCover G) cv ce) :
    ∃ (cv : Fin n → Fin 6) (ce : G.edgeSet → Fin 6), IsTotalColoring G cv ce := by
  obtain ⟨cv', ce', h1, h2, h3⟩ := h
  have hmap : ∀ e : G.edgeSet, Sym2.map Sum.inl e.1 ∈ (doubleCover G).edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact he
  refine ⟨fun v => cv' (Sum.inl v), fun e => ce' ⟨Sym2.map Sum.inl e.1, hmap e⟩, ?_, ?_, ?_⟩
  · intro u v huv
    exact h1 (Sum.inl u) (Sum.inl v) huv
  · rintro e f hef ⟨v, hve, hvf⟩
    refine h2 ⟨Sym2.map Sum.inl e.1, hmap e⟩ ⟨Sym2.map Sum.inl f.1, hmap f⟩ ?_ ?_
    · intro heq
      apply hef
      apply Subtype.ext
      exact Sym2.map.injective Sum.inl_injective (congrArg Subtype.val heq)
    · exact ⟨Sum.inl v, Sym2.mem_map.mpr ⟨v, hve, rfl⟩, Sym2.mem_map.mpr ⟨v, hvf, rfl⟩⟩
  · intro e v hve
    exact h3 ⟨Sym2.map Sum.inl e.1, hmap e⟩ (Sum.inl v) (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)

end ReductionToFourRegular

end OMA.BehzadDeltaFour

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H1_R1.H2 := by
  intro n G _ hconn hmin hmax
  have hne : Nonempty (Fin n) := hconn.nonempty
  obtain ⟨v_max, hv_max⟩ := G.exists_maximal_degree_vertex
  have hn5 : 5 ≤ n := by
    have hlt := G.degree_lt_card_verts v_max
    rw [Fintype.card_fin, ← hv_max, hmax] at hlt
    omega
  by_cases h5 : n = 5
  · subst h5
    exact OMA.BehzadDeltaFour.fin5_total_col G
  · have hdeg : ∀ v : Fin n, 3 ≤ G.degree v ∧ G.degree v ≤ 4 := fun v =>
      ⟨hmin.trans (G.minDegree_le_degree v), (G.degree_le_maxDegree v).trans hmax.le⟩
    by_cases hreg : ∀ v : Fin n, G.degree v = 4
    · exact OMA.BehzadDeltaFour.four_regular_total_col G hconn
        (by rw [Fintype.card_fin]; omega)
        (fun v => by rw [OMA.BehzadDeltaFour.dg_eq_degree, hreg v])
    · push Not at hreg
      obtain ⟨v₀, hv₀ne⟩ := hreg
      have hv₀ : G.degree v₀ = 3 := by have := hdeg v₀; omega
      exact OMA.BehzadDeltaFour.doubleCover_pullback G
        (OMA.BehzadDeltaFour.four_regular_total_col (OMA.BehzadDeltaFour.doubleCover G)
          (OMA.BehzadDeltaFour.doubleCover_connected G hconn hv₀)
          (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
          (OMA.BehzadDeltaFour.doubleCover_regular G hdeg))
