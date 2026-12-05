import OMAStatements.S_oeis_a126235

/-!
# Proof of OEIS A126235 (minimum codeword length of Huffman codes for frequencies 1, ..., n)

For n >= 2 and every tie-breaking rule, the shortest codeword has length
floor(log_2(2(n+1)/3)) = 1 + floor(log_2(floor((n+1)/3))).

Proof outline.
1. Track each tree of the forest only by its pair (weight, shortest codeword length): Huffman steps
   on trees project to steps on these pairs (`PStep`).
2. Forced phase: the first steps are forced (the two lightest trees are always unique): leaves
   3i+1 and 3i+2 merge into a node of weight 6i+3, then leaf 3i+3 merges with the node of weight
   3i+3. When the leaves run out, floor((n+1)/3) nodes remain, each with a leaf as a child
   (shortest length 1), and all their weights lie in an interval [m, 2m).
3. Near-equal phase (`phase2`): if all trees have the same shortest length c and weights in
   [m, 2m), every Huffman completion has shortest length c + floor(log_2 r), r the number of trees.
-/



namespace A126235Proof
open OMA.S_oeis_a126235 OMA.S_oeis_a126235.CodeTree

abbrev P := ℕ × ℕ

/-- Huffman's step on profiles (weight, shortest codeword length). -/
inductive PStep : Multiset P → Multiset P → Prop
  | merge (G : Multiset P) (p q : P) (hp : ∀ g ∈ G, p.1 ≤ g.1) (hq : ∀ g ∈ G, q.1 ≤ g.1) :
      PStep (p ::ₘ q ::ₘ G) ((p.1 + q.1, min p.2 q.2 + 1) ::ₘ G)

def prof (F : Multiset CodeTree) : Multiset P :=
  F.map (fun t => (t.weight, t.minCodewordLength))

lemma prof_step {F F' : Multiset CodeTree} (h : HuffmanStep F F') : PStep (prof F) (prof F') := by
  cases h with
  | merge F a b ha hb =>
    have := PStep.merge (prof F) (a.weight, a.minCodewordLength) (b.weight, b.minCodewordLength)
      (by simpa [prof] using ha) (by simpa [prof] using hb)
    simpa [prof, weight, minCodewordLength, Multiset.singleton_add] using this

lemma prof_rtg {F F' : Multiset CodeTree} (h : Relation.ReflTransGen HuffmanStep F F') :
    Relation.ReflTransGen PStep (prof F) (prof F') := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (prof_step h)

lemma log2_two_mul_add (b e : ℕ) (hb : 1 ≤ b) (he : e < 2) :
    Nat.log 2 (2 * b + e) = Nat.log 2 b + 1 := by
  rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega)]
  congr 2; omega

lemma not_step_zero (X : Multiset P) : ¬ PStep 0 X := by
  intro h; generalize hS : (0 : Multiset P) = S at h
  cases h; exact absurd hS.symm (Multiset.cons_ne_zero)

/-- Phase 2: near-equal weights. A-elements have shortest length c and weight in [m, 2m),
B-elements have shortest length c+1 and weight in [2m, 4m). -/
theorem phase2 : ∀ (N : ℕ) (A B : Multiset P) (c m : ℕ) (z : P),
    3 * (A + B).card + B.card = N →
    (∀ a ∈ A, a.2 = c ∧ m ≤ a.1 ∧ a.1 < 2 * m) →
    (∀ b ∈ B, b.2 = c + 1 ∧ 2 * m ≤ b.1 ∧ b.1 < 4 * m) →
    Relation.ReflTransGen PStep (A + B) {z} →
    z.2 = c + Nat.log 2 (A.card + 2 * B.card) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro A B c m z hN hA hB hr
  by_cases hA0 : A = 0
  · subst hA0
    have hB0 : B ≠ 0 := by
      rintro rfl
      rcases Relation.ReflTransGen.cases_head hr with h | ⟨X, hs, -⟩
      · simp at h
      · exact not_step_zero X (by simpa using hs)
    have hBc : 1 ≤ B.card := Multiset.card_pos.mpr hB0
    have := ih (3 * B.card) (by simp at hN; omega) B 0 (c + 1) (2 * m) z (by simp)
      (fun b hb => by obtain ⟨h1, h2, h3⟩ := hB b hb; exact ⟨h1, h2, by omega⟩)
      (by simp) (by simpa using hr)
    simp only [Multiset.card_zero, mul_zero, add_zero, zero_add] at this ⊢
    rw [this, show 2 * B.card = 2 * B.card + 0 by rfl, log2_two_mul_add _ _ hBc (by norm_num)]
    omega
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨X, hs, hr'⟩
  · -- A + B = {z}
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_add, Multiset.card_singleton] at hc
    have hAc : 1 ≤ A.card := Multiset.card_pos.mpr hA0
    have hBc : B.card = 0 := by omega
    rw [Multiset.card_eq_zero] at hBc; subst hBc
    have hz : z ∈ A := by simp [show A = {z} by simpa using h]
    rw [(hA z hz).1]; simp [show A.card = 1 by omega]
  · -- one Huffman step
    generalize hS : A + B = S at hs
    cases hs with
    | merge G p q hp hq =>
    set lo : P → Prop := fun x => x.1 < 2 * m with hlo
    have hAf : A = (p ::ₘ q ::ₘ G).filter lo := by
      rw [← hS, Multiset.filter_add, Multiset.filter_eq_self.mpr (fun a ha => (hA a ha).2.2),
        Multiset.filter_eq_nil.mpr (fun b hb => by simp [hlo]; exact (hB b hb).2.1), add_zero]
    have hBf : B = (p ::ₘ q ::ₘ G).filter (fun x => ¬ lo x) := by
      rw [← hS, Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun a ha => by
          simp [hlo]; exact (hA a ha).2.2),
        Multiset.filter_eq_self.mpr (fun b hb => by simp [hlo]; exact (hB b hb).2.1), zero_add]
    have hGsplit : G.filter lo + G.filter (fun x => ¬ lo x) = G := Multiset.filter_add_not _ _
    by_cases hpl : lo p <;> by_cases hql : lo q
    · -- both low: merged node joins B
      have hpA : p ∈ A := by rw [hAf]; simp [hpl]
      have hqA : q ∈ A := by rw [hAf]; simp [hql]
      rw [Multiset.filter_cons_of_pos _ hpl, Multiset.filter_cons_of_pos _ hql] at hAf
      rw [Multiset.filter_cons_of_neg _ (by simpa using hpl),
        Multiset.filter_cons_of_neg _ (by simpa using hql)] at hBf
      set A' := G.filter lo
      set B' := (p.1 + q.1, min p.2 q.2 + 1) ::ₘ G.filter (fun x => ¬ lo x)
      have hX : (p.1 + q.1, min p.2 q.2 + 1) ::ₘ G = A' + B' := by
        conv_lhs => rw [← hGsplit]
        simp [A', B', Multiset.add_cons]
      have hcA : A.card = A'.card + 2 := by rw [hAf]; simp
      have hcB : B'.card = B.card + 1 := by rw [hBf]; simp [B']
      obtain ⟨hp2, hp1, hp1'⟩ := hA p hpA
      obtain ⟨hq2, hq1, hq1'⟩ := hA q hqA
      have := ih (3 * (A' + B').card + B'.card) (by
          have e1 := Multiset.card_add A B; have e2 := Multiset.card_add A' B'; omega)
        A' B' c m z rfl
        (fun a ha => hA a (by rw [hAf]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ha)))
        (by
          intro b hb
          rcases Multiset.mem_cons.mp hb with rfl | hb
          · refine ⟨?_, ?_, ?_⟩ <;> simp only [hp2, hq2, min_self] <;> omega
          · exact hB b (by rw [hBf]; exact hb))
        (by rw [← hX]; exact hr')
      rw [this, hcA, hcB]; congr 2; omega
    · -- p low, q high
      have hGlo : ∀ g ∈ G, ¬ lo g := fun g hg hgl => hql (lt_of_le_of_lt (hq g hg) hgl)
      rw [Multiset.filter_cons_of_pos _ hpl, Multiset.filter_cons_of_neg _ hql,
        Multiset.filter_eq_nil.mpr hGlo] at hAf
      rw [Multiset.filter_cons_of_neg _ (by simpa using hpl),
        Multiset.filter_cons_of_pos _ (by simpa using hql),
        Multiset.filter_eq_self.mpr hGlo] at hBf
      obtain ⟨hp2, hp1, hp1'⟩ := hA p (by rw [hAf]; simp)
      obtain ⟨hq2, hq1, hq1'⟩ := hB q (by rw [hBf]; simp)
      have hGB : ∀ g ∈ G, g ∈ B := fun g hg => by rw [hBf]; exact Multiset.mem_cons_of_mem hg
      have := ih (3 * ((p.1 + q.1, min p.2 q.2 + 1) ::ₘ G + 0).card + (0 : Multiset P).card)
        (by rw [← hN, hS, hBf]; simp; omega)
        ((p.1 + q.1, min p.2 q.2 + 1) ::ₘ G) 0 (c + 1) q.1 z rfl
        (by
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha
          · simp only [hp2, hq2]; refine ⟨by omega, by omega, by omega⟩
          · obtain ⟨h1, h2, h3⟩ := hB a (hGB a ha); exact ⟨h1, hq a ha, by omega⟩)
        (by simp) (by simpa using hr')
      rw [this, hAf, hBf]; simp only [Multiset.card_cons, Multiset.card_zero]
      rw [show 0 + 1 + 2 * (G.card + 1) = 2 * (G.card + 1) + 1 by omega,
        log2_two_mul_add _ _ (by omega) (by norm_num)]
      simp; omega
    · -- p high, q low
      have hGlo : ∀ g ∈ G, ¬ lo g := fun g hg hgl => hpl (lt_of_le_of_lt (hp g hg) hgl)
      rw [Multiset.filter_cons_of_neg _ hpl, Multiset.filter_cons_of_pos _ hql,
        Multiset.filter_eq_nil.mpr hGlo] at hAf
      rw [Multiset.filter_cons_of_pos _ (by simpa using hpl),
        Multiset.filter_cons_of_neg _ (by simpa using hql),
        Multiset.filter_eq_self.mpr hGlo] at hBf
      obtain ⟨hq2, hq1, hq1'⟩ := hA q (by rw [hAf]; simp)
      obtain ⟨hp2, hp1, hp1'⟩ := hB p (by rw [hBf]; simp)
      have hGB : ∀ g ∈ G, g ∈ B := fun g hg => by rw [hBf]; exact Multiset.mem_cons_of_mem hg
      have := ih (3 * ((p.1 + q.1, min p.2 q.2 + 1) ::ₘ G + 0).card + (0 : Multiset P).card)
        (by rw [← hN, hS, hBf]; simp; omega)
        ((p.1 + q.1, min p.2 q.2 + 1) ::ₘ G) 0 (c + 1) p.1 z rfl
        (by
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha
          · simp only [hp2, hq2]; refine ⟨by omega, by omega, by omega⟩
          · obtain ⟨h1, h2, h3⟩ := hB a (hGB a ha); exact ⟨h1, hp a ha, by omega⟩)
        (by simp) (by simpa using hr')
      rw [this, hAf, hBf]; simp only [Multiset.card_cons, Multiset.card_zero]
      rw [show 0 + 1 + 2 * (G.card + 1) = 2 * (G.card + 1) + 1 by omega,
        log2_two_mul_add _ _ (by omega) (by norm_num)]
      simp; omega
    · -- both high: then A would be empty
      exfalso; apply hA0
      rw [hAf, Multiset.filter_cons_of_neg _ hpl, Multiset.filter_cons_of_neg _ hql,
        Multiset.filter_eq_nil.mpr (fun g hg hgl => hpl (lt_of_le_of_lt (hp g hg) hgl))]

end A126235Proof

namespace A126235Proof
open OMA.S_oeis_a126235 OMA.S_oeis_a126235.CodeTree

/-- Leaves s, s+1, ..., s+len-1 (shortest length 0). -/
def leaves (s len : ℕ) : Multiset P := ((List.range' s len).map (fun k => ((k, 0) : P)) : List P)
/-- Nodes of weight 3j for j = s, ..., s+len-1 (shortest length 1). -/
def nodes (s len : ℕ) : Multiset P := ((List.range' s len).map (fun j => ((3 * j, 1) : P)) : List P)

lemma mem_leaves {x : P} {s len : ℕ} : x ∈ leaves s len → s ≤ x.1 ∧ x.1 < s + len ∧ x.2 = 0 := by
  simp only [leaves, Multiset.mem_coe, List.mem_map, List.mem_range'_1]
  rintro ⟨k, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2, rfl⟩

lemma mem_nodes {x : P} {s len : ℕ} : x ∈ nodes s len → ∃ j, s ≤ j ∧ j < s + len ∧ x = (3 * j, 1) := by
  simp only [nodes, Multiset.mem_coe, List.mem_map, List.mem_range'_1]
  rintro ⟨j, ⟨h1, h2⟩, rfl⟩; exact ⟨j, h1, h2, rfl⟩

lemma card_leaves (s len : ℕ) : (leaves s len).card = len := by simp [leaves]
lemma card_nodes (s len : ℕ) : (nodes s len).card = len := by simp [nodes]

lemma leaves_succ (s len : ℕ) : leaves s (len + 1) = (s, 0) ::ₘ leaves (s + 1) len := by
  simp [leaves, List.range'_succ]
lemma nodes_succ (s len : ℕ) : nodes s (len + 1) = (3 * s, 1) ::ₘ nodes (s + 1) len := by
  simp [nodes, List.range'_succ]
lemma nodes_concat (s len : ℕ) : nodes s (len + 1) = (3 * (s + len), 1) ::ₘ nodes s len := by
  simp only [nodes, List.range'_concat, List.map_append, ← Multiset.coe_add, List.map_cons,
    List.map_nil, one_mul]
  rw [add_comm]; rfl

/-- A step whose two lightest trees are forced. -/
lemma forced {X : Multiset P} (u v : P) (R : Multiset P)
    (hR : ∀ r ∈ R, u.1 < r.1 ∧ v.1 < r.1) (h : PStep (u ::ₘ v ::ₘ R) X) :
    X = (u.1 + v.1, min u.2 v.2 + 1) ::ₘ R := by
  generalize hS : u ::ₘ v ::ₘ R = S at h
  cases h with
  | merge G p q hp hq =>
  set lo : P → Prop := fun x => x.1 ≤ max u.1 v.1 with hlodef
  have hRlo : ∀ r ∈ R, ¬ lo r := fun r hr => by
    have := hR r hr; simp only [hlodef, not_le]; omega
  have hfS : (p ::ₘ q ::ₘ G).filter lo = u ::ₘ v ::ₘ 0 := by
    rw [← hS, Multiset.filter_cons_of_pos _ (by simp [hlodef]),
      Multiset.filter_cons_of_pos _ (by simp [hlodef]), Multiset.filter_eq_nil.mpr hRlo]
  have hnS : (p ::ₘ q ::ₘ G).filter (fun x => ¬ lo x) = R := by
    rw [← hS, Multiset.filter_cons_of_neg _ (by simp [hlodef]),
      Multiset.filter_cons_of_neg _ (by simp [hlodef]), Multiset.filter_eq_self.mpr hRlo]
  have hpl : lo p := by
    by_contra hpl
    have hG : ∀ g ∈ G, ¬ lo g := fun g hg hg' => hpl (le_trans (hp g hg) hg')
    rw [Multiset.filter_cons_of_neg _ hpl] at hfS
    by_cases hql : lo q
    · rw [Multiset.filter_cons_of_pos _ hql, Multiset.filter_eq_nil.mpr hG] at hfS
      have := congrArg Multiset.card hfS; simp at this
    · rw [Multiset.filter_cons_of_neg _ hql, Multiset.filter_eq_nil.mpr hG] at hfS
      have := congrArg Multiset.card hfS; simp at this
  have hql : lo q := by
    by_contra hql
    have hG : ∀ g ∈ G, ¬ lo g := fun g hg hg' => hql (le_trans (hq g hg) hg')
    rw [Multiset.filter_cons_of_pos _ hpl, Multiset.filter_cons_of_neg _ hql,
      Multiset.filter_eq_nil.mpr hG] at hfS
    have := congrArg Multiset.card hfS; simp at this
  rw [Multiset.filter_cons_of_pos _ hpl, Multiset.filter_cons_of_pos _ hql] at hfS
  rw [Multiset.filter_cons_of_neg _ (by simpa using hpl),
    Multiset.filter_cons_of_neg _ (by simpa using hql)] at hnS
  have hG0 : G.filter lo = 0 := by
    have := congrArg Multiset.card hfS
    simp only [Multiset.card_cons, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.mp (by omega)
  have hGR : G = R := by
    rw [← hnS, ← Multiset.filter_add_not lo G, hG0, zero_add, Multiset.filter_filter]
    congr 1; ext x; simp
  rw [hG0] at hfS
  rw [hGR]
  congr 1
  rcases Multiset.cons_eq_cons.1 hfS with ⟨rfl, h2⟩ | ⟨-, cs, h1, h2⟩
  · rw [Multiset.cons_inj_left] at h2; rw [h2]
  · have hc : cs = 0 := by
      have := congrArg Multiset.card h1
      simp only [Multiset.card_cons, Multiset.card_zero] at this
      exact Multiset.card_eq_zero.mp (by omega)
    rw [hc] at h1 h2
    rw [Multiset.cons_inj_left] at h1 h2; rw [h1, ← h2, add_comm, min_comm]

lemma stepE (i L : ℕ) {X : Multiset P}
    (h : PStep (leaves (3 * i + 1) (L + 2) + nodes (i + 1) i) X) :
    X = leaves (3 * i + 3) L + nodes (i + 1) (i + 1) := by
  rw [leaves_succ, leaves_succ, Multiset.cons_add, Multiset.cons_add] at h
  have := forced _ _ _ (fun r hr => by
    rcases Multiset.mem_add.mp hr with hr | hr
    · have := mem_leaves hr; simp only; omega
    · obtain ⟨j, h1, h2, rfl⟩ := mem_nodes hr; simp only; omega) h
  rw [this, nodes_concat, Multiset.add_cons]
  congr 2 <;> simp only <;> omega

lemma stepO (i L : ℕ) {X : Multiset P}
    (h : PStep (leaves (3 * i + 3) (L + 1) + nodes (i + 1) (i + 1)) X) :
    X = leaves (3 * i + 4) L + nodes (i + 2) (i + 1) := by
  rw [leaves_succ, nodes_succ, Multiset.cons_add, Multiset.add_cons] at h
  have := forced _ _ _ (fun r hr => by
    rcases Multiset.mem_add.mp hr with hr | hr
    · have := mem_leaves hr; simp only; omega
    · obtain ⟨j, h1, h2, rfl⟩ := mem_nodes hr; simp only; omega) h
  rw [this, nodes_concat, Multiset.add_cons]
  congr 2 <;> simp only <;> omega

lemma walk {S S' : Multiset P} {z : P} (h : Relation.ReflTransGen PStep S {z})
    (hc : 2 ≤ S.card) (hf : ∀ X, PStep S X → X = S') : Relation.ReflTransGen PStep S' {z} := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨X, hs, hr⟩
  · rw [h] at hc; simp at hc
  · rwa [← hf X hs]

/-- State after 2i forced steps. -/
def E (n i : ℕ) : Multiset P := leaves (3 * i + 1) (n - 3 * i) + nodes (i + 1) i

lemma reachE (n : ℕ) {z : P} (h0 : Relation.ReflTransGen PStep (E n 0) {z}) :
    ∀ i, 3 * i ≤ n → Relation.ReflTransGen PStep (E n i) {z} := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    obtain ⟨L, hL⟩ : ∃ L, n - 3 * i = L + 3 := ⟨n - 3 * i - 3, by omega⟩
    have h1 := ih (by omega)
    rw [E, hL, show L + 3 = (L + 1) + 2 by omega] at h1
    have h2 := walk h1 (by simp only [Multiset.card_add, card_leaves, card_nodes]; omega)
      (fun X hX => stepE i (L + 1) hX)
    have h3 := walk h2 (by simp only [Multiset.card_add, card_leaves, card_nodes]; omega)
      (fun X hX => stepO i L hX)
    rw [E, show 3 * (i + 1) + 1 = 3 * i + 4 by ring, show n - 3 * (i + 1) = L by omega]
    exact h3

lemma prof_initial (n : ℕ) : prof (initialForest n) = E n 0 := by
  have : (Finset.Icc 1 n).val = ((List.range' 1 n : List ℕ) : Multiset ℕ) := by
    simp [Finset.Icc, LocallyFiniteOrder.finsetIcc]
  simp [prof, initialForest, E, leaves, nodes, this]
  exact .refl _

lemma phase2_nodes (s len c : ℕ) (m : ℕ) (hm1 : m ≤ 3 * s) (hm2 : 3 * (s + len) < 2 * m + 3)
    (a : P) (ha : a ∈ nodes s len) : a.2 = 1 ∧ m ≤ a.1 ∧ a.1 < 2 * m := by
  obtain ⟨j, h1, h2, rfl⟩ := mem_nodes ha
  refine ⟨rfl, ?_, ?_⟩ <;> dsimp only <;> omega

theorem minlen (n : ℕ) (hn : 2 ≤ n) (T : CodeTree) (hT : IsHuffmanTree n T) :
    T.minCodewordLength = 1 + Nat.log 2 ((n + 1) / 3) := by
  have h0 : Relation.ReflTransGen PStep (E n 0) {(T.weight, T.minCodewordLength)} := by
    have := prof_rtg hT; rwa [prof_initial, show prof {T} = {(T.weight, T.minCodewordLength)} by
      simp [prof]] at this
  obtain ⟨k, hk | hk | hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  · have hE := reachE n h0 k (by omega)
    rw [E, show n - 3 * k = 0 by omega] at hE
    have := phase2 _ (nodes (k + 1) k) 0 1 (3 * k + 3) _ rfl
      (fun a ha => phase2_nodes _ _ 1 _ (by omega) (by omega) a ha) (by simp)
      (by simpa [leaves] using hE)
    simp only [card_nodes, Multiset.card_zero, mul_zero, add_zero] at this
    rw [this]; congr 2; omega
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hE := reachE n h0 (k' + 1) (by omega)
    rw [E, show n - 3 * (k' + 1) = 0 + 1 by omega, leaves_succ, nodes_succ, Multiset.cons_add,
      Multiset.add_cons] at hE
    have hc2 : 2 ≤ Multiset.card ((3 * (k' + 1) + 1, 0) ::ₘ (3 * (k' + 1 + 1), 1) ::ₘ
        (leaves (3 * (k' + 1) + 1 + 1) 0 + nodes (k' + 1 + 1 + 1) k') : Multiset P) := by
      simp only [Multiset.card_cons]; omega
    have hE2 := walk hE hc2 (fun X hX => forced _ _ _ (fun r hr => by
      rcases Multiset.mem_add.mp hr with hr | hr
      · have := mem_leaves hr; simp [card_leaves] at this; omega
      · obtain ⟨j, h1, h2, rfl⟩ := mem_nodes hr; simp only; omega) hX)
    simp only [leaves, List.range'_zero, List.map_nil, Multiset.coe_nil, zero_add] at hE2
    have := phase2 _ (((3 * (k' + 1) + 1 + 3 * (k' + 1 + 1), min 0 1 + 1) : P) ::ₘ
        nodes (k' + 1 + 1 + 1) k') 0 1 (3 * k' + 7) _ rfl
      (fun a ha => by
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · simp only; omega
        · exact phase2_nodes _ _ 1 _ (by omega) (by omega) a ha) (by simp)
      (by simpa using hE2)
    simp only [Multiset.card_cons, card_nodes, Multiset.card_zero, mul_zero, add_zero] at this
    rw [this]; congr 2; omega
  · have hE := reachE n h0 k (by omega)
    rw [E, show n - 3 * k = 0 + 2 by omega] at hE
    have hE2 := walk hE (by simp only [Multiset.card_add, card_leaves, card_nodes]; omega)
      (fun X hX => stepE k 0 hX)
    have := phase2 _ (nodes (k + 1) (k + 1)) 0 1 (3 * k + 3) _ rfl
      (fun a ha => phase2_nodes _ _ 1 _ (by omega) (by omega) a ha) (by simp)
      (by simpa [leaves] using hE2)
    simp only [card_nodes, Multiset.card_zero, mul_zero, add_zero] at this
    rw [this]; congr 2; omega

end A126235Proof

namespace A126235Proof
open OMA.S_oeis_a126235 OMA.S_oeis_a126235.CodeTree

lemma exists_tree : ∀ (N : ℕ) (F : Multiset CodeTree), F.card = N + 1 →
    ∃ T, Relation.ReflTransGen HuffmanStep F {T} := by
  classical
  intro N
  induction N with
  | zero =>
    intro F hF
    obtain ⟨T, rfl⟩ := Multiset.card_eq_one.mp hF
    exact ⟨T, .refl⟩
  | succ N ih =>
    intro F hF
    have hF0 : F ≠ 0 := fun h => by simp [h] at hF
    obtain ⟨a, ha, hamin⟩ := Multiset.exists_min_image CodeTree.weight hF0
    have hF1 : (F.erase a).card = N + 1 := by simp [Multiset.card_erase_of_mem ha, hF]
    have hF10 : F.erase a ≠ 0 := fun h => by simp [h] at hF1
    obtain ⟨b, hb, hbmin⟩ := Multiset.exists_min_image CodeTree.weight hF10
    have hFe : a ::ₘ b ::ₘ (F.erase a).erase b = F := by
      rw [Multiset.cons_erase hb, Multiset.cons_erase ha]
    have hstep : HuffmanStep F ({node a b} + (F.erase a).erase b) := by
      have := HuffmanStep.merge ((F.erase a).erase b) a b
        (fun t ht => hamin t (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase ht)))
        (fun t ht => hbmin t (Multiset.mem_of_mem_erase ht))
      rwa [hFe] at this
    obtain ⟨T, hT⟩ := ih ({node a b} + (F.erase a).erase b) (by
      simp [Multiset.card_erase_of_mem hb, hF1])
    exact ⟨T, Relation.ReflTransGen.head hstep hT⟩

lemma real_floor (n : ℕ) (hn : 2 ≤ n) :
    ⌊Real.logb 2 (2 * ((n : ℝ) + 1) / 3)⌋ = ((1 + Nat.log 2 ((n + 1) / 3) : ℕ) : ℤ) := by
  have hr : (2 * ((n : ℝ) + 1) / 3) = ((2 * (n + 1) : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by
    push_cast; ring
  have h1 : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1) / 3 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ (by norm_num)]; linarith
  have key := Real.floor_logb_natCast (b := 2) (r := 2 * ((n : ℝ) + 1) / 3) (by positivity)
  simp only [Nat.cast_ofNat] at key
  rw [key, Int.log_of_one_le_right _ h1, hr, Nat.floor_div_eq_div]
  congr 1
  obtain ⟨e, he, hq⟩ : ∃ e, e < 2 ∧ 2 * (n + 1) / 3 = 2 * ((n + 1) / 3) + e :=
    ⟨2 * (n + 1) / 3 - 2 * ((n + 1) / 3), by omega, by omega⟩
  rw [hq, log2_two_mul_add _ _ (by omega) he]; omega

theorem solution : ∀ n : ℕ, 2 ≤ n →
      (∃ T : CodeTree, IsHuffmanTree n T) ∧
      ∀ T : CodeTree, IsHuffmanTree n T →
        ((T.minCodewordLength : ℕ) : ℤ) = ⌊Real.logb 2 (2 * (n + 1) / 3)⌋ := by
  intro n hn
  refine ⟨?_, fun T hT => ?_⟩
  · exact exists_tree (n - 1) (initialForest n) (by simp [initialForest]; omega)
  · rw [minlen n hn T hT, real_floor n hn]

end A126235Proof


theorem OMA.solution : type_of% @OMA.S_oeis_a126235.main := by
  exact A126235Proof.solution
