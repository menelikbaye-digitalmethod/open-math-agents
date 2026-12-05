import FormalConjectures.ErdosProblems.«628»

/-!
# Erdős Problem 628 for graphs with independence number two

The Erdős–Lovász Tihany conjecture for graphs `G` with independence number `2` (Balogh,
Kostochka, Prince and Stiebitz, 2009): if `χ(G) = k`, `G` has no `K_k`, and `a + b = k + 1` with
`a, b ≥ 2`, then the vertex set splits into two parts inducing subgraphs of chromatic number at
least `a` and at least `b`.

We work with colourings `c : V → ℕ` of finite vertex sets `W`, and `chi G W` is the least number
of colours used on `W`. Colour classes have at most two vertices, so a colouring is a matching of
the complement graph. `main_split` proves by strong induction on `W`: if `W` has no clique of size
`chi G W`, then `W` splits for all `a, b ≥ 2` with `a + b ≤ chi G W + 1`.

* If deleting some vertex does not lower `chi`, use induction. Otherwise `W` is vertex critical:
  every vertex is a singleton class of some optimal colouring. Call two vertices *linked* if one
  optimal colouring makes both of them singleton classes. Linked vertices are adjacent
  (`adj_of_linked`), and by Gallai's lemma, proved here by recolouring (`key_lemma`), a vertex
  linked to neither `u` nor `w` prevents `u` and `w` from being linked. Fix a vertex `u₀` and let
  `B` be the set of the other vertices linked to `u₀`.
* If `B` is nonempty, then `W` is the join of `W \ B` and `B`. One part has no clique of the size
  of its chromatic number and splits by induction, and the colours of the other part can be
  distributed freely (`join_step`).
* If `B` is empty, an optimal colouring has exactly one singleton class, so
  `|W| = 2 * chi G W - 1`, and counting gives the split (`big_split`): split off a clique of size
  `a` or `b`, or a vertex together with `2 * a - 3` of its neighbours.
-/

namespace Erdos628Alpha2

variable {V : Type*}

/-- `c` is a proper colouring of the subgraph of `G` induced on the finite vertex set `W`. -/
def Proper (G : SimpleGraph V) (W : Finset V) (c : V → ℕ) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → c p ≠ c q

/-- `v` is the only vertex of `W` carrying its colour. -/
def Single (W : Finset V) (c : V → ℕ) (v : V) : Prop :=
  ∀ p ∈ W, p ≠ v → c p ≠ c v

/-- No three distinct vertices are pairwise non-adjacent. -/
def NoIndep3 (G : SimpleGraph V) : Prop :=
  ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

theorem Proper.mono {G : SimpleGraph V} {S W : Finset V} {c : V → ℕ} (h : Proper G W c)
    (hS : S ⊆ W) : Proper G S c :=
  fun p hp q hq => h p (hS hp) q (hS hq)

/- ### The chromatic number of an induced subgraph -/

/-- The chromatic number of the subgraph of `G` induced on `W`: the least number of colours
used on `W` by a proper colouring. -/
noncomputable def chi (G : SimpleGraph V) (W : Finset V) : ℕ :=
  sInf {m : ℕ | ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = m}

theorem chi_le {G : SimpleGraph V} {W : Finset V} {c : V → ℕ} (h : Proper G W c) :
    chi G W ≤ (W.image c).card :=
  Nat.sInf_le ⟨c, h, rfl⟩

theorem chi_spec [Finite V] (G : SimpleGraph V) (W : Finset V) :
    ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = chi G W := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  have hne : {m : ℕ | ∃ c : V → ℕ, Proper G W c ∧ (W.image c).card = m}.Nonempty :=
    ⟨_, f, fun p _ q _ h e => G.ne_of_adj h (hf e), rfl⟩
  exact Nat.sInf_mem hne

theorem chi_mono [Finite V] {G : SimpleGraph V} {S W : Finset V} (h : S ⊆ W) :
    chi G S ≤ chi G W := by
  obtain ⟨c, hc, hcard⟩ := chi_spec G W
  calc chi G S ≤ (S.image c).card := chi_le (hc.mono h)
    _ ≤ (W.image c).card := Finset.card_le_card (Finset.image_subset_image h)
    _ = chi G W := hcard

theorem chi_empty (G : SimpleGraph V) : chi G ∅ = 0 := by
  have h : chi G ∅ ≤ ((∅ : Finset V).image fun _ => 0).card :=
    chi_le fun p hp => absurd hp (Finset.notMem_empty p)
  simpa using h

theorem chi_singleton_le (G : SimpleGraph V) (v : V) : chi G {v} ≤ 1 := by
  have h : chi G {v} ≤ (({v} : Finset V).image fun _ => 0).card :=
    chi_le fun p hp q hq hpq =>
      absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm)
        (G.ne_of_adj hpq)
  simpa using h

/-- A clique needs as many colours as it has vertices. -/
theorem card_le_chi_of_isClique [Finite V] {G : SimpleGraph V} {Q W : Finset V}
    (hQ : G.IsClique (Q : Set V)) (hQW : Q ⊆ W) : Q.card ≤ chi G W := by
  obtain ⟨c, hc, hcard⟩ := chi_spec G W
  have hinj : Set.InjOn c (Q : Set V) := fun p hp q hq e =>
    by_contra fun hne => hc p (hQW hp) q (hQW hq) (hQ hp hq hne) e
  calc Q.card = (Q.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (W.image c).card := Finset.card_le_card (Finset.image_subset_image hQW)
    _ = chi G W := hcard

/-- Three vertices of the same colour cannot be distinct. -/
theorem eq_or_eq_of_color_eq {G : SimpleGraph V} (hα : NoIndep3 G) {W : Finset V} {c : V → ℕ}
    (hc : Proper G W c) {p q r : V} (hp : p ∈ W) (hq : q ∈ W) (hr : r ∈ W) (hpq : p ≠ q)
    (e₁ : c q = c p) (e₂ : c r = c p) : r = p ∨ r = q := by
  by_contra hcon
  rw [not_or] at hcon
  rcases hα p q r hpq (Ne.symm hcon.1) (Ne.symm hcon.2) with h | h | h
  · exact hc p hp q hq h e₁.symm
  · exact hc p hp r hr h e₂.symm
  · exact hc q hq r hr h (e₁.trans e₂.symm)

/-- Colour classes have at most two vertices, so `|W| ≤ 2 χ(G[W])`. -/
theorem card_le_two_mul_chi [Finite V] {G : SimpleGraph V} (hα : NoIndep3 G) (W : Finset V) :
    W.card ≤ 2 * chi G W := by
  obtain ⟨c, hc, hcard⟩ := chi_spec G W
  rw [← hcard]
  refine Finset.card_le_mul_card_image W 2 fun γ _ => not_lt.1 fun hlt => ?_
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
  rw [Finset.mem_filter] at hx hy hz
  rcases eq_or_eq_of_color_eq hα hc hx.1 hy.1 hz.1 hxy (hy.2.trans hx.2.symm)
    (hz.2.trans hx.2.symm) with h | h
  · exact hxz h.symm
  · exact hyz h.symm

/-- The chromatic number is superadditive on completely joined vertex sets. -/
theorem chi_union_ge [Finite V] [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q) : chi G A + chi G B ≤ chi G (A ∪ B) := by
  obtain ⟨c, hc, hcard⟩ := chi_spec G (A ∪ B)
  have hdisj : Disjoint (A.image c) (B.image c) := by
    rw [Finset.disjoint_left]
    intro γ hA hB
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 hB
    exact hc p (Finset.mem_union_left _ hp) q (Finset.mem_union_right _ hq) (hAB p hp q hq)
      hq'.symm
  calc chi G A + chi G B ≤ (A.image c).card + (B.image c).card :=
        Nat.add_le_add (chi_le (hc.mono Finset.subset_union_left))
          (chi_le (hc.mono Finset.subset_union_right))
    _ = ((A ∪ B).image c).card := by
        rw [Finset.image_union, Finset.card_union_of_disjoint hdisj]
    _ = chi G (A ∪ B) := hcard

/-- The chromatic number is subadditive: colour `A` with even and `B \ A` with odd colours. -/
theorem chi_union_le [Finite V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    chi G (A ∪ B) ≤ chi G A + chi G B := by
  obtain ⟨c₁, h₁, e₁⟩ := chi_spec G A
  obtain ⟨c₂, h₂, e₂⟩ := chi_spec G B
  have hc : Proper G (A ∪ B) fun p => if p ∈ A then 2 * c₁ p else 2 * c₂ p + 1 := by
    intro p hp q hq hadj
    have := h₁ p
    have := h₂ p
    grind
  have himg : ((A ∪ B).image fun p => if p ∈ A then 2 * c₁ p else 2 * c₂ p + 1) ⊆
      (A.image c₁).image (fun n => 2 * n) ∪ (B.image c₂).image (fun n => 2 * n + 1) := by
    intro γ hγ
    simp only [Finset.mem_image, Finset.mem_union] at hγ ⊢
    grind
  calc chi G (A ∪ B) ≤ _ := chi_le hc
    _ ≤ _ := Finset.card_le_card himg
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (A.image c₁).card + (B.image c₂).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = chi G A + chi G B := by rw [e₁, e₂]

/-- Every value below the chromatic number is attained on a subset. -/
theorem exists_subset_chi_eq [Finite V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    ∀ i ≤ chi G A, ∃ S ⊆ A, chi G S = i := by
  induction A using Finset.induction_on with
  | empty =>
    intro i hi
    rw [chi_empty] at hi
    exact ⟨∅, subset_rfl, by rw [chi_empty]; omega⟩
  | insert v A _ ih =>
    intro i hi
    by_cases h : i ≤ chi G A
    · obtain ⟨S, hS, e⟩ := ih i h
      exact ⟨S, hS.trans (Finset.subset_insert _ _), e⟩
    · refine ⟨insert v A, subset_rfl, ?_⟩
      have h1 := chi_union_le G {v} A
      have h2 := chi_singleton_le G v
      rw [← Finset.insert_eq] at h1
      omega

/- ### Splittings -/

/-- `W` splits into two parts of chromatic numbers at least `a` and at least `b`. -/
def Splits [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (a b : ℕ) : Prop :=
  ∃ S ⊆ W, a ≤ chi G S ∧ b ≤ chi G (W \ S)

/-- The colours of any vertex set can be distributed freely over two parts. -/
theorem splits_general [Finite V] [DecidableEq V] (G : SimpleGraph V) (A : Finset V) {i : ℕ}
    (hi : i ≤ chi G A) : Splits G A i (chi G A - i) := by
  obtain ⟨S, hS, e⟩ := exists_subset_chi_eq G A i hi
  refine ⟨S, hS, e.ge, ?_⟩
  have h := chi_union_le G S (A \ S)
  rw [Finset.union_sdiff_of_subset hS] at h
  omega

/-- Splittings of two completely joined vertex sets add up. -/
theorem splits_join [Finite V] [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q) {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : Splits G A a₁ b₁) (h₂ : Splits G B a₂ b₂) : Splits G (A ∪ B) (a₁ + a₂) (b₁ + b₂) := by
  obtain ⟨S₁, hS₁, ha₁, hb₁⟩ := h₁
  obtain ⟨S₂, hS₂, ha₂, hb₂⟩ := h₂
  have hdisj : ∀ p ∈ A, p ∉ B := fun p hpA hpB => G.irrefl (hAB p hpA p hpB)
  refine ⟨S₁ ∪ S₂, Finset.union_subset_union hS₁ hS₂, ?_, ?_⟩
  · have := chi_union_ge (G := G) (A := S₁) (B := S₂) fun p hp q hq =>
      hAB p (hS₁ hp) q (hS₂ hq)
    omega
  · have h1 := chi_union_ge (G := G) (A := A \ S₁) (B := B \ S₂) fun p hp q hq =>
      hAB p (Finset.mem_sdiff.1 hp).1 q (Finset.mem_sdiff.1 hq).1
    have h2 : (A \ S₁) ∪ (B \ S₂) ⊆ (A ∪ B) \ (S₁ ∪ S₂) := by grind
    have h3 := chi_mono (G := G) h2
    omega

/-- If `W` is the join of `A` and `B`, and `B` splits in every admissible way, then so does
`W`. -/
theorem join_step [Finite V] [DecidableEq V] {G : SimpleGraph V} {A B : Finset V}
    (hAB : ∀ p ∈ A, ∀ q ∈ B, G.Adj p q)
    (hB : ∀ a b, 2 ≤ a → 2 ≤ b → a + b ≤ chi G B + 1 → Splits G B a b) (hB3 : 3 ≤ chi G B)
    {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ chi G A + chi G B + 1) :
    Splits G (A ∪ B) a b := by
  obtain ⟨i, hi⟩ : ∃ i, i = min (a - 2) (chi G A) := ⟨_, rfl⟩
  have h₁ := splits_general G A (i := i) (by omega)
  have h₂ := hB (a - i) (chi G B + 1 - (a - i)) (by omega) (by omega) (by omega)
  obtain ⟨S, hS, h1, h2⟩ := splits_join hAB h₁ h₂
  exact ⟨S, hS, by omega, by omega⟩

/-- A nonempty vertex set without a clique of the size of its chromatic number has chromatic
number at least three. -/
theorem three_le_chi [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    (hne : W.Nonempty) (hcl : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < chi G W) :
    3 ≤ chi G W := by
  obtain ⟨q, hq⟩ := hne
  have h1 := hcl {q} (Finset.singleton_subset_iff.2 hq) (by simp)
  rw [Finset.card_singleton] at h1
  by_contra hlt
  have hprop : Proper G W fun _ => 0 := by
    intro x hx y hy hxy
    have h2 := hcl {x, y} (by simp [Finset.insert_subset_iff, hx, hy]) (by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => hxy)
    rw [Finset.card_pair (G.ne_of_adj hxy)] at h2
    omega
  have h3 := chi_le hprop
  rw [Finset.image_const ⟨q, hq⟩, Finset.card_singleton] at h3
  omega

/-- A vertex set with at least `2 k - 1` vertices splits for all `a + b ≤ k + 1`: the
non-neighbours `N` of a vertex `x` form a clique, so either `b` of them are split off, or `x`
together with `2 * a - 3` of its neighbours is. -/
theorem big_split [Finite V] [DecidableEq V] {G : SimpleGraph V} (hα : NoIndep3 G)
    (W : Finset V) (k a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a + b ≤ k + 1)
    (hW : 2 * k ≤ W.card + 1) : Splits G W a b := by
  classical
  obtain ⟨x, hx⟩ : W.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨N, hN⟩ : ∃ N : Finset V, ∀ y, y ∈ N ↔ y ∈ W ∧ y ≠ x ∧ ¬G.Adj x y :=
    ⟨W.filter fun y => y ≠ x ∧ ¬G.Adj x y, fun y => Finset.mem_filter⟩
  have hNW : N ⊆ W := fun y hy => ((hN y).1 hy).1
  have hNc : G.IsClique (N : Set V) := by
    intro y hy z hz hyz
    have := hα x y z
    grind
  by_cases hNb : b ≤ N.card
  · -- a clique `I` of `b` non-neighbours of `x`, and its complement
    obtain ⟨I, hI, hIcard⟩ := Finset.exists_subset_card_eq hNb
    have hIW : I ⊆ W := hI.trans hNW
    have h1 := card_le_chi_of_isClique (hNc.subset (Finset.coe_subset.2 hI)) (subset_refl I)
    have h2 := card_le_two_mul_chi hα (W \ I)
    have h3 := Finset.card_sdiff_of_subset hIW
    exact ⟨W \ I, Finset.sdiff_subset, by omega, by rw [Finset.sdiff_sdiff_eq_self hIW]; omega⟩
  · -- `x` together with `2 * a - 3` of its neighbours, and the complement
    have hxR : x ∈ W \ N := by grind
    have hRcard := Finset.card_sdiff_of_subset hNW
    obtain ⟨S, hxS, hSR, hScard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.2 hxR) (n := 2 * a - 2)
      (by rw [Finset.card_singleton]; omega) (by omega)
    have hSW : S ⊆ W := hSR.trans Finset.sdiff_subset
    have hxS' : x ∈ S := hxS (Finset.mem_singleton_self x)
    have hjoin := chi_union_ge (G := G) (A := {x}) (B := S.erase x) (by
      intro p hp q hq
      have := hSR (Finset.mem_of_mem_erase hq)
      grind)
    rw [← Finset.insert_eq, Finset.insert_erase hxS'] at hjoin
    have h1 := card_le_chi_of_isClique (G := G) (Q := {x}) (W := {x}) (by simp) subset_rfl
    rw [Finset.card_singleton] at h1
    have h2 := card_le_two_mul_chi hα (S.erase x)
    have h3 := Finset.card_erase_of_mem hxS'
    have h4 := card_le_two_mul_chi hα (W \ S)
    have h5 := Finset.card_sdiff_of_subset hSW
    exact ⟨S, hSW, by omega, by omega⟩

/- ### Critical vertex sets: Gallai's lemma in the language of colourings -/

/-- The number of vertices plus the number of singleton colour classes is twice the number of
colours. Here `T` is the set of singleton classes. -/
theorem card_add_card_single {G : SimpleGraph V} (hα : NoIndep3 G) {W : Finset V} {c : V → ℕ}
    (hc : Proper G W c) {T : Finset V} (hT : ∀ v, v ∈ T ↔ v ∈ W ∧ Single W c v) :
    W.card + T.card = 2 * (W.image c).card := by
  classical
  have h2 : T.card = ∑ γ ∈ W.image c, (T.filter fun x => c x = γ).card :=
    Finset.card_eq_sum_card_fiberwise fun x hx =>
      Finset.mem_image_of_mem c ((hT x).1 hx).1
  rw [Finset.card_eq_sum_card_image c W, h2, ← Finset.sum_add_distrib, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hγ
  unfold Single at hT
  by_cases hs : Single W c p
  · -- the class of `p` is `{p}`
    unfold Single at hs
    have e1 : (W.filter fun x => c x = c p) = {p} := by ext x; grind
    have e2 : (T.filter fun x => c x = c p) = {p} := by ext x; grind
    rw [e1, e2, Finset.card_singleton]
  · -- the class of `p` is `{p, q}`, and neither vertex is a singleton class
    obtain ⟨q, hq, hqp, hcq⟩ : ∃ q ∈ W, q ≠ p ∧ c q = c p :=
      by_contra fun hcon => hs fun q hq hqp e => hcon ⟨q, hq, hqp, e⟩
    have key : ∀ x ∈ W, c x = c p → x = p ∨ x = q := fun x hx hcx =>
      eq_or_eq_of_color_eq hα hc hp hq hx (Ne.symm hqp) hcq hcx
    have e1 : (W.filter fun x => c x = c p) = {p, q} := by ext x; grind
    have e2 : (T.filter fun x => c x = c p) = ∅ := by ext x; grind
    rw [e1, e2, Finset.card_pair (Ne.symm hqp), Finset.card_empty]

/-- Recolouring one vertex `y` with a colour not used on its neighbours. -/
theorem proper_update [DecidableEq V] {G : SimpleGraph V} {W : Finset V} {c : V → ℕ} {y : V}
    {γ : ℕ} (hc : Proper G (W.erase y) c) (hγ : ∀ q ∈ W, G.Adj y q → c q ≠ γ) :
    Proper G W (Function.update c y γ) := by
  intro p hp q hq hpq
  have h1 := hc p
  have h2 := hpq.symm
  have h3 := G.ne_of_adj hpq
  simp only [Function.update_apply]
  grind

/-- `u` and `v` are singleton classes of one optimal colouring of `W`. -/
def Linked (G : SimpleGraph V) (W : Finset V) (u v : V) : Prop :=
  ∃ c, Proper G W c ∧ (W.image c).card ≤ chi G W ∧ Single W c u ∧ Single W c v

/-- If deleting `v` lowers the chromatic number, then `v` is a singleton class of some optimal
colouring: colour `W.erase v` optimally and give `v` a new colour. -/
theorem linked_self [Finite V] [DecidableEq V] {G : SimpleGraph V} {W : Finset V} {v : V}
    (hlt : chi G (W.erase v) < chi G W) : Linked G W v v := by
  obtain ⟨c₁, h₁, e₁⟩ := chi_spec G (W.erase v)
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset ((W.erase v).image c₁)
  have key : ∀ p ∈ W, p ≠ v → c₁ p ≠ γ := fun p hp hpv e =>
    hγ (e ▸ Finset.mem_image_of_mem c₁ (Finset.mem_erase.2 ⟨hpv, hp⟩))
  have hs : Single W (Function.update c₁ v γ) v := fun p hp hpv => by
    rw [Function.update_self, Function.update_of_ne hpv]
    exact key p hp hpv
  refine ⟨_, proper_update h₁ fun q hq hvq => key q hq (G.ne_of_adj hvq).symm, ?_, hs, hs⟩
  have hsub : W.image (Function.update c₁ v γ) ⊆ insert γ ((W.erase v).image c₁) := by
    intro δ hδ
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase,
      Function.update_apply] at hδ ⊢
    grind
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le γ ((W.erase v).image c₁)
  omega

/-- Linked vertices are adjacent: two non-adjacent singleton classes could be merged, saving a
colour. -/
theorem adj_of_linked [DecidableEq V] {G : SimpleGraph V} {W : Finset V} {u w : V}
    (hu : u ∈ W) (hw : w ∈ W) (huw : u ≠ w) (h : Linked G W u w) : G.Adj u w := by
  obtain ⟨c, hc, hk, su, sw⟩ := h
  by_contra hadj
  have hc' : Proper G W (Function.update c w (c u)) :=
    proper_update (hc.mono (Finset.erase_subset _ _)) fun q hq hwq =>
      su q hq fun e => hadj (e ▸ hwq.symm)
  have hsub : W.image (Function.update c w (c u)) ⊆ (W.image c).erase (c w) := by
    intro γ hγ
    unfold Single at su sw
    simp only [Finset.mem_image, Finset.mem_erase, Function.update_apply] at hγ ⊢
    grind
  have h1 := chi_le hc'
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_erase_of_mem (Finset.mem_image_of_mem c hw)
  have h4 : 0 < (W.image c).card := Finset.card_pos.2 ⟨c w, Finset.mem_image_of_mem c hw⟩
  omega

/-- The number of ordered pairs of distinct vertices of `W` which have the same colour both for
`c₀` and for `c`. -/
def agree [DecidableEq V] (W : Finset V) (c₀ c : V → ℕ) : ℕ :=
  ((W ×ˢ W).filter fun pq : V × V => pq.1 ≠ pq.2 ∧ c₀ pq.1 = c₀ pq.2 ∧ c pq.1 = c pq.2).card

/-- Gallai's lemma. In a vertex critical set, if `u ≠ w` are linked, then every vertex `v` is
linked to `u` or to `w`.

Otherwise take an optimal colouring `c₀` with singleton classes `u` and `w`, and an optimal
colouring `c` with singleton class `v` which agrees with `c₀` as much as possible. Neither `u`
nor `w` is a singleton class of `c`, and both colourings have the same number of singleton
classes, so `c` has a singleton class `x ≠ v` which shares its `c₀`-colour with another vertex
`y`. Recolouring `y` with the colour of `x` gives an optimal colouring with singleton class `v`
that agrees more with `c₀`. -/
theorem key_lemma [DecidableEq V] {G : SimpleGraph V} (hα : NoIndep3 G) {W : Finset V}
    (hcrit : ∀ v ∈ W, Linked G W v v) {u w v : V} (hu : u ∈ W) (hw : w ∈ W) (hv : v ∈ W)
    (huw : u ≠ w) (hl : Linked G W u w) : Linked G W u v ∨ Linked G W v w := by
  classical
  obtain ⟨c₀, h₀, hk₀, su, sw⟩ := hl
  by_contra hcon
  rw [not_or] at hcon
  have main : ∀ n c, Proper G W c → (W.image c).card ≤ chi G W → Single W c v →
      (W ×ˢ W).card - agree W c₀ c = n → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc hk sv hn
      have nu : ¬Single W c u := fun h => hcon.1 ⟨c, hc, hk, h, sv⟩
      have nw : ¬Single W c w := fun h => hcon.2 ⟨c, hc, hk, sv, h⟩
      -- a singleton class `x ≠ v` of `c` which is not a singleton class of `c₀`
      have cnt₀ := card_add_card_single hα h₀ (T := W.filter (Single W c₀))
        fun _ => Finset.mem_filter
      have cnt := card_add_card_single hα hc (T := W.filter (Single W c))
        fun _ => Finset.mem_filter
      have e₀ := chi_le h₀
      have e := chi_le hc
      have h2 : 1 < (W.filter (Single W c) \ W.filter (Single W c₀)).card := by
        rw [← Finset.card_sdiff_comm (by omega)]
        exact Finset.one_lt_card.2
          ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hu, su⟩,
              fun h => nu (Finset.mem_filter.1 h).2⟩,
            w, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hw, sw⟩,
              fun h => nw (Finset.mem_filter.1 h).2⟩, huw⟩
      obtain ⟨x, hx, hxv⟩ := Finset.exists_mem_ne h2 v
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hx
      obtain ⟨⟨hxW, sx⟩, nsx⟩ := hx
      obtain ⟨y, hy, hyx, hcy⟩ : ∃ y ∈ W, y ≠ x ∧ c₀ y = c₀ x :=
        by_contra fun hcon' => nsx ⟨hxW, fun y hy hyx e => hcon' ⟨y, hy, hyx, e⟩⟩
      have nadj : ¬G.Adj x y := fun h => h₀ x hxW y hy h hcy.symm
      have hyv : y ≠ v := fun e =>
        nadj (adj_of_linked hxW hy hyx.symm ⟨c, hc, hk, sx, e ▸ sv⟩)
      have hfib : ∀ r ∈ W, c₀ r = c₀ x → r = x ∨ r = y := fun r hr e =>
        eq_or_eq_of_color_eq hα h₀ hxW hy hr hyx.symm hcy e
      -- recolour `y` with the colour of `x`
      have hc' : Proper G W (Function.update c y (c x)) :=
        proper_update (hc.mono (Finset.erase_subset _ _)) fun q hq hyq =>
          sx q hq fun e => nadj (e ▸ hyq.symm)
      unfold Single at sx sv
      have hk' : (W.image (Function.update c y (c x))).card ≤ chi G W := by
        refine (Finset.card_le_card fun γ hγ => ?_).trans hk
        simp only [Finset.mem_image, Function.update_apply] at hγ ⊢
        grind
      have sv' : Single W (Function.update c y (c x)) v := by
        intro p hp hpv
        simp only [Function.update_apply]
        grind
      -- the new colouring agrees more with `c₀`
      have hlt : agree W c₀ c < agree W c₀ (Function.update c y (c x)) := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨(x, y), ?_, ?_⟩)
        · rintro ⟨p, q⟩ hpq
          simp only [Finset.mem_filter, Finset.mem_product, Function.update_apply] at hpq ⊢
          grind
        · simp only [Finset.mem_filter, Finset.mem_product, Function.update_apply]
          grind
        · simp only [Finset.mem_filter]
          grind
      have hle : agree W c₀ (Function.update c y (c x)) ≤ (W ×ˢ W).card :=
        Finset.card_filter_le _ _
      exact ih _ (by omega) _ hc' hk' sv' rfl
  obtain ⟨c, hc, hk, sv, -⟩ := hcrit v hv
  exact main _ c hc hk sv rfl

/- ### The main induction -/

/-- The Erdős–Lovász Tihany property for vertex sets of a graph without independent triples. -/
theorem main_split [Finite V] [DecidableEq V] {G : SimpleGraph V} (hα : NoIndep3 G)
    (W : Finset V) : (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < chi G W) →
    ∀ a b, 2 ≤ a → 2 ≤ b → a + b ≤ chi G W + 1 → Splits G W a b := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
    intro hcl a b ha hb hab
    -- a vertex whose deletion does not lower the chromatic number can be dropped
    by_cases h1 : ∃ v ∈ W, chi G W ≤ chi G (W.erase v)
    · obtain ⟨v, hv, hle⟩ := h1
      have hss : W.erase v ⊂ W := Finset.erase_ssubset hv
      obtain ⟨S, hS, hS1, hS2⟩ := ih (W.erase v) hss
        (fun Q hQ hQc => lt_of_lt_of_le (hcl Q (hQ.trans hss.subset) hQc) hle) a b ha hb
        (by omega)
      exact ⟨S, hS.trans hss.subset, hS1,
        hS2.trans (chi_mono (Finset.sdiff_subset_sdiff hss.subset subset_rfl))⟩
    -- otherwise `W` is vertex critical
    have hcrit : ∀ v ∈ W, Linked G W v v := fun v hv =>
      linked_self (not_le.1 fun hle => h1 ⟨v, hv, hle⟩)
    obtain ⟨u₀, hu₀⟩ : W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [chi_empty] at hab
      omega
    obtain ⟨B, hB⟩ : ∃ B : Finset V, ∀ w, w ∈ B ↔ w ∈ W ∧ w ≠ u₀ ∧ Linked G W u₀ w :=
      ⟨W.filter fun w => w ≠ u₀ ∧ Linked G W u₀ w, fun w => Finset.mem_filter⟩
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · -- no vertex is linked to `u₀`: `W` has `2 * chi G W - 1` vertices
      obtain ⟨c, hc, hk, su, -⟩ := hcrit u₀ hu₀
      have cnt := card_add_card_single hα hc (T := {u₀}) (by
        intro v
        rw [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨hu₀, su⟩
        · rintro ⟨hv, sv⟩
          by_contra hne
          have hvB : v ∈ B := (hB v).2 ⟨hv, hne, c, hc, hk, su, sv⟩
          rw [hBe] at hvB
          exact Finset.notMem_empty v hvB)
      rw [Finset.card_singleton] at cnt
      have hge := chi_le hc
      exact big_split hα W (chi G W) a b ha hb hab (by omega)
    · -- some vertex is linked to `u₀`: `W` is the join of `W \ B` and `B`
      have hBW : B ⊆ W := fun w hw => ((hB w).1 hw).1
      have hu₀A : u₀ ∈ W \ B := Finset.mem_sdiff.2 ⟨hu₀, fun h => ((hB u₀).1 h).2.1 rfl⟩
      have hAB : W \ B ∪ B = W := Finset.sdiff_union_of_subset hBW
      have cross : ∀ p ∈ W \ B, ∀ q ∈ B, G.Adj p q := by
        intro p hp q hq
        rw [Finset.mem_sdiff] at hp
        obtain ⟨hqW, hqu, hl⟩ := (hB q).1 hq
        have hpq : p ≠ q := fun e => hp.2 (e ▸ hq)
        by_cases hpu : p = u₀
        · exact adj_of_linked hp.1 hqW hpq (hpu ▸ hl)
        · rcases key_lemma hα hcrit hu₀ hqW hp.1 (Ne.symm hqu) hl with hD | hD
          · exact absurd ((hB p).2 ⟨hp.1, hpu, hD⟩) hp.2
          · exact adj_of_linked hp.1 hqW hpq hD
      have hsum : chi G W ≤ chi G (W \ B) + chi G B := by
        have := chi_union_le G (W \ B) B
        rwa [hAB] at this
      have hBss : B ⊂ W :=
        Finset.ssubset_iff_subset_ne.2 ⟨hBW, fun e => (Finset.mem_sdiff.1 hu₀A).2 (e ▸ hu₀)⟩
      have hAss : W \ B ⊂ W := by
        obtain ⟨q, hq⟩ := hBne
        exact Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun e =>
          (Finset.mem_sdiff.1 (e.symm ▸ hBW hq : q ∈ W \ B)).2 hq⟩
      by_cases hBcl : ∀ Q ⊆ B, G.IsClique (Q : Set V) → Q.card < chi G B
      · -- `B` has no clique of the size of its chromatic number: split `B` by induction
        have h := join_step cross (ih B hBss hBcl) (three_le_chi hBne hBcl) ha hb (by omega)
        rwa [hAB] at h
      · -- otherwise `W \ B` has no such clique, as `W` has none: split `W \ B` by induction
        obtain ⟨Q₂, hQ₂, hQ₂c, hQ₂card⟩ : ∃ Q ⊆ B, G.IsClique (Q : Set V) ∧ chi G B ≤ Q.card :=
          by_contra fun hcon =>
            hBcl fun Q hQ hQc => not_le.1 fun hle => hcon ⟨Q, hQ, hQc, hle⟩
        have hAcl : ∀ Q ⊆ W \ B, G.IsClique (Q : Set V) → Q.card < chi G (W \ B) := by
          intro Q₁ hQ₁ hQ₁c
          by_contra hge
          have hdisj : Disjoint Q₁ Q₂ := Finset.disjoint_left.2 fun p hp₁ hp₂ =>
            (Finset.mem_sdiff.1 (hQ₁ hp₁)).2 (hQ₂ hp₂)
          have hcl' := hcl (Q₁ ∪ Q₂)
            (Finset.union_subset (hQ₁.trans Finset.sdiff_subset) (hQ₂.trans hBW)) (by
              intro p hp q hq hpq
              rw [Finset.mem_coe, Finset.mem_union] at hp hq
              rcases hp with hp | hp <;> rcases hq with hq | hq
              · exact hQ₁c hp hq hpq
              · exact cross p (hQ₁ hp) q (hQ₂ hq)
              · exact (cross q (hQ₁ hq) p (hQ₂ hp)).symm
              · exact hQ₂c hp hq hpq)
          rw [Finset.card_union_of_disjoint hdisj] at hcl'
          omega
        have h := join_step (fun p hp q hq => (cross q hq p hp).symm) (ih (W \ B) hAss hAcl)
          (three_le_chi ⟨u₀, hu₀A⟩ hAcl) ha hb (by omega)
        rwa [Finset.union_comm, hAB] at h

/- ### Translation to Mathlib's chromatic number -/

theorem le_chromaticNumber_induce {G : SimpleGraph V} {S : Finset V} {s : Set V}
    (hs : ∀ v, v ∈ s ↔ v ∈ S) {a : ℕ} (h : a ≤ chi G S) :
    (a : ℕ∞) ≤ (G.induce s).chromaticNumber := by
  classical
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  rintro m ⟨C⟩
  have hc : Proper G S fun v => if hv : v ∈ s then (C ⟨v, hv⟩ : ℕ) else 0 := by
    intro p hp q hq hpq
    have hp' := (hs p).2 hp
    have hq' := (hs q).2 hq
    simp only [dif_pos hp', dif_pos hq']
    exact fun e => C.valid (v := ⟨p, hp'⟩) (w := ⟨q, hq'⟩) hpq (Fin.ext e)
  have himg : (S.image fun v => if hv : v ∈ s then (C ⟨v, hv⟩ : ℕ) else 0) ⊆
      Finset.range m := by
    intro γ hγ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hγ
    simp only [dif_pos ((hs p).2 hp), Finset.mem_range]
    exact (C _).isLt
  have h1 := chi_le hc
  have h2 := Finset.card_le_card himg
  rw [Finset.card_range] at h2
  omega

theorem le_chi_univ [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.chromaticNumber = (k : ℕ∞)) : k ≤ chi G Finset.univ := by
  obtain ⟨c, hc, hcard⟩ := chi_spec G Finset.univ
  have hcol := (SimpleGraph.Coloring.mk (G := G)
    (fun v => (⟨c v, Finset.mem_image_of_mem c (Finset.mem_univ v)⟩ :
      (Finset.univ.image c : Finset ℕ)))
    (fun {p q} hpq e => hc p (Finset.mem_univ p) q (Finset.mem_univ q) hpq
      (congrArg Subtype.val e))).colorable
  rw [Fintype.card_coe, hcard] at hcol
  have hle := hcol.chromaticNumber_le
  rw [h] at hle
  exact_mod_cast hle

end Erdos628Alpha2

open Erdos628Alpha2 in
theorem OMA.solution :
    type_of% @Erdos628.erdos_628.variants.independence_number_2 := by
  intro V _ G _ hG_indep k hG_chrom hG_clique a b ha hb hab
  classical
  -- independence number two: no three pairwise non-adjacent vertices
  have hα : NoIndep3 G := by
    intro x y z hxy hxz hyz
    by_contra hcon
    rw [not_or, not_or] at hcon
    have hind : G.IsIndepSet (({x, y, z} : Finset V) : Set V) := by
      intro p hp q hq _
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        simp_all [SimpleGraph.adj_comm]
    have h3 : ({x, y, z} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have h4 := hind.card_le_indepNum
    omega
  have hk : k ≤ chi G Finset.univ := le_chi_univ hG_chrom
  -- no clique with `k` vertices
  have hcl : ∀ Q ⊆ (Finset.univ : Finset V), G.IsClique (Q : Set V) →
      Q.card < chi G Finset.univ := by
    intro Q _ hQ
    by_contra hge
    obtain ⟨Q', hQ', hcard⟩ := Finset.exists_subset_card_eq (hk.trans (not_lt.1 hge))
    exact hG_clique Q' ⟨hQ.subset (Finset.coe_subset.2 hQ'), hcard⟩
  obtain ⟨S, -, hS1, hS2⟩ := main_split hα Finset.univ hcl a b ha hb (by omega)
  exact ⟨(S : Set V), le_chromaticNumber_induce (fun _ => Iff.rfl) hS1,
    le_chromaticNumber_induce (S := Finset.univ \ S) (fun v => by simp) hS2⟩
