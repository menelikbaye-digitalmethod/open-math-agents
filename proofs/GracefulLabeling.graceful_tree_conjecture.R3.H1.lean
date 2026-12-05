import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3
import Mathlib

/-!
# Rosa (1967): caterpillars are graceful

Credit: @mht77

A caterpillar is stated as a tree in which no vertex has three distinct neighbours that each
have a further neighbour. Call a vertex x good when no two distinct neighbours of x have a
further neighbour, and no neighbour r of x has two distinct neighbours other than x that
have a neighbour other than r. By induction on the number of vertices, a good vertex of a
caterpillar gets label 0 in some graceful labeling: if x has a leaf neighbour v, label the
rest with x at 0 and put v at the top; otherwise x is a leaf at r, r is good once x is
removed, and after putting x at the top the labeling is reflected. A vertex farthest from
any fixed vertex is good, since in a tree each vertex has at most one neighbour closer to it.
The leaf extension follows `extend_one_vertex` of reduction R1 by @ysanatomic.
-/

open SimpleGraph

namespace OMA.CaterpillarGraceful

def SpiderFree {V : Type} (T : SimpleGraph V) : Prop :=
  ∀ v a b c a' b' c' : V, T.Adj v a → T.Adj v b → T.Adj v c →
    T.Adj a a' → T.Adj b b' → T.Adj c c' → a' ≠ v → b' ≠ v → c' ≠ v →
    a = b ∨ a = c ∨ b = c

def Good {V : Type} (T : SimpleGraph V) (x : V) : Prop :=
  (∀ a b a' b' : V, T.Adj x a → T.Adj x b → T.Adj a a' → T.Adj b b' → a' ≠ x → b' ≠ x →
    a = b) ∧
  (∀ r a b a' b' : V, T.Adj x r → T.Adj r a → T.Adj r b → a ≠ x → b ≠ x →
    T.Adj a a' → T.Adj b b' → a' ≠ r → b' ≠ r → a = b)

lemma spiderFree_induce {V : Type} {T : SimpleGraph V} (h : SpiderFree T) (s : Set V) :
    SpiderFree (T.induce s) := by
  intro v a b c a' b' c' h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases h v a b c a' b' c' h1 h2 h3 h4 h5 h6 (fun e => h7 (Subtype.ext e))
    (fun e => h8 (Subtype.ext e)) (fun e => h9 (Subtype.ext e)) with e | e | e
  · exact Or.inl (Subtype.ext e)
  · exact Or.inr (Or.inl (Subtype.ext e))
  · exact Or.inr (Or.inr (Subtype.ext e))

lemma good_induce {V : Type} {T : SimpleGraph V} {x : V} (h : Good T x) (s : Set V)
    (hx : x ∈ s) : Good (T.induce s) ⟨x, hx⟩ := by
  constructor
  · intro a b a' b' ha hb ha' hb' ha'x hb'x
    exact Subtype.ext (h.1 a b a' b' ha hb ha' hb' (fun e => ha'x (Subtype.ext e))
      (fun e => hb'x (Subtype.ext e)))
  · intro r a b a' b' hr ha hb hax hbx ha' hb' ha'r hb'r
    exact Subtype.ext (h.2 r a b a' b' hr ha hb (fun e => hax (Subtype.ext e))
      (fun e => hbx (Subtype.ext e)) ha' hb' (fun e => ha'r (Subtype.ext e))
      (fun e => hb'r (Subtype.ext e)))

/-- Put a removed leaf v at the new top label n + 1. -/
lemma extend {V : Type} [DecidableEq V] {T : SimpleGraph V} (v r : V) (hr : T.Adj v r)
    (n : ℕ) (g : ({v}ᶜ : Set V) → ℕ) (hg : Function.Injective g) (hb : ∀ x, g x ≤ n)
    (hd : ∀ d ∈ Finset.Icc 1 n, ∃ x y, (T.induce {v}ᶜ).Adj x y ∧ Nat.dist (g x) (g y) = d)
    (hr0 : g ⟨r, hr.ne.symm⟩ = 0) :
    ∃ F : V → ℕ, Function.Injective F ∧ (∀ x, F x ≤ n + 1) ∧ F v = n + 1 ∧
      (∀ x (hx : x ≠ v), F x = g ⟨x, hx⟩) ∧
      ∀ d ∈ Finset.Icc 1 (n + 1), ∃ x y, T.Adj x y ∧ Nat.dist (F x) (F y) = d := by
  let F (x : V) := if hx : x = v then n + 1 else g ⟨x, hx⟩
  have hold (x : V) (hx : x ≠ v) : F x = g ⟨x, hx⟩ := by simp [F, hx]
  have hleaf : F v = n + 1 := by simp [F]
  refine ⟨F, ?_, ?_, hleaf, hold, ?_⟩
  · intro x y hxy
    by_cases hx : x = v
    · subst hx
      by_contra h
      have hy : y ≠ x := Ne.symm h
      have := hb ⟨y, hy⟩
      rw [hleaf, hold y hy] at hxy
      omega
    · by_cases hy : y = v
      · subst hy
        have := hb ⟨x, hx⟩
        rw [hold x hx, hleaf] at hxy
        omega
      · rw [hold x hx, hold y hy] at hxy
        exact congrArg Subtype.val (hg hxy)
  · intro x
    by_cases hx : x = v
    · subst hx
      rw [hleaf]
    · rw [hold x hx]
      exact (hb _).trans (Nat.le_succ n)
  · intro d hm
    obtain ⟨hpos, hmax⟩ := Finset.mem_Icc.mp hm
    by_cases hdn : d ≤ n
    · obtain ⟨x, y, hxy, heq⟩ := hd d (Finset.mem_Icc.mpr ⟨hpos, hdn⟩)
      exact ⟨x, y, hxy, by rwa [hold _ x.2, hold _ y.2]⟩
    · refine ⟨v, r, hr, ?_⟩
      rw [hleaf, hold r hr.ne.symm, hr0]
      simp only [Nat.dist]
      omega

lemma reflect {V : Type} {T : SimpleGraph V} (N : ℕ) (F : V → ℕ) (hF : Function.Injective F)
    (hb : ∀ x, F x ≤ N)
    (hd : ∀ d ∈ Finset.Icc 1 N, ∃ x y, T.Adj x y ∧ Nat.dist (F x) (F y) = d) :
    Function.Injective (fun x => N - F x) ∧ (∀ x, N - F x ≤ N) ∧
      ∀ d ∈ Finset.Icc 1 N, ∃ x y, T.Adj x y ∧ Nat.dist (N - F x) (N - F y) = d := by
  refine ⟨?_, fun _ => Nat.sub_le .., ?_⟩
  · intro x y hxy
    apply hF
    have := hb x
    have := hb y
    dsimp at hxy
    omega
  · intro d hm
    obtain ⟨x, y, hxy, heq⟩ := hd d hm
    refine ⟨x, y, hxy, ?_⟩
    have := hb x
    have := hb y
    simp only [Nat.dist] at heq ⊢
    omega

lemma core (n : ℕ) : ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj], T.IsTree → Fintype.card V = n + 1 → SpiderFree T →
    ∀ x, Good T x →
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ n) ∧ f x = 0 ∧
      ∀ d ∈ Finset.Icc 1 n, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d := by
  induction n with
  | zero =>
    intro V _ _ T _ _ hc _ x _
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim .., fun _ => le_rfl, rfl, by simp⟩
  | succ n ih =>
    intro V _ _ T _ hT hc hsf x hx
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases hleaf : ∃ v, T.Adj x v ∧ ∀ w, T.Adj v w → w = x
    · obtain ⟨v, hxv, hv⟩ := hleaf
      have hdeg : T.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨x, hxv.symm, hv⟩
      have hS : (T.induce {v}ᶜ).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
      have hsub : Fintype.card ({v}ᶜ : Set V) = n + 1 := by
        rw [Fintype.card_compl_set]
        simp
        omega
      have hxv' : x ≠ v := hxv.ne
      obtain ⟨g, hg, hgb, hg0, hgd⟩ :=
        ih (T.induce {v}ᶜ) hS hsub (spiderFree_induce hsf _) ⟨x, hxv'⟩ (good_induce hx _ _)
      obtain ⟨F, hF, hFb, -, hFg, hFd⟩ := extend v x hxv.symm n g hg hgb hgd hg0
      exact ⟨F, hF, hFb, by rw [hFg x hxv', hg0], hFd⟩
    · push Not at hleaf
      obtain ⟨r, hxr⟩ := hT.connected.preconnected.exists_adj_of_nontrivial x
      have huniq : ∀ b, T.Adj x b → b = r := by
        intro b hxb
        obtain ⟨r', hr', hr'x⟩ := hleaf r hxr
        obtain ⟨b', hb', hb'x⟩ := hleaf b hxb
        exact hx.1 b r b' r' hxb hxr hb' hr' hb'x hr'x
      have hdeg : T.degree x = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨r, hxr, huniq⟩
      have hS : (T.induce {x}ᶜ).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
      have hsub : Fintype.card ({x}ᶜ : Set V) = n + 1 := by
        rw [Fintype.card_compl_set]
        simp
        omega
      have hrx : r ≠ x := hxr.ne.symm
      have hgood : Good (T.induce {x}ᶜ) ⟨r, hrx⟩ := by
        constructor
        · intro a b a' b' ha hb ha' hb' ha'r hb'r
          exact Subtype.ext (hx.2 r a b a' b' hxr ha hb a.2 b.2 ha' hb'
            (fun e => ha'r (Subtype.ext e)) (fun e => hb'r (Subtype.ext e)))
        · intro s a b a' b' hs ha hb har hbr ha' hb' ha's hb's
          have hsx : (s : V) ≠ x := s.2
          rcases hsf s r a b x a' b' hs.symm ha hb hxr.symm ha' hb' (Ne.symm hsx)
            (fun e => ha's (Subtype.ext e)) (fun e => hb's (Subtype.ext e)) with e | e | e
          · exact absurd (Subtype.ext e.symm) har
          · exact absurd (Subtype.ext e.symm) hbr
          · exact Subtype.ext e
      obtain ⟨g, hg, hgb, hg0, hgd⟩ :=
        ih (T.induce {x}ᶜ) hS hsub (spiderFree_induce hsf _) ⟨r, hrx⟩ hgood
      obtain ⟨F, hF, hFb, hFx, -, hFd⟩ := extend x r hxr n g hg hgb hgd hg0
      obtain ⟨hG, hGb, hGd⟩ := reflect (T := T) (n + 1) F hF hFb hFd
      exact ⟨fun y => n + 1 - F y, hG, hGb, by simp [hFx], hGd⟩

lemma parent_mem {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (u : V) {x a : V}
    (q : T.Walk u x) (hq : q.IsPath) (ha : T.Adj x a) (hd : T.dist u a < T.dist u x) :
    a ∈ q.support := by
  classical
  obtain ⟨p, hp, hpl⟩ := (hT.connected u a).exists_path_of_dist
  by_cases hx : x ∈ p.support
  · exfalso
    have h1 := SimpleGraph.dist_le (p.takeUntil x hx)
    have h2 := p.length_takeUntil_le_length hx
    omega
  · exact hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp ha hx

lemma parent_unique {V : Type} {T : SimpleGraph V} (hT : T.IsTree) (u : V) {x a b : V}
    (ha : T.Adj x a) (hb : T.Adj x b) (hda : T.dist u a < T.dist u x)
    (hdb : T.dist u b < T.dist u x) : a = b := by
  obtain ⟨q, hq, -⟩ := (hT.connected u x).exists_path_of_dist
  rw [hT.isAcyclic.eq_penultimate_of_adj_end hq ha (parent_mem hT u q hq ha hda),
    hT.isAcyclic.eq_penultimate_of_adj_end hq hb (parent_mem hT u q hq hb hdb)]

lemma exists_good {V : Type} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ x, Good T x := by
  classical
  obtain ⟨u⟩ := hT.connected.nonempty
  obtain ⟨x, -, hmax⟩ := Finset.exists_max_image Finset.univ (T.dist u) ⟨u, Finset.mem_univ _⟩
  have hm : ∀ y, T.dist u y ≤ T.dist u x := fun y => hmax y (Finset.mem_univ _)
  have hnb : ∀ {p y : V}, T.Adj p y → T.dist u p = T.dist u x → T.dist u y < T.dist u p := by
    intro p y h hp
    rcases hT.dist_eq_dist_add_one_of_adj u h with e | e
    · omega
    · have := hm y
      omega
  refine ⟨x, ?_, ?_⟩
  · intro a b a' b' ha hb _ _ _ _
    exact parent_unique hT u ha hb (hnb ha rfl) (hnb hb rfl)
  · intro r a b a' b' hr ha hb _ _ ha' hb' ha'r hb'r
    have hr1 : T.dist u r + 1 = T.dist u x := by
      rcases hT.dist_eq_dist_add_one_of_adj u hr with e | e
      · omega
      · have := hm r
        omega
    have side : ∀ {c c' : V}, T.Adj r c → T.Adj c c' → c' ≠ r →
        T.dist u c < T.dist u r := by
      intro c c' hc hc' hne
      rcases hT.dist_eq_dist_add_one_of_adj u hc with e | e
      · omega
      · exfalso
        have hcx : T.dist u c = T.dist u x := by omega
        exact hne (parent_unique hT u hc' hc.symm (hnb hc' hcx) (by omega))
    exact parent_unique hT u ha hb (side ha ha' ha'r) (side hb hb' hb'r)

end OMA.CaterpillarGraceful

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3.H1 := by
  intro V _ _ T _ hT hsf m
  obtain ⟨x, hx⟩ := OMA.CaterpillarGraceful.exists_good hT
  have hcard := hT.card_edgeFinset
  obtain ⟨f, hf, hb, -, hd⟩ :=
    OMA.CaterpillarGraceful.core m T hT (by simp only [m]; omega) hsf x hx
  exact ⟨f, hf, hb, hd⟩
