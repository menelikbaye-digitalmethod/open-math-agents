import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H2_R1
import Mathlib

/-!
# Girth-stratified Moore, spoke-collar, and shared-path reduction (Erdős #64, girth >= 7 non-bipartite VT branch)

Reduction `Erdos64.erdos_64.R4.H2.R1.H2.R1.H3.R1` of step `H3` of
`Erdos64.erdos_64.R4.H2.R1.H2.R1` (connected bridgeless cubic vertex-transitive non-bipartite
girth `≥ 7` `{C3, C4, C5, C6, C8}`-free graphs of even order `|V| ≥ 24`, not `2^k` or `2p`,
with no transitive-commuting involution).

This reduction proves four unconditional structural theorems in Lean 4 and splits the branch into
three sharp `¬ C16` girth regimes (`H1`: girth `7`, `H2`: girth `9`, `H3`: girth `≥ 10`):

1. **Generic cycle extraction and cubic Moore trees (`exists_cycle_of_two_paths`,
   `cubic_moore_tree`, `cubic_edge_moore_tree`)**:
   - At girth `≥ 9` (`¬ C3..C8`), a depth-`4` vertex-rooted non-backtracking cubic Moore tree
     embeds `1 + 3 + 6 + 12 + 24 = 46` distinct vertices. Excluding `46 = 2 * 23` (`23` prime)
     with `Even |V|` upgrades the order bound from `24` to **`48 ≤ |V|`**.
   - At girth `≥ 10` (`¬ C3..C9`), a depth-`4` edge-rooted non-backtracking cubic Moore tree
     embeds `2 * (1 + 2 + 4 + 8 + 16) = 62` distinct vertices. Excluding `62 = 2 * 31` (`31` prime)
     and `64 = 2^6` with `Even |V|` upgrades the order bound from `24` to **`66 ≤ |V|`**.
2. **Universal independent spoke collars with unique external attachment (`odd_cycle_collar`)**:
   for both `m = 7` (girth `7`, using `¬ C8` on the complementary `4`-arc for distance-`3` pairs)
   and `m = 9` (girth `9`), every `m`-cycle `c` admits an injective `m`-spoke collar
   `w : Fin m ↪ V` disjoint from `c`, forming an independent set, such that every vertex outside
   `c ∪ w` is adjacent to at most one spoke vertex `w i`.
3. **Maximal shared-path exclusion (`no_maximal_shared_path`)**:
   - In `H1` (girth `7`), no two `7`-cycles share a maximal `3`-edge path (else their complementary
     `4`-arcs form an explicit simple `8`-cycle).
   - In `H2` (girth `9`), no two `9`-cycles share a maximal `1`-edge path (else their complementary
     `8`-arcs form an explicit simple `16`-cycle).
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1

open SimpleGraph Finset Function
open scoped Classical

/-- Girth-`7` non-bipartite branch: connected bridgeless cubic vertex-transitive non-bipartite
`{C3..C6, C8, C16}`-free graphs containing `C7`, with every vertex on a `7`-cycle, universal
independent unique-attachment `7`-spoke collars, and no two `7`-cycles sharing a maximal `3`-edge
path. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    cycleGraph 7 ⊑ G →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 7).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 7).Copy G, ∃ w : Fin 7 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 7, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 7, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 7).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 →
      c1 4 = c2 4 ∨ c1 6 = c2 6) →
    Even (Fintype.card V) →
    24 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Girth-`9` non-bipartite branch: connected bridgeless cubic vertex-transitive non-bipartite
`{C3..C8, C16}`-free graphs containing `C9`, of even order `48 ≤ |V|`, with every vertex on a
`9`-cycle, universal independent unique-attachment `9`-spoke collars, and no two `9`-cycles sharing
a maximal `1`-edge path. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 7 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    cycleGraph 9 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 9).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 9).Copy G, ∃ w : Fin 9 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 9, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 9, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 9).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 →
      c1 2 = c2 2 ∨ c1 8 = c2 8) →
    Even (Fintype.card V) →
    48 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- High-girth (`girth ≥ 10`) non-bipartite branch: connected bridgeless cubic vertex-transitive
non-bipartite `{C3..C9, C16}`-free graphs of even order `66 ≤ |V|`. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 5 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 7 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 9 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

section DecidableHelpers

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
private lemma prime_23 : Nat.Prime 23 := by decide
private lemma prime_31 : Nat.Prime 31 := by decide

end DecidableHelpers

section Helpers

private lemma not_cycle3_of_tf {V : Type} {G : SimpleGraph V}
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) : ¬ cycleGraph 3 ⊑ G := by
  rintro ⟨c⟩
  have e01 : G.Adj (c 0) (c 1) := c.toHom.map_rel' (by decide)
  have e12 : G.Adj (c 1) (c 2) := c.toHom.map_rel' (by decide)
  have e20 : G.Adj (c 2) (c 0) := c.toHom.map_rel' (by decide)
  exact htf (c 0) (c 1) (c 2) e01 e12 e20

private lemma cubic_third_nbr {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ z : V, G.Adj v z ∧ z ≠ a ∧ z ≠ b ∧ ∀ x, G.Adj v x → x = a ∨ x = b ∨ x = z := by
  have ha_mem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
  have hb_mem : b ∈ (G.neighborFinset v).erase a := Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset v b).mpr hb⟩
  have hcard : (((G.neighborFinset v).erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard
  have hz_in : z ∈ ((G.neighborFinset v).erase a).erase b := by rw [hz_eq]; exact Finset.mem_singleton_self z
  have hzb : z ≠ b := (Finset.mem_erase.mp hz_in).1
  have hz_in2 : z ∈ (G.neighborFinset v).erase a := (Finset.mem_erase.mp hz_in).2
  have hza : z ≠ a := (Finset.mem_erase.mp hz_in2).1
  have hz_adj : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_erase.mp hz_in2).2
  refine ⟨z, hz_adj, hza, hzb, fun x hx => ?_⟩
  by_cases hxa : x = a
  · exact Or.inl hxa
  · by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    · right; right
      have hx_in : x ∈ ((G.neighborFinset v).erase a).erase b :=
        Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, (G.mem_neighborFinset v x).mpr hx⟩⟩
      rw [hz_eq] at hx_in
      exact Finset.mem_singleton.mp hx_in

private lemma two_other_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ z, G.degree z = 3) {p v : V} (hpv : G.Adj p v) :
    ∃ f : Bool → V, (∀ bit, G.Adj v (f bit)) ∧ (∀ bit, f bit ≠ p) ∧ f false ≠ f true := by
  have hcard : ((G.neighborFinset v).erase p).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v p).mpr hpv.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have ha : a ≠ p ∧ a ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  have hb : b ≠ p ∧ b ∈ G.neighborFinset v := Finset.mem_erase.mp (by rw [heq]; simp)
  refine ⟨fun bit => if bit then b else a, ?_, ?_, hab⟩
  · intro bit; cases bit
    · exact (G.mem_neighborFinset v a).mp ha.2
    · exact (G.mem_neighborFinset v b).mp hb.2
  · intro bit; cases bit
    · exact ha.1
    · exact hb.1

private lemma copy_cycle_of_fin {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (f : Fin n → V) (hinj : Injective f)
    (hadj : ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph n ⊑ G := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  rw [SimpleGraph.cycleGraph_adj'] at hij
  have hstep : ∀ a b : Fin n, (b - a).val = 1 → b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro a b hba
    have h1 : b - a = ⟨1, by omega⟩ := Fin.ext hba
    have h2 : b = a + ⟨1, by omega⟩ := eq_add_of_sub_eq' h1
    rw [h2]; ext; simp [Fin.add_def]
  rcases hij with hji | hij
  · rw [hstep j i hji]; exact (hadj j).symm
  · rw [hstep i j hij]; exact hadj i

private lemma walk_getVert_concat_of_le {V : Type} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (e : G.Adj v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.concat e).getVert i = p.getVert i := by
  have h1 : (p.concat e).getVert i = (p.concat e).support[i]'(by
      rw [(p.concat e).length_support, SimpleGraph.Walk.length_concat]; omega) :=
    (p.concat e).getVert_eq_support_getElem (by rw [SimpleGraph.Walk.length_concat]; omega)
  have h2 : p.getVert i = p.support[i]'(by rw [p.length_support]; omega) :=
    p.getVert_eq_support_getElem hi
  rw [h1, h2]
  simp only [SimpleGraph.Walk.support_concat]
  exact List.getElem_append_left (by rw [p.length_support]; omega)

private lemma walk_isPath_copy {V : Type} {G : SimpleGraph V} {u v u' v' : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
  exact hp.support_nodup

private lemma walk_getVert_copy {V : Type} {G : SimpleGraph V} {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') {i : ℕ} (hi : i ≤ p.length) :
    (p.copy hu hv).getVert i = p.getVert i := by
  have h1 : (p.copy hu hv).getVert i = (p.copy hu hv).support[i]'(by
      rw [(p.copy hu hv).length_support, SimpleGraph.Walk.length_copy]; omega) :=
    (p.copy hu hv).getVert_eq_support_getElem (by rw [SimpleGraph.Walk.length_copy]; omega)
  have h2 : p.getVert i = p.support[i]'(by rw [p.length_support]; omega) :=
    p.getVert_eq_support_getElem hi
  rw [h1, h2]
  simp only [SimpleGraph.Walk.support_copy]

private lemma copy_cycle_of_closed_walk {V : Type} {G : SimpleGraph V}
    {u : V} (c : G.Walk u u) (h3 : 3 ≤ c.length) (hnd : c.support.tail.Nodup) :
    cycleGraph c.length ⊑ G := by
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, c.length_support]; omega
  refine copy_cycle_of_fin h3 (fun i : Fin c.length => c.getVert i.val) ?_ ?_
  · intro i j hij
    dsimp only at hij
    have hget : ∀ k : Fin c.length,
        c.getVert k.val = c.support.tail[(if k.val = 0 then c.length - 1 else k.val - 1)]'(by
          rw [hlen]; split_ifs <;> omega) := by
      intro k
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceIte]
        have h0n : c.getVert 0 = c.getVert c.length := by rw [c.getVert_zero, c.getVert_length]
        have hsup := c.getVert_eq_support_getElem (n := c.length) le_rfl
        rw [h0n, hsup, List.getElem_tail]
        congr 1; omega
      · simp only [hk0, ↓reduceIte]
        have hsup := c.getVert_eq_support_getElem (n := k.val) (by omega)
        rw [hsup, List.getElem_tail]
        congr 1; omega
    rw [hget i, hget j] at hij
    have heq := (List.Nodup.getElem_inj_iff hnd).mp hij
    ext
    split_ifs at heq with hi0 hj0 hj0 <;> omega
  · intro i
    by_cases hlt : i.val + 1 < c.length
    · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact c.adj_getVert_succ (by omega)
    · have hilast : i.val = c.length - 1 := by omega
      have hmod : (i.val + 1) % c.length = 0 := by
        rw [hilast, show c.length - 1 + 1 = c.length by omega, Nat.mod_self]
      simp only [hmod]
      have h0 : c.getVert 0 = c.getVert c.length := by rw [c.getVert_zero, c.getVert_length]
      rw [h0]
      have hsucc := c.adj_getVert_succ (i := i.val) (by omega)
      rwa [show i.val + 1 = c.length by omega] at hsucc

private lemma copy_cycle_adj {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (c : (cycleGraph n).Copy G) (i : Fin n) :
    G.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  have : NeZero n := ⟨by omega⟩
  apply c.toHom.map_rel
  rw [SimpleGraph.cycleGraph_adj']
  right
  have h1 : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i + ⟨1, by omega⟩ := by
    ext; simp [Fin.add_def]
  rw [h1, add_sub_cancel_left]

private lemma vt_every_vertex_on_cycle {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) (hc : cycleGraph n ⊑ G) :
    ∀ v : V, ∃ c : (cycleGraph n).Copy G, c ⟨0, hn⟩ = v := by
  obtain ⟨c0⟩ := id hc
  intro v
  obtain ⟨g, hgv⟩ := hvt (c0 ⟨0, hn⟩) v
  exact ⟨g.toCopy.comp c0, by simpa using hgv⟩

/- ### Part 2: Cycle extraction from two distinct paths -/

private lemma exists_cycle_of_two_paths {V : Type} {G : SimpleGraph V} :
    ∀ (N : ℕ) {u v : V} (p q : G.Walk u v),
      p.length + q.length ≤ N → p.IsPath → q.IsPath → p ≠ q →
      ∃ L : ℕ, 3 ≤ L ∧ L ≤ p.length + q.length ∧ cycleGraph L ⊑ G := by
  intro N
  induction N with
  | zero =>
    intro u v p q hlen hp hq hne
    have hp0 : p.length = 0 := by omega
    have hq0 : q.length = 0 := by omega
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hq0
    | cons _ _ => simp at hp0
  | succ N ih =>
    intro u v p q hlen hp hq hne
    cases p with
    | nil =>
      cases q with
      | nil => exact absurd rfl hne
      | cons _ q' =>
        have hnd := hq.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact absurd q'.end_mem_support hnd.1
    | cons hp1 p' =>
      rename_i x1
      cases q with
      | nil =>
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact absurd p'.end_mem_support hnd.1
      | cons hq1 q' =>
        rename_i y1
        have hp' : p'.IsPath := hp.of_cons
        have hq' : q'.IsPath := hq.of_cons
        have hu_p' : u ∉ p'.support := by
          have hnd := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hu_q' : u ∉ q'.support := by
          have hnd := hq.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        by_cases hxy : x1 = y1
        · subst hxy
          have hne' : p' ≠ q' := fun h => hne (by subst h; rfl)
          have hlen' : p'.length + q'.length ≤ N := by
            simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          obtain ⟨L, h3, hL, hcyc⟩ := ih p' q' hlen' hp' hq' hne'
          exact ⟨L, h3, by simp only [SimpleGraph.Walk.length_cons]; omega, hcyc⟩
        · have hex_hit : ∃ k : ℕ, ∃ hk : k ≤ p'.length, p'.getVert k ∈ q'.support :=
            ⟨p'.length, le_rfl, by rw [p'.getVert_length]; exact q'.end_mem_support⟩
          let k0 : ℕ := Nat.find hex_hit
          have hk0_spec : ∃ hk : k0 ≤ p'.length, p'.getVert k0 ∈ q'.support :=
            Nat.find_spec hex_hit
          have hk0_le : k0 ≤ p'.length := hk0_spec.1
          let w : V := p'.getVert k0
          have hw_q' : w ∈ q'.support := hk0_spec.2
          have hw_p' : w ∈ p'.support := p'.getVert_mem_support k0
          have hw_ne_u : w ≠ u := fun h => hu_p' (h ▸ hw_p')
          have hk0_min : ∀ j < k0, p'.getVert j ∉ q'.support := by
            intro j hj hmem
            exact Nat.find_min hex_hit hj ⟨by omega, hmem⟩
          let p1' : G.Walk x1 w := p'.takeUntil w hw_p'
          let q1' : G.Walk y1 w := q'.takeUntil w hw_q'
          let p1 : G.Walk u w := SimpleGraph.Walk.cons hp1 p1'
          let q1 : G.Walk u w := SimpleGraph.Walk.cons hq1 q1'
          have hp1'_pref : p1'.support <+: p'.support :=
            SimpleGraph.Walk.support_takeUntil_prefix_support p' hw_p'
          have hp1'_get : ∀ j (hj : j ≤ p1'.length), p1'.getVert j = p'.getVert j := by
            intro j hj
            have h1 := p1'.getVert_eq_support_getElem hj
            have hle_len : p1'.support.length ≤ p'.support.length := hp1'_pref.length_le
            have hj_lt : j < p1'.support.length := by rw [p1'.length_support]; omega
            have h2 := p'.getVert_eq_support_getElem (n := j) (by have := p'.length_support; omega)
            rw [h1, h2]
            exact List.IsPrefix.getElem hp1'_pref hj_lt
          have hp1'_len : p1'.length = k0 := by
            have hlen_le : p1'.length ≤ p'.length := by
              have := hp1'_pref.length_le
              rw [p1'.length_support, p'.length_support] at this; omega
            have hget_end : p'.getVert p1'.length = p'.getVert k0 := by
              rw [← hp1'_get p1'.length le_rfl, p1'.getVert_length]
            have h1 := p'.getVert_eq_support_getElem hlen_le
            have h2 := p'.getVert_eq_support_getElem hk0_le
            rw [h1, h2] at hget_end
            exact (List.Nodup.getElem_inj_iff hp'.support_nodup).mp hget_end
          have hp1'_sub : ∀ z ∈ p1'.support, z ≠ w → z ∉ q'.support := by
            intro z hz hzw
            obtain ⟨j, rfl, hj_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
            have hj_lt : j < k0 := by
              by_cases heq : j = k0
              · exfalso
                apply hzw
                rw [heq, ← hp1'_len, p1'.getVert_length]
              · omega
            rw [hp1'_get j hj_le]
            exact hk0_min j hj_lt
          have hq1'_le : q1'.length ≤ q'.length :=
            SimpleGraph.Walk.length_takeUntil_le_length q' hw_q'
          have hq1'_sub : ∀ z ∈ q1'.support, z ∈ q'.support :=
            fun z hz => SimpleGraph.Walk.support_takeUntil_subset_support q' hw_q' hz
          let cyc : G.Walk u u := p1.append q1.reverse
          have hcyc_len : cyc.length = p1.length + q1.length := by
            simp [cyc, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
          have hcyc_le : cyc.length ≤ (SimpleGraph.Walk.cons hp1 p').length +
              (SimpleGraph.Walk.cons hq1 q').length := by
            simp only [hcyc_len, p1, q1, SimpleGraph.Walk.length_cons]
            omega
          have hcyc_ge3 : 3 ≤ cyc.length := by
            have hp1_ge1 : 1 ≤ p1.length := by simp [p1]
            have hq1_ge1 : 1 ≤ q1.length := by simp [q1]
            by_cases h2 : cyc.length = 2
            · exfalso
              have hp1'_0 : p1'.length = 0 := by
                simp only [hcyc_len, p1, q1, SimpleGraph.Walk.length_cons] at h2; omega
              have hq1'_0 : q1'.length = 0 := by
                simp only [hcyc_len, p1, q1, SimpleGraph.Walk.length_cons] at h2; omega
              have hx1w : x1 = w := SimpleGraph.Walk.eq_of_length_eq_zero hp1'_0
              have hy1w : y1 = w := SimpleGraph.Walk.eq_of_length_eq_zero hq1'_0
              exact hxy (hx1w.trans hy1w.symm)
            · omega
          have hp1_path : p1.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
            refine ⟨fun hu => hu_p' (SimpleGraph.Walk.support_takeUntil_subset_support p' hw_p' hu),
                    (hp'.takeUntil hw_p').support_nodup⟩
          have hq1_path : q1.IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
            refine ⟨fun hu => hu_q' (SimpleGraph.Walk.support_takeUntil_subset_support q' hw_q' hu),
                    (hq'.takeUntil hw_q').support_nodup⟩
          have hcyc_nd : cyc.support.tail.Nodup := by
            have hsup : cyc.support = p1.support ++ q1.reverse.support.tail :=
              SimpleGraph.Walk.support_append p1 q1.reverse
            have htail : cyc.support.tail = p1.support.tail ++ q1.reverse.support.tail := by
              rw [hsup, SimpleGraph.Walk.support_cons]
              rfl
            rw [htail, List.nodup_append]
            refine ⟨hp1_path.support_nodup.tail, hq1_path.reverse.support_nodup.tail, ?_⟩
            intro z hz1 z2 hz2 hzz
            subst hzz
            have hz1_in : z ∈ p1'.support := by
              simpa [p1, SimpleGraph.Walk.support_cons] using hz1
            have hz_ne_u : z ≠ u := fun h => hu_p' (h ▸ SimpleGraph.Walk.support_takeUntil_subset_support p' hw_p' hz1_in)
            have hz_ne_w : z ≠ w := by
              have hqrev_nd := hq1_path.reverse.support_nodup
              have hhead : q1.reverse.support = w :: q1.reverse.support.tail := by
                have hne_nil : q1.reverse.support ≠ [] := SimpleGraph.Walk.support_ne_nil q1.reverse
                have hhd : q1.reverse.support.head hne_nil = w := SimpleGraph.Walk.head_support q1.reverse
                exact (List.cons_head_tail hne_nil).symm.trans (congrArg (· :: q1.reverse.support.tail) hhd)
              rw [hhead, List.nodup_cons] at hqrev_nd
              intro hzw
              exact hqrev_nd.1 (hzw ▸ hz2)
            have hz_in_q1 : z ∈ q1.support := by
              have : z ∈ q1.reverse.support := List.mem_of_mem_tail hz2
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
            have hz_in_q1' : z ∈ q1'.support := by
              simp only [q1, SimpleGraph.Walk.support_cons, List.mem_cons] at hz_in_q1
              rcases hz_in_q1 with rfl | hmem
              · exact absurd rfl hz_ne_u
              · exact hmem
            exact hp1'_sub z hz1_in hz_ne_w (hq1'_sub z hz_in_q1')
          exact ⟨cyc.length, hcyc_ge3, hcyc_le, copy_cycle_of_closed_walk cyc hcyc_ge3 hcyc_nd⟩

/- ### Part 3: Generic vertex-rooted and edge-rooted cubic Moore trees -/

private lemma nonbacktracking_isPath {V : Type} {G : SimpleGraph V} {x y : V}
    {M : ℕ} (w : G.Walk x y) (hwM : w.length ≤ M)
    (hnb : ∀ i, i + 2 ≤ w.length → w.getVert i ≠ w.getVert (i + 2))
    (hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ M → ¬ cycleGraph n ⊑ G) : w.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  by_contra hnotnd
  have hex_dup : ∃ span : ℕ, ∃ a : ℕ, 1 ≤ span ∧ a + span ≤ w.length ∧
      w.getVert a = w.getVert (a + span) := by
    rw [List.nodup_iff_injective_getElem] at hnotnd
    unfold Function.Injective at hnotnd
    push Not at hnotnd
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnotnd
    have hlen_s : w.support.length = w.length + 1 := w.length_support
    have hij : i ≠ j := fun h => hne (Fin.ext h)
    have hgi : w.getVert i = w.support[i]'hi := w.getVert_eq_support_getElem (by omega)
    have hgj : w.getVert j = w.support[j]'hj := w.getVert_eq_support_getElem (by omega)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, i, by omega, by omega, ?_⟩
      rw [show i + (j - i) = j by omega, hgi, hgj]; exact heq
    · refine ⟨i - j, j, by omega, by omega, ?_⟩
      rw [show j + (i - j) = i by omega, hgj, hgi]; exact heq.symm
  let s0 : ℕ := Nat.find hex_dup
  obtain ⟨a, hs1, has, hga⟩ := Nat.find_spec hex_dup
  have hs_min : ∀ s' < s0, ∀ a', 1 ≤ s' → a' + s' ≤ w.length →
      w.getVert a' ≠ w.getVert (a' + s') := by
    intro s' hs' a' h1 hle heq
    exact Nat.find_min hex_dup hs' ⟨a', h1, hle, heq⟩
  have hs_ne1 : s0 ≠ 1 := by
    intro h1
    change w.getVert a = w.getVert (a + s0) at hga
    have hga' : w.getVert a = w.getVert (a + 1) := by simpa [h1] using hga
    exact (w.adj_getVert_succ (i := a) (by omega)).ne hga'
  have hs_ne2 : s0 ≠ 2 := by
    intro h2
    change w.getVert a = w.getVert (a + s0) at hga
    have hga' : w.getVert a = w.getVert (a + 2) := by simpa [h2] using hga
    exact hnb a (by omega) hga'
  have hs_ge3 : 3 ≤ s0 := by omega
  have hcyc : cycleGraph s0 ⊑ G := by
    refine copy_cycle_of_fin hs_ge3 (fun i : Fin s0 => w.getVert (a + i.val)) ?_ ?_
    · intro i j hij
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hs_min (j.val - i.val) (by omega) (a + i.val) (by omega) (by omega)
          (by simpa [show a + i.val + (j.val - i.val) = a + j.val by omega] using hij)
      · exact hs_min (i.val - j.val) (by omega) (a + j.val) (by omega) (by omega)
          (by simpa [show a + j.val + (i.val - j.val) = a + i.val by omega] using hij.symm)
    · intro i
      by_cases hlt : i.val + 1 < s0
      · have hmod : (i.val + 1) % s0 = i.val + 1 := Nat.mod_eq_of_lt hlt
        simp only [hmod]
        have h := w.adj_getVert_succ (i := a + i.val) (by omega)
        rwa [show a + i.val + 1 = a + (i.val + 1) by omega] at h
      · have hilast : i.val = s0 - 1 := by omega
        have hmod : (i.val + 1) % s0 = 0 := by
          rw [hilast, show s0 - 1 + 1 = s0 by omega, Nat.mod_self]
        simp only [hmod, Nat.add_zero]
        rw [hga]
        have h := w.adj_getVert_succ (i := a + i.val) (by omega)
        rwa [show a + i.val + 1 = a + s0 by omega] at h
  exact hgirth s0 hs_ge3 (by omega) hcyc

private lemma cubic_moore_tree {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (D : ℕ) (hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ 2 * D → ¬ cycleGraph n ⊑ G) :
    ∃ (x : V) (endpt : ∀ k : ℕ, (Fin 3 × (Fin k → Bool)) → V),
      (∀ k, k + 1 ≤ D → ∀ t, endpt k t ≠ x) ∧
      (∀ k1 k2, k1 + 1 ≤ D → k2 + 1 ≤ D → ∀ t1 t2,
        endpt k1 t1 = endpt k2 t2 → (⟨k1, t1⟩ : Σ k, Fin 3 × (Fin k → Bool)) = ⟨k2, t2⟩) := by
  obtain ⟨x⟩ := hconn.nonempty
  have hcard_nx : (G.neighborFinset x).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg x]
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hNx⟩ := Finset.card_eq_three.mp hcard_nx
  let u : Fin 3 → V := fun i => if i = 0 then u0 else if i = 1 then u1 else u2
  have hu_adj : ∀ i : Fin 3, G.Adj x (u i) := by
    intro i
    have hm : u i ∈ G.neighborFinset x := by
      rw [hNx]; rcases fin3_cases i with rfl | rfl | rfl <;> simp [u]
    exact (G.mem_neighborFinset x (u i)).mp hm
  have hu_inj : Injective u := by
    intro i j hij
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      simp only [u, ↓reduceIte] at hij ⊢
    · exact absurd hij hu01
    · exact absurd hij hu02
    · exact absurd hij.symm hu01
    · exact absurd hij hu12
    · exact absurd hij.symm hu02
    · exact absurd hij.symm hu12
  have hbuild_nb : ∀ k : ℕ,
      ∃ (endpt : (Fin 3 × (Fin k → Bool)) → V)
        (walk : ∀ t, G.Walk x (endpt t)),
        (∀ t, (walk t).length = k + 1) ∧
        (∀ t i, i + 2 ≤ k + 1 → (walk t).getVert i ≠ (walk t).getVert (i + 2)) ∧
        (∀ t1 t2, (walk t1).support = (walk t2).support → t1 = t2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t => u t.1, fun t => SimpleGraph.Walk.cons (hu_adj t.1) .nil,
              fun _ => rfl, fun _ i hi => by omega, ?_⟩
      intro t1 t2 hsup
      have heq : u t1.1 = u t2.1 := by
        simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using hsup
      rcases t1 with ⟨i1, f1⟩; rcases t2 with ⟨i2, f2⟩
      have hi : i1 = i2 := hu_inj heq
      subst hi; congr 1; funext j; exact j.elim0
    | succ k ih =>
      obtain ⟨e_k, w_k, hlen_k, hnb_k, hsup_k⟩ := ih
      have hadj_prev : ∀ s, G.Adj ((w_k s).getVert k) (e_k s) := by
        intro s
        have h := (w_k s).adj_getVert_succ (i := k) (by rw [hlen_k]; omega)
        rwa [← hlen_k s, SimpleGraph.Walk.getVert_length] at h
      let step : ∀ s : Fin 3 × (Fin k → Bool), Bool → V :=
        fun s => Classical.choose (two_other_neighbors hdeg (hadj_prev s))
      have hstep_adj : ∀ s b, G.Adj (e_k s) (step s b) :=
        fun s => (Classical.choose_spec (two_other_neighbors hdeg (hadj_prev s))).1
      have hstep_ne : ∀ s b, step s b ≠ (w_k s).getVert k :=
        fun s => (Classical.choose_spec (two_other_neighbors hdeg (hadj_prev s))).2.1
      have hstep_sib : ∀ s, step s false ≠ step s true :=
        fun s => (Classical.choose_spec (two_other_neighbors hdeg (hadj_prev s))).2.2
      let proj : (Fin 3 × (Fin (k + 1) → Bool)) → (Fin 3 × (Fin k → Bool)) :=
        fun t => (t.1, fun j : Fin k => t.2 j.castSucc)
      refine ⟨fun t => step (proj t) (t.2 (Fin.last k)),
              fun t => (w_k (proj t)).concat (hstep_adj (proj t) (t.2 (Fin.last k))),
              fun t => by rw [SimpleGraph.Walk.length_concat, hlen_k],
              ?_, ?_⟩
      · intro t i hi
        by_cases hlt : i + 2 ≤ k + 1
        · rw [walk_getVert_concat_of_le _ _ (by rw [hlen_k]; omega),
              walk_getVert_concat_of_le _ _ (by rw [hlen_k]; omega)]
          exact hnb_k (proj t) i hlt
        · have hi_eq : i = k := by omega
          subst i
          rw [walk_getVert_concat_of_le _ _ (by rw [hlen_k]; omega),
              show k + 2 = ((w_k (proj t)).concat (hstep_adj (proj t) (t.2 (Fin.last k)))).length by
                rw [SimpleGraph.Walk.length_concat, hlen_k],
              SimpleGraph.Walk.getVert_length]
          exact (hstep_ne (proj t) (t.2 (Fin.last k))).symm
      · intro t1 t2 hsup
        rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_concat] at hsup
        have hlen1 : (w_k (proj t1)).support.length = (w_k (proj t2)).support.length := by
          rw [(w_k _).length_support, (w_k _).length_support, hlen_k, hlen_k]
        obtain ⟨hpref, hlast⟩ := List.append_inj hsup hlen1
        have hproj : proj t1 = proj t2 := hsup_k (proj t1) (proj t2) hpref
        have heq_end : step (proj t1) (t1.2 (Fin.last k)) = step (proj t2) (t2.2 (Fin.last k)) := by
          simpa using hlast
        rw [← hproj] at heq_end
        have hbit : t1.2 (Fin.last k) = t2.2 (Fin.last k) := by
          by_contra hne
          cases hb1 : t1.2 (Fin.last k) <;> cases hb2 : t2.2 (Fin.last k)
          · exact hne (hb1.trans hb2.symm)
          · rw [hb1, hb2] at heq_end; exact hstep_sib (proj t1) heq_end
          · rw [hb1, hb2] at heq_end; exact hstep_sib (proj t1) heq_end.symm
          · exact hne (hb1.trans hb2.symm)
        rcases t1 with ⟨i1, f1⟩; rcases t2 with ⟨i2, f2⟩
        have hi : i1 = i2 := congrArg Prod.fst hproj
        subst hi
        congr 1
        funext j
        refine Fin.lastCases hbit (fun j' => congrFun (congrArg Prod.snd hproj) j') j
  let endpt : ∀ k, (Fin 3 × (Fin k → Bool)) → V := fun k => (hbuild_nb k).choose
  let walk : ∀ k t, G.Walk x (endpt k t) := fun k => (hbuild_nb k).choose_spec.choose
  have hlen : ∀ k t, (walk k t).length = k + 1 := fun k => (hbuild_nb k).choose_spec.choose_spec.1
  have hnb : ∀ k t i, i + 2 ≤ k + 1 → (walk k t).getVert i ≠ (walk k t).getVert (i + 2) :=
    fun k => (hbuild_nb k).choose_spec.choose_spec.2.1
  have hsup_inj : ∀ k t1 t2, (walk k t1).support = (walk k t2).support → t1 = t2 :=
    fun k => (hbuild_nb k).choose_spec.choose_spec.2.2
  have hwalk_path : ∀ k, k + 1 ≤ D → ∀ t, (walk k t).IsPath := fun k hk t =>
    nonbacktracking_isPath (walk k t) (by rw [hlen]; omega)
      (fun i hi => hnb k t i (by rw [hlen] at hi; exact hi)) hgirth
  refine ⟨x, endpt, ?_, ?_⟩
  · intro k hk t heq
    have hp := hwalk_path k hk t
    have hnd := hp.support_nodup
    have hget0 : (walk k t).support[0]'(by rw [(walk k t).length_support]; omega) = x := by
      rw [← (walk k t).getVert_eq_support_getElem (by omega), (walk k t).getVert_zero]
    have hgetL : (walk k t).support[k + 1]'(by rw [(walk k t).length_support, hlen]; omega) = endpt k t := by
      rw [← (walk k t).getVert_eq_support_getElem (by rw [hlen]), ← hlen k t, (walk k t).getVert_length]
    have h0L : (0 : ℕ) = k + 1 := (List.Nodup.getElem_inj_iff hnd).mp (hget0.trans (heq.symm.trans hgetL.symm))
    omega
  · intro k1 k2 hk1 hk2 t1 t2 heq
    by_cases hkeq : k1 = k2
    · subst hkeq
      by_cases hteq : t1 = t2
      · subst hteq; rfl
      · exfalso
        let w2 : G.Walk x (endpt k1 t1) := (walk k1 t2).copy rfl heq.symm
        have hwne : walk k1 t1 ≠ w2 := by
          intro hweq
          have hsup : (walk k1 t1).support = (walk k1 t2).support := by
            have h1 := congrArg SimpleGraph.Walk.support hweq
            rwa [SimpleGraph.Walk.support_copy] at h1
          exact hteq (hsup_inj k1 t1 t2 hsup)
        have hp1 := hwalk_path k1 hk1 t1
        have hp2 : w2.IsPath := walk_isPath_copy (hwalk_path k1 hk2 t2) rfl heq.symm
        have hlen2 : w2.length = k1 + 1 := by rw [SimpleGraph.Walk.length_copy, hlen]
        obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths (2 * D)
          (walk k1 t1) w2 (by rw [hlen, hlen2]; omega) hp1 hp2 hwne
        exact hgirth L h3 (by rw [hlen, hlen2] at hL; omega) hcyc
    · exfalso
      let w2 : G.Walk x (endpt k1 t1) := (walk k2 t2).copy rfl heq.symm
      have hlen2 : w2.length = k2 + 1 := by rw [SimpleGraph.Walk.length_copy, hlen]
      have hwne : walk k1 t1 ≠ w2 := by
        intro hweq
        have hlen1 := hlen k1 t1
        have := congrArg SimpleGraph.Walk.length hweq
        omega
      have hp1 := hwalk_path k1 hk1 t1
      have hp2 : w2.IsPath := walk_isPath_copy (hwalk_path k2 hk2 t2) rfl heq.symm
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths (2 * D)
        (walk k1 t1) w2 (by rw [hlen, hlen2]; omega) hp1 hp2 hwne
      exact hgirth L h3 (by rw [hlen, hlen2] at hL; omega) hcyc

/-- Half-tree of non-backtracking walks of depth `≤ D` rooted at `r`, avoiding an adjacent vertex `p`. -/
private lemma cubic_half_tree {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ z, G.degree z = 3) {p r : V} (hpr : G.Adj p r) :
    ∀ k : ℕ, ∃ (endpt : (Fin (k + 1) → Bool) → V) (walk : ∀ t, G.Walk r (endpt t)),
      (∀ t, (walk t).length = k + 1) ∧
      (∀ t, (walk t).getVert 1 ≠ p) ∧
      (∀ t i, i + 2 ≤ k + 1 → (walk t).getVert i ≠ (walk t).getVert (i + 2)) ∧
      (∀ t1 t2, (walk t1).support = (walk t2).support → t1 = t2) := by
  intro k
  induction k with
  | zero =>
    obtain ⟨f, hf_adj, hf_ne, hf_sib⟩ := two_other_neighbors hdeg hpr
    refine ⟨fun t => f (t 0), fun t => SimpleGraph.Walk.cons (hf_adj (t 0)) .nil,
            fun _ => rfl, fun t => by simpa using hf_ne (t 0), fun _ i hi => by omega, ?_⟩
    intro t1 t2 hsup
    have heq : f (t1 0) = f (t2 0) := by
      simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using hsup
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    by_contra hne
    cases hb1 : t1 0 <;> cases hb2 : t2 0
    · exact hne (hb1.trans hb2.symm)
    · rw [hb1, hb2] at heq; exact hf_sib heq
    · rw [hb1, hb2] at heq; exact hf_sib heq.symm
    · exact hne (hb1.trans hb2.symm)
  | succ k ih =>
    obtain ⟨e_k, w_k, hlen_k, hno_p, hnb_k, hsup_k⟩ := ih
    have hadj_prev : ∀ s, G.Adj ((w_k s).getVert k) (e_k s) := by
      intro s
      have h := (w_k s).adj_getVert_succ (i := k) (by rw [hlen_k]; omega)
      rwa [← hlen_k s, SimpleGraph.Walk.getVert_length] at h
    let step : ∀ s : Fin (k + 1) → Bool, Bool → V :=
      fun s => Classical.choose (two_other_neighbors hdeg (hadj_prev s))
    have hstep_adj : ∀ s b, G.Adj (e_k s) (step s b) :=
      fun s => (Classical.choose_spec (two_other_neighbors hdeg (hadj_prev s))).1
    have hstep_ne : ∀ s b, step s b ≠ (w_k s).getVert k :=
      fun s => (Classical.choose_spec (two_other_neighbors hdeg (hadj_prev s))).2.1
    have hstep_sib : ∀ s, step s false ≠ step s true :=
      fun s => (Classical.choose_spec (two_other_neighbors hdeg (hadj_prev s))).2.2
    let proj : (Fin (k + 2) → Bool) → (Fin (k + 1) → Bool) :=
      fun t j => t j.castSucc
    refine ⟨fun t => step (proj t) (t (Fin.last (k + 1))),
            fun t => (w_k (proj t)).concat (hstep_adj (proj t) (t (Fin.last (k + 1)))),
            fun t => by rw [SimpleGraph.Walk.length_concat, hlen_k],
            fun t => by rw [walk_getVert_concat_of_le _ _ (by rw [hlen_k]; omega)]; exact hno_p (proj t),
            ?_, ?_⟩
    · intro t i hi
      by_cases hlt : i + 2 ≤ k + 1
      · rw [walk_getVert_concat_of_le _ _ (by rw [hlen_k]; omega),
            walk_getVert_concat_of_le _ _ (by rw [hlen_k]; omega)]
        exact hnb_k (proj t) i hlt
      · have hi_eq : i = k := by omega
        subst i
        have hget_end : ((w_k (proj t)).concat (hstep_adj (proj t) (t (Fin.last (k + 1))))).getVert (k + 2) =
            step (proj t) (t (Fin.last (k + 1))) := by
          have hl : ((w_k (proj t)).concat (hstep_adj (proj t) (t (Fin.last (k + 1))))).length = k + 2 := by
            rw [SimpleGraph.Walk.length_concat, hlen_k]
          rw [← hl, SimpleGraph.Walk.getVert_length]
        rw [walk_getVert_concat_of_le _ _ (by rw [hlen_k]; omega), hget_end]
        exact (hstep_ne (proj t) (t (Fin.last (k + 1)))).symm
    · intro t1 t2 hsup
      rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_concat] at hsup
      have hlen1 : (w_k (proj t1)).support.length = (w_k (proj t2)).support.length := by
        rw [(w_k _).length_support, (w_k _).length_support, hlen_k, hlen_k]
      obtain ⟨hpref, hlast⟩ := List.append_inj hsup hlen1
      have hproj : proj t1 = proj t2 := hsup_k (proj t1) (proj t2) hpref
      have heq_end : step (proj t1) (t1 (Fin.last (k + 1))) = step (proj t2) (t2 (Fin.last (k + 1))) := by
        simpa using hlast
      rw [← hproj] at heq_end
      have hbit : t1 (Fin.last (k + 1)) = t2 (Fin.last (k + 1)) := by
        by_contra hne
        cases hb1 : t1 (Fin.last (k + 1)) <;> cases hb2 : t2 (Fin.last (k + 1))
        · exact hne (hb1.trans hb2.symm)
        · rw [hb1, hb2] at heq_end; exact hstep_sib (proj t1) heq_end
        · rw [hb1, hb2] at heq_end; exact hstep_sib (proj t1) heq_end.symm
        · exact hne (hb1.trans hb2.symm)
      funext j
      refine Fin.lastCases hbit (fun j' => congrFun hproj j') j

private lemma girth9_order_ge_48 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬ cycleGraph n ⊑ G)
    (heven : Even (Fintype.card V))
    (h2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) :
    48 ≤ Fintype.card V := by
  obtain ⟨x, endpt, hne_x, hinj⟩ := cubic_moore_tree hconn hdeg 4 hgirth
  let T := Unit ⊕ (Fin 3 × (Fin 0 → Bool)) ⊕ (Fin 3 × (Fin 1 → Bool)) ⊕
           (Fin 3 × (Fin 2 → Bool)) ⊕ (Fin 3 × (Fin 3 → Bool))
  let f : T → V
    | Sum.inl _ => x
    | Sum.inr (Sum.inl t) => endpt 0 t
    | Sum.inr (Sum.inr (Sum.inl t)) => endpt 1 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => endpt 2 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => endpt 3 t
  have hf_inj : Injective f := by
    rintro (⟨⟩ | t1 | t1 | t1 | t1) (⟨⟩ | t2 | t2 | t2 | t2) h
    · rfl
    · exact absurd h.symm (hne_x 0 (by omega) t2)
    · exact absurd h.symm (hne_x 1 (by omega) t2)
    · exact absurd h.symm (hne_x 2 (by omega) t2)
    · exact absurd h.symm (hne_x 3 (by omega) t2)
    · exact absurd h (hne_x 0 (by omega) t1)
    · have := hinj 0 0 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hinj 0 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 0 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 0 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hne_x 1 (by omega) t1)
    · have := hinj 1 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 1 1 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hinj 1 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 1 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hne_x 2 (by omega) t1)
    · have := hinj 2 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 2 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 2 2 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hinj 2 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hne_x 3 (by omega) t1)
    · have := hinj 3 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 3 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 3 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 3 3 (by omega) (by omega) t1 t2 h; cases this; rfl
  have hge46 : 46 ≤ Fintype.card V := by
    have hle := Fintype.card_le_of_injective f hf_inj
    have hT : Fintype.card T = 46 := by simp [T]
    omega
  have hne46 : Fintype.card V ≠ 46 := h2p 23 prime_23
  obtain ⟨m, hm⟩ := heven
  omega

private lemma girth10_order_ge_66 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ 9 → ¬ cycleGraph n ⊑ G)
    (heven : Even (Fintype.card V))
    (hpow : ∀ k : ℕ, Fintype.card V ≠ 2 ^ k)
    (h2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) :
    66 ≤ Fintype.card V := by
  obtain ⟨x⟩ := hconn.nonempty
  have hpos : 0 < (G.neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg x]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
  have htx := cubic_half_tree hdeg hxy.symm
  have hty := cubic_half_tree hdeg hxy
  let ex : ∀ k, (Fin (k + 1) → Bool) → V := fun k => (htx k).choose
  let wx : ∀ k t, G.Walk x (ex k t) := fun k => (htx k).choose_spec.choose
  have hlenx : ∀ k t, (wx k t).length = k + 1 := fun k => (htx k).choose_spec.choose_spec.1
  have hnoy : ∀ k t, (wx k t).getVert 1 ≠ y := fun k => (htx k).choose_spec.choose_spec.2.1
  have hnbx : ∀ k t i, i + 2 ≤ k + 1 → (wx k t).getVert i ≠ (wx k t).getVert (i + 2) :=
    fun k => (htx k).choose_spec.choose_spec.2.2.1
  have hsupx : ∀ k t1 t2, (wx k t1).support = (wx k t2).support → t1 = t2 :=
    fun k => (htx k).choose_spec.choose_spec.2.2.2
  let ey : ∀ k, (Fin (k + 1) → Bool) → V := fun k => (hty k).choose
  let wy : ∀ k t, G.Walk y (ey k t) := fun k => (hty k).choose_spec.choose
  have hleny : ∀ k t, (wy k t).length = k + 1 := fun k => (hty k).choose_spec.choose_spec.1
  have hnox : ∀ k t, (wy k t).getVert 1 ≠ x := fun k => (hty k).choose_spec.choose_spec.2.1
  have hnby : ∀ k t i, i + 2 ≤ k + 1 → (wy k t).getVert i ≠ (wy k t).getVert (i + 2) :=
    fun k => (hty k).choose_spec.choose_spec.2.2.1
  have hsupy : ∀ k t1 t2, (wy k t1).support = (wy k t2).support → t1 = t2 :=
    fun k => (hty k).choose_spec.choose_spec.2.2.2
  have hpx : ∀ k, k ≤ 3 → ∀ t, (wx k t).IsPath := fun k hk t =>
    nonbacktracking_isPath (wx k t) (by rw [hlenx]; omega)
      (fun i hi => hnbx k t i (by rw [hlenx] at hi; exact hi)) hgirth
  have hpy : ∀ k, k ≤ 3 → ∀ t, (wy k t).IsPath := fun k hk t =>
    nonbacktracking_isPath (wy k t) (by rw [hleny]; omega)
      (fun i hi => hnby k t i (by rw [hleny] at hi; exact hi)) hgirth
  -- Every walk in Tree_x avoids x (at endpoint) and y (everywhere!)
  have hwx_ne_x : ∀ k, k ≤ 3 → ∀ t, ex k t ≠ x := by
    intro k hk t heq
    have hnd := (hpx k hk t).support_nodup
    have h0 : (wx k t).support[0]'(by rw [(wx k t).length_support]; omega) = x := by
      rw [← (wx k t).getVert_eq_support_getElem (by omega), (wx k t).getVert_zero]
    have hL : (wx k t).support[k + 1]'(by rw [(wx k t).length_support, hlenx]; omega) = ex k t := by
      rw [← (wx k t).getVert_eq_support_getElem (by rw [hlenx]), ← hlenx k t, (wx k t).getVert_length]
    have := (List.Nodup.getElem_inj_iff hnd).mp (h0.trans (heq.symm.trans hL.symm))
    omega
  have hwy_ne_y : ∀ k, k ≤ 3 → ∀ t, ey k t ≠ y := by
    intro k hk t heq
    have hnd := (hpy k hk t).support_nodup
    have h0 : (wy k t).support[0]'(by rw [(wy k t).length_support]; omega) = y := by
      rw [← (wy k t).getVert_eq_support_getElem (by omega), (wy k t).getVert_zero]
    have hL : (wy k t).support[k + 1]'(by rw [(wy k t).length_support, hleny]; omega) = ey k t := by
      rw [← (wy k t).getVert_eq_support_getElem (by rw [hleny]), ← hleny k t, (wy k t).getVert_length]
    have := (List.Nodup.getElem_inj_iff hnd).mp (h0.trans (heq.symm.trans hL.symm))
    omega
  have hwx_ne_y : ∀ k, k ≤ 3 → ∀ t, ex k t ≠ y := by
    intro k hk t heq
    let q : G.Walk x y := SimpleGraph.Walk.cons hxy .nil
    have hq_path : q.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [q, hxy.ne]
    let p : G.Walk x y := (wx k t).copy rfl heq
    have hp_path : p.IsPath := walk_isPath_copy (hpx k hk t) rfl heq
    have hp_len : p.length = k + 1 := by rw [SimpleGraph.Walk.length_copy, hlenx]
    have hpq : p ≠ q := by
      intro h
      have h1 := congrArg (fun w => w.getVert 1) h
      rw [walk_getVert_copy _ _ _ (by rw [hlenx]; omega)] at h1
      exact hnoy k t (by simpa [q] using h1)
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 p q (by simp [q, hp_len]; omega) hp_path hq_path hpq
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hp_len] at hL
    exact hgirth L h3 (by omega) hcyc
  have hwy_ne_x : ∀ k, k ≤ 3 → ∀ t, ey k t ≠ x := by
    intro k hk t heq
    let q : G.Walk y x := SimpleGraph.Walk.cons hxy.symm .nil
    have hq_path : q.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [q, hxy.ne.symm]
    let p : G.Walk y x := (wy k t).copy rfl heq
    have hp_path : p.IsPath := walk_isPath_copy (hpy k hk t) rfl heq
    have hp_len : p.length = k + 1 := by rw [SimpleGraph.Walk.length_copy, hleny]
    have hpq : p ≠ q := by
      intro h
      have h1 := congrArg (fun w => w.getVert 1) h
      rw [walk_getVert_copy _ _ _ (by rw [hleny]; omega)] at h1
      exact hnox k t (by simpa [q] using h1)
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 p q (by simp [q, hp_len]; omega) hp_path hq_path hpq
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hp_len] at hL
    exact hgirth L h3 (by omega) hcyc
  have hwy_not_mem_x : ∀ k, k ≤ 3 → ∀ t, x ∉ (wy k t).support := by
    intro k hk t hmem
    obtain ⟨r, hr_eq, hr_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
    let w' : G.Walk y x := (wy k t).takeUntil x hmem
    have hw'_path : w'.IsPath := (hpy k hk t).takeUntil hmem
    have hw'_len : w'.length ≤ k + 1 := (SimpleGraph.Walk.length_takeUntil_le_length _ hmem).trans (by rw [hleny])
    have hw'_pref : w'.support <+: (wy k t).support := SimpleGraph.Walk.support_takeUntil_prefix_support _ hmem
    have hw'_pos : 1 ≤ w'.length := by
      by_contra h0
      have : y = x := SimpleGraph.Walk.eq_of_length_eq_zero (p := w') (by omega)
      exact hxy.ne this.symm
    have hw'_g1 : w'.getVert 1 = (wy k t).getVert 1 := by
      have h1 := w'.getVert_eq_support_getElem hw'_pos
      have h2 := (wy k t).getVert_eq_support_getElem (n := 1) (by rw [hleny]; omega)
      rw [h1, h2]
      exact List.IsPrefix.getElem hw'_pref (by rw [w'.length_support]; omega)
    let q : G.Walk y x := SimpleGraph.Walk.cons hxy.symm .nil
    have hq_path : q.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [q, hxy.ne.symm]
    have hwq : w' ≠ q := by
      intro h
      have h1 := congrArg (fun w => w.getVert 1) h
      rw [hw'_g1] at h1
      exact hnox k t (by simpa [q] using h1)
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 w' q (by simp [q]; omega) hw'_path hq_path hwq
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hL
    exact hgirth L h3 (by omega) hcyc
  have hxy_disj : ∀ k1 k2, k1 ≤ 3 → k2 ≤ 3 → ∀ t1 t2, ex k1 t1 ≠ ey k2 t2 := by
    intro k1 k2 hk1 hk2 t1 t2 heq
    let q : G.Walk x (ex k1 t1) := SimpleGraph.Walk.cons hxy ((wy k2 t2).copy rfl heq.symm)
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨?_, (walk_isPath_copy (hpy k2 hk2 t2) rfl heq.symm).support_nodup⟩
      rw [SimpleGraph.Walk.support_copy]
      exact hwy_not_mem_x k2 hk2 t2
    have hq_len : q.length = k2 + 2 := by
      simp [q, SimpleGraph.Walk.length_copy, hleny]
    have hpq : wx k1 t1 ≠ q := by
      intro h
      have h1 := congrArg (fun w => w.getVert 1) h
      exact hnoy k1 t1 (by simpa [q] using h1)
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 (wx k1 t1) q
      (by rw [hlenx, hq_len]; omega) (hpx k1 hk1 t1) hq_path hpq
    rw [hlenx, hq_len] at hL
    exact hgirth L h3 (by omega) hcyc
  have hxx_inj : ∀ k1 k2, k1 ≤ 3 → k2 ≤ 3 → ∀ t1 t2,
      ex k1 t1 = ex k2 t2 → (⟨k1, t1⟩ : Σ k, Fin (k + 1) → Bool) = ⟨k2, t2⟩ := by
    intro k1 k2 hk1 hk2 t1 t2 heq
    by_cases hkeq : k1 = k2
    · subst hkeq
      by_cases hteq : t1 = t2
      · subst hteq; rfl
      · exfalso
        let w2 : G.Walk x (ex k1 t1) := (wx k1 t2).copy rfl heq.symm
        have hwne : wx k1 t1 ≠ w2 := by
          intro hweq
          have hsup : (wx k1 t1).support = (wx k1 t2).support := by
            have h1 := congrArg SimpleGraph.Walk.support hweq
            rwa [SimpleGraph.Walk.support_copy] at h1
          exact hteq (hsupx k1 t1 t2 hsup)
        obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 (wx k1 t1) w2
          (by rw [hlenx, SimpleGraph.Walk.length_copy, hlenx]; omega)
          (hpx k1 hk1 t1) (walk_isPath_copy (hpx k1 hk2 t2) rfl heq.symm) hwne
        rw [hlenx, SimpleGraph.Walk.length_copy, hlenx] at hL
        exact hgirth L h3 (by omega) hcyc
    · exfalso
      let w2 : G.Walk x (ex k1 t1) := (wx k2 t2).copy rfl heq.symm
      have hwne : wx k1 t1 ≠ w2 := by
        intro hweq
        have := congrArg SimpleGraph.Walk.length hweq
        rw [hlenx, SimpleGraph.Walk.length_copy, hlenx] at this
        omega
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 (wx k1 t1) w2
        (by rw [hlenx, SimpleGraph.Walk.length_copy, hlenx]; omega)
        (hpx k1 hk1 t1) (walk_isPath_copy (hpx k2 hk2 t2) rfl heq.symm) hwne
      rw [hlenx, SimpleGraph.Walk.length_copy, hlenx] at hL
      exact hgirth L h3 (by omega) hcyc
  have hyy_inj : ∀ k1 k2, k1 ≤ 3 → k2 ≤ 3 → ∀ t1 t2,
      ey k1 t1 = ey k2 t2 → (⟨k1, t1⟩ : Σ k, Fin (k + 1) → Bool) = ⟨k2, t2⟩ := by
    intro k1 k2 hk1 hk2 t1 t2 heq
    by_cases hkeq : k1 = k2
    · subst hkeq
      by_cases hteq : t1 = t2
      · subst hteq; rfl
      · exfalso
        let w2 : G.Walk y (ey k1 t1) := (wy k1 t2).copy rfl heq.symm
        have hwne : wy k1 t1 ≠ w2 := by
          intro hweq
          have hsup : (wy k1 t1).support = (wy k1 t2).support := by
            have h1 := congrArg SimpleGraph.Walk.support hweq
            rwa [SimpleGraph.Walk.support_copy] at h1
          exact hteq (hsupy k1 t1 t2 hsup)
        obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 (wy k1 t1) w2
          (by rw [hleny, SimpleGraph.Walk.length_copy, hleny]; omega)
          (hpy k1 hk1 t1) (walk_isPath_copy (hpy k1 hk2 t2) rfl heq.symm) hwne
        rw [hleny, SimpleGraph.Walk.length_copy, hleny] at hL
        exact hgirth L h3 (by omega) hcyc
    · exfalso
      let w2 : G.Walk y (ey k1 t1) := (wy k2 t2).copy rfl heq.symm
      have hwne : wy k1 t1 ≠ w2 := by
        intro hweq
        have := congrArg SimpleGraph.Walk.length hweq
        rw [hleny, SimpleGraph.Walk.length_copy, hleny] at this
        omega
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 9 (wy k1 t1) w2
        (by rw [hleny, SimpleGraph.Walk.length_copy, hleny]; omega)
        (hpy k1 hk1 t1) (walk_isPath_copy (hpy k2 hk2 t2) rfl heq.symm) hwne
      rw [hleny, SimpleGraph.Walk.length_copy, hleny] at hL
      exact hgirth L h3 (by omega) hcyc
  -- Combine both depth-4 half-trees (2 * 31 = 62 distinct vertices)
  let Half := Unit ⊕ (Fin 1 → Bool) ⊕ (Fin 2 → Bool) ⊕ (Fin 3 → Bool) ⊕ (Fin 4 → Bool)
  let fx : Half → V
    | Sum.inl _ => x
    | Sum.inr (Sum.inl t) => ex 0 t
    | Sum.inr (Sum.inr (Sum.inl t)) => ex 1 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => ex 2 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => ex 3 t
  let fy : Half → V
    | Sum.inl _ => y
    | Sum.inr (Sum.inl t) => ey 0 t
    | Sum.inr (Sum.inr (Sum.inl t)) => ey 1 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => ey 2 t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => ey 3 t
  let f : Half ⊕ Half → V
    | Sum.inl a => fx a
    | Sum.inr b => fy b
  have hfx_inj : Injective fx := by
    rintro (⟨⟩ | t1 | t1 | t1 | t1) (⟨⟩ | t2 | t2 | t2 | t2) h
    · rfl
    · exact absurd h.symm (hwx_ne_x 0 (by omega) t2)
    · exact absurd h.symm (hwx_ne_x 1 (by omega) t2)
    · exact absurd h.symm (hwx_ne_x 2 (by omega) t2)
    · exact absurd h.symm (hwx_ne_x 3 (by omega) t2)
    · exact absurd h (hwx_ne_x 0 (by omega) t1)
    · have := hxx_inj 0 0 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hxx_inj 0 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 0 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 0 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hwx_ne_x 1 (by omega) t1)
    · have := hxx_inj 1 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 1 1 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hxx_inj 1 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 1 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hwx_ne_x 2 (by omega) t1)
    · have := hxx_inj 2 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 2 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 2 2 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hxx_inj 2 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hwx_ne_x 3 (by omega) t1)
    · have := hxx_inj 3 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 3 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 3 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hxx_inj 3 3 (by omega) (by omega) t1 t2 h; cases this; rfl
  have hfy_inj : Injective fy := by
    rintro (⟨⟩ | t1 | t1 | t1 | t1) (⟨⟩ | t2 | t2 | t2 | t2) h
    · rfl
    · exact absurd h.symm (hwy_ne_y 0 (by omega) t2)
    · exact absurd h.symm (hwy_ne_y 1 (by omega) t2)
    · exact absurd h.symm (hwy_ne_y 2 (by omega) t2)
    · exact absurd h.symm (hwy_ne_y 3 (by omega) t2)
    · exact absurd h (hwy_ne_y 0 (by omega) t1)
    · have := hyy_inj 0 0 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hyy_inj 0 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 0 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 0 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hwy_ne_y 1 (by omega) t1)
    · have := hyy_inj 1 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 1 1 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hyy_inj 1 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 1 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hwy_ne_y 2 (by omega) t1)
    · have := hyy_inj 2 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 2 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 2 2 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hyy_inj 2 3 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hwy_ne_y 3 (by omega) t1)
    · have := hyy_inj 3 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 3 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 3 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hyy_inj 3 3 (by omega) (by omega) t1 t2 h; cases this; rfl
  have hfxy : ∀ a b : Half, fx a ≠ fy b := by
    rintro (⟨⟩ | t1 | t1 | t1 | t1) (⟨⟩ | t2 | t2 | t2 | t2) h
    · exact hxy.ne h
    · exact hwy_ne_x 0 (by omega) t2 h.symm
    · exact hwy_ne_x 1 (by omega) t2 h.symm
    · exact hwy_ne_x 2 (by omega) t2 h.symm
    · exact hwy_ne_x 3 (by omega) t2 h.symm
    · exact hwx_ne_y 0 (by omega) t1 h
    · exact hxy_disj 0 0 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 0 1 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 0 2 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 0 3 (by omega) (by omega) t1 t2 h
    · exact hwx_ne_y 1 (by omega) t1 h
    · exact hxy_disj 1 0 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 1 1 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 1 2 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 1 3 (by omega) (by omega) t1 t2 h
    · exact hwx_ne_y 2 (by omega) t1 h
    · exact hxy_disj 2 0 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 2 1 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 2 2 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 2 3 (by omega) (by omega) t1 t2 h
    · exact hwx_ne_y 3 (by omega) t1 h
    · exact hxy_disj 3 0 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 3 1 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 3 2 (by omega) (by omega) t1 t2 h
    · exact hxy_disj 3 3 (by omega) (by omega) t1 t2 h
  have hf_inj : Injective f := by
    rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (hfx_inj h)
    · exact absurd h (hfxy a b')
    · exact absurd h.symm (hfxy a' b)
    · exact congrArg Sum.inr (hfy_inj h)
  have hge62 : 62 ≤ Fintype.card V := by
    have hle := Fintype.card_le_of_injective f hf_inj
    have hcard : Fintype.card (Half ⊕ Half) = 62 := by simp [Half]
    omega
  have hne62 : Fintype.card V ≠ 62 := h2p 31 prime_31
  have hne64 : Fintype.card V ≠ 64 := hpow 6
  obtain ⟨m, hm⟩ := heven
  omega

/- ### Part 4: Universal independent spoke collars for girth 7 and girth 9 -/

private lemma cycle_arc_walk {V : Type} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (c : (cycleGraph m).Copy G) (s : Fin m) :
    ∀ d : ℕ, d < m →
      ∃ p : G.Walk (c s) (c ⟨(s.val + d) % m, Nat.mod_lt _ (by omega)⟩),
        p.length = d ∧
        (∀ r ≤ d, p.getVert r = c ⟨(s.val + r) % m, Nat.mod_lt _ (by omega)⟩) ∧
        p.IsPath := by
  intro d
  induction d with
  | zero =>
    intro _
    have h0 : (⟨(s.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = s := by
      ext; simp [Nat.mod_eq_of_lt s.isLt]
    refine ⟨SimpleGraph.Walk.nil.copy rfl (congrArg c h0.symm), by simp, ?_, ?_⟩
    · intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      rw [walk_getVert_copy _ _ _ (by simp), SimpleGraph.Walk.getVert_zero, h0]
    · exact walk_isPath_copy SimpleGraph.Walk.IsPath.nil rfl (congrArg c h0.symm)
  | succ d ih =>
    intro hd
    obtain ⟨p, hlen, hget, hpath⟩ := ih (by omega)
    let cur : Fin m := ⟨(s.val + d) % m, Nat.mod_lt _ (by omega)⟩
    have hadj : G.Adj (c cur) (c ⟨(s.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩) := by
      have h := copy_cycle_adj hm c cur
      have hidx : (⟨(cur.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨(s.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [cur]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s.val + d + 1 = s.val + (d + 1) by omega]
      rwa [hidx] at h
    refine ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hlen], ?_, ?_⟩
    · intro r hr
      by_cases hle : r ≤ d
      · rw [walk_getVert_concat_of_le _ _ (by rw [hlen]; exact hle)]
        exact hget r hle
      · have hr_eq : r = d + 1 := by omega
        subst hr_eq
        have hl : (p.concat hadj).length = d + 1 := by rw [SimpleGraph.Walk.length_concat, hlen]
        simpa [hl] using (p.concat hadj).getVert_length
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
      refine ⟨hpath.support_nodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      have hy_eq : y = c ⟨(s.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩ := List.mem_singleton.mp hy
      subst hxy; subst hy_eq
      obtain ⟨r, hr_eq, hr_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
      rw [hlen] at hr_le
      have h1 := hget r hr_le
      rw [hr_eq] at h1
      have hfin := c.injective h1
      have hval := congrArg Fin.val hfin
      simp only at hval
      have hs := s.isLt
      have hmod_r : (s.val + r) % m = if s.val + r < m then s.val + r else s.val + r - m := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show s.val + r = (s.val + r - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      have hmod_d : (s.val + (d + 1)) % m = if s.val + (d + 1) < m then s.val + (d + 1) else s.val + (d + 1) - m := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show s.val + (d + 1) = (s.val + (d + 1) - m) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmod_r, hmod_d] at hval
      split_ifs at hval <;> omega

private lemma odd_cycle_collar {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    {m : ℕ} (hm : m = 7 ∨ m = 9)
    (hgirth : ∀ n : ℕ, 3 ≤ n → n < m → ¬ cycleGraph n ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph m).Copy G) :
    ∃ w : Fin m ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin m, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin m, G.Adj u (w i) → G.Adj u (w j) → i = j) := by
  have hm3 : 3 ≤ m := by omega
  have hnext_prev_ne : ∀ i : Fin m,
      c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ≠
      c ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro i h
    have hval := congrArg Fin.val (c.injective h)
    simp only at hval
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0] at hval; simp [Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt (show m - 1 < m by omega)] at hval; omega
    · by_cases hlast : i.val = m - 1
      · rw [hlast] at hval
        have h1 : (m - 1 + 1) % m = 0 := by rw [show m - 1 + 1 = m by omega, Nat.mod_self]
        have h2 : (m - 1 + (m - 1)) % m = m - 2 := by
          rw [show m - 1 + (m - 1) = (m - 2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval; omega
      · have h1 : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (i.val + (m - 1)) % m = i.val - 1 := by
          rw [show i.val + (m - 1) = (i.val - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hval; omega
  have hprev_adj : ∀ i : Fin m,
      G.Adj (c i) (c ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    let prev : Fin m := ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
    have h := copy_cycle_adj hm3 c prev
    have hback : (⟨(prev.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
      ext; simp only [prev]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i.val + (m - 1) + 1 = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hback] at h
    exact h.symm
  have hthird : ∀ i : Fin m, ∃ z : V,
      G.Adj (c i) z ∧
      z ≠ c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∧
      z ≠ c ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ ∧
      ∀ x, G.Adj (c i) x →
        x = c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ∨
        x = c ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ ∨ x = z :=
    fun i => cubic_third_nbr hdeg (copy_cycle_adj hm3 c i) (hprev_adj i) (hnext_prev_ne i)
  let wfun : Fin m → V := fun i => (hthird i).choose
  have hw_adj : ∀ i, G.Adj (c i) (wfun i) := fun i => (hthird i).choose_spec.1
  have hw_ne_next : ∀ i, wfun i ≠ c ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
    fun i => (hthird i).choose_spec.2.1
  have hw_ne_prev : ∀ i, wfun i ≠ c ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ :=
    fun i => (hthird i).choose_spec.2.2.1
  -- Helper: shortest arc along c between distinct indices (1 <= d, 2 * d < m since m is odd)
  have hshort_arc : ∀ i j : Fin m, i ≠ j →
      ∃ (a b : Fin m) (d : ℕ) (p : G.Walk (c a) (c b)),
        ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧
        b.val = (a.val + d) % m ∧
        1 ≤ d ∧ 2 * d + 1 ≤ m ∧ p.length = d ∧ p.IsPath ∧
        (∀ z ∈ p.support, ∃ k : Fin m, z = c k) := by
    intro i j hij
    have hi := i.isLt; have hj := j.isLt
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    let d1 : ℕ := if i.val ≤ j.val then j.val - i.val else m + j.val - i.val
    have hd1_pos : 1 ≤ d1 := by dsimp [d1]; split_ifs <;> omega
    have hd1_lt : d1 < m := by dsimp [d1]; split_ifs <;> omega
    have hd1_end : (i.val + d1) % m = j.val := by
      dsimp [d1]; split_ifs
      · rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
      · rw [show i.val + (m + j.val - i.val) = j.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    by_cases hle : 2 * d1 + 1 ≤ m
    · obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c i d1 hd1_lt
      have hend : c ⟨(i.val + d1) % m, Nat.mod_lt _ (by omega)⟩ = c j := by congr 1; ext; exact hd1_end
      let p' : G.Walk (c i) (c j) := p.copy rfl hend
      refine ⟨i, j, d1, p', Or.inl ⟨rfl, rfl⟩, hd1_end.symm, hd1_pos, hle,
              by rw [SimpleGraph.Walk.length_copy, hlen], walk_isPath_copy hpath rfl hend, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      rw [hlen] at hr
      exact ⟨_, hget r hr⟩
    · let d2 : ℕ := m - d1
      have hd2_pos : 1 ≤ d2 := by omega
      have hd2_le : 2 * d2 + 1 ≤ m := by omega
      have hd2_lt : d2 < m := by omega
      have hd2_end : (j.val + d2) % m = i.val := by
        dsimp [d2, d1]; split_ifs
        · rw [show j.val + (m - (j.val - i.val)) = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show j.val + (m - (m + j.val - i.val)) = i.val by omega, Nat.mod_eq_of_lt hi]
      obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c j d2 hd2_lt
      have hend : c ⟨(j.val + d2) % m, Nat.mod_lt _ (by omega)⟩ = c i := by congr 1; ext; exact hd2_end
      let p' : G.Walk (c j) (c i) := p.copy rfl hend
      refine ⟨j, i, d2, p', Or.inr ⟨rfl, rfl⟩, hd2_end.symm, hd2_pos, hd2_le,
              by rw [SimpleGraph.Walk.length_copy, hlen], walk_isPath_copy hpath rfl hend, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      rw [hlen] at hr
      exact ⟨_, hget r hr⟩
  -- 1. Disjointness: c i ≠ wfun j
  have hdisj : ∀ i j : Fin m, c i ≠ wfun j := by
    intro i j heq
    have hji : j ≠ i := fun h => by subst h; exact (hw_adj j).ne heq
    obtain ⟨a, b, d, p, hab, hbmod, hd1, hd2, hlen, hpath, _⟩ := hshort_arc j i hji
    have hadj_ab : G.Adj (c a) (c b) := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact heq ▸ hw_adj j
      · subst a b; exact (heq ▸ hw_adj j).symm
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt
      have hd_eq1 : d = 1 := by omega
      subst hd_eq1
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b
        have hi_eq : i = ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := Fin.ext hbmod
        exact hw_ne_next j (hi_eq ▸ heq.symm)
      · subst a b
        have hj_eq : j.val = (i.val + 1) % m := hbmod
        have hi_lt := i.isLt
        have hi_eq : i = ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only; rw [hj_eq]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + 1 + (m - 1) = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        exact hw_ne_prev j (hi_eq ▸ heq.symm)
    let q : G.Walk (c a) (c b) := SimpleGraph.Walk.cons hadj_ab .nil
    have hq_path : q.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [q, hadj_ab.ne]
    have hpq : p ≠ q := fun h => by
      have := congrArg SimpleGraph.Walk.length h
      simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this; omega
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths (d + 1) p q (by simp [q, hlen]) hpath hq_path hpq
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hlen] at hL
    exact hgirth L h3 (by omega) hcyc
  -- 2. Injectivity: wfun i = wfun j → i = j
  have hw_inj : Injective wfun := by
    intro i j heq
    by_contra hij
    obtain ⟨a, b, d, p, hab, _, hd1, hd2, hlen, hpath, hp_in_c⟩ := hshort_arc i j hij
    have hwab : wfun a = wfun b := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact heq
      · subst a b; exact heq.symm
    have hab_ne : a ≠ b := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact hij
      · subst a b; exact Ne.symm hij
    let q : G.Walk (c a) (c b) :=
      SimpleGraph.Walk.cons (hw_adj a) (SimpleGraph.Walk.cons (hwab ▸ (hw_adj b).symm) .nil)
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hba : wfun a ≠ c b := Ne.symm (hdisj b a)
      have hcab : c a ≠ c b := fun h => hab_ne (c.injective h)
      simp [q, hdisj a a, hba, hcab]
    have hpq : p ≠ q := by
      intro h
      have hmem : wfun a ∈ p.support := by rw [h]; simp [q]
      obtain ⟨k, hk⟩ := hp_in_c (wfun a) hmem
      exact hdisj k a hk.symm
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths (d + 2) p q (by simp [q, hlen]) hpath hq_path hpq
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hlen] at hL
    exact hgirth L h3 (by omega) hcyc
  -- 3. Independence: ¬ G.Adj (wfun i) (wfun j)
  have hw_indep : ∀ i j : Fin m, ¬ G.Adj (wfun i) (wfun j) := by
    intro i j hadj
    have hij : i ≠ j := fun h => by subst h; exact hadj.ne rfl
    obtain ⟨a, b, d, p, hab, _, hd1, hd2, hlen, hpath, hp_in_c⟩ := hshort_arc i j hij
    have hadj_ab : G.Adj (wfun a) (wfun b) := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact hadj
      · subst a b; exact hadj.symm
    have hab_ne : a ≠ b := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact hij
      · subst a b; exact Ne.symm hij
    let q : G.Walk (c a) (c b) :=
      SimpleGraph.Walk.cons (hw_adj a)
        (SimpleGraph.Walk.cons hadj_ab
          (SimpleGraph.Walk.cons (hw_adj b).symm .nil))
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have h1 : wfun a ≠ c b := Ne.symm (hdisj b a)
      have h2 : wfun b ≠ c b := Ne.symm (hdisj b b)
      have h3 : c a ≠ c b := fun h => hab_ne (c.injective h)
      have h4 : wfun a ≠ wfun b := fun h => hab_ne (hw_inj h)
      simp [q, hdisj a a, hdisj a b, h1, h2, h3, h4]
    have hpq : p ≠ q := by
      intro h
      have hmem : wfun a ∈ p.support := by rw [h]; simp [q]
      obtain ⟨k, hk⟩ := hp_in_c (wfun a) hmem
      exact hdisj k a hk.symm
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths (d + 3) p q (by simp [q, hlen]) hpath hq_path hpq
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hlen] at hL
    exact hgirth L h3 (by omega) hcyc
  -- 4. Unique external spoke attachment (for m=7, d=3 uses complementary 4-arc to form C8!)
  have hu_uniq : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ wfun i) →
      ∀ i j : Fin m, G.Adj u (wfun i) → G.Adj u (wfun j) → i = j := by
    intro u huc huw i j hui huj
    by_contra hij
    obtain ⟨a, b, d, p, hab, hbmod, hd1, hd2, hlen, hpath, hp_in_c⟩ := hshort_arc i j hij
    have hua : G.Adj u (wfun a) := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact hui
      · subst a b; exact huj
    have hub : G.Adj u (wfun b) := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact huj
      · subst a b; exact hui
    have hab_ne : a ≠ b := by
      rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · subst a b; exact hij
      · subst a b; exact Ne.symm hij
    let q : G.Walk (c a) (c b) :=
      SimpleGraph.Walk.cons (hw_adj a)
        (SimpleGraph.Walk.cons hua.symm
          (SimpleGraph.Walk.cons hub
            (SimpleGraph.Walk.cons (hw_adj b).symm .nil)))
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have h1 : wfun a ≠ c b := Ne.symm (hdisj b a)
      have h2 : wfun b ≠ c b := Ne.symm (hdisj b b)
      have h3 : c a ≠ c b := fun h => hab_ne (c.injective h)
      have h4 : wfun a ≠ wfun b := fun h => hab_ne (hw_inj h)
      have h5 : c a ≠ u := Ne.symm (huc a)
      have h6 : wfun a ≠ u := Ne.symm (huw a)
      simp [q, hdisj a a, hdisj a b, h1, h2, h3, h4, h5, huc b, h6, huw b]
    by_cases hlt : d + 4 < m
    · have hpq : p ≠ q := by
        intro h
        have hmem : u ∈ p.support := by rw [h]; simp [q]
        obtain ⟨k, hk⟩ := hp_in_c u hmem
        exact huc k hk
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths (d + 4) p q (by simp [q, hlen]) hpath hq_path hpq
      simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hlen] at hL
      exact hgirth L h3 (by omega) hcyc
    · -- Only possible case: m = 7 and d = 3 -> complementary 4-arc from c b to c a + q gives C8!
      have hm7 : m = 7 := by omega
      have hd3 : d = 3 := by omega
      obtain ⟨pc, hclen, hcget, hcpath⟩ := cycle_arc_walk hm3 c b 4 (by omega)
      have hc_end : c ⟨(b.val + 4) % m, Nat.mod_lt _ (by omega)⟩ = c a := by
        congr 1; ext; simp only
        rw [hbmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show a.val + d + 4 = a.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      let pc' : G.Walk (c b) (c a) := pc.copy rfl hc_end
      have hpc'_len : pc'.length = 4 := by rw [SimpleGraph.Walk.length_copy, hclen]
      have hpc'_path : pc'.IsPath := walk_isPath_copy hcpath rfl hc_end
      let cyc : G.Walk (c a) (c a) := q.append pc'
      have hcyc_len : cyc.length = 8 := by
        simp [cyc, q, hpc'_len]
      have hcyc_nd : cyc.support.tail.Nodup := by
        have hsup : cyc.support = q.support ++ pc'.support.tail := SimpleGraph.Walk.support_append q pc'
        have htail : cyc.support.tail = q.support.tail ++ pc'.support.tail := by
          rw [hsup]; rfl
        rw [htail, List.nodup_append]
        refine ⟨hq_path.support_nodup.tail, hpc'_path.support_nodup.tail, ?_⟩
        intro z hz1 z2 hz2 hzz
        subst hzz
        have hz_in_pc : z ∈ pc.support := by
          have : z ∈ pc'.support := List.mem_of_mem_tail hz2
          rwa [SimpleGraph.Walk.support_copy] at this
        obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz_in_pc
        rw [hclen] at hr
        rw [hcget r hr] at hz1 hz2
        simp only [q, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
          List.mem_cons, List.not_mem_nil, or_false] at hz1
        rcases hz1 with h | h | h | h
        · exact hdisj _ a h
        · exact huc _ h.symm
        · exact hdisj _ b h
        · -- c ((b + r) % m) = c b -> r = 0, contradicting hz2 ∈ pc'.support.tail!
          have hfin := c.injective h
          have hval := congrArg Fin.val hfin
          simp only at hval
          have hr0 : r = 0 := by
            have hb := b.isLt
            by_cases hbr : b.val + r < m
            · rw [Nat.mod_eq_of_lt hbr] at hval; omega
            · rw [show b.val + r = (b.val + r - m) + m by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
              omega
          have hpc_nd := hpc'_path.support_nodup
          have hhead : pc'.support = c b :: pc'.support.tail := by
            have hne_nil : pc'.support ≠ [] := SimpleGraph.Walk.support_ne_nil pc'
            have hhd : pc'.support.head hne_nil = c b := SimpleGraph.Walk.head_support pc'
            exact (List.cons_head_tail hne_nil).symm.trans (congrArg (· :: pc'.support.tail) hhd)
          rw [hhead, List.nodup_cons] at hpc_nd
          rw [h] at hz2
          exact hpc_nd.1 hz2
      have h8 := copy_cycle_of_closed_walk cyc (by omega) hcyc_nd
      rw [hcyc_len] at h8
      exact hc8 h8
  exact ⟨⟨wfun, hw_inj⟩, hdisj, hw_adj, hw_indep, hu_uniq⟩

/- ### Part 5: Generic maximal shared-path exclusion (produces explicit `C_{2s}`) -/

private lemma no_maximal_shared_path {V : Type} {G : SimpleGraph V}
    {m k s : ℕ} (hm : 3 ≤ m) (hmk : m - k = s) (hk : 1 ≤ k) (hs : 4 ≤ s) (hsm : s < m)
    (hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ s → ¬ cycleGraph n ⊑ G)
    (hc2s : ¬ cycleGraph (2 * s) ⊑ G)
    (c1 c2 : (cycleGraph m).Copy G)
    (h0 : c1 ⟨0, by omega⟩ = c2 ⟨0, by omega⟩)
    (hk_eq : c1 ⟨k, by omega⟩ = c2 ⟨k, by omega⟩)
    (hne_hi : c1 ⟨k + 1, by omega⟩ ≠ c2 ⟨k + 1, by omega⟩)
    (hne_lo : c1 ⟨m - 1, by omega⟩ ≠ c2 ⟨m - 1, by omega⟩) :
    False := by
  have h1_path : ∀ r : ℕ, r ≤ s →
      ∃ p : G.Walk (c1 ⟨k, by omega⟩) (c1 ⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩),
        p.length = r ∧ p.IsPath ∧
        (r ≥ 1 → p.getVert 1 = c1 ⟨k + 1, by omega⟩) := by
    intro r hr
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm c1 ⟨k, by omega⟩ r (by omega)
    refine ⟨p, hlen, hpath, fun hr1 => ?_⟩
    rw [hget 1 hr1]
    congr 1; ext; simp [Nat.mod_eq_of_lt (show k + 1 < m by omega)]
  have h2_path : ∀ r : ℕ, r ≤ s →
      ∃ p : G.Walk (c2 ⟨k, by omega⟩) (c2 ⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩),
        p.length = r ∧ p.IsPath ∧
        (r ≥ 1 → p.getVert 1 = c2 ⟨k + 1, by omega⟩) := by
    intro r hr
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm c2 ⟨k, by omega⟩ r (by omega)
    refine ⟨p, hlen, hpath, fun hr1 => ?_⟩
    rw [hget 1 hr1]
    congr 1; ext; simp [Nat.mod_eq_of_lt (show k + 1 < m by omega)]
  have h1_rev : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ s - 1),
      ∃ p : G.Walk (c1 ⟨0, by omega⟩) (c1 ⟨k + r, by omega⟩),
        p.length = s - r ∧ p.IsPath ∧ p.getVert 1 = c1 ⟨m - 1, by omega⟩ := by
    intro r hr1 hr7
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm c1 ⟨k + r, by omega⟩ (s - r) (by omega)
    have hend : c1 ⟨((k + r) + (s - r)) % m, Nat.mod_lt _ (by omega)⟩ = c1 ⟨0, by omega⟩ := by
      congr 1; ext; simp [show k + r + (s - r) = m by omega, Nat.mod_self]
    let p' : G.Walk (c1 ⟨k + r, by omega⟩) (c1 ⟨0, by omega⟩) := p.copy rfl hend
    have hp'_len : p'.length = s - r := by rw [SimpleGraph.Walk.length_copy, hlen]
    have hp'_path : p'.IsPath := walk_isPath_copy hpath rfl hend
    have hp'_pen : p'.getVert (s - r - 1) = c1 ⟨m - 1, by omega⟩ := by
      rw [walk_getVert_copy _ _ _ (by omega), hget (s - r - 1) (by omega)]
      congr 1; ext; simp [show k + r + (s - r - 1) = m - 1 by omega, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    refine ⟨p'.reverse, by rw [SimpleGraph.Walk.length_reverse, hp'_len], hp'_path.reverse, ?_⟩
    rw [SimpleGraph.Walk.getVert_reverse p' 1, hp'_len]
    exact hp'_pen
  have h2_rev : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ s - 1),
      ∃ p : G.Walk (c2 ⟨0, by omega⟩) (c2 ⟨k + r, by omega⟩),
        p.length = s - r ∧ p.IsPath ∧ p.getVert 1 = c2 ⟨m - 1, by omega⟩ := by
    intro r hr1 hr7
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm c2 ⟨k + r, by omega⟩ (s - r) (by omega)
    have hend : c2 ⟨((k + r) + (s - r)) % m, Nat.mod_lt _ (by omega)⟩ = c2 ⟨0, by omega⟩ := by
      congr 1; ext; simp [show k + r + (s - r) = m by omega, Nat.mod_self]
    let p' : G.Walk (c2 ⟨k + r, by omega⟩) (c2 ⟨0, by omega⟩) := p.copy rfl hend
    have hp'_len : p'.length = s - r := by rw [SimpleGraph.Walk.length_copy, hlen]
    have hp'_path : p'.IsPath := walk_isPath_copy hpath rfl hend
    have hp'_pen : p'.getVert (s - r - 1) = c2 ⟨m - 1, by omega⟩ := by
      rw [walk_getVert_copy _ _ _ (by omega), hget (s - r - 1) (by omega)]
      congr 1; ext; simp [show k + r + (s - r - 1) = m - 1 by omega, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    refine ⟨p'.reverse, by rw [SimpleGraph.Walk.length_reverse, hp'_len], hp'_path.reverse, ?_⟩
    rw [SimpleGraph.Walk.getVert_reverse p' 1, hp'_len]
    exact hp'_pen
  have hint_disj : ∀ (r t : ℕ) (_ : 1 ≤ r) (_ : r ≤ s - 1) (_ : 1 ≤ t) (_ : t ≤ s - 1),
      c1 ⟨k + t, by omega⟩ ≠ c2 ⟨k + r, by omega⟩ := by
    intro r t hr1 hr7 ht1 ht7 heq
    by_cases hsum : r + t ≤ s
    · obtain ⟨p1, hl1, hp1, hg1⟩ := h1_path t (by omega)
      obtain ⟨p2, hl2, hp2, hg2⟩ := h2_path r (by omega)
      have ht_mod : (⟨(k + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + t, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt (show k + t < m by omega)]
      have hr_mod : (⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + r, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt (show k + r < m by omega)]
      have h1_end : c1 ⟨(k + t) % m, Nat.mod_lt _ (by omega)⟩ = c1 ⟨k + t, by omega⟩ := congrArg c1 ht_mod
      have h2_end : c2 ⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩ = c1 ⟨k + t, by omega⟩ :=
        (congrArg c2 hr_mod).trans heq.symm
      let q1 : G.Walk (c1 ⟨k, by omega⟩) (c1 ⟨k + t, by omega⟩) := p1.copy rfl h1_end
      let q2 : G.Walk (c1 ⟨k, by omega⟩) (c1 ⟨k + t, by omega⟩) := p2.copy hk_eq.symm h2_end
      have hq1_len : q1.length = t := by rw [SimpleGraph.Walk.length_copy, hl1]
      have hq2_len : q2.length = r := by rw [SimpleGraph.Walk.length_copy, hl2]
      have hq1_path : q1.IsPath := walk_isPath_copy hp1 rfl h1_end
      have hq2_path : q2.IsPath := walk_isPath_copy hp2 hk_eq.symm h2_end
      have hq_ne : q1 ≠ q2 := by
        intro h
        have h1 := congrArg (fun w => w.getVert 1) h
        have hv1 : q1.getVert 1 = c1 ⟨k + 1, by omega⟩ := by
          rw [walk_getVert_copy _ _ _ (by omega)]; exact hg1 ht1
        have hv2 : q2.getVert 1 = c2 ⟨k + 1, by omega⟩ := by
          rw [walk_getVert_copy _ _ _ (by omega)]; exact hg2 hr1
        exact hne_hi (hv1.symm.trans (h1.trans hv2))
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths s q1 q2 (by omega) hq1_path hq2_path hq_ne
      exact hgirth L h3 (by omega) hcyc
    · obtain ⟨p1, hl1, hp1, hg1⟩ := h1_rev t ht1 ht7
      obtain ⟨p2, hl2, hp2, hg2⟩ := h2_rev r hr1 hr7
      let q2 : G.Walk (c1 ⟨0, by omega⟩) (c1 ⟨k + t, by omega⟩) := p2.copy h0.symm heq.symm
      have hq2_len : q2.length = s - r := by rw [SimpleGraph.Walk.length_copy, hl2]
      have hq2_path : q2.IsPath := walk_isPath_copy hp2 h0.symm heq.symm
      have hq_ne : p1 ≠ q2 := by
        intro h
        have h1 := congrArg (fun w => w.getVert 1) h
        have hv2 : q2.getVert 1 = c2 ⟨m - 1, by omega⟩ := by
          rw [walk_getVert_copy _ _ _ (by omega)]; exact hg2
        exact hne_lo (hg1.symm.trans (h1.trans hv2))
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths s p1 q2 (by omega) hp1 hq2_path hq_ne
      exact hgirth L h3 (by omega) hcyc
  have hns : ¬ (s ≤ s - 1) := by omega
  let f : Fin (2 * s) → V := fun i =>
    if h : i.val ≤ s - 1 then c1 ⟨k + i.val, by omega⟩
    else if h8 : i.val = s then c1 ⟨0, by omega⟩
    else c2 ⟨k + (2 * s - i.val), by omega⟩
  have hf_inj : Injective f := by
    intro i j hij
    ext
    by_cases hi7 : i.val ≤ s - 1
    · by_cases hj7 : j.val ≤ s - 1
      · simp only [f, hi7, hj7, ↓reduceDIte] at hij
        have hval := congrArg Fin.val (c1.injective hij); simp only at hval; omega
      · by_cases hj8 : j.val = s
        · simp only [f, hi7, hj8, hns, ↓reduceDIte] at hij
          have hval := congrArg Fin.val (c1.injective hij); simp only at hval; omega
        · simp only [f, hi7, hj7, hj8, ↓reduceDIte] at hij
          by_cases hi0 : i.val = 0
          · have hfi : (⟨k + i.val, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; simp [hi0]
            rw [hfi, hk_eq] at hij
            have hval := congrArg Fin.val (c2.injective hij); simp only at hval; omega
          · exact absurd hij (hint_disj (2 * s - j.val) i.val (by omega) (by omega) (by omega) (by omega))
    · by_cases hi8 : i.val = s
      · by_cases hj7 : j.val ≤ s - 1
        · simp only [f, hi8, hj7, hns, ↓reduceDIte] at hij
          have hval := congrArg Fin.val (c1.injective hij); simp only at hval; omega
        · by_cases hj8 : j.val = s
          · omega
          · simp only [f, hi8, hj7, hj8, hns, ↓reduceDIte] at hij
            rw [h0] at hij
            have hval := congrArg Fin.val (c2.injective hij); simp only at hval; omega
      · by_cases hj7 : j.val ≤ s - 1
        · simp only [f, hi7, hi8, hj7, ↓reduceDIte] at hij
          by_cases hj0 : j.val = 0
          · have hfj : (⟨k + j.val, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; simp [hj0]
            rw [hfj, hk_eq] at hij
            have hval := congrArg Fin.val (c2.injective hij); simp only at hval; omega
          · exact absurd hij.symm (hint_disj (2 * s - i.val) j.val (by omega) (by omega) (by omega) (by omega))
        · by_cases hj8 : j.val = s
          · simp only [f, hi7, hi8, hj8, hns, ↓reduceDIte] at hij
            rw [h0] at hij
            have hval := congrArg Fin.val (c2.injective hij); simp only at hval; omega
          · simp only [f, hi7, hi8, hj7, hj8, ↓reduceDIte] at hij
            have hval := congrArg Fin.val (c2.injective hij); simp only at hval; omega
  have hf_adj : ∀ i : Fin (2 * s), G.Adj (f i) (f ⟨(i.val + 1) % (2 * s), Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases h6 : i.val ≤ s - 2
    · have h7 : i.val ≤ s - 1 := by omega
      have h7' : (i.val + 1) % (2 * s) ≤ s - 1 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [f, h7, h7', ↓reduceDIte]
      have h := copy_cycle_adj hm c1 ⟨k + i.val, by omega⟩
      have hidx : (⟨((k + i.val) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨k + (i.val + 1) % (2 * s), by omega⟩ := by
        ext; simp only
        rw [Nat.mod_eq_of_lt (show i.val + 1 < 2 * s by omega),
            Nat.mod_eq_of_lt (show k + i.val + 1 < m by omega)]
        omega
      rwa [hidx] at h
    · by_cases h7 : i.val = s - 1
      · have hle7 : i.val ≤ s - 1 := by omega
        have heq8' : (i.val + 1) % (2 * s) = s := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [f, hle7, heq8', hns, ↓reduceDIte]
        have h := copy_cycle_adj hm c1 ⟨k + i.val, by omega⟩
        have hidx : (⟨((k + i.val) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
          ext; simp only [show k + i.val + 1 = m by omega, Nat.mod_self]
        rwa [hidx] at h
      · by_cases h8 : i.val = s
        · have h9 : (i.val + 1) % (2 * s) = s + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hn7' : ¬ ((i.val + 1) % (2 * s) ≤ s - 1) := by omega
          have hn8' : ¬ ((i.val + 1) % (2 * s) = s) := by omega
          have hfi : f i = c2 ⟨0, by omega⟩ := by
            simp only [f, h8, hns, ↓reduceDIte]; exact h0
          have hfi' : f ⟨(i.val + 1) % (2 * s), Nat.mod_lt _ (by omega)⟩ = c2 ⟨k + (s - 1), by omega⟩ := by
            simp only [f, hn7', hn8', ↓reduceDIte]
            congr 1; ext; simp [h9]; omega
          rw [hfi, hfi']
          have h := copy_cycle_adj hm c2 ⟨k + (s - 1), by omega⟩
          have hidx : (⟨((k + (s - 1)) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
            ext; simp only [show k + (s - 1) + 1 = m by omega, Nat.mod_self]
          rw [hidx] at h
          exact h.symm
        · by_cases h14 : i.val ≤ 2 * s - 2
          · have hn7 : ¬ (i.val ≤ s - 1) := by omega
            have hn8 : ¬ (i.val = s) := by omega
            have h1mod : (i.val + 1) % (2 * s) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hn7' : ¬ ((i.val + 1) % (2 * s) ≤ s - 1) := by omega
            have hn8' : ¬ ((i.val + 1) % (2 * s) = s) := by omega
            simp only [f, hn7, hn8, hn7', hn8', ↓reduceDIte]
            have h := copy_cycle_adj hm c2 ⟨k + (2 * s - (i.val + 1) % (2 * s)), by omega⟩
            have hidx : (⟨(k + (2 * s - (i.val + 1) % (2 * s)) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨k + (2 * s - i.val), by omega⟩ := by
              ext; simp only
              rw [h1mod, show k + (2 * s - (i.val + 1)) + 1 = k + (2 * s - i.val) by omega,
                  Nat.mod_eq_of_lt (by omega)]
            rw [hidx] at h
            exact h.symm
          · have h15 : i.val = 2 * s - 1 := by omega
            have hn7 : ¬ (i.val ≤ s - 1) := by omega
            have hn8 : ¬ (i.val = s) := by omega
            have hzero : (i.val + 1) % (2 * s) = 0 := by
              rw [show i.val + 1 = 2 * s by omega, Nat.mod_self]
            have h7' : (i.val + 1) % (2 * s) ≤ s - 1 := by omega
            simp only [f, hn7, hn8, h7', ↓reduceDIte]
            have h := copy_cycle_adj hm c2 ⟨k, by omega⟩
            have hidx : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨k + (2 * s - i.val), by omega⟩ := by
              ext; simp only [show 2 * s - i.val = 1 by omega, Nat.mod_eq_of_lt (show k + 1 < m by omega)]
            rw [hidx] at h
            have hdst : c1 ⟨k + (i.val + 1) % (2 * s), by omega⟩ = c2 ⟨k, by omega⟩ := by
              have : (⟨k + (i.val + 1) % (2 * s), by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; simp [hzero]
              rw [this, hk_eq]
            rw [hdst]
            exact h.symm
  exact hc2s (copy_cycle_of_fin (by omega) f hf_inj hf_adj)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 V G _ _ hconn hnobr hdeg hvt hnbip htf _hpair hc4 hc5 hc6 hc8 _hext14
    heven hge24 hpow h2p hinv
  have hc3 : ¬ cycleGraph 3 ⊑ G := not_cycle3_of_tf htf
  by_cases hc16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by norm_num, by simpa using hc16⟩
  · by_cases hc7 : cycleGraph 7 ⊑ G
    · have hgirth7 : ∀ n : ℕ, 3 ≤ n → n < 7 → ¬ cycleGraph n ⊑ G := by
        intro n h3 h7
        interval_cases n
        · exact hc3
        · exact hc4
        · exact hc5
        · exact hc6
      have hcov7 : ∀ v : V, ∃ c : (cycleGraph 7).Copy G, c 0 = v :=
        vt_every_vertex_on_cycle (by omega) hvt hc7
      have hcollar7 : ∀ c : (cycleGraph 7).Copy G, ∃ w : Fin 7 ↪ V,
          (∀ i j, c i ≠ w j) ∧
          (∀ i, G.Adj (c i) (w i)) ∧
          (∀ i j : Fin 7, ¬ G.Adj (w i) (w j)) ∧
          (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
            ∀ i j : Fin 7, G.Adj u (w i) → G.Adj u (w j) → i = j) :=
        fun c => odd_cycle_collar hdeg (Or.inl rfl) hgirth7 hc8 c
      have hnoshare7 : ∀ c1 c2 : (cycleGraph 7).Copy G,
          c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 →
          c1 4 = c2 4 ∨ c1 6 = c2 6 := by
        intro c1 c2 h0 _ _ h3_eq
        by_contra hboth
        push Not at hboth
        exact no_maximal_shared_path (m := 7) (k := 3) (s := 4) (by omega) rfl (by omega) (by omega) (by omega)
          (fun n h3 h4 => hgirth7 n h3 (by omega)) hc8 c1 c2 h0 h3_eq hboth.1 hboth.2
      exact h1 V G hconn hnobr hdeg hvt hnbip htf hc4 hc5 hc6 hc7 hc8 hc16
        hcov7 hcollar7 hnoshare7 heven hge24 hpow h2p hinv
    · have hgirth9 : ∀ n : ℕ, 3 ≤ n → n ≤ 8 → ¬ cycleGraph n ⊑ G := by
        intro n h3 h8
        interval_cases n
        · exact hc3
        · exact hc4
        · exact hc5
        · exact hc6
        · exact hc7
        · exact hc8
      by_cases hc9 : cycleGraph 9 ⊑ G
      · have hge48 : 48 ≤ Fintype.card V :=
          girth9_order_ge_48 hconn hdeg hgirth9 heven h2p
        have hcov9 : ∀ v : V, ∃ c : (cycleGraph 9).Copy G, c 0 = v :=
          vt_every_vertex_on_cycle (by omega) hvt hc9
        have hcollar9 : ∀ c : (cycleGraph 9).Copy G, ∃ w : Fin 9 ↪ V,
            (∀ i j, c i ≠ w j) ∧
            (∀ i, G.Adj (c i) (w i)) ∧
            (∀ i j : Fin 9, ¬ G.Adj (w i) (w j)) ∧
            (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
              ∀ i j : Fin 9, G.Adj u (w i) → G.Adj u (w j) → i = j) :=
          fun c => odd_cycle_collar hdeg (Or.inr rfl) (fun n h3 h9 => hgirth9 n h3 (by omega)) hc8 c
        have hnoshare9 : ∀ c1 c2 : (cycleGraph 9).Copy G,
            c1 0 = c2 0 → c1 1 = c2 1 →
            c1 2 = c2 2 ∨ c1 8 = c2 8 := by
          intro c1 c2 h0 h1_eq
          by_contra hboth
          push Not at hboth
          exact no_maximal_shared_path (m := 9) (k := 1) (s := 8) (by omega) rfl (by omega) (by omega) (by omega)
            hgirth9 hc16 c1 c2 h0 h1_eq hboth.1 hboth.2
        exact h2 V G hconn hnobr hdeg hvt hnbip htf hc4 hc5 hc6 hc7 hc8 hc9 hc16
          hcov9 hcollar9 hnoshare9 heven hge48 hpow h2p hinv
      · have hgirth10 : ∀ n : ℕ, 3 ≤ n → n ≤ 9 → ¬ cycleGraph n ⊑ G := by
          intro n h3 h9
          by_cases h8 : n ≤ 8
          · exact hgirth9 n h3 h8
          · have : n = 9 := by omega
            subst this; exact hc9
        have hge66 : 66 ≤ Fintype.card V :=
          girth10_order_ge_66 hconn hdeg hgirth10 heven hpow h2p
        exact h3 V G hconn hnobr hdeg hvt hnbip htf hc4 hc5 hc6 hc7 hc8 hc9 hc16
          heven hge66 hpow h2p hinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1_H3_R1
