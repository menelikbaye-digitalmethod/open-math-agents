import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1
import Mathlib

/-!
# Girth-stratified Moore, collar, and shared-path reduction for bipartite cubic graphs of girth >= 10 (Erdos #64)

Step `H2` of `Erdos64.erdos_64.R4.H2.R1.H1.R1` concerns connected bridgeless cubic vertex-transitive
bipartite `{C4, C6, C8}`-free graphs `G` of even order `66 <= |V|` with `|V| != 2^k`, `|V| != 2p`
(`p` prime), and no transitive-commuting involution.

This reduction proves four unconditional structural and Moore theorems in Lean 4 and splits the
branch into girth `10` (`H1`), girth `12` (`H2`), and girth `>= 14` (`H3`), eliminating `C16` in
all branches:

1. **Generic cycle extraction from two distinct paths (`exists_cycle_of_two_paths`) and
   non-backtracking bipartite Moore tree (`bipartite_moore_even_depth`,
   `bipartite_moore_odd_depth`)**: for any depth `D >= 1`, if a cubic bipartite graph avoids all
   cycles of length `3 <= n <= 2D`, the non-backtracking walk tree of depth `D` from a root `x`
   embeds injectively into `V`, yielding:
   - for girth `>= 12` (`D = 5`, odd depths `1, 3, 5` in the opposite color class):
     `3 + 12 + 48 = 63 <= |B|`, hence **`126 <= |V|`** (nearly doubling `66 <= |V|`);
   - for girth `>= 14` (`D = 6`, even depths `0, 2, 4, 6` in the root color class):
     `1 + 6 + 24 + 96 = 127 <= |A|`, hence `254 <= |V|`; excluding `254 = 2 * 127` (`127` prime)
     and `256 = 2^8` with `Even |V|` upgrades the order bound to **`258 <= |V|`**.
2. **Universal independent spoke collars for girth `10` and girth `12` (`even_cycle_collar`)**:
   when `G` has girth `m in {10, 12}` and `cycleGraph m <= G`, vertex-transitivity places every
   vertex on an `m`-cycle, and every `m`-cycle `c` admits an injective `m`-spoke collar
   `w : Fin m -> V` disjoint from `c`, forming an independent set (`forall i j, not G.Adj (w i) (w j)`),
   such that every external vertex outside `c union w` has at most one neighbor in `w`.
3. **Maximal shared-path exclusion via explicit `C16` (`no_maximal_shared_path`)**:
   - for girth `10` (`H1`): no two `10`-cycles share a maximal `2`-edge path
     (`c1 0 = c2 0`, `c1 1 = c2 1`, `c1 2 = c2 2` implies `c1 3 = c2 3` or `c1 9 = c2 9`),
     else the two `8`-edge complementary arcs are internally disjoint and form an explicit `C16`;
   - for girth `12` (`H2`): no two `12`-cycles share a maximal `4`-edge path
     (`c1 0 = c2 0`, ..., `c1 4 = c2 4` implies `c1 5 = c2 5` or `c1 11 = c2 11`),
     else the two `8`-edge complementary arcs are internally disjoint and form an explicit `C16`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset Function

/-- Branch 1 (`girth = 10`): connected bridgeless cubic vertex-transitive bipartite graphs of even
order `66 <= |V|` (not `2^k` or `2p`, with no transitive-commuting involution) avoiding all odd
cycles, `C4`, `C6`, `C8`, and `C16`, containing a `10`-cycle through every vertex, where every
`10`-cycle has an independent `10`-spoke collar with unique external attachment and no two
`10`-cycles share a maximal `2`-edge path. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    cycleGraph 10 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 10).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 10).Copy G, ∃ w : Fin 10 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 10, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 10, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 10).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 →
      c1 3 = c2 3 ∨ c1 9 = c2 9) →
    Even (Fintype.card V) →
    66 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Branch 2 (`girth = 12`): connected bridgeless cubic vertex-transitive bipartite graphs of even
order `126 <= |V|` (not `2^k` or `2p`, with no transitive-commuting involution) avoiding all odd
cycles, `C4`, `C6`, `C8`, `C10`, and `C16`, containing a `12`-cycle through every vertex, where
every `12`-cycle has an independent `12`-spoke collar with unique external attachment and no two
`12`-cycles share a maximal `4`-edge path. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    cycleGraph 12 ⊑ G →
    (¬ cycleGraph 16 ⊑ G) →
    (∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j)) →
    (∀ c1 c2 : (cycleGraph 12).Copy G,
      c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
      c1 5 = c2 5 ∨ c1 11 = c2 11) →
    Even (Fintype.card V) →
    126 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Branch 3 (`girth >= 14`): connected bridgeless cubic vertex-transitive bipartite graphs of even
order `258 <= |V|` (not `2^k` or `2p`, with no transitive-commuting involution) avoiding all odd
cycles together with `C4`, `C6`, `C8`, `C10`, `C12`, and `C16`. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    G.IsBipartite →
    (∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 6 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (¬ cycleGraph 10 ⊑ G) →
    (¬ cycleGraph 12 ⊑ G) →
    (¬ cycleGraph 16 ⊑ G) →
    Even (Fintype.card V) →
    258 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

section DecidableHelpers

private lemma fin2_bool_ne : ∀ x y : Fin 2, x ≠ y → decide (x = 1) ≠ decide (y = 1) := by decide

private lemma bool_ne_iff_not : ∀ x y : Bool, x ≠ y ↔ x = !y := by decide

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private lemma prime_127 : Nat.Prime 127 := by decide

end DecidableHelpers

open scoped Classical

section Helpers

/- ### Part 1: Basic bipartite, cubic, and cycle-copy utilities -/

private lemma exists_bool_coloring {V : Type} {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ col : V → Bool, ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b := by
  obtain ⟨c⟩ := hbip
  exact ⟨fun v => decide (c v = 1), fun _ _ hab => fin2_bool_ne _ _ (c.valid hab)⟩

private lemma col_eq_not_of_adj {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b : V} (hab : G.Adj a b) :
    col a = !(col b) :=
  (bool_ne_iff_not (col a) (col b)).mp (hcol hab)

private lemma col_walk_parity {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) :
    ∀ {u v : V} (p : G.Walk u v), col v = if p.length % 2 = 0 then col u else !(col u)
  | _, _, .nil => by simp
  | _, _, .cons h p => by
    have ih := col_walk_parity hcol p
    have h1 := col_eq_not_of_adj hcol h
    rw [ih]
    simp only [SimpleGraph.Walk.length_cons]
    by_cases hpar : p.length % 2 = 0
    · have hpar' : (p.length + 1) % 2 ≠ 0 := by omega
      simp [hpar, hpar', h1]
    · have hpar' : (p.length + 1) % 2 = 0 := by omega
      simp [hpar, hpar', h1]

private lemma bipartite_cubic_balanced {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ x, G.degree x = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) (c0 : Bool) :
    Fintype.card V = 2 * (Finset.univ.filter (fun v : V => col v = c0)).card := by
  let A : Finset V := Finset.univ.filter (fun v : V => col v = c0)
  let B : Finset V := Finset.univ.filter (fun v : V => col v = !c0)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun v hvA hvB => ?_
    have h1 : col v = c0 := (Finset.mem_filter.mp hvA).2
    have h2 : col v = !c0 := (Finset.mem_filter.mp hvB).2
    rw [h1] at h2
    cases c0 <;> simp at h2
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    cases c0 <;> cases col v <;> simp
  have hcard_union : Fintype.card V = A.card + B.card := by
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = (A ∪ B).card := by rw [← hunion]
      _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hA_nb : ∀ a ∈ A, B.filter (fun b => G.Adj a b) = G.neighborFinset a := by
    intro a ha
    have ha_col : col a = c0 := (Finset.mem_filter.mp ha).2
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, B]
    refine ⟨fun h => h.2, fun hab => ⟨?_, hab⟩⟩
    have hne := hcol hab
    rw [ha_col] at hne
    exact ((bool_ne_iff_not _ _).mp hne.symm)
  have hB_nb : ∀ b ∈ B, A.filter (fun a => G.Adj a b) = G.neighborFinset b := by
    intro b hb
    have hb_col : col b = !c0 := (Finset.mem_filter.mp hb).2
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset, A]
    refine ⟨fun h => h.2.symm, fun hba => ⟨?_, hba.symm⟩⟩
    have hne := hcol hba
    rw [hb_col] at hne
    have := (bool_ne_iff_not _ _).mp hne.symm
    simpa using this
  have hsumA : ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0) = 3 * A.card := by
    calc ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0)
        = ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card :=
            Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
      _ = ∑ a ∈ A, 3 := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hA_nb a ha, SimpleGraph.card_neighborFinset_eq_degree, hdeg a]
      _ = 3 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumB : ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then 1 else 0) = 3 * B.card := by
    calc ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then 1 else 0)
        = ∑ b ∈ B, (A.filter (fun a => G.Adj a b)).card :=
            Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
      _ = ∑ b ∈ B, 3 := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [hB_nb b hb, SimpleGraph.card_neighborFinset_eq_degree, hdeg b]
      _ = 3 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have heq : 3 * A.card = 3 * B.card := by
    rw [← hsumA, ← hsumB, Finset.sum_comm]
  show Fintype.card V = 2 * A.card
  omega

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
    rw [h2]
    ext
    simp [Fin.add_def]
  rcases hij with hji | hij
  · have hi := hstep j i hji
    rw [hi]
    exact (hadj j).symm
  · have hj := hstep i j hij
    rw [hj]
    exact hadj i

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

private lemma copy_cycle_adj_fin {V : Type} {G : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (c : (cycleGraph n).Copy G) (i : Fin n) :
    G.Adj (c i) (c (i + ⟨1, by omega⟩)) := by
  have h : i + ⟨1, by omega⟩ = ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    ext; simp [Fin.add_def]
  rw [h]
  exact copy_cycle_adj hn c i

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

/- ### Part 3: Generic bipartite cubic Moore tree bound -/

private lemma bipartite_moore_tree {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (D : ℕ) (hD : 1 ≤ D)
    (hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ 2 * D → ¬ cycleGraph n ⊑ G) :
    ∃ (x : V) (endpt : ∀ k : ℕ, (Fin 3 × (Fin k → Bool)) → V),
      col x = false ∧
      (∀ k t, col (endpt k t) = if (k + 1) % 2 = 0 then false else true) ∧
      (∀ k, k + 1 ≤ D → ∀ t, endpt k t ≠ x) ∧
      (∀ k1 k2, k1 + 1 ≤ D → k2 + 1 ≤ D → ∀ t1 t2,
        endpt k1 t1 = endpt k2 t2 → (⟨k1, t1⟩ : Σ k, Fin 3 × (Fin k → Bool)) = ⟨k2, t2⟩) := by
  let A : Finset V := Finset.univ.filter (fun v : V => col v = false)
  have hbal : Fintype.card V = 2 * A.card := bipartite_cubic_balanced hdeg col hcol false
  have hA_pos : 0 < A.card := by
    obtain ⟨v0⟩ := hconn.nonempty
    have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
    omega
  obtain ⟨x, hxA⟩ := Finset.card_pos.mp hA_pos
  have hx_col : col x = false := (Finset.mem_filter.mp hxA).2
  -- Layer 1: 3 neighbors of x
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
  -- Recursive construction of non-backtracking walks of length k + 1 from x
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
  -- Every non-backtracking walk of length <= D is a path (any repeat creates a cycle of length <= D <= 2D)
  have hwalk_path : ∀ k, k + 1 ≤ D → ∀ t, (walk k t).IsPath := by
    intro k hk t
    rw [SimpleGraph.Walk.isPath_def]
    by_contra hnotnd
    -- Find a minimal-span pair a < b <= k + 1 with getVert a = getVert b
    have hex_dup : ∃ span : ℕ, ∃ a : ℕ, 1 ≤ span ∧ a + span ≤ k + 1 ∧
        (walk k t).getVert a = (walk k t).getVert (a + span) := by
      rw [List.nodup_iff_injective_getElem] at hnotnd
      unfold Function.Injective at hnotnd
      push Not at hnotnd
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnotnd
      have hlen_s : (walk k t).support.length = k + 2 := by rw [(walk k t).length_support, hlen]
      have hij : i ≠ j := fun h => hne (Fin.ext h)
      have hgi : (walk k t).getVert i = (walk k t).support[i]'hi :=
        (walk k t).getVert_eq_support_getElem (by rw [hlen]; omega)
      have hgj : (walk k t).getVert j = (walk k t).support[j]'hj :=
        (walk k t).getVert_eq_support_getElem (by rw [hlen]; omega)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine ⟨j - i, i, by omega, by omega, ?_⟩
        rw [show i + (j - i) = j by omega, hgi, hgj]
        exact heq
      · refine ⟨i - j, j, by omega, by omega, ?_⟩
        rw [show j + (i - j) = i by omega, hgj, hgi]
        exact heq.symm
    let s0 : ℕ := Nat.find hex_dup
    obtain ⟨a, hs1, has, hga⟩ := Nat.find_spec hex_dup
    have hs_min : ∀ s' < s0, ∀ a', 1 ≤ s' → a' + s' ≤ k + 1 →
        (walk k t).getVert a' ≠ (walk k t).getVert (a' + s') := by
      intro s' hs' a' h1 hle heq
      exact Nat.find_min hex_dup hs' ⟨a', h1, hle, heq⟩
    have hs_ne1 : s0 ≠ 1 := by
      intro h1
      change (walk k t).getVert a = (walk k t).getVert (a + s0) at hga
      have hga' : (walk k t).getVert a = (walk k t).getVert (a + 1) := by
        simpa [h1] using hga
      have hadj := (walk k t).adj_getVert_succ (i := a) (by rw [hlen]; omega)
      exact hadj.ne hga'
    have hs_ne2 : s0 ≠ 2 := by
      intro h2
      change (walk k t).getVert a = (walk k t).getVert (a + s0) at hga
      have hga' : (walk k t).getVert a = (walk k t).getVert (a + 2) := by
        simpa [h2] using hga
      exact hnb k t a (by omega) hga'
    have hs_ge3 : 3 ≤ s0 := by omega
    have hcyc : cycleGraph s0 ⊑ G := by
      refine copy_cycle_of_fin hs_ge3 (fun i : Fin s0 => (walk k t).getVert (a + i.val)) ?_ ?_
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
          have h := (walk k t).adj_getVert_succ (i := a + i.val) (by rw [hlen]; omega)
          rwa [show a + i.val + 1 = a + (i.val + 1) by omega] at h
        · have hilast : i.val = s0 - 1 := by omega
          have hmod : (i.val + 1) % s0 = 0 := by
            rw [hilast, show s0 - 1 + 1 = s0 by omega, Nat.mod_self]
          simp only [hmod, Nat.add_zero]
          rw [hga]
          have h := (walk k t).adj_getVert_succ (i := a + i.val) (by rw [hlen]; omega)
          rwa [show a + i.val + 1 = a + s0 by omega] at h
    exact hgirth s0 hs_ge3 (by omega) hcyc
  -- Now package everything
  refine ⟨x, endpt, hx_col, ?_, ?_, ?_⟩
  · intro k t
    have hc := col_walk_parity hcol (walk k t)
    rw [hlen k t, hx_col] at hc
    simpa using hc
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

private lemma girth12_order_ge_126 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hnoodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc6 : ¬ cycleGraph 6 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G) (hc10 : ¬ cycleGraph 10 ⊑ G) :
    126 ≤ Fintype.card V := by
  have hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ 10 → ¬ cycleGraph n ⊑ G := by
    intro n h3 h10
    interval_cases n
    · exact hnoodd 1 (by omega)
    · exact hc4
    · exact hnoodd 2 (by omega)
    · exact hc6
    · exact hnoodd 3 (by omega)
    · exact hc8
    · exact hnoodd 4 (by omega)
    · exact hc10
  obtain ⟨x, endpt, _, hcol_e, _, hinj⟩ :=
    bipartite_moore_tree hconn hdeg col hcol 5 (by omega) hgirth
  let B : Finset V := Finset.univ.filter (fun v : V => col v = true)
  have hbal : Fintype.card V = 2 * B.card := bipartite_cubic_balanced hdeg col hcol true
  let T := (Fin 3 × (Fin 0 → Bool)) ⊕ (Fin 3 × (Fin 2 → Bool)) ⊕ (Fin 3 × (Fin 4 → Bool))
  let f : T → V
    | Sum.inl t => endpt 0 t
    | Sum.inr (Sum.inl t) => endpt 2 t
    | Sum.inr (Sum.inr t) => endpt 4 t
  have hf_mem : ∀ z : T, f z ∈ B := by
    rintro (t | t | t) <;>
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [f] using hcol_e _ t
  have hf_inj : Injective f := by
    rintro (t1 | t1 | t1) (t2 | t2 | t2) h
    · have := hinj 0 0 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hinj 0 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 0 4 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 2 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 2 2 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hinj 2 4 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 4 0 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 4 2 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 4 4 (by omega) (by omega) t1 t2 h; cases this; rfl
  have hB_ge63 : 63 ≤ B.card := by
    have hsub : Finset.univ.image f ⊆ B := by
      intro v hv
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
      exact hf_mem z
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ] at hle
    have hT : Fintype.card T = 63 := by simp [T]
    omega
  omega

private lemma girth14_order_ge_258 {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ z, G.degree z = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hnoodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (hc4 : ¬ cycleGraph 4 ⊑ G) (hc6 : ¬ cycleGraph 6 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G) (hc10 : ¬ cycleGraph 10 ⊑ G)
    (hc12 : ¬ cycleGraph 12 ⊑ G)
    (heven : Even (Fintype.card V))
    (hpow : ∀ k : ℕ, Fintype.card V ≠ 2 ^ k)
    (h2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) :
    258 ≤ Fintype.card V := by
  have hgirth : ∀ n : ℕ, 3 ≤ n → n ≤ 12 → ¬ cycleGraph n ⊑ G := by
    intro n h3 h12
    interval_cases n
    · exact hnoodd 1 (by omega)
    · exact hc4
    · exact hnoodd 2 (by omega)
    · exact hc6
    · exact hnoodd 3 (by omega)
    · exact hc8
    · exact hnoodd 4 (by omega)
    · exact hc10
    · exact hnoodd 5 (by omega)
    · exact hc12
  obtain ⟨x, endpt, hx_col, hcol_e, hne_x, hinj⟩ :=
    bipartite_moore_tree hconn hdeg col hcol 6 (by omega) hgirth
  let A : Finset V := Finset.univ.filter (fun v : V => col v = false)
  have hbal : Fintype.card V = 2 * A.card := bipartite_cubic_balanced hdeg col hcol false
  let T := Unit ⊕ (Fin 3 × (Fin 1 → Bool)) ⊕ (Fin 3 × (Fin 3 → Bool)) ⊕ (Fin 3 × (Fin 5 → Bool))
  let f : T → V
    | Sum.inl _ => x
    | Sum.inr (Sum.inl t) => endpt 1 t
    | Sum.inr (Sum.inr (Sum.inl t)) => endpt 3 t
    | Sum.inr (Sum.inr (Sum.inr t)) => endpt 5 t
  have hf_mem : ∀ z : T, f z ∈ A := by
    rintro (⟨⟩ | t | t | t)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_col⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f] using hcol_e 1 t⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f] using hcol_e 3 t⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f] using hcol_e 5 t⟩
  have hf_inj : Injective f := by
    rintro (⟨⟩ | t1 | t1 | t1) (⟨⟩ | t2 | t2 | t2) h
    · rfl
    · exact absurd h.symm (hne_x 1 (by omega) t2)
    · exact absurd h.symm (hne_x 3 (by omega) t2)
    · exact absurd h.symm (hne_x 5 (by omega) t2)
    · exact absurd h (hne_x 1 (by omega) t1)
    · have := hinj 1 1 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hinj 1 3 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 1 5 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hne_x 3 (by omega) t1)
    · have := hinj 3 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 3 3 (by omega) (by omega) t1 t2 h; cases this; rfl
    · have := hinj 3 5 (by omega) (by omega) t1 t2 h; cases this
    · exact absurd h (hne_x 5 (by omega) t1)
    · have := hinj 5 1 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 5 3 (by omega) (by omega) t1 t2 h; cases this
    · have := hinj 5 5 (by omega) (by omega) t1 t2 h; cases this; rfl
  have hA_ge127 : 127 ≤ A.card := by
    have hsub : Finset.univ.image f ⊆ A := by
      intro v hv
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv
      exact hf_mem z
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ] at hle
    have hT : Fintype.card T = 127 := by simp [T]
    omega
  have hge254 : 254 ≤ Fintype.card V := by omega
  have hne254 : Fintype.card V ≠ 254 := h2p 127 prime_127
  have hne256 : Fintype.card V ≠ 256 := hpow 8
  obtain ⟨m, hm⟩ := heven
  omega

/- ### Part 4: Cycle arc walks and universal independent spoke collars for girth 10 and 12 -/

private lemma cycle_arc_walk {V : Type} {G : SimpleGraph V} {m : ℕ} (hm : 3 ≤ m)
    (c : (cycleGraph m).Copy G) (s : Fin m) :
    ∀ d : ℕ, d < m →
      ∃ p : G.Walk (c s) (c ⟨(s.val + d) % m, Nat.mod_lt _ (by omega)⟩),
        p.length = d ∧
        (∀ r, r ≤ d → p.getVert r = c ⟨(s.val + r) % m, Nat.mod_lt _ (by omega)⟩) ∧
        p.IsPath := by
  intro d
  induction d with
  | zero =>
    intro _
    have hs : c ⟨(s.val + 0) % m, Nat.mod_lt _ (by omega)⟩ = c s := by
      congr 1; ext; simp [Nat.mod_eq_of_lt s.isLt]
    refine ⟨SimpleGraph.Walk.nil.copy rfl hs.symm, by simp, ?_, walk_isPath_copy .nil rfl hs.symm⟩
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    rw [walk_getVert_copy _ _ _ (by simp), SimpleGraph.Walk.getVert_zero, hs]
  | succ d ih =>
    intro hd
    obtain ⟨p, hlen, hget, hpath⟩ := ih (by omega)
    let v_d : Fin m := ⟨(s.val + d) % m, Nat.mod_lt _ (by omega)⟩
    let v_s : Fin m := ⟨(s.val + (d + 1)) % m, Nat.mod_lt _ (by omega)⟩
    have hadj : G.Adj (c v_d) (c v_s) := by
      have h := copy_cycle_adj hm c v_d
      have hmod : (⟨(v_d.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = v_s := by
        ext; simp only [v_d, v_s]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [hmod] at h
    refine ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat, hlen], ?_, ?_⟩
    · intro r hr
      by_cases hle : r ≤ d
      · rw [walk_getVert_concat_of_le _ _ (by rw [hlen]; omega)]
        exact hget r hle
      · have hr_eq : r = d + 1 := by omega
        subst hr_eq
        have hlen' : (p.concat hadj).length = d + 1 := by rw [SimpleGraph.Walk.length_concat, hlen]
        calc (p.concat hadj).getVert (d + 1)
            = (p.concat hadj).getVert (p.concat hadj).length := by rw [hlen']
          _ = c v_s := SimpleGraph.Walk.getVert_length _
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat, List.nodup_append]
      refine ⟨hpath.support_nodup, List.nodup_singleton _, ?_⟩
      intro z hz1 z2 hz2 hzz
      subst hzz
      simp only [List.mem_singleton] at hz2
      subst hz2
      obtain ⟨r, hzr, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz1
      rw [hlen] at hr
      rw [hget r hr] at hzr
      have hfin := c.injective hzr
      have hval : (s.val + r) % m = (s.val + (d + 1)) % m := congrArg Fin.val hfin
      have hs_lt : s.val < m := s.isLt
      by_cases hsr : s.val + r < m
      · rw [Nat.mod_eq_of_lt hsr] at hval
        by_cases hsd : s.val + (d + 1) < m
        · rw [Nat.mod_eq_of_lt hsd] at hval; omega
        · rw [show s.val + (d + 1) = (s.val + (d + 1) - m) + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
          omega
      · rw [show s.val + r = (s.val + r - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        rw [show s.val + (d + 1) = (s.val + (d + 1) - m) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        omega

private lemma even_cycle_collar {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (col : V → Bool) (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    {m : ℕ} (hm10 : 10 ≤ m) (hmeven : Even m)
    (hgirth : ∀ n : ℕ, 3 ≤ n → n < m → ¬ cycleGraph n ⊑ G)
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
  -- Helper: shortest arc along c between any two distinct indices has length 1 <= d <= m / 2
  have hshort_arc : ∀ i j : Fin m, i ≠ j →
      ∃ (a b : Fin m) (d : ℕ) (p : G.Walk (c a) (c b)),
        ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧
        b.val = (a.val + d) % m ∧
        1 ≤ d ∧ 2 * d ≤ m ∧ p.length = d ∧ p.IsPath ∧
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
    by_cases hle : 2 * d1 ≤ m
    · obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c i d1 hd1_lt
      have hend : c ⟨(i.val + d1) % m, Nat.mod_lt _ (by omega)⟩ = c j := by
        congr 1; ext; exact hd1_end
      let p' : G.Walk (c i) (c j) := p.copy rfl hend
      refine ⟨i, j, d1, p', Or.inl ⟨rfl, rfl⟩, hd1_end.symm, hd1_pos, hle,
              by rw [SimpleGraph.Walk.length_copy, hlen],
              walk_isPath_copy hpath rfl hend, ?_⟩
      intro z hz
      rw [SimpleGraph.Walk.support_copy] at hz
      obtain ⟨r, rfl, hr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hz
      rw [hlen] at hr
      exact ⟨_, hget r hr⟩
    · let d2 : ℕ := m - d1
      have hd2_pos : 1 ≤ d2 := by omega
      have hd2_le : 2 * d2 ≤ m := by omega
      have hd2_lt : d2 < m := by omega
      have hd2_end : (j.val + d2) % m = i.val := by
        dsimp [d2, d1]; split_ifs
        · rw [show j.val + (m - (j.val - i.val)) = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · rw [show j.val + (m - (m + j.val - i.val)) = i.val by omega, Nat.mod_eq_of_lt hi]
      obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c j d2 hd2_lt
      have hend : c ⟨(j.val + d2) % m, Nat.mod_lt _ (by omega)⟩ = c i := by
        congr 1; ext; exact hd2_end
      let p' : G.Walk (c j) (c i) := p.copy rfl hend
      refine ⟨j, i, d2, p', Or.inr ⟨rfl, rfl⟩, hd2_end.symm, hd2_pos, hd2_le,
              by rw [SimpleGraph.Walk.length_copy, hlen],
              walk_isPath_copy hpath rfl hend, ?_⟩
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
        have hi_lt := i.isLt; have hj_lt := j.isLt
        have hi_eq : i = ⟨(j.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
          ext; simp only; rw [hj_eq]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + 1 + (m - 1) = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
        exact hw_ne_prev j (hi_eq ▸ heq.symm)
    let q : G.Walk (c a) (c b) := SimpleGraph.Walk.cons hadj_ab .nil
    have hq_path : q.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]; simp [q, hadj_ab.ne]
    have hpq : p ≠ q := fun h => by
      have := congrArg SimpleGraph.Walk.length h
      simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
      omega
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
  -- 4. Unique external spoke attachment
  have hu_uniq : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ wfun i) →
      ∀ i j : Fin m, G.Adj u (wfun i) → G.Adj u (wfun j) → i = j := by
    intro u huc huw i j hui huj
    by_contra hij
    obtain ⟨a, b, d, p, hab, _, hd1, hd2, hlen, hpath, hp_in_c⟩ := hshort_arc i j hij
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
    have hpq : p ≠ q := by
      intro h
      have hmem : u ∈ p.support := by rw [h]; simp [q]
      obtain ⟨k, hk⟩ := hp_in_c u hmem
      exact huc k hk
    -- Color parity forces d to be even, so d + 4 < m for all even m >= 10
    have hcol_q : col (c b) = col (c a) := by
      have h := col_walk_parity hcol q
      simpa [q] using h
    have hcol_p := col_walk_parity hcol p
    rw [hlen, hcol_q] at hcol_p
    have hd_even : d % 2 = 0 := by
      by_contra hodd
      simp only [hodd, ↓reduceIte] at hcol_p
      cases hca : col (c a) <;> simp [hca] at hcol_p
    obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths (d + 4) p q (by simp [q, hlen]) hpath hq_path hpq
    simp only [q, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hlen] at hL
    obtain ⟨hm2, hm2eq⟩ := hmeven
    exact hgirth L h3 (by omega) hcyc
  exact ⟨⟨wfun, hw_inj⟩, hdisj, hw_adj, hw_indep, hu_uniq⟩

/- ### Part 5: Maximal shared-path exclusion via explicit C16 -/

private lemma no_maximal_shared_path {V : Type} {G : SimpleGraph V}
    {m k : ℕ} (hm : 10 ≤ m) (hmk : m - k = 8) (hk : 2 ≤ k)
    (hgirth : ∀ n : ℕ, 3 ≤ n → n < m → ¬ cycleGraph n ⊑ G)
    (hc16 : ¬ cycleGraph 16 ⊑ G)
    (c1 c2 : (cycleGraph m).Copy G)
    (h0 : c1 ⟨0, by omega⟩ = c2 ⟨0, by omega⟩)
    (hk_eq : c1 ⟨k, by omega⟩ = c2 ⟨k, by omega⟩)
    (hne_hi : c1 ⟨k + 1, by omega⟩ ≠ c2 ⟨k + 1, by omega⟩)
    (hne_lo : c1 ⟨m - 1, by omega⟩ ≠ c2 ⟨m - 1, by omega⟩) :
    False := by
  have hm3 : 3 ≤ m := by omega
  -- Helper: complementary 8-edge arcs along c1 and c2 from index k to index 0
  have h1_path : ∀ r : ℕ, r ≤ 8 →
      ∃ p : G.Walk (c1 ⟨k, by omega⟩) (c1 ⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩),
        p.length = r ∧ p.IsPath ∧
        (r ≥ 1 → p.getVert 1 = c1 ⟨k + 1, by omega⟩) := by
    intro r hr
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c1 ⟨k, by omega⟩ r (by omega)
    refine ⟨p, hlen, hpath, fun hr1 => ?_⟩
    rw [hget 1 hr1]
    congr 1; ext; simp [Nat.mod_eq_of_lt (show k + 1 < m by omega)]
  have h2_path : ∀ r : ℕ, r ≤ 8 →
      ∃ p : G.Walk (c2 ⟨k, by omega⟩) (c2 ⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩),
        p.length = r ∧ p.IsPath ∧
        (r ≥ 1 → p.getVert 1 = c2 ⟨k + 1, by omega⟩) := by
    intro r hr
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c2 ⟨k, by omega⟩ r (by omega)
    refine ⟨p, hlen, hpath, fun hr1 => ?_⟩
    rw [hget 1 hr1]
    congr 1; ext; simp [Nat.mod_eq_of_lt (show k + 1 < m by omega)]
  -- Reverse paths from index 0 backwards to index (k + r) (length 8 - r)
  have h1_rev : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 7),
      ∃ p : G.Walk (c1 ⟨0, by omega⟩) (c1 ⟨k + r, by omega⟩),
        p.length = 8 - r ∧ p.IsPath ∧ p.getVert 1 = c1 ⟨m - 1, by omega⟩ := by
    intro r hr1 hr7
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c1 ⟨k + r, by omega⟩ (8 - r) (by omega)
    have hend : c1 ⟨((k + r) + (8 - r)) % m, Nat.mod_lt _ (by omega)⟩ = c1 ⟨0, by omega⟩ := by
      congr 1; ext; simp [show k + r + (8 - r) = m by omega, Nat.mod_self]
    let p' : G.Walk (c1 ⟨k + r, by omega⟩) (c1 ⟨0, by omega⟩) := p.copy rfl hend
    have hp'_len : p'.length = 8 - r := by rw [SimpleGraph.Walk.length_copy, hlen]
    have hp'_path : p'.IsPath := walk_isPath_copy hpath rfl hend
    have hp'_pen : p'.getVert (8 - r - 1) = c1 ⟨m - 1, by omega⟩ := by
      rw [walk_getVert_copy _ _ _ (by omega), hget (8 - r - 1) (by omega)]
      congr 1; ext; simp [show k + r + (8 - r - 1) = m - 1 by omega, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    refine ⟨p'.reverse, by rw [SimpleGraph.Walk.length_reverse, hp'_len], hp'_path.reverse, ?_⟩
    rw [SimpleGraph.Walk.getVert_reverse p' 1, hp'_len]
    exact hp'_pen
  have h2_rev : ∀ (r : ℕ) (_ : 1 ≤ r) (_ : r ≤ 7),
      ∃ p : G.Walk (c2 ⟨0, by omega⟩) (c2 ⟨k + r, by omega⟩),
        p.length = 8 - r ∧ p.IsPath ∧ p.getVert 1 = c2 ⟨m - 1, by omega⟩ := by
    intro r hr1 hr7
    obtain ⟨p, hlen, hget, hpath⟩ := cycle_arc_walk hm3 c2 ⟨k + r, by omega⟩ (8 - r) (by omega)
    have hend : c2 ⟨((k + r) + (8 - r)) % m, Nat.mod_lt _ (by omega)⟩ = c2 ⟨0, by omega⟩ := by
      congr 1; ext; simp [show k + r + (8 - r) = m by omega, Nat.mod_self]
    let p' : G.Walk (c2 ⟨k + r, by omega⟩) (c2 ⟨0, by omega⟩) := p.copy rfl hend
    have hp'_len : p'.length = 8 - r := by rw [SimpleGraph.Walk.length_copy, hlen]
    have hp'_path : p'.IsPath := walk_isPath_copy hpath rfl hend
    have hp'_pen : p'.getVert (8 - r - 1) = c2 ⟨m - 1, by omega⟩ := by
      rw [walk_getVert_copy _ _ _ (by omega), hget (8 - r - 1) (by omega)]
      congr 1; ext; simp [show k + r + (8 - r - 1) = m - 1 by omega, Nat.mod_eq_of_lt (show m - 1 < m by omega)]
    refine ⟨p'.reverse, by rw [SimpleGraph.Walk.length_reverse, hp'_len], hp'_path.reverse, ?_⟩
    rw [SimpleGraph.Walk.getVert_reverse p' 1, hp'_len]
    exact hp'_pen
  -- Disjointness of internal vertices: c1 (k + s) ≠ c2 (k + r) for 1 <= r, s <= 7
  have hint_disj : ∀ (r s : ℕ) (_ : 1 ≤ r) (_ : r ≤ 7) (_ : 1 ≤ s) (_ : s ≤ 7),
      c1 ⟨k + s, by omega⟩ ≠ c2 ⟨k + r, by omega⟩ := by
    intro r s hr1 hr7 hs1 hs7 heq
    by_cases hsum : r + s ≤ 8
    · obtain ⟨p1, hl1, hp1, hg1⟩ := h1_path s (by omega)
      obtain ⟨p2, hl2, hp2, hg2⟩ := h2_path r (by omega)
      have hs_mod : (⟨(k + s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + s, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt (show k + s < m by omega)]
      have hr_mod : (⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + r, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt (show k + r < m by omega)]
      have h1_end : c1 ⟨(k + s) % m, Nat.mod_lt _ (by omega)⟩ = c1 ⟨k + s, by omega⟩ :=
        congrArg c1 hs_mod
      have h2_end : c2 ⟨(k + r) % m, Nat.mod_lt _ (by omega)⟩ = c1 ⟨k + s, by omega⟩ :=
        (congrArg c2 hr_mod).trans heq.symm
      let q1 : G.Walk (c1 ⟨k, by omega⟩) (c1 ⟨k + s, by omega⟩) := p1.copy rfl h1_end
      let q2 : G.Walk (c1 ⟨k, by omega⟩) (c1 ⟨k + s, by omega⟩) := p2.copy hk_eq.symm h2_end
      have hq1_len : q1.length = s := by rw [SimpleGraph.Walk.length_copy, hl1]
      have hq2_len : q2.length = r := by rw [SimpleGraph.Walk.length_copy, hl2]
      have hq1_path : q1.IsPath := walk_isPath_copy hp1 rfl h1_end
      have hq2_path : q2.IsPath := walk_isPath_copy hp2 hk_eq.symm h2_end
      have hq_ne : q1 ≠ q2 := by
        intro h
        have h1 := congrArg (fun w => w.getVert 1) h
        have hv1 : q1.getVert 1 = c1 ⟨k + 1, by omega⟩ := by
          rw [walk_getVert_copy _ _ _ (by omega)]; exact hg1 hs1
        have hv2 : q2.getVert 1 = c2 ⟨k + 1, by omega⟩ := by
          rw [walk_getVert_copy _ _ _ (by omega)]; exact hg2 hr1
        exact hne_hi (hv1.symm.trans (h1.trans hv2))
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 8 q1 q2 (by omega) hq1_path hq2_path hq_ne
      exact hgirth L h3 (by omega) hcyc
    · obtain ⟨p1, hl1, hp1, hg1⟩ := h1_rev s hs1 hs7
      obtain ⟨p2, hl2, hp2, hg2⟩ := h2_rev r hr1 hr7
      let q2 : G.Walk (c1 ⟨0, by omega⟩) (c1 ⟨k + s, by omega⟩) := p2.copy h0.symm heq.symm
      have hq2_len : q2.length = 8 - r := by rw [SimpleGraph.Walk.length_copy, hl2]
      have hq2_path : q2.IsPath := walk_isPath_copy hp2 h0.symm heq.symm
      have hq_ne : p1 ≠ q2 := by
        intro h
        have h1 := congrArg (fun w => w.getVert 1) h
        have hv2 : q2.getVert 1 = c2 ⟨m - 1, by omega⟩ := by
          rw [walk_getVert_copy _ _ _ (by omega)]; exact hg2
        exact hne_lo (hg1.symm.trans (h1.trans hv2))
      obtain ⟨L, h3, hL, hcyc⟩ := exists_cycle_of_two_paths 8 p1 q2 (by omega) hp1 hq2_path hq_ne
      exact hgirth L h3 (by omega) hcyc
  -- Now construct the explicit 16-cycle:
  let f : Fin 16 → V := fun i =>
    if h : i.val ≤ 7 then c1 ⟨k + i.val, by omega⟩
    else if h8 : i.val = 8 then c1 ⟨0, by omega⟩
    else c2 ⟨k + (16 - i.val), by omega⟩
  have hf_inj : Injective f := by
    intro i j hij
    ext
    by_cases hi7 : i.val ≤ 7
    · by_cases hj7 : j.val ≤ 7
      · simp only [f, hi7, hj7, ↓reduceDIte] at hij
        have hval := congrArg Fin.val (c1.injective hij)
        simp only at hval; omega
      · by_cases hj8 : j.val = 8
        · simp only [f, hi7, hj8, ↓reduceDIte] at hij
          have hval := congrArg Fin.val (c1.injective hij)
          simp only at hval; omega
        · simp only [f, hi7, hj7, hj8, ↓reduceDIte] at hij
          by_cases hi0 : i.val = 0
          · have hfi : (⟨k + i.val, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; simp [hi0]
            rw [hfi, hk_eq] at hij
            have hval := congrArg Fin.val (c2.injective hij)
            simp only at hval; omega
          · exact absurd hij (hint_disj (16 - j.val) i.val (by omega) (by omega) (by omega) (by omega))
    · by_cases hi8 : i.val = 8
      · by_cases hj7 : j.val ≤ 7
        · simp only [f, hi8, hj7, ↓reduceDIte] at hij
          have hval := congrArg Fin.val (c1.injective hij)
          simp only at hval; omega
        · by_cases hj8 : j.val = 8
          · omega
          · simp only [f, hi8, hj7, hj8, ↓reduceDIte] at hij
            rw [h0] at hij
            have hval := congrArg Fin.val (c2.injective hij)
            simp only at hval; omega
      · by_cases hj7 : j.val ≤ 7
        · simp only [f, hi7, hi8, hj7, ↓reduceDIte] at hij
          by_cases hj0 : j.val = 0
          · have hfj : (⟨k + j.val, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; simp [hj0]
            rw [hfj, hk_eq] at hij
            have hval := congrArg Fin.val (c2.injective hij)
            simp only at hval; omega
          · exact absurd hij.symm (hint_disj (16 - i.val) j.val (by omega) (by omega) (by omega) (by omega))
        · by_cases hj8 : j.val = 8
          · simp only [f, hi7, hi8, hj8, ↓reduceDIte] at hij
            rw [h0] at hij
            have hval := congrArg Fin.val (c2.injective hij)
            simp only at hval; omega
          · simp only [f, hi7, hi8, hj7, hj8, ↓reduceDIte] at hij
            have hval := congrArg Fin.val (c2.injective hij)
            simp only at hval; omega
  have hf_adj : ∀ i : Fin 16, G.Adj (f i) (f ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases h6 : i.val ≤ 6
    · have h7 : i.val ≤ 7 := by omega
      have h7' : (i.val + 1) % 16 ≤ 7 := by omega
      simp only [f, h7, h7', ↓reduceDIte]
      have h := copy_cycle_adj hm3 c1 ⟨k + i.val, by omega⟩
      have hidx : (⟨((k + i.val) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨k + (i.val + 1) % 16, by omega⟩ := by
        ext; simp only
        rw [Nat.mod_eq_of_lt (show i.val + 1 < 16 by omega),
            Nat.mod_eq_of_lt (show k + i.val + 1 < m by omega)]
        omega
      rwa [hidx] at h
    · by_cases h7 : i.val = 7
      · have hle7 : i.val ≤ 7 := by omega
        have heq8' : (i.val + 1) % 16 = 8 := by omega
        simp only [f, hle7, heq8', ↓reduceDIte]
        have h := copy_cycle_adj hm3 c1 ⟨k + i.val, by omega⟩
        have hidx : (⟨((k + i.val) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
            ⟨0, by omega⟩ := by
          ext; simp only [show k + i.val + 1 = m by omega, Nat.mod_self]
        rwa [hidx] at h
      · by_cases h8 : i.val = 8
        · have h9 : (i.val + 1) % 16 = 9 := by omega
          have hn7' : ¬ ((i.val + 1) % 16 ≤ 7) := by omega
          have hn8' : ¬ ((i.val + 1) % 16 = 8) := by omega
          have hfi : f i = c2 ⟨0, by omega⟩ := by
            simp only [f, h8, ↓reduceDIte]; exact h0
          have hfi' : f ⟨(i.val + 1) % 16, Nat.mod_lt _ (by omega)⟩ =
              c2 ⟨k + 7, by omega⟩ := by
            simp only [f, hn7', hn8', ↓reduceDIte]
            congr 1; ext; simp [h9]
          rw [hfi, hfi']
          have h := copy_cycle_adj hm3 c2 ⟨k + 7, by omega⟩
          have hidx : (⟨((k + 7) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
            ext; simp only [show k + 7 + 1 = m by omega, Nat.mod_self]
          rw [hidx] at h
          exact h.symm
        · by_cases h14 : i.val ≤ 14
          · have hn7 : ¬ (i.val ≤ 7) := by omega
            have hn8 : ¬ (i.val = 8) := by omega
            have hn7' : ¬ ((i.val + 1) % 16 ≤ 7) := by omega
            have hn8' : ¬ ((i.val + 1) % 16 = 8) := by omega
            simp only [f, hn7, hn8, hn7', hn8', ↓reduceDIte]
            have h := copy_cycle_adj hm3 c2 ⟨k + (16 - (i.val + 1) % 16), by omega⟩
            have hidx : (⟨(k + (16 - (i.val + 1) % 16) + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨k + (16 - i.val), by omega⟩ := by
              ext; simp only
              have h1 : (i.val + 1) % 16 = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [h1, show k + (16 - (i.val + 1)) + 1 = k + (16 - i.val) by omega,
                  Nat.mod_eq_of_lt (by omega)]
            rw [hidx] at h
            exact h.symm
          · have h15 : i.val = 15 := by omega
            have hn7 : ¬ (i.val ≤ 7) := by omega
            have hn8 : ¬ (i.val = 8) := by omega
            have h7' : (i.val + 1) % 16 ≤ 7 := by omega
            simp only [f, hn7, hn8, h7', ↓reduceDIte]
            have hzero : (i.val + 1) % 16 = 0 := by omega
            have h := copy_cycle_adj hm3 c2 ⟨k, by omega⟩
            have hidx : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
                ⟨k + (16 - i.val), by omega⟩ := by
              ext; simp only [h15, show 16 - 15 = 1 by omega, Nat.mod_eq_of_lt (show k + 1 < m by omega)]
            rw [hidx] at h
            have hdst : c1 ⟨k + (i.val + 1) % 16, by omega⟩ = c2 ⟨k, by omega⟩ := by
              have : (⟨k + (i.val + 1) % 16, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; simp [hzero]
              rw [this, hk_eq]
            rw [hdst]
            exact h.symm
  exact hc16 (copy_cycle_of_fin (by omega) f hf_inj hf_adj)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 V G _ _ hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 heven hge66 hpow h2p hinv
  by_cases hc16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by norm_num, by simpa using hc16⟩
  · obtain ⟨col, hcol⟩ := exists_bool_coloring hbip
    by_cases hc10 : cycleGraph 10 ⊑ G
    · have hgirth10 : ∀ n : ℕ, 3 ≤ n → n < 10 → ¬ cycleGraph n ⊑ G := by
        intro n h3 h10
        interval_cases n
        · exact hnoodd 1 (by omega)
        · exact hc4
        · exact hnoodd 2 (by omega)
        · exact hc6
        · exact hnoodd 3 (by omega)
        · exact hc8
        · exact hnoodd 4 (by omega)
      have hcov10 : ∀ v : V, ∃ c : (cycleGraph 10).Copy G, c 0 = v :=
        vt_every_vertex_on_cycle (by omega) hvt hc10
      have hcollar10 : ∀ c : (cycleGraph 10).Copy G, ∃ w : Fin 10 ↪ V,
          (∀ i j, c i ≠ w j) ∧
          (∀ i, G.Adj (c i) (w i)) ∧
          (∀ i j : Fin 10, ¬ G.Adj (w i) (w j)) ∧
          (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
            ∀ i j : Fin 10, G.Adj u (w i) → G.Adj u (w j) → i = j) :=
        fun c => even_cycle_collar hdeg col hcol (by omega) ⟨5, rfl⟩ hgirth10 c
      have hnoshare10 : ∀ c1 c2 : (cycleGraph 10).Copy G,
          c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 →
          c1 3 = c2 3 ∨ c1 9 = c2 9 := by
        intro c1 c2 h0 _ h2_eq
        by_contra hboth
        push Not at hboth
        exact no_maximal_shared_path (m := 10) (k := 2) (by omega) rfl (by omega)
          hgirth10 hc16 c1 c2 h0 h2_eq hboth.1 hboth.2
      exact h1 V G hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 hc10 hc16
        hcov10 hcollar10 hnoshare10 heven hge66 hpow h2p hinv
    · by_cases hc12 : cycleGraph 12 ⊑ G
      · have hgirth12 : ∀ n : ℕ, 3 ≤ n → n < 12 → ¬ cycleGraph n ⊑ G := by
          intro n h3 h12
          interval_cases n
          · exact hnoodd 1 (by omega)
          · exact hc4
          · exact hnoodd 2 (by omega)
          · exact hc6
          · exact hnoodd 3 (by omega)
          · exact hc8
          · exact hnoodd 4 (by omega)
          · exact hc10
          · exact hnoodd 5 (by omega)
        have hge126 : 126 ≤ Fintype.card V :=
          girth12_order_ge_126 hconn hdeg col hcol hnoodd hc4 hc6 hc8 hc10
        have hcov12 : ∀ v : V, ∃ c : (cycleGraph 12).Copy G, c 0 = v :=
          vt_every_vertex_on_cycle (by omega) hvt hc12
        have hcollar12 : ∀ c : (cycleGraph 12).Copy G, ∃ w : Fin 12 ↪ V,
            (∀ i j, c i ≠ w j) ∧
            (∀ i, G.Adj (c i) (w i)) ∧
            (∀ i j : Fin 12, ¬ G.Adj (w i) (w j)) ∧
            (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
              ∀ i j : Fin 12, G.Adj u (w i) → G.Adj u (w j) → i = j) :=
          fun c => even_cycle_collar hdeg col hcol (by omega) ⟨6, rfl⟩ hgirth12 c
        have hnoshare12 : ∀ c1 c2 : (cycleGraph 12).Copy G,
            c1 0 = c2 0 → c1 1 = c2 1 → c1 2 = c2 2 → c1 3 = c2 3 → c1 4 = c2 4 →
            c1 5 = c2 5 ∨ c1 11 = c2 11 := by
          intro c1 c2 h0 _ _ _ h4_eq
          by_contra hboth
          push Not at hboth
          exact no_maximal_shared_path (m := 12) (k := 4) (by omega) rfl (by omega)
            hgirth12 hc16 c1 c2 h0 h4_eq hboth.1 hboth.2
        exact h2 V G hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 hc10 hc12 hc16
          hcov12 hcollar12 hnoshare12 heven hge126 hpow h2p hinv
      · have hge258 : 258 ≤ Fintype.card V :=
          girth14_order_ge_258 hconn hdeg col hcol hnoodd hc4 hc6 hc8 hc10 hc12 heven hpow h2p
        exact h3 V G hconn hnobr hdeg hvt hbip hnoodd hc4 hc6 hc8 hc10 hc12 hc16
          heven hge258 hpow h2p hinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1
