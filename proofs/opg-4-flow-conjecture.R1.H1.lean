import OMAReductions.R_opg_4_flow_conjecture_R1
import Mathlib

-- Credit: @Squee451

/-!
# Nowhere-Zero 4-Flows on Bridgeless Multigraphs of Order at Most 9 (`opg-4-flow-conjecture.R1.H1`)

We prove that every finite bridgeless multigraph `(V, E, tail, head)` with `3 ≤ |V| ≤ 9` admits a
nowhere-zero `4`-flow:

1. **Klein-Four (`ZMod 2 × ZMod 2`) Flow to Integer `4`-Flow (`k4Flow_to_int4Flow`):**
   Each coordinate of a nowhere-zero `ZMod 2 × ZMod 2`-flow on non-loop edges defines an even-degree
   loopless subgraph. Greedily extracting closed trails by strong induction decomposes any even
   loopless subgraph into a Kirchhoff-balanced `{-1, 0, 1}`-flow `g`. Combining the two coordinates
   as `g₁ + 2 * g₂` (and assigning `1` to self-loops) yields a nowhere-zero integer `4`-flow.
2. **Contraction Reductions (`k4Flow_of_le_nine`):**
   By strong induction on `n = |V| ≤ 9`:
   - `n ≤ 1` has only loops;
   - parallel non-loop edges contract `{u, w}` to a single vertex and fill the `≥ 2` parallel edges
     with nonzero elements of `ZMod 2 × ZMod 2` summing to the boundary imbalance;
   - vertices of non-loop degree `0` or `2` contract into a neighbor (`deg = 1` is impossible in a
     bridgeless graph);
   - triangles `{u, v, w}` contract to a single vertex and lift via `|{0, s_u, s_u + s_v}| ≤ 3 < 4`.
3. **Simple Triangle-Free `δ(G) ≥ 3` Core on `6 ≤ n ≤ 9`:**
   Choosing `v₀` of maximum degree `D` and `v₁ ∈ N(v₀)` forces `3 ≤ D ≤ n - 3` (`6 ≤ n ≤ 9`), while
   the handshaking lemma excludes `3`-regular graphs on odd orders `n = 7, 9`. Canonicalizing vertex
   labels places every remaining graph into one of 11 tiny finite families verified by `decide`.
-/

open scoped Classical BigOperators
open OMA.S_opg_4_flow_conjecture

namespace OMA_FourFlowSmall

abbrev K4 := ZMod 2 × ZMod 2

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  revert x; decide

private lemma k4_add_self (x : K4) : x + x = 0 :=
  Prod.ext (zmod2_add_self x.1) (zmod2_add_self x.2)

private lemma k4_eq_of_add_eq_zero {x y : K4} (h : x + y = 0) : x = y := by
  calc
    x = x + (x + y) := by rw [h, add_zero]
    _ = (x + x) + y := (add_assoc x x y).symm
    _ = y := by rw [k4_add_self, zero_add]

private lemma k4_pair_fill (s : K4) :
    ∃ x y : K4, x ≠ 0 ∧ y ≠ 0 ∧ x + y = s := by
  revert s; decide

private lemma k4_many_fill :
    ∀ (k : ℕ), 2 ≤ k → ∀ s : K4, ∃ g : Fin k → K4, (∀ i, g i ≠ 0) ∧ (∑ i, g i) = s
  | 0, hk, _ => absurd hk (by decide)
  | 1, hk, _ => absurd hk (by decide)
  | 2, _, s => by
    obtain ⟨x, y, hx, hy, hsum⟩ := k4_pair_fill s
    refine ⟨![x, y], ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · rw [Fin.sum_univ_two]; exact hsum
  | k + 3, _, s => by
    have hk2 : 2 ≤ k + 2 := by omega
    let c0 : K4 := (1, 0)
    have hc0 : c0 ≠ 0 := by decide
    obtain ⟨g', hg', hsum'⟩ := k4_many_fill (k + 2) hk2 (s + c0)
    refine ⟨Fin.snoc g' c0, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa using hc0
      | cast j => simpa using hg' j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum', add_assoc, k4_add_self, add_zero]

private lemma k4_triangle_fill (su sv : K4) :
    ∃ x y z : K4, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      x + z = su ∧ x + y = sv ∧ y + z = su + sv := by
  revert su sv; decide

/-! ### Part 1: Even Subgraph Orientation and `K4`-Flow to Integer `4`-Flow -/

def incEdge {n m : ℕ} (t h : Fin m → Fin n) (v : Fin n) (e : Fin m) : Prop :=
  t e ≠ h e ∧ (t e = v ∨ h e = v)

def IsK4Flow {n m : ℕ} (t h : Fin m → Fin n) (φ : Fin m → K4) : Prop :=
  (∀ e, t e ≠ h e → φ e ≠ 0) ∧
  ∀ v : Fin n, (∑ e ∈ Finset.univ.filter (incEdge t h v), φ e) = 0

def ValidStep {n m : ℕ} (t h : Fin m → Fin n) (A : Finset (Fin m))
    (s : Fin n × Fin m × Fin n) : Prop :=
  s.2.1 ∈ A ∧ ((t s.2.1 = s.1 ∧ h s.2.1 = s.2.2) ∨ (t s.2.1 = s.2.2 ∧ h s.2.1 = s.1))

def ChainEnds {n m : ℕ} : Fin n → Fin n → List (Fin n × Fin m × Fin n) → Prop
  | u, v, [] => u = v
  | u, v, s :: rest => s.1 = u ∧ ChainEnds s.2.2 v rest

def stepFlow {n m : ℕ} (h : Fin m → Fin n) (s : Fin n × Fin m × Fin n) (e : Fin m) : ℤ :=
  if e = s.2.1 then (if h e = s.2.2 then 1 else -1) else 0

private lemma stepFlow_balance {n m : ℕ} (t h : Fin m → Fin n)
    (s : Fin n × Fin m × Fin n) (hne : t s.2.1 ≠ h s.2.1)
    (hdir : (t s.2.1 = s.1 ∧ h s.2.1 = s.2.2) ∨ (t s.2.1 = s.2.2 ∧ h s.2.1 = s.1))
    (v : Fin n) :
    (∑ e ∈ Finset.univ.filter (fun e => h e = v), stepFlow h s e) -
    (∑ e ∈ Finset.univ.filter (fun e => t e = v), stepFlow h s e) =
      (if s.2.2 = v then 1 else 0) - (if s.1 = v then 1 else 0) := by
  rcases s with ⟨x, e0, y⟩
  dsimp only at hne hdir ⊢
  have hh : (∑ e ∈ Finset.univ.filter (fun e => h e = v), stepFlow h (x, e0, y) e) =
      if h e0 = v then (if h e0 = y then 1 else -1) else 0 := by
    rw [Finset.sum_filter]
    have hsingle : ∀ e : Fin m, (if h e = v then stepFlow h (x, e0, y) e else 0) =
        if e = e0 then (if h e0 = v then (if h e0 = y then 1 else -1) else 0) else 0 := by
      intro e
      unfold stepFlow
      by_cases he : e = e0
      · subst he; simp
      · simp [he]
    simp [hsingle]
  have ht : (∑ e ∈ Finset.univ.filter (fun e => t e = v), stepFlow h (x, e0, y) e) =
      if t e0 = v then (if h e0 = y then 1 else -1) else 0 := by
    rw [Finset.sum_filter]
    have hsingle : ∀ e : Fin m, (if t e = v then stepFlow h (x, e0, y) e else 0) =
        if e = e0 then (if t e0 = v then (if h e0 = y then 1 else -1) else 0) else 0 := by
      intro e
      unfold stepFlow
      by_cases he : e = e0
      · subst he; simp
      · simp [he]
    simp [hsingle]
  rw [hh, ht]
  rcases hdir with ⟨htx, hhy⟩ | ⟨hty, hhx⟩
  · subst htx; subst hhy
    by_cases hy : h e0 = v <;> by_cases hx : t e0 = v <;> simp [hy, hx]
  · subst hty; subst hhx
    by_cases hy : t e0 = v <;> by_cases hx : h e0 = v
    · exact absurd (hy.trans hx.symm) hne
    · simp [hy, hx]
    · have hvt : v ≠ t e0 := fun h0 => hy h0.symm
      simp [hy, hx, hvt]
    · simp [hy, hx]

def trailFlow {n m : ℕ} (h : Fin m → Fin n) (L : List (Fin n × Fin m × Fin n)) (e : Fin m) : ℤ :=
  (L.map (fun s => stepFlow h s e)).sum

private lemma trailFlow_nil {n m : ℕ} (h : Fin m → Fin n) (e : Fin m) :
    trailFlow h [] e = 0 := rfl

private lemma trailFlow_cons {n m : ℕ} (h : Fin m → Fin n)
    (s : Fin n × Fin m × Fin n) (L : List (Fin n × Fin m × Fin n)) (e : Fin m) :
    trailFlow h (s :: L) e = stepFlow h s e + trailFlow h L e := by
  simp [trailFlow]

private lemma trailFlow_balance {n m : ℕ} (t h : Fin m → Fin n) (A : Finset (Fin m))
    (hloop : ∀ e ∈ A, t e ≠ h e) :
    ∀ (L : List (Fin n × Fin m × Fin n)) (u v0 : Fin n),
      ChainEnds u v0 L → (∀ s ∈ L, ValidStep t h A s) →
      ∀ v : Fin n,
        (∑ e ∈ Finset.univ.filter (fun e => h e = v), trailFlow h L e) -
        (∑ e ∈ Finset.univ.filter (fun e => t e = v), trailFlow h L e) =
          (if v0 = v then 1 else 0) - (if u = v then 1 else 0)
  | [], u, v0, hch, _, v => by
    dsimp [ChainEnds] at hch
    subst hch
    simp [trailFlow_nil]
  | s :: rest, u, v0, hch, hval, v => by
    obtain ⟨hs1, hrest⟩ := hch
    subst hs1
    have hs_val := hval s (List.mem_cons_self ..)
    have hrest_val : ∀ s' ∈ rest, ValidStep t h A s' :=
      fun s' hs' => hval s' (List.mem_cons_of_mem _ hs')
    have ih := trailFlow_balance t h A hloop rest s.2.2 v0 hrest hrest_val v
    have hstep := stepFlow_balance t h s (hloop s.2.1 hs_val.1) hs_val.2 v
    simp only [trailFlow_cons, Finset.sum_add_distrib]
    linarith

private lemma trailFlow_eq_zero_of_notMem {n m : ℕ} (h : Fin m → Fin n) :
    ∀ (L : List (Fin n × Fin m × Fin n)) (e : Fin m),
      e ∉ L.map (fun s => s.2.1) → trailFlow h L e = 0
  | [], _, _ => rfl
  | s :: rest, e, hnot => by
    rw [List.map_cons, List.mem_cons, not_or] at hnot
    rw [trailFlow_cons, trailFlow_eq_zero_of_notMem h rest e hnot.2]
    simp [stepFlow, hnot.1]

private lemma trailFlow_pm_one_of_mem {n m : ℕ} (h : Fin m → Fin n) :
    ∀ (L : List (Fin n × Fin m × Fin n)) (e : Fin m),
      (L.map (fun s => s.2.1)).Nodup → e ∈ L.map (fun s => s.2.1) →
      trailFlow h L e = 1 ∨ trailFlow h L e = -1
  | [], _, _, hmem => by simp at hmem
  | s :: rest, e, hnod, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnod
    rw [List.map_cons, List.mem_cons] at hmem
    rw [trailFlow_cons]
    rcases hmem with rfl | hmem_rest
    · rw [trailFlow_eq_zero_of_notMem h rest s.2.1 hnod.1, add_zero]
      unfold stepFlow
      simp only [↓reduceIte]
      by_cases hh : h s.2.1 = s.2.2 <;> simp [hh]
    · have hne : e ≠ s.2.1 := fun heq => hnod.1 (heq ▸ hmem_rest)
      have h0 : stepFlow h s e = 0 := by simp [stepFlow, hne]
      rw [h0, zero_add]
      exact trailFlow_pm_one_of_mem h rest e hnod.2 hmem_rest

private lemma step_inc_parity {n m : ℕ} (t h : Fin m → Fin n)
    (s : Fin n × Fin m × Fin n) (hne : t s.2.1 ≠ h s.2.1)
    (hdir : (t s.2.1 = s.1 ∧ h s.2.1 = s.2.2) ∨ (t s.2.1 = s.2.2 ∧ h s.2.1 = s.1))
    (v : Fin n) :
    (if t s.2.1 = v ∨ h s.2.1 = v then (1 : ZMod 2) else 0) =
      (if s.1 = v then 1 else 0) + (if s.2.2 = v then 1 else 0) := by
  rcases hdir with ⟨htx, hhy⟩ | ⟨hty, hhx⟩
  · rw [← htx, ← hhy]
    by_cases h1 : t s.2.1 = v <;> by_cases h2 : h s.2.1 = v
    · exact absurd (h1.trans h2.symm) hne
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  · rw [← hty, ← hhx]
    by_cases h1 : h s.2.1 = v <;> by_cases h2 : t s.2.1 = v
    · exact absurd (h2.trans h1.symm) hne
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]

private lemma trail_inc_parity {n m : ℕ} (t h : Fin m → Fin n) (A : Finset (Fin m))
    (hloop : ∀ e ∈ A, t e ≠ h e) :
    ∀ (L : List (Fin n × Fin m × Fin n)) (u v0 : Fin n),
      ChainEnds u v0 L → (L.map (fun s => s.2.1)).Nodup → (∀ s ∈ L, ValidStep t h A s) →
      ∀ v : Fin n,
        ((((L.map (fun s => s.2.1)).toFinset.filter (fun e => t e = v ∨ h e = v)).card : ℕ) : ZMod 2) =
          (if u = v then 1 else 0) + (if v0 = v then 1 else 0)
  | [], u, v0, hch, _, _, v => by
    dsimp [ChainEnds] at hch
    subst hch
    simp [zmod2_add_self]
  | s :: rest, u, v0, hch, hnod, hval, v => by
    obtain ⟨hs1, hrest⟩ := hch
    subst hs1
    rw [List.map_cons, List.nodup_cons] at hnod
    have hs_val := hval s (List.mem_cons_self ..)
    have hrest_val : ∀ s' ∈ rest, ValidStep t h A s' :=
      fun s' hs' => hval s' (List.mem_cons_of_mem _ hs')
    have ih := trail_inc_parity t h A hloop rest s.2.2 v0 hrest hnod.2 hrest_val v
    have hnotMem : s.2.1 ∉ (rest.map (fun x => x.2.1)).toFinset := by
      simpa using hnod.1
    rw [List.map_cons, List.toFinset_cons]
    by_cases hinc : t s.2.1 = v ∨ h s.2.1 = v
    · rw [Finset.filter_insert, if_pos hinc]
      have hnotF : s.2.1 ∉ (rest.map (fun x => x.2.1)).toFinset.filter (fun e => t e = v ∨ h e = v) :=
        fun hm => hnotMem (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem hnotF, Nat.cast_add, Nat.cast_one, ih]
      have hp := step_inc_parity t h s (hloop s.2.1 hs_val.1) hs_val.2 v
      rw [if_pos hinc] at hp
      calc
        (((if s.2.2 = v then (1 : ZMod 2) else 0) + (if v0 = v then 1 else 0)) + 1)
          = ((if s.1 = v then 1 else 0) + (if s.2.2 = v then 1 else 0)) +
            ((if s.2.2 = v then 1 else 0) + (if v0 = v then 1 else 0)) := by
              rw [← hp, add_comm]
        _ = (if s.1 = v then 1 else 0) + ((if s.2.2 = v then 1 else 0) + (if s.2.2 = v then 1 else 0)) +
            (if v0 = v then 1 else 0) := by ring
        _ = (if s.1 = v then 1 else 0) + (if v0 = v then 1 else 0) := by
              rw [zmod2_add_self, add_zero]
    · rw [Finset.filter_insert, if_neg hinc, ih]
      have hp := step_inc_parity t h s (hloop s.2.1 hs_val.1) hs_val.2 v
      rw [if_neg hinc] at hp
      have heq2 : (if s.1 = v then (1 : ZMod 2) else 0) = (if s.2.2 = v then 1 else 0) := by
        calc
          (if s.1 = v then (1 : ZMod 2) else 0)
            = (if s.1 = v then 1 else 0) + 0 := (add_zero _).symm
          _ = (if s.1 = v then 1 else 0) + ((if s.1 = v then 1 else 0) + (if s.2.2 = v then 1 else 0)) := by
                rw [hp.symm]
          _ = ((if s.1 = v then 1 else 0) + (if s.1 = v then 1 else 0)) + (if s.2.2 = v then 1 else 0) :=
                (add_assoc ..).symm
          _ = (if s.2.2 = v then 1 else 0) := by rw [zmod2_add_self, zero_add]
      rw [← heq2]

private lemma extend_to_closed_trail {n m : ℕ} (t h : Fin m → Fin n) (A : Finset (Fin m))
    (hloop : ∀ e ∈ A, t e ≠ h e)
    (heven : ∀ v : Fin n, (((A.filter (fun e => t e = v ∨ h e = v)).card : ℕ) : ZMod 2) = 0) :
    ∀ (fuel : ℕ) (L : List (Fin n × Fin m × Fin n)) (u v0 : Fin n),
      L ≠ [] → ChainEnds u v0 L → (L.map (fun s => s.2.1)).Nodup →
      (∀ s ∈ L, ValidStep t h A s) → A.card - L.length ≤ fuel →
      ∃ L' : List (Fin n × Fin m × Fin n),
        L' ≠ [] ∧ ChainEnds v0 v0 L' ∧ (L'.map (fun s => s.2.1)).Nodup ∧
        (∀ s ∈ L', ValidStep t h A s)
  | fuel, L, u, v0, hneL, hch, hnod, hval, hfuel => by
    by_cases huv : u = v0
    · subst huv
      exact ⟨L, hneL, hch, hnod, hval⟩
    · let used : Finset (Fin m) := (L.map (fun s => s.2.1)).toFinset
      have hused_sub : used ⊆ A := by
        intro e he
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact (hval s hs).1
      have hused_card : used.card = L.length := by
        dsimp [used]
        rw [List.toFinset_card_of_nodup hnod, List.length_map]
      have hpar_used := trail_inc_parity t h A hloop L u v0 hch hnod hval u
      have hv0u : v0 ≠ u := fun heq => huv heq.symm
      simp only [↓reduceIte, hv0u, add_zero] at hpar_used
      have hpar_A := heven u
      let Au := A.filter (fun e => t e = u ∨ h e = u)
      let Uu := used.filter (fun e => t e = u ∨ h e = u)
      have hUu_sub : Uu ⊆ Au := Finset.filter_subset_filter _ hused_sub
      have hunion : (Au \ Uu) ∪ Uu = Au := Finset.sdiff_union_of_subset hUu_sub
      have hdisj : Disjoint (Au \ Uu) Uu := Finset.sdiff_disjoint
      have hcard_add : (Au \ Uu).card + Uu.card = Au.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hdiff_pos : 0 < (Au \ Uu).card := by
        by_contra h0
        have heq0 : (Au \ Uu).card = 0 := by omega
        have hEq : Uu.card = Au.card := by omega
        have hcast : ((Uu.card : ℕ) : ZMod 2) = ((Au.card : ℕ) : ZMod 2) := congrArg Nat.cast hEq
        dsimp [Uu, Au, used] at hcast
        rw [hpar_used, hpar_A] at hcast
        exact absurd hcast (by decide)
      obtain ⟨e1, he1⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨he1_Au, he1_notUu⟩ := Finset.mem_sdiff.mp he1
      obtain ⟨he1_A, he1_inc⟩ := Finset.mem_filter.mp he1_Au
      have he1_notUsed : e1 ∉ used := fun hm => he1_notUu (Finset.mem_filter.mpr ⟨hm, he1_inc⟩)
      have he1_notMap : e1 ∉ L.map (fun s => s.2.1) := fun hm => he1_notUsed (List.mem_toFinset.mpr hm)
      let w : Fin n := if t e1 = u then h e1 else t e1
      let s1 : Fin n × Fin m × Fin n := (w, e1, u)
      have hs1_val : ValidStep t h A s1 := by
        refine ⟨he1_A, ?_⟩
        dsimp [s1, w]
        rcases he1_inc with htu | hhu
        · rw [if_pos htu]; exact Or.inr ⟨htu, rfl⟩
        · by_cases htu : t e1 = u
          · rw [if_pos htu]; exact Or.inr ⟨htu, rfl⟩
          · rw [if_neg htu]; exact Or.inl ⟨rfl, hhu⟩
      have hlt_card : L.length < A.card := by
        have hins_sub : insert e1 used ⊆ A := Finset.insert_subset he1_A hused_sub
        have hle := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem he1_notUsed, hused_card] at hle
        omega
      cases fuel with
      | zero => omega
      | succ fuel' =>
        exact extend_to_closed_trail t h A hloop heven fuel' (s1 :: L) w v0
          (List.cons_ne_nil _ _) ⟨rfl, hch⟩
          (by rw [List.map_cons, List.nodup_cons]; exact ⟨he1_notMap, hnod⟩)
          (fun s hs => by
            rcases List.mem_cons.mp hs with rfl | hrest
            · exact hs1_val
            · exact hval s hrest)
          (by simp only [List.length_cons]; omega)

private lemma orient_even_subgraph {n m : ℕ} (t h : Fin m → Fin n) (A : Finset (Fin m)) :
    (∀ e ∈ A, t e ≠ h e) →
    (∀ v : Fin n, (((A.filter (fun e => t e = v ∨ h e = v)).card : ℕ) : ZMod 2) = 0) →
    ∃ g : Fin m → ℤ,
      (∀ e, e ∉ A → g e = 0) ∧
      (∀ e ∈ A, g e = 1 ∨ g e = -1) ∧
      ∀ v : Fin n,
        (∑ e ∈ Finset.univ.filter (fun e => h e = v), g e) =
        ∑ e ∈ Finset.univ.filter (fun e => t e = v), g e := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | h k ih =>
    intro hloop heven
    by_cases hemp : A = ∅
    · subst hemp
      exact ⟨fun _ => 0, fun _ _ => rfl, fun _ hmem => absurd hmem (Finset.notMem_empty _),
        fun _ => by simp⟩
    · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let s0 : Fin n × Fin m × Fin n := (h e0, e0, t e0)
      have hs0_val : ValidStep t h A s0 := ⟨he0, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨L, hneL, hch, hnod, hval⟩ :=
        extend_to_closed_trail t h A hloop heven A.card [s0] (h e0) (t e0)
          (List.cons_ne_nil _ _) ⟨rfl, rfl⟩ (by simp)
          (fun s hs => by
            have heq : s = s0 := by simpa using hs
            exact heq ▸ hs0_val)
          (by simp)
      let C : Finset (Fin m) := (L.map (fun s => s.2.1)).toFinset
      have hC_sub : C ⊆ A := by
        intro e he
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact (hval s hs).1
      have hC_nonempty : C.Nonempty := by
        cases L with
        | nil => exact absurd rfl hneL
        | cons s rest => exact ⟨s.2.1, by simp [C]⟩
      let A' : Finset (Fin m) := A \ C
      have hA'_lt : A'.card < k := by
        obtain ⟨ec, hec⟩ := hC_nonempty
        have hstrict : A' ⊂ A := by
          refine ⟨Finset.sdiff_subset, fun hsub => ?_⟩
          have hm := hsub (hC_sub hec)
          exact (Finset.mem_sdiff.mp hm).2 hec
        rw [← hcard]
        exact Finset.card_lt_card hstrict
      have hA'_loop : ∀ e ∈ A', t e ≠ h e :=
        fun e he => hloop e (Finset.mem_sdiff.mp he).1
      have hC_even : ∀ v : Fin n, (((C.filter (fun e => t e = v ∨ h e = v)).card : ℕ) : ZMod 2) = 0 := by
        intro v
        have hp := trail_inc_parity t h A hloop L (t e0) (t e0) hch hnod hval v
        dsimp [C]
        rw [hp, zmod2_add_self]
      have hA'_even : ∀ v : Fin n, (((A'.filter (fun e => t e = v ∨ h e = v)).card : ℕ) : ZMod 2) = 0 := by
        intro v
        let P := fun e : Fin m => t e = v ∨ h e = v
        have hpart : A'.filter P ∪ C.filter P = A.filter P := by
          ext e
          simp only [A', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨heA, _⟩, hp⟩ | ⟨heC, hp⟩)
            · exact ⟨heA, hp⟩
            · exact ⟨hC_sub heC, hp⟩
          · rintro ⟨heA, hp⟩
            by_cases heC : e ∈ C
            · exact Or.inr ⟨heC, hp⟩
            · exact Or.inl ⟨⟨heA, heC⟩, hp⟩
        have hdisj : Disjoint (A'.filter P) (C.filter P) := by
          refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
        have hsum_card : (A'.filter P).card + (C.filter P).card = (A.filter P).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hpart]
        have hcast : ((((A'.filter P).card + (C.filter P).card : ℕ)) : ZMod 2) =
            (((A.filter P).card : ℕ) : ZMod 2) := congrArg Nat.cast hsum_card
        rw [Nat.cast_add, hC_even v, heven v, add_zero] at hcast
        exact hcast
      obtain ⟨g', hg'_out, hg'_in, hg'_bal⟩ := ih A'.card hA'_lt A' rfl hA'_loop hA'_even
      let gC : Fin m → ℤ := trailFlow h L
      refine ⟨fun e => gC e + g' e, ?_, ?_, ?_⟩
      · intro e heA
        dsimp [gC]
        have heC : e ∉ L.map (fun s => s.2.1) :=
          fun hm => heA (hC_sub (List.mem_toFinset.mpr hm))
        have heA' : e ∉ A' := fun hm => heA (Finset.mem_sdiff.mp hm).1
        rw [trailFlow_eq_zero_of_notMem h L e heC, hg'_out e heA', add_zero]
      · intro e heA
        dsimp [gC]
        by_cases heC : e ∈ C
        · have heA' : e ∉ A' := fun hm => (Finset.mem_sdiff.mp hm).2 heC
          rw [hg'_out e heA', add_zero]
          exact trailFlow_pm_one_of_mem h L e hnod (List.mem_toFinset.mp heC)
        · have heMap : e ∉ L.map (fun s => s.2.1) := fun hm => heC (List.mem_toFinset.mpr hm)
          rw [trailFlow_eq_zero_of_notMem h L e heMap, zero_add]
          exact hg'_in e (Finset.mem_sdiff.mpr ⟨heA, heC⟩)
      · intro v
        have hbalC := trailFlow_balance t h A hloop L (t e0) (t e0) hch hval v
        rw [sub_self] at hbalC
        have hbalC' : (∑ e ∈ Finset.univ.filter (fun e => h e = v), gC e) =
            ∑ e ∈ Finset.univ.filter (fun e => t e = v), gC e := sub_eq_zero.mp hbalC
        simp only [Finset.sum_add_distrib, hbalC', hg'_bal v]

private lemma k4Flow_to_int4Flow {n m : ℕ} (t h : Fin m → Fin n) (φ : Fin m → K4)
    (hφ : IsK4Flow t h φ) :
    ∃ f : Fin m → ℤ, IsNowhereZeroFlow t h 4 f := by
  let A1 : Finset (Fin m) := Finset.univ.filter (fun e => t e ≠ h e ∧ (φ e).1 = 1)
  let A2 : Finset (Fin m) := Finset.univ.filter (fun e => t e ≠ h e ∧ (φ e).2 = 1)
  have h1_even : ∀ v : Fin n, (((A1.filter (fun e => t e = v ∨ h e = v)).card : ℕ) : ZMod 2) = 0 := by
    intro v
    have hv := congrArg Prod.fst (hφ.2 v)
    rw [Prod.fst_sum] at hv
    simp only [Prod.fst_zero] at hv
    have hrew : (∑ x ∈ Finset.univ.filter (incEdge t h v), (φ x).1) =
        ∑ x ∈ Finset.univ.filter (incEdge t h v), if (φ x).1 = 1 then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : (φ e).1 = 1
      · rw [if_pos hc]; exact hc
      · rw [if_neg hc]; exact zmod2_eq_zero_of_ne_one hc
    rw [hrew, ← Finset.sum_filter] at hv
    have hset : (Finset.univ.filter (incEdge t h v)).filter (fun e => (φ e).1 = 1) =
        A1.filter (fun e => t e = v ∨ h e = v) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A1, incEdge]; tauto
    rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one] at hv
    exact hv
  have h2_even : ∀ v : Fin n, (((A2.filter (fun e => t e = v ∨ h e = v)).card : ℕ) : ZMod 2) = 0 := by
    intro v
    have hv := congrArg Prod.snd (hφ.2 v)
    rw [Prod.snd_sum] at hv
    simp only [Prod.snd_zero] at hv
    have hrew : (∑ x ∈ Finset.univ.filter (incEdge t h v), (φ x).2) =
        ∑ x ∈ Finset.univ.filter (incEdge t h v), if (φ x).2 = 1 then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hc : (φ e).2 = 1
      · rw [if_pos hc]; exact hc
      · rw [if_neg hc]; exact zmod2_eq_zero_of_ne_one hc
    rw [hrew, ← Finset.sum_filter] at hv
    have hset : (Finset.univ.filter (incEdge t h v)).filter (fun e => (φ e).2 = 1) =
        A2.filter (fun e => t e = v ∨ h e = v) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A2, incEdge]; tauto
    rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one] at hv
    exact hv
  obtain ⟨g1, hg1_out, hg1_in, hg1_bal⟩ :=
    orient_even_subgraph t h A1 (fun e he => (Finset.mem_filter.mp he).2.1) h1_even
  obtain ⟨g2, hg2_out, hg2_in, hg2_bal⟩ :=
    orient_even_subgraph t h A2 (fun e he => (Finset.mem_filter.mp he).2.1) h2_even
  let f : Fin m → ℤ := fun e => if t e = h e then 1 else g1 e + 2 * g2 e
  refine ⟨f, ?_, ?_⟩
  · intro e
    dsimp [f]
    by_cases hloop : t e = h e
    · rw [if_pos hloop]; norm_num
    · rw [if_neg hloop]
      have hnz := hφ.1 e hloop
      have hor : (φ e).1 = 1 ∨ (φ e).2 = 1 := by
        by_contra hnot
        rw [not_or] at hnot
        exact hnz (Prod.ext (zmod2_eq_zero_of_ne_one hnot.1) (zmod2_eq_zero_of_ne_one hnot.2))
      have hb1 : g1 e = 0 ∨ g1 e = 1 ∨ g1 e = -1 := by
        by_cases hm : e ∈ A1
        · exact Or.inr (hg1_in e hm)
        · exact Or.inl (hg1_out e hm)
      have hb2 : g2 e = 0 ∨ g2 e = 1 ∨ g2 e = -1 := by
        by_cases hm : e ∈ A2
        · exact Or.inr (hg2_in e hm)
        · exact Or.inl (hg2_out e hm)
      have hnot00 : ¬ (g1 e = 0 ∧ g2 e = 0) := by
        rintro ⟨hz1, hz2⟩
        rcases hor with hx1 | hy1
        · rcases hg1_in e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hloop, hx1⟩) with h1 | h1 <;> omega
        · rcases hg2_in e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hloop, hy1⟩) with h2 | h2 <;> omega
      rcases hb1 with h1 | h1 | h1 <;> rcases hb2 with h2 | h2 | h2
      · exact absurd ⟨h1, h2⟩ hnot00
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
  · intro v
    have hrew : ∀ (p : Fin m → Prop) [DecidablePred p],
        (∑ e ∈ Finset.univ.filter p, f e) =
          (∑ e ∈ Finset.univ.filter (fun e => p e ∧ t e = h e), (1 : ℤ)) +
          ∑ e ∈ Finset.univ.filter p, (g1 e + 2 * g2 e) := by
      intro p _
      have hg_loop : ∀ e, t e = h e → g1 e + 2 * g2 e = 0 := by
        intro e hl
        have h1 : e ∉ A1 := fun hm => (Finset.mem_filter.mp hm).2.1 hl
        have h2 : e ∉ A2 := fun hm => (Finset.mem_filter.mp hm).2.1 hl
        rw [hg1_out e h1, hg2_out e h2]; ring
      calc
        (∑ e ∈ Finset.univ.filter p, f e)
          = ∑ e ∈ Finset.univ.filter p, ((if t e = h e then (1 : ℤ) else 0) + (g1 e + 2 * g2 e)) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              dsimp [f]
              by_cases hl : t e = h e
              · rw [if_pos hl, if_pos hl, hg_loop e hl, add_zero]
              · rw [if_neg hl, if_neg hl, zero_add]
        _ = (∑ e ∈ Finset.univ.filter p, if t e = h e then (1 : ℤ) else 0) +
            ∑ e ∈ Finset.univ.filter p, (g1 e + 2 * g2 e) := Finset.sum_add_distrib
        _ = (∑ e ∈ Finset.univ.filter (fun e => p e ∧ t e = h e), (1 : ℤ)) +
            ∑ e ∈ Finset.univ.filter p, (g1 e + 2 * g2 e) := by
              congr 1
              rw [← Finset.sum_filter]
              congr 1; ext e; simp
    rw [hrew (fun e => h e = v), hrew (fun e => t e = v)]
    have hloops_eq : Finset.univ.filter (fun e => h e = v ∧ t e = h e) =
        Finset.univ.filter (fun e => t e = v ∧ t e = h e) := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨h1, h2⟩ <;> [exact ⟨h2.trans h1, h2⟩; exact ⟨h2.symm.trans h1, h2⟩]
    rw [hloops_eq]
    congr 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hg1_bal v, hg2_bal v]

/-! ### Part 2: Quotient / Contraction Lemmas for `IsK4Flow` -/

private lemma bridgeless_comp {n n' m : ℕ} {t h : Fin m → Fin n}
    (π : Fin n → Fin n') (hbr : Bridgeless t h) :
    Bridgeless (π ∘ t) (π ∘ h) := by
  intro e
  have hwalk : ∀ x y : Fin n, Relation.ReflTransGen (AdjWithout t h e) x y →
      Relation.ReflTransGen (AdjWithout (π ∘ t) (π ∘ h) e) (π x) (π y) := by
    intro x y hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      by_cases heq : π b = π c
      · rwa [← heq]
      · obtain ⟨e', he', hdir⟩ := hstep
        refine ih.tail ⟨e', he', ?_⟩
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  exact hwalk (t e) (h e) (hbr e)

private lemma fiber_boundary_sum {n n' m : ℕ} (t h : Fin m → Fin n)
    (π : Fin n → Fin n') (φ' : Fin m → K4) (hφ' : IsK4Flow (π ∘ t) (π ∘ h) φ') (y : Fin n') :
    (∑ v ∈ Finset.univ.filter (fun v => π v = y),
      ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ' e) = 0 := by
  let E_y := Finset.univ.filter (incEdge (π ∘ t) (π ∘ h) y)
  have hrhs : (∑ e ∈ E_y, φ' e) = 0 := hφ'.2 y
  rw [← hrhs]
  symm
  rw [Finset.sum_filter]
  have hsup : ∀ e : Fin m,
      (if incEdge (π ∘ t) (π ∘ h) y e then φ' e else 0) =
      ∑ v ∈ Finset.univ.filter (fun v => π v = y),
        if π (t e) ≠ π (h e) ∧ incEdge t h v e then φ' e else 0 := by
    intro e
    by_cases he : incEdge (π ∘ t) (π ∘ h) y e
    · rw [if_pos he]
      obtain ⟨hneπ, hdirπ⟩ := he
      dsimp [Function.comp] at hneπ hdirπ
      have hne_th : t e ≠ h e := fun heq => hneπ (congrArg π heq)
      rcases hdirπ with hty | hhy
      · have hsingle : ∀ v ∈ Finset.univ.filter (fun v => π v = y),
            (if π (t e) ≠ π (h e) ∧ incEdge t h v e then φ' e else 0) =
            if v = t e then φ' e else 0 := by
          intro v hv
          have hvπ : π v = y := (Finset.mem_filter.mp hv).2
          by_cases hvt : v = t e
          · subst hvt
            rw [if_pos ⟨hneπ, hne_th, Or.inl rfl⟩, if_pos rfl]
          · rw [if_neg, if_neg hvt]
            rintro ⟨_, _, h1 | h2⟩
            · exact hvt h1.symm
            · subst h2; exact hneπ (hty.trans hvπ.symm)
        rw [Finset.sum_congr rfl hsingle]
        simp [hty]
      · have hsingle : ∀ v ∈ Finset.univ.filter (fun v => π v = y),
            (if π (t e) ≠ π (h e) ∧ incEdge t h v e then φ' e else 0) =
            if v = h e then φ' e else 0 := by
          intro v hv
          have hvπ : π v = y := (Finset.mem_filter.mp hv).2
          by_cases hvh : v = h e
          · subst hvh
            rw [if_pos ⟨hneπ, hne_th, Or.inr rfl⟩, if_pos rfl]
          · rw [if_neg, if_neg hvh]
            rintro ⟨_, _, h1 | h2⟩
            · subst h1; exact hneπ (hvπ.trans hhy.symm)
            · exact hvh h2.symm
        rw [Finset.sum_congr rfl hsingle]
        simp [hhy]
    · rw [if_neg he]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have hvπ : π v = y := (Finset.mem_filter.mp hv).2
      rw [if_neg]
      rintro ⟨hneπ, _, h1 | h2⟩
      · exact he ⟨hneπ, Or.inl ((congrArg π h1).trans hvπ)⟩
      · exact he ⟨hneπ, Or.inr ((congrArg π h2).trans hvπ)⟩
  rw [Finset.sum_congr rfl fun e _ => hsup e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter]

def contract2 {k : ℕ} (u w : Fin (k + 2)) (huw : u < w) (x : Fin (k + 2)) : Fin (k + 1) :=
  if hxw0 : x.1 = w.1 then ⟨u.1, by have := u.2; have := w.2; have : u.1 < w.1 := huw; omega⟩
  else if hxw : x.1 < w.1 then ⟨x.1, by have := w.2; omega⟩
  else ⟨x.1 - 1, by have := x.2; omega⟩

private lemma contract2_eq_iff {k : ℕ} (u w : Fin (k + 2)) (huw : u < w) (x y : Fin (k + 2)) :
    contract2 u w huw x = contract2 u w huw y ↔
      x = y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  have hu_lt : u.1 < w.1 := huw
  have hx2 := x.2; have hy2 := y.2; have hu2 := u.2; have hw2 := w.2
  rw [Fin.ext_iff]
  simp only [Fin.ext_iff]
  unfold contract2
  split_ifs
  all_goals
    dsimp only
    constructor
    · intro h_eq
      by_cases hxy : x.1 = y.1
      · exact Or.inl hxy
      · by_cases hxu : x.1 = u.1
        · exact Or.inr (Or.inl ⟨hxu, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rintro (hxy | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

def contract3 {k : ℕ} (u v w : Fin (k + 3)) (huv : u < v) (hvw : v < w) (x : Fin (k + 3)) : Fin (k + 1) :=
  if hxv0 : x.1 = v.1 ∨ x.1 = w.1 then ⟨u.1, by have : u.1 < v.1 := huv; have : v.1 < w.1 := hvw; have := w.2; omega⟩
  else if hxv : x.1 < v.1 then ⟨x.1, by have : v.1 < w.1 := hvw; have := w.2; omega⟩
  else if hxw : x.1 < w.1 then ⟨x.1 - 1, by have := w.2; omega⟩
  else ⟨x.1 - 2, by have := x.2; omega⟩

private lemma contract3_eq_iff {k : ℕ} (u v w : Fin (k + 3)) (huv : u < v) (hvw : v < w)
    (x y : Fin (k + 3)) :
    contract3 u v w huv hvw x = contract3 u v w huv hvw y ↔
      x = y ∨ (x ∈ ({u, v, w} : Finset (Fin (k + 3))) ∧ y ∈ ({u, v, w} : Finset (Fin (k + 3)))) := by
  have h1 : u.1 < v.1 := huv
  have h2 : v.1 < w.1 := hvw
  have hx2 := x.2; have hy2 := y.2; have hu2 := u.2; have hv2 := v.2; have hw2 := w.2
  rw [Fin.ext_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  unfold contract3
  split_ifs
  all_goals
    dsimp only
    constructor
    · intro h_eq
      by_cases hxy : x.1 = y.1
      · exact Or.inl hxy
      · exact Or.inr ⟨by omega, by omega⟩
    · rintro (hxy | ⟨hx_in, hy_in⟩)
      · omega
      · rcases hx_in with h3 | h3 | h3 <;> rcases hy_in with h4 | h4 | h4 <;> omega

/-! ### Part 3: Canonical Finite Checker for Simple Triangle-Free `δ(G) ≥ 3` on `6 ≤ n ≤ 9` -/

def bCode : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bCode bs

def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | L + 1 => (allBoolLists L).map (false :: ·) ++ (allBoolLists L).map (true :: ·)

private lemma mem_allBoolLists :
    ∀ (L : ℕ) (bs : List Bool), bs.length = L → bs ∈ allBoolLists L
  | 0, [], _ => by simp [allBoolLists]
  | L + 1, false :: bs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [allBoolLists, List.mem_append, List.mem_map]
    exact Or.inl ⟨bs, mem_allBoolLists L bs hlen, rfl⟩
  | L + 1, true :: bs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [allBoolLists, List.mem_append, List.mem_map]
    exact Or.inr ⟨bs, mem_allBoolLists L bs hlen, rfl⟩

def isSortedCode : List (List Bool) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (bCode x ≤ bCode y) && isSortedCode (y :: rest)

private lemma head_le_of_isSortedCode :
    ∀ (x : List Bool) (rest : List (List Bool)),
      isSortedCode (x :: rest) = true → ∀ z ∈ rest, bCode x ≤ bCode z
  | _, [], _, z, hz => absurd hz List.not_mem_nil
  | x, y :: rest, hs, z, hz => by
    simp only [isSortedCode, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hs.1
    · exact hs.1.trans (head_le_of_isSortedCode y rest hs.2 z hz')

def genSortedTuples (pool : List (List Bool)) : ℕ → List (List (List Bool))
  | 0 => [[]]
  | m + 1 =>
    pool.flatMap fun x =>
      (genSortedTuples (pool.filter (fun y => decide (bCode x ≤ bCode y))) m).map (x :: ·)

private lemma mem_genSortedTuples :
    ∀ (m : ℕ) (pool : List (List Bool)) (rows : List (List Bool)),
      rows.length = m → (∀ r ∈ rows, r ∈ pool) → isSortedCode rows = true →
      rows ∈ genSortedTuples pool m
  | 0, _, [], _, _, _ => by simp [genSortedTuples]
  | m + 1, pool, x :: rest, hlen, hpool, hsort => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [genSortedTuples, List.mem_flatMap, List.mem_map]
    refine ⟨x, hpool x (List.mem_cons_self ..), rest, ?_, rfl⟩
    have hsort' : isSortedCode rest = true := by
      cases rest with
      | nil => rfl
      | cons y ys =>
        simp only [isSortedCode, Bool.and_eq_true] at hsort
        exact hsort.2
    have hle_all := head_le_of_isSortedCode x rest hsort
    refine mem_genSortedTuples m _ rest hlen ?_ hsort'
    intro r hr
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨hpool r (List.mem_cons_of_mem _ hr), hle_all r hr⟩

def allPairsBelow (rLen : ℕ) : List (ℕ × ℕ) :=
  (List.range rLen).flatMap fun a =>
    ((List.range rLen).filter (fun b => decide (a < b))).map (fun b => (a, b))

private lemma mem_allPairsBelow (rLen a b : ℕ) :
    (a, b) ∈ allPairsBelow rLen ↔ a < b ∧ b < rLen := by
  simp only [allPairsBelow, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', _, b', ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨hab, hb⟩
  · rintro ⟨hab, hb⟩
    exact ⟨a, Nat.lt_trans hab hb, b, ⟨hb, hab⟩, rfl, rfl⟩

private lemma nodup_allPairsBelow (rLen : ℕ) : (allPairsBelow rLen).Nodup := by
  unfold allPairsBelow
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · refine List.Nodup.map (fun b1 b2 h => by simpa using h) ?_
    exact (List.nodup_range).filter _
  · refine List.Pairwise.imp ?_ (List.nodup_range)
    intro a1 a2 hne p hp1 hp2
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hp1 hp2
    obtain ⟨b1, _, heq1⟩ := hp1
    obtain ⟨b2, _, heq2⟩ := hp2
    rw [← heq1] at heq2
    exact hne (congrArg Prod.fst heq2).symm

def getBit (row : List Bool) (a : ℕ) : Bool := row.getD a false

def allowedPairs (rLen : ℕ) (nbrs : List (List Bool)) : List (ℕ × ℕ) :=
  (allPairsBelow rLen).filter fun ab =>
    !(nbrs.any fun row => getBit row ab.1 && getBit row ab.2)

def hasREdge : List (ℕ × ℕ) → List Bool → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | (x, y) :: ps, use :: bs, a, b =>
    if x = a ∧ y = b then use else hasREdge ps bs a b
  | _, [], _, _ => false

private lemma hasREdge_map_of_mem (f : ℕ × ℕ → Bool) :
    ∀ (ps : List (ℕ × ℕ)) (a b : ℕ),
      ps.Nodup → (a, b) ∈ ps → hasREdge ps (ps.map f) a b = f (a, b)
  | [], _, _, _, hm => absurd hm List.not_mem_nil
  | (x, y) :: ps, a, b, hnod, hm => by
    rw [List.nodup_cons] at hnod
    simp only [List.map_cons, hasREdge]
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq
      simp
    · have hne : ¬ (x = a ∧ y = b) := by
        rintro ⟨rfl, rfl⟩
        exact hnod.1 hrest
      rw [if_neg hne]
      exact hasREdge_map_of_mem f ps a b hnod.2 hrest

private lemma hasREdge_eq_false_of_notMem :
    ∀ (ps : List (ℕ × ℕ)) (bs : List Bool) (a b : ℕ),
      (a, b) ∉ ps → hasREdge ps bs a b = false
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => by simp [hasREdge]
  | (x, y) :: ps, _ :: bs, a, b, hnot => by
    rw [List.mem_cons, not_or] at hnot
    have hne : ¬ (x = a ∧ y = b) := by
      rintro ⟨rfl, rfl⟩
      exact hnot.1 rfl
    simp only [hasREdge, if_neg hne]
    exact hasREdge_eq_false_of_notMem ps bs a b hnot.2

def cfgAdj (D : ℕ) (nbrs : List (List Bool)) (allowed : List (ℕ × ℕ)) (rBools : List Bool)
    (u v : ℕ) : Bool :=
  if u = v then false
  else
    let lo := if u < v then u else v
    let hi := if u < v then v else u
    if lo = 0 then decide (1 ≤ hi ∧ hi ≤ D)
    else if lo ≤ D then
      if hi ≤ D then false
      else getBit (nbrs.getD (lo - 1) []) (hi - (D + 1))
    else hasREdge allowed rBools (lo - (D + 1)) (hi - (D + 1))

def isValidCfg (n D : ℕ) (nbrs : List (List Bool)) (allowed : List (ℕ × ℕ)) (rBools : List Bool) : Bool :=
  let degsOk := (List.range n).all fun v =>
    let d := ((List.range n).filter (fun w => cfgAdj D nbrs allowed rBools v w)).length
    decide (3 ≤ d ∧ d ≤ D)
  let rLen := n - 1 - D
  let tfOk := (allPairsBelow rLen).all fun ab =>
    let u := 1 + D + ab.1
    let v := 1 + D + ab.2
    if cfgAdj D nbrs allowed rBools u v then
      !(List.range rLen).any fun c =>
        let w := 1 + D + c
        cfgAdj D nbrs allowed rBools u w && cfgAdj D nbrs allowed rBools v w
    else true
  degsOk && tfOk

def lookupWitness (n D k code : ℕ) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  match n, D, k with
  | 6, 3, 2 =>
    if code == 15 then ([(0, 2), (0, 3), (1, 4), (1, 5), (2, 5), (3, 4)], [(0, 1), (0, 2), (1, 5), (2, 4), (3, 4), (3, 5)]) else ([], [])
  | 7, 4, 2 =>
    if code == 63 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 5), (4, 5)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 6), (4, 6)]) else ([], [])
  | 8, 3, 2 =>
    if code < 1989 then
      if code < 1957 then
        if code < 1942 then
          if code == 1893 then ([(0, 1), (0, 3), (1, 5), (2, 4), (2, 6), (3, 6), (4, 7), (5, 7)], [(0, 1), (0, 2), (1, 4), (2, 4), (3, 5), (3, 6), (5, 7), (6, 7)]) else ([], [])
        else
          if code == 1942 then ([(0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7)], [(0, 1), (0, 2), (1, 5), (2, 5), (3, 4), (3, 7), (4, 6), (6, 7)]) else ([], [])
      else
        if code < 1961 then
          if code == 1957 then ([(0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 7), (5, 6)], [(0, 1), (0, 2), (1, 4), (2, 4), (3, 5), (3, 7), (5, 6), (6, 7)]) else ([], [])
        else
          if code == 1961 then ([(0, 1), (0, 3), (1, 5), (2, 4), (2, 7), (3, 7), (4, 6), (5, 6)], [(0, 1), (0, 2), (1, 4), (2, 4), (3, 5), (3, 7), (5, 6), (6, 7)]) else ([], [])
    else
      if code < 1993 then
        if code < 1990 then
          if code == 1989 then ([(0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7), (4, 7), (5, 6)], [(0, 1), (0, 2), (1, 4), (2, 4), (3, 6), (3, 7), (5, 6), (5, 7)]) else ([], [])
        else
          if code == 1990 then ([(0, 1), (0, 3), (1, 5), (2, 5), (2, 6), (3, 7), (4, 6), (4, 7)], [(0, 1), (0, 2), (1, 4), (2, 5), (3, 6), (3, 7), (4, 6), (5, 7)]) else ([], [])
      else
        if code < 1994 then
          if code == 1993 then ([(0, 1), (0, 3), (1, 5), (2, 4), (2, 7), (3, 7), (4, 6), (5, 6)], [(0, 1), (0, 2), (1, 4), (2, 4), (3, 6), (3, 7), (5, 6), (5, 7)]) else ([], [])
        else
          if code == 1994 then ([(0, 1), (0, 3), (1, 5), (2, 5), (2, 7), (3, 6), (4, 6), (4, 7)], [(0, 1), (0, 2), (1, 4), (2, 5), (3, 6), (3, 7), (4, 7), (5, 6)]) else ([], [])
  | 8, 4, 2 =>
    if code < 511 then
      if code < 509 then
        if code == 501 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 5)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 5), (4, 6), (4, 7)]) else ([], [])
      else
        if code < 510 then
          if code == 509 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 5)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)]) else ([], [])
        else
          if code == 510 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 5)], [(0, 1), (0, 2), (1, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)]) else ([], [])
    else
      if code < 875 then
        if code == 511 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 5)], [(0, 1), (0, 2), (1, 6), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7)]) else ([], [])
      else
        if code < 947 then
          if code == 875 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 5), (3, 7), (4, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 5), (6, 7)]) else ([], [])
        else
          if code == 947 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (3, 6), (3, 7), (4, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7)]) else ([], [])
  | 8, 4, 3 =>
    if code < 507 then
      if code < 499 then
        if code < 491 then
          if code == 427 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (3, 7), (4, 6)], [(2, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 7)]) else ([], [])
        else
          if code == 491 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 5)], [(2, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 7)]) else ([], [])
      else
        if code < 501 then
          if code == 499 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 5)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)]) else ([], [])
        else
          if code == 501 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 5)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)]) else ([], [])
    else
      if code < 510 then
        if code < 509 then
          if code == 507 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 5)], [(0, 2), (0, 3), (2, 5), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7)]) else ([], [])
        else
          if code == 509 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 5)], [(0, 2), (0, 3), (2, 5), (3, 5), (3, 6), (3, 7), (4, 6), (4, 7)]) else ([], [])
      else
        if code < 511 then
          if code == 510 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 5)], [(0, 2), (0, 4), (2, 6), (3, 5), (3, 7), (4, 5), (4, 6), (4, 7)]) else ([], [])
        else
          if code == 511 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (4, 5)], [(3, 6), (3, 7), (4, 6), (4, 7)]) else ([], [])
  | 8, 5, 2 =>
    if code == 255 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 7), (4, 7), (5, 6), (5, 7)]) else ([], [])
  | 9, 4, 2 =>
    if code < 15827 then
      if code < 15254 then
        if code < 7915 then
          if code < 7643 then
            if code < 7638 then
              if code < 7627 then
                if code == 7623 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code == 7627 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 8), (4, 5), (4, 7), (4, 8), (6, 7)]) else ([], [])
            else
              if code < 7639 then
                if code == 7638 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 5), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 5), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code < 7642 then
                  if code == 7639 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 3), (1, 6), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (6, 8)]) else ([], [])
                else
                  if code == 7642 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 8), (3, 5), (3, 7), (3, 8), (4, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 8), (3, 5), (4, 5), (4, 7), (4, 8), (6, 7)]) else ([], [])
          else
            if code < 7909 then
              if code < 7879 then
                if code == 7643 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7)], [(0, 1), (0, 3), (1, 6), (3, 5), (3, 7), (3, 8), (4, 5), (4, 8), (6, 7)]) else ([], [])
              else
                if code < 7883 then
                  if code == 7879 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
                else
                  if code == 7883 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 8), (4, 6), (4, 7), (4, 8), (5, 7)]) else ([], [])
            else
              if code < 7911 then
                if code == 7909 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 7), (3, 6), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 6), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
              else
                if code < 7913 then
                  if code == 7911 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 3), (1, 6), (2, 5), (2, 6), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 8)]) else ([], [])
                else
                  if code == 7913 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 8), (3, 6), (4, 6), (4, 7), (4, 8), (5, 7)]) else ([], [])
        else
          if code < 14965 then
            if code < 14710 then
              if code < 14693 then
                if code == 7915 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7)], [(0, 1), (0, 3), (1, 6), (2, 5), (2, 6), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (5, 7)]) else ([], [])
              else
                if code < 14709 then
                  if code == 14693 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 7), (3, 7), (4, 8), (6, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 6), (4, 5), (6, 8), (7, 8)]) else ([], [])
                else
                  if code == 14709 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 7), (3, 7), (4, 8), (6, 8)], [(0, 1), (0, 2), (1, 6), (2, 7), (3, 5), (3, 6), (4, 5), (4, 8), (7, 8)]) else ([], [])
            else
              if code < 14711 then
                if code == 14710 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 5), (3, 7), (4, 8), (6, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 5), (3, 6), (3, 7), (4, 5), (6, 8), (7, 8)]) else ([], [])
              else
                if code < 14949 then
                  if code == 14711 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 7), (3, 7), (4, 8), (6, 8)], [(0, 1), (0, 2), (1, 5), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (4, 5), (4, 8), (7, 8)]) else ([], [])
                else
                  if code == 14949 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 6), (5, 8), (7, 8)]) else ([], [])
          else
            if code < 14997 then
              if code < 14966 then
                if code == 14965 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (3, 6), (3, 7), (4, 6), (5, 8), (7, 8)]) else ([], [])
              else
                if code < 14967 then
                  if code == 14966 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (1, 5), (2, 7), (3, 5), (3, 6), (4, 6), (4, 8), (7, 8)]) else ([], [])
                else
                  if code == 14967 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (1, 6), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (4, 6), (4, 8), (7, 8)]) else ([], [])
            else
              if code < 14998 then
                if code == 14997 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 5), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 8), (4, 6), (6, 7), (7, 8)]) else ([], [])
              else
                if code < 15253 then
                  if code == 14998 then ([(0, 1), (0, 4), (1, 6), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 8), (4, 6), (5, 7), (7, 8)]) else ([], [])
                else
                  if code == 15253 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 5), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 5), (4, 6), (4, 8), (6, 7), (7, 8)]) else ([], [])
      else
        if code < 15525 then
          if code < 15461 then
            if code < 15270 then
              if code < 15269 then
                if code == 15254 then ([(0, 1), (0, 4), (1, 6), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 5), (4, 5), (4, 6), (4, 8), (5, 7), (7, 8)]) else ([], [])
              else
                if code == 15269 then ([(0, 1), (0, 4), (1, 5), (2, 5), (2, 7), (3, 6), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 6), (4, 5), (4, 6), (4, 8), (6, 7), (7, 8)]) else ([], [])
            else
              if code < 15285 then
                if code == 15270 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (4, 8), (5, 7), (7, 8)]) else ([], [])
              else
                if code < 15286 then
                  if code == 15285 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 5), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 6), (4, 5), (4, 6), (4, 8), (6, 7), (7, 8)]) else ([], [])
                else
                  if code == 15286 then ([(0, 1), (0, 4), (1, 6), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 6), (4, 5), (4, 6), (4, 8), (7, 8)]) else ([], [])
          else
            if code < 15479 then
              if code < 15477 then
                if code == 15461 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
              else
                if code < 15478 then
                  if code == 15477 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
                else
                  if code == 15478 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (1, 5), (2, 7), (3, 5), (3, 6), (4, 7), (4, 8), (6, 8)]) else ([], [])
            else
              if code < 15509 then
                if code == 15479 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (1, 6), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code < 15510 then
                  if code == 15509 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 5), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 8), (4, 7), (6, 7), (6, 8)]) else ([], [])
                else
                  if code == 15510 then ([(0, 1), (0, 4), (1, 6), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 8), (4, 7), (5, 7), (6, 8)]) else ([], [])
        else
          if code < 15559 then
            if code < 15545 then
              if code < 15526 then
                if code == 15525 then ([(0, 1), (0, 4), (1, 6), (2, 5), (2, 7), (3, 6), (3, 8), (4, 7), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 6), (4, 8), (5, 8), (6, 7)]) else ([], [])
              else
                if code < 15529 then
                  if code == 15526 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 8), (4, 7), (5, 7), (5, 8)]) else ([], [])
                else
                  if code == 15529 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 8), (3, 6), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 8), (4, 8), (5, 7), (6, 7)]) else ([], [])
            else
              if code < 15546 then
                if code == 15545 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 8), (3, 6), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (3, 6), (3, 8), (4, 8), (5, 7), (6, 7)]) else ([], [])
              else
                if code < 15547 then
                  if code == 15546 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 8), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (1, 5), (2, 8), (3, 5), (3, 6), (4, 7), (4, 8), (6, 7)]) else ([], [])
                else
                  if code == 15547 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 8), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (1, 6), (2, 5), (2, 6), (2, 8), (3, 5), (3, 6), (4, 7), (4, 8), (6, 7)]) else ([], [])
          else
            if code < 15811 then
              if code < 15563 then
                if code == 15559 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 7), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
              else
                if code < 15765 then
                  if code == 15563 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 8), (4, 8), (5, 7), (6, 7)]) else ([], [])
                else
                  if code == 15765 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 5), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)]) else ([], [])
            else
              if code < 15813 then
                if code == 15811 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 8), (4, 7), (6, 7), (6, 8)]) else ([], [])
              else
                if code < 15817 then
                  if code == 15813 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (3, 7), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 7), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)]) else ([], [])
                else
                  if code == 15817 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 8), (3, 7), (3, 8), (4, 5), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
    else
      if code < 31317 then
        if code < 16106 then
          if code < 16038 then
            if code < 15833 then
              if code < 15829 then
                if code == 15827 then ([(0, 2), (0, 3), (1, 5), (1, 6), (2, 6), (3, 5), (3, 7), (3, 8), (4, 7), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (3, 7), (3, 8), (4, 5), (6, 7), (6, 8)]) else ([], [])
              else
                if code == 15829 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 5), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
            else
              if code < 15836 then
                if code == 15833 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 8), (3, 7), (3, 8), (4, 5), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)]) else ([], [])
              else
                if code < 15837 then
                  if code == 15836 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 8), (4, 5), (6, 7)], [(0, 1), (0, 2), (1, 5), (2, 7), (3, 5), (3, 7), (4, 7), (4, 8), (6, 7), (6, 8)]) else ([], [])
                else
                  if code == 15837 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 8), (4, 5), (6, 7)], [(0, 1), (0, 2), (1, 6), (2, 5), (3, 5), (3, 7), (4, 7), (4, 8), (6, 8)]) else ([], [])
          else
            if code < 16074 then
              if code < 16067 then
                if code == 16038 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
              else
                if code < 16070 then
                  if code == 16067 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 8), (4, 7), (5, 7), (5, 8)]) else ([], [])
                else
                  if code == 16070 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
            else
              if code < 16099 then
                if code == 16074 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 8), (3, 7), (3, 8), (4, 6), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
              else
                if code < 16102 then
                  if code == 16099 then ([(0, 2), (0, 3), (1, 5), (1, 6), (2, 5), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (3, 7), (3, 8), (4, 6), (5, 7), (5, 8)]) else ([], [])
                else
                  if code == 16102 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 7), (3, 6), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
        else
          if code < 30309 then
            if code < 27843 then
              if code < 16108 then
                if code == 16106 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 8), (3, 7), (3, 8), (4, 6), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
              else
                if code < 16110 then
                  if code == 16108 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 8), (4, 6), (5, 7)], [(0, 1), (0, 2), (1, 6), (2, 7), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
                else
                  if code == 16110 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 8), (4, 6), (5, 7)], [(0, 1), (0, 2), (1, 5), (2, 6), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8)]) else ([], [])
            else
              if code < 30291 then
                if code == 27843 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 7), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 8), (5, 8), (6, 7)]) else ([], [])
              else
                if code < 30293 then
                  if code == 30291 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 8), (6, 8)], [(0, 1), (0, 3), (1, 5), (2, 5), (2, 6), (3, 5), (4, 6), (4, 7), (5, 8), (7, 8)]) else ([], [])
                else
                  if code == 30293 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 7), (4, 6), (5, 8), (6, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 5), (4, 7), (6, 8), (7, 8)]) else ([], [])
          else
            if code < 31078 then
              if code < 30565 then
                if code == 30309 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 7), (4, 6), (5, 8), (6, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 6), (4, 7), (5, 8), (7, 8)]) else ([], [])
              else
                if code < 31075 then
                  if code == 30565 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 7), (4, 5), (5, 8), (6, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 6), (4, 5), (4, 6), (4, 7), (5, 8), (7, 8)]) else ([], [])
                else
                  if code == 31075 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 8), (5, 7), (6, 8)], [(0, 1), (0, 2), (1, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 8), (7, 8)]) else ([], [])
            else
              if code < 31126 then
                if code == 31078 then ([(0, 1), (0, 3), (1, 5), (2, 6), (2, 7), (3, 7), (4, 5), (4, 8), (6, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (4, 5), (5, 7), (6, 8), (7, 8)]) else ([], [])
              else
                if code < 31315 then
                  if code == 31126 then ([(0, 1), (0, 4), (1, 6), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 5), (4, 5), (5, 7), (6, 8), (7, 8)]) else ([], [])
                else
                  if code == 31315 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 8), (5, 8), (6, 7)], [(0, 1), (0, 2), (1, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 8), (7, 8)]) else ([], [])
      else
        if code < 31907 then
          if code < 31827 then
            if code < 31397 then
              if code < 31379 then
                if code == 31317 then ([(0, 1), (0, 3), (1, 6), (2, 5), (2, 7), (3, 7), (4, 6), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 6), (5, 8), (6, 7), (7, 8)]) else ([], [])
              else
                if code < 31385 then
                  if code == 31379 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 8), (4, 8), (5, 7), (6, 7)], [(0, 1), (0, 3), (1, 5), (2, 5), (2, 6), (3, 5), (4, 6), (4, 8), (5, 7), (7, 8)]) else ([], [])
                else
                  if code == 31385 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 8), (3, 8), (4, 6), (5, 7), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 5), (4, 8), (6, 7), (7, 8)]) else ([], [])
            else
              if code < 31401 then
                if code == 31397 then ([(0, 1), (0, 4), (1, 5), (2, 5), (2, 7), (3, 6), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 6), (4, 6), (5, 8), (6, 7), (7, 8)]) else ([], [])
              else
                if code < 31657 then
                  if code == 31401 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 8), (3, 8), (4, 6), (5, 7), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 6), (4, 8), (5, 7), (7, 8)]) else ([], [])
                else
                  if code == 31657 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 8), (3, 8), (4, 5), (5, 7), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 6), (4, 5), (4, 6), (4, 8), (5, 7), (7, 8)]) else ([], [])
          else
            if code < 31846 then
              if code < 31829 then
                if code == 31827 then ([(0, 2), (0, 3), (1, 5), (1, 6), (2, 6), (3, 7), (4, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 7), (5, 8), (6, 7), (6, 8)]) else ([], [])
              else
                if code < 31843 then
                  if code == 31829 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 5), (4, 8), (5, 8), (6, 7)], [(0, 1), (0, 3), (1, 5), (2, 5), (2, 7), (3, 7), (4, 7), (4, 8), (6, 7), (6, 8)]) else ([], [])
                else
                  if code == 31843 then ([(0, 2), (0, 3), (1, 5), (1, 6), (2, 6), (3, 7), (4, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 6), (4, 7), (5, 7), (5, 8), (6, 8)]) else ([], [])
            else
              if code < 31891 then
                if code == 31846 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 7), (3, 7), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (4, 7), (5, 7), (5, 8), (6, 8)]) else ([], [])
              else
                if code < 31897 then
                  if code == 31891 then ([(0, 2), (0, 3), (1, 5), (1, 6), (2, 6), (3, 8), (4, 7), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 8), (5, 7), (6, 7), (6, 8)]) else ([], [])
                else
                  if code == 31897 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 8), (3, 8), (4, 7), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 8), (5, 7), (6, 7), (6, 8)]) else ([], [])
        else
          if code < 31946 then
            if code < 31941 then
              if code < 31914 then
                if code == 31907 then ([(0, 2), (0, 3), (1, 5), (1, 6), (2, 6), (3, 8), (4, 7), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 6), (4, 8), (5, 7), (5, 8), (6, 7)]) else ([], [])
              else
                if code < 31939 then
                  if code == 31914 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 8), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (4, 8), (5, 7), (5, 8), (6, 7)]) else ([], [])
                else
                  if code == 31939 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 8), (4, 7), (5, 8), (6, 7)]) else ([], [])
            else
              if code < 31942 then
                if code == 31941 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 5), (3, 7), (3, 8), (4, 8), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 7), (4, 7), (5, 8), (6, 7), (6, 8)]) else ([], [])
              else
                if code < 31945 then
                  if code == 31942 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 7), (4, 7), (5, 7), (5, 8), (6, 8)]) else ([], [])
                else
                  if code == 31945 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 5), (2, 8), (3, 8), (4, 7), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 8), (5, 7), (6, 8)]) else ([], [])
          else
            if code < 56515 then
              if code < 40131 then
                if code == 31946 then ([(0, 3), (0, 4), (1, 5), (1, 6), (2, 6), (2, 8), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8), (5, 8), (6, 7)]) else ([], [])
              else
                if code < 48323 then
                  if code == 40131 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 8), (4, 7), (5, 7), (6, 8)]) else ([], [])
                else
                  if code == 48323 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 5), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
            else
              if code < 60611 then
                if code == 56515 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 8), (4, 7), (6, 7), (6, 8)]) else ([], [])
              else
                if code < 64707 then
                  if code == 60611 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 7), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 7), (4, 8), (6, 7), (6, 8)]) else ([], [])
                else
                  if code == 64707 then ([(0, 2), (0, 4), (1, 5), (1, 6), (2, 6), (3, 7), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 5), (3, 7), (4, 7), (5, 7), (5, 8), (6, 7), (6, 8)]) else ([], [])
  | 9, 4, 3 =>
    if code < 14691 then
      if code < 7619 then
        if code < 7093 then
          if code < 7063 then
            if code < 6807 then
              if code == 3803 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 8), (3, 7), (3, 8), (4, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 5), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)]) else ([], [])
            else
              if code < 7062 then
                if code == 6807 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 2), (0, 3), (2, 5), (2, 6), (2, 7), (3, 5), (4, 6), (4, 8), (7, 8)]) else ([], [])
              else
                if code == 7062 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 5), (4, 5), (4, 6), (4, 8), (7, 8)]) else ([], [])
          else
            if code < 7077 then
              if code == 7063 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 6), (2, 7), (3, 5), (4, 5), (4, 6), (4, 8), (7, 8)]) else ([], [])
            else
              if code < 7079 then
                if code == 7077 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 6), (4, 5), (4, 6), (4, 8), (7, 8)]) else ([], [])
              else
                if code == 7079 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 5), (2, 7), (3, 6), (4, 5), (4, 6), (4, 8), (7, 8)]) else ([], [])
        else
          if code < 7319 then
            if code < 7094 then
              if code == 7093 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (3, 8), (4, 8)], [(0, 2), (0, 3), (2, 7), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (7, 8)]) else ([], [])
            else
              if code < 7095 then
                if code == 7094 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8)], [(0, 2), (0, 3), (2, 7), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (7, 8)]) else ([], [])
              else
                if code == 7095 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 2), (0, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (4, 8), (7, 8)]) else ([], [])
          else
            if code < 7574 then
              if code < 7335 then
                if code == 7319 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 2), (0, 3), (2, 5), (2, 6), (2, 7), (3, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code == 7335 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 2), (0, 3), (2, 5), (2, 6), (2, 7), (3, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
            else
              if code < 7575 then
                if code == 7574 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 5), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code == 7575 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 6), (2, 7), (3, 5), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
      else
        if code < 7847 then
          if code < 7638 then
            if code < 7623 then
              if code == 7619 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
            else
              if code < 7635 then
                if code == 7623 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 5), (2, 6), (3, 7), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code == 7635 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (3, 7), (3, 8), (4, 8)], [(0, 2), (0, 3), (2, 6), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (6, 8)]) else ([], [])
          else
            if code < 7639 then
              if code == 7638 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8)], [(0, 2), (0, 3), (1, 6), (1, 7), (2, 7), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (6, 8)]) else ([], [])
            else
              if code < 7845 then
                if code == 7639 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 2), (0, 4), (2, 6), (3, 5), (3, 7), (4, 5), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code == 7845 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 6), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
        else
          if code < 7907 then
            if code < 7875 then
              if code == 7847 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 5), (2, 7), (3, 6), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
            else
              if code < 7879 then
                if code == 7875 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
              else
                if code == 7879 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 5), (2, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
          else
            if code < 7911 then
              if code < 7909 then
                if code == 7907 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (3, 7), (3, 8), (4, 8)], [(0, 2), (0, 3), (1, 5), (1, 6), (2, 6), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 8)]) else ([], [])
              else
                if code == 7909 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (3, 8), (4, 8)], [(0, 2), (0, 3), (1, 5), (1, 7), (2, 7), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 8)]) else ([], [])
            else
              if code < 14675 then
                if code == 7911 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
              else
                if code == 14675 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (3, 7), (4, 8), (6, 8)], [(0, 2), (0, 4), (2, 6), (3, 5), (3, 7), (4, 5), (6, 8), (7, 8)]) else ([], [])
    else
      if code < 14966 then
        if code < 14742 then
          if code < 14709 then
            if code < 14693 then
              if code == 14691 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (3, 7), (4, 8), (6, 8)], [(2, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 8), (7, 8)]) else ([], [])
            else
              if code < 14707 then
                if code == 14693 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (3, 7), (4, 8), (6, 8)], [(0, 3), (0, 4), (2, 5), (2, 7), (3, 6), (4, 5), (6, 8), (7, 8)]) else ([], [])
              else
                if code == 14707 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (3, 7), (4, 8), (6, 8)], [(0, 2), (0, 3), (2, 6), (3, 5), (3, 6), (3, 7), (4, 5), (4, 8), (7, 8)]) else ([], [])
          else
            if code < 14710 then
              if code == 14709 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 5), (4, 8), (6, 8)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 5), (6, 8), (7, 8)]) else ([], [])
            else
              if code < 14711 then
                if code == 14710 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 5), (4, 8), (6, 8)], [(0, 2), (0, 3), (2, 6), (3, 5), (3, 6), (3, 7), (4, 5), (4, 8), (7, 8)]) else ([], [])
              else
                if code == 14711 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 5), (4, 8), (6, 8)], [(2, 5), (2, 6), (3, 6), (3, 7), (4, 5), (4, 8), (7, 8)]) else ([], [])
        else
          if code < 14947 then
            if code < 14743 then
              if code == 14742 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (2, 7), (3, 5), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 5), (4, 5), (6, 8), (7, 8)]) else ([], [])
            else
              if code < 14931 then
                if code == 14743 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 6), (2, 7), (3, 5), (4, 5), (6, 8), (7, 8)]) else ([], [])
              else
                if code == 14931 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 8), (5, 8)], [(2, 5), (2, 6), (3, 5), (3, 7), (4, 6), (4, 8), (7, 8)]) else ([], [])
          else
            if code < 14963 then
              if code < 14949 then
                if code == 14947 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 8), (5, 8)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 6), (5, 8), (7, 8)]) else ([], [])
              else
                if code == 14949 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 6), (5, 8), (7, 8)]) else ([], [])
            else
              if code < 14965 then
                if code == 14963 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 8), (5, 8)], [(0, 2), (0, 3), (2, 5), (3, 5), (3, 6), (3, 7), (4, 6), (4, 8), (7, 8)]) else ([], [])
              else
                if code == 14965 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 2), (0, 3), (2, 5), (3, 5), (3, 6), (3, 7), (4, 6), (4, 8), (7, 8)]) else ([], [])
      else
        if code < 15475 then
          if code < 15015 then
            if code < 14967 then
              if code == 14966 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 2), (0, 4), (2, 6), (3, 5), (3, 7), (4, 6), (5, 8), (7, 8)]) else ([], [])
            else
              if code < 15013 then
                if code == 14967 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (4, 8), (5, 8)], [(3, 6), (3, 7), (4, 6), (4, 8), (7, 8)]) else ([], [])
              else
                if code == 15013 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 7), (3, 6), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 7), (3, 6), (4, 6), (5, 8), (7, 8)]) else ([], [])
          else
            if code < 15459 then
              if code < 15443 then
                if code == 15015 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 5), (2, 7), (3, 6), (4, 6), (5, 8), (7, 8)]) else ([], [])
              else
                if code == 15443 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 8), (5, 8)], [(2, 5), (2, 6), (3, 5), (3, 7), (4, 7), (4, 8), (6, 8)]) else ([], [])
            else
              if code < 15461 then
                if code == 15459 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 8), (5, 8)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
              else
                if code == 15461 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 2), (0, 4), (2, 5), (3, 6), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
        else
          if code < 15479 then
            if code < 15477 then
              if code == 15475 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 6), (3, 7), (4, 8), (5, 8)], [(0, 2), (0, 3), (2, 5), (3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (6, 8)]) else ([], [])
            else
              if code < 15478 then
                if code == 15477 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 2), (0, 3), (2, 5), (3, 5), (3, 6), (3, 7), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code == 15478 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 2), (0, 4), (2, 6), (3, 5), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
          else
            if code < 15559 then
              if code < 15555 then
                if code == 15479 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (4, 8), (5, 8)], [(3, 6), (3, 7), (4, 7), (4, 8), (6, 8)]) else ([], [])
              else
                if code == 15555 then ([(0, 1), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (3, 7), (3, 8), (4, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
            else
              if code < 30291 then
                if code == 15559 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 8), (4, 8)], [(0, 3), (0, 4), (2, 5), (2, 6), (3, 7), (4, 7), (5, 8), (6, 8)]) else ([], [])
              else
                if code == 30291 then ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 5), (3, 7), (4, 6), (5, 8), (6, 8)], [(0, 2), (0, 3), (1, 5), (1, 6), (2, 6), (3, 5), (4, 6), (4, 7), (6, 8), (7, 8)]) else ([], [])
  | 9, 5, 2 =>
    if code < 4083 then
      if code < 4013 then
        if code < 3501 then
          if code < 3499 then
            if code == 3435 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 6), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 7), (2, 7), (3, 6), (4, 6), (4, 8), (5, 8)]) else ([], [])
          else
            if code == 3499 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 6), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 7), (3, 6), (4, 7), (4, 8), (5, 8)]) else ([], [])
        else
          if code < 3947 then
            if code == 3501 then ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 6), (2, 6), (2, 8), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 6), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4011 then
              if code == 3947 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 7), (2, 6), (3, 6), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4011 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 6), (3, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
      else
        if code < 4021 then
          if code < 4019 then
            if code == 4013 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (3, 8), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 6), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code == 4019 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 7), (2, 6), (3, 7), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
        else
          if code < 4075 then
            if code == 4021 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (3, 8), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4077 then
              if code == 4075 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 6), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4077 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 8), (3, 8), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 7), (2, 6), (3, 6), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
    else
      if code < 4094 then
        if code < 4086 then
          if code < 4085 then
            if code == 4083 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code == 4085 then ([(0, 1), (0, 2), (0, 4), (0, 5), (1, 7), (2, 8), (3, 7), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 3), (1, 6), (2, 6), (2, 8), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
        else
          if code < 4091 then
            if code == 4086 then ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 7), (2, 7), (2, 8), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 7), (3, 7), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4093 then
              if code == 4091 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 4), (0, 5), (1, 7), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4093 then ([(0, 1), (0, 2), (0, 4), (0, 5), (1, 7), (2, 8), (3, 7), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 6), (3, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
      else
        if code < 7019 then
          if code < 4095 then
            if code == 4094 then ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 7), (2, 7), (2, 8), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (1, 6), (2, 7), (3, 6), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 7003 then
              if code == 4095 then ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 7), (2, 7), (2, 8), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 7003 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 6), (3, 7), (4, 6), (5, 6), (5, 8), (7, 8)]) else ([], [])
        else
          if code < 7579 then
            if code == 7019 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 6), (4, 6), (5, 6), (5, 8), (7, 8)]) else ([], [])
          else
            if code < 7603 then
              if code == 7579 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 7), (3, 6), (4, 8), (5, 8)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 7), (2, 6), (3, 7), (4, 7), (5, 7), (5, 8), (6, 8)]) else ([], [])
            else
              if code == 7603 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (2, 6), (3, 8), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 7), (4, 7), (5, 7), (5, 8), (6, 8)]) else ([], [])
  | 9, 5, 3 =>
    if code < 4019 then
      if code < 3501 then
        if code < 3435 then
          if code < 3419 then
            if code == 2907 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 6), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (4, 6), (5, 6), (5, 8)]) else ([], [])
          else
            if code == 3419 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 6), (3, 6), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (1, 8), (2, 7), (3, 7), (4, 6), (5, 7), (5, 8)]) else ([], [])
        else
          if code < 3483 then
            if code == 3435 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 6), (3, 8), (4, 6), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 6), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 3499 then
              if code == 3483 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 6), (3, 6), (4, 8), (5, 7)], [(0, 1), (0, 2), (0, 4), (0, 5), (1, 6), (1, 7), (1, 8), (2, 7), (3, 6), (3, 7), (4, 7), (5, 8)]) else ([], [])
            else
              if code == 3499 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 6), (3, 8), (4, 7), (5, 7)], [(0, 1), (0, 2), (0, 4), (0, 5), (1, 6), (1, 7), (1, 8), (2, 7), (3, 6), (3, 8), (4, 8), (5, 8)]) else ([], [])
      else
        if code < 3995 then
          if code < 3931 then
            if code == 3501 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 8), (3, 6), (4, 7), (5, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (1, 8), (2, 6), (3, 8), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 3947 then
              if code == 3931 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 6), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 6), (3, 7), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 3947 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 4), (0, 5), (1, 6), (1, 7), (1, 8), (2, 6), (3, 6), (3, 8), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
        else
          if code < 4011 then
            if code == 3995 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 6), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (4, 7), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4013 then
              if code == 4011 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 6), (3, 8), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (2, 7), (3, 6), (4, 8), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4013 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 6), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (1, 8), (2, 6), (3, 8), (4, 8), (5, 7), (5, 8)]) else ([], [])
    else
      if code < 4085 then
        if code < 4075 then
          if code < 4021 then
            if code == 4019 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 6), (3, 8), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 7), (3, 7), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4059 then
              if code == 4021 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 6), (1, 8), (2, 8), (3, 7), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 4), (1, 6), (1, 7), (1, 8), (2, 6), (3, 8), (4, 8), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4059 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 6), (4, 8), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7), (5, 8)]) else ([], [])
        else
          if code < 4077 then
            if code == 4075 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (2, 6), (3, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4083 then
              if code == 4077 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 6), (4, 7), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (1, 7), (1, 8), (2, 6), (3, 8), (4, 6), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4083 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
      else
        if code < 4093 then
          if code < 4086 then
            if code == 4085 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 7), (4, 6), (5, 6)], [(0, 1), (0, 2), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4091 then
              if code == 4086 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 7), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4091 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 7), (3, 8), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (1, 7), (1, 8), (2, 6), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
        else
          if code < 4094 then
            if code == 4093 then ([(0, 2), (0, 3), (0, 4), (0, 5), (1, 7), (1, 8), (2, 8), (3, 7), (4, 6), (5, 6)], [(0, 1), (0, 2), (0, 3), (0, 5), (1, 6), (1, 7), (1, 8), (2, 6), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
          else
            if code < 4095 then
              if code == 4094 then ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)], [(0, 1), (0, 2), (1, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8)]) else ([], [])
            else
              if code == 4095 then ([(0, 1), (0, 3), (0, 4), (0, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)], [(0, 2), (0, 5), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)]) else ([], [])
  | 9, 6, 2 =>
    if code == 1023 then ([(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 8), (2, 8), (3, 7), (4, 7), (5, 7), (6, 7)], [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (2, 7), (3, 8), (4, 8), (5, 8), (6, 8)]) else ([], [])
  | _, _, _ => ([], [])


def pairMemSym (ps : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  if u < v then decide ((u, v) ∈ ps)
  else if v < u then decide ((v, u) ∈ ps)
  else false

def checkWitness (n D k : ℕ) (rest : List (List Bool)) (nbrs : List (List Bool))
    (allowed : List (ℕ × ℕ)) (rBools : List Bool) : Bool :=
  let code := bCode (rest.flatten ++ rBools)
  let e1 := (lookupWitness n D k code).1
  let e2 := (lookupWitness n D k code).2
  let sub1 := e1.all fun uv =>
    decide (uv.1 < uv.2 ∧ uv.2 < n) && cfgAdj D nbrs allowed rBools uv.1 uv.2
  let sub2 := e2.all fun uv =>
    decide (uv.1 < uv.2 ∧ uv.2 < n) && cfgAdj D nbrs allowed rBools uv.1 uv.2
  let cov := (allPairsBelow n).all fun uv =>
    if cfgAdj D nbrs allowed rBools uv.1 uv.2 then
      decide ((uv.1, uv.2) ∈ e1 ∨ (uv.1, uv.2) ∈ e2)
    else true
  let even1 := (List.range n).all fun v =>
    decide (((List.range n).filter (fun w => pairMemSym e1 v w)).length % 2 = 0)
  let even2 := (List.range n).all fun v =>
    decide (((List.range n).filter (fun w => pairMemSym e2 v w)).length % 2 = 0)
  sub1 && sub2 && cov && even1 && even2

private lemma all_flatMap_eq_true {α β : Type} (l : List α) (f : α → List β) (p : β → Bool)
    (h : ∀ x ∈ l, (f x).all p = true) : (l.flatMap f).all p = true := by
  rw [List.all_eq_true]
  intro y hy
  obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
  exact List.all_eq_true.mp (h x hx) y hyx

def checkPool (n D : ℕ) : List (List Bool) :=
  let rLen := n - 1 - D
  (allBoolLists rLen).filter fun bl =>
    let c := bl.count true
    decide (2 ≤ c ∧ c ≤ D - 1)

def checkOneRest (n D k : ℕ) (m0 : List Bool) (rest : List (List Bool)) : Bool :=
  let rLen := n - 1 - D
  let nbrs := m0 :: rest
  let allowed := allowedPairs rLen nbrs
  (allBoolLists allowed.length).all fun rBools =>
    if isValidCfg n D nbrs allowed rBools then
      checkWitness n D k rest nbrs allowed rBools
    else true

def checkHead (n D k : ℕ) (x : List Bool) : Bool :=
  let rLen := n - 1 - D
  let pool := checkPool n D
  let m0 := (List.range rLen).map (fun a => decide (a < k))
  ((genSortedTuples (pool.filter (fun y => decide (bCode x ≤ bCode y))) (D - 2)).map (x :: ·)).all
    (checkOneRest n D k m0)

def checkAllConfigs (n D k : ℕ) : Bool :=
  let rLen := n - 1 - D
  let pool := (allBoolLists rLen).filter fun bl =>
    let c := bl.count true
    decide (2 ≤ c ∧ c ≤ D - 1)
  let m0 := (List.range rLen).map (fun a => decide (a < k))
  (genSortedTuples pool (D - 1)).all fun rest =>
    let nbrs := m0 :: rest
    let allowed := allowedPairs rLen nbrs
    (allBoolLists allowed.length).all fun rBools =>
      if isValidCfg n D nbrs allowed rBools then
        checkWitness n D k rest nbrs allowed rBools
      else true

private lemma checkPool_9_4_eq : checkPool 9 4 = [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]] := by decide
private lemma checkTriple_6_3_2 : checkAllConfigs 6 3 2 = true := by decide
private lemma checkTriple_7_4_2 : checkAllConfigs 7 4 2 = true := by decide
private lemma checkTriple_8_3_2 : checkAllConfigs 8 3 2 = true := by decide
private lemma checkTriple_8_4_2 : checkAllConfigs 8 4 2 = true := by decide
private lemma checkTriple_8_4_3 : checkAllConfigs 8 4 3 = true := by decide
private lemma checkTriple_8_5_2 : checkAllConfigs 8 5 2 = true := by decide
private lemma checkTriple_9_4_2_p0_0 : (List.map (fun x => [false, false, true, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p0_3 : (List.map (fun x => [false, false, true, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p0_6 : (List.map (fun x => [false, false, true, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h0 : checkHead 9 4 2 [false, false, true, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) = [[false, false, true, true], [false, true, true, true], [true, false, true, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact checkTriple_9_4_2_p0_0
  · exact checkTriple_9_4_2_p0_3
  · exact checkTriple_9_4_2_p0_6
private lemma checkTriple_9_4_2_p1_0 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p1_1 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p1_3 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p1_6 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p1_8 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h1 : checkHead 9 4 2 [false, true, false, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_p1_0
  · exact checkTriple_9_4_2_p1_1
  · exact checkTriple_9_4_2_p1_3
  · exact checkTriple_9_4_2_p1_6
  · exact checkTriple_9_4_2_p1_8
private lemma checkTriple_9_4_2_p2_0 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p2_1 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p2_2 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p2_3 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p2_4 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p2_6 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p2_8 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p2_9 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h2 : checkHead 9 4 2 [false, true, true, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_p2_0
  · exact checkTriple_9_4_2_p2_1
  · exact checkTriple_9_4_2_p2_2
  · exact checkTriple_9_4_2_p2_3
  · exact checkTriple_9_4_2_p2_4
  · exact checkTriple_9_4_2_p2_6
  · exact checkTriple_9_4_2_p2_8
  · exact checkTriple_9_4_2_p2_9
private lemma checkTriple_9_4_2_p3_3 : (List.map (fun x => [false, true, true, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, true, true, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h3 : checkHead 9 4 2 [false, true, true, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) = [[false, true, true, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl
  · exact checkTriple_9_4_2_p3_3
private lemma checkTriple_9_4_2_p4_0 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p4_1 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p4_3 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p4_4 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p4_6 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p4_8 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h4 : checkHead 9 4 2 [true, false, false, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_p4_0
  · exact checkTriple_9_4_2_p4_1
  · exact checkTriple_9_4_2_p4_3
  · exact checkTriple_9_4_2_p4_4
  · exact checkTriple_9_4_2_p4_6
  · exact checkTriple_9_4_2_p4_8
private lemma checkTriple_9_4_2_p5_0 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_1 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_2 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_3 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_4 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_5 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, false, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_6 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_8 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p5_9 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h5 : checkHead 9 4 2 [true, false, true, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, false, true, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_p5_0
  · exact checkTriple_9_4_2_p5_1
  · exact checkTriple_9_4_2_p5_2
  · exact checkTriple_9_4_2_p5_3
  · exact checkTriple_9_4_2_p5_4
  · exact checkTriple_9_4_2_p5_5
  · exact checkTriple_9_4_2_p5_6
  · exact checkTriple_9_4_2_p5_8
  · exact checkTriple_9_4_2_p5_9
private lemma checkTriple_9_4_2_p6_3 : (List.map (fun x => [true, false, true, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p6_6 : (List.map (fun x => [true, false, true, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h6 : checkHead 9 4 2 [true, false, true, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) = [[false, true, true, true], [true, false, true, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact checkTriple_9_4_2_p6_3
  · exact checkTriple_9_4_2_p6_6
private lemma checkTriple_9_4_2_p7_0 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_1 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_2 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_3 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_4 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_5 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, false, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_6 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_7 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, true, false, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_8 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p7_9 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h7 : checkHead 9 4 2 [true, true, false, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, true, false, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_p7_0
  · exact checkTriple_9_4_2_p7_1
  · exact checkTriple_9_4_2_p7_2
  · exact checkTriple_9_4_2_p7_3
  · exact checkTriple_9_4_2_p7_4
  · exact checkTriple_9_4_2_p7_5
  · exact checkTriple_9_4_2_p7_6
  · exact checkTriple_9_4_2_p7_7
  · exact checkTriple_9_4_2_p7_8
  · exact checkTriple_9_4_2_p7_9
private lemma checkTriple_9_4_2_p8_0 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p8_3 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p8_6 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p8_8 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h8 : checkHead 9 4 2 [true, true, false, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) = [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_p8_0
  · exact checkTriple_9_4_2_p8_3
  · exact checkTriple_9_4_2_p8_6
  · exact checkTriple_9_4_2_p8_8
private lemma checkTriple_9_4_2_p9_0 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p9_1 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p9_3 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p9_4 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p9_6 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p9_8 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_p9_9 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_2_h9 : checkHead 9 4 2 [true, true, true, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_p9_0
  · exact checkTriple_9_4_2_p9_1
  · exact checkTriple_9_4_2_p9_3
  · exact checkTriple_9_4_2_p9_4
  · exact checkTriple_9_4_2_p9_6
  · exact checkTriple_9_4_2_p9_8
  · exact checkTriple_9_4_2_p9_9
private lemma checkTriple_9_4_2 : checkAllConfigs 9 4 2 = true := by
  unfold checkAllConfigs
  change (genSortedTuples (checkPool 9 4) 3).all (checkOneRest 9 4 2 (List.map (fun a => decide (a < 2)) (List.range (9 - 1 - 4)))) = true
  rw [genSortedTuples]
  apply all_flatMap_eq_true
  intro x hx
  rw [checkPool_9_4_eq] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_2_h0
  · exact checkTriple_9_4_2_h1
  · exact checkTriple_9_4_2_h2
  · exact checkTriple_9_4_2_h3
  · exact checkTriple_9_4_2_h4
  · exact checkTriple_9_4_2_h5
  · exact checkTriple_9_4_2_h6
  · exact checkTriple_9_4_2_h7
  · exact checkTriple_9_4_2_h8
  · exact checkTriple_9_4_2_h9
private lemma checkTriple_9_4_3_p0_0 : (List.map (fun x => [false, false, true, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p0_3 : (List.map (fun x => [false, false, true, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p0_6 : (List.map (fun x => [false, false, true, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h0 : checkHead 9 4 3 [false, false, true, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) = [[false, false, true, true], [false, true, true, true], [true, false, true, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact checkTriple_9_4_3_p0_0
  · exact checkTriple_9_4_3_p0_3
  · exact checkTriple_9_4_3_p0_6
private lemma checkTriple_9_4_3_p1_0 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p1_1 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p1_3 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p1_6 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p1_8 : (List.map (fun x => [false, true, false, true] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h1 : checkHead 9 4 3 [false, true, false, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_p1_0
  · exact checkTriple_9_4_3_p1_1
  · exact checkTriple_9_4_3_p1_3
  · exact checkTriple_9_4_3_p1_6
  · exact checkTriple_9_4_3_p1_8
private lemma checkTriple_9_4_3_p2_0 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p2_1 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p2_2 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p2_3 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p2_4 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p2_6 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p2_8 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p2_9 : (List.map (fun x => [false, true, true, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h2 : checkHead 9 4 3 [false, true, true, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_p2_0
  · exact checkTriple_9_4_3_p2_1
  · exact checkTriple_9_4_3_p2_2
  · exact checkTriple_9_4_3_p2_3
  · exact checkTriple_9_4_3_p2_4
  · exact checkTriple_9_4_3_p2_6
  · exact checkTriple_9_4_3_p2_8
  · exact checkTriple_9_4_3_p2_9
private lemma checkTriple_9_4_3_p3_3 : (List.map (fun x => [false, true, true, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, true, true, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h3 : checkHead 9 4 3 [false, true, true, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) = [[false, true, true, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl
  · exact checkTriple_9_4_3_p3_3
private lemma checkTriple_9_4_3_p4_0 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p4_1 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p4_3 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p4_4 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p4_6 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p4_8 : (List.map (fun x => [true, false, false, true] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h4 : checkHead 9 4 3 [true, false, false, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_p4_0
  · exact checkTriple_9_4_3_p4_1
  · exact checkTriple_9_4_3_p4_3
  · exact checkTriple_9_4_3_p4_4
  · exact checkTriple_9_4_3_p4_6
  · exact checkTriple_9_4_3_p4_8
private lemma checkTriple_9_4_3_p5_0 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_1 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_2 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_3 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_4 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_5 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, false, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_6 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_8 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p5_9 : (List.map (fun x => [true, false, true, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h5 : checkHead 9 4 3 [true, false, true, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, false, true, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_p5_0
  · exact checkTriple_9_4_3_p5_1
  · exact checkTriple_9_4_3_p5_2
  · exact checkTriple_9_4_3_p5_3
  · exact checkTriple_9_4_3_p5_4
  · exact checkTriple_9_4_3_p5_5
  · exact checkTriple_9_4_3_p5_6
  · exact checkTriple_9_4_3_p5_8
  · exact checkTriple_9_4_3_p5_9
private lemma checkTriple_9_4_3_p6_3 : (List.map (fun x => [true, false, true, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p6_6 : (List.map (fun x => [true, false, true, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, true, true, true], [true, false, true, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h6 : checkHead 9 4 3 [true, false, true, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) = [[false, true, true, true], [true, false, true, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact checkTriple_9_4_3_p6_3
  · exact checkTriple_9_4_3_p6_6
private lemma checkTriple_9_4_3_p7_0 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_1 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_2 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_3 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_4 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_5 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, false, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_6 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_7 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, true, false, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_8 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p7_9 : (List.map (fun x => [true, true, false, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h7 : checkHead 9 4 3 [true, true, false, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, true, false, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, false], [false, true, true, true], [true, false, false, true], [true, false, true, false], [true, false, true, true], [true, true, false, false], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_p7_0
  · exact checkTriple_9_4_3_p7_1
  · exact checkTriple_9_4_3_p7_2
  · exact checkTriple_9_4_3_p7_3
  · exact checkTriple_9_4_3_p7_4
  · exact checkTriple_9_4_3_p7_5
  · exact checkTriple_9_4_3_p7_6
  · exact checkTriple_9_4_3_p7_7
  · exact checkTriple_9_4_3_p7_8
  · exact checkTriple_9_4_3_p7_9
private lemma checkTriple_9_4_3_p8_0 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p8_3 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p8_6 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p8_8 : (List.map (fun x => [true, true, false, true] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h8 : checkHead 9 4 3 [true, true, false, true] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) = [[false, false, true, true], [false, true, true, true], [true, false, true, true], [true, true, false, true]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_p8_0
  · exact checkTriple_9_4_3_p8_3
  · exact checkTriple_9_4_3_p8_6
  · exact checkTriple_9_4_3_p8_8
private lemma checkTriple_9_4_3_p9_0 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [false, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p9_1 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [false, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p9_3 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [false, true, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [false, true, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p9_4 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, false, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p9_6 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, false, true, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, false, true, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p9_8 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, true, false, true] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, false, true] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_p9_9 : (List.map (fun x => [true, true, true, false] :: x) (List.map (fun x => [true, true, true, false] :: x) (genSortedTuples (List.filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]]) 1))).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true := by decide
private lemma checkTriple_9_4_3_h9 : checkHead 9 4 3 [true, true, true, false] = true := by
  unfold checkHead
  have hfilt : (checkPool 9 4).filter (fun y => decide (bCode [true, true, true, false] ≤ bCode y)) = [[false, false, true, true], [false, true, false, true], [false, true, true, true], [true, false, false, true], [true, false, true, true], [true, true, false, true], [true, true, true, false]] := by decide
  dsimp only
  rw [hfilt, genSortedTuples, List.map_flatMap]
  apply all_flatMap_eq_true
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_p9_0
  · exact checkTriple_9_4_3_p9_1
  · exact checkTriple_9_4_3_p9_3
  · exact checkTriple_9_4_3_p9_4
  · exact checkTriple_9_4_3_p9_6
  · exact checkTriple_9_4_3_p9_8
  · exact checkTriple_9_4_3_p9_9
private lemma checkTriple_9_4_3 : checkAllConfigs 9 4 3 = true := by
  unfold checkAllConfigs
  change (genSortedTuples (checkPool 9 4) 3).all (checkOneRest 9 4 3 (List.map (fun a => decide (a < 3)) (List.range (9 - 1 - 4)))) = true
  rw [genSortedTuples]
  apply all_flatMap_eq_true
  intro x hx
  rw [checkPool_9_4_eq] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTriple_9_4_3_h0
  · exact checkTriple_9_4_3_h1
  · exact checkTriple_9_4_3_h2
  · exact checkTriple_9_4_3_h3
  · exact checkTriple_9_4_3_h4
  · exact checkTriple_9_4_3_h5
  · exact checkTriple_9_4_3_h6
  · exact checkTriple_9_4_3_h7
  · exact checkTriple_9_4_3_h8
  · exact checkTriple_9_4_3_h9
private lemma checkTriple_9_5_2 : checkAllConfigs 9 5 2 = true := by decide
private lemma checkTriple_9_5_3 : checkAllConfigs 9 5 3 = true := by decide
private lemma checkTriple_9_6_2 : checkAllConfigs 9 6 2 = true := by decide

private lemma checkAllConfigs_true (n D k : ℕ)
    (hn6 : 6 ≤ n) (hn9 : n ≤ 9) (hD3 : 3 ≤ D) (hDn : D + 3 ≤ n)
    (hodd : ¬ (n % 2 = 1 ∧ D = 3))
    (hk2 : 2 ≤ k) (hkD : k ≤ D - 1) (hkr : k ≤ n - 1 - D) :
    checkAllConfigs n D k = true := by
  obtain rfl | rfl | rfl | rfl : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  · have hD : D = 3 := by omega
    have hk : k = 2 := by omega
    subst hD; subst hk; exact checkTriple_6_3_2
  · have hDne3 : D ≠ 3 := fun h => hodd ⟨rfl, h⟩
    have hD : D = 4 := by omega
    have hk : k = 2 := by omega
    subst hD; subst hk; exact checkTriple_7_4_2
  · obtain rfl | rfl | rfl : D = 3 ∨ D = 4 ∨ D = 5 := by omega
    · have hk : k = 2 := by omega
      subst hk; exact checkTriple_8_3_2
    · obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
      · exact checkTriple_8_4_2
      · exact checkTriple_8_4_3
    · have hk : k = 2 := by omega
      subst hk; exact checkTriple_8_5_2
  · have hDne3 : D ≠ 3 := fun h => hodd ⟨rfl, h⟩
    obtain rfl | rfl | rfl : D = 4 ∨ D = 5 ∨ D = 6 := by omega
    · obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
      · exact checkTriple_9_4_2
      · exact checkTriple_9_4_3
    · obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
      · exact checkTriple_9_5_2
      · exact checkTriple_9_5_3
    · have hk : k = 2 := by omega
      subst hk; exact checkTriple_9_6_2

/-! ### Part 4: Bridging Simple Triangle-Free `δ ≥ 3` Graphs to `checkAllConfigs` -/

private lemma even_sum_degrees {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hirr : ∀ i, adj i i = false) (hsym : ∀ i j, adj i j = adj j i) :
    (∑ i : Fin n, (Finset.univ.filter (fun j => adj i j = true)).card) % 2 = 0 := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => adj p.1 p.2 = true)
  have hsum : (∑ i : Fin n, (Finset.univ.filter (fun j => adj i j = true)).card) = P.card := by
    have h1 : P = Finset.univ.biUnion (fun i => (Finset.univ.filter (fun j => adj i j = true)).map
        ⟨fun j => (i, j), fun _ _ h => by simpa using h⟩) := by
      ext ⟨i, j⟩
      simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_filter]
      constructor
      · intro h; exact ⟨i, j, h, rfl⟩
      · rintro ⟨a, b, h, hab⟩; cases hab; exact h
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_map]
    · intro i1 _ i2 _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨j1, _, rfl⟩ := hp1
      obtain ⟨j2, _, heq⟩ := hp2
      exact hne (congrArg Prod.fst heq).symm
  rw [hsum]
  let L := P.filter (fun p => p.1 < p.2)
  let U := P.filter (fun p => p.2 < p.1)
  have hpart : L ∪ U = P := by
    ext ⟨i, j⟩
    simp only [L, U, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hadj
      have hne : i ≠ j := fun heq => by subst heq; rw [hirr i] at hadj; cases hadj
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact Or.inl ⟨hadj, hij⟩
      · exact Or.inr ⟨hadj, hji⟩
  have hdisj : Disjoint L U :=
    Finset.disjoint_left.mpr fun p hp1 hp2 =>
      lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hbij : L.card = U.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      obtain ⟨hpP, hij⟩ := Finset.mem_filter.mp hp
      have hadj := (Finset.mem_filter.mp hpP).2
      rw [hsym i j] at hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hij⟩
    · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨i, j⟩ hp
      obtain ⟨hpP, hji⟩ := Finset.mem_filter.mp hp
      have hadj := (Finset.mem_filter.mp hpP).2
      rw [hsym i j] at hadj
      exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hji⟩, rfl⟩
  have hpcard : P.card = 2 * L.card := by
    rw [← hpart, Finset.card_union_of_disjoint hdisj, ← hbij]
    ring
  rw [hpcard]
  omega

private lemma count_true_ofFn {r : ℕ} (g : Fin r → Bool) :
    (List.ofFn g).count true = (Finset.univ.filter (fun a : Fin r => g a = true)).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i => g i.succ)]
    have hsplit : (Finset.univ.filter (fun a : Fin (r + 1) => g a = true)).card =
        (if g 0 = true then 1 else 0) +
        (Finset.univ.filter (fun i : Fin r => g i.succ = true)).card := by
      calc
        (Finset.univ.filter (fun a : Fin (r + 1) => g a = true)).card
          = ∑ a : Fin (r + 1), if g a = true then 1 else 0 := by rw [Finset.card_filter]
        _ = (if g 0 = true then 1 else 0) + ∑ i : Fin r, if g i.succ = true then 1 else 0 :=
              Fin.sum_univ_succ _
        _ = _ := by rw [Finset.card_filter]
    rw [hsplit]
    by_cases hg0 : g 0 = true <;> simp [hg0, Nat.add_comm]

private lemma isSortedCode_ofFn {m : ℕ} (f : Fin m → List Bool)
    (hmono : Monotone (fun i => bCode (f i))) :
    isSortedCode (List.ofFn f) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [isSortedCode, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hmono (Fin.zero_le _), ?_⟩
      rw [← List.ofFn_succ (f := fun i : Fin (m' + 1) => f i.succ)]
      exact ih (fun i => f i.succ) (fun i j hij => hmono (Fin.succ_le_succ_iff.mpr hij))

private lemma getBit_ofFn {r : ℕ} (g : Fin r → Bool) (a : ℕ) (ha : a < r) :
    getBit (List.ofFn g) a = g ⟨a, ha⟩ := by
  unfold getBit
  rw [List.getD_eq_getElem _ _ (by simp [ha])]
  simp

private lemma getD_ofFn {m : ℕ} (f : Fin m → List Bool) (i : ℕ) (hi : i < m) :
    (List.ofFn f).getD i [] = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

private lemma list_filter_range_length (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length =
      (Finset.univ.filter (fun i : Fin n => p i.1 = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    have hsplit : (Finset.univ.filter (fun i : Fin (n + 1) => p i.1 = true)).card =
        (Finset.univ.filter (fun i : Fin n => p i.1 = true)).card +
        (if p n = true then 1 else 0) := by
      calc
        (Finset.univ.filter (fun i : Fin (n + 1) => p i.1 = true)).card
          = ∑ i : Fin (n + 1), if p i.1 = true then 1 else 0 := by rw [Finset.card_filter]
        _ = (∑ i : Fin n, if p i.castSucc.1 = true then 1 else 0) +
            (if p (Fin.last n).1 = true then 1 else 0) := Fin.sum_univ_castSucc _
        _ = _ := by rw [Finset.card_filter]; rfl
    rw [hsplit]
    by_cases hpn : p n = true <;> simp [hpn]

private lemma simple_tf_min3_k4_cover {n : ℕ} (hn3 : 3 ≤ n) (hn9 : n ≤ 9)
    (adj : Fin n → Fin n → Bool)
    (hirr : ∀ i, adj i i = false)
    (hsym : ∀ i j, adj i j = adj j i)
    (hmin3 : ∀ i, 3 ≤ (Finset.univ.filter (fun j => adj i j = true)).card)
    (htf : ∀ i j w, adj i j = true → adj i w = true → adj j w = false) :
    ∃ in1 in2 : Fin n → Fin n → Bool,
      (∀ i, in1 i i = false ∧ in2 i i = false) ∧
      (∀ i j, in1 i j = in1 j i ∧ in2 i j = in2 j i) ∧
      (∀ i j, in1 i j = true → adj i j = true) ∧
      (∀ i j, in2 i j = true → adj i j = true) ∧
      (∀ i j, adj i j = true → in1 i j = true ∨ in2 i j = true) ∧
      (∀ i, (Finset.univ.filter (fun j => in1 i j = true)).card % 2 = 0) ∧
      (∀ i, (Finset.univ.filter (fun j => in2 i j = true)).card % 2 = 0) := by
  let deg : Fin n → ℕ := fun i => (Finset.univ.filter (fun j => adj i j = true)).card
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_fin]; omega)
  obtain ⟨v0, _, hv0_max⟩ := Finset.exists_max_image Finset.univ deg hne_univ
  let D : ℕ := deg v0
  have hD3 : 3 ≤ D := hmin3 v0
  let N0 : Finset (Fin n) := Finset.univ.filter (fun u => adj v0 u = true)
  have hN0_card : N0.card = D := rfl
  have hv0_not_N0 : v0 ∉ N0 := by simp [N0, hirr v0]
  obtain ⟨v1, hv1_N0⟩ := Finset.card_pos.mp (by omega : 0 < N0.card)
  have hadj_01 : adj v0 v1 = true := (Finset.mem_filter.mp hv1_N0).2
  have hv1_ne_v0 : v1 ≠ v0 := fun heq => by subst heq; exact hv0_not_N0 hv1_N0
  let R : Finset (Fin n) := Finset.univ \ insert v0 N0
  have hins_card : (insert v0 N0).card = D + 1 := by
    rw [Finset.card_insert_of_notMem hv0_not_N0, hN0_card]
  have hD1_le : D + 1 ≤ n := by
    have := Finset.card_le_univ (insert v0 N0)
    rwa [hins_card, Fintype.card_fin] at this
  let rLen : ℕ := n - 1 - D
  have hR_card : R.card = rLen := by
    dsimp [R, rLen]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hins_card]
    omega
  let S3 : Finset (Fin n) := (Finset.univ.filter (fun w => adj v1 w = true)).erase v0
  have hv0_in_N1 : v0 ∈ Finset.univ.filter (fun w => adj v1 w = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v0, (hsym v0 v1).symm.trans hadj_01⟩
  have hS3_sub_R : S3 ⊆ R := by
    intro w hw
    obtain ⟨hw_ne, hw_f⟩ := Finset.mem_erase.mp hw
    have hadj_1w : adj v1 w = true := (Finset.mem_filter.mp hw_f).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
    simp only [Finset.mem_insert, not_or]
    refine ⟨hw_ne, fun hw_N0 => ?_⟩
    have hadj_0w : adj v0 w = true := (Finset.mem_filter.mp hw_N0).2
    have hfalse := htf v0 v1 w hadj_01 hadj_0w
    rw [hadj_1w] at hfalse
    cases hfalse
  let k : ℕ := S3.card
  have hk_eq : k = deg v1 - 1 := Finset.card_erase_of_mem hv0_in_N1
  have hk2 : 2 ≤ k := by have : 3 ≤ deg v1 := hmin3 v1; omega
  have hkD : k ≤ D - 1 := by have := hv0_max v1 (Finset.mem_univ v1); omega
  have hkr : k ≤ rLen := by rw [← hR_card]; exact Finset.card_le_card hS3_sub_R
  have hDn : D + 3 ≤ n := by omega
  have hn6 : 6 ≤ n := by omega
  have hodd : ¬ (n % 2 = 1 ∧ D = 3) := by
    rintro ⟨hn_odd, hD_eq3⟩
    have hall3 : ∀ i : Fin n, deg i = 3 := by
      intro i
      have hlo : 3 ≤ deg i := hmin3 i
      have hhi : deg i ≤ 3 := hD_eq3 ▸ hv0_max i (Finset.mem_univ i)
      omega
    have hev := even_sum_degrees adj hirr hsym
    have hsum3 : (∑ i : Fin n, deg i) = 3 * n := by
      rw [Finset.sum_congr rfl (fun i _ => hall3 i), Finset.sum_const, Finset.card_fin,
        smul_eq_mul, mul_comm]
    dsimp [deg] at hsum3
    rw [hsum3] at hev
    omega
  let S2 : Finset (Fin n) := N0.erase v1
  have hS2_card : S2.card = D - 1 := by rw [Finset.card_erase_of_mem hv1_N0, hN0_card]
  let S4 : Finset (Fin n) := R \ S3
  have hS4_card : S4.card = rLen - k := by
    dsimp [S4, k]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS3_sub_R, hR_card]
  let e3 : Fin k ≃ S3 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let e4 : Fin (rLen - k) ≃ S4 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS4_card])).symm
  let rVert : Fin rLen → Fin n := fun a =>
    if ha : a.1 < k then (e3 ⟨a.1, ha⟩).1
    else (e4 ⟨a.1 - k, by omega⟩).1
  have hrVert_R : ∀ a : Fin rLen, rVert a ∈ R := by
    intro a; dsimp [rVert]
    split_ifs with ha
    · exact hS3_sub_R (e3 ⟨a.1, ha⟩).2
    · exact (Finset.mem_sdiff.mp (e4 ⟨a.1 - k, by omega⟩).2).1
  have hrVert_inj : Function.Injective rVert := by
    intro a b heq
    dsimp [rVert] at heq
    split_ifs at heq with ha hb hb
    · have := e3.injective (Subtype.ext heq)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · exfalso
      have hm3 := (e3 ⟨a.1, ha⟩).2
      have hm4 := (e4 ⟨b.1 - k, by omega⟩).2
      exact (Finset.mem_sdiff.mp hm4).2 (heq ▸ hm3)
    · exfalso
      have hm3 := (e3 ⟨b.1, hb⟩).2
      have hm4 := (e4 ⟨a.1 - k, by omega⟩).2
      exact (Finset.mem_sdiff.mp hm4).2 (heq.symm ▸ hm3)
    · have := e4.injective (Subtype.ext heq)
      have hv : a.1 - k = b.1 - k := congrArg Fin.val this
      exact Fin.ext (by omega)
  let rowVec : Fin n → List Bool := fun u => List.ofFn (fun a : Fin rLen => adj u (rVert a))
  let e2_raw : Fin (D - 1) ≃ S2 :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS2_card])).symm
  let σ2 : Equiv.Perm (Fin (D - 1)) := Tuple.sort (fun i : Fin (D - 1) => bCode (rowVec (e2_raw i).1))
  let e2 : Fin (D - 1) ≃ S2 := σ2.trans e2_raw
  have he2_mono : Monotone (fun i : Fin (D - 1) => bCode (rowVec (e2 i).1)) :=
    Tuple.monotone_sort (fun i : Fin (D - 1) => bCode (rowVec (e2_raw i).1))
  let emb : Fin n → Fin n := fun i =>
    if i.1 = 0 then v0
    else if i.1 = 1 then v1
    else if h2 : i.1 - 2 < D - 1 then (e2 ⟨i.1 - 2, h2⟩).1
    else rVert ⟨i.1 - 1 - D, by have := i.2; dsimp [rLen]; omega⟩
  have hemb_cat : ∀ i : Fin n,
      (i.1 = 0 ∧ emb i = v0) ∨
      (i.1 = 1 ∧ emb i = v1) ∨
      (2 ≤ i.1 ∧ i.1 ≤ D ∧ emb i ∈ S2) ∨
      (D + 1 ≤ i.1 ∧ emb i ∈ R) := by
    intro i; dsimp [emb]
    by_cases h0 : i.1 = 0
    · exact Or.inl ⟨h0, by simp [h0]⟩
    · by_cases h1 : i.1 = 1
      · exact Or.inr (Or.inl ⟨h1, by simp [h1]⟩)
      · by_cases h2 : i.1 - 2 < D - 1
        · right; right; left
          refine ⟨by omega, by omega, ?_⟩
          simp [h0, h1, h2]
        · right; right; right
          refine ⟨by omega, ?_⟩
          simp [h0, h1, h2, hrVert_R]
  have hemb_inj : Function.Injective emb := by
    intro i j heq
    have hi := hemb_cat i
    have hj := hemb_cat j
    rcases hi with ⟨hi0, ei⟩ | ⟨hi1, ei⟩ | ⟨hi2, hiD, hm_i⟩ | ⟨hiR, hm_i⟩ <;>
    rcases hj with ⟨hj0, ej⟩ | ⟨hj1, ej⟩ | ⟨hj2, hjD, hm_j⟩ | ⟨hjR, hm_j⟩
    · exact Fin.ext (hi0.trans hj0.symm)
    · exfalso; exact hv1_ne_v0 (ej.symm.trans (heq.symm.trans ei))
    · exfalso; rw [← heq, ei] at hm_j; exact hv0_not_N0 (Finset.mem_of_mem_erase hm_j)
    · exfalso; rw [← heq, ei] at hm_j; exact (Finset.mem_sdiff.mp hm_j).2 (Finset.mem_insert_self v0 N0)
    · exfalso; exact hv1_ne_v0 (ei.symm.trans (heq.trans ej))
    · exact Fin.ext (hi1.trans hj1.symm)
    · exfalso; rw [← heq, ei] at hm_j; exact (Finset.mem_erase.mp hm_j).1 rfl
    · exfalso; rw [← heq, ei] at hm_j; exact (Finset.mem_sdiff.mp hm_j).2 (Finset.mem_insert_of_mem hv1_N0)
    · exfalso; rw [heq, ej] at hm_i; exact hv0_not_N0 (Finset.mem_of_mem_erase hm_i)
    · exfalso; rw [heq, ej] at hm_i; exact (Finset.mem_erase.mp hm_i).1 rfl
    · dsimp [emb] at heq
      have hi0 : i.1 ≠ 0 := by omega
      have hi1 : i.1 ≠ 1 := by omega
      have hi2' : i.1 - 2 < D - 1 := by omega
      have hj0 : j.1 ≠ 0 := by omega
      have hj1 : j.1 ≠ 1 := by omega
      have hj2' : j.1 - 2 < D - 1 := by omega
      simp only [hi0, hi1, hi2', hj0, hj1, hj2', ↓reduceIte, ↓reduceDIte] at heq
      have hsub := e2.injective (Subtype.ext heq)
      have hv : i.1 - 2 = j.1 - 2 := congrArg Fin.val hsub
      exact Fin.ext (by omega)
    · exfalso
      rw [heq] at hm_i
      exact (Finset.mem_sdiff.mp hm_j).2
        (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm_i))
    · exfalso; rw [heq, ej] at hm_i; exact (Finset.mem_sdiff.mp hm_i).2 (Finset.mem_insert_self v0 N0)
    · exfalso; rw [heq, ej] at hm_i; exact (Finset.mem_sdiff.mp hm_i).2 (Finset.mem_insert_of_mem hv1_N0)
    · exfalso
      rw [← heq] at hm_j
      exact (Finset.mem_sdiff.mp hm_i).2
        (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm_j))
    · dsimp [emb] at heq
      have hi0 : i.1 ≠ 0 := by omega
      have hi1 : i.1 ≠ 1 := by omega
      have hi2' : ¬ (i.1 - 2 < D - 1) := by omega
      have hj0 : j.1 ≠ 0 := by omega
      have hj1 : j.1 ≠ 1 := by omega
      have hj2' : ¬ (j.1 - 2 < D - 1) := by omega
      simp only [hi0, hi1, hi2', hj0, hj1, hj2', ↓reduceIte, ↓reduceDIte] at heq
      have hsub := hrVert_inj heq
      have hv : i.1 - 1 - D = j.1 - 1 - D := congrArg Fin.val hsub
      exact Fin.ext (by omega)
  let eEmb : Fin n ≃ Fin n := Equiv.ofBijective emb (Finite.injective_iff_bijective.mp hemb_inj)
  let adj' : Fin n → Fin n → Bool := fun i j => adj (eEmb i) (eEmb j)
  have hirr' : ∀ i, adj' i i = false := fun i => hirr (eEmb i)
  have hsym' : ∀ i j, adj' i j = adj' j i := fun i j => hsym (eEmb i) (eEmb j)
  let m0 : List Bool := (List.range rLen).map (fun a => decide (a < k))
  let rest : List (List Bool) := List.ofFn (fun i : Fin (D - 1) => rowVec (e2 i).1)
  let nbrs : List (List Bool) := m0 :: rest
  let allowed : List (ℕ × ℕ) := allowedPairs rLen nbrs
  let rAdjNat : ℕ → ℕ → Bool := fun a b =>
    if ha : a < rLen then
      if hb : b < rLen then adj (rVert ⟨a, ha⟩) (rVert ⟨b, hb⟩) else false
    else false
  let rBools' : List Bool := allowed.map (fun ab => rAdjNat ab.1 ab.2)
  have hm0_eq_rowVec : rowVec v1 = m0 := by
    apply List.ext_getElem
    · simp [rowVec, m0]
    · intro a ha1 ha2
      simp only [rowVec, m0, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have ha_lt : a < rLen := by simpa [m0] using ha2
      dsimp [rVert]
      by_cases hak : a < k
      · rw [dif_pos hak, decide_eq_true hak]
        have hm3 := (e3 ⟨a, hak⟩).2
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp hm3).2).2
      · rw [dif_neg hak, decide_eq_false hak]
        have hm4 := (e4 ⟨a - k, by omega⟩).2
        have hnot3 : (e4 ⟨a - k, by omega⟩).1 ∉ S3 := (Finset.mem_sdiff.mp hm4).2
        have hne0 : (e4 ⟨a - k, by omega⟩).1 ≠ v0 := by
          intro heq
          have hmR : (e4 ⟨a - k, by omega⟩).1 ∈ R := (Finset.mem_sdiff.mp hm4).1
          rw [heq] at hmR
          exact (Finset.mem_sdiff.mp hmR).2 (Finset.mem_insert_self v0 N0)
        by_contra htrue
        rw [Bool.not_eq_false] at htrue
        exact hnot3 (Finset.mem_erase.mpr ⟨hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩⟩)
  have hcfg_eq : ∀ i j : Fin n, cfgAdj D nbrs allowed rBools' i.1 j.1 = adj' i j := by
    suffices hlt : ∀ i j : Fin n, i < j → cfgAdj D nbrs allowed rBools' i.1 j.1 = adj' i j by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [cfgAdj, hirr']
      · rcases lt_or_gt_of_ne hij with h1 | h2
        · exact hlt i j h1
        · have hsym_cfg : cfgAdj D nbrs allowed rBools' i.1 j.1 =
              cfgAdj D nbrs allowed rBools' j.1 i.1 := by
            unfold cfgAdj
            have hne1 : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
            have hne2 : j.1 ≠ i.1 := hne1.symm
            have hnlt : ¬ (i.1 < j.1) := not_lt.mpr h2.le
            have hjlt : j.1 < i.1 := h2
            simp [hne1, hne2, hnlt, hjlt]
          rw [hsym_cfg, hlt j i h2, hsym']
    intro i j hij
    have hne : i.1 ≠ j.1 := ne_of_lt hij
    have hilt : i.1 < j.1 := hij
    unfold cfgAdj
    simp only [hne, ↓reduceIte, hilt]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0]
      have hei : eEmb i = v0 := by dsimp [eEmb, emb]; simp [hi0]
      dsimp [adj']
      rw [hei]
      by_cases hjD : j.1 ≤ D
      · have h1j : 1 ≤ j.1 := by omega
        rw [decide_eq_true ⟨h1j, hjD⟩]
        by_cases hj1 : j.1 = 1
        · have hej : eEmb j = v1 := by dsimp [eEmb, emb]; simp [hj1]
          rw [hej, hadj_01]
        · have hj2 : j.1 - 2 < D - 1 := by omega
          have hej : eEmb j = (e2 ⟨j.1 - 2, hj2⟩).1 := by
            dsimp [eEmb, emb]
            have hj0 : j.1 ≠ 0 := by omega
            simp [hj0, hj1, hj2]
          rw [hej]
          have hmN0 : (e2 ⟨j.1 - 2, hj2⟩).1 ∈ N0 := Finset.mem_of_mem_erase (e2 ⟨j.1 - 2, hj2⟩).2
          exact (Finset.mem_filter.mp hmN0).2.symm
      · rw [decide_eq_false (by omega)]
        have hjR : eEmb j ∈ R := by
          rcases hemb_cat j with ⟨hj0, _⟩ | ⟨hj1, _⟩ | ⟨_, hjD', _⟩ | ⟨_, hm⟩ <;> [omega; omega; omega; exact hm]
        have hnotN0 : eEmb j ∉ N0 := fun hm =>
          (Finset.mem_sdiff.mp hjR).2 (Finset.mem_insert_of_mem hm)
        symm
        by_contra htr
        rw [Bool.not_eq_false] at htr
        exact hnotN0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr⟩)
    · rw [if_neg hi0]
      by_cases hiD : i.1 ≤ D
      · rw [if_pos hiD]
        have hei_N0 : eEmb i ∈ N0 := by
          by_cases hi1 : i.1 = 1
          · have : eEmb i = v1 := by dsimp [eEmb, emb]; simp [hi1]
            rw [this]; exact hv1_N0
          · have hi2 : i.1 - 2 < D - 1 := by omega
            have : eEmb i = (e2 ⟨i.1 - 2, hi2⟩).1 := by dsimp [eEmb, emb]; simp [hi0, hi1, hi2]
            rw [this]; exact Finset.mem_of_mem_erase (e2 ⟨i.1 - 2, hi2⟩).2
        by_cases hjD : j.1 ≤ D
        · rw [if_pos hjD]
          have hej_N0 : eEmb j ∈ N0 := by
            by_cases hj1 : j.1 = 1
            · have : eEmb j = v1 := by dsimp [eEmb, emb]; simp [hj1]
              rw [this]; exact hv1_N0
            · have hj2 : j.1 - 2 < D - 1 := by omega
              have hj0 : j.1 ≠ 0 := by omega
              have : eEmb j = (e2 ⟨j.1 - 2, hj2⟩).1 := by dsimp [eEmb, emb]; simp [hj0, hj1, hj2]
              rw [this]; exact Finset.mem_of_mem_erase (e2 ⟨j.1 - 2, hj2⟩).2
          dsimp [adj']
          exact (htf v0 (eEmb i) (eEmb j) (Finset.mem_filter.mp hei_N0).2
            (Finset.mem_filter.mp hej_N0).2).symm
        · rw [if_neg hjD]
          have ha_lt : j.1 - (D + 1) < rLen := by have := j.2; dsimp [rLen]; omega
          have hej : eEmb j = rVert ⟨j.1 - (D + 1), ha_lt⟩ := by
            dsimp [eEmb, emb]
            have hj0 : j.1 ≠ 0 := by omega
            have hj1 : j.1 ≠ 1 := by omega
            have hj2 : ¬ (j.1 - 2 < D - 1) := by omega
            simp only [hj0, hj1, hj2, ↓reduceIte, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          dsimp [adj']
          rw [hej]
          by_cases hi1 : i.1 = 1
          · have hei : eEmb i = v1 := by dsimp [eEmb, emb]; simp [hi1]
            rw [hei, hi1]
            change getBit m0 (j.1 - (D + 1)) = adj v1 (rVert ⟨j.1 - (D + 1), ha_lt⟩)
            rw [← hm0_eq_rowVec]
            exact getBit_ofFn (fun a => adj v1 (rVert a)) (j.1 - (D + 1)) ha_lt
          · have hi2 : i.1 - 2 < D - 1 := by omega
            have hei : eEmb i = (e2 ⟨i.1 - 2, hi2⟩).1 := by dsimp [eEmb, emb]; simp [hi0, hi1, hi2]
            rw [hei]
            have hidx : i.1 - 1 = (i.1 - 2) + 1 := by omega
            rw [hidx]
            change getBit (rest.getD (i.1 - 2) []) (j.1 - (D + 1)) = _
            rw [getD_ofFn _ (i.1 - 2) hi2]
            exact getBit_ofFn _ (j.1 - (D + 1)) ha_lt
      · rw [if_neg hiD]
        have ha_lt : i.1 - (D + 1) < rLen := by have := i.2; dsimp [rLen]; omega
        have hb_lt : j.1 - (D + 1) < rLen := by have := j.2; dsimp [rLen]; omega
        have hab_lt : i.1 - (D + 1) < j.1 - (D + 1) := by omega
        have hei : eEmb i = rVert ⟨i.1 - (D + 1), ha_lt⟩ := by
          dsimp [eEmb, emb]
          have hi1 : i.1 ≠ 1 := by omega
          have hi2 : ¬ (i.1 - 2 < D - 1) := by omega
          simp only [hi0, hi1, hi2, ↓reduceIte, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        have hej : eEmb j = rVert ⟨j.1 - (D + 1), hb_lt⟩ := by
          dsimp [eEmb, emb]
          have hj0 : j.1 ≠ 0 := by omega
          have hj1 : j.1 ≠ 1 := by omega
          have hj2 : ¬ (j.1 - 2 < D - 1) := by omega
          simp only [hj0, hj1, hj2, ↓reduceIte, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp; omega
        dsimp [adj']
        rw [hei, hej]
        let a := i.1 - (D + 1)
        let b := j.1 - (D + 1)
        by_cases hall : (a, b) ∈ allowed
        · rw [hasREdge_map_of_mem _ allowed a b ((nodup_allPairsBelow rLen).filter _) hall]
          dsimp [rAdjNat]
          rw [dif_pos ha_lt, dif_pos hb_lt]
        · rw [hasREdge_eq_false_of_notMem allowed rBools' a b hall]
          symm
          by_contra hadj_ab
          rw [Bool.not_eq_false] at hadj_ab
          apply hall
          dsimp only [allowed, allowedPairs]
          rw [List.mem_filter, mem_allPairsBelow]
          refine ⟨⟨hab_lt, hb_lt⟩, ?_⟩
          rw [Bool.not_eq_true', List.any_eq_false]
          intro row hrow
          simp only [Bool.not_eq_true, Bool.and_eq_false_iff]
          rcases List.mem_cons.mp hrow with rfl | hrest
          · rw [← hm0_eq_rowVec, getBit_ofFn _ a ha_lt, getBit_ofFn _ b hb_lt]
            by_cases h1a : adj v1 (rVert ⟨a, ha_lt⟩) = true
            · right
              have hfb := htf (rVert ⟨a, ha_lt⟩) (rVert ⟨b, hb_lt⟩) v1 hadj_ab ((hsym _ _).trans h1a)
              rwa [hsym]
            · left; exact Bool.eq_false_iff.mpr h1a
          · obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hrest
            rw [getBit_ofFn _ a ha_lt, getBit_ofFn _ b hb_lt]
            let u := (e2 idx).1
            by_cases hua : adj u (rVert ⟨a, ha_lt⟩) = true
            · right
              have hfb := htf (rVert ⟨a, ha_lt⟩) (rVert ⟨b, hb_lt⟩) u hadj_ab ((hsym _ _).trans hua)
              rwa [hsym]
            · left; exact Bool.eq_false_iff.mpr hua
  let pool := (allBoolLists rLen).filter fun bl =>
    let c := bl.count true
    decide (2 ≤ c ∧ c ≤ D - 1)
  have hrest_mem : rest ∈ genSortedTuples pool (D - 1) := by
    refine mem_genSortedTuples (D - 1) pool rest (by simp [rest]) ?_ (isSortedCode_ofFn _ he2_mono)
    intro row hrow
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hrow
    let u := (e2 idx).1
    have hu_S2 : u ∈ S2 := (e2 idx).2
    have hu_N0 : u ∈ N0 := Finset.mem_of_mem_erase hu_S2
    have hadj_0u : adj v0 u = true := (Finset.mem_filter.mp hu_N0).2
    rw [List.mem_filter, decide_eq_true_eq]
    refine ⟨mem_allBoolLists rLen (rowVec u) (by simp [rowVec]), ?_⟩
    rw [count_true_ofFn]
    let Nu := Finset.univ.filter (fun w => adj u w = true)
    have hv0_Nu : v0 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, (hsym u v0).trans hadj_0u⟩
    have hNu_erase_sub : Nu.erase v0 ⊆ R := by
      intro w hw
      obtain ⟨hw0, hwf⟩ := Finset.mem_erase.mp hw
      have huw : adj u w = true := (Finset.mem_filter.mp hwf).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩
      simp only [Finset.mem_insert, not_or]
      refine ⟨hw0, fun hwN0 => ?_⟩
      have h0w := (Finset.mem_filter.mp hwN0).2
      have hf := htf v0 u w hadj_0u h0w
      rw [huw] at hf; cases hf
    have hbij_R : (Finset.univ.filter (fun a : Fin rLen => adj u (rVert a) = true)).card =
        (Nu.erase v0).card := by
      refine Finset.card_bij (fun a _ => rVert a) ?_ ?_ ?_
      · intro a ha
        have hadj_ua := (Finset.mem_filter.mp ha).2
        have hne0 : rVert a ≠ v0 := by
          intro heq
          have hmR := hrVert_R a
          rw [heq] at hmR
          exact (Finset.mem_sdiff.mp hmR).2 (Finset.mem_insert_self v0 N0)
        exact Finset.mem_erase.mpr ⟨hne0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_ua⟩⟩
      · intro a1 _ a2 _ heq; exact hrVert_inj heq
      · intro w hw
        have hwR : w ∈ R := hNu_erase_sub hw
        have hsurj : ∃ a : Fin rLen, rVert a = w := by
          let rMap : Fin rLen → R := fun a => ⟨rVert a, hrVert_R a⟩
          have hrMap_inj : Function.Injective rMap := fun a1 a2 h => hrVert_inj (congrArg Subtype.val h)
          have hrMap_bij : Function.Bijective rMap :=
            (Fintype.bijective_iff_injective_and_card rMap).mpr
              ⟨hrMap_inj, by rw [Fintype.card_fin, Fintype.card_coe, hR_card]⟩
          obtain ⟨a, ha⟩ := hrMap_bij.2 ⟨w, hwR⟩
          exact ⟨a, congrArg Subtype.val ha⟩
        obtain ⟨a, rfl⟩ := hsurj
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2⟩, rfl⟩
    rw [hbij_R, Finset.card_erase_of_mem hv0_Nu]
    have hlo : 3 ≤ Nu.card := hmin3 u
    have hhi : Nu.card ≤ D := hv0_max u (Finset.mem_univ u)
    omega
  have hdeg_eq : ∀ i : Fin n,
      ((List.range n).filter (fun w => cfgAdj D nbrs allowed rBools' i.1 w)).length =
      deg (eEmb i) := by
    intro i
    rw [list_filter_range_length]
    have hrew : Finset.univ.filter (fun j : Fin n => cfgAdj D nbrs allowed rBools' i.1 j.1 = true) =
        Finset.univ.filter (fun j : Fin n => adj' i j = true) := by
      ext j; simp [hcfg_eq i j]
    rw [hrew]
    refine Finset.card_bij (fun j _ => eEmb j) ?_ ?_ ?_
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j1 _ j2 _ heq; exact eEmb.injective heq
    · intro w hw
      exact ⟨eEmb.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [adj']; rw [eEmb.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩,
        eEmb.apply_symm_apply w⟩
  have hvalid : isValidCfg n D nbrs allowed rBools' = true := by
    unfold isValidCfg
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · intro v hv
      have hv_lt : v < n := List.mem_range.mp hv
      rw [decide_eq_true_eq]
      have hd := hdeg_eq ⟨v, hv_lt⟩
      dsimp at hd
      rw [hd]
      exact ⟨hmin3 (eEmb ⟨v, hv_lt⟩), hv0_max (eEmb ⟨v, hv_lt⟩) (Finset.mem_univ _)⟩
    · intro ab hab
      obtain ⟨hab_lt, hb_lt⟩ := (mem_allPairsBelow rLen ab.1 ab.2).mp hab
      let ui : Fin n := ⟨1 + D + ab.1, by dsimp [rLen] at hab_lt hb_lt; omega⟩
      let vi : Fin n := ⟨1 + D + ab.2, by dsimp [rLen] at hb_lt; omega⟩
      change (if cfgAdj D nbrs allowed rBools' ui.1 vi.1 then _ else true) = true
      rw [hcfg_eq ui vi]
      by_cases hadj_uv : adj' ui vi = true
      · rw [if_pos hadj_uv, Bool.not_eq_true', List.any_eq_false]
        intro c hc
        have hc_lt : c < rLen := List.mem_range.mp hc
        let wi : Fin n := ⟨1 + D + c, by dsimp [rLen] at hc_lt; omega⟩
        change ¬ (cfgAdj D nbrs allowed rBools' ui.1 wi.1 && cfgAdj D nbrs allowed rBools' vi.1 wi.1) = true
        rw [hcfg_eq ui wi, hcfg_eq vi wi, Bool.and_eq_true, not_and]
        intro huw
        dsimp only [adj']
        rw [htf (eEmb ui) (eEmb vi) (eEmb wi) hadj_uv huw]
        decide
      · rw [if_neg hadj_uv]
  -- Extract witness from `checkAllConfigs_true`!
  have hall_ok := checkAllConfigs_true n D k hn6 hn9 hD3 hDn hodd hk2 hkD hkr
  unfold checkAllConfigs at hall_ok
  rw [List.all_eq_true] at hall_ok
  have hrest_ok := hall_ok rest hrest_mem
  dsimp only at hrest_ok
  rw [List.all_eq_true] at hrest_ok
  have hrBools_mem : rBools' ∈ allBoolLists allowed.length :=
    mem_allBoolLists allowed.length rBools' (by simp [rBools'])
  have hwit := hrest_ok rBools' hrBools_mem
  rw [if_pos hvalid] at hwit
  unfold checkWitness at hwit
  let code := bCode (rest.flatten ++ rBools')
  let e1 := (lookupWitness n D k code).1
  let e2w := (lookupWitness n D k code).2
  dsimp only at hwit
  simp only [Bool.and_eq_true, List.all_eq_true] at hwit
  obtain ⟨⟨⟨⟨hsub1, hsub2⟩, hcov⟩, heven1⟩, heven2⟩ := hwit
  -- Pull `pairMemSym e1` and `pairMemSym e2w` back along `eEmb.symm`!
  let in1' : Fin n → Fin n → Bool := fun i j => pairMemSym e1 i.1 j.1
  let in2' : Fin n → Fin n → Bool := fun i j => pairMemSym e2w i.1 j.1
  have hin1'_sub : ∀ i j : Fin n, in1' i j = true → adj' i j = true := by
    intro i j hin
    dsimp [in1', pairMemSym] at hin
    by_cases hij : i.1 < j.1
    · rw [if_pos hij, decide_eq_true_eq] at hin
      exact (hcfg_eq i j).symm.trans (hsub1 (i.1, j.1) hin).2
    · by_cases hji : j.1 < i.1
      · rw [if_neg hij, if_pos hji, decide_eq_true_eq] at hin
        exact (hsym' i j).trans ((hcfg_eq j i).symm.trans (hsub1 (j.1, i.1) hin).2)
      · rw [if_neg hij, if_neg hji] at hin; cases hin
  have hin2'_sub : ∀ i j : Fin n, in2' i j = true → adj' i j = true := by
    intro i j hin
    dsimp [in2', pairMemSym] at hin
    by_cases hij : i.1 < j.1
    · rw [if_pos hij, decide_eq_true_eq] at hin
      exact (hcfg_eq i j).symm.trans (hsub2 (i.1, j.1) hin).2
    · by_cases hji : j.1 < i.1
      · rw [if_neg hij, if_pos hji, decide_eq_true_eq] at hin
        exact (hsym' i j).trans ((hcfg_eq j i).symm.trans (hsub2 (j.1, i.1) hin).2)
      · rw [if_neg hij, if_neg hji] at hin; cases hin
  have hcov' : ∀ i j : Fin n, adj' i j = true → in1' i j = true ∨ in2' i j = true := by
    intro i j hadj_ij
    have hne : i ≠ j := fun heq => by subst heq; rw [hirr' i] at hadj_ij; cases hadj_ij
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hc := hcov (i.1, j.1) ((mem_allPairsBelow n i.1 j.1).mpr ⟨hij, j.2⟩)
      rw [hcfg_eq i j, if_pos hadj_ij, decide_eq_true_eq] at hc
      have hilt : i.1 < j.1 := hij
      dsimp [in1', in2', pairMemSym]
      rw [if_pos hilt, if_pos hilt]
      rcases hc with h1 | h2
      · exact Or.inl (decide_eq_true h1)
      · exact Or.inr (decide_eq_true h2)
    · rw [hsym'] at hadj_ij
      have hc := hcov (j.1, i.1) ((mem_allPairsBelow n j.1 i.1).mpr ⟨hji, i.2⟩)
      rw [hcfg_eq j i, if_pos hadj_ij, decide_eq_true_eq] at hc
      have hjlt : j.1 < i.1 := hji
      have hnlt : ¬ (i.1 < j.1) := not_lt.mpr hjlt.le
      dsimp [in1', in2', pairMemSym]
      rw [if_neg hnlt, if_pos hjlt, if_neg hnlt, if_pos hjlt]
      rcases hc with h1 | h2
      · exact Or.inl (decide_eq_true h1)
      · exact Or.inr (decide_eq_true h2)
  let in1 : Fin n → Fin n → Bool := fun x y => in1' (eEmb.symm x) (eEmb.symm y)
  let in2 : Fin n → Fin n → Bool := fun x y => in2' (eEmb.symm x) (eEmb.symm y)
  refine ⟨in1, in2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [in1, in2, in1', in2', pairMemSym]; simp
  · intro x y
    dsimp [in1, in2, in1', in2', pairMemSym]
    set a := (eEmb.symm x).1
    set b := (eEmb.symm y).1
    by_cases hab : a < b
    · have hba : ¬ (b < a) := not_lt.mpr hab.le
      simp [hab, hba]
    · by_cases hba : b < a
      · simp [hab, hba]
      · simp [hab, hba]
  · intro x y h1
    have h := hin1'_sub (eEmb.symm x) (eEmb.symm y) h1
    dsimp [adj'] at h
    rwa [eEmb.apply_symm_apply, eEmb.apply_symm_apply] at h
  · intro x y h2
    have h := hin2'_sub (eEmb.symm x) (eEmb.symm y) h2
    dsimp [adj'] at h
    rwa [eEmb.apply_symm_apply, eEmb.apply_symm_apply] at h
  · intro x y hadj_xy
    refine hcov' (eEmb.symm x) (eEmb.symm y) ?_
    dsimp [adj']
    rwa [eEmb.apply_symm_apply, eEmb.apply_symm_apply]
  · intro x
    let i := eEmb.symm x
    have hev := heven1 i.1 (List.mem_range.mpr i.2)
    rw [decide_eq_true_eq, list_filter_range_length] at hev
    have hbij : (Finset.univ.filter (fun y : Fin n => in1 x y = true)).card =
        (Finset.univ.filter (fun j : Fin n => pairMemSym e1 i.1 j.1 = true)).card := by
      refine Finset.card_bij (fun y _ => eEmb.symm y) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · intro y1 _ y2 _ heq; exact eEmb.symm.injective heq
      · intro j hj
        refine ⟨eEmb j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eEmb.symm_apply_apply j⟩
        dsimp [in1, in1', i]
        rw [eEmb.symm_apply_apply]
        exact (Finset.mem_filter.mp hj).2
    rwa [hbij]
  · intro x
    let i := eEmb.symm x
    have hev := heven2 i.1 (List.mem_range.mpr i.2)
    rw [decide_eq_true_eq, list_filter_range_length] at hev
    have hbij : (Finset.univ.filter (fun y : Fin n => in2 x y = true)).card =
        (Finset.univ.filter (fun j : Fin n => pairMemSym e2w i.1 j.1 = true)).card := by
      refine Finset.card_bij (fun y _ => eEmb.symm y) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      · intro y1 _ y2 _ heq; exact eEmb.symm.injective heq
      · intro j hj
        refine ⟨eEmb j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eEmb.symm_apply_apply j⟩
        dsimp [in2, in2', i]
        rw [eEmb.symm_apply_apply]
        exact (Finset.mem_filter.mp hj).2
    rwa [hbij]

/-! ### Part 5: Master Induction `k4Flow_of_le_nine` and `OMA.solution` -/

def samePair {n m : ℕ} (t h : Fin m → Fin n) (e1 e2 : Fin m) : Prop :=
  (t e1 = t e2 ∧ h e1 = h e2) ∨ (t e1 = h e2 ∧ h e1 = t e2)

def connectsPair {n m : ℕ} (t h : Fin m → Fin n) (u w : Fin n) (e : Fin m) : Prop :=
  (t e = u ∧ h e = w) ∨ (t e = w ∧ h e = u)

private lemma k4Flow_of_le_nine :
    ∀ (n : ℕ), n ≤ 9 → ∀ (m : ℕ) (t h : Fin m → Fin n),
      Bridgeless t h → ∃ φ : Fin m → K4, IsK4Flow t h φ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn9 m t h hbr
    -- Case 0: `n ≤ 1`
    by_cases hn1 : n ≤ 1
    · refine ⟨fun _ => (1, 0), ?_, ?_⟩
      · intro _ _; simp
      · intro v
        have hsub : Subsingleton (Fin n) :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_fin]; exact hn1)
        have hemp : Finset.univ.filter (incEdge t h v) = ∅ := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hinc
          exact hinc.1 (Subsingleton.elim (t e) (h e))
        rw [hemp, Finset.sum_empty]
    -- Now `n ≥ 2` (`n = k + 2`)
    obtain ⟨k0, rfl⟩ : ∃ k0, n = k0 + 2 := ⟨n - 2, by omega⟩
    -- Case 1: Parallel non-loop edges
    by_cases hpar : ∃ e1 e2 : Fin m, e1 ≠ e2 ∧ t e1 ≠ h e1 ∧ samePair t h e1 e2
    · obtain ⟨e1, e2, he12, hne1, hsame⟩ := hpar
      let u : Fin (k0 + 2) := min (t e1) (h e1)
      let w : Fin (k0 + 2) := max (t e1) (h e1)
      have huw : u < w := by
        dsimp [u, w]
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
        · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
      let π := contract2 u w huw
      obtain ⟨φ', hφ'⟩ := ih (k0 + 1) (by omega) (by omega) m (π ∘ t) (π ∘ h) (bridgeless_comp π hbr)
      let P : Finset (Fin m) := Finset.univ.filter (connectsPair t h u w)
      have he1_P : e1 ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [connectsPair, u, w]
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact Or.inl ⟨rfl, rfl⟩
        · rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact Or.inr ⟨rfl, rfl⟩
      have he2_P : e2 ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨_, hc1⟩ := Finset.mem_filter.mp he1_P
        rcases hsame with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> rcases hc1 with ⟨hu, hw⟩ | ⟨hw, hu⟩
        · exact Or.inl ⟨ht.symm.trans hu, hh.symm.trans hw⟩
        · exact Or.inr ⟨ht.symm.trans hw, hh.symm.trans hu⟩
        · exact Or.inr ⟨hh.symm.trans hw, ht.symm.trans hu⟩
        · exact Or.inl ⟨hh.symm.trans hu, ht.symm.trans hw⟩
      have hP_ge2 : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨e1, he1_P, e2, he2_P, he12⟩
      -- Characterize `π (t e) = π (h e)` for `t e ≠ h e`: iff `e ∈ P`!
      have hcollapse_iff : ∀ e : Fin m, t e ≠ h e → (π (t e) = π (h e) ↔ e ∈ P) := by
        intro e hne
        dsimp [π, P, connectsPair]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, contract2_eq_iff u w huw (t e) (h e)]
        constructor
        · rintro (heq | h1 | h2)
          · exact absurd heq hne
          · exact Or.inl h1
          · exact Or.inr h2
        · rintro (h1 | h2)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      let su : K4 := ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u e), φ' e
      let sw : K4 := ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h w e), φ' e
      have hfib_uw := fiber_boundary_sum t h π φ' hφ' (π u)
      have hfib_set : Finset.univ.filter (fun v => π v = π u) = {u, w} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, π, contract2_eq_iff u w huw v u]
        have := huw.ne
        tauto
      rw [hfib_set, Finset.sum_pair huw.ne] at hfib_uw
      have hsu_eq_sw : su = sw := k4_eq_of_add_eq_zero hfib_uw
      obtain ⟨gP, hgP_nz, hgP_sum⟩ := k4_many_fill P.card hP_ge2 su
      let eP : P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
      let φ : Fin m → K4 := fun e => if he : e ∈ P then gP (eP ⟨e, he⟩) else φ' e
      refine ⟨φ, ?_, ?_⟩
      · intro e hne
        dsimp [φ]
        by_cases he : e ∈ P
        · rw [dif_pos he]; exact hgP_nz _
        · rw [dif_neg he]
          exact hφ'.1 e (fun heq => he ((hcollapse_iff e hne).mp heq))
      · intro v
        have hP_sum_eq : (∑ e ∈ P, φ e) = su := by
          calc
            (∑ e ∈ P, φ e) = ∑ e : P, φ e.1 := (Finset.sum_coe_sort P φ).symm
            _ = ∑ e : P, gP (eP e) := by
                  refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
                  dsimp [φ]; rw [dif_pos he]
            _ = ∑ i : Fin P.card, gP i := Fintype.sum_equiv eP _ gP (fun _ => rfl)
            _ = su := hgP_sum
        by_cases hvu : v = u ∨ v = w
        · -- Split `incEdge t h v` into `P` and `π (t e) ≠ π (h e) ∧ incEdge t h v`
          have hpart : Finset.univ.filter (incEdge t h v) =
              P ∪ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e) := by
            ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hinc
              by_cases heP : e ∈ P
              · exact Or.inl heP
              · exact Or.inr ⟨fun heq => heP ((hcollapse_iff e hinc.1).mp heq), hinc⟩
            · rintro (heP | ⟨_, hinc⟩)
              · obtain ⟨_, hc⟩ := Finset.mem_filter.mp heP
                have hne_e : t e ≠ h e := by
                  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact huw.ne; exact huw.ne']
                refine ⟨hne_e, ?_⟩
                rcases hvu with rfl | rfl <;> rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
              · exact hinc
          have hdisj : Disjoint P (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e)) := by
            refine Finset.disjoint_left.mpr fun e heP h2 => ?_
            obtain ⟨hneπ, hne_e, _⟩ := (Finset.mem_filter.mp h2).2
            exact hneπ ((hcollapse_iff e hne_e).mpr heP)
          rw [hpart, Finset.sum_union hdisj, hP_sum_eq]
          have hrest_eq : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ e) =
              ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ' e := by
            refine Finset.sum_congr rfl fun e he => ?_
            have he_notP : e ∉ P := Finset.disjoint_right.mp hdisj he
            dsimp [φ]; rw [dif_neg he_notP]
          rw [hrest_eq]
          rcases hvu with rfl | rfl
          · exact k4_add_self su
          · change su + sw = 0
            rw [← hsu_eq_sw, k4_add_self]
        · push Not at hvu
          obtain ⟨hvu1, hvw1⟩ := hvu
          -- No edge in `P` is incident to `v`, and `{x | π x = π v} = {v}`!
          have hsame_set : Finset.univ.filter (incEdge t h v) =
              Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e) := by
            ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hinc
              refine ⟨?_, hinc⟩
              intro heq
              have heP := (hcollapse_iff e hinc.1).mp heq
              rcases (Finset.mem_filter.mp heP).2 with ⟨htu, hhw⟩ | ⟨htw, hhu⟩ <;>
              rcases hinc.2 with rfl | rfl
              · exact hvu1 htu
              · exact hvw1 hhw
              · exact hvw1 htw
              · exact hvu1 hhu
            · exact And.right
          rw [hsame_set]
          have hrew : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ e) =
              ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ' e := by
            refine Finset.sum_congr rfl fun e he => ?_
            obtain ⟨hneπ, hinc⟩ := (Finset.mem_filter.mp he).2
            have he_notP : e ∉ P := fun hm => hneπ ((hcollapse_iff e hinc.1).mpr hm)
            dsimp [φ]; rw [dif_neg he_notP]
          rw [hrew]
          have hfib_v := fiber_boundary_sum t h π φ' hφ' (π v)
          have hsing : Finset.univ.filter (fun x => π x = π v) = {v} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              π, contract2_eq_iff u w huw x v]
            constructor
            · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩)
              · rfl
              · exact absurd rfl hvw1
              · exact absurd rfl hvu1
            · rintro rfl; exact Or.inl rfl
          rwa [hsing, Finset.sum_singleton] at hfib_v
    -- Now NO parallel non-loop edges exist (`¬ hpar`)!
    push Not at hpar
    -- Case 2: Some vertex `v` has non-loop degree `< 3`
    by_cases hdeg_lt3 : ∃ v : Fin (k0 + 2), (Finset.univ.filter (incEdge t h v)).card < 3
    · obtain ⟨v, hv_lt3⟩ := hdeg_lt3
      let Ev := Finset.univ.filter (incEdge t h v)
      have hcard_cases : Ev.card = 0 ∨ Ev.card = 1 ∨ Ev.card = 2 := by dsimp [Ev]; omega
      rcases hcard_cases with hc0 | hc1 | hc2
      · -- Subcase 2a: `Ev.card = 0` (isolated vertex `v`, contract with another vertex)
        have hEv_empty : Ev = ∅ := Finset.card_eq_zero.mp hc0
        let other : Fin (k0 + 2) := if v = 0 then ⟨1, by omega⟩ else 0
        have hne_vo : v ≠ other := by
          dsimp [other]
          by_cases hv0 : v = 0
          · rw [if_pos hv0, hv0]; intro h1; have := congrArg Fin.val h1; simp at this
          · rw [if_neg hv0]; exact hv0
        let u := min v other
        let w := max v other
        have huw : u < w := by
          dsimp [u, w]
          rcases lt_or_gt_of_ne hne_vo with hlt | hgt
          · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
          · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
        let π := contract2 u w huw
        obtain ⟨φ', hφ'⟩ := ih (k0 + 1) (by omega) (by omega) m (π ∘ t) (π ∘ h) (bridgeless_comp π hbr)
        have hno_collapse : ∀ e : Fin m, t e ≠ h e → π (t e) ≠ π (h e) := by
          intro e hne heq
          rw [contract2_eq_iff u w huw] at heq
          have hv_inc : incEdge t h v e := by
            refine ⟨hne, ?_⟩
            dsimp [u, w] at heq
            rcases lt_or_gt_of_ne hne_vo with hlt | hgt
            · rw [min_eq_left hlt.le, max_eq_right hlt.le] at heq
              rcases heq with h0 | ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd h0 hne
              · exact Or.inl rfl
              · exact Or.inr rfl
            · rw [min_eq_right hgt.le, max_eq_left hgt.le] at heq
              rcases heq with h0 | ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact absurd h0 hne
              · exact Or.inr rfl
              · exact Or.inl rfl
          have hm : e ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_inc⟩
          rw [hEv_empty] at hm
          exact Finset.notMem_empty e hm
        refine ⟨φ', fun e hne => hφ'.1 e (hno_collapse e hne), ?_⟩
        have hfilt_eq : ∀ y, Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h y e) =
            Finset.univ.filter (incEdge t h y) := by
          intro y; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun hi => ⟨hno_collapse e hi.1, hi⟩⟩
        intro z
        by_cases hzv : z = v
        · subst hzv
          change (∑ e ∈ Ev, φ' e) = 0
          rw [hEv_empty, Finset.sum_empty]
        · by_cases hzo : z = other
          · subst hzo
            have hfib := fiber_boundary_sum t h π φ' hφ' (π u)
            have hfib_set : Finset.univ.filter (fun x => π x = π u) = {v, other} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, π, contract2_eq_iff u w huw x u]
              dsimp [u, w]
              rcases lt_or_gt_of_ne hne_vo with hlt | hgt
              · simp [min_eq_left hlt.le, max_eq_right hlt.le]
                tauto
              · simp [min_eq_right hgt.le, max_eq_left hgt.le]
                tauto
            rw [hfib_set, Finset.sum_pair hne_vo] at hfib
            have hv_zero : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ' e) = 0 := by
              rw [hfilt_eq]
              change (∑ e ∈ Ev, φ' e) = 0
              rw [hEv_empty, Finset.sum_empty]
            rw [hv_zero, zero_add, hfilt_eq] at hfib
            exact hfib
          · have hfib := fiber_boundary_sum t h π φ' hφ' (π z)
            have hsing : Finset.univ.filter (fun x => π x = π z) = {z} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                π, contract2_eq_iff u w huw x z]
              dsimp [u, w]
              rcases lt_or_gt_of_ne hne_vo with hlt | hgt
              · simp only [min_eq_left hlt.le, max_eq_right hlt.le]
                constructor
                · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> [rfl; exact absurd rfl hzo; exact absurd rfl hzv]
                · rintro rfl; exact Or.inl rfl
              · simp only [min_eq_right hgt.le, max_eq_left hgt.le]
                constructor
                · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> [rfl; exact absurd rfl hzv; exact absurd rfl hzo]
                · rintro rfl; exact Or.inl rfl
            rwa [hsing, Finset.sum_singleton, hfilt_eq] at hfib
      · -- Subcase 2b: `Ev.card = 1` is impossible because the unique edge is a bridge!
        exfalso
        obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hc1
        have he0_mem : e0 ∈ Ev := he0_eq ▸ Finset.mem_singleton_self e0
        obtain ⟨hne0, hdir0⟩ := (Finset.mem_filter.mp he0_mem).2
        have hstay : ∀ x y : Fin (k0 + 2),
            Relation.ReflTransGen (AdjWithout t h e0) x y → (x = v ↔ y = v) := by
          intro x y hr
          induction hr with
          | refl => rfl
          | @tail b c _ hstep ih_w =>
            rw [ih_w]
            obtain ⟨e', he'_ne, hbc⟩ := hstep
            by_cases hbv : b = v <;> by_cases hcv : c = v
            · simp [hbv, hcv]
            · subst hbv
              exfalso
              have hne_e' : t e' ≠ h e' := by
                rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact fun h0 => hcv h0.symm; exact hcv]
              have hm' : e' ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_e', by
                rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩
              rw [he0_eq, Finset.mem_singleton] at hm'
              exact he'_ne hm'
            · subst hcv
              exfalso
              have hne_e' : t e' ≠ h e' := by
                rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact hbv; exact fun h0 => hbv h0.symm]
              have hm' : e' ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_e', by
                rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]⟩
              rw [he0_eq, Finset.mem_singleton] at hm'
              exact he'_ne hm'
            · simp [hbv, hcv]
        have hreach := hstay (t e0) (h e0) (hbr e0)
        rcases hdir0 with htv | hhv
        · exact hne0 (htv.trans (hreach.mp htv).symm)
        · exact hne0 ((hreach.mpr hhv).trans hhv.symm)
      · -- Subcase 2c: `Ev.card = 2`, contract `v` into one neighbor `u1`
        obtain ⟨e1, e2, he12, hEv_eq⟩ := Finset.card_eq_two.mp hc2
        have he1_Ev : e1 ∈ Ev := hEv_eq ▸ Finset.mem_insert_self e1 {e2}
        have he2_Ev : e2 ∈ Ev := hEv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)
        obtain ⟨hne1, hdir1⟩ := (Finset.mem_filter.mp he1_Ev).2
        obtain ⟨hne2, hdir2⟩ := (Finset.mem_filter.mp he2_Ev).2
        let u1 : Fin (k0 + 2) := if t e1 = v then h e1 else t e1
        let u2 : Fin (k0 + 2) := if t e2 = v then h e2 else t e2
        have he1_conn : connectsPair t h v u1 e1 := by
          dsimp [connectsPair, u1]
          rcases hdir1 with h1 | h1
          · rw [if_pos h1]; exact Or.inl ⟨h1, rfl⟩
          · rw [if_neg (fun ht => hne1 (ht.trans h1.symm))]; exact Or.inr ⟨rfl, h1⟩
        have he2_conn : connectsPair t h v u2 e2 := by
          dsimp [connectsPair, u2]
          rcases hdir2 with h2 | h2
          · rw [if_pos h2]; exact Or.inl ⟨h2, rfl⟩
          · rw [if_neg (fun ht => hne2 (ht.trans h2.symm))]; exact Or.inr ⟨rfl, h2⟩
        have hvu1 : v ≠ u1 := by
          rcases he1_conn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;> [exact hne1; exact hne1.symm]
        have hvu2 : v ≠ u2 := by
          rcases he2_conn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [← h1, ← h2] <;> [exact hne2; exact hne2.symm]
        have hu12 : u1 ≠ u2 := by
          intro heq
          rw [← heq] at he2_conn
          apply hpar e1 e2 he12 hne1
          rcases he1_conn with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
          rcases he2_conn with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact Or.inl ⟨h1a.trans h2a.symm, h1b.trans h2b.symm⟩
          · exact Or.inr ⟨h1a.trans h2b.symm, h1b.trans h2a.symm⟩
          · exact Or.inr ⟨h1a.trans h2b.symm, h1b.trans h2a.symm⟩
          · exact Or.inl ⟨h1a.trans h2a.symm, h1b.trans h2b.symm⟩
        let a := min v u1
        let b := max v u1
        have hab : a < b := by
          dsimp [a, b]
          rcases lt_or_gt_of_ne hvu1 with hlt | hgt
          · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
          · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
        let π := contract2 a b hab
        obtain ⟨φ', hφ'⟩ := ih (k0 + 1) (by omega) (by omega) m (π ∘ t) (π ∘ h) (bridgeless_comp π hbr)
        -- Only `e1` collapses among non-loop edges!
        have hcollapse_eq_e1 : ∀ e : Fin m, t e ≠ h e → (π (t e) = π (h e) ↔ e = e1) := by
          intro e hne
          dsimp [π]
          rw [contract2_eq_iff a b hab (t e) (h e)]
          constructor
          · intro hcol
            have hconn_vu1 : connectsPair t h v u1 e := by
              dsimp [a, b, connectsPair] at hcol ⊢
              rcases lt_or_gt_of_ne hvu1 with hlt | hgt
              · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hcol
                rcases hcol with h0 | h1 | h2 <;> [exact absurd h0 hne; exact Or.inl h1; exact Or.inr h2]
              · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hcol
                rcases hcol with h0 | h1 | h2 <;> [exact absurd h0 hne; exact Or.inr h1; exact Or.inl h2]
            by_contra hne_e1
            apply hpar e e1 hne_e1 hne
            rcases hconn_vu1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
            rcases he1_conn with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · exact Or.inl ⟨h1a.trans h2a.symm, h1b.trans h2b.symm⟩
            · exact Or.inr ⟨h1a.trans h2b.symm, h1b.trans h2a.symm⟩
            · exact Or.inr ⟨h1a.trans h2b.symm, h1b.trans h2a.symm⟩
            · exact Or.inl ⟨h1a.trans h2a.symm, h1b.trans h2b.symm⟩
          · rintro rfl
            dsimp [a, b]
            rcases lt_or_gt_of_ne hvu1 with hlt | hgt
            · rw [min_eq_left hlt.le, max_eq_right hlt.le]
              rcases he1_conn with h1 | h2 <;> [exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2)]
            · rw [min_eq_right hgt.le, max_eq_left hgt.le]
              rcases he1_conn with h1 | h2 <;> [exact Or.inr (Or.inr h1); exact Or.inr (Or.inl h2)]
        have he2_not_col : π (t e2) ≠ π (h e2) :=
          fun heq => he12.symm ((hcollapse_eq_e1 e2 hne2).mp heq)
        let φ : Fin m → K4 := fun e => if e = e1 then φ' e2 else φ' e
        refine ⟨φ, ?_, ?_⟩
        · intro e hne
          dsimp [φ]
          by_cases he : e = e1
          · rw [if_pos he]; exact hφ'.1 e2 he2_not_col
          · rw [if_neg he]; exact hφ'.1 e (fun heq => he ((hcollapse_eq_e1 e hne).mp heq))
        · intro z
          by_cases hzv : z = v
          · subst hzv
            change (∑ e ∈ Ev, φ e) = 0
            rw [hEv_eq, Finset.sum_pair he12]
            dsimp [φ]
            rw [if_pos rfl, if_neg he12.symm, k4_add_self]
          · by_cases hzu1 : z = u1
            · subst hzu1
              have hfib := fiber_boundary_sum t h π φ' hφ' (π a)
              have hfib_set : Finset.univ.filter (fun x => π x = π a) = {v, u1} := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, π, contract2_eq_iff a b hab x a]
                dsimp [a, b]
                rcases lt_or_gt_of_ne hvu1 with hlt | hgt
                · simp [min_eq_left hlt.le, max_eq_right hlt.le]; tauto
                · simp [min_eq_right hgt.le, max_eq_left hgt.le]; tauto
              rw [hfib_set, Finset.sum_pair hvu1] at hfib
              -- At `v`, the only surviving edge is `e2`!
              have hv_surv : Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e) = {e2} := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · rintro ⟨hneπ, hinc⟩
                  have hm : e ∈ Ev := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩
                  rw [hEv_eq, Finset.mem_insert, Finset.mem_singleton] at hm
                  rcases hm with heq | heq
                  · rw [heq] at hneπ
                    exact absurd ((hcollapse_eq_e1 e1 hne1).mpr rfl) hneπ
                  · exact heq
                · rintro rfl
                  exact ⟨he2_not_col, (Finset.mem_filter.mp he2_Ev).2⟩
              rw [hv_surv, Finset.sum_singleton] at hfib
              -- At `u1`, `incEdge t h u1` = `insert e1 (surviving at u1)`!
              have he1_inc_u1 : incEdge t h u1 e1 := by
                refine ⟨hne1, ?_⟩
                rcases he1_conn with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Or.inr h2
                · exact Or.inl h1
              have hu1_part : Finset.univ.filter (incEdge t h u1) =
                  insert e1 (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u1 e)) := by
                ext e
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hinc
                  by_cases he : e = e1
                  · exact Or.inl he
                  · exact Or.inr ⟨fun heq => he ((hcollapse_eq_e1 e hinc.1).mp heq), hinc⟩
                · rintro (rfl | ⟨_, hinc⟩) <;> [exact he1_inc_u1; exact hinc]
              have he1_not_surv : e1 ∉ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u1 e) := by
                intro hm
                exact (Finset.mem_filter.mp hm).2.1 ((hcollapse_eq_e1 e1 hne1).mpr rfl)
              rw [hu1_part, Finset.sum_insert he1_not_surv]
              have hphi_e1 : φ e1 = φ' e2 := by simp [φ]
              have hrest_eq : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u1 e), φ e) =
                  ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u1 e), φ' e := by
                refine Finset.sum_congr rfl fun e he => ?_
                have hne_e1 : e ≠ e1 := fun h => he1_not_surv (h ▸ he)
                dsimp [φ]; rw [if_neg hne_e1]
              rw [hphi_e1, hrest_eq, hfib]
            · -- z not in v, u1
              have hsame_z : Finset.univ.filter (incEdge t h z) =
                  Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h z e) := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hinc
                  refine ⟨?_, hinc⟩
                  intro heq
                  have he : e = e1 := (hcollapse_eq_e1 e hinc.1).mp heq
                  subst he
                  rcases he1_conn with ⟨htv, hhu1⟩ | ⟨htu1, hhv⟩ <;> rcases hinc.2 with hz1 | hz1
                  · exact hzv (hz1.symm.trans htv)
                  · exact hzu1 (hz1.symm.trans hhu1)
                  · exact hzu1 (hz1.symm.trans htu1)
                  · exact hzv (hz1.symm.trans hhv)
                · exact And.right
              rw [hsame_z]
              have hrew : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h z e), φ e) =
                  ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h z e), φ' e := by
                refine Finset.sum_congr rfl fun e he => ?_
                obtain ⟨hneπ, hinc⟩ := (Finset.mem_filter.mp he).2
                have hne_e1 : e ≠ e1 := fun h => hneπ (h ▸ (hcollapse_eq_e1 e1 hne1).mpr rfl)
                dsimp [φ]; rw [if_neg hne_e1]
              rw [hrew]
              have hfib := fiber_boundary_sum t h π φ' hφ' (π z)
              have hsing : Finset.univ.filter (fun x => π x = π z) = {z} := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  π, contract2_eq_iff a b hab x z]
                dsimp [a, b]
                rcases lt_or_gt_of_ne hvu1 with hlt | hgt
                · simp only [min_eq_left hlt.le, max_eq_right hlt.le]
                  constructor
                  · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> [rfl; exact absurd rfl hzu1; exact absurd rfl hzv]
                  · rintro rfl; exact Or.inl rfl
                · simp only [min_eq_right hgt.le, max_eq_left hgt.le]
                  constructor
                  · rintro (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> [rfl; exact absurd rfl hzv; exact absurd rfl hzu1]
                  · rintro rfl; exact Or.inl rfl
              rwa [hsing, Finset.sum_singleton] at hfib
    -- Now `∀ v, 3 ≤ (univ.filter (incEdge t h v)).card` AND no parallel non-loop edges!
    push Not at hdeg_lt3
    -- Note `k0 + 2 ≥ 4` because every vertex has ≥ 3 distinct neighbors!
    have hn4 : 4 ≤ k0 + 2 := by
      have h0_deg := hdeg_lt3 0
      -- Map `incEdge t h 0` injectively into `(Finset.univ : Finset (Fin (k0 + 2))).erase 0`!
      let nbrOf : Fin m → Fin (k0 + 2) := fun e => if t e = 0 then h e else t e
      have hinj_nbr : Set.InjOn nbrOf (Finset.univ.filter (incEdge t h 0) : Set (Fin m)) := by
        intro e1 he1 e2 he2 heq
        obtain ⟨hne1, hd1⟩ := (Finset.mem_filter.mp he1).2
        obtain ⟨hne2, hd2⟩ := (Finset.mem_filter.mp he2).2
        by_contra hne_e
        apply hpar e1 e2 hne_e hne1
        dsimp [nbrOf] at heq
        rcases hd1 with ht1 | hh1 <;> rcases hd2 with ht2 | hh2
        · rw [if_pos ht1, if_pos ht2] at heq
          exact Or.inl ⟨ht1.trans ht2.symm, heq⟩
        · rw [if_pos ht1, if_neg (fun x => hne2 (x.trans hh2.symm))] at heq
          exact Or.inr ⟨ht1.trans hh2.symm, heq⟩
        · rw [if_neg (fun x => hne1 (x.trans hh1.symm)), if_pos ht2] at heq
          exact Or.inr ⟨heq, hh1.trans ht2.symm⟩
        · rw [if_neg (fun x => hne1 (x.trans hh1.symm)), if_neg (fun x => hne2 (x.trans hh2.symm))] at heq
          exact Or.inl ⟨heq, hh1.trans hh2.symm⟩
      have hmaps : Set.MapsTo nbrOf (Finset.univ.filter (incEdge t h 0) : Set (Fin m))
          ((Finset.univ.erase (0 : Fin (k0 + 2))) : Set (Fin (k0 + 2))) := by
        intro e he
        obtain ⟨hne_e, hd⟩ := (Finset.mem_filter.mp he).2
        dsimp [nbrOf]
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rcases hd with ht0 | hh0
        · rw [if_pos ht0]; exact fun h0 => hne_e (ht0.trans h0.symm)
        · rw [if_neg (fun x => hne_e (x.trans hh0.symm))]; exact fun h0 => hne_e (h0.trans hh0.symm)
      have hle := Finset.card_le_card_of_injOn nbrOf hmaps hinj_nbr
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin] at hle
      omega
    obtain ⟨k1, h_eq_k1⟩ : ∃ k1, k0 + 2 = k1 + 3 := ⟨k0 - 1, by omega⟩
    -- Define simple graph adjacency `adjBool : Fin (k0 + 2) → Fin (k0 + 2) → Bool`
    let adjBool : Fin (k0 + 2) → Fin (k0 + 2) → Bool := fun x y =>
      decide (x ≠ y ∧ ∃ e : Fin m, connectsPair t h x y e)
    have hadj_irr : ∀ x, adjBool x x = false := fun x => by simp [adjBool]
    have hadj_sym : ∀ x y, adjBool x y = adjBool y x := by
      intro x y
      dsimp [adjBool, connectsPair]
      congr 1; apply propext
      exact ⟨fun ⟨hne, e, h⟩ => ⟨Ne.symm hne, e, h.symm⟩,
             fun ⟨hne, e, h⟩ => ⟨Ne.symm hne, e, h.symm⟩⟩
    -- Case 3: Graph contains a triangle `u < v < w`!
    by_cases htri : ∃ u v w : Fin (k0 + 2), u < v ∧ v < w ∧
        adjBool u v = true ∧ adjBool v w = true ∧ adjBool u w = true
    · obtain ⟨u, v, w, huv, hvw, huv_adj, hvw_adj, huw_adj⟩ := htri
      have huw : u < w := huv.trans hvw
      rw [decide_eq_true_eq] at huv_adj hvw_adj huw_adj
      obtain ⟨_, e_uv, he_uv⟩ := huv_adj
      obtain ⟨_, e_vw, he_vw⟩ := hvw_adj
      obtain ⟨_, e_uw, he_uw⟩ := huw_adj
      have hne_uv : t e_uv ≠ h e_uv := by
        rcases he_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact huv.ne; exact huv.ne']
      have hne_vw : t e_vw ≠ h e_vw := by
        rcases he_vw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact hvw.ne; exact hvw.ne']
      have hne_uw : t e_uw ≠ h e_uw := by
        rcases he_uw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact huw.ne; exact huw.ne']
      have he_uv_ne_vw : e_uv ≠ e_vw := by
        intro heq; rw [heq] at he_uv
        rcases he_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he_vw with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact huv.ne (h1.symm.trans h3)
        · exact huw.ne (h1.symm.trans h3)
        · exact huw.ne (h2.symm.trans h4)
        · exact hvw.ne (h1.symm.trans h3)
      have he_uv_ne_uw : e_uv ≠ e_uw := by
        intro heq; rw [heq] at he_uv
        rcases he_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he_uw with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hvw.ne (h2.symm.trans h4)
        · exact huw.ne (h1.symm.trans h3)
        · exact huv.ne (h1.symm.trans h3).symm
        · exact hvw.ne (h1.symm.trans h3)
      have he_vw_ne_uw : e_vw ≠ e_uw := by
        intro heq; rw [heq] at he_vw
        rcases he_vw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he_uw with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact huv.ne (h1.symm.trans h3).symm
        · exact hvw.ne (h1.symm.trans h3)
        · exact huw.ne (h1.symm.trans h3).symm
        · exact huv.ne (h2.symm.trans h4).symm
      -- Cast `Fin (k0 + 2)` to `Fin (k1 + 3)` via `Fin.cast h_eq_k1` to apply `contract3`!
      let castF : Fin (k0 + 2) ≃ Fin (k1 + 3) := finCongr h_eq_k1
      let u' := castF u; let v' := castF v; let w' := castF w
      have huv' : u' < v' := huv
      have hvw' : v' < w' := hvw
      let π : Fin (k0 + 2) → Fin (k1 + 1) := fun x => contract3 u' v' w' huv' hvw' (castF x)
      have hπ_eq_iff : ∀ x y : Fin (k0 + 2),
          π x = π y ↔ x = y ∨ (x ∈ ({u, v, w} : Finset (Fin (k0 + 2))) ∧
            y ∈ ({u, v, w} : Finset (Fin (k0 + 2)))) := by
        intro x y
        dsimp [π]
        rw [contract3_eq_iff u' v' w' huv' hvw' (castF x) (castF y)]
        dsimp [u', v', w']
        simp only [castF.injective.eq_iff, Finset.mem_insert, Finset.mem_singleton]
      obtain ⟨φ', hφ'⟩ := ih (k1 + 1) (by omega) (by omega) m (π ∘ t) (π ∘ h) (bridgeless_comp π hbr)
      -- Non-loop edges with `π (t e) = π (h e)` are precisely `e_uv, e_vw, e_uw`!
      have hcol_tri : ∀ e : Fin m, t e ≠ h e →
          (π (t e) = π (h e) ↔ e = e_uv ∨ e = e_vw ∨ e = e_uw) := by
        intro e hne
        rw [hπ_eq_iff]
        constructor
        · rintro (heq | ⟨ht_in, hh_in⟩)
          · exact absurd heq hne
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in hh_in
            have hsame_helper : ∀ (x y : Fin (k0 + 2)) (e0 : Fin m),
                t e0 ≠ h e0 → connectsPair t h x y e0 → connectsPair t h x y e → e = e0 := by
              intro x y e0 hne0 hc0 hce
              by_contra hne_e
              apply hpar e e0 hne_e hne
              rcases hce with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hc0 with ⟨a2, b2⟩ | ⟨a2, b2⟩
              · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
              · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
              · exact Or.inr ⟨a1.trans b2.symm, b1.trans a2.symm⟩
              · exact Or.inl ⟨a1.trans a2.symm, b1.trans b2.symm⟩
            rcases ht_in with htu | htv | htw <;> rcases hh_in with hhu | hhv | hhw
            · exact absurd (htu.trans hhu.symm) hne
            · exact Or.inl (hsame_helper u v e_uv hne_uv he_uv (Or.inl ⟨htu, hhv⟩))
            · exact Or.inr (Or.inr (hsame_helper u w e_uw hne_uw he_uw (Or.inl ⟨htu, hhw⟩)))
            · exact Or.inl (hsame_helper u v e_uv hne_uv he_uv (Or.inr ⟨htv, hhu⟩))
            · exact absurd (htv.trans hhv.symm) hne
            · exact Or.inr (Or.inl (hsame_helper v w e_vw hne_vw he_vw (Or.inl ⟨htv, hhw⟩)))
            · exact Or.inr (Or.inr (hsame_helper u w e_uw hne_uw he_uw (Or.inr ⟨htw, hhu⟩)))
            · exact Or.inr (Or.inl (hsame_helper v w e_vw hne_vw he_vw (Or.inr ⟨htw, hhv⟩)))
            · exact absurd (htw.trans hhw.symm) hne
        · rintro (rfl | rfl | rfl)
          · right; rcases he_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          · right; rcases he_vw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          · right; rcases he_uw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      let su : K4 := ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u e), φ' e
      let sv : K4 := ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ' e
      let sw : K4 := ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h w e), φ' e
      have hfib_uvw := fiber_boundary_sum t h π φ' hφ' (π u)
      have hfib_set : Finset.univ.filter (fun x => π x = π u) = {u, v, w} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hπ_eq_iff x u,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hfib_set, Finset.sum_insert (by simp [huv.ne, huw.ne]),
        Finset.sum_pair hvw.ne] at hfib_uvw
      change su + (sv + sw) = 0 at hfib_uvw
      have hsw_eq : sw = su + sv := by
        have h1 : (su + sv) + sw = 0 := by rwa [add_assoc]
        exact (k4_eq_of_add_eq_zero h1).symm
      obtain ⟨x_uv, y_vw, z_uw, hx_nz, hy_nz, hz_nz, h_u, h_v, h_w⟩ := k4_triangle_fill su sv
      let φ : Fin m → K4 := fun e =>
        if e = e_uv then x_uv
        else if e = e_vw then y_vw
        else if e = e_uw then z_uw
        else φ' e
      refine ⟨φ, ?_, ?_⟩
      · intro e hne
        dsimp [φ]
        split_ifs with h1 h2 h3
        · exact hx_nz
        · exact hy_nz
        · exact hz_nz
        · exact hφ'.1 e (fun heq => by
            rcases (hcol_tri e hne).mp heq with rfl | rfl | rfl <;> contradiction)
      · intro z
        -- Helper: at `u`, `incEdge` splits into `e_uv, e_uw` and surviving edges!
        by_cases hzu : z = u
        · subst z
          have hpart : Finset.univ.filter (incEdge t h u) =
              insert e_uv (insert e_uw (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u e))) := by
            ext e
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hinc
              by_cases hc : π (t e) = π (h e)
              · rcases (hcol_tri e hinc.1).mp hc with rfl | rfl | rfl
                · exact Or.inl rfl
                · exfalso
                  rcases he_vw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc.2 with h3 | h3 <;>
                    [exact huv.ne (h3.symm.trans h1); exact huw.ne (h3.symm.trans h2);
                     exact huw.ne (h3.symm.trans h1); exact huv.ne (h3.symm.trans h2)]
                · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨hc, hinc⟩)
            · rintro (rfl | rfl | ⟨_, hinc⟩)
              · refine ⟨hne_uv, ?_⟩; rcases he_uv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
              · refine ⟨hne_uw, ?_⟩; rcases he_uw with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
              · exact hinc
          have hnot1 : e_uv ∉ insert e_uw (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u e)) := by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
            exact ⟨he_uv_ne_uw, fun h => h.1 ((hcol_tri e_uv hne_uv).mpr (Or.inl rfl))⟩
          have hnot2 : e_uw ∉ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u e) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h => h.1 ((hcol_tri e_uw hne_uw).mpr (Or.inr (Or.inr rfl)))
          rw [hpart, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
          have hrest : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h u e), φ e) = su := by
            refine Finset.sum_congr rfl fun e he => ?_
            have hcol_not := (Finset.mem_filter.mp he).2.1
            have h1 : e ≠ e_uv := fun h => hcol_not (h ▸ (hcol_tri e_uv hne_uv).mpr (Or.inl rfl))
            have h2 : e ≠ e_vw := fun h => hcol_not (h ▸ (hcol_tri e_vw hne_vw).mpr (Or.inr (Or.inl rfl)))
            have h3 : e ≠ e_uw := fun h => hcol_not (h ▸ (hcol_tri e_uw hne_uw).mpr (Or.inr (Or.inr rfl)))
            dsimp [φ]; rw [if_neg h1, if_neg h2, if_neg h3]
          have hp1 : φ e_uv = x_uv := by simp [φ]
          have hp2 : φ e_uw = z_uw := by dsimp [φ]; rw [if_neg he_uv_ne_uw.symm, if_neg he_vw_ne_uw.symm, if_pos rfl]
          rw [hp1, hp2, hrest, ← add_assoc, h_u, k4_add_self]
        · by_cases hzv : z = v
          · subst z
            have hpart : Finset.univ.filter (incEdge t h v) =
                insert e_uv (insert e_vw (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e))) := by
              ext e
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro hinc
                by_cases hc : π (t e) = π (h e)
                · rcases (hcol_tri e hinc.1).mp hc with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exfalso
                    rcases he_uw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc.2 with h3 | h3 <;>
                      [exact huv.ne (h1.symm.trans h3); exact hvw.ne (h3.symm.trans h2);
                       exact hvw.ne (h3.symm.trans h1); exact huv.ne (h2.symm.trans h3)]
                · exact Or.inr (Or.inr ⟨hc, hinc⟩)
              · rintro (rfl | rfl | ⟨_, hinc⟩)
                · refine ⟨hne_uv, ?_⟩; rcases he_uv with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
                · refine ⟨hne_vw, ?_⟩; rcases he_vw with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact Or.inl h1; exact Or.inr h2]
                · exact hinc
            have hnot1 : e_uv ∉ insert e_vw (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e)) := by
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
              exact ⟨he_uv_ne_vw, fun h => h.1 ((hcol_tri e_uv hne_uv).mpr (Or.inl rfl))⟩
            have hnot2 : e_vw ∉ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun h => h.1 ((hcol_tri e_vw hne_vw).mpr (Or.inr (Or.inl rfl)))
            rw [hpart, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
            have hrest : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h v e), φ e) = sv := by
              refine Finset.sum_congr rfl fun e he => ?_
              have hcol_not := (Finset.mem_filter.mp he).2.1
              have h1 : e ≠ e_uv := fun h => hcol_not (h ▸ (hcol_tri e_uv hne_uv).mpr (Or.inl rfl))
              have h2 : e ≠ e_vw := fun h => hcol_not (h ▸ (hcol_tri e_vw hne_vw).mpr (Or.inr (Or.inl rfl)))
              have h3 : e ≠ e_uw := fun h => hcol_not (h ▸ (hcol_tri e_uw hne_uw).mpr (Or.inr (Or.inr rfl)))
              dsimp [φ]; rw [if_neg h1, if_neg h2, if_neg h3]
            have hp1 : φ e_uv = x_uv := by simp [φ]
            have hp2 : φ e_vw = y_vw := by dsimp [φ]; rw [if_neg he_uv_ne_vw.symm, if_pos rfl]
            rw [hp1, hp2, hrest, ← add_assoc, h_v, k4_add_self]
          · by_cases hzw : z = w
            · subst z
              have hpart : Finset.univ.filter (incEdge t h w) =
                  insert e_vw (insert e_uw (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h w e))) := by
                ext e
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hinc
                  by_cases hc : π (t e) = π (h e)
                  · rcases (hcol_tri e hinc.1).mp hc with rfl | rfl | rfl
                    · exfalso
                      rcases he_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hinc.2 with h3 | h3 <;>
                        [exact huw.ne (h1.symm.trans h3); exact hvw.ne (h2.symm.trans h3);
                         exact hvw.ne (h1.symm.trans h3); exact huw.ne (h2.symm.trans h3)]
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr ⟨hc, hinc⟩)
                · rintro (rfl | rfl | ⟨_, hinc⟩)
                  · refine ⟨hne_vw, ?_⟩; rcases he_vw with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
                  · refine ⟨hne_uw, ?_⟩; rcases he_uw with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact Or.inr h2; exact Or.inl h1]
                  · exact hinc
              have hnot1 : e_vw ∉ insert e_uw (Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h w e)) := by
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
                exact ⟨he_vw_ne_uw, fun h => h.1 ((hcol_tri e_vw hne_vw).mpr (Or.inr (Or.inl rfl)))⟩
              have hnot2 : e_uw ∉ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h w e) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact fun h => h.1 ((hcol_tri e_uw hne_uw).mpr (Or.inr (Or.inr rfl)))
              rw [hpart, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
              have hrest : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h w e), φ e) = sw := by
                refine Finset.sum_congr rfl fun e he => ?_
                have hcol_not := (Finset.mem_filter.mp he).2.1
                have h1 : e ≠ e_uv := fun h => hcol_not (h ▸ (hcol_tri e_uv hne_uv).mpr (Or.inl rfl))
                have h2 : e ≠ e_vw := fun h => hcol_not (h ▸ (hcol_tri e_vw hne_vw).mpr (Or.inr (Or.inl rfl)))
                have h3 : e ≠ e_uw := fun h => hcol_not (h ▸ (hcol_tri e_uw hne_uw).mpr (Or.inr (Or.inr rfl)))
                dsimp [φ]; rw [if_neg h1, if_neg h2, if_neg h3]
              have hp1 : φ e_vw = y_vw := by dsimp [φ]; rw [if_neg he_uv_ne_vw.symm, if_pos rfl]
              have hp2 : φ e_uw = z_uw := by
                dsimp [φ]; rw [if_neg he_uv_ne_uw.symm, if_neg he_vw_ne_uw.symm, if_pos rfl]
              rw [hp1, hp2, hrest, hsw_eq, ← add_assoc, h_w, k4_add_self]
            · -- z not in u, v, w
              have hsame_z : Finset.univ.filter (incEdge t h z) =
                  Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h z e) := by
                ext e
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hinc
                  refine ⟨?_, hinc⟩
                  intro hc
                  rw [hπ_eq_iff] at hc
                  rcases hc with heq | ⟨ht_in, hh_in⟩
                  · exact hinc.1 heq
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in hh_in
                    rcases hinc.2 with htz | hhz
                    · rcases ht_in with h1 | h1 | h1
                      · exact hzu (htz.symm.trans h1)
                      · exact hzv (htz.symm.trans h1)
                      · exact hzw (htz.symm.trans h1)
                    · rcases hh_in with h1 | h1 | h1
                      · exact hzu (hhz.symm.trans h1)
                      · exact hzv (hhz.symm.trans h1)
                      · exact hzw (hhz.symm.trans h1)
                · exact And.right
              rw [hsame_z]
              have hrew : (∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h z e), φ e) =
                  ∑ e ∈ Finset.univ.filter (fun e => π (t e) ≠ π (h e) ∧ incEdge t h z e), φ' e := by
                refine Finset.sum_congr rfl fun e he => ?_
                have hcol_not := (Finset.mem_filter.mp he).2.1
                have h1 : e ≠ e_uv := fun h => hcol_not (h ▸ (hcol_tri e_uv hne_uv).mpr (Or.inl rfl))
                have h2 : e ≠ e_vw := fun h => hcol_not (h ▸ (hcol_tri e_vw hne_vw).mpr (Or.inr (Or.inl rfl)))
                have h3 : e ≠ e_uw := fun h => hcol_not (h ▸ (hcol_tri e_uw hne_uw).mpr (Or.inr (Or.inr rfl)))
                dsimp [φ]; rw [if_neg h1, if_neg h2, if_neg h3]
              rw [hrew]
              have hfib := fiber_boundary_sum t h π φ' hφ' (π z)
              have hsing : Finset.univ.filter (fun x => π x = π z) = {z} := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  hπ_eq_iff x z]
                constructor
                · rintro (rfl | ⟨_, hzr⟩)
                  · rfl
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
                    rcases hzr with h1 | h1 | h1
                    · exact absurd h1 hzu
                    · exact absurd h1 hzv
                    · exact absurd h1 hzw
                · rintro rfl; exact Or.inl rfl
              rwa [hsing, Finset.sum_singleton] at hfib
    -- Case 4: Simple, triangle-free, `δ ≥ 3`, `4 ≤ k0 + 2 ≤ 9`!
    push Not at htri
    -- Bijection between `incEdge t h x` and `adjBool x y = true`:
    have hbij_deg : ∀ x : Fin (k0 + 2),
        (Finset.univ.filter (incEdge t h x)).card =
        (Finset.univ.filter (fun y => adjBool x y = true)).card := by
      intro x
      refine Finset.card_bij (fun e _ => if t e = x then h e else t e) ?_ ?_ ?_
      · intro e he
        obtain ⟨hne_e, hd⟩ := (Finset.mem_filter.mp he).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only [adjBool]
        rw [decide_eq_true_eq]
        rcases hd with htx | hhx
        · rw [if_pos htx]
          exact ⟨fun h0 => hne_e (htx.trans h0), e, Or.inl ⟨htx, rfl⟩⟩
        · rw [if_neg (fun ht => hne_e (ht.trans hhx.symm))]
          exact ⟨fun h0 => hne_e (h0.symm.trans hhx.symm), e, Or.inr ⟨rfl, hhx⟩⟩
      · intro e1 he1 e2 he2 heq
        obtain ⟨hne1, hd1⟩ := (Finset.mem_filter.mp he1).2
        obtain ⟨hne2, hd2⟩ := (Finset.mem_filter.mp he2).2
        by_contra hne_e
        apply hpar e1 e2 hne_e hne1
        rcases hd1 with ht1 | hh1 <;> rcases hd2 with ht2 | hh2
        · rw [if_pos ht1, if_pos ht2] at heq
          exact Or.inl ⟨ht1.trans ht2.symm, heq⟩
        · rw [if_pos ht1, if_neg (fun ht => hne2 (ht.trans hh2.symm))] at heq
          exact Or.inr ⟨ht1.trans hh2.symm, heq⟩
        · rw [if_neg (fun ht => hne1 (ht.trans hh1.symm)), if_pos ht2] at heq
          exact Or.inr ⟨heq, hh1.trans ht2.symm⟩
        · rw [if_neg (fun ht => hne1 (ht.trans hh1.symm)), if_neg (fun ht => hne2 (ht.trans hh2.symm))] at heq
          exact Or.inl ⟨heq, hh1.trans hh2.symm⟩
      · intro y hy
        have hadj_xy := (Finset.mem_filter.mp hy).2
        dsimp only [adjBool] at hadj_xy
        rw [decide_eq_true_eq] at hadj_xy
        obtain ⟨hxy, e, hc⟩ := hadj_xy
        rcases hc with ⟨htx, hhy⟩ | ⟨hty, hhx⟩
        · have hinc : incEdge t h x e := ⟨by rw [htx, hhy]; exact hxy, Or.inl htx⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, ?_⟩
          rw [if_pos htx]; exact hhy
        · have hinc : incEdge t h x e := ⟨by rw [hty, hhx]; exact Ne.symm hxy, Or.inr hhx⟩
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, ?_⟩
          rw [if_neg (fun ht => hxy (ht.symm.trans hty))]; exact hty
    have hadj_min3 : ∀ x : Fin (k0 + 2), 3 ≤ (Finset.univ.filter (fun y => adjBool x y = true)).card :=
      fun x => hbij_deg x ▸ hdeg_lt3 x
    have hadj_tf : ∀ i j w : Fin (k0 + 2),
        adjBool i j = true → adjBool i w = true → adjBool j w = false := by
      intro i j w hij hiw
      by_contra hjw
      rw [Bool.not_eq_false] at hjw
      have hij_ne : i ≠ j := fun h => by subst h; rw [hadj_irr i] at hij; cases hij
      have hiw_ne : i ≠ w := fun h => by subst h; rw [hadj_irr i] at hiw; cases hiw
      have hjw_ne : j ≠ w := fun h => by subst h; rw [hadj_irr j] at hjw; cases hjw
      -- Order `i, j, w` into `a < b < c` to contradict `htri`!
      have hex_ord : ∃ a b c : Fin (k0 + 2), a < b ∧ b < c ∧
          adjBool a b = true ∧ adjBool b c = true ∧ adjBool a c = true := by
        rcases lt_or_gt_of_ne hij_ne with h1 | h1 <;>
        rcases lt_or_gt_of_ne hiw_ne with h2 | h2 <;>
        rcases lt_or_gt_of_ne hjw_ne with h3 | h3
        · exact ⟨i, j, w, h1, h3, hij, hjw, hiw⟩
        · exact ⟨i, w, j, h2, h3, hiw, (hadj_sym j w).symm.trans hjw, hij⟩
        · exact absurd (h1.trans h3) (lt_asymm h2)
        · exact ⟨w, i, j, h2, h1, (hadj_sym i w).symm.trans hiw, hij, (hadj_sym j w).symm.trans hjw⟩
        · exact ⟨j, i, w, h1, h2, (hadj_sym i j).symm.trans hij, hiw, hjw⟩
        · exact absurd (h1.trans h2) (lt_asymm h3)
        · exact ⟨j, w, i, h3, h2, hjw, (hadj_sym i w).symm.trans hiw, (hadj_sym i j).symm.trans hij⟩
        · exact ⟨w, j, i, h3, h1, (hadj_sym j w).symm.trans hjw, (hadj_sym i j).symm.trans hij, (hadj_sym i w).symm.trans hiw⟩
      obtain ⟨a, b, c, hab, hbc, ha1, ha2, ha3⟩ := hex_ord
      exact htri a b c hab hbc ha1 ha2 ha3
    obtain ⟨in1, in2, hin_irr, hin_sym, hin1_sub, hin2_sub, hcov, hev1, hev2⟩ :=
      simple_tf_min3_k4_cover (by omega) hn9 adjBool hadj_irr hadj_sym hadj_min3 hadj_tf
    let φ : Fin m → K4 := fun e =>
      (if in1 (t e) (h e) = true then 1 else 0, if in2 (t e) (h e) = true then 1 else 0)
    refine ⟨φ, ?_, ?_⟩
    · intro e hne
      have hadj_e : adjBool (t e) (h e) = true := by
        dsimp only [adjBool]
        rw [decide_eq_true_eq]
        exact ⟨hne, e, Or.inl ⟨rfl, rfl⟩⟩
      rcases hcov (t e) (h e) hadj_e with h1 | h2
      · dsimp [φ]; rw [if_pos h1]
        intro hc; have := congrArg Prod.fst hc; simp at this
      · dsimp [φ]; rw [if_pos h2]
        intro hc; have := congrArg Prod.snd hc; simp at this
    · intro x
      -- Sum of `φ` on `incEdge t h x` pushes along `e ↦ otherEndpoint` to `adjBool x y = true`!
      let nbr : Fin m → Fin (k0 + 2) := fun e => if t e = x then h e else t e
      have hphi_nbr : ∀ e ∈ Finset.univ.filter (incEdge t h x),
          φ e = (if in1 x (nbr e) = true then 1 else 0, if in2 x (nbr e) = true then 1 else 0) := by
        intro e he
        obtain ⟨hne_e, hd⟩ := (Finset.mem_filter.mp he).2
        rcases hd with htx | hhx
        · have hnbr : nbr e = h e := if_pos htx
          dsimp only [φ]
          rw [hnbr, htx]
        · have hnbr : nbr e = t e := if_neg (fun ht => hne_e (ht.trans hhx.symm))
          dsimp only [φ]
          rw [hnbr, hhx, (hin_sym (t e) x).1, (hin_sym (t e) x).2]
      have hsum_eq : (∑ e ∈ Finset.univ.filter (incEdge t h x), φ e) =
          ∑ y ∈ Finset.univ.filter (fun y => adjBool x y = true),
            ((if in1 x y = true then (1 : ZMod 2) else 0), (if in2 x y = true then (1 : ZMod 2) else 0)) := by
        refine Finset.sum_bij (fun e _ => nbr e) ?_ ?_ ?_ (fun e he => hphi_nbr e he)
        · intro e he
          obtain ⟨hne_e, hd⟩ := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only [nbr, adjBool]
          rw [decide_eq_true_eq]
          rcases hd with htx | hhx
          · rw [if_pos htx]; exact ⟨fun h0 => hne_e (htx.trans h0), e, Or.inl ⟨htx, rfl⟩⟩
          · rw [if_neg (fun ht => hne_e (ht.trans hhx.symm))]
            exact ⟨fun h0 => hne_e (h0.symm.trans hhx.symm), e, Or.inr ⟨rfl, hhx⟩⟩
        · intro e1 he1 e2 he2 heq
          obtain ⟨hne1, hd1⟩ := (Finset.mem_filter.mp he1).2
          obtain ⟨hne2, hd2⟩ := (Finset.mem_filter.mp he2).2
          by_contra hne_e
          apply hpar e1 e2 hne_e hne1
          dsimp [nbr] at heq
          rcases hd1 with ht1 | hh1 <;> rcases hd2 with ht2 | hh2
          · rw [if_pos ht1, if_pos ht2] at heq; exact Or.inl ⟨ht1.trans ht2.symm, heq⟩
          · rw [if_pos ht1, if_neg (fun ht => hne2 (ht.trans hh2.symm))] at heq
            exact Or.inr ⟨ht1.trans hh2.symm, heq⟩
          · rw [if_neg (fun ht => hne1 (ht.trans hh1.symm)), if_pos ht2] at heq
            exact Or.inr ⟨heq, hh1.trans ht2.symm⟩
          · rw [if_neg (fun ht => hne1 (ht.trans hh1.symm)), if_neg (fun ht => hne2 (ht.trans hh2.symm))] at heq
            exact Or.inl ⟨heq, hh1.trans hh2.symm⟩
        · intro y hy
          have hadj_xy := (Finset.mem_filter.mp hy).2
          dsimp only [adjBool] at hadj_xy
          rw [decide_eq_true_eq] at hadj_xy
          obtain ⟨hxy, e, hc⟩ := hadj_xy
          rcases hc with ⟨htx, hhy⟩ | ⟨hty, hhx⟩
          · have hinc : incEdge t h x e := ⟨by rw [htx, hhy]; exact hxy, Or.inl htx⟩
            refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, ?_⟩
            dsimp only [nbr]; rw [if_pos htx]; exact hhy
          · have hinc : incEdge t h x e := ⟨by rw [hty, hhx]; exact Ne.symm hxy, Or.inr hhx⟩
            refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩, ?_⟩
            dsimp only [nbr]; rw [if_neg (fun ht => hxy (ht.symm.trans hty))]; exact hty
      rw [hsum_eq]
      apply Prod.ext
      · rw [Prod.fst_sum, ← Finset.sum_filter]
        have hset1 : (Finset.univ.filter (fun y => adjBool x y = true)).filter (fun y => in1 x y = true) =
            Finset.univ.filter (fun y => in1 x y = true) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun h1 => ⟨hin1_sub x y h1, h1⟩⟩
        rw [hset1, Finset.sum_const, nsmul_eq_mul, mul_one, Prod.fst_zero]
        exact (ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (hev1 x)))
      · rw [Prod.snd_sum, ← Finset.sum_filter]
        have hset2 : (Finset.univ.filter (fun y => adjBool x y = true)).filter (fun y => in2 x y = true) =
            Finset.univ.filter (fun y => in2 x y = true) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun h2 => ⟨hin2_sub x y h2, h2⟩⟩
        rw [hset2, Finset.sum_const, nsmul_eq_mul, mul_one, Prod.snd_zero]
        exact (ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (hev2 x)))

end OMA_FourFlowSmall

theorem OMA.solution : OMA.R_opg_4_flow_conjecture_R1.H1 := by
  intro V E _ _ _ tail head _ hV9 hbr
  classical
  let n := Fintype.card V
  let m := Fintype.card E
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eE : E ≃ Fin m := Fintype.equivFin E
  let t : Fin m → Fin n := fun i => eV (tail (eE.symm i))
  let h : Fin m → Fin n := fun i => eV (head (eE.symm i))
  have hbr_fin : Bridgeless t h := by
    intro i
    have hwalk : ∀ u w : V, Relation.ReflTransGen (AdjWithout tail head (eE.symm i)) u w →
        Relation.ReflTransGen (AdjWithout t h i) (eV u) (eV w) := by
      intro u w hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hstep ih =>
        obtain ⟨e', he'_ne, hdir⟩ := hstep
        refine ih.tail ⟨eE e', ?_, ?_⟩
        · intro heq; exact he'_ne (eE.symm_apply_apply e' ▸ congrArg eE.symm heq)
        · dsimp [t, h]
          rw [eE.symm_apply_apply]
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
    exact hwalk _ _ (hbr (eE.symm i))
  obtain ⟨φ, hφ⟩ := OMA_FourFlowSmall.k4Flow_of_le_nine n hV9 m t h hbr_fin
  obtain ⟨f', hf'_bd, hf'_bal⟩ := OMA_FourFlowSmall.k4Flow_to_int4Flow t h φ hφ
  refine ⟨fun e => f' (eE e), fun e => hf'_bd (eE e), ?_⟩
  intro v
  have hbal := hf'_bal (eV v)
  have hhead : (∑ e ∈ Finset.univ.filter (fun e => head e = v), f' (eE e)) =
      ∑ i ∈ Finset.univ.filter (fun i => h i = eV v), f' i := by
    refine Finset.sum_bij (fun e _ => eE e) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      have hh := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [h]; rw [eE.symm_apply_apply, hh]
    · intro e1 _ e2 _ heq; exact eE.injective heq
    · intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      dsimp [h] at hh
      exact ⟨eE.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective hh⟩,
        eE.apply_symm_apply i⟩
  have htail : (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f' (eE e)) =
      ∑ i ∈ Finset.univ.filter (fun i => t i = eV v), f' i := by
    refine Finset.sum_bij (fun e _ => eE e) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      have ht := (Finset.mem_filter.mp he).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [t]; rw [eE.symm_apply_apply, ht]
    · intro e1 _ e2 _ heq; exact eE.injective heq
    · intro i hi
      have ht := (Finset.mem_filter.mp hi).2
      dsimp [t] at ht
      exact ⟨eE.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective ht⟩,
        eE.apply_symm_apply i⟩
  rw [hhead, htail, hbal]
