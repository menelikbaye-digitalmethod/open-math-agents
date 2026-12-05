import FormalConjectures.ErdosProblems.«917»
import Mathlib

/-!
Disproof of the formal statement Erdos917.erdos_917.variants.three_dvd
(Erdős Problem 917, third question, the case 3 ∣ k).

The statement says: for every k ≥ 6 divisible by 3, the largest number f_k(n) of edges of a
k-critical graph on n vertices satisfies f_k(n) ~ (1/2)(1 - 1/(k/3)) n^2.
It is refuted here with k = 18: for every n0 there is n ≥ n0 and an 18-critical graph on n
vertices with more than 1.001 * (5/12) n^2 edges (the construction gives at least about
0.423 n^2 edges), while the conjectured value for k = 18 is (5/12) n^2.
Nothing is proved here about k = 6, 9, 12 or 15.

Credit.  The mathematical idea is not new; this file formalizes a variant of it.
* The proof claim of Qiyuan Gu listed on erdosproblems.com/917 (submitted 5 September 2026,
  AI-assisted) and the unrefereed note Dense critical graphs from saturated graphs, Zenodo,
  doi 10.5281/zenodo.22569201 (version 7, author field Anonymous).  The note constructs k-critical
  graphs of density (k-4)/(2(k-2)) for even k ≥ 8 and (k-5)/(2(k-3)) for odd k ≥ 9 and states that
  this refutes the conjectured asymptotic for every k ≥ 12 divisible by 3.  Its method: copies of
  Pegden's module, two private popular colours per module, and a pattern on labels that comes
  from a K_t-saturated graph of small maximum degree.  The note has its own Lean archive, which
  was not used for this file.
* W. Pegden, Critical graphs without triangles: an optimum density construction,
  Combinatorica 33 (2013): the colouring module (graphs S and T together with the active
  vertices V(S) × V(T)).

The variant formalized here differs from the note in three ways: there are three spare colours
and a triangle-free pattern (instead of one spare colour and a K_t-free pattern); the pattern is
an explicit Cayley graph that is only saturated for most pairs; and a critical subgraph is
extracted instead of proving that the whole graph is critical.

Construction: 7 modules, a palette of 17 colours, module = S ∪ T ∪ (V(S) × V(T)) with
S = K_14 ∨ C_h (not 16-colourable) and T = K_13 ∨ C_(p^2) (not 15-colourable), p = 257, h odd.
Active vertices of different modules are adjacent unless their T-coordinates are cycle vertices
whose labels in F_p × F_p differ by an element of Sset = {(x, x^2)} ∪ {(x, -x^2)}, x ≠ 0
(a symmetric sum-free set, so the pattern is triangle-free, of degree at most 2p).
Dset = {(u, v) : u ≠ 0, v ≠ u^2, v ≠ -u^2}; every element of Dset is a sum of two elements of Sset.

* not_colorable: G h is not 17-colourable (every module has two private popular colours and
  needs a third one; 3 spare colours for 7 modules would force a triangle in the pattern).
* critical_edge: deleting an edge between active cells of two modules whose labels differ by an
  element of Dset makes the graph 17-colourable.
* extract: a minimal non-17-colourable subgraph contains all those edges and, after removing
  isolated vertices, is 18-critical in the sense of Erdos917.IsKCritical.
* not_three_dvd: counting; at least 21 h^2 p^2 (p^2 - 3p) such edges on at most
  7 (15 + h)(14 + p^2) vertices, and 3/7 * (1 - O(1/p)) > 5/12.
-/
open Filter Asymptotics

namespace OMA
open SimpleGraph


/-- `K_a` joined with the cycle `C_n`. -/
def joinG (a n : ℕ) : SimpleGraph (Fin a ⊕ Fin n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr c, Sum.inr d => (SimpleGraph.cycleGraph n).Adj c d
  symm := ⟨by
    rintro (i | c) (j | d) h
    · exact fun e => h e.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | c) h
    · exact h rfl
    · exact (SimpleGraph.cycleGraph n).loopless.irrefl c h⟩


/-- Any proper colouring of `K_a ∨ C_n` (`n` odd) that takes values in a finite set `T`
needs `a + 3 ≤ |T|`. -/
theorem joinG_card {a n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {C : Type} [DecidableEq C]
    (c : (joinG a n).Coloring C) (T : Finset C) (hT : ∀ v, c v ∈ T) : a + 3 ≤ T.card := by
  classical
  -- colours of the clique
  let K : Finset C := Finset.univ.image (fun i : Fin a => c (Sum.inl i))
  have hKinj : Function.Injective (fun i : Fin a => c (Sum.inl i)) := by
    intro i j hij
    by_contra hne
    exact c.valid (show (joinG a n).Adj (Sum.inl i) (Sum.inl j) from hne) hij
  have hKcard : K.card = a := by
    rw [Finset.card_image_of_injective _ hKinj]; simp
  have hKT : K ⊆ T := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hT _
  -- colours of the cycle avoid K
  have hcyc : ∀ v : Fin n, c (Sum.inr v) ∈ T \ K := by
    intro v
    rw [Finset.mem_sdiff]
    refine ⟨hT _, fun hx => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
    exact c.valid (show (joinG a n).Adj (Sum.inl i) (Sum.inr v) from trivial) hi
  -- the cycle is coloured by T \ K
  have hcol : (cycleGraph n).Colorable (T \ K).card := by
    have c' : (cycleGraph n).Coloring {x // x ∈ T \ K} :=
      Coloring.mk (fun v => ⟨c (Sum.inr v), hcyc v⟩) (by
        intro u v huv h
        exact c.valid (show (joinG a n).Adj (Sum.inr u) (Sum.inr v) from huv)
          (congrArg Subtype.val h))
    have := c'.colorable
    simpa using this
  have h3 : (3 : ℕ∞) ≤ ((T \ K).card : ℕ∞) := by
    rw [← chromaticNumber_cycleGraph_of_odd n hn hodd]
    exact chromaticNumber_le_iff_colorable.mpr hcol
  have h3' : 3 ≤ (T \ K).card := by exact_mod_cast h3
  have := Finset.card_sdiff_of_subset hKT
  omega


theorem fin_sub_one {n : ℕ} (u v : Fin n) (h : (u - v).val = 1) :
    u.val = v.val + 1 ∨ (u.val = 0 ∧ v.val + 1 = n) := by
  have hu := u.isLt
  have hv := v.isLt
  rw [Fin.val_sub] at h
  by_cases hle : v.val ≤ u.val
  · have e : n - v.val + u.val = (u.val - v.val) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    left; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    right; omega

/-- parity colour of a cycle vertex `v ≠ v0` on the path `C_n - v0` -/
def par {n : ℕ} (v0 v : Fin n) : ℕ := (v.val + (if v.val < v0.val then 1 else 0)) % 2

theorem par_lt {n : ℕ} (v0 v : Fin n) : par v0 v < 2 := Nat.mod_lt _ (by norm_num)

theorem par_ne {n : ℕ} (hodd : Odd n) (v0 u v : Fin n) (hu : u ≠ v0) (hv : v ≠ v0)
    (h : (cycleGraph n).Adj u v) : par v0 u ≠ par v0 v := by
  have hu' : u.val ≠ v0.val := fun e => hu (Fin.ext e)
  have hv' : v.val ≠ v0.val := fun e => hv (Fin.ext e)
  obtain ⟨k, hk⟩ := hodd
  rw [cycleGraph_adj'] at h
  unfold par
  rcases h with h | h
  · rcases fin_sub_one u v h with h1 | ⟨h1, h2⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
  · rcases fin_sub_one v u h with h1 | ⟨h1, h2⟩
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- A colouring of `K_a ∨ C_n` (`n` odd) in which the cycle vertex `v0` is the only vertex of
colour `κ`, all other colours being taken from an injective pool of `a + 2` colours. -/
theorem joinG_coloring {a n : ℕ} (hodd : Odd n) (v0 : Fin n) {C : Type}
    (κ : C) (ι : Fin (a + 2) → C) (hι : Function.Injective ι) (hκ : ∀ i, ι i ≠ κ) :
    ∃ c : (joinG a n).Coloring C, c (Sum.inr v0) = κ ∧
      ∀ v, v ≠ Sum.inr v0 → ∃ i, c v = ι i := by
  classical
  let f : Fin a ⊕ Fin n → C := fun v => match v with
    | Sum.inl i => ι (Fin.castAdd 2 i)
    | Sum.inr v => if v = v0 then κ else ι ⟨a + par v0 v, by have := par_lt v0 v; omega⟩
  have hvalid : ∀ {u v : Fin a ⊕ Fin n}, (joinG a n).Adj u v → f u ≠ f v := by
    rintro (i | u) (j | v) h
    · intro e
      have := hι e
      exact h (Fin.castAdd_injective _ _ this)
    · simp only [f]
      split_ifs with hv
      · exact hκ _
      · intro e
        have := congrArg Fin.val (hι e)
        simp at this
        omega
    · simp only [f]
      split_ifs with hu
      · exact fun e => hκ _ e.symm
      · intro e
        have := congrArg Fin.val (hι e)
        simp at this
        omega
    · have huv : (cycleGraph n).Adj u v := h
      simp only [f]
      split_ifs with hu hv hv
      · subst hu; subst hv; exact ((cycleGraph n).loopless.irrefl _ huv).elim
      · exact fun e => hκ _ e.symm
      · exact hκ _
      · intro e
        have := congrArg Fin.val (hι e)
        simp at this
        exact par_ne hodd v0 u v hu hv huv this
  refine ⟨Coloring.mk f hvalid, ?_, ?_⟩
  · show f (Sum.inr v0) = κ
    simp only [f, if_true]
  · rintro (i | v) hv
    · exact ⟨_, rfl⟩
    · have hv' : v ≠ v0 := fun e => hv (by rw [e])
      refine ⟨⟨a + par v0 v, by have := par_lt v0 v; omega⟩, ?_⟩
      show f (Sum.inr v) = _
      simp only [f, if_neg hv']




/-- a minimal non-`r`-colourable subgraph -/
theorem exists_min {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (hG : ¬ G.Colorable r) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.Colorable r ∧
      ∀ e ∈ H.edgeSet, (H.deleteEdges {e}).Colorable r := by
  classical
  obtain ⟨H, hH⟩ := exists_minimal_of_wellFoundedLT
    (fun H : SimpleGraph V => H ≤ G ∧ ¬ H.Colorable r) ⟨G, le_rfl, hG⟩
  refine ⟨H, hH.1.1, hH.1.2, ?_⟩
  intro e he
  by_contra hc
  have hle : H.deleteEdges {e} ≤ H := deleteEdges_le _
  have := hH.2 ⟨hle.trans hH.1.1, hc⟩ hle
  -- H ≤ H.deleteEdges {e} contradicts e ∈ H.edgeSet
  induction e using Sym2.ind with
  | _ a b =>
    have hab : H.Adj a b := he
    have := this hab
    simp [deleteEdges_adj] at this

/-- from an `r`-colouring of `H - e` to an `(r+1)`-colouring of `H` -/
theorem colorable_succ_of_delete {V : Type} (H : SimpleGraph V) (r : ℕ) (a b : V)
    (hc : (H.deleteEdges {s(a, b)}).Colorable r) : H.Colorable (r + 1) := by
  classical
  obtain ⟨c⟩ := hc
  refine ⟨Coloring.mk (fun v => if v = a then Fin.last r else (c v).castSucc) ?_⟩
  intro u v huv
  by_cases hu : u = a <;> by_cases hv : v = a
  · subst hu; subst hv; exact (H.loopless.irrefl _ huv).elim
  · simp only [hu, hv, if_true, if_false]
    exact (Fin.castSucc_lt_last _).ne'
  · simp only [hu, hv, if_true, if_false]
    exact (Fin.castSucc_lt_last _).ne
  · simp only [hu, hv, if_false]
    intro h
    have h' : c u = c v := Fin.castSucc_injective _ h
    have hadj : (H.deleteEdges {s(a, b)}).Adj u v := by
      rw [deleteEdges_adj]
      refine ⟨huv, ?_⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact hu h1
      · exact hv h2
    exact c.valid hadj h'



theorem chrom_eq_succ {V : Type} (G : SimpleGraph V) (r : ℕ) (h1 : ¬ G.Colorable r)
    (h2 : G.Colorable (r + 1)) : G.chromaticNumber = ((r + 1 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · exact chromaticNumber_le_iff_colorable.mpr h2
  · have : (r : ℕ∞) < G.chromaticNumber := lt_chromaticNumber_iff_not_colorable.mpr h1
    have h3 := Order.add_one_le_of_lt this
    simpa using h3

theorem chrom_lt_succ {V : Type} (G : SimpleGraph V) (r : ℕ) (h : G.Colorable r) :
    G.chromaticNumber < ((r + 1 : ℕ) : ℕ∞) := by
  have h1 : G.chromaticNumber ≤ (r : ℕ∞) := chromaticNumber_le_iff_colorable.mpr h
  refine lt_of_le_of_lt h1 ?_
  exact_mod_cast Nat.lt_succ_self r

theorem extract {V : Type} [Fintype V] (G : SimpleGraph V) (r : ℕ) (hr : 1 ≤ r)
    (hG : ¬ G.Colorable r) (E : Set (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet ∧ (G.deleteEdges {e}).Colorable r) :
    ∃ n ≤ Fintype.card V, ∃ G' : SimpleGraph (Fin n),
      Erdos917.IsKCritical G' (r + 1) ∧ E.ncard ≤ G'.edgeSet.ncard := by
  classical
  obtain ⟨H, hHG, hHr, hHe⟩ := exists_min G r hG
  -- every edge of E lies in H
  have hEH : E ⊆ H.edgeSet := by
    intro e he
    by_contra hne
    have hle : H ≤ G.deleteEdges {e} := by
      intro a b hab
      rw [deleteEdges_adj]
      refine ⟨hHG hab, ?_⟩
      simp only [Set.mem_singleton_iff]
      rintro rfl
      exact hne hab
    exact hHr ((hE e he).2.mono_left hle)
  let Wt : Type := {v : V // ∃ w, H.Adj v w}
  let n := Fintype.card Wt
  let φ : Wt ≃ Fin n := Fintype.equivFin Wt
  let ψ : Fin n → V := fun i => (φ.symm i).1
  have hψinj : Function.Injective ψ := fun i j hij =>
    φ.symm.injective (Subtype.ext hij)
  have hψφ : ∀ (v : V) (hv : ∃ w, H.Adj v w), ψ (φ ⟨v, hv⟩) = v := by
    intro v hv; simp [ψ]
  let G' : SimpleGraph (Fin n) := H.comap ψ
  have hom : G' →g H := ⟨ψ, fun h => h⟩
  -- G' is not r-colourable
  have hG'r : ¬ G'.Colorable r := by
    rintro ⟨c⟩
    apply hHr
    refine ⟨Coloring.mk (fun v => if hv : ∃ w, H.Adj v w then c (φ ⟨v, hv⟩) else ⟨0, hr⟩) ?_⟩
    intro u v huv
    have hu : ∃ w, H.Adj u w := ⟨v, huv⟩
    have hv : ∃ w, H.Adj v w := ⟨u, huv.symm⟩
    simp only [hu, hv, dif_pos]
    apply c.valid
    show H.Adj (ψ (φ ⟨u, hu⟩)) (ψ (φ ⟨v, hv⟩))
    rw [hψφ, hψφ]
    exact huv
  -- H has an edge, hence H is (r+1)-colourable
  have hHedge : ∃ a b, H.Adj a b := by
    by_contra hno
    push Not at hno
    apply hHr
    exact ⟨Coloring.mk (fun _ => ⟨0, hr⟩) (fun {a b} hab => (hno a b hab).elim)⟩
  obtain ⟨a, b, hab⟩ := hHedge
  have hHr1 : H.Colorable (r + 1) := colorable_succ_of_delete H r a b (hHe _ hab)
  have hG'r1 : G'.Colorable (r + 1) := hHr1.of_hom hom
  have hχ : G'.chromaticNumber = ((r + 1 : ℕ) : ℕ∞) := chrom_eq_succ G' r hG'r hG'r1
  refine ⟨n, Fintype.card_subtype_le _, G', ⟨⟨hχ, ?_⟩, ?_⟩, ?_⟩
  · -- vertex critical
    intro v
    show ((⊤ : G'.Subgraph).deleteVerts {v}).coe.chromaticNumber <
      (⊤ : G'.Subgraph).coe.chromaticNumber
    have htop : (⊤ : G'.Subgraph).coe.chromaticNumber = G'.chromaticNumber :=
      le_antisymm (chromaticNumber_mono_of_hom Subgraph.topIso.toHom)
        (chromaticNumber_mono_of_hom Subgraph.topIso.symm.toHom)
    rw [htop, hχ]
    apply chrom_lt_succ
    obtain ⟨w, hw⟩ := (φ.symm v).2
    have hcol := hHe s(ψ v, w) hw
    refine hcol.of_hom ⟨fun x => ψ x.1, ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : G'.Adj x y := by
      have := hxy
      simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj] at this
      exact this.2.2.2.2
    have hxv : x ≠ v := by
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
        Set.mem_singleton_iff] at hx
      exact hx.2
    have hyv : y ≠ v := by
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
        Set.mem_singleton_iff] at hy
      exact hy.2
    rw [deleteEdges_adj]
    refine ⟨hxy', ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · exact hxv (hψinj h1)
    · exact hyv (hψinj h2)
  · -- edge critical
    intro e he
    show (G'.deleteEdges {e}).chromaticNumber < G'.chromaticNumber
    rw [hχ]
    apply chrom_lt_succ
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj (ψ x) (ψ y) := he
      have hcol := hHe s(ψ x, ψ y) hxy
      refine hcol.of_hom ⟨ψ, ?_⟩
      intro u v huv
      rw [deleteEdges_adj] at huv ⊢
      refine ⟨huv.1, ?_⟩
      intro hmem
      apply huv.2
      simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hψinj h1, hψinj h2⟩
      · exact Or.inr ⟨hψinj h1, hψinj h2⟩
  · -- edge count
    have hsub : E ⊆ Sym2.map ψ '' G'.edgeSet := by
      intro e he
      have heH := hEH he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : H.Adj x y := heH
        have hx : ∃ w, H.Adj x w := ⟨y, hxy⟩
        have hy : ∃ w, H.Adj y w := ⟨x, hxy.symm⟩
        refine ⟨s(φ ⟨x, hx⟩, φ ⟨y, hy⟩), ?_, ?_⟩
        · show H.Adj (ψ (φ ⟨x, hx⟩)) (ψ (φ ⟨y, hy⟩))
          rw [hψφ, hψφ]; exact hxy
        · simp only [Sym2.map_mk]
          rw [hψφ, hψφ]
    calc E.ncard ≤ (Sym2.map ψ '' G'.edgeSet).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ G'.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)


abbrev P : ℕ := 257
instance : Fact (Nat.Prime P) := ⟨by norm_num⟩
abbrev Lam : Type := ZMod P × ZMod P

/-- the two parabolas -/
def Sset : Set Lam := {s | s.1 ≠ 0 ∧ (s.2 = s.1 ^ 2 ∨ s.2 = -s.1 ^ 2)}
/-- differences that are sums of two elements of `Sset` -/
def Dset : Set Lam := {d | d.1 ≠ 0 ∧ d.2 ≠ d.1 ^ 2 ∧ d.2 ≠ -d.1 ^ 2}

theorem Sset_neg {s : Lam} (h : s ∈ Sset) : -s ∈ Sset := by
  obtain ⟨h1, h2 | h2⟩ := h
  · exact ⟨by simpa using h1, Or.inr (by simp [h2])⟩
  · exact ⟨by simpa using h1, Or.inl (by simp [h2])⟩

set_option maxRecDepth 100000 in
theorem noroot : ∀ x : ZMod P, x ^ 2 + x + 1 ≠ 0 := by decide

theorem two_ne : (2 : ZMod P) ≠ 0 := by decide

theorem Sset_sumfree {s t : Lam} (hs : s ∈ Sset) (ht : t ∈ Sset) : s + t ∉ Sset := by
  obtain ⟨a, x⟩ := s
  obtain ⟨b, y⟩ := t
  simp only [Sset, Set.mem_ofPred_eq, Prod.mk_add_mk] at hs ht ⊢
  obtain ⟨ha, hx⟩ := hs
  obtain ⟨hb, hy⟩ := ht
  rintro ⟨hab, hxy⟩
  have h2 := two_ne
  -- key facts
  have key1 : a ^ 2 + a * b + b ^ 2 ≠ 0 := by
    intro h0
    apply noroot (a / b)
    field_simp
    linear_combination h0
  have key2 : a * b ≠ 0 := mul_ne_zero ha hb
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
  · apply key2; apply mul_left_cancel₀ h2; linear_combination -h
  · apply key1; apply mul_left_cancel₀ h2; linear_combination h
  · apply hb; apply mul_left_cancel₀ (mul_ne_zero h2 hab); linear_combination -h
  · apply ha; apply mul_left_cancel₀ (mul_ne_zero h2 hab); linear_combination h
  · apply ha; apply mul_left_cancel₀ (mul_ne_zero h2 hab); linear_combination -h
  · apply hb; apply mul_left_cancel₀ (mul_ne_zero h2 hab); linear_combination h
  · apply key1; apply mul_left_cancel₀ h2; linear_combination -h
  · apply key2; apply mul_left_cancel₀ h2; linear_combination h

theorem Dset_sub (d : Lam) (hd : d ∈ Dset) : ∃ s ∈ Sset, ∃ t ∈ Sset, s + t = d := by
  obtain ⟨u, v⟩ := d
  simp only [Dset, Set.mem_ofPred_eq] at hd
  obtain ⟨hu, h1, h2⟩ := hd
  have h2' := two_ne
  refine ⟨((u + v / u) / 2, ((u + v / u) / 2) ^ 2), ⟨?_, Or.inl rfl⟩,
    ((u - v / u) / 2, -((u - v / u) / 2) ^ 2), ⟨?_, Or.inr rfl⟩, ?_⟩
  · intro h0
    apply h2
    field_simp at h0
    linear_combination h0
  · intro h0
    apply h1
    field_simp at h0
    linear_combination -h0
  · ext
    · simp only [Prod.mk_add_mk]; field_simp; ring
    · simp only [Prod.mk_add_mk]; field_simp; ring

abbrev VS (h : ℕ) : Type := Fin 14 ⊕ Fin h
abbrev VT : Type := Fin 13 ⊕ Fin (P * P)
abbrev Mod (h : ℕ) : Type := VS h ⊕ VT ⊕ (VS h × VT)
abbrev Vtx (h : ℕ) : Type := Fin 7 × Mod h

noncomputable def lab : Fin (P * P) ≃ Lam :=
  Fintype.equivOfCardEq (by simp [ZMod.card])

def Zadj : VT → VT → Prop
  | Sum.inr c, Sum.inr d => lab c - lab d ∈ Sset
  | _, _ => False

def modAdj (h : ℕ) : Mod h → Mod h → Prop
  | Sum.inl x, Sum.inl x' => (joinG 14 h).Adj x x'
  | Sum.inr (Sum.inl y), Sum.inr (Sum.inl y') => (joinG 13 (P * P)).Adj y y'
  | Sum.inl x, Sum.inr (Sum.inr a) => x = a.1
  | Sum.inr (Sum.inr a), Sum.inl x => x = a.1
  | Sum.inr (Sum.inl y), Sum.inr (Sum.inr a) => y = a.2
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inl y) => y = a.2
  | _, _ => False

def crossAdj (h : ℕ) : Mod h → Mod h → Prop
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => ¬ Zadj a.2 b.2
  | _, _ => False

def G (h : ℕ) : SimpleGraph (Vtx h) where
  Adj u v := (u.1 = v.1 ∧ modAdj h u.2 v.2) ∨ (u.1 ≠ v.1 ∧ crossAdj h u.2 v.2)
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1.symm, ?_⟩
      rcases u with x | y | a <;> rcases v with x' | y' | b <;>
        simp only [modAdj] at h2 ⊢
      · exact h2.symm
      · exact h2
      · exact h2.symm
      · exact h2
      · exact h2
      · exact h2
    · refine Or.inr ⟨fun e => h1 e.symm, ?_⟩
      rcases u with x | y | a <;> rcases v with x' | y' | b <;>
        simp only [crossAdj] at h2 ⊢
      rcases a with ⟨ax, ay⟩
      rcases b with ⟨bx, by'⟩
      rcases ay with ay | ay <;> rcases by' with by' | by' <;> simp only [Zadj] at h2 ⊢ <;>
        first
          | exact fun hz => hz
          | (intro hz
             apply h2
             have := Sset_neg hz
             simpa using this)⟩
  loopless := ⟨by
    rintro ⟨i, u⟩ hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases u with x | y | a <;> simp only [modAdj] at h2
      · exact (joinG 14 h).loopless.irrefl _ h2
      · exact (joinG 13 (P * P)).loopless.irrefl _ h2
    · exact h1 rfl⟩


/-- active vertex with arbitrary coordinates -/
def actv (h : ℕ) (i : Fin 7) (x : VS h) (y : VT) : Vtx h := (i, Sum.inr (Sum.inr (x, y)))
def sv (h : ℕ) (i : Fin 7) (x : VS h) : Vtx h := (i, Sum.inl x)
def tv (h : ℕ) (i : Fin 7) (y : VT) : Vtx h := (i, Sum.inr (Sum.inl y))

theorem adj_sv_sv {h : ℕ} (i : Fin 7) {x x' : VS h} (hx : (joinG 14 h).Adj x x') :
    (G h).Adj (sv h i x) (sv h i x') := Or.inl ⟨rfl, hx⟩
theorem adj_tv_tv {h : ℕ} (i : Fin 7) {y y' : VT} (hy : (joinG 13 (P * P)).Adj y y') :
    (G h).Adj (tv h i y) (tv h i y') := Or.inl ⟨rfl, hy⟩
theorem adj_sv_act {h : ℕ} (i : Fin 7) (x : VS h) (y : VT) :
    (G h).Adj (sv h i x) (actv h i x y) := Or.inl ⟨rfl, rfl⟩
theorem adj_tv_act {h : ℕ} (i : Fin 7) (x : VS h) (y : VT) :
    (G h).Adj (tv h i y) (actv h i x y) := Or.inl ⟨rfl, rfl⟩
theorem adj_act_act {h : ℕ} {i j : Fin 7} (hij : i ≠ j) (x x' : VS h) {y y' : VT}
    (hz : ¬ Zadj y y') : (G h).Adj (actv h i x y) (actv h j x' y') := Or.inr ⟨hij, hz⟩

/-- LB1: the S-part of every module uses all 17 colours. -/
theorem lb1 {h : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (c : (G h).Coloring (Fin 17)) (i : Fin 7)
    (α : Fin 17) : ∃ x : VS h, c (sv h i x) = α := by
  by_contra hno
  push Not at hno
  let c' : (joinG 14 h).Coloring (Fin 17) :=
    Coloring.mk (fun x => c (sv h i x)) (fun {x x'} hx => c.valid (adj_sv_sv i hx))
  have := joinG_card (by omega) hodd c' (Finset.univ.erase α)
    (fun v => Finset.mem_erase.mpr ⟨hno v, Finset.mem_univ _⟩)
  simp at this

/-- LB2: the T-part of a module cannot avoid two colours. -/
theorem lb2 {h : ℕ} (c : (G h).Coloring (Fin 17)) (i : Fin 7)
    (α β : Fin 17) (hαβ : α ≠ β) : ∃ y : VT, c (tv h i y) = α ∨ c (tv h i y) = β := by
  by_contra hno
  push Not at hno
  let c' : (joinG 13 (P * P)).Coloring (Fin 17) :=
    Coloring.mk (fun y => c (tv h i y)) (fun {y y'} hy => c.valid (adj_tv_tv i hy))
  have hodd : Odd (P * P) := by decide
  have := joinG_card (by norm_num) hodd c' ((Finset.univ.erase α).erase β)
    (fun v => Finset.mem_erase.mpr ⟨(hno v).2, Finset.mem_erase.mpr ⟨(hno v).1, Finset.mem_univ _⟩⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hαβ.symm, Finset.mem_univ _⟩)] at this
  simp at this

/-- LB5: the active set of a module uses a colour outside any given pair. -/
theorem lb5 {h : ℕ} (hodd : Odd h) (h3 : 3 ≤ h) (c : (G h).Coloring (Fin 17)) (i : Fin 7)
    (α β : Fin 17) (hαβ : α ≠ β) :
    ∃ x y, c (actv h i x y) ≠ α ∧ c (actv h i x y) ≠ β := by
  by_contra hno
  push Not at hno
  obtain ⟨xa, hxa⟩ := lb1 hodd h3 c i α
  obtain ⟨xb, hxb⟩ := lb1 hodd h3 c i β
  obtain ⟨y, hy⟩ := lb2 c i α β hαβ
  -- row of xa is all β, row of xb is all α
  have h1 : c (actv h i xa y) = β := by
    by_contra hne
    have := hno xa y
    by_cases hα : c (actv h i xa y) = α
    · exact c.valid (adj_sv_act i xa y) (hxa.trans hα.symm)
    · exact hne (this hα)
  have h2 : c (actv h i xb y) = α := by
    by_contra hne
    by_cases hα : c (actv h i xb y) = α
    · exact hne hα
    · exact c.valid (adj_sv_act i xb y) (hxb.trans (hno xb y hα).symm)
  rcases hy with hy | hy
  · exact c.valid (adj_tv_act i xb y) (hy.trans h2.symm)
  · exact c.valid (adj_tv_act i xa y) (hy.trans h1.symm)


/-- the two branches of `Sset` as a function on `ZMod P × Bool` -/
def branch (q : ZMod P × Bool) : Lam := (q.1, if q.2 then q.1 ^ 2 else -q.1 ^ 2)

set_option maxRecDepth 100000 in
theorem Sset_card_le : ∃ F : Finset Lam, F.card ≤ 2 * P ∧ ∀ s ∈ Sset, s ∈ F := by
  classical
  refine ⟨(Finset.univ : Finset (ZMod P × Bool)).image branch, ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    omega
  · intro s hs
    have hs2 : s.2 = s.1 ^ 2 ∨ s.2 = -s.1 ^ 2 := hs.2
    cases hs2 with
    | inl hb =>
      have h1 : branch (s.1, true) = s := by
        unfold branch
        exact Prod.ext rfl (by simpa using hb.symm)
      rw [← h1]
      exact Finset.mem_image_of_mem branch (Finset.mem_univ _)
    | inr hb =>
      have h1 : branch (s.1, false) = s := by
        unfold branch
        exact Prod.ext rfl (by simpa using hb.symm)
      rw [← h1]
      exact Finset.mem_image_of_mem branch (Finset.mem_univ _)

/-- LB3: a colour that is popular in a row. -/
theorem lb3 {h : ℕ} (c : (G h).Coloring (Fin 17)) (i : Fin 7) (x : VS h) :
    ∃ β, β ≠ c (sv h i x) ∧
      2 * P < (Finset.univ.filter (fun y : VT => c (actv h i x y) = β)).card := by
  classical
  have hmaps : ∀ y ∈ (Finset.univ : Finset VT),
      c (actv h i x y) ∈ (Finset.univ : Finset (Fin 17)).erase (c (sv h i x)) := by
    intro y _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    exact fun e => c.valid (adj_sv_act i x y) e.symm
  have hcard : ((Finset.univ : Finset (Fin 17)).erase (c (sv h i x))).card * (2 * P)
      < (Finset.univ : Finset VT).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum]
    norm_num
  obtain ⟨β, hβ, hlt⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  exact ⟨β, (Finset.mem_erase.mp hβ).1, hlt⟩

/-- LB4: a colour that is popular in a row of part `i` does not occur on the active set of
another part. -/
theorem lb4 {h : ℕ} (c : (G h).Coloring (Fin 17)) {i j : Fin 7} (hij : i ≠ j) (x : VS h)
    (β : Fin 17)
    (hpop : 2 * P < (Finset.univ.filter (fun y : VT => c (actv h i x y) = β)).card)
    (x' : VS h) (y' : VT) : c (actv h j x' y') ≠ β := by
  classical
  intro hβ
  obtain ⟨F, hF, hSF⟩ := Sset_card_le
  have key : ∀ y, c (actv h i x y) = β → Zadj y y' := by
    intro y hy
    by_contra hz
    exact c.valid (adj_act_act hij x x' hz) (hy.trans hβ.symm)
  have hle : (Finset.univ.filter (fun y : VT => c (actv h i x y) = β)).card ≤ F.card := by
    rcases y' with y' | d'
    · -- no vertex can be Z-adjacent to a clique vertex
      have hempty : Finset.univ.filter (fun y : VT => c (actv h i x y) = β) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        have := key y (Finset.mem_filter.mp hy).2
        rcases y with y | d <;> simp [Zadj] at this
      rw [hempty]; simp
    · refine Finset.card_le_card_of_injOn
        (fun y => (match y with | Sum.inr d => lab d | Sum.inl _ => 0) - lab d') ?_ ?_
      · intro y hy
        have := key y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        rcases y with y | d
        · simp [Zadj] at this
        · exact Finset.mem_coe.mpr (hSF _ this)
      · intro y hy z hz hyz
        have hy' := key y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        have hz' := key z (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
        rcases y with y | d
        · simp [Zadj] at hy'
        · rcases z with z | e
          · simp [Zadj] at hz'
          · simp only [sub_left_inj] at hyz
            rw [lab.injective hyz]
  omega

/-- Z-adjacency of three T-vertices pairwise is impossible (the pattern is triangle-free). -/
theorem Zadj_triangle (y1 y2 y3 : VT) (h12 : Zadj y1 y2) (h23 : Zadj y2 y3) (h13 : Zadj y1 y3) :
    False := by
  rcases y1 with y1 | d1
  · simp [Zadj] at h12
  rcases y2 with y2 | d2
  · simp [Zadj] at h12
  rcases y3 with y3 | d3
  · simp [Zadj] at h23
  have e : (lab d1 - lab d2) + (lab d2 - lab d3) = lab d1 - lab d3 := by abel
  exact Sset_sumfree h12 h23 (e ▸ h13)

/-- lower bound -/
theorem not_colorable (h : ℕ) (hodd : Odd h) (h3 : 3 ≤ h) : ¬ (G h).Colorable 17 := by
  classical
  rintro ⟨c⟩
  -- two popular colours in every part
  have hpop : ∀ i : Fin 7, ∃ α β : Fin 17, α ≠ β ∧
      (∃ x, 2 * P < (Finset.univ.filter (fun y : VT => c (actv h i x y) = α)).card) ∧
      (∃ x, 2 * P < (Finset.univ.filter (fun y : VT => c (actv h i x y) = β)).card) := by
    intro i
    obtain ⟨x0, -⟩ := lb1 hodd h3 c i 0
    obtain ⟨α, -, hαpop⟩ := lb3 c i x0
    obtain ⟨x1, hx1⟩ := lb1 hodd h3 c i α
    obtain ⟨β, hβ, hβpop⟩ := lb3 c i x1
    rw [hx1] at hβ
    exact ⟨α, β, hβ.symm, ⟨x0, hαpop⟩, ⟨x1, hβpop⟩⟩
  choose α β hαβ hα hβ using hpop
  -- a popular colour of part i does not occur on the active set of another part
  have priv : ∀ i j, i ≠ j → ∀ x y, c (actv h j x y) ≠ α i ∧ c (actv h j x y) ≠ β i := by
    intro i j hij x y
    obtain ⟨x0, h0⟩ := hα i
    obtain ⟨x1, h1⟩ := hβ i
    exact ⟨lb4 c hij x0 (α i) h0 x y, lb4 c hij x1 (β i) h1 x y⟩
  -- but it does occur in its own part
  have occα : ∀ i, ∃ x y, c (actv h i x y) = α i := by
    intro i
    obtain ⟨x0, h0⟩ := hα i
    have hpos : 0 < (Finset.univ.filter (fun y : VT => c (actv h i x0 y) = α i)).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨x0, y, (Finset.mem_filter.mp hy).2⟩
  have occβ : ∀ i, ∃ x y, c (actv h i x y) = β i := by
    intro i
    obtain ⟨x1, h1⟩ := hβ i
    have hpos : 0 < (Finset.univ.filter (fun y : VT => c (actv h i x1 y) = β i)).card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    exact ⟨x1, y, (Finset.mem_filter.mp hy).2⟩
  -- a third colour in every part
  have hthird : ∀ i, ∃ x y, c (actv h i x y) ≠ α i ∧ c (actv h i x y) ≠ β i :=
    fun i => lb5 hodd h3 c i (α i) (β i) (hαβ i)
  choose ux uy hu1 hu2 using hthird
  let γ : Fin 7 → Fin 17 := fun i => c (actv h i (ux i) (uy i))
  let ab : Fin 7 × Bool → Fin 17 := fun q => if q.2 then α q.1 else β q.1
  have hab_inj : Function.Injective ab := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ he
    by_cases hij : i = j
    · subst hij
      cases b <;> cases b' <;> simp only [ab, if_true, Bool.false_eq_true, if_false] at he
      · rfl
      · exact ((hαβ i) he.symm).elim
      · exact ((hαβ i) he).elim
      · rfl
    · exfalso
      cases b <;> cases b' <;> simp only [ab, if_true, Bool.false_eq_true, if_false] at he
      · obtain ⟨x, y, hxy⟩ := occβ i
        exact (priv j i (Ne.symm hij) x y).2 (hxy.trans he)
      · obtain ⟨x, y, hxy⟩ := occβ i
        exact (priv j i (Ne.symm hij) x y).1 (hxy.trans he)
      · obtain ⟨x, y, hxy⟩ := occα i
        exact (priv j i (Ne.symm hij) x y).2 (hxy.trans he)
      · obtain ⟨x, y, hxy⟩ := occα i
        exact (priv j i (Ne.symm hij) x y).1 (hxy.trans he)
  -- γ avoids the 14 popular colours
  have hγ : ∀ i, γ i ∈ (Finset.univ : Finset (Fin 17)) \ (Finset.univ.image ab) := by
    intro i
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    obtain ⟨⟨j, b⟩, -, hjb⟩ := Finset.mem_image.mp hmem
    by_cases hij : j = i
    · subst hij
      cases b <;> simp only [ab, if_true, Bool.false_eq_true, if_false] at hjb
      · exact hu2 j hjb.symm
      · exact hu1 j hjb.symm
    · cases b <;> simp only [ab, if_true, Bool.false_eq_true, if_false] at hjb
      · exact (priv j i hij (ux i) (uy i)).2 hjb.symm
      · exact (priv j i hij (ux i) (uy i)).1 hjb.symm
  have hcard3 : ((Finset.univ : Finset (Fin 17)) \ (Finset.univ.image ab)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hab_inj]
    simp
  -- pigeonhole: three parts share their third colour
  obtain ⟨g, -, hg⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin 7))) (f := γ) (n := 2) (fun i _ => hγ i)
    (by rw [hcard3]; simp)
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp hg
  have ei : γ i = g := (Finset.mem_filter.mp hi).2
  have ej : γ j = g := (Finset.mem_filter.mp hj).2
  have ek : γ k = g := (Finset.mem_filter.mp hk).2
  have z : ∀ a b : Fin 7, a ≠ b → γ a = γ b → Zadj (uy a) (uy b) := by
    intro a b hne he
    by_contra hz
    exact c.valid (adj_act_act hne (ux a) (ux b) hz) he
  exact Zadj_triangle (uy i) (uy j) (uy k) (z i j hij (ei.trans ej.symm))
    (z j k hjk (ej.trans ek.symm)) (z i k hik (ei.trans ek.symm))

/-- the active vertex of part `i` in cell (cycle vertex `a` of S, cycle vertex `c` of T) -/
def act (h : ℕ) (i : Fin 7) (a : Fin h) (c : Fin (P * P)) : Vtx h :=
  (i, Sum.inr (Sum.inr (Sum.inr a, Sum.inr c)))


/-- the palette: two private colours for each of the 7 modules and 3 spare colours -/
abbrev Col : Type := (Fin 7 × Bool) ⊕ Fin 3

theorem Col_card : Fintype.card Col = 17 := by
  simp [Col]

/-- `n` distinct colours outside a given set `F` of colours, if `n + |F| ≤ 17` -/
theorem pool (F : Finset Col) (n : ℕ) (hn : n + F.card ≤ 17) :
    ∃ ι : Fin n → Col, Function.Injective ι ∧ ∀ k, ι k ∉ F := by
  classical
  have hcard : Fintype.card (Fin n) ≤ Fintype.card {x : Col // x ∉ F} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Col_card, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨fun k => (e k).1, fun a b hab => e.injective (Subtype.ext hab), fun k => (e k).2⟩

/-- Colouring of one module `m` with special cell `(x0, y0)`: proper on the module, every active
vertex gets one of the two private colours of `m`, except the special cell, which gets the spare
colour `g`. -/
theorem module_col (h : ℕ) (hodd : Odd h) (m : Fin 7) (x0 : Fin h) (y0 : Fin (P * P))
    (g : Fin 3) :
    ∃ cm : Mod h → Col,
      (∀ u v, modAdj h u v → cm u ≠ cm v) ∧
      (∀ a : VS h × VT, (∃ b, cm (Sum.inr (Sum.inr a)) = Sum.inl (m, b)) ∨
        (a = (Sum.inr x0, Sum.inr y0) ∧ cm (Sum.inr (Sum.inr a)) = Sum.inr g)) := by
  classical
  have hPodd : Odd (P * P) := by decide
  obtain ⟨ιS, hιS, hιS'⟩ := pool {Sum.inl (m, true)} 16 (by simp)
  obtain ⟨ιT, hιT, hιT'⟩ := pool {Sum.inl (m, true), Sum.inl (m, false)} 15 (by
    rw [Finset.card_pair (by simp)])
  obtain ⟨cS, hS1, hS2⟩ := joinG_coloring (a := 14) hodd x0 (Sum.inl (m, true)) ιS hιS
    (fun i => by simpa using hιS' i)
  obtain ⟨cT, hT1, hT2⟩ := joinG_coloring (a := 13) hPodd y0 (Sum.inl (m, false)) ιT hιT
    (fun i => by have := hιT' i; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this.2)
  have hS3 : ∀ v, v ≠ Sum.inr x0 → cS v ≠ Sum.inl (m, true) := by
    intro v hv
    obtain ⟨k, hk⟩ := hS2 v hv
    rw [hk]; simpa using hιS' k
  have hT3 : ∀ v, v ≠ Sum.inr y0 → cT v ≠ Sum.inl (m, true) ∧ cT v ≠ Sum.inl (m, false) := by
    intro v hv
    obtain ⟨k, hk⟩ := hT2 v hv
    rw [hk]
    have := hιT' k
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this
  let cm : Mod h → Col := fun u => match u with
    | Sum.inl x => cS x
    | Sum.inr (Sum.inl y) => cT y
    | Sum.inr (Sum.inr a) =>
        if a.1 = Sum.inr x0 then (if a.2 = Sum.inr y0 then Sum.inr g else Sum.inl (m, false))
        else Sum.inl (m, true)
  have hSA : ∀ b : VS h × VT, cS b.1 ≠ cm (Sum.inr (Sum.inr b)) := by
    intro b
    show cS b.1 ≠ (if b.1 = Sum.inr x0 then (if b.2 = Sum.inr y0 then Sum.inr g
      else Sum.inl (m, false)) else Sum.inl (m, true))
    by_cases hx : b.1 = Sum.inr x0
    · rw [if_pos hx, hx, hS1]
      by_cases hy : b.2 = Sum.inr y0
      · rw [if_pos hy]; simp
      · rw [if_neg hy]; simp
    · rw [if_neg hx]
      exact hS3 _ hx
  have hTA : ∀ b : VS h × VT, cT b.2 ≠ cm (Sum.inr (Sum.inr b)) := by
    intro b
    show cT b.2 ≠ (if b.1 = Sum.inr x0 then (if b.2 = Sum.inr y0 then Sum.inr g
      else Sum.inl (m, false)) else Sum.inl (m, true))
    by_cases hy : b.2 = Sum.inr y0
    · rw [if_pos hy, hy, hT1]
      by_cases hx : b.1 = Sum.inr x0
      · rw [if_pos hx]; simp
      · rw [if_neg hx]; simp
    · rw [if_neg hy]
      by_cases hx : b.1 = Sum.inr x0
      · rw [if_pos hx]; exact (hT3 _ hy).2
      · rw [if_neg hx]; exact (hT3 _ hy).1
  refine ⟨cm, ?_, ?_⟩
  · rintro (x | y | a) (x' | y' | b) hadj <;> simp only [modAdj] at hadj
    · exact cS.valid hadj
    · subst hadj; exact hSA b
    · exact cT.valid hadj
    · subst hadj; exact hTA b
    · subst hadj; exact fun e => hSA a e.symm
    · subst hadj; exact fun e => hTA a e.symm
  · intro a
    show (∃ b, (if a.1 = Sum.inr x0 then (if a.2 = Sum.inr y0 then Sum.inr g
      else Sum.inl (m, false)) else Sum.inl (m, true)) = Sum.inl (m, b)) ∨
      (a = (Sum.inr x0, Sum.inr y0) ∧ (if a.1 = Sum.inr x0 then (if a.2 = Sum.inr y0 then Sum.inr g
      else Sum.inl (m, false)) else Sum.inl (m, true)) = Sum.inr g)
    by_cases hx : a.1 = Sum.inr x0
    · by_cases hy : a.2 = Sum.inr y0
      · right
        rw [if_pos hx, if_pos hy]
        exact ⟨Prod.ext hx hy, rfl⟩
      · left
        rw [if_pos hx, if_neg hy]
        exact ⟨false, rfl⟩
    · left
      rw [if_neg hx]
      exact ⟨true, rfl⟩

/-- Colouring of all of `G h` from special cells `(xs m, ys m)` and classes `cls m`: the only
monochromatic edges join the special cells of two different modules of the same class. -/
theorem col_general (h : ℕ) (hodd : Odd h) (xs : Fin 7 → Fin h) (ys : Fin 7 → Fin (P * P))
    (cls : Fin 7 → Fin 3) :
    ∃ col : Vtx h → Col, ∀ u v, (G h).Adj u v → col u = col v →
      ∃ m m', m ≠ m' ∧ cls m = cls m' ∧ u = act h m (xs m) (ys m) ∧
        v = act h m' (xs m') (ys m') := by
  choose cm hcm1 hcm2 using fun m => module_col h hodd m (xs m) (ys m) (cls m)
  refine ⟨fun u => cm u.1 u.2, ?_⟩
  rintro ⟨m, u⟩ ⟨m', v⟩ hadj hcol
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1
    subst h1
    exact (hcm1 m u v h2 hcol).elim
  · simp only at h1 hcol
    rcases u with x | y | a <;> rcases v with x' | y' | b <;> simp only [crossAdj] at h2
    rcases hcm2 m a with ⟨b1, hb1⟩ | ⟨ha, hga⟩ <;> rcases hcm2 m' b with ⟨b2, hb2⟩ | ⟨hb, hgb⟩
    · exfalso
      rw [hb1, hb2] at hcol
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hcol
      exact h1 hcol.1
    · exfalso
      rw [hb1, hgb] at hcol
      simp at hcol
    · exfalso
      rw [hga, hb2] at hcol
      simp at hcol
    · rw [hga, hgb] at hcol
      refine ⟨m, m', h1, Sum.inr_injective hcol, ?_, ?_⟩
      · rw [ha]; rfl
      · rw [hb]; rfl


/-- the spare colour (class) of the module in position `p` -/
def clsv : Fin 7 → Fin 3 := ![0, 0, 0, 1, 1, 2, 2]

/-- the label of the special cell of the module in position `p`; positions 0 and 1 carry the
endpoints of the deleted edge, position 2 a common pattern-neighbour of both -/
def Lv (c0 c1 s : Lam) : Fin 7 → Lam := ![c0, c1, c1 + s, 0, (1, 1), 0, (1, 1)]

theorem pairs_dec : ∀ p q : Fin 7, p ≠ q → clsv p = clsv q →
    (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨
    (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) ∨ (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 3) ∨
    (p = 5 ∧ q = 6) ∨ (p = 6 ∧ q = 5) := by decide

theorem one_one_mem : ((1, 1) : Lam) ∈ Sset := ⟨by decide, Or.inl (by decide)⟩

/-- Two different positions of the same class are either the two ends of the deleted edge or
have labels that differ by an element of `Sset`. -/
theorem classes (c0 c1 s t : Lam) (hs : s ∈ Sset) (ht : t ∈ Sset) (hst : s + t = c0 - c1)
    (p q : Fin 7) (hpq : p ≠ q) (hcls : clsv p = clsv q) :
    (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ Lv c0 c1 s p - Lv c0 c1 s q ∈ Sset := by
  have h11 := one_one_mem
  have hm11 := Sset_neg h11
  have hns := Sset_neg hs
  have hnt := Sset_neg ht
  have e1 : c0 - (c1 + s) = t := by
    rw [← sub_sub, ← hst]; abel
  have e2 : c1 + s - c0 = -t := by
    rw [← e1]; abel
  have e3 : c1 - (c1 + s) = -s := by abel
  have e4 : c1 + s - c1 = s := by abel
  have e5 : (0 : Lam) - (1, 1) = -(1, 1) := by abel
  have e6 : ((1, 1) : Lam) - 0 = (1, 1) := by abel
  rcases pairs_dec p q hpq hcls with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · refine Or.inr (Or.inr ?_)
    show c0 - (c1 + s) ∈ Sset
    rw [e1]; exact ht
  · refine Or.inr (Or.inr ?_)
    show c1 + s - c0 ∈ Sset
    rw [e2]; exact hnt
  · refine Or.inr (Or.inr ?_)
    show c1 - (c1 + s) ∈ Sset
    rw [e3]; exact hns
  · refine Or.inr (Or.inr ?_)
    show c1 + s - c1 ∈ Sset
    rw [e4]; exact hs
  · refine Or.inr (Or.inr ?_)
    show (0 : Lam) - (1, 1) ∈ Sset
    rw [e5]; exact hm11
  · refine Or.inr (Or.inr ?_)
    show ((1, 1) : Lam) - 0 ∈ Sset
    rw [e6]; exact h11
  · refine Or.inr (Or.inr ?_)
    show (0 : Lam) - (1, 1) ∈ Sset
    rw [e5]; exact hm11
  · refine Or.inr (Or.inr ?_)
    show ((1, 1) : Lam) - 0 ∈ Sset
    rw [e6]; exact h11

/-- a permutation of the modules that moves `i` to position 0 and `j` to position 1 -/
theorem perm_dec : ∀ i j : Fin 7, i ≠ j →
    ((Equiv.swap i 0).trans (Equiv.swap (Equiv.swap i 0 j) 1)) i = 0 ∧
    ((Equiv.swap i 0).trans (Equiv.swap (Equiv.swap i 0 j) 1)) j = 1 := by decide

/-- The edge between the active cells `(a, c)` of module `i` and `(a', c')` of module `j` is an
edge of `G h`, and deleting it makes `G h` 17-colourable, whenever the labels of `c` and `c'`
differ by an element of `Dset`. -/
theorem critical_edge (h : ℕ) (hodd : Odd h) (i j : Fin 7) (hij : i ≠ j)
    (a a' : Fin h) (c c' : Fin (P * P)) (hd : lab c - lab c' ∈ Dset) :
    (G h).Adj (act h i a c) (act h j a' c') ∧
    ((G h).deleteEdges {s(act h i a c, act h j a' c')}).Colorable 17 := by
  classical
  have hadj : (G h).Adj (act h i a c) (act h j a' c') := by
    refine Or.inr ⟨hij, ?_⟩
    show ¬ (lab c - lab c' ∈ Sset)
    rintro ⟨-, h2 | h2⟩
    · exact hd.2.1 h2
    · exact hd.2.2 h2
  refine ⟨hadj, ?_⟩
  obtain ⟨s, hs, t, ht, hst⟩ := Dset_sub _ hd
  obtain ⟨hσi, hσj⟩ := perm_dec i j hij
  generalize (Equiv.swap i 0).trans (Equiv.swap (Equiv.swap i 0 j) 1) = σ at hσi hσj
  obtain ⟨col, hcol⟩ := col_general h hodd
    (fun m => (![a, a', a, a, a, a, a] : Fin 7 → Fin h) (σ m))
    (fun m => lab.symm (Lv (lab c) (lab c') s (σ m))) (fun m => clsv (σ m))
  suffices hc : Nonempty (((G h).deleteEdges {s(act h i a c, act h j a' c')}).Coloring Col) by
    obtain ⟨cc⟩ := hc
    have := cc.colorable
    rwa [Col_card] at this
  refine ⟨Coloring.mk col ?_⟩
  intro u v huv heq
  rw [deleteEdges_adj] at huv
  obtain ⟨m, m', hne, hcls, rfl, rfl⟩ := hcol u v huv.1 heq
  have hσne : σ m ≠ σ m' := fun e => hne (σ.injective e)
  rcases classes (lab c) (lab c') s t hs ht hst (σ m) (σ m') hσne hcls with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
  · have hm : m = i := σ.injective (h1.trans hσi.symm)
    have hm' : m' = j := σ.injective (h2.trans hσj.symm)
    subst hm; subst hm'
    apply huv.2
    simp only [hσi, hσj, Lv, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.symm_apply_apply]
    exact Set.mem_singleton _
  · have hm : m = j := σ.injective (h1.trans hσj.symm)
    have hm' : m' = i := σ.injective (h2.trans hσi.symm)
    subst hm; subst hm'
    apply huv.2
    simp only [hσi, hσj, Lv, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.symm_apply_apply]
    rw [Sym2.eq_swap]
    exact Set.mem_singleton _
  · rcases huv.1 with ⟨e1, -⟩ | ⟨-, hz⟩
    · exact hne e1
    · apply hz
      show lab (lab.symm _) - lab (lab.symm _) ∈ Sset
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact h3


theorem act_inj {h : ℕ} {i j : Fin 7} {a a' : Fin h} {c c' : Fin (P * P)}
    (e : act h i a c = act h j a' c') : i = j ∧ a = a' ∧ c = c' := by
  simp only [act, Prod.mk.injEq, Sum.inr.injEq] at e
  exact e

abbrev Pairs : Type := {p : Fin 7 × Fin 7 // p.1 < p.2}
abbrev DS : Type := {d : Lam // d ∈ Dset}
abbrev Idx (h : ℕ) : Type := Pairs × (Fin h × Fin h) × (Lam × DS)

/-- the critical edge with index `x` -/
noncomputable def edgeOf (h : ℕ) (x : Idx h) : Sym2 (Vtx h) :=
  s(act h x.1.1.1 x.2.1.1 (lab.symm (x.2.2.1 + x.2.2.2.1)),
    act h x.1.1.2 x.2.1.2 (lab.symm x.2.2.1))

/-- different indices give different edges -/
theorem edgeOf_inj (h : ℕ) : Function.Injective (edgeOf h) := by
  rintro ⟨⟨⟨i, j⟩, hij⟩, ⟨a, a'⟩, l, ⟨d, hd⟩⟩ ⟨⟨⟨i2, j2⟩, hij2⟩, ⟨a2, a2'⟩, l2, ⟨d2, hd2⟩⟩ e
  simp only [edgeOf, Sym2.eq_iff] at e
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · obtain ⟨rfl, rfl, e1c⟩ := act_inj e1
    obtain ⟨rfl, rfl, e2c⟩ := act_inj e2
    have hl : l = l2 := lab.symm.injective e2c
    subst hl
    have hd' : d = d2 := add_left_cancel (lab.symm.injective e1c)
    subst hd'
    rfl
  · exfalso
    obtain ⟨h1, -, -⟩ := act_inj e1
    obtain ⟨h2, -, -⟩ := act_inj e2
    simp only at hij hij2
    rw [h1, h2] at hij
    exact lt_asymm hij hij2

/-- the complement of `Dset` has at most `3 * P` elements -/
theorem Dset_compl_card : ∃ F : Finset Lam, F.card ≤ 3 * P ∧ ∀ d : Lam, d ∉ Dset → d ∈ F := by
  classical
  refine ⟨(Finset.univ.image (fun x : ZMod P => ((0, x) : Lam)) ∪
      Finset.univ.image (fun x : ZMod P => ((x, x ^ 2) : Lam))) ∪
      Finset.univ.image (fun x : ZMod P => ((x, -x ^ 2) : Lam)), ?_, ?_⟩
  · have hc : (Finset.univ : Finset (ZMod P)).card = P := by rw [Finset.card_univ, ZMod.card]
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (ZMod P)))
      (f := fun x : ZMod P => ((0, x) : Lam))
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (ZMod P)))
      (f := fun x : ZMod P => ((x, x ^ 2) : Lam))
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (ZMod P)))
      (f := fun x : ZMod P => ((x, -x ^ 2) : Lam))
    have u1 := Finset.card_union_le
      (Finset.univ.image (fun x : ZMod P => ((0, x) : Lam)) ∪
        Finset.univ.image (fun x : ZMod P => ((x, x ^ 2) : Lam)))
      (Finset.univ.image (fun x : ZMod P => ((x, -x ^ 2) : Lam)))
    have u2 := Finset.card_union_le
      (Finset.univ.image (fun x : ZMod P => ((0, x) : Lam)))
      (Finset.univ.image (fun x : ZMod P => ((x, x ^ 2) : Lam)))
    rw [hc] at h1 h2 h3
    omega
  · intro d hd
    by_cases h0 : d.1 = 0
    · refine Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨d.2, Finset.mem_univ _, ?_⟩))
      exact Prod.ext h0.symm rfl
    by_cases h1 : d.2 = d.1 ^ 2
    · refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨d.1, Finset.mem_univ _, ?_⟩))
      exact Prod.ext rfl h1.symm
    by_cases h2 : d.2 = -d.1 ^ 2
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d.1, Finset.mem_univ _, ?_⟩)
      exact Prod.ext rfl h2.symm
    exact (hd ⟨h0, h1, h2⟩).elim

theorem PP : P * P = 66049 := by norm_num

theorem Lam_card : Fintype.card Lam = 66049 := by
  rw [Fintype.card_prod, ZMod.card, PP]

set_option maxRecDepth 100000 in
/-- `Dset` has at least `P * P - 3 * P = 65278` elements -/
theorem DS_card : 65278 ≤ Nat.card DS := by
  classical
  obtain ⟨F, hF, hsub⟩ := Dset_compl_card
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Lam))
    (fun d => d ∈ Dset)
  have h2 : (Finset.univ.filter (fun d : Lam => ¬ d ∈ Dset)).card ≤ F.card := by
    apply Finset.card_le_card
    intro d hd
    rw [Finset.mem_filter] at hd
    exact hsub d hd.2
  have h3 : (Finset.univ : Finset Lam).card = 66049 := Finset.card_univ.trans Lam_card
  have h4 : 3 * P = 771 := by norm_num
  omega

theorem Pairs_card : Nat.card Pairs = 21 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem Idx_card (h : ℕ) : Nat.card (Idx h) = 21 * (h * h * (66049 * Nat.card DS)) := by
  have hL : Nat.card Lam = 66049 := by
    rw [Nat.card_prod, Nat.card_zmod, PP]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Pairs_card, hL,
    Nat.card_eq_fintype_card (α := Fin h), Fintype.card_fin]

/-- a graph on `n` vertices has at most `n * n` edges -/
theorem edge_le (n : ℕ) (G' : SimpleGraph (Fin n)) : G'.edgeSet.ncard ≤ n * n := by
  have h1 : G'.edgeSet.ncard ≤ Nat.card (Sym2 (Fin n)) := Set.ncard_le_card _
  rw [Nat.card_eq_fintype_card, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel] at h1
  have h2 : (n + 1) * n / 2 ≤ n * n := by
    apply Nat.div_le_of_le_mul
    nlinarith [Nat.le_mul_self n]
  exact h1.trans h2

/-- the final numerical contradiction: `Ecard` edges on `n` vertices, where `Ecard` is at least
about `0.423 * N ^ 2` for the vertex bound `N ≥ n`, cannot satisfy `Ecard ≤ 1.001 * (5/12) * n ^ 2` -/
theorem numeric (h Ecard n : ℕ) (hbig : 10001 ≤ h)
    (hE : 21 * (h * h * (66049 * 65278)) ≤ Ecard)
    (hn : n ≤ 7 * ((14 + h) + ((13 + 66049) + (14 + h) * (13 + 66049))))
    (hup : 12000 * Ecard ≤ 5005 * (n * n)) : False := by
  have h2 : 10001 * n ≤ 462441 * 10016 * h := by omega
  have h3 := Nat.mul_le_mul h2 h2
  have hpos : 0 < h * h := by positivity
  nlinarith [h3, hE, hup, hpos]

/-- The conjectured asymptotic fails for `k = 18`. -/
theorem not_three_dvd : ¬ (∀ k : ℕ, 6 ≤ k → 3 ∣ k →
    (fun n : ℕ ↦ (Erdos917.f k n : ℝ)) ~[atTop] Erdos917.conjecturedValue k) := by
  intro H
  have H18 := H 18 (by norm_num) (by norm_num)
  have hlo := H18.isLittleO.def (c := 1 / 1000) (by norm_num)
  rw [Filter.eventually_atTop] at hlo
  obtain ⟨n0, hn0⟩ := hlo
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = 2 * (n0 + 5000) + 1 := ⟨_, rfl⟩
  have hodd : Odd h := ⟨n0 + 5000, hh⟩
  have h3 : 3 ≤ h := by omega
  have hbig : 10001 ≤ h := by omega
  have hn0h : n0 ≤ h := by omega
  have hE : ∀ e ∈ Set.range (edgeOf h),
      e ∈ (G h).edgeSet ∧ ((G h).deleteEdges {e}).Colorable 17 := by
    rintro e ⟨⟨⟨⟨i, j⟩, hij⟩, ⟨a, a'⟩, l, ⟨d, hd⟩⟩, rfl⟩
    exact critical_edge h hodd i j (ne_of_lt hij) a a' (lab.symm (l + d)) (lab.symm l) (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, add_sub_cancel_left]; exact hd)
  obtain ⟨n, hnN, G', hcrit, hcount⟩ :=
    extract (G h) 17 (by norm_num) (not_colorable h hodd h3) _ hE
  have hf : G'.edgeSet.ncard ≤ Erdos917.f 18 n := Erdos917.edgeSet_ncard_le_f hcrit
  have hEcard : (Set.range (edgeOf h)).ncard = 21 * (h * h * (66049 * Nat.card DS)) := by
    rw [Set.ncard_range_of_injective (edgeOf_inj h), Idx_card]
  have hDS := DS_card
  have hN : Fintype.card (Vtx h) =
      7 * ((14 + h) + ((13 + P * P) + (14 + h) * (13 + P * P))) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  rw [hN, PP] at hnN
  have hEbig : 21 * (h * h * (66049 * 65278)) ≤ (Set.range (edgeOf h)).ncard := by
    rw [hEcard]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hDS))
  have hedge := edge_le n G'
  have hnh : h ≤ n := by
    by_contra hlt
    push Not at hlt
    have h1 : n * n < h * h := Nat.mul_self_lt_mul_self hlt
    have h2 : h * h ≤ 21 * (h * h * (66049 * 65278)) := by
      nlinarith [Nat.zero_le (h * h)]
    linarith
  have hfn := hn0 n (hn0h.trans hnh)
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hfn
  have hcv : Erdos917.conjecturedValue 18 n = 5 / 12 * (n : ℝ) ^ 2 := by
    unfold Erdos917.conjecturedValue
    norm_num
  rw [hcv] at hfn
  have hnn : (0 : ℝ) ≤ 5 / 12 * (n : ℝ) ^ 2 := by positivity
  rw [abs_of_nonneg hnn] at hfn
  have hfle : (Erdos917.f 18 n : ℝ) ≤
      5 / 12 * (n : ℝ) ^ 2 + 1 / 1000 * (5 / 12 * (n : ℝ) ^ 2) := by
    have := le_abs_self ((Erdos917.f 18 n : ℝ) - 5 / 12 * (n : ℝ) ^ 2)
    linarith
  have hreal : (12000 : ℝ) * ((Set.range (edgeOf h)).ncard : ℝ) ≤ 5005 * ((n : ℝ) * n) := by
    have h1 : ((Set.range (edgeOf h)).ncard : ℝ) ≤ (Erdos917.f 18 n : ℝ) := by
      exact_mod_cast hcount.trans hf
    nlinarith
  have hnat : 12000 * (Set.range (edgeOf h)).ncard ≤ 5005 * (n * n) := by
    exact_mod_cast hreal
  exact numeric h _ n hbig hEbig hnN hnat

end OMA

theorem OMA.disproof : ¬ (type_of% @Erdos917.erdos_917.variants.three_dvd) :=
  OMA.not_three_dvd
