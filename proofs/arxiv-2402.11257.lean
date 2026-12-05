import OMAStatements.S_arxiv_2402_11257
import Mathlib

/-!
Proof of Conjectures I and II of arXiv:2402.11257 for the unit graph `G = G(ℤ_n ⊕ ℤ_m)`.

Common neighbours: for `a, b ∈ ℤ_k` with `b - a ∈ 2 ℤ_k` there is `t` with `a + t` and `b + t`
both units (Chinese remainder theorem over prime powers; for an odd prime `p` one of
`t = 0, 1, 2` avoids both bad residues, for `p = 2` the element `1 + 2c` is a unit). Hence any two
vertices are at distance at most two when `m`, `n` are odd, and any two vertices whose even
coordinates have the same parity are at distance at most two in the mixed case, where adjacent
vertices have opposite parity; this gives Conjecture I.

Conjecture II: the row space of `H` is the image of `a ↦ (a u + a v)_{uv ∈ E}`. With
`ε = 1` (binary case) or `ε = ±1` by parity (bipartite case), `ε u + ε v = 0` on every edge, the
kernel is spanned by `ε`, so the dimension is `|V| - 1`. A codeword `a u + a v = ε u (f u - f v)`
with `f = a / ε` has weight at least the number of edges leaving a level set of `f`, and every
edge cut has at least `δ` edges (`δ` the minimum degree), because two vertices with no
neighbour across the cut cannot be at distance two, and in the bipartite case each neighbour of
one of them reaches the other side in at most two steps. A row of a vertex of minimum degree has
weight `δ`. The degrees are `φ(n) φ(m) - [2x is a unit]` and the handshake lemma gives the
length.
-/
namespace OMA.P_arxiv_2402_11257

open Finset

section General

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `a` and `y` are at distance at most two. -/
def R2 (a y : V) : Prop := a = y ∨ G.Adj a y ∨ ∃ b, G.Adj a b ∧ G.Adj b y

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma edist_le_two {a y : V} (h : R2 G a y) : G.edist a y ≤ 2 := by
  rcases h with rfl | h | ⟨b, h1, h2⟩
  · simp
  · exact (SimpleGraph.edist_le h.toWalk).trans (by simp)
  · exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 h2.toWalk)).trans (by simp)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma conn_diam {k : ℕ} [Nonempty V] (h : ∀ u v : V, G.edist u v ≤ k) :
    G.Connected ∧ G.diam ≤ k := by
  have hne : ∀ u v : V, G.edist u v ≠ ⊤ := fun u v hh => by
    have := h u v; rw [hh] at this; exact absurd this (by simp)
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun u v =>
    SimpleGraph.edist_ne_top_iff_reachable.1 (hne u v), inferInstance⟩, ?_⟩
  have hd : G.ediam ≤ k := SimpleGraph.ediam_le_iff.2 h
  have hdt : G.ediam ≠ ⊤ := fun hh => by rw [hh] at hd; exact absurd hd (by simp)
  unfold SimpleGraph.diam
  have := ENat.natCast_toNat hdt
  rw [← this] at hd
  exact_mod_cast hd

/-- Number of darts from `S` to its complement. -/
def cut (S : Finset V) : ℕ := ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card

lemma cut_eq_sum (S : Finset V) : cut G S = ∑ u ∈ S, (Sᶜ.filter (G.Adj u)).card := by
  unfold cut
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.card_filter]

lemma cut_compl (S : Finset V) : cut G Sᶜ = cut G S := by
  unfold cut
  refine Finset.card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, compl_compl] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, compl_compl] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _; rfl
  · intro p _; rfl

lemma deg_split (u : V) (S : Finset V) :
    (Sᶜ.filter (G.Adj u)).card + (S.filter (G.Adj u)).card = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Finset.card_filter, Finset.card_filter]
  exact Finset.sum_compl_add_sum S _

lemma inner_le {u : V} {S : Finset V} (hu : u ∈ S) :
    (S.filter (G.Adj u)).card ≤ S.card - 1 := by
  rw [← Finset.card_erase_of_mem hu]
  refine Finset.card_le_card fun w hw => ?_
  simp only [Finset.mem_filter] at hw
  exact Finset.mem_erase.2 ⟨fun h => G.loopless.irrefl u (h ▸ hw.2), hw.1⟩

lemma interior {δ : ℕ} (hdeg : ∀ v, δ ≤ G.degree v) (S : Finset V) (hS : S.Nonempty)
    (hc : cut G S < δ) : ∃ x ∈ S, ∀ a, G.Adj x a → a ∈ S := by
  rw [cut_eq_sum] at hc
  by_cases hs : S.card ≤ δ
  · exfalso
    have hterm : ∀ u ∈ S, δ + 1 - S.card ≤ (Sᶜ.filter (G.Adj u)).card := by
      intro u hu
      have := deg_split G u S; have := inner_le G hu; have := hdeg u
      have := Finset.card_pos.2 ⟨u, hu⟩; omega
    have hsum := Finset.card_nsmul_le_sum S _ _ hterm
    have hpos := hS.card_pos
    have key : δ ≤ S.card * (δ + 1 - S.card) := by
      obtain ⟨k, hk⟩ : ∃ k, δ + 1 - S.card = k + 1 := ⟨δ - S.card, by omega⟩
      obtain ⟨s, hs'⟩ : ∃ s, S.card = s + 1 := ⟨S.card - 1, by omega⟩
      have hδ : δ = s + k + 1 := by omega
      rw [hk, hs', hδ]; nlinarith
    simp only [smul_eq_mul] at hsum
    omega
  · by_contra hno
    push Not at hno
    have hterm : ∀ u ∈ S, 1 ≤ (Sᶜ.filter (G.Adj u)).card := by
      intro u hu
      obtain ⟨a, ha, haS⟩ := hno u hu
      exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_compl.2 haS, ha⟩⟩
    have hsum := Finset.card_nsmul_le_sum S _ _ hterm
    simp only [smul_eq_mul, mul_one] at hsum
    omega

lemma cut_ge {δ : ℕ} (hdeg : ∀ v, δ ≤ G.degree v)
    (hQ : ∀ x y, R2 G x y ∨ ∀ a, G.Adj x a → R2 G a y)
    (S : Finset V) (hS : S.Nonempty) (hT : Sᶜ.Nonempty) : δ ≤ cut G S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hxS, hx⟩ := interior G hdeg S hS hlt
  obtain ⟨y, hyT, hy⟩ := interior G hdeg Sᶜ hT (by rw [cut_compl]; exact hlt)
  have hyS : y ∉ S := Finset.mem_compl.1 hyT
  rcases hQ x y with h | h
  · rcases h with rfl | h | ⟨b, h1, h2⟩
    · exact hyS hxS
    · exact hyS (hx y h)
    · exact Finset.mem_compl.1 (hy b h2.symm) (hx b h1)
  · have hterm : ∀ a ∈ Finset.univ.filter (G.Adj x), 1 ≤ (Sᶜ.filter (G.Adj a)).card := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have haS := hx a ha.2
      rcases h a ha.2 with rfl | h' | ⟨b, h1, h2⟩
      · exact absurd haS hyS
      · exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hyT, h'⟩⟩
      · exact Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hy b h2.symm, h1⟩⟩
    have h1 := Finset.card_nsmul_le_sum _ _ _ hterm
    have hsub : Finset.univ.filter (G.Adj x) ⊆ S := fun a ha =>
      hx a (Finset.mem_filter.1 ha).2
    have h2 := Finset.sum_le_sum_of_subset (f := fun u => (Sᶜ.filter (G.Adj u)).card) hsub
    have hdx : (Finset.univ.filter (G.Adj x)).card = G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp only [smul_eq_mul, mul_one] at h1
    rw [cut_eq_sum] at hlt
    have := hdeg x
    omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma const_of_adj (hconn : G.Connected) {X : Type} (f : V → X)
    (hf : ∀ u v, G.Adj u v → f u = f v) (u v : V) : f u = f v := by
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

variable {F : Type} [Field F] [DecidableEq F]

/-- Row `v` of the incidence matrix, indexed by the edges. -/
def rowv (v : V) : G.edgeSet → F := fun e => G.incMatrix F v e

omit [Fintype V] [DecidableEq F] in
lemma rowv_apply (v : V) (e : G.edgeSet) :
    rowv (F := F) G v e = if v ∈ (e : Sym2 V) then 1 else 0 := by
  unfold rowv
  by_cases h : v ∈ (e : Sym2 V)
  · rw [if_pos h]; exact G.incMatrix_of_mem_incidenceSet ⟨e.2, h⟩
  · rw [if_neg h]; exact G.incMatrix_of_notMem_incidenceSet (fun hh => h hh.2)

omit [DecidableEq F] in
lemma lc_apply (a : V → F) {u v : V} (h : G.Adj u v) :
    Fintype.linearCombination F (rowv (F := F) G) a ⟨s(u, v), h⟩ = a u + a v := by
  rw [Fintype.linearCombination_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, rowv_apply, Sym2.mem_iff]
  have huv : u ≠ v := G.ne_of_adj h
  have : ∀ i, a i * (if i = u ∨ i = v then (1 : F) else 0) =
      (if i = u then a i else 0) + (if i = v then a i else 0) := by
    intro i
    by_cases h1 : i = u
    · subst h1; simp [huv]
    · by_cases h2 : i = v
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]


/-- The general code computation: dimension, and minimum distance equal to the minimum degree. -/
theorem code_params (hconn : G.Connected) (ε : V → F) (hε0 : ∀ v, ε v ≠ 0)
    (hε : ∀ u v, G.Adj u v → ε u + ε v = 0)
    {δ : ℕ} (hdeg : ∀ v, δ ≤ G.degree v) (v0 : V) (hv0 : G.degree v0 = δ) (hδ : 0 < δ)
    (hQ : ∀ x y, R2 G x y ∨ ∀ a, G.Adj x a → R2 G a y) :
    Module.finrank F (Submodule.span F (Set.range (rowv (F := F) G))) = Fintype.card V - 1 ∧
    (∃ x ∈ Submodule.span F (Set.range (rowv (F := F) G)),
      ∃ y ∈ Submodule.span F (Set.range (rowv (F := F) G)), x ≠ y ∧ hammingDist x y = δ) ∧
    ∀ x ∈ Submodule.span F (Set.range (rowv (F := F) G)),
      ∀ y ∈ Submodule.span F (Set.range (rowv (F := F) G)), x ≠ y → δ ≤ hammingDist x y := by
  set L := Fintype.linearCombination F (rowv (F := F) G) with hL
  have hW : Submodule.span F (Set.range (rowv (F := F) G)) = LinearMap.range L :=
    (Fintype.range_linearCombination F _).symm
  rw [hW]
  -- the key identity on an edge
  have key : ∀ (a : V → F) (u v : V) (h : G.Adj u v),
      L a ⟨s(u, v), h⟩ = ε u * (a u / ε u - a v / ε v) := by
    intro a u v h
    rw [hL, lc_apply]
    have h1 : ε v = - ε u := by linear_combination hε u v h
    rw [h1]
    field_simp [hε0 u]
    ring
  have hnz : ∀ (a : V → F) (u v : V) (h : G.Adj u v),
      L a ⟨s(u, v), h⟩ ≠ 0 ↔ a u / ε u ≠ a v / ε v := by
    intro a u v h
    rw [key, mul_ne_zero_iff, sub_ne_zero]
    exact ⟨fun h => h.2, fun h' => ⟨hε0 u, h'⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · -- dimension
    have hker : LinearMap.ker L = F ∙ ε := by
      ext a
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro ha
        have hc : ∀ u v, a u / ε u = a v / ε v := by
          refine const_of_adj G hconn (fun w => a w / ε w) ?_
          intro u v h
          by_contra hne
          exact (hnz a u v h).2 hne (by rw [ha]; rfl)
        obtain ⟨v1⟩ := hconn.nonempty
        refine ⟨a v1 / ε v1, funext fun w => ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [← hc w v1]
        field_simp [hε0 w]
      · rintro ⟨c, rfl⟩
        funext e
        obtain ⟨e, he⟩ := e
        induction e using Sym2.ind with
        | h u v =>
          rw [map_smul, Pi.smul_apply, key ε u v he]
          simp [div_self (hε0 u), div_self (hε0 v)]
    have hεne : ε ≠ 0 := by
      obtain ⟨v1⟩ := hconn.nonempty
      intro h; exact hε0 v1 (by rw [h]; rfl)
    have := LinearMap.finrank_range_add_finrank_ker L
    rw [hker, finrank_span_singleton hεne, Module.finrank_fintype_fun_eq_card] at this
    omega
  · -- a codeword of weight δ
    refine ⟨rowv (F := F) G v0, ?_, 0, Submodule.zero_mem _, ?_, ?_⟩
    · rw [← hW]; exact Submodule.subset_span ⟨v0, rfl⟩
    · obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v0).1 (hv0 ▸ hδ)
      intro h
      have := congrFun h ⟨s(v0, w), hw⟩
      rw [rowv_apply, if_pos (Sym2.mem_mk_left _ _)] at this
      exact one_ne_zero this
    · rw [hammingDist_zero_right, ← hv0, ← G.card_incidenceSet_eq_degree v0]
      unfold hammingNorm
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun e => ⟨e.1.1, e.1.2, ?_⟩
          invFun := fun e => ⟨⟨e.1, e.2.1⟩, ?_⟩
          left_inv := fun e => rfl
          right_inv := fun e => rfl }
      · have := e.2; rw [rowv_apply] at this; by_contra hh; exact this (if_neg hh)
      · rw [rowv_apply, if_pos e.2.2]; exact one_ne_zero
  · -- every nonzero codeword has weight at least δ
    rintro x hx y hy hxy
    rw [hammingDist_eq_hammingNorm]
    have hc : -x + y ∈ LinearMap.range L := Submodule.add_mem _ (Submodule.neg_mem _ hx) hy
    obtain ⟨a, ha⟩ := hc
    have hne : -x + y ≠ 0 := by
      intro h; apply hxy; linear_combination (exp := 1) -h
    obtain ⟨⟨e, he⟩, hce⟩ : ∃ e, (-x + y) e ≠ 0 := by
      by_contra hh; push Not at hh; exact hne (funext hh)
    induction e using Sym2.ind with
    | h u0 v0' =>
    rw [← ha] at hce
    have hf := (hnz a u0 v0' he).1 hce
    set f := fun w => a w / ε w with hfdef
    set S := Finset.univ.filter (fun w => f w = f u0) with hS
    have hSn : S.Nonempty := ⟨u0, by simp [hS]⟩
    have hTn : Sᶜ.Nonempty := ⟨v0', by simp [hS, f]; exact fun h => hf h.symm⟩
    have h1 := cut_ge G hdeg hQ S hSn hTn
    refine h1.trans ?_
    unfold cut hammingNorm
    rw [← ha]
    refine Finset.card_le_card_of_injOn
      (fun p => if h : G.Adj p.1 p.2 then ⟨s(p.1, p.2), h⟩ else ⟨s(u0, v0'), he⟩) ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, hS,
        Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        dif_pos hp.2]
      rw [hnz a p.1 p.2 hp.2]
      intro hh
      exact hp.1.2 (hh.symm.trans hp.1.1)
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product, hS,
        Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have h' : s(p.1, p.2) = s(q.1, q.2) := by
        have := congrArg Subtype.val hpq
        simpa only [dif_pos hp.2, dif_pos hq.2] using this
      rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp.1.1) hq.1.2

end General

section Arith

lemma isUnit_two_of_odd {k : ℕ} (hk : Odd k) : IsUnit (2 : ZMod k) := by
  have := (ZMod.isUnit_iff_coprime 2 k).2 (Nat.coprime_two_left.2 hk)
  simpa using this

lemma compat_odd {k : ℕ} (hk : Odd k) (a b : ZMod k) : ∃ c, b = a + 2 * c := by
  obtain ⟨u, hu⟩ := isUnit_two_of_odd hk
  refine ⟨(↑u⁻¹ : ZMod k) * (b - a), ?_⟩
  rw [← mul_assoc, ← hu, Units.mul_inv, one_mul]; ring

lemma isUnit_pp_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e) (x : ZMod (p ^ e)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) x ≠ 0 := by
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff he, Nat.coprime_comm,
    hp.coprime_iff_not_dvd, Ne, ZMod.natCast_eq_zero_iff]

lemma cn : ∀ k : ℕ, k ≠ 0 → ∀ a b : ZMod k, (∃ c, b = a + 2 * c) →
    ∃ t, IsUnit (a + t) ∧ IsUnit (b + t) := by
  intro k
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro _ a b hab
    obtain ⟨c, rfl⟩ := hab
    by_cases h2 : p = 2
    · subst h2
      refine ⟨1 - a, by simp, ?_⟩
      have : a + 2 * c + (1 - a) = 1 + 2 * c := by ring
      rw [this]
      apply IsNilpotent.isUnit_one_add
      refine ⟨e, ?_⟩
      rw [mul_pow]
      have : (2 : ZMod (2 ^ e)) ^ e = 0 := by
        have := ZMod.natCast_self (2 ^ e); push_cast at this; exact this
      rw [this, zero_mul]
    · haveI := Fact.mk hp
      set π := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
      have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
      have h2' : (2 : ZMod p) ≠ 0 := by
        intro h
        have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
      have hx : ∀ (x : ZMod (p ^ e)) (t : ℕ), IsUnit (x + t) ↔ π x + t ≠ 0 := by
        intro x t
        rw [isUnit_pp_iff hp he, map_add, map_natCast]
      suffices h : ∃ t : ℕ, π a + t ≠ 0 ∧ π (a + 2 * c) + t ≠ 0 by
        obtain ⟨t, ht1, ht2⟩ := h
        exact ⟨t, (hx a t).2 ht1, (hx _ t).2 ht2⟩
      generalize π a = A
      generalize π (a + 2 * c) = B
      by_contra hcon
      push Not at hcon
      have d : ∀ t : ℕ, A + t = 0 ∨ B + t = 0 := fun t => by
        by_cases h : A + t = 0
        · exact Or.inl h
        · exact Or.inr (hcon t h)
      have d0 := d 0
      have d1 := d 1
      have d2 := d 2
      push_cast at d0 d1 d2
      rcases d0 with h0 | h0 <;> rcases d1 with h1' | h1' <;> rcases d2 with h2'' | h2'' <;>
        first
        | exact h1 (by linear_combination h1' - h0)
        | exact h2' (by linear_combination h2'' - h0)
        | exact h1 (by linear_combination h2'' - h1')
  | zero => intro hk; exact absurd rfl hk
  | one =>
    intro _ a b _
    exact ⟨0, isUnit_of_subsingleton _, isUnit_of_subsingleton _⟩
  | coprime k1 k2 hk1 hk2 hcop ih1 ih2 =>
    intro _ a b hab
    obtain ⟨c, rfl⟩ := hab
    set e := ZMod.chineseRemainder hcop
    obtain ⟨t1, ht1, ht1'⟩ := ih1 (by omega) (e a).1 (e (a + 2 * c)).1
      ⟨(e c).1, by simp only [map_add, map_mul, map_ofNat, Prod.fst_add, Prod.fst_mul, Prod.fst_ofNat]⟩
    obtain ⟨t2, ht2, ht2'⟩ := ih2 (by omega) (e a).2 (e (a + 2 * c)).2
      ⟨(e c).2, by simp only [map_add, map_mul, map_ofNat, Prod.snd_add, Prod.snd_mul, Prod.snd_ofNat]⟩
    refine ⟨e.symm (t1, t2), ?_, ?_⟩
    · rw [← MulEquiv.isUnit_map e, map_add, RingEquiv.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨ht1, ht2⟩
    · rw [← MulEquiv.isUnit_map e, map_add e (a + 2 * c),
        RingEquiv.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨ht1', ht2'⟩

lemma zmod2_unit (w : ZMod 2) (hw : IsUnit w) : w = 1 := by
  fin_cases w
  · exact absurd hw not_isUnit_zero
  · rfl

lemma unit_par {k : ℕ} (hk : 2 ∣ k) (z : ZMod k) (hz : IsUnit z) :
    ZMod.castHom hk (ZMod 2) z = 1 :=
  zmod2_unit _ (hz.map _)

lemma compat_even {k : ℕ} [NeZero k] (hk : 2 ∣ k) (a b : ZMod k)
    (h : ZMod.castHom hk (ZMod 2) a = ZMod.castHom hk (ZMod 2) b) : ∃ c, b = a + 2 * c := by
  have h0 : ZMod.castHom hk (ZMod 2) (b - a) = 0 := by rw [map_sub, h, sub_self]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
  obtain ⟨q, hq⟩ := h0
  refine ⟨q, ?_⟩
  have : b - a = ((b - a).val : ZMod k) := (ZMod.natCast_zmod_val _).symm
  rw [hq] at this; push_cast at this
  linear_combination this

lemma not_unit_two_mul {k : ℕ} (hk : 2 ∣ k) (z : ZMod k) : ¬ IsUnit (2 * z) := by
  intro h
  have := unit_par hk _ h
  rw [map_mul, map_ofNat] at this
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul] at this
  exact zero_ne_one this

lemma zmod2_fact : ∀ p q r : ZMod 2, p ≠ q → p + r = 1 → r = q := by decide

lemma card_units_filter (k : ℕ) [NeZero k] [DecidablePred (fun x : ZMod k => IsUnit x)] :
    (Finset.univ.filter (fun x : ZMod k => IsUnit x)).card = k.totient := by
  have : Finset.univ.filter (fun x : ZMod k => IsUnit x) =
      (Finset.univ : Finset (ZMod k)ˣ).map ⟨Units.val, Units.val_injective⟩ := by
    ext x; simp [IsUnit, eq_comm]
  rw [this, Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient]

end Arith

section Unit

open OMA.S_arxiv_2402_11257

variable {n m : ℕ}

lemma adj_iff (x y : ZMod n × ZMod m) :
    (unitGraph n m).Adj x y ↔ x ≠ y ∧ IsUnit (x + y) := Iff.rfl

lemma r2_of_compat [NeZero n] [NeZero m] (x y : ZMod n × ZMod m)
    (h1 : ∃ c, y.1 = x.1 + 2 * c) (h2 : ∃ c, y.2 = x.2 + 2 * c) :
    R2 (unitGraph n m) x y := by
  obtain ⟨t1, ha1, hb1⟩ := cn n (NeZero.ne n) x.1 y.1 h1
  obtain ⟨t2, ha2, hb2⟩ := cn m (NeZero.ne m) x.2 y.2 h2
  have hx : IsUnit (x + (t1, t2)) := Prod.isUnit_iff.2 ⟨ha1, ha2⟩
  have hy : IsUnit (y + (t1, t2)) := Prod.isUnit_iff.2 ⟨hb1, hb2⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  by_cases hzx : (t1, t2) = x
  · right; left; refine ⟨hxy, ?_⟩; rw [hzx] at hy; rwa [add_comm] at hy
  by_cases hzy : (t1, t2) = y
  · right; left; refine ⟨hxy, ?_⟩; rw [hzy] at hx; exact hx
  · right; right
    exact ⟨(t1, t2), ⟨Ne.symm hzx, hx⟩, ⟨hzy, by rwa [add_comm]⟩⟩

lemma Q_of_par {V : Type} (G : SimpleGraph V) (pr : V → ZMod 2)
    (h1 : ∀ u v, G.Adj u v → pr u + pr v = 1) (h2 : ∀ x y, pr x = pr y → R2 G x y) :
    ∀ x y, R2 G x y ∨ ∀ a, G.Adj x a → R2 G a y := by
  intro x y
  by_cases h : pr x = pr y
  · exact Or.inl (h2 x y h)
  · right
    intro a ha
    exact h2 a y (zmod2_fact _ _ _ h (h1 x a ha))

/-- In the mixed-parity case there is a parity function on the vertices. -/
lemma mixed_par [NeZero n] [NeZero m] (h : (Even n ∧ Odd m) ∨ (Odd n ∧ Even m)) :
    ∃ pr : ZMod n × ZMod m → ZMod 2,
      (∀ u v, (unitGraph n m).Adj u v → pr u + pr v = 1) ∧
      (∀ x y, pr x = pr y → R2 (unitGraph n m) x y) ∧
      (∀ x : ZMod n × ZMod m, ¬ IsUnit (x + x)) := by
  rcases h with ⟨hn, hm⟩ | ⟨hn, hm⟩
  · have hn2 : 2 ∣ n := even_iff_two_dvd.1 hn
    refine ⟨fun x => ZMod.castHom hn2 (ZMod 2) x.1, ?_, ?_, ?_⟩
    · intro u v huv
      have := unit_par hn2 _ (Prod.isUnit_iff.1 huv.2).1
      simpa [map_add] using this
    · intro x y hxy
      exact r2_of_compat x y (compat_even hn2 _ _ hxy) (compat_odd hm _ _)
    · intro x hx
      have := (Prod.isUnit_iff.1 hx).1
      simp only [Prod.fst_add, ← two_mul] at this
      exact not_unit_two_mul hn2 _ this
  · have hm2 : 2 ∣ m := even_iff_two_dvd.1 hm
    refine ⟨fun x => ZMod.castHom hm2 (ZMod 2) x.2, ?_, ?_, ?_⟩
    · intro u v huv
      have := unit_par hm2 _ (Prod.isUnit_iff.1 huv.2).2
      simpa [map_add] using this
    · intro x y hxy
      exact r2_of_compat x y (compat_odd hn _ _) (compat_even hm2 _ _ hxy)
    · intro x hx
      have := (Prod.isUnit_iff.1 hx).2
      simp only [Prod.snd_add, ← two_mul] at this
      exact not_unit_two_mul hm2 _ this

lemma card_U [NeZero n] [NeZero m] (x : ZMod n × ZMod m)
    [DecidablePred (fun y : ZMod n × ZMod m => IsUnit (x + y))] :
    (Finset.univ.filter (fun y : ZMod n × ZMod m => IsUnit (x + y))).card =
      n.totient * m.totient := by
  classical
  have h1 : (Finset.univ.filter (fun y : ZMod n × ZMod m => IsUnit (x + y))).card =
      (Finset.univ.filter (fun y : ZMod n × ZMod m => IsUnit y)).card := by
    refine Finset.card_bij' (fun y _ => x + y) (fun z _ => z - x) ?_ ?_ ?_ ?_
    · intro y hy; simpa using hy
    · intro z hz; simpa using hz
    · intro y _; abel
    · intro z _; abel
  have h2 : (Finset.univ.filter (fun y : ZMod n × ZMod m => IsUnit y)) =
      (Finset.univ.filter (fun y : ZMod n => IsUnit y)) ×ˢ
        (Finset.univ.filter (fun y : ZMod m => IsUnit y)) := by
    ext z; simp [Prod.isUnit_iff]
  rw [h1, h2, Finset.card_product, card_units_filter, card_units_filter]

lemma degree_eq [NeZero n] [NeZero m] [DecidableRel (unitGraph n m).Adj]
    (x : ZMod n × ZMod m) :
    (unitGraph n m).degree x =
      if IsUnit (x + x) then n.totient * m.totient - 1 else n.totient * m.totient := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have : Finset.univ.filter ((unitGraph n m).Adj x) =
      (Finset.univ.filter (fun y : ZMod n × ZMod m => IsUnit (x + y))).erase x := by
    ext y; simp [adj_iff, eq_comm]
  rw [this, Finset.card_erase_eq_ite, card_U]
  simp

lemma card_units_filter_prod [NeZero n] [NeZero m]
    [DecidablePred (fun y : ZMod n × ZMod m => IsUnit y)] :
    (Finset.univ.filter (fun y : ZMod n × ZMod m => IsUnit y)).card =
      n.totient * m.totient := by
  have := card_U (n := n) (m := m) 0
  simpa using this

end Unit


section Main

open OMA.S_arxiv_2402_11257

lemma totient_ge_two {k : ℕ} (hk : Odd k) (h1 : 1 < k) : 2 ≤ k.totient := by
  have h3 : 2 < k := by obtain ⟨j, rfl⟩ := hk; omega
  obtain ⟨j, hj⟩ := Nat.totient_even h3
  have := Nat.totient_pos.2 (by omega : 0 < k)
  omega

lemma card_V (n m : ℕ) [NeZero n] [NeZero m] : Fintype.card (ZMod n × ZMod m) = n * m := by
  simp [ZMod.card]

/-- Number of edges times two equals the degree sum. -/
lemma two_edges (n m : ℕ) [NeZero n] [NeZero m] [DecidableRel (unitGraph n m).Adj] :
    ∑ x, (unitGraph n m).degree x = 2 * Fintype.card (unitGraph n m).edgeSet := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset_card]

theorem main_proof : type_of% @OMA.S_arxiv_2402_11257.main := by
  intro n m _ _ hn hm
  classical
  have hP1 : 0 < n.totient := Nat.totient_pos.2 (by omega)
  have hP2 : 0 < m.totient := Nat.totient_pos.2 (by omega)
  have hPpos : 0 < n.totient * m.totient := Nat.mul_pos hP1 hP2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun r hr _ h => ?_⟩
  · -- Conjecture I (1)
    apply conn_diam (k := 2)
    intro u v
    have := edist_le_two _ (r2_of_compat u v (compat_odd h.1 _ _) (compat_odd h.2 _ _))
    exact_mod_cast this
  · -- Conjecture I (2)
    obtain ⟨pr, hpr1, hpr2, hnot⟩ := mixed_par h
    have hQ := Q_of_par _ pr hpr1 hpr2
    have hdeg : ∀ x, 0 < (unitGraph n m).degree x := by
      intro x; rw [degree_eq, if_neg (hnot x)]; exact hPpos
    apply conn_diam (k := 3)
    intro u v
    rcases hQ u v with h' | h'
    · exact (edist_le_two _ h').trans (by norm_num)
    · obtain ⟨a, ha⟩ := ((unitGraph n m).degree_pos_iff_exists_adj u).1 (hdeg u)
      calc (unitGraph n m).edist u v
          ≤ (unitGraph n m).edist u a + (unitGraph n m).edist a v :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 2 := add_le_add ((SimpleGraph.edist_le ha.toWalk).trans (by simp))
            (edist_le_two _ (h' a ha))
        _ = ((3 : ℕ) : ℕ∞) := by norm_num
  · -- Conjecture II (1)
    have h2u : ∀ x : ZMod n × ZMod m, IsUnit (x + x) ↔ IsUnit x := by
      intro x
      have h2 : IsUnit (2 : ZMod n × ZMod m) :=
        Prod.isUnit_iff.2 ⟨isUnit_two_of_odd h.1, isUnit_two_of_odd h.2⟩
      rw [← two_mul, IsUnit.mul_iff]
      exact ⟨fun hh => hh.2, fun hh => ⟨h2, hh⟩⟩
    have hconn : (unitGraph n m).Connected := by
      refine (conn_diam (unitGraph n m) (k := 2) fun u v => ?_).1
      have := edist_le_two _ (r2_of_compat u v (compat_odd h.1 _ _) (compat_odd h.2 _ _))
      exact_mod_cast this
    have hQ : ∀ x y, R2 (unitGraph n m) x y ∨
        ∀ a, (unitGraph n m).Adj x a → R2 (unitGraph n m) a y :=
      fun x y => Or.inl (r2_of_compat x y (compat_odd h.1 _ _) (compat_odd h.2 _ _))
    have hP2' : 2 ≤ n.totient := totient_ge_two h.1 hn
    have hdeg : ∀ x, n.totient * m.totient - 1 ≤ (unitGraph n m).degree x := by
      intro x; rw [degree_eq]; split_ifs <;> omega
    have hv0 : (unitGraph n m).degree 1 = n.totient * m.totient - 1 := by
      rw [degree_eq, if_pos ((h2u 1).2 isUnit_one)]
    obtain ⟨hdim, hex, hmin⟩ := code_params (F := ZMod 2) (unitGraph n m) hconn (fun _ => 1)
      (fun _ => one_ne_zero) (fun _ _ _ => by decide) hdeg 1 hv0
      (by have := Nat.mul_le_mul hP2' hP2; omega) hQ
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- length
      have hsum := two_edges n m
      have hd : ∀ x, (unitGraph n m).degree x + (if IsUnit x then 1 else 0) =
          n.totient * m.totient := by
        intro x; rw [degree_eq]
        by_cases hx : IsUnit x
        · rw [if_pos ((h2u x).2 hx), if_pos hx]; omega
        · rw [if_neg (fun hh => hx ((h2u x).1 hh)), if_neg hx]; omega
      have hs2 : ∑ x : ZMod n × ZMod m, ((unitGraph n m).degree x + (if IsUnit x then 1 else 0))
          = Fintype.card (ZMod n × ZMod m) * (n.totient * m.totient) := by
        rw [Finset.sum_congr rfl fun x _ => hd x, Finset.sum_const, smul_eq_mul,
          Finset.card_univ]
      rw [Finset.sum_add_distrib, ← Finset.card_filter, card_units_filter_prod, card_V] at hs2
      obtain ⟨N, hN⟩ : ∃ N, m * n = N + 1 := ⟨m * n - 1, by have := Nat.mul_pos (by omega : 0 < m) (by omega : 0 < n); omega⟩
      have hnm : n * m = N + 1 := by rw [mul_comm]; exact hN
      rw [hnm] at hs2
      rw [hN, Nat.add_sub_cancel, mul_assoc, mul_comm m.totient]
      have : (N + 1) * (n.totient * m.totient) = N * (n.totient * m.totient) +
          n.totient * m.totient := by ring
      omega
    · rw [show incCode n m 2 = Submodule.span (ZMod 2) (Set.range (rowv (F := ZMod 2)
        (unitGraph n m))) from rfl, hdim, card_V, mul_comm]
    · rw [mul_comm m.totient]; exact hex
    · rw [mul_comm m.totient]; exact hmin
  · -- Conjecture II (2)
    haveI := Fact.mk hr
    obtain ⟨pr, hpr1, hpr2, hnot⟩ := mixed_par h
    have hQ := Q_of_par _ pr hpr1 hpr2
    have hconn : (unitGraph n m).Connected := by
      refine (conn_diam (unitGraph n m) (k := 3) fun u v => ?_).1
      rcases hQ u v with h' | h'
      · exact (edist_le_two _ h').trans (by norm_num)
      · have hdeg0 : 0 < (unitGraph n m).degree u := by
          rw [degree_eq, if_neg (hnot u)]; exact hPpos
        obtain ⟨a, ha⟩ := ((unitGraph n m).degree_pos_iff_exists_adj u).1 hdeg0
        calc (unitGraph n m).edist u v
            ≤ (unitGraph n m).edist u a + (unitGraph n m).edist a v :=
              SimpleGraph.edist_triangle
          _ ≤ 1 + 2 := add_le_add ((SimpleGraph.edist_le ha.toWalk).trans (by simp))
              (edist_le_two _ (h' a ha))
          _ = ((3 : ℕ) : ℕ∞) := by norm_num
    have hdegx : ∀ x, (unitGraph n m).degree x = n.totient * m.totient := by
      intro x; rw [degree_eq, if_neg (hnot x)]
    let ε : ZMod n × ZMod m → ZMod r := fun v => if pr v = 0 then 1 else -1
    have hε0 : ∀ v, ε v ≠ 0 := by
      intro v; simp only [ε]; split_ifs
      · exact one_ne_zero
      · exact neg_ne_zero.2 one_ne_zero
    have hε : ∀ u v, (unitGraph n m).Adj u v → ε u + ε v = 0 := by
      intro u v huv
      have := hpr1 u v huv
      simp only [ε]
      have h01 : ∀ p : ZMod 2, p ≠ 0 → p = 1 := by decide
      by_cases hu : pr u = 0 <;> by_cases hv : pr v = 0
      · rw [hu, hv] at this; exact absurd this (by decide)
      · simp [hu, hv]
      · simp [hu, hv]
      · rw [h01 _ hu, h01 _ hv] at this; exact absurd this (by decide)
    obtain ⟨hdim, hex, hmin⟩ := code_params (F := ZMod r) (unitGraph n m) hconn ε hε0 hε
      (fun x => (hdegx x).ge) 0 (hdegx 0) hPpos hQ
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsum := two_edges n m
      rw [Finset.sum_congr rfl fun x _ => hdegx x, Finset.sum_const, smul_eq_mul,
        Finset.card_univ, card_V] at hsum
      have : m * n * m.totient * n.totient = n * m * (n.totient * m.totient) := by ring
      rw [this]; omega
    · rw [show incCode n m r = Submodule.span (ZMod r) (Set.range (rowv (F := ZMod r)
        (unitGraph n m))) from rfl, hdim, card_V, mul_comm]
    · rw [mul_comm m.totient]; exact hex
    · rw [mul_comm m.totient]; exact hmin

end Main

end OMA.P_arxiv_2402_11257

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_11257.main :=
  OMA.P_arxiv_2402_11257.main_proof
