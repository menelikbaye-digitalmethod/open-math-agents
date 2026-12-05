import OMAStatements.S_opg_real_roots_of_the_flow_polynomial

/-!
# Disproof of Welsh's Conjecture on Real Roots of the Flow Polynomial

We refute Welsh's conjecture that every real root of a nonzero flow polynomial is at most 4.

## Proof Overview

1. **Existence of the flow polynomial**: For any finite multigraph `(V, E, src, tgt)`, inclusion-exclusion
   over edge subsets `S ⊆ E` combined with induction on `|S|` (splitting each edge into either a bridge,
   where every supported flow vanishes, or a non-bridge, where a `ℤ`-valued unit cycle yields a
   bijection with `ZMod k × FlowsOn (S \ {e}) k`) produces a polynomial `F : Polynomial ℝ` satisfying
   `F.eval k = nzFlowCount src tgt k` for all `k ≥ 1`.
2. **Potts / finite Fourier identity**: Orthogonality of characters on `ZMod k` yields
   `k ^ |V| * nzFlowCount src tgt k = ∑_{c : V → ZMod k} ∏_{e ∈ E} (if c (src e) = c (tgt e) then k - 1 else -1)`.
3. **Transfer-matrix counterexample**: We construct a 116-vertex, 174-edge bridgeless layered
   generalized-Petersen-type strip (`L = 55` layers of width 6, starting from a 6-vertex star and
   closed by 4 final edges). Grouping frontier colorings by canonical set partitions of `Fin 6`
   (`Bell(6) = 203` states) gives an exact polynomial recurrence `totalPoly 55` agreeing with the
   Potts sum at every integer `k ≥ 1`, hence `X ^ 116 * F = totalPoly 55`.
4. **Sign change above 4**: Clearing denominators into exact integer recurrences (`evalTotal`) and
   verifying `evalTotal 33 8 55 < 0` and `evalTotal 5 1 55 > 0` directly in the Lean kernel yields
   `F.eval (33 / 8) < 0` and `F.eval 5 > 0` (so `F ≠ 0`). By the Intermediate Value Theorem, `F`
   has a real root in `[33 / 8, 5]`, contradicting `x ≤ 4`.
-/

namespace OMA.OpgFlowDisproof

open scoped BigOperators
open Finset
open OMA.S_opg_real_roots_of_the_flow_polynomial





section Part1

variable {V E : Type}

def IsFlow [Fintype E] [DecidableEq V] (src tgt : E → V) {k : ℕ} (f : E → ZMod k) : Prop :=
  ∀ v : V, (∑ e ∈ univ.filter (fun e => tgt e = v), f e) =
    ∑ e ∈ univ.filter (fun e => src e = v), f e

abbrev FlowsOn [Fintype E] [DecidableEq V] (src tgt : E → V) (S : Finset E) (k : ℕ) : Type :=
  {f : E → ZMod k // (∀ e, e ∉ S → f e = 0) ∧ IsFlow src tgt f}

def AdjS (src tgt : E → V) (S : Finset E) (u v : V) : Prop :=
  ∃ e ∈ S, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)

def ReachS (src tgt : E → V) (S : Finset E) (u v : V) : Prop :=
  Relation.ReflTransGen (AdjS src tgt S) u v

private lemma exists_int_path [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (S : Finset E) {a b : V} (h : ReachS src tgt S a b) :
    ∃ p : E → ℤ, (∀ e, e ∉ S → p e = 0) ∧
      ∀ v : V, (∑ e ∈ univ.filter (fun e => tgt e = v), p e) -
        (∑ e ∈ univ.filter (fun e => src e = v), p e) =
        (if v = b then (1 : ℤ) else 0) - (if v = a then (1 : ℤ) else 0) := by
  induction h with
  | refl =>
    refine ⟨0, fun _ _ => rfl, fun v => ?_⟩
    simp
  | @tail x y _ hxy ih =>
    rcases ih with ⟨p, hpsupp, hpbal⟩
    rcases hxy with ⟨e₀, he₀, ⟨hs, ht⟩ | ⟨hs, ht⟩⟩
    · refine ⟨fun e => p e + if e = e₀ then 1 else 0, ?_, ?_⟩
      · intro e he
        have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
        simp [hpsupp e he, hne]
      · intro v
        have h1 : (∑ e ∈ univ.filter (fun e => tgt e = v), (p e + if e = e₀ then (1 : ℤ) else 0)) =
            (∑ e ∈ univ.filter (fun e => tgt e = v), p e) + (if tgt e₀ = v then 1 else 0) := by
          rw [sum_add_distrib]
          congr 1
          simp [sum_ite_eq']
        have h2 : (∑ e ∈ univ.filter (fun e => src e = v), (p e + if e = e₀ then (1 : ℤ) else 0)) =
            (∑ e ∈ univ.filter (fun e => src e = v), p e) + (if src e₀ = v then 1 else 0) := by
          rw [sum_add_distrib]
          congr 1
          simp [sum_ite_eq']
        rw [h1, h2]
        have hb := hpbal v
        rw [hs, ht]
        have hvy_iff : (y = v) ↔ (v = y) := eq_comm
        have hvx_iff : (x = v) ↔ (v = x) := eq_comm
        simp only [hvy_iff, hvx_iff]
        split_ifs at hb ⊢ <;> omega
    · refine ⟨fun e => p e - if e = e₀ then 1 else 0, ?_, ?_⟩
      · intro e he
        have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
        simp [hpsupp e he, hne]
      · intro v
        have h1 : (∑ e ∈ univ.filter (fun e => tgt e = v), (p e - if e = e₀ then (1 : ℤ) else 0)) =
            (∑ e ∈ univ.filter (fun e => tgt e = v), p e) - (if tgt e₀ = v then 1 else 0) := by
          rw [sum_sub_distrib]
          congr 1
          simp [sum_ite_eq']
        have h2 : (∑ e ∈ univ.filter (fun e => src e = v), (p e - if e = e₀ then (1 : ℤ) else 0)) =
            (∑ e ∈ univ.filter (fun e => src e = v), p e) - (if src e₀ = v then 1 else 0) := by
          rw [sum_sub_distrib]
          congr 1
          simp [sum_ite_eq']
        rw [h1, h2]
        have hb := hpbal v
        rw [hs, ht]
        have hvy_iff : (y = v) ↔ (v = y) := eq_comm
        have hvx_iff : (x = v) ↔ (v = x) := eq_comm
        simp only [hvy_iff, hvx_iff]
        split_ifs at hb ⊢ <;> omega

private lemma isFlow_sub [Fintype E] [DecidableEq V] (src tgt : E → V) {k : ℕ} {f g : E → ZMod k}
    (hf : IsFlow src tgt f) (hg : IsFlow src tgt g) :
    IsFlow src tgt (fun e => f e - g e) := by
  intro v
  simp only [sum_sub_distrib, hf v, hg v]

private lemma isFlow_add [Fintype E] [DecidableEq V] (src tgt : E → V) {k : ℕ} {f g : E → ZMod k}
    (hf : IsFlow src tgt f) (hg : IsFlow src tgt g) :
    IsFlow src tgt (fun e => f e + g e) := by
  intro v
  simp only [sum_add_distrib, hf v, hg v]

private lemma isFlow_const_mul [Fintype E] [DecidableEq V] (src tgt : E → V) {k : ℕ} (c : ZMod k)
    {f : E → ZMod k} (hf : IsFlow src tgt f) :
    IsFlow src tgt (fun e => c * f e) := by
  intro v
  simp only [← mul_sum, hf v]

private lemma bridge_flow_zero [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) {S : Finset E} {e₀ : E} (_he₀ : e₀ ∉ S)
    (hno : ¬ ReachS src tgt S (src e₀) (tgt e₀)) {k : ℕ}
    (f : FlowsOn src tgt (insert e₀ S) k) : f.1 e₀ = 0 := by
  classical
  let A : Finset V := univ.filter (fun v => ReachS src tgt S (src e₀) v)
  have hsrcA : src e₀ ∈ A := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have htgtA : tgt e₀ ∉ A := by simp [A, hno]
  have hsum_zero : ∑ v ∈ A,
      ((∑ e ∈ univ.filter (fun e => tgt e = v), f.1 e) -
       (∑ e ∈ univ.filter (fun e => src e = v), f.1 e)) = 0 := by
    apply sum_eq_zero
    intro v _
    rw [f.2.2 v, sub_self]
  have hswap : ∀ g : E → V,
      ∑ v ∈ A, ∑ e ∈ univ.filter (fun e => g e = v), f.1 e =
      ∑ e ∈ univ, if g e ∈ A then f.1 e else 0 := by
    intro g
    trans ∑ v ∈ A, ∑ e ∈ univ, if g e = v then f.1 e else 0
    · congr 1; ext v; rw [sum_filter]
    · rw [sum_comm]
      congr 1; ext e
      simp
  rw [sum_sub_distrib, hswap tgt, hswap src, ← sum_sub_distrib] at hsum_zero
  have hsingle : (∑ e ∈ univ, ((if tgt e ∈ A then f.1 e else 0) -
      (if src e ∈ A then f.1 e else 0))) = - f.1 e₀ := by
    rw [sum_eq_single e₀]
    · simp [htgtA, hsrcA]
    · intro e _ hne
      by_cases heS : e ∈ S
      · have hiff : tgt e ∈ A ↔ src e ∈ A := by
          simp only [A, mem_filter, mem_univ, true_and]
          constructor
          · intro ht
            exact Relation.ReflTransGen.tail ht ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩
          · intro hs
            exact Relation.ReflTransGen.tail hs ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩
        by_cases hs : src e ∈ A
        · simp [hs, hiff.mpr hs]
        · have ht : tgt e ∉ A := fun h => hs (hiff.mp h)
          simp [hs, ht]
      · have hnot : e ∉ insert e₀ S := by simp [hne, heS]
        simp [f.2.1 e hnot]
    · intro h; exact absurd (mem_univ e₀) h
  rw [hsingle] at hsum_zero
  exact neg_eq_zero.mp hsum_zero

lemma exists_pow_card_flowsOn [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (S : Finset E) :
    ∃ d : ℕ, ∀ k : ℕ, 1 ≤ k → Nat.card (FlowsOn src tgt S k) = k ^ d := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun k _ => ?_⟩
    rw [pow_zero]
    have huniq : Unique (FlowsOn src tgt ∅ k) :=
      { default := ⟨0, fun _ _ => rfl, fun v => by simp⟩
        uniq := by
          rintro ⟨f, hsupp, _⟩
          apply Subtype.ext
          funext e
          exact hsupp e (notMem_empty e) }
    exact Nat.card_unique
  | @insert e₀ S he₀ ih =>
    rcases ih with ⟨d, hd⟩
    by_cases hreach : ReachS src tgt S (src e₀) (tgt e₀)
    · refine ⟨d + 1, fun k hk => ?_⟩
      have : NeZero k := ⟨by omega⟩
      rcases exists_int_path src tgt S hreach with ⟨p, hpsupp, hpbal⟩
      let u : E → ℤ := fun e => (if e = e₀ then 1 else 0) - p e
      have hu_supp : ∀ e, e ∉ insert e₀ S → u e = 0 := by
        intro e he
        have hne : e ≠ e₀ := fun h => he (h ▸ mem_insert_self e₀ S)
        have hnotS : e ∉ S := fun h => he (mem_insert_of_mem h)
        simp [u, hne, hpsupp e hnotS]
      have hu_e0 : u e₀ = 1 := by simp [u, hpsupp e₀ he₀]
      have hu_flow : IsFlow src tgt (fun e => (u e : ZMod k)) := by
        intro v
        have hbal : (∑ e ∈ univ.filter (fun e => tgt e = v), u e) -
            (∑ e ∈ univ.filter (fun e => src e = v), u e) = 0 := by
          have h1 : (∑ e ∈ univ.filter (fun e => tgt e = v), u e) =
              (if tgt e₀ = v then (1 : ℤ) else 0) - ∑ e ∈ univ.filter (fun e => tgt e = v), p e := by
            simp only [u, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
          have h2 : (∑ e ∈ univ.filter (fun e => src e = v), u e) =
              (if src e₀ = v then (1 : ℤ) else 0) - ∑ e ∈ univ.filter (fun e => src e = v), p e := by
            simp only [u, sum_sub_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
          rw [h1, h2]
          have hb := hpbal v
          have ht_iff : (tgt e₀ = v) ↔ (v = tgt e₀) := eq_comm
          have hs_iff : (src e₀ = v) ↔ (v = src e₀) := eq_comm
          simp only [ht_iff, hs_iff]
          split_ifs at hb ⊢ <;> omega
        have hcast : ((∑ e ∈ univ.filter (fun e => tgt e = v), u e : ℤ) : ZMod k) =
            ((∑ e ∈ univ.filter (fun e => src e = v), u e : ℤ) : ZMod k) := by
          congr 1; omega
        simpa using hcast
      let e_equiv : FlowsOn src tgt (insert e₀ S) k ≃ ZMod k × FlowsOn src tgt S k :=
        { toFun := fun f =>
            (f.1 e₀, ⟨fun e => f.1 e - f.1 e₀ * (u e : ZMod k),
              by
                intro e heS
                by_cases he : e = e₀
                · subst he; simp [hu_e0]
                · have hnot : e ∉ insert e₀ S := by simp [he, heS]
                  simp [f.2.1 e hnot, hu_supp e hnot],
              isFlow_sub src tgt f.2.2 (isFlow_const_mul src tgt (f.1 e₀) hu_flow)⟩)
          invFun := fun ⟨c, g⟩ =>
            ⟨fun e => g.1 e + c * (u e : ZMod k),
              by
                intro e he
                have hnotS : e ∉ S := fun h => he (mem_insert_of_mem h)
                simp [g.2.1 e hnotS, hu_supp e he],
              isFlow_add src tgt g.2.2 (isFlow_const_mul src tgt c hu_flow)⟩
          left_inv := by
            intro f
            apply Subtype.ext
            funext e
            simp [sub_add_cancel]
          right_inv := by
            rintro ⟨c, g⟩
            have hge0 : g.1 e₀ = 0 := g.2.1 e₀ he₀
            apply Prod.ext
            · simp [hge0, hu_e0]
            · apply Subtype.ext
              funext e
              simp [hge0, hu_e0] }
      rw [Nat.card_congr e_equiv, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, hd k hk,
        pow_succ']
    · refine ⟨d, fun k hk => ?_⟩
      let e_equiv : FlowsOn src tgt (insert e₀ S) k ≃ FlowsOn src tgt S k :=
        { toFun := fun f =>
            ⟨f.1,
              by
                intro e heS
                by_cases he : e = e₀
                · subst he; exact bridge_flow_zero src tgt he₀ hreach f
                · exact f.2.1 e (by simp [he, heS]),
              f.2.2⟩
          invFun := fun g =>
            ⟨g.1, fun e he => g.2.1 e (fun h => he (mem_insert_of_mem h)), g.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e_equiv, hd k hk]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ U ∈ A.powerset, (-1 : ℝ) ^ U.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [powerset_insert, sum_union]
    · have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
        intro x hx y hy h
        have hax : a ∉ x := fun h' => ha (mem_powerset.mp hx h')
        have hay : a ∉ y := fun h' => ha (mem_powerset.mp hy h')
        ext z
        have hz := Finset.ext_iff.mp h z
        simp only [mem_insert] at hz
        by_cases hza : z = a
        · subst hza; exact ⟨fun h1 => absurd h1 hax, fun h2 => absurd h2 hay⟩
        · simpa [hza] using hz
      rw [sum_image hinj]
      have hcard : ∀ U ∈ s.powerset, (insert a U).card = U.card + 1 := fun U hU =>
        card_insert_of_notMem (fun h => ha (mem_powerset.mp hU h))
      have hsum : ∑ U ∈ s.powerset, (-1 : ℝ) ^ (insert a U).card =
          - ∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun U hU => ?_
        rw [hcard U hU, pow_succ]; ring
      rw [hsum, add_neg_cancel]
      simp [insert_ne_empty]
    · rw [disjoint_left]
      intro U hU hU'
      rcases mem_image.mp hU' with ⟨V, _, rfl⟩
      exact ha (mem_powerset.mp hU (mem_insert_self a V))

lemma nzFlowCount_eq_incl_excl [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (k : ℕ) (hk : 1 ≤ k) :
    (nzFlowCount src tgt k : ℝ) =
      ∑ S : Finset E, (-1 : ℝ) ^ (Fintype.card E - S.card) *
        (Nat.card (FlowsOn src tgt S k) : ℝ) := by
  classical
  have : NeZero k := ⟨by omega⟩
  let AllFlows := {f : E → ZMod k // IsFlow src tgt f}
  have hcard_flows : ∀ S : Finset E,
      (Nat.card (FlowsOn src tgt S k) : ℝ) =
      ∑ f : AllFlows, if (∀ e, e ∉ S → f.1 e = 0) then (1 : ℝ) else 0 := by
    intro S
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Nat.card_eq_fintype_card]
    let e_eq : FlowsOn src tgt S k ≃ {f : AllFlows // ∀ e, e ∉ S → f.1 e = 0} :=
      { toFun := fun f => ⟨⟨f.1, f.2.2⟩, f.2.1⟩
        invFun := fun g => ⟨g.1.1, g.2, g.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e_eq, Fintype.card_subtype]
  simp_rw [hcard_flows, mul_sum]
  rw [sum_comm]
  have hcard_nz : (nzFlowCount src tgt k : ℝ) =
      ∑ f : AllFlows, if (∀ e, f.1 e ≠ 0) then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    unfold nzFlowCount
    have hcard_eq : Nat.card {f : E → ZMod k // (∀ e, f e ≠ 0) ∧
        ∀ v : V, (∑ e ∈ univ.filter (fun e => tgt e = v), f e) =
          ∑ e ∈ univ.filter (fun e => src e = v), f e} =
        Nat.card {f : AllFlows // ∀ e, f.1 e ≠ 0} := by
      refine Nat.card_congr
        { toFun := fun f => ⟨⟨f.1, fun v => by convert f.2.2 v⟩, f.2.1⟩
          invFun := fun g => ⟨g.1.1, g.2, fun v => by convert g.1.2 v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    convert hcard_eq.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
  rw [hcard_nz]
  refine sum_congr rfl fun f _ => ?_
  let T : Finset E := univ.filter (fun e => f.1 e ≠ 0)
  have hsupp_iff : ∀ S : Finset E, (∀ e, e ∉ S → f.1 e = 0) ↔ T ⊆ S := by
    intro S
    constructor
    · intro h e he
      by_contra hnot
      exact (mem_filter.mp he).2 (h e hnot)
    · intro h e hnot
      by_contra hne
      exact hnot (h (mem_filter.mpr ⟨mem_univ e, hne⟩))
  have hsum_eq : (∑ S : Finset E, (-1 : ℝ) ^ (Fintype.card E - S.card) *
      (if ∀ e, e ∉ S → f.1 e = 0 then (1 : ℝ) else 0)) =
      ∑ U ∈ (univ \ T).powerset, (-1 : ℝ) ^ U.card := by
    trans ∑ S ∈ univ.filter (fun S : Finset E => T ⊆ S), (-1 : ℝ) ^ (Fintype.card E - S.card)
    · rw [sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : T ⊆ S
      · rw [if_pos ((hsupp_iff S).mpr h), if_pos h, mul_one]
      · rw [if_neg (mt (hsupp_iff S).mp h), if_neg h, mul_zero]
    · refine sum_bij (fun S _ => univ \ S) ?_ ?_ ?_ ?_
      · intro S hS
        rw [mem_powerset]
        have hTS : T ⊆ S := (mem_filter.mp hS).2
        intro e he
        rw [mem_sdiff] at he ⊢
        exact ⟨he.1, fun hT => he.2 (hTS hT)⟩
      · intro S₁ _ S₂ _ h
        ext e
        have he := Finset.ext_iff.mp h e
        simp only [mem_sdiff, mem_univ, true_and] at he
        tauto
      · intro U hU
        refine ⟨univ \ U, ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, fun e he => ?_⟩
          rw [mem_sdiff]
          refine ⟨mem_univ e, fun hU' => ?_⟩
          exact (mem_sdiff.mp (mem_powerset.mp hU hU')).2 he
        · ext e; simp
      · intro S _
        congr 1
        rw [card_sdiff, inter_univ, card_univ]
  rw [hsum_eq, sum_powerset_neg_one_pow]
  have hempty : univ \ T = ∅ ↔ ∀ e, f.1 e ≠ 0 := by
    rw [sdiff_eq_empty_iff_subset]
    constructor
    · intro h e; exact (mem_filter.mp (h (mem_univ e))).2
    · intro h e _; exact mem_filter.mpr ⟨mem_univ e, h e⟩
  by_cases h : ∀ e, f.1 e ≠ 0
  · rw [if_pos (hempty.mpr h), if_pos h]
  · rw [if_neg (mt hempty.mp h), if_neg h]

theorem exists_flow_poly [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) :
    ∃ F : Polynomial ℝ, ∀ k : ℕ, 1 ≤ k → F.eval (k : ℝ) = nzFlowCount src tgt k := by
  choose d hd using exists_pow_card_flowsOn src tgt
  refine ⟨∑ S : Finset E, Polynomial.C ((-1 : ℝ) ^ (Fintype.card E - S.card)) *
      Polynomial.X ^ (d S), fun k hk => ?_⟩
  rw [nzFlowCount_eq_incl_excl src tgt k hk]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine sum_congr rfl fun S _ => ?_
  rw [hd S k hk, Nat.cast_pow]

end Part1

section Part2

private noncomputable def zeta (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))

private lemma zeta_pow_k {k : ℕ} (hk : 1 ≤ k) : zeta k ^ k = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (k : ℂ) * (2 * ↑Real.pi * Complex.I / (k : ℂ)) = 2 * ↑Real.pi * Complex.I := by
    field_simp
  rw [hmul, Complex.exp_two_pi_mul_I]

private lemma zeta_pow_ne_one {k m : ℕ} (hm0 : 0 < m) (hmk : m < k) : zeta k ^ m ≠ 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((m : ℂ) / (k : ℂ)) * (2 * ↑Real.pi * Complex.I) =
      (n : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [← hn]; ring
  have h2 : (m : ℂ) / (k : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi h1
  have h3 : (m : ℂ) = (n : ℂ) * (k : ℂ) := by
    rw [← h2]; field_simp
  have h4 : (m : ℤ) = n * (k : ℤ) := by
    exact_mod_cast h3
  have hn_pos : 0 < n := by nlinarith
  have hn_lt : n < 1 := by nlinarith
  omega

private lemma zeta_pow_mod {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : zeta k ^ (n % k) = zeta k ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n k]
  rw [pow_add, pow_mul, zeta_pow_k hk, one_pow, one_mul]

private noncomputable def psi {k : ℕ} (x : ZMod k) : ℂ :=
  zeta k ^ x.val

private lemma psi_zero {k : ℕ} [NeZero k] : psi (0 : ZMod k) = 1 := by
  simp [psi]

private lemma psi_add {k : ℕ} [NeZero k] (x y : ZMod k) :
    psi (x + y) = psi x * psi y := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  simp only [psi, ZMod.val_add, zeta_pow_mod hk, pow_add]

private lemma psi_sum {ι : Type*} [DecidableEq ι] {k : ℕ} [NeZero k]
    (s : Finset ι) (f : ι → ZMod k) :
    psi (∑ i ∈ s, f i) = ∏ i ∈ s, psi (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [psi_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, psi_add, ih]

private lemma sum_psi {k : ℕ} [NeZero k] (z : ZMod k) :
    ∑ a : ZMod k, psi (a * z) = if z = 0 then (k : ℂ) else 0 := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  by_cases hz : z = 0
  · subst hz
    simp [psi_zero]
  · simp only [hz, ↓reduceIte]
    have hval_pos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero z).mp h))
    have hval_lt : z.val < k := ZMod.val_lt z
    have hne1 : psi z ≠ 1 := zeta_pow_ne_one hval_pos hval_lt
    have hreidx : ∑ a : ZMod k, psi (a * z) = ∑ n ∈ range k, psi z ^ n := by
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne k) with ⟨m, rfl⟩
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      change psi (i * z) = psi z ^ i.val
      simp only [psi, ZMod.val_mul, zeta_pow_mod hk, ← pow_mul, mul_comm]
    rw [hreidx, geom_sum_eq hne1]
    have hpow : psi z ^ k = 1 := by
      rw [psi, ← pow_mul, mul_comm z.val k, pow_mul, zeta_pow_k hk, one_pow]
    rw [hpow, sub_self, zero_div]

private lemma sum_psi_ne_zero {k : ℕ} [NeZero k] (d : ZMod k) :
    ∑ x ∈ univ.filter (fun x : ZMod k => x ≠ 0), psi (x * d) =
      if d = 0 then (k : ℂ) - 1 else -1 := by
  have hsplit : ∑ x : ZMod k, psi (x * d) =
      psi (0 * d) + ∑ x ∈ univ.filter (fun x : ZMod k => x ≠ 0), psi (x * d) := by
    rw [← add_sum_erase _ _ (mem_univ (0 : ZMod k))]
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    ext x; simp
  have h0 : psi ((0 : ZMod k) * d) = 1 := by simp [psi_zero]
  rw [sum_psi d, h0] at hsplit
  by_cases hd : d = 0 <;> simp only [hd, ↓reduceIte] at hsplit ⊢ <;> linear_combination -hsplit

theorem potts_eq_nzFlowCount {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) (k : ℕ) [NeZero k] :
    ((k : ℝ) ^ Fintype.card V) * (nzFlowCount src tgt k : ℝ) =
      ∑ c : V → ZMod k, ∏ e : E, (if c (src e) = c (tgt e) then (k : ℝ) - 1 else -1) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  let NZ := {x : ZMod k // x ≠ 0}
  have hLHS : ((k : ℂ) ^ Fintype.card V) * (nzFlowCount src tgt k : ℂ) =
      ∑ f : E → NZ, ∏ v : V,
        (if ((∑ e ∈ univ.filter (fun e => tgt e = v), (f e).1) -
             (∑ e ∈ univ.filter (fun e => src e = v), (f e).1)) = 0
         then (k : ℂ) else 0) := by
    have hprod : ∀ f : E → NZ,
        (∏ v : V, (if ((∑ e ∈ univ.filter (fun e => tgt e = v), (f e).1) -
             (∑ e ∈ univ.filter (fun e => src e = v), (f e).1)) = 0
         then (k : ℂ) else 0)) =
        if IsFlow src tgt (fun e => (f e).1) then (k : ℂ) ^ Fintype.card V else 0 := by
      intro f
      by_cases hf : IsFlow src tgt (fun e => (f e).1)
      · rw [if_pos hf]
        trans ∏ _v : V, (k : ℂ)
        · refine prod_congr rfl fun v _ => ?_
          rw [if_pos (sub_eq_zero.mpr (hf v))]
        · simp
      · rw [if_neg hf]
        unfold IsFlow at hf
        push Not at hf
        rcases hf with ⟨v₀, hv₀⟩
        exact prod_eq_zero (mem_univ v₀) (if_neg (sub_ne_zero.mpr hv₀))
    simp_rw [hprod, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    unfold nzFlowCount
    congr 1
    have hcard_eq : Nat.card {f : E → ZMod k // (∀ e, f e ≠ 0) ∧
        ∀ v : V, (∑ e ∈ univ.filter (fun e => tgt e = v), f e) =
          ∑ e ∈ univ.filter (fun e => src e = v), f e} =
        Nat.card {f : E → NZ // IsFlow src tgt (fun e => (f e).1)} := by
      refine Nat.card_congr
        { toFun := fun f => ⟨fun e => ⟨f.1 e, f.2.1 e⟩, fun v => by convert f.2.2 v⟩
          invFun := fun g => ⟨fun e => (g.1 e).1, fun e => (g.1 e).2, fun v => by convert g.2 v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    convert hcard_eq.trans (by rw [Nat.card_eq_fintype_card, Fintype.card_subtype])
  rw [hLHS]
  have hstep1 : ∀ f : E → NZ,
      (∏ v : V, (if ((∑ e ∈ univ.filter (fun e => tgt e = v), (f e).1) -
           (∑ e ∈ univ.filter (fun e => src e = v), (f e).1)) = 0
       then (k : ℂ) else 0)) =
      ∑ c : V → ZMod k, ∏ e : E, psi ((f e).1 * (c (tgt e) - c (src e))) := by
    intro f
    have h1 : ∀ v : V,
        (if ((∑ e ∈ univ.filter (fun e => tgt e = v), (f e).1) -
             (∑ e ∈ univ.filter (fun e => src e = v), (f e).1)) = 0
         then (k : ℂ) else 0) =
        ∑ a : ZMod k, psi (a * ((∑ e ∈ univ.filter (fun e => tgt e = v), (f e).1) -
          (∑ e ∈ univ.filter (fun e => src e = v), (f e).1))) := fun v => (sum_psi _).symm
    simp_rw [h1, Fintype.prod_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← psi_sum, ← psi_sum]
    congr 1
    have hbal : ∑ v : V, c v * ((∑ e ∈ univ.filter (fun e => tgt e = v), (f e).1) -
        (∑ e ∈ univ.filter (fun e => src e = v), (f e).1)) =
        (∑ v : V, ∑ e ∈ univ.filter (fun e => tgt e = v), c v * (f e).1) -
        (∑ v : V, ∑ e ∈ univ.filter (fun e => src e = v), c v * (f e).1) := by
      simp_rw [mul_sub, mul_sum, sum_sub_distrib]
    have hre : ∀ g : E → V,
        ∑ v : V, ∑ e ∈ univ.filter (fun e => g e = v), c v * (f e).1 =
        ∑ e : E, (f e).1 * c (g e) := by
      intro g
      trans ∑ v : V, ∑ e : E, if g e = v then c v * (f e).1 else 0
      · congr 1; ext v; rw [sum_filter]
      · rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        rw [sum_eq_single (g e)]
        · simp [mul_comm]
        · intro v _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (mem_univ (g e)) h
    rw [hbal, hre tgt, hre src, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => by ring
  simp_rw [hstep1]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  have hprod_sum : (∑ f : E → NZ, ∏ e : E, psi ((f e).1 * (c (tgt e) - c (src e)))) =
      ∏ e : E, ∑ x : NZ, psi (x.1 * (c (tgt e) - c (src e))) :=
    (Fintype.prod_sum (fun e (x : NZ) => psi (x.1 * (c (tgt e) - c (src e))))).symm
  rw [hprod_sum]
  refine prod_congr rfl fun e _ => ?_
  have hsub : ∑ x : NZ, psi (x.1 * (c (tgt e) - c (src e))) =
      ∑ x ∈ univ.filter (fun x : ZMod k => x ≠ 0), psi (x * (c (tgt e) - c (src e))) :=
    (Finset.sum_subtype (univ.filter (fun x : ZMod k => x ≠ 0)) (by intro x; simp)
      (fun x => psi (x * (c (tgt e) - c (src e))))).symm
  rw [hsub, sum_psi_ne_zero]
  by_cases h : c (src e) = c (tgt e)
  · simp [h]
  · have hne : c (tgt e) - c (src e) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, hne]

end Part2



/-! ### Balanced depth-8 binary tree for fast kernel vector evaluation -/

abbrev V1 (α : Type) := α × α
abbrev V2 (α : Type) := V1 α × V1 α
abbrev V3 (α : Type) := V2 α × V2 α
abbrev V4 (α : Type) := V3 α × V3 α
abbrev V5 (α : Type) := V4 α × V4 α
abbrev V6 (α : Type) := V5 α × V5 α
abbrev V7 (α : Type) := V6 α × V6 α
abbrev V8 (α : Type) := V7 α × V7 α

def get1 {α} (v : V1 α) (i : Nat) : α := if i == 0 then v.1 else v.2
def get2 {α} (v : V2 α) (i : Nat) : α := if i < 2 then get1 v.1 i else get1 v.2 (i - 2)
def get3 {α} (v : V3 α) (i : Nat) : α := if i < 4 then get2 v.1 i else get2 v.2 (i - 4)
def get4 {α} (v : V4 α) (i : Nat) : α := if i < 8 then get3 v.1 i else get3 v.2 (i - 8)
def get5 {α} (v : V5 α) (i : Nat) : α := if i < 16 then get4 v.1 i else get4 v.2 (i - 16)
def get6 {α} (v : V6 α) (i : Nat) : α := if i < 32 then get5 v.1 i else get5 v.2 (i - 32)
def get7 {α} (v : V7 α) (i : Nat) : α := if i < 64 then get6 v.1 i else get6 v.2 (i - 64)
def get8 {α} (v : V8 α) (i : Nat) : α := if i < 128 then get7 v.1 i else get7 v.2 (i - 128)

def mapV1 {α β} (f : α → β) (v : V1 α) : V1 β := (f v.1, f v.2)
def mapV2 {α β} (f : α → β) (v : V2 α) : V2 β := (mapV1 f v.1, mapV1 f v.2)
def mapV3 {α β} (f : α → β) (v : V3 α) : V3 β := (mapV2 f v.1, mapV2 f v.2)
def mapV4 {α β} (f : α → β) (v : V4 α) : V4 β := (mapV3 f v.1, mapV3 f v.2)
def mapV5 {α β} (f : α → β) (v : V5 α) : V5 β := (mapV4 f v.1, mapV4 f v.2)
def mapV6 {α β} (f : α → β) (v : V6 α) : V6 β := (mapV5 f v.1, mapV5 f v.2)
def mapV7 {α β} (f : α → β) (v : V7 α) : V7 β := (mapV6 f v.1, mapV6 f v.2)
def mapV8 {α β} (f : α → β) (v : V8 α) : V8 β := (mapV7 f v.1, mapV7 f v.2)

def dotV1 {α β γ} [Add γ] (f : α → β → γ) (a : V1 α) (b : V1 β) : γ := f a.1 b.1 + f a.2 b.2
def dotV2 {α β γ} [Add γ] (f : α → β → γ) (a : V2 α) (b : V2 β) : γ := dotV1 f a.1 b.1 + dotV1 f a.2 b.2
def dotV3 {α β γ} [Add γ] (f : α → β → γ) (a : V3 α) (b : V3 β) : γ := dotV2 f a.1 b.1 + dotV2 f a.2 b.2
def dotV4 {α β γ} [Add γ] (f : α → β → γ) (a : V4 α) (b : V4 β) : γ := dotV3 f a.1 b.1 + dotV3 f a.2 b.2
def dotV5 {α β γ} [Add γ] (f : α → β → γ) (a : V5 α) (b : V5 β) : γ := dotV4 f a.1 b.1 + dotV4 f a.2 b.2
def dotV6 {α β γ} [Add γ] (f : α → β → γ) (a : V6 α) (b : V6 β) : γ := dotV5 f a.1 b.1 + dotV5 f a.2 b.2
def dotV7 {α β γ} [Add γ] (f : α → β → γ) (a : V7 α) (b : V7 β) : γ := dotV6 f a.1 b.1 + dotV6 f a.2 b.2
def dotV8 {α β γ} [Add γ] (f : α → β → γ) (a : V8 α) (b : V8 β) : γ := dotV7 f a.1 b.1 + dotV7 f a.2 b.2

private lemma get1_mapV1 {α β} (f : α → β) (v : V1 α) (i : Nat) :
    get1 (mapV1 f v) i = f (get1 v i) := by
  unfold get1 mapV1; split_ifs <;> rfl
private lemma get2_mapV2 {α β} (f : α → β) (v : V2 α) (i : Nat) :
    get2 (mapV2 f v) i = f (get2 v i) := by
  unfold get2 mapV2; split_ifs <;> exact get1_mapV1 _ _ _
private lemma get3_mapV3 {α β} (f : α → β) (v : V3 α) (i : Nat) :
    get3 (mapV3 f v) i = f (get3 v i) := by
  unfold get3 mapV3; split_ifs <;> exact get2_mapV2 _ _ _
private lemma get4_mapV4 {α β} (f : α → β) (v : V4 α) (i : Nat) :
    get4 (mapV4 f v) i = f (get4 v i) := by
  unfold get4 mapV4; split_ifs <;> exact get3_mapV3 _ _ _
private lemma get5_mapV5 {α β} (f : α → β) (v : V5 α) (i : Nat) :
    get5 (mapV5 f v) i = f (get5 v i) := by
  unfold get5 mapV5; split_ifs <;> exact get4_mapV4 _ _ _
private lemma get6_mapV6 {α β} (f : α → β) (v : V6 α) (i : Nat) :
    get6 (mapV6 f v) i = f (get6 v i) := by
  unfold get6 mapV6; split_ifs <;> exact get5_mapV5 _ _ _
private lemma get7_mapV7 {α β} (f : α → β) (v : V7 α) (i : Nat) :
    get7 (mapV7 f v) i = f (get7 v i) := by
  unfold get7 mapV7; split_ifs <;> exact get6_mapV6 _ _ _
private lemma get8_mapV8 {α β} (f : α → β) (v : V8 α) (i : Nat) :
    get8 (mapV8 f v) i = f (get8 v i) := by
  unfold get8 mapV8; split_ifs <;> exact get7_mapV7 _ _ _

private lemma dotV1_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V1 α) (b : V1 β) :
    dotV1 f a b = ∑ i ∈ range 2, f (get1 a i) (get1 b i) := by
  simp [dotV1, get1, Finset.sum_range_succ]
private lemma dotV2_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V2 α) (b : V2 β) :
    dotV2 f a b = ∑ i ∈ range 4, f (get2 a i) (get2 b i) := by
  rw [dotV2, dotV1_eq_sum, dotV1_eq_sum, show (4 : Nat) = 2 + 2 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have h : i < 2 := mem_range.mp hi; simp [get2, h]
  · have h : ¬ (2 + i < 2) := by omega
    simp [get2, h]
private lemma dotV3_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V3 α) (b : V3 β) :
    dotV3 f a b = ∑ i ∈ range 8, f (get3 a i) (get3 b i) := by
  rw [dotV3, dotV2_eq_sum, dotV2_eq_sum, show (8 : Nat) = 4 + 4 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have h : i < 4 := mem_range.mp hi; simp [get3, h]
  · have h : ¬ (4 + i < 4) := by omega
    simp [get3, h]
private lemma dotV4_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V4 α) (b : V4 β) :
    dotV4 f a b = ∑ i ∈ range 16, f (get4 a i) (get4 b i) := by
  rw [dotV4, dotV3_eq_sum, dotV3_eq_sum, show (16 : Nat) = 8 + 8 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have h : i < 8 := mem_range.mp hi; simp [get4, h]
  · have h : ¬ (8 + i < 8) := by omega
    simp [get4, h]
private lemma dotV5_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V5 α) (b : V5 β) :
    dotV5 f a b = ∑ i ∈ range 32, f (get5 a i) (get5 b i) := by
  rw [dotV5, dotV4_eq_sum, dotV4_eq_sum, show (32 : Nat) = 16 + 16 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have h : i < 16 := mem_range.mp hi; simp [get5, h]
  · have h : ¬ (16 + i < 16) := by omega
    simp [get5, h]
private lemma dotV6_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V6 α) (b : V6 β) :
    dotV6 f a b = ∑ i ∈ range 64, f (get6 a i) (get6 b i) := by
  rw [dotV6, dotV5_eq_sum, dotV5_eq_sum, show (64 : Nat) = 32 + 32 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have h : i < 32 := mem_range.mp hi; simp [get6, h]
  · have h : ¬ (32 + i < 32) := by omega
    simp [get6, h]
private lemma dotV7_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V7 α) (b : V7 β) :
    dotV7 f a b = ∑ i ∈ range 128, f (get7 a i) (get7 b i) := by
  rw [dotV7, dotV6_eq_sum, dotV6_eq_sum, show (128 : Nat) = 64 + 64 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have h : i < 64 := mem_range.mp hi; simp [get7, h]
  · have h : ¬ (64 + i < 64) := by omega
    simp [get7, h]
private lemma dotV8_eq_sum {α β γ} [AddCommMonoid γ] (f : α → β → γ) (a : V8 α) (b : V8 β) :
    dotV8 f a b = ∑ i ∈ range 256, f (get8 a i) (get8 b i) := by
  rw [dotV8, dotV7_eq_sum, dotV7_eq_sum, show (256 : Nat) = 128 + 128 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · have h : i < 128 := mem_range.mp hi; simp [get8, h]
  · have h : ¬ (128 + i < 128) := by omega
    simp [get8, h]

def allV1 {α} (p : α → Bool) (v : V1 α) : Bool := p v.1 && p v.2
def allV2 {α} (p : α → Bool) (v : V2 α) : Bool := allV1 p v.1 && allV1 p v.2
def allV3 {α} (p : α → Bool) (v : V3 α) : Bool := allV2 p v.1 && allV2 p v.2
def allV4 {α} (p : α → Bool) (v : V4 α) : Bool := allV3 p v.1 && allV3 p v.2
def allV5 {α} (p : α → Bool) (v : V5 α) : Bool := allV4 p v.1 && allV4 p v.2
def allV6 {α} (p : α → Bool) (v : V6 α) : Bool := allV5 p v.1 && allV5 p v.2
def allV7 {α} (p : α → Bool) (v : V7 α) : Bool := allV6 p v.1 && allV6 p v.2
def allV8 {α} (p : α → Bool) (v : V8 α) : Bool := allV7 p v.1 && allV7 p v.2

private lemma allV1_get1 {α} (p : α → Bool) (v : V1 α) (h : allV1 p v = true) (i : Nat) :
    p (get1 v i) = true := by
  simp only [allV1, Bool.and_eq_true] at h
  unfold get1; split_ifs <;> [exact h.1; exact h.2]
private lemma allV2_get2 {α} (p : α → Bool) (v : V2 α) (h : allV2 p v = true) (i : Nat) :
    p (get2 v i) = true := by
  simp only [allV2, Bool.and_eq_true] at h
  unfold get2; split_ifs <;> [exact allV1_get1 p v.1 h.1 _; exact allV1_get1 p v.2 h.2 _]
private lemma allV3_get3 {α} (p : α → Bool) (v : V3 α) (h : allV3 p v = true) (i : Nat) :
    p (get3 v i) = true := by
  simp only [allV3, Bool.and_eq_true] at h
  unfold get3; split_ifs <;> [exact allV2_get2 p v.1 h.1 _; exact allV2_get2 p v.2 h.2 _]
private lemma allV4_get4 {α} (p : α → Bool) (v : V4 α) (h : allV4 p v = true) (i : Nat) :
    p (get4 v i) = true := by
  simp only [allV4, Bool.and_eq_true] at h
  unfold get4; split_ifs <;> [exact allV3_get3 p v.1 h.1 _; exact allV3_get3 p v.2 h.2 _]
private lemma allV5_get5 {α} (p : α → Bool) (v : V5 α) (h : allV5 p v = true) (i : Nat) :
    p (get5 v i) = true := by
  simp only [allV5, Bool.and_eq_true] at h
  unfold get5; split_ifs <;> [exact allV4_get4 p v.1 h.1 _; exact allV4_get4 p v.2 h.2 _]
private lemma allV6_get6 {α} (p : α → Bool) (v : V6 α) (h : allV6 p v = true) (i : Nat) :
    p (get6 v i) = true := by
  simp only [allV6, Bool.and_eq_true] at h
  unfold get6; split_ifs <;> [exact allV5_get5 p v.1 h.1 _; exact allV5_get5 p v.2 h.2 _]
private lemma allV7_get7 {α} (p : α → Bool) (v : V7 α) (h : allV7 p v = true) (i : Nat) :
    p (get7 v i) = true := by
  simp only [allV7, Bool.and_eq_true] at h
  unfold get7; split_ifs <;> [exact allV6_get6 p v.1 h.1 _; exact allV6_get6 p v.2 h.2 _]
private lemma allV8_get8 {α} (p : α → Bool) (v : V8 α) (h : allV8 p v = true) (i : Nat) :
    p (get8 v i) = true := by
  simp only [allV8, Bool.and_eq_true] at h
  unfold get8; split_ifs <;> [exact allV7_get7 p v.1 h.1 _; exact allV7_get7 p v.2 h.2 _]

private def statesV8 : V8 (List Nat) :=
  (((((((([0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1]), ([0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 1])), (([0, 0, 0, 0, 1, 2], [0, 0, 0, 1, 0, 0]), ([0, 0, 0, 1, 0, 1], [0, 0, 0, 1, 0, 2]))), ((([0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1]), ([0, 0, 0, 1, 1, 2], [0, 0, 0, 1, 2, 0])), (([0, 0, 0, 1, 2, 1], [0, 0, 0, 1, 2, 2]), ([0, 0, 0, 1, 2, 3], [0, 0, 1, 0, 0, 0])))), (((([0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 2]), ([0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 1, 1])), (([0, 0, 1, 0, 1, 2], [0, 0, 1, 0, 2, 0]), ([0, 0, 1, 0, 2, 1], [0, 0, 1, 0, 2, 2]))), ((([0, 0, 1, 0, 2, 3], [0, 0, 1, 1, 0, 0]), ([0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 0, 2])), (([0, 0, 1, 1, 1, 0], [0, 0, 1, 1, 1, 1]), ([0, 0, 1, 1, 1, 2], [0, 0, 1, 1, 2, 0]))))), ((((([0, 0, 1, 1, 2, 1], [0, 0, 1, 1, 2, 2]), ([0, 0, 1, 1, 2, 3], [0, 0, 1, 2, 0, 0])), (([0, 0, 1, 2, 0, 1], [0, 0, 1, 2, 0, 2]), ([0, 0, 1, 2, 0, 3], [0, 0, 1, 2, 1, 0]))), ((([0, 0, 1, 2, 1, 1], [0, 0, 1, 2, 1, 2]), ([0, 0, 1, 2, 1, 3], [0, 0, 1, 2, 2, 0])), (([0, 0, 1, 2, 2, 1], [0, 0, 1, 2, 2, 2]), ([0, 0, 1, 2, 2, 3], [0, 0, 1, 2, 3, 0])))), (((([0, 0, 1, 2, 3, 1], [0, 0, 1, 2, 3, 2]), ([0, 0, 1, 2, 3, 3], [0, 0, 1, 2, 3, 4])), (([0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1]), ([0, 1, 0, 0, 0, 2], [0, 1, 0, 0, 1, 0]))), ((([0, 1, 0, 0, 1, 1], [0, 1, 0, 0, 1, 2]), ([0, 1, 0, 0, 2, 0], [0, 1, 0, 0, 2, 1])), (([0, 1, 0, 0, 2, 2], [0, 1, 0, 0, 2, 3]), ([0, 1, 0, 1, 0, 0], [0, 1, 0, 1, 0, 1])))))), (((((([0, 1, 0, 1, 0, 2], [0, 1, 0, 1, 1, 0]), ([0, 1, 0, 1, 1, 1], [0, 1, 0, 1, 1, 2])), (([0, 1, 0, 1, 2, 0], [0, 1, 0, 1, 2, 1]), ([0, 1, 0, 1, 2, 2], [0, 1, 0, 1, 2, 3]))), ((([0, 1, 0, 2, 0, 0], [0, 1, 0, 2, 0, 1]), ([0, 1, 0, 2, 0, 2], [0, 1, 0, 2, 0, 3])), (([0, 1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 1]), ([0, 1, 0, 2, 1, 2], [0, 1, 0, 2, 1, 3])))), (((([0, 1, 0, 2, 2, 0], [0, 1, 0, 2, 2, 1]), ([0, 1, 0, 2, 2, 2], [0, 1, 0, 2, 2, 3])), (([0, 1, 0, 2, 3, 0], [0, 1, 0, 2, 3, 1]), ([0, 1, 0, 2, 3, 2], [0, 1, 0, 2, 3, 3]))), ((([0, 1, 0, 2, 3, 4], [0, 1, 1, 0, 0, 0]), ([0, 1, 1, 0, 0, 1], [0, 1, 1, 0, 0, 2])), (([0, 1, 1, 0, 1, 0], [0, 1, 1, 0, 1, 1]), ([0, 1, 1, 0, 1, 2], [0, 1, 1, 0, 2, 0]))))), ((((([0, 1, 1, 0, 2, 1], [0, 1, 1, 0, 2, 2]), ([0, 1, 1, 0, 2, 3], [0, 1, 1, 1, 0, 0])), (([0, 1, 1, 1, 0, 1], [0, 1, 1, 1, 0, 2]), ([0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 1, 1]))), ((([0, 1, 1, 1, 1, 2], [0, 1, 1, 1, 2, 0]), ([0, 1, 1, 1, 2, 1], [0, 1, 1, 1, 2, 2])), (([0, 1, 1, 1, 2, 3], [0, 1, 1, 2, 0, 0]), ([0, 1, 1, 2, 0, 1], [0, 1, 1, 2, 0, 2])))), (((([0, 1, 1, 2, 0, 3], [0, 1, 1, 2, 1, 0]), ([0, 1, 1, 2, 1, 1], [0, 1, 1, 2, 1, 2])), (([0, 1, 1, 2, 1, 3], [0, 1, 1, 2, 2, 0]), ([0, 1, 1, 2, 2, 1], [0, 1, 1, 2, 2, 2]))), ((([0, 1, 1, 2, 2, 3], [0, 1, 1, 2, 3, 0]), ([0, 1, 1, 2, 3, 1], [0, 1, 1, 2, 3, 2])), (([0, 1, 1, 2, 3, 3], [0, 1, 1, 2, 3, 4]), ([0, 1, 2, 0, 0, 0], [0, 1, 2, 0, 0, 1]))))))), ((((((([0, 1, 2, 0, 0, 2], [0, 1, 2, 0, 0, 3]), ([0, 1, 2, 0, 1, 0], [0, 1, 2, 0, 1, 1])), (([0, 1, 2, 0, 1, 2], [0, 1, 2, 0, 1, 3]), ([0, 1, 2, 0, 2, 0], [0, 1, 2, 0, 2, 1]))), ((([0, 1, 2, 0, 2, 2], [0, 1, 2, 0, 2, 3]), ([0, 1, 2, 0, 3, 0], [0, 1, 2, 0, 3, 1])), (([0, 1, 2, 0, 3, 2], [0, 1, 2, 0, 3, 3]), ([0, 1, 2, 0, 3, 4], [0, 1, 2, 1, 0, 0])))), (((([0, 1, 2, 1, 0, 1], [0, 1, 2, 1, 0, 2]), ([0, 1, 2, 1, 0, 3], [0, 1, 2, 1, 1, 0])), (([0, 1, 2, 1, 1, 1], [0, 1, 2, 1, 1, 2]), ([0, 1, 2, 1, 1, 3], [0, 1, 2, 1, 2, 0]))), ((([0, 1, 2, 1, 2, 1], [0, 1, 2, 1, 2, 2]), ([0, 1, 2, 1, 2, 3], [0, 1, 2, 1, 3, 0])), (([0, 1, 2, 1, 3, 1], [0, 1, 2, 1, 3, 2]), ([0, 1, 2, 1, 3, 3], [0, 1, 2, 1, 3, 4]))))), ((((([0, 1, 2, 2, 0, 0], [0, 1, 2, 2, 0, 1]), ([0, 1, 2, 2, 0, 2], [0, 1, 2, 2, 0, 3])), (([0, 1, 2, 2, 1, 0], [0, 1, 2, 2, 1, 1]), ([0, 1, 2, 2, 1, 2], [0, 1, 2, 2, 1, 3]))), ((([0, 1, 2, 2, 2, 0], [0, 1, 2, 2, 2, 1]), ([0, 1, 2, 2, 2, 2], [0, 1, 2, 2, 2, 3])), (([0, 1, 2, 2, 3, 0], [0, 1, 2, 2, 3, 1]), ([0, 1, 2, 2, 3, 2], [0, 1, 2, 2, 3, 3])))), (((([0, 1, 2, 2, 3, 4], [0, 1, 2, 3, 0, 0]), ([0, 1, 2, 3, 0, 1], [0, 1, 2, 3, 0, 2])), (([0, 1, 2, 3, 0, 3], [0, 1, 2, 3, 0, 4]), ([0, 1, 2, 3, 1, 0], [0, 1, 2, 3, 1, 1]))), ((([0, 1, 2, 3, 1, 2], [0, 1, 2, 3, 1, 3]), ([0, 1, 2, 3, 1, 4], [0, 1, 2, 3, 2, 0])), (([0, 1, 2, 3, 2, 1], [0, 1, 2, 3, 2, 2]), ([0, 1, 2, 3, 2, 3], [0, 1, 2, 3, 2, 4])))))), (((((([0, 1, 2, 3, 3, 0], [0, 1, 2, 3, 3, 1]), ([0, 1, 2, 3, 3, 2], [0, 1, 2, 3, 3, 3])), (([0, 1, 2, 3, 3, 4], [0, 1, 2, 3, 4, 0]), ([0, 1, 2, 3, 4, 1], [0, 1, 2, 3, 4, 2]))), ((([0, 1, 2, 3, 4, 3], [0, 1, 2, 3, 4, 4]), ([0, 1, 2, 3, 4, 5], [])), (([], []), ([], [])))), (((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))), ((((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], [])))), (((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))))))

private def inA : V8 (List (Nat × Nat)) :=
  (((((((([(0, 0), (103, 1)], [(1, 0), (102, 1), (104, 1)]), ([(2, 0), (100, 1), (106, 1)], [(3, 0), (99, 1), (107, 1)])), (([(4, 0), (101, 1), (105, 1), (108, 1)], [(5, 0), (93, 1), (114, 1)]), ([(6, 0), (92, 1), (115, 1)], [(7, 0), (94, 1), (113, 1), (116, 1)]))), ((([(8, 0), (90, 1), (118, 1)], [(9, 0), (89, 1), (119, 1)]), ([(10, 0), (91, 1), (117, 1), (120, 1)], [(11, 0), (96, 1), (110, 1), (122, 1)])), (([(12, 0), (95, 1), (111, 1), (123, 1)], [(13, 0), (97, 1), (109, 1), (124, 1)]), ([(14, 0), (98, 1), (112, 1), (121, 1), (125, 1)], [(15, 0), (66, 1), (148, 1)])))), (((([(16, 0), (65, 1), (149, 1)], [(17, 0), (67, 1), (147, 1), (150, 1)]), ([(18, 0), (63, 1), (152, 1)], [(19, 0), (62, 1), (153, 1)])), (([(20, 0), (64, 1), (151, 1), (154, 1)], [(21, 0), (69, 1), (144, 1), (156, 1)]), ([(22, 0), (68, 1), (145, 1), (157, 1)], [(23, 0), (70, 1), (143, 1), (158, 1)]))), ((([(24, 0), (71, 1), (146, 1), (155, 1), (159, 1)], [(25, 0), (56, 1), (165, 1)]), ([(26, 0), (55, 1), (166, 1)], [(27, 0), (57, 1), (164, 1), (167, 1)])), (([(28, 0), (53, 1), (169, 1)], [(29, 0), (52, 1), (170, 1)]), ([(30, 0), (54, 1), (168, 1), (171, 1)], [(31, 0), (59, 1), (161, 1), (173, 1)]))))), ((((([(32, 0), (58, 1), (162, 1), (174, 1)], [(33, 0), (60, 1), (160, 1), (175, 1)]), ([(34, 0), (61, 1), (163, 1), (172, 1), (176, 1)], [(35, 0), (77, 1), (131, 1), (183, 1)])), (([(36, 0), (76, 1), (132, 1), (184, 1)], [(37, 0), (78, 1), (130, 1), (185, 1)]), ([(38, 0), (79, 1), (133, 1), (182, 1), (186, 1)], [(39, 0), (73, 1), (135, 1), (188, 1)]))), ((([(40, 0), (72, 1), (136, 1), (189, 1)], [(41, 0), (74, 1), (134, 1), (190, 1)]), ([(42, 0), (75, 1), (137, 1), (187, 1), (191, 1)], [(43, 0), (81, 1), (127, 1), (193, 1)])), (([(44, 0), (80, 1), (128, 1), (194, 1)], [(45, 0), (82, 1), (126, 1), (195, 1)]), ([(46, 0), (83, 1), (129, 1), (192, 1), (196, 1)], [(47, 0), (85, 1), (139, 1), (178, 1), (198, 1)])))), (((([(48, 0), (84, 1), (140, 1), (179, 1), (199, 1)], [(49, 0), (86, 1), (138, 1), (180, 1), (200, 1)]), ([(50, 0), (87, 1), (141, 1), (177, 1), (201, 1)], [(51, 0), (88, 1), (142, 1), (181, 1), (197, 1), (202, 1)])), (([(29, 1), (52, 0), (170, 1)], [(28, 1), (53, 0), (169, 1)]), ([(30, 1), (54, 0), (168, 1), (171, 1)], [(26, 1), (55, 0), (166, 1)]))), ((([(25, 1), (56, 0), (165, 1)], [(27, 1), (57, 0), (164, 1), (167, 1)]), ([(32, 1), (58, 0), (162, 1), (174, 1)], [(31, 1), (59, 0), (161, 1), (173, 1)])), (([(33, 1), (60, 0), (160, 1), (175, 1)], [(34, 1), (61, 0), (163, 1), (172, 1), (176, 1)]), ([(19, 1), (62, 0), (153, 1)], [(18, 1), (63, 0), (152, 1)])))))), (((((([(20, 1), (64, 0), (151, 1), (154, 1)], [(16, 1), (65, 0), (149, 1)]), ([(15, 1), (66, 0), (148, 1)], [(17, 1), (67, 0), (147, 1), (150, 1)])), (([(22, 1), (68, 0), (145, 1), (157, 1)], [(21, 1), (69, 0), (144, 1), (156, 1)]), ([(23, 1), (70, 0), (143, 1), (158, 1)], [(24, 1), (71, 0), (146, 1), (155, 1), (159, 1)]))), ((([(40, 1), (72, 0), (136, 1), (189, 1)], [(39, 1), (73, 0), (135, 1), (188, 1)]), ([(41, 1), (74, 0), (134, 1), (190, 1)], [(42, 1), (75, 0), (137, 1), (187, 1), (191, 1)])), (([(36, 1), (76, 0), (132, 1), (184, 1)], [(35, 1), (77, 0), (131, 1), (183, 1)]), ([(37, 1), (78, 0), (130, 1), (185, 1)], [(38, 1), (79, 0), (133, 1), (182, 1), (186, 1)])))), (((([(44, 1), (80, 0), (128, 1), (194, 1)], [(43, 1), (81, 0), (127, 1), (193, 1)]), ([(45, 1), (82, 0), (126, 1), (195, 1)], [(46, 1), (83, 0), (129, 1), (192, 1), (196, 1)])), (([(48, 1), (84, 0), (140, 1), (179, 1), (199, 1)], [(47, 1), (85, 0), (139, 1), (178, 1), (198, 1)]), ([(49, 1), (86, 0), (138, 1), (180, 1), (200, 1)], [(50, 1), (87, 0), (141, 1), (177, 1), (201, 1)]))), ((([(51, 1), (88, 0), (142, 1), (181, 1), (197, 1), (202, 1)], [(9, 1), (89, 0), (119, 1)]), ([(8, 1), (90, 0), (118, 1)], [(10, 1), (91, 0), (117, 1), (120, 1)])), (([(6, 1), (92, 0), (115, 1)], [(5, 1), (93, 0), (114, 1)]), ([(7, 1), (94, 0), (113, 1), (116, 1)], [(12, 1), (95, 0), (111, 1), (123, 1)]))))), ((((([(11, 1), (96, 0), (110, 1), (122, 1)], [(13, 1), (97, 0), (109, 1), (124, 1)]), ([(14, 1), (98, 0), (112, 1), (121, 1), (125, 1)], [(3, 1), (99, 0), (107, 1)])), (([(2, 1), (100, 0), (106, 1)], [(4, 1), (101, 0), (105, 1), (108, 1)]), ([(1, 1), (102, 0), (104, 1)], [(0, 2), (103, 0), (103, 3)]))), ((([(1, 3), (102, 3), (104, 0), (104, 4)], [(4, 1), (101, 1), (105, 0), (108, 1)]), ([(2, 3), (100, 3), (106, 0), (106, 4)], [(3, 3), (99, 3), (107, 0), (107, 4)])), (([(4, 4), (101, 4), (105, 4), (108, 0), (108, 5)], [(13, 1), (97, 1), (109, 0), (124, 1)]), ([(11, 1), (96, 1), (110, 0), (122, 1)], [(12, 1), (95, 1), (111, 0), (123, 1)])))), (((([(14, 1), (98, 1), (112, 0), (121, 1), (125, 1)], [(7, 1), (94, 1), (113, 0), (116, 1)]), ([(5, 3), (93, 3), (114, 0), (114, 4)], [(6, 3), (92, 3), (115, 0), (115, 4)])), (([(7, 4), (94, 4), (113, 4), (116, 0), (116, 5)], [(10, 1), (91, 1), (117, 0), (120, 1)]), ([(8, 3), (90, 3), (118, 0), (118, 4)], [(9, 3), (89, 3), (119, 0), (119, 4)]))), ((([(10, 4), (91, 4), (117, 4), (120, 0), (120, 5)], [(14, 1), (98, 1), (112, 1), (121, 0), (125, 1)]), ([(11, 4), (96, 4), (110, 4), (122, 0), (122, 5)], [(12, 4), (95, 4), (111, 4), (123, 0), (123, 5)])), (([(13, 4), (97, 4), (109, 4), (124, 0), (124, 5)], [(14, 5), (98, 5), (112, 5), (121, 5), (125, 0), (125, 6)]), ([(45, 1), (82, 1), (126, 0), (195, 1)], [(43, 1), (81, 1), (127, 0), (193, 1)]))))))), ((((((([(44, 1), (80, 1), (128, 0), (194, 1)], [(46, 1), (83, 1), (129, 0), (192, 1), (196, 1)]), ([(37, 1), (78, 1), (130, 0), (185, 1)], [(35, 1), (77, 1), (131, 0), (183, 1)])), (([(36, 1), (76, 1), (132, 0), (184, 1)], [(38, 1), (79, 1), (133, 0), (182, 1), (186, 1)]), ([(41, 1), (74, 1), (134, 0), (190, 1)], [(39, 1), (73, 1), (135, 0), (188, 1)]))), ((([(40, 1), (72, 1), (136, 0), (189, 1)], [(42, 1), (75, 1), (137, 0), (187, 1), (191, 1)]), ([(49, 1), (86, 1), (138, 0), (180, 1), (200, 1)], [(47, 1), (85, 1), (139, 0), (178, 1), (198, 1)])), (([(48, 1), (84, 1), (140, 0), (179, 1), (199, 1)], [(50, 1), (87, 1), (141, 0), (177, 1), (201, 1)]), ([(51, 1), (88, 1), (142, 0), (181, 1), (197, 1), (202, 1)], [(23, 1), (70, 1), (143, 0), (158, 1)])))), (((([(21, 1), (69, 1), (144, 0), (156, 1)], [(22, 1), (68, 1), (145, 0), (157, 1)]), ([(24, 1), (71, 1), (146, 0), (155, 1), (159, 1)], [(17, 1), (67, 1), (147, 0), (150, 1)])), (([(15, 3), (66, 3), (148, 0), (148, 4)], [(16, 3), (65, 3), (149, 0), (149, 4)]), ([(17, 4), (67, 4), (147, 4), (150, 0), (150, 5)], [(20, 1), (64, 1), (151, 0), (154, 1)]))), ((([(18, 3), (63, 3), (152, 0), (152, 4)], [(19, 3), (62, 3), (153, 0), (153, 4)]), ([(20, 4), (64, 4), (151, 4), (154, 0), (154, 5)], [(24, 1), (71, 1), (146, 1), (155, 0), (159, 1)])), (([(21, 4), (69, 4), (144, 4), (156, 0), (156, 5)], [(22, 4), (68, 4), (145, 4), (157, 0), (157, 5)]), ([(23, 4), (70, 4), (143, 4), (158, 0), (158, 5)], [(24, 5), (71, 5), (146, 5), (155, 5), (159, 0), (159, 6)]))))), ((((([(33, 1), (60, 1), (160, 0), (175, 1)], [(31, 1), (59, 1), (161, 0), (173, 1)]), ([(32, 1), (58, 1), (162, 0), (174, 1)], [(34, 1), (61, 1), (163, 0), (172, 1), (176, 1)])), (([(27, 1), (57, 1), (164, 0), (167, 1)], [(25, 3), (56, 3), (165, 0), (165, 4)]), ([(26, 3), (55, 3), (166, 0), (166, 4)], [(27, 4), (57, 4), (164, 4), (167, 0), (167, 5)]))), ((([(30, 1), (54, 1), (168, 0), (171, 1)], [(28, 3), (53, 3), (169, 0), (169, 4)]), ([(29, 3), (52, 3), (170, 0), (170, 4)], [(30, 4), (54, 4), (168, 4), (171, 0), (171, 5)])), (([(34, 1), (61, 1), (163, 1), (172, 0), (176, 1)], [(31, 4), (59, 4), (161, 4), (173, 0), (173, 5)]), ([(32, 4), (58, 4), (162, 4), (174, 0), (174, 5)], [(33, 4), (60, 4), (160, 4), (175, 0), (175, 5)])))), (((([(34, 5), (61, 5), (163, 5), (172, 5), (176, 0), (176, 6)], [(50, 1), (87, 1), (141, 1), (177, 0), (201, 1)]), ([(47, 1), (85, 1), (139, 1), (178, 0), (198, 1)], [(48, 1), (84, 1), (140, 1), (179, 0), (199, 1)])), (([(49, 1), (86, 1), (138, 1), (180, 0), (200, 1)], [(51, 1), (88, 1), (142, 1), (181, 0), (197, 1), (202, 1)]), ([(38, 1), (79, 1), (133, 1), (182, 0), (186, 1)], [(35, 4), (77, 4), (131, 4), (183, 0), (183, 5)]))), ((([(36, 4), (76, 4), (132, 4), (184, 0), (184, 5)], [(37, 4), (78, 4), (130, 4), (185, 0), (185, 5)]), ([(38, 5), (79, 5), (133, 5), (182, 5), (186, 0), (186, 6)], [(42, 1), (75, 1), (137, 1), (187, 0), (191, 1)])), (([(39, 4), (73, 4), (135, 4), (188, 0), (188, 5)], [(40, 4), (72, 4), (136, 4), (189, 0), (189, 5)]), ([(41, 4), (74, 4), (134, 4), (190, 0), (190, 5)], [(42, 5), (75, 5), (137, 5), (187, 5), (191, 0), (191, 6)])))))), (((((([(46, 1), (83, 1), (129, 1), (192, 0), (196, 1)], [(43, 4), (81, 4), (127, 4), (193, 0), (193, 5)]), ([(44, 4), (80, 4), (128, 4), (194, 0), (194, 5)], [(45, 4), (82, 4), (126, 4), (195, 0), (195, 5)])), (([(46, 5), (83, 5), (129, 5), (192, 5), (196, 0), (196, 6)], [(51, 1), (88, 1), (142, 1), (181, 1), (197, 0), (202, 1)]), ([(47, 5), (85, 5), (139, 5), (178, 5), (198, 0), (198, 6)], [(48, 5), (84, 5), (140, 5), (179, 5), (199, 0), (199, 6)]))), ((([(49, 5), (86, 5), (138, 5), (180, 5), (200, 0), (200, 6)], [(50, 5), (87, 5), (141, 5), (177, 5), (201, 0), (201, 6)]), ([(51, 6), (88, 6), (142, 6), (181, 6), (197, 6), (202, 0), (202, 7)], [])), (([], []), ([], [])))), (((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))), ((((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], [])))), (((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))))))

private def inB : V8 (List (Nat × Nat)) :=
  (((((((([(0, 2), (52, 1)], [(0, 3), (52, 1), (52, 4)]), ([(1, 2), (53, 1), (54, 1)], [(1, 0), (53, 1), (54, 0)])), (([(1, 4), (53, 4), (54, 1), (54, 5)], [(2, 2), (55, 1), (58, 1)]), ([(2, 0), (55, 1), (58, 0)], [(2, 4), (55, 4), (58, 1), (58, 5)]))), ((([(3, 2), (56, 1), (60, 1)], [(3, 0), (56, 1), (60, 0)]), ([(3, 4), (56, 4), (60, 1), (60, 5)], [(4, 2), (57, 1), (59, 1), (61, 1)])), (([(4, 0), (57, 1), (59, 0), (61, 0)], [(4, 0), (57, 0), (59, 1), (61, 0)]), ([(4, 5), (57, 5), (59, 5), (61, 1), (61, 6)], [(5, 2), (62, 1), (72, 1)])))), (((([(5, 0), (62, 1), (72, 0)], [(5, 4), (62, 4), (72, 1), (72, 5)]), ([(6, 2), (63, 1), (74, 1)], [(6, 0), (63, 1), (74, 0)])), (([(6, 4), (63, 4), (74, 1), (74, 5)], [(7, 2), (64, 1), (73, 1), (75, 1)]), ([(7, 0), (64, 1), (73, 0), (75, 0)], [(7, 0), (64, 0), (73, 1), (75, 0)]))), ((([(7, 5), (64, 5), (73, 5), (75, 1), (75, 6)], [(8, 2), (65, 1), (80, 1)]), ([(8, 0), (65, 1), (80, 0)], [(8, 4), (65, 4), (80, 1), (80, 5)])), (([(9, 2), (66, 1), (82, 1)], [(9, 0), (66, 1), (82, 0)]), ([(9, 4), (66, 4), (82, 1), (82, 5)], [(10, 2), (67, 1), (81, 1), (83, 1)]))))), ((((([(10, 0), (67, 1), (81, 0), (83, 0)], [(10, 0), (67, 0), (81, 1), (83, 0)]), ([(10, 5), (67, 5), (81, 5), (83, 1), (83, 6)], [(11, 2), (68, 1), (76, 1), (84, 1)])), (([(11, 0), (68, 1), (76, 0), (84, 0)], [(11, 0), (68, 0), (76, 1), (84, 0)]), ([(11, 5), (68, 5), (76, 5), (84, 1), (84, 6)], [(12, 2), (69, 1), (78, 1), (86, 1)]))), ((([(12, 0), (69, 1), (78, 0), (86, 0)], [(12, 0), (69, 0), (78, 1), (86, 0)]), ([(12, 5), (69, 5), (78, 5), (86, 1), (86, 6)], [(13, 2), (70, 1), (77, 1), (87, 1)])), (([(13, 0), (70, 1), (77, 0), (87, 0)], [(13, 0), (70, 0), (77, 1), (87, 0)]), ([(13, 5), (70, 5), (77, 5), (87, 1), (87, 6)], [(14, 2), (71, 1), (79, 1), (85, 1), (88, 1)])))), (((([(14, 0), (71, 1), (79, 0), (85, 0), (88, 0)], [(14, 0), (71, 0), (79, 1), (85, 0), (88, 0)]), ([(14, 0), (71, 0), (79, 0), (85, 1), (88, 0)], [(14, 6), (71, 6), (79, 6), (85, 6), (88, 1), (88, 7)])), (([(15, 2), (89, 1), (126, 1)], [(15, 0), (89, 1), (126, 0)]), ([(15, 4), (89, 4), (126, 1), (126, 5)], [(16, 2), (90, 1), (128, 1)]))), ((([(16, 0), (90, 1), (128, 0)], [(16, 4), (90, 4), (128, 1), (128, 5)]), ([(17, 2), (91, 1), (127, 1), (129, 1)], [(17, 0), (91, 1), (127, 0), (129, 0)])), (([(17, 0), (91, 0), (127, 1), (129, 0)], [(17, 5), (91, 5), (127, 5), (129, 1), (129, 6)]), ([(18, 2), (92, 1), (134, 1)], [(18, 0), (92, 1), (134, 0)])))))), (((((([(18, 4), (92, 4), (134, 1), (134, 5)], [(19, 2), (93, 1), (136, 1)]), ([(19, 0), (93, 1), (136, 0)], [(19, 4), (93, 4), (136, 1), (136, 5)])), (([(20, 2), (94, 1), (135, 1), (137, 1)], [(20, 0), (94, 1), (135, 0), (137, 0)]), ([(20, 0), (94, 0), (135, 1), (137, 0)], [(20, 5), (94, 5), (135, 5), (137, 1), (137, 6)]))), ((([(21, 2), (95, 1), (130, 1), (138, 1)], [(21, 0), (95, 1), (130, 0), (138, 0)]), ([(21, 0), (95, 0), (130, 1), (138, 0)], [(21, 5), (95, 5), (130, 5), (138, 1), (138, 6)])), (([(22, 2), (96, 1), (132, 1), (140, 1)], [(22, 0), (96, 1), (132, 0), (140, 0)]), ([(22, 0), (96, 0), (132, 1), (140, 0)], [(22, 5), (96, 5), (132, 5), (140, 1), (140, 6)])))), (((([(23, 2), (97, 1), (131, 1), (141, 1)], [(23, 0), (97, 1), (131, 0), (141, 0)]), ([(23, 0), (97, 0), (131, 1), (141, 0)], [(23, 5), (97, 5), (131, 5), (141, 1), (141, 6)])), (([(24, 2), (98, 1), (133, 1), (139, 1), (142, 1)], [(24, 0), (98, 1), (133, 0), (139, 0), (142, 0)]), ([(24, 0), (98, 0), (133, 1), (139, 0), (142, 0)], [(24, 0), (98, 0), (133, 0), (139, 1), (142, 0)]))), ((([(24, 6), (98, 6), (133, 6), (139, 6), (142, 1), (142, 7)], [(25, 2), (99, 1), (160, 1)]), ([(25, 0), (99, 1), (160, 0)], [(25, 4), (99, 4), (160, 1), (160, 5)])), (([(26, 2), (100, 1), (162, 1)], [(26, 0), (100, 1), (162, 0)]), ([(26, 4), (100, 4), (162, 1), (162, 5)], [(27, 2), (101, 1), (161, 1), (163, 1)]))))), ((((([(27, 0), (101, 1), (161, 0), (163, 0)], [(27, 0), (101, 0), (161, 1), (163, 0)]), ([(27, 5), (101, 5), (161, 5), (163, 1), (163, 6)], [(28, 2), (102, 1), (168, 1)])), (([(28, 0), (102, 1), (168, 0)], [(28, 4), (102, 4), (168, 1), (168, 5)]), ([(29, 2), (103, 1), (170, 1)], [(29, 0), (103, 1), (170, 0)]))), ((([(29, 4), (103, 4), (170, 1), (170, 5)], [(30, 2), (104, 1), (169, 1), (171, 1)]), ([(30, 0), (104, 1), (169, 0), (171, 0)], [(30, 0), (104, 0), (169, 1), (171, 0)])), (([(30, 5), (104, 5), (169, 5), (171, 1), (171, 6)], [(31, 2), (105, 1), (164, 1), (172, 1)]), ([(31, 0), (105, 1), (164, 0), (172, 0)], [(31, 0), (105, 0), (164, 1), (172, 0)])))), (((([(31, 5), (105, 5), (164, 5), (172, 1), (172, 6)], [(32, 2), (106, 1), (166, 1), (174, 1)]), ([(32, 0), (106, 1), (166, 0), (174, 0)], [(32, 0), (106, 0), (166, 1), (174, 0)])), (([(32, 5), (106, 5), (166, 5), (174, 1), (174, 6)], [(33, 2), (107, 1), (165, 1), (175, 1)]), ([(33, 0), (107, 1), (165, 0), (175, 0)], [(33, 0), (107, 0), (165, 1), (175, 0)]))), ((([(33, 5), (107, 5), (165, 5), (175, 1), (175, 6)], [(34, 2), (108, 1), (167, 1), (173, 1), (176, 1)]), ([(34, 0), (108, 1), (167, 0), (173, 0), (176, 0)], [(34, 0), (108, 0), (167, 1), (173, 0), (176, 0)])), (([(34, 0), (108, 0), (167, 0), (173, 1), (176, 0)], [(34, 6), (108, 6), (167, 6), (173, 6), (176, 1), (176, 7)]), ([(35, 2), (109, 1), (143, 1), (177, 1)], [(35, 0), (109, 1), (143, 0), (177, 0)]))))))), ((((((([(35, 0), (109, 0), (143, 1), (177, 0)], [(35, 5), (109, 5), (143, 5), (177, 1), (177, 6)]), ([(36, 2), (110, 1), (145, 1), (179, 1)], [(36, 0), (110, 1), (145, 0), (179, 0)])), (([(36, 0), (110, 0), (145, 1), (179, 0)], [(36, 5), (110, 5), (145, 5), (179, 1), (179, 6)]), ([(37, 2), (111, 1), (144, 1), (180, 1)], [(37, 0), (111, 1), (144, 0), (180, 0)]))), ((([(37, 0), (111, 0), (144, 1), (180, 0)], [(37, 5), (111, 5), (144, 5), (180, 1), (180, 6)]), ([(38, 2), (112, 1), (146, 1), (178, 1), (181, 1)], [(38, 0), (112, 1), (146, 0), (178, 0), (181, 0)])), (([(38, 0), (112, 0), (146, 1), (178, 0), (181, 0)], [(38, 0), (112, 0), (146, 0), (178, 1), (181, 0)]), ([(38, 6), (112, 6), (146, 6), (178, 6), (181, 1), (181, 7)], [(39, 2), (113, 1), (151, 1), (187, 1)])))), (((([(39, 0), (113, 1), (151, 0), (187, 0)], [(39, 0), (113, 0), (151, 1), (187, 0)]), ([(39, 5), (113, 5), (151, 5), (187, 1), (187, 6)], [(40, 2), (114, 1), (153, 1), (189, 1)])), (([(40, 0), (114, 1), (153, 0), (189, 0)], [(40, 0), (114, 0), (153, 1), (189, 0)]), ([(40, 5), (114, 5), (153, 5), (189, 1), (189, 6)], [(41, 2), (115, 1), (152, 1), (190, 1)]))), ((([(41, 0), (115, 1), (152, 0), (190, 0)], [(41, 0), (115, 0), (152, 1), (190, 0)]), ([(41, 5), (115, 5), (152, 5), (190, 1), (190, 6)], [(42, 2), (116, 1), (154, 1), (188, 1), (191, 1)])), (([(42, 0), (116, 1), (154, 0), (188, 0), (191, 0)], [(42, 0), (116, 0), (154, 1), (188, 0), (191, 0)]), ([(42, 0), (116, 0), (154, 0), (188, 1), (191, 0)], [(42, 6), (116, 6), (154, 6), (188, 6), (191, 1), (191, 7)]))))), ((((([(43, 2), (117, 1), (147, 1), (192, 1)], [(43, 0), (117, 1), (147, 0), (192, 0)]), ([(43, 0), (117, 0), (147, 1), (192, 0)], [(43, 5), (117, 5), (147, 5), (192, 1), (192, 6)])), (([(44, 2), (118, 1), (149, 1), (194, 1)], [(44, 0), (118, 1), (149, 0), (194, 0)]), ([(44, 0), (118, 0), (149, 1), (194, 0)], [(44, 5), (118, 5), (149, 5), (194, 1), (194, 6)]))), ((([(45, 2), (119, 1), (148, 1), (195, 1)], [(45, 0), (119, 1), (148, 0), (195, 0)]), ([(45, 0), (119, 0), (148, 1), (195, 0)], [(45, 5), (119, 5), (148, 5), (195, 1), (195, 6)])), (([(46, 2), (120, 1), (150, 1), (193, 1), (196, 1)], [(46, 0), (120, 1), (150, 0), (193, 0), (196, 0)]), ([(46, 0), (120, 0), (150, 1), (193, 0), (196, 0)], [(46, 0), (120, 0), (150, 0), (193, 1), (196, 0)])))), (((([(46, 6), (120, 6), (150, 6), (193, 6), (196, 1), (196, 7)], [(47, 2), (121, 1), (155, 1), (182, 1), (197, 1)]), ([(47, 0), (121, 1), (155, 0), (182, 0), (197, 0)], [(47, 0), (121, 0), (155, 1), (182, 0), (197, 0)])), (([(47, 0), (121, 0), (155, 0), (182, 1), (197, 0)], [(47, 6), (121, 6), (155, 6), (182, 6), (197, 1), (197, 7)]), ([(48, 2), (122, 1), (157, 1), (184, 1), (199, 1)], [(48, 0), (122, 1), (157, 0), (184, 0), (199, 0)]))), ((([(48, 0), (122, 0), (157, 1), (184, 0), (199, 0)], [(48, 0), (122, 0), (157, 0), (184, 1), (199, 0)]), ([(48, 6), (122, 6), (157, 6), (184, 6), (199, 1), (199, 7)], [(49, 2), (123, 1), (156, 1), (185, 1), (200, 1)])), (([(49, 0), (123, 1), (156, 0), (185, 0), (200, 0)], [(49, 0), (123, 0), (156, 1), (185, 0), (200, 0)]), ([(49, 0), (123, 0), (156, 0), (185, 1), (200, 0)], [(49, 6), (123, 6), (156, 6), (185, 6), (200, 1), (200, 7)])))))), (((((([(50, 2), (124, 1), (158, 1), (183, 1), (201, 1)], [(50, 0), (124, 1), (158, 0), (183, 0), (201, 0)]), ([(50, 0), (124, 0), (158, 1), (183, 0), (201, 0)], [(50, 0), (124, 0), (158, 0), (183, 1), (201, 0)])), (([(50, 6), (124, 6), (158, 6), (183, 6), (201, 1), (201, 7)], [(51, 2), (125, 1), (159, 1), (186, 1), (198, 1), (202, 1)]), ([(51, 0), (125, 1), (159, 0), (186, 0), (198, 0), (202, 0)], [(51, 0), (125, 0), (159, 1), (186, 0), (198, 0), (202, 0)]))), ((([(51, 0), (125, 0), (159, 0), (186, 1), (198, 0), (202, 0)], [(51, 0), (125, 0), (159, 0), (186, 0), (198, 1), (202, 0)]), ([(51, 7), (125, 7), (159, 7), (186, 7), (198, 7), (202, 1), (202, 8)], [])), (([], []), ([], [])))), (((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))), ((((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], [])))), (((([], []), ([], [])), (([], []), ([], []))), ((([], []), ([], [])), (([], []), ([], []))))))))

private def stateMeta : V8 (Nat × Nat × Nat) :=
  (((((((((1, 5, 4), (2, 4, 4)), ((2, 4, 3), (2, 3, 3))), (((3, 3, 3), (2, 4, 3)), ((2, 3, 3), (3, 3, 3)))), ((((2, 3, 2), (2, 2, 2)), ((3, 2, 2), (3, 3, 2))), (((3, 2, 2), (3, 2, 2)), ((4, 2, 2), (2, 4, 3))))), (((((2, 3, 3), (3, 3, 3)), ((2, 3, 2), (2, 2, 2))), (((3, 2, 2), (3, 3, 2)), ((3, 2, 2), (3, 2, 2)))), ((((4, 2, 2), (2, 3, 2)), ((2, 2, 2), (3, 2, 2))), (((2, 2, 1), (2, 1, 1)), ((3, 1, 1), (3, 2, 1)))))), ((((((3, 1, 1), (3, 1, 1)), ((4, 1, 1), (3, 3, 2))), (((3, 2, 2), (3, 2, 2)), ((4, 2, 2), (3, 2, 1)))), ((((3, 1, 1), (3, 1, 1)), ((4, 1, 1), (3, 2, 1))), (((3, 1, 1), (3, 1, 1)), ((4, 1, 1), (4, 2, 1))))), (((((4, 1, 1), (4, 1, 1)), ((4, 1, 1), (5, 1, 1))), (((2, 4, 3), (2, 3, 3)), ((3, 3, 3), (2, 3, 2)))), ((((2, 2, 2), (3, 2, 2)), ((3, 3, 2), (3, 2, 2))), (((3, 2, 2), (4, 2, 2)), ((2, 3, 2), (2, 2, 2))))))), (((((((3, 2, 2), (2, 2, 1)), ((2, 1, 1), (3, 1, 1))), (((3, 2, 1), (3, 1, 1)), ((3, 1, 1), (4, 1, 1)))), ((((3, 3, 2), (3, 2, 2)), ((3, 2, 2), (4, 2, 2))), (((3, 2, 1), (3, 1, 1)), ((3, 1, 1), (4, 1, 1))))), (((((3, 2, 1), (3, 1, 1)), ((3, 1, 1), (4, 1, 1))), (((4, 2, 1), (4, 1, 1)), ((4, 1, 1), (4, 1, 1)))), ((((5, 1, 1), (2, 3, 2)), ((2, 2, 2), (3, 2, 2))), (((2, 2, 1), (2, 1, 1)), ((3, 1, 1), (3, 2, 1)))))), ((((((3, 1, 1), (3, 1, 1)), ((4, 1, 1), (2, 2, 1))), (((2, 1, 1), (3, 1, 1)), ((2, 1, 0), (2, 0, 0)))), ((((3, 0, 0), (3, 1, 0)), ((3, 0, 0), (3, 0, 0))), (((4, 0, 0), (3, 2, 1)), ((3, 1, 1), (3, 1, 1))))), (((((4, 1, 1), (3, 1, 0)), ((3, 0, 0), (3, 0, 0))), (((4, 0, 0), (3, 1, 0)), ((3, 0, 0), (3, 0, 0)))), ((((4, 0, 0), (4, 1, 0)), ((4, 0, 0), (4, 0, 0))), (((4, 0, 0), (5, 0, 0)), ((3, 3, 2), (3, 2, 2)))))))), ((((((((3, 2, 2), (4, 2, 2)), ((3, 2, 1), (3, 1, 1))), (((3, 1, 1), (4, 1, 1)), ((3, 2, 1), (3, 1, 1)))), ((((3, 1, 1), (4, 1, 1)), ((4, 2, 1), (4, 1, 1))), (((4, 1, 1), (4, 1, 1)), ((5, 1, 1), (3, 2, 1))))), (((((3, 1, 1), (3, 1, 1)), ((4, 1, 1), (3, 1, 0))), (((3, 0, 0), (3, 0, 0)), ((4, 0, 0), (3, 1, 0)))), ((((3, 0, 0), (3, 0, 0)), ((4, 0, 0), (4, 1, 0))), (((4, 0, 0), (4, 0, 0)), ((4, 0, 0), (5, 0, 0)))))), ((((((3, 2, 1), (3, 1, 1)), ((3, 1, 1), (4, 1, 1))), (((3, 1, 0), (3, 0, 0)), ((3, 0, 0), (4, 0, 0)))), ((((3, 1, 0), (3, 0, 0)), ((3, 0, 0), (4, 0, 0))), (((4, 1, 0), (4, 0, 0)), ((4, 0, 0), (4, 0, 0))))), (((((5, 0, 0), (4, 2, 1)), ((4, 1, 1), (4, 1, 1))), (((4, 1, 1), (5, 1, 1)), ((4, 1, 0), (4, 0, 0)))), ((((4, 0, 0), (4, 0, 0)), ((5, 0, 0), (4, 1, 0))), (((4, 0, 0), (4, 0, 0)), ((4, 0, 0), (5, 0, 0))))))), (((((((4, 1, 0), (4, 0, 0)), ((4, 0, 0), (4, 0, 0))), (((5, 0, 0), (5, 1, 0)), ((5, 0, 0), (5, 0, 0)))), ((((5, 0, 0), (5, 0, 0)), ((6, 0, 0), (0, 0, 0))), (((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))))), (((((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))), (((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0)))), ((((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))), (((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0)))))), ((((((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))), (((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0)))), ((((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))), (((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))))), (((((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))), (((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0)))), ((((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0))), (((0, 0, 0), (0, 0, 0)), ((0, 0, 0), (0, 0, 0)))))))))
/-! ### Integer & Polynomial DP definitions -/

def sumRow {R : Type} [Add R] [Mul R] [Zero R] (w : Nat → R) (v : V8 R) : List (Nat × Nat) → R
  | [] => 0
  | (i, t) :: rs => w t * get8 v i + sumRow w v rs

private lemma sumRow_eq_list_sum {R : Type} [AddCommMonoid R] [Mul R]
    (w : Nat → R) (v : V8 R) (l : List (Nat × Nat)) :
    sumRow w v l = (l.map fun p => w p.2 * get8 v p.1).sum := by
  induction l with
  | nil => rfl
  | cons p rs ih => simp [sumRow, ih]

def wA (N D : Int) : Nat → Int
  | 0 => N - D
  | 1 => -D
  | k => -(N - Int.ofNat (k - 1) * D)

def wB (N D : Int) : Nat → Int
  | 0 => D * D
  | 1 => -(D * (N - D))
  | 2 => (N - D) * (N - D)
  | k => D * (N - Int.ofNat (k - 2) * D)

def stepOnce (N D : Int) (v : V8 Int) : V8 Int :=
  let v1 := mapV8 (sumRow (wA N D) v) inA
  mapV8 (sumRow (wB N D) v1) inB

def iterStep (N D : Int) : Nat → V8 Int → V8 Int
  | 0, v => v
  | n + 1, v => iterStep N D n (stepOnce N D v)

def fallingInt (N D : Int) : Nat → Int
  | 0 => 1
  | r + 1 => fallingInt N D r * (N - Int.ofNat r * D)

def initEntry (N D : Int) (m : Nat × Nat × Nat) : Int :=
  if m.1 == 0 then 0 else
    fallingInt N D m.1 * D ^ (6 - m.1) * (N - D) ^ m.2.1 * (-D) ^ (5 - m.2.1)

def initVec (N D : Int) : V8 Int := mapV8 (initEntry N D) stateMeta

def closeEntry (N D : Int) (m : Nat × Nat × Nat) (x : Int) : Int :=
  if m.1 == 0 then 0 else (N - D) ^ m.2.2 * (-D) ^ (4 - m.2.2) * x

def evalTotal (N D : Int) (L : Nat) : Int :=
  dotV8 (closeEntry N D) stateMeta (iterStep N D L (initVec N D))

/-! ### Polynomial DP definitions -/

noncomputable def wAPoly : Nat → Polynomial ℝ
  | 0 => Polynomial.X - 1
  | 1 => -1
  | k => -(Polynomial.X - Polynomial.C ((k - 1 : Nat) : ℝ))

noncomputable def wBPoly : Nat → Polynomial ℝ
  | 0 => 1
  | 1 => -(Polynomial.X - 1)
  | 2 => (Polynomial.X - 1) ^ 2
  | k => Polynomial.X - Polynomial.C ((k - 2 : Nat) : ℝ)

noncomputable def fallingPoly : Nat → Polynomial ℝ
  | 0 => 1
  | r + 1 => fallingPoly r * (Polynomial.X - Polynomial.C (r : ℝ))

noncomputable def initEntryPoly (m : Nat × Nat × Nat) : Polynomial ℝ :=
  if m.1 == 0 then 0 else
    fallingPoly m.1 * (Polynomial.X - 1) ^ m.2.1 * (-1 : Polynomial ℝ) ^ (5 - m.2.1)

noncomputable def initVecPoly : V8 (Polynomial ℝ) :=
  mapV8 initEntryPoly stateMeta

noncomputable def stepAPoly (v : V8 (Polynomial ℝ)) : V8 (Polynomial ℝ) :=
  mapV8 (sumRow wAPoly v) inA

noncomputable def stepBPoly (v : V8 (Polynomial ℝ)) : V8 (Polynomial ℝ) :=
  mapV8 (sumRow wBPoly v) inB

noncomputable def stepOncePoly (v : V8 (Polynomial ℝ)) : V8 (Polynomial ℝ) :=
  stepBPoly (stepAPoly v)

noncomputable def dpPoly : Nat → V8 (Polynomial ℝ)
  | 0 => initVecPoly
  | n + 1 => stepOncePoly (dpPoly n)

noncomputable def closeEntryPoly (m : Nat × Nat × Nat) (p : Polynomial ℝ) : Polynomial ℝ :=
  if m.1 == 0 then 0 else (Polynomial.X - 1) ^ m.2.2 * (-1 : Polynomial ℝ) ^ (4 - m.2.2) * p

noncomputable def totalPoly (L : Nat) : Polynomial ℝ :=
  dotV8 closeEntryPoly stateMeta (dpPoly L)

/-! ### Rational scaling: evalTotal N D L = D^(15 + 3*L) * (totalPoly L).eval (N / D) -/

private lemma wA_cast (N D : Int) (hD : (D : ℝ) ≠ 0) (t : Nat) :
    (wA N D t : ℝ) = (D : ℝ) * (wAPoly t).eval ((N : ℝ) / (D : ℝ)) := by
  match t with
  | 0 => simp [wA, wAPoly]; field_simp
  | 1 => simp [wA, wAPoly]
  | k + 2 =>
    simp only [wA, wAPoly, Int.ofNat_eq_natCast, Polynomial.eval_neg,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    field_simp

private lemma wB_cast (N D : Int) (hD : (D : ℝ) ≠ 0) (t : Nat) :
    (wB N D t : ℝ) = (D : ℝ) ^ 2 * (wBPoly t).eval ((N : ℝ) / (D : ℝ)) := by
  match t with
  | 0 => simp [wB, wBPoly]; ring
  | 1 => simp [wB, wBPoly]; field_simp; ring
  | 2 => simp [wB, wBPoly]; field_simp
  | k + 3 =>
    simp only [wB, wBPoly, Int.ofNat_eq_natCast, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    push_cast
    field_simp

private lemma fallingInt_cast (N D : Int) (hD : (D : ℝ) ≠ 0) (r : Nat) :
    (fallingInt N D r : ℝ) = (D : ℝ) ^ r * (fallingPoly r).eval ((N : ℝ) / (D : ℝ)) := by
  induction r with
  | zero => simp [fallingInt, fallingPoly]
  | succ r ih =>
    simp only [fallingInt, fallingPoly, Int.cast_mul, Int.cast_sub, Int.ofNat_eq_natCast,
      Int.cast_natCast, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, pow_succ]
    field_simp

private lemma stateMeta_bounds :
    allV8 (fun m => m.1 ≤ 6 && m.2.1 ≤ 5 && m.2.2 ≤ 4) stateMeta = true := by
  decide

private lemma stateMeta_bounds_of_lt (i : Nat) :
    (get8 stateMeta i).1 ≤ 6 ∧ (get8 stateMeta i).2.1 ≤ 5 ∧ (get8 stateMeta i).2.2 ≤ 4 := by
  have h := allV8_get8 _ stateMeta stateMeta_bounds i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma initEntry_cast (N D : Int) (hD : (D : ℝ) ≠ 0) (m : Nat × Nat × Nat)
    (h1 : m.1 ≤ 6) (h2 : m.2.1 ≤ 5) :
    (initEntry N D m : ℝ) = (D : ℝ) ^ 11 * (initEntryPoly m).eval ((N : ℝ) / (D : ℝ)) := by
  unfold initEntry initEntryPoly
  split_ifs with h0
  · simp
  · push_cast
    rw [fallingInt_cast N D hD m.1]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg]
    have hsub : ((N : ℝ) / (D : ℝ) - 1) ^ m.2.1 =
        ((N : ℝ) - (D : ℝ)) ^ m.2.1 / (D : ℝ) ^ m.2.1 := by
      rw [← div_pow]; congr 1; field_simp
    have hneg : (-(D : ℝ)) ^ (5 - m.2.1) =
        (-1 : ℝ) ^ (5 - m.2.1) * (D : ℝ) ^ (5 - m.2.1) := by
      rw [← mul_pow]; congr 1; ring
    have h11 : (D : ℝ) ^ 11 =
        (D : ℝ) ^ m.1 * (D : ℝ) ^ (6 - m.1) * (D : ℝ) ^ (5 - m.2.1) * (D : ℝ) ^ m.2.1 := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    rw [hsub, hneg, h11]
    have hDp : (D : ℝ) ^ m.2.1 ≠ 0 := pow_ne_zero _ hD
    field_simp

private lemma inA_lt :
    allV8 (fun l => l.all (fun p => p.1 < 256)) inA = true := by decide

private lemma inB_lt :
    allV8 (fun l => l.all (fun p => p.1 < 256)) inB = true := by decide

private lemma sumRow_cast_scale {N D : Int} (_hD : (D : ℝ) ≠ 0) {k e : Nat}
    (wI : Nat → Int) (wP : Nat → Polynomial ℝ)
    (hw : ∀ t, (wI t : ℝ) = (D : ℝ) ^ k * (wP t).eval ((N : ℝ) / (D : ℝ)))
    (vI : V8 Int) (vP : V8 (Polynomial ℝ))
    (hv : ∀ i < 256, ((get8 vI i : Int) : ℝ) = (D : ℝ) ^ e * (get8 vP i).eval ((N : ℝ) / (D : ℝ)))
    (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.1 < 256) :
    ((sumRow wI vI l : Int) : ℝ) =
      (D : ℝ) ^ (e + k) * (sumRow wP vP l).eval ((N : ℝ) / (D : ℝ)) := by
  induction l with
  | nil => simp [sumRow]
  | cons p rs ih =>
    have hp : p.1 < 256 := hl p List.mem_cons_self
    have hrs : ∀ q ∈ rs, q.1 < 256 := fun q hq => hl q (List.mem_cons_of_mem p hq)
    simp only [sumRow, Int.cast_add, Int.cast_mul, Polynomial.eval_add, Polynomial.eval_mul]
    rw [hw p.2, hv p.1 hp, ih hrs, pow_add]
    ring

private lemma stepOnce_cast (N D : Int) (hD : (D : ℝ) ≠ 0) {e : Nat}
    (vI : V8 Int) (vP : V8 (Polynomial ℝ))
    (hv : ∀ i < 256, ((get8 vI i : Int) : ℝ) = (D : ℝ) ^ e * (get8 vP i).eval ((N : ℝ) / (D : ℝ))) :
    ∀ j < 256, ((get8 (stepOnce N D vI) j : Int) : ℝ) =
      (D : ℝ) ^ (e + 3) * (get8 (stepOncePoly vP) j).eval ((N : ℝ) / (D : ℝ)) := by
  have hv1 : ∀ j < 256, ((get8 (mapV8 (sumRow (wA N D) vI) inA) j : Int) : ℝ) =
      (D : ℝ) ^ (e + 1) * (get8 (stepAPoly vP) j).eval ((N : ℝ) / (D : ℝ)) := by
    intro j _
    rw [stepAPoly, get8_mapV8, get8_mapV8]
    have hl : ∀ p ∈ get8 inA j, p.1 < 256 := fun p hp =>
      decide_eq_true_eq.mp (List.all_eq_true.mp (allV8_get8 _ inA inA_lt j) p hp)
    exact sumRow_cast_scale hD (wA N D) wAPoly (fun t => by rw [pow_one]; exact wA_cast N D hD t)
      vI vP hv (get8 inA j) hl
  intro j _
  rw [stepOnce, stepOncePoly, stepBPoly, get8_mapV8, get8_mapV8]
  have hl : ∀ p ∈ get8 inB j, p.1 < 256 := fun p hp =>
    decide_eq_true_eq.mp (List.all_eq_true.mp (allV8_get8 _ inB inB_lt j) p hp)
  have h2 := sumRow_cast_scale hD (wB N D) wBPoly (wB_cast N D hD)
    (mapV8 (sumRow (wA N D) vI) inA) (stepAPoly vP) hv1 (get8 inB j) hl
  simpa [Nat.add_assoc] using h2

private lemma iterStep_eq_shift (N D : Int) :
    ∀ n v, iterStep N D (n + 1) v = stepOnce N D (iterStep N D n v) := by
  intro n
  induction n with
  | zero => intro v; rfl
  | succ n ih =>
    intro v
    change iterStep N D (n + 1) (stepOnce N D v) = stepOnce N D (iterStep N D n (stepOnce N D v))
    exact ih (stepOnce N D v)

private lemma iterStep_cast (N D : Int) (hD : (D : ℝ) ≠ 0) (L : Nat) :
    ∀ i < 256, ((get8 (iterStep N D L (initVec N D)) i : Int) : ℝ) =
      (D : ℝ) ^ (11 + 3 * L) * (get8 (dpPoly L) i).eval ((N : ℝ) / (D : ℝ)) := by
  induction L with
  | zero =>
    intro i _
    simp only [iterStep, dpPoly, initVec, initVecPoly, get8_mapV8, mul_zero, add_zero]
    have hb := stateMeta_bounds_of_lt i
    exact initEntry_cast N D hD (get8 stateMeta i) hb.1 hb.2.1
  | succ L ih =>
    intro i hi
    rw [iterStep_eq_shift, dpPoly]
    have h := stepOnce_cast N D hD (iterStep N D L (initVec N D)) (dpPoly L) ih i hi
    have hexp : 11 + 3 * L + 3 = 11 + 3 * (L + 1) := by omega
    rwa [hexp] at h

theorem evalTotal_cast (N D : Int) (hD : (D : ℝ) ≠ 0) (L : Nat) :
    (evalTotal N D L : ℝ) =
      (D : ℝ) ^ (15 + 3 * L) * (totalPoly L).eval ((N : ℝ) / (D : ℝ)) := by
  unfold evalTotal totalPoly
  rw [dotV8_eq_sum, dotV8_eq_sum, Int.cast_sum, Polynomial.eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi256 : i < 256 := mem_range.mp hi
  have hb := stateMeta_bounds_of_lt i
  unfold closeEntry closeEntryPoly
  split_ifs with h0
  · simp
  · push_cast
    rw [iterStep_cast N D hD L i hi256]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg]
    have hsub : ((N : ℝ) / (D : ℝ) - 1) ^ (get8 stateMeta i).2.2 =
        ((N : ℝ) - (D : ℝ)) ^ (get8 stateMeta i).2.2 / (D : ℝ) ^ (get8 stateMeta i).2.2 := by
      rw [← div_pow]; congr 1; field_simp
    have hneg : (-(D : ℝ)) ^ (4 - (get8 stateMeta i).2.2) =
        (-1 : ℝ) ^ (4 - (get8 stateMeta i).2.2) * (D : ℝ) ^ (4 - (get8 stateMeta i).2.2) := by
      rw [← mul_pow]; congr 1; ring
    have hexp : (D : ℝ) ^ (15 + 3 * L) =
        (D : ℝ) ^ (4 - (get8 stateMeta i).2.2) * (D : ℝ) ^ (11 + 3 * L) *
          (D : ℝ) ^ (get8 stateMeta i).2.2 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hsub, hneg, hexp]
    have hDp : (D : ℝ) ^ (get8 stateMeta i).2.2 ≠ 0 := pow_ne_zero _ hD
    field_simp



/-! ### Indexed V8 and list-flattening helpers (depth 8) -/

def allIdxV1 {α} (p : Nat → α → Bool) (b : Nat) (v : V1 α) : Bool := p b v.1 && p (b + 1) v.2
def allIdxV2 {α} (p : Nat → α → Bool) (b : Nat) (v : V2 α) : Bool := allIdxV1 p b v.1 && allIdxV1 p (b + 2) v.2
def allIdxV3 {α} (p : Nat → α → Bool) (b : Nat) (v : V3 α) : Bool := allIdxV2 p b v.1 && allIdxV2 p (b + 4) v.2
def allIdxV4 {α} (p : Nat → α → Bool) (b : Nat) (v : V4 α) : Bool := allIdxV3 p b v.1 && allIdxV3 p (b + 8) v.2
def allIdxV5 {α} (p : Nat → α → Bool) (b : Nat) (v : V5 α) : Bool := allIdxV4 p b v.1 && allIdxV4 p (b + 16) v.2
def allIdxV6 {α} (p : Nat → α → Bool) (b : Nat) (v : V6 α) : Bool := allIdxV5 p b v.1 && allIdxV5 p (b + 32) v.2
def allIdxV7 {α} (p : Nat → α → Bool) (b : Nat) (v : V7 α) : Bool := allIdxV6 p b v.1 && allIdxV6 p (b + 64) v.2
def allIdxV8 {α} (p : Nat → α → Bool) (v : V8 α) : Bool := allIdxV7 p 0 v.1 && allIdxV7 p 128 v.2

private lemma allIdxV1_get1 {α} (p : Nat → α → Bool) (b : Nat) (v : V1 α)
    (h : allIdxV1 p b v = true) {i : Nat} (hi : i < 2) : p (b + i) (get1 v i) = true := by
  simp only [allIdxV1, Bool.and_eq_true] at h
  unfold get1
  split_ifs with h0
  · have hi0 : i = 0 := beq_iff_eq.mp h0; subst hi0; simpa using h.1
  · have hi1 : i = 1 := by have : i ≠ 0 := fun hc => h0 (beq_iff_eq.mpr hc); omega
    subst hi1; exact h.2
private lemma allIdxV2_get2 {α} (p : Nat → α → Bool) (b : Nat) (v : V2 α)
    (h : allIdxV2 p b v = true) {i : Nat} (hi : i < 4) : p (b + i) (get2 v i) = true := by
  simp only [allIdxV2, Bool.and_eq_true] at h
  unfold get2; split_ifs with h0
  · exact allIdxV1_get1 p b v.1 h.1 h0
  · have h1 := allIdxV1_get1 p (b + 2) v.2 h.2 (by omega : i - 2 < 2)
    rwa [show b + 2 + (i - 2) = b + i by omega] at h1
private lemma allIdxV3_get3 {α} (p : Nat → α → Bool) (b : Nat) (v : V3 α)
    (h : allIdxV3 p b v = true) {i : Nat} (hi : i < 8) : p (b + i) (get3 v i) = true := by
  simp only [allIdxV3, Bool.and_eq_true] at h
  unfold get3; split_ifs with h0
  · exact allIdxV2_get2 p b v.1 h.1 h0
  · have h1 := allIdxV2_get2 p (b + 4) v.2 h.2 (by omega : i - 4 < 4)
    rwa [show b + 4 + (i - 4) = b + i by omega] at h1
private lemma allIdxV4_get4 {α} (p : Nat → α → Bool) (b : Nat) (v : V4 α)
    (h : allIdxV4 p b v = true) {i : Nat} (hi : i < 16) : p (b + i) (get4 v i) = true := by
  simp only [allIdxV4, Bool.and_eq_true] at h
  unfold get4; split_ifs with h0
  · exact allIdxV3_get3 p b v.1 h.1 h0
  · have h1 := allIdxV3_get3 p (b + 8) v.2 h.2 (by omega : i - 8 < 8)
    rwa [show b + 8 + (i - 8) = b + i by omega] at h1
private lemma allIdxV5_get5 {α} (p : Nat → α → Bool) (b : Nat) (v : V5 α)
    (h : allIdxV5 p b v = true) {i : Nat} (hi : i < 32) : p (b + i) (get5 v i) = true := by
  simp only [allIdxV5, Bool.and_eq_true] at h
  unfold get5; split_ifs with h0
  · exact allIdxV4_get4 p b v.1 h.1 h0
  · have h1 := allIdxV4_get4 p (b + 16) v.2 h.2 (by omega : i - 16 < 16)
    rwa [show b + 16 + (i - 16) = b + i by omega] at h1
private lemma allIdxV6_get6 {α} (p : Nat → α → Bool) (b : Nat) (v : V6 α)
    (h : allIdxV6 p b v = true) {i : Nat} (hi : i < 64) : p (b + i) (get6 v i) = true := by
  simp only [allIdxV6, Bool.and_eq_true] at h
  unfold get6; split_ifs with h0
  · exact allIdxV5_get5 p b v.1 h.1 h0
  · have h1 := allIdxV5_get5 p (b + 32) v.2 h.2 (by omega : i - 32 < 32)
    rwa [show b + 32 + (i - 32) = b + i by omega] at h1
private lemma allIdxV7_get7 {α} (p : Nat → α → Bool) (b : Nat) (v : V7 α)
    (h : allIdxV7 p b v = true) {i : Nat} (hi : i < 128) : p (b + i) (get7 v i) = true := by
  simp only [allIdxV7, Bool.and_eq_true] at h
  unfold get7; split_ifs with h0
  · exact allIdxV6_get6 p b v.1 h.1 h0
  · have h1 := allIdxV6_get6 p (b + 64) v.2 h.2 (by omega : i - 64 < 64)
    rwa [show b + 64 + (i - 64) = b + i by omega] at h1
private lemma allIdxV8_get8 {α} (p : Nat → α → Bool) (v : V8 α)
    (h : allIdxV8 p v = true) {i : Nat} (hi : i < 256) : p i (get8 v i) = true := by
  simp only [allIdxV8, Bool.and_eq_true] at h
  unfold get8; split_ifs with h0
  · have h1 := allIdxV7_get7 p 0 v.1 h.1 h0; simpa using h1
  · have h1 := allIdxV7_get7 p 128 v.2 h.2 (by omega : i - 128 < 128)
    rwa [show 128 + (i - 128) = i by omega] at h1

def sumV1 {α} (f : α → Nat) (v : V1 α) : Nat := f v.1 + f v.2
def sumV2 {α} (f : α → Nat) (v : V2 α) : Nat := sumV1 f v.1 + sumV1 f v.2
def sumV3 {α} (f : α → Nat) (v : V3 α) : Nat := sumV2 f v.1 + sumV2 f v.2
def sumV4 {α} (f : α → Nat) (v : V4 α) : Nat := sumV3 f v.1 + sumV3 f v.2
def sumV5 {α} (f : α → Nat) (v : V5 α) : Nat := sumV4 f v.1 + sumV4 f v.2
def sumV6 {α} (f : α → Nat) (v : V6 α) : Nat := sumV5 f v.1 + sumV5 f v.2
def sumV7 {α} (f : α → Nat) (v : V7 α) : Nat := sumV6 f v.1 + sumV6 f v.2
def sumV8 {α} (f : α → Nat) (v : V8 α) : Nat := sumV7 f v.1 + sumV7 f v.2

private lemma sumV8_eq_dotV8 {α} (f : α → Nat) (v : V8 α) :
    sumV8 f v = dotV8 (fun a _ => f a) v v := rfl

private lemma sumV8_eq_sum {α} (f : α → Nat) (v : V8 α) :
    sumV8 f v = ∑ i ∈ range 256, f (get8 v i) := by
  rw [sumV8_eq_dotV8, dotV8_eq_sum]

def toListV1 {α} (v : V1 α) : List α := [v.1, v.2]
def toListV2 {α} (v : V2 α) : List α := toListV1 v.1 ++ toListV1 v.2
def toListV3 {α} (v : V3 α) : List α := toListV2 v.1 ++ toListV2 v.2
def toListV4 {α} (v : V4 α) : List α := toListV3 v.1 ++ toListV3 v.2
def toListV5 {α} (v : V5 α) : List α := toListV4 v.1 ++ toListV4 v.2
def toListV6 {α} (v : V6 α) : List α := toListV5 v.1 ++ toListV5 v.2
def toListV7 {α} (v : V7 α) : List α := toListV6 v.1 ++ toListV6 v.2
def toListV8 {α} (v : V8 α) : List α := toListV7 v.1 ++ toListV7 v.2

private lemma toListV1_len {α} (v : V1 α) : (toListV1 v).length = 2 := rfl
private lemma toListV2_len {α} (v : V2 α) : (toListV2 v).length = 4 := by simp [toListV2, toListV1_len]
private lemma toListV3_len {α} (v : V3 α) : (toListV3 v).length = 8 := by simp [toListV3, toListV2_len]
private lemma toListV4_len {α} (v : V4 α) : (toListV4 v).length = 16 := by simp [toListV4, toListV3_len]
private lemma toListV5_len {α} (v : V5 α) : (toListV5 v).length = 32 := by simp [toListV5, toListV4_len]
private lemma toListV6_len {α} (v : V6 α) : (toListV6 v).length = 64 := by simp [toListV6, toListV5_len]
private lemma toListV7_len {α} (v : V7 α) : (toListV7 v).length = 128 := by simp [toListV7, toListV6_len]
private lemma toListV8_len {α} (v : V8 α) : (toListV8 v).length = 256 := by simp [toListV8, toListV7_len]

private lemma toListV1_getElem {α} (v : V1 α) {i : Nat} (hi : i < 2) :
    (toListV1 v)[i]'(by rw [toListV1_len]; exact hi) = get1 v i := by
  match i, hi with | 0, _ => rfl | 1, _ => rfl
private lemma toListV2_getElem {α} (v : V2 α) {i : Nat} (hi : i < 4) :
    (toListV2 v)[i]'(by rw [toListV2_len]; exact hi) = get2 v i := by
  simp only [toListV2, get2]; split_ifs with h
  · rw [List.getElem_append_left (by rw [toListV1_len]; exact h)]; exact toListV1_getElem v.1 h
  · rw [List.getElem_append_right (by rw [toListV1_len]; omega)]
    simp only [toListV1_len]; exact toListV1_getElem v.2 (by omega)
private lemma toListV3_getElem {α} (v : V3 α) {i : Nat} (hi : i < 8) :
    (toListV3 v)[i]'(by rw [toListV3_len]; exact hi) = get3 v i := by
  simp only [toListV3, get3]; split_ifs with h
  · rw [List.getElem_append_left (by rw [toListV2_len]; exact h)]; exact toListV2_getElem v.1 h
  · rw [List.getElem_append_right (by rw [toListV2_len]; omega)]
    simp only [toListV2_len]; exact toListV2_getElem v.2 (by omega)
private lemma toListV4_getElem {α} (v : V4 α) {i : Nat} (hi : i < 16) :
    (toListV4 v)[i]'(by rw [toListV4_len]; exact hi) = get4 v i := by
  simp only [toListV4, get4]; split_ifs with h
  · rw [List.getElem_append_left (by rw [toListV3_len]; exact h)]; exact toListV3_getElem v.1 h
  · rw [List.getElem_append_right (by rw [toListV3_len]; omega)]
    simp only [toListV3_len]; exact toListV3_getElem v.2 (by omega)
private lemma toListV5_getElem {α} (v : V5 α) {i : Nat} (hi : i < 32) :
    (toListV5 v)[i]'(by rw [toListV5_len]; exact hi) = get5 v i := by
  simp only [toListV5, get5]; split_ifs with h
  · rw [List.getElem_append_left (by rw [toListV4_len]; exact h)]; exact toListV4_getElem v.1 h
  · rw [List.getElem_append_right (by rw [toListV4_len]; omega)]
    simp only [toListV4_len]; exact toListV4_getElem v.2 (by omega)
private lemma toListV6_getElem {α} (v : V6 α) {i : Nat} (hi : i < 64) :
    (toListV6 v)[i]'(by rw [toListV6_len]; exact hi) = get6 v i := by
  simp only [toListV6, get6]; split_ifs with h
  · rw [List.getElem_append_left (by rw [toListV5_len]; exact h)]; exact toListV5_getElem v.1 h
  · rw [List.getElem_append_right (by rw [toListV5_len]; omega)]
    simp only [toListV5_len]; exact toListV5_getElem v.2 (by omega)
private lemma toListV7_getElem {α} (v : V7 α) {i : Nat} (hi : i < 128) :
    (toListV7 v)[i]'(by rw [toListV7_len]; exact hi) = get7 v i := by
  simp only [toListV7, get7]; split_ifs with h
  · rw [List.getElem_append_left (by rw [toListV6_len]; exact h)]; exact toListV6_getElem v.1 h
  · rw [List.getElem_append_right (by rw [toListV6_len]; omega)]
    simp only [toListV6_len]; exact toListV6_getElem v.2 (by omega)
private lemma toListV8_getElem {α} (v : V8 α) {i : Nat} (hi : i < 256) :
    (toListV8 v)[i]'(by rw [toListV8_len]; exact hi) = get8 v i := by
  simp only [toListV8, get8]; split_ifs with h
  · rw [List.getElem_append_left (by rw [toListV7_len]; exact h)]; exact toListV7_getElem v.1 h
  · rw [List.getElem_append_right (by rw [toListV7_len]; omega)]
    simp only [toListV7_len]; exact toListV7_getElem v.2 (by omega)

/-! ### Canonical partitions of Fin 6 -/

def genStates : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (genStates n).flatMap fun p =>
      let nb := if p.isEmpty then 1 else p.foldl max 0 + 2
      (List.range nb).map fun b => p ++ [b]

def statesList : List (List Nat) := (toListV8 statesV8).take 203

def canonAux {α : Type*} [DecidableEq α] : List α → List α → List Nat
  | [], _ => []
  | x :: xs, seen =>
      if seen.idxOf x < seen.length then seen.idxOf x :: canonAux xs seen
      else seen.length :: canonAux xs (seen ++ [x])

def colorsAux {α : Type*} [DecidableEq α] : List α → List α → List α
  | [], seen => seen
  | x :: xs, seen =>
      if seen.idxOf x < seen.length then colorsAux xs seen
      else colorsAux xs (seen ++ [x])

def canon6 {α : Type*} [DecidableEq α] (f : Fin 6 → α) : List Nat :=
  canonAux [f 0, f 1, f 2, f 3, f 4, f 5] []

def colors6 {α : Type*} [DecidableEq α] (f : Fin 6 → α) : List α :=
  colorsAux [f 0, f 1, f 2, f 3, f 4, f 5] []

def stateIdx {α : Type*} [DecidableEq α] (f : Fin 6 → α) : Nat :=
  statesList.idxOf (canon6 f)

private lemma idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (φ : β → α) (l : List β) (x : β)
    (hinj : ∀ a ∈ l, φ a = φ x → a = x) :
    (l.map φ).idxOf (φ x) = l.idxOf x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hax : a = x
    · subst hax; simp
    · have hne : φ a ≠ φ x := fun h => hax (hinj a List.mem_cons_self h)
      have h1 : (a == x) = false := beq_false_of_ne hax
      have h2 : (φ a == φ x) = false := beq_false_of_ne hne
      rw [h1, h2]
      simp only [cond_false]
      rw [ih (fun b hb => hinj b (List.mem_cons_of_mem a hb))]

private lemma canonAux_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (φ : β → α) : ∀ (xs seen : List β),
    (∀ a b, (a ∈ seen ∨ a ∈ xs) → (b ∈ seen ∨ b ∈ xs) → φ a = φ b → a = b) →
    canonAux (xs.map φ) (seen.map φ) = canonAux xs seen
  | [], _, _ => rfl
  | x :: xs, seen, hinj => by
    simp only [List.map_cons, canonAux, List.length_map]
    have hidx : (seen.map φ).idxOf (φ x) = seen.idxOf x :=
      idxOf_map_inj φ seen x (fun a ha => hinj a x (Or.inl ha) (Or.inr List.mem_cons_self))
    rw [hidx]
    split_ifs with hlt
    · congr 1
      exact canonAux_map_inj φ xs seen (fun a b ha hb =>
        hinj a b (ha.imp id (List.mem_cons_of_mem x)) (hb.imp id (List.mem_cons_of_mem x)))
    · congr 1
      have hmap : seen.map φ ++ [φ x] = (seen ++ [x]).map φ := by simp
      rw [hmap]
      exact canonAux_map_inj φ xs (seen ++ [x]) (fun a b ha hb => by
        have ha' : a ∈ seen ∨ a ∈ x :: xs := by
          rcases ha with h1 | h2
          · rw [List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem x h2)
        have hb' : b ∈ seen ∨ b ∈ x :: xs := by
          rcases hb with h1 | h2
          · rw [List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem x h2)
        exact hinj a b ha' hb')

private lemma colorsAux_nodup {α : Type*} [DecidableEq α] :
    ∀ (xs seen : List α), seen.Nodup → (colorsAux xs seen).Nodup
  | [], _, h => h
  | x :: xs, seen, h => by
    unfold colorsAux
    split_ifs with hlt
    · exact colorsAux_nodup xs seen h
    · have hnot : x ∉ seen := fun hm => hlt (List.idxOf_lt_length_iff.mpr hm)
      exact colorsAux_nodup xs (seen ++ [x])
        (List.nodup_append.mpr ⟨h, List.nodup_singleton x, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb; exact fun hc => hnot (hc ▸ ha)⟩)

private lemma colorsAux_mem_iff {α : Type*} [DecidableEq α] :
    ∀ (xs seen : List α) (y : α), y ∈ colorsAux xs seen ↔ y ∈ seen ∨ y ∈ xs
  | [], seen, y => by simp [colorsAux]
  | x :: xs, seen, y => by
    unfold colorsAux
    split_ifs with hlt
    · rw [colorsAux_mem_iff xs seen y]
      have hx : x ∈ seen := List.idxOf_lt_length_iff.mp hlt
      simp only [List.mem_cons]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h)
      · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hx; exact Or.inr h
    · rw [colorsAux_mem_iff xs (seen ++ [x]) y]
      simp only [List.mem_append, List.mem_cons]
      tauto

private lemma colorsAux_prefix {α : Type*} [DecidableEq α] :
    ∀ (xs seen : List α), seen <+: colorsAux xs seen
  | [], seen => List.prefix_refl seen
  | x :: xs, seen => by
    unfold colorsAux
    split_ifs
    · exact colorsAux_prefix xs seen
    · exact (List.prefix_append seen [x]).trans (colorsAux_prefix xs (seen ++ [x]))

private lemma canonAux_len {α : Type*} [DecidableEq α] :
    ∀ (xs seen : List α), (canonAux xs seen).length = xs.length
  | [], _ => rfl
  | x :: xs, seen => by
    unfold canonAux; split_ifs <;> simp [canonAux_len xs]

private lemma canonAux_getElem {α : Type*} [DecidableEq α] :
    ∀ (xs seen : List α) (i : Nat) (hi : i < xs.length),
      ∃ hlt : (canonAux xs seen)[i]'(by rw [canonAux_len]; exact hi) < (colorsAux xs seen).length,
        (colorsAux xs seen)[(canonAux xs seen)[i]'(by rw [canonAux_len]; exact hi)]'hlt = xs[i]'hi
  | [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | x :: xs, seen, 0, hi => by
    unfold canonAux colorsAux
    by_cases hlt : seen.idxOf x < seen.length
    · simp only [hlt, ↓reduceIte, List.getElem_cons_zero]
      have hpref := colorsAux_prefix xs seen
      have hlt2 : seen.idxOf x < (colorsAux xs seen).length :=
        lt_of_lt_of_le hlt hpref.length_le
      refine ⟨hlt2, ?_⟩
      rw [← hpref.getElem hlt]
      exact List.getElem_idxOf hlt
    · simp only [hlt, ↓reduceIte, List.getElem_cons_zero]
      have hpref := colorsAux_prefix xs (seen ++ [x])
      have hlt1 : seen.length < (seen ++ [x]).length := by simp
      have hlt2 : seen.length < (colorsAux xs (seen ++ [x])).length :=
        lt_of_lt_of_le hlt1 hpref.length_le
      refine ⟨hlt2, ?_⟩
      rw [← hpref.getElem hlt1]
      simp
  | x :: xs, seen, i + 1, hi => by
    unfold canonAux colorsAux
    by_cases hlt : seen.idxOf x < seen.length
    · simp only [hlt, ↓reduceIte, List.getElem_cons_succ]
      exact canonAux_getElem xs seen i (Nat.lt_of_succ_lt_succ hi)
    · simp only [hlt, ↓reduceIte, List.getElem_cons_succ]
      exact canonAux_getElem xs (seen ++ [x]) i (Nat.lt_of_succ_lt_succ hi)

private lemma canonAux_append_singleton {α : Type*} [DecidableEq α] :
    ∀ (xs seen : List α) (x : α),
      canonAux (xs ++ [x]) seen =
        canonAux xs seen ++
          [if (colorsAux xs seen).idxOf x < (colorsAux xs seen).length
           then (colorsAux xs seen).idxOf x
           else (colorsAux xs seen).length]
  | [], seen, x => by
    by_cases h : seen.idxOf x < seen.length <;> simp [canonAux, colorsAux, h]
  | a :: xs, seen, x => by
    by_cases h : seen.idxOf a < seen.length
    · simp only [List.cons_append, canonAux, colorsAux, h, ↓reduceIte,
        canonAux_append_singleton xs seen x]
    · simp only [List.cons_append, canonAux, colorsAux, h, ↓reduceIte,
        canonAux_append_singleton xs (seen ++ [a]) x]

private lemma colorsAux_append_singleton {α : Type*} [DecidableEq α] :
    ∀ (xs seen : List α) (x : α),
      colorsAux (xs ++ [x]) seen =
        if (colorsAux xs seen).idxOf x < (colorsAux xs seen).length
        then colorsAux xs seen
        else colorsAux xs seen ++ [x]
  | [], seen, x => by
    by_cases h : seen.idxOf x < seen.length <;> simp [colorsAux, h]
  | a :: xs, seen, x => by
    by_cases h : seen.idxOf a < seen.length
    · simp only [List.cons_append, colorsAux, h, ↓reduceIte]
      exact colorsAux_append_singleton xs seen x
    · simp only [List.cons_append, colorsAux, h, ↓reduceIte]
      exact colorsAux_append_singleton xs (seen ++ [a]) x

private lemma foldl_max_append_singleton (l : List Nat) (a b : Nat) :
    (l ++ [b]).foldl max a = max (l.foldl max a) b := by
  simp [List.foldl_append]

private lemma canonAux_foldl_max {α : Type*} [DecidableEq α] (xs : List α) (hne : xs ≠ []) :
    (canonAux xs []).foldl max 0 + 1 = (colorsAux xs []).length := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs x ih =>
    rw [canonAux_append_singleton, colorsAux_append_singleton, foldl_max_append_singleton]
    by_cases hxs : xs = []
    · subst hxs; simp [canonAux, colorsAux]
    · have ih' := ih hxs
      split_ifs with hlt
      · omega
      · simp only [List.length_append, List.length_singleton]
        omega

private lemma canonAux_mem_genStates {α : Type*} [DecidableEq α] (xs : List α) :
    canonAux xs [] ∈ genStates xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [canonAux, genStates]
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, genStates, canonAux_append_singleton]
    rw [List.mem_flatMap]
    refine ⟨canonAux xs [], ih, ?_⟩
    rw [List.mem_map]
    refine ⟨if (colorsAux xs []).idxOf x < (colorsAux xs []).length
            then (colorsAux xs []).idxOf x else (colorsAux xs []).length, ?_, rfl⟩
    rw [List.mem_range]
    by_cases hxs : xs = []
    · subst hxs; simp [canonAux, colorsAux]
    · have hne : (canonAux xs []).isEmpty = false := by
        cases hc : canonAux xs [] with
        | nil =>
          have := canonAux_len xs []
          rw [hc] at this
          exact absurd (List.eq_nil_of_length_eq_zero this.symm) hxs
        | cons _ _ => rfl
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmax := canonAux_foldl_max xs hxs
      split_ifs with hlt <;> omega

/-! ### Fast O(877) Pigeonhole table verification -/

private def nbOf (s : List Nat) : Nat := s.foldl max 0 + 1
private def same5Of (s : List Nat) : Nat :=
  (s.drop 1).countP (fun x => x == s.getD 0 0)
private def same4Of (s : List Nat) : Nat :=
  ((s.drop 1).take 4).countP (fun x => x == s.getD 0 0)

private def canonA (s : List Nat) (b : Nat) : List Nat :=
  canonAux [b, s.getD 1 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0] []

private def tagA (s : List Nat) (b : Nat) : Nat :=
  let nb := nbOf s
  if b == nb then 1 + nb
  else if b == s.getD 0 0 then 0 else 1

private def canonB (s : List Nat) (b : Nat) : List Nat :=
  canonAux [s.getD 0 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0, b] []

private def tagB (s : List Nat) (b : Nat) : Nat :=
  let nb := nbOf s
  if b == nb then 2 + nb
  else (if b == s.getD 0 0 then 1 else 0) + (if b == s.getD 1 0 then 1 else 0)

set_option maxRecDepth 2000 in
private lemma statesList_eq_genStates : statesList = genStates 6 := by decide

private lemma statesList_length : statesList.length = 203 := by
  simp [statesList, toListV8_len]

set_option maxRecDepth 2000 in
private lemma statesList_nodup : statesList.Nodup := by decide

private lemma statesV8_valid :
    allIdxV8 (fun i s =>
      if i < 203 then
        s.length == 6 && canonAux s [] == s && colorsAux s [] == List.range (nbOf s) && nbOf s ≤ 6 && s.all (fun x => x < nbOf s)
      else s == []) statesV8 = true := by decide

private lemma stateMeta_ok :
    allIdxV8 (fun i m =>
      if i < 203 then
        let s := get8 statesV8 i
        m == (nbOf s, same5Of s, same4Of s)
      else m == (0, 0, 0)) stateMeta = true := by decide

private lemma inA_nodup_all : allV8 (fun l => decide l.Nodup) inA = true := by decide
private lemma inB_nodup_all : allV8 (fun l => decide l.Nodup) inB = true := by decide

private lemma inA_empty_ge :
    allIdxV8 (fun j l => if j < 203 then true else l.isEmpty) inA = true := by decide
private lemma inB_empty_ge :
    allIdxV8 (fun j l => if j < 203 then true else l.isEmpty) inB = true := by decide

private lemma inA_sound_all :
    allIdxV8 (fun j l =>
      l.all (fun p =>
        p.1 < 203 &&
        let s := get8 statesV8 p.1
        (List.range (nbOf s + 1)).any (fun b =>
          canonA s b == get8 statesV8 j && tagA s b == p.2))) inA = true := by decide

private lemma inB_sound_all :
    allIdxV8 (fun j l =>
      l.all (fun p =>
        p.1 < 203 &&
        let s := get8 statesV8 p.1
        (List.range (nbOf s + 1)).any (fun b =>
          canonB s b == get8 statesV8 j && tagB s b == p.2))) inB = true := by decide

private lemma inA_card_eq : sumV8 List.length inA = 877 := by decide
private lemma inB_card_eq : sumV8 List.length inB = 877 := by decide
private lemma dom_card_eq :
    sumV8 (fun m => if m.1 == 0 then 0 else m.1 + 1) stateMeta = 877 := by decide


/-! ### Part 5: Combinatorial bridge, graph G_clean(L), Potts-DP invariance, and Disproof -/

private lemma idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup)
    (i : Nat) (hi : i < l.length) : l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  exact hnd.getElem_inj_iff.mp (List.getElem_idxOf hlt)

private lemma get8_statesV8_eq_statesList {i : Nat} (hi : i < 203) :
    get8 statesV8 i = statesList[i]'(by rw [statesList_length]; exact hi) := by
  have h1 := toListV8_getElem statesV8 (by omega : i < 256)
  simp only [statesList, List.getElem_take, h1]

private lemma canon6_mem_statesList {α : Type*} [DecidableEq α] (f : Fin 6 → α) :
    canon6 f ∈ statesList := by
  rw [statesList_eq_genStates]
  exact canonAux_mem_genStates [f 0, f 1, f 2, f 3, f 4, f 5]

private lemma stateIdx_lt {α : Type*} [DecidableEq α] (f : Fin 6 → α) :
    stateIdx f < 203 := by
  rw [← statesList_length]
  exact List.idxOf_lt_length_iff.mpr (canon6_mem_statesList f)

private lemma get8_statesV8_stateIdx {α : Type*} [DecidableEq α] (f : Fin 6 → α) :
    get8 statesV8 (stateIdx f) = canon6 f := by
  rw [get8_statesV8_eq_statesList (stateIdx_lt f)]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (canon6_mem_statesList f))

private lemma idxOf_get8_statesV8 {i : Nat} (hi : i < 203) :
    statesList.idxOf (get8 statesV8 i) = i := by
  rw [get8_statesV8_eq_statesList hi]
  exact idxOf_getElem_of_nodup statesList_nodup i (by rw [statesList_length]; exact hi)

private lemma statesV8_valid_at {i : Nat} (hi : i < 203) :
    let s := get8 statesV8 i
    s.length = 6 ∧ canonAux s [] = s ∧ colorsAux s [] = List.range (nbOf s) ∧
      nbOf s ≤ 6 ∧ ∀ x ∈ s, x < nbOf s := by
  have h := allIdxV8_get8 _ statesV8 statesV8_valid (by omega : i < 256)
  simp only [hi, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma stateMeta_at {i : Nat} (hi : i < 203) :
    get8 stateMeta i = (nbOf (get8 statesV8 i), same5Of (get8 statesV8 i), same4Of (get8 statesV8 i)) := by
  have h := allIdxV8_get8 _ stateMeta stateMeta_ok (by omega : i < 256)
  simp only [hi, ↓reduceIte, beq_iff_eq] at h
  exact h

private lemma stateMeta_ge {i : Nat} (hi1 : 203 ≤ i) (hi2 : i < 256) :
    get8 stateMeta i = (0, 0, 0) := by
  have h := allIdxV8_get8 _ stateMeta stateMeta_ok hi2
  have hnot : ¬ (i < 203) := by omega
  simp only [hnot, ↓reduceIte, beq_iff_eq] at h
  exact h

private lemma colors6_length_eq {α : Type*} [DecidableEq α] (f : Fin 6 → α) :
    (colors6 f).length = nbOf (get8 statesV8 (stateIdx f)) := by
  rw [get8_statesV8_stateIdx, nbOf]
  exact (canonAux_foldl_max [f 0, f 1, f 2, f 3, f 4, f 5] (by simp)).symm

private lemma canon6_getElem_fin {α : Type*} [DecidableEq α] (f : Fin 6 → α) (m : Fin 6) :
    let s := get8 statesV8 (stateIdx f)
    ∃ hlt : s.getD m.val 0 < (colors6 f).length,
      (colors6 f)[s.getD m.val 0]'hlt = f m := by
  have hvalid := statesV8_valid_at (stateIdx_lt f)
  have hlen : (get8 statesV8 (stateIdx f)).length = 6 := hvalid.1
  have hm : m.val < 6 := m.isLt
  have hgetD : (get8 statesV8 (stateIdx f)).getD m.val 0 =
      (canon6 f)[m.val]'(by rw [canon6, canonAux_len]; exact hm) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : m.val < (get8 statesV8 (stateIdx f)).length)]
    simp [get8_statesV8_stateIdx]
  rcases canonAux_getElem [f 0, f 1, f 2, f 3, f 4, f 5] [] m.val (by simp [hm]) with ⟨hlt, heq⟩
  refine ⟨by rw [hgetD]; exact hlt, ?_⟩
  have hlist : ([f 0, f 1, f 2, f 3, f 4, f 5])[m.val]'(by simp [hm]) = f m := by
    fin_cases m <;> rfl
  simp only [hgetD, colors6]
  exact heq.trans hlist

private lemma f_eq_iff_state_eq {α : Type*} [DecidableEq α] (f : Fin 6 → α) (m₁ m₂ : Fin 6) :
    f m₁ = f m₂ ↔ (get8 statesV8 (stateIdx f)).getD m₁.val 0 = (get8 statesV8 (stateIdx f)).getD m₂.val 0 := by
  rcases canon6_getElem_fin f m₁ with ⟨h1, e1⟩
  rcases canon6_getElem_fin f m₂ with ⟨h2, e2⟩
  rw [← e1, ← e2]
  exact (colorsAux_nodup [f 0, f 1, f 2, f 3, f 4, f 5] [] List.nodup_nil).getElem_inj_iff

private lemma colorsAux_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (φ : β → α) : ∀ (xs seen : List β),
    (∀ a b, (a ∈ seen ∨ a ∈ xs) → (b ∈ seen ∨ b ∈ xs) → φ a = φ b → a = b) →
    colorsAux (xs.map φ) (seen.map φ) = (colorsAux xs seen).map φ
  | [], _, _ => rfl
  | x :: xs, seen, hinj => by
    simp only [List.map_cons, colorsAux, List.length_map]
    have hidx : (seen.map φ).idxOf (φ x) = seen.idxOf x :=
      idxOf_map_inj φ seen x (fun a ha => hinj a x (Or.inl ha) (Or.inr List.mem_cons_self))
    rw [hidx]
    split_ifs with hlt
    · exact colorsAux_map_inj φ xs seen (fun a b ha hb =>
        hinj a b (ha.imp id (List.mem_cons_of_mem x)) (hb.imp id (List.mem_cons_of_mem x)))
    · have hmap : seen.map φ ++ [φ x] = (seen ++ [x]).map φ := by simp
      rw [hmap]
      exact colorsAux_map_inj φ xs (seen ++ [x]) (fun a b ha hb => by
        have ha' : a ∈ seen ∨ a ∈ x :: xs := by
          rcases ha with h1 | h2
          · rw [List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem x h2)
        have hb' : b ∈ seen ∨ b ∈ x :: xs := by
          rcases hb with h1 | h2
          · rw [List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem x h2)
        exact hinj a b ha' hb')

/-! ### Generic Pigeonhole push-pull sum theorem for inA and inB -/

set_option maxRecDepth 2000 in
private lemma dom_fintype_card :
    Fintype.card (Σ i : Fin 203, Fin (nbOf (get8 statesV8 i.val) + 1)) = 877 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : ∑ i ∈ range 256,
      (fun m : Nat × Nat × Nat => if m.1 == 0 then 0 else m.1 + 1) (get8 stateMeta i) = 877 := by
    rw [← sumV8_eq_sum (fun m : Nat × Nat × Nat => if m.1 == 0 then 0 else m.1 + 1) stateMeta]
    exact dom_card_eq
  rw [show (256 : Nat) = 203 + 53 from rfl, sum_range_add] at hsum
  have htail : ∑ i ∈ range 53,
      (fun m : Nat × Nat × Nat => if m.1 == 0 then 0 else m.1 + 1) (get8 stateMeta (203 + i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hlt : 203 + i < 256 := by have := mem_range.mp hi; omega
    have hm := stateMeta_ge (by omega : 203 ≤ 203 + i) hlt
    simp only [hm]; rfl
  rw [htail, add_zero] at hsum
  rw [← hsum, Fin.sum_univ_eq_sum_range (fun i => nbOf (get8 statesV8 i) + 1) 203]
  refine sum_congr rfl fun i hi => ?_
  have hi203 : i < 203 := mem_range.mp hi
  have hm := stateMeta_at hi203
  have hpos : (nbOf (get8 statesV8 i) == 0) = false := by
    apply beq_false_of_ne; unfold nbOf; omega
  simp only [hm, hpos, Bool.false_eq_true, ↓reduceIte]

set_option maxRecDepth 4000 in
private lemma sumRow_table_eq_push
    (tab : V8 (List (Nat × Nat)))
    (canonStep : List Nat → Nat → List Nat)
    (tagStep : List Nat → Nat → Nat)
    (hcanon_mem : ∀ i < 203, ∀ b < nbOf (get8 statesV8 i) + 1,
      canonStep (get8 statesV8 i) b ∈ statesList)
    (hnodup : allV8 (fun l => decide l.Nodup) tab = true)
    (hempty : allIdxV8 (fun j l => if j < 203 then true else l.isEmpty) tab = true)
    (hsound : allIdxV8 (fun j l =>
      l.all (fun p =>
        p.1 < 203 &&
        let s := get8 statesV8 p.1
        (List.range (nbOf s + 1)).any (fun b =>
          canonStep s b == get8 statesV8 j && tagStep s b == p.2))) tab = true)
    (hcard : sumV8 List.length tab = 877)
    (w : Nat → ℝ) (v : V8 ℝ) (j : Nat) (hj : j < 203) :
    sumRow w v (get8 tab j) =
      ∑ i ∈ range 203, ∑ b ∈ range (nbOf (get8 statesV8 i) + 1),
        if statesList.idxOf (canonStep (get8 statesV8 i) b) = j
        then w (tagStep (get8 statesV8 i) b) * get8 v i else 0 := by
  let Dom := Σ i : Fin 203, Fin (nbOf (get8 statesV8 i.val) + 1)
  let Φ : Dom → (Σ _ : Fin 203, Nat × Nat) := fun d =>
    let idx := statesList.idxOf (canonStep (get8 statesV8 d.1.val) d.2.val)
    ⟨⟨idx, by
        rw [← statesList_length]
        exact List.idxOf_lt_length_iff.mpr (hcanon_mem d.1.val d.1.isLt d.2.val d.2.isLt)⟩,
      (d.1.val, tagStep (get8 statesV8 d.1.val) d.2.val)⟩
  let Tab : Finset (Σ _ : Fin 203, Nat × Nat) :=
    (univ : Finset (Fin 203)).sigma fun j' => (get8 tab j'.val).toFinset
  have hTab_sub : Tab ⊆ (univ : Finset Dom).image Φ := by
    intro x hx
    rcases mem_sigma.mp hx with ⟨_, hp⟩
    rw [List.mem_toFinset] at hp
    have hs := allIdxV8_get8 _ tab hsound (by omega : x.1.val < 256)
    have hsp := List.all_eq_true.mp hs x.2 hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
      beq_iff_eq] at hsp
    rcases hsp with ⟨hi203, b, hb, hc, ht⟩
    rw [mem_image]
    refine ⟨⟨⟨x.2.1, hi203⟩, ⟨b, hb⟩⟩, mem_univ _, ?_⟩
    apply Sigma.ext
    · apply Fin.ext
      change statesList.idxOf (canonStep (get8 statesV8 x.2.1) b) = x.1.val
      rw [hc, idxOf_get8_statesV8 x.1.isLt]
    · simp only [heq_eq_eq]
      change (x.2.1, tagStep (get8 statesV8 x.2.1) b) = x.2
      exact Prod.ext rfl ht
  have hTab_card : Tab.card = 877 := by
    rw [card_sigma]
    have hnd : ∀ j' : Fin 203, (get8 tab j'.val).toFinset.card = (get8 tab j'.val).length := by
      intro j'
      exact List.toFinset_card_of_nodup (decide_eq_true_eq.mp (allV8_get8 _ tab hnodup j'.val))
    simp_rw [hnd]
    have h256 : ∑ i ∈ range 256, (get8 tab i).length = 877 := by
      rw [← sumV8_eq_sum]; exact hcard
    rw [show (256 : Nat) = 203 + 53 from rfl, sum_range_add] at h256
    have htail : ∑ i ∈ range 53, (get8 tab (203 + i)).length = 0 := by
      apply sum_eq_zero
      intro i hi
      have hlt : 203 + i < 256 := by have := mem_range.mp hi; omega
      have he := allIdxV8_get8 _ tab hempty hlt
      have hnot : ¬ (203 + i < 203) := by omega
      simp only [hnot, ↓reduceIte, List.isEmpty_iff] at he
      rw [he]; rfl
    rw [htail, add_zero] at h256
    rw [← h256, Fin.sum_univ_eq_sum_range (fun i => (get8 tab i).length) 203]
  have hDom_card : (univ : Finset Dom).card = 877 := by
    rw [card_univ]; exact dom_fintype_card
  have himg_le : ((univ : Finset Dom).image Φ).card ≤ 877 := by
    rw [← hDom_card]; exact card_image_le
  have himg_ge : 877 ≤ ((univ : Finset Dom).image Φ).card := by
    rw [← hTab_card]; exact card_le_card hTab_sub
  have himg_eq : ((univ : Finset Dom).image Φ).card = (univ : Finset Dom).card := by omega
  have hΦ_inj : Function.Injective Φ := by
    have hinjOn := Finset.card_image_iff.mp himg_eq
    intro a b hab
    exact hinjOn (mem_univ a) (mem_univ b) hab
  have hTab_eq : Tab = (univ : Finset Dom).image Φ :=
    Finset.eq_of_subset_of_card_le hTab_sub (by omega)
  let jF : Fin 203 := ⟨j, hj⟩
  have hrow_nodup : (get8 tab j).Nodup := decide_eq_true_eq.mp (allV8_get8 _ tab hnodup j)
  rw [sumRow_eq_list_sum]
  have hlist_sum : ((get8 tab j).map fun p => w p.2 * get8 v p.1).sum =
      ∑ p ∈ (get8 tab j).toFinset, w p.2 * get8 v p.1 := by
    rw [← List.sum_toFinset _ hrow_nodup]
  rw [hlist_sum]
  have hsig_sum : ∑ p ∈ (get8 tab j).toFinset, w p.2 * get8 v p.1 =
      ∑ x ∈ Tab, if x.1 = jF then w x.2.2 * get8 v x.2.1 else 0 := by
    rw [sum_sigma]
    rw [sum_eq_single jF]
    · simp only [↓reduceIte]; rfl
    · intro j' _ hne
      apply sum_eq_zero; intro p _; simp only [hne, ↓reduceIte]
    · intro h; exact absurd (mem_univ jF) h
  rw [hsig_sum, hTab_eq, sum_image (fun a _ b _ h => hΦ_inj h)]
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun b _ => ?_
  simp only [Φ, jF, Fin.ext_iff]

/-! ### Graph G_clean(L) and Potts-DP invariance -/

def front : (t : Nat) → Fin 6 → Fin (6 + 2 * t)
  | 0, j => j
  | t + 1, ⟨0, _⟩ => ⟨6 + 2 * t, by omega⟩
  | t + 1, ⟨1, _⟩ => ⟨(front t 2).val, by have := (front t 2).isLt; omega⟩
  | t + 1, ⟨2, _⟩ => ⟨(front t 3).val, by have := (front t 3).isLt; omega⟩
  | t + 1, ⟨3, _⟩ => ⟨(front t 4).val, by have := (front t 4).isLt; omega⟩
  | t + 1, ⟨4, _⟩ => ⟨(front t 5).val, by have := (front t 5).isLt; omega⟩
  | t + 1, ⟨5, _⟩ => ⟨6 + 2 * t + 1, by omega⟩

def frontMid (t : Nat) : Fin 6 → Fin (6 + 2 * t + 1)
  | ⟨0, _⟩ => ⟨6 + 2 * t, by omega⟩
  | ⟨j + 1, hj⟩ => ⟨(front t ⟨j + 1, hj⟩).val, by have := (front t ⟨j + 1, hj⟩).isLt; omega⟩

noncomputable def edgeWeight (k : Nat) (a b : ZMod k) : ℝ :=
  if a = b then (k : ℝ) - 1 else -1

noncomputable def openWeight (k : Nat) : (t : Nat) → (Fin (6 + 2 * t) → ZMod k) → ℝ
  | 0, c => ∏ i : Fin 5, edgeWeight k (c 0) (c i.succ)
  | t + 1, c =>
      openWeight k t (fun v => c ⟨v.val, by omega⟩) *
      edgeWeight k (c ⟨(front t 0).val, by have := (front t 0).isLt; omega⟩)
        (c ⟨6 + 2 * t, by omega⟩) *
      edgeWeight k (c ⟨6 + 2 * t, by omega⟩) (c ⟨6 + 2 * t + 1, by omega⟩) *
      edgeWeight k (c ⟨(front t 1).val, by have := (front t 1).isLt; omega⟩)
        (c ⟨6 + 2 * t + 1, by omega⟩)

noncomputable def midWeight (k : Nat) (t : Nat) (c : Fin (6 + 2 * t + 1) → ZMod k) : ℝ :=
  openWeight k t (fun v => c ⟨v.val, by omega⟩) *
  edgeWeight k (c ⟨(front t 0).val, by have := (front t 0).isLt; omega⟩)
    (c ⟨6 + 2 * t, by omega⟩)

noncomputable def closedWeight (k : Nat) (L : Nat) (c : Fin (6 + 2 * L) → ZMod k) : ℝ :=
  openWeight k L c *
  ∏ i : Fin 4, edgeWeight k (c (front L 0)) (c (front L ⟨i.val + 1, by omega⟩))

/-! ### Base case t = 0: dpPoly 0 matches openWeight 0 -/

private lemma fallingPoly_eval_nat (k r : Nat) :
    (fallingPoly r).eval (k : ℝ) = (Nat.descFactorial k r : ℝ) := by
  induction r with
  | zero => simp [fallingPoly]
  | succ r ih =>
    simp only [fallingPoly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases hr : r ≤ k
    · rw [Nat.cast_sub hr]; ring
    · have h0 : Nat.descFactorial k r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

private lemma card_filter_compl {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
    (univ.filter p).card + (univ.filter (fun x => ¬ p x)).card = Fintype.card α := by
  have hdisj : Disjoint (univ.filter p) (univ.filter (fun x => ¬ p x)) := by
    rw [disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  rw [← card_union_of_disjoint hdisj, filter_union_filter_not_eq, card_univ]

private lemma same5Of_eq_sum (s : List Nat) (hlen : s.length = 6) :
    same5Of s = ∑ i : Fin 5, if s.getD i.succ.val 0 = s.getD 0 0 then 1 else 0 := by
  match s, hlen with
  | [a0, a1, a2, a3, a4, a5], _ =>
    simp only [same5Of, List.drop_succ_cons, List.drop_zero, List.getD_cons_zero,
      List.countP_cons, List.countP_nil, Fin.sum_univ_five, Fin.val_succ, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    change ((((0 + if (a5 == a0) = true then 1 else 0) +
      if (a4 == a0) = true then 1 else 0) +
      if (a3 == a0) = true then 1 else 0) +
      if (a2 == a0) = true then 1 else 0) +
      (if (a1 == a0) = true then 1 else 0) =
      (if a1 = a0 then 1 else 0) + (if a2 = a0 then 1 else 0) +
      (if a3 = a0 then 1 else 0) + (if a4 = a0 then 1 else 0) +
      (if a5 = a0 then 1 else 0)
    simp only [beq_iff_eq]
    omega

private lemma star5_weight_eq {k : Nat} (c : Fin 6 → ZMod k) :
    openWeight k 0 c =
      ((k : ℝ) - 1) ^ same5Of (get8 statesV8 (stateIdx c)) *
      (-1 : ℝ) ^ (5 - same5Of (get8 statesV8 (stateIdx c))) := by
  let s := get8 statesV8 (stateIdx c)
  have hvalid := statesV8_valid_at (stateIdx_lt c)
  have hsame5 : same5Of s = (univ.filter (fun i : Fin 5 => c 0 = c i.succ)).card := by
    rw [same5Of_eq_sum s hvalid.1, card_filter]
    refine sum_congr rfl fun i _ => ?_
    have hiff : s.getD i.succ.val 0 = s.getD 0 0 ↔ c 0 = c i.succ := by
      rw [f_eq_iff_state_eq c 0 i.succ, eq_comm]; rfl
    by_cases h : c 0 = c i.succ
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hprod : openWeight k 0 c =
      (∏ _i ∈ univ.filter (fun i : Fin 5 => c 0 = c i.succ), ((k : ℝ) - 1)) *
      (∏ _i ∈ univ.filter (fun i : Fin 5 => ¬ (c 0 = c i.succ)), (-1 : ℝ)) := by
    unfold openWeight edgeWeight
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin 5 => c 0 = c i.succ)]
    congr 1
    · refine prod_congr rfl fun i hi => by rw [if_pos (mem_filter.mp hi).2]
    · refine prod_congr rfl fun i hi => by rw [if_neg (mem_filter.mp hi).2]
  rw [hprod, prod_const, prod_const, hsame5]
  congr 2
  have hcompl := card_filter_compl (fun i : Fin 5 => c 0 = c i.succ)
  rw [Fintype.card_fin] at hcompl
  omega

private lemma card_colorings_of_state (k : Nat) [NeZero k] (j : Nat) (hj : j < 203) :
    Fintype.card {c : Fin 6 → ZMod k // stateIdx c = j} =
      Nat.descFactorial k (nbOf (get8 statesV8 j)) := by
  let s := get8 statesV8 j
  let nb := nbOf s
  have hvalid := statesV8_valid_at hj
  have hs_len : s.length = 6 := hvalid.1
  have hs_canon : canonAux s [] = s := hvalid.2.1
  have hs_cols : colorsAux s [] = List.range nb := hvalid.2.2.1
  have hs_lt : ∀ m : Fin 6, s.getD m.val 0 < nb := by
    intro m
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m.val < s.length)]
    simp only [Option.getD_some]
    exact hvalid.2.2.2.2 _ (List.getElem_mem _)
  have hmap_fn : ∀ (g : Fin nb ↪ ZMod k),
      [g ⟨s.getD 0 0, hs_lt 0⟩, g ⟨s.getD 1 0, hs_lt 1⟩,
       g ⟨s.getD 2 0, hs_lt 2⟩, g ⟨s.getD 3 0, hs_lt 3⟩,
       g ⟨s.getD 4 0, hs_lt 4⟩, g ⟨s.getD 5 0, hs_lt 5⟩] =
      s.map (fun b => if h : b < nb then g ⟨b, h⟩ else 0) := by
    intro g
    match hs_eq : s, hs_len with
    | [a0, a1, a2, a3, a4, a5], _ =>
      have h0 : a0 < nb := by simpa [hs_eq] using hs_lt 0
      have h1 : a1 < nb := by simpa [hs_eq] using hs_lt 1
      have h2 : a2 < nb := by simpa [hs_eq] using hs_lt 2
      have h3 : a3 < nb := by simpa [hs_eq] using hs_lt 3
      have h4 : a4 < nb := by simpa [hs_eq] using hs_lt 4
      have h5 : a5 < nb := by simpa [hs_eq] using hs_lt 5
      simp [h0, h1, h2, h3, h4, h5]
  let e : {c : Fin 6 → ZMod k // stateIdx c = j} ≃ (Fin nb ↪ ZMod k) :=
    { toFun := fun c =>
        have hlen : (colors6 c.1).length = nb := by
          rw [colors6_length_eq, c.2]
        ⟨fun b => (colors6 c.1)[b.val]'(by omega), by
          intro b₁ b₂ h
          have hnd := colorsAux_nodup [c.1 0, c.1 1, c.1 2, c.1 3, c.1 4, c.1 5] [] List.nodup_nil
          exact Fin.ext (hnd.getElem_inj_iff.mp h)⟩
      invFun := fun g =>
        ⟨fun m => g ⟨s.getD m.val 0, hs_lt m⟩, by
          have hcan : canon6 (fun m => g ⟨s.getD m.val 0, hs_lt m⟩) = s := by
            change canonAux [g ⟨s.getD 0 0, hs_lt 0⟩, g ⟨s.getD 1 0, hs_lt 1⟩,
              g ⟨s.getD 2 0, hs_lt 2⟩, g ⟨s.getD 3 0, hs_lt 3⟩,
              g ⟨s.getD 4 0, hs_lt 4⟩, g ⟨s.getD 5 0, hs_lt 5⟩] [] = s
            rw [hmap_fn g]
            have h1 := canonAux_map_inj (fun b => if h : b < nb then g ⟨b, h⟩ else 0) s [] (by
              intro a b ha hb heq
              simp only [List.not_mem_nil, false_or] at ha hb
              have ha' : a < nb := hvalid.2.2.2.2 a ha
              have hb' : b < nb := hvalid.2.2.2.2 b hb
              simp only [ha', hb', ↓reduceDIte] at heq
              exact congrArg Fin.val (g.injective heq))
            simpa [hs_canon] using h1
          unfold stateIdx
          rw [hcan, idxOf_get8_statesV8 hj]⟩
      left_inv := by
        rintro ⟨c, hc⟩
        apply Subtype.ext
        funext m
        rcases canon6_getElem_fin c m with ⟨hlt, heq⟩
        change (colors6 c)[(get8 statesV8 j).getD m.val 0]'_ = c m
        subst hc
        exact heq
      right_inv := by
        intro g
        ext b
        have hcols : colors6 (fun m => g ⟨s.getD m.val 0, hs_lt m⟩) =
            (List.range nb).map (fun x => if h : x < nb then g ⟨x, h⟩ else 0) := by
          change colorsAux [g ⟨s.getD 0 0, hs_lt 0⟩, g ⟨s.getD 1 0, hs_lt 1⟩,
            g ⟨s.getD 2 0, hs_lt 2⟩, g ⟨s.getD 3 0, hs_lt 3⟩,
            g ⟨s.getD 4 0, hs_lt 4⟩, g ⟨s.getD 5 0, hs_lt 5⟩] [] = _
          rw [hmap_fn g]
          have h1 := colorsAux_map_inj (fun x => if h : x < nb then g ⟨x, h⟩ else 0) s [] (by
            intro a c ha hc heq
            simp only [List.not_mem_nil, false_or] at ha hc
            have ha' : a < nb := hvalid.2.2.2.2 a ha
            have hc' : c < nb := hvalid.2.2.2.2 c hc
            simp only [ha', hc', ↓reduceDIte] at heq
            exact congrArg Fin.val (g.injective heq))
          simpa [hs_cols] using h1
        change (colors6 (fun m => g ⟨s.getD m.val 0, hs_lt m⟩))[b.val]'_ = g b
        simp only [hcols, List.getElem_map, List.getElem_range, b.isLt, ↓reduceDIte] }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, ZMod.card]

private lemma dpPoly_zero_eval_nat (k : Nat) [NeZero k] (j : Nat) (hj : j < 203) :
    (get8 (dpPoly 0) j).eval (k : ℝ) =
      ∑ c : Fin 6 → ZMod k, if stateIdx c = j then openWeight k 0 c else 0 := by
  simp only [dpPoly, initVecPoly, get8_mapV8, initEntryPoly, stateMeta_at hj]
  have hnb0 : (nbOf (get8 statesV8 j) == 0) = false := by
    apply beq_false_of_ne; unfold nbOf; omega
  rw [hnb0]; simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg,
    fallingPoly_eval_nat]
  have hsum : ∑ c : Fin 6 → ZMod k, (if stateIdx c = j then openWeight k 0 c else 0) =
      ∑ c ∈ univ.filter (fun c : Fin 6 → ZMod k => stateIdx c = j),
        (((k : ℝ) - 1) ^ same5Of (get8 statesV8 j) *
          (-1 : ℝ) ^ (5 - same5Of (get8 statesV8 j))) := by
    rw [sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rw [star5_weight_eq, h]
    · rfl
  rw [hsum, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_colorings_of_state k j hj]
  ring

/-! ### Generic coloring-extension sum lemma for Step A and Step B -/

private lemma sum_extend_color {k : Nat} [NeZero k] (f : Fin 6 → ZMod k)
    (G : ZMod k → ℝ) (g_old : Nat → ℝ) (g_new : ℝ)
    (hold : ∀ b (hb : b < (colors6 f).length), G ((colors6 f)[b]'hb) = g_old b)
    (hnew : ∀ x : ZMod k, x ∉ colors6 f → G x = g_new) :
    ∑ x : ZMod k, G x =
      (∑ b ∈ range (nbOf (get8 statesV8 (stateIdx f))), g_old b) +
      ((k : ℝ) - (nbOf (get8 statesV8 (stateIdx f)) : ℝ)) * g_new := by
  let S : Finset (ZMod k) := (colors6 f).toFinset
  have hnd : (colors6 f).Nodup := colorsAux_nodup [f 0, f 1, f 2, f 3, f 4, f 5] [] List.nodup_nil
  have hlen : (colors6 f).length = nbOf (get8 statesV8 (stateIdx f)) := colors6_length_eq f
  have hScard : S.card = nbOf (get8 statesV8 (stateIdx f)) := by
    rw [← hlen]; exact List.toFinset_card_of_nodup hnd
  have hsplit : ∑ x : ZMod k, G x = (∑ x ∈ S, G x) + (∑ x ∈ univ \ S, G x) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ S)]
  rw [hsplit]
  congr 1
  · rw [← hlen]
    refine sum_bij (fun x hx => (colors6 f).idxOf x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_range]
      exact List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx₁)
      have h2 := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx₂)
      have e1 := List.getElem_idxOf h1
      have e2 := List.getElem_idxOf h2
      rw [← e1, ← e2]; simp only [heq]
    · intro b hb
      rw [mem_range] at hb
      refine ⟨(colors6 f)[b]'hb, List.mem_toFinset.mpr (List.getElem_mem hb), ?_⟩
      exact idxOf_getElem_of_nodup hnd b hb
    · intro x hx
      have hlt := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hx)
      rw [← hold _ hlt, List.getElem_idxOf hlt]
  · have hconst : ∑ x ∈ univ \ S, G x = ∑ _x ∈ univ \ S, g_new := by
      refine sum_congr rfl fun x hx => hnew x ?_
      exact fun hm => (mem_sdiff.mp hx).2 (List.mem_toFinset.mpr hm)
    rw [hconst, sum_const, nsmul_eq_mul]
    congr 1
    have hle : S.card ≤ k := by
      have h1 : S.card ≤ Fintype.card (ZMod k) := card_le_univ S
      rwa [ZMod.card] at h1
    rw [card_sdiff, inter_univ, card_univ, ZMod.card, Nat.cast_sub hle, hScard]

private lemma canon6_stepA_old {k : Nat} (f : Fin 6 → ZMod k)
    {b : Nat} (hb : b < (colors6 f).length) :
    let x := (colors6 f)[b]'hb
    let f' : Fin 6 → ZMod k := fun m => if m = 0 then x else f m
    canon6 f' = canonA (get8 statesV8 (stateIdx f)) b ∧
    (f 0 = x ↔ b = (get8 statesV8 (stateIdx f)).getD 0 0) := by
  let s := get8 statesV8 (stateIdx f)
  have hnd : (colors6 f).Nodup := colorsAux_nodup [f 0, f 1, f 2, f 3, f 4, f 5] [] List.nodup_nil
  let φ : Nat → ZMod k := fun r => if h : r < (colors6 f).length then (colors6 f)[r]'h else 0
  have hφ_inj : ∀ r₁ r₂, r₁ < (colors6 f).length → r₂ < (colors6 f).length →
      φ r₁ = φ r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    simp only [φ, h1, h2, ↓reduceDIte] at heq
    exact hnd.getElem_inj_iff.mp heq
  have hφ_f : ∀ m : Fin 6, φ (s.getD m.val 0) = f m := by
    intro m
    rcases canon6_getElem_fin f m with ⟨hlt, heq⟩
    simp only [φ, s, hlt, ↓reduceDIte]; exact heq
  have hs_lt : ∀ m : Fin 6, s.getD m.val 0 < (colors6 f).length := by
    intro m; rcases canon6_getElem_fin f m with ⟨hlt, _⟩; exact hlt
  constructor
  · unfold canon6 canonA
    have h1 : φ (s.getD 1 0) = f 1 := hφ_f 1
    have h2 : φ (s.getD 2 0) = f 2 := hφ_f 2
    have h3 : φ (s.getD 3 0) = f 3 := hφ_f 3
    have h4 : φ (s.getD 4 0) = f 4 := hφ_f 4
    have h5 : φ (s.getD 5 0) = f 5 := hφ_f 5
    have hmap : [(colors6 f)[b]'hb, f 1, f 2, f 3, f 4, f 5] =
        ([b, s.getD 1 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0]).map φ := by
      simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5]
      simp [φ, hb]
    have hfeq : [(if (0 : Fin 6) = 0 then (colors6 f)[b]'hb else f 0),
        (if (1 : Fin 6) = 0 then (colors6 f)[b]'hb else f 1),
        (if (2 : Fin 6) = 0 then (colors6 f)[b]'hb else f 2),
        (if (3 : Fin 6) = 0 then (colors6 f)[b]'hb else f 3),
        (if (4 : Fin 6) = 0 then (colors6 f)[b]'hb else f 4),
        (if (5 : Fin 6) = 0 then (colors6 f)[b]'hb else f 5)] =
        [(colors6 f)[b]'hb, f 1, f 2, f 3, f 4, f 5] := by simp
    rw [hfeq, hmap]
    exact canonAux_map_inj φ [b, s.getD 1 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0] [] (by
      intro a c ha hc heq
      simp only [List.not_mem_nil, false_or, List.mem_cons, or_false] at ha hc
      have ha' : a < (colors6 f).length := by
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hb
        · exact hs_lt 1
        · exact hs_lt 2
        · exact hs_lt 3
        · exact hs_lt 4
        · exact hs_lt 5
      have hc' : c < (colors6 f).length := by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hb
        · exact hs_lt 1
        · exact hs_lt 2
        · exact hs_lt 3
        · exact hs_lt 4
        · exact hs_lt 5
      exact hφ_inj a c ha' hc' heq)
  · rcases canon6_getElem_fin f 0 with ⟨hlt0, heq0⟩
    rw [← heq0, hnd.getElem_inj_iff, eq_comm]; rfl

private lemma canon6_stepA_new {k : Nat} (f : Fin 6 → ZMod k)
    {x : ZMod k} (hx : x ∉ colors6 f) :
    let f' : Fin 6 → ZMod k := fun m => if m = 0 then x else f m
    canon6 f' = canonA (get8 statesV8 (stateIdx f)) (nbOf (get8 statesV8 (stateIdx f))) ∧
    f 0 ≠ x := by
  let s := get8 statesV8 (stateIdx f)
  have hnd : (colors6 f).Nodup := colorsAux_nodup [f 0, f 1, f 2, f 3, f 4, f 5] [] List.nodup_nil
  have hlen : (colors6 f).length = nbOf s := colors6_length_eq f
  let φ : Nat → ZMod k := fun r => if h : r < (colors6 f).length then (colors6 f)[r]'h else x
  have hφ_inj : ∀ r₁ r₂, r₁ ≤ (colors6 f).length → r₂ ≤ (colors6 f).length →
      φ r₁ = φ r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    by_cases l1 : r₁ < (colors6 f).length <;> by_cases l2 : r₂ < (colors6 f).length
    · simp only [φ, l1, l2, ↓reduceDIte] at heq; exact hnd.getElem_inj_iff.mp heq
    · simp only [φ, l1, l2, ↓reduceDIte] at heq; exact absurd (heq ▸ List.getElem_mem l1) hx
    · simp only [φ, l1, l2, ↓reduceDIte] at heq; exact absurd (heq.symm ▸ List.getElem_mem l2) hx
    · omega
  have hφ_f : ∀ m : Fin 6, φ (s.getD m.val 0) = f m := by
    intro m; rcases canon6_getElem_fin f m with ⟨hlt, heq⟩; simp only [φ, s, hlt, ↓reduceDIte]; exact heq
  have hs_lt : ∀ m : Fin 6, s.getD m.val 0 < (colors6 f).length := by
    intro m; rcases canon6_getElem_fin f m with ⟨hlt, _⟩; exact hlt
  constructor
  · unfold canon6 canonA
    have h1 : φ (s.getD 1 0) = f 1 := hφ_f 1
    have h2 : φ (s.getD 2 0) = f 2 := hφ_f 2
    have h3 : φ (s.getD 3 0) = f 3 := hφ_f 3
    have h4 : φ (s.getD 4 0) = f 4 := hφ_f 4
    have h5 : φ (s.getD 5 0) = f 5 := hφ_f 5
    have hmap : [x, f 1, f 2, f 3, f 4, f 5] =
        ([nbOf s, s.getD 1 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0]).map φ := by
      simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5]
      have hnot : ¬ (nbOf s < (colors6 f).length) := by omega
      simp [φ, hnot]
    have hfeq : [(if (0 : Fin 6) = 0 then x else f 0),
        (if (1 : Fin 6) = 0 then x else f 1),
        (if (2 : Fin 6) = 0 then x else f 2),
        (if (3 : Fin 6) = 0 then x else f 3),
        (if (4 : Fin 6) = 0 then x else f 4),
        (if (5 : Fin 6) = 0 then x else f 5)] = [x, f 1, f 2, f 3, f 4, f 5] := by simp
    rw [hfeq, hmap]
    exact canonAux_map_inj φ [nbOf s, s.getD 1 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0] [] (by
      intro a c ha hc heq
      simp only [List.not_mem_nil, false_or, List.mem_cons, or_false] at ha hc
      have ha' : a ≤ (colors6 f).length := by
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · exact Nat.le_of_lt (hs_lt 1)
        · exact Nat.le_of_lt (hs_lt 2)
        · exact Nat.le_of_lt (hs_lt 3)
        · exact Nat.le_of_lt (hs_lt 4)
        · exact Nat.le_of_lt (hs_lt 5)
      have hc' : c ≤ (colors6 f).length := by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · exact Nat.le_of_lt (hs_lt 1)
        · exact Nat.le_of_lt (hs_lt 2)
        · exact Nat.le_of_lt (hs_lt 3)
        · exact Nat.le_of_lt (hs_lt 4)
        · exact Nat.le_of_lt (hs_lt 5)
      exact hφ_inj a c ha' hc' heq)
  · intro heq
    have hmem : f 0 ∈ colors6 f := (colorsAux_mem_iff [f 0, f 1, f 2, f 3, f 4, f 5] [] (f 0)).mpr
      (Or.inr List.mem_cons_self)
    exact hx (heq ▸ hmem)

private lemma canon6_stepB_old {k : Nat} (f : Fin 6 → ZMod k)
    {b : Nat} (hb : b < (colors6 f).length) :
    let y := (colors6 f)[b]'hb
    let f' : Fin 6 → ZMod k := ![f 0, f 2, f 3, f 4, f 5, y]
    canon6 f' = canonB (get8 statesV8 (stateIdx f)) b ∧
    (f 0 = y ↔ b = (get8 statesV8 (stateIdx f)).getD 0 0) ∧
    (f 1 = y ↔ b = (get8 statesV8 (stateIdx f)).getD 1 0) := by
  let s := get8 statesV8 (stateIdx f)
  have hnd : (colors6 f).Nodup := colorsAux_nodup [f 0, f 1, f 2, f 3, f 4, f 5] [] List.nodup_nil
  let φ : Nat → ZMod k := fun r => if h : r < (colors6 f).length then (colors6 f)[r]'h else 0
  have hφ_inj : ∀ r₁ r₂, r₁ < (colors6 f).length → r₂ < (colors6 f).length →
      φ r₁ = φ r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    simp only [φ, h1, h2, ↓reduceDIte] at heq
    exact hnd.getElem_inj_iff.mp heq
  have hφ_f : ∀ m : Fin 6, φ (s.getD m.val 0) = f m := by
    intro m; rcases canon6_getElem_fin f m with ⟨hlt, heq⟩; simp only [φ, s, hlt, ↓reduceDIte]; exact heq
  have hs_lt : ∀ m : Fin 6, s.getD m.val 0 < (colors6 f).length := by
    intro m; rcases canon6_getElem_fin f m with ⟨hlt, _⟩; exact hlt
  refine ⟨?_, ?_, ?_⟩
  · unfold canon6 canonB
    have h0 : φ (s.getD 0 0) = f 0 := hφ_f 0
    have h2 : φ (s.getD 2 0) = f 2 := hφ_f 2
    have h3 : φ (s.getD 3 0) = f 3 := hφ_f 3
    have h4 : φ (s.getD 4 0) = f 4 := hφ_f 4
    have h5 : φ (s.getD 5 0) = f 5 := hφ_f 5
    have hmap : [f 0, f 2, f 3, f 4, f 5, (colors6 f)[b]'hb] =
        ([s.getD 0 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0, b]).map φ := by
      simp only [List.map_cons, List.map_nil, h0, h2, h3, h4, h5]
      simp [φ, hb]
    change canonAux [f 0, f 2, f 3, f 4, f 5, (colors6 f)[b]'hb] [] = _
    rw [hmap]
    exact canonAux_map_inj φ [s.getD 0 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0, b] [] (by
      intro a c ha hc heq
      simp only [List.not_mem_nil, false_or, List.mem_cons, or_false] at ha hc
      have ha' : a < (colors6 f).length := by
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs_lt 0
        · exact hs_lt 2
        · exact hs_lt 3
        · exact hs_lt 4
        · exact hs_lt 5
        · exact hb
      have hc' : c < (colors6 f).length := by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hs_lt 0
        · exact hs_lt 2
        · exact hs_lt 3
        · exact hs_lt 4
        · exact hs_lt 5
        · exact hb
      exact hφ_inj a c ha' hc' heq)
  · rcases canon6_getElem_fin f 0 with ⟨hlt0, heq0⟩
    rw [← heq0, hnd.getElem_inj_iff, eq_comm]; rfl
  · rcases canon6_getElem_fin f 1 with ⟨hlt1, heq1⟩
    rw [← heq1, hnd.getElem_inj_iff, eq_comm]; rfl

private lemma canon6_stepB_new {k : Nat} (f : Fin 6 → ZMod k)
    {y : ZMod k} (hy : y ∉ colors6 f) :
    let f' : Fin 6 → ZMod k := ![f 0, f 2, f 3, f 4, f 5, y]
    canon6 f' = canonB (get8 statesV8 (stateIdx f)) (nbOf (get8 statesV8 (stateIdx f))) ∧
    f 0 ≠ y ∧ f 1 ≠ y := by
  let s := get8 statesV8 (stateIdx f)
  have hnd : (colors6 f).Nodup := colorsAux_nodup [f 0, f 1, f 2, f 3, f 4, f 5] [] List.nodup_nil
  have hlen : (colors6 f).length = nbOf s := colors6_length_eq f
  let φ : Nat → ZMod k := fun r => if h : r < (colors6 f).length then (colors6 f)[r]'h else y
  have hφ_inj : ∀ r₁ r₂, r₁ ≤ (colors6 f).length → r₂ ≤ (colors6 f).length →
      φ r₁ = φ r₂ → r₁ = r₂ := by
    intro r₁ r₂ h1 h2 heq
    by_cases l1 : r₁ < (colors6 f).length <;> by_cases l2 : r₂ < (colors6 f).length
    · simp only [φ, l1, l2, ↓reduceDIte] at heq; exact hnd.getElem_inj_iff.mp heq
    · simp only [φ, l1, l2, ↓reduceDIte] at heq; exact absurd (heq ▸ List.getElem_mem l1) hy
    · simp only [φ, l1, l2, ↓reduceDIte] at heq; exact absurd (heq.symm ▸ List.getElem_mem l2) hy
    · omega
  have hφ_f : ∀ m : Fin 6, φ (s.getD m.val 0) = f m := by
    intro m; rcases canon6_getElem_fin f m with ⟨hlt, heq⟩; simp only [φ, s, hlt, ↓reduceDIte]; exact heq
  have hs_lt : ∀ m : Fin 6, s.getD m.val 0 < (colors6 f).length := by
    intro m; rcases canon6_getElem_fin f m with ⟨hlt, _⟩; exact hlt
  refine ⟨?_, ?_, ?_⟩
  · unfold canon6 canonB
    have h0 : φ (s.getD 0 0) = f 0 := hφ_f 0
    have h2 : φ (s.getD 2 0) = f 2 := hφ_f 2
    have h3 : φ (s.getD 3 0) = f 3 := hφ_f 3
    have h4 : φ (s.getD 4 0) = f 4 := hφ_f 4
    have h5 : φ (s.getD 5 0) = f 5 := hφ_f 5
    have hmap : [f 0, f 2, f 3, f 4, f 5, y] =
        ([s.getD 0 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0, nbOf s]).map φ := by
      simp only [List.map_cons, List.map_nil, h0, h2, h3, h4, h5]
      have hnot : ¬ (nbOf s < (colors6 f).length) := by omega
      simp [φ, hnot]
    change canonAux [f 0, f 2, f 3, f 4, f 5, y] [] = _
    rw [hmap]
    exact canonAux_map_inj φ [s.getD 0 0, s.getD 2 0, s.getD 3 0, s.getD 4 0, s.getD 5 0, nbOf s] [] (by
      intro a c ha hc heq
      simp only [List.not_mem_nil, false_or, List.mem_cons, or_false] at ha hc
      have ha' : a ≤ (colors6 f).length := by
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_of_lt (hs_lt 0)
        · exact Nat.le_of_lt (hs_lt 2)
        · exact Nat.le_of_lt (hs_lt 3)
        · exact Nat.le_of_lt (hs_lt 4)
        · exact Nat.le_of_lt (hs_lt 5)
        · omega
      have hc' : c ≤ (colors6 f).length := by
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_of_lt (hs_lt 0)
        · exact Nat.le_of_lt (hs_lt 2)
        · exact Nat.le_of_lt (hs_lt 3)
        · exact Nat.le_of_lt (hs_lt 4)
        · exact Nat.le_of_lt (hs_lt 5)
        · omega
      exact hφ_inj a c ha' hc' heq)
  · intro heq
    have hmem : f 0 ∈ colors6 f := (colorsAux_mem_iff [f 0, f 1, f 2, f 3, f 4, f 5] [] (f 0)).mpr
      (Or.inr List.mem_cons_self)
    exact hy (heq ▸ hmem)
  · intro heq
    have hmem : f 1 ∈ colors6 f := (colorsAux_mem_iff [f 0, f 1, f 2, f 3, f 4, f 5] [] (f 1)).mpr
      (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
    exact hy (heq ▸ hmem)

private def snoc_equiv {n : Nat} {α : Type*} :
    (Fin (n + 1) → α) ≃ (Fin n → α) × α :=
  { toFun := fun c => (fun v => c ⟨v.val, by omega⟩, c ⟨n, by omega⟩)
    invFun := fun p v => if h : v.val < n then p.1 ⟨v.val, h⟩ else p.2
    left_inv := fun c => by
      funext v; by_cases h : v.val < n
      · simp [h]
      · have hvn : v.val = n := by have := v.isLt; omega
        have hv : v = ⟨n, by omega⟩ := Fin.ext hvn
        rw [hv]; simp
    right_inv := fun ⟨c, x⟩ => by
      apply Prod.ext
      · funext v; simp [v.isLt]
      · simp }

private lemma eval_sumRow (w : Nat → Polynomial ℝ) (v : V8 (Polynomial ℝ))
    (l : List (Nat × Nat)) (q : ℝ) :
    (sumRow w v l).eval q =
      sumRow (fun t => (w t).eval q) (mapV8 (fun p => p.eval q) v) l := by
  induction l with
  | nil => simp [sumRow]
  | cons p rs ih =>
    simp only [sumRow, Polynomial.eval_add, Polynomial.eval_mul, get8_mapV8, ih]

private lemma wAPoly_eval_tagA (k : Nat) (s : List Nat) (b : Nat) :
    (wAPoly (tagA s b)).eval (k : ℝ) =
      if b = nbOf s then -((k : ℝ) - (nbOf s : ℝ))
      else if b = s.getD 0 0 then (k : ℝ) - 1 else -1 := by
  unfold tagA
  by_cases hbn : b = nbOf s
  · subst hbn
    have hpos : 1 ≤ nbOf s := by unfold nbOf; omega
    have hge2 : 1 + nbOf s = (nbOf s - 1) + 2 := by omega
    simp only [beq_self_eq_true, ↓reduceIte, hge2, wAPoly, Polynomial.eval_neg,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hsub : nbOf s - 1 + 2 - 1 = nbOf s := by omega
    rw [hsub]
  · have hbeq : (b == nbOf s) = false := beq_false_of_ne hbn
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbn]
    by_cases h0 : b = s.getD 0 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, wAPoly, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one]
    · have h0b : (b == s.getD 0 0) = false := beq_false_of_ne h0
      simp only [h0, h0b, Bool.false_eq_true, ↓reduceIte, wAPoly, Polynomial.eval_neg,
        Polynomial.eval_one]

private lemma wBPoly_eval_tagB (k : Nat) (s : List Nat) (b : Nat) :
    (wBPoly (tagB s b)).eval (k : ℝ) =
      if b = nbOf s then (k : ℝ) - (nbOf s : ℝ)
      else (if b = s.getD 0 0 then (k : ℝ) - 1 else -1) *
           (if b = s.getD 1 0 then (k : ℝ) - 1 else -1) := by
  unfold tagB
  by_cases hbn : b = nbOf s
  · subst hbn
    have hpos : 1 ≤ nbOf s := by unfold nbOf; omega
    have hge3 : 2 + nbOf s = (nbOf s - 1) + 3 := by omega
    simp only [beq_self_eq_true, ↓reduceIte, hge3, wBPoly, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    have hsub : nbOf s - 1 + 3 - 2 = nbOf s := by omega
    rw [hsub]
  · have hbeq : (b == nbOf s) = false := beq_false_of_ne hbn
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbn]
    by_cases h0 : b = s.getD 0 0 <;> by_cases h1 : b = s.getD 1 0
    · rw [if_pos (beq_iff_eq.mpr h0), if_pos (beq_iff_eq.mpr h1), if_pos h0, if_pos h1]
      change (wBPoly 2).eval (k : ℝ) = _
      simp only [wBPoly, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one]; ring
    · rw [if_pos (beq_iff_eq.mpr h0), if_neg (by rw [beq_iff_eq]; exact h1), if_pos h0, if_neg h1]
      change (wBPoly 1).eval (k : ℝ) = _
      simp only [wBPoly, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one]; ring
    · rw [if_neg (by rw [beq_iff_eq]; exact h0), if_pos (beq_iff_eq.mpr h1), if_neg h0, if_pos h1]
      change (wBPoly 1).eval (k : ℝ) = _
      simp only [wBPoly, Polynomial.eval_neg, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one]; ring
    · rw [if_neg (by rw [beq_iff_eq]; exact h0), if_neg (by rw [beq_iff_eq]; exact h1),
        if_neg h0, if_neg h1]
      change (wBPoly 0).eval (k : ℝ) = _
      simp only [wBPoly, Polynomial.eval_one]; ring

private lemma dpPoly_stepA_eval_nat (k : Nat) [NeZero k] (t : Nat)
    (ih : ∀ i < 203, (get8 (dpPoly t) i).eval (k : ℝ) =
      ∑ c : Fin (6 + 2 * t) → ZMod k, if stateIdx (c ∘ front t) = i then openWeight k t c else 0)
    (j : Nat) (hj : j < 203) :
    (get8 (stepAPoly (dpPoly t)) j).eval (k : ℝ) =
      ∑ c' : Fin (6 + 2 * t + 1) → ZMod k,
        if stateIdx (c' ∘ frontMid t) = j then midWeight k t c' else 0 := by
  rw [stepAPoly, get8_mapV8, eval_sumRow]
  have hcanon_mem : ∀ i < 203, ∀ b < nbOf (get8 statesV8 i) + 1,
      canonA (get8 statesV8 i) b ∈ statesList := by
    intro i _ b _
    rw [statesList_eq_genStates]
    exact canonAux_mem_genStates _
  rw [sumRow_table_eq_push inA canonA tagA hcanon_mem inA_nodup_all inA_empty_ge inA_sound_all
    inA_card_eq _ _ j hj]
  symm
  rw [Fintype.sum_equiv snoc_equiv _ (fun p =>
      if stateIdx (snoc_equiv.symm p ∘ frontMid t) = j
      then midWeight k t (snoc_equiv.symm p) else 0) (fun c' => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  have hpart : ∀ c : Fin (6 + 2 * t) → ZMod k,
      (∑ x : ZMod k,
        if stateIdx (snoc_equiv.symm (c, x) ∘ frontMid t) = j
        then midWeight k t (snoc_equiv.symm (c, x)) else 0) =
      ∑ i ∈ range 203, if stateIdx (c ∘ front t) = i then
        ∑ x : ZMod k,
          if stateIdx (snoc_equiv.symm (c, x) ∘ frontMid t) = j
          then midWeight k t (snoc_equiv.symm (c, x)) else 0
      else 0 := by
    intro c
    rw [sum_ite_eq, if_pos (mem_range.mpr (stateIdx_lt (c ∘ front t)))]
  rw [sum_congr rfl fun c _ => hpart c]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi203 : i < 203 := mem_range.mp hi
  have hinner : ∀ c : Fin (6 + 2 * t) → ZMod k, stateIdx (c ∘ front t) = i →
      (∑ x : ZMod k,
        if stateIdx (snoc_equiv.symm (c, x) ∘ frontMid t) = j
        then midWeight k t (snoc_equiv.symm (c, x)) else 0) =
      (∑ b ∈ range (nbOf (get8 statesV8 i) + 1),
        if statesList.idxOf (canonA (get8 statesV8 i) b) = j
        then (wAPoly (tagA (get8 statesV8 i) b)).eval (k : ℝ) else 0) * openWeight k t c := by
    intro c hc
    let f : Fin 6 → ZMod k := c ∘ front t
    have hf_front : ∀ x : ZMod k, snoc_equiv.symm (c, x) ∘ frontMid t =
        fun m => if m = 0 then x else f m := by
      intro x; funext m
      match m with
      | ⟨0, _⟩ => simp [frontMid, snoc_equiv]
      | ⟨r + 1, hr⟩ =>
        have hlt : (front t ⟨r + 1, hr⟩).val < 6 + 2 * t := (front t ⟨r + 1, hr⟩).isLt
        simp [frontMid, snoc_equiv, hlt, f]
    have hmw : ∀ x : ZMod k, midWeight k t (snoc_equiv.symm (c, x)) =
        openWeight k t c * edgeWeight k (f 0) x := by
      intro x
      unfold midWeight
      have h1 : (fun v : Fin (6 + 2 * t) => snoc_equiv.symm (c, x) ⟨v.val, by omega⟩) = c := by
        funext v; simp [snoc_equiv, v.isLt]
      have h2 : snoc_equiv.symm (c, x) ⟨(front t 0).val, by have := (front t 0).isLt; omega⟩ = f 0 := by
        simp [snoc_equiv, (front t 0).isLt, f]
      have h3 : snoc_equiv.symm (c, x) ⟨6 + 2 * t, by omega⟩ = x := by
        simp [snoc_equiv]
      rw [h1, h2, h3]
    simp_rw [hf_front, hmw]
    rw [sum_extend_color f _
      (fun b => if statesList.idxOf (canonA (get8 statesV8 (stateIdx f)) b) = j then
          openWeight k t c * (if b = (get8 statesV8 (stateIdx f)).getD 0 0 then (k : ℝ) - 1 else -1)
        else 0)
      (if statesList.idxOf (canonA (get8 statesV8 (stateIdx f)) (nbOf (get8 statesV8 (stateIdx f)))) = j
        then openWeight k t c * (-1 : ℝ) else 0)]
    · rw [hc, sum_range_succ, add_mul]
      congr 1
      · rw [sum_mul]
        refine sum_congr rfl fun b hb => ?_
        have hblt : b < nbOf (get8 statesV8 i) := mem_range.mp hb
        have hbne : b ≠ nbOf (get8 statesV8 i) := by omega
        rw [wAPoly_eval_tagA k (get8 statesV8 i) b]
        simp only [hbne, ↓reduceIte]
        split_ifs <;> ring
      · rw [wAPoly_eval_tagA k (get8 statesV8 i) (nbOf (get8 statesV8 i))]
        simp only [↓reduceIte]
        split_ifs <;> ring
    · intro b hb
      rcases canon6_stepA_old f hb with ⟨hcan, heq0⟩
      unfold edgeWeight
      change (if statesList.idxOf (canon6 _) = j then _ else 0) = _
      rw [hcan]
      by_cases h0 : f 0 = (colors6 f)[b]'hb
      · rw [if_pos h0, if_pos (heq0.mp h0)]
      · rw [if_neg h0, if_neg (mt heq0.mpr h0)]
    · intro x hx
      rcases canon6_stepA_new f hx with ⟨hcan, hne0⟩
      unfold edgeWeight
      change (if statesList.idxOf (canon6 _) = j then _ else 0) = _
      rw [hcan, if_neg hne0]
  have hsum_c : (∑ c : Fin (6 + 2 * t) → ZMod k,
      if stateIdx (c ∘ front t) = i then
        ∑ x : ZMod k,
          if stateIdx (snoc_equiv.symm (c, x) ∘ frontMid t) = j
          then midWeight k t (snoc_equiv.symm (c, x)) else 0
      else 0) =
      (∑ b ∈ range (nbOf (get8 statesV8 i) + 1),
        if statesList.idxOf (canonA (get8 statesV8 i) b) = j
        then (wAPoly (tagA (get8 statesV8 i) b)).eval (k : ℝ) else 0) *
      (∑ c : Fin (6 + 2 * t) → ZMod k,
        if stateIdx (c ∘ front t) = i then openWeight k t c else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · exact hinner c hc
    · ring
  rw [hsum_c, ← ih i hi203, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [get8_mapV8]
  split_ifs <;> ring

private lemma dpPoly_stepB_eval_nat (k : Nat) [NeZero k] (t : Nat)
    (ih : ∀ i < 203, (get8 (stepAPoly (dpPoly t)) i).eval (k : ℝ) =
      ∑ c' : Fin (6 + 2 * t + 1) → ZMod k,
        if stateIdx (c' ∘ frontMid t) = i then midWeight k t c' else 0)
    (j : Nat) (hj : j < 203) :
    (get8 (dpPoly (t + 1)) j).eval (k : ℝ) =
      ∑ c'' : Fin (6 + 2 * (t + 1)) → ZMod k,
        if stateIdx (c'' ∘ front (t + 1)) = j then openWeight k (t + 1) c'' else 0 := by
  rw [dpPoly, stepOncePoly, stepBPoly, get8_mapV8, eval_sumRow]
  have hcanon_mem : ∀ i < 203, ∀ b < nbOf (get8 statesV8 i) + 1,
      canonB (get8 statesV8 i) b ∈ statesList := by
    intro i _ b _
    rw [statesList_eq_genStates]
    exact canonAux_mem_genStates _
  rw [sumRow_table_eq_push inB canonB tagB hcanon_mem inB_nodup_all inB_empty_ge inB_sound_all
    inB_card_eq _ _ j hj]
  symm
  let e_snoc : (Fin (6 + 2 * (t + 1)) → ZMod k) ≃ (Fin (6 + 2 * t + 1) → ZMod k) × ZMod k :=
    { toFun := fun c => (fun v => c ⟨v.val, by omega⟩, c ⟨6 + 2 * t + 1, by omega⟩)
      invFun := fun p m => if h : m.val < 6 + 2 * t + 1 then p.1 ⟨m.val, h⟩ else p.2
      left_inv := fun c => by
        funext m; by_cases h : m.val < 6 + 2 * t + 1
        · simp [h]
        · have hm : m.val = 6 + 2 * t + 1 := by have := m.isLt; omega
          have : m = ⟨6 + 2 * t + 1, by omega⟩ := Fin.ext hm
          rw [this]; simp
      right_inv := fun ⟨c, y⟩ => by
        apply Prod.ext
        · funext v; simp [v.isLt]
        · simp }
  rw [Fintype.sum_equiv e_snoc _ (fun p =>
      if stateIdx (e_snoc.symm p ∘ front (t + 1)) = j
      then openWeight k (t + 1) (e_snoc.symm p) else 0) (fun c'' => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type]
  have hpart : ∀ c' : Fin (6 + 2 * t + 1) → ZMod k,
      (∑ y : ZMod k,
        if stateIdx (e_snoc.symm (c', y) ∘ front (t + 1)) = j
        then openWeight k (t + 1) (e_snoc.symm (c', y)) else 0) =
      ∑ i ∈ range 203, if stateIdx (c' ∘ frontMid t) = i then
        ∑ y : ZMod k,
          if stateIdx (e_snoc.symm (c', y) ∘ front (t + 1)) = j
          then openWeight k (t + 1) (e_snoc.symm (c', y)) else 0
      else 0 := by
    intro c'
    rw [sum_ite_eq, if_pos (mem_range.mpr (stateIdx_lt (c' ∘ frontMid t)))]
  rw [sum_congr rfl fun c _ => hpart c]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi203 : i < 203 := mem_range.mp hi
  have hinner : ∀ c' : Fin (6 + 2 * t + 1) → ZMod k, stateIdx (c' ∘ frontMid t) = i →
      (∑ y : ZMod k,
        if stateIdx (e_snoc.symm (c', y) ∘ front (t + 1)) = j
        then openWeight k (t + 1) (e_snoc.symm (c', y)) else 0) =
      (∑ b ∈ range (nbOf (get8 statesV8 i) + 1),
        if statesList.idxOf (canonB (get8 statesV8 i) b) = j
        then (wBPoly (tagB (get8 statesV8 i) b)).eval (k : ℝ) else 0) * midWeight k t c' := by
    intro c' hc'
    let f : Fin 6 → ZMod k := c' ∘ frontMid t
    have he_val : ∀ (y : ZMod k) (m : Fin (6 + 2 * (t + 1))),
        e_snoc.symm (c', y) m = if h : m.val < 6 + 2 * t + 1 then c' ⟨m.val, h⟩ else y :=
      fun _ _ => rfl
    have hf_front : ∀ y : ZMod k, e_snoc.symm (c', y) ∘ front (t + 1) =
        ![f 0, f 2, f 3, f 4, f 5, y] := by
      intro y; funext m
      fin_cases m
      · simp [he_val, front, frontMid, f]
      · have hlt := (front t 2).isLt
        simp [he_val, front, frontMid, f, show (front t 2).val < 6 + 2 * t + 1 by omega]
      · have hlt := (front t 3).isLt
        simp [he_val, front, frontMid, f, show (front t 3).val < 6 + 2 * t + 1 by omega]
      · have hlt := (front t 4).isLt
        simp [he_val, front, frontMid, f, show (front t 4).val < 6 + 2 * t + 1 by omega]
      · have hlt := (front t 5).isLt
        simp [he_val, front, frontMid, f, show (front t 5).val < 6 + 2 * t + 1 by omega]
      · simp [he_val, front]
    have how : ∀ y : ZMod k, openWeight k (t + 1) (e_snoc.symm (c', y)) =
        midWeight k t c' * edgeWeight k (f 0) y * edgeWeight k (f 1) y := by
      intro y
      unfold openWeight midWeight
      have h1 : (fun v : Fin (6 + 2 * t) => e_snoc.symm (c', y) ⟨v.val, by omega⟩) =
          (fun v : Fin (6 + 2 * t) => c' ⟨v.val, by omega⟩) := by
        funext v; rw [he_val]; simp [show v.val < 6 + 2 * t + 1 by omega]
      have h2 : e_snoc.symm (c', y) ⟨(front t 0).val, by have := (front t 0).isLt; omega⟩ =
          c' ⟨(front t 0).val, by have := (front t 0).isLt; omega⟩ := by
        rw [he_val]; have := (front t 0).isLt; simp [show (front t 0).val < 6 + 2 * t + 1 by omega]
      have h3 : e_snoc.symm (c', y) ⟨6 + 2 * t, by omega⟩ = f 0 := by
        rw [he_val]; simp [frontMid, f]
      have h4 : e_snoc.symm (c', y) ⟨6 + 2 * t + 1, by omega⟩ = y := by
        rw [he_val]; simp
      have h5 : e_snoc.symm (c', y) ⟨(front t 1).val, by have := (front t 1).isLt; omega⟩ = f 1 := by
        rw [he_val]; have := (front t 1).isLt
        simp [frontMid, f, show (front t 1).val < 6 + 2 * t + 1 by omega]
      have h6 : c' ⟨6 + 2 * t, by omega⟩ = f 0 := rfl
      rw [h1, h2, h3, h4, h5, h6]
    simp_rw [hf_front, how]
    rw [sum_extend_color f _
      (fun b => if statesList.idxOf (canonB (get8 statesV8 (stateIdx f)) b) = j then
          midWeight k t c' *
            (if b = (get8 statesV8 (stateIdx f)).getD 0 0 then (k : ℝ) - 1 else -1) *
            (if b = (get8 statesV8 (stateIdx f)).getD 1 0 then (k : ℝ) - 1 else -1)
        else 0)
      (if statesList.idxOf (canonB (get8 statesV8 (stateIdx f)) (nbOf (get8 statesV8 (stateIdx f)))) = j
        then midWeight k t c' * (-1 : ℝ) * (-1 : ℝ) else 0)]
    · rw [hc', sum_range_succ, add_mul]
      congr 1
      · rw [sum_mul]
        refine sum_congr rfl fun b hb => ?_
        have hblt : b < nbOf (get8 statesV8 i) := mem_range.mp hb
        have hbne : b ≠ nbOf (get8 statesV8 i) := by omega
        rw [wBPoly_eval_tagB k (get8 statesV8 i) b]
        simp only [hbne, ↓reduceIte]
        split_ifs <;> ring
      · rw [wBPoly_eval_tagB k (get8 statesV8 i) (nbOf (get8 statesV8 i))]
        simp only [↓reduceIte]
        split_ifs <;> ring
    · intro b hb
      rcases canon6_stepB_old f hb with ⟨hcan, heq0, heq1⟩
      unfold edgeWeight
      change (if statesList.idxOf (canon6 _) = j then _ else 0) = _
      rw [hcan]
      by_cases h0 : f 0 = (colors6 f)[b]'hb <;> by_cases h1 : f 1 = (colors6 f)[b]'hb
      · rw [if_pos h0, if_pos h1, if_pos (heq0.mp h0), if_pos (heq1.mp h1)]
      · rw [if_pos h0, if_neg h1, if_pos (heq0.mp h0), if_neg (mt heq1.mpr h1)]
      · rw [if_neg h0, if_pos h1, if_neg (mt heq0.mpr h0), if_pos (heq1.mp h1)]
      · rw [if_neg h0, if_neg h1, if_neg (mt heq0.mpr h0), if_neg (mt heq1.mpr h1)]
    · intro y hy
      rcases canon6_stepB_new f hy with ⟨hcan, hne0, hne1⟩
      unfold edgeWeight
      change (if statesList.idxOf (canon6 _) = j then _ else 0) = _
      rw [hcan, if_neg hne0, if_neg hne1]
  have hsum_c : (∑ c' : Fin (6 + 2 * t + 1) → ZMod k,
      if stateIdx (c' ∘ frontMid t) = i then
        ∑ y : ZMod k,
          if stateIdx (e_snoc.symm (c', y) ∘ front (t + 1)) = j
          then openWeight k (t + 1) (e_snoc.symm (c', y)) else 0
      else 0) =
      (∑ b ∈ range (nbOf (get8 statesV8 i) + 1),
        if statesList.idxOf (canonB (get8 statesV8 i) b) = j
        then (wBPoly (tagB (get8 statesV8 i) b)).eval (k : ℝ) else 0) *
      (∑ c' : Fin (6 + 2 * t + 1) → ZMod k,
        if stateIdx (c' ∘ frontMid t) = i then midWeight k t c' else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun c' _ => ?_
    split_ifs with hc'
    · exact hinner c' hc'
    · ring
  rw [hsum_c, ← ih i hi203, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [get8_mapV8]
  split_ifs <;> ring

private lemma dpPoly_eval_nat (k : Nat) [NeZero k] (t : Nat) :
    ∀ j < 203, (get8 (dpPoly t) j).eval (k : ℝ) =
      ∑ c : Fin (6 + 2 * t) → ZMod k, if stateIdx (c ∘ front t) = j then openWeight k t c else 0 := by
  induction t with
  | zero =>
    intro j hj
    have hfront0 : ∀ c : Fin 6 → ZMod k, c ∘ front 0 = c := fun c => by
      funext m; rfl
    simpa only [hfront0] using dpPoly_zero_eval_nat k j hj
  | succ t ih =>
    have hmid : ∀ i < 203, (get8 (stepAPoly (dpPoly t)) i).eval (k : ℝ) =
        ∑ c' : Fin (6 + 2 * t + 1) → ZMod k,
          if stateIdx (c' ∘ frontMid t) = i then midWeight k t c' else 0 :=
      fun i hi => dpPoly_stepA_eval_nat k t ih i hi
    exact fun j hj => dpPoly_stepB_eval_nat k t hmid j hj

/-! ### Closure and explicit multigraph (srcL, tgtL) -/

private lemma same4Of_eq_sum (s : List Nat) (hlen : s.length = 6) :
    same4Of s = ∑ i : Fin 4, if s.getD (i.val + 1) 0 = s.getD 0 0 then 1 else 0 := by
  match s, hlen with
  | [a0, a1, a2, a3, a4, a5], _ =>
    simp only [same4Of, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.getD_cons_zero, List.countP_cons, List.countP_nil, Fin.sum_univ_four, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    change (((0 + if (a4 == a0) = true then 1 else 0) +
      if (a3 == a0) = true then 1 else 0) +
      if (a2 == a0) = true then 1 else 0) +
      (if (a1 == a0) = true then 1 else 0) =
      (if a1 = a0 then 1 else 0) + (if a2 = a0 then 1 else 0) +
      (if a3 = a0 then 1 else 0) + (if a4 = a0 then 1 else 0)
    simp only [beq_iff_eq]
    omega

private lemma close4_weight_eq {k : Nat} (f : Fin 6 → ZMod k) :
    (∏ i : Fin 4, edgeWeight k (f 0) (f ⟨i.val + 1, by omega⟩)) =
      ((k : ℝ) - 1) ^ same4Of (get8 statesV8 (stateIdx f)) *
      (-1 : ℝ) ^ (4 - same4Of (get8 statesV8 (stateIdx f))) := by
  let s := get8 statesV8 (stateIdx f)
  have hvalid := statesV8_valid_at (stateIdx_lt f)
  have hsame4 : same4Of s = (univ.filter (fun i : Fin 4 => f 0 = f ⟨i.val + 1, by omega⟩)).card := by
    rw [same4Of_eq_sum s hvalid.1, card_filter]
    refine sum_congr rfl fun i _ => ?_
    have hiff : s.getD (i.val + 1) 0 = s.getD 0 0 ↔ f 0 = f ⟨i.val + 1, by omega⟩ := by
      rw [f_eq_iff_state_eq f 0 ⟨i.val + 1, by omega⟩, eq_comm]; rfl
    by_cases h : f 0 = f ⟨i.val + 1, by omega⟩
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hprod : (∏ i : Fin 4, edgeWeight k (f 0) (f ⟨i.val + 1, by omega⟩)) =
      (∏ _i ∈ univ.filter (fun i : Fin 4 => f 0 = f ⟨i.val + 1, by omega⟩), ((k : ℝ) - 1)) *
      (∏ _i ∈ univ.filter (fun i : Fin 4 => ¬ (f 0 = f ⟨i.val + 1, by omega⟩)), (-1 : ℝ)) := by
    unfold edgeWeight
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin 4 => f 0 = f ⟨i.val + 1, by omega⟩)]
    congr 1
    · refine prod_congr rfl fun i hi => by rw [if_pos (mem_filter.mp hi).2]
    · refine prod_congr rfl fun i hi => by rw [if_neg (mem_filter.mp hi).2]
  rw [hprod, prod_const, prod_const, hsame4]
  congr 2
  have hcompl := card_filter_compl (fun i : Fin 4 => f 0 = f ⟨i.val + 1, by omega⟩)
  rw [Fintype.card_fin] at hcompl
  omega

private lemma totalPoly_eval_closedWeight (k : Nat) [NeZero k] (L : Nat) :
    (totalPoly L).eval (k : ℝ) = ∑ c : Fin (6 + 2 * L) → ZMod k, closedWeight k L c := by
  unfold totalPoly
  rw [dotV8_eq_sum, Polynomial.eval_finsetSum]
  have hsplit : ∑ i ∈ range 256, (closeEntryPoly (get8 stateMeta i) (get8 (dpPoly L) i)).eval (k : ℝ) =
      ∑ i ∈ range 203, (closeEntryPoly (get8 stateMeta i) (get8 (dpPoly L) i)).eval (k : ℝ) := by
    rw [show (256 : Nat) = 203 + 53 from rfl, sum_range_add]
    have hzero : ∑ i ∈ range 53,
        (closeEntryPoly (get8 stateMeta (203 + i)) (get8 (dpPoly L) (203 + i))).eval (k : ℝ) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hm := stateMeta_ge (by omega : 203 ≤ 203 + i) (by have := mem_range.mp hi; omega)
      simp only [closeEntryPoly, hm, beq_self_eq_true, ↓reduceIte, Polynomial.eval_zero]
    rw [hzero, add_zero]
  rw [hsplit]
  have hterm : ∀ i ∈ range 203,
      (closeEntryPoly (get8 stateMeta i) (get8 (dpPoly L) i)).eval (k : ℝ) =
      ∑ c : Fin (6 + 2 * L) → ZMod k,
        if stateIdx (c ∘ front L) = i then closedWeight k L c else 0 := by
    intro i hi
    have hi203 : i < 203 := mem_range.mp hi
    unfold closeEntryPoly
    rw [stateMeta_at hi203]
    have hnb0 : (nbOf (get8 statesV8 i) == 0) = false := by
      apply beq_false_of_ne; unfold nbOf; omega
    rw [hnb0]; simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_neg,
      dpPoly_eval_nat k L i hi203, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · unfold closedWeight
      have hc4 := close4_weight_eq (c ∘ front L)
      rw [hc] at hc4
      change _ = openWeight k L c * ∏ m : Fin 4, edgeWeight k ((c ∘ front L) 0) ((c ∘ front L) ⟨m.val + 1, by omega⟩)
      rw [hc4]; ring
    · ring
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_ite_eq, if_pos (mem_range.mpr (stateIdx_lt (c ∘ front L)))]

def openEdge : (t : Nat) → Fin (5 + 3 * t) → Fin (6 + 2 * t) × Fin (6 + 2 * t)
  | 0, e => (0, ⟨e.val + 1, by omega⟩)
  | t' + 1, e =>
    if h : e.val < 5 + 3 * t' then
      let p := openEdge t' ⟨e.val, h⟩
      (⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨p.2.val, by have := p.2.isLt; omega⟩)
    else if e.val = 5 + 3 * t' then
      (⟨(front t' 0).val, by have := (front t' 0).isLt; omega⟩, ⟨6 + 2 * t', by omega⟩)
    else if e.val = 5 + 3 * t' + 1 then
      (⟨6 + 2 * t', by omega⟩, ⟨6 + 2 * t' + 1, by omega⟩)
    else
      (⟨(front t' 1).val, by have := (front t' 1).isLt; omega⟩, ⟨6 + 2 * t' + 1, by omega⟩)

def closedEdge (L : Nat) (e : Fin (9 + 3 * L)) : Fin (6 + 2 * L) × Fin (6 + 2 * L) :=
  if h : e.val < 5 + 3 * L then
    openEdge L ⟨e.val, h⟩
  else
    (front L 0, front L ⟨e.val - (5 + 3 * L) + 1, by omega⟩)

def srcL (L : Nat) (e : Fin (9 + 3 * L)) : Fin (6 + 2 * L) := (closedEdge L e).1
def tgtL (L : Nat) (e : Fin (9 + 3 * L)) : Fin (6 + 2 * L) := (closedEdge L e).2

private lemma prod_openEdge (k : Nat) (t : Nat) (c : Fin (6 + 2 * t) → ZMod k) :
    (∏ e : Fin (5 + 3 * t), edgeWeight k (c (openEdge t e).1) (c (openEdge t e).2)) =
      openWeight k t c := by
  induction t with
  | zero =>
    unfold openWeight
    refine prod_congr rfl fun e _ => ?_
    simp [openEdge, Fin.succ]
  | succ t ih =>
    have hsplit : 5 + 3 * (t + 1) = (5 + 3 * t) + 3 := by omega
    rw [Fintype.prod_equiv (finCongr hsplit) _ (fun e =>
        edgeWeight k (c (openEdge (t + 1) ((finCongr hsplit).symm e)).1)
          (c (openEdge (t + 1) ((finCongr hsplit).symm e)).2)) (fun _ => by rw [Equiv.symm_apply_apply])]
    rw [Fin.prod_univ_add, Fin.prod_univ_three]
    have hfirst : (∏ e : Fin (5 + 3 * t),
        edgeWeight k (c (openEdge (t + 1) ((finCongr hsplit).symm (Fin.castAdd 3 e))).1)
          (c (openEdge (t + 1) ((finCongr hsplit).symm (Fin.castAdd 3 e))).2)) =
        openWeight k t (fun v => c ⟨v.val, by omega⟩) := by
      rw [← ih (fun v => c ⟨v.val, by omega⟩)]
      refine prod_congr rfl fun e _ => ?_
      have hlt : ((finCongr hsplit).symm (Fin.castAdd 3 e)).val < 5 + 3 * t := by
        simp [finCongr, e.isLt]
      rw [openEdge, dif_pos hlt]
      rfl
    rw [hfirst]
    have h0 : ((finCongr hsplit).symm (Fin.natAdd (5 + 3 * t) 0)).val = 5 + 3 * t := by
      simp [finCongr]
    have h1 : ((finCongr hsplit).symm (Fin.natAdd (5 + 3 * t) 1)).val = 5 + 3 * t + 1 := by
      simp [finCongr]
    have h2 : ((finCongr hsplit).symm (Fin.natAdd (5 + 3 * t) 2)).val = 5 + 3 * t + 2 := by
      simp [finCongr]
    have e0 : openEdge (t + 1) ((finCongr hsplit).symm (Fin.natAdd (5 + 3 * t) 0)) =
        (⟨(front t 0).val, by have := (front t 0).isLt; omega⟩, ⟨6 + 2 * t, by omega⟩) := by
      rw [openEdge, dif_neg (by omega), if_pos h0]
    have e1 : openEdge (t + 1) ((finCongr hsplit).symm (Fin.natAdd (5 + 3 * t) 1)) =
        (⟨6 + 2 * t, by omega⟩, ⟨6 + 2 * t + 1, by omega⟩) := by
      rw [openEdge, dif_neg (by omega), if_neg (by omega), if_pos h1]
    have e2 : openEdge (t + 1) ((finCongr hsplit).symm (Fin.natAdd (5 + 3 * t) 2)) =
        (⟨(front t 1).val, by have := (front t 1).isLt; omega⟩, ⟨6 + 2 * t + 1, by omega⟩) := by
      rw [openEdge, dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e0, e1, e2]
    change openWeight k t (fun v => c ⟨v.val, by omega⟩) *
      (edgeWeight k (c ⟨(front t 0).val, by have := (front t 0).isLt; omega⟩) (c ⟨6 + 2 * t, by omega⟩) *
       edgeWeight k (c ⟨6 + 2 * t, by omega⟩) (c ⟨6 + 2 * t + 1, by omega⟩) *
       edgeWeight k (c ⟨(front t 1).val, by have := (front t 1).isLt; omega⟩) (c ⟨6 + 2 * t + 1, by omega⟩)) =
      openWeight k t (fun v => c ⟨v.val, by omega⟩) *
      edgeWeight k (c ⟨(front t 0).val, by have := (front t 0).isLt; omega⟩) (c ⟨6 + 2 * t, by omega⟩) *
      edgeWeight k (c ⟨6 + 2 * t, by omega⟩) (c ⟨6 + 2 * t + 1, by omega⟩) *
      edgeWeight k (c ⟨(front t 1).val, by have := (front t 1).isLt; omega⟩) (c ⟨6 + 2 * t + 1, by omega⟩)
    ring

private lemma prod_closedEdge (k : Nat) (L : Nat) (c : Fin (6 + 2 * L) → ZMod k) :
    (∏ e : Fin (9 + 3 * L), edgeWeight k (c (srcL L e)) (c (tgtL L e))) =
      closedWeight k L c := by
  have hsplit : 9 + 3 * L = (5 + 3 * L) + 4 := by omega
  rw [Fintype.prod_equiv (finCongr hsplit) _ (fun e =>
      edgeWeight k (c (srcL L ((finCongr hsplit).symm e)))
        (c (tgtL L ((finCongr hsplit).symm e)))) (fun _ => by rw [Equiv.symm_apply_apply])]
  rw [Fin.prod_univ_add]
  unfold closedWeight
  congr 1
  · rw [← prod_openEdge k L c]
    refine prod_congr rfl fun e _ => ?_
    simp [srcL, tgtL, closedEdge, finCongr, e.isLt]
  · refine prod_congr rfl fun i _ => ?_
    have hval : ((finCongr hsplit).symm (Fin.natAdd (5 + 3 * L) i)).val = 5 + 3 * L + i.val := by
      simp [finCongr]
    have hnot : ¬ (5 + 3 * L + i.val < 5 + 3 * L) := by omega
    simp only [srcL, tgtL, closedEdge, hval, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

private lemma totalPoly_eval_nat (L k : Nat) (hk : 1 ≤ k) :
    (totalPoly L).eval (k : ℝ) =
      ((k : ℝ) ^ (6 + 2 * L)) * (nzFlowCount (srcL L) (tgtL L) k : ℝ) := by
  have : NeZero k := ⟨by omega⟩
  rw [totalPoly_eval_closedWeight k L]
  have hp := potts_eq_nzFlowCount (srcL L) (tgtL L) k
  simp only [Fintype.card_fin] at hp
  rw [hp]
  refine sum_congr rfl fun c _ => (prod_closedEdge k L c).symm

/-! ### Exact kernel evaluations at q = 5 and q = 33/8 for L = 55 -/

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma evalTotal_5_pos : evalTotal 5 1 55 > 0 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private lemma evalTotal_33_8_neg : evalTotal 33 8 55 < 0 := by decide

theorem main_disproof :
    ¬ (∀ (V E : Type) [Fintype V] [Fintype E] (src tgt : E → V) (F : Polynomial ℝ),
      (∀ k : ℕ, 1 ≤ k → F.eval (k : ℝ) = nzFlowCount src tgt k) → F ≠ 0 →
      ∀ x : ℝ, F.IsRoot x → x ≤ 4) := by
  intro hmain
  rcases exists_flow_poly (srcL 55) (tgtL 55) with ⟨F, hF⟩
  have hpoly_eq : Polynomial.X ^ 116 * F = totalPoly 55 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) = x} := by
      refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ)) ?_ ?_
      · intro a b hab
        have : a + 1 = b + 1 := Nat.cast_injective hab
        omega
      · intro n; exact ⟨n + 1, by omega, rfl⟩
    refine hinf.mono ?_
    rintro x ⟨k, hk, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      hF k hk, totalPoly_eval_nat 55 k hk]
  have hP5 : 0 < (totalPoly 55).eval (5 : ℝ) := by
    have hc := evalTotal_cast 5 1 (by norm_num) 55
    have hpos : (0 : ℝ) < (evalTotal 5 1 55 : ℝ) := Int.cast_pos.mpr evalTotal_5_pos
    simp only [Int.cast_ofNat, Int.cast_one, div_one, one_pow, one_mul] at hc
    linarith
  have hP33 : (totalPoly 55).eval ((33 : ℝ) / 8) < 0 := by
    have hc := evalTotal_cast 33 8 (by norm_num) 55
    have hneg : (evalTotal 33 8 55 : ℝ) < 0 := Int.cast_lt_zero.mpr evalTotal_33_8_neg
    have hDpos : (0 : ℝ) < ((8 : ℤ) : ℝ) ^ (15 + 3 * 55) := by positivity
    rw [hc] at hneg
    exact (mul_neg_iff.mp hneg).resolve_right (fun h => not_lt_of_gt hDpos h.1) |>.2
  have hF5 : 0 < F.eval (5 : ℝ) := by
    have h1 : ((5 : ℝ) ^ 116) * F.eval 5 = (totalPoly 55).eval 5 := by
      simpa using congrArg (Polynomial.eval (5 : ℝ)) hpoly_eq
    have hpow : (0 : ℝ) < (5 : ℝ) ^ 116 := by positivity
    nlinarith
  have hF33 : F.eval ((33 : ℝ) / 8) < 0 := by
    have h1 : (((33 : ℝ) / 8) ^ 116) * F.eval ((33 : ℝ) / 8) = (totalPoly 55).eval ((33 : ℝ) / 8) := by
      simpa using congrArg (Polynomial.eval ((33 : ℝ) / 8)) hpoly_eq
    have hpow : (0 : ℝ) < ((33 : ℝ) / 8) ^ 116 := by positivity
    nlinarith
  have hFne : F ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hF5; linarith
  have hcont : ContinuousOn (fun x : ℝ => F.eval x) (Set.Icc ((33 : ℝ) / 8) 5) :=
    F.continuous.continuousOn
  have h0mem : (0 : ℝ) ∈ Set.Icc (F.eval ((33 : ℝ) / 8)) (F.eval 5) := ⟨le_of_lt hF33, le_of_lt hF5⟩
  rcases intermediate_value_Icc (by norm_num : (33 : ℝ) / 8 ≤ 5) hcont h0mem with ⟨x, hxIcc, hx0⟩
  have hle4 : x ≤ 4 := hmain (Fin 116) (Fin 174) (srcL 55) (tgtL 55) F hF hFne x hx0
  linarith [hxIcc.1]



end OMA.OpgFlowDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_real_roots_of_the_flow_polynomial.main) :=
  OMA.OpgFlowDisproof.main_disproof
