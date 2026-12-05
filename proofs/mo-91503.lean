import OMAStatements.S_mo_91503
import Mathlib

open Finset
open scoped BigOperators

namespace OMA.P_mo_91503

open OMA.S_mo_91503

/-! ### 1. Star treewidth construction and uniform `w`-subset retention -/

/-- The star tree on `Fin (n + 1)` centered at `0`. -/
def starTree (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

lemma starTree_connected (n : ℕ) : (starTree n).Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  have h0 : ∀ x : Fin (n + 1), (starTree n).Reachable 0 x := fun x => by
    by_cases hx : x = 0
    · subst hx; exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
  exact (h0 u).symm.trans (h0 v)

lemma starTree_isAcyclic (n : ℕ) : (starTree n).IsAcyclic := by
  intro u p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ v _ huv p1 =>
    cases p1 with
    | nil => exact (starTree n).loopless.irrefl _ huv
    | @cons _ w _ hvw p2 =>
      cases p2 with
      | nil =>
        have hed := hp.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.nodup_cons, List.mem_singleton] at hed
        exact hed.1 Sym2.eq_swap
      | @cons _ x _ hwx p3 =>
        have hstep : ∀ {a b : Fin (n + 1)}, (starTree n).Adj a b → a = 0 ∨ b = 0 := by
          intro a b hab
          rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hne0 : ∀ {a b : Fin (n + 1)}, (starTree n).Adj a b → a = 0 → b ≠ 0 := by
          intro a b hab ha
          subst ha
          rcases hab with ⟨_, h⟩ | ⟨h, hne⟩
          · exact h
          · exact absurd rfl hne
        have hnd := hp.support_nodup
        have htail : (SimpleGraph.Walk.cons huv (.cons hvw (.cons hwx p3))).support.tail =
            v :: w :: x :: p3.support.tail := by
          simp [SimpleGraph.Walk.support_cons]
        rw [htail] at hnd
        by_cases hu0 : u = 0
        · have hv0 : v ≠ 0 := hne0 huv hu0
          have hw0 : w = 0 := by
            rcases hstep hvw with h | h
            · exact absurd h hv0
            · exact h
          have hmem : u ∈ (x :: p3.support.tail) := by
            have hend := SimpleGraph.Walk.end_mem_support p3
            cases p3 with
            | nil => simp
            | cons _ _ =>
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at hend ⊢
              rcases hend with rfl | h
              · exact Or.inl rfl
              · exact Or.inr h
          have h0in : w ∈ x :: p3.support.tail := by rw [hw0, ← hu0]; exact hmem
          simp only [List.nodup_cons] at hnd
          exact hnd.2.1 h0in
        · have hv0 : v = 0 := by
            rcases hstep huv with h | h
            · exact absurd h hu0
            · exact h
          have hw0 : w ≠ 0 := hne0 hvw hv0
          have hx0 : x = 0 := by
            rcases hstep hwx with h | h
            · exact absurd h hw0
            · exact h
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          exact hnd.1.2.1 (hv0.trans hx0.symm)

lemma starTree_isTree (n : ℕ) : (starTree n).IsTree :=
  ⟨starTree_connected n, starTree_isAcyclic n⟩

/-- Subgraph of `G` keeping edges incident to at least one vertex in `S`. -/
def starSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ (u ∈ S ∨ v ∈ S)
  symm := ⟨fun _ _ ⟨hadj, hmem⟩ => ⟨hadj.symm, hmem.symm⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ => G.loopless.irrefl _ hadj⟩

lemma starSubgraph_le {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    starSubgraph G S ≤ G :=
  fun _ _ h => h.1

lemma hasTreewidthAtMost_starSubgraph {n w : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hS : S.card ≤ w) :
    HasTreewidthAtMost (starSubgraph G S) w := by
  let bag : Fin (n + 1) → Finset (Fin n) := fun i =>
    Fin.cases S (fun v => insert v S) i
  refine ⟨n + 1, starTree n, starTree_isTree n, bag, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · dsimp only [bag]; rw [Fin.cases_zero]; omega
    · intro v
      dsimp only [bag]; rw [Fin.cases_succ]
      exact le_trans (Finset.card_insert_le v S) (Nat.add_le_add_right hS 1)
  · intro u v ⟨_, huv⟩
    rcases huv with hu | hv
    · refine ⟨v.succ, ?_, ?_⟩
      · dsimp only [bag]; rw [Fin.cases_succ]; exact Finset.mem_insert_of_mem hu
      · dsimp only [bag]; rw [Fin.cases_succ]; exact Finset.mem_insert_self v S
    · refine ⟨u.succ, ?_, ?_⟩
      · dsimp only [bag]; rw [Fin.cases_succ]; exact Finset.mem_insert_self u S
      · dsimp only [bag]; rw [Fin.cases_succ]; exact Finset.mem_insert_of_mem hv
  · intro v
    by_cases hv : v ∈ S
    · have hall : ∀ i : Fin (n + 1), v ∈ bag i := fun i => by
        refine Fin.cases ?_ ?_ i
        · dsimp only [bag]; rw [Fin.cases_zero]; exact hv
        · intro u; dsimp only [bag]; rw [Fin.cases_succ]; exact Finset.mem_insert_of_mem hv
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨0, hall 0⟩⟩ }
      have h0 : ∀ x : {i : Fin (n + 1) // v ∈ bag i},
          ((starTree n).induce {i | v ∈ bag i}).Reachable ⟨0, hall 0⟩ x := fun x => by
        by_cases hx : x.1 = 0
        · have : x = ⟨0, hall 0⟩ := Subtype.ext hx
          rw [this]
        · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hx⟩)
      exact (h0 a).symm.trans (h0 b)
    · have honly : ∀ i : Fin (n + 1), v ∈ bag i ↔ i = v.succ := fun i => by
        refine Fin.cases ?_ ?_ i
        · dsimp only [bag]; rw [Fin.cases_zero]
          exact ⟨fun h => absurd h hv, fun h => absurd h (Fin.succ_ne_zero v).symm⟩
        · intro u
          dsimp only [bag]; rw [Fin.cases_succ, Finset.mem_insert]
          exact ⟨fun h => by rcases h with rfl | h; exact rfl; exact absurd h hv,
            fun h => Or.inl (Fin.succ_injective _ h).symm⟩
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨v.succ, (honly v.succ).mpr rfl⟩⟩ }
      have hab : a = b := Subtype.ext (((honly a.1).mp a.2).trans ((honly b.1).mp b.2).symm)
      rw [hab]

lemma hasTreewidthAtMost_bot (n w : ℕ) : HasTreewidthAtMost (⊥ : SimpleGraph (Fin n)) w := by
  have h : starSubgraph (⊥ : SimpleGraph (Fin n)) ∅ = ⊥ := by
    ext u v; simp [starSubgraph]
  rw [← h]
  exact hasTreewidthAtMost_starSubgraph ⊥ ∅ (by simp)

lemma hasTreewidthAtMost_of_le {n w : ℕ} (G : SimpleGraph (Fin n)) (hnw : n ≤ w) :
    HasTreewidthAtMost G w := by
  have h : starSubgraph G Finset.univ = G := by
    ext u v; simp [starSubgraph]
  rw [← h]
  exact hasTreewidthAtMost_starSubgraph G Finset.univ (by simpa using hnw)

lemma choose_two_mul_choose_sub_two (n w : ℕ) (hw : w ≤ n) :
    n.choose 2 * (n - 2).choose w = n.choose w * (n - w).choose 2 := by
  by_cases hn2 : n < 2
  · have h1 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt hn2
    have h2 : (n - w).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2, zero_mul, mul_zero]
  · by_cases h2 : w + 2 ≤ n
    · have hmul := Nat.choose_mul (n := n) (k := n - w) (s := 2) (by omega)
      rw [Nat.choose_symm hw] at hmul
      have hsub : n - w - 2 = (n - 2) - w := by omega
      rw [hsub, Nat.choose_symm (by omega : w ≤ n - 2)] at hmul
      exact hmul.symm
    · have h1 : (n - 2).choose w = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2' : (n - w).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1, h2', mul_zero, mul_zero]

lemma worstCaseRetention_mem_Icc (n w : ℕ) :
    worstCaseRetention n w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold worstCaseRetention
  have hle : ((n - w).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.sub_le n w))
  have hnn : (0 : ℝ) ≤ ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) := by positivity
  have hle1 : ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) ≤ 1 := by
    by_cases h0 : (n.choose 2 : ℝ) = 0
    · rw [h0, div_zero]; norm_num
    · have hpos : (0 : ℝ) < (n.choose 2 : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      exact (div_le_one hpos).mpr hle
  exact ⟨by linarith, by linarith⟩

lemma canRetain_worstCaseRetention (n w : ℕ) (G : SimpleGraph (Fin n)) :
    CanRetain G w (worstCaseRetention n w) := by
  classical
  refine ⟨worstCaseRetention_mem_Icc n w, ?_⟩
  by_cases hn1 : n ≤ 1
  · -- G has no edges, so point mass on ⊥ works.
    refine ⟨fun H => if H = ⊥ then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro H; dsimp only; split_ifs <;> norm_num
    · simp
    · intro H hH
      have hbot : H = ⊥ := by by_contra hne; exact hH (if_neg hne)
      rw [hbot]
      exact ⟨bot_le, hasTreewidthAtMost_bot n w⟩
    · intro e he
      exfalso
      rcases e with ⟨u, v⟩
      have hadj : G.Adj u v := he
      have hne : u ≠ v := G.ne_of_adj hadj
      exact hne (Fin.ext (by omega))
  · by_cases hnw : n ≤ w
    · -- G itself has treewidth ≤ w; point mass on G gives retention 1.
      refine ⟨fun H => if H = G then 1 else 0, ?_, ?_, ?_, ?_⟩
      · intro H; dsimp only; split_ifs <;> norm_num
      · simp
      · intro H hH
        have hHG : H = G := by by_contra hne; exact hH (if_neg hne)
        rw [hHG]
        exact ⟨le_rfl, hasTreewidthAtMost_of_le G hnw⟩
      · intro e he
        have hsum : (∑ H : SimpleGraph (Fin n),
            if e ∈ H.edgeSet then (if H = G then (1 : ℝ) else 0) else 0) = 1 := by
          rw [Finset.sum_eq_single G]
          · simp [he]
          · intro H _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ G) h
        rw [hsum]
        exact (worstCaseRetention_mem_Icc n w).2
    · -- Main regime: 2 ≤ n and w < n; uniform distribution over w-subsets.
      have hn2 : 2 ≤ n := by omega
      have hwn : w ≤ n := by omega
      let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard w
      have hPcard : P.card = n.choose w := by simp [P]
      have hchoose_pos : (0 : ℝ) < (n.choose w : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hwn)
      let μ : SimpleGraph (Fin n) → ℝ := fun H =>
        ((P.filter (fun S => starSubgraph G S = H)).card : ℝ) / (n.choose w : ℝ)
      refine ⟨μ, ?_, ?_, ?_, ?_⟩
      · intro H; dsimp only [μ]; positivity
      · dsimp only [μ]
        rw [← Finset.sum_div]
        have hsum_nat : (∑ H : SimpleGraph (Fin n),
            (P.filter (fun S => starSubgraph G S = H)).card) = P.card := by
          simpa using (Finset.card_eq_sum_card_fiberwise
            (f := starSubgraph G) (s := P) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)).symm
        rw [← Nat.cast_sum, hsum_nat, hPcard, div_self (ne_of_gt hchoose_pos)]
      · intro H hH
        have hne : (P.filter (fun S => starSubgraph G S = H)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hH
          dsimp only [μ]
          rw [hemp]; simp
        obtain ⟨S, hS⟩ := hne
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        rcases hS with ⟨⟨_, hScard⟩, rfl⟩
        exact ⟨starSubgraph_le G S, hasTreewidthAtMost_starSubgraph G S (le_of_eq hScard)⟩
      · intro e he
        rcases e with ⟨u, v⟩
        have hadj : G.Adj u v := he
        have huv : u ≠ v := G.ne_of_adj hadj
        dsimp only [μ]
        have hsum_eq : (∑ H : SimpleGraph (Fin n),
            if s(u, v) ∈ H.edgeSet then
              ((P.filter (fun S => starSubgraph G S = H)).card : ℝ) / (n.choose w : ℝ)
            else 0) =
            ((P.filter (fun S => u ∈ S ∨ v ∈ S)).card : ℝ) / (n.choose w : ℝ) := by
          have hite : ∀ H : SimpleGraph (Fin n),
              (if s(u, v) ∈ H.edgeSet then
                ((P.filter (fun S => starSubgraph G S = H)).card : ℝ) / (n.choose w : ℝ)
              else 0) =
              ((if s(u, v) ∈ H.edgeSet then
                (P.filter (fun S => starSubgraph G S = H)).card else 0 : ℕ) : ℝ) /
                (n.choose w : ℝ) := by
            intro H; split_ifs <;> simp
          simp_rw [hite, ← Finset.sum_div, ← Nat.cast_sum]
          congr 2
          have hfib := Finset.card_eq_sum_card_fiberwise
            (f := starSubgraph G)
            (s := P.filter (fun S => u ∈ S ∨ v ∈ S))
            (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
          rw [hfib]
          refine Finset.sum_congr rfl fun H _ => ?_
          by_cases hH : s(u, v) ∈ H.edgeSet
          · rw [if_pos hH]
            congr 1
            ext S
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hSP, rfl⟩
              have hmem : (starSubgraph G S).Adj u v := hH
              exact ⟨⟨hSP, hmem.2⟩, rfl⟩
            · rintro ⟨⟨hSP, _⟩, rfl⟩
              exact ⟨hSP, rfl⟩
          · rw [if_neg hH]
            symm
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro S hS hEq
            rw [Finset.mem_filter] at hS
            apply hH
            rw [← hEq]
            exact ⟨hadj, hS.2⟩
        rw [hsum_eq]
        -- Complement inside P: subsets S disjoint from {u, v}
        have hcomp_eq : P.filter (fun S => ¬(u ∈ S ∨ v ∈ S)) =
            ((Finset.univ \ {u, v} : Finset (Fin n)).powersetCard w) := by
          ext S
          simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and, not_or, Finset.subset_sdiff, Finset.disjoint_insert_right,
            Finset.disjoint_singleton_right]
          tauto
        have hmiss_card : (P.filter (fun S => ¬(u ∈ S ∨ v ∈ S))).card = (n - 2).choose w := by
          rw [hcomp_eq, Finset.card_powersetCard]
          have hpair : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair huv
          have hdiff : (Finset.univ \ {u, v} : Finset (Fin n)).card = n - 2 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair]
          rw [hdiff]
        have hpart : (P.filter (fun S => u ∈ S ∨ v ∈ S)).card +
            (P.filter (fun S => ¬(u ∈ S ∨ v ∈ S))).card = P.card := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have h1 : ∀ S ∈ P, (if u ∈ S ∨ v ∈ S then 1 else 0) +
              (if ¬(u ∈ S ∨ v ∈ S) then 1 else 0) = 1 := fun S _ => by
            by_cases h : u ∈ S ∨ v ∈ S <;> simp [h]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        have hhit_le : (n - 2).choose w ≤ n.choose w := by
          rw [← hmiss_card, ← hPcard]; omega
        have hhit_card : (P.filter (fun S => u ∈ S ∨ v ∈ S)).card =
            n.choose w - (n - 2).choose w := by
          rw [hPcard, hmiss_card] at hpart; omega
        rw [hhit_card, Nat.cast_sub hhit_le, sub_div, div_self (ne_of_gt hchoose_pos)]
        unfold worstCaseRetention
        have hn2_pos : (0 : ℝ) < (n.choose 2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos hn2)
        have hratio : ((n - 2).choose w : ℝ) / (n.choose w : ℝ) =
            ((n - w).choose 2 : ℝ) / (n.choose 2 : ℝ) := by
          rw [div_eq_div_iff (ne_of_gt hchoose_pos) (ne_of_gt hn2_pos)]
          have hnat := choose_two_mul_choose_sub_two n w hwn
          have hcast : ((n.choose 2 * (n - 2).choose w : ℕ) : ℝ) =
              ((n.choose w * (n - w).choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hcast
          linarith
        rw [hratio]

/-! ### 2. Treewidth edge-count upper bound and worst-case optimality -/

def HasTreeDecomp {V U : Type*} (H : SimpleGraph V) (w : ℕ)
    (T : SimpleGraph U) (bag : U → Finset V) : Prop :=
  T.IsTree ∧
  (∀ i, (bag i).card ≤ w + 1) ∧
  (∀ u v, H.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i) ∧
  (∀ v, (T.induce {i | v ∈ bag i}).Connected)

lemma exists_leaf_of_isTree {U : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card U) :
    ∃ l r : U, T.Adj l r ∧ ∀ u, T.Adj l u → u = r := by
  classical
  have hedge := hT.card_edgeFinset
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
  have hlt : ∑ u : U, T.degree u < ∑ _u : U, 2 := by
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨l, _, hdeg_lt⟩ := Finset.exists_lt_of_sum_lt hlt
  have hne_exists : ∃ x : U, x ≠ l := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset U) ⊆ {l} := fun x _ => Finset.mem_singleton.mpr (hall x)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Finset.card_singleton] at hle
    omega
  obtain ⟨x, hxl⟩ := hne_exists
  obtain ⟨p⟩ := hT.connected l x
  cases p with
  | nil => exact absurd rfl hxl
  | @cons _ r _ hlr _ =>
    refine ⟨l, r, hlr, fun u hlu => ?_⟩
    by_contra hur
    have hsub : ({r, u} : Finset U) ⊆ T.neighborFinset l := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hlr
      · exact hlu
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hur), SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega

lemma not_mem_support_of_unique_adj {U : Type*} {T : SimpleGraph U} {l r : U}
    (huniq : ∀ u, T.Adj l u → u = r) :
    ∀ {a b : U} (p : T.Walk a b), p.IsPath → a ≠ l → b ≠ l → l ∉ p.support
  | _, _, .nil, _, ha, _, hmem => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
      exact ha hmem.symm
  | a, _, .cons (v := b) h_ab p', hpath, ha, hb, hmem => by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact ha rfl
      · by_cases hbl : b = l
        · subst hbl
          cases p' with
          | nil => exact hb rfl
          | @cons _ c _ h_lc p'' =>
            have har : a = r := huniq a h_ab.symm
            have hcr : c = r := huniq c h_lc
            have hnd := hpath.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inr (by rw [har, ← hcr]; exact SimpleGraph.Walk.start_mem_support p''))
        · exact not_mem_support_of_unique_adj huniq p' hpath.of_cons hbl hb hmem'

lemma walk_lift_induce {U : Type*} {T : SimpleGraph U} {P : Set U} :
    ∀ {a b : U} (p : T.Walk a b), (∀ x ∈ p.support, x ∈ P) →
      ∀ (ha : a ∈ P) (hb : b ∈ P), (T.induce P).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | a, _, .nil, _, ha, hb => by
      have : (⟨a, ha⟩ : P) = ⟨a, hb⟩ := Subtype.ext rfl
      rw [this]
  | a, c, .cons (v := b) hab p', hall, ha, hc => by
      have hb : b ∈ P := hall b (by simp [SimpleGraph.Walk.support_cons])
      have htail : ∀ x ∈ p'.support, x ∈ P := fun x hx =>
        hall x (by simp [SimpleGraph.Walk.support_cons, hx])
      have hadj : (T.induce P).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hadj.reachable.trans (walk_lift_induce p' htail hb hc)

lemma choose_two_sub_step (n w : ℕ) (h : w + 2 ≤ n) :
    (n - 1).choose 2 - (n - 1 - w).choose 2 + w = n.choose 2 - (n - w).choose 2 := by
  have h1 : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    have hn : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have h2 : (n - w).choose 2 = (n - 1 - w).choose 2 + (n - 1 - w) := by
    have hnw : n - w = (n - 1 - w) + 1 := by omega
    conv_lhs => rw [hnw]
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hle1 : (n - 1 - w).choose 2 ≤ (n - 1).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hle2 : (n - w).choose 2 ≤ n.choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  omega

lemma card_edgeFinset_le_induce_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    H.edgeFinset.card ≤ (H.induce {x : V | x ≠ v}).edgeFinset.card + H.degree v := by
  classical
  let E_no : Finset (Sym2 V) := H.edgeFinset.filter (fun e => v ∉ e)
  let E_yes : Finset (Sym2 V) := H.edgeFinset.filter (fun e => v ∈ e)
  have hpart : E_yes.card + E_no.card = H.edgeFinset.card := by
    dsimp only [E_yes, E_no]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ e ∈ H.edgeFinset, (if v ∈ e then 1 else 0) + (if v ∉ e then 1 else 0) = 1 :=
      fun e _ => by by_cases h : v ∈ e <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  -- Map `H.induce {x | x ≠ v}` edges injectively onto `E_no`
  let ι : Sym2 {x : V // x ≠ v} → Sym2 V := Sym2.map Subtype.val
  have hι_inj : Function.Injective ι := Sym2.map.injective Subtype.val_injective
  have hE_no_sub : E_no ⊆ (H.induce {x : V | x ≠ v}).edgeFinset.image ι := by
    intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    have hadj : H.Adj a b := he.1
    have ha : a ≠ v := fun h => he.2 (by simp [h])
    have hb : b ≠ v := fun h => he.2 (by simp [h])
    refine Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset]
    exact hadj
  have hcard_no : E_no.card ≤ (H.induce {x : V | x ≠ v}).edgeFinset.card := by
    calc E_no.card ≤ ((H.induce {x : V | x ≠ v}).edgeFinset.image ι).card :=
          Finset.card_le_card hE_no_sub
      _ = (H.induce {x : V | x ≠ v}).edgeFinset.card :=
          Finset.card_image_of_injective _ hι_inj
  -- Map `H.neighborFinset v` onto `E_yes`
  have hE_yes_sub : E_yes ⊆ (H.neighborFinset v).image (fun u => s(v, u)) := by
    intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    have hadj : H.Adj a b := he.1
    simp only [Sym2.mem_iff] at he
    rcases he.2 with rfl | rfl
    · exact Finset.mem_image.mpr ⟨b, (SimpleGraph.mem_neighborFinset H v b).mpr hadj, rfl⟩
    · exact Finset.mem_image.mpr ⟨a, (SimpleGraph.mem_neighborFinset H v a).mpr hadj.symm,
        Sym2.eq_swap⟩
  have hcard_yes : E_yes.card ≤ H.degree v := by
    calc E_yes.card ≤ ((H.neighborFinset v).image (fun u => s(v, u))).card :=
          Finset.card_le_card hE_yes_sub
      _ ≤ (H.neighborFinset v).card := Finset.card_image_le
      _ = H.degree v := SimpleGraph.card_neighborFinset_eq_degree H v
  omega

lemma card_edgeFinset_le_of_hasTreeDecomp_aux (N : ℕ) :
    ∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
      (H : SimpleGraph V) [DecidableRel H.Adj] (w : ℕ)
      (T : SimpleGraph U) (bag : U → Finset V),
      Fintype.card V + Fintype.card U ≤ N →
      HasTreeDecomp H w T bag →
      H.edgeFinset.card ≤ (Fintype.card V).choose 2 - (Fintype.card V - w).choose 2 := by
  induction N with
  | zero =>
    intro V U _ _ _ _ H _ w T bag hN htd
    have hne : Nonempty U := htd.1.connected.nonempty
    have hpos : 0 < Fintype.card U := Fintype.card_pos
    omega
  | succ N ih =>
    intro V U _ _ _ _ H _ w T bag hN htd
    classical
    rcases htd with ⟨hT, hbag_card, hedge_cov, hconn⟩
    by_cases hV : Fintype.card V ≤ w + 1
    · have h0 : (Fintype.card V - w).choose 2 = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, Nat.sub_zero, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      exact Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
    · have hV2 : w + 2 ≤ Fintype.card V := by omega
      have hU2 : 2 ≤ Fintype.card U := by
        have hpos : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr hT.connected.nonempty
        by_contra hlt
        have hU1 : Fintype.card U = 1 := by omega
        obtain ⟨i0⟩ := hT.connected.nonempty
        have hall : ∀ u : U, u = i0 := fun u => by
          have := Fintype.card_le_one_iff.mp (le_of_eq hU1)
          exact this u i0
        have hsub : (Finset.univ : Finset V) ⊆ bag i0 := fun v _ => by
          obtain ⟨⟨i, hi⟩⟩ := (hconn v).nonempty
          rwa [hall i] at hi
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        have := hbag_card i0
        omega
      obtain ⟨l, r, hlr, huniq⟩ := exists_leaf_of_isTree hT hU2
      have hrl_ne : r ≠ l := (T.ne_of_adj hlr).symm
      by_cases hsub_bag : bag l ⊆ bag r
      · -- Case 1: bag l ⊆ bag r, delete leaf l from T
        let U' := {i : U // i ≠ l}
        let T' : SimpleGraph U' := T.induce {i : U | i ≠ l}
        let bag' : U' → Finset V := fun i => bag i.1
        have hcardU' : Fintype.card U' = Fintype.card U - 1 := by
          simp [U', Fintype.card_subtype_compl]
        have hT'_conn : T'.Connected := by
          refine { preconnected := fun a b => ?_, nonempty := ⟨⟨r, hrl_ne⟩⟩ }
          obtain ⟨p⟩ := hT.connected a.1 b.1
          have hnotmem := not_mem_support_of_unique_adj huniq p.toPath.1 p.toPath.2 a.2 b.2
          exact walk_lift_induce (P := {i : U | i ≠ l}) p.toPath.1
            (fun x hx => show x ≠ l from fun hxl => hnotmem (hxl ▸ hx)) a.2 b.2
        have hT'_acyc : T'.IsAcyclic := by
          intro u c hc
          let f : T' ↪g T := SimpleGraph.Embedding.induce _
          have hcyc : (c.map f.toHom).IsCycle :=
            SimpleGraph.Walk.IsCycle.map f.injective hc
          exact hT.isAcyclic (c.map f.toHom) hcyc
        have htd' : HasTreeDecomp H w T' bag' := by
          refine ⟨⟨hT'_conn, hT'_acyc⟩, fun i => hbag_card i.1, ?_, ?_⟩
          · intro u v huv
            obtain ⟨i, hui, hvi⟩ := hedge_cov u v huv
            by_cases hil : i = l
            · subst hil
              exact ⟨⟨r, hrl_ne⟩, hsub_bag hui, hsub_bag hvi⟩
            · exact ⟨⟨i, hil⟩, hui, hvi⟩
          · intro v
            have hne_v : Nonempty {i : U' // v ∈ bag' i} := by
              obtain ⟨⟨i, hi⟩⟩ := (hconn v).nonempty
              by_cases hil : i = l
              · subst hil; exact ⟨⟨⟨r, hrl_ne⟩, hsub_bag hi⟩⟩
              · exact ⟨⟨⟨i, hil⟩, hi⟩⟩
            refine { preconnected := fun a b => ?_, nonempty := hne_v }
            obtain ⟨q⟩ := (hconn v) ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩
            let f : T.induce {i | v ∈ bag i} ↪g T := SimpleGraph.Embedding.induce _
            let qT := q.toPath.1.map f.toHom
            have hqT_path : qT.IsPath := q.toPath.2.map f.injective
            have hnotl : l ∉ qT.support :=
              not_mem_support_of_unique_adj huniq qT hqT_path a.1.2 b.1.2
            -- Lift q.toPath.1 directly by structural induction on q.toPath.1
            have hlift : ∀ {x y : {i : U // v ∈ bag i}} (p : (T.induce {i | v ∈ bag i}).Walk x y),
                (∀ z ∈ p.support, z.1 ≠ l) →
                ∀ (hx : x.1 ≠ l) (hy : y.1 ≠ l),
                  (T'.induce {i : U' | v ∈ bag' i}).Reachable ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩ := by
              intro x y p
              induction p with
              | @nil u =>
                intro _ hx hy
                have : (⟨⟨u.1, hx⟩, u.2⟩ : {i : U' // v ∈ bag' i}) = ⟨⟨u.1, hy⟩, u.2⟩ :=
                  Subtype.ext (Subtype.ext rfl)
                rw [this]
              | @cons x y z hxy p' ihp =>
                intro hall hx hz
                have hy : y.1 ≠ l := hall y (by simp [SimpleGraph.Walk.support_cons])
                have htail : ∀ w ∈ p'.support, w.1 ≠ l := fun w hw =>
                  hall w (by simp [SimpleGraph.Walk.support_cons, hw])
                have hadj : (T'.induce {i : U' | v ∈ bag' i}).Adj
                    ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩ := hxy
                exact hadj.reachable.trans (ihp htail hy hz)
            refine hlift q.toPath.1 (fun z hz hzl => ?_) a.1.2 b.1.2
            apply hnotl
            have : f z ∈ qT.support := by
              dsimp only [qT]
              rw [SimpleGraph.Walk.support_map]
              exact List.mem_map.mpr ⟨z, hz, rfl⟩
            simpa [f, hzl] using this
        exact ih H w T' bag' (by omega) htd'
      · -- Case 2: ∃ v ∈ bag l \ bag r, delete v from H
        rw [Finset.not_subset] at hsub_bag
        obtain ⟨v, hvl, hvr⟩ := hsub_bag
        have hv_only : ∀ i : U, v ∈ bag i → i = l := by
          intro i hvi
          by_contra hil
          obtain ⟨q⟩ := (hconn v) ⟨l, hvl⟩ ⟨i, hvi⟩
          cases q with
          | nil => exact hil rfl
          | @cons _ j _ hlj _ =>
            have hTadj : T.Adj l j.1 := hlj
            have hjr : j.1 = r := huniq j.1 hTadj
            exact hvr (hjr ▸ j.2)
        have hdeg_le : H.degree v ≤ w := by
          have hsub : H.neighborFinset v ⊆ (bag l).erase v := by
            intro u hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            rw [Finset.mem_erase]
            refine ⟨(H.ne_of_adj hu).symm, ?_⟩
            obtain ⟨i, hvi, hui⟩ := hedge_cov v u hu
            rw [hv_only i hvi] at hui
            exact hui
          have hle := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hvl] at hle
          have := hbag_card l
          omega
        let V' := {x : V // x ≠ v}
        let H' : SimpleGraph V' := H.induce {x : V | x ≠ v}
        let bag' : U → Finset V' := fun i => Finset.univ.filter (fun x : V' => x.1 ∈ bag i)
        have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
          simp [V', Fintype.card_subtype_compl]
        have htd' : HasTreeDecomp H' w T bag' := by
          refine ⟨hT, ?_, ?_, ?_⟩
          · intro i
            have hcard_le : (bag' i).card ≤ (bag i).card := by
              have hsub : (bag' i).image Subtype.val ⊆ bag i := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
                exact (Finset.mem_filter.mp hy).2
              calc (bag' i).card = ((bag' i).image Subtype.val).card :=
                    (Finset.card_image_of_injective _ Subtype.val_injective).symm
                _ ≤ (bag i).card := Finset.card_le_card hsub
            exact le_trans hcard_le (hbag_card i)
          · intro a b hab
            obtain ⟨i, hai, hbi⟩ := hedge_cov a.1 b.1 hab
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩⟩
          · intro x
            have hset : {i : U | x ∈ bag' i} = {i : U | x.1 ∈ bag i} := by
              ext i; simp [bag']
            rw [hset]
            exact hconn x.1
        have hIH := ih H' w T bag' (by omega) htd'
        rw [hcardV'] at hIH
        dsimp only [H'] at hIH
        have hstep := card_edgeFinset_le_induce_add_degree H v
        have harith := choose_two_sub_step (Fintype.card V) w hV2
        omega

lemma card_edgeFinset_le_of_hasTreewidthAtMost {n w : ℕ} {H : SimpleGraph (Fin n)}
    (hH : HasTreewidthAtMost H w) :
    letI := Classical.decRel H.Adj
    H.edgeFinset.card ≤ n.choose 2 - (n - w).choose 2 := by
  classical
  rcases hH with ⟨m, T, hT, bag, hcard, hcov, hconn⟩
  have h := card_edgeFinset_le_of_hasTreeDecomp_aux (n + m) H w T bag
    (by simp) ⟨hT, hcard, hcov, hconn⟩
  simpa using h

lemma le_worstCaseRetention_of_canRetain_top (n w : ℕ) (p : ℝ)
    (h : CanRetain (⊤ : SimpleGraph (Fin n)) w p) :
    p ≤ worstCaseRetention n w := by
  classical
  rcases h with ⟨⟨_, hp1⟩, μ, hμ_nn, hμ_sum, hμ_supp, hμ_ret⟩
  by_cases hn2 : n < 2
  · unfold worstCaseRetention
    have h0 : n.choose 2 = 0 := Nat.choose_eq_zero_of_lt hn2
    rw [h0]; simp; exact hp1
  · have hn2' : 2 ≤ n := by omega
    have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn2')
    have htop_card : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    have hsum_le : ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, p ≤
        ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset,
          ∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0 :=
      Finset.sum_le_sum fun e he => hμ_ret e (SimpleGraph.mem_edgeFinset.mp he)
    rw [Finset.sum_const, htop_card, nsmul_eq_mul] at hsum_le
    rw [Finset.sum_comm] at hsum_le
    have hinner : ∀ H : SimpleGraph (Fin n),
        (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, if e ∈ H.edgeSet then μ H else 0) =
        (H.edgeFinset.card : ℝ) * μ H := by
      intro H
      have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset :=
        SimpleGraph.edgeFinset_mono le_top
      rw [← Finset.sum_filter]
      have hfilt : (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => e ∈ H.edgeSet) =
          H.edgeFinset := by
        ext e
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨fun h => h.2, fun h => ⟨SimpleGraph.mem_edgeFinset.mp (hsub (SimpleGraph.mem_edgeFinset.mpr h)), h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hinner] at hsum_le
    have hbound : ∑ H : SimpleGraph (Fin n), (H.edgeFinset.card : ℝ) * μ H ≤
        ((n.choose 2 - (n - w).choose 2 : ℕ) : ℝ) * ∑ H : SimpleGraph (Fin n), μ H := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun H _ => ?_
      by_cases hH0 : μ H = 0
      · simp [hH0]
      · have htw := (hμ_supp H hH0).2
        have hcard_le := card_edgeFinset_le_of_hasTreewidthAtMost htw
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (hμ_nn H)
    rw [hμ_sum, mul_one] at hbound
    have hcombined : (n.choose 2 : ℝ) * p ≤ ((n.choose 2 - (n - w).choose 2 : ℕ) : ℝ) :=
      le_trans hsum_le hbound
    have hle_choose : (n - w).choose 2 ≤ n.choose 2 :=
      Nat.choose_le_choose 2 (Nat.sub_le n w)
    rw [Nat.cast_sub hle_choose] at hcombined
    unfold worstCaseRetention
    have hdiv : p ≤ ((n.choose 2 : ℝ) - ((n - w).choose 2 : ℝ)) / (n.choose 2 : ℝ) :=
      (le_div_iff₀' hchoose_pos).mpr hcombined
    rw [sub_div, div_self (ne_of_gt hchoose_pos)] at hdiv
    exact hdiv

/-! ### 3. Finite minimax criterion via Hahn–Banach separation -/

lemma canRetain_iff_minimax {n w : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    CanRetain G w p ↔
      ∀ weights, IsEdgeDistribution G weights →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧
          p ≤ edgeMass H weights := by
  classical
  constructor
  · -- Forward direction: averaging over μ
    rintro ⟨_, μ, hμ_nn, hμ_sum, hμ_supp, hμ_ret⟩ weights ⟨hw_nn, hw_zero, hw_sum⟩
    have havg : p ≤ ∑ H : SimpleGraph (Fin n), μ H * edgeMass H weights := by
      have h1 : p = ∑ e : Sym2 (Fin n), weights e * p := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      have h2 : ∑ e : Sym2 (Fin n), weights e * p ≤
          ∑ e : Sym2 (Fin n), weights e *
            ∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0 := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases he : e ∈ G.edgeSet
        · exact mul_le_mul_of_nonneg_left (hμ_ret e he) (hw_nn e)
        · simp [hw_zero e he]
      have h3 : (∑ e : Sym2 (Fin n), weights e *
            ∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0) =
          ∑ H : SimpleGraph (Fin n), μ H * edgeMass H weights := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun H _ => ?_
        unfold edgeMass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      linarith
    by_contra hall
    push Not at hall
    have hlt : ∑ H : SimpleGraph (Fin n), μ H * edgeMass H weights <
        ∑ H : SimpleGraph (Fin n), μ H * p := by
      have hne_supp : ∃ H : SimpleGraph (Fin n), 0 < μ H := by
        by_contra h0
        push Not at h0
        have : ∑ H : SimpleGraph (Fin n), μ H = 0 :=
          Finset.sum_eq_zero fun H _ => le_antisymm (h0 H) (hμ_nn H)
        linarith
      obtain ⟨H0, hH0⟩ := hne_supp
      refine Finset.sum_lt_sum ?_ ⟨H0, Finset.mem_univ H0, ?_⟩
      · intro H _
        by_cases h0 : μ H = 0
        · simp [h0]
        · have hsub := hμ_supp H h0
          exact mul_le_mul_of_nonneg_left (le_of_lt (hall H hsub.1 hsub.2)) (hμ_nn H)
      · have hsub := hμ_supp H0 (ne_of_gt hH0)
        exact mul_lt_mul_of_pos_left (hall H0 hsub.1 hsub.2) hH0
    rw [← Finset.sum_mul, hμ_sum, one_mul] at hlt
    linarith
  · -- Backward direction: Hahn–Banach separation on Sym2 (Fin n) → ℝ
    intro hminimax
    let E := Sym2 (Fin n) → ℝ
    let ind : SimpleGraph (Fin n) → E := fun H e => if e ∈ H.edgeSet then (1 : ℝ) else 0
    have hind_inj : Function.Injective ind := by
      intro H1 H2 h
      apply SimpleGraph.edgeSet_inj.mp
      ext e
      have he := congrFun h e
      dsimp only [ind] at he
      by_cases h1 : e ∈ H1.edgeSet <;> by_cases h2 : e ∈ H2.edgeSet <;> simp [h1, h2] at he ⊢
    let Vvalid : Finset (SimpleGraph (Fin n)) :=
      Finset.univ.filter (fun H => H ≤ G ∧ HasTreewidthAtMost H w)
    have hbot_mem : (⊥ : SimpleGraph (Fin n)) ∈ Vvalid :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, hasTreewidthAtMost_bot n w⟩
    let Sfin : Finset E := Vvalid.image ind
    let K : Set E := convexHull ℝ (Sfin : Set E)
    let Q : Set E := {x : E | ∀ e ∈ G.edgeSet, p ≤ x e}
    by_cases hnonempty : (K ∩ Q).Nonempty
    · obtain ⟨x, hxK, hxQ⟩ := hnonempty
      dsimp only [K] at hxK
      rw [Finset.convexHull_eq] at hxK
      rcases hxK with ⟨wt, hwt_nn, hwt_sum, hwt_cm⟩
      let μ : SimpleGraph (Fin n) → ℝ := fun H => if H ∈ Vvalid then wt (ind H) else 0
      refine ⟨hp, μ, ?_, ?_, ?_, ?_⟩
      · intro H
        dsimp only [μ]
        split_ifs with hH
        · exact hwt_nn (ind H) (Finset.mem_image_of_mem ind hH)
        · exact le_rfl
      · dsimp only [μ]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have himg := Finset.sum_image (f := wt) (g := ind) (s := Vvalid)
          (fun a _ b _ hab => hind_inj hab)
        rw [← himg]
        exact hwt_sum
      · intro H hH
        dsimp only [μ] at hH
        by_cases hmem : H ∈ Vvalid
        · exact (Finset.mem_filter.mp hmem).2
        · exact absurd (if_neg hmem) hH
      · intro e he
        have hx_eq : x e = ∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0 := by
          rw [← hwt_cm, Sfin.centerMass_eq_of_sum_1 id hwt_sum]
          change (∑ y ∈ Sfin, wt y • y) e = _
          rw [Finset.sum_apply, Finset.sum_image (fun a _ b _ hab => hind_inj hab)]
          change ∑ H ∈ Vvalid, wt (ind H) * ind H e = _
          symm
          calc (∑ H : SimpleGraph (Fin n), if e ∈ H.edgeSet then μ H else 0)
              = ∑ H ∈ Vvalid, if e ∈ H.edgeSet then wt (ind H) else 0 := by
                rw [← Finset.sum_subset (Finset.subset_univ Vvalid)]
                · refine Finset.sum_congr rfl fun H hH => ?_
                  simp [μ, hH]
                · intro H _ hH
                  simp [μ, hH]
            _ = ∑ H ∈ Vvalid, wt (ind H) * ind H e := by
                refine Finset.sum_congr rfl fun H _ => ?_
                dsimp only [ind]
                split_ifs <;> ring
        rw [← hx_eq]
        exact hxQ e he
    · -- Disjoint K Q: apply geometric Hahn–Banach
      exfalso
      have hdisj : Disjoint K Q := Set.disjoint_iff_inter_eq_empty.mpr
        (Set.not_nonempty_iff_eq_empty.mp hnonempty)
      have hK_conv : Convex ℝ K := convex_convexHull ℝ _
      have hK_comp : IsCompact K := Sfin.finite_toSet.isCompact_convexHull ℝ
      have hQ_conv : Convex ℝ Q := by
        intro x hx y hy a b ha hb hab e he
        have hxe := hx e he
        have hye := hy e he
        change p ≤ a * x e + b * y e
        have h1 := mul_le_mul_of_nonneg_left hxe ha
        have h2 := mul_le_mul_of_nonneg_left hye hb
        have h3 : a * p + b * p = p := by linear_combination p * hab
        linarith
      have hQ_closed : IsClosed Q := by
        have hQ_eq : Q = ⋂ e ∈ G.edgeSet, {x : E | p ≤ x e} := by
          ext x; simp only [Q, Set.mem_ofPred_eq, Set.mem_iInter]
        rw [hQ_eq]
        exact isClosed_biInter fun e _ => isClosed_le continuous_const (continuous_apply e)
      obtain ⟨f, u, v, hfK, huv, hfQ⟩ :=
        geometric_hahn_banach_compact_closed hK_conv hK_comp hQ_conv hQ_closed hdisj
      let c : Sym2 (Fin n) → ℝ := fun e => f (Pi.single e 1)
      have hf_eq : ∀ y : E, f y = ∑ e : Sym2 (Fin n), y e * c e := by
        intro y
        have hy : y = ∑ e : Sym2 (Fin n), y e • Pi.single e (1 : ℝ) := by
          ext e
          simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hy]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_smul, smul_eq_mul]
      let yp : E := fun _ => p
      have hyp_mem : yp ∈ Q := fun _ _ => le_rfl
      have hc_nn : ∀ e ∈ G.edgeSet, 0 ≤ c e := by
        intro e he
        by_contra hlt
        push Not at hlt
        let t : ℝ := (f yp - v) / (-c e) + 1
        have ht_pos : 0 < t := by
          have : 0 < f yp - v := sub_pos.mpr (hfQ yp hyp_mem)
          have : 0 < -c e := neg_pos.mpr hlt
          dsimp only [t]; positivity
        let yt : E := yp + t • Pi.single e 1
        have hyt_mem : yt ∈ Q := by
          intro e' he'
          change p ≤ yp e' + t * (Pi.single e (1 : ℝ) : E) e'
          dsimp only [yp]
          by_cases hEq : e' = e
          · subst hEq; simp; linarith
          · simp [Pi.single_eq_of_ne hEq]
        have hval : f yt = f yp + t * c e := by
          dsimp only [yt, c]; rw [map_add, map_smul, smul_eq_mul]
        have hneg : f yp + t * c e < v := by
          dsimp only [t]
          have hce0 : c e ≠ 0 := ne_of_lt hlt
          have hcalc : ((f yp - v) / (-c e) + 1) * c e = -(f yp - v) + c e := by
            field_simp [hce0]
          linarith
        linarith [hfQ yt hyt_mem]
      have hc_zero : ∀ e ∉ G.edgeSet, c e = 0 := by
        intro e he
        by_contra hne
        let t : ℝ := (v - f yp - 1) / c e
        let yt : E := yp + t • Pi.single e 1
        have hyt_mem : yt ∈ Q := by
          intro e' he'
          change p ≤ yp e' + t * (Pi.single e (1 : ℝ) : E) e'
          have hne' : e' ≠ e := fun h => he (h ▸ he')
          simp [yp, Pi.single_eq_of_ne hne']
        have hval : f yt = f yp + t * c e := by
          dsimp only [yt, c]; rw [map_add, map_smul, smul_eq_mul]
        have hcalc : t * c e = v - f yp - 1 := div_mul_cancel₀ _ hne
        linarith [hfQ yt hyt_mem]
      have hc_all_nn : ∀ e : Sym2 (Fin n), 0 ≤ c e := fun e => by
        by_cases he : e ∈ G.edgeSet
        · exact hc_nn e he
        · rw [hc_zero e he]
      let Sc : ℝ := ∑ e : Sym2 (Fin n), c e
      have hSc_pos : 0 < Sc := by
        have hnn : 0 ≤ Sc := Finset.sum_nonneg fun e _ => hc_all_nn e
        refine lt_of_le_of_ne hnn (Ne.symm ?_)
        intro hSc0
        have hall0 : ∀ e : Sym2 (Fin n), c e = 0 := fun e =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => hc_all_nn e')).mp hSc0 e
            (Finset.mem_univ e)
        have hf0 : ∀ y : E, f y = 0 := fun y => by
          rw [hf_eq]
          exact Finset.sum_eq_zero fun e _ => by simp [hall0 e]
        have hbotK : ind ⊥ ∈ K :=
          subset_convexHull ℝ (Sfin : Set E) (Finset.mem_coe.mpr (Finset.mem_image_of_mem ind hbot_mem))
        have h1 : f (ind ⊥) < u := hfK _ hbotK
        have h2 : v < f yp := hfQ yp hyp_mem
        rw [hf0] at h1 h2
        linarith
      let weights : Sym2 (Fin n) → ℝ := fun e => c e / Sc
      have hdist : IsEdgeDistribution G weights := by
        refine ⟨fun e => div_nonneg (hc_all_nn e) (le_of_lt hSc_pos),
          fun e he => by simp [weights, hc_zero e he], ?_⟩
        dsimp only [weights]
        rw [← Finset.sum_div, div_self (ne_of_gt hSc_pos)]
      obtain ⟨H, hHG, hHtw, hHmass⟩ := hminimax weights hdist
      have hH_mem : H ∈ Vvalid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHG, hHtw⟩
      have hHK : ind H ∈ K :=
        subset_convexHull ℝ (Sfin : Set E) (Finset.mem_coe.mpr (Finset.mem_image_of_mem ind hH_mem))
      have hlt_f : f (ind H) < f yp := lt_trans (lt_trans (hfK _ hHK) huv) (hfQ yp hyp_mem)
      have hfH : f (ind H) = Sc * edgeMass H weights := by
        rw [hf_eq]
        unfold edgeMass
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [ind, weights]
        split_ifs
        · field_simp [ne_of_gt hSc_pos]
        · ring
      have hfyp : f yp = Sc * p := by
        rw [hf_eq]
        dsimp only [yp, Sc]
        rw [← Finset.mul_sum, mul_comm]
      rw [hfH, hfyp] at hlt_f
      have hlt_mass : edgeMass H weights < p := lt_of_mul_lt_mul_left hlt_f (le_of_lt hSc_pos)
      linarith

theorem main_proof :
    (∀ n w : ℕ,
      (∀ G : SimpleGraph (Fin n), CanRetain G w (worstCaseRetention n w)) ∧
      ∀ p : ℝ, CanRetain (⊤ : SimpleGraph (Fin n)) w p → p ≤ worstCaseRetention n w) ∧
    ∀ (n w : ℕ) (G : SimpleGraph (Fin n)) (p : ℝ), p ∈ Set.Icc (0 : ℝ) 1 →
      (CanRetain G w p ↔
        ∀ weights, IsEdgeDistribution G weights →
          ∃ H : SimpleGraph (Fin n), H ≤ G ∧ HasTreewidthAtMost H w ∧
            p ≤ edgeMass H weights) :=
  ⟨fun n w => ⟨canRetain_worstCaseRetention n w, le_worstCaseRetention_of_canRetain_top n w⟩,
   fun _ _ G p hp => canRetain_iff_minimax G p hp⟩

end OMA.P_mo_91503

theorem OMA.solution : type_of% @OMA.S_mo_91503.main :=
  OMA.P_mo_91503.main_proof
