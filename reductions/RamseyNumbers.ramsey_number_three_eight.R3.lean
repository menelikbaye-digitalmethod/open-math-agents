import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases

/-! # Two 20-vertex extension problems for R(3,8)

Fix an independent seven-set in a hypothetical 28-vertex counterexample.
Among the 21 outside vertices choose one with the fewest neighbours in that
set. Its neighbourhood D has size one or two. On the remaining 20 vertices,
F records their edges, A records their neighbourhoods in the seven-set,
and B records their adjacency to the chosen vertex. An independent J extends
to eight vertices exactly when sufficiently many of the seven vertices remain
available, possibly after including the chosen vertex.

TheWaler's merged PR #1730 supplies the checked 27-vertex witness and the
degree and complement-degree lemmas. The 27-vertex graph is from Brinkmann
and Goedgebeur's enumeration in McKay's graph collection. -/

open SimpleGraph RamseyNumbers Finset

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3

/-- With one neighbour of the distinguished vertex in the seven-set,
the fixed eight vertices induce one edge and six isolated vertices. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    D.card = 1 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 1 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 49 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card+1))

/-- With minimum support two, the fixed eight vertices induce a two-edge
star and five isolated vertices. Each remaining support has at least two points. -/
def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (D : Finset (Fin 7)),
    D.card = 2 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ i ∈ B, Disjoint (A i) D) → (∀ i, 2 ≤ (A i).card) →
    D.card + (∑ i, (A i).card) ≤ 49 →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨ (Disjoint J B ∧ ((J.biUnion A) ∪ D).card < J.card+1))

theorem support_capacity (A : Fin 21 → Finset (Fin 7))
    (cap : ∀ y, (Finset.univ.filter (fun x => y ∈ A x)).card ≤ 7) : ∑ x, (A x).card ≤ 49 := by
  classical
  let r := fun (x : Fin 21) (y : Fin 7) => y ∈ A x
  have top (x : Fin 21) : (Finset.univ.bipartiteAbove r x) = A x := by
    ext y
    simp [r,Finset.bipartiteAbove]
  have edges := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Fin 21))) (t := (Finset.univ : Finset (Fin 7))) r
  simp_rw [top] at edges
  rw [edges]
  calc _ ≤ ∑ _y : Fin 7, 7 := Finset.sum_le_sum (fun y _ => cap y)
       _ = 49 := by decide +kernel

theorem small_support (A : Fin 21 → Finset (Fin 7))
    (cap : ∀ y, (Finset.univ.filter (fun x => y ∈ A x)).card ≤ 7) :
    ∃ x, (A x).card ≤ 2 := by
  by_contra! large
  have high := support_capacity A cap
  have low : 21*3 ≤ ∑ x, (A x).card := by
    calc 21*3 = ∑ _x : Fin 21, 3 := by decide +kernel
         _ ≤ _ := Finset.sum_le_sum (fun x _ => large x)
  omega

/-- A Hall-deficient independent set outside S extends by all vertices of
S missed by its supports. The two embeddings make the count exact. -/
theorem lift_deficient {n m s : ℕ} (G : SimpleGraph (Fin n)) (u : Fin m ↪ Fin n)
    (v : Fin s ↪ Fin n) (disj : ∀ i j, u i ≠ v j)
    (indepS : ∀ i j, i ≠ j → ¬G.Adj (v i) (v j))
    (A : Fin m → Finset (Fin s)) (memA : ∀ i j, j ∈ A i ↔ G.Adj (u i) (v j))
    (I : Finset (Fin m)) (free : (G.comap u)ᶜ.IsClique I)
    (deficient : (I.biUnion A).card < I.card) : ¬ Gᶜ.CliqueFree (s+1) := by
  classical
  let J := (I.biUnion A)ᶜ
  let T := I.map u ∪ J.map v
  have apart : Disjoint (I.map u) (J.map v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hy
    exact disj i j eq.symm
  have card : s+1 ≤ T.card := by
    rw [show T=I.map u ∪ J.map v from rfl,Finset.card_union_of_disjoint apart,
      Finset.card_map,Finset.card_map]
    have total := Finset.card_le_univ (I.biUnion A)
    simp only [Fintype.card_fin] at total
    simp only [J,Finset.card_compl,Fintype.card_fin]
    omega
  have cross (i : Fin m) (hi : i∈I) (j : Fin s) (hj : j∈J) : ¬G.Adj (u i) (v j) := by
    intro edge
    exact Finset.mem_compl.mp hj (Finset.mem_biUnion.mpr ⟨i,hi,(memA i j).mpr edge⟩)
  have independent : Gᶜ.IsClique T := by
    intro a ha b hb ne
    refine ⟨ne,?_⟩
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact (free hi hj (fun eq => ne (congrArg u eq))).2
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
      exact cross i hi j hj
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hb
      exact fun e => cross i hi j hj e.symm
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hb
      exact indepS i j (fun eq => ne (congrArg v eq))
  exact fun cf => cf.mono card T ⟨independent,rfl⟩


-- The degree and complement-degree lemmas are from the project's merged
-- RamseyNumbers.ramsey_number_three_eight.R1 reduction by TheWaler, PR #1730 (a8d1726460768d2cbfe9c579482d54ffd951a149).

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i


theorem triangular_step {m k : ℕ} (h : IsGraphRamsey m 3 k) :
    IsGraphRamsey (m+k+1) 3 (k+1) := by
  classical
  intro G bad
  let v : Fin (m+k+1) := ⟨0,by omega⟩
  have bound := degree_lt G bad.1 bad.2 v
  have other := nonneighbors_lt h G bad.1 bad.2 v
  rw [G.degree_compl,Fintype.card_fin] at other
  omega

/-- The elementary triangular bound suffices here. -/
theorem independent_seven (G : SimpleGraph (Fin 28)) (h : G.CliqueFree 3) :
    ∃ S : Finset (Fin 28), Gᶜ.IsNClique 7 S := by
  classical
  have zero : IsGraphRamsey 0 3 0 := by
    intro H bad
    exact bad.2 ∅ ⟨by simp,by simp⟩
  have seven : IsGraphRamsey 28 3 7 :=
    triangular_step (triangular_step (triangular_step (triangular_step
      (triangular_step (triangular_step (triangular_step zero))))))
  by_contra! missing
  exact seven G ⟨h,missing⟩


/-- Every hypothetical counterexample has a 21-vertex representation by
its neighbourhoods in an independent set of seven. Every independent family
of the remaining vertices satisfies Hall's cardinality inequality. -/
theorem counterexample_data (G : SimpleGraph (Fin 28)) (tri : G.CliqueFree 3)
    (noEight : Gᶜ.CliqueFree 8) :
    ∃ (H : SimpleGraph (Fin 21)) (A : Fin 21 → Finset (Fin 7)),
      H.CliqueFree 3 ∧ (∀ i j, H.Adj i j → Disjoint (A i) (A j)) ∧
      (∀ y, (Finset.univ.filter (fun x => y ∈ A x)).card ≤ 7) ∧
      (∀ I : Finset (Fin 21), Hᶜ.IsClique I → I.card ≤ (I.biUnion A).card) := by
  classical
  obtain ⟨S,hs⟩ := independent_seven G tri
  have count : Sᶜ.card = 21 := by simp [Finset.card_compl,hs.card_eq]
  let u : Fin 21 ↪ Fin 28 := (Sᶜ.orderEmbOfFin count).toEmbedding
  let v : Fin 7 ↪ Fin 28 := (S.orderEmbOfFin hs.card_eq).toEmbedding
  have hu (i : Fin 21) : u i ∉ S := Finset.mem_compl.mp (Sᶜ.orderEmbOfFin_mem count i)
  have hv (j : Fin 7) : v j ∈ S := S.orderEmbOfFin_mem hs.card_eq j
  have sep (i : Fin 21) (j : Fin 7) : u i ≠ v j := fun eq => hu i (eq ▸ hv j)
  let H := G.comap u
  let A := fun i : Fin 21 => Finset.univ.filter (fun y : Fin 7 => G.Adj (u i) (v y))
  have memA (i : Fin 21) (j : Fin 7) : j ∈ A i ↔ G.Adj (u i) (v j) := by simp [A]
  have indepS (i j : Fin 7) (ne : i ≠ j) : ¬G.Adj (v i) (v j) :=
    (hs.isClique (hv i) (hv j) (v.injective.ne ne)).2
  refine ⟨H,A,CliqueFree.comap (SimpleGraph.Embedding.comap u G).isContained tri,?_,?_,?_⟩
  · intro i j e
    apply Finset.disjoint_left.mpr
    intro y hyi hyj
    have indep := G.isIndepSet_neighborSet_of_triangleFree tri (v y)
    exact indep ((memA i y).mp hyi).symm ((memA j y).mp hyj).symm
      (show u i ≠ u j from (show G.Adj (u i) (u j) from e).ne) e
  · intro y
    let T := Finset.univ.filter (fun x : Fin 21 => y ∈ A x)
    have sub : T.map u ⊆ G.neighborFinset (v y) := by
      intro w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset _ _).mpr ((memA i y).mp (Finset.mem_filter.mp hi).2).symm
    have cnt := Finset.card_le_card sub
    rw [Finset.card_map,G.card_neighborFinset_eq_degree] at cnt
    have bound := degree_lt G tri noEight (v y)
    change T.card ≤ 7
    omega
  · intro I free
    by_contra! bad
    exact (lift_deficient G u v sep indepS A memA I free bad) noEight

theorem delete_minimum (one : H1) (two : H2) (H : SimpleGraph (Fin 21)) (A : Fin 21 → Finset (Fin 7))
    (tri : H.CliqueFree 3) (dis : ∀ i j, H.Adj i j → Disjoint (A i) (A j))
    (cap : ∀ y, (Finset.univ.filter (fun x => y ∈ A x)).card ≤ 7)
    (hall : ∀ I : Finset (Fin 21), Hᶜ.IsClique I → I.card ≤ (I.biUnion A).card) : False := by
  classical
  obtain ⟨x,_,minimal⟩ := Finset.univ.exists_min_image (fun i => (A i).card) Finset.univ_nonempty
  have first (i : Fin 21) : (A x).card ≤ (A i).card := minimal i (Finset.mem_univ i)
  have nonzero : 1 ≤ (A x).card := by
    simpa using hall {x} (by simp)
  obtain ⟨z,bound⟩ := small_support A cap
  have atMost := (first z).trans bound
  let u : Fin 20 ↪ Fin 21 := x.succAboveEmb
  let F := H.comap u
  let P := fun i : Fin 20 => A (u i)
  let B := Finset.univ.filter (fun i : Fin 20 => H.Adj x (u i))
  have Ft : F.CliqueFree 3 := CliqueFree.comap (SimpleGraph.Embedding.comap u H).isContained tri
  have Bind : Fᶜ.IsClique B := by
    intro i hi j hj hne
    exact ⟨hne,H.isIndepSet_neighborSet_of_triangleFree tri x (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2 (u.injective.ne hne)⟩
  have Fd (i j : Fin 20) (e : F.Adj i j) : Disjoint (P i) (P j) := dis _ _ e
  have Bd (i : Fin 20) (hi : i∈B) : Disjoint (P i) (A x) := dis _ _ (Finset.mem_filter.mp hi).2.symm
  have total : (A x).card + (∑ i, (P i).card) ≤ 49 := by
    have t := support_capacity A cap
    rw [Fin.sum_univ_succAbove (fun i => (A i).card) x] at t
    exact t
  have result : ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧ ((J.biUnion P).card < J.card ∨
      (Disjoint J B ∧ ((J.biUnion P) ∪ A x).card < J.card+1)) := by
    rcases (show (A x).card = 1 ∨ (A x).card = 2 from by omega) with h | h
    · exact one F P B (A x) h Ft Bind Fd Bd (fun i => h ▸ first (u i)) total
    · exact two F P B (A x) h Ft Bind Fd Bd (fun i => h ▸ first (u i)) total
  obtain ⟨J,Ji,violation⟩ := result
  let T := J.map u
  have Ti : Hᶜ.IsClique T := by
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact ⟨ne,(Ji hi hj (fun e => ne (congrArg u e))).2⟩
  have tc : T.card = J.card := Finset.card_map _
  have un : T.biUnion A = J.biUnion P := by
    ext y
    simp [T,P,Finset.mem_biUnion]
  rcases violation with v | ⟨dj,v⟩
  · have t := hall T Ti
    rw [tc,un] at t
    omega
  · have outside : x ∉ T := by
      intro h
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
      exact x.succAbove_ne i eq
    have inserted : Hᶜ.IsClique (insert x T) := by
      apply SimpleGraph.isClique_insert.mpr
      refine ⟨Ti,?_⟩
      intro y hy _
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨(x.succAbove_ne i).symm,fun e => Finset.disjoint_left.mp dj hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)⟩
    have t := hall (insert x T) (by simpa only [Finset.coe_insert] using inserted)
    rw [Finset.card_insert_of_notMem outside,tc,Finset.biUnion_insert,un,Finset.union_comm] at t
    omega

-- A clique search branches on its least vertex, retaining only larger neighbours.
lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun j rec vs => if vs.length < j+1 then false else vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      have hlen : s.card ≤ vs.length :=
        (Finset.card_le_card (show s ⊆ vs.toFinset from fun x hx => List.mem_toFinset.mpr (hsub x hx))).trans
          (List.toFinset_card_le vs)
      have enough : ¬ vs.length < j+1 := by rw [hs.card_eq] at hlen; omega
      change (if vs.length < j+1 then false else vs.any _) = true
      rw [if_neg enough]
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

-- Data from McKay's combinatorial data collection (CC BY 4.0), r38_27.g6.gz,
-- first graph of the Brinkmann--Goedgebeur enumeration, recoded as binary masks.
-- The size pruning and mask representation follow VinnyMo's proof in PR 1435.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma twentyseven_fails : ¬ IsGraphRamsey 27 3 8 := by
  let rows : Array ℕ := #[0x4486410, 0x31494, 0x48e042, 0x9094a0, 0x208923, 0x464058, 0x4101524, 0x604090a, 0xc100d0, 0x442d800, 0x204084b, 0x1082690, 0x208224a, 0x231805, 0x2210225, 0x205021c, 0x110e102, 0x2902222, 0x12884a0, 0x941805, 0x6b0048, 0x4946010, 0x1100325, 0x12a0108, 0x6c50800, 0x102d480, 0x12002c1]
  let G : SimpleGraph (Fin 27) :=
    { Adj := fun u v => u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true))
  intro h
  exact h G ⟨exclude_search G 3 (by dsimp +zetaDelta only; decide +kernel), exclude_search Gᶜ 8 (by dsimp +zetaDelta only; decide +kernel)⟩

theorem main : H1 → H2 → type_of% @RamseyNumbers.ramsey_number_three_eight := by
  intro singletonCase pairCase
  have upper : IsGraphRamsey 28 3 8 := by
    intro G bad
    obtain ⟨H,A,triangleFree,disjointSupports,capacity,hall⟩ :=
      counterexample_data G bad.1 bad.2
    exact delete_minimum singletonCase pairCase H A triangleFree disjointSupports capacity hall
  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨upper, ?_⟩
  intro n hn
  by_contra! smaller
  have mono : Monotone (fun m => IsGraphRamsey m 3 8) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 8
  exact twentyseven_fails (mono (show n ≤ 27 by omega) hn)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3
