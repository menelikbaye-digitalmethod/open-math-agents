import OMAStatements.S_arxiv_2407_05827
import Mathlib

namespace OMA.R_arxiv_2407_05827_R1
open OMA.S_arxiv_2407_05827

/-- Small-order coloring estimates for oriented graphs. The first two clauses use the
directed Brooks bound and the classification through twelve vertices. The third uses the
minimum order nineteen for five colors and removal of transitive five-sets. -/
def H1 : Prop := ∀ (n b : ℕ) (D : Fin n → Fin n → Prop) (U : Finset (Fin n)),
    (∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x)) →
    ((b = 2 ∧ geometricDegree D ≤ 2) ∨
     (b = 3 ∧ geometricDegree D ≤ 4 ∧ U.card ≤ 12) ∨
     (4 ≤ b ∧ U.card + 1 < 5*b)) →
    (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j)

open Classical in
/-- A total-degree coloring estimate for semicomplete digraphs with bipartite digons. -/
def H2 : Prop := ∀ (n b : ℕ) (D : Fin n → Fin n → Prop) (U : Finset (Fin n)), 3 ≤ b →
    (∀ v, ¬ D v v) →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → D x y ∨ D y x) →
    (∃ part : Fin n → Bool, ∀ x ∈ U, ∀ y ∈ U, D x y → D y x → part x ≠ part y) →
    (∃ x ∈ U, ∃ y ∈ U, D x y ∧ D y x) →
    (∀ v ∈ U, (b : ℝ) * (((U.filter (D v)).card : ℝ) + ((U.filter fun w => D w v).card : ℝ))
      ≤ (b : ℝ)^2 + (2*(b : ℝ)-3)^2) → (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j)

open Classical in
/-- The remaining digraphs contain a digon outside the semicomplete bipartite-digon
case, or contain a set in which each vertex has at least four nonneighbors. -/
def H3 : Prop := ∀ (n : ℕ) (D : Fin n → Fin n → Prop), (∀ v, ¬ D v v) →
    (((∃ v w, D v w ∧ D w v) ∧ ¬ ((∀ x y, x ≠ y → D x y ∨ D y x) ∧
        (∃ part : Fin n → Bool, ∀ x y, D x y → D y x → part x ≠ part y))) ∨
      ∃ U : Finset (Fin n), U.Nonempty ∧ ∀ v ∈ U,
        4 ≤ (U.filter fun w => w ≠ v ∧ ¬ D v w ∧ ¬ D w v).card) →
    ∃ k : ℕ, (k : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) ∧
      ∃ c : Fin n → Fin k, IsDicoloring D c

theorem rankedColors {n b : ℕ} {D : Fin n → Fin n → Prop}
    (h : (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, D i j → c i = c j → r i < r j)) : ∃ c : Fin n → Fin b, IsDicoloring D c := by
  classical
  obtain ⟨c,r,hr⟩ := h
  refine ⟨c, ?_⟩
  intro l hl cycle edges
  by_contra! same
  let z : Fin l := ⟨0, hl⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => r (cycle i))
    ⟨z, Finset.mem_univ z⟩
  let j : Fin l := ⟨(i.val + 1) % l, Nat.mod_lt _ hl⟩
  exact (not_lt_of_ge (hi j (Finset.mem_univ j)))
    (hr _ (Finset.mem_univ _) _ (Finset.mem_univ _) (edges i) (same i j))

theorem reverseRank {n b : ℕ} {D : Fin n → Fin n → Prop} {U : Finset (Fin n)}
    (h : (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j)) : (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D j i → c i = c j → r i < r j) := by
  obtain ⟨c,r,hr⟩ := h
  exact ⟨c,fun v => -r v, fun v hv w hw e same =>
    neg_lt_neg (hr w hw v hv e same.symm)⟩

open Classical in
theorem outgoingBound {n b : ℕ} {D : Fin n → Fin n → Prop} {U : Finset (Fin n)}
    (loopless : ∀ v, ¬ D v v) (v : Fin n) (bad : ¬ (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j))
    (smaller : (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U.erase v, ∀ j ∈ U.erase v, D i j → c i = c j → r i < r j)) : b ≤ (U.filter (D v)).card := by
  classical
  obtain ⟨c,r,hr⟩ := smaller
  by_contra! few
  let L := (U.filter (D v)).image c
  have hL : L.card < (Finset.univ : Finset (Fin b)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_image_le few
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hL
  obtain ⟨t,_,ht⟩ := Finset.univ.exists_max_image r ⟨v, Finset.mem_univ v⟩
  apply bad
  refine ⟨Function.update c v a, Function.update r v (r t + 1), ?_⟩
  intro x hx y hy e same
  by_cases xv : x = v
  · subst x
    have yv : y ≠ v := fun h => loopless v (h ▸ e)
    simp only [Function.update_self, Function.update_of_ne yv] at same
    exact False.elim (ha (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy,e⟩,same.symm⟩))
  · by_cases yv : y = v
    · subst y
      simp only [Function.update_self, Function.update_of_ne xv]
      have := ht x (Finset.mem_univ x)
      omega
    · simp only [Function.update_of_ne xv, Function.update_of_ne yv] at same ⊢
      exact hr x (Finset.mem_erase.mpr ⟨xv,hx⟩) y (Finset.mem_erase.mpr ⟨yv,hy⟩) e same

open Classical in
theorem criticalCore {n b : ℕ} {D : Fin n → Fin n → Prop} (hb : 0 < b)
    (loopless : ∀ v, ¬ D v v) (bad : ¬ (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, D i j → c i = c j → r i < r j)) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ ¬ (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j) ∧
      ∀ v ∈ U, b ≤ (U.filter (D v)).card ∧ b ≤ (U.filter fun w => D w v).card := by
  classical
  let B := (Finset.univ : Finset (Finset (Fin n))).filter (fun U => ¬ (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U, ∀ j ∈ U, D i j → c i = c j → r i < r j))
  obtain ⟨U,hU,minimal⟩ := B.exists_min_image Finset.card
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
  have noRank := (Finset.mem_filter.mp hU).2
  have ne : U.Nonempty := by
    by_contra! h
    apply noRank
    subst U
    exact ⟨fun _ => ⟨0,hb⟩, fun _ => 0, by simp⟩
  refine ⟨U,ne,noRank,?_⟩
  intro v hv
  have smaller : (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ U.erase v, ∀ j ∈ U.erase v, D i j → c i = c j → r i < r j) := by
    by_contra hs
    have hmem : U.erase v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
    exact (not_lt_of_ge (minimal _ hmem)) (Finset.card_erase_lt_of_mem hv)
  exact ⟨outgoingBound loopless v noRank smaller,
    outgoingBound (D := fun x y => D y x) loopless v (fun h => noRank (reverseRank h))
      (reverseRank smaller)⟩



open Classical in
theorem geometricBounds {n : ℕ} (D : Fin n → Fin n → Prop) :
    0 ≤ geometricDegree D ∧ ∀ v : Fin n, ∀ U : Finset (Fin n),
      Real.sqrt (((U.filter (D v)).card : ℝ) * ((U.filter fun w => D w v).card : ℝ))
        ≤ geometricDegree D := by
  classical
  let f (v : Fin n) := Real.sqrt
    (((Finset.univ.filter (D v)).card : ℝ) *
      ((Finset.univ.filter fun w => D w v).card : ℝ))
  have eqn : geometricDegree D = sSup (insert 0 (Set.range f)) := by
    unfold geometricDegree
    congr 2
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, f]
    exact exists_congr (fun _ => eq_comm)
  rw [eqn]
  have bounded := ((Set.finite_range f).insert 0).bddAbove
  refine ⟨le_csSup bounded (Set.mem_insert _ _), ?_⟩
  intro v U
  apply le_trans _ (le_csSup bounded (Set.mem_insert_of_mem 0 (Set.mem_range_self v)))
  apply Real.sqrt_le_sqrt
  apply mul_le_mul _ _ (by positivity) (by positivity)
  all_goals exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))

theorem bicliquePositive {n : ℕ} (D : Fin n → Fin n → Prop) (v : Fin n) :
    1 ≤ bicliqueNumber D := by
  classical
  apply le_csSup (a := 1) (s := {k : ℕ | ∃ C : Finset (Fin n), C.card = k ∧
    ∀ u ∈ C, ∀ w ∈ C, u ≠ w → D u w})
  · refine ⟨n,?_⟩
    rintro k ⟨C,rfl,_⟩
    simpa using C.card_le_univ
  · exact ⟨{v}, by simp, by simp⟩

theorem digonClique {n : ℕ} (D : Fin n → Fin n → Prop)
    (u v : Fin n) (hne : u ≠ v) (uv : D u v) (vu : D v u) : 2 ≤ bicliqueNumber D := by
  classical
  apply le_csSup (s := {k : ℕ | ∃ C : Finset (Fin n), C.card = k ∧
    ∀ i ∈ C, ∀ j ∈ C, i ≠ j → D i j})
  · refine ⟨n,?_⟩
    rintro k ⟨C,rfl,_⟩
    simpa using C.card_le_univ
  · refine ⟨{u,v},by simp [hne],?_⟩
    intro i hi j hj hij
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | contradiction | assumption

open Classical in
theorem neighborhoodCount {n : ℕ} (D : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (v : Fin n) : U.card ≤ 1 + (U.filter (D v)).card +
      (U.filter fun w => D w v).card + (U.filter fun w => w ≠ v ∧ ¬ D v w ∧ ¬ D w v).card := by
  classical
  let A := U.filter (D v)
  let B := U.filter fun w => D w v
  let C := U.filter fun w => w ≠ v ∧ ¬ D v w ∧ ¬ D w v
  have sub : U ⊆ insert v ((A ∪ B) ∪ C) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_union, A,B,C,Finset.mem_filter, hw,true_and]
    tauto
  have h := Finset.card_le_card sub
  have hi := Finset.card_insert_le v ((A ∪ B) ∪ C)
  have hj := Finset.card_union_le (A ∪ B) C
  have hk := Finset.card_union_le A B
  change U.card ≤ 1 + A.card + B.card + C.card
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2407_05827.main := by
  classical
  intro orderFacts mixedFacts remainder n D loopless
  let t : ℝ := (geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2
  let b : ℕ := ⌈t⌉₊
  have hpos := (geometricBounds D).1
  have ht : 0 < t := by dsimp [t]; positivity
  have hb : 0 < b := Nat.ceil_pos.mpr ht
  have realBudget : t ≤ (b : ℝ) := Nat.le_ceil t
  by_cases ranked : (∃ (c : Fin n → Fin b) (r : Fin n → ℤ),
      ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, D i j → c i = c j → r i < r j)
  · exact ⟨b,(Int.natCast_ceil_eq_ceil ht.le).le,rankedColors ranked⟩
  obtain ⟨U,hU,nr,degs⟩ := criticalCore hb loopless ranked
  obtain ⟨z,hz⟩ := hU
  by_cases digon : ∃ x ∈ U, ∃ y ∈ U, D x y ∧ D y x
  · obtain ⟨i,hi,j,hj,ij,ji⟩ := digon
    by_cases dense : (∀ x y, x ≠ y → D x y ∨ D y x) ∧
        (∃ part : Fin n → Bool, ∀ x y, D x y → D y x → part x ≠ part y)
    · obtain ⟨semi,part,proper⟩ := dense
      have ijne : i ≠ j := fun he => loopless j (he ▸ ij)
      have two : (2 : ℝ) ≤ bicliqueNumber D := by exact_mod_cast digonClique D i j ijne ij ji
      have geo : geometricDegree D ≤ 2*(b:ℝ)-3 := by dsimp [t] at realBudget; linarith
      have lower : (b:ℝ) ≤ geometricDegree D := by
        have a : (b:ℝ) ≤ (U.filter (D z)).card := by exact_mod_cast (degs z hz).1
        have d : (b:ℝ) ≤ (U.filter fun w => D w z).card := by exact_mod_cast (degs z hz).2
        have h := Real.sqrt_le_sqrt (mul_le_mul a d (by positivity) (by positivity))
        rw [Real.sqrt_mul_self (by positivity : (0:ℝ) ≤ b)] at h
        exact h.trans ((geometricBounds D).2 z U)
      have three : 3 ≤ b := by exact_mod_cast (show (3:ℝ) ≤ b by linarith)
      exfalso
      apply nr (mixedFacts n b D U three loopless (fun x _ y _ => semi x y)
        ⟨part,fun x _ y _ => proper x y⟩ ⟨i,hi,j,hj,ij,ji⟩ ?_)
      intro v hv
      let x : ℝ := (U.filter (D v)).card
      let y : ℝ := (U.filter fun w => D w v).card
      have a : (b:ℝ) ≤ x := by dsimp [x]; exact_mod_cast (degs v hv).1
      have d : (b:ℝ) ≤ y := by dsimp [y]; exact_mod_cast (degs v hv).2
      have rt : Real.sqrt (x*y) ≤ 2*(b:ℝ)-3 := ((geometricBounds D).2 v U).trans geo
      have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) rt 2
      rw [Real.sq_sqrt (mul_nonneg (le_trans (by positivity) a) (le_trans (by positivity) d))] at sq
      change (b:ℝ)*(x+y) ≤ (b:ℝ)^2 + (2*(b:ℝ)-3)^2
      nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr d)]
    · exact remainder n D loopless (Or.inl ⟨⟨i,j,ij,ji⟩,dense⟩)
  have ori : ∀ x ∈ U, ∀ y ∈ U, ¬ (D x y ∧ D y x) :=
    fun x hx y hy h => digon ⟨x,hx,y,hy,h⟩
  have clique : (1 : ℝ) ≤ bicliqueNumber D := by exact_mod_cast bicliquePositive D z
  have geom : geometricDegree D ≤ 2*(b:ℝ)-2 := by dsimp [t] at realBudget; linarith
  apply remainder n D loopless (Or.inr ⟨U,⟨z,hz⟩,?_⟩)
  intro v hv
  by_contra! few
  let x := (U.filter (D v)).card
  let y := (U.filter fun w => D w v).card
  have bx : (b:ℝ) ≤ x := by exact_mod_cast (degs v hv).1
  have by' : (b:ℝ) ≤ y := by exact_mod_cast (degs v hv).2
  have hc := neighborhoodCount D U v
  have count : U.card ≤ x+y+4 := by dsimp [x,y]; omega
  have root : Real.sqrt ((x : ℝ)*y) ≤ geometricDegree D := (geometricBounds D).2 v U
  have sq : ((x : ℝ)*y) ≤ (2*(b:ℝ)-2)^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (root.trans geom) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have bound : (b:ℝ)*(x+y) ≤ 5*(b:ℝ)^2-8*b+4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bx) (sub_nonneg.mpr by')]
  have one : b ≠ 1 := by
    intro e
    rw [e] at bx by' bound
    norm_num only [Nat.cast_one, one_mul, one_pow] at bx by' bound
    linarith
  rcases Nat.lt_or_ge b 4 with small | large
  · have cases : b = 2 ∨ b = 3 := by omega
    rcases cases with e | e
    · apply nr (orderFacts n b D U ori (Or.inl ⟨e,?_⟩))
      rw [e] at geom
      norm_num at geom
      exact geom
    · apply nr (orderFacts n b D U ori (Or.inr (Or.inl ⟨e,?_,?_⟩)))
      · rw [e] at geom
        norm_num at geom
        exact geom
      · rw [e] at bound
        norm_num at bound
        have hxy : x+y < 9 := by
          by_contra! hn
          have hr : (9:ℝ) ≤ (x:ℝ)+y := by exact_mod_cast hn
          linarith
        omega
  · apply nr (orderFacts n b D U ori (Or.inr (Or.inr ⟨large,?_⟩)))
    by_contra! notSmall
    have hn : 5*b ≤ x+y+5 := by omega
    have hr : 5*(b:ℝ) ≤ (x:ℝ)+y+5 := by exact_mod_cast hn
    have br : (4:ℝ) ≤ b := by exact_mod_cast large
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ (b:ℝ) by positivity)]

end OMA.R_arxiv_2407_05827_R1
