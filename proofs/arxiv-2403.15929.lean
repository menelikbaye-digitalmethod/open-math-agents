import OMAStatements.S_arxiv_2403_15929
import Mathlib

-- Disproof of arxiv-2403.15929 (Pierson: the Kromatic symmetric function distinguishes all graphs).
-- Credit: @SulkBash
--
-- Counterexample (pair 1 of arXiv 2508.17682): the 8-vertex graphs G1 and G2 below, which differ by
-- replacing the edge 05 with 07, are not isomorphic (G2 has a degree-4 vertex with three degree-4
-- neighbours, G1 has none) but have the same Kromatic symmetric function.
--
-- Proof of equality: a proper set colouring of weight alpha is the same as a family of stable sets
-- (one per colour of the support of alpha, of size alpha i) covering all vertices (`famEquiv`). By
-- inclusion-exclusion over the uncovered vertices (`card_cover`, `card_avoid`), the coefficient is
-- the sum over T of (-1)^|T| times the product over the colours of the number of independent
-- alpha(i)-sets of V \ T (`ksfCoeff_eq`). This depends only on the multiset of pairs
-- (|T|, independent-set counts of V \ T), which agree for G1 and G2 (`profile_eq`, kernel check).
namespace OMA.Disproof_arxiv_2403_15929

open OMA.S_arxiv_2403_15929

section general

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `S` is an independent (stable) set of `G`. -/
def Indep (S : Finset V) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b

instance (S : Finset V) : Decidable (Indep G S) := by unfold Indep; infer_instance

/-- The number of independent `k`-subsets of `U`. -/
def indepCount (U : Finset V) (k : ℕ) : ℕ :=
  (U.powerset.filter fun S => Indep G S ∧ S.card = k).card

variable (α : ℕ →₀ ℕ)

/-- A family of stable sets indexed by the colours in the support of `α`, with the right sizes. -/
def Good (C : α.support → Finset V) : Prop := ∀ i, Indep G (C i) ∧ (C i).card = α i

instance (C : α.support → Finset V) : Decidable (Good G α C) := by unfold Good; infer_instance

/-- The colour classes of a set colouring. -/
def toFam (κ : V → Finset ℕ) : α.support → Finset V := fun i => Finset.univ.filter fun v => i.1 ∈ κ v

/-- The set colouring with given colour classes. -/
def ofFam (C : α.support → Finset V) : V → Finset ℕ := fun v =>
  (Finset.univ.filter fun i : α.support => v ∈ C i).map (Function.Embedding.subtype _)

theorem mem_ofFam (C : α.support → Finset V) (v : V) (j : ℕ) :
    j ∈ ofFam α C v ↔ ∃ h : j ∈ α.support, v ∈ C ⟨j, h⟩ := by
  simp only [ofFam, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
  · rintro ⟨h, hv⟩; exact ⟨⟨j, h⟩, hv, rfl⟩

theorem mem_support_of_mem {κ : V → Finset ℕ} (hκ : IsProperSetColouringOfWeight G α κ) {v : V}
    {j : ℕ} (hj : j ∈ κ v) : j ∈ α.support := by
  rw [Finsupp.mem_support_iff, ← hκ.2.2 j]
  exact Finset.card_ne_zero.2 ⟨v, by simp [hj]⟩

/-- Proper set colourings of weight `α` correspond to covering good families. -/
def famEquiv : {κ : V → Finset ℕ // IsProperSetColouringOfWeight G α κ} ≃
    {C : α.support → Finset V // Good G α C ∧ ∀ v, ∃ i, v ∈ C i} where
  toFun κ := ⟨toFam α κ.1, fun i => ⟨fun a ha b hb hab => by
      simp only [toFam, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Finset.disjoint_left.1 (κ.2.2.1 a b hab) ha hb, by
      simp only [toFam]; exact κ.2.2.2 i.1⟩, fun v => by
      obtain ⟨j, hj⟩ := κ.2.1 v
      exact ⟨⟨j, mem_support_of_mem G α κ.2 hj⟩, by simp [toFam, hj]⟩⟩
  invFun C := ⟨ofFam α C.1, fun v => by
      obtain ⟨i, hi⟩ := C.2.2 v
      exact ⟨i.1, (mem_ofFam α C.1 v i.1).2 ⟨i.2, hi⟩⟩, fun u v huv => by
      rw [Finset.disjoint_left]
      intro j hju hjv
      obtain ⟨h1, hu⟩ := (mem_ofFam α C.1 u j).1 hju
      obtain ⟨h2, hv⟩ := (mem_ofFam α C.1 v j).1 hjv
      exact (C.2.1 ⟨j, h1⟩).1 u hu v hv huv, fun j => by
      by_cases hj : j ∈ α.support
      · rw [← (C.2.1 ⟨j, hj⟩).2]
        congr 1; ext v; simp [mem_ofFam, hj]
      · rw [Finsupp.notMem_support_iff.1 hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv
        exact hj ((mem_ofFam α C.1 v j).1 hv).1⟩
  left_inv κ := by
    apply Subtype.ext
    funext v; ext j
    simp only [mem_ofFam, toFam, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_support_of_mem G α κ.2 h, h⟩⟩
  right_inv C := by
    apply Subtype.ext
    funext i; ext v
    simp only [toFam, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofFam]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

/-- Inclusion–exclusion over the uncovered vertices. -/
theorem card_cover :
    ((Finset.univ.filter fun C : α.support → Finset V => Good G α C ∧ ∀ v, ∃ i, v ∈ C i).card : ℤ) =
      ∑ T : Finset V, (-1) ^ T.card *
        ((Finset.univ.filter fun C : α.support → Finset V =>
          Good G α C ∧ ∀ v ∈ T, ∀ i, v ∉ C i).card : ℤ) := by
  let unc : (α.support → Finset V) → Finset V := fun C => Finset.univ.filter fun v => ∀ i, v ∉ C i
  have hcov : ∀ C : α.support → Finset V, (∀ v, ∃ i, v ∈ C i) ↔ unc C = ∅ := by
    intro C
    simp only [unc, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, not_forall,
      not_not]
  have hT : ∀ (T : Finset V) (C : α.support → Finset V), (∀ v ∈ T, ∀ i, v ∉ C i) ↔ T ⊆ unc C := by
    intro T C
    simp only [unc, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hg : Good G α C
  · simp only [hg, true_and, hcov, hT]
    have : ∑ T : Finset V, (-1 : ℤ) ^ T.card * (if T ⊆ unc C then 1 else 0) =
        ∑ T ∈ (unc C).powerset, (-1 : ℤ) ^ T.card := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => T ⊆ unc C)]
      have h2 : ∑ T ∈ Finset.univ.filter (fun T => ¬ T ⊆ unc C),
          (-1 : ℤ) ^ T.card * (if T ⊆ unc C then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun T hT' => by simp [(Finset.mem_filter.1 hT').2]
      rw [h2, add_zero]
      apply Finset.sum_congr
      · ext T; simp
      · intro T hT'; simp [Finset.mem_powerset.1 hT']
    rw [this, Finset.sum_powerset_neg_one_pow_card]
  · simp [hg]

/-- Families avoiding `T` are products of independent-set choices inside `univ \ T`. -/
theorem card_avoid (T : Finset V) :
    (Finset.univ.filter fun C : α.support → Finset V => Good G α C ∧ ∀ v ∈ T, ∀ i, v ∉ C i).card =
      ∏ j ∈ α.support, indepCount G (Finset.univ \ T) (α j) := by
  have : (Finset.univ.filter fun C : α.support → Finset V => Good G α C ∧ ∀ v ∈ T, ∀ i, v ∉ C i) =
      Fintype.piFinset fun i : α.support =>
        (Finset.univ \ T).powerset.filter fun S => Indep G S ∧ S.card = α i := by
    refine Finset.ext fun C => ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_powerset, Good]
    constructor
    · rintro ⟨hg, hT⟩ i
      refine ⟨fun v hv => ?_, hg i⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact fun hvT => hT v hvT i hv
    · intro h
      refine ⟨fun i => (h i).2, fun v hvT i hv => ?_⟩
      have := (h i).1 hv
      simp [hvT] at this
  rw [this, Fintype.card_piFinset, ← Finset.prod_attach α.support]
  rfl

/-- The coefficients of the Kromatic symmetric function by inclusion–exclusion. -/
theorem ksfCoeff_eq :
    (ksfCoeff G α : ℤ) = ∑ T : Finset V, (-1) ^ T.card *
      ∏ j ∈ α.support, (indepCount G (Finset.univ \ T) (α j) : ℤ) := by
  rw [ksfCoeff, Nat.card_congr (famEquiv G α), Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_cover]
  apply Finset.sum_congr rfl
  intro T _
  rw [card_avoid, Nat.cast_prod]

end general

end OMA.Disproof_arxiv_2403_15929

namespace OMA.Disproof_arxiv_2403_15929

open OMA.S_arxiv_2403_15929

/-- First graph of pair 1 of Crew–Pierson–Spirkl–et al. (vertices `1..8` relabelled `0..7`). -/
def E1 : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 5), (1, 4), (1, 5), (2, 3), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6),
    (5, 7), (6, 7)]
/-- Second graph: the edge `05` replaced by `07`. -/
def E2 : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 7), (1, 4), (1, 5), (2, 3), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6),
    (5, 7), (6, 7)]

def G1 : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun a b => (a, b) ∈ E1
def G2 : SimpleGraph (Fin 8) := SimpleGraph.fromRel fun a b => (a, b) ∈ E2

instance : DecidableRel G1.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E1 ∨ (b, a) ∈ E1)))
instance : DecidableRel G2.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E2 ∨ (b, a) ∈ E2)))

/-- The multiset of pairs `(|T|, independent-set counts of G[V \ T])`. -/
def profile (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] : Multiset (ℕ × List ℕ) :=
  (Finset.univ : Finset (Finset (Fin 8))).val.map fun T =>
    (T.card, (List.range 9).map (indepCount G (Finset.univ \ T)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile_eq : profile G1 = profile G2 := by
  decide +kernel

theorem indepCount_big (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (U : Finset (Fin 8)) (k : ℕ)
    (hk : 9 ≤ k) : indepCount G U k = 0 := by
  rw [indepCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ hS
  have := Finset.card_le_univ S
  simp only [Fintype.card_fin] at this
  omega

theorem getD_profile (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (U : Finset (Fin 8)) (k : ℕ) :
    ((List.range 9).map (indepCount G U)).getD k 0 = indepCount G U k := by
  by_cases hk : k < 9
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega), indepCount_big G U k (by omega)]

theorem sum_profile (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (α : ℕ →₀ ℕ) :
    (∑ T : Finset (Fin 8), (-1 : ℤ) ^ T.card *
      ∏ j ∈ α.support, (indepCount G (Finset.univ \ T) (α j) : ℤ)) =
      ((profile G).map fun p : ℕ × List ℕ =>
        (-1 : ℤ) ^ p.1 * ∏ j ∈ α.support, ((p.2.getD (α j) 0 : ℕ) : ℤ)).sum := by
  rw [profile, Multiset.map_map]
  simp only [Function.comp_def, getD_profile]
  rfl

theorem ksf_eq : ksfCoeff G1 = ksfCoeff G2 := by
  funext α
  have h1 := ksfCoeff_eq G1 α
  have h2 := ksfCoeff_eq G2 α
  rw [sum_profile] at h1 h2
  rw [profile_eq] at h1
  exact_mod_cast h1.trans h2.symm

/-- A vertex of degree 4 with exactly three neighbours of degree 4. -/
def P (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (v : Fin 8) : Prop :=
  G.degree v = 4 ∧ ((G.neighborFinset v).filter fun u => G.degree u = 4).card = 3

instance (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj] (v : Fin 8) : Decidable (P G v) := by
  unfold P; infer_instance

theorem noP1 : ∀ v, ¬ P G1 v := by decide
theorem P2 : P G2 3 := by decide

theorem noniso : ¬ Nonempty (G1 ≃g G2) := by
  rintro ⟨e⟩
  apply noP1 (e.symm 3)
  have hdeg : ∀ x, G1.degree x = G2.degree (e x) := fun x => (e.degree_eq x).symm
  obtain ⟨h1, h2⟩ := P2
  refine ⟨by rw [hdeg, e.apply_symm_apply, h1], ?_⟩
  rw [← h2]
  have : (G2.neighborFinset 3).filter (fun u => G2.degree u = 4) =
      ((G1.neighborFinset (e.symm 3)).filter fun u => G1.degree u = 4).map e.toEquiv.toEmbedding := by
    ext u'
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hadj, hd⟩
      refine ⟨e.symm u', ⟨?_, ?_⟩, e.apply_symm_apply u'⟩
      · rw [← e.map_adj_iff]; simpa using hadj
      · rw [hdeg, e.apply_symm_apply, hd]
    · rintro ⟨u, ⟨hadj, hd⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change G2.Adj 3 (e u)
        rw [← e.apply_symm_apply 3, e.map_adj_iff]; exact hadj
      · change G2.degree (e u) = 4
        rw [← hdeg, hd]
  rw [this, Finset.card_map]

end OMA.Disproof_arxiv_2403_15929

open OMA.Disproof_arxiv_2403_15929 OMA.S_arxiv_2403_15929 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_15929.main) := by
  intro h
  exact noniso (h (Fin 8) (Fin 8) G1 G2 ksf_eq)

