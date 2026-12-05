import OMAStatements.S_mo_203833
import Mathlib

open scoped Classical

theorem OMA.W283.reindex (n : ℕ) (F : Finset (Sym2 (Fin n)) → ℝ) :
    ∑ G : SimpleGraph (Fin n), F G.edgeFinset =
      ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset, F A := by
  refine Finset.sum_nbij' (fun G => G.edgeFinset) (fun A => SimpleGraph.fromEdgeSet (A : Set _))
    ?_ ?_ ?_ ?_ ?_
  · intro G _
    simp only [Finset.mem_powerset]
    exact SimpleGraph.edgeFinset_subset_edgeFinset.mpr le_top
  · intro A _; exact Finset.mem_univ _
  · intro G _
    simp only [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  · intro A hA
    simp only [Finset.mem_powerset] at hA
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have := hA h
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_top] at this
      exact this
  · intro G _; rfl

theorem OMA.W283.degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    G.degree v = (G.edgeFinset.filter (fun e => v ∈ e)).card := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]

theorem OMA.W283.card_S (n : ℕ) (v : Fin n) :
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => v ∈ e)).card = n - 1 := by
  have h1 := OMA.W283.degree_eq (⊤ : SimpleGraph (Fin n)) v
  have h2 := SimpleGraph.complete_graph_degree (V := Fin n) v
  simp only [Fintype.card_fin] at h2
  rw [← h2]
  convert h1.symm

theorem OMA.W283.count {α : Type} [DecidableEq α] (E A : Finset α) (P : α → Prop)
    [DecidablePred P] (hA : A ⊆ E) :
    (if (A.filter P).card = 1 then (1 : ℝ) else 0) =
      ∑ s ∈ E.filter P, (if (∀ e ∈ A, P e → e = s) ∧ (∀ e ∈ E \ A, e ≠ s) then 1 else 0) := by
  rw [Finset.sum_boole]
  split_ifs with h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have haA : a ∈ A.filter P := by rw [ha]; exact Finset.mem_singleton_self a
    rw [Finset.mem_filter] at haA
    symm
    rw [Nat.cast_eq_one, Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hs⟩, h1, h2⟩
      exact h1 a haA.1 haA.2 |>.symm
    · rintro rfl
      refine ⟨⟨hA haA.1, haA.2⟩, fun e he hPe => ?_, fun e he hne => ?_⟩
      · have : e ∈ A.filter P := Finset.mem_filter.mpr ⟨he, hPe⟩
        rw [ha] at this; exact Finset.mem_singleton.mp this
      · exact he.2 (hne ▸ haA.1)
  · symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s hs ⟨h1, h2⟩
    simp only [Finset.mem_filter] at hs
    apply h
    rw [Finset.card_eq_one]
    refine ⟨s, ?_⟩
    have hsA : s ∈ A := by
      by_contra hn
      exact h2 s (Finset.mem_sdiff.mpr ⟨hs.1, hn⟩) rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hPe⟩; exact h1 e he hPe
    · rintro rfl; exact ⟨hsA, hs.2⟩

theorem OMA.W283.pointwise {α : Type} [DecidableEq α] (E A : Finset α) (P : α → Prop)
    [DecidablePred P] (hA : A ⊆ E) (p q : ℝ) :
    p ^ A.card * q ^ (E.card - A.card) * (if (A.filter P).card = 1 then (1 : ℝ) else 0) =
      ∑ s ∈ E.filter P, (∏ e ∈ A, p * (if (P e → e = s) then 1 else 0)) *
        ∏ e ∈ E \ A, q * (if e ≠ s then 1 else 0) := by
  have hc := OMA.W283.count E A P hA
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_boole, Finset.prod_boole, Finset.card_sdiff_of_subset hA, ite_and]
  split_ifs <;> simp

theorem OMA.W283.prodval {α : Type} [DecidableEq α] (E : Finset α) (P : α → Prop)
    [DecidablePred P] (s : α) (hs : s ∈ E) (hPs : P s) (p q : ℝ) (hpq : p + q = 1) :
    ∏ e ∈ E, (p * (if (P e → e = s) then 1 else 0) + q * (if e ≠ s then 1 else 0)) =
      p * q ^ ((E.filter P).card - 1) := by
  rw [← Finset.mul_prod_erase E _ hs]
  rw [show (p * (if (P s → s = s) then (1 : ℝ) else 0) + q * (if s ≠ s then 1 else 0)) = p by simp]
  congr 1
  rw [Finset.prod_congr rfl (g := fun e => if P e then q else 1)]
  · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_erase,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hs, hPs⟩)]
  · intro e he
    have hne : e ≠ s := Finset.ne_of_mem_erase he
    by_cases hP : P e
    · simp [hP, hne]
    · simp [hP, hne, hpq]

theorem OMA.W283.total {α : Type} [DecidableEq α] (E : Finset α) (P : α → Prop)
    [DecidablePred P] (p q : ℝ) (hpq : p + q = 1) :
    ∑ A ∈ E.powerset, p ^ A.card * q ^ (E.card - A.card) *
        (if (A.filter P).card = 1 then (1 : ℝ) else 0) =
      (E.filter P).card * (p * q ^ ((E.filter P).card - 1)) := by
  rw [Finset.sum_congr rfl fun A hA =>
    OMA.W283.pointwise E A P (Finset.mem_powerset.mp hA) p q, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun s hs => (Finset.prod_add _ _ E).symm]
  rw [Finset.sum_congr rfl fun s hs => OMA.W283.prodval E P s (Finset.mem_filter.mp hs).1
    (Finset.mem_filter.mp hs).2 p q hpq]
  rw [Finset.sum_const, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_203833.main := by
  intro n p hn _ _
  have hpq : p + (1 - p) = 1 := by ring
  have key : ∀ v : Fin n, ∑ G : SimpleGraph (Fin n),
      p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card) *
        (if G.degree v = 1 then (1 : ℝ) else 0) = ((n : ℝ) - 1) * p * (1 - p) ^ (n - 2) := by
    intro v
    have hE : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    simp only [OMA.W283.degree_eq]
    rw [OMA.W283.reindex n (fun A => p ^ A.card * (1 - p) ^ (n.choose 2 - A.card) *
      (if (A.filter (fun e => v ∈ e)).card = 1 then (1 : ℝ) else 0))]
    rw [← hE, OMA.W283.total _ _ p (1 - p) hpq, OMA.W283.card_S,
      Nat.cast_sub (by omega), show n - 1 - 1 = n - 2 by omega]
    push_cast
    ring
  simp only [OMA.S_mo_203833.erProb, OMA.S_mo_203833.leafCount, Finset.card_filter,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun v _ => key v, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
