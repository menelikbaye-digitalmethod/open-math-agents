import OMAStatements.S_mo_427492
import Mathlib

namespace OMA.P427492
open OMA.S_mo_427492

lemma shortest_spec {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    Attains w x (shortest w x) := by
  classical
  unfold shortest
  convert Nat.find_spec (exists_cost w x)

lemma shortest_le {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) (n : ℕ)
    (h : Attains w x n) : shortest w x ≤ n := by
  classical
  unfold shortest
  convert Nat.find_min' (exists_cost w x) h

lemma shortest_le_w {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) : shortest w x ≤ w x :=
  shortest_le w x _ ⟨[x], by simp, by simp [Cost]⟩

lemma cost_append {d : ℕ} (w : Lattice d → ℕ) (u v : List (Lattice d)) :
    Cost w (u ++ v) = Cost w u + Cost w v := by
  simp [Cost]

lemma neg_list {d : ℕ} (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) (v : List (Lattice d)) :
    (v.map (fun y => -y)).sum = - v.sum ∧ Cost w (v.map (fun y => -y)) = Cost w v := by
  induction v with
  | nil => simp [Cost]
  | cons a v ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Cost, List.map_cons, List.sum_cons] at h1 h2 ⊢
    refine ⟨by rw [h1]; abel, ?_⟩
    rw [hw]
    simp only [List.map_map] at h2
    simp only [List.map_map, Function.comp_def]
    rw [show (List.map (fun x => w (-x)) v) = List.map (fun x => w x) v from
      List.map_congr_left (fun x _ => hw x)]

lemma shortest_isLength {d : ℕ} (w : Lattice d → ℕ) (hw : ∀ x, w (-x) = w x) :
    IsLength (shortest w) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.le_zero.mp (shortest_le w 0 0 ⟨[], by simp, by simp [Cost]⟩)
  · have key : ∀ x, shortest w (-x) ≤ shortest w x := by
      intro x
      obtain ⟨v, hv, hc⟩ := shortest_spec w x
      obtain ⟨h1, h2⟩ := neg_list w hw v
      exact shortest_le w _ _ ⟨_, by rw [h1, hv], by rw [h2, hc]⟩
    intro x
    exact le_antisymm (key x) (by simpa using key (-x))
  · intro x y
    obtain ⟨u, hu, hcu⟩ := shortest_spec w x
    obtain ⟨v, hv, hcv⟩ := shortest_spec w y
    exact shortest_le w _ _ ⟨u ++ v, by simp [hu, hv], by rw [cost_append, hcu, hcv]⟩

lemma length_le_cost {d : ℕ} (ℓ : Lattice d → ℕ) (h : IsLength ℓ) (v : List (Lattice d)) :
    ℓ v.sum ≤ Cost ℓ v := by
  induction v with
  | nil => simp [Cost, h.1]
  | cons a v ih =>
    simp only [Cost, List.map_cons, List.sum_cons] at ih ⊢
    exact (h.2.2 a v.sum).trans (by omega)

lemma bound_list {d : ℕ} (w : Lattice d → ℕ) (M : ℤ) (i : Fin d) (v : List (Lattice d))
    (h : ∀ y ∈ v, |y i| ≤ M * w y) : |v.sum i| ≤ M * Cost w v := by
  induction v with
  | nil => simp [Cost]
  | cons a v ih =>
    simp only [Cost, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    have ha := h a (by simp)
    have hv := ih (fun y hy => h y (by simp [hy]))
    calc |a i + v.sum i| ≤ |a i| + |v.sum i| := abs_add_le _ _
      _ ≤ M * w a + M * ((List.map w v).sum : ℤ) := add_le_add ha hv
      _ = _ := by push_cast; ring

lemma finite_bound {d : ℕ} (F : Set (Lattice d)) (hF : F.Finite) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ y ∈ F, ∀ i, |y i| ≤ M := by
  classical
  refine ⟨∑ y ∈ hF.toFinset, ∑ i, |y i|, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  · intro y hy i
    calc |y i| ≤ ∑ j, |y j| :=
          Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun y => ∑ j, |y j|)
          (fun y _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)) (hF.mem_toFinset.mpr hy)

lemma proper_of {d : ℕ} (w : Lattice d → ℕ) (hpos : ∀ x ≠ 0, 0 < w x)
    (hfin : ∀ n, {x | w x ≤ n}.Finite) : Proper (shortest w) := by
  intro n
  obtain ⟨M, hM0, hM⟩ := finite_bound _ (hfin n)
  apply (Set.finite_Icc (fun _ : Fin d => -(M * n)) (fun _ => M * n)).subset
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  obtain ⟨v, hv, hc⟩ := shortest_spec w x
  rw [hx] at hc
  have hb : ∀ i, |x i| ≤ M * n := by
    intro i
    rw [← hv, ← hc]
    apply bound_list
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simp; positivity
    · have h1 : 1 ≤ w y := hpos y hy0
      have hle : w y ≤ n := by
        rw [← hc]
        unfold Cost
        exact List.le_sum_of_mem (List.mem_map_of_mem hy)
      have := hM y hle i
      calc |y i| ≤ M := this
        _ = M * 1 := by ring
        _ ≤ M * w y := by
          apply mul_le_mul_of_nonneg_left _ hM0
          exact_mod_cast h1
  constructor
  · intro i; exact neg_le_of_abs_le (hb i)
  · intro i; exact le_of_abs_le (hb i)

lemma of_proper {d : ℕ} (w : Lattice d → ℕ) (hp : Proper (shortest w)) :
    (∀ x ≠ 0, 0 < w x) ∧ ∀ n, {x | w x ≤ n}.Finite := by
  constructor
  · intro x hx
    by_contra h0
    push_neg at h0
    have hw0 : w x = 0 := by omega
    have hz : ∀ k : ℕ, shortest w (k • x) = 0 := by
      intro k
      apply Nat.le_zero.mp
      apply shortest_le w _ 0
      refine ⟨List.replicate k x, by simp, ?_⟩
      simp [Cost, hw0]
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => k • x) _ hz (hp 0)
    intro a b hab
    simp only at hab
    have h2 : (a : ℤ) • x = (b : ℤ) • x := by simpa [natCast_zsmul] using hab
    exact_mod_cast smul_left_injective ℤ hx h2
  · intro n
    have : {x | w x ≤ n} ⊆ ⋃ m ∈ Finset.range (n + 1), {x | shortest w x = m} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨_, Nat.lt_succ_of_le ((shortest_le_w w x).trans hx), rfl⟩
    exact (Set.Finite.biUnion (Finset.finite_toSet _) (fun m _ => hp m)).subset this

end OMA.P427492

theorem OMA.solution : type_of% @OMA.S_mo_427492.main := by
  intro d
  refine ⟨?_, ?_⟩
  · intro ℓ
    constructor
    · intro h
      refine ⟨ℓ, h.2.1, ?_⟩
      funext x
      apply le_antisymm
      · obtain ⟨v, hv, hc⟩ := OMA.P427492.shortest_spec ℓ x
        rw [← hc, ← hv]
        exact OMA.P427492.length_le_cost ℓ h v
      · exact OMA.P427492.shortest_le_w ℓ x
    · rintro ⟨w, hw, rfl⟩
      exact OMA.P427492.shortest_isLength w hw
  · intro w hw
    exact ⟨OMA.P427492.of_proper w, fun h => OMA.P427492.proper_of w h.1 h.2⟩

