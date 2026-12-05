import OMAReductions.R_wpc_dynamic_optimality_R1
import Mathlib

-- Credit: @Oceanswave

/-!
Proves `wpc-dynamic-optimality.R1.H1`: establishes the BST inorder-preservation invariant of
`splayUp`, proves `search` succeeds on every key of a strictly sorted BST (yielding totality of
`splayCost` on every valid BST), proves the universal lower bound `requests.length ≤ offlineCost`,
discharges `n = 0`, `n = 1`, and `requests = []`, and consolidates `D := C`.
-/

open OMA.S_wpc_dynamic_optimality hiding Tree

private abbrev STree := OMA.S_wpc_dynamic_optimality.Tree

private def framesInorder {α : Type} : List α → List (Frame α) → List α
  | mid, [] => mid
  | mid, .fromLeft p r :: rest => framesInorder (mid ++ p :: r.inorder) rest
  | mid, .fromRight l p :: rest => framesInorder (l.inorder ++ p :: mid) rest

private lemma splayUp_inorder {α : Type} (key : α) :
    ∀ (anc : List (Frame α)) (l r : STree α),
      (splayUp key l r anc).inorder = framesInorder (l.inorder ++ key :: r.inorder) anc := by
  intro anc
  induction hlen : anc.length using Nat.strong_induction_on generalizing anc with
  | h k ih =>
    intro l r
    match anc with
    | [] => rfl
    | [.fromLeft p s] =>
      simp only [splayUp, OMA.S_wpc_dynamic_optimality.Tree.inorder, framesInorder, List.append_assoc, List.cons_append]
    | [.fromRight s p] =>
      simp only [splayUp, OMA.S_wpc_dynamic_optimality.Tree.inorder, framesInorder, List.append_assoc, List.cons_append]
    | .fromLeft p s :: .fromLeft g u :: rest =>
      simp only [splayUp, framesInorder]
      rw [ih rest.length (by simp [← hlen]) rest rfl]
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append]
    | .fromRight s p :: .fromRight u g :: rest =>
      simp only [splayUp, framesInorder]
      rw [ih rest.length (by simp [← hlen]) rest rfl]
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append]
    | .fromLeft p s :: .fromRight u g :: rest =>
      simp only [splayUp, framesInorder]
      rw [ih rest.length (by simp [← hlen]) rest rfl]
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append]
    | .fromRight s p :: .fromLeft g u :: rest =>
      simp only [splayUp, framesInorder]
      rw [ih rest.length (by simp [← hlen]) rest rfl]
      simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc, List.cons_append]

private lemma search_of_sorted_mem {n : ℕ} (target : Fin n) (t : STree (Fin n)) :
    t.inorder.Pairwise (· < ·) → target ∈ t.inorder →
    ∀ anc : List (Frame (Fin n)),
      ∃ hit : SearchHit (Fin n),
        search target t anc = some hit ∧
        framesInorder (hit.left.inorder ++ hit.key :: hit.right.inorder) hit.ancestors =
          framesInorder t.inorder anc := by
  induction t with
  | empty =>
    intro _ hmem
    simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hmem
  | node l k r ihl ihr =>
    intro hsort hmem anc
    simp only [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hsort hmem
    rw [List.pairwise_append] at hsort
    rcases hsort with ⟨hl_sort, hkr_sort, hl_lt_kr⟩
    rw [List.pairwise_cons] at hkr_sort
    rcases hkr_sort with ⟨hk_lt_r, hr_sort⟩
    rcases lt_trichotomy target k with hlt | heq | hgt
    · have hcmp : compare target k = .lt := compare_lt_iff_lt.mpr hlt
      have hmem_l : target ∈ l.inorder := by
        rcases List.mem_append.mp hmem with hl | hkr
        · exact hl
        · rcases List.mem_cons.mp hkr with rfl | hr
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (lt_trans hlt (hk_lt_r target hr)) (lt_irrefl _)
      obtain ⟨hit, hsearch, hfr⟩ := ihl hl_sort hmem_l (.fromLeft k r :: anc)
      refine ⟨hit, ?_, ?_⟩
      · simp only [search, hcmp]
        exact hsearch
      · simpa only [framesInorder, OMA.S_wpc_dynamic_optimality.Tree.inorder] using hfr
    · have hcmp : compare target k = .eq := compare_eq_iff_eq.mpr heq
      refine ⟨⟨l, k, r, anc⟩, ?_, rfl⟩
      simp only [search, hcmp]
    · have hcmp : compare target k = .gt := compare_gt_iff_gt.mpr hgt
      have hmem_r : target ∈ r.inorder := by
        rcases List.mem_append.mp hmem with hl | hkr
        · have htk : target < k := hl_lt_kr target hl k (List.mem_cons_self)
          exact absurd (lt_trans hgt htk) (lt_irrefl _)
        · rcases List.mem_cons.mp hkr with rfl | hr
          · exact absurd hgt (lt_irrefl _)
          · exact hr
      obtain ⟨hit, hsearch, hfr⟩ := ihr hr_sort hmem_r (.fromRight l k :: anc)
      refine ⟨hit, ?_, ?_⟩
      · simp only [search, hcmp]
        exact hsearch
      · simpa only [framesInorder, OMA.S_wpc_dynamic_optimality.Tree.inorder] using hfr

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange, Fin.lt_def]
  exact hij

private lemma exists_splayCost_of_isBST {n : ℕ} (requests : List (Fin n)) :
    ∀ initial : STree (Fin n), IsBST initial → ∃ cost : ℕ, splayCost requests initial = some cost := by
  induction requests with
  | nil =>
    intro initial _
    exact ⟨0, rfl⟩
  | cons target rest ih =>
    intro initial hbst
    have hsort : initial.inorder.Pairwise (· < ·) := by
      rw [hbst]
      exact pairwise_lt_finRange n
    have hmem : target ∈ initial.inorder := by
      rw [hbst]
      exact List.mem_finRange target
    obtain ⟨hit, hsearch, hfr⟩ := search_of_sorted_mem target initial hsort hmem []
    have hnext_bst : IsBST (splayUp hit.key hit.left hit.right hit.ancestors) := by
      unfold IsBST
      rw [splayUp_inorder, hfr]
      exact hbst
    obtain ⟨rem, hrem⟩ := ih (splayUp hit.key hit.left hit.right hit.ancestors) hnext_bst
    refine ⟨1 + 2 * hit.ancestors.length + rem, ?_⟩
    simp [splayCost, hsearch, hrem]

private lemma offlineRun_length_le {α : Type} [Ord α] {t : STree α} {reqs : List α} {c : ℕ}
    (h : OfflineRun t reqs c) : reqs.length ≤ c := by
  induction h with
  | done _ => simp
  | rotate _ _ ih => omega
  | access _ _ ih => simp; omega

private lemma tree_eq_empty_of_inorder_nil {α : Type} {t : STree α} (h : t.inorder = []) :
    t = .empty := by
  cases t with
  | empty => rfl
  | node l k r =>
    have hlen := congrArg List.length h
    simp [OMA.S_wpc_dynamic_optimality.Tree.inorder] at hlen

private lemma isBST_fin_one {t : STree (Fin 1)} (h : IsBST t) :
    t = .node .empty 0 .empty := by
  cases t with
  | empty =>
    simp [IsBST, OMA.S_wpc_dynamic_optimality.Tree.inorder, List.finRange] at h
  | node l k r =>
    have hlen : l.inorder.length + 1 + r.inorder.length = 1 := by
      have h1 := congrArg List.length h
      simp [OMA.S_wpc_dynamic_optimality.Tree.inorder, List.length_finRange] at h1
      omega
    have hl : l = .empty := tree_eq_empty_of_inorder_nil (List.eq_nil_of_length_eq_zero (by omega))
    have hr : r = .empty := tree_eq_empty_of_inorder_nil (List.eq_nil_of_length_eq_zero (by omega))
    have hk : k = 0 := Subsingleton.elim k 0
    subst hl
    subst hr
    subst hk
    rfl

private lemma splayCost_fin_one (requests : List (Fin 1)) :
    splayCost requests (.node .empty 0 .empty) = some requests.length := by
  induction requests with
  | nil => rfl
  | cons a rest ih =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have hcmp : compare (0 : Fin 1) 0 = .eq := compare_eq_iff_eq.mpr rfl
    simp [splayCost, search, splayUp, ih]
    omega

theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R1.H1 := by
  rintro ⟨C, hC, hbound⟩
  refine ⟨C, C, hC, fun n initial requests hbst => ?_⟩
  cases requests with
  | nil =>
    exact ⟨0, rfl, fun _ _ _ _ => by omega⟩
  | cons a rest =>
    by_cases hn0 : n = 0
    · subst hn0
      exact Fin.elim0 a
    · by_cases hn1 : n = 1
      · subst hn1
        have hinit : initial = .node .empty 0 .empty := isBST_fin_one hbst
        refine ⟨(a :: rest).length, by rw [hinit]; exact splayCost_fin_one (a :: rest),
          fun offlineInitial offlineCost _ hoff => ?_⟩
        have hlen := offlineRun_length_le hoff
        have h1 : (a :: rest).length ≤ C * offlineCost :=
          hlen.trans (Nat.le_mul_of_pos_left offlineCost hC)
        omega
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨cost, hcost⟩ := exists_splayCost_of_isBST (a :: rest) initial hbst
        refine ⟨cost, hcost, fun offlineInitial offlineCost hoffBst hoff => ?_⟩
        have hle := hbound n hn2 initial (a :: rest) hbst (List.cons_ne_nil a rest) cost hcost
          offlineInitial offlineCost hoffBst hoff
        simpa [Nat.mul_add] using hle
