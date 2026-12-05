import OMAStatements.S_arxiv_2310_09184
import Mathlib

open OMA.S_arxiv_2310_09184

namespace LeafW

lemma wpos (p : ℝ) (hp : 0 < p) (hp1 : p < 1) : ∀ T : Tree, ∀ x ∈ weights p T, 0 < x := by
  intro T
  induction T with
  | leaf => intro x hx; simp [weights] at hx; rw [hx]; norm_num
  | fork l r ihl ihr =>
    intro x hx
    simp only [weights, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mul_pos hp (ihl y hy)
    · exact mul_pos (by linarith) (ihr y hy)

lemma sum_map_mul (c : ℝ) (l : List ℝ) : (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

lemma wsum (p : ℝ) : ∀ T : Tree, (weights p T).sum = 1 := by
  intro T
  induction T with
  | leaf => simp [weights]
  | fork l r ihl ihr => simp only [weights, List.sum_append, sum_map_mul, ihl, ihr]; ring

lemma wlen (p : ℝ) : ∀ T : Tree, 0 < (weights p T).length := by
  intro T
  cases T with
  | leaf => simp [weights]
  | fork l r =>
    simp only [weights, List.length_append, List.length_map]
    have := wlen p l
    omega

lemma sum_pos_of_ne_nil : ∀ (A : List ℝ), A ≠ [] → (∀ x ∈ A, 0 < x) → 0 < A.sum := by
  intro A hA h
  cases A with
  | nil => exact absurd rfl hA
  | cons a t =>
    simp only [List.sum_cons]
    have ha := h a (by simp)
    have ht : 0 ≤ t.sum := List.sum_nonneg (fun x hx => le_of_lt (h x (by simp [hx])))
    linarith

lemma split : ∀ (A A' B B' : List ℝ), (∀ x ∈ A, 0 < x) → (∀ x ∈ A', 0 < x) →
    A ++ B = A' ++ B' → A.sum = A'.sum → A = A' := by
  intro A
  induction A with
  | nil =>
    intro A' B B' _ h2 _ hs
    by_contra hne
    have := sum_pos_of_ne_nil A' (Ne.symm hne) h2
    rw [← hs] at this; simp at this
  | cons a t ih =>
    intro A' B B' h1 h2 he hs
    cases A' with
    | nil =>
      have := sum_pos_of_ne_nil (a :: t) (by simp) h1
      rw [hs] at this; simp at this
    | cons a' t' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he2⟩ := he
      simp only [List.sum_cons] at hs
      have : t = t' := ih t' B B' (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx]))
        he2 (by linarith)
      rw [this]

lemma map_inj (c : ℝ) (hc : c ≠ 0) (l l' : List ℝ) (h : l.map (c * ·) = l'.map (c * ·)) : l = l' :=
  (List.map_injective_iff.2 (mul_right_injective₀ hc)) h

end LeafW

open LeafW in

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09184.main := by
  intro p hp hp1 T U
  constructor
  · intro h
    induction T generalizing U with
    | leaf =>
      cases U with
      | leaf => rfl
      | fork l r =>
        have hl := congrArg List.length h
        simp only [weights, List.length_append, List.length_map, List.length_singleton] at hl
        have := wlen p l; have := wlen p r
        omega
    | fork l r ihl ihr =>
      cases U with
      | leaf =>
        have hl := congrArg List.length h
        simp only [weights, List.length_append, List.length_map, List.length_singleton] at hl
        have := wlen p l; have := wlen p r
        omega
      | fork l' r' =>
        simp only [weights] at h
        have hq : (0:ℝ) < 1 - p := by linarith
        have posA : ∀ x ∈ (weights p l).map (p * ·), 0 < x := by
          intro x hx; simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx; exact mul_pos hp (wpos p hp hp1 l y hy)
        have posA' : ∀ x ∈ (weights p l').map (p * ·), 0 < x := by
          intro x hx; simp only [List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx; exact mul_pos hp (wpos p hp hp1 l' y hy)
        have hs : ((weights p l).map (p * ·)).sum = ((weights p l').map (p * ·)).sum := by
          rw [sum_map_mul, sum_map_mul, wsum, wsum]
        have hA := split _ _ _ _ posA posA' h hs
        have hB := List.append_cancel_left (hA ▸ h)
        have el := map_inj p (ne_of_gt hp) _ _ hA
        have er := map_inj (1 - p) (ne_of_gt hq) _ _ hB
        rw [ihl l' el, ihr r' er]
  · rintro rfl; rfl
