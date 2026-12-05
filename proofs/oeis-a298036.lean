import OMAStatements.S_oeis_a298036
import Mathlib

namespace OMA.A298036Proof

open OMA.S_oeis_a298036

/-! ### Part 1: Hexagonal norm and exact distance potential function -/

/-- Hexagonal norm `H(a, b) = max(|a|, |b|, |a - b|)` on `ℤ × ℤ`. -/
private def H (a b : ℤ) : ℕ :=
  max (max a.natAbs b.natAbs) (a - b).natAbs

private lemma H_eq_zero_iff (a b : ℤ) : H a b = 0 ↔ a = 0 ∧ b = 0 := by
  unfold H; omega

private lemma H_comm (a b : ℤ) : H b a = H a b := by
  unfold H; omega

private lemma H_skew (a b : ℤ) : H (-a) (b - a) = H a b := by
  unfold H; omega

private lemma H_step_a (a b : ℤ) : H (a + 1) b ≤ H a b + 1 ∧ H a b ≤ H (a + 1) b + 1 := by
  unfold H; omega

private lemma H_step_b (a b : ℤ) : H a (b + 1) ≤ H a b + 1 ∧ H a b ≤ H a (b + 1) + 1 := by
  unfold H; omega

private lemma H_step_ab (a b : ℤ) :
    H (a + 1) (b + 1) ≤ H a b + 1 ∧ H a b ≤ H (a + 1) (b + 1) + 1 := by
  unfold H; omega

/-- Fast linear evaluation of `H` in each of the 6 hexagonal sectors. -/
private lemma H_sector_pos_ge {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    (H a b : ℤ) = a := by unfold H; omega

private lemma H_sector_pos_le {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    (H a b : ℤ) = b := by unfold H; omega

private lemma H_sector_neg_pos {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (H a b : ℤ) = b - a := by unfold H; omega

private lemma H_sector_pos_neg {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) :
    (H a b : ℤ) = a - b := by unfold H; omega

private lemma H_sector_neg_le {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) (hab : a ≤ b) :
    (H a b : ℤ) = -a := by unfold H; omega

private lemma H_sector_neg_ge {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) (hab : b ≤ a) :
    (H a b : ℤ) = -b := by unfold H; omega

/-- Fast bound characterizing `H a b = k`. -/
private lemma H_le_iff (a b : ℤ) (k : ℕ) :
    H a b ≤ k ↔ -(k : ℤ) ≤ a ∧ a ≤ k ∧ -(k : ℤ) ≤ b ∧ b ≤ k ∧ -(k : ℤ) ≤ a - b ∧ a - b ≤ k := by
  unfold H; omega

/-- Exact graph distance from `origin = V 0 0` in `dual4612Graph`. -/
private def pot : Dual4612Vertex → ℕ
  | .V a b  => 2 * H a b
  | .E0 a b => H a b + H (a + 1) b
  | .E1 a b => H a b + H a (b + 1)
  | .E2 a b => H a b + H (a + 1) (b + 1)
  | .T0 a b => 2 * min (min (H a b) (H (a + 1) b)) (H (a + 1) (b + 1)) + 1
  | .T1 a b => 2 * min (min (H a b) (H a (b + 1))) (H (a + 1) (b + 1)) + 1

private lemma pot_origin : pot origin = 0 := by
  simp [pot, origin, H]

private lemma pot_eq_zero_iff (v : Dual4612Vertex) : pot v = 0 ↔ v = origin := by
  cases v with
  | V a b =>
    simp only [pot, origin, Dual4612Vertex.V.injEq]
    constructor
    · intro h; exact (H_eq_zero_iff a b).mp (by omega)
    · rintro ⟨rfl, rfl⟩; simp [H]
  | E0 a b =>
    simp only [pot, origin, reduceCtorEq, iff_false]
    intro h
    have h1 := (H_eq_zero_iff a b).mp (by omega)
    have h2 := (H_eq_zero_iff (a + 1) b).mp (by omega)
    omega
  | E1 a b =>
    simp only [pot, origin, reduceCtorEq, iff_false]
    intro h
    have h1 := (H_eq_zero_iff a b).mp (by omega)
    have h2 := (H_eq_zero_iff a (b + 1)).mp (by omega)
    omega
  | E2 a b =>
    simp only [pot, origin, reduceCtorEq, iff_false]
    intro h
    have h1 := (H_eq_zero_iff a b).mp (by omega)
    have h2 := (H_eq_zero_iff (a + 1) (b + 1)).mp (by omega)
    omega
  | T0 a b => simp [pot, origin]
  | T1 a b => simp [pot, origin]

/-- Every edge changes `pot` by at most 1 (using `H_step_*` without unfolding `H`). -/
private lemma pot_adj_le {u v : Dual4612Vertex} (h : dual4612Graph.Adj u v) :
    pot v ≤ pot u + 1 := by
  have sa := H_step_a
  have sb := H_step_b
  have sab := H_step_ab
  cases u with
  | V a b =>
    cases v with
    | V c d => simp [dual4612Graph, adjList] at h
    | E0 c d =>
      simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
        Dual4612Vertex.E0.injEq, reduceCtorEq, false_or] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := sa c d; simp only [pot]; omega
      · have := sa (a - 1) d; simp only [pot, sub_add_cancel] at this ⊢; omega
    | E1 c d =>
      simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
        Dual4612Vertex.E1.injEq, reduceCtorEq, false_or] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := sb c d; simp only [pot]; omega
      · have := sb c (b - 1); simp only [pot, sub_add_cancel] at this ⊢; omega
    | E2 c d =>
      simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
        Dual4612Vertex.E2.injEq, reduceCtorEq, false_or] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := sab c d; simp only [pot]; omega
      · have := sab (a - 1) (b - 1); simp only [pot, sub_add_cancel] at this ⊢; omega
    | T0 c d =>
      simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
        Dual4612Vertex.T0.injEq, reduceCtorEq, false_or] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [pot]; omega
      · simp only [pot, sub_add_cancel]; omega
      · simp only [pot, sub_add_cancel]; omega
    | T1 c d =>
      simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
        Dual4612Vertex.T1.injEq, reduceCtorEq, false_or] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [pot]; omega
      · simp only [pot, sub_add_cancel]; omega
      · simp only [pot, sub_add_cancel]; omega
  | E0 a b =>
    have h1 := sa a b
    cases v <;> simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
      Dual4612Vertex.V.injEq, Dual4612Vertex.T0.injEq, Dual4612Vertex.T1.injEq,
      reduceCtorEq, false_or, or_false] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [pot]; omega)
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
    · rcases h with ⟨rfl, rfl⟩; simp only [pot, sub_add_cancel]; omega
  | E1 a b =>
    have h1 := sb a b
    cases v <;> simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
      Dual4612Vertex.V.injEq, Dual4612Vertex.T0.injEq, Dual4612Vertex.T1.injEq,
      reduceCtorEq, false_or, or_false] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [pot]; omega)
    · rcases h with ⟨rfl, rfl⟩; simp only [pot, sub_add_cancel]; omega
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
  | E2 a b =>
    have h1 := sab a b
    cases v <;> simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
      Dual4612Vertex.V.injEq, Dual4612Vertex.T0.injEq, Dual4612Vertex.T1.injEq,
      reduceCtorEq, false_or, or_false] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [pot]; omega)
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
  | T0 a b =>
    have h1 := sa a b; have h2 := sb (a + 1) b; have h3 := sab a b
    cases v <;> simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
      Dual4612Vertex.V.injEq, Dual4612Vertex.E0.injEq, Dual4612Vertex.E1.injEq,
      Dual4612Vertex.E2.injEq, reduceCtorEq, false_or, or_false] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [pot]; omega)
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
  | T1 a b =>
    have h1 := sb a b; have h2 := sa a (b + 1); have h3 := sab a b
    cases v <;> simp only [dual4612Graph, adjList, List.mem_cons, List.not_mem_nil, or_false,
      Dual4612Vertex.V.injEq, Dual4612Vertex.E0.injEq, Dual4612Vertex.E1.injEq,
      Dual4612Vertex.E2.injEq, reduceCtorEq, false_or, or_false] at h
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (simp only [pot]; omega)
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega
    · rcases h with ⟨rfl, rfl⟩; simp only [pot]; omega

/-- Lower bound: any walk from `u` to `v` has length at least `pot v - pot u`. -/
private lemma pot_le_walk_length {u v : Dual4612Vertex} (p : dual4612Graph.Walk u v) :
    pot v ≤ pot u + p.length := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    have hstep := pot_adj_le hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Any nonzero `(a, b)` has a hexagonal lattice neighbor with strictly smaller `H`. -/
private lemma exists_smaller_H (a b : ℤ) (hpos : 0 < H a b) :
    H (a - 1) b < H a b ∨ H (a + 1) b < H a b ∨
    H a (b - 1) < H a b ∨ H a (b + 1) < H a b ∨
    H (a - 1) (b - 1) < H a b ∨ H (a + 1) (b + 1) < H a b := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · by_cases hab : b < a
      · left; unfold H; omega
      · by_cases hba : a < b
        · right; right; left; unfold H; omega
        · right; right; right; right; left; unfold H; omega
    · left; unfold H; omega
  · by_cases ha0 : a < 0
    · by_cases hb : b < 0
      · by_cases hab : a < b
        · right; left; unfold H; omega
        · by_cases hba : b < a
          · right; right; right; left; unfold H; omega
          · right; right; right; right; right; unfold H; omega
      · right; left; unfold H; omega
    · by_cases hb : 0 < b
      · right; right; left; unfold H; omega
      · right; right; right; left; unfold H at hpos ⊢; omega

/-- If `H(a, b) = H(a + 1, b) > 0`, one of the two adjacent triangles has strictly smaller `H`. -/
private lemma E0_eq_has_smaller_tri (a b : ℤ) (hpos : 0 < H a b) (heq : H a b = H (a + 1) b) :
    H (a + 1) (b + 1) < H a b ∨ H a (b - 1) < H a b := by
  by_cases hb : 0 < b
  · right; unfold H at hpos heq ⊢; omega
  · left; unfold H at hpos heq ⊢; omega

/-- Every vertex with `pot v > 0` has an adjacent vertex with `pot w + 1 = pot v`. -/
private lemma exists_pred_neighbor (v : Dual4612Vertex) (hv : 0 < pot v) :
    ∃ w : Dual4612Vertex, dual4612Graph.Adj w v ∧ pot w + 1 = pot v := by
  cases v with
  | V a b =>
    have hpos : 0 < H a b := by simp only [pot] at hv; omega
    rcases exists_smaller_H a b hpos with h | h | h | h | h | h
    · refine ⟨.E0 (a - 1) b, by simp [dual4612Graph, adjList], ?_⟩
      have := H_step_a (a - 1) b; simp only [pot, sub_add_cancel] at this ⊢; omega
    · refine ⟨.E0 a b, by simp [dual4612Graph, adjList], ?_⟩
      have := H_step_a a b; simp only [pot]; omega
    · refine ⟨.E1 a (b - 1), by simp [dual4612Graph, adjList], ?_⟩
      have := H_step_b a (b - 1); simp only [pot, sub_add_cancel] at this ⊢; omega
    · refine ⟨.E1 a b, by simp [dual4612Graph, adjList], ?_⟩
      have := H_step_b a b; simp only [pot]; omega
    · refine ⟨.E2 (a - 1) (b - 1), by simp [dual4612Graph, adjList], ?_⟩
      have := H_step_ab (a - 1) (b - 1); simp only [pot, sub_add_cancel] at this ⊢; omega
    · refine ⟨.E2 a b, by simp [dual4612Graph, adjList], ?_⟩
      have := H_step_ab a b; simp only [pot]; omega
  | E0 a b =>
    have hs := H_step_a a b
    by_cases h1 : H a b < H (a + 1) b
    · refine ⟨.V a b, by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
    · by_cases h2 : H (a + 1) b < H a b
      · refine ⟨.V (a + 1) b, by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
      · have heq : H a b = H (a + 1) b := by omega
        have hpos : 0 < H a b := by simp only [pot] at hv; omega
        rcases E0_eq_has_smaller_tri a b hpos heq with h3 | h3
        · refine ⟨.T0 a b, by simp [dual4612Graph, adjList], ?_⟩
          have := H_step_ab a b; simp only [pot]; omega
        · refine ⟨.T1 a (b - 1), by simp [dual4612Graph, adjList], ?_⟩
          have := H_step_b a (b - 1); simp only [pot, sub_add_cancel] at this ⊢; omega
  | E1 a b =>
    have hs := H_step_b a b
    by_cases h1 : H a b < H a (b + 1)
    · refine ⟨.V a b, by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
    · by_cases h2 : H a (b + 1) < H a b
      · refine ⟨.V a (b + 1), by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
      · have heq : H b a = H (b + 1) a := by rw [H_comm a b, H_comm a (b + 1)]; omega
        have hpos : 0 < H b a := by rw [H_comm a b]; simp only [pot] at hv; omega
        rcases E0_eq_has_smaller_tri b a hpos heq with h3 | h3
        · rw [H_comm (a + 1) (b + 1), H_comm a b] at h3
          refine ⟨.T1 a b, by simp [dual4612Graph, adjList], ?_⟩
          have := H_step_ab a b; simp only [pot]; omega
        · rw [H_comm (a - 1) b, H_comm a b] at h3
          refine ⟨.T0 (a - 1) b, by simp [dual4612Graph, adjList], ?_⟩
          have := H_step_a (a - 1) b; simp only [pot, sub_add_cancel] at this ⊢; omega
  | E2 a b =>
    have hs := H_step_ab a b
    by_cases h1 : H a b < H (a + 1) (b + 1)
    · refine ⟨.V a b, by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
    · by_cases h2 : H (a + 1) (b + 1) < H a b
      · refine ⟨.V (a + 1) (b + 1), by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
      · have heq : H (-a - 1) (b - a) = H (-a - 1 + 1) (b - a) := by
          have hA : H (-a - 1) (b - a) = H (a + 1) (b + 1) := by
            convert H_skew (a + 1) (b + 1) using 1 <;> ring
          have hB : H (-a - 1 + 1) (b - a) = H a b := by
            have := H_skew a b; simpa using this
          rw [hA, hB]; omega
        have hpos : 0 < H (-a - 1) (b - a) := by
          have hA : H (-a - 1) (b - a) = H (a + 1) (b + 1) := by
            convert H_skew (a + 1) (b + 1) using 1 <;> ring
          rw [hA]; simp only [pot] at hv; omega
        rcases E0_eq_has_smaller_tri (-a - 1) (b - a) hpos heq with h3 | h3
        · have hA : H (-a - 1) (b - a) = H (a + 1) (b + 1) := by
            convert H_skew (a + 1) (b + 1) using 1 <;> ring
          have hC : H (-a - 1 + 1) (b - a + 1) = H a (b + 1) := by
            convert H_skew a (b + 1) using 1 <;> ring
          rw [hA, hC] at h3
          refine ⟨.T1 a b, by simp [dual4612Graph, adjList], ?_⟩
          have := H_step_b a b; simp only [pot]; omega
        · have hA : H (-a - 1) (b - a) = H (a + 1) (b + 1) := by
            convert H_skew (a + 1) (b + 1) using 1 <;> ring
          have hC : H (-a - 1) (b - a - 1) = H (a + 1) b := by
            convert H_skew (a + 1) b using 1 <;> ring
          rw [hA, hC] at h3
          refine ⟨.T0 a b, by simp [dual4612Graph, adjList], ?_⟩
          have := H_step_a a b; simp only [pot]; omega
  | T0 a b =>
    by_cases h1 : H a b ≤ H (a + 1) b ∧ H a b ≤ H (a + 1) (b + 1)
    · refine ⟨.V a b, by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
    · by_cases h2 : H (a + 1) b ≤ H (a + 1) (b + 1)
      · refine ⟨.V (a + 1) b, by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
      · refine ⟨.V (a + 1) (b + 1), by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
  | T1 a b =>
    by_cases h1 : H a b ≤ H a (b + 1) ∧ H a b ≤ H (a + 1) (b + 1)
    · refine ⟨.V a b, by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
    · by_cases h2 : H a (b + 1) ≤ H (a + 1) (b + 1)
      · refine ⟨.V a (b + 1), by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega
      · refine ⟨.V (a + 1) (b + 1), by simp [dual4612Graph, adjList], ?_⟩; simp only [pot]; omega

/-- Upper bound: there is a walk from `origin` to `v` of length `pot v`. -/
private lemma exists_walk_of_pot (v : Dual4612Vertex) :
    ∃ p : dual4612Graph.Walk origin v, p.length = pot v := by
  generalize hn : pot v = n
  induction n generalizing v with
  | zero =>
    have hv : v = origin := (pot_eq_zero_iff v).mp hn
    subst hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    obtain ⟨w, hadj, hw⟩ := exists_pred_neighbor v (by omega)
    obtain ⟨p, hp⟩ := ih w (by omega)
    exact ⟨p.concat hadj, by simp [hp]⟩

/-- Exact extended distance theorem: `dual4612Graph.edist origin v = pot v`. -/
private lemma edist_origin_eq_pot (v : Dual4612Vertex) :
    dual4612Graph.edist origin v = (pot v : ENat) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_of_pot v
    calc dual4612Graph.edist origin v ≤ (p.length : ENat) := SimpleGraph.edist_le p
      _ = (pot v : ENat) := by rw [hp]
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    have hle := pot_le_walk_length p
    rw [pot_origin, zero_add] at hle
    exact Nat.cast_le.mpr hle

/-! ### Part 2: Exact counting of each vertex family at distance `n > 0` -/

private lemma card_seg (s : Finset ℤ) (f : ℤ → ℤ × ℤ) (hf : Function.Injective f) :
    (s.image f).card = s.card :=
  Finset.card_image_of_injective s hf

private lemma card_union6 {α : Type*} [DecidableEq α] (s₁ s₂ s₃ s₄ s₅ s₆ : Finset α)
    (h12 : Disjoint s₁ s₂) (h13 : Disjoint s₁ s₃) (h14 : Disjoint s₁ s₄)
    (h15 : Disjoint s₁ s₅) (h16 : Disjoint s₁ s₆)
    (h23 : Disjoint s₂ s₃) (h24 : Disjoint s₂ s₄) (h25 : Disjoint s₂ s₅) (h26 : Disjoint s₂ s₆)
    (h34 : Disjoint s₃ s₄) (h35 : Disjoint s₃ s₅) (h36 : Disjoint s₃ s₆)
    (h45 : Disjoint s₄ s₅) (h46 : Disjoint s₄ s₆) (h56 : Disjoint s₅ s₆) :
    (s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆).card =
      s₁.card + s₂.card + s₃.card + s₄.card + s₅.card + s₆.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · exact h12
  · simp [Finset.disjoint_union_left, h13, h23]
  · simp [Finset.disjoint_union_left, h14, h24, h34]
  · simp [Finset.disjoint_union_left, h15, h25, h35, h45]
  · simp [Finset.disjoint_union_left, h16, h26, h36, h46, h56]

/-- Exact count of `V`-vertices at distance `2k` (`k >= 1`): `6k`. -/
private lemma ncard_V (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {p : ℤ × ℤ | H p.1 p.2 = k} = 6 * k := by
  let K : ℤ := k
  let s₁ := (Finset.Ico (0 : ℤ) K).image (fun b => (K, b))
  let s₂ := (Finset.Ioc (0 : ℤ) K).image (fun a => (a, K))
  let s₃ := (Finset.Ioc (-K) (0 : ℤ)).image (fun a => (a, a + K))
  let s₄ := (Finset.Ioc (-K) (0 : ℤ)).image (fun b => (-K, b))
  let s₅ := (Finset.Ico (-K) (0 : ℤ)).image (fun a => (a, -K))
  let s₆ := (Finset.Ico (0 : ℤ) K).image (fun a => (a, a - K))
  let U := s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆
  have heq : {p : ℤ × ℤ | H p.1 p.2 = k} = (U : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, U, s₁, s₂, s₃, s₄, s₅, s₆,
      Finset.mem_union, Finset.mem_image, Finset.mem_Ico, Finset.mem_Ioc, Prod.mk.injEq, H, K]
    constructor
    · intro h
      by_cases c1 : a = k ∧ 0 ≤ b ∧ b < k
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨b, ⟨c1.2.1, c1.2.2⟩, c1.1.symm, rfl⟩))))
      by_cases c2 : b = k ∧ 0 < a ∧ a ≤ k
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ⟨c2.2.1, c2.2.2⟩, rfl, c2.1.symm⟩))))
      by_cases c3 : b - a = k ∧ -(k : ℤ) < a ∧ a ≤ 0
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ⟨c3.2.1, c3.2.2⟩, rfl, by omega⟩)))
      by_cases c4 : a = -(k : ℤ) ∧ -(k : ℤ) < b ∧ b ≤ 0
      · exact Or.inl (Or.inl (Or.inr ⟨b, ⟨c4.2.1, c4.2.2⟩, c4.1.symm, rfl⟩))
      by_cases c5 : b = -(k : ℤ) ∧ -(k : ℤ) ≤ a ∧ a < 0
      · exact Or.inl (Or.inr ⟨a, ⟨c5.2.1, c5.2.2⟩, rfl, c5.1.symm⟩)
      · exact Or.inr ⟨a, ⟨by omega, by omega⟩, rfl, by omega⟩
    · intro h
      rcases h with (((((⟨_, ⟨_, _⟩, rfl, rfl⟩ | ⟨_, ⟨_, _⟩, rfl, rfl⟩) |
        ⟨_, ⟨_, _⟩, rfl, rfl⟩) | ⟨_, ⟨_, _⟩, rfl, rfl⟩) | ⟨_, ⟨_, _⟩, rfl, rfl⟩) |
        ⟨_, ⟨_, _⟩, rfl, rfl⟩) <;> omega
  rw [heq, Set.ncard_coe_finset]
  have hcard := card_union6 s₁ s₂ s₃ s₄ s₅ s₆
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₂, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₃, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₄, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₃, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₄, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₃, s₄, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₃, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₃, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₄, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₄, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₅, s₆, K] at h1 h2; omega)
  rw [show U = s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆ from rfl, hcard]
  have c1 : s₁.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).2), Int.card_Ico]; dsimp [K]; omega
  have c2 : s₂.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ioc]; dsimp [K]; omega
  have c3 : s₃.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ioc]; dsimp [K]; omega
  have c4 : s₄.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).2), Int.card_Ioc]; dsimp [K]; omega
  have c5 : s₅.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  have c6 : s₆.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  omega

/-- Helper: `H a b + H (a + 1) b = 2 * k` iff `H a b = k ∧ H (a + 1) b = k`. -/
private lemma E0_even_iff (a b : ℤ) (k : ℕ) :
    H a b + H (a + 1) b = 2 * k ↔ H a b = k ∧ H (a + 1) b = k := by
  have := H_step_a a b; omega

/-- Helper: `H a b + H (a + 1) b = 2 * k + 1` iff `(H a b = k ∧ H (a + 1) b = k + 1)` or swapped. -/
private lemma E0_odd_iff (a b : ℤ) (k : ℕ) :
    H a b + H (a + 1) b = 2 * k + 1 ↔
      (H a b = k ∧ H (a + 1) b = k + 1) ∨ (H a b = k + 1 ∧ H (a + 1) b = k) := by
  have := H_step_a a b; omega

/-- Exact count of `E0`-vertices at even distance `2k` (`k >= 1`): `2k`. -/
private lemma ncard_E0_even (k : ℕ) (hk : 1 ≤ k) :
    Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = 2 * k} = 2 * k := by
  let K : ℤ := k
  let s₁ := (Finset.Ico (0 : ℤ) K).image (fun a => (a, K))
  let s₂ := (Finset.Ico (-K) (0 : ℤ)).image (fun a => (a, -K))
  have heq : {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = 2 * k} = ((s₁ ∪ s₂ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, E0_even_iff, Finset.mem_coe, s₁, s₂, Finset.mem_union,
      Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq, K]
    constructor
    · rintro ⟨h1, h2⟩
      have b1 := (H_le_iff a b k).mp (le_of_eq h1)
      have b2 := (H_le_iff (a + 1) b k).mp (le_of_eq h2)
      by_cases c1 : b = k
      · exact Or.inl ⟨a, ⟨by omega, by omega⟩, rfl, c1.symm⟩
      · by_cases c2 : b = -(k : ℤ)
        · exact Or.inr ⟨a, ⟨by omega, by omega⟩, rfl, c2.symm⟩
        · exfalso; unfold H at h1 h2; omega
    · rintro (⟨_, ⟨_, _⟩, rfl, rfl⟩ | ⟨_, ⟨_, _⟩, rfl, rfl⟩) <;> (unfold H; omega)
  rw [heq, Set.ncard_coe_finset, Finset.card_union_of_disjoint]
  · have c1 : s₁.card = k := by
      rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
    have c2 : s₂.card = k := by
      rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
    omega
  · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₂, K] at h1 h2; omega

/-- Exact count of `E0`-vertices at odd distance `2k + 1`: `2 * (2k + 1)`. -/
private lemma ncard_E0_odd (k : ℕ) :
    Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = 2 * k + 1} = 2 * (2 * k + 1) := by
  let K : ℤ := k
  let s₁ := (Finset.Icc (0 : ℤ) K).image (fun b => (K, b))
  let s₂ := (Finset.Ico (0 : ℤ) K).image (fun a => (a, a - K))
  let s₃ := (Finset.Icc (-K) (0 : ℤ)).image (fun b => (-K - 1, b))
  let s₄ := (Finset.Ico (-K) (0 : ℤ)).image (fun a => (a, a + K + 1))
  let U := s₁ ∪ s₂ ∪ s₃ ∪ s₄
  have heq : {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = 2 * k + 1} = (U : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, E0_odd_iff, Finset.mem_coe, U, s₁, s₂, s₃, s₄, Finset.mem_union,
      Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico, Prod.mk.injEq, K]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have b1 := (H_le_iff a b k).mp (le_of_eq h1)
        have b2 := (H_le_iff (a + 1) b (k + 1)).mp (le_of_eq h2)
        by_cases c1 : a = k
        · exact Or.inl (Or.inl (Or.inl ⟨b, ⟨by omega, by omega⟩, c1.symm, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨a, ⟨by unfold H at h1 h2; omega, by omega⟩, rfl, by unfold H at h1 h2; omega⟩))
      · have b1 := (H_le_iff a b (k + 1)).mp (le_of_eq h1)
        have b2 := (H_le_iff (a + 1) b k).mp (le_of_eq h2)
        by_cases c3 : a = -(k : ℤ) - 1
        · exact Or.inl (Or.inr ⟨b, ⟨by omega, by omega⟩, c3.symm, rfl⟩)
        · exact Or.inr ⟨a, ⟨by unfold H at h1 h2; omega, by unfold H at h1 h2; omega⟩, rfl, by unfold H at h1 h2; omega⟩
    · rintro (((⟨_, ⟨_, _⟩, rfl, rfl⟩ | ⟨_, ⟨_, _⟩, rfl, rfl⟩) | ⟨_, ⟨_, _⟩, rfl, rfl⟩) |
        ⟨_, ⟨_, _⟩, rfl, rfl⟩)
      · left; constructor <;> (unfold H; omega)
      · left; constructor <;> (unfold H; omega)
      · right; constructor <;> (unfold H; omega)
      · right; constructor <;> (unfold H; omega)
  rw [heq, Set.ncard_coe_finset]
  have d12 : Disjoint s₁ s₂ := by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₂, K] at h1 h2; omega
  have d13 : Disjoint s₁ s₃ := by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₃, K] at h1 h2; omega
  have d14 : Disjoint s₁ s₄ := by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₄, K] at h1 h2; omega
  have d23 : Disjoint s₂ s₃ := by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₃, K] at h1 h2; omega
  have d24 : Disjoint s₂ s₄ := by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₄, K] at h1 h2; omega
  have d34 : Disjoint s₃ s₄ := by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₃, s₄, K] at h1 h2; omega
  rw [show U = s₁ ∪ s₂ ∪ s₃ ∪ s₄ from rfl,
    Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, d14, d24, d34]),
    Finset.card_union_of_disjoint (by simp [Finset.disjoint_union_left, d13, d23]),
    Finset.card_union_of_disjoint d12]
  have c1 : s₁.card = k + 1 := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).2), Int.card_Icc]; dsimp [K]; omega
  have c2 : s₂.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  have c3 : s₃.card = k + 1 := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).2), Int.card_Icc]; dsimp [K]; omega
  have c4 : s₄.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  omega

/-- Bijection between `E1` and `E0` preserving `pot`. -/
private lemma ncard_E1_eq_E0 (n : ℕ) :
    Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H p.1 (p.2 + 1) = n} =
    Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = n} := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodComm ℤ ℤ
  have himg : e '' {p : ℤ × ℤ | H p.1 p.2 + H p.1 (p.2 + 1) = n} =
      {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = n} := by
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, e, Equiv.prodComm_apply]
    constructor
    · rintro ⟨⟨x, y⟩, h, hxy⟩
      injection hxy with hx hy
      dsimp only at h hx hy
      subst hx; subst hy
      rwa [H_comm y x, H_comm (y + 1) x] at h
    · intro h
      refine ⟨(b, a), ?_, rfl⟩
      dsimp only
      rwa [H_comm a b, H_comm (a + 1) b]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-- Bijection between `E2` and `E0` preserving `pot` via `(a, b) ↦ (-a - 1, b - a - 1)`. -/
private lemma ncard_E2_eq_E0 (n : ℕ) :
    Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) (p.2 + 1) = n} =
    Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = n} := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1 - 1, p.2 - p.1 - 1)
  have hf : Function.Injective f := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  have himg : f '' {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = n} =
      {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) (p.2 + 1) = n} := by
    ext ⟨u, v⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, f]
    constructor
    · rintro ⟨⟨a, b⟩, h, hab⟩
      injection hab with hu hv
      subst hu; subst hv
      have h1 : H (-a - 1) (b - a - 1) = H (a + 1) b := by
        convert H_skew (a + 1) b using 1 <;> ring
      have h2 : H (-a - 1 + 1) (b - a - 1 + 1) = H a b := by
        convert H_skew a b using 1 <;> ring
      rw [h1, h2, add_comm]; exact h
    · intro h
      refine ⟨(-u - 1, v - u), ?_, Prod.ext (by omega) (by omega)⟩
      have h1 : H (-u - 1) (v - u) = H (u + 1) (v + 1) := by
        convert H_skew (u + 1) (v + 1) using 1 <;> ring
      have h2 : H (-u - 1 + 1) (v - u) = H u v := by
        convert H_skew u v using 1 <;> ring
      rw [h1, h2, add_comm]; exact h
  rw [← himg, Set.ncard_image_of_injective _ hf]

/-- Fast characterization of `T0` minimum equal to `k`:
`min(H(a,b), H(a+1,b), H(a+1,b+1)) = k` iff `max ≤ k + 1` and `min = k`, so `a, b` lie in `[-k-1, k]`. -/
private lemma T0_min_bounds {a b : ℤ} {k : ℕ}
    (h : min (min (H a b) (H (a + 1) b)) (H (a + 1) (b + 1)) = k) :
    -(k : ℤ) - 1 ≤ a ∧ a ≤ k ∧ -(k : ℤ) - 1 ≤ b ∧ b ≤ k ∧
    -(k : ℤ) - 1 ≤ a - b ∧ a - b ≤ k := by
  have h1 := H_step_a a b
  have h2 := H_step_b (a + 1) b
  have h3 := H_step_ab a b
  have hb0 := (H_le_iff a b (k + 1)).mp (by omega)
  have hb1 := (H_le_iff (a + 1) b (k + 1)).mp (by omega)
  have hb2 := (H_le_iff (a + 1) (b + 1) (k + 1)).mp (by omega)
  omega

/-- Exact count of `T0`-vertices at odd distance `2k + 1`: `3 * (2k + 1)`. -/
private lemma ncard_T0 (k : ℕ) :
    Set.ncard {p : ℤ × ℤ | min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) = k} =
    3 * (2 * k + 1) := by
  let K : ℤ := k
  let s₁ := (Finset.Icc (0 : ℤ) K).image (fun b => (K, b))
  let s₂ := (Finset.Ico (0 : ℤ) K).image (fun a => (a, K))
  let s₃ := (Finset.Ico (-K - 1) (0 : ℤ)).image (fun a => (a, a + K + 1))
  let s₄ := (Finset.Ico (-K) (0 : ℤ)).image (fun b => (-K - 1, b))
  let s₅ := (Finset.Ico (-K - 1) (0 : ℤ)).image (fun a => (a, -K - 1))
  let s₆ := (Finset.Ico (0 : ℤ) K).image (fun a => (a, a - K))
  let U := s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆
  have heq : {p : ℤ × ℤ | min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) = k} =
      (U : Set (ℤ × ℤ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, U, s₁, s₂, s₃, s₄, s₅, s₆,
      Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico, Prod.mk.injEq, K]
    constructor
    · intro h
      have hb := T0_min_bounds h
      by_cases c1 : a = k ∧ 0 ≤ b ∧ b ≤ k
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨b, ⟨c1.2.1, c1.2.2⟩, c1.1.symm, rfl⟩))))
      by_cases c2 : b = k ∧ 0 ≤ a ∧ a < k
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ⟨c2.2.1, c2.2.2⟩, rfl, c2.1.symm⟩))))
      by_cases c3 : b - a = (k : ℤ) + 1 ∧ -(k : ℤ) - 1 ≤ a ∧ a < 0
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ⟨c3.2.1, c3.2.2⟩, rfl, by omega⟩)))
      by_cases c4 : a = -(k : ℤ) - 1 ∧ -(k : ℤ) ≤ b ∧ b < 0
      · exact Or.inl (Or.inl (Or.inr ⟨b, ⟨c4.2.1, c4.2.2⟩, c4.1.symm, rfl⟩))
      by_cases c5 : b = -(k : ℤ) - 1 ∧ -(k : ℤ) - 1 ≤ a ∧ a < 0
      · exact Or.inl (Or.inr ⟨a, ⟨c5.2.1, c5.2.2⟩, rfl, c5.1.symm⟩)
      · by_cases c6 : a - b = (k : ℤ) ∧ 0 ≤ a ∧ a < k
        · exact Or.inr ⟨a, ⟨c6.2.1, c6.2.2⟩, rfl, by omega⟩
        · exfalso
          -- If none of the 6 boundary cases hold, at least one vertex of T0(a,b) has H ≤ k - 1!
          have hge0 : k ≤ H a b := by omega
          have hge1 : k ≤ H (a + 1) b := by omega
          have hge2 : k ≤ H (a + 1) (b + 1) := by omega
          have hk0 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; omega
          have hlt : H a b ≤ k - 1 ∨ H (a + 1) b ≤ k - 1 ∨ H (a + 1) (b + 1) ≤ k - 1 := by
            by_cases ha : 0 ≤ a
            · left; rw [H_le_iff]; omega
            · by_cases hb0 : 0 ≤ b
              · right; left; rw [H_le_iff]; omega
              · right; right; rw [H_le_iff]; omega
          omega
    · rintro (((((⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) |
        ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) |
        ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩)
      · have h0 : H (k : ℤ) x = k := by unfold H; omega
        have h1 : H ((k : ℤ) + 1) x = k + 1 := by unfold H; omega
        have h2 : H ((k : ℤ) + 1) (x + 1) = k + 1 := by unfold H; omega
        omega
      · have h0 : H x (k : ℤ) = k := by unfold H; omega
        have h1 : H (x + 1) (k : ℤ) = k := by unfold H; omega
        have h2 : H (x + 1) ((k : ℤ) + 1) = k + 1 := by unfold H; omega
        omega
      · have h0 : H x (x + (k : ℤ) + 1) = k + 1 := by unfold H; omega
        have h1 : H (x + 1) (x + (k : ℤ) + 1) = k := by unfold H; omega
        have h2 : H (x + 1) (x + (k : ℤ) + 1 + 1) = k + 1 := by unfold H; omega
        omega
      · have h0 : H (-(k : ℤ) - 1) x = k + 1 := by unfold H; omega
        have h1 : H (-(k : ℤ) - 1 + 1) x = k := by unfold H; omega
        have h2 : H (-(k : ℤ) - 1 + 1) (x + 1) = k := by unfold H; omega
        omega
      · have h0 : H x (-(k : ℤ) - 1) = k + 1 := by unfold H; omega
        have h1 : H (x + 1) (-(k : ℤ) - 1) = k + 1 := by unfold H; omega
        have h2 : H (x + 1) (-(k : ℤ) - 1 + 1) = k := by unfold H; omega
        omega
      · have h0 : H x (x - (k : ℤ)) = k := by unfold H; omega
        have h1 : H (x + 1) (x - (k : ℤ)) = k + 1 := by unfold H; omega
        have h2 : H (x + 1) (x - (k : ℤ) + 1) = k := by unfold H; omega
        omega
  rw [heq, Set.ncard_coe_finset]
  have hcard := card_union6 s₁ s₂ s₃ s₄ s₅ s₆
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₂, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₃, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₄, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₁, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₃, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₄, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₂, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₃, s₄, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₃, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₃, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₄, s₅, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₄, s₆, K] at h1 h2; omega)
    (by rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2; simp [s₅, s₆, K] at h1 h2; omega)
  rw [show U = s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆ from rfl, hcard]
  have c1 : s₁.card = k + 1 := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).2), Int.card_Icc]; dsimp [K]; omega
  have c2 : s₂.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  have c3 : s₃.card = k + 1 := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  have c4 : s₄.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).2), Int.card_Ico]; dsimp [K]; omega
  have c5 : s₅.card = k + 1 := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  have c6 : s₆.card = k := by
    rw [card_seg _ _ (fun _ _ h => (Prod.mk.inj h).1), Int.card_Ico]; dsimp [K]; omega
  omega

/-- Bijection between `T1` and `T0` preserving `pot`. -/
private lemma ncard_T1_eq_T0 (k : ℕ) :
    Set.ncard {p : ℤ × ℤ | min (min (H p.1 p.2) (H p.1 (p.2 + 1))) (H (p.1 + 1) (p.2 + 1)) = k} =
    Set.ncard {p : ℤ × ℤ | min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) = k} := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodComm ℤ ℤ
  have himg : e '' {p : ℤ × ℤ | min (min (H p.1 p.2) (H p.1 (p.2 + 1))) (H (p.1 + 1) (p.2 + 1)) = k} =
      {p : ℤ × ℤ | min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) = k} := by
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, e, Equiv.prodComm_apply]
    constructor
    · rintro ⟨⟨x, y⟩, h, hxy⟩
      injection hxy with hx hy
      dsimp only at h hx hy
      subst hx; subst hy
      rwa [H_comm y x, H_comm (y + 1) x, H_comm (y + 1) (x + 1)] at h
    · intro h
      refine ⟨(b, a), ?_, rfl⟩
      dsimp only
      rwa [H_comm a b, H_comm (a + 1) b, H_comm (a + 1) (b + 1)]
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

/-! ### Part 3: Combining the six families to compute `a298036 n` -/

private lemma finite_pot_eq (n : ℕ) : {v : Dual4612Vertex | pot v = n}.Finite := by
  let box := Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  let B := box ×ˢ box
  let S : Finset Dual4612Vertex :=
    B.image (fun p => .V p.1 p.2) ∪
    B.image (fun p => .E0 p.1 p.2) ∪
    B.image (fun p => .E1 p.1 p.2) ∪
    B.image (fun p => .E2 p.1 p.2) ∪
    B.image (fun p => .T0 p.1 p.2) ∪
    B.image (fun p => .T1 p.1 p.2)
  refine S.finite_toSet.subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv
  simp only [Finset.mem_coe, S, Finset.mem_union, Finset.mem_image, B, Finset.mem_product, box,
    Finset.mem_Icc]
  cases v with
  | V a b =>
    have hb := (H_le_iff a b n).mp (by simp only [pot] at hv; omega)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(a, b), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩))))
  | E0 a b =>
    have hb := (H_le_iff a b n).mp (by simp only [pot] at hv; omega)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩))))
  | E1 a b =>
    have hb := (H_le_iff a b n).mp (by simp only [pot] at hv; omega)
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩)))
  | E2 a b =>
    have hb := (H_le_iff a b n).mp (by simp only [pot] at hv; omega)
    exact Or.inl (Or.inl (Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩))
  | T0 a b =>
    have h1 := H_step_a a b; have h2 := H_step_ab a b
    have hb := (H_le_iff a b (n + 1)).mp (by simp only [pot] at hv; omega)
    exact Or.inl (Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩)
  | T1 a b =>
    have h1 := H_step_b a b; have h2 := H_step_ab a b
    have hb := (H_le_iff a b (n + 1)).mp (by simp only [pot] at hv; omega)
    exact Or.inr ⟨(a, b), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩

private lemma ncard_pot_eq_sum (n : ℕ) :
    Set.ncard {v : Dual4612Vertex | pot v = n} =
      Set.ncard {p : ℤ × ℤ | 2 * H p.1 p.2 = n} +
      Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = n} +
      Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H p.1 (p.2 + 1) = n} +
      Set.ncard {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) (p.2 + 1) = n} +
      Set.ncard {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) + 1 = n} +
      Set.ncard {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H p.1 (p.2 + 1))) (H (p.1 + 1) (p.2 + 1)) + 1 = n} := by
  let S_V  := (fun p : ℤ × ℤ => Dual4612Vertex.V  p.1 p.2) '' {p : ℤ × ℤ | 2 * H p.1 p.2 = n}
  let S_E0 := (fun p : ℤ × ℤ => Dual4612Vertex.E0 p.1 p.2) '' {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) p.2 = n}
  let S_E1 := (fun p : ℤ × ℤ => Dual4612Vertex.E1 p.1 p.2) '' {p : ℤ × ℤ | H p.1 p.2 + H p.1 (p.2 + 1) = n}
  let S_E2 := (fun p : ℤ × ℤ => Dual4612Vertex.E2 p.1 p.2) '' {p : ℤ × ℤ | H p.1 p.2 + H (p.1 + 1) (p.2 + 1) = n}
  let S_T0 := (fun p : ℤ × ℤ => Dual4612Vertex.T0 p.1 p.2) '' {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) + 1 = n}
  let S_T1 := (fun p : ℤ × ℤ => Dual4612Vertex.T1 p.1 p.2) '' {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H p.1 (p.2 + 1))) (H (p.1 + 1) (p.2 + 1)) + 1 = n}
  have hunion : {v : Dual4612Vertex | pot v = n} = S_V ∪ S_E0 ∪ S_E1 ∪ S_E2 ∪ S_T0 ∪ S_T1 := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, S_V, S_E0, S_E1, S_E2, S_T0, S_T1]
    cases v <;> simp [pot]
  have hfin := finite_pot_eq n
  rw [hunion] at hfin ⊢
  have hfV  : S_V.Finite  := hfin.subset (by intro x h; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
  have hfE0 : S_E0.Finite := hfin.subset (by intro x h; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  have hfE1 : S_E1.Finite := hfin.subset (by intro x h; exact Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hfE2 : S_E2.Finite := hfin.subset (by intro x h; exact Or.inl (Or.inl (Or.inr h)))
  have hfT0 : S_T0.Finite := hfin.subset (by intro x h; exact Or.inl (Or.inr h))
  have hfT1 : S_T1.Finite := hfin.subset (by intro x h; exact Or.inr h)
  rw [Set.ncard_union_eq (by rw [Set.disjoint_left]; rintro _ (((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)) ⟨_, _, h⟩ <;> cases h)
      ((((hfV.union hfE0).union hfE1).union hfE2).union hfT0) hfT1,
    Set.ncard_union_eq (by rw [Set.disjoint_left]; rintro _ ((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)) ⟨_, _, h⟩ <;> cases h)
      (((hfV.union hfE0).union hfE1).union hfE2) hfT0,
    Set.ncard_union_eq (by rw [Set.disjoint_left]; rintro _ (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)) ⟨_, _, h⟩ <;> cases h)
      ((hfV.union hfE0).union hfE1) hfE2,
    Set.ncard_union_eq (by rw [Set.disjoint_left]; rintro _ ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)) ⟨_, _, h⟩ <;> cases h)
      (hfV.union hfE0) hfE1,
    Set.ncard_union_eq (by rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h)
      hfV hfE0]
  rw [Set.ncard_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; exact Prod.ext h1 h2),
      Set.ncard_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; exact Prod.ext h1 h2),
      Set.ncard_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; exact Prod.ext h1 h2),
      Set.ncard_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; exact Prod.ext h1 h2),
      Set.ncard_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; exact Prod.ext h1 h2),
      Set.ncard_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; exact Prod.ext h1 h2)]

theorem solve :
    ∀ n : ℕ, 0 < n → a298036 n = if Even n then 6 * n else 12 * n := by
  intro n hn
  have hset : {v : Dual4612Vertex | dual4612Graph.edist origin v = (n : ENat)} =
      {v : Dual4612Vertex | pot v = n} := by
    ext v
    simp only [Set.mem_ofPred_eq, edist_origin_eq_pot, Nat.cast_inj]
  unfold a298036
  rw [hset, ncard_pot_eq_sum n, ncard_E1_eq_E0 n, ncard_E2_eq_E0 n]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    rw [if_pos ⟨k, rfl⟩]
    have hV : {p : ℤ × ℤ | 2 * H p.1 p.2 = k + k} = {p : ℤ × ℤ | H p.1 p.2 = k} := by
      ext p; simp only [Set.mem_ofPred_eq]; omega
    have hT0 : {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) + 1 = k + k} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    have hT1 : {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H p.1 (p.2 + 1))) (H (p.1 + 1) (p.2 + 1)) + 1 = k + k} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    have h2k : k + k = 2 * k := by omega
    rw [hV, hT0, hT1, h2k, ncard_V k hk, ncard_E0_even k hk, Set.ncard_empty]
    omega
  · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
    have hV : {p : ℤ × ℤ | 2 * H p.1 p.2 = 2 * k + 1} = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    have hT0 : {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) + 1 = 2 * k + 1} =
        {p : ℤ × ℤ | min (min (H p.1 p.2) (H (p.1 + 1) p.2)) (H (p.1 + 1) (p.2 + 1)) = k} := by
      ext p; simp only [Set.mem_ofPred_eq]; omega
    have hT1 : {p : ℤ × ℤ | 2 * min (min (H p.1 p.2) (H p.1 (p.2 + 1))) (H (p.1 + 1) (p.2 + 1)) + 1 = 2 * k + 1} =
        {p : ℤ × ℤ | min (min (H p.1 p.2) (H p.1 (p.2 + 1))) (H (p.1 + 1) (p.2 + 1)) = k} := by
      ext p; simp only [Set.mem_ofPred_eq]; omega
    rw [hV, hT0, hT1, Set.ncard_empty, ncard_E0_odd k, ncard_T1_eq_T0 k, ncard_T0 k]
    omega

end OMA.A298036Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a298036.main :=
  OMA.A298036Proof.solve
