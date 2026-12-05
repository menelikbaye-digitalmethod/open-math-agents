import FormalConjectures.ErdosProblems.«1198»

/-! Shorter proof of `Erdos1198.erdos_1198.variants.hindman`. -/

open Hindman Finset

def g (q : Stream' ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => g q n + (∑ j ∈ range (g q n), q j) + 1

theorem OMA.solution : type_of% @Erdos1198.erdos_1198.variants.hindman := by
  intro c
  let part (d : Fin 2) := {n : ℕ | 0 < n ∧ c n = d}
  let ones : Stream' ℕ := fun _ => 1
  have pos : ∀ {s : Stream' ℕ}, (∀ i, 0 < s i) → ∀ {m}, m ∈ FS s → 0 < m := by
    intro s hall m hm
    induction hm with
    | head' => exact hall 0
    | tail' _ _ _ ih => exact ih fun i => hall (i + 1)
    | cons' _ _ _ _ => exact Nat.add_pos_left (hall 0) _
  obtain ⟨_, ⟨d, rfl⟩, s, hs⟩ := FS_partition_regular ones _ (Set.finite_range part) fun n hn =>
    Set.mem_sUnion.2 ⟨part (c n), ⟨c n, rfl⟩, pos (s := ones) (fun _ => Nat.zero_lt_one) hn, rfl⟩
  have hq (i : ℕ) : 0 < s i := (hs (FS.singleton s i)).1
  let B (i : ℕ) := Ico (g s i) (g s (i + 1))
  have step (i : ℕ) : g s i < g s (i + 1) := by rw [g]; omega
  have hdisj {i j} (hij : i < j) : Disjoint (B i) (B j) := disjoint_left.2 fun x hx hy =>
    (mem_Ico.1 hx).2.not_ge (((strictMono_nat_of_lt_succ step).monotone hij).trans (mem_Ico.1 hy).1)
  refine ⟨fun i => ∑ j ∈ B i, s j, strictMono_nat_of_lt_succ fun i => ?_,
    sum_pos (fun j _ => hq j) ⟨g s 0, mem_Ico.2 ⟨le_rfl, step 0⟩⟩, d, fun T hT => ?_⟩
  · have hlo := card_nsmul_le_sum (B (i + 1)) (s ·) 1 fun j _ => hq j
    have hhi := sum_le_sum_of_subset (f := s) (show B i ⊆ range (g s (i + 1)) from
      fun j hj => mem_range.2 (mem_Ico.1 hj).2)
    rw [show (B (i + 1)).card = (∑ j ∈ range (g s (i + 1)), s j) + 1 by
      simp [B, Nat.card_Ico, g]; omega, smul_eq_mul] at hlo
    omega
  · obtain ⟨t, ht⟩ := hT
    have hne : (T.biUnion B).Nonempty :=
      ⟨g s t, mem_biUnion.2 ⟨t, ht, mem_Ico.2 ⟨le_rfl, step t⟩⟩⟩
    have hit := (hs (FS.finsetSum s _ hne)).2
    rwa [sum_biUnion fun i _ j _ hij => (lt_or_gt_of_ne hij).elim hdisj fun h => (hdisj h).symm] at hit
