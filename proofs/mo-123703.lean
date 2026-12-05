import OMAStatements.S_mo_123703
import Mathlib

open OMA.S_mo_123703

namespace OMA.S_mo_123703.Aux

/-- all partitions of `n` with parts `≤ m`, with fuel `k ≥ n` -/
def G : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | k + 1, n, m => if n = 0 then [[]] else
      (List.range' 1 (min n m)).flatMap (fun a => (G k (n - a) a).map (a :: ·))

theorem G_complete : ∀ (k n m : ℕ) (l : List ℕ), n ≤ k → (∀ x ∈ l, 0 < x ∧ x ≤ m) →
    l.Pairwise (· ≥ ·) → l.sum = n → l ∈ G k n m := by
  intro k
  induction k with
  | zero =>
    intro n m l hn hl _ hs
    have hn0 : n = 0 := by omega
    subst hn0
    cases l with
    | nil => simp [G]
    | cons a t =>
      have := (hl a (by simp)).1
      simp at hs; omega
  | succ k ih =>
    intro n m l hn hl hp hs
    cases l with
    | nil =>
      simp at hs; subst hs; simp [G]
    | cons a t =>
      have ha := hl a (by simp)
      have hn0 : n ≠ 0 := by simp at hs; omega
      simp only [G, hn0, if_false, List.mem_flatMap, List.mem_map, List.mem_range']
      refine ⟨a, ⟨a - 1, ?_, ?_⟩, t, ?_, rfl⟩
      · have : a ≤ n := by simp at hs; omega
        omega
      · omega
      · apply ih
        · simp at hs; omega
        · intro x hx
          have := hl x (by simp [hx])
          have h2 := (List.pairwise_cons.mp hp).1 x hx
          exact ⟨this.1, h2⟩
        · exact (List.pairwise_cons.mp hp).2
        · simp at hs; omega

theorem all_of (n : ℕ) (P : List ℕ → Prop) (h : ∀ l ∈ G n n n, P l) :
    ∀ l : List ℕ, IsPart n l → P l := by
  rintro l ⟨h1, h2, h3⟩
  apply h
  apply G_complete n n n l le_rfl _ h2 h3
  intro x hx
  refine ⟨h1 x hx, ?_⟩
  have := List.single_le_sum (l := l) (fun y _ => Nat.zero_le y) x hx
  omega

end OMA.S_mo_123703.Aux

theorem OMA.solution : type_of% @OMA.S_mo_123703.main := by
  intro n hn
  obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;>
  · apply OMA.S_mo_123703.Aux.all_of
    decide +kernel
