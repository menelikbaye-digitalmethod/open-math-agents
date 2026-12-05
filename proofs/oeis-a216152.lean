import OMAStatements.S_oeis_a216152
import Mathlib

/-!
Disproof of the conjecture in OEIS A216152 that every term is a highly totient number
and a product of distinct factorials.

The 30th nonprime number is 44, so a(30) = A205957(44) = Product_{p <= 44} floor(44/p)!,
which equals N = 1638515099041226757184293800666726400000000. This N is not a product
of distinct factorials:
* if N = Product_{k in S} k!, the factors with k < 2 are 1 and can be dropped;
* every remaining k is at most 22, since otherwise 23 divides k!, hence N, which it does not;
* `ok x m` decides whether x is such a product with all k in [2, m] (try m! or skip m),
  `ok_prod` shows it is complete, and `ok N 22 = false` is checked by `decide`.
-/

namespace OMA.A216152Disproof

open Nat OMA.S_oeis_a216152

/-- `ok x m = true` iff x is a product of distinct factorials k! with 2 ≤ k ≤ m. -/
def ok : ℕ → ℕ → Bool
  | x, 0 => x == 1
  | x, 1 => x == 1
  | x, m + 2 => (x % (m + 2)! == 0 && ok (x / (m + 2)!) (m + 1)) || ok x (m + 1)

/-- Completeness of `ok`. -/
theorem ok_prod : ∀ (m : ℕ) (S : Finset ℕ), (∀ k ∈ S, 2 ≤ k ∧ k ≤ m) →
    ok (∏ k ∈ S, k !) m = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hS
    match m, ih with
    | 0, _ =>
      have : S = ∅ := Finset.eq_empty_of_forall_notMem (fun k hk => by have := hS k hk; omega)
      subst this; simp [ok]
    | 1, _ =>
      have : S = ∅ := Finset.eq_empty_of_forall_notMem (fun k hk => by have := hS k hk; omega)
      subst this; simp [ok]
    | m + 2, ih =>
      simp only [ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      by_cases hm : m + 2 ∈ S
      · left
        have hsplit := Finset.mul_prod_erase S (fun k => k !) hm
        have hpos : 0 < (m + 2)! := Nat.factorial_pos _
        refine ⟨?_, ?_⟩
        · rw [← hsplit]; exact Nat.mul_mod_right _ _
        · rw [← hsplit, Nat.mul_div_cancel_left _ hpos]
          apply ih (m + 1) (by omega)
          intro k hk
          have hk' := Finset.mem_of_mem_erase hk
          have hne := Finset.ne_of_mem_erase hk
          have := hS k hk'
          omega
      · right
        apply ih (m + 1) (by omega)
        intro k hk
        have := hS k hk
        have : k ≠ m + 2 := fun h => hm (h ▸ hk)
        omega

theorem nth44 : A018252 30 = 44 := by
  have h : Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) (Nat.count (fun k => 0 < k ∧ ¬ k.Prime) 44) = 44 :=
    Nat.nth_count (p := fun k => 0 < k ∧ ¬ k.Prime) (by decide)
  rw [show Nat.count (fun k => 0 < k ∧ ¬ k.Prime) 44 = 29 by decide] at h
  unfold A018252
  exact h

theorem a30 : a 30 = 1638515099041226757184293800666726400000000 := by
  unfold a
  rw [nth44]
  decide

theorem not_prod : ¬ IsProdDistinctFactorials (a 30) := by
  rintro ⟨S, hS⟩
  rw [a30] at hS
  have hfilter : ∏ k ∈ S.filter (fun k => 2 ≤ k), k ! = ∏ k ∈ S, k ! := by
    apply Finset.prod_filter_of_ne
    intro k _ hk
    by_contra h
    apply hk
    interval_cases k <;> rfl
  have hbound : ∀ k ∈ S.filter (fun k => 2 ≤ k), 2 ≤ k ∧ k ≤ 22 := by
    intro k hk
    rw [Finset.mem_filter] at hk
    refine ⟨hk.2, ?_⟩
    by_contra h
    have h1 : 23 ∣ k ! := Nat.dvd_factorial (by norm_num) (by omega)
    have h2 : k ! ∣ ∏ k ∈ S, k ! := Finset.dvd_prod_of_mem _ hk.1
    rw [hS] at h2
    have h3 := dvd_trans h1 h2
    revert h3
    decide
  have := ok_prod 22 _ hbound
  rw [hfilter, hS] at this
  revert this
  decide

end OMA.A216152Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a216152.main) := by
  intro h
  exact OMA.A216152Disproof.not_prod (h 30 (by norm_num)).2
