import OMAStatements.S_oeis_a145879
import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Order.Fin.Tuple

open Finset Polynomial
open scoped BigOperators
noncomputable section
namespace Kurkov

open OMA.S_oeis_a145879

def cons {n : ℕ} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr e).trans (finSuccEquiv' p).symm)

@[simp] theorem cons_zero {n} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    cons p e 0 = p := by simp [cons]
@[simp] theorem cons_succ {n} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    cons p e i.succ = p.succAbove (e i) := by simp [cons]

def consEquiv (n : ℕ) : (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun v => cons v.1 v.2) <| (Fintype.bijective_iff_injective_and_card _).2 <| by
    constructor
    · rintro ⟨p,e⟩ ⟨q,f⟩ h
      have h0 := DFunLike.congr_fun h 0
      simp only [cons_zero] at h0
      subst q
      refine Prod.ext rfl (Equiv.ext fun i => ?_)
      have hi := DFunLike.congr_fun h i.succ
      simpa using hi
    · simp [Fintype.card_perm, Nat.factorial_succ]

def midAt {n} (q : ℕ) (e : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ((e i).val < q ∨ ∃ j < i, e i < e j) ∧ ∃ k, i < k ∧ e k < e i

def count {n} (q : ℕ) (e : Equiv.Perm (Fin n)) : ℕ := by
  classical exact ∑ i, if midAt q e i then 1 else 0

private theorem before {n} (q : ℕ) (p : Fin (n+1)) (x : Fin n) :
    (p.succAbove x).val < q ∨ p.succAbove x < p ↔ x.val < max (q-1) p.val := by
  by_cases hx : x.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
    change (x.val < q ∨ x.val < p.val) ↔ _
    change x.val < p.val at hx
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hx)]
    change (x.val + 1 < q ∨ x.val + 1 < p.val) ↔ _
    change ¬x.val < p.val at hx
    omega

private theorem mid_succ {n} (q : ℕ) (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    midAt q (cons p e) i.succ ↔ midAt (max (q-1) p.val) e i := by
  unfold midAt
  simp only [cons_succ]
  constructor
  · rintro ⟨h, k, hk, hki⟩
    constructor
    · rcases h with h|⟨j,hj,hji⟩
      · exact Or.inl ((before q p (e i)).1 (Or.inl h))
      · cases j using Fin.cases with
        | zero => exact Or.inl ((before q p (e i)).1 (Or.inr (by simpa using hji)))
        | succ j =>
          refine Or.inr ⟨j, by simpa using hj, ?_⟩
          exact (Fin.strictMono_succAbove p).lt_iff_lt.mp (by simpa using hji)
    · cases k using Fin.cases with
      | zero => simp at hk
      | succ k =>
        exact ⟨k, by simpa using hk, (Fin.strictMono_succAbove p).lt_iff_lt.mp (by simpa using hki)⟩
  · rintro ⟨h,k,hk,hki⟩
    constructor
    · rcases h with h|⟨j,hj,hji⟩
      · rcases (before q p (e i)).2 h with h|h
        · exact Or.inl h
        · exact Or.inr ⟨0, Fin.succ_pos _, by simpa using h⟩
      · exact Or.inr ⟨j.succ, by simpa using hj, by simpa using (Fin.strictMono_succAbove p hji)⟩
    · exact ⟨k.succ, by simpa using hk, by simpa using (Fin.strictMono_succAbove p hki)⟩

private theorem mid_zero {n} (q : ℕ) (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    midAt q (cons p e) 0 ↔ 0 < p.val ∧ p.val < q := by
  simp only [midAt, cons_zero, not_lt_zero, false_and, exists_const, or_false]
  constructor
  · rintro ⟨hl,k,_,hk⟩
    exact ⟨by exact lt_of_le_of_lt (Nat.zero_le _) hk,hl⟩
  · rintro ⟨hp,hq⟩
    refine ⟨hq, (cons p e).symm 0, ?_, ?_⟩
    · by_contra! hn
      have h0 := le_antisymm hn (Fin.zero_le _)
      have he := congrArg (cons p e) h0
      simp only [Equiv.apply_symm_apply, cons_zero] at he
      have hz : p.val = 0 := congrArg Fin.val he.symm
      omega
    · simpa using hp

theorem count_cons {n} (q : ℕ) (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    count q (cons p e) = (if 0 < p.val ∧ p.val < q then 1 else 0) + count (max (q-1) p.val) e := by
  classical
  simp only [count, Fin.sum_univ_succ, mid_zero,mid_succ]

abbrev P := Polynomial ℕ

def total (n q : ℕ) : P := ∑ e : Equiv.Perm (Fin n), X ^ count q e

private def weight (q p : ℕ) : P := if 0 < p ∧ p < q then X else 1

private theorem total_succ (n q : ℕ) :
    total (n+1) q = ∑ p ∈ range (n+1), weight q p * total n (max (q-1) p) := by
  classical
  unfold total
  rw [← (consEquiv n).sum_comp]
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change X ^ count q (cons p e) = _
  rw [count_cons, pow_add]
  by_cases h : 0 < p.val ∧ p.val < q <;> simp [weight, h]

private theorem sum_cut (m k : ℕ) (hk : k ≤ m) (f : ℕ → P) :
    (∑ i ∈ range m, if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add]
  simp [Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi) :
    ∀ i ∈ range k, (if i < k then f i else 0) = f i)]

private theorem low (n q : ℕ) (hq : q ≤ n+1) (f : ℕ → P) :
    (∑ p ∈ range (n+1), if p < q then weight q p * f (q-1) else 0) =
      (if q = 0 then 0 else (1 + (q-1 : ℕ) * (X : P)) * f (q-1)) := by
  rw [sum_cut _ _ hq]
  cases q with
  | zero => simp
  | succ q =>
    simp only [Nat.succ_sub_one, Nat.add_one_ne_zero, if_false, sum_range_succ']
    have eq : (∑ i ∈ range q, weight (q+1) (i+1) * f q) =
        ∑ _i ∈ range q, X * f q := by
      refine sum_congr rfl fun i hi => ?_
      simp [weight, mem_range.mp hi]
    rw [eq]
    simp [weight, nsmul_eq_mul]
    ring

private def step (f : ℕ → P) (p : ℕ) : P :=
  (1 + p * (X : P)) * f (p+1) + ∑ j ∈ range (p+1), f j

private theorem transpose (n : ℕ) (f g : ℕ → P) :
    (∑ q ∈ range (n+2), f q * ∑ p ∈ range (n+1), weight q p * g (max (q-1) p)) =
    ∑ p ∈ range (n+1), step f p * g p := by
  have split (q p : ℕ) : weight q p * g (max (q-1) p) =
      (if p < q then weight q p * g (q-1) else 0) +
      (if q < p+1 then g p else 0) := by
    by_cases h : p < q
    · have hm : p ≤ q-1 := by omega
      have hn : ¬q < p+1 := by omega
      simp [h,hn, max_eq_left hm]
    · have hm : q-1 ≤ p := by omega
      have hn : q < p+1 := by omega
      simp [h,hn,max_eq_right hm,weight]
  simp_rw [split, sum_add_distrib, mul_add]
  rw [sum_add_distrib]
  have l : (∑ q ∈ range (n+2), f q * ∑ p ∈ range (n+1),
          if p < q then weight q p * g (q-1) else 0) =
      ∑ p ∈ range (n+1), (1 + p * (X : P)) * f (p+1) * g p := by
    rw [sum_range_succ']
    simp only [Nat.not_lt_zero, if_false, sum_const_zero, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [low _ _ (by have := mem_range.mp hi; omega)]
    simp
    ring
  rw [l]
  have r : (∑ q ∈ range (n+2), f q * ∑ p ∈ range (n+1), if q < p+1 then g p else 0) =
      ∑ p ∈ range (n+1), (∑ j ∈ range (p+1), f j) * g p := by
    simp_rw [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_cut _ _ (by have := mem_range.mp hp; omega), Finset.sum_mul]
  rw [r, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [step, add_mul]

private def pair (n : ℕ) (f : ℕ → P) : P := ∑ q ∈ range (n+1), f q * total n q

private theorem pair_step (n : ℕ) (f : ℕ → P) : pair (n+1) f = pair n (step f) := by
  simpa only [pair,total_succ] using transpose n f (total n)

private theorem pair_R (n h : ℕ) : pair n (R h) = R (n+h) 0 := by
  induction n generalizing h with
  | zero => simp [pair,total,count]
  | succ n ih =>
    rw [pair_step]
    change pair n (R (h+1)) = _
    rw [ih]
    rw [show n+(h+1) = n+1+h by omega]

theorem kurkov_polynomial (n : ℕ) :
    total (n+1) 0 = R n 0 := by
  rw [total_succ]
  simpa [weight,pair,R] using pair_R n 0

/-- Kurkov's conjectured coefficient computes the number of actual permutations
with exactly k positions that admit a larger earlier and a smaller later entry. -/
theorem kurkov (n k : ℕ) :
    (Finset.univ.filter (fun e : Equiv.Perm (Fin (n+1)) =>
      (Finset.univ.filter (fun i : Fin (n+1) =>
        (∃ j < i, e i < e j) ∧ (∃ l, i < l ∧ e l < e i))).card = k)).card =
      (R n 0).coeff k := by
  classical
  rw [← kurkov_polynomial, total, finsetSum_coeff]
  simp only [coeff_X_pow]
  have hc (e : Equiv.Perm (Fin (n+1))) :
      count 0 e = (univ.filter (fun i : Fin (n+1) =>
          (∃ j < i, e i < e j) ∧ (∃ l, i < l ∧ e l < e i))).card := by
    simp only [count, midAt, Nat.not_lt_zero, false_or, Finset.card_filter]
  simp only [hc, Finset.card_filter, eq_comm]


end Kurkov


/-- The coefficient identity for every positive permutation size. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a145879.main := by
  intro n k
  exact Kurkov.kurkov n k
