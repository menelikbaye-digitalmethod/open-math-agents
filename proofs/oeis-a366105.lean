import OMAStatements.S_oeis_a366105

-- Problem: A366105 (n-th partition of n in graded reverse lex order)
-- Credit: @jeanibarz

namespace A366105Aux
open OMA.S_oeis_a366105
open Classical

def lift (n j : ℕ) (h : 2 * j ≤ n) (hn : 0 < n) (Q : Nat.Partition j) : Nat.Partition n where
  parts := (n - j) ::ₘ Q.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · omega
    · exact Q.parts_pos hi
  parts_sum := by rw [Multiset.sum_cons, Q.parts_sum]; omega

theorem parts_le {j : ℕ} (Q : Nat.Partition j) {b : ℕ} (hb : b ∈ Q.parts) : b ≤ j := by
  have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) b hb
  rwa [Q.parts_sum] at this

theorem key_lift (n j : ℕ) (h : 2 * j ≤ n) (hn : 0 < n) (Q : Nat.Partition j) :
    key (lift n j h hn Q) = (n - j) :: key Q := by
  unfold key lift
  exact Multiset.sort_cons _ _ _ (fun b hb => by have := parts_le Q hb; simp only [ge_iff_le]; omega)

theorem key_inj {n : ℕ} {P Q : Nat.Partition n} (h : key P = key Q) : P = Q := by
  apply Nat.Partition.ext
  rw [← Multiset.sort_eq P.parts (· ≥ ·), ← Multiset.sort_eq Q.parts (· ≥ ·)]
  exact congrArg _ h

theorem key_coe {n : ℕ} (P : Nat.Partition n) : (↑(key P) : Multiset ℕ) = P.parts :=
  Multiset.sort_eq P.parts (· ≥ ·)

theorem key_ne_nil {n : ℕ} (hn : 0 < n) (P : Nat.Partition n) : key P ≠ [] := by
  intro h
  have h1 := key_coe P
  rw [h] at h1
  have h2 := P.parts_sum
  rw [← h1] at h2
  simp at h2
  omega

def hd {n : ℕ} (R : Nat.Partition n) : ℕ := (key R).headD 0
def tl {n : ℕ} (R : Nat.Partition n) : List ℕ := (key R).tail

theorem key_eq {n : ℕ} (hn : 0 < n) (R : Nat.Partition n) : key R = hd R :: tl R := by
  have := key_ne_nil hn R
  unfold hd tl
  cases h : key R with
  | nil => exact absurd h this
  | cons x xs => rfl

theorem hd_le {n : ℕ} (hn : 0 < n) (R : Nat.Partition n) : hd R ≤ n := by
  have h1 : hd R ∈ R.parts := by
    rw [← key_coe R, key_eq hn R]; simp
  exact parts_le R h1

theorem hd_lift (n j : ℕ) (h : 2 * j ≤ n) (hn : 0 < n) (Q : Nat.Partition j) :
    hd (lift n j h hn Q) = n - j ∧ tl (lift n j h hn Q) = key Q := by
  have := key_lift n j h hn Q
  unfold hd tl
  rw [this]; simp

theorem exists_lift (n j : ℕ) (h : 2 * j ≤ n) (hn : 0 < n) (R : Nat.Partition n)
    (hR : hd R = n - j) : ∃ Q : Nat.Partition j, lift n j h hn Q = R ∧ key Q = tl R := by
  have hk := key_eq hn R
  have hpw : List.Pairwise (· ≥ ·) (key R) := Multiset.pairwise_sort _ _
  rw [hk] at hpw
  have hpw' : List.Pairwise (· ≥ ·) (tl R) := (List.pairwise_cons.1 hpw).2
  have hcoe := key_coe R
  rw [hk] at hcoe
  have hsum : (tl R).sum = j := by
    have h2 := R.parts_sum
    rw [← hcoe] at h2
    simp at h2
    omega
  let Q : Nat.Partition j :=
    { parts := (↑(tl R) : Multiset ℕ)
      parts_pos := by
        intro i hi
        apply R.parts_pos
        rw [← hcoe]
        simp only [Multiset.mem_coe] at hi ⊢
        exact List.mem_cons_of_mem _ hi
      parts_sum := by simpa using hsum }
  have hkQ : key Q = tl R := by
    have hp1 : List.Pairwise (· ≥ ·) (key Q) := Multiset.pairwise_sort _ _
    have hperm : (key Q).Perm (tl R) := by
      rw [← Multiset.coe_eq_coe, key_coe Q]
    exact List.Perm.eq_of_pairwise' hp1 hpw' hperm
  refine ⟨Q, ?_, hkQ⟩
  apply key_inj
  rw [key_lift, hkQ, hk, hR]

theorem card_fiber (n j : ℕ) (h : 2 * j ≤ n) (hn : 0 < n) (φ : List ℕ → Prop) :
    (Finset.univ.filter fun R : Nat.Partition n => hd R = n - j ∧ φ (tl R)).card =
      (Finset.univ.filter fun Q : Nat.Partition j => φ (key Q)).card := by
  symm
  apply Finset.card_bij (fun Q _ => lift n j h hn Q)
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
    obtain ⟨h1, h2⟩ := hd_lift n j h hn Q
    rw [h1, h2]; exact ⟨rfl, hQ⟩
  · intro Q1 _ Q2 _ hQ
    have := congrArg tl hQ
    rw [(hd_lift n j h hn Q1).2, (hd_lift n j h hn Q2).2] at this
    exact key_inj this
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR
    obtain ⟨Q, hQ1, hQ2⟩ := exists_lift n j h hn R hR.1
    refine ⟨Q, ?_, hQ1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hQ2]; exact hR.2

end A366105Aux
namespace A366105Aux
open OMA.S_oeis_a366105
open Classical

noncomputable def rank (n : ℕ) (P : Nat.Partition n) : ℕ :=
  (Finset.univ.filter fun Q : Nat.Partition n => key P < key Q).card

noncomputable def S (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, Fintype.card (Nat.Partition j)

theorem rank_anti {n : ℕ} {P Q : Nat.Partition n} (h : key P < key Q) : rank n Q < rank n P := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨Q, ?_, ?_⟩
    · simp [h]
    · simp
  · intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    exact lt_trans h hR

theorem rank_inj {n : ℕ} {P Q : Nat.Partition n} (h : rank n P = rank n Q) : P = Q := by
  rcases lt_trichotomy (key P) (key Q) with h1 | h1 | h1
  · have := rank_anti h1; omega
  · exact key_inj h1
  · have := rank_anti h1; omega

theorem rank_lt_card {n : ℕ} (P : Nat.Partition n) : rank n P < Fintype.card (Nat.Partition n) := by
  unfold rank
  rw [← Finset.card_univ]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  exact ⟨P, Finset.mem_univ _, by simp⟩

theorem rank_surj {n : ℕ} {t : ℕ} (ht : t < Fintype.card (Nat.Partition n)) :
    ∃ P : Nat.Partition n, rank n P = t := by
  let g : Nat.Partition n → Fin (Fintype.card (Nat.Partition n)) := fun P => ⟨rank n P, rank_lt_card P⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun P Q h => rank_inj (by simpa [g] using h), by simp⟩
  obtain ⟨P, hP⟩ := hg.2 ⟨t, ht⟩
  exact ⟨P, by simpa [g] using congrArg Fin.val hP⟩

theorem rank_lift (n k : ℕ) (h : 2 * k ≤ n) (hn : 0 < n) (Q : Nat.Partition k) :
    rank n (lift n k h hn Q) = S k + rank k Q := by
  unfold rank
  have hmaps : Set.MapsTo (fun R : Nat.Partition n => n - hd R)
      ↑(Finset.univ.filter fun R : Nat.Partition n => key (lift n k h hn Q) < key R)
      ↑(Finset.range (k + 1)) := by
    intro R hR
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hR
    rw [key_lift, key_eq hn R, List.cons_lt_cons_iff] at hR
    simp only [Finset.coe_range, Set.mem_Iio]
    rcases hR with hR | ⟨hR, _⟩ <;> omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_range_succ]
  unfold S
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have := card_fiber n i (by omega) hn (fun _ => True)
    simp only [and_true, Finset.filter_true, Finset.card_univ] at this
    rw [← this]
    congr 1
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := hd_le hn R
    constructor
    · rintro ⟨_, h2⟩; omega
    · intro h2
      refine ⟨?_, by omega⟩
      rw [key_lift, key_eq hn R, List.cons_lt_cons_iff]
      left; omega
  · have := card_fiber n k h hn (fun l => key Q < l)
    convert this using 2
    case e'_3 => ext; simp
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hle := hd_le hn R
    constructor
    · rintro ⟨h1, h2⟩
      rw [key_lift, key_eq hn R, List.cons_lt_cons_iff] at h1
      rcases h1 with h1 | ⟨h1, h3⟩
      · omega
      · exact ⟨by omega, h3⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by omega⟩
      rw [key_lift, key_eq hn R, List.cons_lt_cons_iff]
      right; exact ⟨by omega, h2⟩

end A366105Aux
namespace A366105Aux
open OMA.S_oeis_a366105
open Classical

theorem card_pos' (j : ℕ) : 1 ≤ Fintype.card (Nat.Partition j) :=
  Fintype.card_pos_iff.2 ⟨Nat.Partition.indiscrete j⟩

theorem S_lt_card (n k : ℕ) (h : 2 * k ≤ n) (hn : 0 < n) : S k < Fintype.card (Nat.Partition n) := by
  have h1 := rank_lift n k h hn (Nat.Partition.indiscrete k)
  have h2 := rank_lt_card (lift n k h hn (Nat.Partition.indiscrete k))
  omega

theorem card_ge3 (j : ℕ) (hj : 4 ≤ j) : 3 ≤ Fintype.card (Nat.Partition j) := by
  have h := S_lt_card j 2 (by omega) (by omega)
  have e : S 2 = 2 := by unfold S; decide
  omega

theorem S_ge (k : ℕ) : k ≤ S k ∧ 3 * k ≤ S k + 8 := by
  induction k with
  | zero => simp [S]
  | succ k ih =>
    have e : S (k + 1) = S k + Fintype.card (Nat.Partition k) := by unfold S; rw [Finset.sum_range_succ]
    have h1 := card_pos' k
    by_cases hk : 4 ≤ k
    · have := card_ge3 k hk; omega
    · omega

theorem a_f_of_rank (n k : ℕ) (h : 2 * k ≤ n) (hn : 0 < n) (Q : Nat.Partition k)
    (hr : rank n (lift n k h hn Q) = n - 1) :
    a n = Q.parts.card + 1 ∧ f n = n - k := by
  have hset : nthPart n = {lift n k h hn Q} := by
    ext P
    simp only [nthPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hP
      exact rank_inj (by unfold rank at hr ⊢; rw [hP]; exact hr.symm)
    · rintro rfl
      exact hr
  unfold a f
  rw [hset]
  simp only [Finset.sum_singleton]
  constructor
  · simp [lift]
  · show (((n - k) ::ₘ Q.parts)).sup = n - k
    rw [Multiset.sup_cons]
    have : Q.parts.sup ≤ n - k := by
      apply Multiset.sup_le.2
      intro b hb
      have := parts_le Q hb
      omega
    simpa using this

end A366105Aux

open OMA.S_oeis_a366105 A366105Aux in
theorem part1 : ∀ m : ℕ, 1 < m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m} := by
  intro m hm
  apply Set.infinite_of_forall_exists_gt
  intro N
  set c := N + 8 with hc
  set k := (m - 1) * c with hk
  have hkc : c ≤ k := by rw [hk]; nlinarith [Nat.sub_pos_of_lt hm]
  let Q : Nat.Partition k :=
    { parts := Multiset.replicate (m - 1) c
      parts_pos := by
        intro i hi
        rw [Multiset.eq_of_mem_replicate hi]; omega
      parts_sum := by simp [hk] }
  have hS := S_ge k
  set n := S k + rank k Q + 1 with hn
  have h2k : 2 * k ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hr : rank n (lift n k h2k hn0 Q) = n - 1 := by
    rw [rank_lift]; omega
  have := a_f_of_rank n k h2k hn0 Q hr
  refine ⟨n, ⟨hn0, ?_⟩, by omega⟩
  rw [this.1]
  simp [Q]
  omega

open OMA.S_oeis_a366105 A366105Aux in
theorem part2 : ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ m → f (i + j) = f (i + 1) + (j - 1) := by
  intro m hm
  set K := m + 8 with hK
  have hKS := S_ge K
  have hcard : S K < Fintype.card (Nat.Partition (2 * K)) := S_lt_card (2 * K) K le_rfl (by omega)
  set k := 2 * K with hk
  have hSk := S_ge k
  have key : ∀ j : ℕ, 1 ≤ j → j ≤ m → f (S k + j) = S k + j - k := by
    intro j hj1 hjm
    obtain ⟨Q, hQ⟩ := rank_surj (n := k) (t := j - 1) (by omega)
    have h2k : 2 * k ≤ S k + j := by omega
    have hn0 : 0 < S k + j := by omega
    have hr : rank (S k + j) (lift (S k + j) k h2k hn0 Q) = S k + j - 1 := by
      rw [rank_lift]; omega
    exact (a_f_of_rank (S k + j) k h2k hn0 Q hr).2
  refine ⟨S k, fun j hj1 hjm => ?_⟩
  rw [key j hj1 hjm, key 1 le_rfl hm]
  omega

open OMA.S_oeis_a366105 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366105.main := by
  exact ⟨part1, part2⟩
