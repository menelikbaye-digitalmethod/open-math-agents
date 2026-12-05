import OMAStatements.S_oeis_a360635
import Mathlib

/-!
# OEIS A360635: the least k with p(k+1) - p(k) >= n takes every value except 2, 4 and 6

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let q(t) be the number of partitions of t with no part 1 and d(k) = p(k+1) - p(k). (1) Removing one
part 1 is a bijection from the partitions of k+1 that have a part 1 to the partitions of k, so d(k)
= q(k+1). (2) Adding 1 to the largest part is an injection from the partitions counted by q(t) into
those counted by q(t+1), with image the partitions whose largest part is not repeated; so q(t+1) >=
q(t), with strict inequality when some partition of t+1 without ones has a repeated largest part:
2+2+...+2 for even t+1 >= 4, and 3+3+3+2+...+2 for odd t+1 >= 9. Hence d(k) > d(k-1) for k >= 7. (3)
The first values d(0..7) are 0, 1, 1, 2, 2, 4, 4, 7, so d is nondecreasing and d(k) = d(k-1) exactly
for k = 2, 4, 6. (4) A number m >= 1 is the least k with d(k) >= n for some n iff d(m) > d(m-1)
(take n = d(m-1) + 1; conversely if d(m) = d(m-1) then m-1 already qualifies), and m = 0 is the
value for n = 0.
-/

open OMA.S_oeis_a360635

namespace OMA.A360635Proof

abbrev Q (n : ℕ) := {a : Nat.Partition n // 1 ∉ a.parts}

def q (n : ℕ) : ℕ := Fintype.card (Q n)

lemma recurrence (n : ℕ) : p (n + 1) = p n + q (n + 1) := by
  have hc : Fintype.card {a : Nat.Partition (n + 1) // 1 ∈ a.parts} = p n := by
    simpa [p] using Fintype.card_congr
      (Nat.Partition.partitionWithPartEquiv (n := n + 1) (a := 1) (by omega) (by omega))
  have hq := Fintype.card_subtype_compl (fun a : Nat.Partition (n + 1) => 1 ∈ a.parts)
  have hl := Fintype.card_subtype_le (fun a : Nat.Partition (n + 1) => 1 ∈ a.parts)
  change q (n + 1) = p (n + 1) - _ at hq
  rw [hc] at hq hl
  change p n ≤ p (n + 1) at hl
  omega

lemma qualifies (k n : ℕ) : p k + n ≤ p (k + 1) ↔ n ≤ q (k + 1) := by
  rw [recurrence]
  omega

lemma sup_mem (s : Multiset ℕ) (h : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | @cons a s ih =>
    by_cases hs : s = 0
    · subst s; simp
    · have hm := ih hs
      rw [Multiset.sup_cons]
      by_cases ha : a ≤ s.sup
      · simpa [max_eq_right ha] using Multiset.mem_cons_of_mem hm
      · simp [max_eq_left (by omega : s.sup ≤ a)]

lemma parts_ne_zero {n : ℕ} (hn : 0 < n) (a : Q n) : a.1.parts ≠ 0 := by
  intro h
  have := a.1.parts_sum
  simp [h] at this
  omega

lemma two_le_part {n : ℕ} (a : Q n) {i : ℕ} (hi : i ∈ a.1.parts) : 2 ≤ i := by
  have := a.1.parts_pos hi
  have : i ≠ 1 := by intro h; subst i; exact a.2 hi
  omega

lemma sup_ge_two {n : ℕ} (hn : 0 < n) (a : Q n) : 2 ≤ a.1.parts.sup :=
  two_le_part a (sup_mem _ (parts_ne_zero hn a))

def raise {n : ℕ} (hn : 0 < n) (a : Q n) : Q (n + 1) := by
  let M := a.1.parts.sup
  have hm : M ∈ a.1.parts := sup_mem _ (parts_ne_zero hn a)
  have hM : 2 ≤ M := two_le_part a hm
  refine ⟨⟨(M + 1) ::ₘ a.1.parts.erase M, ?_, ?_⟩, ?_⟩
  · intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · omega
    · exact a.1.parts_pos (Multiset.mem_of_mem_erase hi)
  · have hs := congrArg Multiset.sum (Multiset.cons_erase hm)
    simp only [Multiset.sum_cons, a.1.parts_sum] at hs ⊢
    omega
  · simp only [Multiset.mem_cons, not_or]
    exact ⟨by omega, fun h => a.2 (Multiset.mem_of_mem_erase h)⟩

lemma raise_sup {n : ℕ} (hn : 0 < n) (a : Q n) :
    (raise hn a).1.parts.sup = a.1.parts.sup + 1 := by
  change ((a.1.parts.sup + 1) ::ₘ a.1.parts.erase a.1.parts.sup).sup = _
  rw [Multiset.sup_cons]
  apply max_eq_left
  exact (Multiset.sup_mono (Multiset.erase_subset _ _)).trans (Nat.le_succ _)

lemma raise_erase {n : ℕ} (hn : 0 < n) (a : Q n) :
    (raise hn a).1.parts.erase ((raise hn a).1.parts.sup) =
      a.1.parts.erase a.1.parts.sup := by
  rw [raise_sup]
  exact Multiset.erase_cons_head _ _

lemma raise_injective {n : ℕ} (hn : 0 < n) : Function.Injective (raise hn) := by
  intro a b h
  have hs := congrArg (fun c : Q (n + 1) => c.1.parts.sup) h
  simp only [raise_sup] at hs
  have hm : a.1.parts.sup = b.1.parts.sup := by omega
  have he := congrArg (fun c : Q (n + 1) => c.1.parts.erase c.1.parts.sup) h
  simp only [raise_erase] at he
  apply Subtype.ext
  apply Nat.Partition.ext
  calc
    a.1.parts = a.1.parts.sup ::ₘ a.1.parts.erase a.1.parts.sup :=
      (Multiset.cons_erase (sup_mem _ (parts_ne_zero hn a))).symm
    _ = b.1.parts.sup ::ₘ b.1.parts.erase b.1.parts.sup := by rw [he, hm]
    _ = b.1.parts := Multiset.cons_erase (sup_mem _ (parts_ne_zero hn b))

lemma raise_unique {n : ℕ} (hn : 0 < n) (a : Q n) :
    (raise hn a).1.parts.sup ∉ (raise hn a).1.parts.erase (raise hn a).1.parts.sup := by
  rw [raise_erase, raise_sup]
  intro h
  have := Multiset.le_sup (Multiset.mem_of_mem_erase h)
  omega

lemma q_le {n : ℕ} (hn : 0 < n) : q n ≤ q (n + 1) :=
  Fintype.card_le_of_injective _ (raise_injective hn)

lemma q_lt_of_repeat {n : ℕ} (hn : 0 < n) (b : Q (n + 1))
    (hb : b.1.parts.sup ∈ b.1.parts.erase b.1.parts.sup) : q n < q (n + 1) := by
  apply Fintype.card_lt_of_injective_of_notMem (raise hn) (raise_injective hn) (b := b)
  rintro ⟨a, rfl⟩
  exact raise_unique hn a hb

lemma repeated_sup (a : ℕ) (r : Multiset ℕ) (hr : r.sup ≤ a) :
    (a ::ₘ a ::ₘ r).sup ∈ (a ::ₘ a ::ₘ r).erase (a ::ₘ a ::ₘ r).sup := by
  have hs : (a ::ₘ a ::ₘ r).sup = a := by
    simp only [Multiset.sup_cons]
    change max a (max a r.sup) = a
    rw [max_eq_left hr, max_self]
  rw [hs, Multiset.erase_cons_head]
  exact Multiset.mem_cons_self _ _

lemma q_strict_large {n : ℕ} (hn : 7 ≤ n) : q n < q (n + 1) := by
  by_cases he : (n + 1) % 2 = 0
  · let r := (n + 1 - 4) / 2
    have hsum : 4 + r * 2 = n + 1 := by dsimp [r]; omega
    let b : Q (n + 1) := ⟨⟨2 ::ₘ 2 ::ₘ Multiset.replicate r 2,
      by
        intro i hi
        simp only [Multiset.mem_cons, Multiset.mem_replicate] at hi
        omega,
      by simpa [← Nat.add_assoc] using hsum⟩, by simp [Multiset.mem_replicate]⟩
    apply q_lt_of_repeat (by omega) b
    dsimp only [b]
    apply repeated_sup
    apply Multiset.sup_le.mpr
    intro i hi
    simp only [Multiset.mem_replicate] at hi
    omega
  · let r := (n + 1 - 9) / 2
    have hsum : 9 + r * 2 = n + 1 := by dsimp [r]; omega
    let b : Q (n + 1) := ⟨⟨3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate r 2,
      by
        intro i hi
        simp only [Multiset.mem_cons, Multiset.mem_replicate] at hi
        omega,
      by simpa [← Nat.add_assoc] using hsum⟩, by simp [Multiset.mem_replicate]⟩
    apply q_lt_of_repeat (by omega) b
    dsimp only [b]
    apply repeated_sup
    apply Multiset.sup_le.mpr
    intro i hi
    simp only [Multiset.mem_cons, Multiset.mem_replicate] at hi
    omega

def enumParts : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | n + 1 => (Finset.range (n + 1)).biUnion fun i =>
      (enumParts (n - i)).image fun s => (i + 1) ::ₘ s
termination_by n => n

lemma mem_enumParts (n : ℕ) (s : Multiset ℕ) :
    s ∈ enumParts n ↔ s.sum = n ∧ ∀ i ∈ s, 0 < i := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero =>
      simp only [enumParts, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hs, hp⟩
        apply Multiset.eq_zero_of_forall_notMem
        intro i hi
        have := Multiset.le_sum_of_mem hi
        have := hp i hi
        omega
    | succ n =>
      rw [enumParts]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, r, hr, rfl⟩
        obtain ⟨hs, hp⟩ := (ih (n - i) (by omega) r).mp hr
        constructor
        · simp only [Multiset.sum_cons]; omega
        · intro j hj
          rcases Multiset.mem_cons.mp hj with rfl | hj
          · omega
          · exact hp j hj
      · rintro ⟨hs, hp⟩
        have hne : s ≠ 0 := by intro h; simp [h] at hs
        obtain ⟨a, ha⟩ : ∃ a, a ∈ s := ⟨s.sup, sup_mem s hne⟩
        obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
        have ha := hp a (Multiset.mem_cons_self _ _)
        have hsum : a + r.sum = n + 1 := by simpa using hs
        refine ⟨a - 1, by omega, r, ?_, by congr 1; omega⟩
        apply (ih (n - (a - 1)) (by omega) r).mpr
        exact ⟨by omega, fun i hi => hp i (Multiset.mem_cons_of_mem hi)⟩

lemma q_enum (n : ℕ) : q n = ((enumParts n).filter fun s => 1 ∉ s).card := by
  let e : Q n ≃ ↥((enumParts n).filter fun s => 1 ∉ s) :=
    { toFun := fun a => ⟨a.1.parts, Finset.mem_filter.mpr
        ⟨(mem_enumParts _ _).mpr ⟨a.1.parts_sum, fun _ h => a.1.parts_pos h⟩, a.2⟩⟩
      invFun := fun s => ⟨⟨s.1,
        fun h => ((mem_enumParts _ _).mp (Finset.mem_filter.mp s.2).1).2 _ h,
        ((mem_enumParts _ _).mp (Finset.mem_filter.mp s.2).1).1⟩,
        (Finset.mem_filter.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

set_option maxHeartbeats 1000000 in
lemma q_small : q 1 = 0 ∧ q 2 = 1 ∧ q 3 = 1 ∧ q 4 = 2 ∧
    q 5 = 2 ∧ q 6 = 4 ∧ q 7 = 4 ∧ q 8 = 7 := by
  simp only [q_enum]
  decide +kernel

lemma difference_mono : Monotone (fun k => q (k + 1)) := by
  apply monotone_nat_of_le_succ
  intro k
  exact q_le (by omega)

lemma strict_step (m : ℕ) (hm : 0 < m) :
    q m < q (m + 1) ↔ m ≠ 2 ∧ m ≠ 4 ∧ m ≠ 6 := by
  by_cases h : 7 ≤ m
  · constructor
    · intro _; omega
    · intro _; exact q_strict_large h
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := q_small
    interval_cases m <;> norm_num [h1, h2, h3, h4, h5, h6, h7, h8]

lemma flat_step (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 6) : q (m + 1) = q m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := q_small
  rcases hm with rfl | rfl | rfl <;> norm_num [h1, h2, h3, h4, h5, h6, h7, h8]

end OMA.A360635Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a360635.main := by
  intro m
  constructor
  · rintro ⟨n, hm, hmin⟩
    have hb := (OMA.A360635Proof.qualifies m n).mp hm
    by_contra h
    have hbad : m = 2 ∨ m = 4 ∨ m = 6 := by omega
    have hflat := OMA.A360635Proof.flat_step m hbad
    have hmpos : 0 < m := by omega
    have hprev : p (m - 1) + n ≤ p (m - 1 + 1) := by
      apply (OMA.A360635Proof.qualifies _ _).mpr
      simpa [Nat.sub_add_cancel hmpos] using hflat ▸ hb
    have := hmin hprev
    omega
  · intro hm
    by_cases hz : m = 0
    · subst m
      refine ⟨0, ?_, ?_⟩
      · exact (OMA.A360635Proof.qualifies _ _).mpr (Nat.zero_le _)
      · intro k _; exact Nat.zero_le _
    · have hpos : 0 < m := by omega
      have hstrict := (OMA.A360635Proof.strict_step m hpos).mpr hm
      refine ⟨OMA.A360635Proof.q m + 1, ?_, ?_⟩
      · exact (OMA.A360635Proof.qualifies _ _).mpr hstrict
      · intro k hk
        have hk' := (OMA.A360635Proof.qualifies _ _).mp hk
        by_contra hkm
        have hle : k ≤ m - 1 := by omega
        have hq : OMA.A360635Proof.q (k + 1) ≤ OMA.A360635Proof.q (m - 1 + 1) :=
          OMA.A360635Proof.difference_mono hle
        have he : m - 1 + 1 = m := by omega
        rw [he] at hq
        omega
