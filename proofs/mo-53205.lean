import OMAStatements.S_mo_53205

-- MathOverflow 53205. Count partitions by whether they contain the least
-- allowed part. Removing one copy leaves the same lower bound on the parts.

namespace OMA.PrimePartitions

open OMA.S_mo_53205

abbrev Allowed (a : ℕ) : Prop := a = 1 ∨ a.Prime

abbrev Tail (n : ℕ) (k : ℕ+) :=
  {p : Nat.Partition n // ∀ a ∈ p.parts, (k : ℕ) ≤ a ∧ Allowed a}

lemma next_gt (k : ℕ+) : (k : ℕ) < (nextprime k : ℕ) :=
  (Nat.find_spec (Nat.exists_infinite_primes ((k : ℕ) + 1))).1

lemma next_prime (k : ℕ+) : Nat.Prime (nextprime k : ℕ) :=
  (Nat.find_spec (Nat.exists_infinite_primes ((k : ℕ) + 1))).2

lemma next_le {k : ℕ+} {a : ℕ} (hk : (k : ℕ) < a) (ha : a.Prime) :
    (nextprime k : ℕ) ≤ a :=
  Nat.find_min' (Nat.exists_infinite_primes ((k : ℕ) + 1)) ⟨hk, ha⟩

def skip (n : ℕ) (k : ℕ+) :
    {p : Tail n k // (k : ℕ) ∉ p.val.parts} ≃ Tail n (nextprime k) where
  toFun p := ⟨p.val.val, by
    intro a ha
    obtain ⟨le, allowed⟩ := p.val.property a ha
    have ne : (k : ℕ) ≠ a := fun e => p.property (e ▸ ha)
    refine ⟨next_le (lt_of_le_of_ne le ne) ?_, allowed⟩
    rcases allowed with h | h
    · have := k.pos
      omega
    · exact h⟩
  invFun q := ⟨⟨q.val, fun a ha =>
      ⟨(next_gt k).le.trans (q.property a ha).1, (q.property a ha).2⟩⟩, by
    intro hk
    exact (Nat.not_le_of_lt (next_gt k)) (q.property _ hk).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def removePart (n : ℕ) (k : ℕ+) (hle : (k : ℕ) ≤ n) (hk : Allowed k) :
    {p : Tail n k // (k : ℕ) ∈ p.val.parts} ≃ Tail (n - k) k where
  toFun p := ⟨⟨p.val.val.parts.erase k, fun hi =>
      p.val.val.parts_pos (Multiset.mem_of_mem_erase hi), by
    have hs := congrArg Multiset.sum (Multiset.cons_erase p.property)
    rw [Multiset.sum_cons, p.val.val.parts_sum] at hs
    omega⟩, fun a ha => p.val.property a (Multiset.mem_of_mem_erase ha)⟩
  invFun q := ⟨⟨⟨(k : ℕ) ::ₘ q.val.parts, by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | h
    · exact k.pos
    · exact q.val.parts_pos h
    , by rw [Multiset.sum_cons, q.val.parts_sum]; omega⟩, by
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | h
    · exact ⟨le_rfl, hk⟩
    · exact q.property a h⟩, Multiset.mem_cons_self ..⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Nat.Partition.ext
    exact Multiset.cons_erase p.property
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    exact Multiset.erase_cons_head ..

lemma card_split (n : ℕ) (k : ℕ+) (hle : (k : ℕ) ≤ n) (hk : Allowed k) :
    Nat.card (Tail n k) = Nat.card (Tail n (nextprime k)) + Nat.card (Tail (n-k) k) := by
  classical
  let e := Equiv.sumCompl (fun p : Tail n k => (k : ℕ) ∈ p.val.parts)
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_congr (removePart n k hle hk),
    Nat.card_congr (skip n k), Nat.add_comm]

lemma card_above (n : ℕ) (k : ℕ+) (hn : 0 < n) (h : n < (k : ℕ)) :
    Nat.card (Tail n k) = 0 := by
  have : IsEmpty (Tail n k) := ⟨fun p => by
    have emp : p.val.parts = 0 := Multiset.eq_zero_of_forall_notMem fun a ha =>
      (Nat.not_le_of_lt h) ((p.property a ha).1.trans (Nat.Partition.le_of_mem_parts ha))
    have := p.val.parts_sum
    simp [emp] at this
    omega⟩
  simp

lemma card_zero (k : ℕ+) : Nat.card (Tail 0 k) = 1 := by
  have : Nonempty (Tail 0 k) := ⟨⟨default, by simp⟩⟩
  exact Nat.card_unique

lemma card_self (k : ℕ+) (hk : Allowed k) : Nat.card (Tail k k) = 1 := by
  rw [card_split _ k le_rfl hk, card_above _ _ k.pos (next_gt k), Nat.sub_self, card_zero, Nat.zero_add]

theorem count (n : ℕ) (k : ℕ+) (hn : 0 < n) (hk : Allowed k) :
    f n k = Nat.card (Tail n k) := by
  induction hm : 2*n - k.val using Nat.strong_induction_on generalizing n k with
  | h m ih =>
    rw [f]
    split
    · rename_i h
      have hn' : n = 1 := by exact_mod_cast h.1
      subst n
      obtain ⟨_, rfl⟩ := h
      exact (card_self 1 (Or.inl rfl)).symm
    · split
      · rename_i h
        exact (card_above n k hn (by omega)).symm
      · split
        · rename_i h
          have e : n = k.val := by omega
          subst n
          exact (card_self k hk).symm
        · rename_i h
          have hlt : k.val < n := by omega
          have hnext := next_gt k
          have hpos := k.pos
          rw [card_split n k hlt.le hk, ← Nat.cast_sub hlt.le]
          congr 1
          · apply ih (2*n - (nextprime k).val) (by omega) n (nextprime k) hn
              (Or.inr (next_prime k)) rfl
          · apply ih (2*(n-k.val) - k.val) (by omega) (n-k.val) k (by omega) hk rfl

end OMA.PrimePartitions

theorem OMA.solution : type_of% @OMA.S_mo_53205.main := by
  intro n hn
  classical
  rw [OMA.PrimePartitions.count n 1 hn (Or.inl rfl), Nat.card_eq_fintype_card]
  apply Fintype.card_of_subtype
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i hi => ⟨p.parts_pos hi, h i hi⟩, fun h i hi => (h i hi).2⟩
