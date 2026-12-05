import OMAStatements.S_oeis_a242258

open OMA.S_oeis_a242258 Multiset

lemma E {n} (P : Nat.Partition (n + 1)) : ∃ k, k ∈ P.parts :=
  exists_mem_of_ne_zero fun h => by simpa [h] using P.parts_sum

def F {n} (P : Nat.Partition (n + 1)) : Nat.Partition n × Bool :=
  have := P.parts_sum
  if h : 1 ∈ P.parts then (⟨P.parts.erase 1, by grind [→ mem_of_mem_erase], by grind [sum_erase]⟩, true)
  else (⟨(Nat.find (E P) - 1) ::ₘ P.parts.erase (Nat.find (E P)), by grind [→ mem_of_mem_erase], by grind [sum_cons, sum_erase]⟩, false)

lemma I (n) : Function.Injective (@F n) := by
  intro P Q h
  have := @Nat.find_min' _ _ (E P)
  have := @Nat.find_min' _ _ (E Q)
  ext1
  unfold F at h
  split_ifs at h <;> simp [Nat.Partition.ext_iff] at h <;> grind [cons_erase, → mem_of_mem_erase, mem_cons_self, cons_eq_cons]


lemma D (m) : s (m + 3) < 2 * s (m + 2) := by
  refine (Fintype.card_lt_of_injective_not_surjective _ (I _) fun hs => ?_).trans_eq (by simp [s, mul_comm])
  obtain ⟨P, hP⟩ := hs (Nat.Partition.ofSums _ (replicate (m + 2) 1) (by simp; omega), false)
  unfold F at hP
  split_ifs at hP <;> simp [Nat.Partition.ext_iff] at hP
  grind [cons_eq_cons, mem_of_mem_erase]

lemma G (j r) (h : r < s (j + 1)) : greedyStep r j < s j := by
  have : s (j + 1) ≤ 2 * s j := by simpa [s, mul_comm] using Fintype.card_le_of_injective _ (I j)
  grind [greedyStep]

lemma K (k) : ∀ r < s (k + 1), ((List.range k).map (· + 1)).foldr (flip greedyStep) r = 0 := by
  induction k with
  | zero => simp [s]
  | succ k ih => intro r hr; simp [List.range_succ]; exact ih _ (G _ _ hr)

theorem OMA.solution : type_of% @OMA.S_oeis_a242258.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [greedyResidue, List.range_succ]
  exact K _ _ (G _ _ (by grind [greedyStep, D k]))
