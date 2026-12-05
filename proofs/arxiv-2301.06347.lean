import OMAStatements.S_arxiv_2301_06347
import Mathlib

open OMA.S_arxiv_2301_06347

/-- A chain of splits can be extended by one more split at its end. -/
private theorem splits_snoc {m k : ℕ} {p q r : Multiset ℕ} (h : Splits m k p q)
    (hs : Split m q r) : Splits m (k + 1) p r := by
  induction h with
  | refl p => exact Splits.step hs (Splits.refl _)
  | step hpq _ ih => exact Splits.step hpq (ih hs)

/-- Every element of a multiset of naturals is at most the sum. -/
private theorem le_sum_of_mem' {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : a ≤ s.sum := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  simp

private theorem key : ∀ (n m j : ℕ) (base parts : Multiset ℕ), parts.card = n + 2 →
    parts.sum = j → BoundedPartition m (j ::ₘ base) → BoundedPartition m (parts + base) →
    Splits m (n + 1) (j ::ₘ base) (parts + base) := by
  intro n
  induction n with
  | zero =>
    intro m j base parts hcard hsum hB1 hB2
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => hB2.1 (by simp [h])
    have hb : 0 < b := Nat.pos_of_ne_zero fun h => hB2.1 (by simp [h])
    have hj : j = a + b := by rw [← hsum]; simp
    subst hj
    refine Splits.step ⟨a, b, base, ha, hb, rfl, ?_, hB1, hB2⟩ (Splits.refl _)
    simp [Multiset.insert_eq_cons]
  | succ n ih =>
    intro m j base parts hcard hsum hB1 hB2
    have hpos : ∀ x ∈ parts, 0 < x := fun x hx =>
      Nat.pos_of_ne_zero fun h => hB2.1 (by rw [← h]; exact Multiset.mem_add.mpr (Or.inl hx))
    have hjbase : Multiset.count j base + 1 ≤ m - 1 := by
      have := hB1.2 j
      simpa using this
    by_cases hA : ∃ x ∈ parts, BoundedPartition m (x ::ₘ (j - x) ::ₘ base)
    · -- peel a good part
      obtain ⟨x, hx, hQ⟩ := hA
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
      have hTcard : T.card = n + 2 := by simpa using hcard
      have hj : j = x + T.sum := by rw [← hsum]; simp
      subst hj
      have hjx : x + T.sum - x = T.sum := by omega
      rw [hjx] at hQ
      have hTpos : 0 < T.sum := by
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
        have := hpos y (Multiset.mem_cons_of_mem hy)
        have := le_sum_of_mem' hy
        omega
      have h1 : Split m ((x + T.sum) ::ₘ base) (x ::ₘ T.sum ::ₘ base) :=
        ⟨x, T.sum, base, hpos x hx, hTpos, rfl, rfl, hB1, hQ⟩
      have hQ' : BoundedPartition m (T.sum ::ₘ x ::ₘ base) := by
        rw [Multiset.cons_swap]; exact hQ
      have hB2' : BoundedPartition m (T + x ::ₘ base) := by
        have : T + x ::ₘ base = x ::ₘ T + base := by simp
        rw [this]; exact hB2
      have h2 := ih m T.sum (x ::ₘ base) T hTcard rfl hQ' hB2'
      have e1 : T.sum ::ₘ x ::ₘ base = x ::ₘ T.sum ::ₘ base := Multiset.cons_swap _ _ _
      have e2 : T + x ::ₘ base = x ::ₘ T + base := by simp
      rw [e1, e2] at h2
      exact Splits.step h1 h2
    · -- no part can be peeled: some base element is the sum of all parts but one
      have hjpos : 0 < j := Nat.pos_of_ne_zero fun h => hB1.1 (by simp [h])
      have hex : ∃ x ∈ parts, 2 * x ≠ j := by
        by_contra hcon
        push_neg at hcon
        have h1 : (parts.map fun x => 2 * x) = parts.map fun _ => j :=
          Multiset.map_congr rfl hcon
        have h2 : (parts.map fun x => 2 * x).sum = 2 * parts.sum := by
          rw [Multiset.sum_map_mul_left]; simp
        have h3 : (parts.map fun _ => j).sum = parts.card * j := by
          simp
        rw [h1, h3, hsum, hcard] at h2
        nlinarith
      obtain ⟨x, hx, hxj⟩ := hex
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hx
      have hTcard : T.card = n + 2 := by simpa using hcard
      have hj : j = x + T.sum := by rw [← hsum]; simp
      subst hj
      have hxpos := hpos x hx
      have hxy : x ≠ T.sum := by omega
      have hTpos : 0 < T.sum := by
        obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < T.card)
        have := hpos y (Multiset.mem_cons_of_mem hy)
        have := le_sum_of_mem' hy
        omega
      have hnotQ : ¬ BoundedPartition m (x ::ₘ T.sum ::ₘ base) := by
        intro hQ
        apply hA
        refine ⟨x, hx, ?_⟩
        have hjx : x + T.sum - x = T.sum := by omega
        rw [hjx]; exact hQ
      have hzero : (0 : ℕ) ∉ x ::ₘ T.sum ::ₘ base := by
        intro h
        rcases Multiset.mem_cons.mp h with h | h
        · omega
        rcases Multiset.mem_cons.mp h with h | h
        · omega
        · exact hB1.1 (Multiset.mem_cons_of_mem h)
      have hv : ∃ v, m - 1 < Multiset.count v (x ::ₘ T.sum ::ₘ base) := by
        by_contra hcon
        push_neg at hcon
        exact hnotQ ⟨hzero, hcon⟩
      obtain ⟨v, hv⟩ := hv
      have hcx : Multiset.count x base + 1 ≤ m - 1 := by
        have := hB2.2 x
        simp only [Multiset.count_add, Multiset.count_cons_self] at this
        omega
      have hcb : ∀ w, Multiset.count w base ≤ m - 1 := fun w => by
        have := hB1.2 w
        have h' := Multiset.count_le_of_le w (Multiset.le_cons_self base (x + T.sum))
        omega
      have hybase : T.sum ∈ base := by
        rw [Multiset.count_cons, Multiset.count_cons] at hv
        by_cases h1 : v = x
        · subst h1
          simp [hxy] at hv
          omega
        · by_cases h2 : v = T.sum
          · subst h2
            have hne : T.sum ≠ x := fun h => hxy h.symm
            simp [hne] at hv
            have : 0 < Multiset.count T.sum base := by omega
            exact Multiset.count_pos.mp this
          · simp [h1, h2] at hv
            have := hcb v
            omega
      obtain ⟨base₀, rfl⟩ := Multiset.exists_cons_of_mem hybase
      -- first refine the base element `T.sum` into `T`, in the presence of `j`
      have hB1' : BoundedPartition m (T.sum ::ₘ (x + T.sum) ::ₘ base₀) := by
        rw [Multiset.cons_swap]; exact hB1
      have hB2' : BoundedPartition m (T + (x + T.sum) ::ₘ base₀) := by
        constructor
        · intro h
          rcases Multiset.mem_add.mp h with h | h
          · exact hB2.1 (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h)))
          · rcases Multiset.mem_cons.mp h with h | h
            · omega
            · exact hB1.1 (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
        · intro w
          rw [Multiset.count_add, Multiset.count_cons]
          by_cases hw : w = x + T.sum
          · subst hw
            have hT0 : Multiset.count (x + T.sum) T = 0 := by
              rw [Multiset.count_eq_zero]
              intro hmem
              have := le_sum_of_mem' hmem
              omega
            have h5 : Multiset.count (x + T.sum) base₀ ≤
                Multiset.count (x + T.sum) (T.sum ::ₘ base₀) :=
              Multiset.count_le_of_le _ (Multiset.le_cons_self _ _)
            simp only [hT0, if_true]
            omega
          · have h5 := hB2.2 w
            simp only [Multiset.count_add] at h5
            have h6 : Multiset.count w T ≤ Multiset.count w (x ::ₘ T) :=
              Multiset.count_le_of_le _ (Multiset.le_cons_self _ _)
            have h7 : Multiset.count w base₀ ≤ Multiset.count w (T.sum ::ₘ base₀) :=
              Multiset.count_le_of_le _ (Multiset.le_cons_self _ _)
            simp only [hw, if_false]
            omega
      have h1 := ih m T.sum ((x + T.sum) ::ₘ base₀) T hTcard rfl hB1' hB2'
      -- then split `j` into `x` and `T.sum`
      have e3 : T + (x + T.sum) ::ₘ base₀ = (x + T.sum) ::ₘ (T + base₀) := by simp
      have e4 : x ::ₘ T + T.sum ::ₘ base₀ = x ::ₘ T.sum ::ₘ (T + base₀) := by
        simp only [Multiset.cons_add, Multiset.add_cons]
        first
          | rfl
          | exact Multiset.cons_swap _ _ _
      have h2 : Split m (T + (x + T.sum) ::ₘ base₀) (x ::ₘ T + T.sum ::ₘ base₀) :=
        ⟨x, T.sum, T + base₀, hxpos, hTpos, e3, e4, hB2', hB2⟩
      have h3 := splits_snoc h1 h2
      have e5 : T.sum ::ₘ (x + T.sum) ::ₘ base₀ = (x + T.sum) ::ₘ T.sum ::ₘ base₀ :=
        Multiset.cons_swap _ _ _
      rw [e5] at h3
      exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06347.main := by
  intro m j base parts hcard hsum hB1 hB2
  obtain ⟨n, hn⟩ : ∃ n, parts.card = n + 2 := ⟨parts.card - 2, by omega⟩
  have h := key n m j base parts hn hsum hB1 hB2
  have e : parts.card - 1 = n + 1 := by omega
  rw [e]; exact h
