import OMAStatements.S_oeis_a351625

-- Problem: A351625 is a permutation: records grow by 2 and a missing q would cap the record at 2q
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a351625.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A351625

open OMA.S_oeis_a351625

noncomputable def record (k : ℕ) : ℕ := (terms k).foldr max 0

noncomputable def pick (k : ℕ) : ℕ := OMA.S_oeis_a351625.next (terms k)

def Eligible (k x : ℕ) : Prop := 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x (record k)

theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [terms, List.length_cons] using congrArg Nat.succ ih

theorem le_fold (l : List ℕ) {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem record_step (k : ℕ) : record (k+1) = max (pick k) (record k) := rfl

theorem pick_le {k x : ℕ} (hx : Eligible k x) : pick k ≤ x := by
  change sInf {m : ℕ | Eligible k m} ≤ x
  exact Nat.sInf_le hx

theorem plus_two {k : ℕ} (he : 2 ∣ record k) : Eligible k (record k + 2) := by
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have hle : record k + 2 ≤ record k := le_fold _ h
    omega
  · have hd : 2 ∣ Nat.gcd (record k + 2) (record k) :=
      Nat.dvd_gcd (dvd_add he (dvd_refl 2)) he
    have hp : 0 < Nat.gcd (record k + 2) (record k) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    exact Nat.le_of_dvd hp hd

theorem least_eligible {k : ℕ} (he : 2 ∣ record k) : Eligible k (pick k) := by
  change sInf {m : ℕ | Eligible k m} ∈ {m : ℕ | Eligible k m}
  exact Nat.sInf_mem ⟨record k + 2, plus_two he⟩

theorem record_cases {k : ℕ} (he : 2 ∣ record k) :
    record (k+1) = record k ∨ record (k+1) = record k + 2 := by
  have hle := pick_le (plus_two he)
  have hg := (least_eligible he).2.2
  have hne : pick k ≠ record k + 1 := by
    intro h
    rw [h] at hg
    have hd := Nat.dvd_sub (Nat.gcd_dvd_left (record k + 1) (record k))
      (Nat.gcd_dvd_right (record k + 1) (record k))
    rw [show record k + 1 - record k = 1 by omega] at hd
    have hsmall := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  rw [record_step]
  omega

theorem record_even (k : ℕ) : 2 ∣ record k := by
  induction k with
  | zero => exact ⟨1, rfl⟩
  | succ k ih =>
    rcases record_cases ih with h | h
    · rwa [h]
    · rw [h]
      exact dvd_add ih (dvd_refl 2)

theorem pick_spec (k : ℕ) : Eligible k (pick k) := least_eligible (record_even k)

theorem nodup_terms (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨(pick_spec k).2.1, ih⟩

theorem positive_terms (k q : ℕ) (h : q ∈ terms k) : 0 < q := by
  induction k with
  | zero =>
    have h' : q = 2 ∨ q = 1 := by simpa [terms] using h
    omega
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact (pick_spec k).1
    · exact ih ht

theorem length_bound (k : ℕ) : k + 2 ≤ record k + 1 := by
  have hsub : (terms k).toFinset ⊆ Finset.range (record k + 1) := by
    intro x hx
    have hle : x ≤ record k := le_fold _ (List.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr (by omega)
  simpa only [List.toFinset_card_of_nodup (nodup_terms k), length_terms,
    Finset.card_range] using Finset.card_le_card hsub

theorem missing_bound {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (hm : q ∉ terms k) :
    record k ≤ 2*q := by
  induction k with
  | zero =>
    change 2 ≤ 2*q
    omega
  | succ k ih =>
    have hm' : q ∉ terms k := fun h => hm (List.mem_cons_of_mem _ h)
    have hprev := ih hm'
    by_cases heq : record k = 2*q
    · have hg : Nat.gcd q (record k) = q := by
        rw [heq]
        exact Nat.gcd_eq_left (dvd_mul_left q 2)
      have hc : Eligible k q := ⟨by omega, hm', by omega⟩
      have hp := pick_le hc
      rw [record_step]
      omega
    · have he := record_even k
      rcases record_cases he with h | h <;> omega

theorem all_mem {q : ℕ} (hq : 1 ≤ q) : q ∈ terms (2*q+1) := by
  by_cases h : q = 1
  · subst q
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by
      decide : 1 ∈ terms 0)))
  · by_contra hn
    have hupper := missing_bound (by omega : 2 ≤ q) (2*q+1) hn
    have hlower := length_bound (2*q+1)
    omega

theorem read_boundary (l : List ℕ) (x : ℕ) (r : List ℕ) :
    (l ++ x :: r).getD l.length 0 = x := by
  induction l with
  | nil => rfl
  | cons y l ih => exact ih

theorem a_one : a 1 = 1 := rfl

theorem a_two : a 2 = 2 := rfl

theorem a_at (k : ℕ) : a (k+3) = pick k := by
  change ((pick (k+2) :: pick (k+1) :: pick k :: terms k).reverse).getD (k+2) 0 = _
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  simpa only [List.length_reverse, length_terms] using
    read_boundary (terms k).reverse (pick k) [pick (k+1), pick (k+2)]

theorem mem_terms (k q : ℕ) :
    q ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k+2 ∧ a i = q := by
  induction k with
  | zero =>
    constructor
    · intro h
      have h' : q = 2 ∨ q = 1 := by simpa [terms] using h
      rcases h' with rfl | rfl
      · exact ⟨2, by decide, by decide, a_two⟩
      · exact ⟨1, by decide, by decide, a_one⟩
    · rintro ⟨i, hi, hi', rfl⟩
      have h : i = 1 ∨ i = 2 := by omega
      rcases h with rfl | rfl <;> simp [a_one, a_two, terms]
  | succ k ih =>
    change q ∈ pick k :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hi', ha⟩)
      · exact ⟨k+3, by omega, by omega, a_at k⟩
      · exact ⟨i, hi, by omega, ha⟩
    · rintro ⟨i, hi, hi', ha⟩
      by_cases h : i = k+3
      · left
        rw [← ha, h, a_at]
      · exact Or.inr ⟨i, hi, by omega, ha⟩

theorem unequal {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases h : j = 2
  · have h' : i = 1 := by omega
    simp [h, h', a_one, a_two]
  · let k := j-3
    have hj : j = k+3 := by dsimp [k]; omega
    rw [hj, a_at]
    intro heq
    exact (pick_spec k).2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, heq⟩)

theorem bij : Set.BijOn a {n : ℕ | 1 ≤ n} {q : ℕ | 1 ≤ q} := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact positive_terms i _ ((mem_terms i _).mpr ⟨i, hi, by omega, rfl⟩)
  · intro i hi j hj heq
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (unequal hi h heq)
    · exact h
    · exact False.elim (unequal hj h heq.symm)
  · intro q hq
    obtain ⟨i, hi, _, heq⟩ := (mem_terms _ _).mp (all_mem hq)
    exact ⟨i, hi, heq⟩

end A351625

theorem OMA.solution : type_of% @OMA.S_oeis_a351625.main := A351625.bij
