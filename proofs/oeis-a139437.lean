import OMAStatements.S_oeis_a139437
import Mathlib.Tactic

/-!
Credit: @NoahThatsWack

For each of 42 through 48 there are two representations with different
seeds that have reached the cycle 1, 4, 2. Three additional terms preserve
the next term and increase the sum by seven.
-/

open OMA.S_oeis_a139437

private def inCycle (x : ℕ) : Prop := x = 1 ∨ x = 2 ∨ x = 4

private def witness (n s k : ℕ) : Prop :=
  0 < s ∧ s < n ∧ 0 < k ∧ k ≤ n ∧ (walk s k).2 = n ∧ inCycle (walk s k).1

private instance (n s k : ℕ) : Decidable (witness n s k) := by
  unfold witness inCycle
  infer_instance

private theorem advance {n s k : ℕ} (h : witness n s k) : witness (n+7) s (k+3) := by
  obtain ⟨hs, hsn, hk, hkn, hsum, hcycle⟩ := h
  refine ⟨hs, by omega, by omega, by omega, ?_⟩
  have hw : walk s k = ((walk s k).1, n) := by rw [← hsum]
  rcases hcycle with hc | hc | hc <;> rw [hc] at hw <;>
    simp [walk, hw, collatz, inCycle, Nat.add_assoc]

private def two (n : ℕ) : Prop :=
  ∃ s k t l : ℕ, s ≠ t ∧ witness n s k ∧ witness n t l

private theorem base (n : ℕ) (hl : 42 ≤ n) (hh : n ≤ 48) : two n := by
  interval_cases n
  · exact ⟨1,18,2,18,by decide,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,19,5,9,by decide,by decide +kernel,by decide +kernel⟩
  · exact ⟨2,19,16,10,by decide,by decide +kernel,by decide +kernel⟩
  · exact ⟨2,20,10,6,by decide,by decide +kernel,by decide +kernel⟩
  · exact ⟨3,6,4,19,by decide,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,20,5,10,by decide,by decide +kernel,by decide +kernel⟩
  · exact ⟨3,7,4,20,by decide,by decide +kernel,by decide +kernel⟩

private theorem many (n : ℕ) (hn : 42 ≤ n) : two n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hh : n ≤ 48
    · exact base n hn hh
    obtain ⟨s,k,t,l,hne,hsk,htl⟩ := ih (n-7) (by omega) (by omega)
    have he : n-7+7 = n := by omega
    exact ⟨s,k+3,t,l+3,hne,he ▸ advance hsk,he ▸ advance htl⟩

private theorem mem_of_witness {n s k : ℕ} (h : witness n s k) : (s,k) ∈ representations n := by
  obtain ⟨hs, hsn, hk, hkn, hsum, _⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega,hsn⟩, Finset.mem_Icc.mpr ⟨by omega,hkn⟩⟩, hsum⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
private theorem small : ∀ i : Fin 42, (representations i).card = 1 ↔
    (i : ℕ) ∈ ({3,5,6,8,10,11,16,17,20,23,25,32,41} : Finset ℕ) := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a139437.main := by
  intro n
  by_cases hn : n < 42
  · exact small ⟨n,hn⟩
  obtain ⟨s,k,t,l,hne,hsk,htl⟩ := many n (by omega)
  have hcard := Finset.one_lt_card_iff.mpr
    ⟨(s,k),(t,l),mem_of_witness hsk,mem_of_witness htl, by simp [hne]⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
