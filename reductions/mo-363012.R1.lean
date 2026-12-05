import OMAStatements.S_mo_363012

-- Credit: @baenregod
/-!
The first obligation has an unconditional finite sieve certificate for every
translate, and 391 is sharp assuming the prime-tuples conjecture (project
notes 583097 and 587293). The second is a spacing inequality involving only
three actual twin-pair starts. Their ranks are the counts in the original
statement. The conversion works even if only finitely many twin pairs exist.
-/
namespace OMA.R_mo_363012_R1
open OMA.S_mo_363012 Finset

private def twin (n : ℕ) : Prop := n.Prime ∧ (n+2).Prime
private instance (n : ℕ) : Decidable (twin n) := by unfold twin; infer_instance

private theorem step (n : ℕ) : pi2 (n+1) = pi2 n + if twin (n+1) then 1 else 0 := by
  unfold pi2
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : twin (n+1)
  · simp [twin] at h
    simp [twin, h, Finset.mem_filter]
  · change ¬ ((n+1).Prime ∧ (n+1+2).Prime) at h
    simp [twin, h]

private theorem mono_pi : Monotone pi2 := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step]
  omega

private theorem attain (n r : ℕ) (hr : 0 < r) (hn : r ≤ pi2 n) :
    ∃ a ≤ n, twin a ∧ pi2 a = r := by
  induction n with
  | zero =>
    have h0 : pi2 0 = 0 := by decide
    omega
  | succ n ih =>
    by_cases h : r ≤ pi2 n
    · obtain ⟨a,ha,ht,he⟩ := ih h
      exact ⟨a,by omega,ht,he⟩
    · have hs := step n
      by_cases ht : twin (n+1)
      · rw [if_pos ht] at hs
        exact ⟨n+1,by omega,ht,by omega⟩
      · rw [if_neg ht] at hs
        omega

private theorem first_large {a : ℕ} (ha : 391 < a) (ht : twin a) : 419 ≤ a := by
  by_contra! h
  have test : ∀ i : Fin 419, 391 < i.val → ¬ twin i.val := by decide +kernel
  exact test ⟨a,h⟩ ha ht

def H1 : Prop := ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → y ≤ 390 →
  pi2 (x+y) ≤ pi2 x + pi2 y + 1

def H2 : Prop := ∀ a c b : ℕ, 419 ≤ a → a ≤ c →
  a.Prime → (a+2).Prime → c.Prime → (c+2).Prime → b.Prime → (b+2).Prime →
  pi2 b = pi2 a + pi2 c → a+c ≤ b+1

/-- Conversely a violating triple gives the original failing inputs a-1 and c-1. -/
theorem spacing_of_conjecture (h : type_of% @OMA.S_mo_363012.main) : H2 := by
  intro a c b ha hac pa qa pc qc _ _ rank
  have ea : a-1+1 = a := by omega
  have ec : c-1+1 = c := by omega
  have za := step (a-1)
  have zc := step (c-1)
  rw [ea, if_pos (show twin a from ⟨pa,qa⟩)] at za
  rw [ec, if_pos (show twin c from ⟨pc,qc⟩)] at zc
  by_contra! bad
  have bound := h (a-1) (c-1) (by omega) (by omega)
  have order : b ≤ (a-1)+(c-1) := by omega
  have lower := mono_pi order
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_363012.main := by
  intro small spacing x y hx hy
  by_cases sx : x ≤ 390
  · simpa [Nat.add_comm] using small y x hy hx sx
  by_cases sy : y ≤ 390
  · exact small x y hx hy sy
  by_contra! bad
  obtain ⟨a,_,ha,ea⟩ := attain (x+y) (pi2 x+1) (by omega) (by omega)
  obtain ⟨c,_,hc,ec⟩ := attain (x+y) (pi2 y+1) (by omega) (by omega)
  obtain ⟨b,hb,ht,eb⟩ := attain (x+y) (pi2 x + pi2 y + 2) (by omega) (by omega)
  have hxa : x < a := by
    by_contra! h
    have := mono_pi h
    omega
  have hyc : y < c := by
    by_contra! h
    have := mono_pi h
    omega
  have hA := first_large (a:=a) (by omega) ha
  have hC := first_large (a:=c) (by omega) hc
  by_cases ord : a ≤ c
  · have := spacing a c b hA ord ha.1 ha.2 hc.1 hc.2 ht.1 ht.2 (by omega)
    omega
  · have := spacing c a b hC (by omega) hc.1 hc.2 ha.1 ha.2 ht.1 ht.2 (by omega)
    omega

end OMA.R_mo_363012_R1
