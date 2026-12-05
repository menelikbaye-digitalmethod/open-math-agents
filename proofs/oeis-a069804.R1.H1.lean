import OMAReductions.R_oeis_a069804_R1

-- The seven witnesses are from @ehsanmok's proof.
open OMA.S_oeis_a069804

theorem OMA.solution : OMA.R_oeis_a069804_R1.H1 := by
  intro q hq
  let p := if q = 3 then 2 else if q = 11 then 7 else if q ≤ 7 then q - 2 else q - 10
  have cert : (Nat.digits 10 q).reverse = Nat.digits 10 q ∧
      p.Prime ∧ (Nat.digits 10 p).reverse = Nat.digits 10 p ∧
      q.Prime ∧ p < q ∧ ∀ i : Fin q, p < i.val → ¬ i.val.Prime := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨hqpal, hp, hpal, hprime, hlt, hgap⟩ := cert
  exact ⟨hqpal, p, hp, hpal, hprime, hlt, fun r hr hrq => hgap ⟨r, hrq⟩ hr⟩
