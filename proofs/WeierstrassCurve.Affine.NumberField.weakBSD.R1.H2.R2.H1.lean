import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2

/-!
Shorter version of the accepted proof in PR #134996 (original author retains
credit). The finite 2-primary torsion subtype is equivalent to each sufficiently
large dyadic layer, giving a common positive cardinality. Same statement and
mathematical hypotheses; no finiteness of Sha is established here.
-/

namespace A9Sha

theorem torsion_stable {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}) :
    ∃ N, ∀ n, N ≤ n → Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : A // (2 ^ (n + 1) : ℕ) • x = 0} = Nat.card {x : A // (2 ^ n : ℕ) • x = 0} := by
  classical
  let T := {x : A // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  letI : Fintype T := Fintype.ofFinite T
  let f : T → ℕ := fun t => Nat.find t.2
  let N := Finset.univ.sup f
  have hc (n : ℕ) (hn : N ≤ n) : Nat.card {x : A // (2 ^ n : ℕ) • x = 0} = Nat.card T := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    refine ⟨fun h => ⟨n, h⟩, fun hx => ?_⟩
    have h : f ⟨x, hx⟩ ≤ N := Finset.le_sup (Finset.mem_univ _)
    have hk : Nat.find hx ≤ n := h.trans hn
    rw [← Nat.sub_add_cancel hk, pow_add, mul_smul, Nat.find_spec hx, smul_zero]
  have : Nonempty T := ⟨⟨0, 0, smul_zero _⟩⟩
  refine ⟨N, fun n hn => ⟨?_, (hc (n + 1) (by omega)).trans (hc n hn).symm⟩⟩
  rw [hc n hn]
  exact Nat.card_pos.ne'

end A9Sha

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R2.H1 := by
  intro hfin K _ _ _ E _
  exact A9Sha.torsion_stable (hfin K E)
