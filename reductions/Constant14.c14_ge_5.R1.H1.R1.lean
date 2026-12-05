import OMAReductions.R_Constant14_c14_ge_5_R1

-- Reduction Constant14.c14_ge_5.R1.H1.R1
-- Credit: @Narden91

/-!
# Reduction `Constant14.c14_ge_5.R1.H1.R1`

Reduction of `OMA.R_Constant14_c14_ge_5_R1.H1` (`4 ≤ Constant14.C14`) into two orthogonal
statements:

* `H1`: `𝗭𝗙𝗖` decides the halting sentence `Constant14.halts M` for every binary Turing machine `M`
  with fewer than four states (combining Σ₁-completeness for halting machines and Lin–Radó
  non-halting certificates in `𝗭𝗙𝗖`).
* `H2`: Existence of a binary Turing machine whose halting sentence is independent of `𝗭𝗙𝗖`
  (Gödel incompleteness together with soundness of `𝗭𝗙𝗖` in `ZFSet`), supplying nonemptiness of
  the defining set of `Constant14.C14`.
-/

namespace OMA.R_Constant14_c14_ge_5_R1_H1_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

/-- Every binary Turing machine with fewer than four states has its halting status decided in `𝗭𝗙𝗖`. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 4 →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M) ∨
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- There exists a binary Turing machine whose halting sentence is independent of `𝗭𝗙𝗖`. -/
def H2 : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (M : Machine (Fin 2) (Fin n)),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M

theorem main : H1 → H2 → OMA.R_Constant14_c14_ge_5_R1.H1 := by
  intro hdec hne
  let sizes : Set ℕ := {n | ∃ _ : NeZero n, ∃ M : Machine (Fin 2) (Fin n),
    𝗭𝗙𝗖 ⊬ Constant14.halts M ∧ 𝗭𝗙𝗖 ⊬ ∼Constant14.halts M}
  change 4 ≤ sInf sizes
  have hnonempty : sizes.Nonempty := by
    rcases hne with ⟨n, hn, M, hnoHalt, hnoNonhalt⟩
    exact ⟨n, hn, M, hnoHalt, hnoNonhalt⟩
  rcases Nat.sInf_mem hnonempty with ⟨hn, M, hnoHalt, hnoNonhalt⟩
  by_contra hlt
  have hlt4 : sInf sizes < 4 := Nat.lt_of_not_ge hlt
  rcases @hdec (sInf sizes) hn M hlt4 with hpos | hneg
  · exact hnoHalt hpos
  · exact hnoNonhalt hneg

end OMA.R_Constant14_c14_ge_5_R1_H1_R1
