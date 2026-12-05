import OMAReductions.R_oeis_a261176_R1

/-!
The public Delacorte final report supplies layouts for every order 7 through 23
except the canonical value at order 11.  Its order-11 record is 429647, whereas
`OMA.S_oeis_a261176.data` contains 429467.  This reduction preserves the canonical
value and isolates that unresolved order.  H2 is discharged by the companion
explicit-layout certificate; no optimality claim is made here.

Source: https://azspcs.com/Contest/DelacorteNumbers/FinalReport
Archived source: https://web.archive.org/web/20240225092919id_/http://azspcs.com/Contest/DelacorteNumbers/FinalReport
-/

namespace OMA.R_oeis_a261176_R1_H2_R1

open OMA.S_oeis_a261176

/-- The remaining order-11 witness, with the unchanged canonical target. -/
def H1 : Prop :=
  ∃ f : Fin 11 × Fin 11 → ℕ, Function.Injective f ∧
    (∀ p, 1 ≤ f p ∧ f p ≤ 11 ^ 2) ∧ cost 11 f ≤ 429467

/-- The other sixteen orders in the original upper-bound range. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 23 → n ≠ 11 →
    ∃ f : Fin n × Fin n → ℕ, Function.Injective f ∧
      (∀ p, 1 ≤ f p ∧ f p ≤ n ^ 2) ∧ cost n f ≤ data.getD (n - 1) 0

theorem main : H1 → H2 → OMA.R_oeis_a261176_R1.H2 := by
  intro h11 hrest n hn htop
  by_cases heq : n = 11
  · subst n
    simpa [H1, data] using h11
  · exact hrest n hn htop heq

end OMA.R_oeis_a261176_R1_H2_R1
