import OMAStatements.S_mo_302182
import Mathlib
open Filter FirstOrder OMA.S_mo_302182
private def seqA (s : I) : ℕ → ℕ
  | 0 => 1
  | n+1 => max (seqA s n) (s.sup fun g => g (seqA s n)) + 1
private theorem incA (s : I) : StrictMono (seqA s) := strictMono_nat_of_lt_succ fun _ => Nat.lt_succ_of_le (le_max_left _ _)
theorem OMA.solution : type_of% @OMA.S_mo_302182.main := by
  classical
  let D := Ultrafilter.of (atTop : Filter I)
  refine ⟨D, ?_, (↑seqA : Star D (ℕ → ℕ)), rfl, ?_⟩
  · intro X inh L inst
    let fam : (i : I) → L.Structure ((fun _ : I => X) i) := fun _ => inst
    let st : L.Structure (Star D X) := FirstOrder.Language.Ultraproduct.structure (M := fun _ : I => X) (L := L) (u := D)
    refine ⟨st, ⟨Germ.const, ?_⟩, fun _ => rfl⟩
    intro n φ x
    have h := FirstOrder.Language.Ultraproduct.realize_formula_cast (M := fun _ : I => X) (u := D) φ (fun i _ => x i)
    exact h.trans eventually_const
  · intro g m n
    induction m using Germ.inductionOn with | h m =>
     induction n using Germ.inductionOn with | h n =>
      intro h
      apply Germ.coe_lt.mpr
      have hs : ∀ᶠ s in (D : Filter I), {g} ≤ s := (eventually_ge_atTop ({g} : I)).filter_mono (Ultrafilter.of_le _)
      filter_upwards [hs, Germ.coe_lt.mp h] with s hgs hmn
      have hg : g ∈ s := hgs (by simp)
      change g (seqA s (m s)) < seqA s (n s)
      apply lt_of_lt_of_le _ ((incA s).monotone (Nat.succ_le_of_lt hmn))
      exact Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := fun t => t (seqA s (m s))) hg) (le_max_right _ _))
