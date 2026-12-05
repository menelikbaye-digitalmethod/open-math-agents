import OMAStatements.S_mo_438030
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_438030
open scoped MonoidalCategory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438030.main) := by
  classical
  rintro ⟨C, cat, cart, closed, term, sums, ⟨X, Y, p, q, hpq⟩, n, m, f, g, hfg, he⟩
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ g i := by
    by_contra! h
    exact hfg (funext h)
  have he' := congrArg (fun k => Sigma.ι (fun _ : Fin n => ⊤_ C) i ≫ k) he
  simp [interp] at he'
  have uniq (Z : C) (a b : ⊤_ C ⟶ Z) : a = b := by
    let d : (∐ fun _ : Fin m => ⊤_ C) ⟶ Z := Sigma.desc (fun j => if j = f i then a else b)
    have H := congrArg (fun k => k ≫ d) he'
    simpa [d, Ne.symm hi] using H
  let t : ⊤_ C ≅ 𝟙_ C := terminalIsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  have eqc := uniq _ (t.hom ≫ MonoidalClosed.curry ((ρ_ X).hom ≫ p)) (t.hom ≫ MonoidalClosed.curry ((ρ_ X).hom ≫ q))
  have eqc' := (cancel_epi t.hom).mp eqc
  have hh := congrArg MonoidalClosed.uncurry eqc'
  apply hpq
  simpa using (cancel_epi (ρ_ X).hom).mp (by simpa using hh : (ρ_ X).hom ≫ p = (ρ_ X).hom ≫ q)
