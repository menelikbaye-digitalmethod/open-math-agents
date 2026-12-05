import OMAStatements.S_mo_17742
import Mathlib

namespace CountAut
abbrev I := Σ _ : ℕ, Bool
abbrev V := I →₀ ℤ
noncomputable def perm (s : Set ℕ) : I ≃ I := by
  classical
  exact Equiv.sigmaCongrRight (fun n => if n ∈ s then Equiv.swap false true else Equiv.refl _)
noncomputable def family (s : Set ℕ) : V ≃+ V := Finsupp.domCongr (perm s)
private theorem inj : Function.Injective family := by
  classical
  intro s t h
  ext n
  have eqv := DFunLike.congr_fun h (Finsupp.single (⟨n, false⟩ : I) (1 : ℤ))
  simp [family, Finsupp.domCongr_apply, Finsupp.single_eq_single_iff] at eqv
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all [perm, Equiv.sigmaCongrRight]
end CountAut

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_17742.main) := by
  classical
  intro h
  letI : Countable (Multiplicative CountAut.V) := inferInstanceAs (Countable CountAut.V)
  obtain ⟨A, gA, cA, act, rep⟩ := h (Multiplicative CountAut.V)
  have sur : Function.Surjective act := by
    intro a
    obtain ⟨f, hf⟩ := (rep PUnit).2 (fun _ => a)
    exact ⟨f PUnit.unit, congrFun hf PUnit.unit⟩
  haveI := sur.countable
  haveI := (AddEquiv.toMultiplicative.injective.comp CountAut.inj).countable
  obtain ⟨e, he⟩ := Countable.exists_injective_nat' (α := Set ℕ)
  let d : ℕ → Set ℕ := Function.invFun e
  let S : Set ℕ := {n | n ∉ d n}
  have hd : d (e S) = S := Function.leftInverse_invFun he S
  have hn : e S ∈ S ↔ e S ∉ S := by
    change e S ∉ d (e S) ↔ e S ∉ S
    rw [hd]
  tauto
