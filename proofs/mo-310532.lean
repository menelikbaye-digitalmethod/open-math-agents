import OMAStatements.S_mo_310532
import Mathlib

open OMA.S_mo_310532

theorem OMA.solution : type_of% @OMA.S_mo_310532.main := by
  intro k _ _ R hR _ _
  constructor
  · intro hinf d
    let V := MvPolynomial.restrictTotalDegree (Fin 2) k d
    let S (i : ℕ) : Submodule k V := (R i).toSubmodule.comap V.subtype
    let chain : ℕ →o (Submodule k V)ᵒᵈ :=
      ⟨S, fun i j hij x hx => hR hij hx⟩
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes chain
    refine ⟨n, fun f hf hdeg => ?_⟩
    let v : V := ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdeg⟩
    have hv : v ∈ S n := hf
    rw [← hinf]
    simp only [Algebra.mem_iInf]
    intro j
    rcases le_total j n with h | h
    · exact hR h hf
    · have e : S n = S j := hn j h
      exact (show v ∈ S j from e ▸ hv)
  · intro h
    apply le_antisymm _ bot_le
    intro f hf
    obtain ⟨n, hn⟩ := h f.totalDegree
    exact hn f (Algebra.mem_iInf.mp hf n) le_rfl

