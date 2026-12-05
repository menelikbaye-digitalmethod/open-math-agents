import OMAStatements.S_mo_353155
import Mathlib

open OMA.S_mo_353155

theorem OMA.solution : type_of% @OMA.S_mo_353155.main := by
  intro h
  let code := Denumerable.ofNat Nat.Partrec.Code
  let eval (n : ℕ) := Encodable.encode true ∈ (code n).eval (Encodable.encode (List.replicate n true))
  let p : O := ⟨{n | ¬ eval n}, trivial⟩
  obtain ⟨f, hf, hh⟩ := h p
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  let n := Encodable.encode c
  have hcode : code n = c := Denumerable.ofNat_encode c
  have hv : eval n ↔ f (List.replicate n true) = true := by
    change Encodable.encode true ∈ (code n).eval (Encodable.encode (List.replicate n true)) ↔ _
    rw [hcode, hc]
    cases ht : f (List.replicate n true) <;> simp [Encodable.encodek, ht, PFun.coe_val]
  have hopen : pointOpen n ≤ p ↔ ¬ eval n := by
    change ({n} : Set ℕ) ⊆ {m | ¬ eval m} ↔ _
    simp
  have hn := hv.trans ((hh n).trans hopen)
  exact (fun h₁ : ¬ eval n => h₁ (hn.mpr h₁)) (fun h₂ => hn.mp h₂ h₂)
