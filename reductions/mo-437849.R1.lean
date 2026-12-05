import OMAStatements.S_mo_437849
import Mathlib

namespace OMA.R_mo_437849_R1

def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ m : ℕ, k^3 ≤ m → m ≤ (k+1)^3 →
  ∃ d t : ℕ, k < d ∧ d ≤ 2*k ∧ t ≤ (Nat.log 3 m)^2 ∧ d ∣ m+t

def H2 : Prop := ∀ K : ℕ, ∀ᶠ x : ℝ in Filter.atTop, ∃ k m : ℕ,
  K ≤ k ∧ k^3 ≤ m ∧ m ≤ (k+1)^3 ∧ 0 < m ∧ x ≤ (m : ℝ) ∧
  (m : ℝ) + (Nat.log 3 m : ℝ)^2 ≤ x + (Real.log x)^2 ∧
  (k : ℝ) ≤ x^((1 : ℝ)/3) ∧ x^((1 : ℝ)/3) ≤ (k : ℝ)+1

theorem main : H1 → H2 → type_of% @OMA.S_mo_437849.main := by
  rintro ⟨K, core⟩ rounded
  filter_upwards [rounded K] with x hx
  obtain ⟨k,m,hK,hl,hu,hm,hx,hw,hlo,hhi⟩ := hx
  obtain ⟨d,t,hd,hd',ht,hdvd⟩ := core k hK m hl hu
  have ht' : (t : ℝ) ≤ (Nat.log 3 m : ℝ)^2 := by exact_mod_cast ht
  have hd1 : (k : ℝ)+1 ≤ d := by exact_mod_cast hd
  have hd2 : (d : ℝ) ≤ 2*k := by exact_mod_cast hd'
  refine ⟨m+t,d,by omega,?_,?_,hdvd,hhi.trans hd1,by linarith⟩ <;> push_cast <;> linarith

end OMA.R_mo_437849_R1
