import OMAStatements.S_oeis_a139772

-- Credit: @JohannesDav
namespace OMA.R_oeis_a139772_R1
open OMA.S_oeis_a139772 Filter Topology Asymptotics

/-- A uniform counting bound and the existence and uniqueness of the bulk growth constant. -/
def H1 : Prop :=
  let bulk : ℝ := sSup ((fun m : ℕ => Real.log (a m) / (m : ℝ)^2) '' Set.Ioi 0)
  (∀ n : ℕ, 0 < a n ∧ a n ≤ 8^(n^2)) ∧
  a 3 = 37160 ∧ Real.log 37160 / 9 ≤ bulk ∧
  Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ)^2) atTop (𝓝 bulk) ∧
  ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ →
    ((fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n => α * β^n * γ^(n^2))) →
      γ = Real.exp bulk

/-- Locate the bulk constant and determine the finite-size correction at its exact value. -/
def H2 : Prop :=
  let bulk : ℝ := sSup ((fun m : ℕ => Real.log (a m) / (m : ℝ)^2) '' Set.Ioi 0)
  4.1691 < Real.exp bulk ∧ Real.exp bulk < 4.1739 ∧
  ∃ α β : ℝ, 0.933 < α ∧ α < 0.979 ∧ 0.4619 < β ∧ β < 0.4696 ∧
    ((fun n : ℕ => (a n : ℝ)) ~[atTop]
      (fun n => α * β^n * (Real.exp bulk)^(n^2)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a139772.main := by
  rintro ⟨hcount, _⟩ ⟨hl, hu, α, β, hα, hα', hβ, hβ', ha⟩
  refine ⟨fun n _ => (hcount n).2.trans (Nat.pow_le_pow_left (by decide : 8 ≤ 162) _), ?_⟩
  exact ⟨α, β, _, hα, hα', hβ, hβ', hl, hu, ha⟩

end OMA.R_oeis_a139772_R1
