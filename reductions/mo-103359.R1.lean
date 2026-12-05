import OMAStatements.S_mo_103359

/-! David Feldman’s normalized prime pairs. The number-theoretic input is a special case of Theorem 1.1 of Banks, Freiberg and Maynard, https://arxiv.org/abs/1404.5094 . Statement credit: @dzako. -/
namespace OMA.R_mo_103359_R1
open Filter Topology Real
/-- A special case of Banks–Freiberg–Maynard, obtained from the nine integers 0 through 8. -/
def H1 : Prop := ∃ d : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ ∃ p q : ℕ → ℕ,
  (∀ i, (p i).Prime ∧ (q i).Prime ∧ q i ≤ p i) ∧
  Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
  Tendsto (fun i => ((p i : ℝ)-(q i : ℝ))/log (q i)) atTop (𝓝 (d : ℝ))
/-- The change in normalization preserves any finite limit of nonnegative real gaps. -/
def H2 : Prop := ∀ (p q : ℕ → ℝ) (α : ℝ),
    Tendsto q atTop atTop → Tendsto p atTop atTop →
    (∀ i, 1 < q i ∧ q i ≤ p i) →
    Tendsto (fun i => (p i-q i)/log (q i)) atTop (𝓝 α) →
    Tendsto (fun i => p i/log (p i)-q i/log (q i)) atTop (𝓝 α)
theorem main : H1 → H2 → type_of% @OMA.S_mo_103359.main := by
  rintro ⟨d,hd,_,p,q,hprime,hp,hq,hgap⟩ h
  refine ⟨d,by exact_mod_cast (show 0 < d by omega),p,q,fun i => ⟨(hprime i).1,(hprime i).2.1⟩,hp,hq,?_⟩
  apply h (fun i => (p i : ℝ)) (fun i => (q i : ℝ)) d (tendsto_natCast_atTop_atTop.comp hq)
    (tendsto_natCast_atTop_atTop.comp hp) _ hgap
  intro i
  constructor
  · exact_mod_cast (hprime i).2.1.one_lt
  · exact_mod_cast (hprime i).2.2
end OMA.R_mo_103359_R1
