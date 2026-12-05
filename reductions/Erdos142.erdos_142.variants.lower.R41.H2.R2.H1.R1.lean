import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1

open Filter Real
open scoped Pointwise

/-- The balanced bipartite rectangle estimate, with row and column indices
encoded in base m. The constant may depend on the forbidden rectangle. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, 0 < m →
    ∀ A : Finset ℕ, A ⊆ Finset.range (m*m) →
      D * (m : ℝ) ^ (2 - 1 / (k : ℝ)) < A.card →
      ∃ U V : Finset ℕ, U.card = k ∧ V.card = k ∧ V ⊆ Finset.range m ∧
        ∀ u ∈ U, ∀ v ∈ V, m*u+v ∈ A

/-- A square covering the interval can be chosen small enough that any
fixed power saving in its side dominates the logarithmic loss. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ p D : ℝ, 0 < p → 0 < D → ∀ᶠ N : ℕ in atTop,
    ∃ m : ℕ, 0 < m ∧ N < m*m ∧
      D * (m : ℝ) ^ (2 - 1 / (k : ℝ)) ≤ (N : ℝ) / log (N : ℝ) ^ p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2.H1 := by
  intro rect scale k hk p hp
  obtain ⟨D, hD, bound⟩ := rect k hk
  filter_upwards [scale k hk p D hp hD] with N hN
  obtain ⟨m, hm, hNm, he⟩ := hN
  intro A hA hd
  obtain ⟨U, V, hU, hV, hv, edges⟩ := bound m hm A
    (fun a ha => Finset.mem_range.mpr ((Finset.mem_Icc.mp (hA ha)).2.trans_lt hNm))
    (he.trans_lt hd)
  let B := U.image (fun u => m*u)
  let f := fun z : ℕ × ℕ => m*z.1+z.2
  have eqn : B + V = (U ×ˢ V).image f := by
    ext n
    simp [B, f, Finset.mem_add, Finset.mem_image, Finset.mem_product]
    aesop
  have inj : Set.InjOn f (↑(U ×ˢ V) : Set (ℕ × ℕ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    have hb := Finset.mem_range.mp (hv (Finset.mem_product.mp hab).2)
    have hd' := Finset.mem_range.mp (hv (Finset.mem_product.mp hcd).2)
    change m*a+b = m*c+d at h
    have hbd := congrArg (· % m) h
    simp [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd'] at hbd
    have hac : a = c := Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext hac hbd
  refine ⟨B, V, ?_, hV, ?_, ?_⟩
  · exact (Finset.card_image_of_injective U (fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h)).trans hU
  · rw [eqn, Finset.card_image_of_injOn inj, Finset.card_product, hU, hV]
  · rw [eqn]
    intro x hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    exact edges a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H1_R1
