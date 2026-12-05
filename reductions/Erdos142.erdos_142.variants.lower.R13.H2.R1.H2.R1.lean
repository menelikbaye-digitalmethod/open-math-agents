import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1

/-! Specialize the dyadic van der Waerden bound to a cubic number of colors. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1

open Filter

/-- Dyadic form of the quasipolynomial van der Waerden bound.
Increasing the exponent absorbs the fixed constants for large m. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → Fin (2 ^ m), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (2 ^ (m ^ C)) ∧ c (a + i * d) = c a

/-- A dyadic scale can accommodate polynomially many colors while any
fixed power of its exponent still fits within j. -/
def H2 : Prop :=
  ∀ C M : ℕ, ∀ᶠ j : ℕ in atTop, ∃ m : ℕ,
    M ≤ m ∧ j ^ 3 + 1 ≤ 2 ^ m ∧ m ^ C ≤ j

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1.H2 := by
  intro bound scales k hk _
  obtain ⟨C, hC⟩ := bound k (by omega)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hC
  filter_upwards [scales C M] with j hj
  obtain ⟨m, hm, hcolors, hlength⟩ := hj
  intro c
  obtain ⟨a, d, hd, hp⟩ := hM m hm (fun x => Fin.castLE hcolors (c x))
  refine ⟨a, d, hd, fun i hi => ?_⟩
  obtain ⟨hx, heq⟩ := hp i hi
  have hsize : (2 : ℕ) ^ (m ^ C) ≤ 4 ^ j := calc
    _ ≤ 2 ^ j := by gcongr <;> norm_num
    _ ≤ 4 ^ j := by gcongr <;> norm_num
  exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1,
    (Finset.mem_Icc.mp hx).2.trans hsize⟩, Fin.ext (congrArg (Fin.val (n := 2 ^ m)) heq)⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1
