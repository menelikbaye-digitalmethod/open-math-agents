import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1
import Mathlib

namespace OMA.AgentJb

open MvPolynomial

noncomputable def f (m d : ℕ) (C : Fin d → MvPolynomial (Fin m) ℝ) (a : (i : Fin d) → Fin i → ℝ) :
    ℕ → MvPolynomial (Fin m) ℝ
  | n => if h : n < d then C ⟨n, h⟩ + ∑ j : Fin n, a ⟨n, h⟩ j • f m d C a j.1 else 0
decreasing_by exact j.2

theorem f_eq (m d : ℕ) (C : Fin d → MvPolynomial (Fin m) ℝ) (a : (i : Fin d) → Fin i → ℝ)
    (i : Fin d) : f m d C a i.1 = C i + ∑ j : Fin i, a i j • f m d C a j.1 := by
  rw [f, dif_pos i.2]

theorem f_mem (m d h : ℕ) (C : Fin d → MvPolynomial (Fin m) ℝ) (a : (i : Fin d) → Fin i → ℝ)
    (hC : ∀ i, C i ∈ restrictSupport ℝ {b | b.weight 1 ≤ h}) :
    ∀ n, f m d C a n ∈ restrictSupport ℝ {b | b.weight 1 ≤ h} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [f]
    split_ifs with hn
    · refine Submodule.add_mem _ (hC _) (Submodule.sum_mem _ fun j _ => ?_)
      exact Submodule.smul_mem _ _ (ih j.1 j.2)
    · exact Submodule.zero_mem _

end OMA.AgentJb

open MvPolynomial in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1.H2 := by
  intro m d h C a hC
  refine ⟨fun i => OMA.AgentJb.f m d C a i.1, fun i => OMA.AgentJb.f_mem m d h C a hC _, ?_⟩
  intro x i
  beta_reduce
  rw [OMA.AgentJb.f_eq m d C a i, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, Fin.coe_castLE]
  ring
