import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1

/-!
Every set counted in the step is a set of prime factors of n. A unitary perfect n has at most
v2(n) + 1 odd prime factors, since each odd prime power p^e makes 1 + p^e even and the 2-adic valuation
of 2n is v2(n) + 1 (H1). So the count is bounded as soon as v2(n) is bounded for unitary perfect
numbers with at least four simple odd prime factors (H2).
Credit: dogaozden (Claude Opus).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card → n.factorization 2 ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1.H2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A + 2, fun n hn => ?_⟩
  try dsimp only
  intros
  have c1 := h1 n hn
  have c2 := hA n hn (by assumption)
  have c3 := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
  refine le_trans (Finset.card_le_card ?_) (show n.primeFactors.card ≤ A + 2 by omega)
  intro x hx
  simp only [Finset.mem_filter] at hx
  first
    | exact hx
    | exact hx.1
    | exact hx.1.1
    | exact hx.1.1.1

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R1
