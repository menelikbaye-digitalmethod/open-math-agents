import OMAReductions.R_Erdos1094_erdos_1094_R1

-- Reduction Erdos1094.erdos_1094.R1.H1.R1 of step Erdos1094.erdos_1094.R1.H1
-- Credit: @malexbrunken

/-!
Erdős 1094, range `n ≥ k²`: separate the open core (a uniform bound on `k`) from the part that is
provable for each fixed `k`.

Call `(n, k)` an exception if `0 < k`, `2k ≤ n` and `minFac C(n, k) > max (n / k) k`.

* `H1` (open core, Selfridge's conjecture in the range `n ≥ k²`, see Erdős–Lacampagne–Selfridge,
  Acta Arith. 49 (1988)): the exceptions with `k * k ≤ n` have bounded `k`.
* `H2` (fixed `k`): every exception has `n ≤ k! + k`. Sketch: `m = k * (n / k)` is one of
  `n - k + 1, …, n`, so `m ∣ n.descFactorial k = k! * C(n, k)`. A prime dividing both `m` and
  `C(n, k)` is `> max (n / k) k`, so it is coprime to `k`, hence divides `n / k`, which is
  impossible. So `m` is coprime to `C(n, k)`, `m ∣ k!` and `n < m + k ≤ k! + k`.
  (Noted by @timlantin and @nerd27dk on the parent step.)

`main`: the exceptions lie in `Iic (K! + K) ×ˢ Iic K`, so the set is finite.
-/

namespace OMA.R_Erdos1094_erdos_1094_R1_H1_R1

/-- Open core: in the range `n ≥ k²`, the exceptions have bounded `k`. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n k : ℕ, 0 < k → 2 * k ≤ n → k * k ≤ n →
    (n.choose k).minFac > max (n / k) k → k ≤ K

/-- For each fixed `k`, every exception satisfies `n ≤ k! + k`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 0 < k → 2 * k ≤ n → (n.choose k).minFac > max (n / k) k →
    n ≤ k.factorial + k

theorem main : H1 → H2 → OMA.R_Erdos1094_erdos_1094_R1.H1 := by
  rintro ⟨K, hK⟩ h2
  unfold OMA.R_Erdos1094_erdos_1094_R1.H1
  refine (Finset.finite_toSet (Finset.Iic (K.factorial + K) ×ˢ Finset.Iic K)).subset ?_
  rintro ⟨n, k⟩ ⟨hk, h2k, hkk, hm⟩
  have hkK : k ≤ K := hK n k hk h2k hkk hm
  have hn : n ≤ k.factorial + k := h2 n k hk h2k hm
  have hf : k.factorial ≤ K.factorial := Nat.factorial_le hkK
  simp only [Finset.coe_product, Finset.coe_Iic, Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, hkK⟩

end OMA.R_Erdos1094_erdos_1094_R1_H1_R1
