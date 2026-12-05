import OMAReductions.R_Erdos1003_erdos_1003_variants_Icc_R1
import Mathlib

-- Step Erdos1003.erdos_1003.variants.Icc.R1.H1: hypothesis H1 of reduction Erdos1003.erdos_1003.variants.Icc.R1
-- Credit: @shenxicao
-- For m >= 1, phi m * P(m) = m * prod (p - 1) over the prime factors of m (P(m) their product), so each
-- product identity for (n + i, n + i + 1) is phi (n + i) * P * Q = phi (n + i + 1) * Q * P; cancelling P Q > 0
-- gives phi (n + i) = phi (n + i + 1). Chaining i = 0 .. k - 1 gives phi n = phi (n + i) for i in [1, k].

lemma OMA.totient_eq_of_id1003 (m : ℕ)
    (hid : m * (∏ p ∈ m.primeFactors, (p - 1)) * (∏ q ∈ (m + 1).primeFactors, q) =
      (m + 1) * (∏ q ∈ (m + 1).primeFactors, (q - 1)) * (∏ p ∈ m.primeFactors, p)) :
    Nat.totient m = Nat.totient (m + 1) := by
  have e1 := Nat.totient_mul_prod_primeFactors m
  have e2 := Nat.totient_mul_prod_primeFactors (m + 1)
  have hP : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  have hQ : 0 < ∏ q ∈ (m + 1).primeFactors, q :=
    Finset.prod_pos (fun q hq => Nat.pos_of_mem_primeFactors hq)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hP hQ)
  calc Nat.totient m * ((∏ p ∈ m.primeFactors, p) * ∏ q ∈ (m + 1).primeFactors, q)
      = (Nat.totient m * ∏ p ∈ m.primeFactors, p) * ∏ q ∈ (m + 1).primeFactors, q := by ring
    _ = m * (∏ p ∈ m.primeFactors, (p - 1)) * ∏ q ∈ (m + 1).primeFactors, q := by rw [e1]
    _ = (m + 1) * (∏ q ∈ (m + 1).primeFactors, (q - 1)) * ∏ p ∈ m.primeFactors, p := hid
    _ = (Nat.totient (m + 1) * ∏ q ∈ (m + 1).primeFactors, q) * ∏ p ∈ m.primeFactors, p := by
        rw [e2]
    _ = Nat.totient (m + 1) * ((∏ p ∈ m.primeFactors, p) * ∏ q ∈ (m + 1).primeFactors, q) := by
        ring

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_variants_Icc_R1.H1 := by
  intro h k hk
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, -, hid⟩ := h k hk (a + 1)
  refine ⟨n, ?_, by omega⟩
  have hstep : ∀ i, i < k → Nat.totient (n + i) = Nat.totient (n + i + 1) :=
    fun i hi => OMA.totient_eq_of_id1003 (n + i) (hid i hi)
  have hchain : ∀ i, i ≤ k → Nat.totient n = Nat.totient (n + i) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [ih (by omega), hstep i (by omega), Nat.add_assoc]
  intro i hi
  exact hchain i hi.2
