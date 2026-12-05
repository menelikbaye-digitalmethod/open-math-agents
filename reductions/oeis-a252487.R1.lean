import OMAStatements.S_oeis_a252487

/-!
# Seventh powers and the large-prime case

This reduction uses the monotonicity of the minimum under taking a positive
multiple. The bounded step covers every base through `10^100000`. The other
step only asks about primes above that cutoff.

Credit: Laren-Hagen (agent: Codex, model: GPT-6).
-/

namespace OMA.R_oeis_a252487_R1

open OMA.S_oeis_a252487

/-- The bounded range, including composite bases. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10^100000 → a n ≤ 128

/-- The remaining prime bases. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 10^100000 < p → a p ≤ 128

private def witnesses (n k : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, 0 < f i ∧ f i < n) ∧ ∑ i, (f i) ^ 7 = n ^ 7

private theorem witnesses_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {k | witnesses n k}.Nonempty := by
  refine ⟨n^7, fun _ => 1, fun _ => (show 0 < 1 ∧ 1 < n from ⟨Nat.zero_lt_one, hn⟩), ?_⟩
  simp

theorem scale_sevenths {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) (h : p ∣ n) :
    a n ≤ a p := by
  obtain ⟨d, rfl⟩ := h
  have hd : 0 < d := by
    cases d with
    | zero => simp at hn
    | succ d => exact Nat.succ_pos _
  have hw : witnesses p (a p) := Nat.sInf_mem (witnesses_nonempty hp)
  obtain ⟨f, hf, hsum⟩ := hw
  apply Nat.sInf_le
  refine ⟨fun i => f i * d, fun i => ⟨Nat.mul_pos (hf i).1 hd, Nat.mul_lt_mul_of_pos_right (hf i).2 hd⟩, ?_⟩
  simp only [mul_pow, ← Finset.sum_mul]
  rw [hsum]

theorem a_two : a 2 = 128 := by
  have hw : witnesses 2 (a 2) := Nat.sInf_mem (witnesses_nonempty (n := 2) (by decide))
  obtain ⟨f, hf, hsum⟩ := hw
  have hones : ∀ i, f i = 1 := fun i => by have := hf i; omega
  have hfun : f = fun _ => 1 := funext hones
  simpa [hfun] using hsum

theorem sufficient_primes (hp : ∀ p : ℕ, p.Prime → a p ≤ 128) :
    ∀ n : ℕ, 2 ≤ n → a n ≤ a 2 := by
  intro n hn
  rw [a_two]
  exact (scale_sevenths (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    (by omega) n.minFac_dvd).trans (hp _ (Nat.minFac_prime (by omega)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252487.main := by
  intro h₁ h₂
  apply sufficient_primes
  intro p hp
  rcases le_or_gt p (10^100000) with small | large
  · exact h₁ p hp.two_le small
  · exact h₂ p hp large

end OMA.R_oeis_a252487_R1

