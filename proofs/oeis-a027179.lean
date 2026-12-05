import OMAStatements.S_oeis_a027179
import Mathlib

namespace OMA.S_oeis_a027179

/- Ratio lemmas for creative-telescoping term proofs (paste inside the helper namespace; needs `import Mathlib`).
   All in ℚ.  Atoms: x = C(N,k).  Typical use: express every binomial of the sum as (rational function)*x, then field_simp; ring. -/






lemma cb_succ (k : ℕ) : (Nat.choose (2 * (k + 1)) (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) k : ℚ) / ((k : ℚ) + 1) := by
  have := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
  have h' : (((k + 1) * Nat.choose (2 * (k + 1)) (k + 1) : ℕ) : ℚ) = ((2 * (2 * k + 1) * Nat.choose (2 * k) k : ℕ) : ℚ) := by
    rw [this]
  push_cast at h'
  rw [eq_div_iff (by positivity)]; linarith

noncomputable def Sm (N K : ℕ) : ℚ := ∑ i ∈ Finset.range (K + 1), (Nat.choose N i : ℚ)

lemma psum (N K : ℕ) : Sm (N + 1) K = 2 * Sm N K - (Nat.choose N K : ℚ) := by
  induction K with
  | zero => simp [Sm]; ring
  | succ K ih =>
    simp only [Sm] at ih ⊢
    rw [Finset.sum_range_succ (fun i => (Nat.choose (N + 1) i : ℚ)) (K + 1), ih,
      Finset.sum_range_succ (fun i => (Nat.choose N i : ℚ)) (K + 1), Nat.choose_succ_succ]
    push_cast; ring

lemma half (p : ℕ) : Sm (2 * p + 1) p = 4 ^ p := by
  have := Nat.sum_range_choose_halfway p
  unfold Sm; exact_mod_cast this

lemma hc (p : ℕ) : 2 * (Nat.choose (2 * p + 1) (p + 1) : ℚ) = (Nat.choose (2 * p + 2) (p + 1) : ℚ) := by
  have h1 := Nat.choose_succ_succ' (2 * p + 1) p
  have h2 := Nat.choose_symm_half p
  rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring] at h1
  rw [h1, ← h2]; push_cast; ring

lemma sm_e1 (p : ℕ) : Sm (2 * p + 1) (p + 1) = 4 ^ p + (Nat.choose (2 * p + 1) (p + 1) : ℚ) := by
  unfold Sm
  rw [Finset.sum_range_succ]
  have := half p
  unfold Sm at this
  rw [this]

lemma sm_e2 (p : ℕ) : Sm (2 * p + 2) (p + 1) = 2 * 4 ^ p + (Nat.choose (2 * p + 1) (p + 1) : ℚ) := by
  have h := psum (2 * p + 1) (p + 1)
  rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring] at h
  rw [h, sm_e1]; ring

lemma sm_e3 (p : ℕ) : Sm (2 * p) p = (4 ^ p + (Nat.choose (2 * p) p : ℚ)) / 2 := by
  have h := psum (2 * p) p
  rw [half p] at h
  linarith

lemma sh (N K : ℕ) : ∑ k ∈ Finset.range (K + 1), (Nat.choose N (k + 1) : ℚ) = Sm N (K + 1) - 1 := by
  unfold Sm
  rw [Finset.sum_range_succ' (fun i => (Nat.choose N i : ℚ)) (K + 1)]
  simp

lemma a_formula (n : ℕ) : (a n : ℚ) = Sm (n + 2) (n / 2 + 1) + Sm (n + 1) (n / 2) + Sm (n + 1) (n / 2 + 1)
    + Sm n (n / 2) - 4 * ((n / 2 : ℕ) + 1) - 2 := by
  have t00 : t 0 0 = 5 := by decide
  unfold a T
  rw [t00]
  push_cast
  simp only [t]
  push_cast
  have e : ∀ k : ℕ, ((Nat.choose (n + 2) (k + 1) : ℚ) + (Nat.choose (n + 1) k : ℚ) + (Nat.choose (n + 1) (k + 1) : ℚ) + (Nat.choose n k : ℚ) - 5 + 1)
      = (Nat.choose (n + 2) (k + 1) : ℚ) + (Nat.choose (n + 1) k : ℚ) + (Nat.choose (n + 1) (k + 1) : ℚ) + (Nat.choose n k : ℚ) - 4 := by
    intro k; ring
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sh, sh]
  simp [Sm]
  ring

lemma aE (p : ℕ) : (a (2 * p) : ℚ) = 9 / 2 * 4 ^ p + (Nat.choose (2 * (p + 1)) (p + 1) : ℚ)
    + (Nat.choose (2 * p) p : ℚ) / 2 - 2 - 4 * ((p : ℚ) + 1) := by
  have h := a_formula (2 * p)
  have e : 2 * p / 2 = p := by omega
  rw [e] at h
  rw [h, sm_e2, sm_e1, sm_e3, half]
  have := hc p
  rw [show 2 * (p + 1) = 2 * p + 2 by ring, ← this]
  rw [show 2 * p + 2 = 2 * p + 1 + 1 by ring] at *
  ring

lemma aO (p : ℕ) : (a (2 * p + 1) : ℚ) = 9 * 4 ^ p - 4 * (p : ℚ) - 6 := by
  have h := a_formula (2 * p + 1)
  have e : (2 * p + 1) / 2 = p := by omega
  rw [e] at h
  have s1 : Sm (2 * p + 1 + 2) (p + 1) = 4 ^ (p + 1) := by
    have := half (p + 1)
    rw [show 2 * (p + 1) + 1 = 2 * p + 1 + 2 by ring] at this
    exact this
  have s2 : Sm (2 * p + 1 + 1) (p + 1) = 2 * 4 ^ p + (Nat.choose (2 * p + 1) (p + 1) : ℚ) := by
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring]; exact sm_e2 p
  have s3 : Sm (2 * p + 1 + 1) p = 2 * 4 ^ p - (Nat.choose (2 * p + 1) (p + 1) : ℚ) := by
    have : Sm (2 * p + 2) (p + 1) = Sm (2 * p + 2) p + (Nat.choose (2 * p + 2) (p + 1) : ℚ) := by
      unfold Sm; rw [Finset.sum_range_succ]
    have h3 := sm_e2 p
    have h4 := hc p
    rw [show 2 * p + 1 + 1 = 2 * p + 2 by ring]
    linarith
  rw [h, s1, s2, s3, half]
  ring

end OMA.S_oeis_a027179

open OMA.S_oeis_a027179 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027179.main := by
  intro n hn

  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 3 := ⟨k - 3, by omega⟩
    rw [show 2 * (q + 3) - 1 = 2 * (q + 2) + 1 by omega, show 2 * (q + 3) - 2 = 2 * (q + 2) by omega,
      show 2 * (q + 3) - 3 = 2 * (q + 1) + 1 by omega, show 2 * (q + 3) - 4 = 2 * (q + 1) by omega,
      show 2 * (q + 3) - 5 = 2 * q + 1 by omega, show 2 * (q + 3) - 6 = 2 * q by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [aE (q + 3), aO (q + 2), aE (q + 2), aO (q + 1),
      aE (q + 1), aO q, aE q]
    rw [cb_succ (q + 3), cb_succ (q + 2), cb_succ (q + 1), cb_succ q]
    push_cast
    field_simp (disch := positivity)
    ring
  · obtain ⟨q, rfl⟩ : ∃ q, k = q + 3 := ⟨k - 3, by omega⟩
    rw [show 2 * (q + 3) + 1 - 1 = 2 * (q + 3) by omega, show 2 * (q + 3) + 1 - 2 = 2 * (q + 2) + 1 by omega,
      show 2 * (q + 3) + 1 - 3 = 2 * (q + 2) by omega, show 2 * (q + 3) + 1 - 4 = 2 * (q + 1) + 1 by omega,
      show 2 * (q + 3) + 1 - 5 = 2 * (q + 1) by omega, show 2 * (q + 3) + 1 - 6 = 2 * q + 1 by omega]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [aO (q + 3), aE (q + 3), aO (q + 2), aE (q + 2),
      aO (q + 1), aE (q + 1), aO q]
    rw [cb_succ (q + 3), cb_succ (q + 2), cb_succ (q + 1), cb_succ q]
    push_cast
    field_simp (disch := positivity)
    ring