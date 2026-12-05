import OMAReductions.R_Erdos51_erdos_51_R1

-- Reduction Erdos51.erdos_51.R1.H2.R1 of step Erdos51.erdos_51.R1.H2
-- Credit: @Alewawa

/-! The squarefree totient ratio bound transfers to any fiber with a common divisor. -/

namespace OMA.R_Erdos51_erdos_51_R1_H2_R1

open scoped BigOperators Nat

/-- Squarefree numbers have unbounded ratios of the number to its totient. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ d : ℕ, Squarefree d ∧ K * φ d ≤ d

/-- Every squarefree modulus divides all members of some positive totient fiber. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d →
    ∃ n : ℕ, 0 < n ∧ ∀ k : ℕ, φ k = φ n → d ∣ k

private theorem totient_mul_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hdiv : d ∣ n) :
    φ n * d ≤ φ d * n := by
  let f (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹
  have hprod : (∏ p ∈ n.primeFactors, f p) ≤ ∏ p ∈ d.primeFactors, f p := by
    apply Finset.prod_le_prod_of_subset_of_le_one (Nat.primeFactors_mono hdiv hn)
    · intro p hp
      have hp' : (1 : ℚ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
    · intro p _ _
      exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p))
  have hrat : (φ n : ℚ) * d ≤ (φ d : ℚ) * n := by
    rw [Nat.totient_eq_mul_prod_factors n, Nat.totient_eq_mul_prod_factors d]
    change ((n : ℚ) * ∏ p ∈ n.primeFactors, f p) * d ≤
      ((d : ℚ) * ∏ p ∈ d.primeFactors, f p) * n
    calc
      _ = ((n : ℚ) * d) * ∏ p ∈ n.primeFactors, f p := by ring
      _ ≤ ((n : ℚ) * d) * ∏ p ∈ d.primeFactors, f p :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  exact_mod_cast hrat

theorem main : H1 → H2 → OMA.R_Erdos51_erdos_51_R1.H2 := by
  classical
  intro h1 h2 K
  obtain ⟨d, hd, hKd⟩ := h1 K
  obtain ⟨n, hn, hdiv⟩ := h2 d hd
  have ha : 0 < φ n := Nat.totient_pos.mpr hn
  have hpre : ∃ k : ℕ, φ k = φ n := ⟨n, rfl⟩
  let m := Nat.find hpre
  have hm : φ m = φ n := Nat.find_spec hpre
  have hm0 : m ≠ 0 := (Nat.totient_pos.mp (hm.symm ▸ ha)).ne'
  refine ⟨φ n, m, ha, hm, ?_, fun _ hk => Nat.find_min' hpre hk⟩
  have hphi : 0 < φ d := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
  refine Nat.le_of_mul_le_mul_right ?_ hphi
  calc
    (K * φ n) * φ d = φ n * (K * φ d) := by ac_rfl
    _ ≤ φ n * d := Nat.mul_le_mul_left _ hKd
    _ = φ m * d := by rw [hm]
    _ ≤ φ d * m := totient_mul_le_of_dvd hm0 (hdiv m hm)
    _ = m * φ d := Nat.mul_comm _ _

end OMA.R_Erdos51_erdos_51_R1_H2_R1
