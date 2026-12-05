import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1

/-!
# Two exact prime prefixes for the normalized least-19 branch

The first hypothesis identifies two possible initial segments of the remaining
primes. In both segments the displayed primes spend four of the six available
powers of three in their successors. The second and third hypotheses exclude
an explicit rational interval for each continuation using just the prime-factor
relations. They concern arbitrary finite prime sets and have no exponent or
unitary-perfect number as input.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1
open Finset

private theorem exact_abundance {a C : ℕ} {R : Finset ℕ} (packet : ((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5 ∈ R ∧
      C * 257 = 2^a + 1 ∧
      C * 2^18 * (∏ q ∈ R, (q+1)) = 2^(a+1) * 3^6 * (∏ q ∈ R, q) ∧
      (∑ q ∈ R, (q+1).factorization 3) ≤ 6)) :
    (∏ q ∈ R, ((q : ℚ)+1)/q) = (187353/131072 : ℚ) * (2:ℚ)^a / ((2:ℚ)^a+1) := by
  obtain ⟨primes, _, _, source, balance, _⟩ := packet
  let X : ℚ := (2 : ℚ)^a
  let D : ℚ := ∏ q ∈ R, (q : ℚ)
  let U : ℚ := ∏ q ∈ R, ((q : ℚ)+1)
  have dpos : 0 < D := prod_pos (fun q inR => by exact_mod_cast (primes q inR).1.pos)
  have xpos : 0 < X := by dsimp [X]; positivity
  have sourceQ : (C : ℚ)*257 = X+1 := by dsimp only [X]; exact_mod_cast source
  have balanceQ : (C : ℚ)*262144*U = X*1458*D := by
    have eq := congrArg (fun n : ℕ => (n : ℚ)) balance
    push_cast at eq
    rw [pow_succ] at eq
    dsimp only [X, D, U]
    nlinarith only [eq]
  have eliminate : (X+1)*131072*U = X*187353*D := by
    have eq := congrArg (fun x : ℚ => x*U) sourceQ
    nlinarith only [eq, balanceQ]
  rw [prod_div_distrib]
  change U/D = (187353/131072 : ℚ)*X/(X+1)
  apply (div_eq_div_iff dpos.ne' (by positivity : X+1 ≠ 0)).mpr
  nlinarith only [eliminate]

private theorem abundance_dyadic_interval {a C precision : ℕ} {R : Finset ℕ}
    (packet : ((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5 ∈ R ∧
      C * 257 = 2^a + 1 ∧
      C * 2^18 * (∏ q ∈ R, (q+1)) = 2^(a+1) * 3^6 * (∏ q ∈ R, q) ∧
      (∑ q ∈ R, (q+1).factorization 3) ≤ 6)) (large : precision+1 ≤ a) :
    (187353/131072 : ℚ) - 1/(2:ℚ)^precision ≤ (∏ q ∈ R, ((q : ℚ)+1)/q) ∧
      (∏ q ∈ R, ((q : ℚ)+1)/q) < 187353/131072 := by
  rw [exact_abundance packet]
  let X : ℚ := (2 : ℚ)^a
  let Y : ℚ := (2 : ℚ)^precision
  let target : ℚ := 187353/131072
  have xpos : 0 < X := by dsimp [X]; positivity
  have ypos : 0 < Y := by dsimp [Y]; positivity
  have tpos : 0 < target := by norm_num [target]
  have tmax : target ≤ 2 := by norm_num [target]
  have next : Y*2 ≤ X := by
    dsimp only [Y, X]
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) large
  have rephrase : target*X/(X+1) = target-target/(X+1) := by
    field_simp
    ring
  have gap : target/(X+1) ≤ 1/Y := by
    apply (div_le_div_iff₀ (by positivity) ypos).mpr
    have le := mul_le_mul_of_nonneg_right tmax ypos.le
    linarith
  change target-1/Y ≤ target*X/(X+1) ∧ target*X/(X+1) < target
  rw [rephrase]
  exact ⟨sub_le_sub_left gap _, sub_lt_self _ (div_pos tpos (by positivity))⟩

/-- Identify the two initial segments using the normalized balance equation. -/
def H1 : Prop :=
  ∀ (a C : ℕ) (R : Finset ℕ), 262 ≤ a →
    ((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
      Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) ∧ 5 ∈ R ∧
      C * 257 = 2^a + 1 ∧
      C * 2^18 * (∏ q ∈ R, (q+1)) = 2^(a+1) * 3^6 * (∏ q ∈ R, q) ∧
      (∑ q ∈ R, (q+1).factorization 3) ≤ 6) →
    19 ∈ R.erase 5 → (∀ r ∈ R.erase 5, 19 ≤ r) → 23 ∉ R → 31 ∈ R →
    R.filter (fun q => q ≤ 6143) = ([5,19,31,37,47,61,73,127,383,487,751,6143] : List ℕ).toFinset ∨
    R.filter (fun q => q ≤ 1531) = ([5,19,31,37,47,61,73,127,383,751,1523,1531] : List ℕ).toFinset

/-- Abundance separation for the prime prefix ending at 6143. -/
def H2 : Prop :=
  ∀ R : Finset ℕ, R.filter (fun q => q ≤ 6143) = ([5,19,31,37,47,61,73,127,383,487,751,6143] : List ℕ).toFinset →
    (∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    (∀ r ∈ R, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ r+1 → q ∈ R) →
    (∀ q ∈ R, ∀ r ∈ R, ∀ s ∈ R, q ∣ r+1 → q ∣ s+1 → r = s) →
    (∀ r ∈ R, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ r+1 → ¬ q^2 ∣ r+1) →
    (∑ q ∈ R, (q+1).factorization 3) ≤ 6 →
    let abundance := ∏ q ∈ R, ((q : ℚ)+1)/q
    abundance < 187353/131072 - 1/(2:ℚ)^128 ∨ 187353/131072 ≤ abundance

/-- Abundance separation for the prime prefix ending at 1531. -/
def H3 : Prop :=
  ∀ R : Finset ℕ, R.filter (fun q => q ≤ 1531) = ([5,19,31,37,47,61,73,127,383,751,1523,1531] : List ℕ).toFinset →
    (∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) →
    (∀ r ∈ R, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ r+1 → q ∈ R) →
    (∀ q ∈ R, ∀ r ∈ R, ∀ s ∈ R, q ∣ r+1 → q ∣ s+1 → r = s) →
    (∀ r ∈ R, ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ r+1 → ¬ q^2 ∣ r+1) →
    (∑ q ∈ R, (q+1).factorization 3) ≤ 6 →
    let abundance := ∏ q ∈ R, ((q : ℚ)+1)/q
    abundance < 187353/131072 - 1/(2:ℚ)^128 ∨ 187353/131072 ≤ abundance

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro classify caseA caseB
  refine ⟨0, ?_⟩
  intro n p a _ _ _ _ _ high _ _ _ _ data
  obtain ⟨C, R, packet, has19, minimum, no23, has31⟩ := data
  obtain ⟨_, closed, unique, _, _, simple, _⟩ := E11EightMod48.ElevenEight.forest_rules packet
  have near := abundance_dyadic_interval (precision := 128) packet (by omega)
  rcases classify a C R (by omega) packet has19 minimum no23 has31 with one | two
  · rcases caseA R one packet.1 closed unique simple packet.2.2.2.2.2 with low | high
    · exact False.elim (not_lt_of_ge near.1 low)
    · exact False.elim (not_le_of_gt near.2 high)
  · rcases caseB R two packet.1 closed unique simple packet.2.2.2.2.2 with low | high
    · exact False.elim (not_lt_of_ge near.1 low)
    · exact False.elim (not_le_of_gt near.2 high)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1
