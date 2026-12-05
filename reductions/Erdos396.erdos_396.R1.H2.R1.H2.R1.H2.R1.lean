import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2
-- Credit: @ChristFollower873461
-- uses note #221271

/-!
# Factorial-smoothed square sieve for the eighteen residual linear forms

Along the progression `n = M * (t + 1) - 1` (`M = 2431 * 18!`), any prime `p > 34` dividing
`q_i = M / (i + 1) * (t + 1) - 1` (`0 <= i < 18`) satisfies `n % p = i <= 17`, so the lowest
base-`p` digit `a = 1` never produces a carry on doubling `n` (`no_unit_digit_carry`).

Restricting to a factorial-smoothed sub-progression `t + 1 = B! * (u + 1)` with `B >= 35`
eliminates all prime divisors `p <= B` from every residual `q_i` simultaneously and makes
every prime `p > B` coprime to each linear coefficient `(M / (i + 1)) * B!`. A finite square
sieve over `u < T` then removes at most `18 * (T / B + sqrt(M * B! * T) + 1)` parameters where
some prime square `p^2` (`p > B`) divides one of the eighteen residuals.

- `H1` (unconditional sieve theorem, proved in full below as `squarefree_rough_sieve`):
  outside at most `18 * (T / B + sqrt(M * B! * T) + 1)` indices `u < T`, all eighteen residual
  values `q_i(u)` are simultaneously `B`-rough and squarefree (`q.factorization p = 1`).
- `H2` (radical higher-digit carry density): for some prime cutoff `B >= 35` and horizon `T`,
  more than `18 * (T / B + sqrt(M * B! * T) + 1)` parameters `u < T` give at least one carry at
  a digit position `a >= 2` for each prime divisor `p > B` of each `q_i(u)`, with no multiplicity
  or small-prime obligations remaining.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- Factorial-smoothed square sieve on the eighteen residual linear forms: for every cutoff
`B >= 35` and horizon `T`, outside at most `18 * (T / B + sqrt(M * B! * T) + 1)` parameters
`u < T`, every prime factor of each residual `q_i` exceeds `B` and occurs with multiplicity `1`. -/
def H1 : Prop := ∀ B T : ℕ, 35 ≤ B →
    let M := 2431 * Nat.factorial 18
    ∃ bad : Finset ℕ,
      bad.card ≤ 18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) ∧
      ∀ u < T, u ∉ bad → ∀ i ∈ range 18,
        let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
        ∀ p ∈ q.primeFactors, B < p ∧ q.factorization p = 1

/-- Radical single-carry density above digit position two along the smoothed progression. -/
def H2 : Prop := ∃ B : ℕ, 35 ≤ B ∧
    let M := 2431 * Nat.factorial 18
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) < G.card ∧
      ∀ u ∈ G,
        let n := M * (B.factorial * (u + 1)) - 1
        ∀ i ∈ range 18,
          let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
          ∀ p : ℕ, p.Prime → B < p → p ∣ q →
            ∃ a ∈ Ico 2 (Nat.log p (n + n) + 1), p ^ a ≤ n % p ^ a + n % p ^ a

/-- Any prime `p > 34` dividing `q_i` leaves remainder `i <= 17` on `n`, so `a = 1` never carries. -/
theorem no_unit_digit_carry {t i p : ℕ} (hi : i ∈ range 18) (hp34 : 34 < p)
    (hdvd : p ∣ (2431 * Nat.factorial 18) / (i + 1) * (t + 1) - 1) :
    let n := (2431 * Nat.factorial 18) * (t + 1) - 1
    n % p + n % p < p := by
  let M := 2431 * Nat.factorial 18
  have hcoeff := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i hi
  have hdecomp := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.term_decomposition
    (Nat.succ_pos t) hcoeff.1 hcoeff.2.1
  have hi18 : i < 18 := mem_range.mp hi
  have hM19 : 19 ≤ M := by decide
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hni : p ∣ (M * (t + 1) - 1) - i := by
    rw [hdecomp]
    exact dvd_mul_of_dvd_right hdvd (i + 1)
  obtain ⟨k, hk⟩ := hni
  have hn_eq : M * (t + 1) - 1 = i + p * k := by omega
  have hmod : (M * (t + 1) - 1) % p = i := by
    rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  change (M * (t + 1) - 1) % p + (M * (t + 1) - 1) % p < p
  rw [hmod]
  omega

/-- A congruence `c * (u + 1) ≡ 1 [MOD d]` with `d` coprime to `c` hits at most once per `d`-block. -/
theorem congruence_count (c T d : ℕ) (hd : d.Coprime c) :
    ((range T).filter (fun u => c * (u + 1) ≡ 1 [MOD d])).card ≤ T / d + 1 := by
  rw [← card_range (T / d + 1)]
  apply card_le_card_of_injOn (fun u => u / d)
  · intro u hu
    have huT := mem_range.mp (mem_filter.mp hu).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro u hu v hv heq
    have hcong := ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm).cancel_left_of_coprime hd
    have hmod : u % d = v % d := Nat.ModEq.add_right_cancel' 1 hcong
    have hu' := Nat.mod_add_div u d
    have hv' := Nat.mod_add_div v d
    change u / d = v / d at heq
    rw [heq, hmod] at hu'
    omega

/-- Telescoping upper bound for reciprocal-square block counts above `B`. -/
theorem telescoping_count (T B L : ℕ) (hB : 0 < B) :
    (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + T / (B + L) ≤ T / B + L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    let d := B + L + 1
    have hd : 0 < d := by dsimp [d]; omega
    have hc : T / d ^ 2 * d ≤ T / d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [Nat.mul_assoc, ← sq]; exact Nat.div_mul_le_self _ _)
    have hp : 0 < B + L := by omega
    have ht : T / d ^ 2 + T / d ≤ T / (B + L) := (Nat.le_div_iff_mul_le hp).mpr (by
      have hdiv := Nat.div_mul_le_self T d
      change T / d * d ≤ T at hdiv
      calc
        _ = T / d ^ 2 * (B + L) + T / d * (B + L) := Nat.add_mul _ _ _
        _ ≤ T / d + T / d * (B + L) := Nat.add_le_add_right
          ((Nat.mul_le_mul_left _ (by dsimp [d]; omega : B + L ≤ d)).trans hc) _
        _ = T / d * d := by change _ = T / d * (B + L + 1); ring
        _ ≤ T := hdiv)
    change (∑ j ∈ range L, (T / (B + j + 1) ^ 2 + 1)) + (T / d ^ 2 + 1) + T / d ≤ T / B + (L + 1)
    omega

/-- Every prime factor of a `B!`-smoothed residual exceeds `B`. -/
theorem rough_of_factorial_step {B u i p : ℕ} (hi : i ∈ range 18)
    (hp : p ∈ ((2431 * Nat.factorial 18) / (i + 1) * (B.factorial * (u + 1)) - 1).primeFactors) :
    B < p := by
  have hcoeff := (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i hi).2.1
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  by_contra! hle
  have hfac : p ∣ B.factorial := Nat.dvd_factorial hprime.pos hle
  have hpos : 0 < (2431 * Nat.factorial 18) / (i + 1) * (B.factorial * (u + 1)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u))
  have hmul : p ∣ (2431 * Nat.factorial 18) / (i + 1) * (B.factorial * (u + 1)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hfac (u + 1)) _
  have hsucc : p ∣ ((2431 * Nat.factorial 18) / (i + 1) * (B.factorial * (u + 1)) - 1) + 1 := by
    rwa [Nat.sub_add_cancel hpos]
  exact hprime.not_dvd_one ((Nat.dvd_add_right hdvd).mp hsucc)

/-- Every prime `p > B >= 35` is coprime to `(M / (i + 1)) * B!`. -/
theorem coprime_sq_coeff {B i p : ℕ} (hB : 35 ≤ B) (hi : i ∈ range 18)
    (hp : p.Prime) (hpB : B < p) :
    Nat.Coprime (p ^ 2) ((2431 * Nat.factorial 18) / (i + 1) * B.factorial) := by
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with hMdiv | hBfac
  · have hcoeff := (OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i hi).1
    have hpM : p ∣ 2431 * Nat.factorial 18 := hcoeff ▸ dvd_mul_of_dvd_right hMdiv (i + 1)
    have hMsq : 2431 * Nat.factorial 18 ∣ (Nat.factorial 18) ^ 2 := by decide +kernel
    have hp18 : p ∣ Nat.factorial 18 := hp.dvd_of_dvd_pow (hpM.trans hMsq)
    have hle18 : p ≤ 18 := (hp.dvd_factorial).mp hp18
    omega
  · have hleB : p ≤ B := (hp.dvd_factorial).mp hBfac
    omega

/-- Unconditional verification of `H1`. -/
theorem squarefree_rough_sieve : H1 := by
  classical
  intro B T hB
  let M := 2431 * Nat.factorial 18
  let L := Nat.sqrt (M * B.factorial * T) + 1
  let c (i : ℕ) := M / (i + 1) * B.factorial
  let hit (i j : ℕ) : Finset ℕ :=
    if (B + j + 1).Prime then
      (range T).filter (fun u => c i * (u + 1) ≡ 1 [MOD (B + j + 1) ^ 2])
    else ∅
  let bad := (range 18).biUnion (fun i => (range L).biUnion (hit i))
  refine ⟨bad, ?_, ?_⟩
  · have hhit (i : ℕ) (hi : i ∈ range 18) (j : ℕ) :
        (hit i j).card ≤ T / (B + j + 1) ^ 2 + 1 := by
      dsimp only [hit]
      split_ifs with hp
      · exact congruence_count (c i) T ((B + j + 1) ^ 2)
          (coprime_sq_coeff hB hi hp (by omega))
      · simp
    have hrow (i : ℕ) (hi : i ∈ range 18) :
        ((range L).biUnion (hit i)).card ≤ T / B + L := by
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j _ => hhit i hi j)).trans
      exact (Nat.le_add_right _ _).trans (telescoping_count T B L (by omega))
    calc bad.card
        ≤ ∑ i ∈ range 18, ((range L).biUnion (hit i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range 18, (T / B + L) := sum_le_sum hrow
      _ = 18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) := by
          simp [L, Nat.add_assoc]
  · intro u huT hunot i hi
    dsimp only
    intro p hp_mem
    have hpB : B < p := rough_of_factorial_step hi hp_mem
    refine ⟨hpB, ?_⟩
    let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
    change q.factorization p = 1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hq0 : q ≠ 0 := (Nat.mem_primeFactors.mp hp_mem).2.2
    have hge1 : 1 ≤ q.factorization p :=
      hp.factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hnot_sq : ¬ p ^ 2 ∣ q := by
      intro hsq
      apply hunot
      have hcoeff := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.coefficients i hi
      have hdiv_le : M / (i + 1) ≤ M := Nat.div_le_self M (i + 1)
      have hprod_le : M / (i + 1) * (B.factorial * (u + 1)) ≤ M * B.factorial * T := by
        calc M / (i + 1) * (B.factorial * (u + 1))
            ≤ M * (B.factorial * T) :=
              Nat.mul_le_mul hdiv_le (Nat.mul_le_mul_left B.factorial (by omega : u + 1 ≤ T))
          _ = M * B.factorial * T := (Nat.mul_assoc M B.factorial T).symm
      have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      have hp_le : p ≤ Nat.sqrt (M * B.factorial * T) :=
        Nat.le_sqrt'.mpr ((Nat.le_of_dvd hq_pos hsq).trans ((Nat.sub_le _ 1).trans hprod_le))
      let j := p - (B + 1)
      have hj_eq : B + j + 1 = p := by dsimp [j]; omega
      have hjL : j < L := by dsimp [j, L]; omega
      refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, mem_range.mpr hjL, ?_⟩⟩
      dsimp only [hit]
      rw [hj_eq, if_pos hp]
      refine mem_filter.mpr ⟨mem_range.mpr huT, ?_⟩
      have hc_eq : c i * (u + 1) = M / (i + 1) * (B.factorial * (u + 1)) := by
        dsimp [c]; rw [Nat.mul_assoc]
      have hc_pos : 1 ≤ c i * (u + 1) := by
        rw [hc_eq]
        exact Nat.mul_pos (lt_of_lt_of_le (by decide : 0 < 2) hcoeff.2.1)
          (Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u))
      apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' hc_pos, hc_eq]
      exact hsq
    have hlt2 : q.factorization p < 2 :=
      Nat.lt_of_not_ge (fun hge2 => hnot_sq ((hp.pow_dvd_iff_le_factorization hq0).mpr hge2))
    omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hsieve hrad
  obtain ⟨B, hB, T, G, hGT, hcard, hcarry⟩ := hrad
  obtain ⟨bad, hbad_card, hgood⟩ := hsieve B T hB
  have hnsub : ¬ G ⊆ bad := fun hsub =>
    (hbad_card.trans_lt hcard).not_ge (card_le_card hsub)
  obtain ⟨u, huG, hunot⟩ := not_subset.mp hnsub
  have huT : u < T := mem_range.mp (hGT huG)
  have hstep_pos : 0 < B.factorial * (u + 1) :=
    Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u)
  refine ⟨B.factorial * (u + 1) - 1, ?_⟩
  dsimp only
  rw [Nat.sub_add_cancel hstep_pos]
  intro i hi p hp_mem
  obtain ⟨hpB, hfac1⟩ := hgood u huT hunot i hi p hp_mem
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpq : p ∣ (2431 * Nat.factorial 18) / (i + 1) * (B.factorial * (u + 1)) - 1 :=
    Nat.dvd_of_mem_primeFactors hp_mem
  obtain ⟨a, ha_mem, ha_carry⟩ := hcarry u huG i hi p hp hpB hpq
  rw [hfac1]
  have ha_in : a ∈ (Ico 1 (Nat.log p (((2431 * Nat.factorial 18) * (B.factorial * (u + 1)) - 1) +
      ((2431 * Nat.factorial 18) * (B.factorial * (u + 1)) - 1)) + 1)).filter
      (fun a => p ^ a ≤ ((2431 * Nat.factorial 18) * (B.factorial * (u + 1)) - 1) % p ^ a +
        ((2431 * Nat.factorial 18) * (B.factorial * (u + 1)) - 1) % p ^ a) :=
    mem_filter.mpr ⟨Ico_subset_Ico_left (by decide : 1 ≤ 2) ha_mem, ha_carry⟩
  exact Finset.card_pos.mpr ⟨a, ha_in⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1
