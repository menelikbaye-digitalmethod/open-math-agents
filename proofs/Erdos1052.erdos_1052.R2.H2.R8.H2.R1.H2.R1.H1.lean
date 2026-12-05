import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1

-- Credit: @ptc-prover-bot
/-!
Erdos1052 R2.H2.R8.H2.R1.H2.R1, step H1: for the odd core 3^7 * 139^2, a >= 5, and a set S of extra primes
balancing the unitary divisor sum, we have a >= 20 and |S| >= 14.

Proof idea.
* balance_of_test rewrites the balance as (2^a+1) * 2188 * 19322 * prod (p+1) = 2^(a+1) * 3^7 * 139^2 * prod p.
* Forced closure: a prime r not dividing 2 * 3 * 139 that divides the left side lies in S. This gives
  547 | 2188, 9661 | 19322, 137 | 548, 4831 | 9662, 23 | 138, 151 | 4832, 19 | 152, 5 | 20.
* 2-adic count: 2188 * 19322 * prod over these eight primes of (p+1) is divisible by 2^21 and divides the left
  side, while the right side is 2^(a+1) times an odd number, so a >= 20.
* Rearrangement: the other primes are at least 7 and differ from 19 and 23; at most five of them give a factor
  at most (8/7)(12/11)(14/13)(18/17)(30/29), and the balance fails.
-/

namespace R8Chain

open Finset

/-- The admissible primes from 7 on, skipping the forced 19 and 23, indexed from 0. -/
def w : ℕ → ℕ
  | 0 => 7
  | 1 => 11
  | 2 => 13
  | 3 => 17
  | 4 => 29
  | _ => 31

def g (k : ℕ) : ℚ := ∏ i ∈ range k, (1 + 1 / (w i : ℚ))

theorem count_below (k : ℕ) (hk : k ≤ 4) :
    ((range (w k)).filter (fun p => p.Prime ∧ 7 ≤ p ∧ p ≠ 19 ∧ p ≠ 23)).card = k := by
  interval_cases k <;> decide

theorem prod_le_g : ∀ k : ℕ, k ≤ 5 → ∀ R : Finset ℕ, R.card = k →
    (∀ p ∈ R, p.Prime ∧ 7 ≤ p ∧ p ≠ 19 ∧ p ≠ 23) →
    ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤ g k := by
  intro k
  induction k with
  | zero =>
    intro _ R hR _
    rw [Finset.card_eq_zero.mp hR]
    simp [g]
  | succ k ih =>
    intro hk R hR hp
    have hne : R.Nonempty := Finset.card_pos.mp (by omega)
    set m := R.max' hne with hm
    have hmR : m ∈ R := Finset.max'_mem R hne
    have hwm : w k ≤ m := by
      by_contra hlt
      push_neg at hlt
      have hsub : R ⊆ (range (w k)).filter (fun p => p.Prime ∧ 7 ≤ p ∧ p ≠ 19 ∧ p ≠ 23) := by
        intro x hx
        have hxm : x ≤ m := Finset.le_max' R x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp x hx⟩
      have := Finset.card_le_card hsub
      rw [count_below k (by omega)] at this
      omega
    have hcard : (R.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmR]; omega
    have hrest := ih (by omega) (R.erase m) hcard (fun p hp' => hp p (Finset.mem_of_mem_erase hp'))
    rw [← Finset.mul_prod_erase R _ hmR]
    have hw5 : (0 : ℚ) < (w k : ℚ) := by
      have : 0 < w k := by
        rcases k with _ | _ | _ | _ | _ | k <;> simp [w]
      exact_mod_cast this
    have hfac : 1 + 1 / (m : ℚ) ≤ 1 + 1 / (w k : ℚ) := by
      have : (w k : ℚ) ≤ (m : ℚ) := by exact_mod_cast hwm
      have := one_div_le_one_div_of_le hw5 this
      linarith
    have hnn : (0 : ℚ) ≤ ∏ p ∈ R.erase m, (1 + 1 / (p : ℚ)) :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have hg : g (k + 1) = g k * (1 + 1 / (w k : ℚ)) := by
      simp [g, Finset.prod_range_succ]
    rw [hg]
    calc (1 + 1 / (m : ℚ)) * ∏ p ∈ R.erase m, (1 + 1 / (p : ℚ))
        ≤ (1 + 1 / (w k : ℚ)) * g k :=
          mul_le_mul hfac hrest hnn (by positivity)
      _ = g k * (1 + 1 / (w k : ℚ)) := by ring

theorem g_le_five (k : ℕ) (hk : k ≤ 5) : g k ≤ 725760 / 493493 := by
  interval_cases k <;> norm_num [g, w, Finset.prod_range_succ]

/-- The eight forced primes. -/
def F : Finset ℕ := {5, 19, 23, 137, 151, 547, 4831, 9661}

theorem F_card : F.card = 8 := by decide

theorem F_succ_prod : ∏ p ∈ F, (p+1) = 6*20*24*138*152*548*4832*9662 := by
  simp [F]

theorem F_abund : ∏ p ∈ F, (1 + 1 / (p : ℚ)) =
    (6*20*24*138*152*548*4832*9662 : ℚ) / (5*19*23*137*151*547*4831*9661) := by
  simp [F]
  norm_num

end R8Chain

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1.H1 := by
  intro a S b u ha hcase hp E
  obtain ⟨hps, hout, E'⟩ := Core42255027.balance_of_test (by omega) hp E
  have dvd_core : ∀ r : ℕ, r ∣ ((1+3^7)*(1+139^2) : ℕ) →
      r ∣ (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) :=
    fun r h => Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _
  have dvd_S : ∀ r p : ℕ, p ∈ S → r ∣ p+1 →
      r ∣ (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) :=
    fun r p hpS h => Dvd.dvd.mul_left (h.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hpS)) _
  have mem_of : ∀ r : ℕ, r.Prime → r ∣ (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) →
      ¬ r ∣ 2^(a+1)*(3^7*139^2 : ℕ) → r ∈ S := by
    intro r hr hr2 hcop
    have hd : r ∣ 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
      rw [← E']
      exact hr2
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd hd with h | h
    · exact absurd h hcop
    · obtain ⟨p, hpS, hdp⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hps p hpS).1).mp hdp]
  have cop : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) → ¬ r ∣ 2^(a+1)*(3^7*139^2 : ℕ) := by
    intro r hr hr2 hc h
    rcases (Nat.prime_iff.mp hr).dvd_or_dvd h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact hc h
  have force_core : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) →
      r ∣ ((1+3^7)*(1+139^2) : ℕ) → r ∈ S :=
    fun r hr h2 hc hd => mem_of r hr (dvd_core r hd) (cop r hr h2 hc)
  have force_S : ∀ r p : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ (3^7*139^2 : ℕ) → p ∈ S → r ∣ p+1 → r ∈ S :=
    fun r p hr h2 hc hpS hd => mem_of r hr (dvd_S r p hpS hd) (cop r hr h2 hc)
  have m547 : 547 ∈ S := force_core 547 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m9661 : 9661 ∈ S := force_core 9661 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have m137 : 137 ∈ S := force_S 137 547 (by norm_num) (by norm_num) (by norm_num) m547 (by norm_num)
  have m4831 : 4831 ∈ S := force_S 4831 9661 (by norm_num) (by norm_num) (by norm_num) m9661 (by norm_num)
  have m23 : 23 ∈ S := force_S 23 137 (by norm_num) (by norm_num) (by norm_num) m137 (by norm_num)
  have m151 : 151 ∈ S := force_S 151 4831 (by norm_num) (by norm_num) (by norm_num) m4831 (by norm_num)
  have m19 : 19 ∈ S := force_S 19 151 (by norm_num) (by norm_num) (by norm_num) m151 (by norm_num)
  have m5 : 5 ∈ S := force_S 5 19 (by norm_num) (by norm_num) (by norm_num) m19 (by norm_num)
  have hF : R8Chain.F ⊆ S := by
    intro x hx
    simp only [R8Chain.F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h | h | h | h | h | h <;> subst h <;> assumption
  -- 2-adic count: a >= 20
  have ha20 : 20 ≤ a := by
    have h1 : 2^21 ∣ ((1+3^7)*(1+139^2) : ℕ) * ∏ p ∈ R8Chain.F, (p+1) := by
      rw [R8Chain.F_succ_prod]
      norm_num
    have h2 : ((1+3^7)*(1+139^2) : ℕ) * ∏ p ∈ R8Chain.F, (p+1) ∣
        (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) := by
      have hd : ∏ p ∈ R8Chain.F, (p+1) ∣ ∏ p ∈ S, (p+1) :=
        Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x + 1) hF
      refine (mul_dvd_mul_left ((1+3^7)*(1+139^2) : ℕ) hd).trans ?_
      exact ⟨2^a+1, by ring⟩
    have h3 := h1.trans h2
    rw [E', mul_assoc] at h3
    have hcop : Nat.Coprime (2^21) ((3^7*139^2 : ℕ) * ∏ p ∈ S, p) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right (by norm_num)
      apply Nat.coprime_prod_right_iff.mpr
      intro p hpS
      exact (Nat.coprime_primes Nat.prime_two (hps p hpS).1).mpr (Ne.symm (hps p hpS).2)
    have h4 := hcop.dvd_of_dvd_mul_right h3
    have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h4
    omega
  have hcard : S.card ≤ 13 := by
    rcases hcase with h | h
    · omega
    · exact h
  set R := S \ R8Chain.F with hRdef
  have hRcard : R.card ≤ 5 := by
    rw [hRdef, Finset.card_sdiff_of_subset hF, R8Chain.F_card]; omega
  have hR : ∀ p ∈ R, p.Prime ∧ 7 ≤ p ∧ p ≠ 19 ∧ p ≠ 23 := by
    intro p hpR
    obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hpR
    obtain ⟨hpr, hp2⟩ := hps p hpS
    have hp3 : p ≠ 3 := fun h => hout p hpS (by simp [h])
    have hp5 : p ≠ 5 := fun h => hpF (by simp [h, R8Chain.F])
    have hp19 : p ≠ 19 := fun h => hpF (by simp [h, R8Chain.F])
    have hp23 : p ≠ 23 := fun h => hpF (by simp [h, R8Chain.F])
    refine ⟨hpr, ?_, hp19, hp23⟩
    by_contra hlt
    push_neg at hlt
    have h2 := hpr.two_le
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · norm_num at hpr
    · exact hp5 rfl
    · norm_num at hpr
  have hQR : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤ 725760 / 493493 :=
    (R8Chain.prod_le_g R.card hRcard R rfl hR).trans (R8Chain.g_le_five R.card hRcard)
  have EQ : ((2:ℚ)^a+1)*42276536*(∏ p ∈ S, ((p:ℚ)+1)) = (2:ℚ)^a*84510054*(∏ p ∈ S,(p:ℚ)) := by
    have := congrArg (fun n : ℕ => (n : ℚ)) E'
    push_cast at this
    linear_combination this
  have hsplit : ∏ p ∈ S, ((p:ℚ)+1) = (∏ p ∈ S, (p:ℚ)) * ∏ p ∈ S, (1 + 1/(p:ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hpS => ?_)
    have : (p:ℚ) ≠ 0 := by exact_mod_cast (hps p hpS).1.ne_zero
    field_simp
  have hPpos : (0:ℚ) < ∏ p ∈ S, (p:ℚ) :=
    Finset.prod_pos (fun p hpS => by exact_mod_cast (hps p hpS).1.pos)
  have hQS : ∏ p ∈ S, (1 + 1/(p:ℚ)) =
      (∏ p ∈ R, (1 + 1 / (p : ℚ))) * ∏ p ∈ R8Chain.F, (1 + 1 / (p : ℚ)) := by
    rw [hRdef, Finset.prod_sdiff hF]
  have key : ((2:ℚ)^a+1)*42276536*(∏ p ∈ S, (1 + 1/(p:ℚ))) = (2:ℚ)^a*84510054 := by
    rw [hsplit] at EQ
    have h0 : (∏ p ∈ S, (p:ℚ)) * (((2:ℚ)^a+1)*42276536*(∏ p ∈ S, (1 + 1/(p:ℚ))) - (2:ℚ)^a*84510054) = 0 := by
      linear_combination EQ
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hPpos.ne'
    · linarith
  rw [hQS, R8Chain.F_abund] at key
  have hx : (1048576:ℚ) ≤ (2:ℚ)^a := by
    have : (2:ℚ)^20 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha20
    norm_num at this
    exact this
  have hb := mul_le_mul_of_nonneg_left hQR
    (by positivity : (0:ℚ) ≤ ((2:ℚ)^a+1)*42276536*
      ((6*20*24*138*152*548*4832*9662 : ℚ) / (5*19*23*137*151*547*4831*9661)))
  nlinarith [hb, key, hx]

