import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Basic

/-!
Jared Whalen (@CodeWhale44) directed the research. Codex developed the reciprocal-mass
bound and formalized it. H1 is the analytic obstruction: if the additional repeated odd
primes all exceed 10 quadrillion, their reciprocals must sum to more than six cutoff units.
H2 and H3 are the remaining upper-bound problems. The lemma below converts H1 into the
ten-prime minimum and an explicit bound for one extra prime in H3.
The finite-search method is due to @AlfredMelson, crediting @sanchan and @mattdorman for
the underlying prime chains. @DPS0340 and #51151 supplied the branch assumptions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    {65537,2478250459649,9113387193240421672340993} ⊆ S →
    (∀ z ∈ S \ {65537,2478250459649,9113387193240421672340993}, 10^16 < z) →
    (∏ z ∈ S, (1 + 5/(z:ℚ))) ≤ 5001/5000 →
    (∀ q ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), q ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬q^2 ∣ n → q < 41348 →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    80 ≤ n.factorization 2 → 256 ≤ n.factorization 65537 →
    32 ≤ n.factorization 2478250459649 → 32 ≤ n.factorization 9113387193240421672340993 →
    6/(10:ℚ)^16 < ∑ z ∈ S \ {65537,2478250459649,9113387193240421672340993}, 1/(z:ℚ)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 512 = 256 →
    (∀ d ∈ ({3, 5, 23, 71} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    32 ∣ n.factorization 2478250459649 → 32 ∣ n.factorization 9113387193240421672340993 →
    {65537, 2478250459649, 9113387193240421672340993} ⊆ S → 4 ≤ S.card →
    (∃ z ∈ S \ {65537,2478250459649,9113387193240421672340993}, z ≤ 10^16) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 512 = 256 →
    (∀ d ∈ ({3, 5, 23, 71} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    32 ∣ n.factorization 2478250459649 → 32 ∣ n.factorization 9113387193240421672340993 →
    {65537, 2478250459649, 9113387193240421672340993} ⊆ S → 4 ≤ S.card →
    let E := S \ {65537,2478250459649,9113387193240421672340993}
    (∀ z ∈ E, 10^16 < z) → 10 ≤ S.card →
    (6/(10:ℚ)^16 < ∑ z ∈ E, 1/(z:ℚ)) →
    (∃ z ∈ E, 6*z < 10^16*(S.card-3)) → padicValNat 2 n ≤ A

/-- Turning the reciprocal estimate into an explicit count and a bound for the smallest extra prime. -/
theorem count_and_witness (E : Finset Nat) (far : ∀ q ∈ E, 10^16 < q)
    (mass : (6:ℚ)/10^16 < ∑ q ∈ E, 1/(q:ℚ)) :
    7 ≤ E.card ∧ ∃ q ∈ E, 6*q < 10^16*E.card := by
  have mp : (0:ℚ) < 10^16 := by norm_num
  have ub : (∑ q ∈ E, (1:ℚ)/q) ≤ (E.card:ℚ)/10^16 := by
    calc
      _ ≤ ∑ _q ∈ E, (1:ℚ)/10^16 := by
        apply Finset.sum_le_sum
        intro q hq
        have lt : (10:ℚ)^16 < q := by exact_mod_cast far q hq
        exact one_div_le_one_div_of_le mp lt.le
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  have cnt : 7 ≤ E.card := by exact_mod_cast (div_lt_div_iff_of_pos_right mp).mp (mass.trans_le ub)
  refine ⟨cnt,?_⟩
  by_contra! lower
  have size : 0 < E.card := lt_of_lt_of_le (by decide : 0<7) cnt
  have cq : (0:ℚ) < E.card := by exact_mod_cast size
  have u : (∑ q ∈ E, (1:ℚ)/q) ≤ ∑ _q ∈ E, 6/(10^16*(E.card:ℚ)) := by
    apply Finset.sum_le_sum
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (Nat.zero_le (10^16) |>.trans_lt (far q hq))
    apply (div_le_div_iff₀ qp (mul_pos mp cq)).mpr
    simpa only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (show ((10^16*E.card:Nat):ℚ) ≤ ((6*q:Nat):ℚ) by exact_mod_cast lower q hq)
  rw [Finset.sum_const,nsmul_eq_mul] at u
  have cancel : (E.card:ℚ)*(6/(10^16*E.card))=6/10^16 := by field_simp
  exact (not_le_of_gt mass) (cancel ▸ u)

theorem add_three {m : Nat} (h : 7 ≤ m-3) : 10 ≤ m := by omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 150000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro analytic ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hf hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967 h80 hthin hlarge h8191 h7933 h16381 h19423 hsmall hsimple hnot ha hz hv he hve p32 r32 coreS hcount
  let K : Finset Nat := {65537,2478250459649,9113387193240421672340993}
  let E := S \ K
  by_cases near : ∃ q ∈ E, q ≤ 10^16
  · exact (hA n hn hns S hS hf hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967 h80 hthin hlarge h8191 h7933 h16381 h19423 hsmall hsimple hnot ha hz hv he hve p32 r32 coreS hcount near).trans (le_max_left _ _)
  have far : ∀ q ∈ E, 10^16 < q := fun q h => Nat.lt_of_not_ge (fun le => near ⟨q,h,le⟩)
  have seeds : ∀ q ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), q ∣ n := by
    intro q h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
    · exact h19423
  have low : ∀ q : Nat, q.Prime → q ∣ n → ¬q^2 ∣ n → q < 41348 →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset Nat) := by
    intro q pr qn sq lt
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hsimple q pr qn sq lt
  have positive {q} (hq : q ∈ K) : 0 < n.factorization q := by
    have dat := (hS q).mp (coreS hq)
    exact dat.1.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self q (by decide : 2 ≠ 0)).trans dat.2.2)
  have zp := Nat.mod_le (n.factorization 65537) 512
  rw [he] at zp
  have a : 80 ≤ n.factorization 2 := by rw [n.factorization_def Nat.prime_two]; exact h80
  have mass : (6:ℚ)/10^16 < ∑ q ∈ E, 1/(q:ℚ) :=
    analytic n hn S hS coreS far hthin seeds low a zp
      (Nat.le_of_dvd (positive (show 2478250459649 ∈ K by decide)) p32)
      (Nat.le_of_dvd (positive (show 9113387193240421672340993 ∈ K by decide)) r32)
  obtain ⟨cnt,w⟩ := count_and_witness E far mass
  have card : E.card = S.card-3 := by
    rw [show E = S \ K by rfl,Finset.card_sdiff_of_subset coreS,show K.card=3 by decide]
  rw [card] at w cnt
  have ten : 10 ≤ S.card := add_three cnt
  exact (hB n hn hns S hS hf hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967 h80 hthin hlarge h8191 h7933 h16381 h19423 hsmall hsimple hnot ha hz hv he hve p32 r32 coreS hcount far ten mass w).trans (le_max_right _ _)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
