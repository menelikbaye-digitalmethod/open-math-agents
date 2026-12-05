import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Basic

/-!
Jared Whalen (@CodeWhale44) directed this research. Codex developed and verified the
small-prime profile in the four-or-more branch and the resulting exclusive split.
The finite table is due to @AlfredMelson, building on prime-chain arguments
credited to @sanchan and @mattdorman. The branch hypotheses come from @DPS0340,
#51151 and #56822. H1 identifies all possible simple odd prime divisors below
the cutoff. Fourteen additional primes are compulsory and exactly one of the
two displayed primes must occur. H2 and H3 retain the unresolved upper bound.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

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
    (S \ {65537,2478250459649,9113387193240421672340993}).card ≤ 120 →
    let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬ q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    ({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023} : Finset ℕ) ⊆ W ∧ W ⊆ ({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,4398113619967,4398180729727,10427695949023,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} : Finset ℕ) ∧
      ((4398113619967 ∈ W ∧ 4398180729727 ∉ W) ∨
       (4398180729727 ∈ W ∧ 4398113619967 ∉ W))

def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let v := n.factorization
    let P := 2478250459649
    let R := 9113387193240421672340993
    let K : Finset ℕ := {65537,P,R}
    let L : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
    let E := S \ K
    let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ L)
    let B : Finset ℕ := {131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}
    let well (T : Finset ℕ) := ∀ z ∈ T, 128 ≤ z ∧ T.card+3 ≤ z
    let cap (T : Finset ℕ) := ∏ z ∈ T, ((z:ℚ)+1)/((z:ℚ)-2-T.card) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) → well S → cap S → (∀ q∈L, q∣n) →
    (∀ T, S⊆T → (∀ z∈T, z.Prime) → well T → cap T →
      (∃ z∈T, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z∈T, z%3=2 → Even (v z)) →
    80≤a → (∏ z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ q : ℕ, q.Prime → q∣n → q<40422 → q∈insert 2 L) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2 ∣ n → q<41348 → q∈insert 2 L) →
    a%32=16 → (∀ d∈({3,7,17,31,41,43,73,83,109}:Finset ℕ), ¬ d∣a) →
    v 65537%512=256 → (∀ d∈({3,5,23,71}:Finset ℕ), ¬ d ∣ v 65537) →
    32 ∣ v P → 32 ∣ v R → K⊆S → (∀ z∈E, 10^16<z) → 10≤S.card →
    (6/(10:ℚ)^16 < ∑ z∈E, 1/(z:ℚ)) → (∃ z∈E, 6*z < 10^16*(S.card-3)) →
    4∣a → 16∣a → a%64≠32 → (∀ z∈S, z=65537 ∨ 40422≤z) →
    ¬7933∣n → ¬16381∣n → ¬(126943∣n ∧ ¬126943^2∣n ∧ 131071∣n ∧ ¬131071^2∣n ∧
      155383∣n ∧ ¬155383^2∣n ∧ 262111∣n ∧ ¬262111^2∣n) → 65537∈S → 4≤S.card →
    B⊆W → W⊆B ∪ {4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} →
    (4398113619967 ∈ W ∧ 4398180729727 ∉ W) → a≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    let v := n.factorization
    let P := 2478250459649
    let R := 9113387193240421672340993
    let K : Finset ℕ := {65537,P,R}
    let L : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
    let E := S \ K
    let W := n.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q^2 ∣ n ∧ q ≤ 10^16 ∧ q ∉ L)
    let B : Finset ℕ := {131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}
    let well (T : Finset ℕ) := ∀ z ∈ T, 128 ≤ z ∧ T.card+3 ≤ z
    let cap (T : Finset ℕ) := ∏ z ∈ T, ((z:ℚ)+1)/((z:ℚ)-2-T.card) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) → well S → cap S → (∀ q∈L, q∣n) →
    (∀ T, S⊆T → (∀ z∈T, z.Prime) → well T → cap T →
      (∃ z∈T, z ∣ 2^a+1 ∧ z%3=2) ∧ ∀ z∈T, z%3=2 → Even (v z)) →
    80≤a → (∏ z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ q : ℕ, q.Prime → q∣n → q<40422 → q∈insert 2 L) →
    (∀ q : ℕ, q.Prime → q∣n → ¬q^2 ∣ n → q<41348 → q∈insert 2 L) →
    a%32=16 → (∀ d∈({3,7,17,31,41,43,73,83,109}:Finset ℕ), ¬ d∣a) →
    v 65537%512=256 → (∀ d∈({3,5,23,71}:Finset ℕ), ¬ d ∣ v 65537) →
    32 ∣ v P → 32 ∣ v R → K⊆S → (∀ z∈E, 10^16<z) → 10≤S.card →
    (6/(10:ℚ)^16 < ∑ z∈E, 1/(z:ℚ)) → (∃ z∈E, 6*z < 10^16*(S.card-3)) →
    4∣a → 16∣a → a%64≠32 → (∀ z∈S, z=65537 ∨ 40422≤z) →
    ¬7933∣n → ¬16381∣n → ¬(126943∣n ∧ ¬126943^2∣n ∧ 131071∣n ∧ ¬131071^2∣n ∧
      155383∣n ∧ ¬155383^2∣n ∧ 262111∣n ∧ ¬262111^2∣n) → 65537∈S → 4≤S.card →
    B⊆W → W⊆B ∪ {4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087} →
    (4398180729727 ∈ W ∧ 4398113619967 ∉ W) → a≤A

theorem few_extra (S : Finset Nat) (sub : ({65537,2478250459649,9113387193240421672340993} : Finset ℕ) ⊆ S)
    (well : ∀ z ∈ S, S.card + 3 ≤ z)
    (cap : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    (S \ ({65537,2478250459649,9113387193240421672340993} : Finset ℕ)).card ≤ 120 := by
  let w (z : Nat) := ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))
  have bound {z : Nat} (h : z ∈ S) : 1 ≤ w z := by
    have hc : (S.card:ℚ) + 3 ≤ z := by exact_mod_cast well z h
    apply (le_div_iff₀ (by linarith : (0:ℚ) < z-2-(S.card:ℚ))).mpr
    have hnon : (0:ℚ) ≤ S.card := by positivity
    linarith
  have zm : 65537 ∈ S := sub (by decide)
  have rest : 1 ≤ ∏ q ∈ S.erase 65537, w q := Finset.one_le_prod (fun q h => bound (Finset.mem_of_mem_erase h))
  have zw : w 65537 ≤ ∏ q ∈ S, w q := by
    calc
      _ = w 65537 * 1 := by simp
      _ ≤ w 65537 * ∏ q ∈ S.erase 65537, w q := mul_le_mul_of_nonneg_left rest ((by norm_num : (0:ℚ) ≤ 1).trans (bound zm))
      _ = _ := Finset.mul_prod_erase _ _ zm
  have zc := zw.trans cap
  have hcc : (S.card:ℚ) + 3 ≤ 65537 := by exact_mod_cast well 65537 zm
  change ((65537:ℚ)+1)/(65537-2-(S.card:ℚ)) ≤ 2101/2097 at zc
  have m := (div_le_iff₀ (by linarith : (0:ℚ)<65537-2-(S.card:ℚ))).mp zc
  have small : (S.card:ℚ) < 122 := by linarith
  have smallN : S.card < 122 := by exact_mod_cast small
  have sc := Finset.card_sdiff_of_subset sub
  have cc : ({65537,2478250459649,9113387193240421672340993} : Finset ℕ).card = 3 := by decide +kernel
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 350000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  rintro analytic ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hf hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967 h80 hthin hlarge h8191 h7933 h16381 h19423 hsmall hsimple hnot ha hz hv he hve p32 r32 coreS hcount
  dsimp only
  intro far ten mass witness
  let K : Finset Nat := ({65537,2478250459649,9113387193240421672340993} : Finset ℕ)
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
  have cap := few_extra S coreS (fun q h => (hf q h).2) hprod
  have form := analytic n hn S hS coreS far hthin seeds low a zp
      (Nat.le_of_dvd (positive (show 2478250459649 ∈ K by decide)) p32)
      (Nat.le_of_dvd (positive (show 9113387193240421672340993 ∈ K by decide)) r32) cap
  obtain ⟨req,allowed,choice⟩ := form
  have first : ∀ q : ℕ, q.Prime → q∣n → q<40422 →
      q∈insert 2 ({3,5,7,19,31,223,607,3967,8191,19423}:Finset ℕ) := by
    intro q pr dv lt
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hsmall q pr dv lt
  have lists : (({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,10427695949023}:Finset ℕ) ∪ ({4398113619967,4398180729727,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087}:Finset ℕ)) = ({131071,155383,262111,262147,524221,1769281,67108351,536866807,2147483647,34360786951,57975799807,274842779647,325865498407,4398113619967,4398180729727,10427695949023,474937752018943,1334745081474943,4503668346847231,4503805788946447,9007474134745087}:Finset ℕ) := by decide +kernel
  rcases choice with h | h
  · exact (hA n S hn hns hS hf hprod seeds (fun T sub pr wf cp => hall T sub (fun i hit => ⟨pr i hit,wf i hit⟩) cp) h80 hthin first low ha hv he hve p32 r32 coreS far ten mass witness h4 h16 h64 hlarge h7933 h16381 hnot hz hcount req (lists.symm ▸ allowed) h).trans (le_max_left _ _)
  · exact (hB n S hn hns hS hf hprod seeds (fun T sub pr wf cp => hall T sub (fun i hit => ⟨pr i hit,wf i hit⟩) cp) h80 hthin first low ha hv he hve p32 r32 coreS far ten mass witness h4 h16 h64 hlarge h7933 h16381 hnot hz hcount req (lists.symm ▸ allowed) h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
