import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Bound the number and the least value of repeated odd primes by their reciprocal sum, then take a maximum over the finite pairs. The product estimate follows the merged thin-product reduction. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Finset
open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19 (one_add_sum_le_prod)

private theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith


private theorem bounded_pair {S : Finset ℕ} (hne : S.Nonempty)
    (sizes : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (thin : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (mass : (1:ℚ)/1000000000000 ≤ ∑ z ∈ S, (1 / (z : ℚ))) :
    S.card ≤ 1907486883 ∧ S.min' hne ≤ 1907486883000000000000 := by
  have cap := sum_inv_le_of_adm sizes thin
  have raw := (mul_le_mul_of_nonneg_left mass (by positivity : (0:ℚ) ≤ (S.card:ℚ)+3)).trans cap
  have count : S.card ≤ 1907486883 := by
    by_contra! h
    have too : 1907486884 ≤ S.card := by omega
    have tooQ : (1907486884 : ℚ) ≤ S.card := by exact_mod_cast too
    linarith
  let p := S.min' hne
  have pm : p ∈ S := Finset.min'_mem S hne
  have positive : (0:ℚ) < p := by
    have hn := (sizes p pm).1
    exact_mod_cast (show 0 < p by omega)
  have total : (∑ z ∈ S, (1 / (z : ℚ))) ≤ (S.card:ℚ) / (p:ℚ) := calc
    _ ≤ ∑ _z ∈ S, (1 / (p:ℚ)) := Finset.sum_le_sum fun z hz =>
      one_div_le_one_div_of_le positive (by exact_mod_cast (Finset.min'_le S z hz))
    _ = _ := by simp [div_eq_mul_inv]
  have mult := (le_div_iff₀ positive).mp (mass.trans total)
  have countQ : (S.card:ℚ) ≤ 1907486883 := by exact_mod_cast count
  have upper : (p:ℚ) ≤ 1907486883000000000000 := by linarith
  exact ⟨count, by exact_mod_cast upper⟩

/-- A finite smallest-prime search for the ten known simple components gives this reciprocal-sum bound. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 64 ≤ padicValNat 2 n →
    (∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    (1:ℚ)/1000000000000 ≤ ∑ z ∈ S, (1 / (z : ℚ))

/-- A separate bound may be chosen for each finite pair of cardinality and least repeated prime. -/
def H2 : Prop :=
  ∀ s : Fin 1907486884, ∀ p : Fin 1907486883000000000001, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ S, z ≠ p ∧ ((∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
  (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
  z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
  Odd ((1 + p ^ n.factorization p).factorization z))) →
    S.card = (s:ℕ) → (p:ℕ) ∈ S → (∀ z ∈ S, (p:ℕ) ≤ z) → padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro mass fixed
  choose cap spec using fixed
  refine ⟨Finset.univ.sup (fun i => Finset.univ.sup (cap i)),?_⟩
  intro n hn nonsq S supp sizes thin four three five seven ninteen admitrows sixteen residue
    thirtyone twotwentythree sixseven nineseven lower tiny large mers banned1 banned2 last cutoff fermat pair
  have a64 : 64 ≤ padicValNat 2 n := by
    obtain ⟨t,u,z,k,ht,hu,eq,_⟩ := fermat
    have u1 : 1 ≤ u := hu.pos
    calc
      64 = 2 ^ 6 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
      _ ≤ 2 ^ t * u := by simpa using Nat.mul_le_mul_left (2^t) u1
      _ = _ := eq.symm
  have known : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have hm := mass n hn S supp a64 known (fun q hq hd hs lt => by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using cutoff q hq hd hs lt)
  have nonempty : S.Nonempty := by
    obtain ⟨z,hz,p,hp,rest⟩ := pair
    exact ⟨z,hz⟩
  obtain ⟨count,minimum⟩ := bounded_pair nonempty sizes thin hm
  let i : Fin 1907486884 := ⟨S.card,Nat.lt_succ_of_le count⟩
  let j : Fin 1907486883000000000001 := ⟨S.min' nonempty,Nat.lt_succ_of_le minimum⟩
  have bound := spec i j n hn nonsq S supp sizes thin four three five seven ninteen admitrows
    sixteen residue thirtyone twotwentythree sixseven nineseven lower tiny large mers banned1 banned2
    last cutoff fermat pair rfl (Finset.min'_mem S nonempty) (fun q hq => Finset.min'_le S q hq)
  exact bound.trans ((Finset.le_sup (f := cap i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun a => Finset.univ.sup (cap a)) (Finset.mem_univ i)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
