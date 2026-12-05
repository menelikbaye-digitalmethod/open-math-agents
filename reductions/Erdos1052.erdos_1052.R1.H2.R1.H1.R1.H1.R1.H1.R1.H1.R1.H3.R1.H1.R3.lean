import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Fermat

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @drdedge
-- The forced 61,31 chain uses the deletion from @ChristFollower873461.
-- The finite leaf bounds use the merged prime-chain and Mersenne estimates.
-- A witness contains 5 and 7. Removing both leaves coefficient 2835.
-- When 11 is present it can also be removed, leaving coefficient 10395.
-- In each remaining balance a large seed prime spends a factor of three.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R3

def H1 : Prop := ∃ A : ℕ, ∀ a : ℕ, a % 2^21 = 2^20 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) → 3 ∉ S → 5 ∉ S → 7 ∉ S → 11 ∉ S → 31 ∉ S → 61 ∉ S →
    (∃ q ∈ S, q.Prime ∧ q ∣ 2^a+1 ∧ q % 3 = 2 ∧ 2^21 < q ∧ 2^21 ∣ q-1 ∧
      ((S.erase q).filter (fun p => p % 3 = 2)).card ≤ 3) →
    (2^a+1)*(∏ p ∈ S,(p+1)) = 2^(a-11)*2835*∏ p ∈ S,p → a ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ a : ℕ, a % 2^21 = 2^20 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) → 3 ∉ S → 5 ∉ S → 7 ∉ S → 11 ∉ S → 31 ∉ S → 61 ∉ S →
    (∃ q ∈ S, q.Prime ∧ q ∣ 2^a+1 ∧ q % 3 = 2 ∧ 2^21 < q ∧ 2^21 ∣ q-1 ∧
      ((S.erase q).filter (fun p => p % 3 = 2)).card ≤ 2) →
    (2^a+1)*(∏ p ∈ S,(p+1)) = 2^(a-13)*10395*∏ p ∈ S,p → a ≤ A

namespace Residual

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

-- uses note #193056
theorem strip_core_five {m : ℕ} {P : Finset ℕ} (h61 : 61 ∈ P) (h31 : 31 ∈ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) =
        2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p) :
    let S := (P.erase 61).erase 31
    256 * (2 ^ m + 1) * ∏ p ∈ S, (p + 1) =
      243 * 2 ^ (m + 1) * ∏ p ∈ S, p := by
  have h31' : 31 ∈ P.erase 61 := Finset.mem_erase.mpr ⟨by decide, h31⟩
  rw [← Finset.mul_prod_erase P (fun p => p + 1) h61,
      ← Finset.mul_prod_erase P (fun p => p) h61,
      ← Finset.mul_prod_erase (P.erase 61) (fun p => p + 1) h31',
      ← Finset.mul_prod_erase (P.erase 61) (fun p => p) h31'] at E
  dsimp only
  nlinarith only [E]

theorem normalize_core {a : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (E : 256 * (2^a+1) * ∏ q ∈ S, (q+1) = 243 * 2^(a+1) * ∏ q ∈ S, q) :
    7 ≤ a ∧ (2^a+1) * ∏ q ∈ S, (q+1) = 2^(a-7) * 243 * ∏ q ∈ S, q := by
  have cop : Nat.Coprime 2 (243 * ∏ q ∈ S, q) :=
    (by decide : Nat.Coprime 2 243).mul_right (Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes Nat.prime_two (hS q hq).1).mpr (hS q hq).2.symm)
  have hd : 2^8 ∣ 2^(a+1) * (243 * ∏ q ∈ S, q) := by
    rw [← mul_assoc, mul_comm (2^(a+1)) 243, ← E, mul_assoc]
    exact dvd_mul_right _ _
  have h8 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((cop.pow_left 8).dvd_of_dvd_mul_right hd)
  refine ⟨by omega, ?_⟩
  apply Nat.mul_left_cancel (n := 256) (by decide)
  calc
    _ = 243 * 2^(a+1) * ∏ q ∈ S, q := by simpa only [mul_assoc] using E
    _ = _ := by rw [show a+1 = 8+(a-7) by omega, pow_add]; ring

set_option maxRecDepth 4096 in
theorem residual_bridge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2) ∧ 3 ∉ S ∧
      (31 ∉ S ∧ 61 ∉ S) ∧ 7 ≤ padicValNat 2 n ∧
      (2^(padicValNat 2 n)+1) * ∏ q ∈ S, (q+1) =
        2^(padicValNat 2 n-7) * 243 * ∏ q ∈ S, q := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hiff r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hs
  change ∀ p ∈ P, _ at hP
  have h3P : 3 ∉ P := by simp [P]
  have ha := Nat.factorization_def n Nat.prime_two
  rw [ha] at E
  rw [he] at E
  obtain ⟨step, _, _, _, _, _, start, _⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have h61 : 61 ∈ P := start 61 (by decide) (by decide) (by decide) (by decide)
  have h31 : 31 ∈ P := step 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
  have sub : (P.erase 61).erase 31 ⊆ P := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have hp := fun q hq => hP q (sub hq)
  exact ⟨_,hp,fun hq => h3P (sub hq), (by simp), normalize_core hp (strip_core_five h61 h31 E)⟩


theorem five_budget_leaf_weight {L : Finset ℕ} (hc : L.card ≤ 5)
    (hpr : ∀ q ∈ L, q % 6 = 5 ∧ q ≠ 5)
    {β : ℕ → ℚ} (hB : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ (q + 1 : ℚ) / (q - 1)) :
    ∏ q ∈ L, β q ≤ (6/5) * (9/8) * (12/11) * (15/14)^2 := by
  let t : ℚ := 15/14
  let w := fun (q : ℕ) (x : ℚ) (i : ℕ) => if i=q then x else 1
  have spike (q : ℕ) (x : ℚ) (hx : 1 ≤ x) : ∏ i ∈ L, w q x i ≤ x := by
    simp only [w, Finset.prod_ite_eq']
    split <;> first | exact le_rfl | exact hx
  have localB : ∀ q ∈ L, β q ≤ t * w 11 ((6/5)/t) q * w 17 ((9/8)/t) q *
      w 23 ((12/11)/t) q := by
    intro q hq
    refine (hB q hq).2.trans ?_
    by_cases h11 : q=11
    · norm_num [h11,t,w]
    by_cases h17 : q=17
    · norm_num [h17,t,w]
    by_cases h23 : q=23
    · norm_num [h23,t,w]
    have hu := hpr q hq
    simpa [t,w,h11,h17,h23] using (B_anti (a:=29) (by decide) (by omega : 29 ≤ q)).trans
      (show ((29 : ℚ)+1)/(29-1) ≤ 15/14 by norm_num)
  have hn (q : ℕ) (x : ℚ) (hx : 0 ≤ x) : 0 ≤ ∏ i ∈ L, w q x i :=
    Finset.prod_nonneg fun i _ => by simp [w]; split <;> positivity
  calc
    ∏ q ∈ L, β q ≤ ∏ q ∈ L, t * w 11 ((6/5)/t) q * w 17 ((9/8)/t) q * w 23 ((12/11)/t) q :=
      Finset.prod_le_prod (fun q hq => (hB q hq).1) localB
    _ = t^L.card * (∏ q ∈ L, w 11 ((6/5)/t) q) * (∏ q ∈ L, w 17 ((9/8)/t) q) *
         (∏ q ∈ L, w 23 ((12/11)/t) q) := by simp only [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ t^5 * ((6/5)/t) * ((9/8)/t) * ((12/11)/t) := by
      apply mul_le_mul _ (spike _ _ (by norm_num [t])) (hn _ _ (by norm_num [t])) (by norm_num [t])
      apply mul_le_mul _ (spike _ _ (by norm_num [t])) (hn _ _ (by norm_num [t])) (by norm_num [t])
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num [t]) hc)
        (spike _ _ (by norm_num [t])) (hn _ _ (by norm_num [t])) (by norm_num [t])
    _ = _ := by norm_num [t]

theorem five_or_seven_residual {a : ℕ} {P : Finset ℕ} (ha : 7 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P,p)) : 5 ∈ P ∨ 7 ∈ P := by
  by_contra! hno
  obtain ⟨h5,h7⟩ := hno
  let β := fun p : ℕ => if p = 3 ∨ p = 7 then (1 : ℚ) else (p + 1 : ℚ) / (p - 1)
  have hpf : ∀ p ∈ P, β p = (p + 1 : ℚ) / (p - 1) := by
    intro p hp
    have hn3 : p ≠ 3 := fun he => h3 (he ▸ hp)
    have hn7 : p ≠ 7 := fun he => h7 (he ▸ hp)
    simp [β,hn3,hn7]
  have hmaster : (2^a+1)*256*∏ p ∈ P,(p+1) = 2^(a+1)*243*∏ p ∈ P,p := by
    have hp : 2^(a+1) = 2^(a-7)*256 := by
      rw [show a+1 = (a-7)+8 by omega, pow_add]; norm_num
    rw [hp]
    calc (2^a+1)*256*∏ p ∈ P,(p+1) = 256*((2^a+1)*∏ p ∈ P,(p+1)) := by ring
         _ = _ := by rw [E]; ring
  obtain ⟨L,hLP,hL,hw⟩ := master_gen (N:=({3}:Finset ℕ)) hP (prime_dvd_three_pow (e:=5))
    (by decide) hmaster β
    (fun p hp => by rw [hpf p hp]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩)
    (fun _ _ q hq _ _ hn => (hn (hpf q hq)).elim)
  have hb : ∀ q ∈ L, 0 < β q ∧ β q ≤ (q + 1 : ℚ) / (q - 1) := by
    intro q hq
    have hq2 := (hP _ (hLP hq)).1.two_le
    have hc : (2 : ℚ) ≤ q := by exact_mod_cast hq2
    rw [hpf _ (hLP hq)]
    exact ⟨div_pos (by positivity) (by linarith),le_rfl⟩
  let U := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hU : U ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hdiv : 3^U.card ∣ (∏ p ∈ P,(p+1)) := by
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hU)
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
  have hright := (hdiv.mul_left (2^a+1)); rw [E] at hright
  have cop : Nat.Coprime 3 (2^(a-7)*(∏ p ∈ P,p)) := by
    apply Nat.Coprime.mul_right ((show Nat.Coprime 3 2 by decide).pow_right _)
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
    intro hd
    exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd).symm ▸ hp)
  have hcard : U.card ≤ 5 := by
    rw [mul_right_comm (2^(a-7)) 243, mul_comm (2^(a-7)*∏ p ∈ P,p)] at hright
    have hd : 3^U.card ∣ 243 := (cop.pow_left _).dvd_of_dvd_mul_right hright
    have hle := Nat.le_of_dvd (by decide : 0 < 243) hd
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (show 3^U.card ≤ 3^5 from hle)
  have hu := five_budget_leaf_weight (β := β) hcard (fun q hq => by
      obtain ⟨hqp,hq3⟩ := Finset.mem_filter.mp hq
      exact ⟨leaf3_size (hP _ (hLP hqp)).1 (hP _ (hLP hqp)).2 hq3,fun he => h5 (he ▸ hU hq)⟩)
    (fun q hq => ⟨(hb _ (Finset.mem_filter.mp hq).1).1.le,(hb _ (Finset.mem_filter.mp hq).1).2⟩)
  have hm := mersenne_bound β M (fun _ hq => (hP _ (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hcp hc2 hcd => by
      have hc3 : c=3 := Finset.mem_singleton.mp (hL q (Finset.mem_filter.mp hq).1 c hcp hc2 hcd)
      exact (Finset.mem_filter.mp hq).2 (hc3 ▸ hcd)))
    (fun q hq => hb _ (Finset.mem_filter.mp hq).1) (by norm_num [β])
  have splitL : (∏ q ∈ L, β q) = (∏ q ∈ U, β q) * (∏ q ∈ M, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) β).symm
  have hh : (1 : ℚ) + 1/2^a ≤ 1+1/128 := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha
    exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) (show (128:ℚ) ≤ 2^a by norm_num at hpow; exact hpow)) _
  rw [splitL] at hw
  norm_num [β] at hm
  have hnm : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg fun q hq => (hb _ (Finset.mem_filter.mp hq).1).1.le
  have hprod := mul_le_mul hu hm hnm (by norm_num)
  have hwl := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (1+1/(2:ℚ)^a)*(256/243))
  have hpos := (le_trans hw hwl)
  norm_num at hpos hh
  nlinarith only [hh,hpos]

theorem strip_five {a : ℕ} {S : Finset ℕ} (ha : 10 ≤ a) (h5 : 5 ∈ S)
    (E : (2^a + 1) * (∏ p ∈ S, (p+1)) = 2^(a-7) * 243 * ∏ p ∈ S, p) :
    (2^a+1) * (∏ q ∈ S.erase 5, (q+1)) = 2^(a-8) * 405 * ∏ q ∈ S.erase 5, q := by
  rw [← Finset.mul_prod_erase S (fun p => p+1) h5,
      ← Finset.mul_prod_erase S (fun p => p) h5, show a-7 = (a-8)+1 by omega, pow_succ] at E
  nlinarith only [E]

theorem strip_seven {a : ℕ} {S : Finset ℕ} (ha : 10 ≤ a) (h7 : 7 ∈ S)
    (E : (2^a + 1) * (∏ p ∈ S, (p+1)) = 2^(a-7) * 243 * ∏ p ∈ S, p) :
    (2^a+1) * (∏ q ∈ S.erase 7, (q+1)) = 2^(a-10) * 1701 * ∏ q ∈ S.erase 7, q := by
  rw [← Finset.mul_prod_erase S (fun p => p+1) h7,
      ← Finset.mul_prod_erase S (fun p => p) h7, show a-7 = (a-10)+3 by omega, pow_add] at E
  nlinarith only [E]


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem seven_forcing :
    (∀ {a : ℕ} {P : Finset ℕ}, 10 ≤ a → (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      3 ∉ P → 5 ∉ P → 7 ∉ P → (2^a+1)*(∏ q ∈ P,(q+1)) = 2^(a-10)*1701*∏ q ∈ P,q → False) ∧
    (∀ {a : ℕ} {P : Finset ℕ}, 10 ≤ a → (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
      3 ∉ P → 5 ∉ P → (31 ∉ P ∨ 23 ∉ P) →
      (2^a+1)*(∏ q ∈ P,(q+1)) = 2^(a-8)*405*∏ q ∈ P,q → 7 ∈ P) := by
  let sevenW (p : ℕ) : ℚ :=
    if p=3 ∨ p=7 then 1 else if p=11 then 8/7 else if p=13 then 56/51
    else if p=17 then 12/11 else if p=23 then 18/17 else (p+1:ℚ)/(p-1)
  let cost₃ (q : ℕ) : ℕ := if q = 17 then 2 else if 3 ∣ q + 1 then 1 else 0
  let cost₅ (q : ℕ) : ℕ := if 5 ∣ q + 1 then 1 else 0
  let small₇ : Finset ℕ := {11,17,19,23,29}
  let weight₇ (q : ℕ) : ℚ := if q=11 then 8/7 else if q=17 then 12/11 else (q+1:ℚ)/(q-1)
  have seven_low {p : ℕ} (hp : 2 ≤ p) (hn3 : p ≠ 3) (hn7 : p ≠ 7) :
      1 + 1/(p:ℚ) ≤ sevenW p ∧ sevenW p ≤ (p+1:ℚ)/(p-1) := by
    by_cases h11 : p=11
    · subst p; norm_num [sevenW]
    by_cases h13 : p=13
    · subst p; norm_num [sevenW]
    by_cases h17 : p=17
    · subst p; norm_num [sevenW]
    by_cases h23 : p=23
    · subst p; norm_num [sevenW]
    simpa only [sevenW, if_neg (not_or.mpr ⟨hn3,hn7⟩), if_neg h11, if_neg h13,
      if_neg h17, if_neg h23] using And.intro (one_add_le_B hp) (le_refl ((p+1:ℚ)/(p-1)))
  have seven_step {p c : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (h7 : p ≠ 7) (hc3 : c ≠ 3)
      (hc7 : c ≠ 7) (hdiv : c ∣ p+1) (hone : sevenW c ≠ (c+1:ℚ)/(c-1)) :
      (1+1/(c:ℚ))*sevenW p ≤ sevenW c := by
    have lift {z : ℕ} (hz : 2 ≤ z) (hzp : z ≤ p)
        (val : (1+1/(c:ℚ))*((z+1:ℚ)/(z-1)) ≤ sevenW c) :
        (1+1/(c:ℚ))*sevenW p ≤ sevenW c := by
      refine (mul_le_mul_of_nonneg_left ((seven_low hp.two_le h3 h7).2.trans
        (B_anti hz hzp)) (by positivity)).trans val
    have constraint {c z : ℕ} (hcert : ∀ u ∈ Finset.range z, u.Prime → u ≠ 2 → ¬ c ∣ u+1)
        (h : c ∣ p+1) (odd : p ≠ 2) : z ≤ p := by
      by_contra! hlt
      exact hcert p (Finset.mem_range.mpr hlt) hp odd h
    have odd : p ≠ 2 := by
      rintro rfl
      have hd := Nat.le_of_dvd (by decide : 0 < 2+1) hdiv
      interval_cases c <;> norm_num [sevenW] at *
    by_cases h11 : c=11
    · subst c
      exact lift (z:=43) (by decide) (constraint (by decide) hdiv odd) (by norm_num [sevenW])
    by_cases h13 : c=13
    · subst c
      exact lift (z:=103) (by decide) (constraint (by decide) hdiv odd) (by norm_num [sevenW])
    by_cases h17 : c=17
    · subst c
      exact lift (z:=67) (by decide) (constraint (by decide) hdiv odd) (by norm_num [sevenW])
    by_cases h23 : c=23
    · subst c
      exact lift (z:=137) (by decide) (constraint (by decide) hdiv odd) (by norm_num [sevenW])
    exact (hone (by simp [sevenW,hc3,hc7,h11,h13,h17,h23])).elim
  have seven_three_leaves {U : Finset ℕ}
      (hcost : U.card + (if 17 ∈ U then 1 else 0) ≤ 5)
      (hs : ∀ q ∈ U, q=11 ∨ q=17 ∨ q=23 ∨ 47 ≤ q)
      (hpos : ∀ q ∈ U, 0 ≤ sevenW q) :
      ∏ q ∈ U, sevenW q ≤ (8/7) * (12/11) * (18/17) * (24/23) := by
    let t : ℚ := 24/23
    let w := fun (q : ℕ) (x : ℚ) (i : ℕ) => if i=q then x else 1
    have spike (q : ℕ) (x : ℚ) (hx : 1 ≤ x) : ∏ i ∈ U, w q x i ≤ x := by
      simp only [w, Finset.prod_ite_eq']; split <;> first | exact le_rfl | exact hx
    have hn (q : ℕ) (x : ℚ) (hx : 0 ≤ x) : 0 ≤ ∏ i ∈ U, w q x i :=
      Finset.prod_nonneg fun i _ => by simp [w]; split <;> positivity
    let b := fun i : ℕ => if i=17 then t else 1
    have bprod : t^U.card * (∏ i ∈ U, b i) ≤ t^5 := by
      have e : ∏ i ∈ U, b i = t^(if 17 ∈ U then 1 else 0 : ℕ) := by
        simp only [b, Finset.prod_ite_eq']; split <;> simp
      rw [e,←pow_add]
      exact pow_le_pow_right₀ (by norm_num [t]) hcost
    have hlocal : ∀ q ∈ U, sevenW q ≤ (t*b q) * w 11 ((8/7)/t) q * w 17 ((12/11)/t^2) q *
        w 23 ((18/17)/t) q := by
      intro q hq
      rcases hs q hq with rfl|rfl|rfl|hq47
      · norm_num [t,b,w,sevenW]
      · norm_num [t,b,w,sevenW]
      · norm_num [t,b,w,sevenW]
      have h11 : q≠11 := by omega
      have h17 : q≠17 := by omega
      have h23 : q≠23 := by omega
      have hz := B_anti (a:=47) (by decide) hq47
      have hsq := (seven_low (by omega : 2 ≤q) (by omega) (by omega)).2
      simpa [t,b,w,h11,h17,h23] using hsq.trans (hz.trans (by norm_num : ((47:ℚ)+1)/(47-1) ≤ 24/23))
    calc
      ∏ q ∈ U, sevenW q ≤ ∏ q ∈ U, (t*b q) * w 11 ((8/7)/t) q * w 17 ((12/11)/t^2) q *
          w 23 ((18/17)/t) q := Finset.prod_le_prod hpos hlocal
      _ = t^U.card * (∏ q ∈ U, b q) * (∏ q ∈ U, w 11 ((8/7)/t) q) * (∏ q ∈ U, w 17 ((12/11)/t^2) q) *
           (∏ q ∈ U, w 23 ((18/17)/t) q) := by simp only [Finset.prod_mul_distrib,Finset.prod_const]
      _ ≤ t^5 * ((8/7)/t) * ((12/11)/t^2) * ((18/17)/t) := by
        apply mul_le_mul _ (spike _ _ (by norm_num [t])) (hn _ _ (by norm_num [t])) (by norm_num [t])
        apply mul_le_mul _ (spike _ _ (by norm_num [t])) (hn _ _ (by norm_num [t])) (by norm_num [t])
        exact mul_le_mul bprod (spike _ _ (by norm_num [t])) (hn _ _ (by norm_num [t])) (by norm_num [t])
      _ = _ := by norm_num [t]
  have finite_certificate₇ : ∀ X ∈ small₇.powerset, ∀ j ∈ Finset.range 6,
     (∑ q ∈ X, cost₃ q) ≤ 4 → (∑ q ∈ X, cost₅ q) ≤ 1 →
     j + (∑ q ∈ X, cost₃ q) + (∑ q ∈ X, cost₅ q) ≤ 5 →
     (∏ q ∈ X, weight₇ q) * (24/23)^j ≤ (if 23 ∈ X then 61/40 else 29/20) := by
    dsimp only [small₇, cost₃, cost₅, weight₇]
    decide +kernel
  have cost₃_bound₇ (q : ℕ) : cost₃ q ≤ (q+1).factorization 3 := by
    by_cases h : q=17
    · subst q
      have hh : (18:ℕ).factorization 3 = 2 := by decide +kernel
      simpa [cost₃] using hh.ge
    by_cases hd : 3 ∣ q+1
    · have hx := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
      simp [cost₃,h,hd]; omega
    simp [cost₃,h,hd]
  have cost₅_bound₇ (q : ℕ) : cost₅ q ≤ (q+1).factorization 5 := by
    by_cases hd : 5 ∣ q+1
    · have hx := (show Nat.Prime 5 by decide).factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
      simp [cost₅,hd]; omega
    simp [cost₅,hd]
  have valuation_bound₇ {p a : ℕ} {T : Finset ℕ}
      (hp : Nat.Prime p) (hp2 : p ≠ 2) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (habs : p ∉ T)
      (E : (2^a+1)*(∏ q ∈ T,(q+1)) = 2^(a-8)*405*∏ q ∈ T,q) :
      ∑ q ∈ T,(q+1).factorization p ≤ (405:ℕ).factorization p := by
    have hprod := Finset.prod_ne_zero_iff.mpr (fun q hq => (hT q hq).1.ne_zero)
    have hq0 : ∀ q ∈ T, q+1 ≠ 0 := fun _ _ => by omega
    have hpow : (2:ℕ)^(a-8) ≠ 0 := by positivity
    have hplus : (2:ℕ)^a+1 ≠ 0 := by positivity
    have hv0 : (∏ q ∈ T,q).factorization p = 0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hT q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdiv
      exact habs (((Nat.prime_dvd_prime_iff_eq hp (hT q hq).1).mp hdiv).symm ▸ hq)
    have hv2 : ((2:ℕ)^(a-8)).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd) |>.resolve_left hp.ne_one)
    have he := congrArg (fun n : ℕ => n.factorization p) E
    rw [Nat.factorization_mul hplus (Finset.prod_ne_zero_iff.mpr hq0),
      Nat.factorization_mul (mul_ne_zero hpow (by decide : (405:ℕ) ≠ 0)) hprod,
      Nat.factorization_mul hpow (by decide : (405:ℕ) ≠ 0)] at he
    simp only [Finsupp.add_apply, hv2,hv0, zero_add,add_zero,Nat.factorization_prod_apply hq0] at he
    omega
  have paid_nonmersenne_bound₇ {P D : Finset ℕ} (hDP : D ⊆ P)
      (hd : ∀ q ∈ D, 3 ∣ q+1 ∨ 5 ∣ q+1)
      (htail : ∀ q ∈ D, q ∉ small₇ → 47 ≤ q)
      (h3 : (∑ q ∈ P, cost₃ q) ≤ 4) (h5 : (∑ q ∈ P, cost₅ q) ≤ 1)
      {β : ℕ → ℚ} (hb : ∀ q ∈ D, 0 ≤ β q ∧ β q ≤ weight₇ q) :
      ∏ q ∈ D, β q ≤ (if 23 ∈ D then 61/40 else 29/20) := by
    let X := D ∩ small₇
    let Y := D \ small₇
    have hXD : X ⊆ D := Finset.inter_subset_left
    have hXF : X ⊆ small₇ := Finset.inter_subset_right
    have hYD : Y ⊆ D := Finset.sdiff_subset
    have b3 := (Finset.sum_le_sum_of_subset (f:=cost₃) hDP).trans h3
    have b5 := (Finset.sum_le_sum_of_subset (f:=cost₅) hDP).trans h5
    have t3 := (Finset.sum_le_sum_of_subset (f:=cost₃) hXD).trans b3
    have t5 := (Finset.sum_le_sum_of_subset (f:=cost₅) hXD).trans b5
    have s3 : (∑ q ∈ X, cost₃ q) + (∑ q ∈ Y, cost₃ q) = ∑ q ∈ D, cost₃ q := Finset.sum_inter_add_sum_sdiff _ _ _
    have s5 : (∑ q ∈ X, cost₅ q) + (∑ q ∈ Y, cost₅ q) = ∑ q ∈ D, cost₅ q := Finset.sum_inter_add_sum_sdiff _ _ _
    have hY : Y.card ≤ (∑ q ∈ Y, cost₃ q) + (∑ q ∈ Y, cost₅ q) := by
      rw [← Finset.sum_add_distrib]
      calc Y.card = ∑ _q ∈ Y, 1 := by simp
           _ ≤ _ := Finset.sum_le_sum fun q hq => by
             rcases hd _ (hYD hq) with h | h
             · simp [cost₃,h]; split <;> omega
             · simp [cost₅,h]
    have hfin := finite_certificate₇ X (Finset.mem_powerset.mpr hXF) Y.card
      (Finset.mem_range.mpr (by omega)) t3 t5 (by omega)
    have hf : (23 ∈ X) ↔ (23 ∈ D) := by simp [X,small₇]
    simp only [hf] at hfin
    have hy : ∏ q ∈ Y, β q ≤ (24/23 : ℚ)^Y.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun q hq => (hb q (hYD hq)).1)
      intro q hq
      have hq47 := htail q (hYD hq) (Finset.mem_sdiff.mp hq).2
      have hbq := (hb q (hYD hq)).2
      have hu := B_anti (a:=47) (by decide) hq47
      simp only [weight₇,if_neg (show q≠11 by omega),if_neg (show q≠17 by omega)] at hbq
      exact hbq.trans (hu.trans (by norm_num))
    have hx : ∏ q ∈ X, β q ≤ ∏ q ∈ X, weight₇ q :=
      Finset.prod_le_prod (fun q hq => (hb q (hXD hq)).1) (fun q hq => (hb q (hXD hq)).2)
    have splitD : (∏ q ∈ X,β q) * (∏ q ∈ Y,β q) = ∏ q ∈ D,β q := Finset.prod_inter_mul_prod_sdiff _ _ _
    rw [←splitD]
    exact (mul_le_mul hx hy (Finset.prod_nonneg fun q hq => (hb q (hYD hq)).1)
      (Finset.prod_nonneg fun q hq => (hb q (hXD hq)).1.trans (hb q (hXD hq)).2)).trans hfin
  have seven_impossible {a : ℕ} {P : Finset ℕ} (ha : 10 ≤ a)
      (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ P) (h5 : 5 ∉ P) (h7 : 7 ∉ P)
      (E : (2^a+1) * (∏ p ∈ P,(p+1)) = 2^(a-10)*1701*∏ p ∈ P,p) : False := by
    have nh (r : ℕ) (h : r ∉ P) (p : ℕ) (hp : p ∈ P) : p ≠ r := fun e => h (e ▸ hp)
    have hmaster : (2^a+1)*2048*∏ p ∈ P,(p+1) = 2^(a+1)*1701*∏ p ∈ P,p := by
      have hp : 2^(a+1) = 2^(a-10)*2048 := by
        rw [show a+1 = (a-10)+11 by omega, pow_add]; norm_num
      rw [hp]
      calc (2^a+1)*2048*∏ p ∈ P,(p+1) = 2048*((2^a+1)*∏ p ∈ P,(p+1)) := by ring
           _ = _ := by rw [E]; ring
    have hK : ∀ c : ℕ, c.Prime → c ∣ 1701 → c ∈ ({3,7} : Finset ℕ) := by
      intro c hcp hc
      rw [show 1701 = 3^5 * 7 by decide] at hc
      rcases hcp.dvd_mul.mp hc with h|h
      · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_three).mp (hcp.dvd_of_dvd_pow h)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hcp (by decide : Nat.Prime 7)).mp h)))
    obtain ⟨L,hLP,hL,hw⟩ := master_gen hP hK (by decide) hmaster sevenW
      (fun p hp => seven_low (hP p hp).1.two_le (nh _ h3 _ hp) (nh _ h7 _ hp))
      (fun p hp c hc hdiv _ hn => seven_step (hP p hp).1 (nh _ h3 _ hp) (nh _ h7 _ hp)
        (nh _ h3 _ hc) (nh _ h7 _ hc) hdiv hn)
    have hb : ∀ q ∈ L, 0 < sevenW q ∧ sevenW q ≤ (q + 1 : ℚ)/(q - 1) := by
      intro q hq
      have hh := seven_low (hP q (hLP hq)).1.two_le (nh _ h3 _ (hLP hq)) (nh _ h7 _ (hLP hq))
      exact ⟨(by positivity : (0:ℚ) < 1+1/(q:ℚ)).trans_le hh.1,hh.2⟩
    let V := L.filter (fun q => 7 ∣ q+1)
    let W := L.filter (fun q => ¬ 7 ∣ q+1)
    let U := W.filter (fun q => 3 ∣ q+1)
    let M := W.filter (fun q => ¬ 3 ∣ q+1)
    have hVL : V ⊆ L := Finset.filter_subset _ _
    have hWL : W ⊆ L := Finset.filter_subset _ _
    have hUW : U ⊆ W := Finset.filter_subset _ _
    have hMW : M ⊆ W := Finset.filter_subset _ _
    have hUL := hUW.trans hWL
    have hk {r k : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∉ P)
        (hd : r^k ∣ ∏ p ∈ P,(p+1)) : r^k ∣ 1701 := by
      have hd' := hd.mul_left (2^a+1)
      rw [E, mul_right_comm (2^(a-10)) 1701, mul_comm (2^(a-10)*∏ p ∈ P,p)] at hd'
      have htwo := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).not.mpr hr2
      have hp2 := ((Nat.Prime.coprime_iff_not_dvd hr).mpr htwo).pow_right (a-10)
      have hcop : r.Coprime (∏ p ∈ P,p) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro p hp
        exact (Nat.Prime.coprime_iff_not_dvd hr).mpr (fun h => hrP (((Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp h).symm ▸ hp))
      exact ((hp2.mul_right hcop).pow_left _).dvd_of_dvd_mul_right hd'
    have prodPow {r : ℕ} {S : Finset ℕ} (h : ∀ q ∈ S,r ∣ q+1) :
        r^S.card ∣ ∏ q ∈ S,(q+1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ h
    have hU3 : ∀ q ∈ U, 3 ∣ q+1 := fun _ hq => (Finset.mem_filter.mp hq).2
    have hc : U.card + (if 17 ∈ U then 1 else 0) ≤ 5 := by
      have hs := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) (hUL.trans hLP)
      have he : 3^(U.card+(if 17 ∈ U then 1 else 0)) ∣ ∏ q ∈ U,(q+1) := by
        by_cases ht : 17 ∈ U
        · rw [if_pos ht,←Finset.mul_prod_erase U (fun q : ℕ => q+1) ht]
          have hcard := Finset.card_erase_add_one ht
          rw [show U.card+1=(U.erase 17).card+2 by omega,pow_add,mul_comm]
          exact mul_dvd_mul (by decide) (prodPow fun q hq => hU3 q (Finset.mem_of_mem_erase hq))
        · simpa [ht] using prodPow hU3
      by_contra! hbad
      have hd := hk Nat.prime_three (by decide) h3 (he.trans hs)
      exact (by decide : ¬ 3^6 ∣ 1701) ((pow_dvd_pow _ (by omega) : 3^6 ∣ 3^(U.card+(if 17 ∈ U then 1 else 0))).trans hd)
    have hv1 : V.card ≤ 1 := by
      have hd := hk (by decide : Nat.Prime 7) (by decide) h7
        ((prodPow (fun q (hq:q ∈ V) => (Finset.mem_filter.mp hq).2)).trans
          (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) (hVL.trans hLP)))
      by_contra! hbad
      exact (by decide : ¬ 7^2 ∣ 1701) ((pow_dvd_pow _ (by omega : 2 ≤ V.card)).trans hd)
    have hv : ∏ q ∈ V, sevenW q ≤ 56/51 := by
      calc ∏ q ∈ V, sevenW q ≤ ∏ _q ∈ V, (56/51:ℚ) := by
             refine Finset.prod_le_prod (fun q hq => (hb q (hVL hq)).1.le) ?_
             intro q hq
             have hdd : 7 ∣ q+1 := (Finset.mem_filter.mp hq).2
             have qp := (hP _ (hLP (hVL hq))).1
             by_cases h13 : q=13
             · norm_num [h13,sevenW]
             have h27 : 27 ≤ q := by
               by_contra! hlt
               interval_cases q <;> norm_num at *
             exact (hb q (hVL hq)).2.trans ((B_anti (by decide : 2 ≤ 27) h27).trans (by norm_num))
           _ = (56/51)^V.card := Finset.prod_const _
           _ ≤ (56/51)^1 := pow_le_pow_right₀ (by norm_num) hv1
           _ = _ := by norm_num
    have hu := seven_three_leaves hc (fun q hq => by
      have hqp := (hP q (hLP (hUL hq))).1
      have hn5 := nh _ h5 _ (hLP (hUL hq))
      have hnd7 : ¬ 7 ∣ q+1 := (Finset.mem_filter.mp (hUW hq)).2
      have hd3 := hU3 q hq
      have hnd5 : ¬ 5 ∣ q+1 := fun hh => by
        have := hL q (hUL hq) 5 (by decide) (by decide) hh
        norm_num at this
      by_cases hhi : 47 ≤ q
      · exact Or.inr (Or.inr (Or.inr hhi))
      have cert : ∀ y ∈ Finset.range 47, y.Prime → y ≠ 2 → y ≠ 5 → ¬ 7 ∣ y+1 → 3 ∣ y+1 → ¬ 5 ∣ y+1 → y=11 ∨ y=17 ∨ y=23 := by decide
      rcases cert q (Finset.mem_range.mpr (by omega)) hqp (hP q (hLP (hUL hq))).2 hn5 hnd7 hd3 hnd5 with he|he|he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr (Or.inl he))) (fun q hq => (hb q (hUL hq)).1.le)
    have hm := mersenne_bound sevenW M (fun _ hq => (hP _ (hLP (hWL (hMW hq)))).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hcp hc2 hcd => by
        have hc := hL q (hWL (hMW hq)) c hcp hc2 hcd
        simp only [Finset.mem_insert,Finset.mem_singleton] at hc
        rcases hc with rfl|rfl
        · exact (Finset.mem_filter.mp hq).2 hcd
        · exact (Finset.mem_filter.mp (hMW hq)).2 hcd))
      (fun _ hq => hb _ (hWL (hMW hq))) (by norm_num [sevenW])
    have splitLW : (∏ q ∈ L, sevenW q) = (∏ q ∈ V, sevenW q)*(∏ q ∈ W, sevenW q) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun q => 7 ∣ q+1) sevenW).symm
    have splitWU : (∏ q ∈ W, sevenW q) = (∏ q ∈ U, sevenW q)*(∏ q ∈ M, sevenW q) :=
      (Finset.prod_filter_mul_prod_filter_not W (fun q => 3 ∣ q+1) sevenW).symm
    rw [splitLW,splitWU] at hw
    have hh : (1 : ℚ) + 1/2^a ≤ 1+1/1024 := by
      have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha
      norm_num at hpow
      exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) hpow) _
    have hnm : 0 ≤ ∏ q ∈ M, sevenW q := Finset.prod_nonneg fun _ hq => (hb _ (hWL (hMW hq))).1.le
    have hnu : 0 ≤ ∏ q ∈ U, sevenW q := Finset.prod_nonneg fun _ hq => (hb _ (hUL hq)).1.le
    have hprod := mul_le_mul hv (mul_le_mul hu hm hnm (by norm_num)) (mul_nonneg hnu hnm) (by norm_num)
    have hbound := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (1+1/(2:ℚ)^a)*(2048/1701))
    have hh' := hw.trans hbound
    norm_num [sevenW] at hh' hh
    nlinarith only [hh,hh']
  have force_seven_405 {a : ℕ} {P : Finset ℕ} (ha : 10 ≤ a)
      (hP : ∀ q ∈ P,q.Prime ∧ q ≠ 2) (h3 : 3 ∉ P) (h5 : 5 ∉ P)
      (hom : 31 ∉ P ∨ 23 ∉ P)
      (E : (2^a+1)*(∏ q ∈ P,(q+1)) = 2^(a-8)*405*∏ q ∈ P,q) : 7 ∈ P := by
    by_contra h7
    have nh (r : ℕ) (h : r ∉ P) (p : ℕ) (hp : p ∈ P) : p ≠ r := fun e => h (e ▸ hp)
    let β (p : ℕ) : ℚ := if p=31 ∧ 31 ∉ P then 1 else sevenW p
    have hβP {p : ℕ} (hp : p ∈ P) : β p = sevenW p := by
      simp only [β, if_neg (show ¬(p=31 ∧ 31 ∉ P) from fun h => h.2 (h.1 ▸ hp))]
    have hmaster : (2^a+1)*512*∏ p ∈ P,(p+1) = 2^(a+1)*405*∏ p ∈ P,p := by
      have hp : 2^(a+1) = 2^(a-8)*512 := by
        rw [show a+1 = (a-8)+9 by omega, pow_add]; norm_num
      rw [hp]
      calc (2^a+1)*512*∏ p ∈ P,(p+1) = 512*((2^a+1)*∏ p ∈ P,(p+1)) := by ring
           _ = _ := by rw [E]; ring
    have hK : ∀ c : ℕ, c.Prime → c ∣ 405 → c ∈ ({3,5} : Finset ℕ) := by
      intro c hcp hc
      rw [show 405 = 3^4 * 5 by decide] at hc
      rcases hcp.dvd_mul.mp hc with h|h
      · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hcp Nat.prime_three).mp (hcp.dvd_of_dvd_pow h)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hcp (by decide : Nat.Prime 5)).mp h)))
    obtain ⟨L,hLP,hL,hw⟩ := master_gen hP hK (by decide) hmaster β
      (fun p hp => by rw [hβP hp]; exact seven_low (hP p hp).1.two_le (nh _ h3 _ hp) (nh _ h7 _ hp))
      (fun p hp c hc hdiv _ hn => by
        rw [hβP hc] at hn
        rw [hβP hp,hβP hc]
        exact seven_step (hP p hp).1 (nh _ h3 _ hp) (nh _ h7 _ hp)
          (nh _ h3 _ hc) (nh _ h7 _ hc) hdiv hn)
    have hb : ∀ q ∈ L, 0 < β q ∧ β q ≤ (q + 1 : ℚ)/(q - 1) := by
      intro q hq
      rw [hβP (hLP hq)]
      have hh := seven_low (hP q (hLP hq)).1.two_le (nh _ h3 _ (hLP hq)) (nh _ h7 _ (hLP hq))
      exact ⟨(by positivity : (0:ℚ) < 1+1/(q:ℚ)).trans_le hh.1,hh.2⟩
    let paid := fun q : ℕ => 3 ∣ q+1 ∨ 5 ∣ q+1
    let D := L.filter paid
    let M := L.filter (fun q => ¬ paid q)
    have hDL : D ⊆ L := Finset.filter_subset _ _
    have hML : M ⊆ L := Finset.filter_subset _ _
    have hDP := hDL.trans hLP
    have hh3 : (∑ q ∈ P, cost₃ q) ≤ 4 := (Finset.sum_le_sum fun q _ => cost₃_bound₇ q).trans
      ((valuation_bound₇ Nat.prime_three (by decide) hP h3 E).trans (by decide +kernel))
    have hh5 : (∑ q ∈ P, cost₅ q) ≤ 1 := (Finset.sum_le_sum fun q _ => cost₅_bound₇ q).trans
      ((valuation_bound₇ (by decide : Nat.Prime 5) (by decide) hP h5 E).trans (by decide +kernel))
    have hu := paid_nonmersenne_bound₇ (β:=β) hDP (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq hqF => by
         by_contra! hlt
         have hn7 : ¬ 7 ∣ q+1 := fun h => by
           have hh := hL q (hDL hq) 7 (by decide) (by decide) h
           norm_num at hh
         have cert : ∀ y ∈ Finset.range 47, y.Prime → y ≠ 2 → y ≠ 3 → y ≠ 5 → y ≠ 7 →
             ¬ 7 ∣ y+1 → (3 ∣ y+1 ∨ 5 ∣ y+1) → y ∈ small₇ := by decide +kernel
         exact hqF (cert q (Finset.mem_range.mpr hlt) (hP _ (hDP hq)).1 (hP _ (hDP hq)).2
           (nh _ h3 _ (hDP hq)) (nh _ h5 _ (hDP hq)) (nh _ h7 _ (hDP hq)) hn7 (Finset.mem_filter.mp hq).2))
      hh3 hh5 (fun q hq => by
        refine ⟨(hb q (hDL hq)).1.le,?_⟩
        by_cases h11 : q=11
        · subst q; rw [hβP (hDP hq)]; norm_num [weight₇,sevenW]
        by_cases h17 : q=17
        · subst q; rw [hβP (hDP hq)]; norm_num [weight₇,sevenW]
        simpa [weight₇,h11,h17] using (hb q (hDL hq)).2)
    have hm := mersenne_bound β M (fun _ hq => (hP _ (hLP (hML hq))).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hcp hc2 hcd => by
        have hc := hL q (hML hq) c hcp hc2 hcd
        simp only [Finset.mem_insert,Finset.mem_singleton] at hc
        rcases hc with rfl|rfl
        · exact (Finset.mem_filter.mp hq).2 (Or.inl hcd)
        · exact (Finset.mem_filter.mp hq).2 (Or.inr hcd)))
      (fun _ hq => hb _ (hML hq)) (by by_cases h31 : 31 ∈ P <;> norm_num [β,sevenW,h31])
    have splitL : (∏ q ∈ L, β q) = (∏ q ∈ D, β q)*(∏ q ∈ M, β q) :=
      (Finset.prod_filter_mul_prod_filter_not L paid β).symm
    rw [splitL] at hw
    have hh : (1 : ℚ) + 1/2^a ≤ 1+1/1024 := by
      have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha
      norm_num at hpow
      exact add_le_add_right (one_div_le_one_div_of_le (by norm_num) hpow) _
    have hnm : 0 ≤ ∏ q ∈ M, β q := Finset.prod_nonneg fun _ hq => (hb _ (hML hq)).1.le
    have combine {u v : ℚ} (hsu : ∏ q ∈ D,β q ≤ u) (hsm : ∏ q ∈ M,β q ≤ v) (hu0 : 0 ≤ u)
        (ht : ((1+1/1024)*(512/405):ℚ)*(u*v) < 2) : False := by
      have hp := mul_le_mul hsu hsm hnm hu0
      have huv : 0 ≤ u*v := mul_nonneg hu0 (hnm.trans hsm)
      have hc := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (1+1/(2:ℚ)^a)*(512/405))
      have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℚ) ≤ 512/405)) huv
      exact (not_lt_of_ge (hw.trans (hc.trans hb'))) ht
    by_cases h31 : 31 ∈ P
    · have h23 : 23 ∉ D := fun h => (hom.resolve_left (not_not_intro h31)) (hDP h)
      simp only [if_neg h23] at hu
      have hm' : ∏ q ∈ M,β q ≤ 2097152/1934415 := hm.trans (by norm_num [β,sevenW,h31])
      exact combine hu hm' (by norm_num) (by norm_num)
    · have hh' : ∏ q ∈ D,β q ≤ 61/40 := hu.trans (by split <;> norm_num)
      have hm' : ∏ q ∈ M,β q ≤ 131072/128961 := hm.trans (by norm_num [β,sevenW,h31])
      exact combine hh' hm' (by norm_num) (by norm_num)
  exact ⟨@seven_impossible, @force_seven_405⟩

theorem seven_impossible {a : ℕ} {P : Finset ℕ} (ha : 10 ≤ a)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (h3 : 3 ∉ P) (h5 : 5 ∉ P) (h7 : 7 ∉ P)
    (E : (2^a+1) * (∏ p ∈ P,(p+1)) = 2^(a-10)*1701*∏ p ∈ P,p) : False  :=
  seven_forcing.1 ha hP h3 h5 h7 E

theorem force_seven_405 {a : ℕ} {P : Finset ℕ} (ha : 10 ≤ a)
    (hP : ∀ q ∈ P,q.Prime ∧ q ≠ 2) (h3 : 3 ∉ P) (h5 : 5 ∉ P)
    (hom : 31 ∉ P ∨ 23 ∉ P)
    (E : (2^a+1)*(∏ q ∈ P,(q+1)) = 2^(a-8)*405*∏ q ∈ P,q) : 7 ∈ P  :=
  seven_forcing.2 ha hP h3 h5 hom E


theorem high_seed_residual {a k u C : ℕ} {T : Finset ℕ} (hk : 2 ≤ k) (ha : 2^k ∣ a) (ha0 : a ≠ 0)
    (hC : 0<C) (hCk : C ≤ 2^(k+1))
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (E : (2^a+1) * ∏ p ∈ T, (p+1) = 2^u*C*∏ p ∈ T, p) :
    ∃ q ∈ T, q.Prime ∧ q ∣ 2^a+1 ∧ q % 3 = 2 ∧ 2^(k+1) < q ∧ 2^(k+1) ∣ q-1 := by
  have h4 : 4 ∣ a := (show 2^2 ∣ 2^k from pow_dvd_pow 2 hk).trans ha
  obtain ⟨d, hd⟩ := h4
  have hmod : (2^a+1)%3=2 := by
    have hz : (16 : ℕ) ≡ 1 [MOD 3] := by decide
    have hh := (hz.pow d).add (Nat.ModEq.refl 1)
    rw [hd, pow_mul]
    change (16^d+1)%3 = (1^d+1)%3 at hh
    simpa using hh
  obtain ⟨q,hq,hdiv,hq3⟩ := exists_prime_mod3 (2^a+1) hmod
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_pow_self 2 ha0)).mp hdiv
    exact (by decide : ¬ 2 ∣ 1) this
  obtain ⟨v,hv⟩ := ha
  have hz : q ∣ (2^v)^(2^k)+1 := by rwa [← pow_mul, mul_comm v, ← hv]
  obtain ⟨t,ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hz
  have htpos : 0 < t := by
    by_contra! hn
    have := hq.two_le
    simp [show t = 0 by omega] at ht
    omega
  have hqbig : 2^(k+1) < q := by rw [ht]; nlinarith only [Nat.mul_le_mul_right (2^(k+1)) htpos]
  have hc : ¬ q ∣ C := fun h => (not_le_of_gt hqbig) ((Nat.le_of_dvd hC h).trans hCk)
  have hpow : ¬ q ∣ 2^u := fun H => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow H))
  have hfull := hdiv.mul_right (∏ p ∈ T, (p+1))
  rw [E] at hfull
  have hprod := (hq.dvd_mul.mp hfull).resolve_left (fun H => (hq.dvd_mul.mp H).elim hpow hc)
  obtain ⟨r,hr,hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hprod
  refine ⟨q, (Nat.prime_dvd_prime_iff_eq hq (hT r hr).1).mp hqr ▸ hr, hq, hdiv, hq3, hqbig, ?_⟩
  exact ⟨t, by rw [ht]; simp [mul_comm]⟩

theorem level20_seed {a u C : ℕ} {T : Finset ℕ} (ha : a % 2^21 = 2^20)
    (hC : 0<C) (hCk : C ≤ 2^21) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (E : (2^a+1) * ∏ p ∈ T, (p+1) = 2^u*C*∏ p ∈ T, p) :
    ∃ q ∈ T,q.Prime ∧ q ∣ 2^a+1 ∧ q % 3 = 2 ∧ 2^21 < q ∧ 2^21 ∣ q-1 := by
  have h20 : 2^20 ∣ a := by norm_num at ha ⊢; omega
  exact high_seed_residual (k:=20) (by decide) h20 (by norm_num at ha; omega) hC hCk hT E



theorem seed_budget {a u C b q : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ S)
    (hq : q ∈ S) (hq3 : q % 3 = 2) (hcap : ¬ 3^(b+2) ∣ C)
    (E : (2^a+1) * (∏ p ∈ S,(p+1)) = 2^u*C*∏ p ∈ S,p) :
    ((S.erase q).filter (fun p => p % 3 = 2)).card ≤ b := by
  let T := (S.erase q).filter (fun p => p % 3 = 2)
  have ht : T ⊆ S.erase q := Finset.filter_subset _ _
  have hd : 3^T.card ∣ ∏ p ∈ T,(p+1) := by
    rw [←Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    omega
  have hbig : 3^(T.card+1) ∣ ∏ p ∈ S,(p+1) := by
    rw [pow_succ, mul_comm, ← Finset.mul_prod_erase S (fun p => p+1) hq]
    exact mul_dvd_mul (by omega) (hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ ht))
  have htotal := hbig.mul_left (2^a+1)
  rw [E, mul_right_comm (2^u) C, mul_comm (2^u * ∏ p ∈ S,p)] at htotal
  have hc : Nat.Coprime 3 (2^u*∏ p ∈ S,p) := by
    apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 2).pow_right _)
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp hd).symm ▸ hp)
  have hdiv := (hc.pow_left _).dvd_of_dvd_mul_right htotal
  change T.card ≤ b
  by_contra! hn
  exact hcap ((pow_dvd_pow 3 (by omega : b+2 ≤ T.card+1)).trans hdiv)


theorem strip_second_prime {a : ℕ} {S : Finset ℕ} (ha : 13 ≤ a) (h7 : 7 ∈ S)
    (E : (2^a+1)*(∏ p ∈ S,(p+1)) = 2^(a-8)*405*∏ p ∈ S,p) :
    (2^a+1)*(∏ p ∈ S.erase 7,(p+1)) = 2^(a-11)*2835*∏ p ∈ S.erase 7,p := by
  rw [← Finset.mul_prod_erase S (fun p => p+1) h7,
      ← Finset.mul_prod_erase S (fun p => p) h7, show a-8 = (a-11)+3 by omega, pow_add] at E
  nlinarith only [E]

theorem strip_eleven {a : ℕ} {S : Finset ℕ} (ha : 13 ≤ a) (h11 : 11 ∈ S)
    (E : (2^a+1)*(∏ p ∈ S,(p+1)) = 2^(a-11)*2835*∏ p ∈ S,p) :
    (2^a+1)*(∏ p ∈ S.erase 11,(p+1)) = 2^(a-13)*10395*∏ p ∈ S.erase 11,p := by
  rw [← Finset.mul_prod_erase S (fun p => p+1) h11,
      ← Finset.mul_prod_erase S (fun p => p) h11, show a-11 = (a-13)+2 by omega, pow_add] at E
  nlinarith only [E]

theorem seed_with_budget {a u C b : ℕ} {S : Finset ℕ} (hr : a % 2^21 = 2^20)
    (hc : 0 < C) (hc' : C ≤ 2^21) (ht : ¬ 3^(b+2) ∣ C)
    (hS : ∀ p ∈ S,p.Prime ∧ p ≠ 2) (h3 : 3 ∉ S)
    (E : (2^a+1)*(∏ p ∈ S,(p+1)) = 2^u*C*∏ p ∈ S,p) :
    ∃ q ∈ S,q.Prime ∧ q ∣ 2^a+1 ∧ q % 3 = 2 ∧ 2^21 < q ∧ 2^21 ∣ q-1 ∧
      ((S.erase q).filter (fun p => p % 3 = 2)).card ≤ b := by
  obtain ⟨q,hq,hqp,hd,hmod,hl,hdv⟩ := level20_seed hr hc hc' hS E
  exact ⟨q,hq,hqp,hd,hmod,hl,hdv,seed_budget hS h3 hq hmod ht E⟩

end Residual

open Residual

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2
  obtain ⟨A,hA⟩ := h1
  obtain ⟨B,hB⟩ := h2
  refine ⟨max A B, ?_⟩
  intro n hn hp he hr
  let a := padicValNat 2 n
  change a % 2^21 = 2^20 at hr
  change a ≤ max A B
  have ha : 13 ≤ a := by norm_num at hr; omega
  obtain ⟨S,hS,h3,⟨h31,h61⟩,ha7,E⟩ := residual_bridge hn hp he
  change (2^a+1)*(∏ p ∈ S,(p+1)) = 2^(a-7)*243*∏ p ∈ S,p at E
  have keep {V : Finset ℕ} {z r : ℕ} (h : z ∉ V) : z ∉ V.erase r :=
    fun hm => h (Finset.mem_of_mem_erase hm)
  have primes {V : Finset ℕ} {r : ℕ} (h : ∀ p ∈ V,p.Prime ∧ p ≠ 2) :
      ∀ p ∈ V.erase r,p.Prime ∧ p ≠ 2 := fun p hm => h p (Finset.mem_of_mem_erase hm)
  have h5 : 5 ∈ S := by
    by_contra hn5
    have h7 := (five_or_seven_residual (a:=a) ha7 hS h3 E).resolve_left hn5
    exact seven_impossible (by omega) (primes hS) (keep h3) (keep hn5)
      (Finset.notMem_erase 7 S) (strip_seven (by omega) h7 E)
  have E5 := strip_five (by omega) h5 E
  have h7 := force_seven_405 (by omega) (primes hS) (keep h3) (Finset.notMem_erase 5 S)
    (Or.inl (keep h31)) E5
  let V := (S.erase 5).erase 7
  have EV : (2^a+1)*(∏ p ∈ V,(p+1)) = 2^(a-11)*2835*∏ p ∈ V,p :=
    strip_second_prime ha h7 E5
  have hV : ∀ p ∈ V,p.Prime ∧ p ≠ 2 := primes (primes hS)
  have v3 : 3 ∉ V := keep (keep h3)
  have v5 : 5 ∉ V := keep (Finset.notMem_erase 5 S)
  have v7 : 7 ∉ V := Finset.notMem_erase _ _
  have v31 : 31 ∉ V := keep (keep h31)
  have v61 : 61 ∉ V := keep (keep h61)
  by_cases h11 : 11 ∈ V
  · have EW := strip_eleven ha h11 EV
    have hW := primes (r:=11) hV
    exact (hB a hr (V.erase 11) hW (keep v3) (keep v5) (keep v7) (Finset.notMem_erase 11 V)
      (keep v31) (keep v61) (seed_with_budget hr (by decide) (by decide) (by decide) hW (keep v3) EW)
      EW).trans (le_max_right A B)
  · exact (hA a hr V hV v3 v5 v7 h11 v31 v61
      (seed_with_budget hr (by decide) (by decide) (by decide) hV v3 EV) EV).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R3
