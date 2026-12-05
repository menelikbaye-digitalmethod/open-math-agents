import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @MacChan1203

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

-- Every prime counted in B has odd multiplicity in F and even multiplicity in n.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0) →
    let F := 1 + 2 ^ padicValNat 2 n
    let B := ∏ p ∈ F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1), p
    F * B ∣ n / 2 ^ (n.factorization 2)

-- The remaining bound involves only the exponent and the odd residual multiplier.
def H2 : Prop :=
  ∃ A : ℕ, ∀ a t : ℕ, a % 673220 = 336610 →
    let F := 1 + 2 ^ a
    let B := ∏ p ∈ F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1), p
    let u := F * B * t
    0 < t → ¬ 2 ∣ t → ¬ 3 ∣ u → 181549 ∣ u →
    (∃ r ∈ ({7, 97, 193, 1543, 12112549} : Finset ℕ), r ^ 2 ∣ u) →
    (∀ p ∈ u.primeFactors, p % 3 = 2 → u.factorization p % 2 = 0) →
    (∏ p ∈ u.primeFactors, (1 + p ^ u.factorization p)) = 2 ^ (a + 1) * (B * t) →
    a ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem repeat_chain_link {n p c : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hd : p ∣ n)
    (hc : Nat.Coprime c 2) (hpc : c ∣ 1 + p) : p ^ 2 ∣ n ∨ c ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩
  by_cases hrep : 2 ≤ n.factorization p
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hrep)
  · have he : n.factorization p = 1 := by have := fact_pos hmem; omega
    exact Or.inr (dvd_of_dvd_two_mul hc (dvd_two_mul_of_src hn hmem (by simpa [he] using hpc)))

private theorem forced_residue_one_repeat {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 673220 = 336610) :
    ∃ r ∈ ({7, 97, 193, 1543, 12112549} : Finset ℕ), r ^ 2 ∣ n := by
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hb : (1 + 2 ^ 82 : ℕ) ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq]
    apply one_add_pow_dvd_of_odd_mul
    omega
  have hstart : 12112549 ∣ n := dvd_of_dvd_two_mul (by decide)
    (dvd_two_mul_of_src hn h2 ((by decide +kernel : 12112549 ∣ 1 + (2 : ℕ)^82).trans hb))
  rcases repeat_chain_link hn (by norm_num) hstart
    (by decide : Nat.Coprime 1543 2) (by decide) with ht | h1
  · exact ⟨12112549, by decide, ht⟩
  rcases repeat_chain_link hn (by norm_num) h1
    (by decide : Nat.Coprime 193 2) (by decide) with ht | h2'
  · exact ⟨1543, by decide, ht⟩
  rcases repeat_chain_link hn (by norm_num) h2'
    (by decide : Nat.Coprime 97 2) (by decide) with ht | h3
  · exact ⟨193, by decide, ht⟩
  rcases repeat_chain_link hn (by norm_num) h3
    (by decide : Nat.Coprime 49 2) (by decide) with ht | h7
  · exact ⟨97, by decide, ht⟩
  · exact ⟨7, by decide, h7⟩

private theorem forced_repeat_in_odd_part {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 673220 = 336610) :
    ∃ r ∈ ({7, 97, 193, 1543, 12112549} : Finset ℕ), r ^ 2 ∣ n / 2 ^ padicValNat 2 n := by
  obtain ⟨r, hr, hdiv⟩ := forced_residue_one_repeat hn ha
  have hcop : r.Coprime 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨r, hr, ((hcop.pow_left 2).pow_right (padicValNat 2 n)).dvd_of_dvd_mul_left ?_⟩
  rwa [Nat.mul_div_cancel' (show 2 ^ padicValNat 2 n ∣ n from pow_padicValNat_dvd)]

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro extract bound
  obtain ⟨A, hA⟩ := bound
  refine ⟨A, ?_⟩
  intro n a hn S hS hCard hBad h3 ha hSimple hEven hSeed hOdd hSources h20 h5 h41
    h820 h821 h10169 h181549 hResidue h16421
  let F : ℕ := 1 + 2 ^ a
  let B := ∏ p ∈ F.primeFactors.filter (fun p => p % 3 = 2 ∧ F.factorization p % 2 = 1), p
  let u := n / 2 ^ (n.factorization 2)
  have hu : 0 < u := Nat.ordCompl_pos 2 hn.2.ne'
  have huOdd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hn.2.ne'
  have decomp : 2 ^ a * u = n := by
    rw [show a = n.factorization 2 from (fact2_eq n).symm]
    exact Nat.ordProj_mul_ordCompl_eq_self n 2
  obtain ⟨t, ht⟩ : F * B ∣ u := extract n hn (by omega) hEven
  have td : t ∣ u := ⟨F * B, by simpa [mul_comm] using ht⟩
  have ud : u ∣ n := ⟨2 ^ a, by simpa [mul_comm] using decomp.symm⟩
  have htp : 0 < t := by
    by_contra! h
    have ht0 : t = 0 := by omega
    simp [ht0] at ht
    omega
  have fac : u.factorization = n.factorization.erase 2 := Nat.factorization_ordCompl n 2
  have supportEq : u.primeFactors = n.primeFactors.erase 2 := by
    rw [← Nat.support_factorization, fac, Finsupp.support_erase, Nat.support_factorization]
  have valuations (p : ℕ) (hp : p ∈ u.primeFactors) : u.factorization p = n.factorization p := by
    rw [supportEq] at hp
    rw [fac, Finsupp.erase_ne (Finset.mem_erase.mp hp).1]
  have twoMem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have productEq :
      F * (∏ p ∈ u.primeFactors, (1 + p ^ u.factorization p)) = 2 * n := by
    calc
      _ = (1 + 2 ^ n.factorization 2) * (∏ p ∈ u.primeFactors, (1 + p ^ n.factorization p)) := by
        apply congrArg₂ (· * ·)
        · exact congrArg (fun e : ℕ => 1 + 2 ^ e) (fact2_eq n).symm
        · exact Finset.prod_congr rfl fun p hp => by rw [valuations p hp]
      _ = 2 * n := by
        rw [supportEq, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) twoMem]
        exact prod_eq_two_mul hn
  have normalized : (∏ p ∈ u.primeFactors, (1 + p ^ u.factorization p)) =
      2 ^ (a + 1) * (B * t) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < F by dsimp only [F]; positivity)
    calc
      _ = 2 * n := productEq
      _ = F * (2 ^ (a + 1) * (B * t)) := by rw [← decomp, ht, pow_succ]; ac_rfl
  have forced : 181549 ∣ u := by
    have cop : Nat.Coprime 181549 2 := by decide
    apply (cop.pow_right a).dvd_of_dvd_mul_left
    rwa [decomp]
  apply hA a t hResidue
  · exact htp
  · exact fun h => huOdd (h.trans td)
  · change ¬ 3 ∣ F * B * t
    rw [← ht]
    exact fun h => h3 (h.trans ud)
  · change 181549 ∣ F * B * t
    rwa [← ht]
  · change ∃ r ∈ ({7, 97, 193, 1543, 12112549} : Finset ℕ), r ^ 2 ∣ F * B * t
    rw [← ht]
    change ∃ r ∈ ({7, 97, 193, 1543, 12112549} : Finset ℕ), r ^ 2 ∣ n / 2 ^ (n.factorization 2)
    rw [fact2_eq]
    exact forced_repeat_in_odd_part hn hResidue
  · change ∀ p ∈ (F * B * t).primeFactors, _
    rw [← ht]
    intro p hp hm
    rw [valuations p hp]
    exact hEven p (Finset.mem_of_mem_erase (supportEq ▸ hp)) hm
  · change (∏ p ∈ (F * B * t).primeFactors, (1 + p ^ (F * B * t).factorization p)) = _
    rwa [← ht]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
