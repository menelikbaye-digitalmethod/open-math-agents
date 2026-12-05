import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2

/-!
# Fermat-root source-budget reduction

In the admissible repeated-prime kernel, each member z satisfies
4z >= 6299+2101*|S|, hence z >= 2100. The pure-power a cases 4,8,32
are impossible for the forced residue-17 root, and a=16 is bounded.
For a >= 64 the exact z-adic balance classifies the root: either
z is a base-two Wieferich prime with z^2 dividing the Fermat seed,
or the seed has z-adic valuation one and there is a distinct odd
parent. A repeated parent belongs to S; a simple parent is at
least 4z-1 because 2z-1 is a nontrivial multiple of 3.
-/
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open scoped BigOperators
namespace LTS1052S4E


lemma admissible_floor {S : Finset ℕ}
    (hmin : ∀ z ∈ S, S.card+3≤z)
    (hprod : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) :
    ∀ z ∈ S, 6299+2101*S.card ≤ 4*z := by
  intro z hz
  let f : ℕ → ℚ := fun u => ((u:ℚ)+1)/((u:ℚ)-2-(S.card:ℚ))
  have hf : ∀ u ∈ S, 1≤f u := by
    intro u hu
    have h := hmin u hu
    have h' : (S.card:ℚ)+3 ≤ u := by exact_mod_cast h
    have hd : 0<(u:ℚ)-2-(S.card:ℚ) := by linarith
    dsimp [f]
    rw [le_div_iff₀ hd]
    nlinarith
  have hle : f z ≤ ∏ u ∈ S, f u := by
    have he : 1 ≤ ∏ u ∈ S.erase z, f u := Finset.one_le_prod fun u hu => hf u (Finset.mem_of_mem_erase hu)
    rw [← Finset.prod_erase_mul _ _ hz]
    exact le_mul_of_one_le_left (by linarith [hf z hz]) he
  have hb := hle.trans hprod
  have hz' : (S.card:ℚ)+3≤z := by exact_mod_cast hmin z hz
  have hd : 0<(z:ℚ)-2-(S.card:ℚ) := by linarith
  dsimp [f] at hb
  rw [div_le_iff₀ hd] at hb
  have hbound : (6299:ℚ)+2101*(S.card:ℚ)≤4*(z:ℚ) := by linarith
  exact_mod_cast hbound

lemma floor2100 {S : Finset ℕ} (hmin : ∀ z ∈ S, S.card+3≤z)
    (hprod : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) :
    ∀ z ∈ S, 2100≤z := by
  intro z hz
  have hb := admissible_floor hmin hprod z hz
  have hs := Finset.card_pos.mpr ⟨z,hz⟩
  omega

lemma no_F5_residue {z : ℕ} (hz : z.Prime) (hmin : 2100≤z)
    (hmod : z%24=17) : ¬ z ∣ 2^32+1 := by
  intro hd
  have hf : (2:ℕ)^32+1=641*6700417 := by norm_num
  rw [hf] at hd
  rcases hz.dvd_mul.mp hd with hd | hd
  · have := Nat.le_of_dvd (by norm_num : 0<641) hd
    omega
  · have hp : Nat.Prime 6700417 := by norm_num
    have he := (Nat.prime_dvd_prime_iff_eq hz hp).mp hd
    subst z
    norm_num at hmod

lemma no_F3 {z : ℕ} (hmin : 2100≤z) : ¬ z ∣ 2^8+1 := by
  intro hd
  have hh := Nat.le_of_dvd (by norm_num : 0 < 2^8+1) hd
  omega


lemma power_two_exponent {a : ℕ} (h : ordCompl[2] a = 1) :
    a = 2 ^ a.factorization 2 := by
  have ha := Nat.ordProj_mul_ordCompl_eq_self a 2
  rw [h,mul_one] at ha
  exact ha.symm

lemma fermat_large {a z : ℕ} (ha4 : 4≤a) (ha : ordCompl[2] a=1)
    (hz : z.Prime) (hzmin : 2100≤z) (hzmod : z%24=17) (hd : z ∣ 2^a+1)
    (h16 : a≠16) : 64≤a := by
  by_contra! hlt
  have he := power_two_exponent ha
  have hk : a.factorization 2 < 6 := by
    by_contra! hh
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hh
    rw [←he] at hp
    omega
  generalize hk0 : a.factorization 2 = k at he hk
  interval_cases k <;> norm_num at he
  · omega
  · omega
  · rw [he] at hd
    have hl := Nat.le_of_dvd (by norm_num : 0 < 2^4+1) hd
    omega
  · rw [he] at hd
    exact no_F3 hzmin hd
  · exact h16 he
  · rw [he] at hd
    exact no_F5_residue hz hzmin hzmod hd


lemma mod3_simple_floor {p z : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hzp : z.Prime) (hz : 2100≤z) (hz3 : z%3=2) (hd : z ∣ p+1) :
    4*z-1≤p := by
  obtain ⟨k,hk⟩ := hd
  have hk0 : k≠0 := by intro h; simp [h] at hk
  have hzodd := hzp.odd_of_ne_two (by omega)
  have hke : Even k := by
    have he : Even (z*k) := hk ▸ (hp.odd_of_ne_two hp2).add_one
    rw [Nat.even_mul] at he
    exact he.resolve_left (Nat.not_even_iff_odd.mpr hzodd)
  obtain ⟨j,hj⟩ := hke
  by_cases hj1 : j=1
  · have hkp : k=2 := by omega
    rw [hkp] at hk
    have h3 : 3 ∣ p := by omega
    have hpeq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp h3
    omega
  · have h4 : 4≤k := by omega
    have hle := Nat.mul_le_mul_left z h4
    rw [←hk] at hle
    omega

lemma wieferich_from_square {q a : ℕ} (hd : q^2 ∣ 2^a+1) (ha : 2*a ∣ q-1) :
    q^2 ∣ 2^(q-1)-1 := by
  obtain ⟨k,hk⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) (q^2)).mpr hd
  push_cast at hz
  have hn : (2:ZMod (q^2))^a = -1 := eq_neg_of_add_eq_zero_left hz
  have he : (2:ZMod (q^2))^(q-1) = 1 := by
    rw [hk, mul_comm 2 a, pow_mul, pow_mul, hn]
    norm_num
  have hcast : ((2^(q-1)-1:ℕ):ZMod (q^2))=0 := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _) : 1≤2^(q-1))]
    push_cast
    rw [he,sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

-- Factor-balance method from @jaredsaintaubin PR #39881.

lemma force_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have h0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have ha := hp.factorization_pos_of_dvd h0 hd
  have hb : ¬ 2 ≤ n.factorization p := fun hh => hs ((hp.pow_dvd_iff_le_factorization h0).mpr hh)
  omega

lemma source_budget {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hz : z.Prime) (hz2 : z≠2) :
    n.factorization z = (2^padicValNat 2 n+1).factorization z +
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z := by
  obtain ⟨hpos,hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hpos.ne'⟩
  rw [←Finset.prod_erase_mul _ _ h2mem, mul_comm] at hs
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hs
  have hp0 : (∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hf := congrArg (fun m : ℕ => m.factorization z) hs
  rw [Nat.factorization_mul (by positivity) hp0, Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finset_sum_apply,
      Nat.factorization_mul (by norm_num : (2:ℕ)≠0) hpos.ne',
      Finsupp.add_apply] at hf
  have hzero : (2:ℕ).factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd))
  rw [hzero,zero_add] at hf
  exact hf.symm

lemma additional_source {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hz : z.Prime) (hz2 : z≠2)
    (hzsq : z^2 ∣ n) (hseed : ¬ z^2 ∣ 2^padicValNat 2 n+1) :
    ∃ p ∈ n.primeFactors.erase 2, p≠z ∧ z ∣ 1+p^n.factorization p := by
  have hb := source_budget hn h2 hz hz2
  have hne := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hlow := (hz.pow_dvd_iff_le_factorization hne).mp hzsq
  have hlt : (2^padicValNat 2 n+1).factorization z < 2 := by
    exact Nat.lt_of_not_ge (fun hh => hseed ((hz.pow_dvd_iff_le_factorization (by positivity)).mpr hh))
  by_contra! hnone
  have hsum : (∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases he : p=z
    · subst p
      intro hd
      have hzd : z ∣ z^n.factorization z := by
        have hpos := hz.factorization_pos_of_dvd hne (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk,pow_succ]
        exact dvd_mul_left _ _
      have hone := Nat.dvd_sub hd hzd
      have h' : z ∣ 1 := by simpa using hone
      exact hz.not_dvd_one h'
    · exact hnone p hp he
  rw [hsum,add_zero] at hb
  omega

end LTS1052S4E

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ padicValNat 2 n →
    (∀ z ∈ S, 6299+2101*S.card ≤ 4*z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z ∧
      n.factorization z = (2^padicValNat 2 n+1).factorization z +
        ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z ∧
      z^2 ∣ 2^padicValNat 2 n+1 ∧ z^2 ∣ 2^(z-1)-1) → padicValNat 2 n ≤ A₁

def H2 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ padicValNat 2 n →
    (∀ z ∈ S, 6299+2101*S.card ≤ 4*z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z ∧
      n.factorization z = (2^padicValNat 2 n+1).factorization z +
        ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z ∧
      (2^padicValNat 2 n+1).factorization z = 1 ∧
      ∃ p ∈ S, p≠z ∧ z ∣ 1+p^n.factorization p) → padicValNat 2 n ≤ A₁

def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    ordCompl[2] (padicValNat 2 n) = 1 → n.factorization 3 = 1 →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    64 ≤ padicValNat 2 n →
    (∀ z ∈ S, 6299+2101*S.card ≤ 4*z ∧ 2100 ≤ z) →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧ z ∣ 2 ^ padicValNat 2 n + 1 ∧
      2 * padicValNat 2 n ∣ z - 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1 ∧ 2 * padicValNat 2 n + 1 ≤ z ∧
      n.factorization z = (2^padicValNat 2 n+1).factorization z +
        ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z ∧
      (2^padicValNat 2 n+1).factorization z = 1 ∧
      ∃ p ∈ n.primeFactors.erase 2, p∉S ∧ n.factorization p = 1 ∧ z ∣ p+1 ∧ 4*z-1≤p) → padicValNat 2 n ≤ A₁


open LTS1052S4E
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2.H3 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩ ⟨A3,hA3⟩
  refine ⟨max 16 (max A1 (max A2 A3)), fun n hn hnsq S hS hmin hprod ha4 h4a hord h3 hsum hz => ?_⟩
  obtain ⟨z,hzS,hzp,hz137,hz24,hzd,hzsub,hzev,hzv2,hzl⟩ := hz
  have hfloor : ∀ u ∈ S, 6299+2101*S.card ≤ 4*u ∧ 2100 ≤ u := fun u hu =>
    ⟨admissible_floor (fun v hv => (hmin v hv).2) hprod u hu,
      floor2100 (fun v hv => (hmin v hv).2) hprod u hu⟩
  by_cases h16 : padicValNat 2 n = 16
  · rw [h16]; exact le_max_left _ _
  have ha64 := fermat_large ha4 hord hzp (hfloor z hzS).2 hz24 hzd h16
  have h2 : 2 ∣ n := by
    have hpow : 2^1 ∣ 2^padicValNat 2 n := Nat.pow_dvd_pow 2 (by omega)
    simpa using hpow.trans (pow_padicValNat_dvd (p:=2) (n:=n))
  have hz2 : z≠2 := (hS z).mp hzS |>.2.1
  have hzsq := (hS z).mp hzS |>.2.2
  have hb := source_budget hn h2 hzp hz2
  by_cases hs : z^2 ∣ 2^padicValNat 2 n+1
  · exact (hA1 n hn hnsq S hS hmin hprod ha4 h4a hord h3 hsum ha64 hfloor
      ⟨z,hzS,hzp,hz137,hz24,hzd,hzsub,hzev,hzv2,hzl,hb,hs,wieferich_from_square hs hzsub⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hseed1 : (2^padicValNat 2 n+1).factorization z = 1 := by
    have hpos := hzp.factorization_pos_of_dvd (by positivity : 2^padicValNat 2 n+1≠0) hzd
    have hlt : ¬2≤(2^padicValNat 2 n+1).factorization z := fun h =>
      hs ((hzp.pow_dvd_iff_le_factorization (by positivity)).mpr h)
    omega
  obtain ⟨p,hp,hpz,hpd⟩ := additional_source hn h2 hzp hz2 hzsq hs
  by_cases hpS : p∈S
  · exact (hA2 n hn hnsq S hS hmin hprod ha4 h4a hord h3 hsum ha64 hfloor
      ⟨z,hzS,hzp,hz137,hz24,hzd,hzsub,hzev,hzv2,hzl,hb,hseed1,p,hpS,hpz,hpd⟩).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hp2 := Finset.ne_of_mem_erase hp
    have hpf := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hpn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hpsq : ¬p^2 ∣ n := fun h => hpS ((hS p).mpr ⟨hpf,hp2,h⟩)
    have he := force_simple hn hpf hpn hpsq
    have hpd' : z ∣ p+1 := by simpa [he,add_comm] using hpd
    have hpl := mod3_simple_floor hpf hp2 hzp (hfloor z hzS).2 (by omega) hpd'
    exact (hA3 n hn hnsq S hS hmin hprod ha4 h4a hord h3 hsum ha64 hfloor
      ⟨z,hzS,hzp,hz137,hz24,hzd,hzsub,hzev,hzv2,hzl,hb,hseed1,p,hp,hpS,he,hpd',hpl⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1
