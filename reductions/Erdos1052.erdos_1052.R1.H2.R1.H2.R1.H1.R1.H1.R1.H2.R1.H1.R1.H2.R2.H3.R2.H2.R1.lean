import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! Distinct donors have even exponent, and their unitary numerator factors other than two are at least 41249 and congruent to one modulo four. The donor interval and the reciprocal bound come from PRs 48701 and 50355. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1

def H1 : Prop := ∀ z : ℕ, z.Prime → 41249≤z → z≤63472 → z%3=1 → (2*z-1).Prime → ¬ z+1 ∣ 2^16*3*5*7*19*31*223*607*3967*8191*19423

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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    padicValNat 2 n % 8192 ≠ 4096 →
    (∀ t : ℕ, t.Prime → 63472<t → t<117804 → t%3=2 → ¬t∣n) →
    128 ∣ padicValNat 2 n →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    let classified := fun q : ℕ => window q ∧ 50000 < q ∧ ∃ z ∈ S, z ≤ 63472 ∧
      ((q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
       (q+3 = 4*z ∧ z%3 = 1 ∧ extra (2*z-1)))
    (∃ a b, classified a ∧ classified b ∧ a<b ∧ 100000 ≤ b ∧
      ∀ c, window c → c=a ∨ c=b) →
    (∀ z ∈ S, 41249 ≤ z → z ≤ 63472 → z % 3 = 1 → (2*z-1).Prime →
      Even (n.factorization z) ∧
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1+z^n.factorization z → 41249 ≤ p ∧ p%4=1) →
    padicValNat 2 n ≤ A

theorem supported {n z : ℕ} (zodd : Odd z) (zhi : z≤63472) (hd : z+1 ∣ 2*n)
    (small : ∀ p, p.Prime → p≠2 → p≤31736 → p∣n → (p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=19423) ∧ ¬p^2∣n) : z+1 ∣ 346252976305519898682654720 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd 346252976305519898682654720 (z+1)).mpr
  intro p k hp hpk
  by_cases zero : k=0
  · simp [zero]
  have pk : p∣p^k := dvd_pow_self _ zero
  have pd := pk.trans hpk
  by_cases two : p=2
  · subst p
    have hk : k≤16 := by
      by_contra! h
      have hle := Nat.le_of_dvd (by omega : 0<z+1) ((Nat.pow_dvd_pow 2 (by omega : 16≤k)).trans hpk)
      norm_num at hle
      omega
    exact (Nat.pow_dvd_pow 2 hk).trans (by decide : 2^16 ∣ 346252976305519898682654720)
  have cp : Nat.Coprime p 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h
    exact two ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have eqn : z+1=2*((z+1)/2) := by obtain ⟨w,hw⟩ := zodd; omega
  have ph : p∣(z+1)/2 := cp.dvd_of_dvd_mul_left (eqn ▸ pd)
  have ple := Nat.le_of_dvd (by have := hp.two_le; obtain ⟨w,hw⟩ := zodd; omega : 0<(z+1)/2) ph
  have pn := cp.dvd_of_dvd_mul_left (pd.trans hd)
  obtain ⟨mem,simple⟩ := small p hp two (by omega) pn
  have one : k=1 := by
    by_contra h
    have h2 : p^2 ∣ 2*n := ((Nat.pow_dvd_pow p (by omega : 2≤k)).trans hpk).trans hd
    exact simple ((cp.pow_left 2).dvd_of_dvd_mul_left h2)
  rw [one,pow_one]
  rcases mem with h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide


/-- A donor from the distinct-donor classification has even exponent whenever every small
odd component is simple and belongs to the listed core. -/
private theorem even_exponent (num : H1) {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (zd : z∣n) (lo : 41249≤z) (hi : z≤63472) (mod : z%3=1)
    (hq : (2*z-1).Prime)
    (small : ∀ p, p.Prime → p≠2 → p≤31736 → p∣n → (p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=19423) ∧ ¬p^2∣n) :
    Even (n.factorization z) := by
  by_contra bad
  have odd := Nat.not_even_iff_odd.mp bad
  have zm := Nat.mem_primeFactors.mpr ⟨hz, zd, hn.2.ne'⟩
  have part := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) zm
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at part
  have root : z+1 ∣ z^n.factorization z+1 := by simpa using odd.nat_add_dvd_pow_add_pow z 1
  have za := hz.eq_two_or_odd.resolve_left (by omega)
  exact num z hz lo hi mod hq (supported (Nat.odd_iff.mpr za) hi (root.trans (by simpa only [add_comm] using part)) small)
theorem modfour {z e p : ℕ} (he : Even e) (hp : p.Prime) (h2 : p≠2) (hd : p∣z^e+1) : p%4=1 := by
  obtain ⟨k,rfl⟩ := he
  letI : Fact p.Prime := ⟨hp⟩
  have eqz := (ZMod.natCast_eq_zero_iff (z^(k+k)+1) p).mpr hd
  push_cast at eqz
  rw [pow_add] at eqz
  have sq : ((z:ZMod p)^k)^2 = - (1:ZMod p)^2 := by
    rw [one_pow,pow_two]
    exact eq_neg_of_add_eq_zero_left eqz
  have hm := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (by exact one_ne_zero : (1:ZMod p)≠0) sq
  have odd := hp.eq_two_or_odd.resolve_left h2
  omega

theorem no_five {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (zd : z∣n)
    (hne : 19≠z) (h19 : 19∣n) (s19 : ¬19^2∣n) (s5 : ¬5^2∣n) : ¬5∣1+z^n.factorization z := by
  intro bad
  have p19 : Nat.Prime 19 := by decide
  have ep : n.factorization 19 = 1 := by
    have pos := p19.factorization_pos_of_dvd hn.2.ne' h19
    have top : ¬2 ≤ n.factorization 19 := fun h => s19 ((p19.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
    omega
  have part := Finset.prod_dvd_prod_of_subset ({19,z}: Finset ℕ) n.primeFactors
    (fun t => 1+t^n.factorization t) (Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨p19,h19,hn.2.ne'⟩)
      (Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩)))
  rw [Finset.prod_pair hne,OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at part
  simp only [ep,pow_one] at part
  have h := (Nat.mul_dvd_mul (by decide : 5∣1+19) bad).trans part
  exact s5 ((by decide : Nat.Coprime (5^2) 2).dvd_of_dvd_mul_left h)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2.H2 := by
  rintro num ⟨A,H⟩
  refine ⟨A,?_⟩
  intro n hn nonsq S hs sizes cap four h3 h5 h7 h19 sup d16 d64 h31 h223 h607 h3967 h48 thin floorS h8191 no7933 no16381 h19423 excluded mod8192 absent d128
  dsimp only
  intro pair
  apply H n hn nonsq S hs sizes cap four h3 h5 h7 h19 sup d16 d64 h31 h223 h607 h3967 h48 thin floorS h8191 no7933 no16381 h19423 excluded mod8192 absent d128 pair
  intro z zm lo hi zm3 qprime
  have facts := (hs z).mp zm
  have zp := facts.1
  have zd : z ∣ n := (dvd_pow_self z (by decide : (2:ℕ)≠0)).trans facts.2.2
  have simple (p : ℕ) (hp : p.Prime) (p2 : p ≠ 2) (ple : p≤41248) : ¬ p^2∣n := by
    intro sq
    have pm := (hs p).mpr ⟨hp,p2,sq⟩
    have ne : p≠z := by clear * - lo ple; omega
    have cost := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2.ThinDonor.budget thin (T := {p,z}) (Finset.insert_subset pm (Finset.singleton_subset_iff.mpr zm))
    rw [Finset.prod_pair ne] at cost
    have wp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2.ThinDonor.weight hp.pos ple
    have wz := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2.ThinDonor.weight zp.pos hi
    have w := mul_le_mul wp wz (by positivity) (by positivity)
    have bad := w.trans cost
    norm_num at bad
  have core (p : ℕ) (hp : p.Prime) (p2 : p≠2) (pl : p≤41248) (pd : p∣n) :
      (p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=19423) ∧ ¬p^2∣n := by
    have s := simple p hp p2 pl
    have e := excluded p hp pd s (by clear * - pl; omega)
    exact ⟨e.resolve_left p2,s⟩
  have even := even_exponent num hn zp zd lo hi zm3 qprime
    (fun p hp p2 ple pd => core p hp p2 (by clear * - ple; omega) pd)
  refine ⟨even, ?_⟩
  intro p pp p2 pd
  have m := modfour even pp p2 (by simpa only [add_comm] using pd)
  refine ⟨?_,m⟩
  by_contra! pl
  have comp := Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) (Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩)
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at comp
  have pn := (pp.dvd_mul.mp (pd.trans comp)).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  have c := (core p pp p2 (by clear * - pl; omega) pn).1
  have five : p=5 := by clear * - c m; omega
  subst p
  exact no_five hn zp zd (by clear * - lo; omega) h19 (simple 19 (by decide) (by decide) (by decide)) (simple 5 (by decide) (by decide) (by decide)) pd

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2_H2_R1
