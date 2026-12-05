import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! An odd valuation in the component of 2 must be matched in another component. A simple matching prime has successor (6j+4)z, while a repeated matching prime gives two distinct members of S. -/
-- Credit: @Rexarrior
-- The simple-prime uniqueness argument follows @Pixelstorm44, PR #38836.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem transferPrime {v : ℕ} (hv : v % 3 = 2) :
    ∃ p ∈ v.primeFactors, p % 3 = 2 ∧ Odd (v.factorization p) := by
  classical
  by_contra! h
  have term (p : ℕ) (hp : p ∈ v.primeFactors) : p ^ v.factorization p ≡ 1 [MOD 3] := by
    obtain ⟨_,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rcases Nat.mod_lt p (by decide : 0 < 3) |> (fun hh => show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h0|h1|h2
    · have hd3 := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    · simpa using (show p ≡ 1 [MOD 3] from h1).pow (v.factorization p)
    · have hev : Even (v.factorization p) := Nat.not_odd_iff_even.mp (h p hp h2)
      obtain ⟨k,hk⟩ := hev
      have hpow : p ^ 2 ≡ 1 [MOD 3] := ((show p ≡ 2 [MOD 3] from h2).pow 2).trans (by decide)
      rw [show v.factorization p = 2 * k by omega, pow_mul]
      simpa using hpow.pow k
  have hh : (∏ p ∈ v.primeFactors, p ^ v.factorization p) ≡ 1 [MOD 3] := by
    apply Finset.prod_induction _ (fun x : ℕ => x ≡ 1 [MOD 3])
    · intro a b ha hb
      simpa using ha.mul hb
    · rfl
    · exact term
  rw [← Nat.prod_primeFactors_pow_factorization (by omega)] at hh
  exact (by omega : ¬ v % 3 = 1) hh



theorem dvd_sub_one_of_two_pow_dvd_exponent {q b e s : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (he : 2 ^ s ∣ e) (hd : q ∣ b ^ e + 1) :
    2 ^ (s + 1) ∣ q - 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [mul_comm (2 ^ s) k, pow_mul] at hd
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd
  exact ⟨j, by rw [hj, Nat.add_sub_cancel, mul_comm]⟩


/-- If the component at two contributes an odd multiplicity of an odd prime
whose multiplicity in a unitary perfect number is even, another component
contributes an odd multiplicity of that prime. -/
theorem exists_odd_factorization_component {n z : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (hz : z.Prime) (hz2 : z ≠ 2)
    (heven : Even (n.factorization z))
    (hodd : Odd ((1 + 2 ^ n.factorization 2).factorization z)) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧
      Odd ((1 + p ^ n.factorization p).factorization z) := by
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization z
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩
  have htwo_zero : (2 : ℕ).factorization z = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd)
  have hsum : (∑ p ∈ n.primeFactors, v p) = n.factorization z := by
    have hval := congrArg (fun m : ℕ => m.factorization z)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (g := fun p => 1 + p ^ n.factorization p)
        (fun p _ => by positivity),
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne',
      Finsupp.add_apply, htwo_zero, zero_add] at hval
    exact hval
  have hrest : Odd (∑ p ∈ n.primeFactors.erase 2, v p) := by
    have hsplit := Finset.sum_erase_add n.primeFactors v htwo
    rw [hsum] at hsplit
    change Odd (v 2) at hodd
    rw [Nat.odd_iff] at hodd ⊢
    rw [Nat.even_iff] at heven
    omega
  have hwitness : ∃ p ∈ n.primeFactors.erase 2, Odd (v p) := by
    by_contra! hall
    have hEven : Even (∑ p ∈ n.primeFactors.erase 2, v p) :=
      Finset.even_sum v (fun p hp => Nat.not_odd_iff_even.mp (hall p hp))
    exact (Nat.not_odd_iff_even.mpr hEven) hrest
  obtain ⟨p, hp, hpodd⟩ := hwitness
  obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
  refine ⟨p, hpn, hp2, ?_, hpodd⟩
  intro hpz
  subst p
  have he : n.factorization z ≠ 0 :=
    (hz.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)).ne'
  have hnself : ¬ z ∣ 1 + z ^ n.factorization z := fun h =>
    hz.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self z he)).mpr h)
  have hzero : v z = 0 := Nat.factorization_eq_zero_of_not_dvd hnself
  exact Nat.not_odd_zero (hzero ▸ hpodd)

def H1 : Prop :=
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
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ n.primeFactors,
  n.factorization p = 1 ∧ ((∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
  (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
  z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
  Odd ((1 + p ^ n.factorization p).factorization z)) ∧ ∃ j : ℕ, p + 1 = (6*j+4)*z) → padicValNat 2 n ≤ A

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
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ z ∈ S, ∃ p ∈ S, z ≠ p ∧ ((∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
  (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
  z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
  Odd ((1 + p ^ n.factorization p).factorization z))) → padicValNat 2 n ≤ A

set_option maxHeartbeats 130000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc hw
  let m := padicValNat 2 n
  have hm2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨a,ha4⟩ := h4
  have hpow3 : 2^m ≡ 1 [MOD 3] := by
    change 2^padicValNat 2 n ≡ 1 [MOD 3]
    rw [ha4,pow_mul]
    simpa using (show 2^4 ≡ 1 [MOD 3] by decide).pow a
  have hpow5 : 2^m ≡ 1 [MOD 5] := by
    change 2^padicValNat 2 n ≡ 1 [MOD 5]
    rw [ha4,pow_mul]
    simpa using (show 2^4 ≡ 1 [MOD 5] by decide).pow a
  have h4' : 4 ∣ padicValNat 2 n := ⟨a,ha4⟩
  have h3mod : (1+2^m)%3=2 := (hpow3.add_left 1)
  obtain ⟨z,hz,hz3,hodd⟩ := transferPrime h3mod
  obtain ⟨hzp,hzd,_⟩ := Nat.mem_primeFactors.mp hz
  have hz2 : z ≠ 2 := by
    rintro rfl
    have hpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 48) h48
    have hpar := dvd_pow_self 2 (Nat.ne_of_gt hpos)
    clear * - hpar hzd
    omega
  have hz5 : z ≠ 5 := by
    rintro rfl
    change 2^m % 5 = 1 at hpow5
    clear * - hzd hpow5
    omega
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hS hm2
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  have n3 : 3 ∉ S := fun hs => (by decide : ¬ 25000 ≤ 3) (hge 3 hs)
  have n5 : 5 ∉ S := fun hs => (by decide : ¬ 25000 ≤ 5) (hge 5 hs)
  have p5 := (hmem 5).mpr ⟨by norm_num, by decide, h5, n5⟩
  have simple3 {q : ℕ} (hq : q ∈ P) (hq3 : q % 3 = 2) : q = 5 :=
    unique 3 (by norm_num) (by decide) n3 q hq 5 p5 (by clear * - hq3; omega) (by decide)
  have hzn : z ∣ n := by
    have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hm2,hn.2.ne'⟩
    have hh : z ∣ 2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact hzd.trans (by simpa [Nat.factorization_def _ Nat.prime_two,m] using
        (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hm))
    exact (hzp.dvd_mul.mp hh).resolve_left (fun h => hz2 ((Nat.prime_dvd_prime_iff_eq hzp Nat.prime_two).mp h))
  have hzS : z ∈ S := by
    by_contra hh
    exact hz5 (simple3 ((hmem z).mpr ⟨hzp,hz2,hzn,hh⟩) hz3)
  have hev := (hsup S (Finset.Subset.refl S) (fun p hp => ⟨((hS p).mp hp).1,ha p hp⟩) hb).2 z hzS hz3
  have ho2 : Odd ((1+2^n.factorization 2).factorization z) := by
    simpa [Nat.factorization_def _ Nat.prime_two,m] using hodd
  obtain ⟨p,hp,hp2,hpz,hop⟩ := exists_odd_factorization_component hn hm2 hzp hz2 hev ho2
  have hzpd : z ∣ 1+p^n.factorization p := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hop
    exact Nat.not_odd_zero hop
  have matchp : (∀ s, 2^s ∣ padicValNat 2 n → 2^(s+1) ∣ z-1) ∧
  (∀ s, 2^s ∣ n.factorization p → 2^(s+1) ∣ z-1) ∧
  z % 3 = 2 ∧ Odd ((1 + 2 ^ padicValNat 2 n).factorization z) ∧
  Odd ((1 + p ^ n.factorization p).factorization z) :=
    ⟨fun _ hs => dvd_sub_one_of_two_pow_dvd_exponent hzp hz2 hs (by simpa [add_comm] using hzd),
     fun _ hs => dvd_sub_one_of_two_pow_dvd_exponent hzp hz2 hs (by simpa [add_comm] using hzpd),hz3,hodd,hop⟩
  by_cases hpS : p ∈ S
  · apply le_trans (hB n hn hns S hS ha hb h4' h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc hw ⟨z,hzS,p,hpS,Ne.symm hpz,matchp⟩) (le_max_right _ _)
  · obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have epos := hpp.factorization_pos_of_dvd hn.2.ne' hpd
    have hsq : ¬ 2 ≤ n.factorization p := fun h => hpS ((hS p).mpr ⟨hpp,hp2,(hpp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    have he : n.factorization p = 1 := by clear * - hsq epos; omega
    have hdiv : z ∣ p + 1 := by
      by_contra hh
      rw [he,pow_one,add_comm,Nat.factorization_eq_zero_of_not_dvd hh] at hop
      simpa using hop
    obtain ⟨k,hk⟩ := hdiv
    have hlarge := hge z hzS
    have hkpos : 0 < k := by by_contra! h; simp [show k=0 by exact Nat.le_zero.mp h] at hk
    have hl := Nat.le_mul_of_pos_right z hkpos
    have pbig : 5 < p := by clear * - hl hk hlarge; omega
    have hpmod : p % 3 = 1 := by
      have hne : p % 3 ≠ 2 := fun h => (ne_of_gt pbig) (simple3 ((hmem p).mpr ⟨hpp,hp2,hpd,hpS⟩) h)
      have hne0 : p % 3 ≠ 0 := fun h => (ne_of_lt (lt_trans (by decide : 3 < 5) pbig)) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpp).mp (Nat.dvd_of_mod_eq_zero h))
      clear * - hne hne0
      omega
    have hk3 : k % 3 = 1 := by
      have hh := congrArg (· % 3) hk
      rw [Nat.add_mod, Nat.mul_mod, hpmod,hz3] at hh
      clear * - hh
      omega
    have hk2 : k % 2 = 0 := by
      have hpodd := hpp.eq_two_or_odd.resolve_left hp2
      have hzodd := hzp.eq_two_or_odd.resolve_left hz2
      have hh := congrArg (· % 2) hk
      rw [Nat.add_mod, Nat.mul_mod,hpodd,hzodd] at hh
      clear * - hh
      omega
    apply le_trans (hA n hn hns S hS ha hb h4' h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc hw ?_) (le_max_left _ _)
    exact ⟨z,hzS,p,hp,he,matchp,k/6,by rw [hk,mul_comm]; congr 1 <;> (clear * - hk2 hk3; omega)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
