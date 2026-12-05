import OMAReductions.R_oeis_a265402_R1_H1_R1_H2_R1

namespace BinomialFixedPoints

open Finset

private theorem equation_div {n p s : ℕ} (hp : p.Prime) (hd : p ∣ n) (hs : 2 ≤ s)
    (eq : 2*n=p+p^s) : 2*(n/p)=1+p^(s-1) := by
  have mul : p*(2*(n/p))=p*(1+p^(s-1)) := by
    calc p*(2*(n/p)) = 2*((n/p)*p) := by ring
         _ = 2*n := by rw [Nat.div_mul_cancel hd]
         _ = p+p^s := eq
         _ = p*(1+p^(s-1)) := by
           rw [show s=(s-1)+1 by omega] at *
           simp only [Nat.add_sub_cancel, pow_succ]
           ring
  exact Nat.eq_of_mul_eq_mul_left hp.pos mul

theorem reciprocal_lower {n : ℕ} (sf : Squarefree n) (two : 2 ≤ n)
    (assm : ∀ p ∈ n.primeFactors, ∃ s : ℕ, 2 ≤ s ∧ 2*n=p+p^s) :
    (1/2 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ)/p := by
  let D := ∑ p ∈ n.primeFactors, 2*(n/p)
  have nz : n ≠ 0 := by omega
  have mem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),n.minFac_dvd,nz⟩
  have lower : 2 ≤ D := by
    have h := Finset.single_le_sum (f:=fun p : ℕ => 2*(n/p)) (fun _ _ => Nat.zero_le _) mem
    have pos := Nat.div_pos (Nat.minFac_le (show 0<n by omega)) (Nat.minFac_pos n)
    omega
  have nd : n ∣ D-1 := by
    rw [←Nat.prod_primeFactors_of_squarefree sf]
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
    · intro p hp
      have prime := Nat.prime_of_mem_primeFactors hp
      have dvd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨s,hs,eq⟩ := assm p hp
      have c := equation_div prime dvd hs eq
      have lone : D ≡ 2*(n/p) [MOD p] := by
        apply Nat.sum_modEq_single (fun bad => (bad hp).elim)
        intro q hq hqp
        have pr := Nat.prime_of_mem_primeFactors hq
        have divisor := Nat.dvd_of_mem_primeFactors hq
        have pair : p*q ∣ n := (Nat.coprime_primes prime pr).mpr hqp.symm |>.mul_dvd_of_dvd_of_dvd dvd divisor
        obtain ⟨k,hk⟩ := pair
        have quot : n/q = p*k := by
          rw [hk,show p*q*k=p*k*q by ring,Nat.mul_div_cancel _ pr.pos]
        exact Nat.modEq_zero_iff_dvd.mpr ⟨2*k,by rw [quot]; ring⟩
      have residual : 1 ≡ 2*(n/p) [MOD p] := by
        rw [c]
        apply (Nat.modEq_iff_dvd' (by omega)).mpr
        simp only [Nat.add_sub_cancel_left]
        exact dvd_pow_self p (by omega)
      exact (Nat.modEq_iff_dvd' (by omega)).mp (residual.trans lone.symm)
  have le := Nat.le_of_dvd (show 0 < D-1 by omega) nd
  have castD : (D : ℚ) = (2*(n : ℚ)) * ∑ p ∈ n.primeFactors, (1 : ℚ)/p := by
    dsimp [D]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_div (Nat.dvd_of_mem_primeFactors hp) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero : (p : ℚ) ≠ 0)]
    ring
  have larger : (n : ℚ) < (D : ℚ) := by exact_mod_cast (show n < D by omega)
  rw [castD] at larger
  by_contra! fail
  have := mul_le_mul_of_nonneg_left fail (show 0 ≤ 2*(n : ℚ) by positivity)
  linarith

private theorem mod3_power {p s : ℕ} (h : p%3=2) : (p^s)%3=1 ∨ (p^s)%3=2 := by
  induction s with
  | zero => simp
  | succ k ih => rw [pow_succ,Nat.mul_mod,h]; rcases ih with a|a <;> rw [a] <;> decide

private theorem all_residues {n : ℕ} (odd : Odd n)
    (assm : ∀ p ∈ n.primeFactors, ∃ s : ℕ, 2 ≤ s ∧ 2*n=p+p^s)
    {p : ℕ} (hp : p ∈ n.primeFactors) (p3 : p ≠ 3) :
    ((2*n)%3=2 → p%3=1) ∧ ((2*n)%3≠2 → p%3=2) := by
  obtain ⟨s,_,eq⟩ := assm p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have non : p%3 ≠ 0 := by
    intro z
    exact p3 (((Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero z)).resolve_left (by decide)).symm
  have r := Nat.mod_lt p (by decide : 0<3)
  have eqmod := congrArg (fun x : ℕ => x%3) eq
  change (2*n)%3=(p+p^s)%3 at eqmod
  rw [Nat.add_mod] at eqmod
  rcases (show p%3=1 ∨ p%3=2 by omega) with h|h
  · rw [Nat.pow_mod, h,one_pow] at eqmod
    norm_num [h] at eqmod
    exact ⟨fun _ => h,fun hn => (hn eqmod).elim⟩
  · rcases mod3_power (s:=s) h with g|g <;> rw [h,g] at eqmod <;> norm_num at eqmod <;> omega

private theorem upper_five {S : Finset ℕ} (hcard : S.card=5) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (small : ∀ p ∈ S, p=a ∨ p=b ∨ c ≤ p)
    (bound : (5:ℚ)/c+(1/(a:ℚ)-1/(c:ℚ))+(1/(b:ℚ)-1/(c:ℚ)) < 1/2)
    (ac : a ≤ c) (bc : b ≤ c) : (∑ p ∈ S, (1:ℚ)/p) < 1/2 := by
  have apos : 0 < (a:ℚ) := by exact_mod_cast ha
  have bpos : 0 < (b:ℚ) := by exact_mod_cast hb
  have cpos : 0 < (c:ℚ) := by exact_mod_cast hc
  have ea : 0 ≤ 1/(a:ℚ)-1/(c:ℚ) := sub_nonneg.mpr (one_div_le_one_div_of_le apos (by exact_mod_cast ac))
  have eb : 0 ≤ 1/(b:ℚ)-1/(c:ℚ) := sub_nonneg.mpr (one_div_le_one_div_of_le bpos (by exact_mod_cast bc))
  have each (p : ℕ) (hp : p ∈ S) : (1:ℚ)/p ≤ 1/(c:ℚ) +
      (if p=a then (1/(a:ℚ)-1/(c:ℚ)) else 0) +
      (if p=b then (1/(b:ℚ)-1/(c:ℚ)) else 0) := by
    rcases small p hp with rfl|rfl|ge
    · simp only [if_pos rfl]
      split_ifs <;> linarith
    · simp only [if_pos rfl]
      split_ifs <;> linarith
    · have := one_div_le_one_div_of_le cpos (show (c:ℚ) ≤ p by exact_mod_cast ge)
      split_ifs <;> linarith
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    Finset.sum_ite_eq', Finset.mem_filter] at sum
  norm_num only [Nat.cast_ofNat] at sum
  simp only [div_eq_mul_inv,one_mul] at sum bound ea eb ⊢
  split_ifs at sum <;> linarith

theorem five_impossible {n : ℕ} (hcard : n.primeFactors.card=5) (odd : Odd n)
    (sf : Squarefree n) (assm : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2*n=p+p^s) :
    False := by
  have aux (p : ℕ) (hp : p ∈ n.primeFactors) :=
    assm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have n2 : 2 ≤ n := by
    by_contra! hn
    interval_cases n <;> simp at hcard
  by_cases three : 3 ∣ n
  · have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,three,by omega⟩
    obtain ⟨s,hs,eq⟩ := aux 3 h3
    have cd := equation_div (p:=3) (by decide) three hs eq
    have nd : (2*n)%3=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right three 2)
    have power : 3^(s-1)%3=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    have v := congrArg (fun x : ℕ => x%3) cd
    change (2*(n/3))%3=(1+3^(s-1))%3 at v
    rw [Nat.add_mod,power] at v
    let S := n.primeFactors.erase 3
    have card : S.card=4 := by dsimp [S]; rw [Finset.card_erase_of_mem h3,hcard]
    have all (p : ℕ) (hp : p ∈ S) : p ≡ 2 [MOD 3] := by
      have H := Finset.mem_erase.mp hp
      exact (all_residues odd aux H.2 H.1).2 (by omega)
    have c := Nat.ModEq.prod all
    have prod : 3*(∏ p ∈ S,p)=n := by
      simpa [S,Nat.prod_primeFactors_of_squarefree sf] using
        Finset.mul_prod_erase n.primeFactors (fun p : ℕ => p) h3
    have part : n/3=∏ p ∈ S,p := by rw [←prod,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    simp only [Finset.prod_const,card] at c
    change (∏ p ∈ S,p)%3=2^4%3 at c
    rw [←part] at c
    omega
  · have low := reciprocal_lower sf n2 aux
    have oddp (p : ℕ) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
      intro he;subst p
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    have no3 (p : ℕ) (hp : p ∈ n.primeFactors) : p ≠ 3 := by
      intro eq;subst p;exact three (Nat.dvd_of_mem_primeFactors hp)
    by_cases one : (2*n)%3=2
    · have small (p : ℕ) (hp : p ∈ n.primeFactors) : p=7 ∨ p=13 ∨ 13 ≤ p := by
        have r := (all_residues odd aux hp (no3 p hp)).1 one
        have prime := Nat.prime_of_mem_primeFactors hp
        by_contra! z
        obtain ⟨za,zb,zu⟩ := z
        interval_cases p <;> norm_num at *
      have upper := upper_five hcard (by decide : 0<7) (by decide : 0<13) (by decide : 0<13)
        small (by norm_num) (by decide) (by decide)
      linarith
    · have small (p : ℕ) (hp : p ∈ n.primeFactors) : p=5 ∨ p=11 ∨ 17 ≤ p := by
        have r := (all_residues odd aux hp (no3 p hp)).2 one
        have prime := Nat.prime_of_mem_primeFactors hp
        have h2 := oddp p hp
        by_contra! z
        obtain ⟨za,zb,zu⟩ := z
        interval_cases p <;> norm_num at *
      have upper := upper_five hcard (by decide : 0<5) (by decide : 0<11) (by decide : 0<17)
        small (by norm_num) (by decide) (by decide)
      linarith

end BinomialFixedPoints

theorem OMA.solution : OMA.R_oeis_a265402_R1_H1_R1_H2_R1.H1 := by
  intro n card odd sf _ eq _
  exact (BinomialFixedPoints.five_impossible card odd sf eq).elim
