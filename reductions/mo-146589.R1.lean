import OMAStatements.S_mo_146589
import Mathlib

namespace OMA.R_mo_146589_R1
open ArithmeticFunction
open scoped BigOperators

theorem factor_congruence {m p k : ℕ} (hp : p.Prime) (hc : m.Coprime p)
    (test : (m*p^(k+1))*Nat.totient (m*p^(k+1)) ≡ 2 [MOD sigma 1 (m*p^(k+1))]) :
    m * Nat.totient m * (p-1) ≡ 2*p^3 [MOD sigma 1 (p^(k+1))] := by
  let S := sigma 1 (p^(k+1))
  have hgeo : S*(p-1)+1=p^(k+2) := by
    dsimp [S]
    rw [sigma_one_apply_prime_pow hp]
    simpa only [Nat.sub_add_cancel hp.one_le] using geom_sum_mul_add (p-1) (k+2)
  have hone : p^(k+2) ≡ 1 [MOD S] := by
    rw [← hgeo]
    simp [Nat.ModEq, Nat.add_mod]
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right _),
    Nat.totient_mul (hc.pow_right _), Nat.totient_prime_pow_succ hp] at test
  have h := (test.of_mul_left (sigma 1 m)).mul_right (p^3)
  have eqn : m*p^(k+1)*(Nat.totient m*(p^k*(p-1)))*p^3 =
      m*Nat.totient m*(p-1)*(p^(k+2))^2 := by simp only [pow_succ]; ring
  rw [eqn] at h
  exact ((by simpa only [one_pow,mul_one] using
      (hone.pow 2).mul_left (m*Nat.totient m*(p-1)) :
      m*Nat.totient m*(p-1)*(p^(k+2))^2 ≡ m*Nat.totient m*(p-1) [MOD S])).symm.trans h


private theorem one_sieve {a p : ℕ} (hp : p.Prime) (ha : 0 < a)
    (test : a*(p-1) ≡ 2*p^3 [MOD sigma 1 (p^1)]) : p+1 ∣ 2*(a-1) := by
  have hmod : sigma 1 (p^1) = p+1 := by rw [sigma_one_apply_prime_pow hp]; simp [Finset.sum_range_succ,add_comm]
  rw [hmod, ← ZMod.natCast_eq_natCast_iff] at test
  push_cast [Nat.cast_sub hp.one_le] at test
  have e : (p : ZMod (p+1))+1 = 0 := by exact_mod_cast (ZMod.natCast_self (p+1))
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast [Nat.cast_sub ha]
  have sub : (p : ZMod (p+1)) = -1 := by linear_combination e
  rw [sub] at test
  linear_combination -test

private theorem two_sieve {a p : ℕ} (hp : p.Prime)
    (test : a*(p-1) ≡ 2*p^3 [MOD sigma 1 (p^2)]) : p^2+p+1 ∣ 3*a^2+6*a+4 := by
  let q := p^2+p+1
  have hmod : sigma 1 (p^2) = q := by rw [sigma_one_apply_prime_pow hp]; dsimp [q]; simp [Finset.sum_range_succ]; ring
  rw [hmod, ← ZMod.natCast_eq_natCast_iff] at test
  push_cast [Nat.cast_sub hp.one_le] at test
  have e : (p : ZMod q)^2+p+1 = 0 := by exact_mod_cast (ZMod.natCast_self q)
  have h : (a : ZMod q)*p-(a+2) = 0 := by linear_combination test + 2*(p-1)*e
  change q ∣ _
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  linear_combination (a:ZMod q)^2*e - (a*p+(a+2)+a)*h

private theorem three_sieve {a p : ℕ} (hp : p.Prime)
    (test : a*(p-1) ≡ 2*p^3 [MOD sigma 1 (p^3)]) : p^2+1 ∣ a^2+(a+2)^2 := by
  let q := p^2+1
  have hmod : sigma 1 (p^3) = (p+1)*q := by rw [sigma_one_apply_prime_pow hp]; dsimp [q]; simp [Finset.sum_range_succ]; ring
  rw [hmod] at test
  have h := test.of_mul_left (p+1)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast [Nat.cast_sub hp.one_le] at h
  have e : (p : ZMod q)^2+1 = 0 := by exact_mod_cast (ZMod.natCast_self q)
  have t : ((a:ZMod q)+2)*p-a=0 := by linear_combination h + 2*p*e
  change q ∣ _
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  linear_combination ((a:ZMod q)+2)^2*e - ((a+2)*p+a)*t

private theorem unequal {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p) :
    m*Nat.totient m*(p-1) ≠ 2*p^3 := by
  intro he
  have divisor : m ∣ 2*p^3 := he ▸ dvd_mul_of_dvd_left (dvd_mul_right m _) _
  have sm : m ∣ 2 := (hc.pow_right 3).dvd_of_dvd_mul_right divisor
  have h2 := hp.two_le
  have hcube := Nat.le_self_pow (by decide : 3 ≠ 0) p
  rcases (Nat.dvd_prime Nat.prime_two).mp sm with rfl | rfl <;>
    norm_num at he <;> omega

theorem large_sieve {m p k : ℕ} (hp : p.Prime) (hc : m.Coprime p) (hk : 3 ≤ k)
    (test : m*Nat.totient m*(p-1) ≡ 2*p^3 [MOD sigma 1 (p^(k+1))]) :
    p^k < m*Nat.totient m := by
  have top : p^(k+1) < sigma 1 (p^(k+1)) := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
    have hpos : 0 < ∑ i ∈ Finset.range (k+1), p^i :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    omega
  have three : p^3 ≤ p^k := Nat.pow_le_pow_right hp.pos hk
  have bot : 2*p^3 < sigma 1 (p^(k+1)) := by
    apply lt_of_le_of_lt _ top
    rw [pow_succ]
    exact Nat.mul_le_mul hp.two_le three |>.trans_eq (Nat.mul_comm _ _)
  let a := m*Nat.totient m
  change a*(p-1) ≡ 2*p^3 [MOD sigma 1 (p^(k+1))] at test
  have hne := unequal hp hc
  have lower : sigma 1 (p^(k+1)) ≤ a*(p-1) := by
    by_contra! hlt
    have eq : a*(p-1)=2*p^3 := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt bot] using test
    exact hne eq
  rw [pow_succ] at top
  have hle : a*(p-1) ≤ a*p := Nat.mul_le_mul_left a (Nat.sub_le _ _)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le top (lower.trans hle))


private theorem tiny {m p e : ℕ} (hm : 0 < m) (hsmall : m ≤ 2) (hp : p.Prime)
    (w : (let a := m*Nat.totient m;
      (e = 1 ∧ p+1 ∣ 2*(a-1)) ∨ (e = 2 ∧ p^2+p+1 ∣ 3*a^2+6*a+4) ∨
    (e = 3 ∧ p^2+1 ∣ a^2+(a+2)^2))) (hn : 9 < m*p^e)
    (ht : (m*p^e)*Nat.totient (m*p^e) ≡ 2 [MOD sigma 1 (m*p^e)]) : (m*p^e).Prime := by
  have h2 := hp.two_le
  rcases w with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · interval_cases m
    · simpa using hp
    · norm_num at h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
  · have bound : p^2+p+1 ≤ 28 := by
      interval_cases m <;> norm_num at h <;>
        exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    have small : p ≤ 4 := by nlinarith
    interval_cases m <;> interval_cases p <;> first | omega | exact False.elim ((by decide : ¬ _) ht)
  · have bound : p^2+1 ≤ 20 := by
      interval_cases m <;> norm_num at h <;>
        exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    have small : p ≤ 4 := by nlinarith
    interval_cases m <;> interval_cases p <;> first | omega | exact False.elim ((by decide : ¬ _) ht)

def H1 : Prop := ∀ m p e : ℕ, 2 < m → p.Prime → m.Coprime p → 9 < m*p^e →
    (let a := m*Nat.totient m;
      (e = 1 ∧ p+1 ∣ 2*(a-1)) ∨ (e = 2 ∧ p^2+p+1 ∣ 3*a^2+6*a+4) ∨
    (e = 3 ∧ p^2+1 ∣ a^2+(a+2)^2)) →
    ¬ ((m*p^e)*Nat.totient (m*p^e) ≡ 2 [MOD sigma 1 (m*p^e)])

def H2 : Prop := ∀ m p k : ℕ, 2 < m → p.Prime → m.Coprime p → 3 ≤ k →
    p^k < m*Nat.totient m →
    ¬ ((m*p^(k+1))*Nat.totient (m*p^(k+1)) ≡ 2 [MOD sigma 1 (m*p^(k+1))])

theorem main : H1 → H2 → type_of% @OMA.S_mo_146589.main := by
  intro low high n hn ht
  let p := n.minFac
  let m := ordCompl[p] n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hc : m.Coprime p := (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).symm
  have he := hp.factorization_pos_of_dvd (by omega : n ≠ 0) (Nat.minFac_dvd n)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have split : m*p^(k+1) = n := by
    rw [Nat.mul_comm]
    change p ^ k.succ * m = n
    rw [← hk]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  rw [← split] at ht hn ⊢
  have hm : 0 < m := Nat.pos_of_mul_pos_right (by omega : 0 < m*p^(k+1))
  have fac := factor_congruence hp hc ht
  by_cases h : 3 ≤ k
  · have b := large_sieve hp hc h fac
    have hm3 : 2 < m := by
      by_contra! small
      have bound : 2 ≤ p^k := hp.two_le.trans (Nat.le_self_pow (by omega) p)
      have sm (r : ℕ) (hr : r ≤ 2) : r * Nat.totient r ≤ 2 := by interval_cases r <;> decide
      exact (Nat.not_lt_of_ge (le_trans (sm m small) bound)) b
    exact False.elim (high m p k hm3 hp hc h b ht)
  · have hk2 : k ≤ 2 := by omega
    have w : (let a := m*Nat.totient m;
      (k+1 = 1 ∧ p+1 ∣ 2*(a-1)) ∨ (k+1 = 2 ∧ p^2+p+1 ∣ 3*a^2+6*a+4) ∨
    (k+1 = 3 ∧ p^2+1 ∣ a^2+(a+2)^2)) := by
      interval_cases k
      · exact Or.inl ⟨rfl,one_sieve hp (Nat.mul_pos hm (Nat.totient_pos.mpr hm)) fac⟩
      · exact Or.inr (Or.inl ⟨rfl,two_sieve hp fac⟩)
      · exact Or.inr (Or.inr ⟨rfl,three_sieve hp fac⟩)
    by_cases small : m ≤ 2
    · exact tiny hm small hp w hn ht
    · exact False.elim (low m p (k+1) (by omega) hp hc hn w ht)

end OMA.R_mo_146589_R1
