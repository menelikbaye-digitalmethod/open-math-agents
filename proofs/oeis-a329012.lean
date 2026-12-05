import OMAStatements.S_oeis_a329012

namespace OMA.S_oeis_a329012
private theorem five_mod6 (k : ℕ) : 5^k % 6 = if k%2=0 then 1 else 5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : k%2=0
    · simp [h, show (k+1)%2≠0 by omega]
    · simp [h, show (k+1)%2=0 by omega]

private theorem content_pow5 (s : ℕ) : content (5^s) = 6 := by
  let n := 5^s
  have hn : 0 < n := by positivity
  have ho : n%2=1 := by dsimp [n]; rw [Nat.pow_mod]; simp
  have h6 : 6 ∣ content n := by
    apply Finset.dvd_gcd
    intro k hk
    unfold coeff
    have hh : 6 ∣ (if k%2=0 then 5^k-1 else 5^k+1) := by
      apply Nat.dvd_of_mod_eq_zero
      have h := five_mod6 k
      have hp : 0 < 5^k := by positivity
      split <;> simp_all <;> omega
    exact dvd_mul_of_dvd_right hh _
  have h1 : content n ∣ coeff n 1 := Finset.gcd_dvd (by simp; omega : 1 ∈ Finset.range (n+1))
  have h2 : content n ∣ coeff n n := Finset.gcd_dvd (by simp : n ∈ Finset.range (n+1))
  have h1' : content n ∣ 6 * 5^(s+(n-1)) := by
    simpa [coeff, Nat.choose_one_right, n, pow_add, mul_assoc, mul_comm, mul_left_comm] using h1
  have h2' : content n ∣ 5^n+1 := by simpa [coeff, ho] using h2
  have hc : (5^n+1).Coprime 5 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    have hz : 5^n % 5 = 0 := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hk, pow_succ, Nat.mul_mod]
      simp
    rw [Nat.add_mod, hz]
    decide
  have hc' : (content n).Coprime (5^(s+(n-1))) :=
    (Nat.Coprime.coprime_dvd_left h2' hc).pow_right _
  exact Nat.dvd_antisymm (hc'.dvd_of_dvd_mul_right h1') h6

private theorem pow5_large (L : ℕ) : 4*(L+1) ≤ 5^(L+2) := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [show L+1+2=L+2+1 by omega, pow_succ]
    omega

private theorem ten_mod60 (k : ℕ) (hk : 2 ≤ k) : 10^k % 60 = 40 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=1
    · subst k; decide
    · rw [pow_succ, Nat.mul_mod, ih (by omega)]

private theorem block_digit (n t : ℕ) (ht : t+2 ≤ n) (he : 4^n < 10^t) :
    ((10^n-4^n)/6/10^t)%10=6 := by
  let k := n-t
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hpow : 10^n = 10^k * 10^t := by
    rw [← pow_add, show k+t=n by dsimp [k]; omega]
  have hmod := ten_mod60 k hk
  let q := 10^k / 60
  have hq : 10^k = 60*q+40 := by
    have := Nat.mod_add_div (10^k) 60
    dsimp [q]; omega
  have hp : 0 < 10^t := by positivity
  rw [Nat.div_div_eq_div_mul, show (10^n-4^n)/(6*10^t)=10*q+6 by
    apply Nat.div_eq_of_lt_le
    · rw [hpow,hq]
      have hA : (10*q+6)*(6*10^t) = 60*q*10^t+36*10^t := by ring
      have hB : (60*q+40)*10^t = 60*q*10^t+40*10^t := by ring
      rw [hA,hB]
      omega
    · rw [hpow,hq]
      have hA : (10*q+6+1)*(6*10^t) = 60*q*10^t+42*10^t := by ring
      have hB : (60*q+40)*10^t = 60*q*10^t+40*10^t := by ring
      rw [hA,hB]
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)]
  omega

end OMA.S_oeis_a329012

open OMA.S_oeis_a329012
theorem OMA.solution : type_of% @OMA.S_oeis_a329012.main := by
  intro L hL
  let n := 5^(L+2)
  have hn := pow5_large L
  change 4*(L+1) ≤ n at hn
  let j := n-(L+1)
  have hj : j+(L+1)=n := by dsimp [j]; omega
  have hp : 10^(L+1) ≤ 2^n := by
    calc
      10^(L+1) ≤ 16^(L+1) := Nat.pow_le_pow_left (by decide) _
      _ = 2^(4*(L+1)) := by rw [pow_mul]; norm_num
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
  have h4 : 4^n < 10^j := by
    have hh : 4^n * 10^(L+1) < 10^j * 10^(L+1) := calc
      _ ≤ 4^n * 2^n := Nat.mul_le_mul_left _ hp
      _ = 8^n := by rw [← mul_pow]; norm_num
      _ < 10^n := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = _ := by rw [← pow_add,hj]
    exact Nat.lt_of_mul_lt_mul_right hh
  refine ⟨n, by omega, j, 6, by decide, ?_, ?_⟩
  · unfold a
    rw [show content n = 6 from content_pow5 (L+2)]
    have ht : j+L-1+2 ≤ n := by omega
    have he : 4^n < 10^(j+L-1) := lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by decide) (by omega))
    have hd := block_digit n (j+L-1) ht he
    by_contra! hc
    rw [Nat.div_eq_of_lt hc] at hd
    simp at hd
  · intro i hi
    unfold a
    rw [show content n = 6 from content_pow5 (L+2)]
    exact block_digit n (j+i) (by omega) (lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by decide) (by omega)))
