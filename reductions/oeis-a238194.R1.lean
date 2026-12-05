import OMAStatements.S_oeis_a238194

/-! Explicit square divisors tabulated for A238194 by Giovanni Resta. All modular
equalities below are checked by the kernel. The period p(p−1) is familiar from
Boyd, Martin and Thom (arXiv:1402.5148). We prove the period for the alternating
sign directly, then exclude the putative square divisor 79² for all n≥2. -/
namespace OMA.R_oeis_a238194_R1

open OMA.S_oeis_a238194

def H1 : Prop := ∀ n p : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed → p.Prime →
  p ≠ 79 → p*(p-1) ≤ 7100 →
  ¬ ((p*p : ℕ) : ℤ) ∣ v (2 + (n-2) % (p*(p-1)))

def H2 : Prop := ∀ n p : ℕ, 2 ≤ n → n ≤ 7101 → n ∉ listed → p.Prime →
  7100 < p*(p-1) → p ≤ (v n).natAbs.sqrt → ¬ ((p*p : ℕ) : ℤ) ∣ v n


theorem nonsquarefree_of_residue (n q : ℕ) (hq : 1 < q)
    (h : (n : ZMod (q*q)) ^ n + (-1 : ZMod (q*q)) ^ n *
      ((n : ZMod (q*q)) - 1) ^ (n-1) = 0) : ¬ Squarefree (v n) := by
  have hz : ((v n : ℤ) : ZMod (q*q)) = 0 := by simpa [v] using h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (v n) (q*q)).mp hz
  push_cast at hd
  intro hs
  have hu := hs (q : ℤ) hd
  rw [Int.isUnit_iff] at hu
  omega

theorem listed_not_squarefree (n : ℕ) (hn : n ∈ listed) : ¬ Squarefree (v n) := by
  simp only [listed, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nonsquarefree_of_residue 130 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 257 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 487 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 528 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 815 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 897 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 1176 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 1225 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 1320 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 1373 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 1430 179 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2029 179 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2050 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2084 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2198 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2247 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2526 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2608 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2895 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2936 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 2958 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 3166 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 3679 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 3849 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 3909 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 3950 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 4237 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 4319 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 4598 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 4647 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 4723 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 4795 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 5472 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 5487 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 5620 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 5669 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 5948 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 6030 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 6317 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 6358 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 6588 59 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 6677 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 6936 83 (by decide) (by reduce_mod_char)
  · exact nonsquarefree_of_residue 7101 59 (by decide) (by reduce_mod_char)



theorem linearize {R : Type*} [CommRing R] (a h : R) (hh : h*h=0) (n : ℕ) :
    (a+h)^(n+1) = a^(n+1) + (n+1 : ℕ)*a^n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+h), ih, pow_succ a (n+1), pow_succ a n]
    push_cast
    linear_combination ((n: R)+1)*a^n*hh

theorem shift_own_power {R : Type*} [CommRing R] (h : R) (hh : h*h=0) (n : ℕ)
    (hn : 0 < n) : ((n:R)+h)^n = (n:R)^n*(1+h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [linearize _ _ hh, pow_succ]
  ring

theorem shifted_value_power {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hc : a.Coprime p) :
  let T := p*(p-1)
  ((a+T : ℕ) : ZMod (p*p))^(a+T) = (a : ZMod (p*p))^a*(1+(T : ℕ)) := by
  intro T
  have ht : (p*p).totient = T := by
    simpa [pow_two, T] using Nat.totient_prime_pow_succ hp 1
  have hcop : (a+T).Coprime (p*p) := by
    apply Nat.Coprime.mul_right
    all_goals exact (Nat.coprime_add_mul_left_left a p (p-1)).mpr hc
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
  push_cast at he
  rw [ht] at he
  rw [pow_add, Nat.cast_add, he, mul_one]
  apply shift_own_power _ _ _ ha
  have hzero : ((p*p : ℕ) : ZMod (p*p)) = 0 := ZMod.natCast_self _
  push_cast at hzero
  change ((p*(p-1) : ℕ) : ZMod (p*p)) * ((p*(p-1) : ℕ) : ZMod (p*p)) = 0
  simp only [Nat.cast_mul]
  linear_combination (((p-1:ℕ) : ZMod (p*p)))^2*hzero



theorem power_vanish {p a : ℕ} (h : p ∣ a) (ha : 2 ≤ a) :
    (a : ZMod (p*p))^a = 0 := by
  have hz := (ZMod.natCast_eq_zero_iff (a*a) (p*p)).mpr (Nat.mul_dvd_mul h h)
  rw [Nat.cast_mul] at hz
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ha
  conv_lhs => arg 2; rw [hj]
  rw [pow_add, pow_two (a : ZMod (p*p)), hz, zero_mul]

theorem all_shifted {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    let T := p*(p-1)
    ((a+T : ℕ) : ZMod (p*p))^(a+T) = (a : ZMod (p*p))^a*(1+(T : ℕ)) := by
  by_cases hc : a.Coprime p
  · exact shifted_value_power hp ha hc
  dsimp only
  have hd : p ∣ a := by simpa [Nat.coprime_comm, hp.coprime_iff_not_dvd] using hc
  have hle := Nat.le_of_dvd ha hd
  have hp2 := hp.two_le
  rw [power_vanish (dvd_add hd (dvd_mul_right p (p-1))) (by omega), power_vanish hd (by omega), zero_mul]

theorem evaluate_shift (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n) :
    let T := p*(p-1)
    let E := fun k : ℕ => (k : ZMod (p*p))^k + (-1 : ZMod (p*p))^k *
      ((k-1 : ℕ) : ZMod (p*p))^(k-1)
    E (n+T) = E n * (1+(T : ℕ)) := by
  dsimp only
  have hn' : n + p*(p-1) - 1 = (n-1) + p*(p-1) := by omega
  rw [hn', all_shifted hp (by omega : 0 < n), all_shifted hp (by omega : 0 < n-1),
    pow_add, (Nat.even_mul_pred_self p).neg_one_pow, mul_one]
  ring


theorem shift_dvd_iff (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n) :
    ((p*p : ℕ) : ℤ) ∣ OMA.S_oeis_a238194.v (n+p*(p-1)) ↔
    ((p*p : ℕ) : ℤ) ∣ OMA.S_oeis_a238194.v n := by
  let T := p*(p-1)
  let E := fun k : ℕ => (k : ZMod (p*p))^k + (-1 : ZMod (p*p))^k *
    ((k-1 : ℕ) : ZMod (p*p))^(k-1)
  have hcast (k : ℕ) (hk : 1 ≤ k) : ((OMA.S_oeis_a238194.v k : ℤ) : ZMod (p*p)) = E k := by
    simp [OMA.S_oeis_a238194.v, E, Nat.cast_sub hk]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    hcast _ (by omega), hcast _ (by omega)]
  have h := evaluate_shift p n hp hn
  change E (n+T) = E n*(1+(T : ZMod (p*p))) at h
  rw [h]
  have hz : (T : ZMod (p*p)) * T = 0 := by
    have hzero := ZMod.natCast_self (p*p)
    rw [Nat.cast_mul] at hzero
    dsimp [T]
    simp only [Nat.cast_mul]
    linear_combination (((p-1:ℕ) : ZMod (p*p)))^2*hzero
  constructor
  · intro hprod
    calc E n = (E n * (1 + T)) * (1 - T) := by linear_combination (E n)*hz
         _ = 0 := by rw [hprod, zero_mul]
  · intro he
    rw [he, zero_mul]

theorem reduce_index (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n)
    (hd : ((p*p : ℕ) : ℤ) ∣ OMA.S_oeis_a238194.v n) :
    ∃ r : ℕ, 2 ≤ r ∧ r < 2+p*(p-1) ∧ ((p*p : ℕ) : ℤ) ∣ OMA.S_oeis_a238194.v r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hh : n < 2+p*(p-1)
    · exact ⟨n,hn,hh,hd⟩
    · have hpos : 0 < p*(p-1) := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
      have hsmall : 2 ≤ n-p*(p-1) := by omega
      have heq : n-p*(p-1)+p*(p-1) = n := by omega
      apply ih (n-p*(p-1)) (by omega) hsmall
      apply (shift_dvd_iff p _ hp hsmall).mp
      rwa [heq]



set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem table79 : ∀ i : Fin 6162, ¬ (6241 : ℤ) ∣ v (i.val+2) := by decide +kernel

theorem no_79 (n : ℕ) (hn : 2 ≤ n) : ¬ ((79*79 : ℕ) : ℤ) ∣ v n := by
  intro h
  obtain ⟨r, hr, hlt, hd⟩ := reduce_index 79 n (by decide) hn h
  let i : Fin 6162 := ⟨r-2, by omega⟩
  have hi : i.val+2 = r := by dsimp [i]; omega
  exact table79 i (hi.symm ▸ hd)

theorem reduce_residue (p n : ℕ) (hp : p.Prime) (hn : 2 ≤ n)
    (hd : ((p*p : ℕ) : ℤ) ∣ v n) :
    ((p*p : ℕ) : ℤ) ∣ v (2 + (n-2) % (p*(p-1))) := by
  have ht : 0 < p*(p-1) := Nat.mul_pos hp.pos (by have := hp.two_le; omega)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 2+p*(p-1)
    · rwa [Nat.mod_eq_of_lt (by omega : n-2 < p*(p-1)), show 2+(n-2)=n by omega]
    · let k := n-p*(p-1)
      have hk : 2 ≤ k := by dsimp [k]; omega
      have heq : k+p*(p-1) = n := by dsimp [k]; omega
      have hd' : ((p*p : ℕ) : ℤ) ∣ v k := (shift_dvd_iff p k hp hk).mp (heq.symm ▸ hd)
      have h := ih k (by dsimp [k]; omega) hk hd'
      rwa [show n-2 = (k-2)+p*(p-1) by omega, Nat.add_mod_right]

theorem value_ne_zero (n : ℕ) (hn : 2 ≤ n) : v n ≠ 0 := by
  intro he
  apply no_79 n hn
  rw [he]
  exact dvd_zero _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238194.main := by
  intro small large n hn hle
  constructor
  · intro hbad
    by_contra hnot
    rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hbad
    push Not at hbad
    obtain ⟨p, hp, hd⟩ := hbad
    have hd' := Int.natCast_dvd.mpr hd
    have h79 : p ≠ 79 := by rintro rfl; exact no_79 n hn hd'
    by_cases ht : p*(p-1) ≤ 7100
    · exact small n p hn hle hnot hp h79 ht (reduce_residue p n hp hn hd')
    · have hz : 0 < (v n).natAbs := Int.natAbs_pos.mpr (value_ne_zero n hn)
      exact large n p hn hle hnot hp (by omega) (Nat.le_sqrt.mpr (Nat.le_of_dvd hz hd)) hd'
  · exact listed_not_squarefree n

end OMA.R_oeis_a238194_R1
