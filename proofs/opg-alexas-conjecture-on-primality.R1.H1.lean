import OMAReductions.R_opg_alexas_conjecture_on_primality_R1

/-!
For an even modulus p all remainders are positive odd numbers. Equality of
their sum with the number of terms forces each tested odd base to have
(p−1)-st power one. If p = 2m with m composite and q its least prime factor,
then 2q² ≤ p. For large q, choose the largest odd a ≤ √(2q), then choose odd
b close to a so that c = 2q − ab is positive and small. All three odd bases
are tested. Their powers cannot all equal one modulo q because ab = −c and
p−1 is odd. A finite check covers the small prime factors.
-/

namespace AlexaEven

private noncomputable abbrev cutoff (p : ℕ) := ⌊(p : ℝ) ^ ((1 : ℝ)/3) / 2⌋₊

private theorem in_range {p i : ℕ} (hc : (2*i)^3 ≤ p) : i ≤ cutoff p := by
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2)]
  have h : ((2:ℝ)*i)^3 ≤ (p:ℝ) := by exact_mod_cast hc
  have he := Real.rpow_inv_natCast_pow (Nat.cast_nonneg p : (0:ℝ) ≤ p) (n := 3) (by norm_num)
  have hz : 0 ≤ (p:ℝ)^((1:ℝ)/3) := Real.rpow_nonneg (by positivity) _
  have he' : ((p:ℝ)^((1:ℝ)/3))^3 = p := by simpa [one_div] using he
  rw [← he'] at h
  nlinarith only [le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hz h]

private theorem neg_one_ne {q : ℕ} (hq : 2 < q) : (-1 : ZMod q) ≠ 1 := by
  intro he
  have hh : (2:ZMod q) = 0 := by linear_combination -he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp (show ((2:ℕ):ZMod q) = 0 from hh)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private theorem checked_base {p : ℕ} (hp : Even p) (hp8 : 8 ≤ p)
    (hs : ∑ i ∈ Finset.Icc 1 (cutoff p), (2*i+1)^(p-1)%p = cutoff p)
    {a : ℕ} (ha : Odd a) (hc : (a-1)^3 ≤ p) : a^(p-1) ≡ 1 [MOD p] := by
  obtain ⟨i, rfl⟩ := ha
  by_cases hi : i = 0
  · simp [hi, Nat.ModEq]
  have hiK : i ≤ cutoff p := in_range (by simpa using hc)
  have hi1 : i ∈ Finset.Icc 1 (cutoff p) := Finset.mem_Icc.mpr ⟨by omega, hiK⟩
  let f := fun j : ℕ => (2*j+1)^(p-1)%p
  have positive (j : ℕ) : 1 ≤ f j := by
    have hpow : Odd ((2*j+1)^(p-1)) := (show Odd (2*j+1) from ⟨j,rfl⟩).pow
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hpow
    have hm := Nat.mod_add_div ((2*j+1)^(p-1)) p
    have he : p * ((2*j+1)^(p-1)/p) = 2 * (u * ((2*j+1)^(p-1)/p)) := by rw [hu]; ring
    dsimp [f]
    omega
  have htotal : (∑ _j ∈ Finset.Icc 1 (cutoff p), (1:ℕ)) = ∑ j ∈ Finset.Icc 1 (cutoff p), f j := by
    simpa [f, Nat.card_Icc] using hs.symm
  have heq := (Finset.sum_eq_sum_iff_of_le (f := fun _ => (1:ℕ)) (g := f)
    (fun j _ => positive j)).mp htotal i hi1
  change f i = 1 % p
  rw [Nat.mod_eq_of_lt (by omega)]
  exact heq.symm

private theorem cast_base {p q a : ℕ} (hd : q ∣ p) (h : a^(p-1) ≡ 1 [MOD p]) :
    (a : ZMod q)^(p-1) = 1 := by
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.of_dvd hd)

private theorem pow_one_of_pow_one {R : Type} [Monoid R] {a : R} {e : ℕ}
    (h : a^e = 1) (t : ℕ) : (a^t)^e = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]

private theorem small_table : ∀ q : Fin 256, q.val.Prime → 3 < q.val →
    ∃ a : Fin 18, ∃ t : Fin 128, Odd a.val ∧ (a.val-1)^3 ≤ 2*q.val^2 ∧
      a.val^t.val%q.val = q.val-1 := by decide +kernel

private theorem small_factor {q e : ℕ} (hq : q.Prime) (h3 : 3 < q) (hlt : q < 256)
    (he : Odd e)
    (hbase : ∀ a : ℕ, Odd a → (a-1)^3 ≤ 2*q^2 → (a : ZMod q)^e = 1) : False := by
  obtain ⟨a,t,ha,hsize,hm⟩ := small_table ⟨q,hlt⟩ hq h3
  change a.val^t.val%q=q-1 at hm
  have hpow := pow_one_of_pow_one (hbase a.val ha hsize) t.val
  have hv : (a.val : ZMod q)^t.val = -1 := by
    have hc := congrArg (fun w : ℕ => (w : ZMod q)) hm
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q),
        ZMod.natCast_self, Nat.cast_one, zero_sub] at hc
    exact hc
  rw [hv, he.neg_one_pow] at hpow
  exact neg_one_ne (by omega : 2 < q) hpow

private theorem large_factor {q e : ℕ} (hq : 256 ≤ q) (he : Odd e)
    (hbase : ∀ a : ℕ, Odd a → (a-1)^3 ≤ 2*q^2 → (a : ZMod q)^e = 1) : False := by
  let h := Nat.sqrt (2*q)
  let a := 2*((h-1)/2)+1
  have hs : h^2 ≤ 2*q := Nat.sqrt_le' _
  have hu : 2*q < (h+1)^2 := Nat.lt_succ_sqrt' _
  have hlow : 20 ≤ h := Nat.le_sqrt'.mpr (by omega)
  have ha : 19 ≤ a ∧ a ≤ h ∧ h ≤ a+1 := by dsimp [a]; omega
  have haodd : Odd a := ⟨(h-1)/2,rfl⟩
  have hasq : a^2 ≤ 2*q := (Nat.pow_le_pow_left ha.2.1 _).trans hs
  have hupp : 2*q < (a+2)^2 := hu.trans_le (Nat.pow_le_pow_left (by omega) _)
  have hb : ∃ b : ℕ, Odd b ∧ b ≤ 2*a ∧ a*b ≤ 2*q ∧ 2*q < a*b+2*a := by
    by_cases h1 : 2*q < a*(a+2)
    · exact ⟨a, haodd, by omega, by simpa [pow_two] using hasq, by nlinarith only [h1]⟩
    by_cases h2 : 2*q < a*(a+4)
    · exact ⟨a+2, haodd.add_even (by decide : Even (2:ℕ)), by omega, by omega, by nlinarith only [h2]⟩
    · exact ⟨a+4, haodd.add_even (by decide : Even (4:ℕ)), by omega, by omega, by nlinarith only [hupp,ha.1]⟩
  obtain ⟨b,hbo,hbs,hab,hgap⟩ := hb
  let c := 2*q-a*b
  have hrel : a*b+c=2*q := by dsimp [c]; omega
  have hco : Odd c := by
    obtain ⟨t,ht⟩ := haodd.mul hbo
    exact ⟨q-(t+1), by omega⟩
  have hcs : c ≤ 2*a := by omega
  have hbd : (2*a)^3 ≤ 2*q^2 := by
    have h1 := Nat.mul_le_mul_right (a^3) (by omega : 16 ≤ a)
    have h2 := Nat.pow_le_pow_left hasq 2
    nlinarith only [h1,h2]
  have bound {v : ℕ} (hv : v ≤ 2*a) : (v-1)^3 ≤ 2*q^2 :=
    (Nat.pow_le_pow_left (by omega : v-1 ≤ 2*a) _).trans hbd
  have va := hbase a haodd (bound (by omega))
  have vb := hbase b hbo (bound hbs)
  have vc := hbase c hco (bound hcs)
  have hc : (a : ZMod q)*b = -(c : ZMod q) := by
    have hz := congrArg (fun t : ℕ => (t : ZMod q)) hrel
    push_cast at hz
    simpa using (eq_neg_of_add_eq_zero_left (by simpa using hz : (a:ZMod q)*b+c=0))
  have vh := congrArg (fun x : ZMod q => x^e) hc
  change ((a:ZMod q)*b)^e = (-(c:ZMod q))^e at vh
  rw [mul_pow, va, vb, one_mul, he.neg_pow, vc] at vh
  exact neg_one_ne (by omega : 2 < q) vh.symm

theorem failure (p : ℕ) (hp8 : 8 ≤ p) (hp : Even p) :
    ∑ i ∈ Finset.Icc 1 (cutoff p), (2*i+1)^(p-1)%p ≠ cutoff p := by
  intro hs
  have hpass := @checked_base p hp hp8 hs
  have pass3 : 3^(p-1) ≡ 1 [MOD p] := hpass (by decide : Odd (3:ℕ)) (by norm_num; omega)
  obtain ⟨m,hm⟩ := hp
  have hodd : Odd (p-1) := ⟨m-1,by omega⟩
  by_cases hf : 4 ∣ p
  · have h := cast_base hf pass3
    change (3:ZMod 4)^(p-1)=1 at h
    rw [show (3:ZMod 4) = -1 by decide, hodd.neg_one_pow] at h
    exact neg_one_ne (by decide : 2 < 4) h
  have hd : m ∣ p := ⟨2, by omega⟩
  have hm3 : 3 < m := by omega
  by_cases hmp : m.Prime
  · let _ : Fact m.Prime := ⟨hmp⟩
    have hz : (3 : ZMod m) ≠ 0 := by
      intro h
      have dvd := (ZMod.natCast_eq_zero_iff _ _).mp (show ((3:ℕ):ZMod m)=0 from h)
      have := Nat.le_of_dvd (by decide : 0 < 3) dvd
      omega
    have hflt : (3:ZMod m)^(m-1)=1 := ZMod.pow_card_sub_one_eq_one hz
    have h := cast_base hd pass3
    change (3 : ZMod m)^(p-1)=1 at h
    rw [show p-1=(m-1)*2+1 by omega, pow_succ, pow_mul, hflt, one_pow, one_mul] at h
    have hh : (2:ZMod m)=0 := by linear_combination h
    have dvd := (ZMod.natCast_eq_zero_iff _ _).mp (show ((2:ℕ):ZMod m)=0 from hh)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hdq : q ∣ m := Nat.minFac_dvd m
  have hq2 : 2 < q := by
    have h := hq.two_le
    by_contra bad
    have hqq : q=2 := by omega
    rw [hqq] at hdq
    obtain ⟨t,ht⟩ := hdq
    exact hf ⟨t,by omega⟩
  have hsize : 2*q^2 ≤ p := by have := Nat.minFac_sq_le_self (by omega : 0 < m) hmp; dsimp [q]; omega
  by_cases heq : q = 3
  · have h := cast_base (hdq.trans hd) pass3
    rw [heq] at h
    change (3:ZMod 3)^(p-1)=1 at h
    rw [show (3:ZMod 3)=0 by decide, zero_pow (by omega : p-1≠0)] at h
    exact zero_ne_one h
  have hb (a : ℕ) (ha : Odd a) (hsz : (a-1)^3 ≤ 2*q^2) : (a : ZMod q)^(p-1)=1 :=
    cast_base (hdq.trans hd) (hpass ha (hsz.trans hsize))
  by_cases hl : q < 256
  · exact small_factor hq (by omega) hl hodd hb
  · exact large_factor (by omega) hodd hb

end AlexaEven


theorem OMA.solution : OMA.R_opg_alexas_conjecture_on_primality_R1.H1 := AlexaEven.failure
