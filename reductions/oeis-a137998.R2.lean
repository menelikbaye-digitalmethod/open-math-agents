import OMAStatements.S_oeis_a137998

/-!
# A137998: a growing suffix sieve

On the scale 5^d ≤ n < 5^(d+1), a counterexample has a bad suffix of width
d+2. It ends in 6. Write it as 6+10*u: the remaining d+1 digits of u avoid
1,2,4,8 and divisibility by 2^(d+2) becomes 2^(d+1) ∣ 3+5*u. For each
such u the discrete logarithm to base 16 modulo 5^(d+2) gives at most one
exponent on this scale. It remains to find a good digit above the suffix.

The finite step uses only 38 decimal places. An exhaustive external scan
through 5^12-1 found the latest first hit at position 37 for n=30617335.
Credit: @IvanWest33.
-/
namespace OMA.R_oeis_a137998_R2

/-- A fixed-precision finite check. Positions are counted from the right. -/
def H1 : Prop := ∀ n < 244140625, n ≠ 4 →
  ∃ j < 38, (16^n % 10^38 / 10^j) % 10 ∈ ([1,2,4,8] : List ℕ)

/-- The remaining scales. Each allowed suffix gives at most one exponent n.
Only the part above that suffix needs a digit witness. -/
def H2 : Prop := ∀ d ≥ 12, ∀ u < 10^(d+1),
  2^(d+1) ∣ 3+5*u →
  (∀ i < d+1, u/10^i%10 ∈ ([0,3,5,6,7,9] : List ℕ)) →
  ∀ h : ∃ m : ℕ, 16^m ≡ 6+10*u [MOD 5^(d+2)],
    let n := Nat.find h
    5^d ≤ n → ∃ j : ℕ, (16^n / 10^(d+2) / 10^j) % 10 ∈ ([1,2,4,8] : List ℕ)

section

theorem exponent_unique (d : ℕ) {n m : ℕ} (hn : n < 5^(d+1)) (hm : m < 5^(d+1))
    (eq : 16^n ≡ 16^m [MOD 5^(d+2)]) : n=m := by
  have ord : orderOf (16 : ZMod (5^(d+2))) = 5^(d+1) := by
    convert ZMod.orderOf_one_add_mul_prime (p:=5) (by decide) (by decide) 3 (by decide) (d+1) using 2
    norm_num
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  push_cast at h
  exact pow_injOn_Iio_orderOf (x:=(16:ZMod (5^(d+2))))
    (by simpa [ord] using hn) (by simpa [ord] using hm) h

private theorem digit_mod {x i w : ℕ} (h : i < w) :
    x%10^w / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨b,rfl⟩ : ∃ b, w=i+(b+1) := ⟨w-i-1,by omega⟩
  rw [pow_add,Nat.mod_mul_right_div_self,pow_succ,
    Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10^b))]

private theorem units {n : ℕ} (h : 0<n) : 16^n % 10=6 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  clear h
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137998.main := by
  intro finite tail n h4
  suffices hit : ∃ j : ℕ, (16^n/10^j)%10 ∈ ([1,2,4,8] : List ℕ) by
    obtain ⟨j,hj⟩ := hit
    exact ⟨j,by simpa using hj⟩
  by_cases low : n < 244140625
  · obtain ⟨j,hj,hit⟩ := finite n low h4
    exact ⟨j,digit_mod hj ▸ hit⟩
  let d := Nat.log 5 n
  have nd : 5^d ≤ n := Nat.pow_log_le_self _ (by omega)
  have next : n < 5^(d+1) := Nat.lt_pow_succ_log_self (by decide) n
  have d12 : 12 ≤ d := Nat.le_log_of_pow_le (by decide) (by omega)
  let s := 16^n % 10^(d+2)
  let u := s/10
  have less : s < 10^(d+2) := Nat.mod_lt _ (by positivity)
  have us : u < 10^(d+1) := by
    dsimp [u]; rw [pow_succ] at less; omega
  have se : s=6+10*u := by
    have eq : s%10=6 := (Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega : d+2≠0))).trans
      (units (by omega))
    dsimp [u]; omega
  have grow (a : ℕ) : a+1 ≤ 5^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  have dv : 2^(d+2) ∣ 16^n := by
    rw [show 16=2^4 by decide,←pow_mul]
    exact pow_dvd_pow 2 (by have := grow d; omega)
  have su : 2^(d+1) ∣ 3+5*u := by
    have dvd := (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2∣10) (d+2))).2 dv
    change 2^(d+2) ∣ s at dvd
    rw [se,pow_succ' 2 (d+1),show 6+10*u=2*(3+5*u) by ring] at dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide)).1 dvd
  by_contra missing
  push Not at missing
  have digits (i : ℕ) (hi : i < d+1) : u/10^i%10 ∈ ([0,3,5,6,7,9] : List ℕ) := by
    have h := missing (i+1)
    have eq : u/10^i%10 = 16^n / 10^(i+1) %10 := by
      dsimp [u]
      rw [Nat.div_div_eq_div_mul,← pow_succ']
      exact digit_mod (by omega)
    rw [eq]
    have bound := Nat.mod_lt (16^n/10^(i+1)) (by decide : 0<10)
    simp at h ⊢
    omega
  have cong : 16^n ≡ 6+10*u [MOD 5^(d+2)] := by
    rw [← se]
    exact (Nat.mod_modEq _ _).symm.of_dvd (pow_dvd_pow_of_dvd (by decide : 5∣10) _)
  have reachable : ∃ m : ℕ, 16^m ≡ 6+10*u [MOD 5^(d+2)] := ⟨n,cong⟩
  have le := Nat.find_min' reachable cong
  have unique := exponent_unique d (le.trans_lt next) next ((Nat.find_spec reachable).trans cong.symm)
  have outside := tail d d12 u us su digits reachable
  dsimp only at outside
  rw [unique] at outside
  obtain ⟨j,hj⟩ := outside nd
  rw [Nat.div_div_eq_div_mul,←pow_add] at hj
  exact missing _ hj

end OMA.R_oeis_a137998_R2
