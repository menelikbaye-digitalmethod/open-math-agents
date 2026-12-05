import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @jonathanbertholet

/-! Reduce the second large-prime residual balance. Its smallest remaining
prime is 107, 127, or 191. Cancelling it exposes a simpler balance. For a
large exponent, a seed divisor occupies one positive three-adic path. -/

namespace OMA.ResidualSeed

open Finset

/- For a prime exponent p>3, the binary seed supplies exactly one factor
of three. This applies uniformly even when p itself is unbounded. -/
theorem seed_mod_nine {p : ℕ} (prime : p.Prime) (large : 3<p) :
    (2^p+1)%9 = 3 ∨ (2^p+1)%9 = 6 := by
  have odd : p%2=1 := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have noThree : p%3≠0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have cases : p%6=1 ∨ p%6=5 := by omega
  have base : 2^6 ≡ 1 [MOD 9] := by decide
  have split : 6*(p/6)+p%6=p := by omega
  have power : 2^p ≡ 2^(p%6) [MOD 9] := calc
    _ = (2^6)^(p/6)*2^(p%6) := by rw [←pow_mul,←pow_add,split]
    _ ≡ (1:ℕ)^(p/6)*2^(p%6) [MOD 9] := (base.pow (p/6)).mul (Nat.ModEq.refl _)
    _ = _ := by simp
  have inc := power.add (Nat.ModEq.refl 1)
  change (2^p+1)%9 = (2^(p%6)+1)%9 at inc
  rcases cases with h|h
  · exact Or.inl (by rw [inc,h]; decide)
  · exact Or.inr (by rw [inc,h]; decide)

theorem seed_three {p : ℕ} (prime : p.Prime) (large : 3<p) :
    (2^p+1).factorization 3=1 := by
  have nine := seed_mod_nine prime large
  have yes3 : 3∣2^p+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_mod_of_dvd (2^p+1) (by decide : 3∣9)]
    rcases nine with h|h <;> simp [h]
  have no9 : ¬3^2∣2^p+1 := by
    intro bad
    have h : (2^p+1)%9=0 := Nat.mod_eq_zero_of_dvd bad
    rcases nine with k|k <;> omega
  have low := Nat.prime_three.factorization_pos_of_dvd (by positivity : 2^p+1≠0) yes3
  have high := mt (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity : 2^p+1≠0)).mpr no9
  omega

private theorem valuation_pow_two (j : ℕ) : (2^j).factorization 3=0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h =>
    (show ¬3∣2 by decide) (Nat.prime_three.dvd_of_dvd_pow h))

/-- Cancel the binary exponent in the constant on the right, then record
the remaining three-adic valuation available to the shifted primes. -/
theorem normalized {p v b u w : ℕ} {R : Finset ℕ}
    (prime : p.Prime) (large : 3<p) (lower : v≤p)
    (pr : ∀ r∈R,r.Prime ∧ 3<r) (un : u≠0) (wn : w≠0)
    (u3 : ¬3∣u) (w3 : ¬3∣w)
    (balance : (2^p+1)*(∏r∈R,(r+1))=2^(p-v)*(3^(b+1)*u*w)*(∏r∈R,r)) :
    (2^p+1)*2^(v+1)*(∏r∈R,(r+1))=2^(p+1)*(3^(b+1)*u*w)*(∏r∈R,r) ∧
      (∑r∈R,(r+1).factorization 3)=b := by
  have balance' : (2^p+1)*2^(v+1)*(∏r∈R,(r+1)) = 2^(p+1)*(3^(b+1)*u*w)*(∏r∈R,r) := by
    calc
      _ = 2^(v+1)*((2^p+1)*(∏r∈R,(r+1))) := by ring
      _ = 2^(v+1)*2^(p-v)*(3^(b+1)*u*w)*(∏r∈R,r) := by rw [balance]; ring
      _ = _ := by rw [← pow_add,show v+1+(p-v)=p+1 by omega]
  refine ⟨balance',?_⟩
  have neq (r : ℕ) (hr : r∈R) : r≠0 := (pr r hr).1.ne_zero
  have neInc (r : ℕ) (_ : r∈R) : r+1≠0 := by omega
  have vanishes : (∑ r∈R,r.factorization 3)=0 := by
    apply Finset.sum_eq_zero
    intro r hr
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr r hr).1).mp dv
    have := (pr r hr).2
    omega
  have basePower : (3^(b+1)).factorization 3=b+1 := by
    simp [Nat.factorization_pow,Nat.prime_three.factorization,Finsupp.smul_apply]
  have uZero := Nat.factorization_eq_zero_of_not_dvd u3
  have wZero := Nat.factorization_eq_zero_of_not_dvd w3
  have Dnz : 3^(b+1)*u*w ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by positivity) un) wn
  have Dval : (3^(b+1)*u*w).factorization 3=b+1 := by
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by positivity : 3^(b+1)≠0) un) wn,
      Finsupp.add_apply, Nat.factorization_mul (by positivity : 3^(b+1)≠0) un,
      Finsupp.add_apply,basePower,uZero,wZero,add_zero,add_zero]
  have rhsVal : (2^(p-v)*(3^(b+1)*u*w)).factorization 3=b+1 := by
    rw [Nat.factorization_mul (by positivity : 2^(p-v)≠0) Dnz,
      Finsupp.add_apply, valuation_pow_two,Dval,zero_add]
  have v3 := congrArg (fun n : ℕ => n.factorization 3) balance
  change ((2^p+1)*(∏r∈R,(r+1))).factorization 3 =
    (2^(p-v)*(3^(b+1)*u*w)*(∏r∈R,r)).factorization 3 at v3
  rw [Nat.factorization_mul (by positivity : 2^p+1≠0) (prod_ne_zero_iff.mpr neInc),
    Nat.factorization_mul (Nat.mul_ne_zero (by positivity : 2^(p-v)≠0) Dnz)
      (prod_ne_zero_iff.mpr neq), Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply neInc,Nat.factorization_prod_apply neq,
    seed_three prime large,rhsVal,vanishes,add_zero] at v3
  omega

end OMA.ResidualSeed

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private theorem erase_balance {R : Finset ℕ} {p x y L D L' D' c : ℕ} (pm : p ∈ R)
    (pos : 0 < c) (left : L*(p+1) = c*L') (right : D*p=c*D')
    (bal : x*L*(∏ r ∈ R, (r+1)) = y*D*(∏ r ∈ R, r)) :
    x*L'*(∏ r ∈ R.erase p, (r+1)) = y*D'*(∏ r ∈ R.erase p, r) := by
  rw [← prod_erase_mul R (fun r => r+1) pm, ← prod_erase_mul R (fun r => r) pm] at bal
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = x*(c*L')*(∏ r ∈ R.erase p, (r+1)) := by ring
    _ = x*L*((∏ r ∈ R.erase p, (r+1))*(p+1)) := by rw [← left]; ring
    _ = y*D*((∏ r ∈ R.erase p, r)*p) := bal
    _ = y*(c*D')*(∏ r ∈ R.erase p, r) := by rw [← right]; ring
    _ = _ := by ring

/-- Classify the least prime of the second residual balance. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 20000<p → ∀ R : Finset ℕ,
    (∀ r∈R, r.Prime ∧ 107≤r ∧ r∉({7,17,23,31,47,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r∈R,(r+1))=2^(p-20)*1062153*(∏ r∈R,r) →
    ∃ q∈R, (∀ r∈R,q≤r) ∧ q∈({107,127,191} : Finset ℕ)

/-- The normalized 127 balance with a large prime consuming a factor of three. -/
def H2 : Prop := ∀ a : ℕ, 262≤a → ∀ R : Finset ℕ,
    (∀ r∈R, r.Prime ∧ 128≤r ∧ r∉({7,17,23,31,47,67,83,331,661} : Finset ℕ)) →
    (2^a+1)*2^28*(∏ r∈R,(r+1))=2^(a+1)*134893431*(∏ r∈R,r) →
    (∑ r∈R,(r+1).factorization 3 = 5) →
    (∃ q∈R, 2^100≤q ∧ 3∣q+1) → False

/-- The smaller normalized balances following 107 and 191. -/
def H3 : Prop := ∀ m a : ℕ, (m=107 ∨ m=191) → 262≤a → ∀ R : Finset ℕ,
    (∀ r∈R, r.Prime ∧ m<r ∧ r∉({7,17,23,31,47,67,83,331,661} : Finset ℕ)) →
    (2^a+1)*2^(if m=107 then 23 else 27)*(∏ r∈R,(r+1)) =
      2^(a+1)*(if m=107 then 4209273 else 67623741)*(∏ r∈R,r) →
    (∑ r∈R,(r+1).factorization 3 = if m=107 then 2 else 4) →
    (∃ q∈R, 2^100≤q ∧ 3∣q+1) → False

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  refine ⟨2^100,?_⟩
  intro p pp threshold pm R prime donors equation terminal charged modEight
  by_contra! large
  have root := OMA.ResidualSeed.normalized (b:=5) (u:=31) (w:=47) (v:=20)
    pp (by omega) (by omega) (fun r hr => ⟨(prime r hr).1,by have := (prime r hr).2.1; omega⟩)
    (by decide) (by decide) (by decide) (by decide) (by simpa using equation)
  obtain ⟨m,mm,least,opt⟩ := h1 p pp threshold R prime equation
  obtain ⟨q,qm,seed,order,modThree,modClass⟩ := charged
  have size := Nat.le_of_dvd (by have := (prime q qm).2.1; omega : 0<q-1) order
  have giant : 2^100≤q := by omega
  have qCost : 3∣q+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have upper : m≤191 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at opt
    omega
  have qnot : q≠m := by
    have : 191<2^100 := by decide
    omega
  have reserve : ∃ q∈R.erase m, 2^100≤q ∧ 3∣q+1 := ⟨q,Finset.mem_erase.mpr ⟨qnot,qm⟩,giant,qCost⟩
  have spec (r : ℕ) (hr : r∈R.erase m) : r.Prime ∧ m<r ∧ r∉({7,17,23,31,47,67,83,331,661} : Finset ℕ) := by
    have incl := Finset.mem_of_mem_erase hr
    exact ⟨(prime r incl).1,
      lt_of_le_of_ne (least r incl) (Finset.ne_of_mem_erase hr).symm,(prime r incl).2.2⟩
  have total := Finset.sum_erase_add R (fun r : ℕ => (r+1).factorization 3) mm
  rw [root.2] at total
  simp only [Finset.mem_insert,Finset.mem_singleton] at opt
  rcases opt with rfl | rfl | rfl
  · have reduced := erase_balance mm (c:=27) (L':=2^23) (D':=4209273)
      (by decide) (by decide) (by decide) root.1
    have three : (108 : ℕ).factorization 3 = 3 := by decide +kernel
    change (∑ r∈R.erase 107,(r+1).factorization 3) + (108 : ℕ).factorization 3 = 5 at total
    rw [three] at total
    exact h3 107 p (Or.inl rfl) (by omega) (R.erase 107) spec
      (by simpa using reduced) (by simp; omega) reserve
  · have reduced := erase_balance mm (c:=1) (L':=2^28) (D':=134893431)
      (by decide) (by decide) (by decide) root.1
    have three : (128 : ℕ).factorization 3 = 0 := by decide +kernel
    change (∑ r∈R.erase 127,(r+1).factorization 3) + (128 : ℕ).factorization 3 = 5 at total
    rw [three] at total
    exact h2 p (by omega) (R.erase 127)
      (fun r hr => ⟨(spec r hr).1,Nat.succ_le_of_lt (spec r hr).2.1,(spec r hr).2.2⟩)
      reduced (by omega) reserve
  · have reduced := erase_balance mm (c:=3) (L':=2^27) (D':=67623741)
      (by decide) (by decide) (by decide) root.1
    have three : (192 : ℕ).factorization 3 = 1 := by decide +kernel
    change (∑ r∈R.erase 191,(r+1).factorization 3) + (192 : ℕ).factorization 3 = 5 at total
    rw [three] at total
    exact h3 191 p (Or.inr rfl) (by omega) (R.erase 191) spec
      (by simpa using reduced) (by simp; omega) reserve

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
