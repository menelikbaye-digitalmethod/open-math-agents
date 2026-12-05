import OMAStatements.S_oeis_a302987

/-! Index the admissible half moduli by the order D of −9. Each fiber
consists of divisors of one explicit integer. Pure prime-power orders can
be completely classified. In the mixed-order fibers, a prime q congruent
to 1 modulo D may be removed, preserving the divisor and residue tests.
The remaining two problems bound the indices of seeds and of extensions.
The elementary initial half-modulus argument is adapted from @Draconna's R2. -/
namespace OMA.R_oeis_a302987_R3
open OMA.S_oeis_a302987

private theorem periodic_powers {M : Type*} [Monoid M] {x : M} {d a b : ℕ}
    (period : x ^ d = 1) (matchExp : a ≡ b [MOD d]) : x ^ a = x ^ b := by
  have reduce (k : ℕ) : x ^ k = x ^ (k % d) := by
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [reduce a, reduce b]
  exact congrArg (fun k => x ^ k) matchExp

private def half (p : ℕ) : ℕ := (p + 3) / 2

private theorem half_properties {p : ℕ} (large : 7 < p) (hp : p.Prime)
    (hit : p + 3 ∣ 3 ^ p + 3) :
    p + 3 = 2 * half p ∧ (half p) % 2 = 1 ∧ ¬ 3 ∣ half p ∧ half p ∣ 3 ^ (p-1) + 1 := by
  have pOdd := hp.eq_two_or_odd.resolve_left (by omega)
  have modTwo : p ≡ 1 [MOD 2] := pOdd
  have modFour := periodic_powers (x := (3 : ZMod 4)) (d := 2) (by decide) modTwo
  have forbidsFour : ¬ 4 ∣ p + 3 := by
    intro h
    have zero := (ZMod.natCast_eq_zero_iff (3 ^ p + 3) 4).mpr (h.trans hit)
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at zero
    rw [modFour] at zero
    exact (by decide : ((3 : ZMod 4) ^ 1 + 3) ≠ 0) zero
  let n := half p
  have split : p+3 = 2*n := by dsimp [n, half]; omega
  have nOdd : n % 2 = 1 := by
    by_contra! h
    exact forbidsFour (by omega)
  have noThree : ¬ 3 ∣ n := by
    intro h
    have div : 3 ∣ p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp div
    omega
  have divN : n ∣ p+3 := by rw [split]; exact dvd_mul_left _ _
  have grows : 3^p+3 = (3^(p-1)+1)*3 := by
    calc
      3^p+3 = 3^((p-1)+1)+3 := congrArg (fun e : ℕ => 3^e+3) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr noThree
  exact ⟨split, nOdd, noThree, cop.symm.dvd_of_dvd_mul_right (grows ▸ divN.trans hit)⟩

private noncomputable def period (m : ℕ) := orderOf (-9 : ZMod m)

private def GoodHalf (m : ℕ) : Prop := 5 ≤ m ∧ Odd m ∧ m ∣ 9^(m-2)+1

private theorem good_of_hit {p : ℕ} (hit : p ∈ S) (large : 3<p) : GoodHalf (half p) := by
  by_cases h : 7<p
  · obtain ⟨split,odd,_,div⟩ := half_properties h hit.1 hit.2
    refine ⟨by omega,Nat.odd_iff.mpr odd,?_⟩
    have e : p-1=2*(half p-2) := by omega
    simpa only [e,pow_mul,show 3^2=9 by decide] using div
  · have h7 : p = 7 := by
      obtain ⟨prime,pass⟩ := hit
      interval_cases p
      · exact ((by decide : ¬Nat.Prime 4) prime).elim
      · exact ((by decide : ¬8 ∣ 3^5+3) pass).elim
      · exact ((by decide : ¬Nat.Prime 6) prime).elim
      · rfl
    subst p
    norm_num [GoodHalf,half]

private theorem period_dvd {m : ℕ} (good : GoodHalf m) : period m ∣ m-2 := by
  obtain ⟨hm,odd,hit⟩ := good
  have od : Odd (m-2) := by rw [Nat.odd_iff] at odd ⊢; omega
  apply orderOf_dvd_of_pow_eq_one
  rw [od.neg_pow]
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at z
  linear_combination -z

private theorem good_fiber {m : ℕ} (good : GoodHalf m) :
    Odd (period m) ∧ m ∣ 9^(period m)+1 := by
  have om := good.2.1
  have large := good.1
  have od : Odd (m-2) := by rw [Nat.odd_iff] at om ⊢; omega
  obtain ⟨t,ht⟩ := period_dvd good
  rw [ht] at od
  have odd := (Nat.odd_mul.mp od).1
  refine ⟨odd,?_⟩
  have eq := pow_orderOf_eq_one (-9 : ZMod m)
  change (-9 : ZMod m)^(period m)=1 at eq
  rw [odd.neg_pow] at eq
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -eq


/-- Classify all the pure-order divisors, even before testing primality. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → Odd m → m ∣ 9^(m-2)+1 →
    (orderOf (-9 : ZMod m) = 1 ∨ IsPrimePow (orderOf (-9 : ZMod m))) →
    m = 5 ∨ m = 365

/-- Bound the mixed indices realized without a factor congruent to one. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ D m : ℕ, 1 < D → Odd D → ¬IsPrimePow D →
    5 ≤ m → Odd m → m ∣ 9^D+1 → m ≡ 2 [MOD D] →
    orderOf (-9 : ZMod m) = D → (2*m-3).Prime →
    (∀ q : ℕ, q.Prime → q ∣ m → ¬q ≡ 1 [MOD D]) → D ≤ B

/-- Bound the mixed indices realized by growing a smaller admissible divisor t
with a prime q. The linear expression 2*t*q-3 must be prime. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ D t q : ℕ, 1 < D → Odd D → ¬IsPrimePow D →
    5 ≤ t → Odd t → t ∣ 9^D+1 → t ≡ 2 [MOD D] →
    q.Prime → q ≡ 1 [MOD D] → t*q ∣ 9^D+1 →
    orderOf (-9 : ZMod (t*q)) = D → (2*t*q-3).Prime → D ≤ B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a302987.main := by
  intro h1 h2 h3
  obtain ⟨B,seeds⟩ := h2
  obtain ⟨C,extensions⟩ := h3
  apply (Set.finite_Iic (max 727 (2*(9^(max B C)+1)))).subset
  intro p hit
  change p ≤ _
  by_cases small : p ≤ 7
  · omega
  have large : 7 < p := by omega
  obtain ⟨split,_,_,_⟩ := half_properties large hit.1 hit.2
  let m := half p
  let D := period m
  have gm : GoodHalf m := good_of_hit hit (by omega)
  have big := gm.1
  have odd := gm.2.1
  have pp : (2*m-3).Prime := by
    have eq : 2*m-3=p := by dsimp [m]; omega
    exact eq ▸ hit.1
  by_cases simple : D=1 ∨ IsPrimePow D
  · rcases h1 m big odd gm.2.2 simple with h | h <;> dsimp [m] at h <;> omega
  have np : ¬IsPrimePow D := fun h => simple (Or.inr h)
  obtain ⟨od,md⟩ := good_fiber gm
  have odD : Odd D := od
  have mdD : m ∣ 9^D+1 := md
  have Dgt : 1 < D := by
    have ne : D ≠ 1 := fun eq => simple (Or.inl eq)
    rw [Nat.odd_iff] at odD
    omega
  have r : m ≡ 2 [MOD D] := ((Nat.modEq_iff_dvd' (by omega : 2 ≤ m)).mpr (period_dvd gm)).symm
  have bound : D ≤ max B C := by
    by_cases has : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≡ 1 [MOD D]
    · obtain ⟨q,qp,⟨t,mt⟩,qr⟩ := has
      have tm : t*q=m := by simpa only [Nat.mul_comm t q] using mt.symm
      have rt : t ≡ 2 [MOD D] := by
        have eq : t*q ≡ t [MOD D] := by simpa using qr.mul_left t
        rw [tm] at eq
        exact eq.symm.trans r
      have ot := (Nat.odd_mul.mp (tm ▸ odd)).1
      have tb : 5 ≤ t := by
        by_contra! lt
        have choices : t = 1 ∨ t = 3 := by rw [Nat.odd_iff] at ot; omega
        rcases choices with eq | eq
        · rw [eq] at rt
          have h := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp rt
          have := Nat.dvd_one.mp h
          omega
        · rw [eq] at rt
          have h := (Nat.modEq_iff_dvd' (by decide : 2 ≤ 3)).mp rt.symm
          have := Nat.dvd_one.mp h
          omega
      apply (extensions D t q Dgt odD np tb ot ((tm ▸ dvd_mul_right t q).trans mdD) rt qp qr
        (tm ▸ mdD) (by rw [tm]; rfl) (by simpa only [mul_assoc,tm] using pp)).trans
      exact le_max_right _ _
    · apply (seeds D m Dgt odD np big odd mdD r rfl pp (fun q qp qd qr => has ⟨q,qp,qd,qr⟩)).trans
      exact le_max_left _ _
  have msmall := Nat.le_of_dvd (by positivity : 0 < 9^D+1) mdD
  have weak : 9^D ≤ 9^(max B C) := Nat.pow_le_pow_right (by decide) bound
  dsimp [m] at msmall
  omega

end OMA.R_oeis_a302987_R3
