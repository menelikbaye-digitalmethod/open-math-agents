import OMAReductions.R_oeis_a321576_R1

/-!
# The first Mersenne layer for a prime-square modulus

In the prime-power branch of Thomas Ordowski's conjecture (OEIS A321576),
the reduction of @Value-DD keeps the two parameters `p,k`. We prove that its
whole branch is equivalent to the existence, for every prime `p`, of a prime
factor of `2^p-1` that is not one modulo `p^2`. Every new prime factor at the
next layer has multiplicative order `p^2` and is therefore one modulo `p^2`.
This makes the exponent `k=2` decisive. Primes outside the base-two Wieferich
condition admit such a factor already, and explicit factors handle 1093 and
3511. For each other Wieferich prime it remains to establish compositeness
of the Mersenne number, and to find a nonneutral prime in the composite case.
-/
namespace OMA.R_oeis_a321576_R1_H1_R1

/-- A remaining Wieferich exponent cannot itself be a Mersenne-prime exponent. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 1093 → p ≠ 3511 →
  p^2 ∣ 2^(p-1)-1 → ¬ (2^p-1).Prime

/-- In the composite first layer, one of its proper prime factors has a
nontrivial residue modulo the square of the exponent. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 1093 → p ≠ 3511 →
  p^2 ∣ 2^(p-1)-1 → ¬ (2^p-1).Prime →
  ∃ r : ℕ, r.Prime ∧ r ∣ 2^p-1 ∧ r^2 ≤ 2^p-1 ∧ ¬ (r ≡ 1 [MOD p^2])

section Proof

private theorem positive_mersenne {e : ℕ} (he : 0 < e) : 0 < 2^e-1 := by
  have h : 1 < (2 : ℕ)^e := one_lt_pow₀ (by decide) (by omega)
  omega

/-- Congruence to one is multiplicative, including for any divisor of a
number all of whose prime factors are one modulo the given modulus. -/
private theorem product_neutral {m n : ℕ} (hn : n ≠ 0)
    (h : ∀ r, r.Prime → r ∣ n → r ≡ 1 [MOD m]) : n ≡ 1 [MOD m] := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => rfl
  | prime_mul r a hr ih =>
    have h₁ := h r hr (dvd_mul_right r a)
    have h₂ := ih (by rintro rfl; simp at hn)
      (fun t ht ht' => h t ht (ht'.trans (dvd_mul_left a r)))
    simpa using h₁.mul h₂

private theorem pow_sub_one_dvd_iff {r m : ℕ} :
    r ∣ 2^m-1 ↔ (2 : ZMod r)^m=1 := by
  have he : 2^m-1+1 = 2^m := Nat.sub_add_cancel Nat.one_le_two_pow
  have hmz : ((2^m-1 : ℕ) : ZMod r)+1 = (2 : ZMod r)^m := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ZMod r)) he
  rw [← ZMod.natCast_eq_zero_iff]
  constructor <;> intro h
  · rw [← hmz,h,zero_add]
  · rw [h] at hmz
    exact add_right_cancel (show ((2^m-1 : ℕ) : ZMod r)+1=0+1 by simpa using hmz)

/-- A prime dividing the second layer either divides the first, or is one
modulo `p^2`. This assertion is independent of the Wieferich condition. -/
private theorem square_layer {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hdiv : r ∣ 2^(p^2)-1) : r ∣ 2^p-1 ∨ r ≡ 1 [MOD p^2] := by
  let _ : Fact r.Prime := ⟨hr⟩
  have powpos : 0 < p^2 := pow_pos hp.pos _
  have hall := pow_sub_one_dvd_iff.mp hdiv
  have hnz : (2 : ZMod r) ≠ 0 := by
    intro hz
    rw [hz,zero_pow powpos.ne'] at hall
    exact zero_ne_one hall
  obtain ⟨i,hi,ho⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hall)
  by_cases small : i ≤ 1
  · left
    apply pow_sub_one_dvd_iff.mpr
    apply (orderOf_dvd_iff_pow_eq_one).mp
    rw [ho]
    simpa only [pow_one] using Nat.pow_dvd_pow p small
  · right
    have htwo : i=2 := by omega
    have horder := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
    rw [ho,htwo] at horder
    exact ((Nat.modEq_iff_dvd' hr.one_lt.le).mpr horder).symm

/-- If the first Mersenne layer is neutral then `p` satisfies the ordinary
Wieferich condition. -/
private theorem wieferich_of_neutral {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (neutral : ∀ r, r.Prime → r ∣ 2^p-1 → r ≡ 1 [MOD p^2]) : p^2 ∣ 2^(p-1)-1 := by
  have hn := product_neutral (positive_mersenne hp.pos).ne' neutral
  have hd := R_oeis_a321576_R1.dvd_of_modEq_one hp.one_lt.le hn
  have decomp : 2^p-2 = 2*(2^(p-1)-1) := by
    have hs : 2^p = 2*2^(p-1) := by
      rw [← pow_succ']; congr 1; have := hp.pos; omega
    have : 1 ≤ 2^(p-1) := Nat.one_le_two_pow
    omega
  rw [decomp] at hd
  have hc := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
  exact hc.dvd_of_dvd_mul_left hd

private theorem neutral_of_wieferich {p : ℕ} (hp : p.Prime)
    (hw : p^2 ∣ 2^(p-1)-1) : 2^p-1 ≡ 1 [MOD p^2] := by
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' (positive_mersenne hp.pos)).mpr
  have hs : 2^p = 2*2^(p-1) := by
    rw [← pow_succ']; congr 1; have := hp.pos; omega
  have : 1 ≤ 2^(p-1) := Nat.one_le_two_pow
  rw [show 2^p-1-1=2*(2^(p-1)-1) by omega]
  exact dvd_mul_of_dvd_right hw 2

/-- If the whole product is neutral and a prime above its square root is
nonneutral, the complementary factor contains a smaller nonneutral prime. -/
private theorem small_factor {n m : ℕ} (hn : 0 < n) (whole : n ≡ 1 [MOD m])
    (exists_bad : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ¬ (r ≡ 1 [MOD m])) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r^2 ≤ n ∧ ¬ (r ≡ 1 [MOD m]) := by
  obtain ⟨r,hr,hd,hbad⟩ := exists_bad
  by_cases small : r^2 ≤ n
  · exact ⟨r,hr,hd,small,hbad⟩
  obtain ⟨a,ha⟩ := hd
  have ha0 : 0 < a := by
    by_contra! hz
    have az : a = 0 := by omega
    rw [ha,az,mul_zero] at hn
    exact (Nat.lt_irrefl 0) hn
  have alt : a < r := by
    by_contra! h
    exact small (by rw [ha,pow_two]; exact Nat.mul_le_mul_left _ h)
  have comp : ∃ t : ℕ, t.Prime ∧ t ∣ a ∧ ¬ (t ≡ 1 [MOD m]) := by
    by_contra! all
    have ha1 := product_neutral ha0.ne' all
    have hprod : n ≡ r [MOD m] := by simpa [ha] using ha1.mul_left r
    exact hbad (hprod.symm.trans whole)
  obtain ⟨t,ht,htd,hnt⟩ := comp
  have ht' := Nat.le_of_dvd ha0 htd
  refine ⟨t,ht,htd.trans (ha ▸ dvd_mul_left a r),?_,hnt⟩
  rw [ha,pow_two]
  exact Nat.mul_le_mul (ht'.trans alt.le) ht'

/-- The original unrestricted branch is equivalent to one prime divisor at
the first Mersenne layer for each prime exponent. -/
theorem prime_layer_iff : R_oeis_a321576_R1.H1 ↔
    ∀ p : ℕ, p.Prime → ∃ r : ℕ, r.Prime ∧ r ∣ 2^p-1 ∧ ¬ (r ≡ 1 [MOD p^2]) := by
  constructor
  · intro prior p hp
    by_cases hp2 : p=2
    · subst p
      exact ⟨3,by decide,by decide,by decide⟩
    by_contra! neutral
    have hw := wieferich_of_neutral hp hp2 neutral
    obtain ⟨d,hd,hbad⟩ := prior p 2 hp le_rfl hw neutral
    have hdpos := Nat.pos_of_dvd_of_pos hd (positive_mersenne (pow_pos hp.pos 2))
    apply hbad (product_neutral hdpos.ne' ?_)
    intro r hr hrd
    exact (square_layer hp hr (hrd.trans hd)).elim (neutral r hr) id
  · intro first p k hp hk _ all
    obtain ⟨r,hr,hd,hbad⟩ := first p hp
    exact (hbad ((all r hr hd).of_dvd (Nat.pow_dvd_pow p hk))).elim

/-- The small primitive prime factors `43721=40·1093+1` and `35111=10·3511+1`
exclude those two Wieferich exponents for every exponent `k≥2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a321576_R1.H1 := by
  intro composite factor
  apply prime_layer_iff.mpr
  intro p hp
  by_cases h₁ : p=1093
  · subst p
    exact ⟨43721,by norm_num,by decide +kernel,by decide⟩
  by_cases h₂ : p=3511
  · subst p
    exact ⟨35111,by norm_num,by decide +kernel,by decide⟩
  by_cases hp2 : p=2
  · subst p
    exact ⟨3,by decide,by decide,by decide⟩
  by_contra! neutral
  have hw := wieferich_of_neutral hp hp2 neutral
  obtain ⟨r,hr,hd,_,hbad⟩ := factor p hp h₁ h₂ hw (composite p hp h₁ h₂ hw)
  exact hbad (neutral r hr hd)

/-- Neither child asks for an implication stronger than the original branch. -/
theorem parent_iff_remaining : R_oeis_a321576_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro prior
    have first := prime_layer_iff.mp prior
    refine ⟨?_,fun p hp _ _ hw _ => small_factor (positive_mersenne hp.pos)
      (neutral_of_wieferich hp hw) (first p hp)⟩
    intro p hp _ _ hw primality
    obtain ⟨r,hr,hd,hbad⟩ := first p hp
    have he := (Nat.prime_dvd_prime_iff_eq hr primality).mp hd
    exact hbad (he ▸ neutral_of_wieferich hp hw)
  · exact fun ⟨h₁,h₂⟩ => main h₁ h₂

end Proof

end OMA.R_oeis_a321576_R1_H1_R1
