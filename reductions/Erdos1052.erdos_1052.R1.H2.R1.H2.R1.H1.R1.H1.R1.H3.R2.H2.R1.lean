import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2

/-!
# Odd prime-power components supplying a fixed repeated prime

For each supplier p of r, lifting the exponent at the Fermat power gives its
contribution as v_r(p^(r-1)-1) + v_r(v_p(n)). When the second term is
positive, write the supplier exponent as m*r^a with r coprime to m. For
every j from 1 to a, a different prime q divides both n and the supplier
factor, and -p^m has order r^j modulo q. Thus q is 1 modulo 2*r^j.

Otherwise a finite residue test identifies all suppliers and their Fermat
valuations add up to the full multiplicity of r. A unique simple supplier
has p+1 divisible by twice the entire r-primary component of n.

The product identity and the exclusion of suppliers 2 and r are from the
merged ancestor reductions.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

-- The cofactor of x+1 in x^r+1 contains a prime different from r
-- at which -x has exact order r.
private theorem new_prime {r x : ℕ} (rp : r.Prime) (hr : 3 ≤ r) (hx : 3 ≤ x)
    (hd : r ∣ x+1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^r+1 ∧ 2*r ∣ q-1 ∧ orderOf (-(x : ZMod q)) = r := by
  let : Fact r.Prime := ⟨rp⟩
  have ro := rp.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := (show x+1 ∣ x^r+1 by simpa using ro.nat_add_dvd_pow_add_pow x 1)
  have rx := Nat.le_of_dvd (by omega) hd
  have htbig : r < t := by
    have hl := Nat.pow_le_pow_right (by omega : 0 < x) hr
    by_contra! hc
    have hlt := Nat.mul_le_mul_left (x+1) (le_trans hc rx)
    nlinarith [Nat.mul_le_mul_right (x^2) hx]
  have hv := padicValNat.pow_add_pow ro hd (show ¬ r ∣ x by
    intro h
    have : r ∣ 1 := (Nat.dvd_add_right h).mp hd
    exact rp.not_dvd_one this) ro
  simp only [one_pow, ht, padicValNat.mul (by omega : x+1 ≠ 0) (by omega : t ≠ 0),
    padicValNat.self rp.one_lt, Nat.add_left_cancel_iff] at hv
  have rt : r ∣ t := (dvd_iff_padicValNat_ne_zero (p := r) (by omega : t ≠ 0)).mpr (by omega)
  obtain ⟨s,hs⟩ := rt
  have sgt : 1 < s := by
    by_contra! h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h] at hs <;> omega
  obtain ⟨q, qp, qs⟩ := Nat.exists_prime_and_dvd sgt.ne'
  let : Fact q.Prime := ⟨qp⟩
  have qr : q ≠ r := by
    rintro rfl
    have h2 : q^2 ∣ t := by rw [hs,pow_two]; exact Nat.mul_dvd_mul_left q qs
    have := (padicValNat_dvd_iff_le (by omega : t ≠ 0)).mp h2
    omega
  have qt : q ∣ t := qs.trans (hs ▸ dvd_mul_left s r)
  have qt0 := (ZMod.natCast_eq_zero_iff t q).mpr qt
  have qbig : q ∣ x^r+1 := qt.trans (ht ▸ dvd_mul_left t (x+1))
  have hgeom : (t : ℤ) = ∑ i ∈ Finset.range r, (-(x : ℤ))^i := by
    have g := geom_sum_mul (-(x : ℤ)) r
    rw [ro.neg_pow] at g
    have eqn : (x : ℤ)^r+1 = (x+1)*t := by exact_mod_cast ht
    apply mul_right_cancel₀ (show (x : ℤ)+1 ≠ 0 by positivity)
    linarith only [g,eqn,mul_comm (t : ℤ) (x+1), mul_neg (∑ i ∈ Finset.range r, (-(x : ℤ))^i) ((x:ℤ)+1),
      show -(x:ℤ)-1 = -((x:ℤ)+1) by ring]
  have hne : -(x : ZMod q) ≠ 1 := by
    intro h
    have g := congrArg (Int.castRingHom (ZMod q)) hgeom
    simp [h] at g
    exact qr ((Nat.prime_dvd_prime_iff_eq qp rp).mp
      ((ZMod.natCast_eq_zero_iff r q).mp (g.symm.trans qt0)))
  have hpow := (ZMod.natCast_eq_zero_iff _ q).mpr qbig
  push_cast at hpow
  have hp1 : (-(x : ZMod q)) ^ r = 1 := by rw [ro.neg_pow]; linear_combination -hpow
  have ord : orderOf (-(x : ZMod q)) = r :=
    ((Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one hp1)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hx0 : -(x : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow rp.ne_zero] at hp1
  have rd : r ∣ q-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have q2 : q ≠ 2 := by
    rintro rfl
    exact rp.not_dvd_one rd
  exact ⟨q,qp,qbig, (Nat.coprime_primes Nat.prime_two rp |>.mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (by obtain ⟨k,hk⟩ := qp.odd_of_ne_two q2; exact ⟨k, by omega⟩) rd, ord⟩

-- LTE at the Fermat exponent replaces the variable exponent by its valuation.
private theorem weight {r p e : ℕ} (rp : r.Prime) (hr : 2 < r) (hp : 1 < p)
    (he : 0 < e) (hd : r ∣ p^e+1) :
    padicValNat r (p^e+1) = padicValNat r (p^(r-1)-1) + padicValNat r e := by
  let : Fact r.Prime := ⟨rp⟩
  have ro := rp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := ro
  have hrk : r-1 = 2*k := by omega
  have hk0 : k ≠ 0 := by omega
  have ybig : 1 < p^e := Nat.one_lt_pow he.ne' hp
  have hpb : 1 < p^(r-1) := Nat.one_lt_pow (by omega) hp
  have zp := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at zp
  have zne : (p : ZMod r) ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at zp
  have flt : r ∣ p^(r-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    rw [Nat.cast_sub hpb.le, Nat.cast_pow, Nat.cast_one, ZMod.pow_card_sub_one_eq_one zne, sub_self]
  have cop : ¬ r ∣ p := fun h => zne ((ZMod.natCast_eq_zero_iff _ r).mpr h)
  have ysq : (p^e)^2 - 1 = (p^e+1)*(p^e-1) := by simpa using Nat.pow_two_sub_pow_two (p^e) 1
  have yn : ¬ r ∣ p^e-1 := by
    intro hh
    have zz := (ZMod.natCast_eq_zero_iff _ r).mpr hh
    rw [Nat.cast_sub ybig.le, Nat.cast_pow, Nat.cast_one] at zz
    have ztwo : (2 : ZMod r) = 0 := by linear_combination zp - zz
    have dr : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using ztwo)
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) dr)
  have v₁ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega)) hpb flt
    (fun h => cop (rp.dvd_of_dvd_pow h)) he.ne'
  have v₂ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega))
    (show 1 < (p^e)^2 from Nat.one_lt_pow (by decide) ybig)
    (show r ∣ (p^e)^2-1 by rw [ysq]; exact dvd_mul_of_dvd_left hd _)
    (fun h => cop (rp.dvd_of_dvd_pow (rp.dvd_of_dvd_pow h))) hk0
  have hvk : ¬ r ∣ k := fun h => by have := Nat.le_of_dvd (by omega : 0 < k) h; omega
  rw [one_pow] at v₁ v₂
  rw [ysq, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd yn,
      padicValNat.eq_zero_of_not_dvd hvk, add_zero, add_zero] at v₂
  rw [← pow_mul] at v₁
  rw [← pow_mul, ← pow_mul] at v₂
  have exp : (r-1)*e = e*(2*k) := by rw [hrk, Nat.mul_comm]
  rw [exp] at v₁
  simpa only [Nat.mul_assoc] using v₂.symm.trans v₁

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem layers {n r p m a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (hr : 2 < r) (pm : p ∈ n.primeFactors) (hp : 3 ≤ p)
    (hm : 0 < m) (he : n.factorization p = m*r^a) (hd : r ∣ p^n.factorization p+1) :
    ∀ j < a, ∃ q ∈ n.primeFactors, 2*r^(j+1) ∣ q-1 ∧
      orderOf (-((p : ZMod q)^m)) = r^(j+1) ∧ q ∣ p^n.factorization p+1 := by
  let : Fact r.Prime := ⟨rp⟩
  intro j hj
  let x := (p^m)^(r^j)
  let b := a-(j+1)
  have ex : p^n.factorization p = (x^r)^(r^b) := by
    have ba : j+1+b = a := by dsimp [b]; omega
    rw [he, ← ba, pow_add r (j+1) b, pow_succ r j]
    simp only [x, ← pow_mul, Nat.mul_assoc]
  have ro := rp.odd_of_ne_two (by omega)
  have dx : r ∣ x+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    rw [ex] at z
    push_cast at z ⊢
    simpa only [ZMod.pow_card_pow, ZMod.pow_card] using z
  have hx : 3 ≤ x := by
    exact hp.trans ((Nat.le_self_pow hm.ne' p).trans (Nat.le_self_pow (pow_ne_zero _ rp.ne_zero) _))
  obtain ⟨q,qp,qd,hsmall,ord⟩ := new_prime rp hr hx dx
  let : Fact q.Prime := ⟨qp⟩
  have q2 : q ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by decide : 0 < 2-1) hsmall
    omega
  have qd' : q ∣ p^n.factorization p+1 := by
    rw [ex]
    apply qd.trans
    simpa using (ro.pow (n := b)).nat_add_dvd_pow_add_pow (x^r) 1
  have dn : q ∣ n := by
    apply ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    apply qd'.trans
    rw [← prod_eq_two_mul hn, Nat.add_comm (p^n.factorization p) 1]
    exact Finset.dvd_prod_of_mem _ pm
  have base : (-(p : ZMod q)^m)^(r^j) = -(x : ZMod q) := by
    rw [(ro.pow (n := j)).neg_pow]
    simp [x]
  have ord' : orderOf (-(p : ZMod q)^m) = r^(j+1) := by
    apply orderOf_eq_prime_pow
    · rw [base]
      intro hh
      rw [hh, orderOf_one] at ord
      omega
    · rw [pow_succ, pow_mul, base, ← ord, pow_orderOf_eq_one]
  have zne : -(p : ZMod q)^m ≠ 0 := by
    intro h
    have z := pow_orderOf_eq_one (-(p : ZMod q)^m)
    rw [ord', h, zero_pow (pow_ne_zero _ rp.ne_zero)] at z
    exact zero_ne_one z
  have dr : r^(j+1) ∣ q-1 := ord' ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one zne)
  have dt : 2 ∣ q-1 := by obtain ⟨k,hk⟩ := qp.odd_of_ne_two q2; exact ⟨k, by omega⟩
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,dn,hn.2.ne'⟩,
    ((Nat.coprime_primes Nat.prime_two rp |>.mpr (by omega)).pow_right _).mul_dvd_of_dvd_of_dvd dt dr,ord',qd'⟩


private theorem count_layers {n r p m a : ℕ} (rp : r.Prime)
    (h : ∀ j < a, ∃ q ∈ n.primeFactors, 2*r^(j+1) ∣ q-1 ∧
      orderOf (-((p : ZMod q)^m)) = r^(j+1) ∧ q ∣ p^n.factorization p+1) :
    a ≤ (n.primeFactors.filter fun q => 2*r ∣ q-1 ∧ q ∣ p^n.factorization p+1).card := by
  classical
  let f (j : ℕ) := if hj : j < a then (h j hj).choose else 0
  have spec (j : ℕ) (hj : j < a) : f j ∈ n.primeFactors ∧ 2*r^(j+1) ∣ f j-1 ∧
      orderOf (-((p : ZMod (f j))^m)) = r^(j+1) ∧ f j ∣ p^n.factorization p+1 := by
    rw [show f j = (h j hj).choose from dif_pos hj]
    exact (h j hj).choose_spec
  rw [← Finset.card_range a]
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    obtain ⟨hq,hd,_,hc⟩ := spec j (Finset.mem_range.mp hj)
    exact Finset.mem_filter.mpr ⟨hq,(Nat.mul_dvd_mul_left 2 (dvd_pow_self r (Nat.succ_ne_zero j))).trans hd,hc⟩
  · intro i hi j hj hij
    have h₁ := (spec i (Finset.mem_range.mp hi)).2.2.1
    rw [hij] at h₁
    have eqn := h₁.symm.trans (spec j (Finset.mem_range.mp hj)).2.2.1
    exact Nat.succ.inj ((Nat.pow_right_injective rp.two_le) eqn)

private theorem residue_test {p r e : ℕ} (rp : r.Prime) (pp : p.Prime) (ne : p ≠ r) :
    r ∣ p^(e % (r-1))+1 ↔ r ∣ p^e+1 := by
  let : Fact r.Prime := ⟨rp⟩
  have nz : (p : ZMod r) ≠ 0 := by
    intro hz
    exact ne ((Nat.prime_dvd_prime_iff_eq rp pp).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← pow_eq_pow_mod e (ZMod.pow_card_sub_one_eq_one nz)]

private theorem balance {r n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rp : r.Prime)
    (hr : 2 < r) (hno : ¬ r ∣ 2^padicValNat 2 n+1) :
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∀ p, p ∈ D ↔ p ∈ n.primeFactors ∧ r ∣ p^n.factorization p+1) ∧
    n.factorization r = ∑ p ∈ D, (padicValNat r (p^(r-1)-1) + padicValNat r (n.factorization p)) := by
  classical
  dsimp only
  let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
  have mem (p : ℕ) : p ∈ D ↔ p ∈ n.primeFactors ∧ r ∣ p^n.factorization p+1 := by
    constructor
    · intro h
      obtain ⟨hp,_,hne,hd⟩ := Finset.mem_filter.mp h
      exact ⟨hp,(residue_test rp (Nat.prime_of_mem_primeFactors hp) hne).mp hd⟩
    · rintro ⟨hp,hd⟩
      obtain ⟨h2,hr'⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.supplier_ne rp hp hno (by simpa [Nat.add_comm] using hd)
      exact Finset.mem_filter.mpr ⟨hp,h2,hr',(residue_test rp (Nat.prime_of_mem_primeFactors hp) hr').mpr hd⟩
  refine ⟨mem,?_⟩
  have ht := congrArg (fun u : ℕ => u.factorization r) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (show ∀ p ∈ n.primeFactors, 1+p^n.factorization p ≠ 0 by intros; positivity), Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (show ¬ r ∣ 2 by
      intro h; exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) h)), zero_add] at ht
  rw [← ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  split_ifs with h
  · have hd := ((mem p).mp (Finset.mem_filter.mpr ⟨hp,h⟩)).2
    rw [Nat.factorization_def _ rp, Nat.add_comm]
    exact weight rp hr pp.one_lt ep hd
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact h (Finset.mem_filter.mp ((mem p).mpr ⟨hp,by simpa [Nat.add_comm] using hd⟩)).2

def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    (∃ p ∈ S, p ≠ r ∧ r ∣ p^n.factorization p+1 ∧ ∃ a m : ℕ, 0 < a ∧ 0 < m ∧ ¬ r ∣ m ∧
      n.factorization p = m*r^a ∧
      (∀ j < a, ∃ q ∈ n.primeFactors, 2*r^(j+1) ∣ q-1 ∧
        orderOf (-((p : ZMod q)^m)) = r^(j+1) ∧ q ∣ p^n.factorization p+1) ∧
      a ≤ (n.primeFactors.filter fun q => 2*r ∣ q-1 ∧ q ∣ p^n.factorization p+1).card) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∃ p, D = {p} ∧ ¬ r ∣ n.factorization p ∧ n.factorization r = padicValNat r (p^(r-1)-1) ∧
      (p ∉ S → 2*r^(n.factorization r) ∣ p+1)) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (2 ≤ D.card ∧ D.card ≤ n.factorization r ∧ (∀ p ∈ D, ¬ r ∣ n.factorization p) ∧
      n.factorization r = ∑ p ∈ D, padicValNat r (p^(r-1)-1)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2 := by
  classical
  intro h₁ h₂ h₃ r hlt
  obtain ⟨A,hA⟩ := h₁ r hlt
  obtain ⟨B,hB⟩ := h₂ r hlt
  obtain ⟨C,hC⟩ := h₃ r hlt
  refine ⟨max A (max B C),?_⟩
  intro n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hcS hrS hnobase _
  have ⟨rp,r2,rsq⟩ := (hS r).mp hrS
  have hr : 2 < r := lt_of_lt_of_le (by decide : 2 < 128) (ha r hrS).1
  have er := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp rsq
  let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
  obtain ⟨mem,htotal⟩ := balance hn rp hr hnobase
  change n.factorization r = ∑ p ∈ D, _ at htotal
  change ∀ p, p ∈ D ↔ _ at mem
  by_cases hlift : ∃ p ∈ D, r ∣ n.factorization p
  · obtain ⟨p,pm,hd⟩ := hlift
    obtain ⟨pf,ds⟩ := (mem p).mp pm
    obtain ⟨_,p2,pr,_⟩ := Finset.mem_filter.mp pm
    have pp := Nat.prime_of_mem_primeFactors pf
    have hp := pp.two_le
    let e := n.factorization p
    have ep : 0 < e := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    let a := e.factorization r
    let m := e / r^a
    have a0 : 0 < a := rp.factorization_pos_of_dvd ep.ne' hd
    have m0 : 0 < m := Nat.ordCompl_pos r ep.ne'
    have rm : ¬ r ∣ m := Nat.not_dvd_ordCompl rp ep.ne'
    have em : e = m*r^a := by rw [Nat.mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self e r).symm
    have ly := layers hn rp hr pf (lt_of_le_of_ne hp p2.symm) m0 em ds
    have hsp : p ∈ S := by
      apply (hS p).mpr
      exact ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr
        (le_trans hr.le (Nat.le_of_dvd ep hd))⟩
    have hb := hA n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hcS hrS hnobase ⟨p,hsp,pr,ds,a,m,a0,m0,rm,em,ly,count_layers rp ly⟩
    exact hb.trans (le_max_left _ _)
  · have hfree (p : ℕ) (hp : p ∈ D) : ¬ r ∣ n.factorization p :=
      fun h => hlift ⟨p,hp,h⟩
    have total : n.factorization r = ∑ p ∈ D, padicValNat r (p^(r-1)-1) := by
      rw [htotal]
      exact Finset.sum_congr rfl fun p hp => by rw [padicValNat.eq_zero_of_not_dvd (hfree p hp), add_zero]
    have Dpos : 0 < D.card := by
      by_contra! h
      have he : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
      rw [he, Finset.sum_empty] at total
      exact (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) er)) total
    by_cases single : D.card = 1
    · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp single
      have pD : p ∈ D := hp ▸ Finset.mem_singleton_self _
      have pf := ((mem p).mp pD).1
      have pp := Nat.prime_of_mem_primeFactors pf
      have pe := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
      have eqw : n.factorization r = padicValNat r (p^(r-1)-1) := by simpa only [hp,Finset.sum_singleton] using total
      have lin (hps : p ∉ S) : 2*r^(n.factorization r) ∣ p+1 := by
        obtain ⟨_,p2,_,_⟩ := Finset.mem_filter.mp pD
        have nsq : ¬ p^2 ∣ n := fun h => hps ((hS p).mpr ⟨pp,p2,h⟩)
        rw [pp.pow_dvd_iff_le_factorization hn.2.ne'] at nsq
        have one : n.factorization p = 1 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge nsq)) pe
        have dd := ((mem p).mp pD).2
        have w := weight rp hr pp.one_lt pe dd
        rw [padicValNat.eq_zero_of_not_dvd (hfree p pD), add_zero, one, pow_one, ← eqw] at w
        let : Fact r.Prime := ⟨rp⟩
        have dd' : r^(n.factorization r) ∣ p+1 :=
          (padicValNat_dvd_iff_le (Nat.succ_ne_zero p)).mpr w.ge
        have dt : 2 ∣ p+1 := by
          obtain ⟨u,hu⟩ := pp.odd_of_ne_two p2
          exact ⟨u+1, by rw [hu]; ring⟩
        exact ((Nat.coprime_primes Nat.prime_two rp |>.mpr r2.symm).pow_right _).mul_dvd_of_dvd_of_dvd dt dd'
      have hb := hB n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hcS hrS hnobase ⟨p,hp,hfree p pD,eqw,lin⟩
      exact hb.trans ((le_max_left B C).trans (le_max_right _ _))
    · have hc : 2 ≤ D.card := lt_of_le_of_ne Dpos (Ne.symm single)
      have upper : D.card ≤ n.factorization r := by
        rw [total, Finset.card_eq_sum_ones]
        apply Finset.sum_le_sum
        intro p hp
        have ⟨pf,ds⟩ := (mem p).mp hp
        have pp := Nat.prime_of_mem_primeFactors pf
        have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
        have w := weight rp hr pp.one_lt ep ds
        rw [padicValNat.eq_zero_of_not_dvd (hfree p hp),add_zero] at w
        let : Fact r.Prime := ⟨rp⟩
        have := (dvd_iff_padicValNat_ne_zero (p := r) (Nat.succ_ne_zero _)).mp ds
        exact Nat.pos_of_ne_zero (w ▸ this)
      have hb := hC n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hcS hrS hnobase ⟨hc,upper,hfree,total⟩
      exact hb.trans ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1
