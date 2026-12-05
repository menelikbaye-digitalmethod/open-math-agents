import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1

/-! The 41-adic balance of the odd components and the repeated primes it forces. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.R1.H4
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect prod_eq_two_mul exists_quot_mod exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos fact2_eq cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)

private theorem binary_val {a : ℕ} (ha : a%20=10) (hb : a%820≠410) :
    (2^a+1).factorization 41 = 1 := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  have d : 41 ∣ 2^a+1 := by
    rw [add_comm]
    exact (by decide : 41 ∣ 1+2^10).trans
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul ha)
  have nd : ¬41^2 ∣ 2^a+1 := fun h => hb
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.dvd1681_of_mod20 ha h)
  have nz : 2^a+1 ≠ 0 := by positivity
  have lo := (show Nat.Prime 41 by decide).factorization_pos_of_dvd nz d
  have hi := mt ((show Nat.Prime 41 by decide).pow_dvd_iff_le_factorization nz).mpr nd
  omega

private theorem odd_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n%20=10) (hb : padicValNat 2 n%820≠410)
    (he : n.factorization 41%2=0) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 41 ∧ Odd ((1+q^n.factorization q).factorization 41) := by
  let f := fun q => (1+q^n.factorization q).factorization 41
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have bal : n.factorization 41 = 1 + ∑ q ∈ n.primeFactors.erase 2, f q := by
    have eqn : n.factorization 41 = (2*n).factorization 41 := by
      rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.coe_add,Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(41:ℕ) ∣ 2),zero_add]
    rw [eqn,← prod_eq_two_mul hn,
      Nat.factorization_prod (g:=fun q => 1+q^n.factorization q) (S:=n.primeFactors)
        (fun q _ => by positivity),Finsupp.finsetSum_apply,
      ← Finset.add_sum_erase _ _ h2,fact2_eq,add_comm 1,binary_val ha hb]
  have odd : Odd (∑ q ∈ n.primeFactors.erase 2, f q) := Nat.odd_iff.mpr (by omega)
  obtain ⟨q,hq⟩ := Finset.card_pos.mp ((Finset.odd_sum_iff_odd_card_odd f).mp odd).pos
  obtain ⟨mem,ho⟩ := Finset.mem_filter.mp hq
  obtain ⟨h2q,hm⟩ := Finset.mem_erase.mp mem
  refine ⟨q,hm,h2q,?_,ho⟩
  rintro rfl
  have ep := fact_pos hm
  have dv := dvd_pow_self (41:ℕ) (show n.factorization 41 ≠ 0 by omega)
  have no : ¬41 ∣ 1+41^n.factorization 41 :=
    fun h => (by decide : ¬(41:ℕ) ∣ 1) ((Nat.dvd_add_iff_left dv).mpr h)
  exact ho.pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)

-- Evaluate at the fixed Fermat exponent 40 by lifting the same power two ways.
private theorem fixed_valuation {q e : ℕ} (hq : q.Prime) (hne : q≠41)
    (he : 0<e) (hd : 41 ∣ 1+q^e) :
    padicValNat 41 (1+q^e) = padicValNat 41 (q^40-1) + padicValNat 41 e := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  have nq : ¬41 ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp h).symm
  have nz : (q : ZMod 41) ≠ 0 := fun h => nq ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have low : 1 < q^e := Nat.one_lt_pow he.ne' hq.one_lt
  have sub : q^e-1+1 = q^e := Nat.sub_add_cancel (by omega)
  have nzpow (k : ℕ) : ¬41 ∣ q^k := fun h => nq ((show Nat.Prime 41 by decide).dvd_of_dvd_pow h)
  have ferm : 41 ∣ q^40-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq.one_lt.le),Nat.cast_pow,Nat.cast_one]
    exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one nz)
  have plus : 41 ∣ q^e+1 := by simpa [add_comm] using hd
  have minus : ¬41 ∣ q^e-1 := by omega
  have diff : (q^e)^2-1 = (q^e-1)*(q^e+1) := by
    generalize q^e = z at *
    cases z with
    | zero => omega
    | succ z => simp only [Nat.succ_sub_one]; ring_nf; omega
  have twice : 41 ∣ q^(2*e)-1 := by
    rw [Nat.mul_comm 2 e,pow_mul,diff]
    exact dvd_mul_of_dvd_right plus _
  have calc1 := padicValNat.pow_sub_pow (p:=41) (x:=q^40) (y:=1) (by decide)
    (Nat.one_lt_pow (by decide) hq.one_lt) ferm (nzpow 40) he.ne'
  have calc2 := padicValNat.pow_sub_pow (p:=41) (x:=q^(2*e)) (y:=1) (n:=20) (by decide)
    (Nat.one_lt_pow (by omega) hq.one_lt) twice (nzpow _) (by decide)
  simp only [one_pow,← pow_mul] at calc1 calc2
  rw [show 2*e*20=40*e by ring, padicValNat.eq_zero_of_not_dvd (by decide : ¬(41:ℕ) ∣ 20),
    add_zero,Nat.mul_comm 2 e,pow_mul q e 2,diff,padicValNat.mul (by omega) (by positivity),
    padicValNat.eq_zero_of_not_dvd minus,zero_add] at calc2
  simpa only [add_comm 1 (q^e)] using calc2.symm.trans calc1

-- The quotient at each 41-power stage is odd even when the base is odd.
-- It is 1 modulo 3 and contains exactly one factor of 41, so its cofactor
-- supplies a new prime that must occur to an even exponent in n.
set_option maxHeartbeats 1500000 in
private theorem stage {x : ℕ} (xo : Odd x) (x3 : x%3=1) (seed : 41 ∣ x+1) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r%3=2 ∧ r ∣ x^(41^(j+1))+1 ∧
      orderOf (-(x : ZMod r)) = 41^(j+1) ∧ 2*41^(j+1) ∣ r-1 := by
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  let y := x^(41^j)
  have oo : Odd (41:ℕ) := by decide
  have yd : 41 ∣ y+1 := seed.trans (by simpa only [one_pow] using
    (oo.pow (n:=j)).nat_add_dvd_pow_add_pow x 1)
  have yo : Odd y := xo.pow
  have y3 : y%3=1 := by dsimp [y]; rw [Nat.pow_mod,x3,one_pow]; decide
  obtain ⟨Q,eqQ,cong⟩ := exists_quot_mod (z:=y) oo
  have Q0 : Q ≠ 0 := by rintro rfl; simp at eqQ
  have qr : ∀ t, t ∣ y+1 → Q ≡ 41 [MOD t] :=
    fun _ h => Nat.ModEq.of_dvd h cong
  have Qodd : Q%2=1 := qr 2 (by have := Nat.odd_iff.mp yo; omega)
  have Q3 : Q%3=1 := by
    have h := congrArg (· % 3) eqQ
    change (1+y^41)%3 = ((y+1)*Q)%3 at h
    have lhs : (1+y^41)%3=2 := by rw [Nat.add_mod,Nat.pow_mod,y3,one_pow]; decide
    rw [lhs,Nat.mul_mod,show (y+1)%3=2 by omega] at h
    exact (show ∀ t : Fin 3, 2=(2*t.val)%3 → t.val=1 by decide) ⟨Q%3,Nat.mod_lt _ (by decide)⟩ h
  have lift := padicValNat.pow_add_pow (p:=41) (x:=y) (y:=1) (by decide) yd
    (show ¬41 ∣ y by omega) oo
  rw [one_pow,add_comm (y^41),eqQ,padicValNat.mul (by positivity) Q0,padicValNat_self] at lift
  have vQ : padicValNat 41 Q = 1 := by omega
  have h41Q : 41 ∣ Q := (dvd_iff_padicValNat_ne_zero Q0).mpr (by omega : padicValNat 41 Q ≠ 0)
  obtain ⟨b,hb⟩ := h41Q
  have b3 : b%3=2 := by
    rw [hb,Nat.mul_mod] at Q3
    exact (show ∀ t : Fin 3, (2*t.val)%3=1 → t.val=2 by decide) ⟨b%3,Nat.mod_lt _ (by decide)⟩ Q3
  obtain ⟨r,rp,rdb,r3⟩ := exists_prime_mod3 b b3
  letI : Fact r.Prime := ⟨rp⟩
  have rdQ : r ∣ Q := hb ▸ dvd_mul_of_dvd_right rdb 41
  have r2 : r≠2 := by rintro rfl; omega
  have r41 : r≠41 := by
    rintro rfl
    have sqd : 41^2 ∣ Q := by rw [hb,pow_two]; exact Nat.mul_dvd_mul_left 41 rdb
    have := (padicValNat_dvd_iff_le Q0).mp sqd
    omega
  have newp : r ∣ x^(41^(j+1))+1 := by
    rw [pow_succ 41,pow_mul,add_comm,eqQ]
    exact dvd_mul_of_dvd_right rdQ _
  have old : ¬ r ∣ y+1 := fun h => r41 ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp
    (((qr r h).dvd_iff (dvd_refl r)).mp rdQ))
  have sign (i : ℕ) : (-(x : ZMod r))^(41^i)=1 ↔ r ∣ x^(41^i)+1 := by
    rw [(oo.pow).neg_pow,← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  have stop : (-(x : ZMod r))^(41^j)≠1 := fun h => old ((sign j).mp h)
  have endp := (sign (j+1)).mpr newp
  have ord := orderOf_eq_prime_pow stop endp
  have nz : -(x : ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at endp
    exact zero_ne_one endp
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at dv
  have d2 : 2 ∣ r-1 := by have := rp.eq_two_or_odd; omega
  exact ⟨r,rp,r2,r3,newp,ord,(oo.pow.coprime_two_left).mul_dvd_of_dvd_of_dvd d2 dv⟩

private theorem tower {n q b k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (no3 : ¬3 ∣ n) (par : ∀ p ∈ n.primeFactors, p%3=2 → n.factorization p%2=0)
    (qm : q ∈ n.primeFactors) (q2 : q≠2)
    (eb : n.factorization q = b * 41^k) (hd : 41 ∣ 1+q^n.factorization q) :
    ∀ j < k, ∃ r ∈ S, r%3=2 ∧ orderOf (-((q^b : ℕ) : ZMod r))=41^(j+1) ∧
      2*41^(j+1) ∣ r-1 := by
  let x := q^b
  have oo : Odd (41:ℕ) := by decide
  have oddx : Odd x := (Nat.Prime.odd_of_ne_two (Nat.prime_of_mem_primeFactors qm) q2).pow
  have eqv : x^(41^k) = q^n.factorization q := by rw [eb,pow_mul]
  have sd : 41 ∣ x+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [← eqv] at z
    push_cast at z
    haveI : Fact (Nat.Prime 41) := ⟨by decide⟩
    rw [ZMod.pow_card_pow] at z
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination z
  have x3 : x%3=1 := by
    have nq : ¬3 ∣ q := fun h => no3 (h.trans (Nat.dvd_of_mem_primeFactors qm))
    have nx : ¬3 ∣ x := fun h => nq (Nat.prime_three.dvd_of_dvd_pow h)
    have nx1 : ¬3 ∣ x+1 := by
      intro h
      have d := h.trans ((oo.pow (n:=k)).nat_add_dvd_pow_add_pow x 1)
      rw [eqv,one_pow,add_comm] at d
      exact no3 (dvd_of_dvd_two_mul (cop2 Nat.prime_three (by decide)) (dvd_two_mul_of_src hn qm d))
    omega
  intro j hj
  obtain ⟨r,rp,r2,r3,rd,ro,rwide⟩ := stage oddx x3 sd j
  obtain ⟨s,hs⟩ : ∃ s, k=(j+1)+s := ⟨k-(j+1),by omega⟩
  have link : x^(41^(j+1))+1 ∣ x^(41^k)+1 := by
    rw [hs,pow_add 41 (j+1) s,pow_mul x]
    simpa only [one_pow] using (oo.pow (n:=s)).nat_add_dvd_pow_add_pow (x^(41^(j+1))) 1
  rw [eqv,add_comm (q^n.factorization q)] at link
  have rn := dvd_of_dvd_two_mul (cop2 rp r2) (dvd_two_mul_of_src hn qm (rd.trans link))
  have rm := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
  have evenr := par r rm r3
  have posr := fact_pos rm
  exact ⟨r,(hS r).2 ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩,
    r3,ro,rwide⟩

private theorem count_stages {x k : ℕ} {S : Finset ℕ} (h5 : 5 ∈ S) (h41 : 41 ∈ S)
    (layers : ∀ j < k, ∃ r ∈ S, r%3=2 ∧ orderOf (-(x : ZMod r))=41^(j+1) ∧
      2*41^(j+1) ∣ r-1) : k+2 ≤ S.card := by
  classical
  let T := (S.erase 5).erase 41
  have chooseR (j : Fin k) : ∃ r ∈ T, orderOf (-(x : ZMod r)) = 41^(j.val+1) := by
    obtain ⟨r,rm,_,ro,rd⟩ := layers j j.isLt
    have d41 : 41 ∣ r-1 := (dvd_pow_self 41 (Nat.succ_ne_zero _)).trans
      ((dvd_mul_left _ _).trans rd)
    have r5 : r≠5 := by rintro rfl; norm_num at d41
    have r41 : r≠41 := by rintro rfl; norm_num at d41
    exact ⟨r,Finset.mem_erase.mpr ⟨r41,Finset.mem_erase.mpr ⟨r5,rm⟩⟩,ro⟩
  choose f fm fo using chooseR
  let F : Fin k → T := fun j => ⟨f j,fm j⟩
  have inj : Function.Injective F := by
    intro i j eqv
    have eqr : f i=f j := congrArg Subtype.val eqv
    have h := fo i
    rw [eqr,fo j] at h
    have := Nat.pow_right_injective (by decide : 2 ≤ 41) h
    apply Fin.ext
    omega
  have card := Fintype.card_le_of_injective F inj
  have mem : 41 ∈ S.erase 5 := Finset.mem_erase.mpr ⟨by decide,h41⟩
  have hT : k ≤ T.card := by simpa using card
  have e1 := Finset.card_erase_add_one h5
  have e2 := Finset.card_erase_add_one mem
  dsimp [T] at hT
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ 41 ∣ 1+q^n.factorization q ∧
      ((n.factorization q % 2 = 1 ∧ 41 ∣ 1+q^5) ∨
        (n.factorization q % 4 = 2 ∧ 41 ∣ 1+q^10) ∨
        (n.factorization q % 8 = 4 ∧ 41 ∣ 1+q^20))) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 41 → 41 ∣ 1+q^n.factorization q →
    ¬41 ∣ n.factorization q → Odd (padicValNat 41 (q^40-1)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ 41 ∣ 1+q^n.factorization q ∧
      ((n.factorization q % 2 = 1 ∧ 41 ∣ 1+q^5) ∨
        (n.factorization q % 4 = 2 ∧ 41 ∣ 1+q^10) ∨
        (n.factorization q % 8 = 4 ∧ 41 ∣ 1+q^20))) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 41 → 41 ∣ 1+q^n.factorization q →
    ∀ k b : ℕ, 0 < k → ¬41 ∣ b → n.factorization q = b*41^k →
    Odd (padicValNat 41 (q^40-1)+k) → k+2 ≤ S.card →
    (∀ j < k, ∃ r ∈ S, r%3=2 ∧ orderOf (-((q^b : ℕ) : ZMod r))=41^(j+1) ∧
      2*41^(j+1) ∣ r-1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 witness
  haveI : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hm := (hS 41).mp h41
  have d41 : 41 ∣ n := (dvd_pow_self 41 (by decide : 2 ≠ 0)).trans hm.2.2
  have mem := Nat.mem_primeFactors.mpr ⟨hm.1,d41,hn.2.ne'⟩
  obtain ⟨q,qm,q2,q41,odd⟩ := odd_source hn h20 h820 (par 41 mem (by decide))
  have ep := fact_pos qm
  have hd : 41 ∣ 1+q^n.factorization q := by
    by_contra h
    exact odd.pos.ne' (Nat.factorization_eq_zero_of_not_dvd h)
  rw [Nat.factorization_def _ hm.1,fixed_valuation (Nat.prime_of_mem_primeFactors qm) q41 ep hd] at odd
  by_cases h : 41 ∣ n.factorization q
  · let k := (n.factorization q).factorization 41
    let b := ordCompl[41] (n.factorization q)
    have eqe : n.factorization q = b*41^k := by
      rw [Nat.mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    have kpos : 0 < k := hm.1.factorization_pos_of_dvd (by omega) h
    have layers := tower hn hS no3 par qm q2 eqe hd
    have count := count_stages h5 h41 layers
    have parity : Odd (padicValNat 41 (q^40-1)+k) := by
      simpa only [k,Nat.factorization_def _ hm.1] using odd
    exact (hB n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 witness
      q qm q2 q41 hd k b kpos (Nat.not_dvd_ordCompl hm.1 (by omega)) eqe parity count layers).trans
      (le_max_right A B)
  · rw [padicValNat.eq_zero_of_not_dvd h,add_zero] at odd
    exact (hA n hn S hS hc hbad no3 ha hs par seed co supp h20 h5 h41 h820 witness
      q qm q2 q41 hd h odd).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
