import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R1
import Mathlib

/-!
For a unitary perfect number, put a = ν₂(n), s = ν₂(a) and F = 2^(2^s)+1.
The size of the overlap with the repeated odd part is bounded precisely when
the indices admitting overlaps are bounded. The earlier R2.H1.R1.H1.R2.H1.R1
reduction distinguishes contributions inside the binary block and from odd shifts.
Here the binary block is tested by the order of 2 modulo p². For an odd source
q with exponent e and p dividing F, put w = ν₂(p-1) and z = ν₂(e). The levels j
where q has a (2^j)-th root modulo p and 2 does not are exactly [w-s,w-z).
-/
-- Credit: @romius
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect
  primeFactors_ppart ppart_ne_zero factorization_ppart)
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2 (fermat_dvd_seed quotient_factorization_of_dvd_fermat)

/-- Bound the exponent of 2 in the multiplicative order modulo prime squares
supplied by the binary block. There are two possible orders. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2^(padicValNat 2 n)+1 ∣ n / 2^(padicValNat 2 n) →
    let S := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)
    let R := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)
    let a := n.factorization 2
    let s := a.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ s →
    (32/17 : ℚ) ≤ ∏ r∈n.primeFactors.erase 2, (1+((r : ℚ)^n.factorization r)⁻¹) →
    (∏ r∈n.primeFactors.erase 2, (1+((r : ℚ)^n.factorization r)⁻¹)) < 2 →
    (∏ r∈S, (1+(r : ℚ)⁻¹)) < 2 →
    5 ≤ s → ∀ p : ℕ, p.Prime → p∣Nat.fermatNumber s →
    p^2∣2^a+1 →
    let o := orderOf (2 : ZMod (p^2))
    ((p^2∣Nat.fermatNumber s ∧ o=2^(s+1)) ∨
      (¬p^2∣Nat.fermatNumber s ∧ p∣ordCompl[2] a ∧ o=2^(s+1)*p)) →
    o.factorization 2 ≤ B

/-- When the 2-adic valuation of the supplier exponent reaches half the
Fermat index, bound that valuation. Quadratic reciprocity gives an exact test. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2^(padicValNat 2 n)+1 ∣ n / 2^(padicValNat 2 n) →
    let S := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)
    let R := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)
    let a := n.factorization 2
    let s := a.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ s →
    (32/17 : ℚ) ≤ ∏ r∈n.primeFactors.erase 2, (1+((r : ℚ)^n.factorization r)⁻¹) →
    (∏ r∈n.primeFactors.erase 2, (1+((r : ℚ)^n.factorization r)⁻¹)) < 2 →
    (∏ r∈S, (1+(r : ℚ)⁻¹)) < 2 →
    5 ≤ s → ∀ p : ℕ, p.Prime → p∣Nat.fermatNumber s →
    ¬p^2∣2^a+1 → ∀ q∈n.primeFactors.erase 2, p∣q^(n.factorization q)+1 →
    let z := (n.factorization q).factorization 2
    let w := (p-1).factorization 2
    s ≤ 2*z → (IsSquare (p : ZMod q) ↔ z+1<w) → z ≤ B

/-- For small supplier exponents, bound the number of successive power-root
levels available to the supplier and unavailable to the base 2. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2^(padicValNat 2 n)+1 ∣ n / 2^(padicValNat 2 n) →
    let S := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)
    let R := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)
    let a := n.factorization 2
    let s := a.factorization 2
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 ≤ s →
    (32/17 : ℚ) ≤ ∏ r∈n.primeFactors.erase 2, (1+((r : ℚ)^n.factorization r)⁻¹) →
    (∏ r∈n.primeFactors.erase 2, (1+((r : ℚ)^n.factorization r)⁻¹)) < 2 →
    (∏ r∈S, (1+(r : ℚ)⁻¹)) < 2 →
    5 ≤ s → ∀ p : ℕ, p.Prime → p∣Nat.fermatNumber s →
    ¬p^2∣2^a+1 → ∀ q∈n.primeFactors.erase 2, p∣q^(n.factorization q)+1 →
    let z := (n.factorization q).factorization 2
    let w := (p-1).factorization 2
    2*z<s → IsSquare (p : ZMod q) →
    ((Icc 0 w).filter (fun j =>
      (∃ y : ZMod p, y^(2^j)=(q : ZMod p)) ∧ ¬∃ y : ZMod p, y^(2^j)=2)).card ≤ B

/-- For a negative power modulo an odd prime the 2-part of the exponent is
strictly smaller than the 2-part of the group order. -/
theorem negative_depth {p e : ℕ} (pp : p.Prime) (p2 : p≠2) {v : ZMod p}
    (minus : v^e = -1) : e.factorization 2 < (p-1).factorization 2 := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (2<p) := ⟨lt_of_le_of_ne pp.two_le p2.symm⟩
  let z := e.factorization 2
  obtain ⟨u,eu⟩ := Nat.ordProj_dvd e 2
  have neg : (v^u)^(2^z) = -1 := by rw [←pow_mul,Nat.mul_comm u,←eu]; exact minus
  have nz : v^u ≠ 0 := by
    intro zero
    rw [zero,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at neg
    exact (neg_ne_zero.mpr one_ne_zero) neg.symm
  have ord : orderOf (v^u)=2^(z+1) := by
    apply orderOf_eq_prime_pow
    · rw [neg]; exact ZMod.neg_one_ne_one
    · rw [pow_succ,pow_mul,neg,neg_one_sq]
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at d
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by have := pp.two_le; omega)).mp d

/-- Exact power-residue profile for any odd-prime supplier. The j=1 case
determines its quadratic character, and higher j give the finer tests. -/
theorem power_roots_of_minus_one {p e : ℕ} (pp : p.Prime) (p2 : p≠2) (ep : 0<e)
    {q : ZMod p} (minus : q^e = -1) (j : ℕ) :
    (∃ y : ZMod p, y^(2^j)=q) ↔ j+e.factorization 2 < (p-1).factorization 2 := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (2<p) := ⟨lt_of_le_of_ne pp.two_le p2.symm⟩
  have pn : p-1≠0 := by have := pp.two_le; omega
  have qn : q≠0 := by
    rintro rfl
    rw [zero_pow ep.ne'] at minus
    exact (neg_ne_zero.mpr one_ne_zero) minus.symm
  constructor
  · rintro ⟨y,hy⟩
    have sign : y^(2^j*e) = -1 := by rw [pow_mul,hy,minus]
    have bound := negative_depth pp p2 sign
    rwa [Nat.factorization_mul (pow_ne_zero _ (by decide)) ep.ne',Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two] at bound
  · intro bound
    let v := Units.mk0 q qn
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨k,hk⟩ : v ∈ Submonoid.powers g := by rw [mem_powers_iff_mem_zpowers]; exact hg v
    have val : (g : ZMod p)^k=q := by
      change g^k=v at hk
      simpa only [Units.val_pow_eq_pow_val,Units.val_mk0,v] using congrArg Units.val hk
    have kn : k≠0 := by
      rintro rfl
      rw [pow_zero] at val
      rw [←val,one_pow] at minus
      exact ZMod.neg_one_ne_one minus.symm
    have gen : orderOf g=p-1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
    have identity : g^(k*e*2)=1 := by
      apply Units.ext
      push_cast
      rw [pow_mul,pow_mul,val,minus,neg_one_sq]
    have d := orderOf_dvd_of_pow_eq_one identity
    rw [gen] at d
    have le := (Nat.factorization_le_iff_dvd pn (by positivity : k*e*2≠0)).mpr d 2
    rw [Nat.factorization_mul (mul_ne_zero kn ep.ne') (by decide),Finsupp.add_apply,
      Nat.factorization_mul kn ep.ne',Finsupp.add_apply,Nat.prime_two.factorization_self] at le
    have jk : j≤k.factorization 2 := by omega
    obtain ⟨b,kb⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization kn).mpr jk
    refine ⟨(g : ZMod p)^b,?_⟩
    rw [←pow_mul,Nat.mul_comm b,←kb,val]

/-- Count the root levels achieved by q and missed by 2 at the same prime.
The interval description records every level, including the empty case. -/
theorem relative_levels {p q s e : ℕ} (pp : p.Prime) (qp : q.Prime) (q2 : q≠2)
    (root : p∣Nat.fermatNumber s) (high : 2 ≤ s) (ep : 0<e) (hit : p∣q^e+1) :
    let w := (p-1).factorization 2
    let z := e.factorization 2
    let levels := (Icc 0 w).filter (fun j =>
      (∃ y : ZMod p, y^(2^j)=(q : ZMod p)) ∧ ¬∃ y : ZMod p, y^(2^j)=2)
    levels = Ico (w-s) (w-z) ∧ levels.card = s-z ∧ s+2 ≤ w ∧
      (IsSquare (p : ZMod q) ↔ z+1<w) := by
  intro w z levels
  have p2 : p≠2 := (Nat.odd_fermatNumber _).ne_two_of_dvd_nat root
  have : Fact p.Prime := ⟨pp⟩
  have : Fact q.Prime := ⟨qp⟩
  have minus : (q : ZMod p)^e = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (q^e+1) p).mpr hit
  have minus2 : (2 : ZMod p)^(2^s) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^s)+1) p).mpr root
  have profQ (j : ℕ) : (∃ y : ZMod p, y^(2^j)=(q : ZMod p)) ↔ j+z<w :=
    power_roots_of_minus_one pp p2 ep minus j
  have prof2 (j : ℕ) : (∃ y : ZMod p, y^(2^j)=2) ↔ j+s<w := by
    simpa only [Nat.factorization_pow_self Nat.prime_two] using
      power_roots_of_minus_one pp p2 (Nat.two_pow_pos _) minus2 j
  obtain ⟨k,pk⟩ := Nat.fermat_primeFactors_one_lt s p high pp root
  have pd : 2^(s+2)∣p-1 := ⟨k,by rw [pk,Nat.add_sub_cancel,Nat.mul_comm]⟩
  have ws : s+2 ≤ w := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := pp.two_le; omega)).mp pd
  have wz : z<w := negative_depth pp p2 minus
  have ints : levels = Ico (w-s) (w-z) := by
    ext j
    simp only [levels,mem_filter,mem_Icc,mem_Ico,profQ,prof2]
    omega
  refine ⟨ints,?_,ws,?_⟩
  · rw [ints,Nat.card_Ico]
    omega
  · have four : 4∣p-1 := (Nat.pow_dvd_pow 2 (show 2 ≤ s+2 by omega)).trans pd
    have p4 : p%4=1 := by have := pp.two_le; omega
    rw [←ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one p4 q2,isSquare_iff_exists_sq]
    simpa only [pow_one,eq_comm (a:=(q : ZMod p)),Nat.add_comm z 1] using profQ 1

/-- A nonsquare in the reciprocal quadratic test forces the full two-adic
valuation of the supplier exponent, hence a factor 2^(s+1) in it. -/
theorem nonsquare_supplier {p q s e : ℕ} (pp : p.Prime) (qp : q.Prime) (q2 : q≠2)
    (root : p∣Nat.fermatNumber s) (high : 2 ≤ s) (ep : 0<e) (hit : p∣q^e+1)
    (non : ¬ IsSquare (p : ZMod q)) :
    e.factorization 2+1=(p-1).factorization 2 ∧ 2^(s+1)∣e := by
  obtain ⟨_,_,stride,recip⟩ := relative_levels pp qp q2 root high ep hit
  have neg : (q : ZMod p)^e = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hit
  have lt := negative_depth pp ((Nat.odd_fermatNumber s).ne_two_of_dvd_nat root) neg
  have ge : ¬ e.factorization 2+1 < (p-1).factorization 2 := fun h => non (recip.mpr h)
  change s+2 ≤ (p-1).factorization 2 at stride
  refine ⟨by omega,(Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mpr (by omega)⟩

/-- A simple supplier has exactly s more root levels than 2, and already
its size grows at least exponentially with the Fermat index. -/
theorem simple_supplier {p q s : ℕ} (pp : p.Prime) (qp : q.Prime) (q2 : q≠2)
    (root : p∣Nat.fermatNumber s) (high : 2 ≤ s) (hit : p∣q+1) :
    let w := (p-1).factorization 2
    let levels := (Icc 0 w).filter (fun j =>
      (∃ y : ZMod p, y^(2^j)=(q : ZMod p)) ∧ ¬∃ y : ZMod p, y^(2^j)=2)
    levels.card=s ∧ IsSquare (p : ZMod q) ∧ 2^(s+3)+1 ≤ q := by
  intro w levels
  obtain ⟨_,count,stride,recip⟩ := relative_levels pp qp q2 root high (by decide : 0<1)
    (by simpa only [pow_one] using hit)
  have eq : (1:ℕ).factorization 2=0 := by simp
  rw [eq,Nat.sub_zero] at count
  refine ⟨count,recip.mpr (by rw [eq]; omega),?_⟩
  have p2 := (Nat.odd_fermatNumber s).ne_two_of_dvd_nat root
  have cop := (Nat.coprime_primes Nat.prime_two pp).mpr p2.symm
  have even : 2∣q+1 := (qp.odd_of_ne_two q2).add_one.two_dvd
  have div := cop.mul_dvd_of_dvd_of_dvd even hit
  have upper := Nat.le_of_dvd (Nat.succ_pos q) div
  have st := (Nat.prime_two.pow_dvd_iff_le_factorization (by have := pp.two_le; omega : p-1≠0)).mpr stride
  have lower := Nat.le_of_dvd (by have := pp.two_le; omega : 0<p-1) st
  rw [show s+3=s+2+1 by omega,pow_succ]
  omega

/-- Lifting from p to p² either preserves the Fermat order or multiplies it
by p. The two possibilities are distinguished by the single test p² ∣ F. -/
theorem square_order {s p : ℕ} (pp : p.Prime) (root : p∣Nat.fermatNumber s) :
    (p^2∣Nat.fermatNumber s ∧ orderOf (2 : ZMod (p^2))=2^(s+1)) ∨
    (¬p^2∣Nat.fermatNumber s ∧ orderOf (2 : ZMod (p^2))=2^(s+1)*p) := by
  have p2 : p≠2 := (Nat.odd_fermatNumber s).ne_two_of_dvd_nat root
  have po := pp.odd_of_ne_two p2
  have : Fact p.Prime := ⟨pp⟩
  have : Fact (2<p^2) := ⟨by have := pp.two_le; nlinarith⟩
  let b := 2^(2^s)
  let B : ZMod (p^2) := 2^(2^s)
  have nd : ¬p∣b := fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow d))
  have Fp : 0<(b+1).factorization p := pp.factorization_pos_of_dvd (by positivity) root
  have lte := padicValNat.pow_add_pow (p:=p) (x:=b) (y:=1) po root nd po
  rw [one_pow,←Nat.factorization_def _ pp,←Nat.factorization_def _ pp,
    ←Nat.factorization_def _ pp,pp.factorization_self] at lte
  have square : p^2∣b^p+1 := (pp.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)
  have negP : B^p = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have zero := (ZMod.natCast_eq_zero_iff (b^p+1) (p^2)).mpr square
    dsimp [b] at zero
    push_cast at zero
    exact zero
  have switch : ((2 : ZMod (p^2))^p)^(2^s) = -1 := by
    rw [pow_right_comm]
    exact negP
  have orderP : orderOf ((2 : ZMod (p^2))^p) = 2^(s+1) := by
    apply orderOf_eq_prime_pow
    · rw [switch]; exact ZMod.neg_one_ne_one
    · rw [pow_succ (2 : ℕ) s,pow_mul,switch,neg_one_sq]
  by_cases sq : p^2∣Nat.fermatNumber s
  · refine Or.inl ⟨sq,?_⟩
    have neg : (2 : ZMod (p^2))^(2^s) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^s)+1) (p^2)).mpr sq
    apply orderOf_eq_prime_pow
    · rw [neg]; exact ZMod.neg_one_ne_one
    · rw [pow_succ (2 : ℕ) s,pow_mul,neg,neg_one_sq]
  · refine Or.inr ⟨sq,?_⟩
    have down : 2^(s+1)∣orderOf (2 : ZMod (p^2)) := orderP ▸ orderOf_pow_dvd p
    have up : orderOf (2 : ZMod (p^2))∣2^(s+1)*p := by
      apply orderOf_dvd_of_pow_eq_one
      rw [Nat.mul_comm,pow_mul,←orderP,pow_orderOf_eq_one]
    obtain ⟨k,ok⟩ := down
    have kp : k∣p := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) (ok ▸ up)
    rcases (Nat.dvd_prime pp).mp kp with k1|kp
    · rw [k1,mul_one] at ok
      have b2 : B^2=1 := by
        change ((2 : ZMod (p^2))^(2^s))^2=1
        rw [←pow_mul,←pow_succ,←ok,pow_orderOf_eq_one]
      obtain ⟨j,ej⟩ := po
      have eq : B^p=B := calc
        B^p = B^(2*j+1) := congrArg (fun i : ℕ => B^i) ej
        _ = B := by rw [pow_succ B (2*j),pow_mul B 2 j,b2,one_pow,one_mul]
      rw [eq] at negP
      have zero : (((2^(2^s)+1 : ℕ)) : ZMod (p^2)) = 0 := by push_cast; exact eq_neg_iff_add_eq_zero.mp negP
      exact (sq ((ZMod.natCast_eq_zero_iff _ _).mp zero)).elim
    · simpa [kp] using ok

theorem fermat_overlap_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (pp : p.Prime)
    (root : p∣Nat.fermatNumber ((n.factorization 2).factorization 2)) :
    let a := n.factorization 2
    let F := Nat.fermatNumber (a.factorization 2)
    (2^a+1).factorization p = F.factorization p+(ordCompl[2] a).factorization p ∧
    n.factorization p = (2^a+1).factorization p +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization p := by
  intro a F
  have p2 : p≠2 := (Nat.odd_fermatNumber _).ne_two_of_dvd_nat root
  have hn0 := hn.2.ne'
  have tw : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  let Q := (2^a+1)/F
  have eq : F*Q=2^a+1 := Nat.mul_div_cancel' (fermat_dvd_seed ha)
  have f0 : F≠0 := Nat.succ_ne_zero _
  have q0 : Q≠0 := by intro z; rw [z,mul_zero] at eq; exact Nat.succ_ne_zero _ eq.symm
  constructor
  · calc
      (2^a+1).factorization p = (F*Q).factorization p := congrArg (fun k : ℕ => k.factorization p) eq.symm
      _ = F.factorization p+Q.factorization p := by rw [Nat.factorization_mul f0 q0,Finsupp.add_apply]
      _ = _ := congrArg (F.factorization p+·) (quotient_factorization_of_dvd_fermat ha pp root)
  · let P := ∏ q∈n.primeFactors.erase 2, (1+q^n.factorization q)
    have pn : P≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
    obtain ⟨_,eqn⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hn0] at eqn
    have prod : (2^a+1)*P=2*n := by
      simpa only [a,P,Nat.add_comm (2^n.factorization 2) 1,
        Finset.mul_prod_erase _ (fun q => 1+q^n.factorization q) tw] using eqn
    have v := congrArg (fun k : ℕ => k.factorization p) prod
    change ((2^a+1)*P).factorization p=(2*n).factorization p at v
    have pnot2 : ¬p∣2 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
    rw [Nat.factorization_mul (by positivity : 2^a+1≠0) pn,
      Nat.factorization_mul (by decide : (2:ℕ)≠0) hn0,Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd pnot2,zero_add] at v
    simpa only [P,Nat.factorization_prod_apply (fun (_ : ℕ) _ => by positivity : ∀ q∈n.primeFactors.erase 2, 1+q^n.factorization q≠0)]
      using v.symm

/-- The gcd takes each prime power of the Fermat number either in full or
not at all, according as its prime is repeated or simple in n. -/
theorem full_blocks {n a : ℕ} (apos : 0<a) (seed : 2^a+1∣n) (p : ℕ) :
    let R := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)
    let c := ∏ r∈R, r^n.factorization r
    let F := Nat.fermatNumber (a.factorization 2)
    n≠0 → (Nat.gcd c F).factorization p = if p∈R then F.factorization p else 0 := by
  intro R c F nz
  have sub : R⊆n.primeFactors := filter_subset _ _
  have fd : F∣n := (fermat_dvd_seed apos).trans seed
  have F0 : F≠0 := Nat.succ_ne_zero _
  have cf : c.factorization p = if p∈R then n.factorization p else 0 := factorization_ppart sub p
  rw [Nat.factorization_gcd (ppart_ne_zero sub) F0,Finsupp.inf_apply,cf]
  split_ifs with mem
  · exact min_eq_right ((Nat.factorization_le_iff_dvd F0 nz).mpr fd p)
  · exact zero_min _

/-- A second occurrence of p in n is either supplied by the binary block
itself, or by one of the odd blocks in the unitary divisor sum. -/
theorem supplies_iff {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) (pp : p.Prime)
    (root : p∣Nat.fermatNumber ((n.factorization 2).factorization 2)) :
    2 ≤ n.factorization p ↔ p^2∣2^(n.factorization 2)+1 ∨
      ∃ q∈n.primeFactors.erase 2, p∣q^n.factorization q+1 := by
  let a := n.factorization 2
  let seed := 2^a+1
  let T := n.primeFactors.erase 2
  have pos : 0<seed := Nat.succ_pos _
  have first : 0<seed.factorization p := pp.factorization_pos_of_dvd pos.ne' (root.trans (fermat_dvd_seed ha))
  obtain ⟨_,budget⟩ := fermat_overlap_balance hn ha pp root
  change n.factorization p=seed.factorization p+∑q∈T, (1+q^n.factorization q).factorization p at budget
  change 2 ≤ n.factorization p ↔ p^2∣seed ∨ ∃ q∈T, p∣q^n.factorization q+1
  rw [pp.pow_dvd_iff_le_factorization pos.ne']
  constructor
  · intro twice
    by_cases binary : 2 ≤ seed.factorization p
    · exact Or.inl binary
    right
    by_contra! none
    have nil : (∑ q∈T, (1+q^n.factorization q).factorization p)=0 := by
      apply sum_eq_zero
      intro q qm
      exact Nat.factorization_eq_zero_of_not_dvd (by simpa only [add_comm 1] using none q qm)
    omega
  · rintro (binary|⟨q,qm,hit⟩)
    · omega
    · have component : 0 < (1+q^n.factorization q).factorization p :=
        pp.factorization_pos_of_dvd (by positivity) (by simpa only [add_comm 1] using hit)
      have le := Finset.single_le_sum (f:=fun r => (1+r^n.factorization r).factorization p)
        (fun _ _ => Nat.zero_le _) qm
      omega

/-- The p-multiple order can supply a square in the binary block only when
p divides the odd part of its exponent. -/
theorem lifted_supply {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) (pp : p.Prime)
    (root : p∣Nat.fermatNumber ((n.factorization 2).factorization 2))
    (sq : p^2∣2^(n.factorization 2)+1) :
    let a := n.factorization 2
    let s := a.factorization 2
    let o := orderOf (2 : ZMod (p^2))
    ((p^2∣Nat.fermatNumber s ∧ o=2^(s+1)) ∨
      (¬p^2∣Nat.fermatNumber s ∧ p∣ordCompl[2] a ∧ o=2^(s+1)*p)) ∧
      o.factorization 2=s+1 := by
  intro a s o
  have vp := (fermat_overlap_balance hn ha pp root).1
  change (2^a+1).factorization p=(Nat.fermatNumber s).factorization p+(ordCompl[2] a).factorization p at vp
  rcases square_order pp root with ⟨base,eq⟩|⟨no,eq⟩
  · refine ⟨Or.inl ⟨base,eq⟩,?_⟩
    change (orderOf (2 : ZMod (p^2))).factorization 2=s+1
    rw [eq,Nat.factorization_pow_self Nat.prime_two]
  · have u : p∣ordCompl[2] a := by
      have lo := (pp.pow_dvd_iff_le_factorization (by positivity : 2^a+1≠0)).mp sq
      have small : ¬2≤(Nat.fermatNumber s).factorization p := fun ge =>
        no ((pp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr ge)
      exact Nat.dvd_of_factorization_pos (by omega)
    have p2 := (Nat.odd_fermatNumber s).ne_two_of_dvd_nat root
    have np : ¬2∣p := (pp.odd_of_ne_two p2).not_two_dvd_nat
    refine ⟨Or.inr ⟨no,u,eq⟩,?_⟩
    change (orderOf (2 : ZMod (p^2))).factorization 2=_
    rw [eq,Nat.factorization_mul (by positivity) pp.ne_zero,Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd np,add_zero]

theorem overlap_lower {n s p : ℕ} (nz : n≠0) (pp : p.Prime) (root : p∣Nat.fermatNumber s)
    (rep : 2 ≤ n.factorization p) :
    let R := n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)
    p ≤ Nat.gcd (∏ r∈R, r^n.factorization r) (Nat.fermatNumber s) := by
  intro R
  have pm : p∈R := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,Nat.dvd_of_factorization_pos (by omega),nz⟩,
    (Nat.odd_fermatNumber s).ne_two_of_dvd_nat root,by omega⟩
  have sub : R⊆n.primeFactors := filter_subset _ _
  have pc := Nat.dvd_of_mem_primeFactors ((primeFactors_ppart sub).symm ▸ pm)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)) (Nat.dvd_gcd pc root)

theorem fermat_depth {s p : ℕ} (pp : p.Prime) (hs : 2 ≤ s) (root : p∣Nat.fermatNumber s) :
    s+2 ≤ (p-1).factorization 2 ∧ (p-1).factorization 2<p := by
  obtain ⟨k,eq⟩ := Nat.fermat_primeFactors_one_lt s p hs pp root
  have pn : 0<p-1 := by have := pp.two_le; omega
  have stride : 2^(s+2)∣p-1 := ⟨k,by rw [eq,Nat.add_sub_cancel,Nat.mul_comm]⟩
  refine ⟨(Nat.prime_two.pow_dvd_iff_le_factorization pn.ne').mp stride,?_⟩
  have small := Nat.lt_two_pow_self (n:=(p-1).factorization 2)
  have large := Nat.le_of_dvd pn (Nat.ordProj_dvd (p-1) 2)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R1.H2 := by
  have from_gap {i j l : ℕ} (half : ¬i ≤ 2*j) (bound : i-j ≤ l) : i ≤ 2*l := by omega
  rintro ⟨A,binary⟩ ⟨B,high⟩ ⟨C,low⟩
  let K := max 4 (max A (max (2*B) (2*C)))
  have aK : A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have bK : 2*B ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cK : 2*C ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨Nat.fermatNumber K,?_⟩
  intro n hn apos seed S R c a hs hr h4 he rat subcrit sing
  let s := a.factorization 2
  let F := Nat.fermatNumber s
  change Nat.gcd c F ≤ Nat.fermatNumber K
  by_cases small : s≤K
  · exact (Nat.gcd_le_right c (Nat.succ_pos _)).trans (Nat.fermatNumber_mono small)
  have large : 5 ≤ s := by dsimp [K] at small; omega
  have ha : 0<n.factorization 2 := by change 4 ≤ n.factorization 2 at h4; omega
  suffices cop : c.Coprime F by rw [cop.gcd_eq_one]; exact Nat.succ_le_succ (Nat.zero_le _)
  apply Nat.coprime_of_dvd
  intro p pp pc pf
  have sub : R⊆n.primeFactors := filter_subset _ _
  have pm : p∈R := by
    rw [←primeFactors_ppart sub]
    exact Nat.mem_primeFactors.mpr ⟨pp,pc,ppart_ne_zero sub⟩
  obtain ⟨pN,p2,rep⟩ := mem_filter.mp pm
  have nz := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pN)
  have source := (supplies_iff hn ha pp pf).mp (by omega)
  by_cases sq : p^2∣2^a+1
  · obtain ⟨lift,val⟩ := lifted_supply hn ha pp pf sq
    have cap := binary n hn apos seed hs hr h4 he rat subcrit sing large p pp pf sq lift
    rw [val] at cap
    change s+1 ≤ A at cap
    exact small ((Nat.le_succ s).trans (cap.trans aK))
  · obtain ⟨q,qm,hit⟩ := source.resolve_left sq
    obtain ⟨q2,qn⟩ := mem_erase.mp qm
    have qp := Nat.prime_of_mem_primeFactors qn
    have ep := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qn)
    obtain ⟨_,count,stride,recip⟩ := relative_levels pp qp q2 pf (by omega) ep hit
    let z := (n.factorization q).factorization 2
    by_cases big : s ≤ 2*z
    · have cap := high n hn apos seed hs hr h4 he rat subcrit sing large p pp pf sq q qm hit big recip
      change z ≤ B at cap
      exact small (big.trans ((Nat.mul_le_mul_left 2 cap).trans bK))
    · have oddSquare : IsSquare (p : ZMod q) := recip.mpr (by
        change s+2 ≤ (p-1).factorization 2 at stride
        change z+1 < (p-1).factorization 2
        omega)
      have cap := low n hn apos seed hs hr h4 he rat subcrit sing large p pp pf sq q qm hit
        (by change 2*z<s; omega) oddSquare
      rw [count] at cap
      change s-z ≤ C at cap
      exact small ((from_gap big cap).trans cK)

theorem of_parent (sol : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R1.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨A,cap⟩ := sol
  refine ⟨⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩
  · intro n hn pos seed S R a s hs hr h4 he rat subcrit sing large p pp pf sq o _
    have ha : 0<n.factorization 2 := by change 4 ≤ n.factorization 2 at h4; omega
    have rep := (supplies_iff hn ha pp pf).mpr (Or.inl sq)
    have le := (overlap_lower hn.2.ne' pp pf rep).trans (cap n hn pos seed hs hr h4 he rat subcrit sing)
    have val := (lifted_supply hn ha pp pf sq).2
    obtain ⟨stride,lt⟩ := fermat_depth pp (by omega) pf
    change s+2 ≤ (p-1).factorization 2 at stride
    change o.factorization 2=s+1 at val
    omega
  · intro n hn pos seed S R a s hs hr h4 he rat subcrit sing large p pp pf _ q qm hit z w _ _
    have ha : 0<n.factorization 2 := by change 4 ≤ n.factorization 2 at h4; omega
    have rep := (supplies_iff hn ha pp pf).mpr (Or.inr ⟨q,qm,hit⟩)
    have le := (overlap_lower hn.2.ne' pp pf rep).trans (cap n hn pos seed hs hr h4 he rat subcrit sing)
    have minus : (q : ZMod p)^(n.factorization q) = -1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).mpr hit
    have d := negative_depth pp ((Nat.odd_fermatNumber s).ne_two_of_dvd_nat pf) minus
    change z<w at d
    have short := (fermat_depth pp (by omega) pf).2
    change w<p at short
    omega
  · intro n hn pos seed S R a s hs hr h4 he rat subcrit sing large p pp pf _ q qm hit z w _ _
    have ha : 0<n.factorization 2 := by change 4 ≤ n.factorization 2 at h4; omega
    obtain ⟨q2,qn⟩ := mem_erase.mp qm
    have qp := Nat.prime_of_mem_primeFactors qn
    have ep := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qn)
    have rep := (supplies_iff hn ha pp pf).mpr (Or.inr ⟨q,qm,hit⟩)
    have le := (overlap_lower hn.2.ne' pp pf rep).trans (cap n hn pos seed hs hr h4 he rat subcrit sing)
    obtain ⟨_,count,stride,_⟩ := relative_levels pp qp q2 pf (by omega) ep hit
    rw [count]
    change s-z ≤ A
    change s+2 ≤ w at stride
    have short := (fermat_depth pp (by omega) pf).2
    change w<p at short
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3_H3_R1_H2_R1
