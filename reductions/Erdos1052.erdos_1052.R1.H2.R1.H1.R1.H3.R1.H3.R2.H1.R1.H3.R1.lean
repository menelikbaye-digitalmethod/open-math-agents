import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
Split a supplier of rank d using its smaller exponent 2^v₂(d). An odd
factor of the smaller seed outside the residue class 1 modulo l yields
a prime of exact lower rank outside the entire chain. Otherwise the
supplier is an odd repeated prime with a reciprocal congruence modulo l.
The two uniform bounds in these configurations remain open.
-/
-- Credit: @davidNbreslauer
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H1_R1_H3_R1

private theorem lower_rank {r b w : ℕ} (wp : w.Prime) (w2 : w≠2) (hw : w ∣ r^(2^b)+1) :
    orderOf ((r : ZMod w)^2) = 2^b := by
  let : Fact w.Prime := ⟨wp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hneg : (r : ZMod w)^(2^b) = -1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).2 hw
    push_cast at hh
    linear_combination hh
  have hn : (r : ZMod w)^(2^b) ≠ 1 := by
    intro eq
    have ez : (2 : ZMod w)=0 := by linear_combination hneg-eq
    have hd := (ZMod.natCast_eq_zero_iff 2 w).1 (by simpa using ez)
    exact w2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp hd)
  have next : (r : ZMod w) ^ (2^(b+1)) = 1 := by
    rw [pow_succ (2:ℕ) b,pow_mul,hneg]; norm_num
  have ord := orderOf_eq_prime_pow hn next
  rw [orderOf_pow_of_dvd (by decide) (by rw [ord]; exact dvd_pow_self 2 (by omega)),ord,pow_succ,Nat.mul_div_cancel _ (by decide)]

private theorem find_residue {F l : ℕ} (lp : l.Prime) (f0 : F≠0) (hf : F%l≠1) :
    ∃ w ∈ F.primeFactors, w%l ≠ 1 := by
  by_contra! all
  have prod : (∏ w ∈ F.primeFactors, (w : ZMod l)^(F.factorization w))=1 := by
    apply Finset.prod_eq_one
    intro w hw
    have mod : (w : ZMod l)=(1:ℕ) := (ZMod.natCast_eq_natCast_iff' w 1 l).2
      ((all w hw).trans (Nat.mod_eq_of_lt lp.one_lt).symm)
    rw [mod,Nat.cast_one,one_pow]
  have cast : ((∏ w ∈ F.primeFactors, w^(F.factorization w) : ℕ) : ZMod l)=1 := by
    push_cast; exact prod
  rw [←Nat.prod_primeFactors_pow_factorization f0] at cast
  have res := (ZMod.natCast_eq_natCast_iff' F 1 l).1 (by simpa using cast)
  exact hf (res.trans (Nat.mod_eq_of_lt lp.one_lt))

private theorem classify {n r d m l b u s F : ℕ} (rp : r.Prime) (lp : l.Prime) (l2 : l ≠ 2)
    (hd : d=2^b*u) (hu : Odd u) (hm : Odd m) (hf : r^(2^b)+1=2^s*F) (ho : Odd F)
    (supply : ∀ w : ℕ, w.Prime → w≠2 → w ∣ 1+r^(d*m) → w ∣ n) :
    (∃ w : ℕ, w.Prime ∧ w≠2 ∧ w ∣ n ∧ w ∣ F ∧ w%l ≠ 1 ∧
      orderOf ((r:ZMod w)^2)=2^b) ∨ (r ≠ 2 ∧ F%l=1) := by
  by_cases f1 : F%l=1
  · refine Or.inr ⟨?_,f1⟩
    rintro rfl
    have he : 2 ∣ (2:ℕ)^(2^b) := dvd_pow_self 2 (pow_ne_zero _ (by decide))
    have hs : s=0 := by
      by_contra nz
      have hh := dvd_pow_self 2 nz
      have dv : 2 ∣ 2^(2^b)+1 := hf ▸ hh.mul_right F
      omega
    simp only [hs,pow_zero,one_mul] at hf
    have congr : 1 ≡ F [MOD l] := (Nat.mod_eq_of_lt lp.one_lt).trans f1.symm
    have dv := congr.dvd'
    rw [←hf,Nat.add_sub_cancel] at dv
    exact l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow dv))
  left
  obtain ⟨w,hw,not1⟩ := find_residue lp ho.pos.ne' f1
  have wp := Nat.prime_of_mem_primeFactors hw
  have dw := Nat.dvd_of_mem_primeFactors hw
  have w2 : w≠2 := by rintro rfl; obtain ⟨k,hk⟩ := ho; omega
  have hdw : w ∣ r^(2^b)+1 := hf ▸ dw.mul_left (2^s)
  have step : r^(2^b)+1 ∣ 1+r^(d*m) := by
    have hv := (hu.mul hm).nat_add_dvd_pow_add_pow (r^(2^b)) 1
    simpa only [one_pow,←pow_mul,hd,Nat.mul_assoc,Nat.add_comm 1] using hv
  exact ⟨w,wp,w2,supply w wp w2 (hdw.trans step),dw,not1,lower_rank wp w2 hdw⟩



private theorem odd_square {x : ℕ} (odd : Odd x) : x^2%4=1 := by
  obtain ⟨k,hk⟩ := odd
  have eq : x^2 = 4*(k^2+k)+1 := by rw [hk]; ring
  omega

private theorem fallback {r l b s F : ℕ} (rp : r.Prime) (nr2 : r≠2) (ll : 2<l)
    (hf : r^(2^b)+1=2^s*F) (odd : Odd F) (res : F%l=1) :
    (b=0 ∧ r+1 ≡ 2^s [MOD l]) ∨ (0<b ∧ r^(2^b) ≡ 1 [MOD l]) := by
  have modF : F ≡ 1 [MOD l] := by change F%l=1%l; rwa [Nat.mod_eq_of_lt (show 1<l by omega)]
  have scale := modF.mul_left (2^s)
  rw [←hf,mul_one] at scale
  cases b with
  | zero => exact Or.inl ⟨rfl,by simpa using scale⟩
  | succ b =>
    refine Or.inr ⟨Nat.succ_pos _,?_⟩
    have hsq := odd_square ((rp.odd_of_ne_two nr2).pow (n:=2^b))
    have eq : r^(2^(b+1))=(r^(2^b))^2 := by rw [pow_succ (2:ℕ) b,pow_mul]
    rw [←eq] at hsq
    have s0 : s≠0 := by
      rintro rfl
      simp only [pow_zero,one_mul] at hf
      obtain ⟨k,hk⟩ := odd
      omega
    have sLt : s<2 := by
      by_contra! hi
      have dv : 4 ∣ 2^s := pow_dvd_pow 2 hi
      have full : 4 ∣ r^(2^(b+1))+1 := hf ▸ dvd_mul_of_dvd_left dv F
      omega
    obtain rfl : s=1 := by omega
    exact Nat.ModEq.add_right_cancel' 1 (by simpa using scale)

private theorem outside {l w p : ℕ} (ll : 2<l) (ld : l ∣ p-1) (wr : w%l≠1) :
    ∀ i : ℕ, w≠2^i*(p-1)+1 := by
  intro i eq
  have dv : l∣2^i*(p-1) := dvd_mul_of_dvd_right ld _
  have h := Nat.mod_eq_zero_of_dvd dv
  rw [eq,Nat.add_mod,h] at wr
  simp [Nat.mod_eq_of_lt (show 1<l by omega)] at wr

private theorem smaller {d b u l : ℕ} (lp : l.Prime) (ne : l≠2) (hd : d=2^b*u)
    (lDiv : l∣d) (pos : 0<d) : 2^b<d := by
  have no : ¬ l∣2^b := fun dv => ne ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp (lp.dvd_of_dvd_pow dv))
  rw [hd] at lDiv
  have lu := (lp.dvd_mul.mp lDiv).resolve_left no
  have up : 0<u := by
    by_contra! hz
    have hu : u=0 := by omega
    rw [hu,mul_zero] at hd
    omega
  have ub := Nat.le_of_dvd up lu
  have ul : 1<u := lt_of_lt_of_le lp.one_lt ub
  calc
    2^b = 2^b*1 := (mul_one _).symm
    _ < 2^b*u := Nat.mul_lt_mul_of_pos_left ul (Nat.pow_pos (by decide))
    _ = d := hd.symm

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ n.primeFactors, 19 < p → ¬ ((p+1)/2).Prime →
    ∀ k < p-1, (∀ i ≤ k, 2^i*(p-1)+1 ∈ n.primeFactors) →
    2^(k+1)*(p-1)+1 ∉ n.primeFactors →
    ((1 ≤ k → 3 ∣ p-1) ∧ (3 ≤ k → 15 ∣ p-1) ∧ (9 ≤ k → 165 ∣ p-1) ∧
      (11 ≤ k → 2145 ∣ p-1) ∧ (17 ≤ k → 40755 ∣ p-1)) →
    let t := 2^k*(p-1)+1
    ∀ r ∈ n.primeFactors, (r = 2 ∨ r ∈ S) →
    ∀ d m l : ℕ, l.Prime → l ≠ 2 → l ∣ d → l ∣ p-1 → Odd m →
      n.factorization r = d*m → orderOf ((r : ZMod t)^2) = d →
      t ∣ 1+r^d → 2*d ∣ t-1 → let b := d.factorization 2
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w % l ≠ 1 ∧ w ∣ 1+r^(2^b) ∧
      orderOf ((r : ZMod w)^2) = 2^b ∧ 2^b < d ∧
      ∀ i : ℕ, w ≠ 2^i*(p-1)+1) → p ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      ∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) →
    ∀ p ∈ n.primeFactors, 19 < p → ¬ ((p+1)/2).Prime →
    ∀ k < p-1, (∀ i ≤ k, 2^i*(p-1)+1 ∈ n.primeFactors) →
    2^(k+1)*(p-1)+1 ∉ n.primeFactors →
    ((1 ≤ k → 3 ∣ p-1) ∧ (3 ≤ k → 15 ∣ p-1) ∧ (9 ≤ k → 165 ∣ p-1) ∧
      (11 ≤ k → 2145 ∣ p-1) ∧ (17 ≤ k → 40755 ∣ p-1)) →
    let t := 2^k*(p-1)+1
    ∀ r ∈ n.primeFactors, (r = 2 ∨ r ∈ S) →
    ∀ d m l : ℕ, l.Prime → l ≠ 2 → l ∣ d → l ∣ p-1 → Odd m →
      n.factorization r = d*m → orderOf ((r : ZMod t)^2) = d →
      t ∣ 1+r^d → 2*d ∣ t-1 → r ∈ S → let b := d.factorization 2
    ((b = 0 ∧ r+1 ≡ 2^((r+1).factorization 2) [MOD l]) ∨
     (0 < b ∧ r^(2^b) ≡ 1 [MOD l])) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H1_R1.H3 := by
  intro a1 a2
  obtain ⟨x,hx⟩ := a1
  obtain ⟨y,hy⟩ := a2
  refine ⟨max x y, ?_⟩
  intro n hn S exactS cards bad f3 a2 onlyQ p pm p19 half k kp tower term congrs
  dsimp only
  intro r rm special d m l lp l2 ld lpp om mult order divides twice
  have bound1 := hx n hn S exactS cards bad f3 a2 onlyQ p pm p19 half k kp tower term congrs
    r rm special d m l lp l2 ld lpp om mult order divides twice
  have bound2 := hy n hn S exactS cards bad f3 a2 onlyQ p pm p19 half k kp tower term congrs
    r rm special d m l lp l2 ld lpp om mult order divides twice
  let b := d.factorization 2
  let u := ordCompl[2] d
  let s := (r^(2^b)+1).factorization 2
  let F := ordCompl[2] (r^(2^b)+1)
  have rp := Nat.prime_of_mem_primeFactors rm
  have positive := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
  have dpos : 0<d := by
    by_contra! h
    have hd : d=0 := by omega
    rw [hd,zero_mul] at mult
    omega
  have hd : d=2^b*u := (Nat.ordProj_mul_ordCompl_eq_self d 2).symm
  have hf : r^(2^b)+1=2^s*F := (Nat.ordProj_mul_ordCompl_eq_self _ 2).symm
  have oddC (z : ℕ) (nz : z ≠ 0) : Odd (ordCompl[2] z) := by
    have := Nat.not_dvd_ordCompl Nat.prime_two nz
    exact Nat.odd_iff.mpr (by omega)
  have sup (w : ℕ) (wp : w.Prime) (w2 : w ≠ 2) (wd : w ∣ 1+r^(d*m)) : w ∣ n := by
    rw [←mult] at wd
    have whole := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) rm
    have wn := wd.trans whole
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn] at wn
    exact (wp.dvd_mul.mp wn).resolve_left (fun v => w2 ((Nat.prime_dvd_prime_iff_eq wp Nat.prime_two).mp v))
  have ll : 2<l := by have := lp.two_le; omega
  rcases classify rp lp l2 hd (oddC d dpos.ne') om hf (oddC _ (Nat.succ_ne_zero _)) sup with
    ⟨w,wp,w2,wn,wf,wr,low⟩ | ⟨r2,fr⟩
  · have seed : w ∣ 1+r^(2^b) := by rw [Nat.add_comm, hf]; exact wf.mul_left _
    exact (bound1 ⟨w,Nat.mem_primeFactors.mpr ⟨wp,wn,hn.2.ne'⟩,w2,wr,seed,low,
      smaller lp l2 hd ld dpos,outside ll lpp wr⟩).trans (le_max_left _ _)
  · have rs := special.resolve_left r2
    apply (le_max_right x y).trans' (bound2 rs ?_)
    rcases fallback rp r2 ll hf (oddC _ (Nat.succ_ne_zero _)) fr with ⟨b0,cong⟩ | even
    · exact Or.inl ⟨b0,by simpa [s,b0] using cong⟩
    · exact Or.inr even

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2_H1_R1_H3_R1
