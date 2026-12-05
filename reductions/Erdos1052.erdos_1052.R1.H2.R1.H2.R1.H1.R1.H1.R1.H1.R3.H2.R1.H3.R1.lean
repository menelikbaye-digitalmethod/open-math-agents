import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
# Pointwise power savings at divisors of the binary successor

Write a for the exponent of two and M for 1+2^a. For each prime q outside
the fixed kernel T that divides M, compare the part of 1+q^v_q(n) transferred
to the residual block D with the prime-power part q^v_q(M) of M. A fixed
power saving in this comparison, with uniform constants, bounds a. The two
open children separate simple and repeated sources and may use different
saving exponents.

The product of the individual transfers is at least M/(c*2^s), with s the
number of sources and c the fixed kernel block. To see this, remove one
factor of two from each source successor, use coprimality of D and M, and
cancel the original prime-power product of the sources. The distinct source
primes have product at most M. For every d, d*s is at most a+d*2^d, so
constant losses per source can be absorbed into any fixed power saving.

The parent reduction #50852 provides bounded-denominator witnesses from
a bounded exponent. The mod-four lemma below is from Adam Carter's merged
reduction #1834. Roots, transfers and denominator accounting are discussed
in desk notes #245302 and #264132.
-/
-- uses note #264132
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

/-- A power saving for one binary-seed prime occurring to exponent one in n. -/
def H1 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ k L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c →
    ∀ q ∈ n.primeFactors.erase 2 \ T, q ∣ 1+2^n.factorization 2 → n.factorization q=1 →
      let M := 1+2^n.factorization 2
      let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
      let D := ∏p∈R,p^n.factorization p
      (D.gcd (1+q^n.factorization q))^(k+1) ≤ 2^L*(q^M.factorization q)^k

/-- A power saving for one binary-seed prime occurring with multiplicity in n. -/
def H2 : Prop :=
  ∀ T : Finset ℕ, (5001/5000 < ∏ q ∈ T, (1+5/(q:ℚ))) ∧
      (∀ r ∈ T, (∏ q ∈ T.erase r, (1+5/(q:ℚ))) ≤ 5001/5000) →
    ∀ c : ℕ, ∃ k L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    T ⊆ S → (∏ p ∈ T, p ^ n.factorization p) = c →
    ∀ q ∈ n.primeFactors.erase 2 \ T, q ∣ 1+2^n.factorization 2 → n.factorization q≠1 →
      let M := 1+2^n.factorization 2
      let R := (n.primeFactors.erase 2 \ T).filter (fun p => ¬p∣M)
      let D := ∏p∈R,p^n.factorization p
      (D.gcd (1+q^n.factorization q))^(k+1) ≤ 2^L*(q^M.factorization q)^k

section Proof

private theorem mod_four_of_dvd_one_add_pow_even {l p e : ℕ} (hl : l.Prime) (hl2 : l ≠ 2)
    (he : Even e) (hd : l ∣ 1 + p ^ e) : l % 4 = 1 := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨j, rfl⟩ := he
  have h3 : l % 4 ≠ 3 := by
    apply ZMod.exists_sq_eq_neg_one_iff.mp
    refine ⟨(p : ZMod l) ^ j, ?_⟩
    have h0 : ((1 + p ^ (j + j) : ℕ) : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination (-1 : ZMod l) * h0
  have hodd := Nat.odd_iff.mp (hl.odd_of_ne_two hl2)
  omega

private theorem odd_account {a s M Y Q D c:ℕ} (m:Odd M) (cpos:0<c) (dp:0<D) (qp:0<Q)
    (size:Q≤Y) (cop:D.Coprime M)
    (oddY:∃y:ℕ, Odd y ∧ Y=2^s*y)
    (d:M*Y∣2^(a+1)*(c*Q*D)) : M≤2^s*c*(D.gcd Y) := by
  obtain ⟨y,yo,eq⟩:=oddY
  have cut:M*y∣M*Y:=Nat.mul_dvd_mul_left _ (eq ▸ dvd_mul_left y _)
  have oddc: (M*y).Coprime (2^(a+1)) := (Nat.coprime_two_right.mpr (m.mul yo)).pow_right _
  have short:=oddc.dvd_of_dvd_mul_left (cut.trans d)
  have tr:=Nat.dvd_mul_gcd_iff_dvd_mul.mpr short
  rw [Nat.gcd_comm (M*y) D,cop.symm.gcd_mul_left_cancel_right y] at tr
  have gd:D.gcd y∣D.gcd Y:=Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (eq ▸ dvd_mul_left y _))
  have mpos:0<D.gcd Y:=Nat.gcd_pos_of_pos_left _ dp
  have b:=Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos cpos qp) mpos) (tr.trans (Nat.mul_dvd_mul_left (c*Q) gd))
  have b2:M*Q≤(2^s*c*(D.gcd Y))*Q:=calc
    _ ≤ M*Y := Nat.mul_le_mul_left _ size
    _ = 2^s*(M*y) := by rw [eq]; ring
    _ ≤ 2^s*(c*Q*D.gcd Y) := Nat.mul_le_mul_left _ b
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right b2 qp

private theorem gcd_product (D:ℕ) (U:Finset ℕ) (f:ℕ→ℕ) :
    D.gcd (∏q∈U,f q) ∣ ∏q∈U,D.gcd (f q) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p U out ih =>
    rw [prod_insert out,prod_insert out]
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul_left _ ih)

private theorem source_mass {n c:ℕ} (unit:Erdos1052.IsUnitaryPerfect n)
    (T:Finset ℕ) (inc:T⊆n.primeFactors.erase 2) (block:∏p∈T,p^n.factorization p=c)
    (ap:0<n.factorization 2) (ev:Even (n.factorization 2)) :
    let M := 1+2^n.factorization 2
    let U := (n.primeFactors.erase 2 \ T).filter (fun q => q∣M)
    let R := (n.primeFactors.erase 2 \ T).filter (fun q => ¬q∣M)
    let D := ∏p∈R,p^n.factorization p
    M ≤ 2^U.card*c*∏q∈U,D.gcd (1+q^n.factorization q) := by
  intro M U R D
  let a:=n.factorization 2
  let Q:=∏p∈U,p^n.factorization p
  let Y:=∏p∈U,(1+p^n.factorization p)
  let W:=n.primeFactors.erase 2\T
  have subU:U⊆n.primeFactors:=fun p pm => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp pm).1).1).2
  have subR:R⊆n.primeFactors:=fun p pm => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp pm).1).1).2
  have pos (p:ℕ) (m:p∈n.primeFactors):0<p^n.factorization p:=pow_pos (Nat.prime_of_mem_primeFactors m).pos _
  have cp:0<c:=block ▸ prod_pos (fun p m => pos p (mem_erase.mp (inc m)).2)
  have qp:0<Q:=prod_pos (fun p m => pos p (subU m))
  have dp:0<D:=prod_pos (fun p m => pos p (subR m))
  have two:2∈n.primeFactors:=by rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have out:2∉U:=fun m => (mem_erase.mp (mem_sdiff.mp (mem_filter.mp m).1).1).1 rfl
  have m_odd:Odd M:=by
    have dd:2∣2^a:=dvd_pow_self _ ap.ne'
    exact Nat.odd_iff.mpr (by change (1+2^a)%2=1; omega)
  have o (p:ℕ) (m:p∈U) : ∃k:ℕ,Odd k ∧ 1+p^n.factorization p=2*k := by
    have hp:=Nat.prime_of_mem_primeFactors (subU m)
    obtain ⟨w,d⟩:=mem_filter.mp m
    have mod4:=mod_four_of_dvd_one_add_pow_even hp (mem_erase.mp (mem_sdiff.mp w).1).1 ev d
    have eq:(1+p^n.factorization p)%4=2:=by rw [Nat.add_mod,Nat.pow_mod,mod4]; simp
    exact ⟨(1+p^n.factorization p)/2,Nat.odd_iff.mpr (by omega),by omega⟩
  choose k ko eq using o
  let h:=fun p => if m:p∈U then k p m else 1
  have each (p:ℕ) (m:p∈U) : Odd (h p) ∧ 1+p^n.factorization p=2*h p:=by simpa [h,m] using And.intro (ko p m) (eq p m)
  have oddY:∃y:ℕ,Odd y ∧ Y=2^U.card*y := by
    refine ⟨∏p∈U,h p,?_,?_⟩
    · exact Nat.coprime_two_right.mp (Nat.Coprime.prod_left (fun p m => Nat.coprime_two_right.mpr (each p m).1))
    · change (∏p∈U,(1+p^n.factorization p))=_
      rw [prod_congr rfl (fun p m => (each p m).2),prod_mul_distrib,prod_const]
  have cop:D.Coprime M:=by
    apply Nat.Coprime.prod_left
    intro p m; exact ((Nat.prime_of_mem_primeFactors (subR m)).coprime_iff_not_dvd.mpr (mem_filter.mp m).2).pow_left _
  have size:Q≤Y:=prod_le_prod' (fun p _ => Nat.le_add_left _ _)
  have isub:insert 2 U⊆n.primeFactors:=insert_subset two subU
  have div:=prod_dvd_prod_of_subset _ _ (fun p:ℕ => 1+p^n.factorization p) isub
  rw [prod_insert out,prod_eq_two_mul unit] at div
  change M*Y∣2*n at div
  have rem:W\U=R:=by ext p; simp [W,U,R]; tauto
  let f:=fun p:ℕ => p^n.factorization p
  have sw:=prod_sdiff (f:=f) (show U⊆W from filter_subset _ _)
  rw [rem] at sw
  have sh:=prod_sdiff (f:=f) inc
  have sn:=mul_prod_erase n.primeFactors f two
  rw [show (∏p∈n.primeFactors,f p)=n from prod_primeFactors_pow_self unit.2.ne'] at sn
  change D*Q=∏p∈W,f p at sw
  change (∏p∈W,f p)*(∏p∈T,p^n.factorization p)=_ at sh
  rw [block,←sw] at sh
  change 2^a*(∏p∈n.primeFactors.erase 2,f p)=n at sn
  rw [←sh] at sn
  have exp:2*n=2^(a+1)*(c*Q*D):=by rw [←sn,pow_succ]; ring
  rw [exp] at div
  have b:=odd_account m_odd cp dp qp size cop oddY div
  have g:=gcd_product D U (fun q:ℕ =>1+q^n.factorization q)
  have gp:0<∏q∈U,D.gcd (1+q^n.factorization q):=prod_pos (fun q _ => Nat.gcd_pos_of_pos_left _ dp)
  exact b.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd gp g))

private theorem sparse {U:Finset ℕ} {a:ℕ} (ap:0<a)
    (inc:U⊆(1+2^a).primeFactors) (d:ℕ) : d*U.card≤a+d*2^d := by
  let S:=U.filter (·<2^d)
  let L:=U\S
  have ss:S⊆range (2^d):=fun _ m => mem_range.mpr (mem_filter.mp m).2
  have sc:S.card≤2^d:=by simpa using card_le_card ss
  have big (p:ℕ) (m:p∈L):2^d≤p:=by
    by_contra! small
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,small⟩)
  have sub:L⊆(1+2^a).primeFactors:=sdiff_subset.trans inc
  have dvd: (∏p∈L,p)∣1+2^a:=(prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _)
  have le:2^(d*L.card)≤1+2^a:=calc
    _ = ∏_p∈L,2^d := by rw [prod_const,pow_mul]
    _ ≤ ∏p∈L,p := prod_le_prod' big
    _ ≤ _ := Nat.le_of_dvd (by positivity) dvd
  have gap:1+2^a<2^(a+1):=by rw [pow_succ]; have :=Nat.one_lt_two_pow ap.ne'; omega
  have cnt: d*L.card≤a:=by have :=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (le.trans_lt gap); omega
  have total:=card_sdiff_add_card_eq_card (show S⊆U from filter_subset _ _)
  change L.card+S.card=U.card at total
  rw [←total,Nat.mul_add]
  exact Nat.add_le_add cnt (Nat.mul_le_mul_left _ sc)

/-- A single estimate for one prime source, with uniform constants, suffices. -/
private theorem capped {a c k L:ℕ} (ap:0<a) (U:Finset ℕ) (G:ℕ→ℕ)
    (inc:U⊆(1+2^a).primeFactors)
    (mass:1+2^a≤2^U.card*c*∏q∈U,G q)
    (gain:∀q∈U,(G q)^(k+1)≤2^L*(q^(1+2^a).factorization q)^k) :
    let h:=k+1+L
    a ≤ 2*((k+1)*c+k) + (2*h)*2^(2*h) := by
  intro h
  let M:=1+2^a
  let s:=U.card
  let Q:=∏q∈U,q^M.factorization q
  let Z:=∏q∈U,G q
  have qp:Q∣M:=by
    have v:=prod_dvd_prod_of_subset _ _ (fun q:ℕ=>q^M.factorization q) inc
    exact v.trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (by dsimp [M]; positivity : M≠0)).symm)
  have qle:Q≤2^(a+1):=by
    apply (Nat.le_of_dvd (by dsimp [M]; positivity) qp).trans
    dsimp [M]; rw [pow_succ]
    have :0<2^a:=by positivity
    omega
  have gp:Z^(k+1)≤(2^L)^s*Q^k:=calc
    _ = ∏q∈U,(G q)^(k+1) := (prod_pow _ _ _).symm
    _ ≤ ∏q∈U,2^L*(q^M.factorization q)^k :=prod_le_prod' gain
    _ = _ := by rw [prod_mul_distrib,prod_const,prod_pow]
  have cp:c≤2^c:=Nat.lt_two_pow_self.le
  have base:2^a≤2^s*c*Z:=(Nat.le_add_left _ _).trans mass
  have powBound: (2^a)^(k+1) ≤ ((2^s)^(k+1)*(2^c)^(k+1))*((2^L)^s*(2^(a+1))^k):=by
    have e:=Nat.pow_le_pow_left base (k+1)
    rw [mul_pow,mul_pow] at e
    exact e.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cp _)) (gp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qle _))))
  simp only [←pow_mul,←pow_add] at powBound
  have exp:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powBound
  have alg:s*(k+1)+c*(k+1)+(L*s+(a+1)*k)=a*k+h*s+((k+1)*c+k):=by dsimp [h]; ring
  rw [alg,Nat.mul_add,Nat.mul_one] at exp
  have sp:=sparse ap inc (2*h)
  change (2*h)*s≤_ at sp
  have mul:2*h*s=2*(h*s):=by ring
  rw [mul] at sp
  omega

/-- Synchronize two independently chosen exponents of power saving. -/
private theorem widen {g p k L:ℕ} (pp:0<p) (gain:g^(k+1)≤2^L*p^k) (r:ℕ) :
    g^(k*r+k+r+1) ≤ 2^(L*(r+1))*p^(k*r+k+r) := by
  have strong:=Nat.pow_le_pow_left gain (r+1)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at strong
  have e:(k+1)*(r+1)=k*r+k+r+1:=by ring
  rw [e] at strong
  apply strong.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right pp
  rw [Nat.mul_add,Nat.mul_one]; omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1.H3 := by
  intro simple repeated
  suffices bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3.H2 from (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1.necessary bound).2.2
  intro T minimal c
  obtain ⟨i,X,hs⟩:=simple T minimal c
  obtain ⟨j,Y,hr⟩:=repeated T minimal c
  let k:=i*j+i+j
  let L:=max (X*(j+1)) (Y*(i+1))
  let h:=k+1+L
  refine ⟨2*((k+1)*c+k)+(2*h)*2^(2*h),?_⟩
  intro n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
  let a:=n.factorization 2
  let M:=1+2^a
  let W:=n.primeFactors.erase 2 \ T
  let U:=W.filter (fun q=>q∣M)
  let R:=W.filter (fun p=>¬p∣M)
  let D:=∏p∈R,p^n.factorization p
  let G:=fun q:ℕ => D.gcd (1+q^n.factorization q)
  have inc:T⊆n.primeFactors.erase 2:=by
    intro p m
    obtain ⟨pr,ne,d⟩:=(spec p).mp (sub m)
    exact mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : (2:ℕ)≠0)).trans d,u.2.ne'⟩⟩
  have aeq:a=padicValNat 2 n:=Nat.factorization_def n Nat.prime_two
  have ap:0<a:=aeq ▸ (by decide : 0<48).trans_le lo
  have ev:Even a:=by obtain ⟨s,e⟩:=d4; exact ⟨2*s,by rw [aeq,e]; ring⟩
  have mass:=source_mass u T inc bl ap ev
  change M≤2^U.card*c*∏q∈U,G q at mass
  have inside:U⊆M.primeFactors:=by
    intro q m
    obtain ⟨w,hit⟩:=mem_filter.mp m
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_sdiff.mp w).1).2,hit,by dsimp [M]; positivity⟩
  have one:=hs n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
  have many:=hr n u nsq S spec ad thin d4 d3 d5 d7 d19 res d16 r64 d31 white d223 d607 lo thick sub bl
  have gain (q:ℕ) (m:q∈U) : (G q)^(k+1) ≤2^L*(q^M.factorization q)^k := by
    obtain ⟨w,hit⟩:=mem_filter.mp m
    have qp:0<q^M.factorization q:=pow_pos (Nat.prime_of_mem_primeFactors (inside m)).pos _
    by_cases eq:n.factorization q=1
    · have g:=(one q w hit eq)
      change (G q)^(i+1)≤2^X*(q^M.factorization q)^i at g
      exact (widen qp g j).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left _ _)))
    · have g:=many q w hit eq
      change (G q)^(j+1)≤2^Y*(q^M.factorization q)^j at g
      have b:=widen qp g i
      have eqk:j*i+j+i=k:=by dsimp [k]; ring
      rw [eqk] at b
      exact b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right _ _)))
  rw [←aeq]
  exact capped ap U G inside mass gain

end Proof
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R3_H2_R1_H3_R1
