import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1

/-! A simple Fermat factor of a binary prime power gives a common root of
minus one with each odd supplier. Removing the greatest common exponent
gives a unique odd coordinate. Its explicit lifts test the entire incoming
valuation. When all repeated suppliers contribute just once, the remaining
valuation either gives a cardinality bound or forces a large simple donor.
The setting is the unitary-perfect identity of M. V. Subbarao and L. J. Warren.
The finite-field and lifting arguments use the primitive-root, Fermat and
odd-prime lifting-the-exponent results in mathlib. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1

open Finset
open scoped Classical

/-- Roots of minus one of dyadic degree form one orbit of odd powers.
The coordinate is selected modulo z, before any higher-order lift. -/
theorem dyadic_coordinate {z X Y s : ℕ} (pz : z.Prime) (z2 : z ≠ 2)
    (hx : z ∣ X^(2^s)+1) (hy : z ∣ Y^(2^s)+1) :
    ∃ j < 2*2^s, Odd j ∧ Y ≡ X^j [MOD z] ∧
      ∀ i < 2*2^s, Y ≡ X^i [MOD z] → i=j := by
  have : Fact z.Prime := ⟨pz⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have two : (2 : ZMod z) ≠ 0 := by
    intro h
    exact z2 ((Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h)))
  have ne : (-1 : ZMod z) ≠ 1 := fun h => two (by linear_combination -h)
  have root (u : ℕ) (hu : z ∣ u^(2^s)+1) : (u : ZMod z)^(2^s) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hu
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have square (u : ℕ) (hu : z ∣ u^(2^s)+1) : (u : ZMod z)^(2^(s+1)) = 1 := by
    rw [pow_succ,pow_mul,root u hu]; norm_num
  have ord : orderOf (X : ZMod z) = 2^(s+1) :=
    orderOf_eq_prime_pow (fun eq => ne ((root X hx).symm.trans eq)) (square X hx)
  have prim : IsPrimitiveRoot (X : ZMod z) (2^(s+1)) := IsPrimitiveRoot.iff_orderOf.mpr ord
  obtain ⟨j,hj,same⟩ := prim.eq_pow_of_pow_eq_one (square Y hy)
  have bound : 2^(s+1)=2*2^s := by rw [pow_succ,Nat.mul_comm]
  have odd : Odd j := (neg_one_pow_eq_neg_one_iff_odd ne).mp (by
    calc (-1 : ZMod z)^j = ((X:ZMod z)^(2^s))^j := by rw [root X hx]
         _ = ((X:ZMod z)^j)^(2^s) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
         _ = -1 := by rw [same,root Y hy])
  refine ⟨j,bound ▸ hj,odd,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_,?_⟩
  · simpa only [Nat.cast_pow] using same.symm
  · intro i hi heq
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq
    push_cast at eq
    exact prim.pow_inj (bound.symm ▸ hi) hj (eq.symm.trans same.symm)

/-- The greatest common exponent is dyadic and removing it from the two
exponents preserves both integer powers. -/
theorem common_dyadic_degree {a g p : ℕ} (pure : ordCompl[2] a = 1) :
    let b := Nat.gcd a g
    let X := 2 ^ (a/b)
    let Y := p ^ (g/b)
    (∃ s : ℕ, b=2^s) ∧ X^b=2^a ∧ Y^b=p^g := by
  dsimp only
  have da := Nat.gcd_dvd_left a g
  have dg := Nat.gcd_dvd_right a g
  obtain ⟨s,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    ((LTS1052S4E.power_two_exponent pure) ▸ da : Nat.gcd a g ∣ 2^a.factorization 2)
  exact ⟨⟨s,eq⟩,by rw [←pow_mul,Nat.div_mul_cancel da],by rw [←pow_mul,Nat.div_mul_cancel dg]⟩

private theorem fermat_lift_cancel_lt {z u v b k : ℕ} (pz : z.Prime) (zo : Odd z)
    (bp : 0 < b) (zb : ¬z ∣ b) (uv : u < v) (base : Nat.ModEq z u v)
    (unit : ¬z ∣ v) (level : Nat.ModEq (z^k) (u^b) (v^b)) : Nat.ModEq (z^k) u v := by
  have : Fact z.Prime := ⟨pz⟩
  have lt := Nat.pow_lt_pow_left uv bp.ne'
  have val := padicValNat.pow_sub_pow zo uv ((Nat.modEq_iff_dvd' uv.le).mp base) unit bp.ne'
  simp only [← Nat.factorization_def _ pz,Nat.factorization_eq_zero_of_not_dvd zb,add_zero] at val
  have high := (pz.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt lt)).mp
    ((Nat.modEq_iff_dvd' lt.le).mp level)
  apply (Nat.modEq_iff_dvd' uv.le).mpr
  exact (pz.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt uv)).mpr (val ▸ high)

/-- The lift at level `h+1` is determined by the residue at `z`. Its explicit
representative itself has valuation exactly `h+1` after applying `T^b+1`. -/
theorem fermat_marker_lift {X Y b z j : ℕ} (pz : z.Prime) (zo : Odd z)
    (bp : 0 < b) (zb : ¬z ∣ b) (jp : 0 < j) (jz : j < z) (jo : Odd j)
    (seed : (X^b+1).factorization z=1) (start : Nat.ModEq z (X^j) Y) (h : ℕ) :
    ((X^(j*z^h))^b+1).factorization z=h+1 ∧
      (z^(h+1) ∣ Y^b+1 ↔ Nat.ModEq (z^(h+1)) Y (X^(j*z^h))) := by
  have : Fact z.Prime := ⟨pz⟩
  have zseed : z ∣ X^b+1 := Nat.dvd_of_factorization_pos (by omega)
  have unitb : ¬z ∣ X^b := fun d => pz.not_dvd_one ((Nat.dvd_add_iff_right d).mpr zseed)
  have unitX : ¬z ∣ X := fun d => unitb (d.trans (dvd_pow_self X bp.ne'))
  have unitM : ¬z ∣ X^(j*z^h) := fun d => unitX (pz.dvd_of_dvd_pow d)
  have oj : Odd (j*z^h) := jo.mul (zo.pow)
  have junit : ¬z ∣ j := fun d => (Nat.not_le_of_lt jz) (Nat.le_of_dvd jp d)
  have prec := padicValNat.pow_add_pow zo zseed unitb oj
  rw [one_pow,← Nat.factorization_def _ pz,← Nat.factorization_def _ pz,
    ← Nat.factorization_def _ pz,seed,Nat.factorization_mul jp.ne' (pow_ne_zero _ pz.ne_zero),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd junit,Nat.factorization_pow_self pz,zero_add] at prec
  have exactVal : ((X^(j*z^h))^b+1).factorization z=h+1 := by
    rw [←pow_mul,Nat.mul_comm (j*z^h) b,pow_mul,prec,Nat.add_comm]
  have marker : z^(h+1) ∣ (X^(j*z^h))^b+1 :=
    (pz.pow_dvd_iff_le_factorization (by positivity)).mpr exactVal.ge
  have residue : Nat.ModEq z (X^(j*z^h)) (X^j) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    rw [pow_mul,ZMod.pow_card_pow]
  have base : Nat.ModEq z Y (X^(j*z^h)) := (residue.trans start).symm
  have unitY : ¬z ∣ Y := fun d => unitM ((base.dvd_iff (dvd_refl z)).mp d)
  have markZero : Nat.ModEq (z^(h+1)) ((X^(j*z^h))^b+1) 0 := Nat.modEq_zero_iff_dvd.mpr marker
  refine ⟨exactVal,?_,?_⟩
  · intro dvd
    have equality := (Nat.modEq_zero_iff_dvd.mpr dvd).trans markZero.symm
    have power : Nat.ModEq (z^(h+1)) (Y^b) ((X^(j*z^h))^b) :=
      Nat.ModEq.add_right_cancel' 1 equality
    rcases lt_trichotomy Y (X^(j*z^h)) with lt|eq|gt
    · exact fermat_lift_cancel_lt pz zo bp zb lt base unitM power
    · exact eq ▸ Nat.ModEq.refl _
    · exact (fermat_lift_cancel_lt pz zo bp zb gt base.symm unitY power.symm).symm
  · intro eq
    exact Nat.modEq_zero_iff_dvd.mp (((eq.pow b).add_right 1).trans markZero)

/-- The valuation of the incoming odd prime power is the exact number of
successive marker congruences satisfied by its reduced base. At precision
two every deep donor separates from its unlifted representative. -/
theorem fermat_supplier_chart {a g p z : ℕ} (pz : z.Prime) (zmin : 137≤z)
    (pure : ordCompl[2] a=1) (apos : 0<a) (room : 2*a+1≤z)
    (seed : (2^a+1).factorization z=1) (edge : z ∣ 1+p^g) :
    let b := Nat.gcd a g
    let X := 2^(a/b)
    let Y := p^(g/b)
    let w := (1+p^g).factorization z
    ∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧
      (∀ i < 2*b, Y ≡ X^i [MOD z] → i=j) ∧
      (∀ h : ℕ, ((X^(j*z^h))^b+1).factorization z=h+1 ∧
        (h+1≤w ↔ Y ≡ X^(j*z^h) [MOD z^(h+1)])) ∧
      (2≤w → ¬Y ≡ X^j [MOD z^2]) := by
  dsimp only
  let b := Nat.gcd a g
  let X := 2^(a/b)
  let Y := p^(g/b)
  obtain ⟨⟨s,bs⟩,bx,by'⟩ := common_dyadic_degree (p:=p) (g:=g) pure
  change b=2^s at bs
  change X^b=2^a at bx
  change Y^b=p^g at by'
  have sx : (X^b+1).factorization z=1 := by rw [bx,seed]
  have dx : z ∣ X^b+1 := (pz.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr sx.ge
  have dy : z ∣ Y^b+1 := by rwa [by',Nat.add_comm]
  obtain ⟨j,jlim,odd,atOne,uniq⟩ := dyadic_coordinate pz (by omega) (bs ▸ dx) (bs ▸ dy)
  rw [←bs] at jlim uniq
  have bp : 0<b := bs ▸ pow_pos (by decide) _
  have ble : b≤a := Nat.le_of_dvd apos (Nat.gcd_dvd_left a g)
  have bsmall : b<z := by omega
  have away : ¬z∣b := fun d => (not_le_of_gt bsmall) (Nat.le_of_dvd bp d)
  have posj : 0<j := by obtain ⟨t,ht⟩ := odd; omega
  have zodd := pz.odd_of_ne_two (by omega)
  have levels := fermat_marker_lift pz zodd bp away posj (show j<z by omega) odd sx atOne.symm
  have original : 1+p^g=Y^b+1 := by rw [by',Nat.add_comm]
  refine ⟨j,jlim,odd,atOne,uniq,?_,?_⟩
  · intro h
    obtain ⟨val,criterion⟩ := levels h
    refine ⟨val,?_⟩
    rw [original,←pz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)]
    exact criterion
  · intro deep flat
    rw [original] at deep
    have dv := (pz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr deep
    have trans : z^2 ∣ (X^j)^b+1 :=
      (((flat.pow b).add_right 1).dvd_iff (dvd_refl (z^2))).mp dv
    have val := (levels 0).1
    simp only [pow_zero,mul_one,zero_add] at val
    have bad := (pz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp trans
    exact (by decide : ¬2≤1) (bad.trans val.le)

/-- The parity of the transferred z-adic valuation controls the least
possible size of a simple donor. At odd valuation the multiplier two
would make the donor divisible by three. -/
private theorem fermat_simple_donor_floor {q z : ℕ} (qp : q.Prime) (q2 : q≠2)
    (zp : z.Prime) (large : 137≤z) (modz : z%24=17)
    (hit : z ∣ q+1) :
    let v := (q+1).factorization z
    2*z^v ≤ q+1 ∧ (Odd v → 4*z^v ≤ q+1) := by
  intro v
  let Z := z^v
  have vp : 0<v := (zp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hit
  have zodd := zp.odd_of_ne_two (by omega)
  have zo : Odd Z := zodd.pow
  have dq : 2 ∣ q+1 := by
    obtain ⟨j,eq⟩ := qp.odd_of_ne_two q2
    exact ⟨j+1,by omega⟩
  have qz : Z ∣ q+1 := Nat.ordProj_dvd _ _
  have double : 2*Z ∣ q+1 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr zo.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd dq qz
  refine ⟨Nat.le_of_dvd (Nat.succ_pos _) double,?_⟩
  intro ov
  obtain ⟨k,eq⟩ := double
  have kp : 0<k := by
    by_contra! bad
    rw [Nat.le_zero.mp bad,mul_zero] at eq
    omega
  have largeZ : z≤Z := Nat.le_self_pow vp.ne' z
  have second : 2≤k := by
    by_contra! low
    have k1 : k=1 := by omega
    rw [k1,mul_one] at eq
    have mod3 : z ≡ 2 [MOD 3] := by change z%3=2; omega
    have square : z^2 ≡ 1 [MOD 3] := (mod3.pow 2).trans (by decide)
    obtain ⟨j,ej⟩ := ov
    have ev : v=2*j+1 := by omega
    have zres : Z%3=2 := by
      have qq := (square.pow j).mul mod3
      simpa only [Z,ev,pow_succ z (2*j),pow_mul,one_pow,one_mul,Nat.ModEq] using qq
    have dv : 3 ∣ q := by omega
    have qe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dv
    omega
  have mulbound := Nat.mul_le_mul_left (2*Z) second
  change 4*Z≤q+1
  rw [eq]
  nlinarith only [mulbound]

/-- If every repeated parent contributes at most once to the Fermat root,
its exact remaining demand is the sum of the simple-donor valuations. -/
theorem shallow_supplier_budget {n z : ℕ} {S : Finset ℕ} (hn : n≠0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (hzS : z∈S)
    (zp : z.Prime) (large : 137≤z) (modz : z%24=17)
    (feven : Even (n.factorization z))
    (ledger : n.factorization z =
      1+∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z)
    (paid : ∃ p ∈ S, p≠z ∧ z ∣ 1+p^n.factorization p)
    (shallow : ∀ p ∈ S, (1+p^n.factorization p).factorization z≤1) :
    let R := S.filter (fun p => z ∣ 1+p^n.factorization p)
    let T := (n.primeFactors.erase 2).filter (fun p => p∉S ∧ z ∣ 1+p^n.factorization p)
    R.Nonempty ∧ z∉R ∧ R.card+1≤S.card ∧
    n.factorization z=1+R.card+∑ q ∈ T,(q+1).factorization z ∧
    (∀ q ∈ T, q.Prime ∧ q≠2 ∧ n.factorization q=1 ∧ 0<(q+1).factorization z) ∧
    (T=∅ → n.factorization z ≤ S.card ∧ Odd R.card) ∧
    (T.Nonempty → ∃ q ∈ T,
      n.factorization z-1-R.card ≤ T.card*(q+1).factorization z ∧
      2*z^((q+1).factorization z) ≤ q+1 ∧
      (Odd ((q+1).factorization z) → 4*z^((q+1).factorization z) ≤ q+1)) := by
  classical
  intro R T
  let P := n.primeFactors.erase 2
  let F := fun q : ℕ => (1+q^n.factorization q).factorization z
  have sub : S ⊆ P := by
    intro q qs
    obtain ⟨prime,odd,sq⟩ := (hS q).mp qs
    exact Finset.mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr
      ⟨prime,(dvd_pow_self q (by decide : 2≠0)).trans sq,hn⟩⟩
  obtain ⟨parent,hpS,_,transfer⟩ := paid
  have neR : R.Nonempty := ⟨parent,Finset.mem_filter.mpr ⟨hpS,transfer⟩⟩
  have noSelf : z∉R := by
    intro inR
    have hit := (Finset.mem_filter.mp inR).2
    have exp := zp.factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (sub hzS)))
    exact zp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z exp.ne')).mp
      (by simpa only [Nat.add_comm 1] using hit))
  have erase : R ⊆ S.erase z := fun q h => Finset.mem_erase.mpr
    ⟨fun eq => noSelf (eq ▸ h),(Finset.mem_filter.mp h).1⟩
  have card : R.card+1 ≤ S.card := by
    have := Finset.card_le_card erase
    have := Finset.card_erase_add_one hzS
    omega
  have simple {q:ℕ} (qt:q∈T) :
      q.Prime ∧ q≠2 ∧ n.factorization q=1 ∧ 0<(q+1).factorization z := by
    obtain ⟨qP,ns,hit⟩ := Finset.mem_filter.mp qt
    obtain ⟨q2,qN⟩ := Finset.mem_erase.mp qP
    have qp := Nat.prime_of_mem_primeFactors qN
    have pos := qp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors qN)
    have lt : ¬2≤n.factorization q := fun hi =>
      ns ((hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn).mpr hi⟩)
    have eq : n.factorization q=1 := by omega
    have qz : z ∣ q+1 := by simpa only [eq,pow_one,Nat.add_comm 1] using hit
    exact ⟨qp,q2,eq,(zp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp qz⟩
  have inP : R∪T ⊆ P := by
    intro q h
    rcases Finset.mem_union.mp h with hr|ht
    · exact sub (Finset.mem_filter.mp hr).1
    · exact (Finset.mem_filter.mp ht).1
  have dis : Disjoint R T := Finset.disjoint_left.mpr (fun q qr qt =>
    (Finset.mem_filter.mp qt).2.1 (Finset.mem_filter.mp qr).1)
  have support : (∑ q ∈ R∪T,F q) = ∑ q ∈ P,F q := by
    apply Finset.sum_subset inP
    intro q qp outside
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hit
    apply outside
    by_cases qs : q∈S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qs,hit⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨qp,qs,hit⟩)
  have valR : (∑ q ∈ R,F q)=R.card := by
    calc _ = ∑ _q ∈ R,(1:ℕ) := by
           apply Finset.sum_congr rfl
           intro q qr
           obtain ⟨qs,hit⟩ := Finset.mem_filter.mp qr
           have lo := (zp.dvd_iff_one_le_factorization (by positivity : 1+q^n.factorization q≠0)).mp hit
           have hi := shallow q qs
           dsimp only [F]
           omega
         _ = _ := by simp
  have valT : (∑ q ∈ T,F q)=∑ q ∈ T,(q+1).factorization z := by
    apply Finset.sum_congr rfl
    intro q qt
    simp only [F,(simple qt).2.2.1,pow_one,Nat.add_comm 1]
  have budget : n.factorization z=1+R.card+∑ q ∈ T,(q+1).factorization z := by
    change n.factorization z=1+∑ q ∈ P,F q at ledger
    rw [←support,Finset.sum_union dis,valR,valT] at ledger
    omega
  refine ⟨neR,noSelf,card,budget,fun _ h => simple h,?_,?_⟩
  · intro empty
    rw [empty,Finset.sum_empty,add_zero] at budget
    obtain ⟨j,ej⟩ := feven
    exact ⟨by omega,⟨j-1,by omega⟩⟩
  · intro nt
    obtain ⟨q,qt,maxval⟩ := T.exists_max_image (fun q => (q+1).factorization z) nt
    have sum : (∑ s ∈ T,(s+1).factorization z) ≤ T.card*(q+1).factorization z := by
      calc _ ≤ ∑ _s ∈ T,(q+1).factorization z := Finset.sum_le_sum (fun s hs => maxval s hs)
           _ = _ := by simp
    obtain ⟨qp,q2,_,vpos⟩ := simple qt
    have hit := (zp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr vpos
    exact ⟨q,qt,(by omega),fermat_simple_donor_floor qp q2 zp large modz hit⟩

/-- A repeated supplier reaches the lifted residue modulo the square and fits the full precision profile. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let F := fun r : ℕ => 1+r^n.factorization r
    4≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    a+1=∑ p∈n.primeFactors.erase 2,(F p).factorization 2 → 64≤a →
    (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
    ∀ z∈S, z.Prime → 137≤z → z%24=17 → z∣2^a+1 → 2*a∣z-1 →
    Even (n.factorization z) → (F z).factorization 2=1 → 2*a+1≤z →
    n.factorization z=1+∑ p∈n.primeFactors.erase 2,(F p).factorization z →
    (2^a+1).factorization z=1 →
    ∀ p∈S, p≠z →
    let g := n.factorization p
    let b := Nat.gcd a g
    let X := 2^(a/b)
    let Y := p^(g/b)
    let w := (F p).factorization z
    2≤w → w<n.factorization z → 4≤n.factorization z →
    (∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧
      (∀ i < 2*b, Y ≡ X^i [MOD z] → i=j) ∧
      (∀ h : ℕ, ((X^(j*z^h))^b+1).factorization z=h+1 ∧
        (h+1≤w ↔ Y ≡ X^(j*z^h) [MOD z^(h+1)])) ∧ ¬Y ≡ X^j [MOD z^2]) → a≤A

/-- All suppliers are repeated and shallow. Their distinct count determines the target exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let F := fun r : ℕ => 1+r^n.factorization r
    4≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    a+1=∑ p∈n.primeFactors.erase 2,(F p).factorization 2 → 64≤a →
    (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
    ∀ z∈S, z.Prime → 137≤z → z%24=17 → z∣2^a+1 → 2*a∣z-1 →
    Even (n.factorization z) → (F z).factorization 2=1 → 2*a+1≤z →
    n.factorization z=1+∑ p∈n.primeFactors.erase 2,(F p).factorization z →
    (2^a+1).factorization z=1 →
    let R := S.filter (fun p => z ∣ F p)
    let T := (n.primeFactors.erase 2).filter (fun q => q∉S ∧ z ∣ F q)
    R.Nonempty → z∉R → R.card+1≤S.card →
    (∀ p∈R, let b := Nat.gcd a (n.factorization p)
        let X := 2^(a/b)
        let Y := p^(n.factorization p/b)
        ∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧ ¬Y ≡ X^(j*z) [MOD z^2]) →
    T=∅ → n.factorization z=1+R.card → Odd R.card → n.factorization z≤S.card → a≤A

/-- Shallow repeated suppliers leave an exact deficit carried by simple primes. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let F := fun r : ℕ => 1+r^n.factorization r
    4≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    a+1=∑ p∈n.primeFactors.erase 2,(F p).factorization 2 → 64≤a →
    (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
    ∀ z∈S, z.Prime → 137≤z → z%24=17 → z∣2^a+1 → 2*a∣z-1 →
    Even (n.factorization z) → (F z).factorization 2=1 → 2*a+1≤z →
    n.factorization z=1+∑ p∈n.primeFactors.erase 2,(F p).factorization z →
    (2^a+1).factorization z=1 →
    let R := S.filter (fun p => z ∣ F p)
    let T := (n.primeFactors.erase 2).filter (fun q => q∉S ∧ z ∣ F q)
    R.Nonempty → z∉R → R.card+1≤S.card →
    (∀ p∈R, let b := Nat.gcd a (n.factorization p)
        let X := 2^(a/b)
        let Y := p^(n.factorization p/b)
        ∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧ ¬Y ≡ X^(j*z) [MOD z^2]) →
    T.Nonempty → n.factorization z=1+R.card+∑ q∈T,(q+1).factorization z →
    (∀ q∈T, q.Prime ∧ q≠2 ∧ n.factorization q=1 ∧ 0<(q+1).factorization z) →
    (∃ q∈T, n.factorization z-1-R.card ≤ T.card*(q+1).factorization z ∧
      2*z^((q+1).factorization z)≤q+1 ∧ (Odd ((q+1).factorization z) → 4*z^((q+1).factorization z)≤q+1)) → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1.H2 := by
  classical
  rintro ⟨A,boundA⟩ ⟨B,boundB⟩ ⟨C,boundC⟩
  refine ⟨max A (max B C),?_⟩
  rintro n hn ns S exactS minS prodS a4 four pure three binary a64 strong
    ⟨z,zS,pz,zmin,modz,seedD,period,evenZ,parityZ,room,full,once,paid⟩
  let a := padicValNat 2 n
  let F := fun r : ℕ => 1+r^n.factorization r
  let R := S.filter (fun p => z ∣ F p)
  let T := (n.primeFactors.erase 2).filter (fun q => q∉S ∧ z ∣ F q)
  have ledger : n.factorization z = 1+∑ p∈n.primeFactors.erase 2,(F p).factorization z := by
    rwa [once] at full
  have chart {p : ℕ} (edge : z ∣ F p) :=
    fermat_supplier_chart (a:=a) pz zmin pure (by dsimp only [a]; omega) room once edge
  by_cases deep : ∃ p∈S, 2≤(F p).factorization z
  · obtain ⟨p,pS,high⟩ := deep
    have pos (r : ℕ) : F r ≠ 0 := by dsimp only [F]; positivity
    have hit : z ∣ F p := (pz.dvd_iff_one_le_factorization (pos p)).mpr (by omega)
    obtain ⟨pp,p2,psq⟩ := (exactS p).mp pS
    have pn : p∈n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans psq,hn.2.ne'⟩
    have different : p≠z := by
      rintro rfl
      have exp := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
      exact pp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p exp.ne')).mp hit)
    have included : p∈n.primeFactors.erase 2 := mem_erase.mpr ⟨p2,pn⟩
    have one : (F p).factorization z ≤ ∑ q∈n.primeFactors.erase 2,(F q).factorization z :=
      single_le_sum (fun q _ => Nat.zero_le ((F q).factorization z)) included
    have below : (F p).factorization z < n.factorization z := by omega
    obtain ⟨k,ek⟩ := evenZ
    have fourZ : 4≤n.factorization z := by omega
    have bound := boundA n hn ns S exactS minS prodS a4 four pure three binary a64 strong
      z zS pz zmin modz seedD period ⟨k,ek⟩ parityZ room ledger once p pS different high below fourZ
    obtain ⟨j,jlim,odd,atOne,uniq,levels,flat⟩ := chart hit
    exact (bound ⟨j,jlim,odd,atOne,uniq,levels,flat high⟩).trans (le_max_left _ _)
  · have shallow (p : ℕ) (pS : p∈S) : (F p).factorization z≤1 := by
      by_contra! high
      exact deep ⟨p,pS,high⟩
    obtain ⟨nonempty,notSelf,card,identity,simple,closed,mixed⟩ :=
      shallow_supplier_budget hn.2.ne' exactS zS pz zmin modz evenZ ledger paid shallow
    have surface (p : ℕ) (pr : p∈R) :
        let b := Nat.gcd a (n.factorization p)
        let X := 2^(a/b)
        let Y := p^(n.factorization p/b)
        ∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧ ¬Y ≡ X^(j*z) [MOD z^2] := by
      obtain ⟨pS,hit⟩ := mem_filter.mp pr
      obtain ⟨j,jlim,odd,atOne,_,levels,_⟩ := chart hit
      refine ⟨j,jlim,odd,atOne,?_⟩
      have low := shallow p pS
      have next := (levels 1).2
      simp only [pow_one] at next
      intro lift
      have bad := next.mpr lift
      change 2≤(F p).factorization z at bad
      omega
    by_cases empty : T=∅
    · obtain ⟨cap,odd⟩ := closed empty
      change n.factorization z=1+R.card+∑ q∈T,(q+1).factorization z at identity
      rw [empty,sum_empty,add_zero] at identity
      have bound := boundB n hn ns S exactS minS prodS a4 four pure three binary a64 strong
        z zS pz zmin modz seedD period evenZ parityZ room ledger once nonempty notSelf card surface
        empty identity odd cap
      exact bound.trans ((le_max_left B C).trans (le_max_right _ _))
    · have existsT := Finset.nonempty_iff_ne_empty.mpr empty
      have bound := boundC n hn ns S exactS minS prodS a4 four pure three binary a64 strong
        z zS pz zmin modz seedD period evenZ parityZ room ledger once nonempty notSelf card surface
        existsT identity simple (mixed existsT)
      exact bound.trans ((le_max_right B C).trans (le_max_right _ _))

/-- Each of the three bounds is a restriction of the original when a
uniform bound is available, including the shallow cases with many donors. -/
theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨A,bound⟩ := parent
  refine ⟨⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩
  all_goals
    intro n hn ns S exactS minS prodS
    dsimp only
    intro a4 four pure three binary a64 strong z zS pz zmin modz seedD period evenZ parityZ room ledger once
    have finish (edge : ∃ p∈S, p≠z ∧ z ∣ 1+p^n.factorization p) :=
      bound n hn ns S exactS minS prodS a4 four pure three binary a64 strong
        ⟨z,zS,pz,zmin,modz,seedD,period,evenZ,parityZ,room,by rw [once]; exact ledger,once,edge⟩
  · intro p pS different high _ _ _
    apply finish ⟨p,pS,different,?_⟩
    exact (pz.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
  all_goals
    intro neR notSelf
    obtain ⟨p,hp⟩ := neR
    have different : p≠z := fun h => notSelf (h ▸ hp)
    obtain ⟨pS,hit⟩ := mem_filter.mp hp
    intros
    exact finish ⟨p,pS,different,hit⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1
