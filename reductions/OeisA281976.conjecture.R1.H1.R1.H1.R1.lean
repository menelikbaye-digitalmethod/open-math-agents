import OMAReductions.R_OeisA281976_conjecture_R1_H1_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
For n up to 24^4, shifting a bit vector of sums of two squares by 55 admissible
offsets gives a complete certificate. Above that bound take three t=0 candidates
with a=D,2D,4D. Their residuals are all 1 mod 4. Each failed residual has at
least two distinct primes 3 mod 4 of odd valuation. The prime 3 is excluded by
choosing D=6 or 2 according to n mod 3. The factorizations of the three
differences show the primes are distinct across all three residuals as well.
The original parametrization and first three offset tests are due to @AlfredMelson.
-/
namespace OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1

theorem decode {α : Type} {f : α → ℕ} {B n : ℕ} {l : List α}
    (h : (l.foldr (fun a v => (B <<< f a) ||| v) 0).testBit n=true) :
    ∃ a ∈ l, f a ≤ n ∧ B.testBit (n-f a)=true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit | tail
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hit
      exact ⟨a,List.mem_cons_self,of_decide_eq_true hit.1,hit.2⟩
    · obtain ⟨b,hb,hl,hr⟩ := ih tail
      exact ⟨b,List.mem_cons_of_mem _ hb,hl,hr⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem small (n : ℕ) (hn : n≤331776) :
    ∃ a t : ℕ, 6 ∣ t*(a+t) ∧ let y := t*(a+t)/6
      a^4+y^2 ≤ n ∧ ∀ q ∈ (n-(a^4+y^2)).primeFactors, q%4=3 → Even (padicValNat q (n-(a^4+y^2))) := by
  let shifts := fun (l : List ℕ) (B : ℕ) => l.foldr (fun a v => (B <<< a^2) ||| v) 0
  let roots := List.range 577
  let squares := shifts roots 1
  let pairs := shifts roots squares
  let choices : List (ℕ×ℕ) := [(0, 0), (1, 5), (4, 14), (1, 9), (2, 6), (3, 18), (4, 6), (2, 0), (1, 14), (6, 6), (5, 22), (8, 4), (3, 6), (2, 18), (7, 2), (4, 32), (0, 6), (5, 1), (10, 12), (4, 8), (6, 18), (3, 3), (4, 12), (7, 11), (8, 0), (10, 2), (8, 30), (4, 0), (5, 6), (6, 12), (12, 12), (8, 10), (1, 2), (8, 16), (14, 0), (2, 4), (5, 4), (12, 0), (8, 24), (10, 36), (4, 20), (15, 18), (6, 0), (0, 12), (1, 0), (0, 24), (11, 27), (2, 10), (4, 36), (16, 0), (20, 18), (8, 40), (0, 36), (1, 3), (4, 44)]
  let weight := fun (v : ℕ×ℕ) => v.1^4+(v.2*(v.1+v.2)/6)^2
  let all := choices.foldr (fun v w => (pairs <<< weight v) ||| w) 0
  have hb : all &&& (2^331777-1) = 2^331777-1 := by decide +kernel
  have valid : ∀ v ∈ choices, 6∣v.2*(v.1+v.2) := by decide +kernel
  have bit := congrArg (fun B : ℕ => B.testBit n) hb
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,show n<331777 by omega, decide_true,
    Bool.and_true] at bit
  obtain ⟨⟨a,t⟩,hm,hl,h⟩ := decode (f:=weight) (l:=choices) (B:=pairs) bit
  let N := n-weight (a,t)
  change pairs.testBit N=true at h
  obtain ⟨d,_,hd,k⟩ := decode (f:=fun z : ℕ => z^2) (B:=squares) (l:=roots) h
  obtain ⟨c,_,hc,q⟩ := decode (f:=fun z : ℕ => z^2) (B:=1) (l:=roots) k
  rw [show (1:ℕ)=2^1-1 by decide,Nat.testBit_two_pow_sub_one] at q
  have := of_decide_eq_true q
  exact ⟨a,t,valid _ hm,hl,Nat.eq_sq_add_sq_iff.mp ⟨c,d,show N=c^2+d^2 by omega⟩⟩

theorem inert_pair (n : ℕ) (one : n%4=1)
    (bad : ¬∀ q ∈ n.primeFactors, q%4=3 → Even (padicValNat q n)) :
    ∃ q r : ℕ, q≠r ∧ (q∈n.primeFactors ∧ q%4=3 ∧ ¬Even (padicValNat q n)) ∧
      (r∈n.primeFactors ∧ r%4=3 ∧ ¬Even (padicValNat r n)) := by
  push Not at bad
  obtain ⟨q,hq,res,odd⟩ := bad
  let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  let v := padicValNat q n
  let U := n/q^v
  have dvd : q^v∣n := pow_padicValNat_dvd
  have decomp : U*q^v=n := Nat.div_mul_cancel dvd
  have unz : U≠0 := by intro e; simp [e] at decomp; omega
  have odd' : Odd v := Nat.not_even_iff_odd.mp odd
  obtain ⟨t,ht⟩ := odd'
  have qm : q ≡ 3 [MOD 4] := res
  have q2 : q^2 ≡ 1 [MOD 4] := (qm.pow 2).trans (by decide)
  have qv : q^v ≡ 3 [MOD 4] := by
    rw [ht,pow_succ,pow_mul]
    simpa using ((q2.pow t).mul qm)
  have Um : U%4=3 := by
    have eq := congrArg (·%4) decomp
    rw [Nat.mul_mod,one,show q^v%4=3 from qv] at eq
    omega
  have notSOS : ¬∃ x y : ℕ, U=x^2+y^2 := by
    rintro ⟨x,y,eq⟩
    have sq (z : ℕ) : z^2%4=0 ∨ z^2%4=1 := by
      have hi := Nat.mod_lt z (by decide : 0<4)
      rw [pow_two,Nat.mul_mod]
      interval_cases z%4 <;> decide
    rw [eq,Nat.add_mod] at Um
    rcases sq x with h|h <;> rcases sq y with g|g <;> omega
  rw [Nat.eq_sq_add_sq_iff] at notSOS
  push Not at notSOS
  obtain ⟨r,hr,rm,vr⟩ := notSOS
  let : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
  have qr : q ≠ r := by
    intro eq; subst r
    have v0 : padicValNat q U=0 := by simpa [U,v] using padicValNat.div_pow dvd
    exact vr (v0 ▸ Even.zero)
  have qnd : ¬r∣q := Nat.dvd_prime (Fact.out : q.Prime) |>.not.mpr (by
    push Not; exact ⟨(Fact.out : r.Prime).ne_one,Ne.symm qr⟩)
  have vcomp : padicValNat r n = padicValNat r U := by
    rw [←decomp,padicValNat.mul unz (pow_ne_zero _ (Fact.out : q.Prime).ne_zero),padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd qnd,mul_zero,add_zero]
  have rd : r∣n := decomp ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hr) _
  exact ⟨q,r,qr,⟨hq,res,odd⟩,⟨Nat.mem_primeFactors.mpr ⟨Fact.out,rd,by omega⟩,rm,vcomp ▸ vr⟩⟩

theorem grid : ∀ D ∈ [2,6], ∀ i : Fin 3,
    let X := (D*2^(i:ℕ))^4
    X ≤ 331776 ∧ X%4=0 ∧ X%3=(if D=2 then 1 else 0) ∧
    (∀ p∈X.primeFactors, p%4=3 → p=3) ∧
    ∀ j : Fin 3, i<j → X<(D*2^(j:ℕ))^4 ∧
      ∀ p∈((D*2^(j:ℕ))^4-X).primeFactors, p%4=3 → p=3 := by
  decide +kernel

theorem six (n : ℕ) (one : n%4=1) (big : 331776<n)
    (D : ℕ) (scale : D=if n%3=1 then 6 else 2)
    (bad : ∀ i : Fin 3, ¬∀ q∈(n-(D*2^(i:ℕ))^4).primeFactors, q%4=3 →
      Even (padicValNat q (n-(D*2^(i:ℕ))^4))) :
    ∃ f : Fin 3 × Bool → ℕ, Function.Injective f ∧ ∀ i b,
      (f (i,b) ∈ (n-(D*2^(i:ℕ))^4).primeFactors ∧ f (i,b)%4=3 ∧
       ¬Even (padicValNat (f (i,b)) (n-(D*2^(i:ℕ))^4))) ∧ 3<f (i,b) ∧ ¬f (i,b)∣n := by
  let badPrime := fun q v : ℕ => q∈v.primeFactors ∧ q%4=3 ∧ ¬Even (padicValNat q v)
  let X := fun i : Fin 3 => (D*2^(i:ℕ))^4
  have Dmem : D∈[2,6] := by split at scale <;> simp [scale]
  have spec (i : Fin 3) := grid D Dmem i
  have small (i : Fin 3) : X i<n := (spec i).1.trans_lt big
  have Rone (i : Fin 3) : (n-X i)%4=1 := by
    have hz : X i%4=0 := (spec i).2.1
    have := small i
    omega
  have no3 (i : Fin 3) : ¬3∣n-X i := by
    have hz : X i%3=(if D=2 then 1 else 0) := (spec i).2.2.1
    intro e
    have he : X i%3 = n%3 := Nat.modEq_of_dvd' (small i).le e
    split at scale <;> simp [scale] at hz <;> omega
  have separate (i j : Fin 3) (hij : i<j) (q : ℕ)
      (hqi : badPrime q (n-X i)) (hqj : badPrime q (n-X j)) : False := by
    obtain ⟨pi,qi,_⟩ := Nat.mem_primeFactors.mp hqi.1
    have same := (Nat.modEq_of_dvd' (small i).le qi).trans
      (Nat.modEq_of_dvd' (small j).le (Nat.dvd_of_mem_primeFactors hqj.1)).symm
    obtain ⟨lt,ob⟩ := (spec i).2.2.2.2 j hij
    have dq := (Nat.modEq_iff_dvd' lt.le).mp same
    exact no3 i ((ob q (Nat.mem_primeFactors.mpr ⟨pi,dq,by dsimp [X] at *; omega⟩) hqi.2.1) ▸ qi)
  choose p r diff pp rr using fun i => inert_pair (n-X i) (Rone i) (bad i)
  let f : Fin 3 × Bool → ℕ := fun (i,b) => if b then r i else p i
  have fb (i : Fin 3) (b : Bool) : badPrime (f (i,b)) (n-X i) := by
    cases b <;> first | exact pp i | exact rr i
  refine ⟨f,?_,?_⟩
  · intro ⟨i,b⟩ ⟨j,c⟩ he
    rcases lt_trichotomy i j with h|h|h
    · exact (separate i j h _ (fb i b) (he ▸ fb j c)).elim
    · subst j
      cases b <;> cases c
      · rfl
      · exact ((diff i) he).elim
      · exact ((diff i) he.symm).elim
      · rfl
    · exact (separate j i h _ (fb j c) (he ▸ fb i b)).elim
  · intro i b
    have hq := fb i b
    obtain ⟨qp,dvd,_⟩ := Nat.mem_primeFactors.mp hq.1
    have ne : f (i,b) ≠ 3 := by intro e; exact no3 i (e ▸ dvd)
    refine ⟨hq,(by have := hq.2.1; omega),?_⟩
    intro dn
    have eq := Nat.modEq_of_dvd' (small i).le dvd
    have dx := (eq.dvd_iff (dvd_refl _)).mpr dn
    have xn : X i≠0 := by
      have : 0<D := by split at scale <;> omega
      dsimp [X]; positivity
    exact ne ((spec i).2.2.2.1 _ (Nat.mem_primeFactors.mpr ⟨qp,dx,xn⟩) hq.2.1)

/-- Remaining numbers with n mod 3 equal to 1 after the 6,12,24 tests. -/
def H1 : Prop :=
  ∀ n : ℕ, 331776<n → n%4=1 → n%3=1 →
  (∀ p : ℕ, p.Prime → ¬p^4∣n) →
  (∀ i : ℕ, i≤2 → ∃ q∈(n-i).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-i))) →
  (∃ f : Fin 3 × Bool → ℕ, Function.Injective f ∧ ∀ i b,
    let q := f (i,b)
    let R := n-(6*2^(i:ℕ))^4
    (q∈R.primeFactors ∧ q%4=3 ∧ ¬Even (padicValNat q R)) ∧ 3<q ∧ ¬q∣n) →
  ∃ a t : ℕ, 6∣t*(a+t) ∧ let y := t*(a+t)/6
    a^4+y^2 ≤ n ∧ ∀ q∈(n-(a^4+y^2)).primeFactors,
      q%4=3 → Even (padicValNat q (n-(a^4+y^2)))

/-- Remaining numbers with n mod 3 different from 1 after the 2,4,8 tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 331776<n → n%4=1 → n%3≠1 →
  (∀ p : ℕ, p.Prime → ¬p^4∣n) →
  (∀ i : ℕ, i≤2 → ∃ q∈(n-i).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-i))) →
  (∃ f : Fin 3 × Bool → ℕ, Function.Injective f ∧ ∀ i b,
    let q := f (i,b)
    let R := n-(2*2^(i:ℕ))^4
    (q∈R.primeFactors ∧ q%4=3 ∧ ¬Even (padicValNat q R)) ∧ 3<q ∧ ¬q∣n) →
  ∃ a t : ℕ, 6∣t*(a+t) ∧ let y := t*(a+t)/6
    a^4+y^2 ≤ n ∧ ∀ q∈(n-(a^4+y^2)).primeFactors,
      q%4=3 → Even (padicValNat q (n-(a^4+y^2)))

theorem main : H1 → H2 → OMA.R_OeisA281976_conjecture_R1_H1_R1.H1 := by
  intro h6 h2 n hn free old
  by_cases finite : n≤331776
  · exact small n finite
  have big : 331776<n := Nat.lt_of_not_ge finite
  let D := if n%3=1 then 6 else 2
  by_cases found : ∃ i : Fin 3, ∀ q∈(n-(D*2^(i:ℕ))^4).primeFactors,
      q%4=3 → Even (padicValNat q (n-(D*2^(i:ℕ))^4))
  · obtain ⟨i,valid⟩ := found
    have hm : D∈[2,6] := by dsimp [D]; split <;> simp
    have bound := ((grid D hm i).1).trans big.le
    exact ⟨D*2^(i:ℕ),0,by simp,by simpa using bound,by simpa using valid⟩
  · have cert := six n hn big D rfl (fun i h => found ⟨i,h⟩)
    by_cases first : n%3=1
    · exact h6 n big hn first free old (by simpa only [D,if_pos first] using cert)
    · exact h2 n big hn first free old (by simpa only [D,if_neg first] using cert)

end OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1
