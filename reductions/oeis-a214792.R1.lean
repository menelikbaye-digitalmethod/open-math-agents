import OMAStatements.S_oeis_a214792

/-!
# A214792: all even cases are settled

For a proposed first hit of −8 at n−7 or n+7, every even modulus except
10 or 26 has an earlier positive hit. The two remaining hypotheses concern
only odd composite moduli. The proof combines local Fibonacci periods,
accounts for the powers of the small primes, and reflects odd hits.

Source: https://oeis.org/A214792
Credit: @jh005479-sudo. The A214792 desk note by @perturbedmuffin records
the reflected-period inequality. The full even-branch proofs are in
companion research notes #517405 and #517589.
-/

-- Match the modular power operation used by the Lean arithmetic checker.
local instance (priority := 2000) (n : Nat) [NeZero n] : HPow (Fin n) Nat (Fin n) :=
  Lean.Grind.Fin.instHPowFinNatOfNeZero
local instance (priority := 2000) (n : Nat) [NeZero n] : Pow (Fin n) Nat :=
  Lean.Grind.Fin.instPowFinNatOfNeZero

namespace OMA.R_oeis_a214792_R1

/-- Odd composite candidates on the n−7 branch have an earlier positive hit. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n % 2 = 1 → ¬ n.Prime →
  n ∣ Nat.fib (n-7)+8 → ∃ i : ℕ, 0 < i ∧ i < n-7 ∧ n ∣ Nat.fib i+8

/-- Odd nonprime candidates on the n+7 branch have an earlier positive hit. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n % 2 = 1 → ¬ n.Prime →
  n ∣ Nat.fib (n+7)+8 → ∃ i : ℕ, 0 < i ∧ i < n+7 ∧ n ∣ Nat.fib i+8

open scoped Fin.NatCast
open Lean.Grind.Semiring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
private theorem even_first_hits (F : Nat→Nat) (F0 : F 0=0) (F1 : F 1=1)
    (step : ∀ i, F (i+2)=F i+F (i+1)) :
    (∀ n, n%2=0 → n≠26 → n∣F (n+7)+8 → ∃ i, 0 < i ∧ i < n+7 ∧ n∣F i+8) ∧
    (∀ n, 8 ≤ n → n%2=0 → n≠10 → n∣F (n-7)+8 → ∃ i, 0 < i ∧ i < n-7 ∧ n∣F i+8) := by
  let power : Nat → Nat × Nat := Nat.rec (1,0) (fun _ (a,b) => (b,a+b))
  have power0 : power 0=(1,0) := rfl
  have powerS (n : Nat) : power (n+1)=((power n).2,(power n).1+(power n).2) := by
    change (match power n with | (a,b) => (b,a+b))=_
    cases power n;rfl
  let fib (n : Nat) := (power n).2
  have fib0 : fib 0=0 := rfl
  have fib1 : fib 1=1 := rfl
  have fibS (n : Nat) : fib (n+2)=fib n+fib (n+1) := rfl

  let choose : Nat → Nat → Nat := Nat.rec (fun k => match k with | 0=>1 | _+1=>0)
    (fun _ prev k => match k with | 0=>1 | j+1=>prev j+prev (j+1))
  have chooseZ (n : Nat) : choose n 0=1 := by cases n <;> rfl
  have choose0 (k : Nat) : choose 0 (k+1)=0 := rfl
  have chooseS (n k : Nat) : choose (n+1) (k+1)=choose n k+choose n (k+1) := rfl

  have above (n k : Nat) (h : n < k) : choose n k=0 := by
    induction n generalizing k with
    | zero => cases k <;> simp_all [chooseZ,choose0,chooseS]
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k => rw [chooseS,ih k (by omega),ih (k+1) (by omega)]

  have diagonal (n : Nat) : choose n n=1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [chooseS,ih,above n (n+1) (by omega)]

  have weighted (n k : Nat) :
      (k+1)*choose (n+1) (k+1)=(n+1)*choose n k := by
    induction n generalizing k with
    | zero => cases k <;> simp [chooseZ,choose0,chooseS]
    | succ n ih =>
      cases k with
      | zero =>
        have step:=ih 0
        simp only [chooseZ,choose0,chooseS, Nat.zero_add, Nat.one_mul, Nat.mul_one] at step ⊢
        omega
      | succ k =>
        have left:=ih k
        have right:=ih (k+1)
        have mid : choose (n+1) (k+1) = choose n k + choose n (k+1) := rfl
        rw [show choose (n+2) (k+2) = choose (n+1) (k+1)+choose (n+1) (k+2) from rfl]
        grind only

  let total (f : Nat→Nat) : Nat→Nat := Nat.rec 0 (fun k acc => acc+f k)
  have total0 (f : Nat→Nat) : total f 0=0 := rfl
  have totalS (f : Nat→Nat) (k : Nat) : total f (k+1)=total f k+f k := rfl

  have sum_add (f g : Nat → Nat) (n : Nat) :
      total (fun k => f k+g k) n = total f n + total g n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [total0,totalS,ih];omega

  have drop (f : Nat → Nat) (n : Nat) :
      total f (n+1) = f 0 + total (fun k => f (k+1)) n := by
    induction n with
    | zero => simp [total0,totalS]
    | succ n ih => rw [show total f (n+2)=total f (n+1)+f (n+1) from rfl,ih,totalS];omega

  let binomialFib (n t : Nat) := total (fun k => choose n k * fib (t+k)) (n+1)

  have sum_succ (n t : Nat) : binomialFib (n+1) t = binomialFib n t + binomialFib n (t+1) := by
    let left (k : Nat) := choose n k * fib (t+1+k)
    let right (k : Nat) := choose n (k+1) * fib (t+(k+1))
    have split (k : Nat) : choose (n+1) (k+1)*fib (t+(k+1)) = left k+right k := by
      simp [left,right,chooseZ,choose0,chooseS,Nat.add_assoc,Nat.add_mul,Nat.add_comm 1 k]
    have all : (fun k => choose (n+1) (k+1)*fib (t+(k+1)))=(fun k => left k+right k) := funext split
    have last : right n = 0 := by simp [right,above n (n+1) (by omega)]
    have middle : binomialFib n t=fib t+total right n := by
      unfold binomialFib;rw [drop];simp [right,chooseZ,choose0,chooseS]
    change total _ (n+2)=_
    rw [drop (fun k=>choose (n+1) k*fib (t+k)) (n+1),all,sum_add left right (n+1),show total right (n+1)=total right n+right n from rfl,last,middle]
    change 1*fib (t+0)+(total left (n+1)+(total right n+0)) = fib t+total right n+total left (n+1)
    simp only [Nat.add_zero,Nat.one_mul]
    omega

  clear above sum_add
  have convolution (n t : Nat) : binomialFib n t = fib (2*n+t) := by
    induction n generalizing t with
    | zero => simp [binomialFib,total0,totalS,chooseZ,choose0,chooseS]
    | succ n ih =>
      rw [sum_succ,ih,ih]
      have arg : 2*(n+1)+t=(2*n+t)+2 := by omega
      rw [arg,fibS]
      simp [Nat.add_assoc]

  clear total0 sum_succ
  let PrimeFactor (p : Nat) := 1 < p ∧ ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y

  have interior {p : Nat} (hp : PrimeFactor p) (k : Nat) (hk : 0 < k) (lt : k < p) :
      p ∣ choose p k := by
    have w:=weighted (p-1) (k-1)
    rw [show p-1+1=p by omega,show k-1+1=k by omega] at w
    have h : p∣k*choose p k := ⟨choose (p-1) (k-1),w⟩
    rcases hp.2 _ _ h with bad|good
    · have := Nat.le_of_dvd hk bad;omega
    · exact good

  clear weighted
  have middle_divides {p : Nat} (hp : PrimeFactor p) (t m : Nat) (hm : m < p) :
      p ∣ total (fun k => choose p (k+1)*fib (t+(k+1))) m := by
    induction m with
    | zero => exact Nat.dvd_zero p
    | succ m ih =>
      apply Nat.dvd_add (ih (by omega))
      exact Nat.dvd_mul_right_of_dvd (interior hp (m+1) (by omega) hm) _


  clear interior
  have frobenius {p : Nat} (hp : PrimeFactor p) (t : Nat) :
      fib (2*p+t)%p = (fib t+fib (p+t))%p := by
    rw [← convolution]
    unfold binomialFib
    rw [totalS,diagonal]
    have n := hp.1
    have split:=drop (fun k=>choose p k*fib (t+k)) (p-1)
    rw [show p-1+1=p by omega] at split
    rw [split]
    have hm:=middle_divides hp t (p-1) (by omega)
    rcases hm with ⟨u,hu⟩
    simp only [chooseZ,choose0,chooseS,Nat.add_zero,Nat.one_mul] at ⊢
    rw [hu,Nat.add_comm t p]
    rw [Nat.add_right_comm, Nat.add_mul_mod_self_left]

  clear chooseZ choose0 chooseS diagonal totalS drop convolution middle_divides
  have fib_power (n : Nat) : (power n).2=fib n := rfl

  let product (x y : Nat × Nat) : Nat × Nat :=
    (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

  have power_add (i j : Nat) : power (i+j) = product (power i) (power j) := by
    induction j with
    | zero => simp [power0,powerS,product]
    | succ j ih =>
      rw [Nat.add_succ]
      change ((power (i+j)).2,(power (i+j)).1+(power (i+j)).2)=_
      rw [ih]
      simp only [product,power0,powerS]
      congr 1 <;> grobner

  have det_sq (p : Nat) [NeZero p] (n : Nat) :
      let a : Fin p := (power n).1
      let b : Fin p := (power n).2
      (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1 := by
    induction n with
    | zero => change (((1:Fin p)^(2 : Nat)+1*0-0^(2 : Nat))^(2 : Nat))=1; grobner
    | succ n ih =>
      dsimp only [power0,powerS] at ih ⊢
      have eq : (((power n).1+(power n).2 : Nat):Fin p)=
        ((power n).1:Fin p)+((power n).2:Fin p) := natCast_add ..
      rw [eq]
      grobner

  have zero_product {p : Nat} [NeZero p] (hp : PrimeFactor p) (x y : Fin p)
      (eq : x*y=0) : x=0 ∨ y=0 := by
    have val := congrArg Fin.val eq
    have h : p ∣ x.val*y.val := Nat.dvd_of_mod_eq_zero (by simpa [Fin.val_mul] using val)
    rcases hp.2 _ _ h with h|h
    · exact Or.inl (Fin.ext (by simpa [Nat.mod_eq_of_lt x.isLt] using Nat.mod_eq_zero_of_dvd h))
    · exact Or.inr (Fin.ext (by simpa [Nat.mod_eq_of_lt y.isLt] using Nat.mod_eq_zero_of_dvd h))

  have cast_frobenius {p : Nat} [NeZero p] (hp : PrimeFactor p) (t : Nat) :
      (fib (2*p+t):Fin p)=(fib t:Fin p)+(fib (p+t):Fin p) := by
    rw [← natCast_add]
    apply Fin.ext
    exact frobenius hp t

  clear frobenius
  have algebra {p : Nat} [NeZero p] (hp : PrimeFactor p) (a b : Fin p)
      (u : a^(2 : Nat)+b^(2 : Nat)=a+1) (v : 2*a*b+b^(2 : Nat)=b)
      (det : (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1) (hit : 13*a+21*b+21=0) :
      (5:Fin p)=0 ∨ (13:Fin p)=0 ∨ (42:Fin p)=0 := by
    have prod : b*(2*a+b-1)=0 := by clear u det hit hp; grobner
    rcases zero_product hp _ _ prod with hb|trace
    · left
      subst b
      have eq : a^(2 : Nat)=a+1 := by clear det hit v prod hp; grobner
      have sq : (a^(2 : Nat))^(2 : Nat)=1 := by clear hit v prod hp u eq; grobner
      clear det hit u v prod hp
      rw [eq] at sq
      have lin : 3*a+1=0 := by grobner
      have k : (3*a)^(2 : Nat)=1 := by clear eq sq; grobner
      clear sq
      grobner
    · clear det prod v
      have prod : (5:Fin p)*(a*(a-1))=0 := by clear hp hit; grobner
      rcases zero_product hp _ _ prod with h|h
      · exact Or.inl h
      rcases zero_product hp _ _ h with zero|one
      · exact Or.inr (Or.inr (by clear u prod hp; grobner))
      · exact Or.inr (Or.inl (by clear u prod hp; grobner))

  have fib_succ (j : Nat) : fib (j+1)=(power j).1+(power j).2 := (fib_power (j+1)).symm

  have fib_seven (j : Nat) : fib (j+7)=13*(power j).1+21*(power j).2 := by
    change (power (j+7)).2=_
    rw [power_add j 7,show power 7=(8,13) from rfl]
    simp only [product]
    grobner

  have cast_zero {p : Nat} [NeZero p] {x : Nat} (h : p∣x) : (x : Fin p)=0 :=
    Fin.ext (Nat.mod_eq_zero_of_dvd h)

  have divides_cast {p : Nat} [NeZero p] (x : Nat) (h : (x:Fin p)=0) : p∣x :=
    Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)

  have possible {p : Nat} (hp : PrimeFactor p) (hit : 2*p∣fib (2*p+7)+8) :
      p∣5 ∨ p∣13 ∨ p∣42 := by
    have hp1:=hp.1
    letI : NeZero p := ⟨by omega⟩
    let a : Fin p := (power p).1
    let b : Fin p := (power p).2
    have dbl : power (2*p) = product (power p) (power p) := by
      rw [show 2*p=p+p by omega,power_add]
    have h0 := cast_frobenius hp 0
    simp only [Nat.add_zero,← fib_power,dbl,show power 0=(1,0) from rfl,
      product,natCast_add,natCast_mul,natCast_zero] at h0
    have v : 2*a*b+b^(2 : Nat)=b := by dsimp [a,b]; grobner
    have h1 := cast_frobenius hp 1
    simp only [fib_succ,dbl,show power 0=(1,0) from rfl,product,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
    have u : a^(2 : Nat)+b^(2 : Nat)=a+1 := by dsimp only [a,b] at v ⊢; grobner
    have h7 := cast_frobenius hp 7
    have h := cast_zero (p:=p) (Nat.dvd_trans (show p∣2*p from Nat.dvd_mul_left p 2) hit)
    rw [natCast_add] at h
    rw [h7,show fib 7=13 from rfl,fib_seven] at h
    simp only [natCast_add,natCast_mul] at h
    have line : 13*a+21*b+21=0 := by dsimp [a,b]; grobner
    rcases algebra hp a b u v (det_sq p p) line with h|h|h
    · exact Or.inl (divides_cast _ h)
    · exact Or.inr (Or.inl (divides_cast _ h))
    · exact Or.inr (Or.inr (divides_cast _ h))


  clear algebra fib_succ fib_seven
  have twice_prime {p : Nat} (hp : PrimeFactor p) (hit : 2*p∣fib (2*p+7)+8) : p=13 := by
    have upper : p ≤ 42 := by
      rcases possible hp hit with h|h|h
      · have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
      · have := Nat.le_of_dvd (by decide : 0 < 13) h; omega
      · exact Nat.le_of_dvd (by decide : 0 < 42) h
    have small : ∀ i : Fin 43, 1 < i.val → 2*i.val ∣ (power (2*i.val+7)).2+8 → i.val=13 :=
      by decide +kernel
    apply small ⟨p,by omega⟩ hp.1
    simpa only [fib_power] using hit


  clear possible
  let phase (m : Nat) [NeZero m] (k : Nat) : Fin m × Fin m :=
    ((power k).1,(power k).2)

  let mul {m : Nat} (x y : Fin m × Fin m) :=
    (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

  have ph_add (m : Nat) [NeZero m] (i j : Nat) :
      phase m (i+j)=mul (phase m i) (phase m j) := by
    simp only [phase,power_add,product,mul,natCast_add,natCast_mul]

  have period {m T : Nat} [NeZero m] (ret : phase m T=(1,0)) (k j : Nat) :
      phase m (T*k+j)=phase m j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show T*(k+1)+j=T+(T*k+j) by grobner,ph_add,ret,ih]
      apply Prod.ext <;> simp only [mul] <;> grobner

  have index_mod {m T : Nat} [NeZero m] (ret : phase m T=(1,0)) (j : Nat) :
      phase m j = phase m (j%T) := by
    conv => lhs; rw [← Nat.div_add_mod j T]
    exact period ret (j/T) (j%T)

  have roots {p : Nat} (hp : PrimeFactor p) [NeZero p] :
      p∣5 ∨ phase p p=(0,1) ∨ phase p p=(1,-1) := by
    let a : Fin p := (power p).1
    let b : Fin p := (power p).2
    have dbl : power (2*p) = product (power p) (power p) := by
      rw [show 2*p=p+p by omega,power_add]
    have h0 := cast_frobenius hp 0
    simp only [Nat.add_zero,← fib_power,dbl,show power 0=(1,0) from rfl,
      product,natCast_add,natCast_mul,natCast_zero] at h0
    have v : 2*a*b+b^(2 : Nat)=b := by dsimp [a,b]; grobner
    have h1 := cast_frobenius hp 1
    have fs (j : Nat) : fib (j+1)=(power j).1+(power j).2 := (fib_power (j+1)).symm
    simp only [fs,dbl,show power 0=(1,0) from rfl,product,natCast_add,natCast_mul,natCast_one,natCast_zero] at h1
    have u : a^(2 : Nat)+b^(2 : Nat)=a+1 := by dsimp only [a,b] at v ⊢; grobner
    have det : (a^(2 : Nat)+a*b-b^(2 : Nat))^(2 : Nat)=1 := det_sq p p
    change p∣5 ∨ (a,b)=(0,1) ∨ (a,b)=(1,-1)
    clear h0 h1 dbl fs
    have split : b*(2*a+b-1)=0 := by clear det u hp; grobner
    rcases zero_product hp _ _ split with hb|ht
    · apply Or.inl
      apply divides_cast 5
      have eq : a^(2 : Nat)=a+1 := by clear det v split hp; grobner
      have sq : (a^(2 : Nat))^(2 : Nat)=1 := by clear u v split hp eq; grobner
      clear det u v split hp hb
      rw [eq] at sq
      have lin : 3*a+1=0 := by grobner
      have k : (3*a)^(2 : Nat)=1 := by clear eq sq; grobner
      clear sq
      grobner
    · clear det split v
      have q : (5:Fin p)*(a*(a-1))=0 := by clear hp; grobner
      rcases zero_product hp _ _ q with h|h
      · exact Or.inl (divides_cast 5 h)
      rcases zero_product hp _ _ h with ha|ha
      · apply Or.inr;apply Or.inl;apply Prod.ext
        · exact ha
        · change b=1;clear u q hp h; grobner
      · apply Or.inr;apply Or.inr;apply Prod.ext
        · change a=1;clear u q hp h;grobner
        · change b= -1;clear u q hp h;grobner

  clear det_sq zero_product cast_frobenius
  have split_period {p : Nat} [NeZero p] (pos : 1 < p) (r : phase p p=(0,1)) :
      phase p (p-1)=(1,0) := by
    have step := ph_add p (p-1) 1
    rw [show p-1+1=p by omega,r,show phase p 1=(0,1) from rfl] at step
    have f:=congrArg Prod.fst step
    have g:=congrArg Prod.snd step
    apply Prod.ext <;> dsimp only [mul] at f g ⊢ <;> grobner

  have inert_period {p : Nat} [NeZero p] (r : phase p p=(1,-1)) :
      phase p (2*(p+1))=(1,0) := by
    have half : phase p (p+1)=(-1,0) := by
      rw [ph_add p p 1,r,show phase p 1=(0,1) from rfl]
      apply Prod.ext <;> dsimp [mul] <;> grobner
    rw [show 2*(p+1)=(p+1)+(p+1) by omega,ph_add p (p+1) (p+1),half]
    apply Prod.ext <;> dsimp [mul] <;> grobner

  have split_index {p : Nat} (pos : 1 < p) (e : Nat) : ∃ u, p^e=(p-1)*u+1 := by
    have eq : p=(p-1)+1 := by omega
    induction e with
    | zero => exact ⟨0,by simp⟩
    | succ e ih => obtain ⟨u,hu⟩:=ih;exact ⟨u*p+1,by rw [Nat.pow_succ,hu];grobner⟩

  have inert_index {p : Nat} (pos : 1 < p) (e : Nat) :
      (∃ u, p^e=(p+1)*u+1) ∨ (∃ u, p^e=(p+1)*u+p) := by
    have eq : p=(p-1)+1 := by omega
    induction e with
    | zero => exact Or.inl ⟨0,by simp⟩
    | succ e ih =>
      rw [Nat.pow_succ]
      rcases ih with ⟨u,hu⟩|⟨u,hu⟩
      · exact Or.inr ⟨u*p,by rw [hu];grobner⟩
      · exact Or.inl ⟨u*p+(p-1),by rw [hu];grobner⟩


  have restrict_prime {p : Nat} (hp : PrimeFactor p) (e : Nat)
      (hit : p∣fib (2*p^e+7)+8) : p∣5 ∨ p∣13 ∨ p∣42 := by
    have pos:=hp.1
    letI : NeZero p := ⟨by omega⟩
    have lift (j : Nat) (h : phase p (2*p^e+7)=phase p j) : p∣fib j+8 := by
      apply divides_cast (fib j+8)
      have eq := congrArg Prod.snd h
      change ((power (2*p^e+7)).2:Fin p)=((power j).2:Fin p) at eq
      change (fib (2*p^e+7):Fin p)=(fib j:Fin p) at eq
      have z := cast_zero hit
      rw [natCast_add,eq] at z
      simpa only [natCast_add] using z
    rcases roots hp with hp5|split|inert
    · exact Or.inl hp5
    · obtain ⟨u,hu⟩:=split_index pos e
      have idx : 2*p^e+7=(p-1)*(2*u)+9 := by rw [hu];grobner
      exact Or.inr (Or.inr (lift 9 (by rw [idx];exact period (m:=p) (T:=p-1) (split_period pos split) (2*u) 9)))
    · have ret:=inert_period inert
      rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
      · have idx : 2*p^e+7=2*(p+1)*u+9 := by rw [hu];grobner
        exact Or.inr (Or.inr (lift 9 (by rw [idx];exact period (m:=p) (T:=2*(p+1)) ret u 9)))
      · have idx : 2*p^e+7=2*(p+1)*(u+1)+5 := by rw [hu];grobner
        exact Or.inr (Or.inl (lift 5 (by rw [idx];exact period (m:=p) (T:=2*(p+1)) ret (u+1) 5)))


  have high_residues (p T k : Nat) (cycle : p^(4 : Nat)%T=p^(2 : Nat)%T) :
      p^(2+k)%T = p^(2 : Nat)%T ∨ p^(2+k)%T=p^(3 : Nat)%T := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr rfl
      | k+2 =>
        have recurs : p^(2+(k+2))%T=p^(2+k)%T := by
          rw [show 2+(k+2)=4+k by omega,Nat.pow_add p 4 k,Nat.mul_mod,cycle,← Nat.mul_mod,← Nat.pow_add]
        rw [recurs]
        exact ih k (by omega)

  have small_power (p m T : Nat) [NeZero m] (k : Nat)
      (ret : phase m T=(1,0)) (cycle : p^(4 : Nat)%T=p^(2 : Nat)%T)
      (fail2 : (phase m ((2*(p^(2 : Nat)%T)+7)%T)).2+8≠0)
      (fail3 : (phase m ((2*(p^(3 : Nat)%T)+7)%T)).2+8≠0) :
      ¬ m∣fib (2*p^(2+k)+7)+8 := by
    intro hit
    have z:=cast_zero hit
    rw [natCast_add] at z
    change (phase m (2*p^(2+k)+7)).2+8=0 at z
    rw [index_mod (m:=m) (T:=T) ret (2*p^(2+k)+7)] at z
    have rem : (2*p^(2+k)+7)%T=(2*(p^(2+k)%T)+7)%T := by
      rw [Nat.add_mod (2*p^(2+k)),Nat.add_mod (2*(p^(2+k)%T)),
        Nat.mul_mod 2 (p^(2+k)),Nat.mul_mod 2 (p^(2+k)%T),Nat.mod_mod]
    rw [rem] at z
    rcases high_residues p T k cycle with h|h
    · rw [h] at z; exact fail2 z
    · rw [h] at z; exact fail3 z

  clear high_residues
  have sq_div (p k : Nat) : p^(2 : Nat) ∣ 2*p^(2+k) :=
    ⟨2*p^k,by rw [Nat.pow_add];grobner⟩

  have local_exclusion (p k : Nat) (options : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=13) :
      ¬ 2*p^(2+k)∣fib (2*p^(2+k)+7)+8 := by
    intro hit
    have square := Nat.dvd_trans (sq_div p k) hit
    rcases options with h|h|h|h|h <;> subst p
    · exact small_power 2 4 6 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
    · have even := Nat.dvd_trans (Nat.dvd_mul_right 2 (3^(2+k))) hit
      exact small_power 3 2 3 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) even
    · exact small_power 5 25 100 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
    · exact small_power 7 49 112 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square
    · exact small_power 13 169 364 k (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) square


  clear small_power sq_div
  have twice_prime_power {p e : Nat} (hp : PrimeFactor p) (positive : 0 < e)
      (hit : 2*p^e ∣ fib (2*p^e+7)+8) : p=13 ∧ e=1 := by
    cases e with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact ⟨twice_prime hp (by simpa using hit),rfl⟩
      | succ k =>
        have changeExp : k+1+1=2+k := by omega
        rw [changeExp] at hit
        have divides : p∣2*p^(2+k) := ⟨2*p^(1+k),by rw [show 2+k=(1+k)+1 by omega,Nat.pow_succ];grobner⟩
        have bound := restrict_prime hp (2+k) (Nat.dvd_trans divides hit)
        have picks : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣7 ∨ p∣13 := by
          rcases bound with h|h|h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          rcases hp.2 2 21 h with two|rest
          · exact Or.inl two
          rcases hp.2 3 7 rest with three|seven
          · exact Or.inr (Or.inl three)
          · exact Or.inr (Or.inr (Or.inr (Or.inl seven)))
        have upper : p ≤ 13 := by
          rcases picks with h|h|h|h|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
        have table : ∀ i : Fin 14, 1 < i.val →
            (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣7 ∨ i.val∣13) →
            i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 ∨ i.val=13 := by decide +kernel
        exact False.elim (local_exclusion p k (table ⟨p,by omega⟩ hp.1 picks) hit)

  clear twice_prime restrict_prime local_exclusion
  let det {m : Nat} [NeZero m] (v : Fin m × Fin m) :=
    v.1^(2 : Nat)+v.1*v.2-v.2^(2 : Nat)

  have odd_det (m : Nat) [NeZero m] (j : Nat) : det (phase m (2*j+1))= -1 := by
    induction j with
    | zero => change det ((0,1):Fin m × Fin m)= -1; dsimp [det];grobner
    | succ j ih =>
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega,ph_add m (2*j+1) 2,show phase m 2=(1,1) from rfl]
      dsimp only [mul,det] at ih ⊢;grobner

  have inverse_odd {m : Nat} [NeZero m] (i j : Nat) (odd : j%2=1)
      (ret : phase m (i+j)=(1,0)) : (phase m i).2=(phase m j).2 := by
    rw [ph_add m i j] at ret
    have u:=congrArg Prod.fst ret
    have v:=congrArg Prod.snd ret
    have d:=odd_det m (j/2)
    rw [show 2*(j/2)+1=j by omega] at d
    dsimp [mul,det] at u v d
    grobner


  clear ph_add odd_det
  have even_cofactor {p : Nat} (hp : PrimeFactor p) (c e : Nat)
      (hit : p∣fib ((2*c)*p^e+7)+8) :
      p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
    have pos:=hp.1
    letI : NeZero p := ⟨by omega⟩
    let i:=(2*c)*p^e+7
    have lift (j : Nat) (h : (phase p i).2=(phase p j).2) : p∣fib j+8 := by
      apply divides_cast (fib j+8)
      change ((power i).2:Fin p)=((power j).2:Fin p) at h
      change (fib i:Fin p)=(fib j:Fin p) at h
      have z:=cast_zero hit
      change ((fib i+8:Nat):Fin p)=0 at z
      rw [natCast_add,h] at z
      simpa only [natCast_add] using z
    rcases roots hp with five|split|inert
    · exact Or.inl five
    · obtain ⟨u,hu⟩:=split_index pos e
      have idx : i=(p-1)*(2*c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
      exact Or.inr (Or.inl (lift (2*c+7) (by rw [idx];exact congrArg Prod.snd (period (m:=p) (T:=p-1) (split_period pos split) (2*c*u) (2*c+7)))))
    · have ret:=inert_period inert
      rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
      · have idx : i=(2*(p+1))*(c*u)+(2*c+7) := by dsimp [i];rw [hu];grobner
        exact Or.inr (Or.inl (lift (2*c+7) (by rw [idx];exact congrArg Prod.snd (period (m:=p) (T:=2*(p+1)) ret (c*u) (2*c+7)))))
      · apply Or.inr;apply Or.inr
        by_cases short : 2*c ≤ 7
        · rw [if_pos short]
          have diff : 7-2*c+2*c=7 := by omega
          have idx : i=(2*(p+1))*(c*u+c)+(7-2*c) := by dsimp [i];rw [hu];grobner
          exact lift (7-2*c) (by rw [idx];exact congrArg Prod.snd (period (m:=p) (T:=2*(p+1)) ret (c*u+c) (7-2*c)))
        · rw [if_neg short]
          have diff : 2*c-7+7=2*c := by omega
          have idx : i+(2*c-7)=(2*(p+1))*(c*u+c)+0 := by dsimp [i];rw [hu];grobner
          exact lift (2*c-7) (inverse_odd i (2*c-7) (by omega) (by rw [idx,period (m:=p) (T:=2*(p+1)) ret (c*u+c) 0];rfl))


  let primeTable : List Nat → Prop := List.rec True (fun q _ qs =>
    (∀ i : Fin (q+1), 1 < i.val → i.val∣q → i.val=q) ∧ qs)

  have prime_from_small (q cut : Nat) (big : q < (cut+1)^(2 : Nat))
      (trial : ∀ i : Fin (cut+1), 1 < i.val → ¬ i.val∣q) :
      ∀ i : Fin (q+1), 1 < i.val → i.val∣q → i.val=q := by
    intro i hi ⟨j,hj⟩
    by_cases one : j=1
    · simpa [one] using hj.symm
    have pos : 1 < j := by
      by_cases zero : j=0
      · simp [zero] at hj;omega
      · omega
    have a : cut < i.val := by
      by_cases small : i.val ≤ cut
      · exact False.elim (trial ⟨i.val,Nat.lt_succ_of_le small⟩ hi ⟨j,hj⟩)
      · omega
    have b : cut < j := by
      by_cases small : j ≤ cut
      · exact False.elim (trial ⟨j,Nat.lt_succ_of_le small⟩ pos ⟨i.val,hj.trans (Nat.mul_comm _ _)⟩)
      · omega
    have lower:=Nat.mul_le_mul (show cut+1 ≤ i.val by omega) (show cut+1 ≤ j by omega)
    rw [hj,Nat.pow_two] at big
    omega

  have factor_mem {p : Nat} (hp : PrimeFactor p) (qs : List Nat)
      (tab : primeTable qs) (h : p∣qs.prod) (pos : ∀ q∈qs, 0 < q) : p∈qs := by
    induction qs with
    | nil =>
      have hl:=hp.1;have bad:=Nat.le_of_dvd (by decide : 0 < 1) (show p∣1 from h)
      omega
    | cons q qs ih =>
      rcases hp.2 q qs.prod h with a|b
      · have bound := Nat.le_of_dvd (pos q (by simp)) a
        have heq := tab.1 ⟨p,by omega⟩ hp.1 a
        exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons.mpr (Or.inr (ih tab.2 b (by intro r hr; exact pos r (List.mem_cons_of_mem _ hr))))

  have prime_candidates {p : Nat} (hp : PrimeFactor p) (c j : Nat)
      (left right : List Nat) (ltab : primeTable left) (rtab : primeTable right)
      (positive : ∀ q∈left++right, 0 < q)
      (lprod : fib (2*c+7)+8=left.prod)
      (rprod : fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8=right.prod)
      (hit : (2*c)*p^(j+1) ∣ fib ((2*c)*p^(j+1)+7)+8) : p=5 ∨ p∈left ∨ p∈right := by
    have pd : p∣(2*c)*p^(j+1) := ⟨(2*c)*p^j,by rw [Nat.pow_succ]; grobner⟩
    rcases even_cofactor hp c (j+1) (Nat.dvd_trans pd hit) with h|h|h
    · have hm:=factor_mem hp [5] (by simp only [primeTable];decide +kernel) h (by simp)
      exact Or.inl (by simpa using hm)
    · rw [lprod] at h
      exact Or.inr (Or.inl (factor_mem hp left ltab h (by intro q hq;exact positive q (by simp [hq]))))
    · rw [rprod] at h
      exact Or.inr (Or.inr (factor_mem hp right rtab h (by intro q hq;exact positive q (by simp [hq]))))


  clear even_cofactor factor_mem
  have orbit_exclusion (k p m T : Nat) [NeZero m] (rs : List Nat) (j : Nat)
      (positive : 0 < T) (md : m∣k*p) (ret : phase m T=(1,0)) (seed : p%T∈rs)
      (closed : ∀ i : Fin T, i.val∈rs → (i.val*p)%T∈rs)
      (excluded : ∀ i : Fin T, i.val∈rs → (phase m ((k*i.val+7)%T)).2+8≠0) :
      ¬ k*p^(j+1)∣fib (k*p^(j+1)+7)+8 := by
    have reach (b : Nat) : p^(b+1)%T∈rs := by
      induction b with
      | zero => simpa using seed
      | succ b ih =>
        rw [Nat.pow_succ]
        have c:=closed ⟨p^(b+1)%T,Nat.mod_lt _ positive⟩ ih
        simpa only [Nat.mod_mul_mod] using c
    intro hit
    have hdiv : k*p∣k*p^(j+1) := ⟨p^j,by rw [Nat.pow_succ];grobner⟩
    have z := cast_zero (Nat.dvd_trans (Nat.dvd_trans md hdiv) hit)
    rw [natCast_add] at z
    change (phase m (k*p^(j+1)+7)).2+8=0 at z
    rw [index_mod (m:=m) (T:=T) ret (k*p^(j+1)+7)] at z
    have rem : (k*p^(j+1)+7)%T=(k*(p^(j+1)%T)+7)%T := by
      rw [Nat.add_mod (k*p^(j+1)),Nat.add_mod (k*(p^(j+1)%T)),
          Nat.mul_mod k (p^(j+1)),Nat.mul_mod k (p^(j+1)%T),Nat.mod_mod]
    rw [rem] at z
    exact excluded ⟨_,Nat.mod_lt _ positive⟩ (reach j) z


  have cofactor10 {p : Nat} (hp : PrimeFactor p) (j : Nat) :
      ¬ 10*p^(j+1) ∣ fib (10*p^(j+1)+7)+8 := by
    intro hit
    have cases := prime_candidates hp 5 j [3, 5, 107] [2, 5]
      ⟨prime_from_small 3 1 (by decide) (by decide +kernel),prime_from_small 5 2 (by decide) (by decide +kernel),prime_from_small 107 10 (by decide) (by decide +kernel),True.intro⟩
      ⟨prime_from_small 2 1 (by decide) (by decide +kernel),prime_from_small 5 2 (by decide) (by decide +kernel),True.intro⟩
      (by simp)
      (by decide +kernel)
      (by decide +kernel) hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
    rcases cases with h|(h|h|h)|(h|h) <;> subst p
    · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
    · exact orbit_exclusion 10 3 2 3 [0] j (by decide) (by decide)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
    · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
    · exact orbit_exclusion 10 107 214 72 [35, 1] j (by decide) (by decide)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
    · exact orbit_exclusion 10 2 4 6 [2, 4] j (by decide) (by decide)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit
    · exact orbit_exclusion 10 5 25 100 [5, 25] j (by decide) (by decide)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) hit


  clear prime_from_small prime_candidates orbit_exclusion
  let ReturnsN (m t : Nat) : Prop :=
    ∃ a b : Nat, (power t).1=1+m*a ∧ (power t).2=m*b

  have ret_of_phase {m t : Nat} [NeZero m] (hm : 1 < m) (ret : phase m t=(1,0)) : ReturnsN m t := by
    have x:=congrArg (fun z : Fin m × Fin m => z.1.val) ret
    have y:=congrArg (fun z : Fin m × Fin m => z.2.val) ret
    change (power t).1%m=1%m at x
    change (power t).2%m=0%m at y
    rw [Nat.mod_eq_of_lt hm] at x
    rw [Nat.zero_mod] at y
    refine ⟨(power t).1/m,(power t).2/m,?_,?_⟩
    · have h:=Nat.div_add_mod (power t).1 m;rw [x] at h;omega
    · have h:=Nat.div_add_mod (power t).2 m;rw [y] at h;omega

  have phase_of_ret {m t : Nat} [NeZero m] (ret : ReturnsN m t) : phase m t=(1,0) := by
    obtain ⟨a,b,h,g⟩:=ret
    apply Prod.ext <;> apply Fin.ext
    · change (power t).1%m=1%m
      rw [h,Nat.add_mul_mod_self_left]
    · change (power t).2%m=0%m
      simp [g]

  have expand {m T a b : Nat} (ha : (power T).1=1+m*a) (hb : (power T).2=m*b) (k : Nat) :
      ∃ c d, (power (T*k)).1=1+k*m*a+m*m*c ∧ (power (T*k)).2=k*m*b+m*m*d := by
    induction k with
    | zero => exact ⟨0,0,by simp [power0,powerS],by simp [power0,powerS]⟩
    | succ k ih =>
      obtain ⟨c,d,hu,hv⟩:=ih
      refine ⟨c+a*(k*a+m*c)+b*(k*b+m*d),d+b*(k*a+m*c)+(a+b)*(k*b+m*d),?_,?_⟩
      all_goals rw [Nat.mul_succ,power_add];dsimp [product];rw [ha,hb,hu,hv];grobner

  clear power0 powerS power_add
  have ret_multiple {m T : Nat} (r : ReturnsN m T) (k : Nat) : ReturnsN m (T*k) := by
    obtain ⟨a,b,ha,hb⟩:=r
    obtain ⟨c,d,hu,hv⟩:=expand ha hb k
    exact ⟨k*a+m*c,k*b+m*d,by grobner,by grobner⟩

  have lift {m p T : Nat} (r : ReturnsN m T) (div : p∣m) : ReturnsN (m*p) (T*p) := by
    obtain ⟨a,b,ha,hb⟩:=r
    obtain ⟨c,d,hu,hv⟩:=expand ha hb p
    obtain ⟨s,hs⟩:=div
    exact ⟨a+s*c,b+s*d,by grobner,by grobner⟩

  clear expand
  have coprime_ret {a b T : Nat} (cop : a.Coprime b) (ra : ReturnsN a T) (rb : ReturnsN b T) :
      ReturnsN (a*b) T := by
    obtain ⟨u,v,h,g⟩:=ra
    obtain ⟨w,z,hb,gb⟩:=rb
    have adm : a ∣ (power T).1-1 := ⟨u,by omega⟩
    have bdm : b ∣ (power T).1-1 := ⟨w,by omega⟩
    obtain ⟨r,hr⟩:=cop.mul_dvd_of_dvd_of_dvd adm bdm
    obtain ⟨s,hs⟩:=cop.mul_dvd_of_dvd_of_dvd (show a∣(power T).2 from ⟨v,g⟩) (show b∣(power T).2 from ⟨z,gb⟩)
    exact ⟨r,s,by omega,hs⟩

  let IsPrimeN (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p

  have choose_prime (m : Nat) (hm : 1 < m) : ∃ p, IsPrimeN p ∧ p∣m := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases reducible : ∃ d : Nat, d∣m ∧ 1 < d ∧ d < m
      · obtain ⟨d,hd,lo,lt⟩:=reducible
        obtain ⟨p,hp,pd⟩:=ih d lt lo
        exact ⟨p,hp,Nat.dvd_trans pd hd⟩
      · refine ⟨m,⟨hm,?_⟩,Nat.dvd_refl _⟩
        intro d hd
        have lt:=Nat.le_of_dvd (show 0 < m by omega) hd
        by_cases a : 1 < d
        · by_cases b : d < m
          · exact False.elim (reducible ⟨d,hd,a,b⟩)
          · exact Or.inr (by omega)
        · by_cases z : d=0
          · subst d;simp at hd;omega
          · exact Or.inl (by omega)

  have cp_of_prime {p m : Nat} (prime : IsPrimeN p) (nd : ¬p∣m) : p.Coprime m := by
    rcases prime.2 _ (Nat.gcd_dvd_left p m) with h|h
    · exact h
    · exact False.elim (nd (h ▸ Nat.gcd_dvd_right p m))

  have euclid {p : Nat} (prime : IsPrimeN p) : PrimeFactor p := by
    refine ⟨prime.1,?_⟩
    intro x y h
    by_cases hx : p∣x
    · exact Or.inl hx
    · exact Or.inr ((cp_of_prime prime hx).dvd_of_dvd_mul_left h)

  have peel {p : Nat} (hp : 1 < p) (m : Nat) (hm : 0 < m) :
      ∃ e r, m=p^e*r ∧ ¬p∣r := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases div : p∣m
      · obtain ⟨q,hq⟩:=div
        have pos : 0 < q := by
          by_cases z:q=0
          · rw [z,Nat.mul_zero] at hq;omega
          · omega
        have lt : q < m := by
          have h:=Nat.mul_lt_mul_of_pos_right hp pos;simpa [hq] using h
        obtain ⟨e,r,g,nr⟩:=ih q lt pos
        exact ⟨e+1,r,by rw [hq,g,Nat.pow_succ];grobner,nr⟩
      · exact ⟨0,m,by simp,div⟩

  let Clean (m : Nat) := ¬2∣m ∧ ¬3∣m ∧ ¬5∣m

  have clean_div {m r : Nat} (ok : Clean m) (d : r∣m) : Clean r :=
    ⟨fun h=>ok.1 (Nat.dvd_trans h d), fun h=>ok.2.1 (Nat.dvd_trans h d),
      fun h=>ok.2.2 (Nat.dvd_trans h d)⟩

  have large_period {p : Nat} (prime : IsPrimeN p) (ok : Clean p) :
      ∃ h, 0 < h ∧ ReturnsN p (4*h) ∧ 7*h ≤ 4*p := by
    have pos:=prime.1
    obtain ⟨two,three,five⟩:=ok
    have large : 7 ≤ p := by
      by_cases sm : p < 7
      · have tab : ∀ i : Fin 7, 1 < i.val → 2∣i.val ∨ 3∣i.val ∨ 5∣i.val := by decide +kernel
        rcases tab ⟨p,sm⟩ pos with h|h|h <;> contradiction
      · omega
    letI : NeZero p := ⟨by omega⟩
    rcases roots (euclid prime) with div|split|inert
    · have := Nat.le_of_dvd (by decide : 0 < 5) div;omega
    · refine ⟨(p-1)/2,by omega,?_,by omega⟩
      have ret:=ret_multiple (ret_of_phase (m:=p) (t:=p-1) pos (split_period pos split)) 2
      rwa [show 4*((p-1)/2)=(p-1)*2 by omega]
    · refine ⟨(p+1)/2,by omega,?_,by omega⟩
      rw [show 4*((p+1)/2)=2*(p+1) by omega]
      exact ret_of_phase (m:=p) (t:=2*(p+1)) pos (inert_period inert)

  have pp_period {p : Nat} (prime : IsPrimeN p) (ok : Clean p) (e : Nat) :
      ∃ h, 0 < h ∧ ReturnsN (p^(e+1)) (4*h) ∧ 7*h ≤ 4*p^(e+1) := by
    induction e with
    | zero => simpa using large_period prime ok
    | succ e ih =>
      obtain ⟨h,pos,r,bd⟩:=ih
      have div : p∣p^(e+1) := ⟨p^e,by rw [Nat.pow_succ,Nat.mul_comm]⟩
      have ret:=lift r div
      refine ⟨h*p,Nat.mul_pos pos (by have := prime.1;omega),?_,?_⟩
      · rwa [Nat.pow_succ p (e+1),← Nat.mul_assoc]
      · have ht:=Nat.mul_le_mul_right p bd
        rw [Nat.pow_succ p (e+1)]
        simpa only [Nat.mul_assoc] using ht


  clear lift large_period
  have clean_period (m : Nat) (hm : 1 < m) (ok : Clean m) :
      ∃ h, 0 < h ∧ ReturnsN m (4*h) ∧ 7*h ≤ 4*m ∧
        ((∃ p e, PrimeFactor p ∧ m=p^(e+1)) ∨ 49*h ≤ 16*m) := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      obtain ⟨p,prime,div⟩:=choose_prime m hm
      obtain ⟨e,r,eq,nd⟩:=peel prime.1 m (by omega)
      cases e with
      | zero => simp only [Nat.pow_zero,Nat.one_mul] at eq;exact False.elim (nd (eq ▸ div))
      | succ e =>
        let q:=p^(e+1)
        change m=q*r at eq
        have ph:=prime.1
        have qbig : 1 < q := by
          have a:=Nat.pow_pos (show 0 < p by omega) (n:=e)
          change 1 < p^(e+1);rw [Nat.pow_succ];have b:=Nat.mul_le_mul_right p (show 1 ≤ p^e by omega);omega
        have rpos : 0 < r := by
          by_cases z:r=0
          · rw [z,Nat.mul_zero] at eq;omega
          · omega
        obtain ⟨u,pu,ru,bu⟩:=pp_period prime (clean_div ok div) e
        change ReturnsN q (4*u) at ru
        change 7*u ≤ 4*q at bu
        by_cases one : r=1
        · have mq : m=q := by simpa [one] using eq
          rw [mq]
          exact ⟨u,pu,ru,bu,Or.inl ⟨p,e,euclid prime,rfl⟩⟩
        · have lt : r < m := by simpa [eq] using Nat.mul_lt_mul_of_pos_right qbig rpos
          have rd : r∣m := ⟨q,eq.trans (Nat.mul_comm _ _)⟩
          obtain ⟨v,pv,rv,bv,_⟩:=ih r lt (by omega) (clean_div ok rd)
          have cop:= (cp_of_prime prime nd).pow_left (e+1)
          have rqu:=ret_multiple ru v
          have rrv:=ret_multiple rv u
          rw [show 4*u*v=4*(u*v) by grobner] at rqu
          rw [show 4*v*u=4*(u*v) by grobner] at rrv
          have joined:= coprime_ret cop rqu rrv
          have product:=Nat.mul_le_mul bu bv
          have strong : 49*(u*v) ≤ 16*m := by
            rw [eq]; simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using product
          refine ⟨u*v,Nat.mul_pos pu pv,eq ▸ joined,by omega,Or.inr strong⟩

  clear choose_prime euclid peel clean_div pp_period
  have coprime_clean {m : Nat} (ok : Clean m) : Nat.Coprime 2 m ∧ Nat.Coprime 10 m := by
    have prime (p : Nat) (choice : p=2 ∨ p=5) : IsPrimeN p := by
      have pos : 1 < p := by rcases choice with h|h <;> omega
      refine ⟨pos,?_⟩
      intro d hd
      have bound:=Nat.le_of_dvd (show 0 < p by omega) hd
      have tab : ∀ i : Fin 6, ∀ j : Fin 6, (j.val=2 ∨ j.val=5) → i.val∣j.val → i.val=1 ∨ i.val=j.val := by decide +kernel
      have pp : p < 6 := by rcases choice with h|h <;> omega
      exact tab ⟨d,by omega⟩ ⟨p,pp⟩ choice hd
    have two:=cp_of_prime (prime 2 (Or.inl rfl)) ok.1
    have five:=cp_of_prime (prime 5 (Or.inr rfl)) ok.2.2
    exact ⟨two,two.mul_left five⟩


  clear cp_of_prime
  have period_scale (h : Nat) : 3*(4*h)=12*h ∧ 4*h*3=12*h ∧ 4*h*15=60*h := by omega

  have even_shape (base m : Nat) (b : base=2 ∨ base=10) (hm : 0 < m) (ok : Clean m) :
      m=1 ∨ (∃ p j, PrimeFactor p ∧ m=p^(j+1)) ∨
        ∃ T, 0 < T ∧ T%2=0 ∧ ReturnsN (base*m) T ∧ 49*T ≤ 96*(base*m) := by
    clear fib0 fib1 fibS fib_power cast_zero divides_cast period index_mod roots split_period inert_period split_index inert_index twice_prime_power inverse_odd cofactor10 phase_of_ret
    by_cases one : m=1
    · exact Or.inl one
    obtain ⟨h,pos,r,_,split⟩:=clean_period m (by omega) ok
    rcases split with oneprime|short
    · exact Or.inr (Or.inl oneprime)
    apply Or.inr;apply Or.inr
    have cp:=coprime_clean ok
    rcases b with b|b <;> subst base
    · refine ⟨12*h,by omega,by omega,?_,by omega⟩
      have two : ReturnsN 2 3 := ret_of_phase (m:=2) (t:=3) (by decide) (by decide +kernel)
      have a:=ret_multiple (m:=2) (T:=3) two (4*h)
      have z:=ret_multiple r 3
      rw [(period_scale h).1] at a
      rw [(period_scale h).2.1] at z
      exact coprime_ret (a:=2) (b:=m) (T:=12*h) cp.1 a z
    · refine ⟨60*h,by omega,by omega,?_,by omega⟩
      have ten : ReturnsN 10 60 := ret_of_phase (m:=10) (t:=60) (by decide) (by decide +kernel)
      have z:=ret_multiple r 15
      rw [(period_scale h).2.2] at z
      exact coprime_ret (a:=10) (b:=m) (T:=60*h) cp.2 (ret_multiple (m:=10) (T:=60) ten h) z

  clear ret_of_phase ret_multiple coprime_ret clean_period coprime_clean period_scale
  have residue_transfer {n t i : Nat} [NeZero n] (hit : n∣fib t+8)
      (same : (phase n t).2=(phase n i).2) : n∣fib i+8 := by
    have h:=cast_zero hit
    apply divides_cast (fib i+8)
    change ((power t).2:Fin n)=((power i).2:Fin n) at same
    change (fib t:Fin n)=(fib i:Fin n) at same
    simpa only [natCast_add,same] using h


  clear divides_cast
  have earlier_of_period {n t P : Nat} (nz : 0 < n) (odd : t%2=1) (pp : 0 < P)
      (even : P%2=0) (short : P < 2*t) (ret : ReturnsN n P) (hit : n∣fib t+8) :
      ∃ i, 0 < i ∧ i < t ∧ n∣fib i+8 := by
    clear fib0 fib1 fibS fib_power cast_zero period roots split_period inert_period split_index inert_index twice_prime_power cofactor10 even_shape
    letI : NeZero n := ⟨by omega⟩
    have rt:=phase_of_ret ret
    by_cases small : P ≤ t
    · have pos : 0 < t%P := by
        by_cases z : t%P=0
        · have d:=Nat.dvd_of_mod_eq_zero z
          have dt:=Nat.dvd_trans (Nat.dvd_of_mod_eq_zero even) d
          omega
        · omega
      exact ⟨t%P,pos,by have :=Nat.mod_lt t pp;omega,residue_transfer hit (congrArg Prod.snd (index_mod rt t))⟩
    · refine ⟨P-t,by omega,by omega,?_⟩
      apply residue_transfer hit
      exact inverse_odd t (P-t) (by omega) (by rw [show t+(P-t)=P by omega];exact rt)

  clear phase_of_ret
  have modulus_check {n m T t : Nat} [NeZero m] (md : m∣n)
      (ret : phase m T=(1,0)) (hit : n∣fib t+8) :
      (phase m (t%T)).2+8=0 := by
    have h:=cast_zero (Nat.dvd_trans md hit)
    rw [natCast_add] at h
    change (phase m t).2+8=0 at h
    rwa [index_mod (m:=m) (T:=T) ret t] at h

  have plus_shape {n : Nat} (even : n%2=0) (hit : n∣fib (n+7)+8) :
      ∃ b m, (b=2 ∨ b=10) ∧ 0 < m ∧ Clean m ∧ n=b*m := by
    clear fib0 fib1 fibS fib_power cast_zero period index_mod roots split_period inert_period split_index inert_index twice_prime_power inverse_odd cofactor10 even_shape residue_transfer earlier_of_period
    have h2:=modulus_check (n:=n) (m:=2) (t:=n+7) (T:=3) (Nat.dvd_of_mod_eq_zero even) (show phase 2 3=(1,0) by decide +kernel) hit
    have tab : ∀ i : Fin 3, (phase 2 i.val).2+8=0 → i.val=0 := by decide +kernel
    have t:=tab ⟨(n+7)%3,Nat.mod_lt _ (by decide)⟩ h2
    change (n+7)%3=0 at t
    have nn : ¬4∣n := by
      intro d
      have h:=modulus_check (n:=n) (m:=4) (t:=n+7) (T:=6) d (show phase 4 6=(1,0) by decide +kernel) hit
      have idx : (n+7)%6=3 := by omega
      rw [idx] at h
      exact (by decide +kernel : (phase 4 3).2+8≠0) h
    have n25 : ¬25∣n := by
      intro d
      have h:=modulus_check (n:=n) (m:=25) (t:=n+7) (T:=100) d (show phase 25 100=(1,0) by decide +kernel) hit
      have idx : (n+7)%100=57 := by omega
      rw [idx] at h
      exact (by decide +kernel : (phase 25 57).2+8≠0) h
    by_cases five : 5∣n
    · refine ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
    · refine ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩


  clear modulus_check
  have even_earlier (n : Nat) (even : n%2=0) (neq : n≠26) (hit : n∣fib (n+7)+8) :
      ∃ i, 0 < i ∧ i < n+7 ∧ n∣fib i+8 := by
    obtain ⟨b,m,bases,pos,ok,eq⟩:=plus_shape even hit
    rcases even_shape b m bases pos ok with one|⟨p,j,hp,hj⟩|⟨T,hT,ev,ret,short⟩
    · subst m;simp only [Nat.mul_one] at eq;subst n
      rcases bases with h|h <;> subst b
      · exact ⟨3,by decide,by decide,by decide +kernel⟩
      · exact False.elim ((by decide +kernel : ¬10∣fib (10+7)+8) hit)
    · subst m;subst n
      rcases bases with h|h <;> subst b
      · obtain ⟨h,e⟩:=twice_prime_power hp (by omega : 0 < j+1) hit
        rw [h,e] at neq
        contradiction
      · exact False.elim (cofactor10 hp j hit)
    · rw [←eq] at ret short
      exact earlier_of_period (by omega) (by omega) hT ev (by omega) ret hit


  clear twice_prime_power cofactor10 plus_shape
  have hit_mod {n m T t : Nat} [NeZero m] (d : m∣n) (ret : phase m T=(1,0))
      (hit : n∣fib t+8) : (phase m (t%T)).2+8=0 := by
    have z:=cast_zero (Nat.dvd_trans d hit)
    rw [natCast_add] at z
    change (phase m t).2+8=0 at z
    rwa [index_mod (m:=m) (T:=T) ret t] at z

  clear cast_zero index_mod
  have minus_shape {n : Nat} (hn : 8 ≤ n) (even : n%2=0) (hit : n∣fib (n-7)+8) :
      n%3=1 ∧ ∃ b m, (b=2 ∨ b=10) ∧ 0 < m ∧ Clean m ∧ n=b*m := by
    clear fib0 fib1 fibS fib_power period roots split_period inert_period split_index inert_index inverse_odd even_shape residue_transfer earlier_of_period even_earlier
    have h2:=hit_mod (n:=n) (m:=2) (t:=n-7) (T:=3) (Nat.dvd_of_mod_eq_zero even) (show phase 2 3=(1,0) by decide +kernel) hit
    have tab : ∀ i : Fin 3, (phase 2 i.val).2+8=0 → i.val=0 := by decide +kernel
    have t:=tab ⟨(n-7)%3,Nat.mod_lt _ (by decide)⟩ h2
    change (n-7)%3=0 at t
    have nn : ¬4∣n := by
      intro d
      have h:=hit_mod (n:=n) (m:=4) (t:=n-7) (T:=6) d (show phase 4 6=(1,0) by decide +kernel) hit
      rw [show (n-7)%6=3 by omega] at h
      exact (by decide +kernel : (phase 4 3).2+8≠0) h
    have n25 : ¬25∣n := by
      intro d
      have h:=hit_mod (n:=n) (m:=25) (t:=n-7) (T:=100) d (show phase 25 100=(1,0) by decide +kernel) hit
      rw [show (n-7)%100=43 by omega] at h
      exact (by decide +kernel : (phase 25 43).2+8≠0) h
    refine ⟨by omega,?_⟩
    by_cases five : 5∣n
    · exact ⟨10,n/10,Or.inr rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩
    · exact ⟨2,n/2,Or.inl rfl,by omega,⟨by omega,by omega,by omega⟩,by omega⟩

  have minus_cofactor {p : Nat} (hp : PrimeFactor p) (c e : Nat) (big : 7 ≤ 2*c*p^e)
      (hit : p∣fib (2*c*p^e-7)+8) :
      p∣5 ∨ p∣fib (2*c+7)+8 ∨ p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
    clear fib0 fib1 fibS fib_power even_shape earlier_of_period even_earlier hit_mod minus_shape
    have pos:=hp.1
    letI : NeZero p := ⟨by omega⟩
    let i:=2*c*p^e-7
    have hi : i+7=2*c*p^e := by dsimp [i];omega
    have atpos (T u : Nat) (ret : phase p T=(1,0)) (eq : 2*c*p^e=T*u+2*c) :
        p∣fib (if 2*c ≤ 7 then 7-2*c else 2*c-7)+8 := by
      by_cases short : 2*c ≤ 7
      · rw [if_pos short]
        have idx : i+(7-2*c)=T*u+0 := by omega
        exact residue_transfer (n:=p) (t:=i) (i:=7-2*c) hit (inverse_odd i (7-2*c) (by omega)
          (by rw [idx,period (m:=p) (T:=T) ret u 0];rfl))
      · rw [if_neg short]
        have idx : i=T*u+(2*c-7) := by omega
        exact residue_transfer (n:=p) (t:=i) (i:=2*c-7) hit (by rw [idx];exact congrArg Prod.snd (period (m:=p) (T:=T) ret u (2*c-7)))
    rcases roots hp with five|split|inert
    · exact Or.inl five
    · obtain ⟨u,hu⟩:=split_index pos e
      exact Or.inr (Or.inr (atpos (p-1) (2*c*u) (split_period pos split) (by rw [hu];grobner)))
    · have ret:=inert_period inert
      rcases inert_index pos e with ⟨u,hu⟩|⟨u,hu⟩
      · exact Or.inr (Or.inr (atpos (2*(p+1)) (c*u) ret (by rw [hu];grobner)))
      · have eq : 2*c*p^e+2*c=2*(p+1)*(c*u+c) := by rw [hu];grobner
        have idx : i+(2*c+7)=2*(p+1)*(c*u+c)+0 := by omega
        exact Or.inr (Or.inl (residue_transfer (n:=p) (t:=i) (i:=2*c+7) hit (inverse_odd i (2*c+7) (by omega)
          (by rw [idx,period (m:=p) (T:=2*(p+1)) ret (c*u+c) 0];rfl))))

  clear period roots split_period inert_period split_index inert_index inverse_odd residue_transfer
  have pow_one_mod3 (p j : Nat) (h : p%3=1) : p^j%3=1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih,h]

  have exceptional107 (j : Nat) (big : 7 ≤ 10*107^(j+1)) :
      ¬10*107^(j+1)∣fib (10*107^(j+1)-7)+8 := by
    clear fib0 fib1 fibS fib_power even_shape earlier_of_period even_earlier minus_shape minus_cofactor pow_one_mod3
    intro hit
    have dv : 214∣10*107^(j+1) := ⟨5*107^j,by rw [Nat.pow_succ];grobner⟩
    have h:=hit_mod (n:=10*107^(j+1)) (m:=214) (T:=72) (t:=10*107^(j+1)-7) dv (show phase 214 72=(1,0) by decide +kernel) hit
    have r (k : Nat) : 107^(k+1)%72=35 ∨ 107^(k+1)%72=1 := by
      induction k with
      | zero => exact Or.inl (by decide)
      | succ k ih =>
        rw [Nat.pow_succ,Nat.mul_mod]
        rcases ih with a|a <;> rw [a] <;> decide
    have mods := r j
    have residues (u : Nat) (lo : 7 ≤ 10*u) (mods : u%72=35 ∨ u%72=1) : (10*u-7)%72=55 ∨ (10*u-7)%72=3 := by omega
    have rem := residues (107^(j+1)) big mods
    rcases rem with k|k <;> rw [k] at h
    · exact (by decide +kernel : (phase 214 55).2+8≠0) h
    · exact (by decide +kernel : (phase 214 3).2+8≠0) h

  clear hit_mod
  have smallprime_shape (b p j : Nat) (base : b=2 ∨ b=10) (hp : PrimeFactor p)
      (ok : Clean (p^(j+1))) (hn : 8 ≤ b*p^(j+1)) (mod3 : (b*p^(j+1))%3=1)
      (hit : b*p^(j+1)∣fib (b*p^(j+1)-7)+8) : False := by
    clear fib0 fib1 fibS fib_power even_shape earlier_of_period even_earlier minus_shape
    have pd : p∣p^(j+1) := ⟨p^j,by rw [Nat.pow_succ,Nat.mul_comm]⟩
    have cp : Clean p := ⟨fun h=>ok.1 (Nat.dvd_trans h pd),
      fun h=>ok.2.1 (Nat.dvd_trans h pd),fun h=>ok.2.2 (Nat.dvd_trans h pd)⟩
    have div := Nat.dvd_trans (Nat.dvd_mul_left_of_dvd pd b) hit
    rcases base with h|h <;> subst b
    · have opts:=minus_cofactor hp 1 (j+1) (by omega) div
      change p∣5 ∨ p∣42 ∨ p∣13 at opts
      have le : p ≤ 42 := by rcases opts with h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
      have tbl : ∀ i : Fin 43, 1 < i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
          (i.val∣5 ∨ i.val∣42 ∨ i.val∣13) → i.val%3=1 := by decide +kernel
      have pr:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 opts
      rw [Nat.mul_mod,pow_one_mod3 p (j+1) pr] at mod3
      contradiction
    · have opts:=minus_cofactor hp 5 (j+1) (by omega) div
      change p∣5 ∨ p∣1605 ∨ p∣10 at opts
      have sel : p∣2 ∨ p∣3 ∨ p∣5 ∨ p∣107 := by
        rcases opts with five|x|y
        · exact Or.inr (Or.inr (Or.inl five))
        · rcases hp.2 3 535 x with three|rest
          · exact Or.inr (Or.inl three)
          rcases hp.2 5 107 rest with five|larger
          · exact Or.inr (Or.inr (Or.inl five))
          · exact Or.inr (Or.inr (Or.inr larger))
        · rcases hp.2 2 5 y with two|five
          · exact Or.inl two
          · exact Or.inr (Or.inr (Or.inl five))
      have le : p ≤ 107 := by rcases sel with h|h|h|h <;> have :=Nat.le_of_dvd (by decide) h <;> omega
      have tbl : ∀ i : Fin 108, 1 < i.val → ¬2∣i.val → ¬3∣i.val → ¬5∣i.val →
          (i.val∣2 ∨ i.val∣3 ∨ i.val∣5 ∨ i.val∣107) → i.val=107 := by decide +kernel
      have fin:=tbl ⟨p,by omega⟩ hp.1 cp.1 cp.2.1 cp.2.2 sel
      change p=107 at fin
      subst p
      exact exceptional107 j (Nat.le_trans (by decide : 7 ≤ 8) hn) hit


  clear minus_cofactor pow_one_mod3 exceptional107
  have minus_even_earlier (n : Nat) (start : 8 ≤ n) (even : n%2=0) (neq : n≠10)
      (hit : n∣fib (n-7)+8) : ∃ i, 0 < i ∧ i < n-7 ∧ n∣fib i+8 := by
    by_cases small : n ≤ 343
    · have tab : ∀ i : Fin 344, 8 ≤ i.val → i.val%2=0 →
          i.val∣(power (i.val-7)).2+8 → i.val=10 := by decide +kernel
      have eq:=tab ⟨n,by omega⟩ start even (by simpa only [fib_power] using hit)
      exact False.elim (neq eq)
    obtain ⟨mod3,b,m,base,pos,ok,eq⟩:=minus_shape start even hit
    rcases even_shape b m base pos ok with one|⟨p,j,hp,hj⟩|⟨T,positive,ev,ret,short⟩
    · subst m;rcases base with h|h <;> omega
    · subst m;subst n;exact False.elim (smallprime_shape b p j base hp ok start mod3 hit)
    · rw [←eq] at ret short
      exact earlier_of_period (by omega) (by omega) positive ev (by omega) ret hit

  clear fib_power even_shape earlier_of_period minus_shape smallprime_shape
  have agree (n : Nat) : fib n=F n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      match n with
      | 0 => exact fib0.trans F0.symm
      | 1 => exact fib1.trans F1.symm
      | k+2 => rw [fibS,step,ih k (by omega),ih (k+1) (by omega)]
  constructor
  · intro n ev neq hit
    have h:=even_earlier n ev neq (by simpa only [agree] using hit)
    simpa only [agree] using h
  · intro n start ev neq hit
    have h:=minus_even_earlier n start ev neq (by simpa only [agree] using hit)
    simpa only [agree] using h


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214792.main := by
  intro oddMinus oddPlus n member composite
  obtain ⟨positive,side⟩:=member
  obtain ⟨evenPlus,evenMinus⟩:=even_first_hits Nat.fib Nat.fib_zero Nat.fib_one (fun _ => Nat.fib_add_two)
  have contradicts (k : ℕ) (least : IsLeast (OMA.S_oeis_a214792.K n) k)
      (earlier : ∃ i : ℕ, 0 < i ∧ i < k-1 ∧ n ∣ Nat.fib i+8) : False := by
    obtain ⟨i,pos,lt,dvd⟩:=earlier
    have mem : i+1 ∈ OMA.S_oeis_a214792.K n := by
      exact ⟨by omega,by simpa only [Nat.add_sub_cancel] using dvd⟩
    have bd:=least.2 mem
    omega
  rcases side with minus|plus
  · have lo:=minus.1.1
    have orig:=minus.1.2
    change 2 ≤ n-6 at lo
    change n∣Nat.fib (n-6-1)+8 at orig
    rw [show n-6-1=n-7 by omega] at orig
    by_cases ten : n=10
    · exact Or.inl ten
    apply False.elim
    apply contradicts (n-6) minus
    rw [show n-6-1=n-7 by omega]
    by_cases ev : n%2=0
    · exact evenMinus n (by omega) ev ten orig
    · exact oddMinus n (by omega) (by omega) composite orig
  · have orig:=plus.1.2
    change n∣Nat.fib (n+8-1)+8 at orig
    rw [show n+8-1=n+7 by omega] at orig
    by_cases twentySix : n=26
    · exact Or.inr twentySix
    apply False.elim
    apply contradicts (n+8) plus
    rw [show n+8-1=n+7 by omega]
    by_cases ev : n%2=0
    · exact evenPlus n ev twentySix orig
    · exact oddPlus n positive (by omega) composite orig

end OMA.R_oeis_a214792_R1
