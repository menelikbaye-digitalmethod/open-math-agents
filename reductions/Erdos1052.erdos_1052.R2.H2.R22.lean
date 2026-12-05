import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

/-!
For a fixed odd core, a star of Mersenne-prime leaves has bounded binary
exponent because each leaf divides the same affine expression in a power of
two. Reducing that power modulo the leaf's Mersenne exponent gives a
uniform bound on every leaf.

One ordinary prime chain may hang from the same root. Its first prime is
bounded. The same leaf estimates bound the terminal affine error, and a
repeated bounded error gives a repeated multiplier pattern in the residue
field of an earlier prime. This bounds the length of the chain. The chain
lemmas are the bounded-error argument from the one-chain reduction.
-/

namespace UnitaryStarChain

theorem two_le_pow {t : ℕ} (ht : 0 < t) : (2 : ℤ) ≤ 2 ^ t := by
  simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (show 1 ≤ t by omega)

theorem good_prefix {D B L : ℕ} (positive : 0 < D) (t : ℕ → ℕ) (e : ℕ → ℤ)
    (bounded : ∀ i ≤ L, -(B : ℤ) ≤ e i ∧ e i ≤ B)
    (step : ∀ i < L, 0 < t i ∧ e (i+1) + D = (2 : ℤ) ^ t i * e i)
    {i : ℕ} (room : i + (2*B+1) ≤ L) : 0 < e i ∧ e i ≤ D := by
  have iLe : i ≤ L := by omega
  constructor
  · by_contra! nonpositive
    have descent : ∀ k, i+k ≤ L → e (i+k) + k ≤ e i ∧ e (i+k) ≤ 0 := by
      intro k
      induction k with
      | zero => intro _; simpa using And.intro (le_refl (e i)) nonpositive
      | succ k ih =>
        intro enough
        have fewer : i+k ≤ L := by omega
        obtain ⟨rate, nonpos⟩ := ih fewer
        obtain ⟨exp, eq⟩ := step (i+k) (by omega)
        have signed := mul_le_mul_of_nonpos_right (two_le_pow exp) nonpos
        have same : i + (k+1) = i+k+1 := by omega
        rw [same]
        push_cast
        constructor <;> omega
    obtain ⟨lower,_⟩ := bounded (i + (2*B+1)) room
    obtain ⟨dec,_⟩ := descent (2*B+1) room
    have upper := (bounded i iLe).2
    push_cast at dec
    omega
  · by_contra! large
    have ascent : ∀ k, i+k ≤ L → e i + k ≤ e (i+k) ∧ D < e (i+k) := by
      intro k
      induction k with
      | zero => intro _; simpa using And.intro (le_refl (e i)) large
      | succ k ih =>
        intro enough
        have fewer : i+k ≤ L := by omega
        obtain ⟨rate, above⟩ := ih fewer
        obtain ⟨exp, eq⟩ := step (i+k) (by omega)
        have signed := mul_le_mul_of_nonneg_right (two_le_pow exp)
          (show 0 ≤ e (i+k) by omega)
        have same : i + (k+1) = i+k+1 := by omega
        rw [same]
        push_cast
        constructor <;> omega
    obtain ⟨_,upper⟩ := bounded (i + (2*B+1)) room
    obtain ⟨inc,_⟩ := ascent (2*B+1) room
    have lower := (bounded i iLe).1
    push_cast at inc
    omega

theorem exponent_unique {D x : ℤ} {s t : ℕ} (hx : 0 < x)
    (slo : D < (2 : ℤ)^s*x) (shi : (2 : ℤ)^s*x ≤ 2*D)
    (tlo : D < (2 : ℤ)^t*x) (thi : (2 : ℤ)^t*x ≤ 2*D) : s=t := by
  have impossible {a b : ℕ} (ab : a < b)
      (al : D < (2 : ℤ)^a*x) (bh : (2 : ℤ)^b*x ≤ 2*D) : False := by
    have powers := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2)
      (show a+1 ≤ b by omega)
    have prod := mul_le_mul_of_nonneg_right powers hx.le
    rw [pow_succ, mul_right_comm] at prod
    linarith
  rcases lt_trichotomy s t with earlier | eq | later
  · exact (impossible earlier slo thi).elim
  · exact eq
  · exact (impossible later tlo shi).elim

theorem good_deterministic {D : ℕ} {x y z : ℤ} {s t : ℕ}
    (hx : 0 < x) (hy : 0 < y ∧ y ≤ D) (hz : 0 < z ∧ z ≤ D)
    (hs : y + D = (2 : ℤ)^s*x) (ht : z + D = (2 : ℤ)^t*x) :
    s=t ∧ y=z := by
  have eq : s=t := exponent_unique (D := (D : ℤ)) (s := s) (t := t) hx (by rw [← hs]; omega) (by rw [← hs]; omega)
    (by rw [← ht]; omega) (by rw [← ht]; omega)
  exact ⟨eq, by rw [eq] at hs; omega⟩

theorem finite_collision {D : ℕ} (e : ℕ → ℤ)
    (inBounds : ∀ i ≤ D, 0 < e i ∧ e i ≤ D) :
    ∃ i j : ℕ, i < j ∧ j ≤ D ∧ e i = e j := by
  classical
  let f : Fin (D+1) → Fin D := fun i =>
    ⟨(e i).toNat-1, by
      obtain ⟨low,high⟩ := inBounds i (by have := i.isLt; omega)
      omega⟩
  have ne : ¬ Function.Injective f := by
    intro injective
    have size := Fintype.card_le_of_injective f injective
    simp only [Fintype.card_fin] at size
    omega
  rw [Function.not_injective_iff] at ne
  obtain ⟨i,j,same,different⟩ := ne
  have eq : e i=e j := by
    have hv := congrArg Fin.val same
    change (e i).toNat-1 = (e j).toNat-1 at hv
    obtain ⟨li,hi⟩ := inBounds i (by have := i.isLt; omega)
    obtain ⟨lj,hj⟩ := inBounds j (by have := j.isLt; omega)
    omega
  rcases lt_or_gt_of_ne different with ij | ji
  · exact ⟨i,j,ij,by have := j.isLt; omega,eq⟩
  · exact ⟨j,i,ji,by have := i.isLt; omega,eq.symm⟩

theorem bounded_multiplier {D : ℕ} {x y : ℤ} {t : ℕ}
    (hx : 0 < x) (hy : y ≤ D) (eq : y+D = (2 : ℤ)^t*x) :
    (2 : ℕ)^t ≤ 2*D := by
  have one : 1 ≤ x := by omega
  have up : (2 : ℤ)^t * 1 ≤ (2 : ℤ)^t*x :=
    mul_le_mul_of_nonneg_left one (by positivity)
  have hi : (2 : ℤ)^t ≤ 2*(D : ℤ) := by omega
  exact_mod_cast hi

open Function

theorem finite_return {X : Type*} [Fintype X] (f : X → X) (hf : Injective f) (x : X) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card X ∧ f^[k] x=x := by
  let g : Fin (Fintype.card X+1) → X := fun i => f^[i.val] x
  have notInjective : ¬ Injective g := by
    intro hi
    have size := Fintype.card_le_of_injective g hi
    simp only [Fintype.card_fin] at size
    omega
  obtain ⟨i,j,heq,hne⟩ := Function.not_injective_iff.mp notInjective
  have repeatValue (a b : Fin (Fintype.card X+1)) (ab : a < b) (same : g a=g b) :
      ∃ k, 0 < k ∧ k ≤ Fintype.card X ∧ f^[k] x=x := by
    have av : a.val < b.val := ab
    have bv := b.isLt
    let k := b.val-a.val
    have eq : a.val+k=b.val := by dsimp [k]; omega
    change f^[a.val] x=f^[b.val] x at same
    rw [← eq,Function.iterate_add_apply] at same
    exact ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,((hf.iterate a.val) same).symm⟩
  rcases lt_or_gt_of_ne hne with ij | ji
  · exact repeatValue i j ij heq
  · exact repeatValue j i ji heq.symm

theorem same_good_path {N D : ℕ} (t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    {i h : ℕ} (equal : e i=e (i+h)) :
    ∀ s, i+h+s ≤ N → e (i+s)=e (i+h+s) := by
  intro s
  induction s with
  | zero => intro _; simpa using equal
  | succ s ih =>
    intro enough
    have same := ih (by omega)
    have a : i+s < N := by omega
    have b : i+h+s < N := by omega
    have eq := step (i+h+s) b
    rw [← same] at eq
    have paired := good_deterministic (good _ a.le).1 (good _ (by omega)) (good _ (by omega))
      (step (i+s) a) eq
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using paired.2

theorem same_good_exponents {N D : ℕ} (t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    {i h : ℕ} (equal : e i=e (i+h)) {s : ℕ} (enough : i+h+s < N) :
    t (i+s)=t (i+h+s) := by
  have a : i+s < N := by omega
  have same := same_good_path t e good step equal s enough.le
  have eq := step (i+h+s) enough
  rw [← same] at eq
  exact (good_deterministic (good _ a.le).1 (good _ (by omega)) (good _ (by omega))
    (step (i+s) a) eq).1

theorem same_blocks {N D : ℕ} (t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    {i h : ℕ} (equal : e i=e (i+h)) (k j : ℕ)
    (hj : j < h) (room : i+h*(k+1) ≤ N) :
    t (i+h*k+j)=t (i+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change i+h*(k+1+1) ≤ N at room
    rw [Nat.mul_succ] at room ⊢
    have room' : i+h*(k+1) ≤ N := by omega
    have blocksEq : h*(k+1)=h*k+h := Nat.mul_succ h k
    have enough : i+h+(h*k+j) < N := by omega
    have current := same_good_exponents t e good step equal enough
    have eq : i+h+(h*k+j)=i+(h*k+h)+j := by omega
    have eq' : i+(h*k+j)=i+h*k+j := by omega
    rw [eq,eq'] at current
    exact current.symm.trans (ih room')

private def run {R : Type*} [Ring R] (t : ℕ → ℕ) (a : ℕ) : ℕ → R → R
  | 0,x => x
  | k+1,x => (2 : R)^t (a+k) * run t a k x - 1

theorem run_same {R : Type*} [Ring R] (t : ℕ → ℕ) {a b l : ℕ}
    (same : ∀ j < l, t (a+j)=t (b+j)) (x : R) :
    run t a l x=run t b l x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [run,same l (by omega),ih (fun j hj => same j (by omega))]

theorem run_injective {r : ℕ} [Fact r.Prime] (oddPrime : r ≠ 2) (t : ℕ → ℕ) (a l : ℕ) :
    Injective (run (R := ZMod r) t a l) := by
  have prime : r.Prime := Fact.out
  have two : (2 : ZMod r) ≠ 0 := by
    rw [← Nat.cast_two,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun divides => oddPrime ((Nat.dvd_prime Nat.prime_two).mp divides |>.resolve_left
      prime.ne_one)
  induction l with
  | zero => exact injective_id
  | succ l ih =>
    intro x y eq
    simp only [run] at eq
    have product := sub_left_inj.mp eq
    exact ih (mul_left_cancel₀ (pow_ne_zero _ two) product)

theorem run_value (p t : ℕ → ℕ) {N : ℕ}
    (relation : ∀ i < N, p (i+1)+1=(2 : ℕ)^t i*p i)
    (r a l : ℕ) (bound : a+l ≤ N) :
    run t a l (p a : ZMod r)=(p (a+l) : ZMod r) := by
  induction l with
  | zero => simp [run]
  | succ l ih =>
    have eq := congrArg (fun z : ℕ => (z : ZMod r)) (relation (a+l) (by omega))
    push_cast at eq
    have adjusted : a+(l+1)=a+l+1 := by omega
    simp only [run,ih (by omega),adjusted]
    exact (eq_sub_iff_add_eq.mpr eq).symm

theorem run_by_period {N D : ℕ} (p t : ℕ → ℕ) (e : ℕ → ℤ)
    (good : ∀ i ≤ N, 0 < e i ∧ e i ≤ D)
    (step : ∀ i < N, e (i+1)+D=(2 : ℤ)^t i*e i)
    (relation : ∀ i < N, p (i+1)+1=(2 : ℕ)^t i*p i)
    {i h : ℕ} (equal : e i=e (i+h)) (r k : ℕ) (bound : i+h*k ≤ N) :
    (run (R := ZMod r) t i h)^[k] (p i : ZMod r)=(p (i+h*k) : ZMod r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have short : i+h*k ≤ N := by
      rw [Nat.mul_succ] at bound
      omega
    have pair : i+h*k+h ≤ N := by
      rw [Nat.mul_succ] at bound
      omega
    rw [Function.iterate_succ_apply',ih short]
    have exponents : ∀ j < h, t (i+j)=t ((i+h*k)+j) :=
      fun j hj => (same_blocks t e good step equal k j hj bound).symm
    rw [run_same t exponents,run_value p t relation r (i+h*k) h pair,Nat.mul_succ]
    rw [Nat.add_assoc]

/-- A finite prime chain with bounded integral affine errors has uniformly
    bounded length, once its first prime, the error denominator, and the
    error bound are fixed. -/
theorem bounded_prime_chain (start D B : ℕ) (Dpos : 0 < D)
    (L : ℕ) (p t : ℕ → ℕ) (e : ℕ → ℤ) :
      p 0=start →
      (∀ i ≤ L, (p i).Prime ∧ p i≠2) →
      (∀ i ≤ L, -(B : ℤ) ≤ e i ∧ e i ≤ B) →
      (∀ i < L, 0 < t i ∧ p (i+1)+1=(2 : ℕ)^t i*p i ∧
        e (i+1)+D=(2 : ℤ)^t i*e i) →
      L ≤ D+D*((2*D)^D*start)+(2*B+1) := by
  let M := (2*D)^D*start
  let N := D+D*M
  change _ → _ → _ → _ → L ≤ N+(2*B+1)
  intro initial primes bounded step
  by_contra! long
  have nLe : N ≤ L := by omega
  have dLe : D ≤ N := by dsimp [N]; omega
  have good (i : ℕ) (hi : i ≤ N) : 0 < e i ∧ e i ≤ D :=
    good_prefix Dpos t e bounded (fun j hj => ⟨(step j hj).1,(step j hj).2.2⟩)
      (by omega)
  have es (i : ℕ) (hi : i < N) : e (i+1)+D=(2 : ℤ)^t i*e i :=
    (step i (hi.trans_le nLe)).2.2
  have ps (i : ℕ) (hi : i < N) : p (i+1)+1=(2 : ℕ)^t i*p i :=
    (step i (hi.trans_le nLe)).2.1
  have small (j : ℕ) (hj : j ≤ D) : p j ≤ (2*D)^j*start := by
    induction j with
    | zero => simp [initial]
    | succ j ih =>
      have jn : j < N := by omega
      have coeff := bounded_multiplier (good j jn.le).1 (good (j+1) (by omega)).2
        (es j jn)
      have mulBound := Nat.mul_le_mul_right (p j) coeff
      have next : p (j+1) ≤ (2*D)*p j := by have rel := ps j jn; omega
      refine next.trans ((Nat.mul_le_mul_left (2*D) (ih (by omega))).trans_eq ?_)
      rw [pow_succ']
      ring
  obtain ⟨i,j,ij,jd,repeatState⟩ := finite_collision e
    (fun x hx => good x (hx.trans dLe))
  let h := j-i
  have hPos : 0 < h := by dsimp [h]; omega
  have hLe : h ≤ D := by dsimp [h]; omega
  have addH : i+h=j := by dsimp [h]; omega
  have states : e i=e (i+h) := by rwa [addH]
  let r := p i
  have rp : r.Prime ∧ r≠2 := primes i (by omega)
  let : Fact r.Prime := ⟨rp.1⟩
  have rLe : r ≤ M := by
    apply (small i (by omega)).trans
    apply Nat.mul_le_mul_right start
    exact pow_le_pow_right₀ (by omega) (by omega)
  let f := run (R := ZMod r) t i h
  obtain ⟨cycles,cp,cr,returnZero⟩ :=
    finite_return f (run_injective rp.2 t i h) (0 : ZMod r)
  have productLe : h*cycles ≤ D*M := Nat.mul_le_mul hLe (cr.trans (by simpa using rLe))
  have inRange : i+h*cycles ≤ N := by dsimp [N]; omega
  have primeRange : i+h*cycles ≤ L := inRange.trans nLe
  have z := run_by_period p t e good es ps states r cycles inRange
  have z0 : (p i : ZMod r)=0 := ZMod.natCast_self r
  rw [z0] at z
  change f^[cycles] 0 = (p (i+h*cycles) : ZMod r) at z
  rw [returnZero] at z
  have divides : r ∣ p (i+h*cycles) := (ZMod.natCast_eq_zero_iff _ _).mp z.symm
  have eq := ((Nat.dvd_prime (primes _ primeRange).1).mp divides).resolve_left rp.1.ne_one
  have rise (a : ℕ) (ha : a < L) : p a < p (a+1) := by
    obtain ⟨tp,eqp,_⟩ := step a ha
    have twoPow : 2 ≤ (2 : ℕ)^t a := by
      simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ t a by omega)
    have cc := Nat.mul_le_mul_right (p a) twoPow
    have positive := (primes a ha.le).1.two_le
    omega
  have riseAll (a k : ℕ) (ak : a+k ≤ L) : p a ≤ p (a+k) := by
    induction k with
    | zero => simp
    | succ k ih => exact (ih (by omega)).trans (rise (a+k) (by omega)).le
  have positiveProduct : 0 < h*cycles := Nat.mul_pos hPos cp
  have ii := rise i (by omega)
  have jj := riseAll (i+1) (h*cycles-1) (by omega)
  have same : i+1+(h*cycles-1)=i+h*cycles := by omega
  rw [same] at jj
  have impossible := ii.trans_le jj
  change p i=p (i+h*cycles) at eq
  omega

open scoped BigOperators

private def chainWeight (t : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i,t j

theorem exponent_le_two_power (n : ℕ) : n ≤ (2 : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have po : 0 < (2 : ℕ)^n := by positivity
    omega

end UnitaryStarChain

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R22

open Finset

private theorem mersenne_power_period {p s : ℕ} (shape : p+1=2^s) (N : ℕ) :
    (2:ℕ)^N ≡ 2^(N%s) [MOD p] := by
  have one : (2:ℕ)^s ≡ 1 [MOD p] := by
    symm
    apply (Nat.modEq_iff_dvd' (by omega : 1≤(2:ℕ)^s)).mpr
    rw [←shape,Nat.add_sub_cancel]
  let j := N/s
  let r := N%s
  have dec : s*j+r=N := by
    dsimp [j,r]
    rw [Nat.add_comm,Nat.mod_add_div]
  have times : ((2:ℕ)^s)^j * 2^r ≡ 2^r [MOD p] := by
    simpa only [one_pow,one_mul] using (one.pow j).mul_right (2^r)
  rw [←pow_mul,←pow_add,dec] at times
  exact times

/-- A large Mersenne number cannot divide a positive fixed affine function
of an arbitrary power of two. This does not require the Mersenne number itself
to be prime. -/
theorem mersenne_divisor_bound {p s K B N : ℕ} (pPos : 0<p) (sPos : 0<s)
    (Kpos : 0<K) (Bpos : 0<B) (shape : p+1=2^s) (divides : p∣K*2^N+B) :
    p ≤ K*(K+2*B)+B := by
  let r := N%s
  let a : ℕ := 2^r
  let b : ℕ := 2^(s-r)
  have rSmall : r<s := Nat.mod_lt _ sPos
  have aPos : 0<a := by positivity
  have bBig : 2≤b := by
    have nr : 0 < s - r := Nat.sub_pos_of_lt rSmall
    have z : (2:ℕ)^1 ≤ 2^(s-r) := Nat.pow_le_pow_right (by decide) nr
    simpa only [pow_one] using z
  have prodEq : a*b=p+1 := by
    dsimp only [a,b]
    rw [←pow_add,Nat.add_sub_of_le rSmall.le,←shape]
  have aLe : a≤p := by
    have le := Nat.mul_le_mul_left a bBig
    omega
  have powEq : (2:ℕ)^N ≡ a [MOD p] := mersenne_power_period shape N
  have eq : K*2^N+B ≡ K*a+B [MOD p] := (powEq.mul_left K).add_right B
  have ad : p∣K*a+B := Nat.modEq_zero_iff_dvd.mp
    (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr divides))
  obtain ⟨m,hm⟩ := ad
  have mBound : m≤K+B := by
    apply Nat.le_of_mul_le_mul_left (c:=p) _ pPos
    calc
      p*m = K*a+B := hm.symm
      _ ≤ (K+B)*a := by
        rw [add_mul]
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left B (show 1≤a by omega)) _
      _ ≤ p*(K+B) := by rw [Nat.mul_comm p]; exact Nat.mul_le_mul_left _ aLe
  have combine : a*(b*m)=K*a+(B+m) := by
    rw [←Nat.mul_assoc,prodEq,add_mul,one_mul,←hm,add_assoc]
  have left : a∣K*a+(B+m) := combine ▸ dvd_mul_right _ _
  have small : a∣B+m := by
    simpa using Nat.dvd_sub left (dvd_mul_left a K)
  have aBound : a≤K+2*B := (Nat.le_of_dvd (by omega : 0<B+m) small).trans (by omega)
  have lim := Nat.mul_le_mul_left K aBound
  exact (Nat.le_of_dvd (by positivity : 0<K*a+B) (Nat.modEq_zero_iff_dvd.mp
    (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr divides)))).trans (by omega)

/-- Divide out the root's power of two. Each leaf is a bounded divisor of
a fixed affine expression, even though the number of leaves is unrestricted. -/
theorem star_leaves_bounded {D K L Q A t : ℕ} (Dpos : 0<D) (Kpos : 0<K)
    (leaves : Finset ℕ) (root : Q+1=2^t*L*(∏ p ∈ leaves,p))
    (balance : D*Q=K*(2^A+1)) (large : D+K<A) :
    t≤D+K ∧ (∃ B : ℕ, 0 < B ∧ B ≤ D+K ∧ D*L*(∏ p ∈ leaves,p)=K*2^(A-t)+B) ∧
      (∀ p ∈ leaves, 0<p → ∀ s : ℕ, 0<s → p+1=2^s → p≤K*(K+2*(D+K))+(D+K)) := by
  let S := ∏ p ∈ leaves,p
  have eq : 2^t*(D*L*S)=K*2^A+(D+K) := by
    change Q+1=2^t*L*S at root
    linear_combination balance - D*root
  have tA : t≤A := by
    by_contra! h
    have dvdL : (2:ℕ)^A ∣ 2^t*(D*L*S) := (pow_dvd_pow 2 h.le).trans (dvd_mul_right _ _)
    rw [eq] at dvdL
    have dv : (2:ℕ)^A∣D+K := by
      simpa using Nat.dvd_sub dvdL (dvd_mul_left (2^A) K)
    have md := Nat.le_of_dvd (show 0<D+K by omega) dv
    have powLower : A<2^A := Nat.lt_two_pow_self
    omega
  let a := A-t
  have split : A=t+a := by dsimp [a]; omega
  have eqFactor : K*2^A=2^t*(K*2^a) := by rw [split,pow_add]; ring
  have powerDiv : (2:ℕ)^t∣D+K := by
    have q : (2:ℕ)^t∣K*2^A+(D+K) := eq ▸ dvd_mul_right _ _
    have r : (2:ℕ)^t∣K*2^A := by rw [eqFactor]; exact dvd_mul_right _ _
    simpa using Nat.dvd_sub q r
  obtain ⟨B,hB⟩ := powerDiv
  have Bpos : 0<B := by
    by_contra! z
    have z' : B=0 := by omega
    simp [z'] at hB
    omega
  have p2 : 0<(2:ℕ)^t := by positivity
  have Bbound : B≤D+K := by
    rw [hB]
    simpa using Nat.mul_le_mul_right B (show 1≤(2:ℕ)^t by omega)
  have tBound : t≤D+K := by
    have lower : t<(2:ℕ)^t := Nat.lt_two_pow_self
    exact lower.le.trans (Nat.le_of_dvd (by omega) ⟨B,hB⟩)
  have reduced : D*L*S=K*2^a+B := by
    apply Nat.eq_of_mul_eq_mul_left p2
    rw [eq,eqFactor,hB,mul_add]
  refine ⟨tBound,⟨B,Bpos,Bbound,reduced⟩,?_⟩
  intro p hp ppos s spos shape
  have divides : p∣K*2^a+B := by
    rw [←reduced]
    exact (Finset.dvd_prod_of_mem id hp).trans (dvd_mul_left _ _)
  have bound := mersenne_divisor_bound ppos spos Kpos Bpos shape divides
  exact bound.trans (by gcongr)

private theorem factorial_Icc (m : ℕ) : (∏ p ∈ Icc 1 m,p) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have eq : Icc 1 (m+1)=insert (m+1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc,mem_insert]
      omega
    rw [eq,Finset.prod_insert (by simp),ih,Nat.factorial_succ]

/-- A positive constant bounds the corresponding binary exponent when the
odd multipliers and the size of the possible leaves are fixed. -/
theorem star_exponent_bounded {D K L Q A t : ℕ} (Dpos : 0<D) (Kpos : 0<K)
    (leaves : Finset ℕ) (prime_data : ∀ p ∈ leaves, p.Prime ∧ ∃ s : ℕ, 0<s ∧ p+1=2^s)
    (root : Q+1=2^t*L*(∏ p ∈ leaves,p))
    (balance : D*Q=K*(2^A+1)) :
    A ≤ D+K + D*L*(K*(K+2*(D+K))+(D+K)).factorial := by
  by_cases small : A≤D+K
  · omega
  have big : D+K<A := by omega
  obtain ⟨tBound,_,each⟩ := star_leaves_bounded Dpos Kpos leaves root balance big
  let B := K*(K+2*(D+K))+(D+K)
  let P := ∏ p ∈ leaves,p
  have pBound : P ≤ B.factorial := by
    have inside : leaves ⊆ Finset.Icc 1 B := by
      intro p hp
      obtain ⟨prime,s,spos,shape⟩ := prime_data p hp
      exact Finset.mem_Icc.mpr ⟨prime.pos,each p hp prime.pos s spos shape⟩
    calc
      P ≤ ∏ p ∈ Finset.Icc 1 B,p := Finset.prod_le_prod_of_subset_of_one_le inside
        (fun _ _ => Nat.zero_le _) (fun p hp _ => (Finset.mem_Icc.mp hp).1)
      _ = B.factorial := factorial_Icc B
  have ceiling : 2^A ≤ 2^t*(D*L*B.factorial) := by
    have h : 2^t*(D*L*P)=K*2^A+D+K := by
      change Q+1=2^t*L*P at root
      linear_combination balance - D*root
    have one : 1≤K := Kpos
    have low : 2^A ≤ K*2^A := by
      simpa using Nat.mul_le_mul_right ((2:ℕ)^A) one
    have high : 2^t*(D*L*P) ≤ 2^t*(D*L*B.factorial) := by gcongr
    omega
  have hPow : (2:ℕ)^A = 2^t * 2^(A-t) := by rw [←pow_add]; congr 1; omega
  rw [hPow] at ceiling
  have remains := Nat.le_of_mul_le_mul_left ceiling (by positivity : 0<(2:ℕ)^t)
  have lower : A-t<(2:ℕ)^(A-t) := Nat.lt_two_pow_self
  change A ≤ D+K+D*L*B.factorial
  omega

private theorem odd_coefficients_determine_exponent {a b s t : ℕ} (aOdd : Odd a) (bOdd : Odd b)
    (same : 2^s*a=2^t*b) : s=t := by
  induction s generalizing t with
  | zero =>
    cases t with
    | zero => rfl
    | succ t =>
      have obstruct := Nat.odd_iff.mp aOdd
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at same
      omega
  | succ s ih =>
    cases t with
    | zero =>
      have obstruct := Nat.odd_iff.mp bOdd
      rw [pow_zero,one_mul,pow_succ',mul_assoc] at same
      omega
    | succ t =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc] at same
      exact congrArg Nat.succ (ih (Nat.eq_of_mul_eq_mul_left (by decide) same))

private theorem star_balance {U D Q L A t W P : ℕ} (Upos : 0<U)
    (Dodd : Odd D) (Qodd : Odd Q) (Lodd : Odd L)
    (Apos : 0<A) (Ppos : 0<P)
    (root : Q+1=2^t*L*P)
    (identity : (2^A+1)*U*((Q+1)*2^W)=2^(A+1)*D*Q*P) :
    ∃ v o K : ℕ, U=2^v*o ∧ Odd o ∧ K=o*L ∧
      v+t+W=A+1 ∧ 0<K ∧ K≤U*D ∧ L≤D ∧ D*Q=K*(2^A+1) := by
  obtain ⟨v,o,oOdd,uShape⟩ := Nat.exists_eq_two_pow_mul_odd Upos.ne'
  have oPos : 0<o := by obtain ⟨x,eq⟩ := oOdd; omega
  have lPos : 0<L := by obtain ⟨x,eq⟩ := Lodd; omega
  have dPos : 0<D := by obtain ⟨x,eq⟩ := Dodd; omega
  let K := o*L
  have kOdd : Odd K := oOdd.mul Lodd
  have binaryOdd : Odd (2^A+1) := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero Apos.ne'
    rw [pow_succ']
    exact ⟨2^v,by ring⟩
  have cancel : 2^(v+t+W)*(K*(2^A+1))=2^(A+1)*(D*Q) := by
    apply Nat.eq_of_mul_eq_mul_right Ppos
    rw [root,uShape] at identity
    dsimp only [K]
    rw [pow_add,pow_add]
    linear_combination identity
  have vShape := odd_coefficients_determine_exponent (kOdd.mul binaryOdd) (Dodd.mul Qodd) cancel
  rw [vShape] at cancel
  have eq : D*Q=K*(2^A+1) := (Nat.eq_of_mul_eq_mul_left (by positivity) cancel).symm
  have lSucc : L∣Q+1 := by
    rw [root]
    exact (dvd_mul_left L (2^t)).trans (dvd_mul_right _ _)
  have lCoprime : L.Coprime Q := by
    apply Nat.coprime_of_dvd
    intro p hp pl pq
    have d := Nat.dvd_sub (pl.trans lSucc) pq
    have sub : Q+1-Q=1 := by omega
    rw [sub] at d
    exact hp.not_dvd_one d
  have ldq : L∣D*Q := by
    rw [eq]
    exact (dvd_mul_left L o).trans (dvd_mul_right _ _)
  have dl : L≤D := Nat.le_of_dvd dPos (lCoprime.dvd_of_dvd_mul_right ldq)
  have oLe : o≤U := by
    rw [uShape]
    have vp : 0<(2:ℕ)^v := by positivity
    simpa using Nat.mul_le_mul_right o (show 1≤(2:ℕ)^v by omega)
  exact ⟨v,o,K,uShape,oOdd,rfl,vShape,Nat.mul_pos oPos lPos,Nat.mul_le_mul oLe dl,dl,eq⟩

private theorem star_bound_in_unitary_product {U D Q L A t W : ℕ}
    (Upos : 0<U) (Dodd : Odd D) (Qodd : Odd Q) (Lodd : Odd L)
    (Apos : 0<A) (leaves : Finset ℕ)
    (each : ∀ p∈leaves,p.Prime ∧ ∃ e : ℕ,0<e ∧ p+1=2^e)
    (root : Q+1=2^t*L*(∏ p∈leaves,p))
    (identity : (2^A+1)*U*((Q+1)*2^W)=2^(A+1)*D*Q*(∏ p∈leaves,p)) :
    A ≤ D+U*D + D*D*((U*D)*((U*D)+2*(D+U*D))+(D+U*D)).factorial := by
  have Spos : 0 < ∏ p∈leaves,p := Finset.prod_pos fun p hp => (each p hp).1.pos
  have Dpos : 0<D := by obtain ⟨z,eq⟩ := Dodd; omega
  obtain ⟨_,_,K,_,_,_,_,kPos,kBound,lBound,balance⟩ :=
    star_balance Upos Dodd Qodd Lodd Apos Spos root identity
  have cap := star_exponent_bounded Dpos kPos leaves each root balance
  have rhs :
      D+K + D*L*(K*(K+2*(D+K))+(D+K)).factorial ≤
        D+U*D + D*D*((U*D)*((U*D)+2*(D+U*D))+(D+U*D)).factorial := by
    apply Nat.add_le_add (Nat.add_le_add_left kBound D)
    apply Nat.mul_le_mul (Nat.mul_le_mul_left D lBound)
    apply Nat.factorial_le
    gcongr
  exact cap.trans rhs

private theorem leaf_numerators {S : Finset ℕ} (each : ∀ p∈S,∃ e : ℕ,0<e ∧ p+1=2^e) :
    ∃ W : ℕ, (∏ p∈S,(p+1))=2^W := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert p S hp ih =>
    obtain ⟨e,_,eq⟩ := each p (mem_insert_self _ _)
    obtain ⟨W,he⟩ := ih (fun q hq => each q (mem_insert_of_mem hq))
    exact ⟨e+W,by rw [Finset.prod_insert hp,eq,he,pow_add]⟩

private abbrev coreProduct (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors,(1+p^c.factorization p)

private theorem coreProduct_pos (c : ℕ) : 0 < coreProduct c :=
  Finset.prod_pos fun _ _ => by positivity

theorem core_expansion {c a : ℕ} (oddC : Odd c) (positive : 0 < a) :
    (∏ p ∈ (2^a*c).primeFactors,(1+p^(2^a*c).factorization p)) =
      (2^a+1)*coreProduct c := by
  have nc : c≠0 := by obtain ⟨t,eq⟩ := oddC; omega
  have noTwo : ¬ 2 ∣ c := by
    intro h
    have zero := Nat.dvd_iff_mod_eq_zero.mp h
    have one := Nat.odd_iff.mp oddC
    omega
  have twoOutside : 2 ∉ c.primeFactors :=
    fun h => noTwo (Nat.dvd_of_mem_primeFactors h)
  have twoPow : (2 : ℕ)^a≠0 := by positivity
  have expanded := Nat.factorization_mul twoPow nc
  have cTwo := Nat.factorization_eq_zero_of_not_dvd noTwo
  have exponentOfTwo : (2^a*c).factorization 2=a := by
    rw [expanded,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,cTwo,add_zero]
  have otherExponents (p : ℕ) (hp : p∈c.primeFactors) :
      (2^a*c).factorization p=c.factorization p := by
    have notTwo : p≠2 := fun eq => twoOutside (eq ▸ hp)
    have ev := Nat.Prime.factorization_pow (k := a) Nat.prime_two
    rw [expanded,Finsupp.add_apply,ev,Finsupp.single_eq_of_ne notTwo,zero_add]
  rw [Nat.primeFactors_mul twoPow nc,Nat.primeFactors_prime_pow positive.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert twoOutside,exponentOfTwo]
  unfold coreProduct
  rw [Nat.add_comm 1]
  congr 1
  apply Finset.prod_congr rfl
  exact fun p hp => by rw [otherExponents p hp]


private abbrev HasLargeMersenneStar (c : ℕ) (S : Finset ℕ) : Prop :=
  ∃ F : Finset ℕ, F ⊆ S ∧ F ⊆ Finset.Icc 3 c ∧
    ∃ Q ∈ S \ F, ∃ t L : ℕ, Odd L ∧
      Q+1=2^t*L*(∏ p∈(S \ F).erase Q,p) ∧
      ∀ p∈(S \ F).erase Q, ∃ e : ℕ,0<e ∧ p+1=2^e

private abbrev AdmissibleSupport (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
  4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
    (∀ p ∈ S,p.Prime ∧ ¬ p ∣ b) ∧
    u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p)

private theorem odd_factors {F : Finset ℕ} (each : ∀ p∈F,Odd p) :
    Odd (∏ p∈F,p) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert p F hp ih =>
    rw [Finset.prod_insert hp]
    exact (each p (mem_insert_self _ _)).mul
      (ih (fun q hq => each q (mem_insert_of_mem hq)))

/-- For a fixed odd core, exponents in the Mersenne-star family form a finite
    set, even when the number of stated leaves is unrestricted. -/
theorem finite_large_mersenne_stars (c : ℕ) (oddC : Odd c) :
    {a : ℕ | 0<a ∧ ∃ S,AdmissibleSupport c a S ∧ HasLargeMersenneStar c S}.Finite := by
  classical
  let Subsets := {F : Finset ℕ // F∈(Finset.Icc 3 c).powerset}
  let : Fintype Subsets := by dsimp [Subsets]; infer_instance
  let U (F : Subsets) := coreProduct c*(∏ p∈F.val,(p+1))
  let D (F : Subsets) := c*(∏ p∈F.val,p)
  let K (F : Subsets) := U F*D F
  let cap (F : Subsets) := D F+K F + D F*D F*(K F*(K F+2*(D F+K F))+(D F+K F)).factorial
  have finite : (⋃ F : Subsets, Set.Iic (cap F)).Finite :=
    Set.finite_iUnion fun F => Set.finite_Iic (cap F)
  apply finite.subset
  rintro a ⟨aPos,S,support,⟨F,FS,FBound,Q,hQ,t,L,Lodd,front,leaves⟩⟩
  obtain ⟨_,inside,primes,eq⟩ := support
  let block : Subsets := ⟨F,Finset.mem_powerset.mpr FBound⟩
  let T := (S \ F).erase Q
  have tSub : T ⊆ S := (Finset.erase_subset _ _).trans Finset.sdiff_subset
  have leafData (p : ℕ) (hp : p∈T) :
      p.Prime ∧ ∃ e : ℕ,0<e ∧ p+1=2^e := ⟨(primes p (tSub hp)).1,leaves p hp⟩
  have qS : Q∈S := (Finset.mem_sdiff.mp hQ).1
  have qOdd : Odd Q := (primes Q qS).1.odd_of_ne_two (by
    have lo := (Finset.mem_Icc.mp (inside qS)).1
    omega)
  have dOdd : Odd (D block) := oddC.mul (odd_factors fun p hp =>
    (primes p (FS hp)).1.odd_of_ne_two (by
      have small := (Finset.mem_Icc.mp (FBound hp)).1
      omega))
  have uPos : 0<U block :=
    Nat.mul_pos (coreProduct_pos c) (Finset.prod_pos fun _ _ => by positivity)
  obtain ⟨W,wEq⟩ := leaf_numerators leaves
  change (∏ q ∈ (2^a*c).primeFactors,(1+q^(2^a*c).factorization q))*
        (∏ q ∈ S,(1+q))=(2*(2^a*c))*(∏ q ∈ S,q) at eq
  have numerator :
      (∏ q∈S,(q+1)) = (∏ p∈F,(p+1))*((Q+1)*2^W) := by
    rw [← Finset.prod_sdiff (f:=fun p => p+1) FS,
      ← Finset.prod_erase_mul (S \ F) (fun p => p+1) hQ,wEq]
    ring
  have denominator : (∏ p∈S,p) = (∏ p∈F,p)*Q*(∏ p∈T,p) := by
    rw [← Finset.prod_sdiff (f:=fun p : ℕ => p) FS,← Finset.prod_erase_mul (S \ F) (fun p : ℕ => p) hQ]
    change ((∏ p∈T,p)*Q)*(∏ p∈F,p)=(∏ p∈F,p)*Q*(∏ p∈T,p)
    ring
  have normalized : (2^a+1)*U block*((Q+1)*2^W) =
      2^(a+1)*D block*Q*(∏ p∈T,p) := by
    rw [core_expansion oddC aPos] at eq
    simp only [Nat.add_comm 1] at eq
    rw [numerator,denominator] at eq
    dsimp only [U,D,block]
    rw [pow_succ']
    linear_combination eq
  have bound := star_bound_in_unitary_product uPos dOdd qOdd Lodd aPos T leafData front normalized
  exact Set.mem_iUnion.mpr ⟨block,bound⟩


open UnitaryStarChain

private theorem chain_exponent_bound {D K B H L : ℕ} (Dpos : 0<D) (Bpos : 0<B)
    (p t : ℕ → ℕ)
    (primes : ∀ i ≤ L, (p i).Prime ∧ p i≠2)
    (steps : ∀ i < L, 0 < t i ∧ p (i+1)+1=(2 : ℕ)^t i*p i)
    (endpoint : D*p L=K*2^(H+chainWeight t L)+B) :
    chainWeight t L ≤ (max D B+D)*(D+D*((2*D)^D*p 0)+(2*max D B+1)) := by
  let M := max D B
  let e : ℕ → ℤ := fun i => D*(p i : ℤ)-K*(2 : ℤ)^(H+chainWeight t i)
  have eEnd : e L=B := by
    have endZ : (D : ℤ)*p L=K*(2 : ℤ)^(H+chainWeight t L)+B := by exact_mod_cast endpoint
    dsimp [e]
    rw [endZ]
    ring
  have eStep (i : ℕ) (hi : i < L) : e (i+1)+D=(2 : ℤ)^t i*e i := by
    have rel : (p (i+1) : ℤ)+1=(2 : ℤ)^t i*(p i : ℤ) := by exact_mod_cast (steps i hi).2
    have exponent : H+chainWeight t (i+1)=H+chainWeight t i+t i := by
      simp only [chainWeight,Finset.sum_range_succ,Nat.add_assoc]
    dsimp [e]
    rw [exponent,pow_add]
    linear_combination (D : ℤ)*rel
  have sweep (k : ℕ) (hk : k ≤ L) : 0 < e (L-k) ∧ e (L-k) ≤ M := by
    induction k with
    | zero =>
      simp only [Nat.sub_zero,eEnd]
      exact ⟨by exact_mod_cast Bpos,by exact_mod_cast (le_max_right D B)⟩
    | succ k ih =>
      let i := L-(k+1)
      have eq : i+1=L-k := by dsimp [i]; omega
      have lt : i < L := by dsimp [i]; omega
      have old := ih (by omega)
      rw [← eq] at old
      have rel := eStep i lt
      have expPos : 0 < (2 : ℤ)^t i := by positivity
      have minor : 0 < e i := by
        by_contra! h
        have neg := mul_nonpos_of_nonneg_of_nonpos expPos.le h
        omega
      have gap := mul_le_mul_of_nonneg_right (two_le_pow (steps i lt).1) minor.le
      have dBound : (D : ℤ) ≤ M := by exact_mod_cast (le_max_left D B)
      change 0 < e i ∧ e i ≤ M
      exact ⟨minor,by omega⟩
  have allBounds (i : ℕ) (hi : i ≤ L) : 0 < e i ∧ e i ≤ M := by
    have bound := sweep (L-i) (by omega)
    have eq : L-(L-i)=i := by omega
    rwa [eq] at bound
  have length := bounded_prime_chain (p 0) D M Dpos L p t e rfl primes
    (fun i hi => ⟨by have := (allBounds i hi).1; omega,(allBounds i hi).2⟩)
    (fun i hi => ⟨(steps i hi).1,(steps i hi).2,eStep i hi⟩)
  have term (i : ℕ) (hi : i∈range L) : t i ≤ M+D := by
    have lt := mem_range.mp hi
    have positive := (allBounds i lt.le).1
    have bound := (allBounds (i+1) (by omega)).2
    have product := mul_le_mul_of_nonneg_left (show 1 ≤ e i by omega)
      (show 0 ≤ (2 : ℤ)^t i by positivity)
    have integral : (2 : ℤ)^t i ≤ (M : ℤ)+D := by have rel := eStep i lt; omega
    have mapped : (2 : ℕ)^t i ≤ M+D := by exact_mod_cast integral
    exact (exponent_le_two_power (t i)).trans mapped
  calc
    chainWeight t L ≤ ∑ i ∈ range L,(M+D) := Finset.sum_le_sum term
    _ = (M+D)*L := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ length

private theorem chain_product (p t : ℕ → ℕ) (L : ℕ)
    (steps : ∀ i < L, p (i+1)+1=2^t i*p i) :
    (∏ i∈range (L+1),(p i+1))*p L =
      (p 0+1)*2^(chainWeight t L)*(∏ i∈range (L+1),p i) := by
  induction L with
  | zero => simp [chainWeight]
  | succ L ih =>
    have old := ih (fun i h => steps i (by omega))
    have next := steps L (by omega)
    rw [Finset.prod_range_succ (n:=L+1),Finset.prod_range_succ (n:=L+1),
      show chainWeight t (L+1)=chainWeight t L+t L by simp [chainWeight,Finset.sum_range_succ],
      pow_add,next]
    linear_combination (2 : ℕ)^t L*p (L+1)*old

private abbrev starsChainCap (U D s : ℕ) : ℕ :=
  let Umax := U*(s+1)
  let Kmax := Umax*D
  let J := D+Kmax
  let P := Kmax*(Kmax+2*J)+J
  let Dmax := D*D*P.factorial
  let Mmax := max Dmax J
  J+Umax+(P+1).factorial+(Mmax+Dmax)*(Dmax+Dmax*((2*Dmax)^Dmax*s)+(2*Mmax+1))

private theorem star_and_chain_exponent {U D Q L A t V N s : ℕ}
    (Upos : 0<U) (Dodd : Odd D) (Qodd : Odd Q) (Lodd : Odd L)
    (Apos : 0<A) (leaves : Finset ℕ) (p tau : ℕ → ℕ) (smallStart : p 0 ≤ s)
    (primes : ∀ i ≤ N, (p i).Prime ∧ p i≠2)
    (steps : ∀ i < N, 0 < tau i ∧ p (i+1)+1=2^tau i*p i)
    (each : ∀ r∈leaves,r.Prime ∧ ∃ e : ℕ,0<e ∧ r+1=2^e)
    (leafWeight : (∏ r∈leaves,(r+1))=2^V)
    (root : Q+1=2^t*L*((p N)*(∏ r∈leaves,r)))
    (identity : (2^A+1)*(U*(p 0+1))*((Q+1)*2^(V+chainWeight tau N))=
      2^(A+1)*D*Q*((p N)*(∏ r∈leaves,r))) :
    A ≤ starsChainCap U D s := by
  let Umax := U*(s+1)
  let Kmax := Umax*D
  let J := D+Kmax
  let P := Kmax*(Kmax+2*J)+J
  let Dmax := D*D*P.factorial
  let Mmax := max Dmax J
  change A ≤ J+Umax+(P+1).factorial+(Mmax+Dmax)*
    (Dmax+Dmax*((2*Dmax)^Dmax*s)+(2*Mmax+1))
  have Dpos : 0<D := by obtain ⟨x,h⟩ := Dodd; omega
  have Lpos : 0<L := by obtain ⟨x,h⟩ := Lodd; omega
  have Spos : 0<∏ r∈leaves,r := Finset.prod_pos fun r hr => (each r hr).1.pos
  obtain ⟨v,o,K,uShape,oOdd,kShape,exponents,kPos,kBound,lBound,balance⟩ :=
    star_balance (Nat.mul_pos Upos (by omega)) Dodd Qodd Lodd Apos
      (Nat.mul_pos (primes N le_rfl).1.pos Spos) root identity
  have uk : U*(p 0+1) ≤ Umax := by dsimp [Umax]; gcongr
  have kMax : K ≤ Kmax := kBound.trans (Nat.mul_le_mul_right D uk)
  have hDJ : D+K ≤ J := Nat.add_le_add_left kMax D
  by_cases low : A ≤ J
  · omega
  have front : Q+1=2^t*(L*p N)*(∏ r∈leaves,r) := by rw [root]; ring
  obtain ⟨tBound,⟨B,Bpos,bBound,reduced⟩,bounded⟩ :=
    star_leaves_bounded Dpos kPos leaves front balance (by omega)
  have inside : leaves⊆Icc 1 P := by
    intro r hr
    obtain ⟨pr,e,ePos,eShape⟩ := each r hr
    refine mem_Icc.mpr ⟨pr.pos,(bounded r hr pr.pos e ePos eShape).trans ?_⟩
    dsimp [P]
    gcongr
  have prodBound : (∏ r∈leaves,r) ≤ P.factorial := by
    rw [←factorial_Icc]
    exact prod_le_prod_of_subset_of_one_le inside (fun _ _ => Nat.zero_le _)
      (fun r hr _ => (mem_Icc.mp hr).1)
  have leafBound : V ≤ (P+1).factorial := by
    have lift : leaves.image (fun r => r+1)⊆Icc 1 (P+1) := by
      intro n hn
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
      have h := (mem_Icc.mp (inside hr)).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have h : 2^V ≤ (P+1).factorial := by
      rw [←leafWeight,←factorial_Icc]
      calc
        (∏ r∈leaves,(r+1))=(∏ r∈leaves.image (fun r => r+1),r) := by
          rw [Finset.prod_image]
          intro a _ b _ h
          change a+1=b+1 at h
          omega
        _ ≤ _ := prod_le_prod_of_subset_of_one_le lift (fun _ _ => Nat.zero_le _)
          (fun r hr _ => (mem_Icc.mp hr).1)
    have vLower : V<2^V := Nat.lt_two_pow_self
    omega
  have vBound : v ≤ Umax := by
    have oPos : 0<o := by obtain ⟨x,h⟩ := oOdd; omega
    have lower : v<2^v := Nat.lt_two_pow_self
    have upper : (2:ℕ)^v ≤ 2^v*o := by
      simpa using Nat.mul_le_mul_left ((2:ℕ)^v) (show 1 ≤ o by omega)
    omega
  have vPos : 0<v := by
    by_contra! h
    have vZero : v=0 := by omega
    have bv := (primes 0 (by omega)).1.odd_of_ne_two (primes 0 (by omega)).2
    obtain ⟨x,hx⟩ := bv
    have uEven : Even (U*(p 0+1)) := ⟨U*(x+1),by rw [hx]; ring⟩
    simp [vZero] at uShape
    rw [uShape] at uEven
    obtain ⟨y,hy⟩ := oOdd
    obtain ⟨z,hz⟩ := uEven
    omega
  let D' := D*L*(∏ r∈leaves,r)
  have d'Pos : 0<D' := Nat.mul_pos (Nat.mul_pos Dpos Lpos) Spos
  have d'Bound : D' ≤ Dmax := by dsimp [D',Dmax]; gcongr
  have mBound : max D' B ≤ Mmax := max_le_max d'Bound (bBound.trans hDJ)
  let H := v+V-1
  have difference : A-t=H+chainWeight tau N := by dsimp [H]; omega
  have endpoint : D'*p N=K*2^(H+chainWeight tau N)+B := by
    rw [←difference]
    calc
      D'*p N=D*(L*p N)*(∏ r∈leaves,r) := by dsimp [D']; ring
      _=_ := reduced
  have weight := chain_exponent_bound d'Pos Bpos p tau primes steps endpoint
  have weightBound : chainWeight tau N ≤ (Mmax+Dmax)*
      (Dmax+Dmax*((2*Dmax)^Dmax*s)+(2*Mmax+1)) := by
    apply weight.trans
    gcongr
    omega
  omega


/-- A root with direct Mersenne leaves and one prime chain whose first prime is
bounded in terms of the odd core. Every member of the stated chain belongs
to the support, and the chain is disjoint from the other stated factors. -/
private abbrev HasLargeMersenneStarAndChain (c startBound : ℕ) (S : Finset ℕ) : Prop :=
  ∃ (F T : Finset ℕ) (Q t L N : ℕ) (p tau : ℕ → ℕ),
    let C := (range (N+1)).image p
    F ⊆ Icc 3 c ∧
    S=F ∪ insert Q (T ∪ C) ∧
    Disjoint F (insert Q (T ∪ C)) ∧ Q∉T ∪ C ∧ Disjoint T C ∧
    (Set.InjOn p ↑(range (N+1))) ∧
    p 0 ≤ startBound ∧ Odd L ∧
    (∀ i < N,0<tau i ∧ p (i+1)+1=2^tau i*p i) ∧
    (∀ r∈T,∃ e : ℕ,0<e ∧ r+1=2^e) ∧
    Q+1=2^t*L*(p N*(∏ r∈T,r))

theorem finite_large_stars_and_chains (c startBound : ℕ) (oddC : Odd c) :
    {a : ℕ | 0<a ∧ ∃ S,AdmissibleSupport c a S ∧
      HasLargeMersenneStarAndChain c startBound S}.Finite := by
  classical
  let Subsets := {F : Finset ℕ // F∈(Icc 3 c).powerset}
  let : Fintype Subsets := by dsimp [Subsets]; infer_instance
  let U (F : Subsets) := coreProduct c*(∏ q∈F.val,(q+1))
  let D (F : Subsets) := c*(∏ q∈F.val,q)
  let cap (F : Subsets) := starsChainCap (U F) (D F) startBound
  have finite : (⋃ F : Subsets, Set.Iic (cap F)).Finite :=
    Set.finite_iUnion fun F => Set.finite_Iic (cap F)
  apply finite.subset
  rintro a ⟨aPos,S,support,⟨F,T,Q,t,L,N,p,tau,FBound,partition,outer,qNot,inner,inj,initial,
    lOdd,steps,leaves,front⟩⟩
  obtain ⟨_,inside,primeSupport,eq⟩ := support
  let C := (range (N+1)).image p
  let block : Subsets := ⟨F,mem_powerset.mpr FBound⟩
  have inF : F⊆S := by rw [partition]; exact subset_union_left
  have inT : T⊆S := by
    intro r hr
    rw [partition]
    exact mem_union_right _ (mem_insert_of_mem (mem_union_left _ hr))
  have inC : C⊆S := by
    intro r hr
    rw [partition]
    exact mem_union_right _ (mem_insert_of_mem (mem_union_right _ hr))
  have qS : Q∈S := by rw [partition]; exact mem_union_right _ (mem_insert_self _ _)
  have oddPrime (r : ℕ) (hr : r∈S) : r.Prime ∧ r≠2 := by
    refine ⟨(primeSupport r hr).1,?_⟩
    have bounds := (mem_Icc.mp (inside hr)).1
    omega
  have qOdd := (oddPrime Q qS).1.odd_of_ne_two (oddPrime Q qS).2
  have dOdd : Odd (D block) := oddC.mul (odd_factors fun r hr =>
    (oddPrime r (inF hr)).1.odd_of_ne_two (oddPrime r (inF hr)).2)
  have uPos : 0<U block :=
    Nat.mul_pos (coreProduct_pos c) (prod_pos fun _ _ => by positivity)
  have chainPrimes (i : ℕ) (hi : i ≤ N) : (p i).Prime ∧ p i≠2 := by
    apply oddPrime
    apply inC
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  have leafPrimes (r : ℕ) (hr : r∈T) :
      r.Prime ∧ ∃ e : ℕ,0<e ∧ r+1=2^e := ⟨(oddPrime r (inT hr)).1,leaves r hr⟩
  obtain ⟨V,vEq⟩ := leaf_numerators leaves
  have chainEq := chain_product p tau N (fun i hi => (steps i hi).2)
  have product_partition (f : ℕ → ℕ) :
      (∏ r∈S,f r)=(∏ r∈F,f r)*f Q*(∏ r∈T,f r)*(∏ i∈range (N+1),f (p i)) := by
    change Disjoint F (insert Q (T ∪ C)) at outer
    change Q∉T ∪ C at qNot
    change Disjoint T C at inner
    change S=F ∪ insert Q (T ∪ C) at partition
    rw [partition,prod_union outer,prod_insert qNot,prod_union inner]
    dsimp only [C]
    rw [Finset.prod_image]
    · ring
    · exact fun i hi j hj h => inj hi hj h
  change (∏ q ∈ (2^a*c).primeFactors,(1+q^(2^a*c).factorization q))*
        (∏ q ∈ S,(1+q))=(2*(2^a*c))*(∏ q ∈ S,q) at eq
  rw [core_expansion oddC aPos] at eq
  simp only [Nat.add_comm 1] at eq
  rw [product_partition (fun q => q+1),product_partition (fun q => q),vEq] at eq
  let Fn := ∏ r∈F,(r+1)
  let Fd := ∏ r∈F,r
  let Td := ∏ r∈T,r
  let Cn := ∏ i∈range (N+1),(p i+1)
  let Cd := ∏ i∈range (N+1),p i
  change (2^a+1)*coreProduct c*(Fn*(Q+1)*2^V*Cn) =
    (2*(2^a*c))*(Fd*Q*Td*Cd) at eq
  change Cn*p N=(p 0+1)*2^(chainWeight tau N)*Cd at chainEq
  have chainPos : 0<Cd :=
    prod_pos fun i hi => (chainPrimes i (by have := mem_range.mp hi; omega)).1.pos
  have normalized :
      (2^a+1)*(U block*(p 0+1))*((Q+1)*2^(V+chainWeight tau N))=
        2^(a+1)*D block*Q*(p N*(∏ r∈T,r)) := by
    apply Nat.eq_of_mul_eq_mul_right chainPos
    change ((2^a+1)*(coreProduct c*Fn*(p 0+1))*((Q+1)*2^(V+chainWeight tau N)))*Cd =
      (2^(a+1)*(c*Fd)*Q*(p N*Td))*Cd
    have substitute :
        (2^a+1)*(coreProduct c*Fn)*((Q+1)*2^V)*
          ((p 0+1)*2^(chainWeight tau N)*Cd) =
        (2*(2^a*c))*Fd*Q*Td*Cd*p N := by
      rw [←chainEq]
      linear_combination (p N)*eq
    rw [pow_add,pow_succ']
    linear_combination substitute
  have h := star_and_chain_exponent uPos dOdd qOdd lOdd aPos T p tau initial
    chainPrimes steps leafPrimes vEq front normalized
  exact Set.mem_iUnion.mpr ⟨block,h⟩

private abbrev CoveredSupport (c : ℕ) (S : Finset ℕ) : Prop :=
  HasLargeMersenneStar c S ∨ HasLargeMersenneStarAndChain c (max 5 c) S

/-- The even exponents outside the two types of supports proved finite here. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ Even a ∧ ∃ S, AdmissibleSupport c a S ∧
      ¬ CoveredSupport c S}.Finite

/-- The odd exponents outside the two types of supports proved finite here. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧ ∃ S, AdmissibleSupport c a S ∧
      ¬ CoveredSupport c S}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro ev od c oddC powerful
  have covered := (finite_large_mersenne_stars c oddC).union (finite_large_stars_and_chains c (max 5 c) oddC)
  refine ((ev c oddC powerful).union (od c oddC powerful)).union covered |>.subset ?_
  intro a ha
  change 5 ≤ a ∧ ∃ S, AdmissibleSupport c a S at ha
  obtain ⟨large,S,support⟩ := ha
  by_cases h : CoveredSupport c S
  · rcases h with star | chain
    · exact Or.inr (Or.inl ⟨by omega,S,support,star⟩)
    · exact Or.inr (Or.inr ⟨by omega,S,support,chain⟩)
  · rcases Nat.even_or_odd a with even | odd
    · exact Or.inl (Or.inl ⟨large,even,S,support,h⟩)
    · exact Or.inl (Or.inr ⟨large,odd,S,support,h⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R22
