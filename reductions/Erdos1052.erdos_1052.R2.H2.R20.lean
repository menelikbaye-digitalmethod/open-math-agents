import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

/-!
A fixed odd core only allows finitely many exponents when its large simple
prime factors lie in one chain of the form p(i+1) + 1 = 2^t(i) p(i).
The proof bounds the chain using a finite set of integer errors. A repeated
error repeats the subsequent exponents. In the residue field of an earlier
prime, the repeated block eventually returns to zero.
-/

namespace UnitaryPrimeChain

private theorem two_le_pow {t : ℕ} (ht : 0 < t) : (2 : ℤ) ≤ 2 ^ t := by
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
theorem bounded_prime_chain (start D B : ℕ) (Dpos : 0 < D) :
    ∃ limit : ℕ, ∀ (L : ℕ) (p t : ℕ → ℕ) (e : ℕ → ℤ),
      p 0=start →
      (∀ i ≤ L, (p i).Prime ∧ p i≠2) →
      (∀ i ≤ L, -(B : ℤ) ≤ e i ∧ e i ≤ B) →
      (∀ i < L, 0 < t i ∧ p (i+1)+1=(2 : ℕ)^t i*p i ∧
        e (i+1)+D=(2 : ℤ)^t i*e i) →
      L ≤ limit := by
  let M := (2*D)^D*start
  let N := D+D*M
  refine ⟨N+(2*B+1),?_⟩
  intro L p t e initial primes bounded step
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

theorem bounded_from_endpoint (start D K H : ℕ) (Dpos : 0 < D) (Kpos : 0 < K) :
    ∃ limit : ℕ, ∀ (L : ℕ) (p t : ℕ → ℕ),
      p 0=start →
      (∀ i ≤ L, (p i).Prime ∧ p i≠2) →
      (∀ i < L, 0 < t i ∧ p (i+1)+1=(2 : ℕ)^t i*p i) →
      D*p L=K*(2^(H+chainWeight t L)+1) →
      L ≤ limit ∧ ∀ i < L,t i ≤ max D K+D := by
  let B := max D K
  obtain ⟨limit,uniform⟩ := bounded_prime_chain start D B Dpos
  refine ⟨limit,?_⟩
  intro L p t initial primes steps endpoint
  let e : ℕ → ℤ := fun i => D*(p i : ℤ)-K*(2 : ℤ)^(H+chainWeight t i)
  have eEnd : e L=K := by
    have endZ : (D : ℤ)*p L=K*((2 : ℤ)^(H+chainWeight t L)+1) := by exact_mod_cast endpoint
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
  have sweep (k : ℕ) (hk : k ≤ L) : 0 < e (L-k) ∧ e (L-k) ≤ B := by
    induction k with
    | zero =>
      simp only [Nat.sub_zero,eEnd]
      exact ⟨by exact_mod_cast Kpos,by exact_mod_cast (le_max_right D K)⟩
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
      have dBound : (D : ℤ) ≤ B := by exact_mod_cast (le_max_left D K)
      change 0 < e i ∧ e i ≤ B
      exact ⟨minor,by omega⟩
  have allBounds (i : ℕ) (hi : i ≤ L) : -(B : ℤ) ≤ e i ∧ e i ≤ B := by
    have bound := sweep (L-i) (by omega)
    have eq : L-(L-i)=i := by omega
    rw [eq] at bound
    exact ⟨by have := bound.1; omega,bound.2⟩
  refine ⟨uniform L p t e initial primes allBounds
    (fun i hi => ⟨(steps i hi).1,(steps i hi).2,eStep i hi⟩),?_⟩
  intro i hi
  have positive : 0 < e i := by
    have lower := (sweep (L-i) (by omega)).1
    rwa [show L-(L-i)=i by omega] at lower
  have bound := (allBounds (i+1) (by omega)).2
  have product := mul_le_mul_of_nonneg_left (show 1 ≤ e i by omega)
    (show 0 ≤ (2 : ℤ)^t i by positivity)
  have integral : (2 : ℤ)^t i ≤ (B : ℤ)+D := by have rel := eStep i hi; omega
  have mapped : (2 : ℕ)^t i ≤ B+D := by exact_mod_cast integral
  exact (exponent_le_two_power (t i)).trans mapped

theorem odd_times_two_power_unique {a b s t : ℕ} (aOdd : Odd a) (bOdd : Odd b)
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

theorem chain_product_identity (p t : ℕ → ℕ) (L : ℕ)
    (steps : ∀ i < L, p (i+1)+1=2^t i*p i) :
    (∏ i ∈ Finset.range (L+1),(p i+1)) =
      (p 0+1)*2^(chainWeight t L)*(∏ i ∈ Finset.range L,p i) := by
  induction L with
  | zero => simp [chainWeight]
  | succ L ih =>
    have earlier := ih (fun j hj => steps j (by omega))
    have weight : chainWeight t (L+1)=chainWeight t L+t L := by
      simp only [chainWeight,Finset.sum_range_succ]
    rw [Finset.prod_range_succ,earlier,steps L (by omega),weight,pow_add,
      Finset.prod_range_succ]
    ring

theorem cancelled_unitary_product (U D A L : ℕ) (p t : ℕ → ℕ)
    (positive : ∀ i ≤ L, 0 < p i)
    (steps : ∀ i < L, p (i+1)+1=2^t i*p i)
    (identity :
      (2^A+1)*U*(∏ i ∈ Finset.range (L+1),(p i+1)) =
        2^(A+1)*D*(∏ i ∈ Finset.range (L+1),p i)) :
    (2^A+1)*U*(p 0+1)*2^(chainWeight t L)=2^(A+1)*D*p L := by
  let P := ∏ i ∈ Finset.range L,p i
  have Ppos : 0 < P := Finset.prod_pos fun i hi =>
    positive i (by have := Finset.mem_range.mp hi; omega)
  rw [chain_product_identity p t L steps,Finset.prod_range_succ] at identity
  change (2^A+1)*U*((p 0+1)*2^(chainWeight t L)*P) =
    2^(A+1)*D*(P*p L) at identity
  apply Nat.eq_of_mul_eq_mul_right Ppos
  linear_combination identity

theorem endpoint_from_unitary_product (U D K H A L : ℕ) (p t : ℕ → ℕ)
    (Dodd : Odd D) (Kodd : Odd K) (Apos : 0 < A)
    (primes : ∀ i ≤ L, (p i).Prime ∧ p i≠2)
    (steps : ∀ i < L, p (i+1)+1=2^t i*p i)
    (start : U*(p 0+1)=2^(H+1)*K)
    (identity :
      (2^A+1)*U*(∏ i ∈ Finset.range (L+1),(p i+1)) =
       2^(A+1)*D*(∏ i ∈ Finset.range (L+1),p i)) :
    A=H+chainWeight t L ∧ D*p L=K*(2^A+1) := by
  have reduced := cancelled_unitary_product U D A L p t
    (fun i hi => (primes i hi).1.pos) steps identity
  rw [mul_assoc (2^A+1) U (p 0+1),start] at reduced
  have rearranged : 2^(H+chainWeight t L+1)*(K*(2^A+1)) =
      2^(A+1)*(D*p L) := by
    rw [show H+chainWeight t L+1=H+1+chainWeight t L by omega,pow_add]
    linear_combination reduced
  have pOdd : Odd (p L) := (primes L le_rfl).1.odd_of_ne_two (primes L le_rfl).2
  have binaryOdd : Odd (2^A+1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero Apos.ne'
    rw [pow_succ']
    exact ⟨2^a,by ring⟩
  have sizes := odd_times_two_power_unique (Kodd.mul binaryOdd) (Dodd.mul pOdd) rearranged
  have shape : A=H+chainWeight t L := by omega
  rw [show H+chainWeight t L+1=A+1 by omega] at rearranged
  exact ⟨shape,(Nat.eq_of_mul_eq_mul_left (by positivity) rearranged).symm⟩

/-- Fixing the odd factors outside one prime chain bounds the chain whenever
    the unitary-perfect product identity holds. The factors outside the
    chain contribute an odd denominator and one fixed odd part to the numerator. -/
theorem bounded_from_unitary_product (start U D K H : ℕ) (Dodd : Odd D)
    (Kodd : Odd K) (balance : U*(start+1)=2^(H+1)*K) :
    ∃ limit : ℕ, ∀ (A L : ℕ) (p t : ℕ → ℕ), 0 < A → p 0=start →
      (∀ i ≤ L, (p i).Prime ∧ p i≠2) →
      (∀ i < L, 0 < t i ∧ p (i+1)+1=2^t i*p i) →
      (2^A+1)*U*(∏ i ∈ Finset.range (L+1),(p i+1)) =
        2^(A+1)*D*(∏ i ∈ Finset.range (L+1),p i) →
      A ≤ limit := by
  have Dpos : 0 < D := by
    obtain ⟨k,hk⟩ := Dodd
    omega
  have Kpos : 0 < K := by
    obtain ⟨k,hk⟩ := Kodd
    omega
  obtain ⟨limit,bound⟩ := bounded_from_endpoint start D K H Dpos Kpos
  refine ⟨H+limit*(max D K+D),?_⟩
  intro A L p t Apos init primes steps identity
  obtain ⟨shape,eq⟩ := endpoint_from_unitary_product U D K H A L p t Dodd Kodd
    Apos primes (fun i hi => (steps i hi).2) (by rwa [init]) identity
  obtain ⟨length,est⟩ := bound L p t init primes steps (by simpa only [shape] using eq)
  have sumBound : chainWeight t L ≤ L*(max D K+D) := by
    unfold chainWeight
    calc
      _ ≤ ∑ i ∈ Finset.range L,(max D K+D) :=
        Finset.sum_le_sum (fun i hi => est i (Finset.mem_range.mp hi))
      _ = _ := by simp
  rw [shape]
  exact Nat.add_le_add_left (sumBound.trans (Nat.mul_le_mul_right _ length)) H

theorem chain_lower_bound (p t : ℕ → ℕ) (L : ℕ)
    (step : ∀ i < L, 0 < t i ∧ p (i+1)+1=2^t i*p i) (p0 : 0 < p 0) :
    2^(chainWeight t L)*(p 0-1)+1 ≤ p L := by
  induction L with
  | zero => simp only [chainWeight, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul]
            omega
  | succ L ih =>
    obtain ⟨tp,rel⟩ := step L (by omega)
    have old := ih (fun j hj => step j (by omega))
    have two : 2 ≤ (2 : ℕ)^t L := by
      simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) (show 1 ≤ t L by omega)
    have mul := Nat.mul_le_mul_left ((2 : ℕ)^t L) old
    rw [Nat.mul_add,mul_one,mul_left_comm,← rel] at mul
    have weight : chainWeight t (L+1)=chainWeight t L+t L := by
      simp only [chainWeight,Finset.sum_range_succ]
    rw [weight,pow_add]
    have same : ((2 : ℕ)^chainWeight t L*2^t L)*(p 0-1)
        = 2^chainWeight t L*(2^t L*(p 0-1)) := by ac_rfl
    rw [same]
    omega

theorem small_first_or_exponent (U D A L : ℕ) (p t : ℕ → ℕ) (Dpos : 0 < D)
    (positive : ∀ i ≤ L, 0 < p i)
    (steps : ∀ i < L, 0 < t i ∧ p (i+1)+1=2^t i*p i)
    (identity :
      (2^A+1)*U*(∏ i ∈ Finset.range (L+1),(p i+1)) =
        2^(A+1)*D*(∏ i ∈ Finset.range (L+1),p i)) :
    A < 4*D ∨ p 0 ≤ 8*D := by
  by_cases little : A < 4*D
  · exact Or.inl little
  right
  let Q := (2 : ℕ)^A
  have Qpos : 0 < Q := by dsimp [Q]; positivity
  have Qeq : 2^(A+1)=2*Q := by simp [Q,pow_succ']
  have Udef : U < 2*D := by
    by_contra! large
    let F := ∏ i ∈ Finset.range (L+1),p i
    let G := ∏ i ∈ Finset.range (L+1),(p i+1)
    have Fpos : 0 < F := Finset.prod_pos fun i hi =>
      positive i (by have := Finset.mem_range.mp hi; omega)
    have growth : F ≤ G := Finset.prod_le_prod' fun i hi => Nat.le_succ _
    have product : 2*D*F ≤ U*G := Nat.mul_le_mul large growth
    have strict : Q*(2*D*F) < (Q+1)*(2*D*F) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    have sides : (Q+1)*(U*G)=Q*(2*D*F) := by
      rw [Qeq] at identity
      change (Q+1)*U*G=(2*Q)*D*F at identity
      linear_combination identity
    exact (strict.trans_le (Nat.mul_le_mul_left (Q+1) product)).ne sides.symm
  have coeff : 2*U ≤ Q := by
    have large : 4*D ≤ A := by omega
    have aQ : A ≤ Q := exponent_le_two_power A
    omega
  have twice : 2*((Q+1)*U)+Q ≤ Q*(4*D) := by
    have capped : Q*(2*U+2) ≤ Q*(4*D) := Nat.mul_le_mul_left Q (by omega)
    have eq : 2*((Q+1)*U)+Q + (Q-2*U) = Q*(2*U+2) := by
      have sub : Q-2*U+2*U=Q := Nat.sub_add_cancel coeff
      calc
        _ = Q*(2*U)+Q+(Q-2*U+2*U) := by ring
        _ = _ := by rw [sub]; ring
    omega
  have first := chain_lower_bound p t L steps (positive 0 (Nat.zero_le _))
  have exactProduct := cancelled_unitary_product U D A L p t positive (fun i hi => (steps i hi).2) identity
  rw [Qeq] at exactProduct
  change (Q+1)*U*(p 0+1)*2^chainWeight t L=(2*Q)*D*p L at exactProduct
  have weighted := Nat.mul_le_mul_left ((2*Q)*D)
    (show 2^chainWeight t L*(p 0-1) ≤ p L by omega)
  rw [← exactProduct] at weighted
  have factored :
      ((2*Q)*D*(p 0-1))*2^chainWeight t L ≤
        ((Q+1)*U*(p 0+1))*2^chainWeight t L := by
    convert weighted using 1 <;> ring
  have unweighted := Nat.le_of_mul_le_mul_right factored (by positivity)
  have doubleLower : Q*(4*D*(p 0-1)) ≤ (2*((Q+1)*U))*(p 0+1) := by
    convert Nat.mul_le_mul_left 2 unweighted using 1 <;> ring
  have doubleUpper := Nat.mul_le_mul_right (p 0+1) twice
  have cancelled : Q*(4*D*(p 0-1)+(p 0+1)) ≤ Q*(4*D*(p 0+1)) := by
    rw [Nat.mul_add]
    calc
      _ ≤ (2*((Q+1)*U))*(p 0+1)+Q*(p 0+1) := Nat.add_le_add_right doubleLower _
      _ = (2*((Q+1)*U)+Q)*(p 0+1) := by ring
      _ ≤ Q*(4*D)*(p 0+1) := doubleUpper
      _ = _ := by ring
  have final := Nat.le_of_mul_le_mul_left cancelled Qpos
  have decomposition : p 0+1 = (p 0-1)+2 := by have := positive 0 (Nat.zero_le _); omega
  have exp : 4*D*(p 0+1)=4*D*(p 0-1)+8*D := by rw [decomposition,Nat.mul_add]; ring
  rw [exp] at final
  omega

private def HasUnitaryChain (U D start A : ℕ) : Prop :=
  ∃ (L : ℕ) (p t : ℕ → ℕ), p 0=start ∧
    (∀ i ≤ L, (p i).Prime ∧ p i≠2) ∧
    (∀ i < L, 0 < t i ∧ p (i+1)+1=2^t i*p i) ∧
    (2^A+1)*U*(∏ i ∈ Finset.range (L+1),(p i+1)) =
      2^(A+1)*D*(∏ i ∈ Finset.range (L+1),p i)

theorem finite_with_fixed_factors (U D : ℕ) (Upos : 0 < U) (Dodd : Odd D) :
    {A : ℕ | 0 < A ∧ ∃ start : ℕ, HasUnitaryChain U D start A}.Finite := by
  classical
  have Dpos : 0 < D := by obtain ⟨k,eq⟩ := Dodd; omega
  have each (s : ℕ) : ∃ C : ℕ, ∀ A, 0 < A → HasUnitaryChain U D s A → A ≤ C := by
    by_cases source : s.Prime ∧ s≠2
    · have sOdd := source.1.odd_of_ne_two source.2
      obtain ⟨c,K,Kodd,factored⟩ := Nat.exists_eq_two_pow_mul_odd
        (show U*(s+1)≠0 by positivity)
      have nonzero : c≠0 := by
        intro zero
        have even : 2 ∣ U*(s+1) := by
          apply dvd_mul_of_dvd_right ?_ U
          obtain ⟨k,heq⟩ := sOdd
          exact ⟨k+1,by omega⟩
        have equality : U*(s+1)=K := by simpa [zero] using factored
        have imod := Nat.dvd_iff_mod_eq_zero.mp (equality ▸ even)
        have kmod := Nat.odd_iff.mp Kodd
        omega
      obtain ⟨H,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
      obtain ⟨C, bound⟩ := bounded_from_unitary_product s U D K H Dodd Kodd factored
      refine ⟨C,?_⟩
      rintro A positive ⟨L,p,t,start,primes,steps,eq⟩
      exact bound A L p t positive start primes steps eq
    · refine ⟨0,?_⟩
      rintro A _ ⟨L,p,t,start,primes,_,_⟩
      have hp := primes 0 (Nat.zero_le L)
      exact (source (start ▸ hp)).elim
  let C (s : ℕ) := (each s).choose
  let total := 4*D+∑ s ∈ Finset.range (8*D+1),C s
  refine (Set.finite_Iic total).subset ?_
  rintro A ⟨positive,s,L,p,t,start,primes,steps,eq⟩
  change A ≤ total
  rcases small_first_or_exponent U D A L p t Dpos (fun i hi => (primes i hi).1.pos)
      steps eq with small | startBound
  · exact small.le.trans (Nat.le_add_right _ _)
  · have mem : s ∈ Finset.range (8*D+1) := Finset.mem_range.mpr (by omega)
    have bounded : A ≤ C s := (each s).choose_spec A positive ⟨L,p,t,start,primes,steps,eq⟩
    have below := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) mem
    exact bounded.trans (below.trans (Nat.le_add_left _ _))

private def coreProduct (c : ℕ) : ℕ :=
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

private def HasSingleLargeChain (c : ℕ) (S : Finset ℕ) : Prop :=
  ∃ F : Finset ℕ, F ⊆ S ∧ F ⊆ Finset.Icc 3 c ∧
    ∃ (L : ℕ) (p t : ℕ → ℕ), S\F=(Finset.range (L+1)).image p ∧
      Set.InjOn p ↑(Finset.range (L+1)) ∧
      ∀ i < L, 0 < t i ∧ p (i+1)+1=2^t i*p i

theorem single_large_chain_iff (c : ℕ) (S : Finset ℕ) :
    HasSingleLargeChain c S ↔
      ∃ F : Finset ℕ, F ⊆ S ∧ F ⊆ Finset.Icc 3 c ∧
        ∃ (L : ℕ) (p t : ℕ → ℕ), S\F=(Finset.range (L+1)).image p ∧
          Set.InjOn p ↑(Finset.range (L+1)) ∧
          ∀ i < L, 0 < t i ∧ p (i+1)+1=2^t i*p i := Iff.rfl

private def AdmissibleSupport (c a : ℕ) (S : Finset ℕ) : Prop :=
  let b := 2^a*c
  let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
  4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
    (∀ p ∈ S,p.Prime ∧ ¬ p ∣ b) ∧
    u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p)

theorem admissible_support_iff (c a : ℕ) (S : Finset ℕ) :
    AdmissibleSupport c a S ↔
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors,(1+q^b.factorization q)
      4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S,p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S,(1+p))=(2*b)*(∏ p ∈ S,p) := Iff.rfl

private theorem odd_product {F : Finset ℕ} (every : ∀ p ∈ F, Odd p) :
    Odd (∏ p ∈ F,p) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert z rest hz ih =>
    rw [Finset.prod_insert hz]
    exact (every z (Finset.mem_insert_self _ _)).mul
      (ih (fun q hq => every q (Finset.mem_insert_of_mem hq)))

theorem finite_single_large_chain (c : ℕ) (oddC : Odd c) :
    {a : ℕ | 0 < a ∧ ∃ S, AdmissibleSupport c a S ∧ HasSingleLargeChain c S}.Finite := by
  classical
  let Subsets := {F : Finset ℕ // F∈(Finset.Icc 3 c).powerset}
  let : Fintype Subsets := by dsimp [Subsets]; infer_instance
  let U (F : Subsets) := coreProduct c*(∏ p ∈ F.val,(p+1))
  let D (F : Subsets) := c*(∏ p ∈ F.val,p)
  let exponents (F : Subsets) : Set ℕ :=
    {a : ℕ | 0 < a ∧ ∃ init, HasUnitaryChain (U F) (D F) init a}
  have Upos (F : Subsets) : 0 < U F :=
    Nat.mul_pos (coreProduct_pos c) (Finset.prod_pos fun _ _ => by positivity)
  have partition : (⋃ F : Subsets, if Odd (D F) then exponents F else ∅).Finite := by
    apply Set.finite_iUnion
    intro F
    split_ifs with odd
    · exact finite_with_fixed_factors _ _ (Upos F) odd
    · exact Set.finite_empty
  apply partition.subset
  rintro a ⟨aPos,S,Sgood,⟨F,FS,Fbounded,L,p,t,image,inject,steps⟩⟩
  obtain ⟨_,inRange,primeData,product⟩ := Sgood
  have Fodd (q : ℕ) (hq : q∈F) : Odd q :=
    (primeData q (FS hq)).1.odd_of_ne_two (by
      have small := (Finset.mem_Icc.mp (Fbounded hq)).1
      omega)
  let block : Subsets := ⟨F,Finset.mem_powerset.mpr Fbounded⟩
  have bodyOdd : Odd (D block) := oddC.mul (odd_product Fodd)
  apply Set.mem_iUnion.mpr
  refine ⟨block,?_⟩
  rw [if_pos bodyOdd]
  refine ⟨aPos,p 0,L,p,t,rfl,?_,steps,?_⟩
  · intro i hi
    have within : p i∈S\F := by
      rw [image]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have mem : p i∈S := (Finset.mem_sdiff.mp within).1
    have lo := (Finset.mem_Icc.mp (inRange mem)).1
    exact ⟨(primeData _ mem).1,by omega⟩
  · change (∏ q ∈ (2^a*c).primeFactors,(1+q^(2^a*c).factorization q))*
        (∏ q ∈ S,(1+q))=(2*(2^a*c))*(∏ q ∈ S,q) at product
    rw [core_expansion oddC aPos,← Finset.prod_sdiff (f := fun q => 1+q) FS,
      ← Finset.prod_sdiff (f := fun q : ℕ => q) FS,image,Finset.prod_image inject,
      Finset.prod_image inject] at product
    change (2^a+1)*(coreProduct c*(∏ q ∈ F,(q+1)))*
        (∏ i ∈ Finset.range (L+1),(p i+1))=
      2^(a+1)*(c*(∏ q ∈ F,q))*(∏ i ∈ Finset.range (L+1),p i)
    simp only [Nat.add_comm 1] at product
    rw [pow_succ']
    linear_combination product
end UnitaryPrimeChain

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R20

open UnitaryPrimeChain

/-- The even exponents whose large simple prime factors do not form a single
    chain after removing small factors. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ Even a ∧ ∃ S, AdmissibleSupport c a S ∧
      ¬ HasSingleLargeChain c S}.Finite

/-- The analogous odd exponents, for which 3 divides the binary factor plus
    one. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧ ∃ S, AdmissibleSupport c a S ∧
      ¬ HasSingleLargeChain c S}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro ev od c oddC powerful
  refine ((ev c oddC powerful).union (od c oddC powerful)).union
      (finite_single_large_chain c oddC) |>.subset ?_
  intro a ha
  change 5 ≤ a ∧ ∃ S, AdmissibleSupport c a S at ha
  obtain ⟨aBound,S,support⟩ := ha
  by_cases single : HasSingleLargeChain c S
  · exact Or.inr ⟨by omega,S,support,single⟩
  · rcases Nat.even_or_odd a with parity | parity
    · exact Or.inl (Or.inl ⟨aBound,parity,S,support,single⟩)
    · exact Or.inl (Or.inr ⟨aBound,parity,S,support,single⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R20
