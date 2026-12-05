import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Let a be the exponent of 2 in a unitary perfect number whose only
repeated odd prime is 3, with exponent 764. In this branch, a/2 is
odd and has no prime factor 3, 5, or 7. We prove that a/2 has at
most 765 prime factors, counted with multiplicity.

In the exact balance, label the factors of the source. Removing the
largest simple prime p replaces a multiple p*z in one factor by
(p+1)*z. This gives final factors at least as large as the initial
ones and with product a power of 2 times 3^764. The ratio of the
total products is less than 2. An initial factor 5 must grow to at
least 6. Thus any other factor between 2^k and (6/5)*2^k must
acquire a factor of 3.

For successive odd exponents d and d*p, the two Aurifeuillean factors
of 4^d+1 divide opposite halves of 4^(d*p)+1. For d at least 9 the
quotient formed from the old minus half lies just above 2^(d*p-d)
and below (6/5)*2^(d*p-d). Along the prime factors of a/2 these
quotients pack into 2^a+1, with 5 reserved. After the first prime,
each prime factor consumes one of the 764 factors of 3.

The elementary Aurifeuillean identity also occurs in the earlier work
described in PR 47102. Its estimate treats prime multipliers equal to
5 or 7 modulo 8. The interval argument here applies to every odd
multiplier. The remaining questions bound the sizes of primes that
occur once and of primes that occur repeatedly.
-/

-- Credit: @IBaklanov

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-- Bound the sizes of the prime factors that occur once in a/2. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p : ℕ, p.Prime → p ∣ (padicValNat 2 n / 2) →
      ¬ p^2 ∣ (padicValNat 2 n / 2) → p ≤ K

/-- Bound the sizes of the primes whose squares divide a/2. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 764 →
    padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 12 ≠ 6 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p : ℕ, p.Prime → p^2 ∣ (padicValNat 2 n / 2) → p ≤ K

theorem integer_slot {D L T W E N : ℕ} (bal : D+1=E+L) (hD : 7*L ≤ D)
    (hL : 5 ≤ L) (hW : W ≤ T) (pos : 0 < T)
    (upper : N ≤ D*T+1+W) (lower : D*T+1 ≤ N+W) :
    E*T < N ∧ 5*N < 6*(E*T) := by
  have scale : D*T+T = E*T+L*T := by
    simpa only [Nat.add_mul,Nat.one_mul] using congrArg (fun j : ℕ => j*T) bal
  have dscale : 7*(L*T) ≤ D*T := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right T hD
  have lscale := Nat.mul_le_mul_right T hL
  omega

/-- If d is at least 9 and m exceeds 2d, either factor at m is just
above the old minus factor times the indicated power of two. -/
theorem aurif_dyadic_slot {d m N : ℕ} (hd9 : 9 ≤ d) (hmd : 2*d+1 ≤ m)
    (hN : N = 2^m+1-2^((m+1)/2) ∨ N = 2^m+1+2^((m+1)/2)) :
    let E := 2^d+1-2^((d+1)/2)
    let T := 2^(m-d)
    E*T < N ∧ 5*N < 6*(E*T) := by
  let v := (d+1)/2
  let w := (m+1)/2
  have hv : 3 ≤ v := by dsimp [v]; omega
  have vd : v ≤ d := by dsimp [v]; omega
  have dv : 3 ≤ d-v := by dsimp [v]; omega
  have wmd : w ≤ m-d := by dsimp [w]; omega
  have powmon {i j : ℕ} (h : i ≤ j) : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) h
  have pvd := powmon vd
  have splitD : (2:ℕ)^d = 2^(d-v) * 2^v := by rw [←pow_add]; congr 1; omega
  have splitM : (2:ℕ)^m = 2^d * 2^(m-d) := by rw [←pow_add]; congr 1; omega
  have Lbig : 5 ≤ (2:ℕ)^v := (by decide : 5 ≤ 2^3).trans (powmon hv)
  have Dlarge : 7*2^v ≤ (2:ℕ)^d := by
    rw [splitD]
    exact Nat.mul_le_mul_right _ ((by decide : 7 ≤ 2^3).trans (powmon dv))
  have base : (2:ℕ)^d+1 = (2^d+1-2^v)+2^v := by omega
  have Wsmall : (2:ℕ)^w ≤ 2^(m-d) := powmon wmd
  change N = 2^m+1-2^w ∨ N = 2^m+1+2^w at hN
  apply integer_slot (W := 2^w) base Dlarge Lbig Wsmall (pow_pos (by decide) _)
  · rw [←splitM]
    rcases hN with h | h
    · rw [h]
      exact (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
    · exact h.le
  · rw [←splitM]
    have bound : (2:ℕ)^w ≤ 2^m := powmon (by omega)
    rcases hN with h | h
    · rw [h,Nat.sub_add_cancel (bound.trans (Nat.le_succ _))]
    · rw [h]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- In a balanced product, each factor of the source can be increased
until their product is the smooth numerator. Process simple primes from
largest to smallest. No remaining shifted prime can supply the largest. -/
theorem allocate {ι : Type*} (I : Finset ι) (P : Finset ℕ) (M : ℕ)
    (q : ι → ℕ) (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (∏ i ∈ I, q i)*(∏ p ∈ P, (p+1)) = M*(∏ p ∈ P,p)) :
    ∃ c : ι → ℕ, (∀ i ∈ I, q i ≤ c i) ∧ (∏ i ∈ I, c i) = M := by
  classical
  induction P using Finset.induction_on_max generalizing q with
  | empty => exact ⟨q,fun _ _ => le_rfl,by simpa using balance⟩
  | insert p S lt ih =>
    have hp := pr p (Finset.mem_insert_self p S)
    have pnot : p ∉ S := fun h => (lt p h).false
    have pd : p ∣ (∏ i ∈ I, q i)*(∏ j ∈ insert p S, (j+1)) := by
      rw [balance]
      exact (Finset.dvd_prod_of_mem (fun j : ℕ => j) (Finset.mem_insert_self p S)).mul_left _
    have source : p ∣ ∏ i ∈ I, q i := by
      rcases hp.1.dvd_mul.mp pd with h | h
      · exact h
      · obtain ⟨j,hj,hdiv⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp h
        rcases Finset.mem_insert.mp hj with rfl | hrem
        · rw [Nat.add_comm] at hdiv
          exact False.elim (hp.1.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl j)).mpr hdiv))
        · have jl := lt j hrem
          have ub := Nat.le_of_dvd (Nat.succ_pos _) hdiv
          have jo := Nat.odd_iff.mp ((pr j (Finset.mem_insert_of_mem hrem)).1.odd_of_ne_two
            (pr j (Finset.mem_insert_of_mem hrem)).2)
          have po := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2)
          omega
    obtain ⟨i,hi,hd⟩ := (hp.1.prime.dvd_finsetProd_iff _).mp source
    obtain ⟨z,hz⟩ := hd
    let q' := Function.update q i ((p+1)*z)
    have inc (j : ι) : q j ≤ q' j := by
      by_cases same : j=i
      · subst j
        simp [q',hz,Nat.add_mul]
      · simp [q',same]
    have eqrest : (∏ j ∈ I.erase i, q' j) = ∏ j ∈ I.erase i, q j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [q',(Finset.mem_erase.mp hj).1]
    have total : (∏ j ∈ I, q' j)*p = (∏ j ∈ I, q j)*(p+1) := by
      rw [←I.mul_prod_erase q' hi,←I.mul_prod_erase q hi,eqrest,hz]
      simp only [q',Function.update_self]
      ac_rfl
    rw [Finset.prod_insert pnot,Finset.prod_insert pnot] at balance
    have next : (∏ i ∈ I, q' i)*(∏ j ∈ S, (j+1)) = M*(∏ j ∈ S, j) := by
      apply Nat.eq_of_mul_eq_mul_right hp.1.pos
      calc
        (∏ i ∈ I, q' i)*(∏ j ∈ S, (j+1))*p =
            (∏ i ∈ I, q' i)*p*(∏ j ∈ S, (j+1)) := by ac_rfl
        _ = (∏ i ∈ I, q i)*(p+1)*(∏ j ∈ S, (j+1)) := by rw [total]
        _ = (M*(∏ j ∈ S,j))*p := by
          simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using balance
    obtain ⟨c,mon,prod⟩ := ih q' (fun j hj => pr j (Finset.mem_insert_of_mem hj)) next
    exact ⟨c,fun j hj => (inc j).trans (mon j hj),prod⟩

/-- The factor 5 must increase to at least 6 in a product of powers of
2 and 3. Thus any other factor can grow by a factor of less than 5/3. -/
theorem ratio_at_index {ι : Type*} {I : Finset ι} {q c : ι → ℕ} {f i : ι}
    (hf : f ∈ I) (hi : i ∈ I) (hif : i ≠ f) (qf : q f = 5) (cf : 6 ≤ c f)
    (inc : ∀ j ∈ I, q j ≤ c j)
    (mass : (∏ j ∈ I, c j) < 2 * ∏ j ∈ I, q j) : 3*c i < 5*q i := by
  classical
  have hi' : i ∈ I.erase f := Finset.mem_erase.mpr ⟨hif,hi⟩
  have rest : (∏ j ∈ (I.erase f).erase i, q j) ≤ ∏ j ∈ (I.erase f).erase i, c j :=
    Finset.prod_le_prod' fun j hj => inc j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
  rw [←I.mul_prod_erase c hf,←I.mul_prod_erase q hf,
    ←(I.erase f).mul_prod_erase c hi',←(I.erase f).mul_prod_erase q hi',qf] at mass
  by_contra! bad
  have first : 10*q i ≤ c f*c i := calc
    _ = 2*(5*q i) := by ring
    _ ≤ 2*(3*c i) := Nat.mul_le_mul_left _ bad
    _ = 6*c i := by ring
    _ ≤ c f*c i := Nat.mul_le_mul_right _ cf
  have lower := Nat.mul_le_mul first rest
  nlinarith only [mass,lower]

/-- Each factor strictly above a power of two and below six fifths
of it requires at least one factor of 3 in the final product. -/
theorem charge_many {ι : Type*} {I J : Finset ι} {q c : ι → ℕ} {f : ι} {a b : ℕ}
    (hf : f ∈ I) (qf : q f = 5) (sub : J ⊆ I) (apart : f ∉ J)
    (inc : ∀ j ∈ I, q j ≤ c j) (prod : (∏ j ∈ I, c j) = 2^a*3^b)
    (mass : (∏ j ∈ I, c j) < 2 * ∏ j ∈ I, q j)
    (slot : ∀ i ∈ J, ∃ k : ℕ, 2^k < q i ∧ 5*q i < 6*2^k) : J.card ≤ b := by
  classical
  have dvdM (i : ι) (hi : i ∈ I) : c i ∣ 2^a*3^b := prod ▸ Finset.dvd_prod_of_mem c hi
  have cf : 6 ≤ c f := by
    have start := inc f hf
    rw [qf] at start
    by_contra! below
    have eq : c f=5 := by omega
    have hd := dvdM f hf
    rw [eq] at hd
    have five : Nat.Prime 5 := by decide
    rcases five.dvd_mul.mp hd with h | h
    · exact (by decide : ¬5 ∣ 2) (five.dvd_of_dvd_pow h)
    · exact (by decide : ¬5 ∣ 3) (five.dvd_of_dvd_pow h)
  have supplies (i : ι) (hi : i ∈ J) : 3 ∣ c i := by
    obtain ⟨k,low,upper⟩ := slot i hi
    have ne : i ≠ f := fun eq => apart (eq ▸ hi)
    have ratio := ratio_at_index hf (sub hi) ne qf cf inc mass
    by_contra hno
    have cop := ((Nat.prime_three.coprime_iff_not_dvd.mpr hno).symm).pow_right b
    have hd : c i ∣ 2^a := cop.dvd_of_dvd_mul_right (dvdM i (sub hi))
    obtain ⟨h,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have kh : k < h := by
      by_contra! rev
      have le := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) rev
      have reach := low.trans_le (inc i (sub hi))
      rw [eq] at reach
      omega
    have big : 2*2^k ≤ c i := by
      rw [eq,Nat.mul_comm,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) kh
    omega
  have powdiv : 3^J.card ∣ 2^a*3^b := by
    rw [←prod]
    have h := (Finset.prod_dvd_prod_of_dvd (fun _ : ι => 3) c supplies).trans
      (Finset.prod_dvd_prod_of_subset J I c sub)
    simpa using h
  have cop : Nat.Coprime (3^J.card) (2^a) := (by decide : Nat.Coprime 3 2).pow_left _ |>.pow_right _
  have fin : 3^J.card ∣ 3^b := cop.dvd_of_dvd_mul_left powdiv
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp fin

/-- A family of divisors of the binary source, including multiplicities
in their product, uses at most b narrow intervals when the remaining
numerator has only the primes 2 and 3 with ternary valuation b. -/
theorem source_slots {ι : Type*} (J : Finset ι) (v : ι → ℕ) {P : Finset ℕ} {a b : ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^b)*(∏ p ∈ P, (p+1)) = (2^(a+1)*3^b)*(∏ p ∈ P,p))
    (pack : (5*(∏ i ∈ J, v i)) ∣ 2^a+1)
    (slots : ∀ i ∈ J, ∃ k : ℕ, 2^k < v i ∧ 5*v i < 6*2^k) : J.card ≤ b := by
  classical
  obtain ⟨w,hw⟩ := pack
  let I : Finset (Bool ⊕ ι) := (Finset.univ : Finset Bool).disjSum J
  let q : Bool ⊕ ι → ℕ := Sum.elim (fun u : Bool => if u then 5 else w*(1+3^b)) v
  let B : Finset (Bool ⊕ ι) := J.map Function.Embedding.inr
  have qprod : (∏ j ∈ I, q j) = (2^a+1)*(1+3^b) := by
    dsimp only [I]
    rw [Finset.prod_disjSum,Fintype.prod_bool]
    simp only [q,Sum.elim_inl,Sum.elim_inr,ite_true,ite_false,Bool.false_eq_true]
    rw [hw]
    ac_rfl
  have eq : (∏ j ∈ I, q j)*(∏ p ∈ P, (p+1)) = (2^(a+1)*3^b)*(∏ p ∈ P,p) := qprod ▸ balance
  obtain ⟨c,inc,prod⟩ := allocate I P _ q pr eq
  have mass : (∏ j ∈ I, c j) < 2*(∏ j ∈ I, q j) := by
    rw [prod,qprod,pow_succ]
    nlinarith [Nat.zero_le (2^a),Nat.zero_le (3^b)]
  have fmem : Sum.inl true ∈ I := Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
  have sub : B ⊆ I := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
    exact Finset.inr_mem_disjSum.mpr hj
  have apart : Sum.inl true ∉ B := by
    intro h
    obtain ⟨j,_,bad⟩ := Finset.mem_map.mp h
    cases bad
  have slotB : ∀ j ∈ B, ∃ k : ℕ, 2^k < q j ∧ 5*q j < 6*2^k := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hz
    exact slots j hj
  have count := charge_many fmem (show q (Sum.inl true)=5 from rfl) sub apart inc prod mass slotB
  simpa only [B,Finset.card_map] using count

/-- The sign of the lifted factor follows the four powers of a square
root of minus one. -/
theorem four_cycle {R : Type*} [CommRing R] (x : R) (hx : x^2 = -1) (j : ℕ) :
    x^(2*j+1)+1 = (if j%4=0 ∨ j%4=3 then (1:R) else -1)*(x+1)*x^j := by
  have h4 : x^4=1 := by rw [show 4=2*2 by decide,pow_mul,hx]; norm_num
  have h3 : x^3 = -x := by rw [show 3=2+1 by decide,pow_succ,hx]; ring
  have hj : x^j=x^(j%4) := by
    conv_lhs => rw [←Nat.mod_add_div j 4,pow_add,pow_mul,h4,one_pow,mul_one]
  rw [show 2*j+1=j*2+1 by omega,pow_succ,pow_mul,hj]
  have bound := Nat.mod_lt j (by decide : 0 < 4)
  rcases (by omega : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3) with h|h|h|h
  all_goals simp [h,hx,h3] <;> ring_nf <;> rw [hx] <;> ring

/-- Transport a choice of half from the old exponent to an odd multiple. -/
theorem transport_half {n x w X W j : ℕ} (s : Bool) (sq : w^2=2*x)
    (old : (w:ZMod n) = if s then -((x:ZMod n)+1) else (x:ZMod n)+1)
    (hX : X=x^(2*j+1)) (hW : W=w*x^j) (leW : W ≤ X+1) :
    if j%4=0 ∨ j%4=3 then
      (if s then n ∣ X+1+W else n ∣ X+1-W)
    else (if s then n ∣ X+1-W else n ∣ X+1+W) := by
  have hs : (w:ZMod n)^2=2*(x:ZMod n) := by
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod n)) sq
  have xx : ((x:ZMod n)+1)^2=2*(x:ZMod n) := by
    cases s <;> simp only [Bool.false_eq_true,if_false,if_true] at old <;>
      rw [old] at hs <;> simpa only [neg_sq] using hs
  have root : (x:ZMod n)^2=-1 := by linear_combination xx
  have cyc := four_cycle (x:ZMod n) root j
  have eX : (X:ZMod n)=(x:ZMod n)^(2*j+1) := by
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod n)) hX
  have eW : (W:ZMod n)=(w:ZMod n)*(x:ZMod n)^j := by
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod n)) hW
  by_cases hc : j%4=0 ∨ j%4=3
  all_goals cases s <;> simp only [hc,Bool.false_eq_true,if_false,if_true] at old cyc ⊢
  all_goals apply (ZMod.natCast_eq_zero_iff _ n).mp
  all_goals (simp only [Nat.cast_sub leW,Nat.cast_add,Nat.cast_one,eX,eW,cyc,old]; ring)

/-- The two old factors divide opposite new factors for every odd
multiplier. The assignment depends only on the multiplier modulo 8. -/
theorem paired_lift {d m j : ℕ} (oddD : Odd d) (hm : m=d*(2*j+1)) :
    let x := 2^d
    let w := 2^((d+1)/2)
    let X := 2^m
    let W := 2^((m+1)/2)
    ((x+1-w) ∣ (X+1-W) ∧ (x+1+w) ∣ (X+1+W)) ∨
    ((x+1-w) ∣ (X+1+W) ∧ (x+1+w) ∣ (X+1-W)) := by
  intro x w X W
  have dodd := Nat.odd_iff.mp oddD
  have dpos := oddD.pos
  have mpos : 0 < m := by rw [hm]; positivity
  have le (k : ℕ) (hk : 0<k) : (2:ℕ)^((k+1)/2) ≤ 2^k+1 :=
    (Nat.pow_le_pow_right (by decide) (by omega : (k+1)/2≤k)).trans (Nat.le_succ _)
  have lw : w ≤ x+1 := le d dpos
  have lW : W ≤ X+1 := le m mpos
  have sq : w^2=2*x := by
    change ((2:ℕ)^((d+1)/2))^2=2*2^d
    rw [←pow_mul,show ((d+1)/2)*2=d+1 by omega,pow_succ,Nat.mul_comm]
  have ex : X=x^(2*j+1) := by change 2^m=(2^d)^(2*j+1); rw [←pow_mul,hm]
  have ew : W=w*x^j := by
    have arithmetic : m+1=(d+1)+2*(d*j) := by rw [hm]; ring
    have half : (m+1)/2=(d+1)/2+d*j := by omega
    change 2^((m+1)/2)=2^((d+1)/2)*(2^d)^j
    rw [←pow_mul,←pow_add,half]
  have minus : (w:ZMod (x+1-w))=(x:ZMod (x+1-w))+1 := by
    have z := (ZMod.natCast_eq_zero_iff _ (x+1-w)).mpr (dvd_refl (x+1-w))
    simp only [Nat.cast_sub lw,Nat.cast_add,Nat.cast_one] at z
    exact (sub_eq_zero.mp z).symm
  have plus : (w:ZMod (x+1+w))=-((x:ZMod (x+1+w))+1) := by
    have z := (ZMod.natCast_eq_zero_iff _ (x+1+w)).mpr (dvd_refl (x+1+w))
    simp only [Nat.cast_add,Nat.cast_one] at z
    linear_combination z
  have left := transport_half false sq minus ex ew lW
  have right := transport_half true sq plus ex ew lW
  by_cases sign : j%4=0 ∨ j%4=3
  · exact Or.inl ⟨by simpa [sign] using left,by simpa [sign] using right⟩
  · exact Or.inr ⟨by simpa [sign] using left,by simpa [sign] using right⟩

theorem halves_prod {d : ℕ} (hd : Odd d) :
    (2^d+1-2^((d+1)/2))*(2^d+1+2^((d+1)/2)) = 2^(2*d)+1 := by
  let x := (2:ℕ)^d
  let w := (2:ℕ)^((d+1)/2)
  have pos := hd.pos
  have od := Nat.odd_iff.mp hd
  have le : w ≤ x+1 := (Nat.pow_le_pow_right (by decide) (by omega : (d+1)/2 ≤ d)).trans (Nat.le_succ _)
  have sq : w^2=2*x := by
    change ((2:ℕ)^((d+1)/2))^2=2*2^d
    rw [←pow_mul,show ((d+1)/2)*2=d+1 by omega,pow_succ,Nat.mul_comm]
  have eq := congrArg (fun v : ℕ => v*(x+1+w)) (Nat.sub_add_cancel le)
  have h : (x+1-w)*(x+1+w)=x^2+1 := by nlinarith only [eq,sq]
  change (x+1-w)*(x+1+w)=2^(2*d)+1
  simpa only [x,←pow_mul,Nat.mul_comm d 2] using h

theorem pack_half {l u N O A B T : ℕ} (old : l*u=A) (fresh : N*O=B)
    (loDiv : l ∣ N) (hiDiv : u ∣ O) (low : l*T<N) (upper : 5*N<6*(l*T)) :
    ∃ Q : ℕ, (A*Q) ∣ B ∧ T<Q ∧ 5*Q<6*T := by
  obtain ⟨Q,rfl⟩ := loDiv
  obtain ⟨R,rfl⟩ := hiDiv
  have pos : 0 < l := by
    by_contra! h
    have z : l=0 := by omega
    simp [z] at low
  refine ⟨Q,⟨R,?_⟩,(Nat.mul_lt_mul_left pos).mp low,?_⟩
  · rw [←fresh,←old]
    ac_rfl
  · apply (Nat.mul_lt_mul_left pos).mp
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using upper

/-- Every odd multiplier of at least three supplies a narrow divisor
of the quotient of successive binary sources once d reaches nine. -/
theorem layer_product {d p : ℕ} (hd : Odd d) (hp : Odd p) (hd9 : 9 ≤ d) (hp3 : 3 ≤ p) :
    ∃ Q : ℕ, ((2^(2*d)+1)*Q) ∣ (2^(2*(d*p))+1) ∧
      ∃ k : ℕ, 2^k<Q ∧ 5*Q<6*2^k := by
  let m := d*p
  let l := 2^d+1-2^((d+1)/2)
  let u := 2^d+1+2^((d+1)/2)
  let L := 2^m+1-2^((m+1)/2)
  let U := 2^m+1+2^((m+1)/2)
  have big : 2*d+1 ≤ m := by dsimp [m]; nlinarith only [Nat.mul_le_mul_left d hp3,hd9]
  have shape : p=2*(p/2)+1 := by have := Nat.odd_iff.mp hp; omega
  have pair : (l∣L ∧ u∣U) ∨ (l∣U ∧ u∣L) :=
    paired_lift (d:=d) (m:=m) (j:=p/2) hd (by dsimp [m]; rw [←shape])
  have old : l*u=2^(2*d)+1 := halves_prod hd
  have fr : L*U=2^(2*m)+1 := halves_prod (hd.mul hp)
  have swap : U*L=2^(2*m)+1 := (Nat.mul_comm U L).trans fr
  rcases pair with ⟨ll,uu⟩ | ⟨lu,ul⟩
  · have slot := aurif_dyadic_slot (d:=d) (m:=m) (N:=L) hd9 big (Or.inl rfl)
    obtain ⟨Q,dv,low,high⟩ := pack_half old fr ll uu slot.1 slot.2
    exact ⟨Q,dv,m-d,low,high⟩
  · have slot := aurif_dyadic_slot (d:=d) (m:=m) (N:=U) hd9 big (Or.inr rfl)
    obtain ⟨Q,dv,low,high⟩ := pack_half old swap lu ul slot.1 slot.2
    exact ⟨Q,dv,m-d,low,high⟩

/-- Pack one disjoint quotient factor for every further odd multiplier. -/
theorem pack_chain (L : List ℕ) {d : ℕ} (hd : Odd d) (large : 9 ≤ d)
    (valid : ∀ p ∈ L, Odd p ∧ 3 ≤ p) :
    ∃ B : List ℕ, B.length=L.length ∧
      (∀ Q ∈ B, ∃ k : ℕ, 2^k<Q ∧ 5*Q<6*2^k) ∧
      ((2^(2*d)+1)*B.prod) ∣ (2^(2*(d*L.prod))+1) := by
  induction L generalizing d with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons p tail ih =>
    have hp := valid p (List.mem_cons_self ..)
    obtain ⟨Q,layer,slot⟩ := layer_product hd hp.1 large hp.2
    have big : 9 ≤ d*p := by nlinarith only [Nat.mul_le_mul_left d hp.2,large]
    obtain ⟨B,len,slots,rest⟩ := ih (hd.mul hp.1) big
      (fun j hj => valid j (List.mem_cons_of_mem p hj))
    refine ⟨Q::B,by simp [len],?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hb
      · exact slot
      · exact slots x hb
    · simpa only [List.prod_cons,Nat.mul_assoc] using
        (mul_dvd_mul layer (dvd_refl B.prod)).trans rest

/-- If the first odd multiplier already exceeds the cutoff, only that
one is exempt from the count at 3. -/
theorem rough_multiplier_count (L : List ℕ) {a b : ℕ} {P : Finset ℕ}
    (valid : ∀ p ∈ L, Odd p ∧ 9 ≤ p) (ha : a=2*L.prod)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^b)*(∏ p ∈ P, (p+1)) = (2^(a+1)*3^b)*(∏ p ∈ P,p)) :
    L.length ≤ b+1 := by
  classical
  cases L with
  | nil => simp
  | cons p tail =>
    have hp := valid p (by simp)
    obtain ⟨B,len,slots,packed⟩ := pack_chain tail hp.1 hp.2
      (fun j hj => ⟨(valid j (by simp [hj])).1,by have := (valid j (by simp [hj])).2; omega⟩)
    have five : 5 ∣ 2^(2*p)+1 := by
      rw [pow_mul]
      simpa only [Nat.reducePow,one_pow,Nat.reduceAdd] using
        (hp.1.nat_add_dvd_pow_add_pow (x:=4) (y:=1))
    let v := fun i : Fin B.length => B[i.val]
    have pack : 5*(∏ i : Fin B.length, v i) ∣ 2^a+1 := by
      rw [show (∏ i : Fin B.length, v i)=B.prod from Fin.prod_univ_getElem B]
      simpa only [ha,List.prod_cons,Nat.mul_assoc] using
        (mul_dvd_mul five (dvd_refl B.prod)).trans packed
    have count := source_slots Finset.univ v pr balance pack
      (fun i _ => slots _ (List.getElem_mem ..))
    simp only [Finset.card_univ,Fintype.card_fin,len] at count
    simp only [List.length_cons]
    omega

/-- The three excluded progressions rule out the prime divisors 3, 5
and 7 of a/2. The first remaining prime is at least 11. -/
theorem fixed_765 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=764) (ha : padicValNat 2 n % 4=2)
    (h12 : padicValNat 2 n % 12≠6) (h20 : padicValNat 2 n % 20≠10)
    (h28 : padicValNat 2 n % 28≠14) :
    ((padicValNat 2 n / 2).primeFactorsList).length ≤ 765 := by
  let a := padicValNat 2 n
  let m := a/2
  change a%4=2 at ha
  change a%12≠6 at h12
  change a%20≠10 at h20
  change a%28≠14 at h28
  have nz : m ≠ 0 := by dsimp [m]; omega
  have oddM : m%2=1 := by dsimp [m]; omega
  have am : a=2*m := by dsimp [m]; omega
  have valid (p : ℕ) (h : p ∈ m.primeFactorsList) : Odd p ∧ 9 ≤ p := by
    have prime := Nat.prime_of_mem_primeFactorsList h
    have dvd := Nat.dvd_of_mem_primeFactorsList h
    have ne : p ≠ 2 := by rintro rfl; obtain ⟨k,hk⟩ := dvd; omega
    refine ⟨prime.odd_of_ne_two ne,?_⟩
    by_contra! small
    have options : ∀ z : Fin 9, (z:ℕ).Prime → (z:ℕ)≠2 →
        (z:ℕ)=3 ∨ (z:ℕ)=5 ∨ (z:ℕ)=7 := by decide
    rcases options ⟨p,small⟩ prime ne with h3|h5|h7
    · change p=3 at h3
      subst p
      obtain ⟨k,hk⟩ := dvd
      omega
    · change p=5 at h5
      subst p
      obtain ⟨k,hk⟩ := dvd
      omega
    · change p=7 at h7
      subst p
      obtain ⟨k,hk⟩ := dvd
      omega
  have mult : a=2*m.primeFactorsList.prod := by rw [Nat.prod_primeFactorsList nz]; exact am
  obtain ⟨P,pr,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.balance_764 hn rep he
  exact rough_multiplier_count m.primeFactorsList valid mult pr bal

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨D,hD⟩ ⟨E,hE⟩
  let C := max 1 (max D E)
  let limit : ℕ := 765
  refine ⟨2*C^limit,?_⟩
  intro n hn rep he ha h12 sieve
  let a := padicValNat 2 n
  let m := a/2
  change a%4=2 at ha
  have nz : m ≠ 0 := by dsimp [m]; omega
  have twiceHalf : a=2*m := by dsimp [m]; omega
  have once := hD n hn rep he ha h12 sieve
  have repeated := hE n hn rep he ha h12 sieve
  have upper (p : ℕ) (h : p ∈ m.primeFactorsList) : p ≤ C := by
    have prime := Nat.prime_of_mem_primeFactorsList h
    by_cases twice : p^2 ∣ m
    · exact (repeated p prime twice).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (once p prime (Nat.dvd_of_mem_primeFactorsList h) twice).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  have length : m.primeFactorsList.length ≤ limit :=
    fixed_765 hn rep he ha h12 (sieve 10 (Finset.mem_insert_self _ _))
      (sieve 14 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have product := List.prod_le_pow_card m.primeFactorsList C upper
  rw [Nat.prod_primeFactorsList nz] at product
  have pos : 0 < C := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  have bound : m ≤ C^limit := product.trans (Nat.pow_le_pow_right pos length)
  change a ≤ 2*C^limit
  rw [twiceHalf]
  exact Nat.mul_le_mul_left 2 bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2
