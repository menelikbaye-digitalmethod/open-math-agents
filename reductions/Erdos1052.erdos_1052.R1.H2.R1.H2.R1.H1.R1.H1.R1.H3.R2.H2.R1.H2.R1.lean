import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# Orders of 2 at prime-power indices

Write a = v₂(n) = 2^t u with u odd. Each odd prime power l^j dividing u
has a prime divisor q of 2^a+1 at which 2 has order 2^(t+1) l^j. Apart
from at most 18 indices, all such primes have multiplicity one in n.
Two places in the repeated set are already occupied by r and by a prime
z = 2 mod 3 of the Fermat number F = 2^(2^t)+1.

If l = 2 mod 3 divides F, the cofactor at every positive level contains
l exactly once. Its residue is 1 mod 3, so it has a different prime
q = 2 mod 3. This q is repeated: 5+1 already supplies the single
factor 3 in n. The sum of v_l(u) over all such primes l is at most |S|-2, hence at most 18.

It suffices to bound the Fermat index t, then for each fixed t the large
first-layer primes l in the simple and repeated cases, and finally, for
each fixed regular pair (t,l), the length of consecutive layers containing
only simple primes. The last bound can depend on t and l.

The local cofactor calculation extends the parent reduction's geometric
sum argument. The proof uses the merged unitary balance and its uniqueness
of the supplier of a simple prime.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1

private theorem new_prime {r x : ℕ} (rp : r.Prime) (hr : 3 ≤ r) (hx : 3 ≤ x) (hx3 : x % 3 = 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x^r+1 ∧ 2*r ∣ q-1 ∧ orderOf (-(x : ZMod q)) = r ∧ (r % 3 = 2 → r ∣ x+1 → q % 3 = 2) := by
  let : Fact r.Prime := ⟨rp⟩
  have ro := rp.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := (show x+1 ∣ x^r+1 by simpa using ro.nat_add_dvd_pow_add_pow x 1)
  obtain ⟨q,qp,qt,qr,hsieve⟩ : ∃ q, Nat.Prime q ∧ q ∣ t ∧ q ≠ r ∧ (r % 3 = 2 → r ∣ x+1 → q % 3 = 2) := by
    by_cases hd : r ∣ x+1
    ·
      have rx := Nat.le_of_dvd (by omega) hd
      have htbig : r < t := by
        have hl := Nat.pow_le_pow_right (by omega : 0 < x) hr
        by_contra! hc
        have hlt := Nat.mul_le_mul_left (x+1) (le_trans hc rx)
        nlinarith [Nat.mul_le_mul_right (x^2) hx]
      have hv := padicValNat.pow_add_pow ro hd (show ¬ r ∣ x by
        intro h
        have : r ∣ 1 := (Nat.dvd_add_right h).mp hd
        exact rp.not_dvd_one this) ro
      simp only [one_pow, ht, padicValNat.mul (by omega : x+1 ≠ 0) (by omega : t ≠ 0),
        padicValNat.self rp.one_lt, Nat.add_left_cancel_iff] at hv
      have rt : r ∣ t := (dvd_iff_padicValNat_ne_zero (p := r) (by omega : t ≠ 0)).mpr (by omega)
      obtain ⟨s,hs⟩ := rt
      have sgt : 1 < s := by
        by_contra! h
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h] at hs <;> omega
      obtain ⟨q,qp,qs,hq3⟩ : ∃ q, Nat.Prime q ∧ q ∣ s ∧ (r % 3 = 2 → q % 3 = 2) := by
        by_cases h3 : r % 3 = 2
        · have eqn := congrArg (· % 3) ht
          rw [hs,Nat.mul_mod (x+1),Nat.mul_mod r,Nat.add_mod (x^r),Nat.pow_mod x,
            hx3,one_pow,Nat.add_mod x,hx3,h3] at eqn
          have sm : s % 3 = 2 := by
            by_contra h
            rcases (show s % 3 = 0 ∨ s % 3 = 1 by omega) with e | e <;> norm_num [e] at eqn
          obtain ⟨q,hp,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 s sm
          exact ⟨q,hp,hd,fun _ => hm⟩
        · obtain ⟨q,qp,qs⟩ := Nat.exists_prime_and_dvd sgt.ne'
          exact ⟨q,qp,qs,fun h => (h3 h).elim⟩
      have qr : q ≠ r := by
        rintro rfl
        have h2 : q^2 ∣ t := by rw [hs,pow_two]; exact Nat.mul_dvd_mul_left q qs
        have := (padicValNat_dvd_iff_le (by omega : t ≠ 0)).mp h2
        omega
      exact ⟨q,qp,qs.trans (hs ▸ dvd_mul_left s r),qr,fun h _ => hq3 h⟩
    · have gt : 1 < t := by
        have hl := Nat.pow_le_pow_right (by omega : 0 < x) hr
        by_contra! h
        have small := Nat.mul_le_mul_left (x+1) h
        nlinarith [Nat.mul_le_mul_right (x^2) hx]
      obtain ⟨q,qp,qt⟩ := Nat.exists_prime_and_dvd gt.ne'
      refine ⟨q,qp,qt,?_,fun _ h => (hd h).elim⟩
      rintro rfl
      let : Fact q.Prime := ⟨qp⟩
      apply hd
      have hq : q ∣ x^q+1 := qt.trans (ht ▸ dvd_mul_left t (x+1))
      have z := (ZMod.natCast_eq_zero_iff _ q).mpr hq
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast at z ⊢
      simpa only [ZMod.pow_card] using z
  let : Fact q.Prime := ⟨qp⟩
  have qt0 := (ZMod.natCast_eq_zero_iff t q).mpr qt
  have qbig : q ∣ x^r+1 := qt.trans (ht ▸ dvd_mul_left t (x+1))
  have hgeom : (t : ℤ) = ∑ i ∈ Finset.range r, (-(x : ℤ))^i := by
    have g := geom_sum_mul (-(x : ℤ)) r
    rw [ro.neg_pow] at g
    have eqn : (x : ℤ)^r+1 = (x+1)*t := by exact_mod_cast ht
    apply mul_right_cancel₀ (show (x : ℤ)+1 ≠ 0 by positivity)
    linarith only [g,eqn,mul_comm (t : ℤ) (x+1), mul_neg (∑ i ∈ Finset.range r, (-(x : ℤ))^i) ((x:ℤ)+1),
      show -(x:ℤ)-1 = -((x:ℤ)+1) by ring]
  have hne : -(x : ZMod q) ≠ 1 := by
    intro h
    have g := congrArg (Int.castRingHom (ZMod q)) hgeom
    simp [h] at g
    exact qr ((Nat.prime_dvd_prime_iff_eq qp rp).mp
      ((ZMod.natCast_eq_zero_iff r q).mp (g.symm.trans qt0)))
  have hpow := (ZMod.natCast_eq_zero_iff _ q).mpr qbig
  push_cast at hpow
  have hp1 : (-(x : ZMod q)) ^ r = 1 := by rw [ro.neg_pow]; linear_combination -hpow
  have ord : orderOf (-(x : ZMod q)) = r :=
    ((Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one hp1)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hx0 : -(x : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow rp.ne_zero] at hp1
  have rd : r ∣ q-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)
  have q2 : q ≠ 2 := by
    rintro rfl
    exact rp.not_dvd_one rd
  exact ⟨q,qp,qbig, (Nat.coprime_primes Nat.prime_two rp |>.mpr (by omega)).mul_dvd_of_dvd_of_dvd
    (by obtain ⟨k,hk⟩ := qp.odd_of_ne_two q2; exact ⟨k, by omega⟩) rd, ord, hsieve⟩


-- For every odd prime power in the odd part of a, produce a divisor with
-- the full prescribed order, including the entire 2-part.
private theorem primitive_layer {a t u l j : ℕ} (ht : 0 < t) (ea : a = 2^t*u)
    (uo : Odd u) (lp : l.Prime) (lo : l ≠ 2) (ld : l^(j+1) ∣ u) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ 2^a+1 ∧
      orderOf (2 : ZMod q) = 2^(t+1) * l^(j+1) ∧
      (l % 3 = 2 → l ∣ 2^(2^t)+1 → q % 3 = 2) := by
  let : Fact l.Prime := ⟨lp⟩
  have odd := lp.odd_of_ne_two lo
  let y := 2^(2^t)
  let x := y^(l^j)
  have ty : 2 ≤ 2^t := Nat.le_self_pow ht.ne' _
  have y3 : 3 ≤ y := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) ty)
  have x3 : 3 ≤ x := y3.trans (Nat.le_self_pow (pow_ne_zero _ lp.ne_zero) _)
  have ym : y % 3 = 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [y,pow_succ 2 k,mul_comm (2^k) 2,pow_mul]
    rw [Nat.pow_mod]; norm_num
  have xm : x % 3 = 1 := by dsimp [x]; rw [Nat.pow_mod,ym,one_pow]; decide
  obtain ⟨q,qp,qd,ql,ord,sieve⟩ := new_prime lp (lt_of_le_of_ne lp.two_le lo.symm) x3 xm
  let : Fact q.Prime := ⟨qp⟩
  have q2 : q ≠ 2 := by
    rintro rfl
    have hh := Nat.le_of_dvd (by decide : 0 < 2-1) ql
    have := lp.two_le
    omega
  have qgt := lt_of_le_of_ne qp.two_le q2.symm
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr qd
  push_cast at z
  have Hx : x^l = 2^(2^t*l^(j+1)) := by simp [x,y,pow_succ, pow_mul]
  have half : (2 : ZMod q)^(2^t*l^(j+1)) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr (Hx ▸ qd)
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨c,ec⟩ := ld
  have co := (Nat.odd_mul.mp (ec ▸ uo)).2
  have qbig : q ∣ 2^a+1 := by
    rw [ea,ec,← Nat.mul_assoc,pow_mul]
    apply (Hx ▸ qd).trans
    simpa using co.nat_add_dvd_pow_add_pow (2^(2^t*l^(j+1))) 1
  have screened (h3 : l % 3 = 2) (hd : l ∣ y+1) : q % 3 = 2 :=
    sieve h3 (hd.trans (by simpa [x] using (odd.pow (n := j)).nat_add_dvd_pow_add_pow y 1))
  refine ⟨q,qp,qgt,qbig, Nat.dvd_antisymm ?_ ?_,screened⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(t+1)*l^(j+1) = (2^t*l^(j+1))*2 by ring, pow_mul, half]
    norm_num
  · have on : (-1 : ZMod q) ≠ 1 := by
      intro h
      have zz : (2 : ZMod q) = 0 := by linear_combination -h
      have dv := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using zz)
      exact (not_le_of_gt qgt) (Nat.le_of_dvd (by decide) dv)
    have top : orderOf ((2 : ZMod q)^(l^(j+1))) = 2^(t+1) := by
      have half' : ((2 : ZMod q)^(l^(j+1)))^(2^t) = -1 := by rwa [← pow_mul,mul_comm]
      apply orderOf_eq_prime_pow
      · rw [half']; exact on
      · rw [pow_succ 2 t,pow_mul,half']; norm_num
    have base : (-(y : ZMod q))^(l^j) = -(x : ZMod q) := by simp [x,(odd.pow (n := j)).neg_pow]
    have bottom : orderOf (-(y : ZMod q)) = l^(j+1) := by
      apply orderOf_eq_prime_pow
      · rw [base]
        intro h
        rw [h,orderOf_one] at ord
        exact lp.ne_one ord.symm
      · rw [pow_succ,pow_mul,base,← ord,pow_orderOf_eq_one]
    have cop := (Nat.coprime_primes Nat.prime_two lp).mpr lo.symm
    have cy : (orderOf (-(y : ZMod q))).Coprime 2 := bottom ▸ (cop.symm.pow_left _)
    have bot : l^(j+1) ∣ orderOf (2 : ZMod q) := by
      rw [← bottom, ← cy.orderOf_pow]
      simpa [neg_sq,y] using (show orderOf (((2 : ZMod q)^(2^t))^2) ∣ orderOf (2 : ZMod q) from
        (orderOf_pow_dvd 2).trans (orderOf_pow_dvd (2^t)))
    exact ((cop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd
      (top ▸ orderOf_pow_dvd (l^(j+1))) bot

private theorem fermat_anchor {a t u : ℕ} (ht : 0 < t) (ea : a = 2^t*u) (uo : Odd u) :
    ∃ z : ℕ, z.Prime ∧ 2 < z ∧ z % 3 = 2 ∧ z ∣ 2^(2^t)+1 ∧ z ∣ 2^a+1 ∧
      orderOf (2 : ZMod z) = 2^(t+1) := by
  have fm : (2^(2^t)+1) % 3 = 2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [pow_succ 2 k,mul_comm (2^k) 2,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨z,zp,zd,zm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ fm
  have z2 : z ≠ 2 := by
    rintro rfl
    have even : 2 ∣ 2^(2^t) := dvd_pow_self _ (by positivity)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right even).mp zd)
  have zgt := lt_of_le_of_ne zp.two_le z2.symm
  have powz := (ZMod.natCast_eq_zero_iff _ z).mpr zd
  push_cast at powz
  have minus := eq_neg_of_add_eq_zero_left powz
  refine ⟨z,zp,zgt,zm,zd,?_,orderOf_eq_prime_pow ?_ ?_⟩
  · rw [ea,pow_mul]
    exact zd.trans (by simpa using uo.nat_add_dvd_pow_add_pow (2^(2^t)) 1)
  · intro h
    have zero : (2 : ZMod z) = 0 := by linear_combination powz - h
    exact (not_le_of_gt zgt) (Nat.le_of_dvd (by decide : 0 < 2)
      ((ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using zero)))
  · rw [pow_succ,pow_mul,minus]; norm_num

-- The factor 5+1 uses the unique copy of 3 in the unitary balance.
private theorem classify {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (h5 : 5 ∣ n) (h4 : 4 ∣ padicValNat 2 n) (hpos : 0 < padicValNat 2 n)
    {q : ℕ} (qp : q.Prime) (qgt : 2 < q) (qd : q ∣ 2^padicValNat 2 n+1) :
    (q ∉ S → n.factorization q = 1) ∧ (q % 3 = 2 → q ∈ S) := by
  have d2 : 2 ∣ n := dvd_of_one_le_padicValNat hpos
  obtain ⟨K,K',P,hP,hK,_,_,E,mem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hS d2
  obtain ⟨_,base,uniq,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  have qm (hs : q ∉ S) := base q qp (by omega) hs qd
  constructor
  · intro hs
    have dn := ((mem q).mp (qm hs)).2.2.1
    have pos := qp.factorization_pos_of_dvd hn.2.ne' dn
    have low : ¬ 2 ≤ n.factorization q := fun he => hs ((hS q).mpr
      ⟨qp,by omega,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    omega
  · intro hm
    by_contra hs
    have sm (p : ℕ) (hp : p < 128) : p ∉ S := fun h => (not_le_of_gt hp) (ha p h).1
    have m5 := (mem 5).mpr ⟨by decide,by decide,h5,sm 5 (by decide)⟩
    have e := uniq 3 (by decide) (by decide) (sm 3 (by decide)) q (qm hs) 5 m5
      (by omega) (by decide)
    subst q
    obtain ⟨k,hk⟩ := h4
    have z := (ZMod.natCast_eq_zero_iff _ 5).mpr qd
    rw [hk,pow_mul] at z
    push_cast at z
    change (16 : ZMod 5)^k+1 = 0 at z
    rw [show (16 : ZMod 5) = 1 by decide,one_pow] at z
    exact (by decide : (1:ZMod 5)+1 ≠ 0) z

-- Disjoint blocks of length B+1 must use different exceptional primes.
private theorem bound_blocks {k B : ℕ} (E : Finset ℕ) (bad : ℕ → ℕ → Prop)
    (unique : ∀ i j q, bad i q → bad j q → i = j)
    (hit : ∀ b, (b+1)*(B+1) ≤ k → ∃ i < B+1, ∃ q ∈ E, bad (b*(B+1)+i) q) :
    k < (E.card+1)*(B+1) := by
  classical
  by_contra! h
  have ex (b : ℕ) (hb : b < E.card+1) : ∃ q ∈ E, ∃ i < B+1, bad (b*(B+1)+i) q := by
    obtain ⟨i,hi,q,hq,hbad⟩ := hit b ((Nat.mul_le_mul_right _ hb).trans h)
    exact ⟨q,hq,i,hi,hbad⟩
  let f (b : ℕ) := if hb : b < E.card+1 then (ex b hb).choose else 0
  have spec (b : ℕ) (hb : b < E.card+1) : f b ∈ E ∧ ∃ i < B+1, bad (b*(B+1)+i) (f b) := by
    rw [show f b = (ex b hb).choose from dif_pos hb]
    exact (ex b hb).choose_spec
  have c : (Finset.range (E.card+1)).card ≤ E.card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun b hb => (spec b (Finset.mem_range.mp hb)).1
    · intro b hb d hd hbd
      obtain ⟨i,hi,h₁⟩ := (spec b (Finset.mem_range.mp hb)).2
      obtain ⟨j,hj,h₂⟩ := (spec d (Finset.mem_range.mp hd)).2
      rw [hbd] at h₁
      have eqn := unique _ _ _ h₁ h₂
      have sep (a c : ℕ) (lt : a < c) : a*(B+1)+(B+1) ≤ c*(B+1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (B+1) lt
      rcases lt_trichotomy b d with lt | h | lt
      · have := sep _ _ lt; omega
      · exact h
      · have := sep _ _ lt; omega
  simp at c

-- Distinct prime powers, including those based at different primes, cannot
-- spend the same exception twice.
private theorem count_indices {U X : Finset ℕ} (k : ℕ → ℕ)
    (primes : ∀ l ∈ U, Nat.Prime l)
    (levels : ∀ l ∈ U, ∀ i < k l, l^(i+1) ∈ X) : ∑ l ∈ U, k l ≤ X.card := by
  let I := U.sigma (fun l => Finset.range (k l))
  let f (v : Σ _ : ℕ, ℕ) := v.1^(v.2+1)
  have c : I.card ≤ X.card := by
    apply Finset.card_le_card_of_injOn f
    · intro v hv
      obtain ⟨lv,iv⟩ := Finset.mem_sigma.mp hv
      exact levels _ lv _ (Finset.mem_range.mp iv)
    · rintro ⟨l,i⟩ h₁ ⟨p,j⟩ h₂ e
      have lp := primes l (Finset.mem_sigma.mp h₁).1
      have pp := primes p (Finset.mem_sigma.mp h₂).1
      change l^(i+1) = p^(j+1) at e
      have d : l ∣ p^(j+1) := e ▸ dvd_pow_self l (Nat.succ_ne_zero i)
      obtain rfl := (Nat.prime_dvd_prime_iff_eq lp pp).mp (lp.dvd_of_dvd_pow d)
      obtain rfl := Nat.succ.inj ((Nat.pow_right_injective lp.two_le) e)
      rfl
  simpa [I,Finset.card_sigma] using c

-- A single set of at most 18 order indices works simultaneously for all l.
theorem exceptional_indices {n t u r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (h5 : 5 ∣ n) (h4 : 4 ∣ padicValNat 2 n) (hpos : 0 < padicValNat 2 n)
    (hr : r ∈ S) (hno : ¬ r ∣ 2^padicValNat 2 n+1)
    (ht : 0 < t) (ea : padicValNat 2 n = 2^t*u) (uo : Odd u) :
    let witness := fun (l j q : ℕ) =>
      q.Prime ∧ 2 < q ∧ q ∣ 2^padicValNat 2 n+1 ∧ orderOf (2 : ZMod q) = 2^(t+1)*l^j
    ∃ X : Finset ℕ, X.card ≤ S.card-2 ∧
      (∑ l ∈ u.primeFactors.filter (fun l => l % 3 = 2 ∧ l ∣ 2^(2^t)+1), u.factorization l) ≤ X.card ∧
      ∀ l j : ℕ, l.Prime → l ≠ 2 → l^(j+1) ∣ u →
      (l % 3 = 2 → l ∣ 2^(2^t)+1 → l^(j+1) ∈ X) ∧
      (l^(j+1) ∉ X → ((∃ q, witness l (j+1) q) ∧
        ∀ q, witness l (j+1) q → n.factorization q = 1)) := by
  intro witness
  classical
  obtain ⟨z,zp,zgt,zm,_,zd,zo⟩ := fermat_anchor ht ea uo
  have zs := (classify hn hS ha h5 h4 hpos zp zgt zd).2 zm
  have zr : z ≠ r := fun h => hno (h ▸ zd)
  let E := (S.erase r).erase z
  let X := E.image (fun q => orderOf (2 : ZMod q) / 2^(t+1))
  have ec : E.card ≤ S.card-2 := by
    dsimp [E]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨zr,zs⟩),Finset.card_erase_of_mem hr]
    omega
  have mark : ∀ l j : ℕ, l.Prime → l ≠ 2 → l^(j+1) ∣ u →
      (l % 3 = 2 → l ∣ 2^(2^t)+1 → l^(j+1) ∈ X) ∧
      (l^(j+1) ∉ X → ((∃ q, witness l (j+1) q) ∧
        ∀ q, witness l (j+1) q → n.factorization q = 1)) := by
    intro l j lp lo ld
    obtain ⟨q,qp,qgt,qd,qo,qm⟩ := primitive_layer ht ea uo lp lo ld
    have w : witness l (j+1) q := ⟨qp,qgt,qd,qo⟩
    have inside {v : ℕ} (h : witness l (j+1) v) (vs : v ∈ S) :
        l^(j+1) ∈ X := by
      have vr : v ≠ r := fun eq => hno (eq ▸ h.2.2.1)
      have vz : v ≠ z := by
        rintro rfl
        have e := zo.symm.trans h.2.2.2
        have gt := Nat.one_lt_pow (Nat.succ_ne_zero j) lp.one_lt
        have more := Nat.mul_lt_mul_of_pos_left gt (by positivity : 0 < 2^(t+1))
        rw [Nat.mul_one] at more
        exact (ne_of_lt more) e
      apply Finset.mem_image.mpr
      exact ⟨v,Finset.mem_erase.mpr ⟨vz,Finset.mem_erase.mpr ⟨vr,vs⟩⟩,
        by rw [h.2.2.2,Nat.mul_div_cancel_left _ (by positivity)]⟩
    constructor
    · exact fun h3 hf => inside w ((classify hn hS ha h5 h4 hpos qp qgt qd).2 (qm h3 hf))
    · intro outside
      exact ⟨⟨q,w⟩,fun v h => (classify hn hS ha h5 h4 hpos h.1 h.2.1 h.2.2.1).1
        (fun vs => outside (inside h vs))⟩
  refine ⟨X,Finset.card_image_le.trans ec,?_,mark⟩
  apply count_indices u.factorization
  · intro l hl
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hl).1
  · intro l hl j hj
    obtain ⟨lm,hm,hd⟩ := Finset.mem_filter.mp hl
    have lp := Nat.prime_of_mem_primeFactors lm
    have lo : l ≠ 2 := fun e => uo.not_two_dvd_nat (show 2 ∣ u from e ▸ Nat.dvd_of_mem_primeFactors lm)
    have uz := (Nat.mem_primeFactors.mp lm).2.2
    exact (mark l j lp lo ((lp.pow_dvd_iff_le_factorization uz).mpr hj)).1 hm hd

-- An exceptional prime l (2 mod 3 and dividing the Fermat number) has
-- height at most |X|. For the others only consecutive simple layers matter.
private theorem tower_bound {l k B : ℕ} {X : Finset ℕ} (lp : l.Prime)
    (simple : ℕ → Prop)
    (marked : ∀ i < k, l^(i+1) ∉ X → simple (i+1))
    (runs : ∀ b m, b+m ≤ k → (∀ i < m, simple (b+i+1)) → m ≤ B) :
    k < (X.card+1)*(B+1) := by
  classical
  let bad (i q : ℕ) := q = l^(i+1)
  have uni (i j q : ℕ) (hi : bad i q) (hj : bad j q) : i = j :=
    Nat.succ.inj ((Nat.pow_right_injective lp.two_le) (hi.symm.trans hj))
  apply bound_blocks X bad uni
  intro b hb
  by_contra! no
  have room : b*(B+1)+(B+1) ≤ k := by simpa [Nat.add_mul] using hb
  have clean (i : ℕ) (hi : i < B+1) : l^(b*(B+1)+i+1) ∉ X :=
    fun hx => no i hi _ hx rfl
  have too := runs (b*(B+1)) (B+1) room fun i hi =>
    marked _ (by omega) (clean i hi)
  omega

def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∃ p, D = {p} ∧ ¬ r ∣ n.factorization p ∧ n.factorization r = padicValNat r (p^(r-1)-1) ∧
      (p ∉ S → 2*r^(n.factorization r) ∣ p+1)) → let t := (padicValNat 2 n).factorization 2
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2^(2^t)+1 ∧ orderOf (2 : ZMod z) = 2^(t+1)) → t ≤ A

def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ t : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∃ p, D = {p} ∧ ¬ r ∣ n.factorization p ∧ n.factorization r = padicValNat r (p^(r-1)-1) ∧
      (p ∉ S → 2*r^(n.factorization r) ∣ p+1)) → (padicValNat 2 n).factorization 2 = t →
    ∀ l : ℕ, l.Prime → 2^(2^t)+1 < l → l ∣ padicValNat 2 n →
    (∀ q : ℕ, (q.Prime ∧ 2 < q ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ orderOf (2 : ZMod q) = 2^(t+1)*l^(1)) → q ∈ S) → l ≤ A

def H3 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ t : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∃ p, D = {p} ∧ ¬ r ∣ n.factorization p ∧ n.factorization r = padicValNat r (p^(r-1)-1) ∧
      (p ∉ S → 2*r^(n.factorization r) ∣ p+1)) → (padicValNat 2 n).factorization 2 = t →
    ∀ l : ℕ, l.Prime → 2^(2^t)+1 < l → l ∣ padicValNat 2 n →
    (∃ q : ℕ, (q.Prime ∧ 2 < q ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ orderOf (2 : ZMod q) = 2^(t+1)*l^(1)) ∧ n.factorization q = 1) → l ≤ A

def H4 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ t l : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∃ p, D = {p} ∧ ¬ r ∣ n.factorization p ∧ n.factorization r = padicValNat r (p^(r-1)-1) ∧
      (p ∉ S → 2*r^(n.factorization r) ∣ p+1)) → let a := padicValNat 2 n
    a.factorization 2 = t → l.Prime → l ≠ 2 → ¬(l % 3 = 2 ∧ l ∣ 2^(2^t)+1) →
    ∀ b m : ℕ, l^(b+m) ∣ a →
    let witness := fun (j q : ℕ) => (q.Prime ∧ 2 < q ∧ q ∣ 2^(a)+1 ∧ orderOf (2 : ZMod q) = 2^(t+1)*l^(j))
    (∀ i < m, (∃ q, witness (b+i+1) q) ∧ ∀ q, witness (b+i+1) q → n.factorization q = 1) → m ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂ h₃ h₄ r hrlt
  obtain ⟨T,hT⟩ := h₁ r hrlt
  choose B hB using h₂ r hrlt
  choose C hC using h₃ r hrlt
  choose L hL using h₄ r hrlt
  let M := (Finset.range (T+1)).sup (fun t => max (2^(2^t)+1) (max (B t) (C t)))
  let K := (Finset.range (T+1)).sup (fun t => (Finset.range (M+1)).sup (L t))
  let H := 19*(K+1)
  refine ⟨2^T * ((M+1)^H)^(M+1),?_⟩
  intro n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 htprod hc hr hno D hsupp
  let a := padicValNat 2 n
  let t := a.factorization 2
  let u := a / 2^t
  have ap : 0 < a := lt_of_lt_of_le (by decide : 0 < 48) h48
  have ea : a = 2^t*u := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have du : u ∣ a := Nat.ordCompl_dvd a 2
  have up : 0 < u := Nat.ordCompl_pos 2 ap.ne'
  have uo : Odd u := by
    have dt : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ap.ne'
    exact Nat.not_even_iff_odd.mp (fun he => dt (even_iff_two_dvd.mp he))
  have tp : 0 < t := Nat.prime_two.factorization_pos_of_dvd ap.ne' ((by decide : 2 ∣ 4).trans h4)
  obtain ⟨z,zp,zgt,zm,zf,zd,zo⟩ := fermat_anchor tp ea uo
  have zs := (classify hn hS ha h5 h4 ap zp zgt zd).2 zm
  have tT : t ≤ T := hT n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 htprod hc hr hno hsupp ⟨z,zs,zm,zf,zo⟩
  have tm := Finset.mem_range.mpr (Nat.lt_succ_of_le tT)
  have tbound : max (2^(2^t)+1) (max (B t) (C t)) ≤ M := Finset.le_sup
    (f := fun t => max (2^(2^t)+1) (max (B t) (C t))) tm
  obtain ⟨X,xc,weight,mark⟩ := exceptional_indices hn hS ha h5 h4 ap hr hno tp ea uo
  have xc18 : X.card ≤ 18 := xc.trans (Nat.sub_le_sub_right hc 2)
  have bounds (l : ℕ) (lm : l ∈ u.primeFactors) : l ≤ M ∧ u.factorization l ≤ H := by
    obtain ⟨lp,ld,_⟩ := Nat.mem_primeFactors.mp lm
    have lo : l ≠ 2 := fun e => (Nat.not_dvd_ordCompl Nat.prime_two ap.ne') (show 2 ∣ u from e ▸ ld)
    have la := ld.trans du
    have lM : l ≤ M := by
      by_cases small : l ≤ 2^(2^t)+1
      · exact small.trans ((le_max_left _ _).trans tbound)
      have large := Nat.lt_of_not_ge small
      by_cases allrep : ∀ q : ℕ, (q.Prime ∧ 2 < q ∧ q ∣ 2^a+1 ∧ orderOf (2 : ZMod q) = 2^(t+1)*l^1) → q ∈ S
      · exact (hB t n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 htprod hc hr hno hsupp rfl l lp large la allrep).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans tbound))
      · push Not at allrep
        obtain ⟨q,hw,ns⟩ := allrep
        have one := (classify hn hS ha h5 h4 ap hw.1 hw.2.1 hw.2.2.1).1 ns
        exact (hC t n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 htprod hc hr hno hsupp rfl l lp large la ⟨q,hw,one⟩).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans tbound))
    refine ⟨lM,?_⟩
    let witness := fun (j q : ℕ) =>
      q.Prime ∧ 2 < q ∧ q ∣ 2^a+1 ∧ orderOf (2 : ZMod q) = 2^(t+1)*l^j
    let simple := fun j => (∃ q, witness j q) ∧ ∀ q, witness j q → n.factorization q = 1
    let special := l % 3 = 2 ∧ l ∣ 2^(2^t)+1
    by_cases hs : special
    · have mem : l ∈ u.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ 2^(2^t)+1) :=
        Finset.mem_filter.mpr ⟨lm,hs⟩
      have e := (Finset.single_le_sum (f := fun i => u.factorization i) (fun _ _ => Nat.zero_le _) mem).trans weight
      exact (e.trans xc18).trans ((by decide : 18 ≤ 19).trans
        (Nat.le_mul_of_pos_right 19 (Nat.succ_pos K)))
    have marked (i : ℕ) (hi : i < u.factorization l) : l^(i+1) ∉ X → simple (i+1) :=
      (mark l i lp lo ((lp.pow_dvd_iff_le_factorization up.ne').mpr hi)).2
    have runs (b m : ℕ) (bm : b+m ≤ u.factorization l)
        (clean : ∀ i < m, simple (b+i+1)) : m ≤ L t l :=
      hL t l n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 htprod hc hr hno hsupp rfl lp lo hs b m (((lp.pow_dvd_iff_le_factorization up.ne').mpr bm).trans du) clean
    have kbound := tower_bound lp simple marked runs
    have lK : L t l ≤ K := (Finset.le_sup (f := L t) (Finset.mem_range.mpr (Nat.lt_succ_of_le lM))).trans
      (Finset.le_sup (f := fun t => (Finset.range (M+1)).sup (L t)) tm)
    exact kbound.le.trans (Nat.mul_le_mul (Nat.succ_le_succ xc18) (Nat.succ_le_succ lK))
  have sub : u.primeFactors ⊆ Finset.range (M+1) := fun l lm =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (bounds l lm).1)
  have num : u.primeFactors.card ≤ M+1 := by simpa using Finset.card_le_card sub
  have ub : u ≤ ((M+1)^H)^(M+1) := calc
    u = ∏ l ∈ u.primeFactors, l^u.factorization l := Nat.prod_primeFactors_pow_factorization up.ne'
    _ ≤ ∏ _l ∈ u.primeFactors, (M+1)^H := by
      apply Finset.prod_le_prod'
      intro l lm
      obtain ⟨bl,bh⟩ := bounds l lm
      exact (Nat.pow_le_pow_left (bl.trans (Nat.le_succ _)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) bh)
    _ = ((M+1)^H)^u.primeFactors.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) num
  change a ≤ _
  rw [ea]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) tT) ub


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1
