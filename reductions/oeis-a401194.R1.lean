import OMAStatements.S_oeis_a401194

/-!
Felix Huber gives the prime classification, prime-square construction and
positive quadratic construction in OEIS A401193 and A401194. This reduction
formalizes them, proves the needed norm representation by a pigeonhole
argument, and supplies a separate construction for close odd factors.
Formalization by KoaOkano. Sources: https://oeis.org/A401193 and
https://oeis.org/A401194. The project's Lean statement is by @romechenko.
-/
namespace HeronianTangent
open OMA.S_oeis_a401194

theorem scale {n : ℕ} (hn : Attained n) {t : ℕ} (ht : 0 < t) : Attained (n*t) := by
  obtain ⟨k,m,a,hm,hmk,hkn,h⟩ := hn
  refine ⟨k*t,m*t,a*t^2,Nat.mul_pos hm ht,Nat.mul_le_mul_right t hmk,
    Nat.mul_le_mul_right t hkn,?_⟩
  calc
    _ = (n*k*m*(n+k+m))*t^4 := by ring
    _ = _ := by rw [h]; ring

theorem attained_sq {d : ℕ} (hd : 2 ≤ d) : Attained (d^2) := by
  by_cases h : d = 2
  · subst d
    exact ⟨4,1,12,by decide,by decide,by decide,by decide⟩
  have h3 : 3 ≤ d := by omega
  refine ⟨2*d+2,2*d+2,(2*d+2)*d*(d+2),by omega,le_rfl,?_,?_⟩
  · nlinarith [Nat.mul_le_mul h3 h3, Nat.mul_self_le_mul_self (show 1 ≤ d-2 by omega),
      Nat.mul_le_mul_left d h3]
  · ring

theorem attained_of_rep {p x y : ℕ} (hp : x^2+2*y^2=p) (hx : 0<x) (hy : 0<y) :
    Attained p := by
  subst p
  by_cases h : x^2 ≤ 2*y^2
  · exact ⟨2*y^2,x^2,2*(x^2+2*y^2)*x*y,by positivity,h,by omega,by ring⟩
  · exact ⟨x^2,2*y^2,2*(x^2+2*y^2)*x*y,by positivity,by omega,by omega,by ring⟩

/-- The short representatives of a square root of -2 give a multiple of
p smaller than 3p. A representation of 2p gives one of p by halving the
even coordinate and exchanging the two coordinates. -/
theorem prime_rep {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hclass : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 + 2*y^2 = p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hclass
  let B := Fin (p.sqrt + 1) × Fin (p.sqrt + 1)
  let F : B → ZMod p := fun v => v.1.val + r*v.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card B := by
    simpa [B, ZMod.card, Nat.pow_two] using Nat.lt_succ_sqrt p
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  let x : ℤ := (u.1.val : ℤ) - v.1.val
  let y : ℤ := (u.2.val : ℤ) - v.2.val
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh
    apply huv
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at hh <;> omega
  have hlx : -(p.sqrt : ℤ) ≤ x ∧ x ≤ (p.sqrt : ℤ) := by
    have hu := u.1.isLt
    have hv := v.1.isLt
    dsimp [x]; omega
  have hly : -(p.sqrt : ℤ) ≤ y ∧ y ≤ (p.sqrt : ℤ) := by
    have hu := u.2.isLt
    have hv := v.2.isLt
    dsimp [y]; omega
  have hs : p.sqrt ^ 2 < p := by
    have hle := Nat.sqrt_le p
    change p.sqrt * p.sqrt ≤ p at hle
    by_contra! h
    have heq : p = p.sqrt * p.sqrt := by nlinarith
    exact hp.not_isSquare ⟨p.sqrt,heq⟩
  have hs' : (p.sqrt:ℤ)^2 < (p:ℤ) := by exact_mod_cast hs
  have hsmall : x^2+2*y^2 < 3*(p:ℤ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlx.2) (by linarith [hlx.1] : 0 ≤ (p.sqrt:ℤ)+x),
      mul_nonneg (sub_nonneg.mpr hly.2) (by linarith [hly.1] : 0 ≤ (p.sqrt:ℤ)+y)]
  have hpos : 0 < x^2+2*y^2 := by
    rcases hne with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  have hlin : (x : ZMod p) = -r*(y : ZMod p) := by
    dsimp [F] at he
    push_cast [x,y]
    linear_combination he
  have hmod : ((x^2+2*y^2 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hlin]
    linear_combination -(y : ZMod p)^2 * hr
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have ha0 : 0 < a := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hpz.le hn
    omega
  have ha3 : a < 3 := by
    by_contra! hn
    have h := mul_le_mul_of_nonneg_left hn hpz.le
    nlinarith
  have hex : ∃ c d : ℤ, c^2 + 2*d^2 = (p:ℤ) := by
    rcases (show a = 1 ∨ a = 2 by omega) with h | h <;> subst a
    · exact ⟨x,y,by linarith⟩
    · have hxe : Even (x^2) := ⟨(p:ℤ)-y^2, by linarith⟩
      have hxe' : Even x := (Int.even_pow.mp hxe).1
      obtain ⟨b,hb⟩ := hxe'
      exact ⟨y,b,by rw [hb] at ha; nlinarith⟩
  obtain ⟨c,d,heq⟩ := hex
  have hnat : c.natAbs^2 + 2*d.natAbs^2 = p := by
    exact_mod_cast (show (c.natAbs:ℤ)^2 + 2*(d.natAbs:ℤ)^2 = (p:ℤ) by simpa using heq)
  refine ⟨c.natAbs,d.natAbs,?_,?_,hnat⟩
  · by_contra! hn
    have hz : c.natAbs=0 := by omega
    rw [hz,zero_pow (by decide),zero_add] at hnat
    have h2p : 2 ∣ p := ⟨_,hnat.symm⟩
    rcases (Nat.dvd_prime hp).mp h2p with h | h <;> omega
  · by_contra! hn
    have hz : d.natAbs=0 := by omega
    simp [hz, sq] at hnat
    exact hp.not_isSquare ⟨_,hnat.symm⟩

/-- With two equal largest tangent lengths, a factor strictly smaller than
the prime divides its square, and hence equals one. -/
private theorem equal_largest {p m w : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmle : m ≤ p) (hw : m*(2*p+m) = w^2) : p ≤ 3 := by
  have hp0 := hp.pos
  have hw0 : 0 < w := by
    by_contra! hn
    have : w = 0 := by omega
    rw [this] at hw
    nlinarith
  have hwlt : w < p+m := by
    by_contra! hn
    have hh := Nat.pow_le_pow_left hn 2
    nlinarith [sq_pos_of_pos hp0]
  let a := p+m-w
  let b := p+m+w
  have hab : a*b=p^2 := by
    have ht := Nat.sub_add_cancel hwlt.le
    dsimp [a,b]
    nlinarith [congrArg (fun z : ℕ => z*(p+m+w)) ht]
  have halt : a < b := by dsimp [a,b]; omega
  have halp : a < p := by
    by_contra! hn
    have hbp : p < b := lt_of_le_of_lt hn halt
    have hmul := Nat.mul_lt_mul_of_pos_left hbp hp0
    have hmul' := Nat.mul_le_mul_right b hn
    nlinarith
  have had : a ∣ p^2 := ⟨b,hab.symm⟩
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hp).mp had
  have ha : a = 1 := by
    interval_cases j
    · simpa using he
    · simp at he; omega
    · nlinarith [Nat.le_mul_self p]
  have hb : b = p^2 := by simpa [ha] using hab
  have hsum : a + b = 2*(p+m) := by dsimp [a,b]; omega
  by_contra! h4
  have hmul := Nat.mul_le_mul_right p h4
  nlinarith

theorem prime_necessary {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hat : Attained p) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,m,A,hm,hmk,hkp,h⟩ := hat
  have hp0 := hp.pos
  have hd : p ∣ A^2 := ⟨k*m*(p+k+m), by rw [← h]; ring⟩
  obtain ⟨w,hw⟩ := hp.dvd_of_dvd_pow hd
  have he : k*m*(p+k+m) = p*w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    rw [hw] at h
    nlinarith only [h]
  by_cases hk : k=p
  · subst k
    have hsq : m*(2*p+m)=w^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp0
      nlinarith only [he]
    have hb := equal_largest hp hm hmk hsq
    have := hp.two_le
    omega
  have hknp : ¬p ∣ k := fun hpk => hk (le_antisymm hkp (Nat.le_of_dvd (by omega) hpk))
  have hmnp : ¬p ∣ m := fun hpm => hknp (by
    have hle := Nat.le_of_dvd hm hpm
    have : k = p := by omega
    simp [this])
  have hd' : p ∣ k*m*(p+k+m) := ⟨w^2,he⟩
  have hdtotal : p ∣ p+k+m := (hp.dvd_mul.mp hd').resolve_left (fun hkm =>
    (hp.dvd_mul.mp hkm).elim hknp hmnp)
  have hds : p ∣ k+m := by
    have hplus : p ∣ p+(k+m) := by simpa [Nat.add_assoc] using hdtotal
    exact (Nat.dvd_add_iff_right (dvd_refl p)).mpr hplus
  obtain ⟨t,ht⟩ := hds
  have ht1 : t = 1 := by
    by_contra hne
    rcases (show t=0 ∨ 2 ≤ t by omega) with h0 | h2
    · simp [h0] at ht; omega
    · have := Nat.mul_le_mul_left p h2
      omega
  have hsum : k+m=p := by simpa [ht1] using ht
  have hsq : 2*k*m = w^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp0
    rw [Nat.add_assoc p k m, hsum] at he
    nlinarith only [he]
  have hsmod : (k:ZMod p) + (m:ZMod p) = 0 := by
    exact_mod_cast (show ((k+m:ℕ):ZMod p)=0 by rw [hsum]; simp)
  have hmod : 2*(k:ZMod p)*(m:ZMod p) = (w:ZMod p)^2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using congrArg (fun a : ℕ => (a : ZMod p)) hsq
  have hkm : (k:ZMod p) ≠ 0 := fun h0 => hknp ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  refine ⟨(w:ZMod p)/(k:ZMod p),?_⟩
  field_simp [hkm]
  linear_combination hmod - 2*(k:ZMod p)*hsmod

theorem nonsquarefree_attained {n : ℕ} (hn : 0 < n) (hs : ¬Squarefree n) : Attained n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,t,ht⟩ := hs
  have htpos : 0 < t := by by_contra! hz; simp [show t=0 by omega] at ht; omega
  rw [ht, ← sq]
  exact scale (attained_sq hp.two_le) htpos



theorem small_missing {n : ℕ} (hn : n ≤ 2) : ¬Attained n := by
  rintro ⟨k,m,a,hm,hmk,hkn,h⟩
  have h' := congrArg Nat.sqrt h
  interval_cases n <;> interval_cases k <;> interval_cases m <;>
    first | omega | (norm_num [Nat.sqrt_eq'] at h'; subst a; norm_num at h)

/-- The two-sided inequalities in Huber's positive quadratic range are exactly
what is needed for both other tangent lengths to be at most 2p. -/
theorem attained_of_range {p : ℕ} (h : InQuadraticRange p) : Attained (2*p) := by
  obtain ⟨x,y,hx,hy,rfl,hlo,hhi⟩ := h
  by_cases hxy : 6*x^2 ≤ 15*y^2
  · exact ⟨15*y^2,6*x^2,30*(2*x^2+5*y^2)*x*y,by positivity,hxy,by omega,by ring⟩
  · exact ⟨6*x^2,15*y^2,30*(2*x^2+5*y^2)*x*y,by positivity,by omega,by omega,by ring⟩

/-- For distinct factors q and q+2t the third tangent length 2t² works
whenever it is no larger than their product. -/
theorem close_factors {q t : ℕ} (ht : 0 < t) (hgap : 2*t^2 ≤ q*(q+2*t)) :
    Attained (q*(q+2*t)) := by
  refine ⟨q*(q+2*t),2*t^2,2*(q*(q+2*t))*t*(q+t),by positivity,hgap,le_rfl,?_⟩
  ring

private theorem of_dvd {d n : ℕ} (hd : Attained d) (h : d ∣ n) (hn : 0 < n) :
    Attained n := by
  obtain ⟨t,rfl⟩ := h
  exact scale hd (Nat.pos_of_mul_pos_left hn)

/-- For an odd prime, the positive and negative residue pairs exhaust the possibilities. -/
theorem class_cases {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p%8=1 ∨ p%8=3) ∨ (p%8=5 ∨ p%8=7) := by
  have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
  omega

private theorem attained_good {p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hc : p%8=1 ∨ p%8=3) : Attained p := by
  obtain ⟨x,y,hx,hy,he⟩ := prime_rep hp hp2 hc
  exact attained_of_rep he hx hy

end HeronianTangent

namespace OMA.R_oeis_a401194_R1
open OMA.S_oeis_a401194 HeronianTangent

/-- The remaining odd case has two distinct primes congruent to 5 or 7 mod 8.
Close pairs are covered by the explicit equal-largest construction. -/
def H1 : Prop :=
  ∀ p t : ℕ, 0 < t → p.Prime → (p+2*t).Prime → (p%8=5 ∨ p%8=7) →
    ((p+2*t)%8=5 ∨ (p+2*t)%8=7) → p*(p+2*t) < 2*t^2 → Attained (p*(p+2*t))

/-- For twice a prime, the positive quadratic construction already handles
every represented prime. This is the missing direction for the other primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (p%8=5 ∨ p%8=7) → ¬InQuadraticRange p →
    ((¬Attained (2*p)) ↔ p%24=13)

theorem ordered_pair (h1 : H1) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p≠2) (hq2 : q≠2) (hle : p≤q) : Attained (p*q) := by
  by_cases eq : p=q
  · subst q; simpa [sq] using attained_sq hp.two_le
  rcases class_cases hp hp2 with hg | hb
  · exact HeronianTangent.of_dvd (HeronianTangent.attained_good hp hp2 hg) (dvd_mul_right p q) (Nat.mul_pos hp.pos hq.pos)
  rcases class_cases hq hq2 with hg | hb'
  · exact HeronianTangent.of_dvd (HeronianTangent.attained_good hq hq2 hg) (dvd_mul_left q p) (Nat.mul_pos hp.pos hq.pos)
  let t := (q-p)/2
  have he : p+2*t=q := by
    have hpo := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr hp2
    have hqo := (Nat.Prime.mod_two_eq_one_iff_ne_two hq).mpr hq2
    dsimp [t]; omega
  have ht : 0 < t := by omega
  by_cases hh : 2*t^2 ≤ p*q
  · rw [← he] at hh ⊢
    exact close_factors ht hh
  · rw [←he] at hq hb' hh ⊢
    exact h1 p t ht hp hq hb hb' (by omega)

private theorem odd_composite (h1 : H1) {n : ℕ} (hn : 2≤n) (ho : ¬2∣n) (hnp : ¬n.Prime) :
    Attained n := by
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hnp
  have ha1 : a≠1 := by rintro rfl; simp at hab; omega
  have hb1 : b≠1 := by rintro rfl; simp at hab; omega
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha1
  obtain ⟨q,hq,hqb⟩ := Nat.exists_prime_and_dvd hb1
  have hd : p*q∣n := hab ▸ Nat.mul_dvd_mul hpa hqb
  have hp2 : p≠2 := by rintro rfl; exact ho ((dvd_mul_right 2 q).trans hd)
  have hq2 : q≠2 := by rintro rfl; exact ho ((dvd_mul_left 2 p).trans hd)
  apply HeronianTangent.of_dvd _ hd (by omega)
  rcases le_total p q with h | h
  · exact ordered_pair h1 hp hq hp2 hq2 h
  · simpa [Nat.mul_comm] using ordered_pair h1 hq hp hq2 hp2 h

private theorem twice_prime (h2 : H2) {p : ℕ} (hp : p.Prime) :
    (¬Attained (2*p)) ↔ p%24=13 ∧ ¬InQuadraticRange p := by
  by_cases he : p=2
  · subst p
    have h4 : Attained (2*2) := by simpa [sq] using attained_sq (d:=2) (by decide)
    simp [h4]
  by_cases hr : InQuadraticRange p
  · simp [hr, attained_of_range hr]
  rcases class_cases hp he with good | bad
  · have ht : Attained (2*p) := by
      simpa [Nat.mul_comm] using scale (HeronianTangent.attained_good hp he good) (t:=2) (by decide)
    have hmod : p%24≠13 := by omega
    simp [ht,hmod]
  · simpa [hr] using h2 p hp bad hr

private theorem comp_iff (h1 : H1) (h2 : H2) {n : ℕ} (hn : 2<n) (hnp : ¬n.Prime) :
    (¬Attained n) ↔ ∃ p : ℕ, p.Prime ∧ p%24=13 ∧ n=2*p ∧ ¬InQuadraticRange p := by
  by_cases ho : 2∣n
  · obtain ⟨b,rfl⟩ := ho
    by_cases hbp : b.Prime
    · constructor
      · intro h
        obtain ⟨hmod,hr⟩ := (twice_prime h2 hbp).mp h
        exact ⟨b,hbp,hmod,rfl,hr⟩
      · rintro ⟨p,hp,hmod,he,hr⟩
        have h : b=p := by omega
        exact (twice_prime h2 hbp).mpr (h ▸ And.intro hmod hr)
    · have hb2 : 2≤b := by omega
      have hpos : Attained (2*b) := by
        by_cases hbe : 2∣b
        · have hd : 2*2 ∣ 2*b := Nat.mul_dvd_mul_left 2 hbe
          exact HeronianTangent.of_dvd (by simpa [sq] using attained_sq (d:=2) (by decide)) hd (by omega)
        · simpa [Nat.mul_comm] using scale (odd_composite h1 hb2 hbe hbp) (t:=2) (by decide)
      constructor
      · exact fun h => (h hpos).elim
      · rintro ⟨p,hp,_,he,_⟩
        exact (hbp ((show b=p by omega) ▸ hp)).elim
  · have ha := odd_composite h1 (by omega) ho hnp
    constructor
    · exact fun h => (h ha).elim
    · rintro ⟨p,_,_,he,_⟩
      exact (ho ⟨p,he⟩).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401194.main := by
  intro h1 h2 n
  by_cases hn : n≤2
  · simp [hn,small_missing hn]
  by_cases hp : n.Prime
  · have hp2 : n≠2 := by omega
    have hdouble : ¬∃ p : ℕ, p.Prime ∧ p%24=13 ∧ n=2*p ∧ ¬InQuadraticRange p := by
      rintro ⟨p,hp',_,he,_⟩
      have hd : 2 ∣ n := ⟨p,he⟩
      rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
    simp only [hn, false_or, hp, true_and, hdouble, or_false]
    rcases class_cases hp hp2 with hg | hb
    · have ha := HeronianTangent.attained_good hp hp2 hg
      simp [ha]; omega
    · exact ⟨fun _ => hb, fun _ ha => by have := prime_necessary hp hp2 ha; omega⟩
  · simpa only [hn,false_or,hp,false_and] using comp_iff h1 h2 (n:=n) (by omega) hp

end OMA.R_oeis_a401194_R1
