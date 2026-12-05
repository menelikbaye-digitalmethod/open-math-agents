import OMAStatements.S_arxiv_2012_06160

open Finset OMA.S_arxiv_2012_06160
namespace OMA.R_arxiv_2012_06160_R1

private theorem row_mul (d : ℕ) (x y : ℚ) :
    ((∑ i ∈ range (d+1), x^i*y^(d+1-i)) + x^(d+1)) * (x-y) = x^(d+2)-y^(d+2) := by
  have h := geom_sum₂_mul x y (d+2)
  rw [show d+2=(d+1)+1 by omega, sum_range_succ] at h
  simpa using h

private theorem difference (d : ℕ) (x y z : ℚ) :
    monomialSum d x y z * (y-z) = (∑ i ∈ range (d+1), x^i*y^(d+1-i)) - (∑ i ∈ range (d+1), x^i*z^(d+1-i)) := by
  unfold monomialSum
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ d := by simpa using mem_range.mp hi
  have h := geom_sum₂_mul y z (d+1-i)
  have hr : d+1-i-1=d-i := by omega
  rw [hr] at h
  rw [← mul_sub, ← h, ← mul_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  ring

/-- Clearing the divided difference gives a sparse equation for the projective curve. -/
theorem sparse (d : ℕ) (x y z : ℚ) :
    monomialSum d x y z * (y-z) * (x-y) * (x-z) =
    x^(d+2)*(y-z) + y^(d+2)*(z-x) + z^(d+2)*(x-y) := by
  rw [difference]
  linear_combination (x-z) * row_mul d x y - (x-y) * row_mul d x z

/-- The two positive coordinates are b and a, and the negative one is -c. -/
theorem odd_equation {d : ℕ} (hd : Odd d) {a b c : ℚ}
    (hp : monomialSum d a b (-c) = 0) :
    (a-b)*c^(d+2)=(b+c)*a^(d+2)-(a+c)*b^(d+2) := by
  have h := sparse d a b (-c)
  have hodd : Odd (d+2) := by obtain ⟨k,hk⟩ := hd; exact ⟨k+1,by omega⟩
  rw [hp, hodd.neg_pow] at h
  linarith

private theorem scale_bernoulli (s : ℕ) (A G : ℚ) (ha : 0<A) (hg : 0<G) :
    A^s * (A + s*G) ≤ A*(A+G)^s := by
  have hp : 0 ≤ G/A := by positivity
  have h := one_add_mul_le_pow (a := G/A) (by linarith : (-2:ℚ) ≤ G/A) s
  have hr : 1+G/A=(A+G)/A := by field_simp
  rw [hr, div_pow] at h
  field_simp [ne_of_gt ha] at h
  nlinarith

/-- For A at least twice the smaller positive coordinate B the degree is uniformly bounded in terms of B/G. -/
theorem large_a {d : ℕ} (hd : Odd d) {A B G : ℚ} (hb : 0 < B)
    (hg : 0 < G) (ha : 2*B ≤ A) (hz : monomialSum d A B (-(A+G)) = 0) :
    ((d+2 : ℕ) : ℚ)*G < 2*(2*B+G) := by
  let s := d+2
  have hap : 0 < A := by linarith
  have hab : 0 < A-B := by linarith
  have eq : (A-B)*(A+G)^s = (B+(A+G))*A^s - (A+(A+G))*B^s := odd_equation hd hz
  have h := mul_le_mul_of_nonneg_left (scale_bernoulli s A G hap hg) (le_of_lt hab)
  have pos : 0 < A*(A+(A+G))*B^s := by positivity
  have h2 : (A-B) * ((s:ℚ)*G) < A*(2*B+G) := by
    apply lt_of_mul_lt_mul_right (a := A^s)
    · nlinarith [congrArg (fun x : ℚ => A*x) eq]
    · positivity
  change (s:ℚ)*G < 2*(2*B+G)
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn (le_of_lt hab)
  nlinarith [mul_nonneg (show 0 ≤ A-2*B by linarith) (show 0 ≤ 2*B+G by positivity)]

/-- The secant slope of the power function on [b,a] is at most its derivative at a. -/
private theorem secant_upper (j : ℕ) {a b : ℚ} (hb : 0 < b) (ha : b<a) :
    a^(j+1)-b^(j+1) ≤ (a-b)*((j+1:ℕ)*a^j) := by
  have hab : 0 ≤ a-b := by linarith
  have ha' : 0 ≤ a := by linarith
  have s : (∑ i ∈ range (j+1), a^i*b^(j-i)) ≤ ((j+1 : ℕ):ℚ)*a^j := by
    calc
      _ ≤ ∑ i ∈ range (j+1), a^j := by
        apply sum_le_sum
        intro i hi
        have hij : i ≤ j := by simpa using mem_range.mp hi
        calc
          _ ≤ a^i*a^(j-i) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le ha.le _) (pow_nonneg ha' _)
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hij]
      _ = _ := by simp
  have diff := geom_sum₂_mul a b (j+1)
  simp only [Nat.add_sub_cancel] at diff
  rw [← diff, mul_comm (a-b)]
  exact mul_le_mul_of_nonneg_right s hab

/-- The ratio of the two largest coordinate magnitudes approaches one with increasing degree. -/
theorem power_gap {d : ℕ} (hd : Odd d) {a b c : ℚ} (hb : 0 < b)
    (ha : b<a) (hc : a<c) (hp : monomialSum d a b (-c)=0) :
    c^(d+1)<2*((d+2:ℕ):ℚ)*a^(d+1) := by
  have h0 := odd_equation hd hp
  have us := secant_upper (d+1) hb ha
  have hs : (a-b)*(c^(d+2)+b^(d+2)) = (b+c)*(a^(d+2)-b^(d+2)) := by linarith
  have hab : 0 < a-b := by linarith
  have ha' : 0 < a := lt_trans hb ha
  have hc' : 0 < c := lt_trans ha' hc
  have hu : c^(d+2)+b^(d+2) ≤ (b+c)*(((d+2:ℕ):ℚ)*a^(d+1)) := by
    apply le_of_mul_le_mul_left (a := a-b) _ hab
    calc
      _ = _ := hs
      _ ≤ _ := mul_le_mul_of_nonneg_left us (by positivity : 0 ≤ b+c)
      _ = _ := by ring
  have hx : (0:ℚ)<((d+2:ℕ):ℚ)*a^(d+1) := by positivity
  have hsmall := mul_lt_mul_of_pos_right (show b+c<2*c by linarith) hx
  have bp : 0<b^(d+2) := pow_pos hb _
  apply lt_of_mul_lt_mul_left (a:=c)
  · rw [show c*c^(d+1)=c^(d+2) by ring]
    nlinarith
  · positivity

/-- In every odd degree at least five, an ordered nontrivial zero must satisfy 2(c-a) < b. -/
theorem half_gap {d : ℕ} (hd : Odd d) (hd5 : 5 ≤ d) {a b c : ℚ}
    (hb : 0 < b) (ha : b < a) (hp : monomialSum d a b (-c) = 0) :
    2*(c-a)<b := by
  let major (s : ℕ) (a b c : ℚ) := (a-b)*c^s-(b+c)*a^s+(a+c)*b^s
  let auxGap (s : ℕ) (a b c : ℚ) := (c-a)*c^s-(a+c)*b^s

  have initial (B u v : ℚ) (hB : 0 < B) (hu : 0 < u) (hv : 0 ≤ v) :
      0 < major 7 (2*B+u) (2*B) (3*B+u+v) ∧
      0 ≤ auxGap 7 (2*B+u) (2*B) (3*B+u+v) := by
    unfold major auxGap
    constructor <;> ring_nf <;> positivity

  have grow {a b c : ℚ} (hb : 0<b) (ha : b<a) (hc : a<c)
      {s : ℕ} (h : 0 < major s a b c ∧ 0 ≤ auxGap s a b c) :
      0 < major (s+1) a b c ∧ 0 ≤ auxGap (s+1) a b c := by
    have hs : major (s+1) a b c = a*major s a b c + (a-b)*auxGap s a b c := by
      simp only [major, auxGap, pow_succ]
      ring
    have ht : auxGap (s+1) a b c = b * auxGap s a b c + (c-b)*(c-a)*c^s := by
      simp only [auxGap, pow_succ]
      ring
    rw [hs, ht]
    rcases h with ⟨hm, hn⟩
    have ha' : 0 < a := lt_trans hb ha
    have hc' : 0 < c := lt_trans ha' hc
    have hx : 0 ≤ a-b := by linarith
    have hy : 0 ≤ c-b := by linarith
    have hz : 0 ≤ c-a := by linarith
    constructor <;> positivity
  by_contra! h
  have hc : a<c := by linarith
  have init := initial (b/2) (a-b) (c-a-b/2) (by positivity)
    (by linarith) (by linarith)
  rw [show 2*(b/2)+(a-b)=a by ring, show 3*(b/2)+(a-b)+(c-a-b/2)=c by ring,
    show 2*(b/2)=b by ring] at init
  have steps (j : ℕ) : 0 < major (7+j) a b c ∧ 0 ≤ auxGap (7+j) a b c := by
    induction j with
    | zero => simpa using init
    | succ j ih => exact grow hb ha hc ih
  have H := (steps (d-5)).1
  rw [show 7+(d-5)=d+2 by omega] at H
  unfold major at H
  linarith [odd_equation hd hp]

private theorem descend {n a b c : ℤ} (hc : c ≠ 0)
    (hm : (n : ZMod 4)=3) (e : a^2+b^2=n*c^2) : False := by
  have em := congrArg (Int.castRingHom (ZMod 4)) e
  change ((a^2+b^2:ℤ):ZMod 4) = ((n*c^2:ℤ):ZMod 4) at em
  push_cast at em
  rw [hm] at em
  have table : ∀ u v w : ZMod 4, u^2+v^2=3*w^2 → 2*u=0 ∧ 2*v=0 ∧ 2*w=0 := by decide
  obtain ⟨ha,hb,hw⟩ := table _ _ _ em
  have halve (t : ℤ) (ht : 2*(t:ZMod 4)=0) : (2:ℤ) ∣ t := by
    have h4 : (4:ℤ) ∣ 2*t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (by simpa using ht)
    omega
  obtain ⟨i, rfl⟩ := halve a ha
  obtain ⟨j, rfl⟩ := halve b hb
  obtain ⟨k, rfl⟩ := halve c hw
  exact descend (by aesop : k ≠ 0) hm (a:=i) (b:=j) (by linarith only [e])
termination_by c.natAbs
decreasing_by
  have he : c = 2*k := by assumption
  rw [he, Int.natAbs_mul]
  have hk : k ≠ 0 := by aesop
  have hk' : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  norm_num
  omega


set_option maxHeartbeats 4000000 in
theorem normalized_three_divides {a b c : ℤ} (hab : IsCoprime a b)
    (e : OMA.S_arxiv_2012_06160.monomialSum 7 (a:ℚ) (b:ℚ) (-(c:ℚ)) = 0) :
    (3:ℤ) ∣ a*b*c := by
  let coeff {K : Type} [CommRing K] (s p r : K) : K :=
    s^6-6*s^4*p+5*s^3*r+10*s^2*p^2-12*s*p*r-4*p^3+3*r^2
  let eqn {K : Type} [CommRing K] (s p r : K) : K :=
    s * coeff s p r + 3*p^2*r
  let H {K : Type} [CommRing K] (x y z : K) : K :=
    eqn (x+y+z) (x*y+y*z+z*x) (x*y*z)
  let normPair {K : Type} [CommRing K] (y z : K) : K :=
    (y^2+z^2)*(y^4+z^4)
  let six {K : Type} [CommRing K] (x y z : K) : K :=
    let s := x+y+z
    let p := x*y+y*z+z*x
    let r := x*y*z
    s^6-5*s^4*p+4*s^3*r+6*s^2*p^2-6*s*p*r-p^3+r^2
  have split {K : Type} [CommRing K] (x y z : K) :
      H x y z = x * six x y z + (y+z) * normPair y z := by
    unfold H eqn coeff six normPair
    ring
  have rot {K : Type} [CommRing K] (x y z : K) : H x y z = H y z x := by
    unfold H eqn coeff
    ring
  have castH {p : ℕ} (x y z : ℤ) : ((H x y z : ℤ) : ZMod p) = H (x : ZMod p) y z := by
    unfold H eqn coeff
    push_cast
    rfl
  have normPair_ne {p : ℕ} [Fact p.Prime] (hp : p%4=3)
      {a b : ZMod p} (hab : a ≠ 0 ∨ b ≠ 0) : normPair a b ≠ 0 := by
    have helper {v w : ZMod p} (hn : v ≠ 0 ∨ w ≠ 0) : v^2+w^2 ≠ 0 := by
      intro e
      have hw : w ≠ 0 := by
        rintro rfl
        simp at e
        exact hn.elim (fun h => h e) (fun h => h rfl)
      apply (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (x := v) hw ?_ hp)
      linear_combination e
    exact mul_ne_zero (helper hab) (by
      convert helper (v := a^2) (w := b^2) (hab.imp (pow_ne_zero 2) (pow_ne_zero 2)) using 1 <;> ring)
  have trace_of_factor {p : ℕ} [Fact p.Prime] (hp : p%4=3)
      {x y z : ZMod p} (e : H x y z = 0) (prim : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
      (hz : x*y*z = 0) : x+y+z = 0 := by
    have leg {a b c : ZMod p} (e' : H a b c = 0) (ha : a = 0) (hbc : b ≠ 0 ∨ c ≠ 0) :
        b+c=0 := by
      rw [split, ha, zero_mul, zero_add] at e'
      exact (mul_eq_zero.mp e').resolve_right (normPair_ne hp hbc)
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · simpa [h] using leg e h (prim.resolve_left (not_ne_iff.mpr h))
      · have h' := leg ((rot x y z) ▸ e) h (by tauto)
        linear_combination h + h'
    · have h' := leg (by rw [rot]; exact e : H z x y = 0) h (by tauto)
      linear_combination h + h'
  have mod_three_units {x y z : ZMod 3}
      (e : H x y z = 0) (h : x*y*z ≠ 0) :
      x+y+z=0 ∧ x*y+y*z+z*x=0 := by
    revert x y z
    decide
  have vzero {q : ℕ} {a : ℤ} (ha : (a : ZMod q) ≠ 0) :
      padicValInt q a = 0 :=
    padicValInt.eq_zero_of_not_dvd (fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 h))
  have not_all_sym_zero {q : ℕ} [Fact q.Prime] {x y z : ZMod q}
      (prim : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hs : x+y+z=0) (hr : x*y*z=0) :
      x*y+y*z+z*x ≠ 0 := by
    intro hp
    have root (a : ZMod q) (h : a^3 - (x+y+z)*a^2 + (x*y+y*z+z*x)*a - x*y*z = 0) :
        a=0 := by simpa [hs,hp,hr] using h
    exact prim.elim (fun h => h (root x (by ring))) (fun h =>
      h.elim (fun hn => hn (root y (by ring))) (fun hn => hn (root z (by ring))))
  have co_unit {q : ℕ} [Fact q.Prime] (hq : q%4=3) (h3 : q ≠ 3)
      {x y z : ZMod q} (prim : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
      (e : H x y z=0) (hs : x+y+z=0) : coeff (x+y+z) (x*y+y*z+z*x) (x*y*z) ≠ 0 := by
    have three : (3 : ZMod q) ≠ 0 := by
      change (↑(3:ℕ) : ZMod q) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun d => h3 ((Nat.dvd_prime Nat.prime_three).1 d |>.resolve_left (Fact.out : q.Prime).ne_one)
    have four : (4 : ZMod q) ≠ 0 := by
      change (↑(4:ℕ) : ZMod q) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have hh := Nat.le_of_dvd (by decide : 0<4) h
      have hn := (Fact.out : q.Prime).two_le
      omega
    change eqn _ _ _ = 0 at e
    unfold eqn at e
    rw [hs] at e
    simp only [zero_mul, zero_add] at e
    rw [hs]
    unfold coeff
    rcases eq_or_ne (x*y*z) 0 with hr | hr
    · have hp := not_all_sym_zero prim hs hr
      simp [hr, hp, four]
    · have hp : x*y+y*z+z*x=0 := by
        rcases mul_eq_zero.mp e with h | h
        · rcases mul_eq_zero.mp h with h | h
          · contradiction
          · simpa using h
        · contradiction
      simp [hp,hr,three]
  have vparity {q : ℕ} [Fact q.Prime] {s p r c k : ℤ}
      (hs : s ≠ 0) (hr : r ≠ 0) (eq : s*c = -(k*p^2*r))
      (hcu : (c : ZMod q) ≠ 0) (hku : (k : ZMod q) ≠ 0) :
      Even (padicValInt q (s*r)) := by
    have hc : c ≠ 0 := fun h => hcu (by simp [h])
    have hk : k ≠ 0 := fun h => hku (by simp [h])
    have hp : p ≠ 0 := by
      rintro rfl
      simp [hs,hc] at eq
    have hv := congrArg (padicValInt q) eq
    have negv (a : ℤ) : padicValInt q (-a) = padicValInt q a := by simp [padicValInt]
    rw [negv, padicValInt.mul hs hc, padicValInt.mul (mul_ne_zero hk (pow_ne_zero 2 hp)) hr,
      padicValInt.mul hk (pow_ne_zero 2 hp), pow_two, padicValInt.mul hp hp, vzero hcu,
      vzero hku] at hv
    rw [padicValInt.mul hs hr]
    exact ⟨padicValInt q p + padicValInt q r, by omega⟩
  let Primitive (x y z : ℤ) : Prop := ∀ q : ℕ, q.Prime →
    (x : ZMod q) ≠ 0 ∨ (y : ZMod q) ≠ 0 ∨ (z : ZMod q) ≠ 0
  have parity_away_three {x y z : ℤ} (e : H x y z=0) (pr : Primitive x y z)
      (hn : x+y+z ≠ 0) (hr : x*y*z ≠ 0)
      {q : ℕ} [Fact q.Prime] (hq : q%4=3) (h3 : q ≠ 3) :
      Even (padicValInt q ((x+y+z)*(x*y*z))) := by
    have em : H (x : ZMod q) y z = 0 := by rw [←castH,e]; simp
    have three : (3 : ZMod q) ≠ 0 := by
      change (↑(3:ℕ) : ZMod q) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact h3 ((Nat.dvd_prime Nat.prime_three).1 h |>.resolve_left (Fact.out : q.Prime).ne_one)
    by_cases hs : (x : ZMod q)+y+z = 0
    · apply vparity hn hr (p := x*y+y*z+z*x) (c := coeff (x+y+z) (x*y+y*z+z*x) (x*y*z)) (k:=3)
      · unfold H eqn at e
        linarith
      · have hm := co_unit hq h3 (pr q Fact.out) em hs
        unfold coeff at *
        push_cast
        exact hm
      · simpa using three
    · have hru : (x : ZMod q)*y*z ≠ 0 := fun h =>
        hs (trace_of_factor hq em (pr q Fact.out) h)
      have hu : (((x+y+z)*(x*y*z):ℤ):ZMod q) ≠ 0 := by push_cast; exact mul_ne_zero hs hru
      rw [vzero hu]
      exact Even.zero
  have at_three {x y z : ℤ} (e : H x y z=0) (hs : x+y+z ≠ 0)
      (hr : x*y*z ≠ 0) (h3 : ¬ (3:ℤ) ∣ x*y*z) :
      Even (padicValInt 3 ((x+y+z)*(x*y*z))) := by
    let r := x*y*z
    have hru : ((r:ℤ):ZMod 3) ≠ 0 := fun h => h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h)
    have em : H (x : ZMod 3) y z = 0 := by rw [←castH,e]; simp
    obtain ⟨h1,h2⟩ := mod_three_units em (by simpa [r] using hru)
    have h1' : (3:ℤ) ∣ x+y+z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simpa using h1)
    have h2' : (3:ℤ) ∣ x*y+y*z+z*x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simpa using h2)
    obtain ⟨u,hu⟩ := h1'
    obtain ⟨v,hv⟩ := h2'
    let c := 243*u^6-486*u^4*v+45*u^3*r+270*u^2*v^2-36*u*v*r-36*v^3+r^2
    have hC : coeff (x+y+z) (x*y+y*z+z*x) r = 3*c := by
      rw [hu,hv]
      unfold coeff c
      ring
    have e' : (x+y+z)*coeff (x+y+z) (x*y+y*z+z*x) r + 3*(x*y+y*z+z*x)^2*r=0 := e
    rw [hC] at e'
    apply vparity hs hr (p := x*y+y*z+z*x) (c:=c) (k:=1)
    · change (x+y+z)*c = -(1*(x*y+y*z+z*x)^2*r)
      have h : 3*((x+y+z)*c+(x*y+y*z+z*x)^2*r)=0 := by linear_combination e'
      have hh := (mul_eq_zero.mp h).resolve_left (by decide)
      linarith only [hh]
    · change ((243*u^6-486*u^4*v+45*u^3*r+270*u^2*v^2-36*u*v*r-36*v^3+r^2:ℤ):ZMod 3) ≠ 0
      push_cast
      simpa [show (243:ZMod 3)=0 by decide, show (486:ZMod 3)=0 by decide,
        show (45:ZMod 3)=0 by decide, show (270:ZMod 3)=0 by decide,
        show (36:ZMod 3)=0 by decide] using pow_ne_zero 2 hru
    · decide
  have two_squares_of_three_units {x y z : ℤ} (e : H x y z=0) (pr : Primitive x y z)
      (hs : x+y+z ≠ 0) (hr : x*y*z ≠ 0)
      (h3 : ¬ (3:ℤ) ∣ x*y*z) :
      ∃ a b : ℕ, ((x+y+z)*(x*y*z)).natAbs = a^2 + b^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq h4
    haveI : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    change Even (padicValInt q ((x+y+z)*(x*y*z)))
    rcases eq_or_ne q 3 with rfl | h
    · exact at_three e hs hr h3
    · exact parity_away_three e pr hs hr h4 h
  have no_square_core {x y z : ℤ} (e : H x y z=0) (hx : Even x)
      (hy : Odd y) (hz : Odd z) (hu : y+z ≠ 0) {a b : ℤ}
      (hab : -((x+y+z)*(x*y*z))=a^2+b^2) : False := by
    obtain ⟨u,hu'⟩ := hx
    obtain ⟨v,hv⟩ := hy
    obtain ⟨w,hw⟩ := hz
    have normtab : ∀ v w : ZMod 16, normPair (2*v+1) (2*w+1) = 4 := by decide
    have ntab : (16:ℤ) ∣ normPair y z - 4 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 16).1
      rw [hv,hw]
      unfold normPair
      push_cast
      exact sub_eq_zero.mpr (normtab v w)
    obtain ⟨t,ht⟩ := ntab
    have ht' : normPair y z = 4*(1+4*t) := by omega
    let A := six x y z
    let B := normPair y z
    have e' : x*A = -((y+z)*B) := by rw [split] at e; exact eq_neg_of_add_eq_zero_left e
    have eqM : -((x+y+z)*(x*y*z))*A^2 = (2*(y+z))^2*(y*z*(1+4*t)*(A-B)) := by
      calc
        _ = -(y*z)*(x*A)*(x*A+(y+z)*A) := by ring
        _ = _ := by rw [e']; change _ = (2*(y+z))^2*(y*z*(1+4*t)*(A-normPair y z)); dsimp only [B]; rw [ht']; ring
    have coretab : ∀ u v w : ZMod 4, H (2*u) (2*v+1) (2*w+1)=0 →
      (2*v+1)*(2*w+1)*six (2*u) (2*v+1) (2*w+1)=3 := by decide
    have hyz : (((y*z*A:ℤ):ZMod 4)) = 3 := by
      have e4 : H (x:ZMod 4) y z=0 := by rw [←castH,e]; simp
      have hxu : x=2*u := by omega
      rw [hxu,hv,hw] at e4
      push_cast at e4
      have core := coretab u v w e4
      dsimp only [A]
      rw [hxu,hv,hw]
      unfold six at *
      push_cast
      exact core
    have hn : ((y*z*(1+4*t)*(A-B):ℤ):ZMod 4)=3 := by
      have db : (B:ZMod 4)=0 := by dsimp only [B]; rw [ht']; push_cast; simp [show (4:ZMod 4)=0 by decide]
      push_cast at *
      simpa [db, show (4:ZMod 4)=0 by decide] using hyz
    apply descend (n:=y*z*(1+4*t)*(A-B)) (c:=2*(y+z)) (a:=a*A) (b:=b*A) (mul_ne_zero (by decide) hu) hn
    rw [hab] at eqM
    linear_combination eqM
  have no_two_squares {x y z : ℤ} (e : H x y z=0) (hx : Even x)
      (hy : Odd y) (hz : Odd z) (hu : y+z ≠ 0) (sign : (x+y+z)*(x*y*z)<0) :
      ¬ ∃ a b : ℕ, ((x+y+z)*(x*y*z)).natAbs = a^2+b^2 := by
    rintro ⟨a,b,h⟩
    have hh := congrArg (fun n : ℕ => (n:ℤ)) h
    push_cast at hh
    rw [abs_of_neg sign] at hh
    exact no_square_core e hx hy hz hu hh
  have negH (a b c : ℤ) : H (-a) (-b) (-c) = -(H a b c) := by
    unfold H eqn coeff
    ring
  have two_pos {a b c : ℤ} (ha : 0<a) (hb : 0<b) (hc : c ≠ 0)
      (e : H a b c=0) : (a+b+c)*(a*b*c)<0 := by
    rcases lt_or_gt_of_ne hc with hc | hc
    · have hr : a*b*c<0 := mul_neg_of_pos_of_neg (mul_pos ha hb) hc
      suffices 0<a+b+c from mul_neg_of_pos_of_neg this hr
      by_contra! hs
      have hp : a*b+b*c+c*a<0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤a+b by omega) hs, sq_pos_of_pos ha,
          mul_pos ha hb, sq_pos_of_pos hb]
      let s := -(a+b+c)
      let p := -(a*b+b*c+c*a)
      let r := -(a*b*c)
      have hsp : 0 ≤ s := by dsimp only [s]; omega
      have hpp : 0<p := by dsimp only [p]; omega
      have hrp : 0<r := by dsimp only [r]; omega
      have val : -H a b c = s^7+6*s^5*p+5*s^4*r+10*s^3*p^2+
          12*s^2*p*r+4*s*p^3+3*s*r^2+3*p^2*r := by unfold s p r H eqn coeff; ring
      have : 0 < -H a b c := by rw [val]; positivity
      omega
    · have : 0 < H a b c := by unfold H eqn coeff; ring_nf; positivity
      omega
  have sign_of_point {x y z : ℤ} (e : H x y z=0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
      (x+y+z)*(x*y*z)<0 := by
    wlog h : (0<x ∧ 0<y) ∨ (0<y ∧ 0<z) ∨ (0<z ∧ 0<x) generalizing x y z
    · have hn : (0< -x ∧ 0< -y) ∨ (0< -y ∧ 0< -z) ∨ (0< -z ∧ 0< -x) := by omega
      have neg := this (by simpa [negH] using e : H (-x) (-y) (-z)=0) (neg_ne_zero.mpr hx)
        (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hz) hn
      linear_combination neg
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · exact two_pos a b hz e
    · have h := two_pos a b hx ((rot x y z) ▸ e)
      linear_combination h
    · have h := two_pos a b hy (by rw [rot]; exact e : H z x y=0)
      linear_combination h
  have even_cases {x y z : ℤ} (e : H x y z=0) (pr : Primitive x y z) :
      (Even x ∧ Odd y ∧ Odd z) ∨ (Even y ∧ Odd z ∧ Odd x) ∨ (Even z ∧ Odd x ∧ Odd y) := by
    have tab : ∀ x y z : ZMod 8, H x y z=0 → (4*x≠0 ∨ 4*y≠0 ∨ 4*z≠0) →
      (4*x=0 ∧ 4*y≠0 ∧ 4*z≠0) ∨ (4*y=0 ∧ 4*z≠0 ∧ 4*x≠0) ∨ (4*z=0 ∧ 4*x≠0 ∧ 4*y≠0) := by decide
    have parity (t : ℤ) : 4*(t:ZMod 8)=0 ↔ Even t := by
      have h := ZMod.intCast_zmod_eq_zero_iff_dvd (4*t) 8
      push_cast at h
      rw [h, even_iff_two_dvd]
      omega
    have units := pr 2 Nat.prime_two
    simp only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at units
    change (¬(2:ℤ) ∣ x) ∨ (¬(2:ℤ) ∣ y) ∨ (¬(2:ℤ) ∣ z) at units
    simp only [← even_iff_two_dvd] at units
    have e8 : H (x:ZMod 8) y z=0 := by rw [←castH,e]; simp
    have full := tab x y z e8 (by simpa only [ne_eq,parity] using units)
    simpa only [ne_eq,parity,Int.not_even_iff_odd] using full
  have degree_seven_three_divides {x y z : ℤ} (e : H x y z=0) (pr : Primitive x y z) :
      (3:ℤ) ∣ x*y*z := by
    by_contra h3
    have hr : x*y*z≠0 := fun h => h3 (by simp [h])
    have ⟨hxy,hz⟩ := mul_ne_zero_iff.mp hr
    have ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
    have sign := sign_of_point e hx hy hz
    have hs : x+y+z ≠ 0 := by rintro h; simp [h] at sign
    have sqs := two_squares_of_three_units e pr hs hr h3
    have hru : ((x*y*z:ℤ):ZMod 3) ≠ 0 := fun h => h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 h)
    have e3 : H (x:ZMod 3) y z=0 := by rw [←castH,e]; simp
    have sum3 := (mod_three_units e3 (by simpa using hru)).1
    have h3n : ¬(3:ℤ) ∣ x ∧ ¬(3:ℤ) ∣ y ∧ ¬(3:ℤ) ∣ z := by
      exact ⟨fun h => h3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h y) z),
        fun h => h3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h x) z),
        fun h => h3 (dvd_mul_of_dvd_right h _)⟩
    have hs3 : (3:ℤ) ∣ x+y+z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by simpa using sum3)
    obtain hone | htwo | hthree := even_cases e pr
    · exact no_two_squares e hone.1 hone.2.1 hone.2.2 (by omega) sign sqs
    · apply no_two_squares ((rot x y z) ▸ e) htwo.1 htwo.2.1 htwo.2.2 (by omega)
      · linear_combination sign
      · simpa only [add_comm, add_left_comm, add_assoc,mul_comm,mul_left_comm,mul_assoc] using sqs
    · apply no_two_squares (by rw [rot]; exact e : H z x y=0) hthree.1 hthree.2.1 hthree.2.2 (by omega)
      · linear_combination sign
      · simpa only [add_comm, add_left_comm, add_assoc,mul_comm,mul_left_comm,mul_assoc] using sqs
  have canonical_seven (x y z : ℤ) : monomialSum 7 x y z = (H x y z : ℤ) := by
    norm_num [monomialSum, Finset.sum_range_succ]
    unfold H eqn coeff
    push_cast
    ring
  have canonical_three_divides {x y z : ℤ} (pr : Primitive x y z)
      (e : OMA.S_arxiv_2012_06160.monomialSum 7 x y z = 0) :
      (3:ℤ) ∣ x*y*z := by
    rw [canonical_seven] at e
    exact degree_seven_three_divides (by exact_mod_cast e) pr
  have pr : Primitive a b (-c) := by
    intro q hq
    haveI : Fact q.Prime := ⟨hq⟩
    by_contra! h
    obtain ⟨u,v,huv⟩ := hab
    have h' := congrArg (Int.castRingHom (ZMod q)) huv
    simp [h.1,h.2.1] at h'
  have res := canonical_three_divides (z := -c) pr (by simpa using e)
  simpa using res

theorem normalized_nine_trace {a b c : ℤ} (hab : IsCoprime a b)
    (e : monomialSum 7 (a:ℚ) (b:ℚ) (-(c:ℚ)) = 0) : (9:ℤ) ∣ a+b-c := by
  let F {K : Type} [CommRing K] (x y z : K) :=
    let s:=x+y+z
    let p:=x*y+y*z+z*x
    let r:=x*y*z
    s*(s^6-6*s^4*p+5*s^3*r+10*s^2*p^2-12*s*p*r-4*p^3+3*r^2)+3*p^2*r
  have link : monomialSum 7 (a:ℚ) (b:ℚ) (-c:ℚ) = (F a b (-c):ℤ) := by
    norm_num [monomialSum, Finset.sum_range_succ]
    unfold F
    push_cast
    ring
  have ei : F a b (-c)=0 := by rw [link] at e; exact_mod_cast e
  have em : F (a:ZMod 9) b (-c)=0 := by
    have eh := congrArg (Int.castRingHom (ZMod 9)) ei
    unfold F at *
    simpa using eh
  have hdiv := normalized_three_divides hab e
  obtain ⟨t,ht⟩ := hdiv
  have rm : 3*(a:ZMod 9)*b*(-c)=0 := by
    have hh := congrArg (Int.castRingHom (ZMod 9)) ht
    change ((a*b*c:ℤ):ZMod 9) = ((3*t:ℤ):ZMod 9) at hh
    push_cast at hh
    have h9 : (9:ZMod 9)=0 := by decide
    linear_combination -3*hh - (t:ZMod 9)*h9
  have pr : 3*(a:ZMod 9)≠0 ∨ 3*(b:ZMod 9)≠0 := by
    obtain ⟨u,v,huv⟩ := hab
    have hb := congrArg (Int.castRingHom (ZMod 9)) huv
    change ((u*a+v*b:ℤ):ZMod 9) = (1:ℤ) at hb
    push_cast at hb
    by_contra! h
    have abs : (3:ZMod 9)=0 := by linear_combination -3*hb+(u:ZMod 9)*h.1+(v:ZMod 9)*h.2
    exact (by decide : (3:ZMod 9)≠0) abs
  have tab : ∀ x y z : ZMod 9, F x y z=0 → 3*x*y*z=0 → (3*x≠0 ∨ 3*y≠0) → x+y+z=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).1
  simpa [sub_eq_add_neg] using tab a b (-c) em rm pr

/-- Pass to ordered primitive integer coordinates and discard the two known degrees. -/
def H1 : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∀ x y z : ℚ,
    (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → monomialSum d x y z = 0 →
    ((z=0 ∧ x+y=0) ∨ (y=0 ∧ x+z=0) ∨ (x=0 ∧ y+z=0)) ∨
    ∃ a b c : ℤ, 7 ≤ d ∧ IsCoprime a b ∧ 0<b ∧ b<a ∧ a<c ∧
      monomialSum d (a:ℚ) (b:ℚ) (-(c:ℚ))=0

/-- Exclude the primitive points remaining after the degree-dependent gap estimates. -/
def H2 : Prop := ∀ (d : ℕ) (a b c : ℤ), 7 ≤ d → Odd d → IsCoprime a b →
    0<b → b<a → a<c → (d=7 → (3:ℤ) ∣ a*b*c ∧ (9:ℤ) ∣ a+b-c) →
    2*((c:ℚ)-a)<b →
    (c:ℚ)^(d+1)<2*((d+2:ℕ):ℚ)*(a:ℚ)^(d+1) →
    (2*(b:ℚ)≤a → ((d+2:ℕ):ℚ)*((c:ℚ)-a)<2*(2*(b:ℚ)+((c:ℚ)-a))) →
    monomialSum d (a:ℚ) (b:ℚ) (-(c:ℚ))≠0

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2012_06160.main := by
  intro normalize finish d hd odd x y z nn zero
  rcases normalize d hd odd x y z nn zero with done | ⟨a,b,c,hd7,prim,hb,ha,hc,h⟩
  · exact done
  · have B : (0:ℚ)<b := by exact_mod_cast hb
    have A : (b:ℚ)<a := by exact_mod_cast ha
    have C : (a:ℚ)<c := by exact_mod_cast hc
    apply False.elim
    apply finish d a b c hd7 odd prim hb ha hc _ (half_gap odd (by omega) B A h) (power_gap odd B A C h) _ h
    · intro eq
      subst d
      exact ⟨normalized_three_divides prim h, normalized_nine_trace prim h⟩
    · intro hab
      have H : monomialSum d (a:ℚ) (b:ℚ) (-((a:ℚ)+((c:ℚ)-a)))=0 := by simpa using h
      exact large_a odd B (sub_pos.mpr C) hab H

end OMA.R_arxiv_2012_06160_R1
