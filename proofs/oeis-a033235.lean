import OMAStatements.S_oeis_a033235

-- Problem: A033235: Primes of the form x^2 + 55*y^2.
-- Upstream: formal-conjectures statements/oeis-a033235.lean:0 (declaration OMA.S_oeis_a033235.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace A033235

-- The norm in the basis given by 1 and the golden ratio.
def norm5 (a b : ℤ) : ℤ := a^2+a*b-b^2

lemma norm5_mul_phi (a b : ℤ) : norm5 b (a+b) = -norm5 a b := by
  unfold norm5
  ring

lemma norm5_mul_unit (a b : ℤ) : norm5 (a+b) (a+2*b) = norm5 a b := by
  unfold norm5
  ring

lemma norm5_conj (a b : ℤ) : norm5 (a+b) (-b) = norm5 a b := by
  unfold norm5
  ring

lemma norm5_neg (a b : ℤ) : norm5 (-a) (-b) = norm5 a b := by
  unfold norm5
  ring

lemma norm5_ne_zero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : norm5 a b ≠ 0 := by
  intro h0
  have hsq : (2*a+b)^2=5*b^2 := by unfold norm5 at h0; nlinarith
  by_cases hb : b=0
  · rw [hb] at h0
    have ha : a=0 := by simp [norm5] at h0; exact h0
    exact h.elim (fun hh => hh ha) (fun hh => hh hb)
  have hm : (5 : ℚ) = ((2*a+b : ℤ) / (b : ℚ))^2 := by
    have hsq' : ((2*a+b : ℤ) : ℚ)^2=5*(b : ℚ)^2 := by exact_mod_cast hsq
    field_simp
    linarith
  have hi : Irrational (Real.sqrt 5) := by
    exact (by norm_num : Nat.Prime 5).irrational_sqrt
  have heq : (5 : ℝ) = (((2*a+b : ℤ) / (b : ℚ) : ℚ) : ℝ)^2 := by exact_mod_cast hm
  have hz := hi.ne_rat (((2*a+b : ℤ) / (b : ℚ) : ℚ))
  have hz' := hi.ne_rat (-((2*a+b : ℤ) / (b : ℚ) : ℚ))
  have habs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hprod : (Real.sqrt 5 - (((2*a+b : ℤ) / (b : ℚ) : ℚ) : ℝ)) *
      (Real.sqrt 5 + (((2*a+b : ℤ) / (b : ℚ) : ℚ) : ℝ)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with hh | hh
  · exact hz (sub_eq_zero.mp hh)
  · apply hz'
    rw [Rat.cast_neg]
    exact eq_neg_of_add_eq_zero_left hh

lemma norm5_lt {a b : ℤ} {m : ℕ} (ha : |a| ≤ (m:ℤ)) (hb : |b| ≤ (m:ℤ)) :
    |norm5 a b| ≤ 2*(m:ℤ)^2 := by
  have ha' : a^2 ≤ (m:ℤ)^2 := by rw [pow_two, ← abs_mul_abs_self a, ← pow_two]; exact pow_le_pow_left₀ (abs_nonneg a) ha _
  have hb' : b^2 ≤ (m:ℤ)^2 := by rw [pow_two, ← abs_mul_abs_self b, ← pow_two]; exact pow_le_pow_left₀ (abs_nonneg b) hb _
  have hab := mul_le_mul ha hb (abs_nonneg b) (by positivity : (0:ℤ) ≤ m)
  rw [← abs_mul] at hab
  rcases abs_le.mp hab with ⟨hl,hu⟩
  apply abs_le.mpr
  unfold norm5
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

-- A collision in a square grid modulo p gives a nonzero norm of magnitude less than 2p.
lemma exists_norm5 {p : ℕ} [Fact p.Prime] (t : ZMod p) (ht : t^2=t+1) :
    ∃ a b : ℤ, norm5 a b = p := by
  let m := p.sqrt
  let f : Fin (m+1) × Fin (m+1) → ZMod p := fun i => i.1.val + i.2.val*t
  have hs := Nat.sqrt_le' p
  have hM := Nat.lt_succ_sqrt p
  have hp := (Fact.out : p.Prime)
  have hl : m^2 < p := by
    apply lt_of_le_of_ne hs
    intro he
    change m^2=p at he
    have hd : m ∣ p := ⟨m, by simpa [pow_two] using he.symm⟩
    rcases hp.eq_one_or_self_of_dvd _ hd with ho | ho
    · have := hp.two_le
      simp [ho] at he
      omega
    · rw [ho] at he
      have := hp.two_le
      nlinarith
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m+1) × Fin (m+1)) := by
    simpa [pow_two, Fintype.card_prod, ZMod.card] using hM
  have hni : ¬ Function.Injective f := fun h => (not_lt_of_ge (Fintype.card_le_of_injective f h)) hcard
  unfold Function.Injective at hni
  push Not at hni
  obtain ⟨⟨i,j⟩, ⟨k,l⟩, hf, hne⟩ := hni
  let a := (i.val : ℤ)-k.val
  let b := (j.val : ℤ)-l.val
  have hA : |a| ≤ (m:ℤ) := by
    have hi := i.isLt
    have hk := k.isLt
    exact abs_le.mpr ⟨by dsimp [a]; omega, by dsimp [a]; omega⟩
  have hB : |b| ≤ (m:ℤ) := by
    have hj := j.isLt
    have hl' := l.isLt
    exact abs_le.mpr ⟨by dsimp [b]; omega, by dsimp [b]; omega⟩
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hz
    obtain ⟨ha,hb⟩ := hz
    apply hne
    exact Prod.ext (Fin.ext (by change i.val=k.val; dsimp [a] at ha; omega)) (Fin.ext (by change j.val=l.val; dsimp [b] at hb; omega))
  have hz : (a : ZMod p)+(b : ZMod p)*t = 0 := by
    dsimp [f] at hf
    dsimp [a,b]
    push_cast
    linear_combination hf
  have hn : (norm5 a b : ZMod p) = 0 := by
    unfold norm5
    push_cast
    linear_combination ((a : ZMod p)+(b : ZMod p)*(1-t))*hz + (b : ZMod p)^2*(ht)
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hlim := norm5_lt hA hB
  have hlim' : |norm5 a b| < 2*(p:ℤ) := by
    have hl' : (m:ℤ)^2 < (p:ℤ) := by exact_mod_cast hl
    linarith
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hq' : |q| < 2 := by
    rw [hq, abs_mul, abs_of_pos hp'] at hlim'
    exact (mul_lt_mul_iff_right₀ hp').mp (by simpa [mul_comm] using hlim')
  rcases abs_lt.mp hq' with ⟨hL,hU⟩
  have hnz := norm5_ne_zero hab
  have hcases : q=1 ∨ q= -1 := by
    by_cases h : q=0
    · exact False.elim (hnz (by simp [hq,h]))
    · omega
  rcases hcases with h|h
  · exact ⟨a,b,by simp [hq,h]⟩
  · exact ⟨b,a+b,by simp [norm5_mul_phi,hq,h]⟩

lemma norm5_pos_a_add {a b m : ℤ} (h : norm5 a b=m) (hm : 0 < m) (ha : 0 < a) :
    0 < a+b := by
  by_contra! hneg
  have hm' : a*(a+b)≤0 := mul_nonpos_of_nonneg_of_nonpos ha.le hneg
  unfold norm5 at h
  nlinarith [sq_nonneg b]

lemma norm5_odd_pos {m : ℤ} (hm : 0 < m) (ho : Odd m)
    (hn : ∃ a b : ℤ, norm5 a b=m) :
    ∃ a b : ℤ, norm5 a b=m ∧ 0 < a ∧ 0 < b ∧ Odd b := by
  obtain ⟨a,b,h⟩ := hn
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha] at h
    simp [norm5] at h
    nlinarith [sq_nonneg b]
  have hex : ∃ a b, norm5 a b=m ∧ 0 < a := by
    by_cases ha : 0 < a
    · exact ⟨a,b,h,ha⟩
    · exact ⟨-a,-b,(norm5_neg _ _).trans h,by omega⟩
  obtain ⟨a,b,h,ha⟩ := hex
  have hex : ∃ a b, norm5 a b=m ∧ 0 < a ∧ Odd b := by
    by_cases hb : Odd b
    · exact ⟨a,b,h,ha,hb⟩
    · have he : Even b := Int.not_odd_iff_even.mp hb
      have hoa : Odd a := by
        by_contra hh
        obtain ⟨w,hw⟩ := Int.not_odd_iff_even.mp hh
        obtain ⟨z,hz⟩ := he
        obtain ⟨k,hk⟩ := ho
        subst a
        subst b
        unfold norm5 at h
        ring_nf at h
        omega
      exact ⟨a+b,a+2*b,(norm5_mul_unit _ _).trans h,norm5_pos_a_add h hm ha,
        hoa.add_even (even_two.mul_right b)⟩
  obtain ⟨a,b,h,ha,hb⟩ := hex
  by_cases hb' : 0 < b
  · exact ⟨a,b,h,ha,hb',hb⟩
  · exact ⟨a+b,-b,(norm5_conj _ _).trans h,norm5_pos_a_add h hm ha,by obtain ⟨k,hk⟩ := hb; omega,hb.neg⟩

end A033235

namespace A033235

theorem jacobi_ne_zero_of_gcd {a : ℤ} {n : ℕ} [NeZero n] (h : a.gcd (n:ℤ)=1) :
    jacobiSym a n ≠ 0 := fun hz => (jacobiSym.eq_zero_iff_not_coprime.mp hz) h

theorem jacobi_square_of_gcd {a : ℤ} {n : ℕ} [NeZero n] (h : a.gcd (n:ℤ)=1) :
    jacobiSym (a^2) n = 1 := by
  have hz := jacobi_ne_zero_of_gcd h
  rw [jacobiSym.pow_left]
  rcases jacobiSym.trichotomy a n with hz'|h'|h' <;> simp_all

theorem jacobi_neg_one_pow {n : ℕ} (hn : Odd n) :
    jacobiSym (-1) n = (-1 : ℤ)^(n/2) := by
  rw [jacobiSym.at_neg_one hn, ZMod.χ₄_eq_neg_one_pow (by obtain ⟨k,hk⟩ := hn; omega)]

theorem jacobi_neg_eleven {n : ℕ} (hn : Odd n) :
    jacobiSym (-11) n = jacobiSym (n:ℤ) 11 := by
  rw [show (-11 : ℤ) = (-1)*((11:ℕ):ℤ) by norm_num, jacobiSym.mul_left,
    jacobi_neg_one_pow hn, jacobiSym.quadratic_reciprocity (by decide : Odd (11:ℕ)) hn,
    ← mul_assoc, ← pow_add]
  have h : Even (n/2 + (11:ℕ)/2*(n/2)) := ⟨3*(n/2), by omega⟩
  rw [h.neg_one_pow, one_mul]

theorem jacobi_five {n : ℕ} (hn : Odd n) : jacobiSym 5 n = jacobiSym (n:ℤ) 5 := by
  rw [show (5:ℤ)=((5:ℕ):ℤ) by rfl, jacobiSym.quadratic_reciprocity (by decide : Odd (5:ℕ)) hn]
  have h : Even ((5:ℕ)/2*(n/2)) := ⟨n/2, by omega⟩
  rw [h.neg_one_pow, one_mul]

theorem int_prime_no_both_norm5 {m q : ℕ} (hm : Squarefree m) (hq : q.Prime)
    {a b : ℤ} (hn : norm5 a b=(m:ℤ)) (ha : (q:ℤ)∣a) (hb : (q:ℤ)∣b) : False := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  apply (Nat.squarefree_iff_prime_squarefree.mp hm) q hq
  have hd : ((q*q : ℕ):ℤ) ∣ (m:ℤ) := ⟨norm5 u v, by
    rw [← hn,hu,hv]
    unfold norm5
    push_cast
    ring⟩
  exact Int.natCast_dvd_natCast.mp hd

theorem norm5_gcds {m : ℕ} (hm : Squarefree m) {a b : ℤ} (hn : norm5 a b=(m:ℤ)) :
    a.gcd b = 1 ∧ a.gcd (4*a-b) = 1 := by
  constructor
  · rw [Int.gcd_eq_natAbs]
    apply Nat.coprime_of_dvd
    intro q hq hd hd'
    exact int_prime_no_both_norm5 hm hq hn
      (Int.natAbs_dvd_natAbs.mp (by simpa using hd))
      (Int.natAbs_dvd_natAbs.mp (by simpa using hd'))
  · rw [Int.gcd_eq_natAbs]
    apply Nat.coprime_of_dvd
    intro q hq hd hd'
    have hA : (q:ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using hd)
    have hC : (q:ℤ) ∣ 4*a-b := Int.natAbs_dvd_natAbs.mp (by simpa using hd')
    have hB : (q:ℤ) ∣ b := by
      obtain ⟨u,hu⟩ := hA
      obtain ⟨v,hv⟩ := hC
      exact ⟨4*u-v,by linear_combination 4*hu-hv⟩
    exact int_prime_no_both_norm5 hm hq hn hA hB

theorem nat_prime_squarefree (p : ℕ) (hp : p.Prime) : Squarefree p := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq h
  have hqp : q ∣ p := (dvd_mul_right q q).trans h
  rcases hp.eq_one_or_self_of_dvd q hqp with he|he
  · exact hq.ne_one he
  · subst q
    have := Nat.le_of_dvd hp.pos h
    have := hp.two_le
    nlinarith

-- Quadratic reciprocity transfers the radical test from p to 11.
theorem norm5_character {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) {a b : ℤ}
    (h : norm5 a b=(p:ℤ)) (ha : 0 < a) (hb : 0 < b) (hbo : Odd b) :
    ∃ t : ZMod p, t^2=5 ∧
    (IsSquare (3+2*t) ↔ jacobiSym (a+8*b) 11 = 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpo := hp.odd_of_ne_two hp2
  let c := 4*a-b
  have hc : 0 < c := by
    by_contra! hn
    have hh : 0≤(b-4*a)*(a+b) := mul_nonneg (by dsimp [c] at hn; omega) (by omega)
    have hp' : (0:ℤ)<p := by exact_mod_cast hp.pos
    unfold norm5 at h
    nlinarith [sq_nonneg a]
  have hN : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hob : Odd b.toNat := by
    obtain ⟨k,hk⟩ := hbo
    exact ⟨(b.toNat/2), by omega⟩
  have hoc : Odd c.toNat := by
    obtain ⟨k,hk⟩ := hbo
    exact ⟨(c.toNat/2), by dsimp [c]; omega⟩
  have hBb : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
  have hCc : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc.le
  letI : NeZero b.toNat := ⟨by omega⟩
  letI : NeZero c.toNat := ⟨by omega⟩
  obtain ⟨hgb,hgc⟩ := norm5_gcds (nat_prime_squarefree p hp) h
  have hbq := jacobi_square_of_gcd (n := b.toNat) (hBb.symm ▸ hgb)
  have hcq := jacobi_square_of_gcd (n := c.toNat) (a := a) (by rwa [hCc])
  have hbJ : jacobiSym (p:ℤ) b.toNat = 1 := by
    rw [← hbq]
    apply jacobiSym.mod_left'
    change (p:ℤ) ≡ a^2 [ZMOD (b.toNat : ℤ)]
    rw [hBb, Int.modEq_iff_dvd]
    refine ⟨b-a,?_⟩
    unfold norm5 at h
    linear_combination h
  have hcJ : jacobiSym (p:ℤ) c.toNat = jacobiSym (c.toNat:ℤ) 11 := by
    calc jacobiSym (p:ℤ) c.toNat = jacobiSym (-11 * a^2) c.toNat := by
          apply jacobiSym.mod_left'
          change (p:ℤ) ≡ -11*a^2 [ZMOD (c.toNat : ℤ)]
          rw [hCc,Int.modEq_iff_dvd]
          refine ⟨-(3*a+b),?_⟩
          dsimp [c]
          unfold norm5 at h
          linear_combination h
      _ = _ := by rw [jacobiSym.mul_left, hcq, mul_one, jacobi_neg_eleven hoc]
  have hmark : jacobiSym (-b*c) p = jacobiSym (a+8*b) 11 := by
    rw [show -b*c = -1*((b.toNat:ℤ)*(c.toNat:ℤ)) by rw [hBb,hCc]; ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobi_neg_one_pow hpo,
      jacobiSym.quadratic_reciprocity hob hpo, jacobiSym.quadratic_reciprocity hoc hpo,
      hbJ, hcJ, mul_one]
    simp only [← mul_assoc, ← pow_add]
    have he : Even (p/2 + (b.toNat/2*(p/2) + c.toNat/2*(p/2))) := by
      have hd : 1 + b.toNat/2 + c.toNat/2 = (2*a).toNat := by
        obtain ⟨k,hk⟩ := hbo
        dsimp [c] at *
        omega
      have hda : (2*a).toNat = 2*a.toNat := by omega
      refine ⟨a.toNat*(p/2),?_⟩
      calc p/2 + (b.toNat/2*(p/2)+c.toNat/2*(p/2)) =
          (1+b.toNat/2+c.toNat/2)*(p/2) := by ring
        _ = a.toNat*(p/2)+a.toNat*(p/2) := by rw [hd,hda]; ring
    rw [he.neg_one_pow,one_mul]
    have heq : jacobiSym (c.toNat:ℤ) 11 = jacobiSym (4*(a+8*b)) 11 := by
      apply jacobiSym.mod_left'
      rw [hCc]
      dsimp [c]
      omega
    rw [heq,jacobiSym.mul_left,show jacobiSym 4 11 = 1 by norm_num,one_mul]
  have hpB : (b:ZMod p) ≠ 0 := by
    intro hB
    have H : (a:ZMod p)^2+(a:ZMod p)*(b:ZMod p)-(b:ZMod p)^2 = 0 := by
      have H := congrArg (fun z : ℤ => (z:ZMod p)) h
      simpa [norm5] using H
    have hA : (a:ZMod p) = 0 := by simpa [hB] using H
    exact int_prime_no_both_norm5 (nat_prime_squarefree p hp) hp h
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hA)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hB)
  let t : ZMod p := -(2*(a:ZMod p)/(b:ZMod p))-1
  have hNt : (a:ZMod p)^2+(a:ZMod p)*(b:ZMod p)-(b:ZMod p)^2 = 0 := by
    have H := congrArg (fun z : ℤ => (z:ZMod p)) h
    simpa [norm5] using H
  have ht : t^2=5 := by
    dsimp [t]
    field_simp
    linear_combination 4*hNt
  refine ⟨t,ht,?_⟩
  have hm : (3+2*t)*(b:ZMod p)^2 = ((-b*c:ℤ):ZMod p) := by
    dsimp [t,c]
    push_cast
    field_simp
    ring
  have h3 : (3:ZMod p)+2*t ≠ 0 := by
    intro H
    have h' : (3+2*t)*(3-2*t)=(-11:ZMod p) := by linear_combination -4*ht
    rw [H,zero_mul] at h'
    have h11 : ((11 : ℕ):ZMod p)=0 := by push_cast; linear_combination h'
    have hpD := (ZMod.natCast_eq_zero_iff 11 p).mp h11
    rcases (by decide : Nat.Prime 11).eq_one_or_self_of_dvd p hpD with he|he
    · exact hp.ne_one he
    · exact hp11 he
  have hBC : ((-b*c:ℤ):ZMod p) ≠ 0 := hm ▸ mul_ne_zero h3 (pow_ne_zero _ hpB)
  rw [← hmark, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_one_iff p hBC, ← hm]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u*(b:ZMod p),?_⟩
    rw [hu]
    ring
  · rintro ⟨u,hu⟩
    refine ⟨u/(b:ZMod p),?_⟩
    field_simp
    linear_combination hu

end A033235

namespace A033235

lemma cast_dvd_abs (q : ℕ) (n : ℤ) : q ∣ n.natAbs ↔ (q:ℤ) ∣ n := by
  simpa using (Int.natAbs_dvd_natAbs (a := (q:ℤ)) (b := n))

lemma jacobi_prime_cast {q : ℕ} (hq : q.Prime) (a b : ℤ)
    (h : (a:ZMod q)=(b:ZMod q)) : jacobiSym a q = jacobiSym b q := by
  letI : Fact q.Prime := ⟨hq⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym]
  unfold legendreSym
  rw [h]

lemma jacobi_prime_square {q : ℕ} (hq : q.Prime) {a : ℤ} (ha : (a:ZMod q) ≠ 0) :
    jacobiSym a q = 1 ↔ IsSquare (a:ZMod q) := by
  letI : Fact q.Prime := ⟨hq⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_one_iff q ha]

lemma inert_norm_dvd {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hj : jacobiSym (q:ℤ) 11 = -1) {v y : ℤ}
    (hd : q ∣ (v^2+44*y^2).natAbs) : (q:ℤ)∣v ∧ (q:ℤ)∣y := by
  letI : Fact q.Prime := ⟨hq⟩
  have ho := hq.odd_of_ne_two hq2
  have hn := (jacobi_neg_eleven ho).trans hj
  have hns : ¬ IsSquare (-11 : ZMod q) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym] at hn
    exact quadraticChar_neg_one_iff_not_isSquare.mp (by simpa only [legendreSym,Int.cast_neg,Int.cast_ofNat] using hn)
  have h2 : (2:ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h
    rcases Nat.prime_two.eq_one_or_self_of_dvd q hd with ho|he
    · exact hq.ne_one ho
    · exact hq2 he
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v^2+44*y^2) q).mpr ((cast_dvd_abs _ _).mp hd)
  push_cast at hz
  have hy : (y:ZMod q)=0 := by
    by_contra hn
    apply hns
    have hmul : (2:ZMod q)*(y:ZMod q) ≠ 0 := mul_ne_zero h2 hn
    refine ⟨(v:ZMod q)/(2*(y:ZMod q)),?_⟩
    field_simp
    linear_combination -hz
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd v q).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hy⟩
  simpa [hy] using hz

-- Removing the common divisor leaves a norm coprime to every inert prime.
lemma inert_norm_even {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hj : jacobiSym (q:ℤ) 11 = -1) {v y : ℤ} (hn : v^2+44*y^2 ≠ 0) :
    Even ((v^2+44*y^2).natAbs.factorization q) := by
  let g := v.gcd y
  have hg : 0 < g := by
    by_contra! hh
    have hz : g=0 := by omega
    have ⟨hv,hy⟩ := Int.gcd_eq_zero_iff.mp hz
    exact hn (by simp [hv,hy])
  let V := v / (g:ℤ)
  let Y := y / (g:ℤ)
  have hV : g*V=v := by
    rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_left v y)
  have hY : g*Y=y := by
    rw [mul_comm]; exact Int.ediv_mul_cancel (Int.gcd_dvd_right v y)
  have hG : V.gcd Y = 1 := Int.gcd_ediv_gcd_ediv_gcd hg
  have hEq : v^2+44*y^2 = (g:ℤ)^2*(V^2+44*Y^2) := by
    linear_combination -(v+g*V)*hV-44*(y+g*Y)*hY
  have hN : V^2+44*Y^2 ≠ 0 := fun h => hn (by rw [hEq,h,mul_zero])
  have hnd : ¬q ∣ (V^2+44*Y^2).natAbs := by
    intro h
    obtain ⟨ha,hb⟩ := inert_norm_dvd hq hq2 hj h
    have hg' := Nat.dvd_gcd ((cast_dvd_abs _ _).mpr ha) ((cast_dvd_abs _ _).mpr hb)
    rw [← Int.gcd_eq_natAbs, hG] at hg'
    exact hq.not_dvd_one hg'
  rw [hEq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,
    Nat.factorization_mul (pow_ne_zero _ hg.ne') (Int.natAbs_ne_zero.mpr hN),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact even_two.mul_right _

lemma squarefree_rep_no_both {m q : ℕ} (hM : Squarefree m) (hq : q.Prime)
    {x y : ℤ} (h : (m:ℤ)=x^2+55*y^2) (hx : (q:ℤ)∣x) (hy : (q:ℤ)∣y) : False := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  apply (Nat.squarefree_iff_prime_squarefree.mp hM) q hq
  apply Int.natCast_dvd_natCast.mp
  refine ⟨u^2+55*v^2,?_⟩
  rw [h,hu,hv]
  push_cast
  ring

lemma marker_factorization {n : ℕ} (hn : n ≠ 0) (h11 : ¬11 ∣ n)
    (he : ∀ q, q.Prime → q ∣ n → jacobiSym (q:ℤ) 11 = -1 → Even (n.factorization q)) :
    jacobiSym (n:ℤ) 11 = 1 := by
  have hprod := Nat.prod_factorization_pow_eq_self hn
  change (∏ q ∈ n.factorization.support, q ^ n.factorization q) = n at hprod
  have hcast : (n:ℤ) = ∏ q ∈ n.factorization.support, (q:ℤ) ^ n.factorization q := by
    exact_mod_cast hprod.symm
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  calc jacobiSym (n:ℤ) 11 = ∏ q ∈ n.factorization.support, jacobiSym ((q:ℤ)^n.factorization q) 11 := by
        rw [hcast]
        simp only [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_prod, map_prod]
    _ = 1 := ?_
  apply Finset.prod_eq_one
  intro q hq
  rw [Nat.support_factorization] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hq11 : ¬(11:ℤ) ∣ (q:ℤ) := by
    intro h
    exact h11 ((Int.natCast_dvd_natCast.mp h).trans hqd)
  have hqz : jacobiSym (q:ℤ) 11 ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    intro hz
    exact hq11 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((legendreSym.eq_zero_iff _ _).mp hz))
  rw [jacobiSym.pow_left]
  rcases jacobiSym.trichotomy (q:ℤ) 11 with h|h|h
  · contradiction
  · rw [h,one_pow]
  · rw [h, (he q hqp hqd h).neg_one_pow]

-- Inert primes in either odd factor occur to even order.
lemma marker_term {m : ℕ} (hM : Squarefree m) {a b x y : ℤ}
    (hn : norm5 a b=(m:ℤ)) (ha : 0 < a) (hbo : Odd b) (hm : 0 < m)
    (hrep : (m:ℤ)=x^2+55*y^2) (hA11 : ¬(11:ℤ) ∣ 2*a+b+2*x) :
    jacobiSym (2*a+b+2*x) 11 = 1 := by
  let u := 2*a+b
  let A := u+2*x
  let B := u-2*x
  let N := b^2+44*y^2
  have hN : 0 < N := by
    have hb0 : b ≠ 0 := by obtain ⟨z,hz⟩ := hbo; omega
    dsimp [N]
    positivity
  have hu : 0 < u := by
    have H := norm5_pos_a_add hn (by exact_mod_cast hm) ha
    dsimp [u]
    omega
  have hAB : A*B=5*N := by
    dsimp [A,B,u,N]
    unfold norm5 at hn
    linear_combination 4*hn+4*hrep
  have hpos : 0 < A ∧ 0 < B := by
    have hAB' : 0 < A*B := hAB ▸ (by positivity : 0 < 5*N)
    rcases (mul_pos_iff.mp hAB') with h|⟨h₁,h₂⟩
    · exact h
    · dsimp [A,B] at h₁ h₂
      omega
  obtain ⟨haP,hbP⟩ := hpos
  have hAn : (A.toNat : ℤ)=A := Int.toNat_of_nonneg haP.le
  have hBn : (B.toNat : ℤ)=B := Int.toNat_of_nonneg hbP.le
  have hNn : (N.toNat : ℤ)=N := Int.toNat_of_nonneg hN.le
  have hAn0 : A.toNat ≠ 0 := by omega
  have hBn0 : B.toNat ≠ 0 := by omega
  have hNn0 : N.toNat ≠ 0 := by omega
  have hABn : A.toNat*B.toNat=5*N.toNat := by
    exact_mod_cast (show (A.toNat:ℤ)*(B.toNat:ℤ)=5*(N.toNat:ℤ) by rwa [hAn,hBn,hNn])
  have h11 : ¬11 ∣ A.toNat := by
    intro h
    apply hA11
    change (11:ℤ) ∣ A
    rw [← hAn]
    exact Int.natCast_dvd_natCast.mpr h
  have H := marker_factorization hAn0 h11
  rw [hAn] at H
  apply H
  intro q hq hqa hJ
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    obtain ⟨k,hk⟩ := hbo
    obtain ⟨l,hl⟩ := Int.natCast_dvd_natCast.mpr hqa
    rw [hAn] at hl
    dsimp [A,u] at hl
    omega
  have hq5 : q ≠ 5 := by
    intro he
    subst q
    norm_num at hJ
  have hqN : q ∣ N.toNat := by
    have hd := (dvd_mul_of_dvd_left hqa B.toNat)
    rw [hABn] at hd
    exact (hq.dvd_mul.mp hd).resolve_left (fun H =>
      (Nat.prime_five.eq_one_or_self_of_dvd q H).elim hq.ne_one hq5)
  have hNN : N.natAbs = N.toNat := by omega
  have ⟨_,hy⟩ := inert_norm_dvd hq hq2 hJ (v := b) (y := y)
    (by change q ∣ N.natAbs; rwa [hNN])
  have hqB : ¬q ∣ B.toNat := by
    intro H
    have hAi := Int.natCast_dvd_natCast.mpr hqa
    have hBi := Int.natCast_dvd_natCast.mpr H
    rw [hAn] at hAi
    rw [hBn] at hBi
    have h4x : (q:ℤ) ∣ 4*x := by
      obtain ⟨k,hk⟩ := dvd_sub hAi hBi
      dsimp [A,B] at hk
      exact ⟨k,by linear_combination hk⟩
    have hx : (q:ℤ) ∣ x := by
      rcases Int.Prime.dvd_mul hq h4x with h4|hx
      · exact False.elim (hq2 (by
          norm_num at h4
          exact (hq.dvd_mul.mp (by simpa using h4 : q ∣ 2*2)).elim
            (fun h => (Nat.prime_two.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)
            (fun h => (Nat.prime_two.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)))
      · exact (cast_dvd_abs _ _).mp hx
    exact squarefree_rep_no_both hM hq hrep hx hy
  have h5 : ¬q ∣ 5 := fun H =>
    (Nat.prime_five.eq_one_or_self_of_dvd q H).elim hq.ne_one hq5
  have heq := congrArg (fun n : ℕ => n.factorization q) hABn
  rw [Nat.factorization_mul hAn0 hBn0, Nat.factorization_mul (by decide : (5:ℕ)≠0) hNn0,
    Finsupp.add_apply,Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqB,
    Nat.factorization_eq_zero_of_not_dvd h5, add_zero, zero_add] at heq
  rw [heq,← hNN]
  exact inert_norm_even hq hq2 hJ (by dsimp [N] at hN; exact hN.ne')

-- A factor that is nonzero modulo 11 determines the square class of the norm generator.
lemma rep_marker {m : ℕ} (hM : Squarefree m) (hm : 0 < m) (hm11 : ¬11 ∣ m)
    {a b x y : ℤ} (hn : norm5 a b=(m:ℤ)) (ha : 0 < a) (hbo : Odd b)
    (hrep : (m:ℤ)=x^2+55*y^2) : jacobiSym (a+8*b) 11 = 1 := by
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  let β : ZMod 11 := (a:ZMod 11)+8*(b:ZMod 11)
  let γ : ZMod 11 := (a:ZMod 11)-7*(b:ZMod 11)
  have hM0 : (m:ZMod 11) ≠ 0 := fun h => hm11 ((ZMod.natCast_eq_zero_iff m 11).mp h)
  have hprod : β*γ = (m:ZMod 11) := by
    have h := congrArg (fun z : ℤ => (z:ZMod 11)) hn
    unfold norm5 at h
    push_cast at h
    dsimp [β,γ]
    have h55 : (55:ZMod 11)=0 := by decide
    linear_combination h - (b:ZMod 11)^2*h55
  have hxprod : (x:ZMod 11)^2 = (m:ZMod 11) := by
    have h := congrArg (fun z : ℤ => (z:ZMod 11)) hrep
    push_cast at h
    rw [show (55:ZMod 11)=0 by decide,zero_mul,add_zero] at h
    exact h.symm
  have hx0 : (x:ZMod 11) ≠ 0 := fun h => hM0 (hxprod ▸ (by simp [h] : (x:ZMod 11)^2=0))
  have hβ0 : β ≠ 0 := fun h => hM0 (hprod ▸ (by simp [h] : β*γ=0))
  have step (X : ℤ) (hr : (m:ℤ)=X^2+55*y^2)
      (hX : ¬(11:ℤ)∣2*a+b+2*X) : jacobiSym (a+8*b) 11 = 1 := by
    have hJ := marker_term hM hn ha hbo hm hr hX
    have hXprod : (X:ZMod 11)^2 = (m:ZMod 11) := by
      have h := congrArg (fun z : ℤ => (z:ZMod 11)) hr
      push_cast at h
      rw [show (55:ZMod 11)=0 by decide,zero_mul,add_zero] at h
      exact h.symm
    have hEq : (((a+8*b+X)^2:ℤ):ZMod 11) =
        (((a+8*b)*(2*a+b+2*X):ℤ):ZMod 11) := by
      push_cast
      change (β+(X:ZMod 11))^2 = β*(2*(a:ZMod 11)+(b:ZMod 11)+2*(X:ZMod 11))
      have hSum : β+γ=2*(a:ZMod 11)+(b:ZMod 11) := by dsimp [β,γ]; ring
      rw [← hSum]
      linear_combination hXprod-hprod
    have hEqJ := jacobi_prime_cast (by decide : Nat.Prime 11) _ _ hEq
    rw [jacobiSym.mul_left,hJ,mul_one] at hEqJ
    rw [← hEqJ]
    have hN : (((a+8*b+X)^2:ℤ):ZMod 11) ≠ 0 := by
      have hβ : ((a+8*b:ℤ):ZMod 11) = β := by push_cast; rfl
      rw [hEq,Int.cast_mul,hβ]
      apply mul_ne_zero hβ0
      exact fun H => hX ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H)
    apply (jacobi_prime_square (by decide) hN).mpr
    exact ⟨((a+8*b+X:ℤ):ZMod 11),by rw [Int.cast_pow,pow_two]⟩
  by_cases hX : (11:ℤ) ∣ 2*a+b+2*x
  · apply step (-x) (by simpa using hrep)
    intro hY
    have h := dvd_sub hX hY
    have hd : (11:ℤ) ∣ 4*x := by
      obtain ⟨k,hk⟩ := h
      exact ⟨k,by linear_combination hk⟩
    apply hx0
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  · exact step x hrep hX

end A033235

namespace A033235

def represented (m a b c : ℤ) : Prop :=
  ∃ x y : ℤ, m = a*x^2+2*b*x*y+c*y^2

theorem reduced_cases {m A B C : ℤ} (hA : 0 < A) (h8 : A ≤ 8)
    (hl : -A ≤ 2*B) (hu : 2*B < A) (hc : A ≤ C) (hd : A*C=B^2+55) (hm : Odd m) (hr : represented m A B C) :
    represented m 1 0 55 ∨ represented m 5 0 11 ∨
    represented m 7 1 8 ∨ represented m 7 (-1) 8 := by
  have hred : A = 1 ∧ B = 0 ∧ C = 55 ∨ A = 5 ∧ B = 0 ∧ C = 11 ∨
      A = 7 ∧ B = 1 ∧ C = 8 ∨ A = 7 ∧ B = -1 ∧ C = 8 := by
    have hBl : -4 ≤ B := by omega
    have hBu : B ≤ 4 := by omega
    have hodd : A % 2 = 1 ∨ C % 2 = 1 := by
      by_contra! h
      obtain ⟨x,y,hxy⟩ := hr
      have hA' : A = 2*(A/2) := by omega
      have hC' : C = 2*(C/2) := by omega
      have he : Even m := ⟨(A/2)*x^2+B*x*y+(C/2)*y^2, by
        linear_combination hxy + x^2*hA' + y^2*hC'⟩
      exact (Int.not_even_iff_odd.mpr hm) he
    interval_cases B <;> norm_num at hd <;> interval_cases A <;> omega
  rcases hred with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inl hr
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr (Or.inl hr))
  · exact Or.inr (Or.inr (Or.inr hr))

-- Minimize the leading coefficient among forms of discriminant -220 representing m.
theorem reduce_forms {m a b c : ℤ} (ha : 0 < a) (hdisc : a*c = b^2+55)
    (hm : Odd m) (hrep : represented m a b c) :
    represented m 1 0 55 ∨ represented m 5 0 11 ∨
    represented m 7 1 8 ∨ represented m 7 (-1) 8 := by
  classical
  let S : Set ℕ := {n | 0 < (n : ℤ) ∧
    ∃ b c : ℤ, (n : ℤ)*c=b^2+55 ∧ represented m n b c}
  have hS : S.Nonempty := by
    refine ⟨a.toNat, ?_⟩
    change 0 < (a.toNat : ℤ) ∧ _
    rw [Int.toNat_of_nonneg ha.le]
    exact ⟨ha, b, c, hdisc, hrep⟩
  have hmin := Nat.sInf_mem hS
  set n := sInf S
  change 0 < (n : ℤ) ∧ ∃ b c : ℤ, (n : ℤ)*c=b^2+55 ∧ represented m n b c at hmin
  obtain ⟨hn, b, c, hd, x, y, hxy⟩ := hmin
  let A := (n : ℤ)
  change 0 < A at hn
  change A*c=b^2+55 at hd
  change m=A*x^2+2*b*x*y+c*y^2 at hxy
  let k := (2*b+A)/(2*A)
  let B := b-A*k
  let C := c-2*b*k+A*k^2
  have hrem : (2*b+A) % (2*A) = 2*B+A := by
    have h := Int.emod_add_mul_ediv (2*b+A) (2*A)
    change (2*b+A) % (2*A) + (2*A)*k = _ at h
    dsimp [B]
    linarith only [h]
  have hbL : -A ≤ 2*B := by
    have h := Int.emod_nonneg (2*b+A) (show 2*A ≠ 0 by omega)
    omega
  have hbU : 2*B < A := by
    have h := Int.emod_lt_of_pos (2*b+A) (show 0 < 2*A by omega)
    omega
  have hD : A*C=B^2+55 := by
    dsimp [B, C]
    linear_combination hd
  have hR : represented m A B C := by
    refine ⟨x+k*y, y, ?_⟩
    dsimp [B, C]
    linear_combination hxy
  have hC : 0 < C := by
    by_contra! hc
    have h := mul_nonpos_of_nonneg_of_nonpos hn.le hc
    nlinarith [sq_nonneg B]
  have hle : A ≤ C := by
    have hin : C.toNat ∈ S := by
      change 0 < (C.toNat : ℤ) ∧ _
      rw [Int.toNat_of_nonneg hC.le]
      refine ⟨hC, B, A, by simpa [mul_comm] using hD, ?_⟩
      obtain ⟨u,v,huv⟩ := hR
      refine ⟨v,u,?_⟩
      linear_combination huv
    have h := Nat.sInf_le hin
    change n ≤ C.toNat at h
    have h' : (n : ℤ) ≤ (C.toNat : ℤ) := by exact_mod_cast h
    simpa [A, Int.toNat_of_nonneg hC.le] using h'
  have hBs : 4*B^2 ≤ A^2 := by
    nlinarith [mul_nonneg (show 0 ≤ A+2*B by omega) (show 0 ≤ A-2*B by omega)]
  have hAs : A^2 ≤ A*C := by
    nlinarith [mul_nonneg hn.le (show 0 ≤ C-A by omega)]
  have h8 : A ≤ 8 := by
    by_contra! h
    nlinarith [sq_nonneg (A-9)]
  have hb4l : -4 ≤ B := by omega
  have hb4u : B ≤ 4 := by omega
  exact reduced_cases hn h8 hbL hbU hle hD hm hR

end A033235

namespace A033235

def criterion (p : ℕ) : Prop :=
  ∃ r t : ZMod p, r^2 = -11 ∧ t^2=5 ∧ IsSquare (3+2*t)

lemma small_cast_ne_zero {p n : ℕ} (hp : p.Prime) (hn : n.Prime) (hne : p ≠ n) :
    (n : ZMod p) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff n p).mp hz
  exact (hn.eq_one_or_self_of_dvd p hd).elim hp.ne_one hne

lemma form_exists {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {z : ZMod p}
    (hz : z^2 = -55) :
    represented (p:ℤ) 1 0 55 ∨ represented (p:ℤ) 5 0 11 ∨
    represented (p:ℤ) 7 1 8 ∨ represented (p:ℤ) 7 (-1) 8 := by
  let a := (z.val : ℤ)
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have ha : (a:ZMod p) = z := by
    simpa [a] using ZMod.natCast_zmod_val z
  have hC : (p:ℤ) ∣ a^2+55 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [ha,hz]
    ring
  obtain ⟨c,hc⟩ := hC
  refine reduce_forms (a := (p:ℤ)) (b := a) (c := c)
    (by exact_mod_cast hp.pos) hc.symm ?_ ⟨1,0,by ring⟩
  exact_mod_cast hp.odd_of_ne_two hp2

lemma square_five_of_rep {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    {x y : ℤ} (h : (p:ℤ)=x^2+55*y^2) : IsSquare (5:ZMod p) := by
  have hP : (p:ZMod 5) ≠ 0 := small_cast_ne_zero Nat.prime_five hp (Ne.symm hp5)
  have h5 : (5:ZMod p) ≠ 0 := small_cast_ne_zero hp Nat.prime_five hp5
  have e : (p:ZMod 5) = (x:ZMod 5)^2 := by
    have hh := congrArg (fun z : ℤ => (z:ZMod 5)) h
    push_cast at hh
    rw [show (55:ZMod 5)=0 by decide,zero_mul,add_zero] at hh
    exact hh
  have hj : jacobiSym (p:ℤ) 5 = 1 := by
    apply (jacobi_prime_square Nat.prime_five (by simpa using hP)).mpr
    push_cast
    exact ⟨(x:ZMod 5),by rw [e,pow_two]⟩
  have hf : jacobiSym 5 p = 1 := (jacobi_five (hp.odd_of_ne_two hp2)).trans hj
  simpa using (jacobi_prime_square hp (a := 5) (by simpa using h5)).mp hf

lemma norm5_of_square_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : IsSquare (5:ZMod p)) :
    ∃ a b : ℤ, norm5 a b=p ∧ 0 < a ∧ 0 < b ∧ Odd b := by
  letI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero (2:ZMod p) := ⟨small_cast_ne_zero hp Nat.prime_two hp2⟩
  obtain ⟨t,ht⟩ := ht
  have ht' : t^2=5 := by rw [pow_two, ← ht]
  let a := (1+t)/2
  have ha : a^2=a+1 := by
    dsimp [a]
    field_simp
    linear_combination ht'
  exact norm5_odd_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hp.odd_of_ne_two hp2)
    (exists_norm5 a ha)

lemma marker_mul_five (a b : ℤ) :
    jacobiSym ((2*a+b)+8*(a+3*b)) 11 = -jacobiSym (a+8*b) 11 := by
  have H : jacobiSym ((2*a+b)+8*(a+3*b)) 11 = jacobiSym (10*(a+8*b)) 11 := by
    apply jacobiSym.mod_left'
    omega
  rw [H,jacobiSym.mul_left, show jacobiSym 10 11 = -1 by norm_num, neg_one_mul]

lemma marker_mul_unit (a b : ℤ) :
    jacobiSym ((a+b)+8*(a+2*b)) 11 = jacobiSym (a+8*b) 11 := by
  have H : jacobiSym ((a+b)+8*(a+2*b)) 11 = jacobiSym (9*(a+8*b)) 11 := by
    apply jacobiSym.mod_left'
    omega
  rw [H,jacobiSym.mul_left, show jacobiSym 9 11 = 1 by norm_num, one_mul]

-- Multiplying the two norm representations by 5 forces opposite characters.
lemma marker_excludes_five {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hp11 : p ≠ 11) {a b : ℤ} (hn : norm5 a b=p) (ha : 0 < a) (hb : 0 < b)
    (hj : jacobiSym (a+8*b) 11 = 1) : ¬ represented (p:ℤ) 5 0 11 := by
  rintro ⟨x,y,hxy⟩
  let m := 5*p
  let A := 2*a+b
  let B := a+3*b
  have hm : 0 < m := by
    dsimp [m]
    exact Nat.mul_pos (by decide) hp.pos
  have hM : Squarefree m := (Nat.squarefree_mul
    (Nat.prime_five.coprime_iff_not_dvd.mpr (fun hd =>
      (hp.eq_one_or_self_of_dvd 5 hd).elim (by decide) (fun h => hp5 h.symm)))).mpr
      ⟨nat_prime_squarefree 5 Nat.prime_five,nat_prime_squarefree p hp⟩
  have hm11 : ¬11 ∣ m := by
    intro h
    rcases (by decide : Nat.Prime 11).dvd_mul.mp h with h5 | hP
    · norm_num at h5
    · exact (hp.eq_one_or_self_of_dvd 11 hP).elim (by decide) (fun h => hp11 h.symm)
  have hMo : Odd (m:ℤ) := by
    exact_mod_cast (show Odd m from (by decide : Odd (5:ℕ)).mul (hp.odd_of_ne_two hp2))
  have hN : norm5 A B = (m:ℤ) := by
    unfold norm5 at hn ⊢
    dsimp [A,B,m]
    push_cast
    linear_combination 5*hn
  have hR : (m:ℤ) = (5*x)^2+55*y^2 := by
    dsimp [m]
    push_cast
    linear_combination 5*hxy
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hJ : jacobiSym (A+8*B) 11 = -1 := (marker_mul_five a b).trans (by rw [hj])
  have H : jacobiSym (A+8*B) 11 = 1 := by
    by_cases hBo : Odd B
    · exact rep_marker hM hm hm11 hN hA hBo hR
    · have hoe : Odd (A+2*B) := by
        have he := Int.not_odd_iff_even.mp hBo
        have ho : Odd A := by
          by_contra h
          obtain ⟨z,hz⟩ := Int.not_odd_iff_even.mp h
          obtain ⟨w,hw⟩ := he
          obtain ⟨k,hk⟩ := hMo
          rw [hz,hw,hk] at hN
          unfold norm5 at hN
          ring_nf at hN
          omega
        exact ho.add_even (even_two.mul_right B)
      have h' := rep_marker hM hm hm11 ((norm5_mul_unit A B).trans hN)
        (show 0 < A+B by omega) hoe hR
      rwa [marker_mul_unit] at h'
  omega

lemma not_square_two_five : ¬ ∃ x : ZMod 5, x^2=2 := by decide

lemma exclude_seven {p : ℕ} (hp0 : (p:ZMod 5) ≠ 0) (hs : IsSquare (p:ZMod 5)) :
    ¬ represented (p:ℤ) 7 1 8 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rintro ⟨x,y,h⟩
  obtain ⟨w,hw⟩ := hs
  have H := congrArg (fun z : ℤ => (z:ZMod 5)) h
  push_cast at H
  have h2 : (p:ZMod 5) = 2*((x:ZMod 5)+3*(y:ZMod 5))^2 := by
    have h5 : (5:ZMod 5)=0 := by decide
    linear_combination H + ((x:ZMod 5)^2-2*(x:ZMod 5)*(y:ZMod 5)-2*(y:ZMod 5)^2)*h5
  let z : ZMod 5 := (x:ZMod 5)+3*(y:ZMod 5)
  have hz : z ≠ 0 := fun e => hp0 (by rw [show (p:ZMod 5)=2*z^2 from h2,e]; simp)
  have hw' : w^2=2*z^2 := by rwa [pow_two, ← hw]
  apply not_square_two_five
  refine ⟨w/z,?_⟩
  field_simp
  simpa [mul_comm] using hw'

lemma switch_square {F : Type*} [Field F] {r t u : F} (hr : r^2= -11)
    (ht : t^2=5) (hu : u^2=5) (h11 : (11:F) ≠ 0)
    (h : IsSquare (3+2*t)) : IsSquare (3+2*u) := by
  have H : (u-t)*(u+t)=0 := by linear_combination hu-ht
  rcases mul_eq_zero.mp H with he|he
  · rwa [sub_eq_zero.mp he]
  · rw [eq_neg_of_add_eq_zero_left he]
    obtain ⟨z,hz⟩ := h
    have hp : (3+2*t)*(3-2*t)=r^2 := by linear_combination -4*ht-hr
    have hz0 : z ≠ 0 := by
      intro e
      rw [e,mul_zero] at hz
      rw [hz,zero_mul,hr] at hp
      exact h11 (zero_eq_neg.mp hp)
    refine ⟨r/z,?_⟩
    field_simp
    linear_combination hp - (3-2*t)*hz

lemma rep_iff_criterion {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    (∃ x y : ℤ, (p:ℤ)=x^2+55*y^2) ↔ criterion p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hP5 : (p:ZMod 5) ≠ 0 := small_cast_ne_zero Nat.prime_five hp (Ne.symm hp5)
  have h11 : (11:ZMod p) ≠ 0 := small_cast_ne_zero hp (by decide) hp11
  have h5 : (5:ZMod p) ≠ 0 := small_cast_ne_zero hp Nat.prime_five hp5
  have hnat : ¬11 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 11 h).elim (by decide) (fun h => hp11 h.symm)
  have hf := nat_prime_squarefree p hp
  constructor
  · rintro ⟨x,y,hRep⟩
    obtain ⟨a,b,hn,ha,hb,ho⟩ := norm5_of_square_five hp hp2 (square_five_of_rep hp hp2 hp5 hRep)
    obtain ⟨t,ht,hT⟩ := norm5_character hp hp2 hp11 hn ha hb ho
    have hJ := rep_marker hf hp.pos hnat hn ha ho hRep
    have ht0 : t ≠ 0 := fun e => h5 (by simpa [e] using ht.symm)
    have hxy : (x:ZMod p)^2+55*(y:ZMod p)^2=0 := by
      have H := congrArg (fun z : ℤ => (z:ZMod p)) hRep
      simpa using H.symm
    have hy0 : (y:ZMod p) ≠ 0 := by
      intro hY
      have hX : (x:ZMod p)=0 := by simpa [hY] using hxy
      exact squarefree_rep_no_both hf hp hRep
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hX)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hY)
    refine ⟨(x:ZMod p)/((y:ZMod p)*t),t,?_,ht,hT.mpr hJ⟩
    have hYt : (y:ZMod p)*t ≠ 0 := mul_ne_zero hy0 ht0
    field_simp
    linear_combination hxy+11*(y:ZMod p)^2*ht
  · rintro ⟨r,t,hr,ht,hS⟩
    obtain ⟨a,b,hn,ha,hb,ho⟩ := norm5_of_square_five hp hp2 ⟨t,by rw [← pow_two,ht]⟩
    obtain ⟨u,hu,hU⟩ := norm5_character hp hp2 hp11 hn ha hb ho
    have hJ := hU.mp (switch_square hr ht hu h11 hS)
    have hsp : IsSquare (p:ZMod 5) := by
      have hj : jacobiSym 5 p = 1 := by
        apply (jacobi_prime_square hp (a := 5) (by simpa using h5)).mpr
        exact ⟨t,by simpa [pow_two] using ht.symm⟩
      rw [jacobi_five (hp.odd_of_ne_two hp2)] at hj
      simpa using (jacobi_prime_square Nat.prime_five (a := (p:ℤ)) (by simpa using hP5)).mp hj
    have hrt : (r*t)^2 = (-55:ZMod p) := by rw [mul_pow,hr,ht]; ring
    rcases form_exists hp hp2 hrt with h|h|h|h
    · obtain ⟨x,y,h⟩ := h
      exact ⟨x,y,by simpa using h⟩
    · exact False.elim (marker_excludes_five hp hp2 hp5 hp11 hn ha hb hJ h)
    · exact False.elim (exclude_seven hP5 hsp h)
    · obtain ⟨x,y,h⟩ := h
      exact False.elim (exclude_seven hP5 hsp ⟨x,-y,by linear_combination h⟩)

end A033235

namespace A033235

open OMA.S_oeis_a033235

-- A weighted sum of powers of the two roots of a quadratic factor.
def pairPowers {K : Type*} [Field K] (k s d : K) (n : ℕ) : K :=
  ((1 + d/s)*((-k+s)/2)^n + (1-d/s)*((-k-s)/2)^n)/2

section
variable {K : Type*} [Field K] [NeZero (2 : K)]

lemma pair_zero (k s d : K) : pairPowers k s d 0 = 1 := by
  unfold pairPowers
  simp only [pow_zero, mul_one]
  field_simp
  ring

lemma pair_one (k s d : K) (hs : s ≠ 0) :
    pairPowers k s d 1 = (d-k)/2 := by
  unfold pairPowers
  simp only [pow_one]
  field_simp
  <;> ring

lemma root_pair (k s : K) (hs : s^2 = k^2+4) :
    ((-k+s)/2)^2+k*((-k+s)/2)-1=0 ∧
    ((-k-s)/2)^2+k*((-k-s)/2)-1=0 := by
  constructor <;> field_simp <;> linear_combination hs

lemma pair_step (k s d : K) (hs : s^2=k^2+4) (n : ℕ) :
    pairPowers k s d (n+2) = -k*pairPowers k s d (n+1) + pairPowers k s d n := by
  obtain ⟨h₁,h₂⟩ := root_pair k s hs
  unfold pairPowers
  simp only [pow_add, pow_one]
  linear_combination ((1+d/s)*((-k+s)/2)^n/2)*h₁ +
    ((1-d/s)*((-k-s)/2)^n/2)*h₂

lemma root_four {k x : K} (hk : k^2-k+3=0) (hx : x^2+k*x-1=0) :
    x^4+x^3+x^2-x+1=0 := by
  linear_combination (x^2+(1-k)*x-1)*hx+x^2*hk

lemma pair_four (k s d : K) (hs : s^2=k^2+4) (hk : k^2-k+3=0) (n : ℕ) :
    pairPowers k s d (n+4) = -pairPowers k s d (n+3) -
      pairPowers k s d (n+2) + pairPowers k s d (n+1) - pairPowers k s d n := by
  obtain ⟨h₁,h₂⟩ := root_pair k s hs
  have h₃ := root_four hk h₁
  have h₄ := root_four hk h₂
  unfold pairPowers
  simp only [pow_add, pow_one]
  linear_combination ((1+d/s)*((-k+s)/2)^n/2)*h₃ +
    ((1-d/s)*((-k-s)/2)^n/2)*h₄

lemma eq_pair_sum (r s v : K) (hr : r^2 = -11) (hr0 : r ≠ 0)
    (hs : s^2 = (3+r)/2) (hv : v^2 = (3-r)/2) (hs0 : s ≠ 0) (hv0 : v ≠ 0) :
    ∀ n, (b n : K) =
      pairPowers ((1+r)/2) s ((3*r-5)/(2*r)) n +
      pairPowers ((1-r)/2) v ((3*r+5)/(2*r)) n := by
  let k : K := (1+r)/2
  let l : K := (1-r)/2
  let d : K := (3*r-5)/(2*r)
  let e : K := (3*r+5)/(2*r)
  have hk : k^2-k+3=0 := by dsimp [k]; field_simp; linear_combination hr
  have hl : l^2-l+3=0 := by dsimp [l]; field_simp; linear_combination hr
  have hKs : s^2=k^2+4 := by dsimp [k]; field_simp [hs]; linear_combination (norm := (field_simp; ring)) 4*hs-hr
  have hLv : v^2=l^2+4 := by dsimp [l]; field_simp [hv]; linear_combination (norm := (field_simp; ring)) 4*hv-hr
  have hkl : k+l=1 := by dsimp [k,l]; field_simp; ring
  have hB : (d-k)/2 = (3+r)/(2*r) := by
    dsimp [d,k]
    field_simp
    linear_combination -hr
  have hC : (e-l)/2 = (r-3)/(2*r) := by
    dsimp [e,l]
    field_simp
    linear_combination hr
  have hBC : (d-k)/2 + (e-l)/2 = 1 := by
    rw [hB,hC]
    field_simp
    ring
  have hKBC : k*((d-k)/2) + l*((e-l)/2) = 2 := by
    rw [hB,hC]
    dsimp [k,l]
    field_simp
    ring
  intro n
  change (b n : K) = pairPowers k s d n + pairPowers l v e n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [pair_zero,pair_zero]
      norm_num [b]
    | 1 =>
      rw [pair_one k s d hs0, pair_one l v e hv0, hBC]
      norm_num [b]
    | 2 =>
      rw [show 2 = 0+2 by rfl, pair_step k s d hKs 0, pair_step l v e hLv 0]
      norm_num [b, pair_zero, pair_one k s d hs0, pair_one l v e hv0]
      linear_combination hKBC
    | 3 =>
      rw [show 3 = 1+2 by rfl, pair_step k s d hKs 1, pair_step l v e hLv 1]
      rw [show 1+1=0+2 by rfl, pair_step k s d hKs 0, pair_step l v e hLv 0]
      norm_num [b, pair_zero, pair_one k s d hs0, pair_one l v e hv0]
      linear_combination (-(d-k)/2)*hk + (-(e-l)/2)*hl - hKBC + 2*hBC + hkl
    | n+4 =>
      rw [b, Int.cast_sub, Int.cast_add, Int.cast_sub, Int.cast_neg,
        ih (n+3) (by omega), ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega),
        pair_four k s d hKs hk n, pair_four l v e hLv hl n]
      ring

lemma pair_prime (p : ℕ) [Fact p.Prime] [CharP K p] (k s d : K) :
    pairPowers k s d p = (-k^p+(d/s)*s^p)/2 := by
  have h₁ : ((-k+s)/2)^p = (-(k^p)+s^p)/2 := by
    change (frobenius K p) ((-k+s)/2) = _
    rw [map_div₀, map_add, map_neg, map_ofNat]
    rfl
  have h₂ : ((-k-s)/2)^p = (-(k^p)-s^p)/2 := by
    change (frobenius K p) ((-k-s)/2) = _
    rw [map_div₀, map_sub, map_neg, map_ofNat]
    rfl
  rw [pairPowers, h₁,h₂]
  field_simp
  <;> ring

end

end A033235

namespace A033235

open OMA.S_oeis_a033235

section
variable {K : Type*} [Field K] [NeZero (2 : K)]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

lemma same_sq (x y : K) (h : x^2=y^2) : x=y ∨ x= -y := by
  have h' : (x-y)*(x+y)=0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h₁|h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)

-- Frobenius preserves or exchanges the two quadratic factors and acts by signs on their radicals.
lemma frob_cases (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (h11 : (11 : K) ≠ 0) (h31 : (31 : K) ≠ 0)
    (r s v : K) (hr : r^2 = -11) (hs : s^2=(3+r)/2) (hv : v^2=(3-r)/2) :
    (b p : K) = 1 ↔ r^p=r ∧ s^p=s ∧ v^p=v := by
  have hr0 : r ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hr; exact h11 (zero_eq_neg.mp hr)
  let t := s*v
  have ht : t^2=5 := by
    dsimp [t]
    rw [mul_pow,hs,hv]
    field_simp
    linear_combination -hr
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht; exact h5 ht.symm
  have hs0 : s ≠ 0 := fun h => ht0 (by simp [t,h])
  have hv0 : v ≠ 0 := fun h => ht0 (by simp [t,h])
  let f := frobenius K p
  let k : K := (1+r)/2
  let l : K := (1-r)/2
  let d : K := (3*r-5)/(2*r)
  let e : K := (3*r+5)/(2*r)
  have hkl : k+l=1 := by dsimp [k,l]; field_simp; ring
  have hde : d+e=3 := by dsimp [d,e]; field_simp; ring
  have hD : d*v^2=(7*r+9)/(2*r) := by
    rw [hv]
    dsimp [d]
    field_simp
    linear_combination -3*hr
  have hE : e*s^2=(7*r-9)/(2*r) := by
    rw [hs]
    dsimp [e]
    field_simp
    linear_combination 3*hr
  have hD0 : d ≠ 0 := by
    intro h
    have hd : 3*r=5 := by
      have := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (NeZero.ne _) hr0)
      exact sub_eq_zero.mp this
    have H := congrArg (fun x : K => x^2) hd
    rw [mul_pow,hr] at H
    apply h31
    apply mul_left_cancel₀ (pow_ne_zero 2 (NeZero.ne (2:K)))
    linear_combination -H
  have hE0 : e ≠ 0 := by
    intro h
    have he : 3*r= -5 := by
      have := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (NeZero.ne _) hr0)
      exact eq_neg_of_add_eq_zero_left this
    have H := congrArg (fun x : K => x^2) he
    rw [mul_pow,hr] at H
    apply h31
    apply mul_left_cancel₀ (pow_ne_zero 2 (NeZero.ne (2:K)))
    linear_combination -H
  have hRp : (r^p)^2=r^2 := by
    change (f r)^2=r^2
    rw [← map_pow,hr,map_neg,map_ofNat]
  have hSp : (s^p)^2=(3+r^p)/2 := by
    change (f s)^2=(3+f r)/2
    rw [← map_pow,hs,map_div₀,map_add,map_ofNat,map_ofNat]
  have hVp : (v^p)^2=(3-r^p)/2 := by
    change (f v)^2=(3-f r)/2
    rw [← map_pow,hv,map_div₀,map_sub,map_ofNat,map_ofNat]
  have hklp : k^p+l^p=1 := by
    change f k+f l=1
    rw [← map_add,hkl,map_one]
  have hbp : (b p : K) = (-1 + d/s*s^p + e/v*v^p)/2 := by
    rw [eq_pair_sum r s v hr hr0 hs hv hs0 hv0 p]
    change pairPowers k s d p + pairPowers l v e p = _
    rw [pair_prime,pair_prime]
    linear_combination -hklp/2
  have hbp' : (b p : K)=1 ↔ d/s*s^p+e/v*v^p=3 := by
    rw [hbp]
    constructor <;> intro h
    · field_simp at h
      field_simp
      linear_combination h
    · field_simp at h ⊢
      linear_combination h
  rw [hbp']
  constructor
  · intro h
    rcases same_sq _ _ hRp with hR|hR
    · have hS : s^p=s ∨ s^p= -s := same_sq _ _ (by rw [hSp,hR,hs])
      have hV : v^p=v ∨ v^p= -v := same_sq _ _ (by rw [hVp,hR,hv])
      rcases hS with hS|hS <;> rcases hV with hV|hV
      · exact ⟨hR,hS,hV⟩
      · rw [hS,hV] at h
        field_simp at h
        exact False.elim (hE0 (by linear_combination (norm := (field_simp; ring)) (hde-h)/2))
      · rw [hS,hV] at h
        field_simp at h
        exact False.elim (hD0 (by linear_combination (norm := (field_simp; ring)) (hde-h)/2))
      · rw [hS,hV] at h
        field_simp at h
        exact False.elim (h3 (by linear_combination (norm := (field_simp; ring)) -(hde+h)/2))
    · have hS : s^p=v ∨ s^p= -v := same_sq _ _ (by rw [hSp,hR,hv,sub_eq_add_neg])
      have hV : v^p=s ∨ v^p= -s := same_sq _ _ (by rw [hVp,hR,hs,sub_neg_eq_add])
      have hmul : d*v*s^p + e*s*v^p = 3*t := by
        dsimp [t]
        field_simp at h
        linear_combination h
      exfalso
      have noS (H : (3*t)^2=7^2) : False := by
        rw [mul_pow,ht] at H
        exact (NeZero.ne (2 : K)) (by linear_combination (norm := (field_simp; ring)) -H/2)
      have noO (H : (3*t*r)^2=9^2) : False := by
        have hp : (2 : K)^6*(3 : K)^2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (pow_ne_zero _ h3)
        apply hp
        rw [mul_pow,mul_pow,hr,ht] at H
        linear_combination -H
      rcases hS with hS|hS <;> rcases hV with hV|hV <;>
        rw [hS,hV] at hmul
      · have heq : 3*t=7 := by
          have h' : d*v^2+e*s^2=3*t := by linear_combination hmul
          rw [hD,hE] at h'
          field_simp at h'
          apply mul_left_cancel₀ (mul_ne_zero (NeZero.ne (2:K)) hr0)
          linear_combination -h' 
        exact noS (by rw [heq])
      · have heq : 3*t*r=9 := by
          have h' : d*v^2-e*s^2=3*t := by linear_combination hmul
          rw [hD,hE] at h'
          field_simp at h'
          linear_combination (norm := (field_simp; ring)) -h'/2
        exact noO (by rw [heq])
      · have heq : 3*t*r= -9 := by
          have h' : - (d*v^2)+e*s^2=3*t := by linear_combination hmul
          rw [hD,hE] at h'
          field_simp at h'
          linear_combination (norm := (field_simp; ring)) -h'/2
        exact noO (by rw [heq,neg_sq])
      · have heq : 3*t= -7 := by
          have h' : - (d*v^2)-e*s^2=3*t := by linear_combination hmul
          rw [hD,hE] at h'
          field_simp at h'
          apply mul_left_cancel₀ (mul_ne_zero (NeZero.ne (2:K)) hr0)
          linear_combination -h'
        exact noS (by rw [heq,neg_sq])
  · rintro ⟨_,hS,hV⟩
    rw [hS,hV]
    field_simp
    exact hde

end

-- The prime-field elements exhaust the roots of the finite-field Frobenius polynomial.
lemma mem_range_of_pow_card_eq {F K : Type*} [Field F] [Field K] [Algebra F K] [Finite F]
    (x : K) (hx : x ^ Nat.card F = x) : ∃ a : F, algebraMap F K a = x := by
  classical
  have := Fintype.ofFinite F
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [Nat.card_eq_fintype_card] at hx
  have hP0 : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hdeg : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).natDegree
      = Fintype.card F := FiniteField.X_pow_card_sub_X_natDegree_eq K hq
  have hroot : ∀ y : K, y ^ Fintype.card F = y →
      y ∈ (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hy, sub_self]
  have hsub : (Finset.univ.image (algebraMap F K)) ⊆
      (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).roots.toFinset := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    apply hroot
    rw [← map_pow, FiniteField.pow_card]
  have hcard : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).roots.toFinset.card
      ≤ (Finset.univ.image (algebraMap F K)).card := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
    calc (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).roots.toFinset.card
        ≤ (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).natDegree :=
          Polynomial.card_roots' _
      _ = Fintype.card F := hdeg
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hxmem := hroot x hx
  rw [← heq] at hxmem
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hxmem
  exact ⟨a, ha⟩

end A033235

namespace A033235

open OMA.S_oeis_a033235

lemma nested_squares {F : Type*} [Field F] [NeZero (2:F)] (h11 : (11:F)≠0) :
    (∃ r s v : F, r^2= -11 ∧ s^2=(3+r)/2 ∧ v^2=(3-r)/2) ↔
    ∃ r t : F, r^2= -11 ∧ t^2=5 ∧ IsSquare (3+2*t) := by
  constructor
  · rintro ⟨r,s,v,hr,hs,hv⟩
    refine ⟨r,s*v,hr,?_,⟨s+v,?_⟩⟩
    · rw [mul_pow,hs,hv]
      field_simp
      linear_combination -hr
    · rw [← pow_two]
      field_simp at hs hv
      apply mul_left_cancel₀ (NeZero.ne (2:F))
      linear_combination -hs-hv
  · rintro ⟨r,t,hr,ht,z,hz⟩
    have hp : (3+2*t)*(3-2*t) = r^2 := by linear_combination -4*ht-hr
    have hz0 : z≠0 := by
      intro he
      rw [he,mul_zero] at hz
      rw [hz,zero_mul,hr] at hp
      exact h11 (zero_eq_neg.mp hp)
    have h' : (r/z)^2=3-2*t := by
      field_simp
      linear_combination -hp+(3-2*t)*hz
    have ht' : z^2=3+2*t := by rw [pow_two,← hz]
    have hzr : z*(r/z)=r := by field_simp
    generalize r/z = w at h' hzr
    refine ⟨r,(z+w)/2,(z-w)/2,hr,?_,?_⟩ <;> field_simp
    · linear_combination ht'+h'+2*hzr
    · linear_combination ht'+h'-2*hzr

lemma congruence_iff_criterion {p : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hp3 : p≠3) (hp5 : p≠5) (hp11 : p≠11) (hp31 : p≠31) :
    ((p:ℤ) ∣ b p-1) ↔ criterion p := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := small_cast_ne_zero hp Nat.prime_two hp2
  have h3 : (3:ZMod p)≠0 := small_cast_ne_zero hp Nat.prime_three hp3
  have h5 : (5:ZMod p)≠0 := small_cast_ne_zero hp Nat.prime_five hp5
  have h11 : (11:ZMod p)≠0 := small_cast_ne_zero hp (by decide) hp11
  have h31 : (31:ZMod p)≠0 := small_cast_ne_zero hp (by decide) hp31
  haveI : NeZero (2:ZMod p) := ⟨h2⟩
  have hcast : ((p:ℤ) ∣ b p-1) ↔ (b p:ZMod p)=1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  rw [hcast]
  change _ ↔ ∃ r t : ZMod p, r^2= -11 ∧ t^2=5 ∧ IsSquare (3+2*t)
  rw [← nested_squares h11]
  constructor
  · intro hb
    let K := AlgebraicClosure (ZMod p)
    let f := algebraMap (ZMod p) K
    letI : CharP K p := charP_of_injective_algebraMap f.injective p
    have small (n : ℕ) (hn : (n:ZMod p)≠0) : (n:K)≠0 := by
      simpa using (map_ne_zero_iff f f.injective).mpr hn
    haveI : NeZero (2:K) := ⟨small 2 h2⟩
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (-11:K) (by decide : 0<2)
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq ((3+r)/2) (by decide : 0<2)
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((3-r)/2) (by decide : 0<2)
    have hb' : (b p:K)=1 := by simpa [f] using congrArg f hb
    obtain ⟨hR,hS,hV⟩ := (frob_cases p (small 3 h3) (small 5 h5) (small 11 h11) (small 31 h31)
      r s v hr hs hv).mp hb'
    have descend (x : K) (hx : x^p=x) : ∃ z : ZMod p, f z=x := by
      apply mem_range_of_pow_card_eq (F := ZMod p) x
      simpa [Nat.card_eq_fintype_card, ZMod.card] using hx
    obtain ⟨R,hR'⟩ := descend r hR
    obtain ⟨S,hS'⟩ := descend s hS
    obtain ⟨V,hV'⟩ := descend v hV
    refine ⟨R,S,V,f.injective ?_,f.injective ?_,f.injective ?_⟩
    · simpa only [map_pow,map_neg,map_ofNat,hR'] using hr
    · simpa only [map_pow,map_div₀,map_add,map_ofNat,hR',hS'] using hs
    · simpa only [map_pow,map_div₀,map_sub,map_ofNat,hR',hV'] using hv
  · rintro ⟨r,s,v,hr,hs,hv⟩
    exact (frob_cases p h3 h5 h11 h31 r s v hr hs hv).mpr
      ⟨ZMod.pow_card _, ZMod.pow_card _, ZMod.pow_card _⟩

def bState : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (2, 1, 0, -1)
  | n+1 => let (w,x,y,z) := bState n; (x,y,z,-z-y+x-w)

lemma bState_eq (n : ℕ) : bState n = (b n,b (n+1),b (n+2),b (n+3)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bState,ih]
    rfl

lemma small_no_rep (p : ℕ) (hp : p.Prime) (hle : p ≤ 31) :
    ¬ ∃ x y : ℤ, (p:ℤ)=x^2+55*y^2 := by
  rintro ⟨x,y,h⟩
  have hp' : (p:ℤ)≤31 := by exact_mod_cast hle
  have hy : y=0 := by
    by_contra hY
    have hP : (1:ℤ) ≤ y^2 := by
      have h0 : y^2 ≠ 0 := pow_ne_zero _ hY
      have hn := sq_nonneg y
      omega
    nlinarith [sq_nonneg x]
  have he : p = x.natAbs^2 := by
    have h' := congrArg Int.natAbs (by simpa [hy] using h : (p:ℤ)=x^2)
    simpa [Int.natAbs_pow] using h'
  have hD : x.natAbs ∣ p := ⟨x.natAbs,by rw [he,pow_two]⟩
  rcases hp.eq_one_or_self_of_dvd _ hD with he'|he'
  · simp [he'] at he
    exact hp.ne_one he
  · rw [he'] at he
    have := hp.two_le
    nlinarith

lemma b_thirty_one : b 31 = -16711 := by
  rw [← show (bState 31).1 = b 31 by rw [bState_eq]]
  norm_num [bState]

lemma exact_result (p : ℕ) (hp : p.Prime) :
    ((∃ x y : ℤ, (p:ℤ)=x^2+55*y^2) ↔ (p:ℤ) ∣ b p-1) := by
  by_cases h : p=2 ∨ p=3 ∨ p=5 ∨ p=11 ∨ p=31
  · have hle : p ≤ 31 := by omega
    have hN := small_no_rep p hp hle
    have hD : ¬(p:ℤ) ∣ b p-1 := by
      rcases h with rfl|rfl|rfl|rfl|rfl
      all_goals norm_num [b, b_thirty_one]
    exact ⟨fun h => False.elim (hN h),fun h => False.elim (hD h)⟩
  · push Not at h
    obtain ⟨h2,h3,h5,h11,h31⟩ := h
    exact (rep_iff_criterion hp h2 h5 h11).trans
      (congruence_iff_criterion hp h2 h3 h5 h11 h31).symm

end A033235

theorem OMA.solution : type_of% @OMA.S_oeis_a033235.main := by
  exact A033235.exact_result
