import OMAStatements.S_mo_384366

open OMA.S_mo_384366

private def disc (f : Form) := 4*f.1*f.2.2 - f.2.1^2

private theorem disc_same {f g : Form} (h : proper f g) : disc f = disc g := by
  obtain ⟨p,q,r,s,hd,h1,h2,h3⟩ := h
  unfold disc
  rw [h1,h2,h3]
  unfold value
  linear_combination -(4*f.1*f.2.2-f.2.1^2)*(p*s-q*r+1)*hd

private def modValue (n : ℕ) [NeZero n] (f : Form) (x y : ZMod n) : ZMod n :=
  (f.1 : ZMod n)*x^2 + (f.2.1 : ZMod n)*x*y + (f.2.2 : ZMod n)*y^2

private theorem eliminate {a m c d : ℤ} {f : Form} {n : ℕ} [NeZero n] {R : List (ZMod n)}
    (hr : ∀ x y, modValue n f x y ∈ R)
    (h : ∀ a ∈ R, a*(c : ZMod n) ∈ R → ∀ m : ZMod n, 4*a^2 ≠ m^2*(c : ZMod n)+(d : ZMod n))
    (hval : ∃ x y, a = value f x y) (hval' : ∃ x y, a*c = value f x y)
    (he : 4*a^2 = m^2*c+d) : False := by
  obtain ⟨x,y,ha⟩ := hval
  obtain ⟨u,v,hac⟩ := hval'
  have mem (x y : ℤ) : ((value f x y : ℤ) : ZMod n) ∈ R := by
    simpa [modValue, value] using hr (x : ZMod n) (y : ZMod n)
  have h' := h (a : ZMod n) (ha ▸ mem x y) (by simpa using (hac ▸ mem u v : ((a*c : ℤ) : ZMod n) ∈ R)) (m : ZMod n)
  exact h' (by exact_mod_cast congrArg (fun t : ℤ => (t : ZMod n)) he)

private theorem pell_residue (a : ℤ) (h : (2*a)%3=2) : (a : ZMod 3) = 1 := by
  have he : (2 : ZMod 3) * (a : ZMod 3) = 2 := by
    have eq : ((2*a : ℤ) : ZMod 3) = ((2:ℤ) : ZMod 3) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr (show (2*a)%3 = (2:ℤ)%3 from h)
    simpa using eq
  exact (by decide : ∀ u : ZMod 3, 2*u=2 → u=1) _ he

private theorem pell14 (n : ℕ) (X : ℤ) (hx : 0 < X)
    (he : X^2-390*(n : ℤ)^2=4) : X % 3 = 2 := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : n < 8
    · interval_cases n
      · norm_num at he
        have lo : (2 : ℤ) ≤ X := by nlinarith
        have hi : X ≤ (2 : ℤ) := by nlinarith
        omega
      · norm_num at he
        by_cases small : X ≤ 19
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 19-X by omega) (show (0:ℤ) ≤ 19+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-20 by omega) (show (0:ℤ) ≤ X+20 by omega)]
      · norm_num at he
        by_cases small : X ≤ 39
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 39-X by omega) (show (0:ℤ) ≤ 39+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-40 by omega) (show (0:ℤ) ≤ X+40 by omega)]
      · norm_num at he
        by_cases small : X ≤ 59
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 59-X by omega) (show (0:ℤ) ≤ 59+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-60 by omega) (show (0:ℤ) ≤ X+60 by omega)]
      · norm_num at he
        by_cases small : X ≤ 79
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 79-X by omega) (show (0:ℤ) ≤ 79+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-80 by omega) (show (0:ℤ) ≤ X+80 by omega)]
      · norm_num at he
        by_cases small : X ≤ 98
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 98-X by omega) (show (0:ℤ) ≤ 98+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-99 by omega) (show (0:ℤ) ≤ X+99 by omega)]
      · norm_num at he
        by_cases small : X ≤ 118
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 118-X by omega) (show (0:ℤ) ≤ 118+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-119 by omega) (show (0:ℤ) ≤ X+119 by omega)]
      · norm_num at he
        by_cases small : X ≤ 138
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 138-X by omega) (show (0:ℤ) ≤ 138+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-139 by omega) (show (0:ℤ) ≤ X+139 by omega)]
    · let Y : ℤ := n
      let Z := 79*Y-4*X
      let W := 79*X-1560*Y
      have hy : 8 ≤ Y := by dsimp [Y]; omega
      change X^2 - 390*Y^2 = 4 at he
      have hz : 0 ≤ Z := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_pos (show 0 < 4*X-79*Y by omega) (show 0 < 4*X+79*Y by omega), mul_nonneg (show 0 ≤ Y-8 by omega) (show 0 ≤ Y+8 by omega)]
      have hzlt : Z < Y := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ (79-1)*Y-4*X by linarith) (show 0 ≤ (79-1)*Y+4*X by linarith)]
      have hw : 0 < W := by
        dsimp [W]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ 1560*Y-79*X by linarith) (show 0 ≤ 1560*Y+79*X by linarith)]
      have he' : W^2 - 390*Z^2 = 4 := by dsimp [W,Z]; linear_combination he
      have hh := ih Z.toNat (by dsimp [Y] at hzlt; omega) W hw (by simpa [Int.toNat_of_nonneg hz] using he')
      dsimp [W] at hh
      omega

private def vals14_3 : List (ZMod 3) := [0,2]
private theorem repr14_3 : ∀ x y, modValue 3 (14,8,29) x y ∈ vals14_3 := by decide
private def vals14_4 : List (ZMod 4) := [0,1,2,3]
private theorem repr14_4 : ∀ x y, modValue 4 (14,8,29) x y ∈ vals14_4 := by decide
private def vals14_5 : List (ZMod 5) := [0,1,4]
private theorem repr14_5 : ∀ x y, modValue 5 (14,8,29) x y ∈ vals14_5 := by decide
private def vals14_9 : List (ZMod 9) := [0,2,5,6,8]
private theorem repr14_9 : ∀ x y, modValue 9 (14,8,29) x y ∈ vals14_9 := by decide
private def vals14_13 : List (ZMod 13) := [0,1,3,4,9,10,12]
private theorem repr14_13 : ∀ x y, modValue 13 (14,8,29) x y ∈ vals14_13 := by decide
private def vals14_16 : List (ZMod 16) := [0,2,3,4,5,8,11,12,13,14]
private theorem repr14_16 : ∀ x y, modValue 16 (14,8,29) x y ∈ vals14_16 := by decide
private theorem obs14_1 : ∀ a ∈ vals14_16, a*1 ∈ vals14_16 → ∀ m : ZMod 16, 4*a^2 ≠ m^2*1+1560 := by decide
private theorem obs14_3 : ∀ a ∈ vals14_16, a*3 ∈ vals14_16 → ∀ m : ZMod 16, 4*a^2 ≠ m^2*3+520 := by decide
private theorem obs14_2 : ∀ a ∈ vals14_9, a*2 ∈ vals14_9 → ∀ m : ZMod 9, 4*a^2 ≠ m^2*2+780 := by decide
private theorem obs14_26 : ∀ a ∈ vals14_9, a*26 ∈ vals14_9 → ∀ m : ZMod 9, 4*a^2 ≠ m^2*26+60 := by decide
private theorem obs14_65 : ∀ a ∈ vals14_9, a*65 ∈ vals14_9 → ∀ m : ZMod 9, 4*a^2 ≠ m^2*65+24 := by decide
private theorem obs14_4 : ∀ a ∈ vals14_4, a*4 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*4+390 := by decide
private theorem obs14_8 : ∀ a ∈ vals14_4, a*8 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*8+195 := by decide
private theorem obs14_12 : ∀ a ∈ vals14_4, a*12 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*12+130 := by decide
private theorem obs14_20 : ∀ a ∈ vals14_4, a*20 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*20+78 := by decide
private theorem obs14_40 : ∀ a ∈ vals14_4, a*40 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*40+39 := by decide
private theorem obs14_52 : ∀ a ∈ vals14_4, a*52 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*52+30 := by decide
private theorem obs14_104 : ∀ a ∈ vals14_4, a*104 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*104+15 := by decide
private theorem obs14_120 : ∀ a ∈ vals14_4, a*120 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*120+13 := by decide
private theorem obs14_156 : ∀ a ∈ vals14_4, a*156 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*156+10 := by decide
private theorem obs14_260 : ∀ a ∈ vals14_4, a*260 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*260+6 := by decide
private theorem obs14_520 : ∀ a ∈ vals14_4, a*520 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*520+3 := by decide
private theorem obs14_1560 : ∀ a ∈ vals14_4, a*1560 ∈ vals14_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*1560+1 := by decide
private theorem obs14_5 : ∀ a ∈ vals14_5, a*5 ∈ vals14_5 → ∀ m : ZMod 5, 4*a^2 ≠ m^2*5+312 := by decide
private theorem obs14_10 : ∀ a ∈ vals14_5, a*10 ∈ vals14_5 → ∀ m : ZMod 5, 4*a^2 ≠ m^2*10+156 := by decide
private theorem obs14_30 : ∀ a ∈ vals14_5, a*30 ∈ vals14_5 → ∀ m : ZMod 5, 4*a^2 ≠ m^2*30+52 := by decide
private theorem obs14_130 : ∀ a ∈ vals14_5, a*130 ∈ vals14_5 → ∀ m : ZMod 5, 4*a^2 ≠ m^2*130+12 := by decide
private theorem obs14_6 : ∀ a ∈ vals14_3, a*6 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*6+260 := by decide
private theorem obs14_15 : ∀ a ∈ vals14_3, a*15 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*15+104 := by decide
private theorem obs14_24 : ∀ a ∈ vals14_3, a*24 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*24+65 := by decide
private theorem obs14_60 : ∀ a ∈ vals14_3, a*60 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*60+26 := by decide
private theorem obs14_78 : ∀ a ∈ vals14_3, a*78 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*78+20 := by decide
private theorem obs14_195 : ∀ a ∈ vals14_3, a*195 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*195+8 := by decide
private theorem obs14_312 : ∀ a ∈ vals14_3, a*312 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*312+5 := by decide
private theorem obs14_780 : ∀ a ∈ vals14_3, a*780 ∈ vals14_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*780+2 := by decide
private theorem obs14_13 : ∀ a ∈ vals14_13, a*13 ∈ vals14_13 → ∀ m : ZMod 13, 4*a^2 ≠ m^2*13+120 := by decide
private theorem obs14_39 : ∀ a ∈ vals14_13, a*39 ∈ vals14_13 → ∀ m : ZMod 13, 4*a^2 ≠ m^2*39+40 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem not_nice14 : ¬ nice (14,8,29) := by
  rintro ⟨a,m,c,he⟩
  have hd := disc_same he
  change 4*14*29-8^2 = 4*a*(a*c)-(m*c)^2 at hd
  obtain ⟨p,q,r,s,hdet,hp,_,hq⟩ := he
  have hval : ∃ x y, a = value (14,8,29) x y := ⟨p,r,hp⟩
  have hval' : ∃ x y, a*c = value (14,8,29) x y := ⟨q,s,hq⟩
  change a = 14*p^2+8*p*r+29*r^2 at hp
  change a*c = 14*q^2+8*q*s+29*s^2 at hq
  have ha : 0 < a := by
    by_contra! h
    have hs : p ≠ 0 ∨ r ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (p+r),sq_nonneg p,sq_nonneg r,sq_pos_of_ne_zero hn]
  have hc : 0 < c := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos ha.le h
    have hs : q ≠ 0 ∨ s ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (q+s),sq_nonneg q,sq_nonneg s,sq_pos_of_ne_zero hn]
  let d := 4*a^2-m^2*c
  have heq : 4*a^2 = m^2*c+d := by dsimp [d]; ring
  have prod : c*d = 1560 := by dsimp [d]; nlinarith only [hd]
  have dpos : 0 < d := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  have dv : c.toNat ∣ 1560 := by
    refine ⟨d.toNat, ?_⟩
    exact_mod_cast (show (1560 : ℤ) = (c.toNat : ℤ) * (d.toNat : ℤ) by simpa [Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg dpos.le] using prod.symm)
  have hdiv : c.toNat ∈ (1560 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dv, by decide⟩
  rw [show (1560 : ℕ).divisors = {1,2,3,4,5,6,8,10,12,13,15,20,24,26,30,39,40,52,60,65,78,104,120,130,156,195,260,312,390,520,780,1560} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ec : c = 1 := by omega
    subst c
    have ed : d = 1560 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_16 obs14_1 hval hval' heq
  · have ec : c = 2 := by omega
    subst c
    have ed : d = 780 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_9 obs14_2 hval hval' heq
  · have ec : c = 3 := by omega
    subst c
    have ed : d = 520 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_16 obs14_3 hval hval' heq
  · have ec : c = 4 := by omega
    subst c
    have ed : d = 390 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_4 hval hval' heq
  · have ec : c = 5 := by omega
    subst c
    have ed : d = 312 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_5 obs14_5 hval hval' heq
  · have ec : c = 6 := by omega
    subst c
    have ed : d = 260 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_6 hval hval' heq
  · have ec : c = 8 := by omega
    subst c
    have ed : d = 195 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_8 hval hval' heq
  · have ec : c = 10 := by omega
    subst c
    have ed : d = 156 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_5 obs14_10 hval hval' heq
  · have ec : c = 12 := by omega
    subst c
    have ed : d = 130 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_12 hval hval' heq
  · have ec : c = 13 := by omega
    subst c
    have ed : d = 120 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_13 obs14_13 hval hval' heq
  · have ec : c = 15 := by omega
    subst c
    have ed : d = 104 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_15 hval hval' heq
  · have ec : c = 20 := by omega
    subst c
    have ed : d = 78 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_20 hval hval' heq
  · have ec : c = 24 := by omega
    subst c
    have ed : d = 65 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_24 hval hval' heq
  · have ec : c = 26 := by omega
    subst c
    have ed : d = 60 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_9 obs14_26 hval hval' heq
  · have ec : c = 30 := by omega
    subst c
    have ed : d = 52 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_5 obs14_30 hval hval' heq
  · have ec : c = 39 := by omega
    subst c
    have ed : d = 40 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_13 obs14_39 hval hval' heq
  · have ec : c = 40 := by omega
    subst c
    have ed : d = 39 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_40 hval hval' heq
  · have ec : c = 52 := by omega
    subst c
    have ed : d = 30 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_52 hval hval' heq
  · have ec : c = 60 := by omega
    subst c
    have ed : d = 26 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_60 hval hval' heq
  · have ec : c = 65 := by omega
    subst c
    have ed : d = 24 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_9 obs14_65 hval hval' heq
  · have ec : c = 78 := by omega
    subst c
    have ed : d = 20 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_78 hval hval' heq
  · have ec : c = 104 := by omega
    subst c
    have ed : d = 15 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_104 hval hval' heq
  · have ec : c = 120 := by omega
    subst c
    have ed : d = 13 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_120 hval hval' heq
  · have ec : c = 130 := by omega
    subst c
    have ed : d = 12 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_5 obs14_130 hval hval' heq
  · have ec : c = 156 := by omega
    subst c
    have ed : d = 10 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_156 hval hval' heq
  · have ec : c = 195 := by omega
    subst c
    have ed : d = 8 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_195 hval hval' heq
  · have ec : c = 260 := by omega
    subst c
    have ed : d = 6 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_260 hval hval' heq
  · have ec : c = 312 := by omega
    subst c
    have ed : d = 5 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_312 hval hval' heq
  · have ec : c = 390 := by omega
    subst c
    have ed : d = 4 := by linarith only [prod]
    rw [ed] at heq
    have h := pell14 m.natAbs (2*a) (by omega) (by rw [Int.natCast_natAbs, sq_abs]; nlinarith only [heq])
    have hm : ((a : ℤ) : ZMod 3) ≠ 1 := by
      have v : ((value (14,8,29) p r : ℤ) : ZMod 3) ∈ vals14_3 := by
        simpa [value, modValue] using repr14_3 (p : ZMod 3) (r : ZMod 3)
      have ha' : a = value (14,8,29) p r := hp
      rw [← ha'] at v
      intro bad
      rw [bad] at v
      exact (by decide : (1 : ZMod 3) ∉ vals14_3) v
    apply hm
    exact pell_residue a h
  · have ec : c = 520 := by omega
    subst c
    have ed : d = 3 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_520 hval hval' heq
  · have ec : c = 780 := by omega
    subst c
    have ed : d = 2 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_3 obs14_780 hval hval' heq
  · have ec : c = 1560 := by omega
    subst c
    have ed : d = 1 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr14_4 obs14_1560 hval hval' heq
private theorem pell9 (n : ℕ) (X : ℤ) (hx : 0 < X)
    (he : X^2-90*(n : ℤ)^2=4) : X % 3 = 2 := by
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n
      · norm_num at he
        have lo : (2 : ℤ) ≤ X := by nlinarith
        have hi : X ≤ (2 : ℤ) := by nlinarith
        omega
      · norm_num at he
        by_cases small : X ≤ 9
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 9-X by omega) (show (0:ℤ) ≤ 9+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-10 by omega) (show (0:ℤ) ≤ X+10 by omega)]
      · norm_num at he
        by_cases small : X ≤ 19
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 19-X by omega) (show (0:ℤ) ≤ 19+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-20 by omega) (show (0:ℤ) ≤ X+20 by omega)]
      · norm_num at he
        by_cases small : X ≤ 28
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ 28-X by omega) (show (0:ℤ) ≤ 28+X by omega)]
        · nlinarith [mul_nonneg (show (0:ℤ) ≤ X-29 by omega) (show (0:ℤ) ≤ X+29 by omega)]
    · let Y : ℤ := n
      let Z := 19*Y-2*X
      let W := 19*X-180*Y
      have hy : 4 ≤ Y := by dsimp [Y]; omega
      change X^2 - 90*Y^2 = 4 at he
      have hz : 0 ≤ Z := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_pos (show 0 < 2*X-19*Y by omega) (show 0 < 2*X+19*Y by omega), mul_nonneg (show 0 ≤ Y-4 by omega) (show 0 ≤ Y+4 by omega)]
      have hzlt : Z < Y := by
        dsimp [Z]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ (19-1)*Y-2*X by linarith) (show 0 ≤ (19-1)*Y+2*X by linarith)]
      have hw : 0 < W := by
        dsimp [W]
        by_contra! contra
        nlinarith [mul_nonneg (show 0 ≤ 180*Y-19*X by linarith) (show 0 ≤ 180*Y+19*X by linarith)]
      have he' : W^2 - 90*Z^2 = 4 := by dsimp [W,Z]; linear_combination he
      have hh := ih Z.toNat (by dsimp [Y] at hzlt; omega) W hw (by simpa [Int.toNat_of_nonneg hz] using he')
      dsimp [W] at hh
      omega

private def vals9_3 : List (ZMod 3) := [0,2]
private theorem repr9_3 : ∀ x y, modValue 3 (9,6,11) x y ∈ vals9_3 := by decide
private def vals9_4 : List (ZMod 4) := [0,1,2,3]
private theorem repr9_4 : ∀ x y, modValue 4 (9,6,11) x y ∈ vals9_4 := by decide
private def vals9_5 : List (ZMod 5) := [0,1,4]
private theorem repr9_5 : ∀ x y, modValue 5 (9,6,11) x y ∈ vals9_5 := by decide
private def vals9_9 : List (ZMod 9) := [0,2,5,8]
private theorem repr9_9 : ∀ x y, modValue 9 (9,6,11) x y ∈ vals9_9 := by decide
private def vals9_16 : List (ZMod 16) := [0,1,3,4,8,9,10,11,12,14]
private theorem repr9_16 : ∀ x y, modValue 16 (9,6,11) x y ∈ vals9_16 := by decide
private theorem obs9_1 : ∀ a ∈ vals9_16, a*1 ∈ vals9_16 → ∀ m : ZMod 16, 4*a^2 ≠ m^2*1+360 := by decide
private theorem obs9_2 : ∀ a ∈ vals9_16, a*2 ∈ vals9_16 → ∀ m : ZMod 16, 4*a^2 ≠ m^2*2+180 := by decide
private theorem obs9_9 : ∀ a ∈ vals9_16, a*9 ∈ vals9_16 → ∀ m : ZMod 16, 4*a^2 ≠ m^2*9+40 := by decide
private theorem obs9_3 : ∀ a ∈ vals9_9, a*3 ∈ vals9_9 → ∀ m : ZMod 9, 4*a^2 ≠ m^2*3+120 := by decide
private theorem obs9_6 : ∀ a ∈ vals9_9, a*6 ∈ vals9_9 → ∀ m : ZMod 9, 4*a^2 ≠ m^2*6+60 := by decide
private theorem obs9_15 : ∀ a ∈ vals9_9, a*15 ∈ vals9_9 → ∀ m : ZMod 9, 4*a^2 ≠ m^2*15+24 := by decide
private theorem obs9_4 : ∀ a ∈ vals9_4, a*4 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*4+90 := by decide
private theorem obs9_8 : ∀ a ∈ vals9_4, a*8 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*8+45 := by decide
private theorem obs9_12 : ∀ a ∈ vals9_4, a*12 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*12+30 := by decide
private theorem obs9_20 : ∀ a ∈ vals9_4, a*20 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*20+18 := by decide
private theorem obs9_24 : ∀ a ∈ vals9_4, a*24 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*24+15 := by decide
private theorem obs9_36 : ∀ a ∈ vals9_4, a*36 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*36+10 := by decide
private theorem obs9_40 : ∀ a ∈ vals9_4, a*40 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*40+9 := by decide
private theorem obs9_60 : ∀ a ∈ vals9_4, a*60 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*60+6 := by decide
private theorem obs9_120 : ∀ a ∈ vals9_4, a*120 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*120+3 := by decide
private theorem obs9_360 : ∀ a ∈ vals9_4, a*360 ∈ vals9_4 → ∀ m : ZMod 4, 4*a^2 ≠ m^2*360+1 := by decide
private theorem obs9_5 : ∀ a ∈ vals9_5, a*5 ∈ vals9_5 → ∀ m : ZMod 5, 4*a^2 ≠ m^2*5+72 := by decide
private theorem obs9_10 : ∀ a ∈ vals9_5, a*10 ∈ vals9_5 → ∀ m : ZMod 5, 4*a^2 ≠ m^2*10+36 := by decide
private theorem obs9_30 : ∀ a ∈ vals9_5, a*30 ∈ vals9_5 → ∀ m : ZMod 5, 4*a^2 ≠ m^2*30+12 := by decide
private theorem obs9_18 : ∀ a ∈ vals9_3, a*18 ∈ vals9_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*18+20 := by decide
private theorem obs9_45 : ∀ a ∈ vals9_3, a*45 ∈ vals9_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*45+8 := by decide
private theorem obs9_72 : ∀ a ∈ vals9_3, a*72 ∈ vals9_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*72+5 := by decide
private theorem obs9_180 : ∀ a ∈ vals9_3, a*180 ∈ vals9_3 → ∀ m : ZMod 3, 4*a^2 ≠ m^2*180+2 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private theorem not_nice9 : ¬ nice (9,6,11) := by
  rintro ⟨a,m,c,he⟩
  have hd := disc_same he
  change 4*9*11-6^2 = 4*a*(a*c)-(m*c)^2 at hd
  obtain ⟨p,q,r,s,hdet,hp,_,hq⟩ := he
  have hval : ∃ x y, a = value (9,6,11) x y := ⟨p,r,hp⟩
  have hval' : ∃ x y, a*c = value (9,6,11) x y := ⟨q,s,hq⟩
  change a = 9*p^2+6*p*r+11*r^2 at hp
  change a*c = 9*q^2+6*q*s+11*s^2 at hq
  have ha : 0 < a := by
    by_contra! h
    have hs : p ≠ 0 ∨ r ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (p+r),sq_nonneg p,sq_nonneg r,sq_pos_of_ne_zero hn]
  have hc : 0 < c := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos ha.le h
    have hs : q ≠ 0 ∨ s ≠ 0 := by by_contra! e; simp [e.1,e.2] at hdet
    rcases hs with hn | hn <;> nlinarith [sq_nonneg (q+s),sq_nonneg q,sq_nonneg s,sq_pos_of_ne_zero hn]
  let d := 4*a^2-m^2*c
  have heq : 4*a^2 = m^2*c+d := by dsimp [d]; ring
  have prod : c*d = 360 := by dsimp [d]; nlinarith only [hd]
  have dpos : 0 < d := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  have dv : c.toNat ∣ 360 := by
    refine ⟨d.toNat, ?_⟩
    exact_mod_cast (show (360 : ℤ) = (c.toNat : ℤ) * (d.toNat : ℤ) by simpa [Int.toNat_of_nonneg hc.le,Int.toNat_of_nonneg dpos.le] using prod.symm)
  have hdiv : c.toNat ∈ (360 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dv, by decide⟩
  rw [show (360 : ℕ).divisors = {1,2,3,4,5,6,8,9,10,12,15,18,20,24,30,36,40,45,60,72,90,120,180,360} by decide] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  rcases hdiv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ec : c = 1 := by omega
    subst c
    have ed : d = 360 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_16 obs9_1 hval hval' heq
  · have ec : c = 2 := by omega
    subst c
    have ed : d = 180 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_16 obs9_2 hval hval' heq
  · have ec : c = 3 := by omega
    subst c
    have ed : d = 120 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_9 obs9_3 hval hval' heq
  · have ec : c = 4 := by omega
    subst c
    have ed : d = 90 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_4 hval hval' heq
  · have ec : c = 5 := by omega
    subst c
    have ed : d = 72 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_5 obs9_5 hval hval' heq
  · have ec : c = 6 := by omega
    subst c
    have ed : d = 60 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_9 obs9_6 hval hval' heq
  · have ec : c = 8 := by omega
    subst c
    have ed : d = 45 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_8 hval hval' heq
  · have ec : c = 9 := by omega
    subst c
    have ed : d = 40 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_16 obs9_9 hval hval' heq
  · have ec : c = 10 := by omega
    subst c
    have ed : d = 36 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_5 obs9_10 hval hval' heq
  · have ec : c = 12 := by omega
    subst c
    have ed : d = 30 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_12 hval hval' heq
  · have ec : c = 15 := by omega
    subst c
    have ed : d = 24 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_9 obs9_15 hval hval' heq
  · have ec : c = 18 := by omega
    subst c
    have ed : d = 20 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_3 obs9_18 hval hval' heq
  · have ec : c = 20 := by omega
    subst c
    have ed : d = 18 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_20 hval hval' heq
  · have ec : c = 24 := by omega
    subst c
    have ed : d = 15 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_24 hval hval' heq
  · have ec : c = 30 := by omega
    subst c
    have ed : d = 12 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_5 obs9_30 hval hval' heq
  · have ec : c = 36 := by omega
    subst c
    have ed : d = 10 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_36 hval hval' heq
  · have ec : c = 40 := by omega
    subst c
    have ed : d = 9 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_40 hval hval' heq
  · have ec : c = 45 := by omega
    subst c
    have ed : d = 8 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_3 obs9_45 hval hval' heq
  · have ec : c = 60 := by omega
    subst c
    have ed : d = 6 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_60 hval hval' heq
  · have ec : c = 72 := by omega
    subst c
    have ed : d = 5 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_3 obs9_72 hval hval' heq
  · have ec : c = 90 := by omega
    subst c
    have ed : d = 4 := by linarith only [prod]
    rw [ed] at heq
    have h := pell9 m.natAbs (2*a) (by omega) (by rw [Int.natCast_natAbs, sq_abs]; nlinarith only [heq])
    have hm : ((a : ℤ) : ZMod 3) ≠ 1 := by
      have v : ((value (9,6,11) p r : ℤ) : ZMod 3) ∈ vals9_3 := by
        simpa [value, modValue] using repr9_3 (p : ZMod 3) (r : ZMod 3)
      have ha' : a = value (9,6,11) p r := hp
      rw [← ha'] at v
      intro bad
      rw [bad] at v
      exact (by decide : (1 : ZMod 3) ∉ vals9_3) v
    apply hm
    exact pell_residue a h
  · have ec : c = 120 := by omega
    subst c
    have ed : d = 3 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_120 hval hval' heq
  · have ec : c = 180 := by omega
    subst c
    have ed : d = 2 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_3 obs9_180 hval hval' heq
  · have ec : c = 360 := by omega
    subst c
    have ed : d = 1 := by linarith only [prod]
    rw [ed] at heq
    exact eliminate repr9_4 obs9_360 hval hval' heq


private theorem four14 : orderFour (14,8,29) := by
  refine ⟨29, 514, 79, ⟨195, -11, by norm_num⟩,
    ⟨0,-1,1,9, by norm_num [value]⟩,
    ⟨13,-4,-42,13, by norm_num [value]⟩, ?_⟩
  rintro ⟨x,y,h⟩
  let X := (7 : ℤ)*x+(2)*y
  let Y := (3 : ℤ)*x+(1)*y
  have eq : 10*X^2+39*Y^2=1 := by
    dsimp [X,Y]
    change (29:ℤ)^2*x^2+(514:ℤ)*x*y+79*y^2=1 at h
    linear_combination h
  by_cases hn : X = 0
  · rw [hn] at eq
    omega
  · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg Y]


private theorem four9 : orderFour (9,6,11) := by
  refine ⟨11, -94, 19, ⟨-17, -2, by norm_num⟩,
    ⟨0,-1,1,-4, by norm_num [value]⟩,
    ⟨5,2,12,5, by norm_num [value]⟩, ?_⟩
  rintro ⟨x,y,h⟩
  let X := (3 : ℤ)*x+(-1)*y
  let Y := (-2 : ℤ)*x+(1)*y
  have eq : 9*X^2+10*Y^2=1 := by
    dsimp [X,Y]
    change (11:ℤ)^2*x^2+(-94:ℤ)*x*y+19*y^2=1 at h
    linear_combination h
  by_cases hn : X = 0
  · rw [hn] at eq
    omega
  · nlinarith [sq_pos_of_ne_zero hn,sq_nonneg Y]

theorem OMA.solution : type_of% @OMA.S_mo_384366.main := by
  refine ⟨four14, not_nice14, (9,6,11), ?_, four9, ?_, not_nice9⟩
  · intro x y h
    change 0 < 9*x^2+6*x*y+11*y^2
    rcases h with h | h <;> nlinarith [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y, sq_pos_of_ne_zero h]
  intro he
  have hd := disc_same he
  norm_num [disc] at hd
