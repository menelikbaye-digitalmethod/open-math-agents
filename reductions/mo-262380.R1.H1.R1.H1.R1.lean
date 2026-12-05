import OMAReductions.R_mo_262380_R1_H1_R1
import Mathlib

/-!
# Truncated mock-theta polynomials near the end of an odd period

Credit: @i-qedaudit. Uses @IbnouT's pentagonal endpoint identity, described
in note #1120529, to motivate the translated coefficient statement H4.
Notes #1204031 and #1205377 give proofs of the two endpoint and translation
lemmas below. The prime effect comes from counting pentagonal residues and
intersecting two translates of the quadratic residues. The original
square-divisor condition is retained for the interior cases.

For a fixed gap r+1, the remaining prime checks stop at
12 r! 2^(r+1)+40. For gaps two and three, shorter periods 4 and 8
give finite lists, discharged by explicit pentagonal coefficients.
-/

namespace OMA.R_mo_262380_R1_H1_R1_H1_R1
open Finset Polynomial

/-- The last row at an odd cyclotomic order, after multiplying by X. -/
theorem last_row (k : ℕ) (hu : Odd (k+1)) :
    cyclotomic (k+1) (ZMod 2) ∣
      X*(∏ j ∈ Icc 1 k, (X : (ZMod 2)[X])*(1+X^j)^2)-1 := by
  let z : ℂ := Complex.exp (2*Real.pi*Complex.I/(k+1:ℕ))
  have hz : IsPrimitiveRoot z (k+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  let F : ℤ[X] := X*(∏ j ∈ Icc 1 k, (X : ℤ[X])*(1-X^j)^2)-C ((k+1:ℕ):ℤ)^2
  have prod : ∏ j ∈ Icc 1 k, (1-z^j) = (k+1:ℕ) := by
    have sets : Icc 1 k = Ico 1 (k+1) := by ext i; simp only [mem_Icc,mem_Ico]; omega
    rw [sets,prod_Ico_eq_prod_range]
    simpa [Nat.add_comm] using hz.prod_one_sub_pow_eq_order
  have div : cyclotomic (k+1) ℤ ∣ F := by
    rw [cyclotomic_eq_minpoly hz (by omega)]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by omega))
    have hC : aeval z (C ((k+1:ℕ):ℤ)) = ((k+1:ℕ):ℂ) := by rw [aeval_C]; simp
    simp only [F,map_sub,map_mul,map_pow,map_one,map_prod,aeval_X,hC]
    rw [prod_mul_distrib,prod_const,Nat.card_Icc,show k+1-1=k by omega,Finset.prod_pow,prod]
    rw [←mul_assoc,←pow_succ',hz.pow_eq_one,one_mul]
    simp
  have cast1 : ((k+1:ℕ):ZMod 2)=1 := by
    exact (ZMod.natCast_eq_natCast_iff (k+1) 1 2).2 (Nat.odd_iff.1 hu)
  have rc : (Int.castRingHom (ZMod 2)) ((k+1:ℕ):ℤ) = 1 := by simpa only [map_natCast] using cast1
  have mapped := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) div
  simp only [F,map_cyclotomic_int,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_prod,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_pow,Polynomial.map_C,
    rc,map_one,one_pow,CharTwo.sub_eq_add] at mapped
  simpa only [CharTwo.sub_eq_add] using mapped

theorem prefix_forces_constant {u : ℕ} (hu : Odd u)
    (hp : cyclotomic u (ZMod 2) ∣ (∑ n ∈ range (u-1), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)) :
    cyclotomic u (ZMod 2) ∣ X*(∑ n ∈ range (u), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)-1 := by
  have hpos : 0 < u := by obtain ⟨j,rfl⟩ := hu; omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  change cyclotomic (k+1) (ZMod 2) ∣ (∑ n ∈ range (k), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2) at hp
  have h := dvd_add (dvd_mul_of_dvd_right hp (X : (ZMod 2)[X])) (last_row k hu)
  simpa [sum_range_succ,mul_add,add_sub_assoc] using h


theorem pent_twins {p M a b : ℕ} (P : ℕ → ℕ) (dbl : ∀ a, 2*P a=a*(3*a+1)) (hp : p.Prime) (hp3 : 3 < p) (hm : p ∣ 3*M+1)
    (e : (P a : ZMod p) = P b) :
    (a : ZMod p) = b ∨ (a : ZMod p)+b = M := by
  let : Fact p.Prime := ⟨hp⟩
  have castP (z : ℕ) : 2*(P z : ZMod p) = z*(3*z+1) := by
    have h := congrArg (fun k : ℕ => (k : ZMod p)) (dbl z)
    simpa using h
  have E : ((a:ZMod p)-b)*(3*((a:ZMod p)+b)+1)=0 := by
    linear_combination -castP a + castP b + 2*e
  rcases mul_eq_zero.1 E with he | he
  · exact Or.inl (sub_eq_zero.1 he)
  · have hM := (ZMod.natCast_eq_zero_iff _ _).2 hm
    push_cast at hM
    have e3 : (3 : ZMod p) ≠ 0 := by
      intro z
      have d : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using z)
      have := Nat.le_of_dvd (by decide : 0<3) d
      omega
    exact Or.inr (mul_left_cancel₀ e3 (show 3*((a:ZMod p)+b)=3*M by linear_combination he-hM))

private theorem sum_wrap {p M a b : ℕ} (ha : a<p) (hb : b<p) (hm : M<p)
    (e : (a : ZMod p)+b=M) : a+b=M ∨ a+b=M+p := by
  have eh := (ZMod.natCast_eq_natCast_iff (a+b) M p).1 (by simpa using e)
  change (a+b)%p=M%p at eh
  rw [Nat.mod_eq_of_lt hm] at eh
  by_cases hs : a+b<p
  · exact Or.inl ((Nat.mod_eq_of_lt hs).symm.trans eh)
  · have er : (a+b-p)%p=M := by
      calc _ = ((a+b-p)+p)%p := (Nat.add_mod_right _ _).symm
           _ = (a+b)%p := by congr 1; omega
           _ = M := eh
    rw [Nat.mod_eq_of_lt (by omega)] at er
    omega

private theorem count_slice {p M N : ℕ} [NeZero p]
    (P : ℕ → ℕ) (dbl : ∀ a, 2*P a=a*(3*a+1))
    (B : ZMod p → ZMod 2)
    (binary : ∀ h, B h=∑ a ∈ range p,
      if a%2=(p-1)/2%2 ∧ (P a : ZMod p)=h then 1 else 0)
    (S : Finset (ZMod p)) (memS : ∀ h, h∈S ↔ B h=1)
    (hp : p.Prime) (hp3 : 3<p)
    (hM : M<p) (hd : p ∣ 3*M+1) (f : ℕ → ℕ) (inj : Function.Injective f)
    (hf : ∀ i<N, f i<p ∧ f i%2=(p-1)/2%2)
    (skip : ∀ i<N, ∀ a<p, a%2=(p-1)/2%2 → f i+a≠M ∧ f i+a≠M+p) :
    N ≤ S.card := by
  classical
  have uniq (i : ℕ) (hi : i<N) (a : ℕ) (ha : a<p) (par : a%2=(p-1)/2%2)
      (eq : (P (f i) : ZMod p) = P a) : f i=a := by
    rcases pent_twins P dbl hp hp3 hd eq with h | h
    · simpa [Nat.ModEq,Nat.mod_eq_of_lt (hf i hi).1,Nat.mod_eq_of_lt ha] using
        (ZMod.natCast_eq_natCast_iff _ _ _).1 h
    · rcases sum_wrap (hf i hi).1 ha hM h with u | u
      · exact ((skip i hi a ha par).1 u).elim
      · exact ((skip i hi a ha par).2 u).elim
  have bound := card_le_card_of_injOn (s:=range N) (t:=S) (fun i => (P (f i) : ZMod p)) (by
    intro i hi
    have ih := mem_range.mp hi
    change (P (f i) : ZMod p) ∈ S
    rw [memS,binary]
    rw [sum_eq_single (f i)]
    · simp [(hf i ih).2]
    · intro a ha ne
      apply if_neg
      rintro ⟨par,eq⟩
      exact ne (uniq i ih a (mem_range.mp ha) par eq.symm).symm
    · simp [(hf i ih).1]) (by
      intro i hi j hj eq
      exact inj (uniq i (mem_range.mp hi) (f j) (hf j (mem_range.mp hj)).1 (hf j (mem_range.mp hj)).2 eq))
  simpa using bound

theorem support_lower {p : ℕ} [NeZero p]
    (P : ℕ → ℕ) (dbl : ∀ a, 2*P a=a*(3*a+1))
    (B : ZMod p → ZMod 2)
    (binary : ∀ h, B h=∑ a ∈ range p,
      if a%2=(p-1)/2%2 ∧ (P a : ZMod p)=h then 1 else 0)
    (S : Finset (ZMod p)) (memS : ∀ h, h∈S ↔ B h=1)
    (hp : p.Prime) (hp3 : 3<p) :
    p-1 ≤ 3*S.card := by
  have oddp := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := oddp
  have n3 : ¬3 ∣ p := fun h => hp3.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h)
  let w := p/6
  have hres : p=6*w+1 ∨ p=6*w+5 := by dsimp [w]; omega
  rcases hres with h | h
  · have hd : p ∣ 3*(2*w)+1 := ⟨1,by omega⟩
    have hcard := count_slice (N:=2*w) P dbl B binary S memS hp hp3 (by omega : 2*w<p) hd
      (fun i => 2*w+1+(w+1)%2+2*i) (by intro a b eq; dsimp at eq; omega)
      (by intro i hi; constructor <;> omega)
      (by intro i hi a ha par; constructor <;> omega)
    omega
  · have hd : p ∣ 3*(4*w+3)+1 := ⟨2,by omega⟩
    have hcard := count_slice (N:=2*w+2) P dbl B binary S memS hp hp3 (by omega : 4*w+3<p) hd
      (fun i => w%2+2*i) (by intro a b eq; dsimp at eq; omega)
      (by intro i hi; constructor <;> omega)
      (by intro i hi a ha par; constructor <;> omega)
    omega

private theorem sign_sq {F : Type*} [Field F] (x : F) (b : Bool) :
    (if b then -x else x)^2=x^2 := by cases b <;> simp

private theorem sign_inj {F : Type*} [Field F] (two : (2 : F) ≠ 0)
    {x : F} (hx : x≠0) : Function.Injective (fun b : Bool => if b then -x else x) := by
  have hn : x≠-x := by
    intro e
    exact (mul_ne_zero two hx) (by linear_combination e)
  intro i j h
  cases i <;> cases j <;> simp_all [Ne.symm hn]

private theorem hyperbola_inj {F : Type*} [Field F] (two : (2:F)≠0)
    {a b c d k : F} (hk : k≠0) (h₁ : b^2-a^2=k)
    (h₂ : d^2-c^2=k) (h : b-a=d-c) : a=c ∧ b=d := by
  have e₁ : (b-a)*(b+a)=k := by linear_combination h₁
  have e₂ : (b-a)*(d+c)=k := by rw [h]; linear_combination h₂
  have hn : b-a≠0 := by intro hz; rw [hz,zero_mul] at e₁; exact hk e₁.symm
  have es := mul_left_cancel₀ hn (e₁.trans e₂.symm)
  constructor
  · apply mul_left_cancel₀ two
    linear_combination es-h
  · apply mul_left_cancel₀ two
    linear_combination es+h

theorem overlap_upper {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (square : ∀ h∈S, ∃ x : ZMod p, x^2=24*h+1)
    (hp : p.Prime) (hp3 : 3<p)
    (d : ZMod p) (hd : d≠0) : 4*(S.filter (fun h => h+d ∈ S)).card ≤ p+8 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have nz (k : ℕ) (hk : 0<k) (hl : k<p) : (k : ZMod p)≠0 := by
    intro e
    exact hl.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).1 e))
  have n₂ : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have n₃ : (3 : ZMod p) ≠ 0 := by simpa using nz 3 (by decide) hp3
  have n24 : (24 : ZMod p) ≠ 0 := by
    rw [show (24:ZMod p) = 2^3*3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ n₂) n₃
  let o := S.filter (fun h => h+d∈S)
  let h₀ : ZMod p := -1/24
  let ex : Finset (ZMod p) := {h₀,h₀-d}
  let t := o \ ex
  have mem (h : t) : h.val∈o ∧ h.val≠h₀ ∧ h.val≠h₀-d := by
    have hm : h.val ∈ o ∧ h.val ∉ ex := mem_sdiff.mp h.property
    exact ⟨hm.1, fun eq => hm.2 (by simp [ex,eq]), fun eq => hm.2 (by simp [ex,eq])⟩
  have existsx (h : t) : ∃ x : ZMod p, x^2=24*h.val+1 :=
    square _ (mem_filter.mp (mem h).1).1
  have existsy (h : t) : ∃ y : ZMod p, y^2=24*(h.val+d)+1 :=
    square _ (mem_filter.mp (mem h).1).2
  let x (h : t) := (existsx h).choose
  let y (h : t) := (existsy h).choose
  have xeq (h : t) : (x h)^2=24*h.val+1 := (existsx h).choose_spec
  have yeq (h : t) : (y h)^2=24*(h.val+d)+1 := (existsy h).choose_spec
  have zerochar {w : ZMod p} (hw : 24*w+1=0) : w=h₀ := by
    apply (eq_div_iff n24).2
    linear_combination hw
  have xnz (h : t) : x h≠0 := by
    intro e
    have he := xeq h
    rw [e,zero_pow (by decide)] at he
    exact (mem h).2.1 (zerochar he.symm)
  have ynz (h : t) : y h≠0 := by
    intro e
    have he := yeq h
    rw [e,zero_pow (by decide)] at he
    exact (mem h).2.2 (eq_sub_iff_add_eq.mpr (zerochar he.symm))
  let f (w : t × Bool × Bool) := (if w.2.2 then -y w.1 else y w.1) - (if w.2.1 then -x w.1 else x w.1)
  have bound := Fintype.card_le_of_injective f (by
    rintro ⟨a,i,j⟩ ⟨b,k,l⟩ eq
    obtain ⟨exx,eyy⟩ := hyperbola_inj n₂ (mul_ne_zero n24 hd)
      (a:=(if i then -x a else x a)) (b:=(if j then -y a else y a))
      (c:=(if k then -x b else x b)) (d:=(if l then -y b else y b))
      (by rw [sign_sq,sign_sq,xeq,yeq]; ring)
      (by rw [sign_sq,sign_sq,xeq,yeq]; ring) eq
    have ab : a=b := by
      apply Subtype.ext
      apply mul_left_cancel₀ n24
      have e := congrArg (fun z => z^2) exx
      simp only [sign_sq,xeq] at e
      exact add_right_cancel e
    subst b
    rw [sign_inj n₂ (xnz a) exx,sign_inj n₂ (ynz a) eyy])
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,ZMod.card] at bound
  have short : ex.card ≤ 2 := by
    calc ex.card ≤ ({h₀-d} : Finset (ZMod p)).card+1 := card_insert_le _ _
         _ = 2 := by simp
  have rem : o.card ≤ t.card+ex.card := card_le_card_sdiff_add_card
  change 4*o.card≤p+8
  omega

private theorem window_bound {p L : ℕ} (hp : p.Prime) (hp3 : 3<p) (hL : 0<L)
    (P : ℕ → ℕ) (dbl : ∀ a, 2*P a=a*(3*a+1)) (B : ZMod p → ZMod 2)
    (binary : ∀ h, B h=∑ a ∈ range p,
      if a%2=(p-1)/2%2 ∧ (P a : ZMod p)=h then 1 else 0)
    (window : ∀ h : ZMod p, B (h+L)+B h≠0 → ∃ j≤L, -(j:ZMod p)=h) : p≤12*L+40 := by
  classical
  by_cases le : p≤L
  · omega
  let : NeZero p := ⟨hp.ne_zero⟩
  let S := univ.filter (fun h : ZMod p => B h=1)
  have memS (h : ZMod p) : h∈S ↔ B h=1 := by simp [S]
  have sqr (h : ZMod p) (hh : h∈S) : ∃ x : ZMod p, x^2=24*h+1 := by
    have hb := (memS h).mp hh
    obtain ⟨a,ha⟩ : ∃ a : ℕ, (P a : ZMod p)=h := by
      by_contra! hn
      have hz : B h=0 := by rw [binary]; exact sum_eq_zero fun i _ => by simp [hn i]
      exact zero_ne_one (hz.symm.trans hb)
    refine ⟨6*(a:ZMod p)+1,?_⟩
    rw [←ha]
    have intEq : 24*P a+1=(6*a+1)^2 := by nlinarith only [dbl a]
    simpa using (congrArg (fun z : ℕ => (z : ZMod p)) intEq).symm
  let d := (L : ZMod p)
  let T := S.filter (fun h => h+d ∈ S)
  have hd : d≠0 := fun hz => le (Nat.le_of_dvd hL ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have lower := support_lower P dbl B binary S memS hp hp3
  have upper := overlap_upper S sqr hp hp3 d hd
  have small : S \ T ⊆ (range (L+1)).image (fun n : ℕ => -(n : ZMod p)) := by
    intro h hh
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hh
    have h1 := (memS h).mp hs
    have hno : B (h+d)≠1 := fun e => ht (mem_filter.mpr ⟨hs,(memS _).mpr e⟩)
    have two : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
    have h0 := (two (B (h+d))).resolve_right hno
    obtain ⟨j,hj,he⟩ := window h (by change B (h+d)+B h≠0; rw [h1,h0]; decide)
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩
  have bound := (card_le_card small).trans card_image_le
  rw [card_range] at bound
  have split : S.card ≤ (S \ T).card+T.card := card_le_card_sdiff_add_card
  change 4*T.card≤p+8 at upper
  omega

private theorem den_step (k : ℕ) : (∏ j ∈ Icc 1 (k+1), (1+(X:(ZMod 2)[X])^j)^2) =
    (∏ j ∈ Icc 1 k, (1+(X:(ZMod 2)[X])^j)^2)*(1+X^(k+1))^2 := by
  have sets : Icc 1 (k+1) = insert (k+1) (Icc 1 k) :=
    (insert_Icc_right_eq_Icc_succ (a:=1) (b:=k) (by simp)).symm
  rw [sets,prod_insert (by simp),mul_comm]

private theorem den_div_pow {n k : ℕ} (hk : k≤n) :
    (∏ j ∈ Icc 1 k, (1+(X:(ZMod 2)[X])^j)^2) ∣ ((X : (ZMod 2)[X])^n.factorial-1)^(2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a,ha⟩ := Nat.dvd_factorial (by omega : 0<k+1) hk
    have step : (1+(X : (ZMod 2)[X])^(k+1)) ∣ X^n.factorial-1 := by
      rw [ha,pow_mul]
      simpa only [CharTwo.sub_eq_add,add_comm] using sub_one_dvd_pow_sub_one ((X : (ZMod 2)[X])^(k+1)) a
    rw [den_step,show 2*(k+1)=2*k+2 by omega,pow_add ((X : (ZMod 2)[X])^n.factorial-1) (2*k) 2]
    exact mul_dvd_mul (ih (by omega)) (pow_dvd_pow_of_dvd step _)

private theorem period_factor (r : ℕ) :
    (X-1)*(∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ X^(r.factorial*2^(r+1))-1 := by
  let v := (X : (ZMod 2)[X])^r.factorial-1
  have hx : (X-1) ∣ v := sub_one_dvd_pow_sub_one _ _
  have hD : (∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ v^(2*r) := den_div_pow (le_refl r)
  have h : (X-1)*(∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ v^(2*r+1) := by
    rw [pow_succ']
    exact mul_dvd_mul hx hD
  have size : 2*r+1 ≤ 2^(r+1) := by
    clear h hD hx v
    induction r with
    | zero => decide
    | succ r ih =>
      have hpos : 2 ≤ 2^(r+1) := by rw [pow_succ]; have := Nat.two_pow_pos r; omega
      calc
        2*(r+1)+1 = (2*r+1)+2 := by omega
        _ ≤ 2^(r+1)+2^(r+1) := Nat.add_le_add ih hpos
        _ = _ := by rw [pow_succ 2 (r+1)]; omega
  have endp : v^(2^(r+1)) = (X : (ZMod 2)[X])^(r.factorial*2^(r+1))-1 := by
    simp [v,sub_pow_char_pow,one_pow,pow_mul]
  rw [←endp]
  exact h.trans (pow_dvd_pow _ size)

private theorem period_one : (X-1)*(∏ j ∈ Icc 1 1, (1+(X:(ZMod 2)[X])^j)^2) ∣ X^4-1 := by
  refine ⟨1+X,?_⟩
  have square : (1+(X:(ZMod 2)[X]))^(2^2)=1+X^4 := by rw [add_pow_char_pow]; simp
  simp only [Icc_self,prod_singleton,pow_one,CharTwo.sub_eq_add]
  rw [show (X : (ZMod 2)[X])+1=1+X by ac_rfl,show (X : (ZMod 2)[X])^4+1=1+X^4 by ac_rfl,←square]
  ring

private theorem period_two : (X-1)*(∏ j ∈ Icc 1 (1+1), (1+(X:(ZMod 2)[X])^j)^2) ∣ X^8-1 := by
  refine ⟨1+X,?_⟩
  have square : (1+(X:(ZMod 2)[X]))^(2^3)=1+X^8 := by rw [add_pow_char_pow]; simp
  have half : (1+(X:(ZMod 2)[X]))^2=1+X^2 := by rw [add_pow_char]; simp
  rw [den_step]
  simp only [Icc_self,prod_singleton,pow_one,CharTwo.sub_eq_add]
  rw [show (X : (ZMod 2)[X])+1=1+X by ac_rfl,show (X : (ZMod 2)[X])^8+1=1+X^8 by ac_rfl,←square,←half]
  ring

private theorem outside_window {p L a : ℕ} (B : ZMod p → ZMod 2)
    (window : ∀ h : ZMod p, B (h+L)+B h≠0 → ∃ j≤L, -(j:ZMod p)=h)
    (ha : 0<a) (hlt : a+L<p) (diff : B ((a:ZMod p)+L)+B (a:ZMod p)≠0) : False := by
  obtain ⟨n,hn,he⟩ := window _ diff
  have hz : ((n+a : ℕ) : ZMod p)=0 := by push_cast; rw [←he]; simp
  have dvd := (ZMod.natCast_eq_zero_iff _ _).1 hz
  have bad := Nat.le_of_dvd (by omega : 0<n+a) dvd
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem four_window {p : ℕ} (hp : p.Prime) (large : 7≤p) (bound : p≤88)
    (B : ZMod p → ZMod 2)
    (binary : ∀ h, B h=∑ i ∈ range p,
      if i%2=(p-1)/2%2 ∧ ((i*(3*i+1)/2 : ℕ) : ZMod p)=h then 1 else 0)
    (window : ∀ h : ZMod p, B (h+4)+B h≠0 → ∃ j : ℕ, j≤4 ∧ -(j:ZMod p)=h) : False := by
  have primes : ∀ k : Fin 89, 7≤k.val → k.val.Prime →
      k.val=7 ∨ k.val=11 ∨ k.val=13 ∨ k.val=17 ∨ k.val=19 ∨ k.val=23 ∨ k.val=29 ∨ k.val=31 ∨ k.val=37 ∨ k.val=41 ∨ k.val=43 ∨ k.val=47 ∨ k.val=53 ∨ k.val=59 ∨ k.val=61 ∨ k.val=67 ∨ k.val=71 ∨ k.val=73 ∨ k.val=79 ∨ k.val=83 := by decide
  have pk := primes ⟨p,by omega⟩ large hp
  change p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 at pk
  rcases pk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=9) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=4) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem eight_window {p : ℕ} (hp : p.Prime) (large : 11≤p) (bound : p≤136)
    (B : ZMod p → ZMod 2)
    (binary : ∀ h, B h=∑ i ∈ range p,
      if i%2=(p-1)/2%2 ∧ ((i*(3*i+1)/2 : ℕ) : ZMod p)=h then 1 else 0)
    (window : ∀ h : ZMod p, B (h+8)+B h≠0 → ∃ j : ℕ, j≤8 ∧ -(j:ZMod p)=h) : False := by
  have primes : ∀ k : Fin 137, 11≤k.val → k.val.Prime →
      k.val=11 ∨ k.val=13 ∨ k.val=17 ∨ k.val=19 ∨ k.val=23 ∨ k.val=29 ∨ k.val=31 ∨ k.val=37 ∨ k.val=41 ∨ k.val=43 ∨ k.val=47 ∨ k.val=53 ∨ k.val=59 ∨ k.val=61 ∨ k.val=67 ∨ k.val=71 ∨ k.val=73 ∨ k.val=79 ∨ k.val=83 ∨ k.val=89 ∨ k.val=97 ∨ k.val=101 ∨ k.val=103 ∨ k.val=107 ∨ k.val=109 ∨ k.val=113 ∨ k.val=127 ∨ k.val=131 := by decide
  have pk := primes ⟨p,by omega⟩ large hp
  change p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨ p=79 ∨ p=83 ∨ p=89 ∨ p=97 ∨ p=101 ∨ p=103 ∨ p=107 ∨ p=109 ∨ p=113 ∨ p=127 ∨ p=131 at pk
  rcases pk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=4) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=5) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=8) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=6) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=4) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=3) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=1) (by decide) (by decide) (by simp only [binary]; decide)
  · exact outside_window (L:=8) B window (a:=2) (by decide) (by decide) (by simp only [binary]; decide)

/-- Composite odd orders, after the last strict prefix has been removed. -/
def H1 : Prop :=
  ∀ u t : ℕ, Odd u → 7≤u → ¬u.Prime → 5≤t → t+2≤u → 2*u.totient≤t^2-1 →
    ¬(cyclotomic u (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

/-- For each fixed gap the prime orders in this step form a finite set. -/
def H2 : Prop :=
  ∀ p t : ℕ, p.Prime → 7≤p → 5≤t → t+4≤p → 2*p.totient≤t^2-1 →
    p ≤ 12*((p-1-t).factorial*2^(p-t))+40 →
    ¬(cyclotomic p (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

/-- Normalizing the last row by X gives 1, so the relevant endpoint
    must also be distinguished from the constant 1. -/
def H3 : Prop :=
  ∀ u : ℕ, Odd u → 7≤u →
    ¬cyclotomic u (ZMod 2) ∣ X*(∑ n ∈ range (u), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)-1

/-- A tail of r+1 omitted rows allows the pentagonal coefficients to
    differ from their L-shift only in the short interval -L,...,0. -/
def H4 : Prop :=
  ∀ p r L : ℕ, p.Prime → 7≤p → r<p → 0<L →
    (X-1)*(∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ X^L-1 →
    cyclotomic p (ZMod 2) ∣ (∑ n ∈ range (p-1-r), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2) →
    let b (h : ZMod p) : ZMod 2 := ∑ i ∈ range p,
      if i%2=(p-1)/2%2 ∧ ((i*(3*i+1)/2 : ℕ) : ZMod p)=h then 1 else 0
    ∀ h : ZMod p, b (h+L)+b h≠0 → ∃ j≤L, -(j:ZMod p)=h

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_262380_R1_H1_R1.H1 := by
  intro composite interior endpoint translate u t hu h7 h5 short deg square
  have divisor := (dvd_pow_self (cyclotomic u (ZMod 2)) (by decide : (2:ℕ)≠0)).trans square
  by_cases finalRow : t=u-1
  · subst t
    exact endpoint u hu h7 (prefix_forces_constant hu divisor)
  by_cases hp : u.Prime
  · let r := u-1-t
    have hr : r<u := by dsimp [r]; omega
    have htr : u-1-r=t := by dsimp [r]; omega
    let P (a : ℕ) := a*(3*a+1)/2
    have dbl (a : ℕ) : 2*P a=a*(3*a+1) := by
      induction a with
      | zero => rfl
      | succ a ih =>
        have step : P (a+1)=P a+3*a+2 := by
          dsimp [P]
          rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
          omega
        rw [step]
        nlinarith only [ih]
    let B (h : ZMod u) : ZMod 2 := ∑ a ∈ range u,
      if a%2=(u-1)/2%2 ∧ (P a : ZMod u)=h then 1 else 0
    have window (L : ℕ) (positive : 0<L) (period : (X-1)*(∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ X^L-1) :
        ∀ h : ZMod u, B (h+L)+B h≠0 → ∃ j≤L, -(j:ZMod u)=h :=
      translate u r L hp h7 hr positive period (htr ▸ divisor)
    have bound (L : ℕ) (positive : 0<L) (period : (X-1)*(∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ X^L-1) :
        u≤12*L+40 := window_bound hp (by omega) positive P dbl B (fun _ => rfl) (window L positive period)
    by_cases h1 : r=1
    · have per : (X-1)*(∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ X^4-1 := by rw [h1]; exact period_one
      exact four_window hp h7 (bound 4 (by decide) per) B (fun _ => rfl) (window 4 (by decide) per)
    by_cases h2 : r=2
    · have per : (X-1)*(∏ j ∈ Icc 1 r, (1+(X:(ZMod 2)[X])^j)^2) ∣ X^8-1 := by rw [h2]; exact period_two
      have h11 : 11≤u := by
        by_contra! small
        have nonprime : ∀ n : Fin 11, 8≤n.val → ¬n.val.Prime := by decide
        exact nonprime ⟨u,small⟩ (by change 8≤u; dsimp [r] at h2; omega) hp
      exact eight_window hp h11 (bound 8 (by decide) per) B (fun _ => rfl) (window 8 (by decide) per)
    have remaining : t+4≤u := by dsimp [r] at h1 h2; omega
    apply interior u t hp h7 h5 remaining deg _ square
    have last := bound _ (by positivity : 0<r.factorial*2^(r+1)) (period_factor r)
    have exponent : r+1=u-t := by dsimp [r]; omega
    rwa [exponent] at last
  · exact composite u t hu h7 hp h5 (by omega) deg square

end OMA.R_mo_262380_R1_H1_R1_H1_R1
