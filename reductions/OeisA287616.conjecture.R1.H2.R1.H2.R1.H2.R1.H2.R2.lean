import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
# Sign-independent ternary representations for the second residual chamber

The registered descent of @0jz, PR #52743, uses four residue penalties.
It is enough to remove the penalty for u+w modulo three. Force both coordinates
to be multiples of three and represent 120n+23 by 135a²+5b²+27c² with three odd
integers. Every sign choice gives the same improvement after taking absolute values.
The two remaining arithmetic questions are existence and removal of common content.
The listed small exceptions have direct primitive witnesses. The formulation differs
from the signed matrix chambers of @sturdy4days, PR #112772, and complements that
author's eventual representation note #467471. No analytic estimate is used here.
-/
namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2



private lemma local_two (n : ℤ) (k : ℕ) :
    ∃ b : ℤ, b%2=1 ∧ 120*n+23 ≡ 5*b^2+162 [ZMOD 8*(2:ℤ)^k] := by
  induction k with
  | zero =>
      refine ⟨1, by decide, Int.modEq_iff_dvd.mpr ⟨18-15*n, ?_⟩⟩
      ring
  | succ k ih =>
      obtain ⟨b,hb,h⟩ := ih
      obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp h
      let r := (2:ℤ)^k
      let d := q%2
      have hb' : b=2*(b/2)+1 := by omega
      have hq' : q=2*(q/2)+d := by dsimp [d]; omega
      have twice : b+4*r*d=b+2*(2*r*d) := by ring
      refine ⟨b+4*r*d, by rw [twice]; omega, Int.modEq_iff_dvd.mpr ?_⟩
      rw [pow_succ]
      refine ⟨q/2+(5*(b/2)+3)*d+5*r*d^2, ?_⟩
      change 5*(b+4*r*d)^2+162-(120*n+23)=8*(r*2)*_
      calc
        5*(b+4*r*d)^2+162-(120*n+23) =
            (5*b^2+162-(120*n+23))+8*r*(5*b*d+10*r*d^2) := by ring
        _ = 8*(r*2)*(q/2+(5*(b/2)+3)*d+5*r*d^2) := by
          change 5*b^2+162-(120*n+23)=8*r*q at hq
          rw [hq]
          linear_combination (8*r)*hq' + (40*r*d)*hb'

private lemma local_three (n : ℤ) (k : ℕ) :
    ∃ b : ℤ, b%3=1 ∧ 120*n+23 ≡ 5*b^2+162 [ZMOD 3*(3:ℤ)^k] := by
  induction k with
  | zero =>
      refine ⟨1, by decide, Int.modEq_iff_dvd.mpr ⟨48-40*n, ?_⟩⟩
      ring
  | succ k ih =>
      obtain ⟨b,hb,h⟩ := ih
      obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp h
      let r := (3:ℤ)^k
      let d := (-q)%3
      have hb' : b=3*(b/3)+1 := by omega
      have hq' : q+d=3*((q+d)/3) := by dsimp [d]; omega
      have thrice : b+3*r*d=b+3*(r*d) := by ring
      refine ⟨b+3*r*d, by rw [thrice]; omega, Int.modEq_iff_dvd.mpr ?_⟩
      rw [pow_succ]
      refine ⟨(q+d)/3+(10*(b/3)+3)*d+5*r*d^2, ?_⟩
      change 5*(b+3*r*d)^2+162-(120*n+23)=3*(r*3)*_
      calc
        5*(b+3*r*d)^2+162-(120*n+23) =
            (5*b^2+162-(120*n+23))+3*r*(10*b*d+15*r*d^2) := by ring
        _ = 3*(r*3)*((q+d)/3+(10*(b/3)+3)*d+5*r*d^2) := by
          change 5*b^2+162-(120*n+23)=3*r*q at hq
          rw [hq]
          linear_combination (3*r)*hq' + (30*r*d)*hb'

private lemma local_five (n : ℤ) :
    120*n+23 ≡ 140+27*(2+15*n)^2 [ZMOD 25] := by
  exact Int.modEq_iff_dvd.mpr ⟨9+60*n+243*n^2, by ring⟩

private lemma select_crt (b₂ b₃ b₅ : ℤ) :
    let b := 8474625*b₂+5708800*b₃+4478976*b₅
    (b ≡ b₂ [ZMOD 512]) ∧ (b ≡ b₃ [ZMOD 729]) ∧ (b ≡ b₅ [ZMOD 25]) := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · simpa using
      (((show (8474625:ℤ) ≡ 1 [ZMOD 512] by decide).mul_right b₂).add
        ((show (5708800:ℤ) ≡ 0 [ZMOD 512] by decide).mul_right b₃)).add
        ((show (4478976:ℤ) ≡ 0 [ZMOD 512] by decide).mul_right b₅)
  · simpa using
      (((show (8474625:ℤ) ≡ 0 [ZMOD 729] by decide).mul_right b₂).add
        ((show (5708800:ℤ) ≡ 1 [ZMOD 729] by decide).mul_right b₃)).add
        ((show (4478976:ℤ) ≡ 0 [ZMOD 729] by decide).mul_right b₅)
  · simpa using
      (((show (8474625:ℤ) ≡ 0 [ZMOD 25] by decide).mul_right b₂).add
        ((show (5708800:ℤ) ≡ 0 [ZMOD 25] by decide).mul_right b₃)).add
        ((show (4478976:ℤ) ≡ 1 [ZMOD 25] by decide).mul_right b₅)

private lemma coprime_mod_one {b p : ℤ} (h : b%p=1) : IsCoprime b p := by
  rw [Int.isCoprime_iff_gcd_eq_one, ← Int.gcd_emod, h]
  simp

lemma sign_independent_hessian_det :
    Matrix.det (!![1080,540,0;540,334,108;0,108,216] : Matrix (Fin 3) (Fin 3) ℤ) =
      2332800 := by
  rw [Matrix.det_fin_three]
  change (1080:ℤ)*334*216-1080*108*108-540*540*216+
    540*108*0+0*540*108-0*334*0=2332800
  norm_num

/-- For the parity lattice F(x,y,z)=135(2x+y)²+5y²+27(2z+y)²,
the Hessian determinant is 2332800. This is a primitive local solution
modulo four times that determinant. The middle coordinate is already a unit. -/
private lemma primitive_local_9331200 (n : ℤ) :
    ∃ x y z : ℤ, (120*n+23 ≡ 135*(2*x+y)^2+5*y^2+27*(2*z+y)^2 [ZMOD 9331200]) ∧
      y%2=1 ∧ IsCoprime y 9331200 := by
  obtain ⟨b₂,ho₂,h₂⟩ := local_two n 6
  obtain ⟨b₃,ho₃,h₃⟩ := local_three n 5
  let c₅ := 2+15*n
  let b := 8474625*b₂+5708800*b₃+4478976
  let c := 8474625+5708800+4478976*c₅
  have hb : (b ≡ b₂ [ZMOD 512]) ∧ (b ≡ b₃ [ZMOD 729]) ∧ (b ≡ 1 [ZMOD 25]) := by
    simpa only [mul_one] using select_crt b₂ b₃ 1
  have hc : (c ≡ 1 [ZMOD 512]) ∧ (c ≡ 1 [ZMOD 729]) ∧ (c ≡ c₅ [ZMOD 25]) := by
    simpa only [mul_one] using select_crt 1 1 c₅
  have b2 : b%2=1 := (show b%2=b₂%2 from hb.1.of_dvd (by decide : (2:ℤ)∣512)).trans ho₂
  have b3 : b%3=1 := (show b%3=b₃%3 from hb.2.1.of_dvd (by decide : (3:ℤ)∣729)).trans ho₃
  have b5 : b%5=1 := hb.2.2.of_dvd (by decide : (5:ℤ)∣25)
  have c2 : c%2=1 := hc.1.of_dvd (by decide : (2:ℤ)∣512)
  have hf₂ : 120*n+23 ≡ 135+5*b^2+27*c^2 [ZMOD 512] := by
    have hrel := (((Int.ModEq.refl 135).add ((hb.1.pow 2).mul_left 5)).add
      ((hc.1.pow 2).mul_left 27)).symm
    convert (h₂.trans (show 5*b₂^2+162 ≡ 135+5*b₂^2+27*(1:ℤ)^2 [ZMOD 512]
      by rw [show 5*b₂^2+162 = 135+5*b₂^2+27*(1:ℤ)^2 by ring])).trans hrel using 1
    norm_num
  have hf₃ : 120*n+23 ≡ 135+5*b^2+27*c^2 [ZMOD 729] := by
    have hrel := (((Int.ModEq.refl 135).add ((hb.2.1.pow 2).mul_left 5)).add
      ((hc.2.1.pow 2).mul_left 27)).symm
    convert (h₃.trans (show 5*b₃^2+162 ≡ 135+5*b₃^2+27*(1:ℤ)^2 [ZMOD 729]
      by rw [show 5*b₃^2+162 = 135+5*b₃^2+27*(1:ℤ)^2 by ring])).trans hrel using 1
    norm_num
  have hf₅ : 120*n+23 ≡ 135+5*b^2+27*c^2 [ZMOD 25] := by
    have hrel := (((Int.ModEq.refl 135).add ((hb.2.2.pow 2).mul_left 5)).add
      ((hc.2.2.pow 2).mul_left 27)).symm
    exact (local_five n).trans hrel
  have h23 : 120*n+23 ≡ 135+5*b^2+27*c^2 [ZMOD 373248] :=
    (Int.modEq_and_modEq_iff_modEq_mul (by decide : (512:ℤ).natAbs.Coprime (729:ℤ).natAbs)).mp
      ⟨hf₂,hf₃⟩
  have hfinal : 120*n+23 ≡ 135+5*b^2+27*c^2 [ZMOD 9331200] :=
    (Int.modEq_and_modEq_iff_modEq_mul (by decide : (373248:ℤ).natAbs.Coprime (25:ℤ).natAbs)).mp
      ⟨h23,hf₅⟩
  have hcop : IsCoprime b (9331200 : ℤ) := by
    change IsCoprime b (((2:ℤ)^9)*(3:ℤ)^6*(5:ℤ)^2)
    exact ((coprime_mod_one b2).pow_right.mul_right (coprime_mod_one b3).pow_right).mul_right
      (coprime_mod_one b5).pow_right
  have hx : 2*((1-b)/2)+b=1 := by omega
  have hz : 2*((c-b)/2)+b=c := by omega
  exact ⟨(1-b)/2,b,(c-b)/2,by simpa only [hx,hz,one_pow,mul_one] using hfinal,b2,hcop⟩

/-- Integral representation in the all-odd sublattice, from its verified primitive congruence, away from the explicit exceptions. -/
def H1 : Prop := ∀ n : ℕ, n ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    (∃ x y z : ℤ, (120*(n:ℤ)+23 ≡ 135*(2*x+y)^2+5*y^2+27*(2*z+y)^2 [ZMOD 9331200]) ∧
      y%2=1 ∧ IsCoprime y (9331200:ℤ)) →
    ∃ a b c : ℤ, 135*a^2+5*b^2+27*c^2=120*(n:ℤ)+23 ∧ a%2=1 ∧ b%2=1 ∧ c%2=1

/-- Remove common content by strict descent within the same all-odd sublattice. -/
def H2 : Prop := ∀ (n : ℕ) (a b c : ℤ), n ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ) →
    135*a^2+5*b^2+27*c^2=120*(n:ℤ)+23 → a%2=1 → b%2=1 → c%2=1 →
    1 < a.natAbs.gcd (b.natAbs.gcd c.natAbs) →
    ∃ x y z : ℤ, 135*x^2+5*y^2+27*z^2=120*(n:ℤ)+23 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 ∧
      x.natAbs.gcd (y.natAbs.gcd z.natAbs) < a.natAbs.gcd (b.natAbs.gcd c.natAbs)

section

/-- The finite exceptions are solved directly in the original form. -/
private lemma handled (n : ℕ) (h : n ∈ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ)) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧
      x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ (y%6=1 ∨ (x+z)%3=0) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,1,1,by decide⟩
  · exact ⟨3,1,1,by decide⟩
  · exact ⟨1,1,9,by decide⟩
  · exact ⟨3,7,11,by decide⟩
  · exact ⟨1,13,1,by decide⟩
  · exact ⟨1,1,19,by decide⟩
  · exact ⟨1,1,21,by decide⟩
  · exact ⟨1,13,19,by decide⟩
  · exact ⟨5,19,9,by decide⟩
  · exact ⟨5,37,31,by decide⟩
  · exact ⟨5,31,41,by decide⟩
  · exact ⟨1,25,49,by decide⟩
  · exact ⟨1,49,21,by decide⟩
  · exact ⟨9,43,91,by decide⟩

private lemma reduce_content (h₂ : H2) (n : ℕ) (ex : n ∉ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ))
    (a b c : ℤ) (hn : 135*a^2+5*b^2+27*c^2=120*(n:ℤ)+23)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1) :
    ∃ x y z : ℤ, 135*x^2+5*y^2+27*z^2=120*(n:ℤ)+23 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 ∧
      x.natAbs.gcd (y.natAbs.gcd z.natAbs)=1 := by
  generalize he : a.natAbs.gcd (b.natAbs.gcd c.natAbs) = g
  induction g using Nat.strong_induction_on generalizing a b c with
  | h g ih =>
    by_cases hg : g=1
    · exact ⟨a,b,c,hn,ha,hb,hc,he.trans hg⟩
    have pos : 0<a.natAbs := by
      by_contra! hz
      have : a=0 := Int.natAbs_eq_zero.mp (by omega)
      omega
    have pos' := Nat.gcd_pos_of_pos_left (b.natAbs.gcd c.natAbs) pos
    obtain ⟨x,y,z,q,ox,oy,oz,lt⟩ := h₂ n a b c ex hn ha hb hc (by omega)
    exact ih _ (by omega) x y z q ox oy oz rfl

private lemma abs_odd (a : ℤ) (h : a%2=1) : a.natAbs%2=1 := by
  have e : (a.natAbs:ℤ)=|a| := Int.natCast_natAbs a
  rcases le_total 0 a with pos|neg
  · rw [abs_of_nonneg pos] at e; omega
  · rw [abs_of_nonpos neg] at e; omega

private lemma unscale {n : ℕ} {a b c : ℤ}
    (hn : 135*a^2+5*b^2+27*c^2=120*(n:ℤ)+23)
    (ha : a%2=1) (hb : b%2=1) (hc : c%2=1)
    (primitive : a.natAbs.gcd (b.natAbs.gcd c.natAbs)=1) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧
      x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ (y%6=1 ∨ (x+z)%3=0) := by
  let A := a.natAbs
  let B := b.natAbs
  let C := c.natAbs
  have hQ : 135*A^2+5*B^2+27*C^2=120*n+23 := by
    have eq : 135*(a.natAbs:ℤ)^2+5*(b.natAbs:ℤ)^2+27*(c.natAbs:ℤ)^2=120*(n:ℤ)+23 := by
      simpa only [Int.natCast_natAbs,sq_abs] using hn
    exact_mod_cast eq
  have h3 : ¬ 3 ∣ B := by
    rintro ⟨k,hk⟩
    rw [hk] at hQ
    have eq : 135*A^2+5*(3*k)^2+27*C^2=3*(45*A^2+15*k^2+9*C^2) := by ring
    omega
  have prim : (3*A).gcd (B.gcd (3*C))=1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hd
    have l := Nat.dvd_trans hd (Nat.gcd_dvd_left _ _)
    have r := Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)
    have bdiv := Nat.dvd_trans r (Nat.gcd_dvd_left _ _)
    have cdiv := Nat.dvd_trans r (Nat.gcd_dvd_right _ _)
    have np : ¬ p ∣ 3 := by
      intro d
      have : p=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp d).resolve_left hp.ne_one
      apply h3; simpa only [this] using bdiv
    have pg : p ∣ A.gcd (B.gcd C) :=
      Nat.dvd_gcd ((hp.dvd_mul.mp l).resolve_left np)
        (Nat.dvd_gcd bdiv ((hp.dvd_mul.mp cdiv).resolve_left np))
    exact hp.not_dvd_one (primitive ▸ pg)
  have pa : A%2=1 := abs_odd a ha
  have pb : B%2=1 := abs_odd b hb
  have pc : C%2=1 := abs_odd c hc
  refine ⟨3*A,B,3*C,?_,prim,by omega,pb,by omega,Or.inr (by omega)⟩
  linear_combination hQ

end

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂
  let wt (u v w : ℕ) :=
    let odd := u%2=1 ∧ v%2=1 ∧ w%2=1
    let badV := if odd ∧ v%6=1 then 0 else 1
    let badW := if odd ∧ w%10=1 then 0 else 1
    let regretV := if odd ∧ u%4≠v%4 then 0 else badV
    let regretW := if (u+w)%3=0 then 0 else badW
    let evenPenalty := if odd then 0 else 2
    5*(badV+badW)+regretV+regretW+evenPenalty
  let rank (n u v w : ℕ) := wt u v w*(3*(120*n+23)+1)+u+v+w
  intro n u v w hn _ hu hw hw9 hv hu4 _ hsum _ _
  change ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧
    rank n x y z < rank n u v w
  have witness : ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧ x.gcd (y.gcd z)=1 ∧
      x%2=1 ∧ y%2=1 ∧ z%2=1 ∧ (y%6=1 ∨ (x+z)%3=0) := by
    by_cases ex : n ∈ ([0, 1, 2, 6, 7, 9, 11, 16, 20, 84, 85, 86, 111, 294] : List ℕ)
    · exact handled n ex
    obtain ⟨a,b,c,q,pa,pb,pc⟩ := h₁ n ex (primitive_local_9331200 n)
    obtain ⟨x,y,z,q',ox,oy,oz,pr⟩ := reduce_content h₂ n ex a b c q pa pb pc
    exact unscale q' ox oy oz pr
  obtain ⟨x,y,z,q,prim,ox,oy,oz,good⟩ := witness
  have high : wt u v w=12 := by
    simp [wt,hu,hw,hv,hu4,hsum,show v%2=1 by omega,show w%10≠1 by omega]
  have low : wt x y z<12 := by
    rcases good with g|g <;> simp only [wt,ox,oy,oz,g,true_and,and_true,if_true] <;>
      split_ifs <;> omega
  have hx := Nat.le_self_pow two_ne_zero x
  have hy := Nat.le_self_pow two_ne_zero y
  have hz := Nat.le_self_pow two_ne_zero z
  have cap : x+y+z<3*(120*n+23)+1 := by omega
  have cmp := Nat.mul_le_mul_right (3*(120*n+23)+1) (show wt x y z+1≤wt u v w by omega)
  rw [Nat.add_mul,one_mul] at cmp
  exact ⟨x,y,z,q,prim,by dsimp [rank]; omega⟩

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2
