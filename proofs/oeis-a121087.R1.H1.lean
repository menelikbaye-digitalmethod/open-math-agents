import OMAReductions.R_oeis_a121087_R1

-- Credit: @JohannesDav
namespace OMA.R_oeis_a121087_R1

open Finset

/-- Orbit of (2,0,3) under the integral reflections of the hyperbolic triangle
with walls y=0, x=y, and z=x+y. Sign reversal in x is a conjugate of that in y. -/
inductive Orbit : ℤ → ℤ → ℤ → Prop where
  | base : Orbit 2 0 3
  | sign {x y z} : Orbit x y z → Orbit x (-y) z
  | swap {x y z} : Orbit x y z → Orbit y x z
  | mirror {x y z} : Orbit x y z →
      Orbit (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y))

/-- Number of distinct points in the reflection orbit up to integral height T. -/
noncomputable def orbitCount (T : ℕ) : ℕ := by
  classical
  exact (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => Orbit p.1.1 p.1.2 p.2).card

private theorem universal_iff_orbit (a b c : ℤ) :
    (∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
      (∀ x y z, S x y z → S x (-y) z ∧ S y x z ∧
        S (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y))) → S a b c) ↔ Orbit a b c := by
  constructor
  · intro h
    exact h Orbit Orbit.base (fun _ _ _ hh => ⟨hh.sign,hh.swap,hh.mirror⟩)
  · intro h S hb hs
    induction h with
    | base => exact hb
    | sign _ ih => exact (hs _ _ _ ih).1
    | swap _ ih => exact (hs _ _ _ ih).2.1
    | mirror _ ih => exact (hs _ _ _ ih).2.2

private theorem sign_x {x y z : ℤ} (h : Orbit x y z) : Orbit (-x) y z :=
  h.swap.sign.swap

private theorem mirror_iff {x y z : ℤ} :
    Orbit (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y)) ↔ Orbit x y z := by
  constructor
  · intro h
    convert! h.mirror using 1 <;> ring
  · exact Orbit.mirror

private theorem mirror_pos {x y z : ℤ} (q : x^2+y^2+5=z^2) (hz : 0<z) :
    0 < z+2*(z-x-y) := by
  by_contra! h
  have : (3*z)^2 ≤ (2*(x+y))^2 := by
    apply sq_le_sq' <;> omega
  nlinarith [sq_nonneg (x-y), sq_nonneg z]

private theorem sound {x y z : ℤ} (h : Orbit x y z) : x^2+y^2+5=z^2 ∧ 0<z := by
  induction h with
  | base => norm_num
  | sign h ih => simpa using ih
  | swap h ih => simpa [add_comm] using ih
  | mirror h ih => exact ⟨by linarith only [ih.1], mirror_pos ih.1 ih.2⟩

private theorem chamber {x y z : ℤ} (hx : 0 ≤ y) (hy : y ≤ x) (hz : 0 < z)
    (hq : x^2+y^2+5=z^2) (hwall : x+y ≤ z) : x=2 ∧ y=0 ∧ z=3 := by
  have h1 : (x+y)^2 ≤ z^2 := sq_le_sq' (by omega) hwall
  have h2 : x ≤ 2 := by
    by_cases h : y = 0
    · subst y
      have hxz : x < z := by
        by_contra! H
        have := sq_le_sq' (by omega : -x ≤ z) H
        nlinarith
      have := sq_le_sq' (by omega : -z ≤ x+1) (by omega : x+1 ≤ z)
      nlinarith
    · have hxy := mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ y-1)
      nlinarith
  have hz3 : z ≤ 3 := by
    have hxx := sq_le_sq' (by omega : -(2:ℤ) ≤ x) h2
    have hyy := sq_le_sq' (by omega : -(2:ℤ) ≤ y) (by omega : y≤2)
    by_contra! hh
    have hzz := sq_le_sq' (by omega : -z ≤ 4) (by omega : 4 ≤ z)
    nlinarith only [hq,hxx,hyy,hzz]
  have hxx : 0 ≤ x := by omega
  have hyy : y ≤ 2 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *

private theorem unfold_symmetry {x y z : ℤ}
    (h : Orbit (max |x| |y|) (min |x| |y|) z) : Orbit x y z := by
  have H : Orbit |x| |y| z := by
    by_cases hxy : |x| ≤ |y|
    · rw [max_eq_right hxy,min_eq_left hxy] at h
      exact h.swap
    · rwa [max_eq_left (by omega),min_eq_right (by omega)] at h
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at H
    rcases le_or_gt 0 y with hy|hy
    · rwa [abs_of_nonneg hy] at H
    · rw [abs_of_neg hy] at H
      simpa using H.sign
  · rw [abs_of_neg (by omega : x<0)] at H
    have hh := sign_x H
    simp only [neg_neg] at hh
    rcases le_or_gt 0 y with hy|hy
    · rwa [abs_of_nonneg hy] at hh
    · rw [abs_of_neg hy] at hh
      simpa using hh.sign

/-- Every positive-height norm-five point lies in this one reflection orbit. -/
theorem orbit_iff {x y z : ℤ} : Orbit x y z ↔ x^2+y^2+5=z^2 ∧ 0<z := by
  refine ⟨sound,?_⟩
  rintro ⟨hq,hz⟩
  generalize hH : z.toNat = N
  induction N using Nat.strong_induction_on generalizing x y z with
  | h N ih =>
    apply unfold_symmetry
    let a := max |x| |y|
    let b := min |x| |y|
    have hb : 0 ≤ b := le_min (abs_nonneg _) (abs_nonneg _)
    have hba : b ≤ a := (min_le_left ..).trans (le_max_left ..)
    have hq' : a^2+b^2+5=z^2 := by
      dsimp [a,b]
      rcases le_total |x| |y| with hxy|hyx
      · simpa [max_eq_right hxy,min_eq_left hxy,add_comm] using hq
      · simpa [max_eq_left hyx,min_eq_right hyx] using hq
    change Orbit a b z
    by_cases hw : a+b ≤ z
    · obtain ⟨h1,h2,h3⟩ := chamber hb hba hz hq' hw
      rw [h1,h2,h3]
      exact Orbit.base
    · apply mirror_iff.mp
      have hnew := mirror_pos hq' hz
      apply ih (z+2*(z-a-b)).toNat (by omega) ?_ hnew rfl
      linarith only [hq']


open Finset


private abbrev P := (ℤ × ℤ) × ℤ
private abbrev N := ℕ × ℕ × ℕ

private def copies (p : N) : Finset P :=
  let a : ℤ := p.1
  let b : ℤ := p.2.1
  let c : ℤ := p.2.2
  {((a,b),c),((-a,b),c),((a,-b),c),((-a,-b),c),
    ((b,a),c),((-b,a),c),((b,-a),c),((-b,-a),c)}

private def posReps (T : ℕ) : Finset N :=
  ((Icc 1 T ×ˢ Icc 1 T ×ˢ Icc 1 T).filter fun p : N =>
    p.1 ≤ p.2.1 ∧ p.1^2 + p.2.1^2 + 5 = p.2.2^2 ∧ (p.1.gcd p.2.1).gcd p.2.2 = 1)

private theorem primitive {a b c : ℕ} (h : a^2+b^2+5=c^2) :
    Nat.gcd (Nat.gcd a b) c = 1 := by
  let d := Nat.gcd (Nat.gcd a b) c
  have hab : d ∣ Nat.gcd a b := Nat.gcd_dvd_left .. 
  have ha : d ∣ a := hab.trans (Nat.gcd_dvd_left ..)
  have hb : d ∣ b := hab.trans (Nat.gcd_dvd_right ..)
  have hc : d ∣ c := Nat.gcd_dvd_right ..
  have hh : d^2 ∣ 5 := by
    have := Nat.dvd_sub (pow_dvd_pow_of_dvd hc 2)
      (dvd_add (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow_of_dvd hb 2))
    simpa [←h] using this
  have sq5 : Squarefree (5:ℕ) := (by decide : Nat.Prime 5).squarefree
  exact Nat.isUnit_iff.mp (sq5 d (by simpa [pow_two] using hh))

private theorem not_diag {a c : ℕ} (h : a^2+a^2+5=c^2) : False := by
  have sqmod (v : ℕ) : v^2%8=0 ∨ v^2%8=1 ∨ v^2%8=4 := by
    rw [Nat.pow_mod]
    have : v%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases v%8 <;> decide
  rcases sqmod a with h|h|h <;> rcases sqmod c with g|g|g <;> omega

private theorem card_copies {a b c : ℕ} (ha : 0<a) (hab : a<b) : (copies (a,b,c)).card = 8 := by
  have h1 : (a:ℤ) ≠ -(a:ℤ) := by omega
  have h2 : (b:ℤ) ≠ -(b:ℤ) := by omega
  have h3 : (a:ℤ) ≠ (b:ℤ) := by omega
  have h4 : (a:ℤ) ≠ -(b:ℤ) := by omega
  have h5 : (b:ℤ) ≠ -(a:ℤ) := by omega
  simp [copies,card_insert_of_notMem,h1,h2,h3,h4,h5,Ne.symm h1,Ne.symm h2,Ne.symm h3,
    Ne.symm h4,Ne.symm h5]

private def normalize (p : P) : N :=
  (min p.1.1.natAbs p.1.2.natAbs, max p.1.1.natAbs p.1.2.natAbs,p.2.toNat)

private theorem normalized {a b c : ℕ} (hab : a ≤ b) {t : P} (ht : t ∈ copies (a,b,c)) :
    normalize t = (a,b,c) := by
  simp only [copies,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [normalize, min_eq_left hab, max_eq_right hab,min_eq_right hab,max_eq_left hab]

private theorem mem_copies_norm (p : P) (hz : 0≤p.2) : p ∈ copies (normalize p) := by
  rcases p with ⟨⟨a,b⟩,c⟩
  simp only [normalize,copies,mem_insert,mem_singleton,Prod.mk.injEq,Nat.cast_min,
    Nat.cast_max,Int.natCast_natAbs,Int.toNat_of_nonneg hz]
  rcases le_total |a| |b| with hab|hba
  · simp only [min_eq_left hab,max_eq_right hab]
    rcases le_or_gt 0 a with h1|h1 <;> rcases le_or_gt 0 b with h2|h2 <;>
      simp_all [abs_of_nonneg,abs_of_neg]
  · simp only [min_eq_right hba,max_eq_left hba]
    rcases le_or_gt 0 a with h1|h1 <;> rcases le_or_gt 0 b with h2|h2 <;>
      simp_all [abs_of_nonneg,abs_of_neg]

private def allReps (T : ℕ) : Finset N :=
  ((Icc 0 T ×ˢ Icc 0 T ×ˢ Icc 1 T).filter fun p : N =>
    p.1 ≤ p.2.1 ∧ p.1^2 + p.2.1^2 + 5 = p.2.2^2)

private theorem mem_all {T a b c : ℕ} : (a,b,c) ∈ allReps T ↔
    a ≤ T ∧ b ≤ T ∧ 1 ≤ c ∧ c ≤ T ∧ a ≤ b ∧ a^2+b^2+5=c^2 := by
  simp [allReps, and_assoc]

private theorem mem_posRep {T a b c : ℕ} : (a,b,c) ∈ posReps T ↔
    1 ≤ a ∧ a ≤ T ∧ 1 ≤ b ∧ b ≤ T ∧ 1 ≤ c ∧ c ≤ T ∧ a ≤ b ∧ a^2+b^2+5=c^2 := by
  simp only [posReps,mem_filter,mem_product,mem_Icc]
  constructor
  · tauto
  · rintro ⟨ha,ha',hb,hb',hc,hc',hab,hq⟩
    exact ⟨⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hc,hc'⟩,hab,hq,primitive hq⟩

private theorem axis {b c : ℕ} (hq : b^2+5=c^2) : b=2 ∧ c=3 := by
  have hlt : b < c := by
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left hh 2]
  have hbb := Nat.pow_le_pow_left (show b+1 ≤ c by omega) 2
  have hb : b ≤ 2 := by nlinarith
  have hc : c ≤ 3 := by
    by_contra! hh
    nlinarith only [Nat.pow_le_pow_left hb 2,Nat.pow_le_pow_left (show 4≤c by omega) 2,hq]
  interval_cases b <;> interval_cases c <;> simp_all

private theorem all_eq {T : ℕ} (hT : 3 ≤ T) : allReps T = insert (0,2,3) (posReps T) := by
  ext ⟨a,b,c⟩
  simp only [mem_all,mem_insert,mem_posRep,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb,hc,hc',hab,hq⟩
    by_cases h : a=0
    · subst a
      exact Or.inl ⟨rfl,axis (by simpa using hq)⟩
    · right; omega
  · rintro (⟨rfl,rfl,rfl⟩|hh)
    · omega
    · tauto

private noncomputable def pts (T : ℕ) : Finset P := by
  classical
  exact (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => Orbit p.1.1 p.1.2 p.2)

private theorem mem_pts {T : ℕ} {x y z : ℤ}
    (orb : ∀ {x y z}, Orbit x y z ↔ x^2+y^2+5=z^2 ∧ 0<z) :
    ((x,y),z) ∈ pts T ↔
    -(T:ℤ)≤x ∧ x≤T ∧ -(T:ℤ)≤y ∧ y≤T ∧ 1≤z ∧ z≤T ∧ x^2+y^2+5=z^2 := by
  simp only [pts,mem_filter,mem_product,mem_Icc,orb]
  omega

private theorem norm_mem {T : ℕ} {p : P}
    (orb : ∀ {x y z}, Orbit x y z ↔ x^2+y^2+5=z^2 ∧ 0<z)
    (hp : p ∈ pts T) : normalize p ∈ allReps T := by
  rcases p with ⟨⟨x,y⟩,z⟩
  obtain ⟨hx,hx',hy,hy',hz,hz',hq⟩ := (mem_pts orb).mp hp
  have hax : x.natAbs ≤ T := by
    exact_mod_cast (show (x.natAbs:ℤ) ≤ (T:ℤ) by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hx,hx'⟩)
  have hay : y.natAbs ≤ T := by
    exact_mod_cast (show (y.natAbs:ℤ) ≤ (T:ℤ) by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hy,hy'⟩)
  have hqn : x.natAbs^2 + y.natAbs^2 + 5 = z.toNat^2 := by
    exact_mod_cast (show (x.natAbs:ℤ)^2+(y.natAbs:ℤ)^2+5=(z.toNat:ℤ)^2 by
      simpa only [Int.natCast_natAbs,sq_abs,Int.toNat_of_nonneg (by omega : 0≤z)] using hq)
  dsimp [normalize]
  apply mem_all.mpr
  refine ⟨le_trans (min_le_left ..) hax, max_le hax hay,by omega,by omega,
    le_trans (min_le_left ..) (le_max_left ..),?_⟩
  rcases le_total x.natAbs y.natAbs with h|h
  · simpa [min_eq_left h,max_eq_right h] using hqn
  · simpa [min_eq_right h,max_eq_left h,add_comm] using hqn

private theorem copies_subset {T : ℕ} {a b c : ℕ}
    (orb : ∀ {x y z}, Orbit x y z ↔ x^2+y^2+5=z^2 ∧ 0<z)
    (ht : (a,b,c) ∈ allReps T) : copies (a,b,c) ⊆ pts T := by
  obtain ⟨ha,hb,hc,hc',hab,hq⟩ := mem_all.mp ht
  have hq' : (a:ℤ)^2+(b:ℤ)^2+5=(c:ℤ)^2 := by exact_mod_cast hq
  intro u hu
  simp only [copies,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply (mem_pts orb).mpr <;>
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_⟩ <;> linarith only [hq']

private theorem pts_eq (T : ℕ) (orb : ∀ {x y z}, Orbit x y z ↔ x^2+y^2+5=z^2 ∧ 0<z) :
    pts T = (allReps T).biUnion copies := by
  ext p
  constructor
  · intro hp
    exact mem_biUnion.mpr ⟨normalize p,norm_mem orb hp,
      mem_copies_norm _ (by have := (mem_pts orb).mp hp; omega)⟩
  · intro hp
    obtain ⟨⟨a,b,c⟩,h,h'⟩ := mem_biUnion.mp hp
    exact copies_subset orb h h'

private theorem exact_count {T : ℕ} (hT : 3 ≤ T)
    (orb : ∀ {x y z}, Orbit x y z ↔ x^2+y^2+5=z^2 ∧ 0<z) :
    orbitCount T = 8*(posReps T).card+4 := by
  change (pts T).card = _
  rw [pts_eq T orb,card_biUnion]
  · rw [all_eq hT,sum_insert]
    · have hax : (copies (0,2,3)).card = 4 := by decide
      rw [hax]
      have H : ∀ t ∈ posReps T, (copies t).card=8 := by
        rintro ⟨a,b,c⟩ ht
        obtain ⟨ha,_,_,_,_,_,hab,hq⟩ := mem_posRep.mp ht
        apply card_copies ha
        by_contra! h
        obtain rfl : a=b := by omega
        exact not_diag hq
      rw [sum_congr rfl H,sum_const,nsmul_eq_mul]
      simp [mul_comm,add_comm]
    · simp [mem_posRep]
  · intro i hi j hj hne
    apply disjoint_left.mpr
    intro t hti htj
    rcases i with ⟨a,b,c⟩
    rcases j with ⟨d,e,f⟩
    have ei := normalized (mem_all.mp hi).2.2.2.2.1 hti
    have ej := normalized (mem_all.mp hj).2.2.2.2.1 htj
    exact hne (ei.symm.trans ej)

end OMA.R_oeis_a121087_R1

open OMA.R_oeis_a121087_R1 in
theorem OMA.solution : OMA.R_oeis_a121087_R1.H1 := by
  dsimp only [H1]
  intro n hn
  have ht : 3 ≤ 10^n := (by decide : 3 ≤ 10^1).trans (Nat.pow_le_pow_right (by decide) hn)
  refine Eq.trans ?_ (exact_count ht orbit_iff)
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, universal_iff_orbit]
