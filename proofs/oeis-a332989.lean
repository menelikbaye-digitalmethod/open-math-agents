import OMAStatements.S_oeis_a332989
import Mathlib

-- Credit: @jsnider3

namespace OMAa332989
open OMA.S_oeis_a332989

abbrev P := ℤ × ℤ

def rot (p : P) : P := (-p.2,p.1)
def sw (p : P) : P := (p.2,p.1)
def mul (p : P) : P := (3*p.1-2*p.2,2*p.1+3*p.2)
def z : ℕ → P
  | 0 => (1,1)
  | n+1 => mul (z n)

def Orb (p q : P) : Prop :=
  p = q ∨ p = rot q ∨ p = rot (rot q) ∨ p = rot (rot (rot q))

lemma mul_orb {p q : P} (h : Orb p q) : Orb (mul p) (mul q) := by
  rcases h with h|h|h|h <;> subst p
  · exact Or.inl rfl
  · right; left; ext <;> simp [mul,rot] <;> ring
  · right; right; left; ext <;> simp [mul,rot] <;> ring
  · right; right; right; ext <;> simp [mul,rot] <;> ring

lemma lines13 (a b : ℤ) (h : (a^2+b^2)%13=0) :
    (3*a+2*b)%13=0 ∨ (3*b+2*a)%13=0 := by
  have h' : ((a%13)^2+(b%13)^2)%13=0 := by
    rw [Int.add_emod] at h ⊢
    simp only [pow_two, ←Int.mul_emod] at *; exact h
  have ha := Int.emod_nonneg a (by decide : (13:ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by decide : (13:ℤ) ≠ 0)
  have hc := Int.emod_lt_of_pos a (by decide : (0:ℤ)<13)
  have hd := Int.emod_lt_of_pos b (by decide : (0:ℤ)<13)
  generalize hx : a%13=x at *
  generalize hy : b%13=y at *
  interval_cases x <;> interval_cases y <;> norm_num at h' <;> omega

def oriented (p : P) := (3*p.1+2*p.2)%13=0

lemma descend (k : ℕ) (p : P) (hn : p.1^2+p.2^2=2*13^k)
    (hp : p.1%13 ≠ 0 ∨ p.2%13 ≠ 0) (ho : k=0 ∨ oriented p) : Orb p (z k) := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a,b⟩ := p
    change a^2+b^2=2*13^0 at hn
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg b]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg a]
    obtain ⟨ha,ha'⟩ := ha
    obtain ⟨hb,hb'⟩ := hb
    interval_cases a <;> interval_cases b <;> norm_num [Orb,z,rot] at *
  | succ k ih =>
    obtain ⟨a,b⟩ := p
    obtain ho|ho := ho
    · omega
    change (3*a+2*b)%13=0 at ho
    let u := (3*a+2*b)/13
    let v := (3*b-2*a)/13
    have hu : 13*u=3*a+2*b := by dsimp [u]; omega
    have hv : 13*v=3*b-2*a := by dsimp [v]; omega
    have ha : 3*u-2*v=a := by linarith
    have hb : 2*u+3*v=b := by linarith
    have he : mul (u,v) = (a,b) := Prod.ext ha hb
    have hn' : u^2+v^2=2*13^k := by
      change a^2+b^2=2*13^(k+1) at hn
      rw [←ha,←hb,pow_succ 13 k] at hn
      linarith only [hn]
    change a%13≠0 ∨ b%13≠0 at hp
    have hp' : u%13≠0 ∨ v%13≠0 := by omega
    have ho' : k=0 ∨ oriented (u,v) := by
      cases k with
      | zero => simp
      | succ j =>
        right
        have hh : (u^2+v^2)%13=0 := by rw [hn',pow_succ]; omega
        rcases lines13 u v hh with h|h
        · exact h
        · exfalso; omega
    rw [←he]
    exact mul_orb (ih _ hn' hp' ho')

def canon (p : P) : ℕ × ℕ :=
  (min p.1.natAbs p.2.natAbs, max p.1.natAbs p.2.natAbs)

lemma canon_rot (p : P) : canon (rot p) = canon p := by
  simp [canon,rot,min_comm,max_comm]

lemma canon_sw (p : P) : canon (sw p) = canon p := by simp [canon,sw,min_comm,max_comm]

lemma canon_orb {p q : P} (h : Orb p q) : canon p=canon q := by
  rcases h with h|h|h|h <;> simp [h,canon_rot]

lemma primitive (k : ℕ) (p : P) (hn : p.1^2+p.2^2=2*13^(k+1))
    (hp : p.1%13≠0 ∨ p.2%13≠0) : canon p=canon (z (k+1)) := by
  have hh : (p.1^2+p.2^2)%13=0 := by rw [hn,pow_succ]; omega
  rcases lines13 _ _ hh with h|h
  · exact canon_orb (descend _ p hn hp (Or.inr h))
  · rw [← canon_sw p]
    apply canon_orb (descend _ (sw p) _ hp.symm (Or.inr h))
    simpa [sw,add_comm] using hn

def C (s : ℕ) : Set (ℕ × ℕ) := {p | p.1%6=5 ∧ p.2%6=5 ∧ p.1<p.2 ∧
  p.1^2+p.2^2=2*169^s}

lemma finiteC (s : ℕ) : (C s).Finite := by
  apply ((Set.finite_Iic (2*169^s)).prod (Set.finite_Iic (2*169^s))).subset
  rintro ⟨a,b⟩ ⟨_,_,_,hn⟩
  change a^2+b^2=2*169^s at hn
  change a ≤ _ ∧ b ≤ _
  constructor <;> nlinarith [Nat.le_self_pow (by decide : 2≠0) a, Nat.le_self_pow (by decide : 2≠0) b]

def scale (p : ℕ × ℕ) : ℕ × ℕ := (13*p.1,13*p.2)

lemma injScale : Function.Injective scale := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [scale] using h

lemma scaleC (s : ℕ) : scale '' C s ⊆ C (s+1) := by
  rintro _ ⟨⟨a,b⟩,⟨ha,hb,hl,hn⟩,rfl⟩
  change a%6=5 at ha
  change b%6=5 at hb
  change a<b at hl
  change a^2+b^2=2*169^s at hn
  refine ⟨?_,?_,?_,?_⟩
  · change (13*a)%6=5; omega
  · change (13*b)%6=5; omega
  · change 13*a<13*b; omega
  · change (13*a)^2+(13*b)^2=2*169^(s+1)
    rw [pow_succ 169]; linarith only [hn]

lemma normPow (s : ℕ) : (13:ℤ)^(2*s)=169^s := by rw [pow_mul]; norm_num

lemma coverC (s : ℕ) : C (s+1) ⊆ insert (canon (z (2*(s+1)))) (scale '' C s) := by
  rintro ⟨a,b⟩ ⟨ha,hb,hl,hn⟩
  change a%6=5 at ha
  change b%6=5 at hb
  change a<b at hl
  change a^2+b^2=2*169^(s+1) at hn
  by_cases h : a%13=0 ∧ b%13=0
  · right
    obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero h.1
    obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero h.2
    refine ⟨(u,v),⟨?_,?_,?_,?_⟩,rfl⟩
    · change u%6=5; omega
    · change v%6=5; omega
    · change u<v; omega
    · change u^2+v^2=2*169^s
      rw [pow_succ 169] at hn
      linarith only [hn]
  · left
    have hh : ((a:ℤ)^2+(b:ℤ)^2)=2*(169:ℤ)^(s+1) := by exact_mod_cast hn
    rw [←normPow] at hh
    have hp : (a:ℤ)%13≠0 ∨ (b:ℤ)%13≠0 := by omega
    have he := primitive (2*s+1) ((a:ℤ),(b:ℤ)) (by convert hh using 1; ring_nf) hp
    simpa [canon, Nat.min_eq_left hl.le, Nat.max_eq_right hl.le, Nat.mul_add] using he

lemma countMono : Monotone (fun s => (C s).ncard) := by
  apply monotone_nat_of_le_succ
  intro s
  simpa [Set.ncard_image_of_injective _ injScale] using Set.ncard_le_ncard (scaleC s) (finiteC _)

lemma countStep (s : ℕ) : (C (s+1)).ncard ≤ (C s).ncard+1 := by
  exact (Set.ncard_le_ncard (coverC s) (((finiteC s).image scale).insert _)).trans
    ((Set.ncard_insert_le _ _).trans_eq (by rw [Set.ncard_image_of_injective _ injScale]))

lemma zNorm (k : ℕ) : (z k).1^2+(z k).2^2=2*13^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [z,mul,pow_succ (13:ℤ)]
    linarith only [ih]

lemma zPrim (k : ℕ) : (2*(z k).1+3*(z k).2)%13 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [z,mul]
    omega

def w (j : ℕ) := z (4*j+2)

lemma wNext (j : ℕ) : w (j+1) =
    (-119*(w j).1-120*(w j).2,120*(w j).1-119*(w j).2) := by
  unfold w
  rw [show 4*(j+1)+2=4*j+2+4 by omega]
  ext <;> simp [z,mul] <;> ring

lemma wMod (j : ℕ) : (w j).1%6=5 ∧ (w j).2%6=5 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [wNext]
    change (-119*(w j).1-120*(w j).2)%6=5 ∧ (120*(w j).1-119*(w j).2)%6=5
    constructor <;> omega

lemma quadrant (j : ℕ) : ∃ i, j ≤ i ∧ 0 < (w i).1 ∧ 0 < (w i).2 := by
  by_contra! h
  have hm := (wMod j).1
  have h0 := h (j+0) (by omega)
  simp only [Nat.add_zero] at h0
  have h1 := h (j+1) (by omega)
  simp only [Nat.add_succ, Nat.add_zero, wNext] at h1
  have h2 := h (j+2) (by omega)
  simp only [Nat.add_succ, Nat.add_zero, wNext] at h2
  have h3 := h (j+3) (by omega)
  simp only [Nat.add_succ, Nat.add_zero, wNext] at h3
  have h4 := h (j+4) (by omega)
  simp only [Nat.add_succ, Nat.add_zero, wNext] at h4
  have h5 := h (j+5) (by omega)
  simp only [Nat.add_succ, Nat.add_zero, wNext] at h5
  have h6 := h (j+6) (by omega)
  simp only [Nat.add_succ, Nat.add_zero, wNext] at h6
  have h7 := h (j+7) (by omega)
  simp only [Nat.add_succ, Nat.add_zero, wNext] at h7
  have hx : (w j).1<0 ∨ 0<(w j).1 := by omega
  clear hm
  rcases hx with hx|hx <;> omega

lemma increase (j : ℕ) (ha : 0<(w j).1) (hb : 0<(w j).2) :
    (C (2*j)).ncard < (C (2*j+1)).ncard := by
  let a := (w j).1.natAbs
  let b := (w j).2.natAbs
  have ea : (a:ℤ)=(w j).1 := by dsimp [a]; omega
  have eb : (b:ℤ)=(w j).2 := by dsimp [b]; omega
  have hn := zNorm (4*j+2)
  have hp := zPrim (4*j+2)
  change (2*(w j).1+3*(w j).2)%13 ≠ 0 at hp
  change (w j).1^2+(w j).2^2=2*13^(4*j+2) at hn
  rw [show 4*j+2=2*(2*j+1) by omega,normPow,←ea,←eb] at hn
  have he : a^2+b^2=2*169^(2*j+1) := by exact_mod_cast hn
  have hne : a≠b := by
    intro hab
    have hn0 : ((a:ℤ)^2+(b:ℤ)^2)%13=0 := by rw [hn,pow_succ 169]; omega
    rcases lines13 _ _ hn0 with h|h <;> omega
  have hm := wMod j
  have hma : a%6=5 := by omega
  have hmb : b%6=5 := by omega
  have hc : (min a b,max a b) ∈ C (2*j+1) := by
    rcases lt_or_gt_of_ne hne with h|h
    · simpa only [min_eq_left h.le,max_eq_right h.le] using
        (show (a,b) ∈ C (2*j+1) from ⟨hma,hmb,h,he⟩)
    · simpa only [min_eq_right h.le,max_eq_left h.le] using
        (show (b,a) ∈ C (2*j+1) from ⟨hmb,hma,h,by simpa [add_comm] using he⟩)
  have hf : (min a b,max a b) ∉ scale '' C (2*j) := by
    rintro ⟨⟨u,v⟩,_,hu⟩
    change (13*u,13*v)=(min a b,max a b) at hu
    rcases le_total a b with h|h <;> simp [h] at hu <;> omega
  have hs := Set.ncard_le_ncard (Set.insert_subset hc (scaleC (2*j))) (finiteC _)
  rw [Set.ncard_insert_of_notMem hf ((finiteC _).image _),Set.ncard_image_of_injective _ injScale] at hs
  omega

lemma allCounts (n : ℕ) : ∃ s, (C s).ncard=n := by
  have hu (m : ℕ) : ∃ s, m ≤ (C s).ncard := by
    induction m with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨j,hj,ha,hb⟩ := quadrant s
      have h := countMono (show s ≤ 2*j by omega)
      exact ⟨2*j+1,by have := increase j ha hb; dsimp at h; omega⟩
  have h0 : C 0=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ ⟨ha,_,_,hn⟩
    change a%6=5 at ha
    change a^2+b^2=2*169^0 at hn
    have : 5 ≤ a := by omega
    nlinarith
  classical
  obtain ⟨s,hs⟩ := hu n
  induction s with
  | zero => exact ⟨0,by simp [h0] at hs ⊢; omega⟩
  | succ s ih =>
    by_cases h : n ≤ (C s).ncard
    · exact ih h
    · exact ⟨s+1,by have := countStep s; omega⟩

def val (a : ℕ) := a^2/24

lemma valEq (a : ℕ) (ha : a%6=5) : a^2=24*val a+1 := by
  have h : a^2%24=1 := by
    have hh : a=12*(a/12)+5 ∨ a=12*(a/12)+11 := by omega
    rcases hh with h|h <;> conv_lhs => rw [h]
    all_goals (ring_nf; omega)
  unfold val
  omega

lemma pentVal (a : ℕ) (ha : a%6=5) : IsPentagonal (val a) := by
  refine ⟨a/6+1,by omega,?_⟩
  have h := valEq a ha
  have h1 : a=6*(a/6)+5 := by omega
  have h2 : 3*(a/6+1)-1=3*(a/6)+2 := by omega
  rw [h2]
  conv_lhs at h => rw [h1]
  nlinarith only [h]

lemma fromPent {m : ℕ} (h : IsPentagonal m) : ∃ a, a%6=5 ∧ a^2=24*m+1 := by
  obtain ⟨k,hk,he⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  refine ⟨6*k+5,by omega,?_⟩
  rw [show 3*(k+1)-1=3*k+2 by omega] at he
  nlinarith only [he]

lemma familyEq (s : ℕ) : 2*169^s=24*(169^s/12)+2 := by
  have h : 169^s%12=1 := by
    induction s with
    | zero => decide
    | succ s ih => rw [pow_succ]; omega
  omega

lemma reprCount (s : ℕ) : (C s).ncard=(representations (169^s/12)).ncard := by
  apply Set.ncard_congr (fun p _ => (val p.1,val p.2))
  · rintro ⟨a,b⟩ ⟨ha,hb,hl,hn⟩
    change a%6=5 at ha
    change b%6=5 at hb
    change a<b at hl
    change a^2+b^2=2*169^s at hn
    have ea := valEq a ha
    have eb := valEq b hb
    have h5 : 5 ≤ a := by omega
    refine ⟨?_,?_,pentVal _ ha,pentVal _ hb,?_⟩
    · change 0<val a; nlinarith
    · change val a<val b; nlinarith
    · change val a+val b=_; have := familyEq s; omega
  · rintro ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb,_,_⟩ ⟨hc,hd,_,_⟩ h
    change (val a,val b)=(val c,val d) at h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    have ea := valEq a ha
    have eb := valEq b hb
    have ec := valEq c hc
    have ed := valEq d hd
    rw [h1] at ea
    rw [h2] at eb
    exact Prod.ext (by dsimp; nlinarith) (by dsimp; nlinarith)
  · rintro ⟨m,n⟩ ⟨_,hl,hm,hn,hs⟩
    obtain ⟨a,ha,ea⟩ := fromPent hm
    obtain ⟨b,hb,eb⟩ := fromPent hn
    change m<n at hl
    change m+n=_ at hs
    have ev := valEq a ha
    have ew := valEq b hb
    refine ⟨(a,b),⟨ha,hb,?_,?_⟩,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    · change a<b; nlinarith
    · change a^2+b^2=_; have := familyEq s; omega

end OMAa332989

theorem OMA.solution : type_of% @OMA.S_oeis_a332989.main := by
  intro n _
  obtain ⟨s,h⟩ := OMAa332989.allCounts n
  exact ⟨_, (OMAa332989.reprCount s).symm.trans h⟩
