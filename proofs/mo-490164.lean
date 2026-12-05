import OMAStatements.S_mo_490164
import Mathlib
open OMA.S_mo_490164
private theorem nz (a b c : ℂ) (h : (a,b,c) ≠ (0 : V)) : (starRingEnd ℂ) a*a+(starRingEnd ℂ) b*b+(starRingEnd ℂ) c*c ≠ 0 := by
  intro e
  have p := congrArg Complex.re e
  simp [Complex.mul_re, Complex.add_re] at p
  apply h
  apply Prod.ext <;> try apply Prod.ext
  all_goals apply Complex.ext <;> simp <;> nlinarith [sq_nonneg a.re,sq_nonneg a.im,sq_nonneg b.re,sq_nonneg b.im,sq_nonneg c.re,sq_nonneg c.im]
private theorem symbol (p q r P Q R : ℂ) (hn : P*p+Q*q+R*r ≠ 0) :
    Function.Injective (w0 (p,q,r)) ∧
    (∀ y, w1 (p,q,r) y = 0 ↔ ∃ a, w0 (p,q,r) a = y) ∧
    Function.Surjective (w2 (p,q,r)) ∧
    (∀ a z, w2 (p,q,r) z = 0 ↔ ∃! y, w2 (P,Q,R) y = a ∧ w1 (p,q,r) y = z) := by
  let n := P*p+Q*q+R*r
  have hn' : n ≠ 0 := hn
  constructor
  · intro a b h
    change (p*a,q*a,r*a) = (p*b,q*b,r*b) at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h,i,j⟩
    apply (mul_left_cancel₀ hn')
    dsimp only [n]; linear_combination P*h+Q*i+R*j
  constructor
  · rintro ⟨u,v,w⟩
    constructor
    · intro h
      change (q*w-r*v,r*u-p*w,p*v-q*u) = (0,0,0) at h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨h,i,j⟩
      refine ⟨(P*u+Q*v+R*w)/n, ?_⟩
      apply Prod.ext <;> try apply Prod.ext
      all_goals dsimp only [w0]; field_simp [hn']; dsimp only [n]
      · linear_combination Q*j-R*i
      · linear_combination R*h-P*j
      · linear_combination P*i-Q*h
    · rintro ⟨a,e⟩; rw [← e]
      apply Prod.ext <;> try apply Prod.ext
      all_goals dsimp [w1,w0]; ring
  constructor
  · intro a; refine ⟨(P*a/n,Q*a/n,R*a/n), ?_⟩
    dsimp only [w2]; field_simp [hn']; dsimp only [n]; ring
  · rintro a ⟨u,v,w⟩
    constructor
    · intro h
      change p*u+q*v+r*w=0 at h
      let f := (p*a-Q*w+R*v)/n
      let g := (q*a-R*u+P*w)/n
      let k := (r*a-P*v+Q*u)/n
      refine ⟨(f,g,k), ⟨?_,?_⟩, ?_⟩
      · dsimp only [w2,f,g,k]; field_simp [hn']; dsimp only [n]; ring
      · apply Prod.ext <;> try apply Prod.ext
        all_goals dsimp only [w1,f,g,k]; field_simp [hn']; dsimp only [n]
        · linear_combination -P*h
        · linear_combination -Q*h
        · linear_combination -R*h
      · rintro ⟨l,m,o⟩ ⟨i,j⟩
        change P*l+Q*m+R*o=a at i
        change (q*o-r*m,r*l-p*o,p*m-q*l) = (u,v,w) at j
        simp only [Prod.mk.injEq] at j
        rcases j with ⟨j,s,t⟩
        apply Prod.ext <;> try apply Prod.ext
        all_goals dsimp only [f,g,k]; field_simp [hn']; dsimp only [n]
        · linear_combination p*i-Q*t+R*s
        · linear_combination q*i-R*j+P*t
        · linear_combination r*i-P*s+Q*j
    · rintro ⟨⟨l,m,o⟩,⟨_,e⟩,_⟩
      rw [← e]; dsimp [w2,w1]; ring
theorem OMA.solution : type_of% @OMA.S_mo_490164.main := by
  rintro ⟨p,q,r⟩ hx
  obtain ⟨h0,h1,h2,h3⟩ := symbol p q r _ _ _ (nz p q r hx)
  refine ⟨h0,h1,h2,h3,?_⟩
  intro surj
  obtain ⟨z,hz⟩ := h2 1
  obtain ⟨⟨l,m,o⟩,e⟩ := surj (0,z)
  have he := congrArg Prod.snd e
  change w1 (p,q,r) (l,m,o) = z at he
  rw [← he] at hz
  have hh : w2 (p,q,r) (w1 (p,q,r) (l,m,o)) = 0 := by dsimp [w1,w2]; ring
  exact zero_ne_one (hh.symm.trans hz)
