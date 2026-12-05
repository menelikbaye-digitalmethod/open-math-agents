import OMAStatements.S_mo_396178
import Mathlib
open OMA.S_mo_396178
universe u
variable {H G X P T : Type u} [Group H] [Group G] [MulAction H X] [MulAction H P] [MulAction G P] [MulAction H T] {c : Context H G X P}
private theorem eqv (c : Context H G X P) : Equivalence (OrbitRel c) where
  refl a := ⟨1, by simp [c.one], by simp⟩
  symm := by
    rintro a b ⟨g,hx,hp⟩
    exact ⟨g⁻¹, by simp [hx,c.mul,c.one], by simp [hp]⟩
  trans := by
    rintro a b d ⟨g,hx,hp⟩ ⟨k,hy,hs⟩
    exact ⟨k*g, by simp [hy,hx,c.mul], by simp [hs,hp,mul_smul]⟩
private theorem relOf {a b : X × P} (h : Quot.mk (OrbitRel c) a = Quot.mk _ b) : OrbitRel c a b := by
  let s : Setoid (X × P) := ⟨_, eqv c⟩
  exact @Quotient.exact _ s _ _ h
private theorem sameP {x y : X} {p : P} (e : Quot.mk (OrbitRel c) (x,p) = Quot.mk _ (y,p)) : x = y := by
  obtain ⟨g,hx,hp⟩ := relOf e
  have hg := (c.principal p p).unique hp.symm (one_smul G p)
  simpa [hg,c.one] using hx.symm
private theorem adjust (z : Twist c) (p : P) : ∃ x : X, Quot.mk _ (x,p) = z := by
  induction z using Quot.ind with | _ a =>
    obtain ⟨g,hg,-⟩ := c.principal a.2 p
    exact ⟨_, (Quot.sound (show OrbitRel c a (c.r a.1 g⁻¹,p) from ⟨g,rfl,hg.symm⟩)).symm⟩
private noncomputable def coord (z : Twist c) (p : P) := Classical.choose (adjust z p)
private theorem spec (z : Twist c) (p : P) : Quot.mk _ (coord z p,p) = z := Classical.choose_spec (adjust z p)
private def bp (d : Datum c T) (q : d.Q) := (d.base q,d.p q)
private theorem bij (d : Datum c T) : Function.Bijective (bp d) := by
  letI := d.ga
  constructor
  · intro q r e
    obtain ⟨g,hg,-⟩ := d.principal q r (congrArg Prod.fst e)
    have he : g • d.p q = d.p q := (d.pg g q).symm.trans ((congrArg d.p hg).trans (congrArg Prod.snd e).symm)
    have h1 := (c.principal (d.p q) (d.p q)).unique he (one_smul G _)
    simpa [h1] using hg
  · rintro ⟨t,p⟩
    obtain ⟨q,hq⟩ := d.cover t
    obtain ⟨g,hg,-⟩ := c.principal (d.p q) p
    exact ⟨g • q, Prod.ext ((d.bg g q).trans hq) ((d.pg g q).trans hg)⟩
theorem OMA.solution : type_of% @OMA.S_mo_396178.main := by
  classical
  intro H G X P T _ _ _ _ _ _ c
  constructor
  · intro d
    letI := d.ha
    letI := d.ga
    choose s hs using d.cover
    let f := fun t => Quot.mk (OrbitRel c) (d.x (s t), d.p (s t))
    have rep : Represents d f := by
      intro q
      obtain ⟨g,hg,-⟩ := d.principal (s (d.base q)) q (hs _)
      exact Quot.sound ⟨g, (congrArg d.x hg).symm.trans (d.xg _ _), (congrArg d.p hg).symm.trans (d.pg _ _)⟩
    refine ⟨f, ⟨?_, rep⟩, ?_⟩
    · intro h t
      change f (h • t) = Quot.mk _ (h • d.x (s t),h • d.p (s t))
      simpa only [d.bh,hs,d.xh,d.ph] using rep (h • s t)
    · intro k hk
      funext t
      simpa only [hs] using hk.2 (s t)
  constructor
  · intro f hf
    let ga : MulAction G (T × P) := { smul := fun g a => (a.1,g • a.2), one_smul := fun a => Prod.ext rfl (one_smul G a.2), mul_smul := fun g k a => Prod.ext rfl (mul_smul g k a.2) }
    refine ⟨{ Q := T × P, ha := inferInstance, ga := ga, base := Prod.fst,
              x := fun a => coord (f a.1) a.2, p := Prod.snd,
              comm := ?_, bh := by intros; rfl, ph := by intros; rfl, xh := ?_,
              bg := by intros; rfl, pg := by intros; rfl, xg := ?_, cover := ?_, principal := ?_ }, ?_⟩
    · intro h g q
      exact Prod.ext rfl (c.hp h g q.2)
    · intro h q
      apply sameP (c := c) (p := h • q.2)
      exact (spec _ _).trans ((hf _ _).trans (congrArg (shift c h) (spec (f q.1) q.2)).symm)
    · intro g q
      apply sameP (c := c) (p := g • q.2)
      exact (spec _ _).trans ((spec (f q.1) q.2).symm.trans (Quot.sound ⟨g,rfl,rfl⟩))
    · exact fun t => ⟨(t,c.inhabitedP.some),rfl⟩
    · intro q r e
      obtain ⟨g,hg,hu⟩ := c.principal q.2 r.2
      exact ⟨g,Prod.ext e hg,fun k hk => hu k (congrArg Prod.snd hk)⟩
    · exact fun q => (spec _ _).symm
  · intro a b f ha hb
    let ea := Equiv.ofBijective _ (bij a)
    let eb := Equiv.ofBijective _ (bij b)
    let e := ea.trans eb.symm
    have key (q) : bp b (e q) = bp a q := eb.apply_symm_apply _
    have kb (q) := congrArg Prod.fst (key q)
    have kp (q) := congrArg Prod.snd (key q)
    change ∀ q, b.base (e q) = a.base q at kb
    change ∀ q, b.p (e q) = a.p q at kp
    letI := a.ha; letI := b.ha; letI := a.ga; letI := b.ga
    refine ⟨e,?_,?_,?_⟩
    · intro h q
      apply (bij b).1
      exact Prod.ext (by simp only [bp,kb,a.bh,b.bh]) (by simp only [bp,kp,a.ph,b.ph])
    · intro g q
      apply (bij b).1
      exact Prod.ext (by simp only [bp,kb,a.bg,b.bg]) (by simp only [bp,kp,a.pg,b.pg])
    · intro q
      refine ⟨kb q,?_,kp q⟩
      have hh := (hb (e q)).symm
      rw [kb,kp] at hh
      exact sameP (hh.trans (ha q))
