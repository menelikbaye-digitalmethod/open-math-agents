import OMAStatements.S_mo_485450
import Mathlib
open CategoryTheory OMA.S_mo_485450

theorem OMA.solution : type_of% @OMA.S_mo_485450.main := by
  intro C cat Cov comp G D P X Y iG iD T A B E f b fn bn fe be tm am _ _ hp ht hf hi hd hc U
  classical
  obtain ⟨V,a,ha,⟨p⟩⟩ := hp U
  obtain ⟨W,c,hc',x,hx⟩ := hf V (b V p)
  let base := P.r c p
  have hb : f W x = b W base := hx.trans (bn c p)
  let g {Z : C} (j : Z ⟶ W) (q : P.F Z) := (ht Z (P.r j base) q).exists.choose
  have hg {Z : C} (j : Z ⟶ W) (q : P.F Z) : T.op Z (g j q) (P.r j base) = q := (ht Z _ q).exists.choose_spec
  have gu {Z : C} (j : Z ⟶ W) (q : P.F Z) (t : G.F Z) (h : T.op Z t (P.r j base) = q) : t = g j q := (ht Z _ q).unique h (hg j q)
  let s : Lift T A f b W := { val := fun j q => A.op _ (g j q) (X.r j x), nat := by
                                intro Z Z' j k q
                                rw [A.nat, X.comp]; congr 1; apply gu; rw [P.comp, ← T.nat, hg]
                              equiv := by
                                intro Z j t q
                                rw [← am]; congr 1; symm; apply gu; rw [tm, hg]
                              liesOver := by
                                intro Z j q
                                rw [fe, ← fn, hb, bn, ← be, hg] }
  refine ⟨W,c ≫ a,comp c a hc' ha,s,?_⟩
  intro Z k
  let L (d : D.F Z) : Lift T A f b Z := { val := fun j q => E.op _ (D.r j d) (s.val (j ≫ k) q), nat := by
                                            intro H H' j t q
                                            rw [E.nat, s.nat, D.comp, Category.assoc]
                                          equiv := by intros; rw [s.equiv, hc]
                                          liesOver := by intros; rw [hi, s.liesOver] }
  let q := P.r k base
  have ev (d : D.F Z) : (L d).val (𝟙 Z) q = E.op Z d (s.val k q) := by simp [L, D.idr]
  have inj : Function.Injective L := by
    intro d e h
    have he := congrArg (fun l : Lift T A f b Z => l.val (𝟙 Z) q) h
    change (L d).val (𝟙 Z) q = (L e).val (𝟙 Z) q at he
    rw [ev, ev] at he
    exact (hd Z _ _ (hi Z e _).symm).unique he rfl
  have sur : Function.Surjective L := by
    intro l
    obtain ⟨d,hh,_⟩ := hd Z (s.val k q) (l.val (𝟙 Z) q) (by rw [s.liesOver,l.liesOver])
    refine ⟨d,?_⟩
    have he : (L d).val (𝟙 Z) q = l.val (𝟙 Z) q := (ev d).trans hh
    have he' {H : C} (j : H ⟶ Z) : (L d).val j (P.r j q) = l.val j (P.r j q) := by
      have h := congrArg (X.r j) he
      simpa only [(L d).nat,l.nat,Category.comp_id] using h
    have extL (v w : Lift T A f b Z) (h : ∀ H (j : H ⟶ Z) p, v.val j p = w.val j p) : v = w := by
      cases v; cases w; congr; funext H j p; exact h H j p
    apply extL
    intro H j r
    obtain ⟨t,ht',_⟩ := ht H (P.r j q) r
    rw [← ht', (L d).equiv, l.equiv, he']
  exact ⟨Equiv.ofBijective L ⟨inj,sur⟩,by intros; rfl⟩
