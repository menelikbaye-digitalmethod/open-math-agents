import OMAStatements.S_mo_25793
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_25793
universe v u w
-- Each profile records the realized labels. Intersect all pointed subobjects of its product.
theorem OMA.solution : type_of% @OMA.S_mo_25793.main := by
 intro D _ C _ _ G _ inter I Q cog c
 classical
 let L := Σ i, c ⟶ G.obj (Q i)
 let F (s : Set L) (l : s) := Q l.val.1
 let P (s : Set L) := ∏ᶜ F s
 let lim (s : Set L) := isLimitMapConeFanMkEquiv G (F s) _ (isLimitOfPreserves G (productIsProduct (F s)))
 let B (s : Set L) : Fan (fun l : s => G.obj (F s l)) := Fan.mk c (fun l => l.val.2)
 let b (s : Set L) : c ⟶ G.obj (P s) := (lim s).lift (B s)
 have bp (s : Set L) (l : s) : b s ≫ G.map (Pi.π (F s) l) = l.val.2 := (lim s).fac (B s) ⟨l⟩
 let S (s : Set L) (A : D) (f : A ⟶ P s) := Mono f ∧ ∃ z : c ⟶ G.obj A, z ≫ G.map f = b s
 choose M m hm down univ lift using fun s => inter (P s) (S s) (fun _ _ hf => hf.1)
 choose r hr using fun s => lift s c (b s) (fun _ _ hf => hf.2)
 refine ⟨Set L, M, r, ?_⟩
 intro X a
 let s : Set L := {l | ∃ h : X ⟶ Q l.1, a ≫ G.map h = l.2}
 choose H hH using fun l : s => l.property
 let t : X ⟶ P s := Pi.lift H
 let E (Y : D) (e : Y ⟶ X) := Mono e ∧ ∃ z : c ⟶ G.obj Y, z ≫ G.map e = a
 obtain ⟨Y,e,he,de,_,le⟩ := inter X E (fun _ _ h => h.1)
 obtain ⟨z,hz⟩ := le c a (fun _ _ h => h.2)
 have eqh (i : I) (h k : X ⟶ Q i) (hh : a ≫ G.map h = a ≫ G.map k) : e ≫ h = e ≫ k := by
  let d := equalizer.ι h k
  have hd : E _ d := by
   refine ⟨inferInstance, ?_⟩
   let limE := isLimitMapConeForkEquiv G (equalizer.condition h k) (isLimitOfPreserves G (equalizerIsEqualizer h k))
   exact ⟨limE.lift (Fork.ofι a hh), limE.fac (Fork.ofι a hh) WalkingParallelPair.zero⟩
  obtain ⟨p,hp⟩ := de _ d hd
  rw [← hp, Category.assoc, Category.assoc, equalizer.condition]
 have mt : Mono (e ≫ t) := by
  constructor
  intro T f g hfg
  apply (cancel_mono e).mp
  apply cog
  intro i h
  let l : s := ⟨⟨i,a ≫ G.map h⟩,h,rfl⟩
  have hh := eqh i (H l) h (hH l)
  have heq := congrArg (fun k => k ≫ Pi.π (F s) l) hfg
  simpa [Category.assoc,t,hh] using heq
 have zb : z ≫ G.map (e ≫ t) = b s := by
  apply (lim s).hom_ext
  rintro ⟨l⟩
  change (z ≫ G.map (e ≫ t)) ≫ G.map (Pi.π (F s) l) = b s ≫ G.map (Pi.π (F s) l)
  rw [bp, Category.assoc, ← G.map_comp, Category.assoc, show t ≫ Pi.π (F s) l = H l from Pi.lift_π _ _, G.map_comp, ← Category.assoc, hz, hH]
 obtain ⟨p,hp⟩ := down s Y (e ≫ t) ⟨mt,z,zb⟩
 refine ⟨s,p ≫ e,?_⟩
 haveI := mt
 have eqz : r s ≫ G.map p = z := by
  apply (cancel_mono (G.map (e ≫ t))).mp
  rw [Category.assoc, ← G.map_comp, hp, hr, zb]
 rw [G.map_comp, ← Category.assoc, eqz, hz]
