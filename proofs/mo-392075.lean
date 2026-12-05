import OMAStatements.S_mo_392075
import Mathlib
open OMA.S_mo_392075 Set TopologicalSpace
private def pref {A : Type*} (p : ℕ → A) (n : ℕ) := List.ofFn fun i : Fin n => p i
private theorem stepP {A : Type*} (p : ℕ → A) (n : ℕ) : pref p (n+1) = pref p n ++ [p n] := @List.ofFn_succ_last _ n (fun i => p i)
private theorem memC {A : Type*} (p : ℕ → A) (h : List A) : p ∈ cyl h ↔ ∀ i : Fin h.length, p i = h[i.val] := by
  unfold cyl
  simp only [mem_setOf_eq]
  constructor
  · intro e i
    simpa using congrArg (fun l => l[i.val]?) e
  · intro e
    apply List.ext_getElem <;> simp_all
private theorem extendC {A : Type*} [Nonempty A] (h : List A) : (cyl h).Nonempty := by
  classical
  exact ⟨fun n => if hn : n < h.length then h[n] else Classical.ofNonempty, (memC _ _).2 (by simp)⟩
private theorem prefixC {A : Type*} {a b : List A} (e : a <+: b) : cyl b ⊆ cyl a := by
  obtain ⟨t,rfl⟩ := e
  intro p hp
  apply (memC _ _).2
  intro i
  simpa [List.getElem_append_left] using (memC _ _).1 hp ⟨i, by simp; omega⟩
private theorem cylPref {A : Type*} (p : ℕ → A) (n : ℕ) : p ∈ cyl (pref p n) := (memC _ _).2 (by simp [pref])
private theorem eqPref {A : Type*} {p : ℕ → A} {h : List A} (hp : p ∈ cyl h) : pref p h.length = h := hp
private theorem toPref {A : Type*} {p : ℕ → A} {a : List A} (ha : p ∈ cyl a) {n : ℕ} (hn : a.length ≤ n) : a <+: pref p n := by
  induction n, hn using Nat.le_induction with
  | base => rw [eqPref ha]
  | succ n _ ih => rw [stepP]; exact ih.trans ⟨_,rfl⟩
private theorem chainPoint {A : Type*} [Nonempty A] (h : ℕ → List A) (hc : ∀ n, h n <+: h (n+1)) : ∃ p, ∀ n, p ∈ cyl (h n) := by
  classical
  have H : Monotone (fun n => (h n).length) := monotone_nat_of_le_succ fun n => (hc n).length_le
  have sub (i j : ℕ) (e : i ≤ j) : h i <+: h j := by
    induction j, e using Nat.le_induction with
    | base => exact ⟨[],by simp⟩
    | succ j _ ih => exact ih.trans (hc j)
  let k (i : ℕ) := if e : ∃ n, i < (h n).length then e.choose else 0
  let p (i : ℕ) := ((h (k i))[i]?).getD Classical.ofNonempty
  refine ⟨p, fun n => (memC _ _).2 fun i => ?_⟩
  have ex : ∃ m, i.val < (h m).length := ⟨n,i.isLt⟩
  have hk : i.val < (h (k i)).length := by simpa [k,ex] using ex.choose_spec
  obtain ⟨q,hq⟩ := extendC (h (max n (k i)))
  have a := (memC _ _).1 (prefixC (sub n _ (le_max_left ..)) hq) i
  have b := (memC _ _).1 (prefixC (sub (k i) _ (le_max_right ..)) hq) ⟨i,hk⟩
  simpa [p,List.getElem?_eq_getElem hk] using b.symm.trans a

theorem OMA.solution : type_of% @OMA.S_mo_392075.main := by
  classical
  intro X _ _
  constructor
  · rintro ⟨S,hs,win⟩
    let A := Move X
    let top : A := ⟨univ,isOpen_univ,univ_nonempty⟩
    letI : Nonempty A := ⟨top⟩
    let z (h : List A) := h.foldl (fun (a : List A × A) u => let v := if u.val ⊆ a.2.val then u else a.2; (a.1 ++ [v], S a.1 v)) ([],top)
    let mv (h : List A) (u : A) := if u.val ⊆ (z h).2.val then u else (z h).2
    have step (h : List A) (u : A) : z (h ++ [u]) = ((z h).1 ++ [mv h u], S (z h).1 (mv h u)) := by simp [z,List.foldl_append,mv]
    let u (p : ℕ → A) (n : ℕ) := mv (pref p n) (p n)
    have eh (p : ℕ → A) (n : ℕ) : (z (pref p n)).1 = pref (u p) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [stepP,step,stepP,← ih]
    have ev (p : ℕ → A) (n : ℕ) : (z (pref p (n+1))).2 = S (pref (u p) n) (u p n) := by rw [stepP,step]; simp [eh,u]
    have leu (h : List A) (a : A) : (mv h a).val ⊆ (z h).2.val := by dsimp [mv]; split <;> simp_all
    have legal (p : ℕ → A) : ∀ n, (u p (n+1)).val ⊆ (S (pref (u p) n) (u p n)).val := fun n => (ev p n) ▸ leu _ _
    choose f hf using fun p => win (u p) (legal p)
    have inside (h : List A) {p : ℕ → A} (hp : p ∈ cyl h) : f p ∈ (z h).2.val := by
      rw [← eqPref hp]; generalize h.length = n
      cases n with
      | zero => trivial
      | succ n => rw [ev]; exact hf p n
    have refineU (h : List A) (V : A) (hv : V.val ⊆ (z h).2.val) : f '' cyl (h ++ [V]) ⊆ V.val := by
      rintro _ ⟨p,hp,rfl⟩
      have H := inside _ hp
      rw [step] at H
      simpa only [mv,if_pos hv] using hs _ _ H
    let B := {U : Set (ℕ → A) | ∃ h : List A, ∃ V : Set X, IsOpen V ∧ U = cyl h ∩ f ⁻¹' V}
    let T := TopologicalSpace.generateFrom B
    have base : @IsTopologicalBasis _ T B := by
      constructor
      case eq_generateFrom => rfl
      · rintro U ⟨h,V,hV,rfl⟩ W ⟨k,D,hD,rfl⟩ p ⟨⟨ph,pV⟩,pk,pD⟩
        wlog e : h.length ≤ k.length generalizing h k V D
        · obtain ⟨L,hL,pL,sub⟩ := this k D hD h V hV pk pD ph pV (by omega)
          exact ⟨L,hL,pL,by simpa [inter_comm] using sub⟩
        have sub : cyl k ⊆ cyl h := by
          intro q hq; apply (memC _ _).2; intro i
          exact ((memC _ _).1 hq ⟨i,lt_of_lt_of_le i.isLt e⟩).trans (((memC _ _).1 pk ⟨i,lt_of_lt_of_le i.isLt e⟩).symm.trans ((memC _ _).1 ph i))
        exact ⟨_,⟨k,V ∩ D,hV.inter hD,rfl⟩,⟨pk,pV,pD⟩,fun q ⟨qk,qv,qd⟩ => ⟨⟨sub qk,qv⟩,qk,qd⟩⟩
      · apply eq_univ_of_forall; intro p; exact mem_sUnion.2 ⟨_,⟨[],univ,isOpen_univ,rfl⟩,by simp [cyl]⟩
    have piB (U) (o : @IsOpen _ T U) (ne : U.Nonempty) : ∃ h, cyl h ⊆ U := by
      obtain ⟨p,hp⟩ := ne
      obtain ⟨_,⟨h,V,hV,rfl⟩,⟨ph,pV⟩,sub⟩ := base.exists_subset_of_mem_open hp o
      let W : A := ⟨(z h).2.val ∩ V,(z h).2.property.1.inter hV,⟨f p,inside h ph,pV⟩⟩
      exact ⟨h ++ [W], fun q hq => sub ⟨prefixC ⟨[W],rfl⟩ hq,(refineU h W inter_subset_left ⟨q,hq,rfl⟩).2⟩⟩
    have denseC (h : List A) : (z h).2.val ⊆ closure (f '' cyl h) := by
      intro x hx; apply mem_closure_iff.2; intro V hV xv
      let W : A := ⟨(z h).2.val ∩ V,(z h).2.property.1.inter hV,⟨x,hx,xv⟩⟩
      obtain ⟨p,hp⟩ := extendC (h ++ [W])
      exact ⟨f p,(refineU h W inter_subset_left ⟨p,hp,rfl⟩).2,p,prefixC ⟨[W],rfl⟩ hp,rfl⟩
    refine ⟨A,inferInstance,T,f,⟨fun h => base.isOpen (by exact ⟨h,univ,isOpen_univ,by simp⟩),piB⟩,continuous_def.2 (fun V o => base.isOpen ⟨[],V,o,by simp [cyl]⟩),fun x => closure_mono (image_subset_range ..) (denseC [] (Set.mem_univ x)),?_⟩
    intro U o ne; obtain ⟨h,sub⟩ := piB U o ne
    exact (z h).2.property.2.mono (interior_maximal ((denseC h).trans (closure_mono (image_mono sub))) (z h).2.property.1)
  · rintro ⟨A,ne,T,f,⟨oc,piB⟩,cf,df,sk⟩
    letI := T
    let D (h : List A) := interior (closure (f '' cyl h))
    have refineC (h : List A) (U : Move X) (hit : (U.val ∩ f '' cyl h).Nonempty) : ∃ k, h <+: k ∧ f '' cyl k ⊆ U.val := by
      obtain ⟨_,xu,p,ph,rfl⟩ := hit
      obtain ⟨k,hk⟩ := piB _ ((oc h).inter (U.property.1.preimage cf)) ⟨p,ph,xu⟩
      obtain ⟨q,hq⟩ := extendC k
      let l := pref q (max h.length k.length)
      have sub (a : List A) (ha : q ∈ cyl a) (le : a.length ≤ max h.length k.length) : a <+: l := by
        exact toPref ha le
      exact ⟨l,sub h (hk hq).1 (le_max_left ..),image_subset_iff.mpr fun p hp => (hk (prefixC (sub k hq (le_max_right ..)) hp)).2⟩
    let nextH (h : List A) (U : Move X) := if hit : (U.val ∩ f '' cyl h).Nonempty then (refineC h U hit).choose else h
    let H (l : List (Move X)) := l.foldl nextH ([] : List A)
    have HH (l) (a) : H (l ++ [a]) = nextH (H l) a := by simp [H,List.foldl_append]
    let S (l : List (Move X)) (a : Move X) : Move X := if hit : (a.val ∩ f '' cyl (H l)).Nonempty then
      ⟨a.val ∩ D (nextH (H l) a),a.property.1.inter isOpen_interior,by
        have sub := (refineC _ _ hit).choose_spec.2
        have nd := sk _ (oc (refineC _ _ hit).choose) (extendC _)
        obtain ⟨x,hx⟩ := nd
        obtain ⟨y,hy,hy'⟩ := mem_closure_iff.1 (interior_subset hx) _ isOpen_interior hx
        exact ⟨y,sub hy',by simpa [D,nextH,hit] using hy⟩⟩ else a
    refine ⟨S,fun l a => by dsimp [S]; split <;> simp,?_⟩
    intro u legal
    let k n := H (pref u n)
    have kn n : k (n+1) = nextH (k n) (u n) := by simp [k,stepP,HH]
    have hit (n) : ((u n).val ∩ f '' cyl (k n)).Nonempty := by
      induction n with
      | zero => obtain ⟨x,hx⟩ := (u 0).property.2; obtain ⟨_,hy,p,rfl⟩ := mem_closure_iff.1 (df x) _ (u 0).property.1 hx; exact ⟨_,hy,p,by change p ∈ cyl []; simp [cyl],rfl⟩
      | succ n ih =>
        obtain ⟨x,hx⟩ := (u (n+1)).property.2
        have hv := legal n hx
        change x ∈ (S (pref u n) (u n)).val at hv
        simp only [S,show H (pref u n) = k n from rfl,dif_pos ih] at hv
        exact mem_closure_iff.1 (interior_subset (s := closure (f '' cyl (k (n+1)))) (by simpa [kn] using hv.2)) _ (u (n+1)).property.1 hx
    have spec n : k n <+: k (n+1) ∧ f '' cyl (k (n+1)) ⊆ (u n).val := by simpa [kn,nextH,hit n] using (refineC _ _ (hit n)).choose_spec
    obtain ⟨p,hp⟩ := chainPoint k fun n => (spec n).1
    exact ⟨f p,fun n => legal n ((spec (n+1)).2 ⟨p,hp _,rfl⟩)⟩
