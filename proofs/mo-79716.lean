import OMAStatements.S_mo_79716

/-!
The product of separated shifts follows the construction of Tsukamoto, Tsutaya and Yoshinaga
(arXiv:2012.15372). A 2-marker gives a circle-valued clock. Its restriction to sufficiently
many coordinates produces an equivariant self-map of a free cyclic space that is homotopic
to a constant.
-/

namespace MarkerChains

open scoped BigOperators
open Function Finset

/- The empty list is the augmentation generator for ordered simplicial chains. -/
section Chains

variable {R : Type} [CommRing R] {X Y : Type}

private abbrev Chains (R X : Type) [CommRing R] := List X →₀ R

private noncomputable def simplex (l : List X) : Chains R X := Finsupp.single l 1

private noncomputable def lin {M : Type} [AddCommGroup M] [Module R M] (f : List X → M) :
    Chains R X →ₗ[R] M := Finsupp.lift M R (List X) f

@[simp] private theorem lin_simplex {M : Type} [AddCommGroup M] [Module R M]
    (f : List X → M) (l : List X) : lin f (simplex (R := R) l) = f l := by
  simp [lin, simplex]

private theorem chains_ext {M : Type} [AddCommGroup M] [Module R M]
    {f g : Chains R X →ₗ[R] M} (h : ∀ l, f (simplex l) = g (simplex l)) : f = g := by
  apply Finsupp.lhom_ext
  intro l a
  have he : Finsupp.single l a = a • simplex (R := R) l := by simp [simplex]
  simp [he, h]

private abbrev On (P : List X → Prop) : Submodule R (Chains R X) :=
  Finsupp.supported R R {l | P l}

private theorem simplex_on {P : List X → Prop} {l : List X} (h : P l) :
    simplex (R := R) l ∈ On P := Finsupp.single_mem_supported _ _ h

private theorem lin_on {P : List X → Prop} {M : Type} [AddCommGroup M] [Module R M]
    (S : Submodule R M) {f : Chains R X →ₗ[R] M}
    (h : ∀ l, P l → f (simplex l) ∈ S) {c : Chains R X} (hc : c ∈ On P) :
    f c ∈ S := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  apply S.sum_mem
  intro l hl
  have he : Finsupp.single l (c l) = c l • simplex (R := R) l := by simp [simplex]
  rw [he, map_smul]
  exact S.smul_mem _ (h l ((Finsupp.mem_supported _ _).mp hc hl))

private theorem lin_eq_on {P : List X → Prop} {M : Type} [AddCommGroup M] [Module R M]
    {f g : Chains R X →ₗ[R] M}
    (h : ∀ l, P l → f (simplex l) = g (simplex l)) {c : Chains R X} (hc : c ∈ On P) :
    f c = g c := by
  have h' := lin_on (LinearMap.ker (f - g)) (f := LinearMap.id) (fun l hl => by
    simpa [sub_eq_zero] using h l hl) hc
  simpa [sub_eq_zero] using h'

private theorem on_mono {P Q : List X → Prop} {c : Chains R X}
    (h : ∀ l, P l → Q l) (hc : c ∈ On P) : c ∈ On Q :=
  (Finsupp.mem_supported _ _).mpr fun l hl => h l ((Finsupp.mem_supported _ _).mp hc hl)

private noncomputable def onMap (f : X → Y) : Chains R X →ₗ[R] Chains R Y :=
  lin fun l => simplex (l.map f)

@[simp] private theorem onMap_simplex (f : X → Y) (l : List X) :
    onMap (R := R) f (simplex l) = simplex (l.map f) := lin_simplex _ _

private noncomputable def cons (x : X) : Chains R X →ₗ[R] Chains R X :=
  lin fun l => simplex (x :: l)

@[simp] private theorem cons_simplex (x : X) (l : List X) :
    cons (R := R) x (simplex l) = simplex (x :: l) := lin_simplex _ _

private noncomputable def faces : List X → Chains R X
  | [] => 0
  | x :: l => simplex l - cons x (faces l)

private noncomputable def boundary : Chains R X →ₗ[R] Chains R X := lin faces

@[simp] private theorem boundary_simplex (l : List X) :
    boundary (R := R) (simplex l) = faces l := lin_simplex _ _

private theorem boundary_cons (x : X) (c : Chains R X) :
    boundary (cons x c) = c - cons x (boundary c) := by
  suffices boundary.comp (cons x) =
      (LinearMap.id - (cons x).comp boundary : Chains R X →ₗ[R] Chains R X) from
    DFunLike.congr_fun this c
  apply chains_ext
  intro l
  simp [faces]

private theorem boundary_boundary (c : Chains R X) : boundary (boundary c) = 0 := by
  suffices (boundary.comp boundary : Chains R X →ₗ[R] Chains R X) = 0 from
    DFunLike.congr_fun this c
  apply chains_ext
  intro l
  induction l with
  | nil => simp [faces]
  | cons x l ih =>
    have h : boundary (faces (R := R) l) = 0 := by simpa using ih
    simp [faces, boundary_cons, h]

private theorem map_cons (f : X → Y) (x : X) (c : Chains R X) :
    onMap f (cons x c) = cons (f x) (onMap f c) := by
  suffices (onMap f).comp (cons x) =
      ((cons (f x)).comp (onMap f) : Chains R X →ₗ[R] Chains R Y) from
    DFunLike.congr_fun this c
  apply chains_ext
  intro l
  simp

private theorem map_boundary (f : X → Y) (c : Chains R X) :
    onMap f (boundary c) = boundary (onMap f c) := by
  suffices (onMap f).comp boundary = (boundary.comp (onMap f) : Chains R X →ₗ[R] Chains R Y) from
    DFunLike.congr_fun this c
  apply chains_ext
  intro l
  induction l with
  | nil => simp [faces]
  | cons x l ih =>
    simp only [LinearMap.comp_apply, onMap_simplex, boundary_simplex] at ih
    simp [faces, map_cons, ih]

private theorem map_map {Z : Type} (f : Y → Z) (g : X → Y) (c : Chains R X) :
    onMap f (onMap g c) = onMap (f ∘ g) c := by
  suffices (onMap f).comp (onMap g) = (onMap (f ∘ g) : Chains R X →ₗ[R] Chains R Z) from
    DFunLike.congr_fun this c
  apply chains_ext
  intro l
  simp

private theorem map_id (c : Chains R X) : onMap id c = c := by
  suffices onMap id = (LinearMap.id : Chains R X →ₗ[R] Chains R X) from
    DFunLike.congr_fun this c
  apply chains_ext
  simp

private noncomputable def prismList (f g : X → Y) : List X → Chains R Y
  | [] => 0
  | x :: l => cons (f x) (simplex ((x :: l).map g) - prismList f g l)

private noncomputable def prism (f g : X → Y) : Chains R X →ₗ[R] Chains R Y :=
  lin (prismList f g)

@[simp] private theorem prism_simplex (f g : X → Y) (l : List X) :
    prism (R := R) f g (simplex l) = prismList f g l := lin_simplex _ _

private theorem prism_cons (f g : X → Y) (x : X) (c : Chains R X) :
    prism f g (cons x c) = cons (f x) (cons (g x) (onMap g c) - prism f g c) := by
  suffices (prism f g).comp (cons x) =
      ((cons (R := R) (f x)).comp ((cons (g x)).comp (onMap g) - prism f g) :
        Chains R X →ₗ[R] Chains R Y) from
    DFunLike.congr_fun this c
  apply chains_ext
  intro l
  simp [prismList]

private theorem prism_boundary (f g : X → Y) (c : Chains R X) :
    boundary (prism f g c) + prism f g (boundary c) = onMap g c - onMap f c := by
  suffices boundary.comp (prism f g) + (prism f g).comp boundary =
      (onMap g - onMap f : Chains R X →ₗ[R] Chains R Y) from DFunLike.congr_fun this c
  apply chains_ext
  intro l
  induction l with
  | nil => simp [boundary_simplex, prismList, faces]
  | cons x l ih =>
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at ih ⊢
    rw [← cons_simplex x l]
    calc
      _ = onMap g (cons x (simplex l)) -
          cons (f x) (onMap g (simplex l) -
            (boundary (prism f g (simplex l)) + prism f g (boundary (simplex l)))) := by
        simp only [prism_cons, boundary_cons, map_cons, map_sub, map_add, ← map_boundary]
        abel
      _ = _ := by simp only [ih, sub_sub_cancel, map_cons]

private def closeList [MetricSpace X] (ε : ℝ) (n : ℕ) (l : List X) : Prop :=
  l.length = n ∧ ∀ x ∈ l, ∀ y ∈ l, dist x y < ε

private theorem map_on {P : List X → Prop} {Q : List Y → Prop} (f : X → Y)
    (h : ∀ l, P l → Q (l.map f)) {c : Chains R X} (hc : c ∈ On P) :
    onMap f c ∈ On Q :=
  lin_on _ (fun l hl => by simpa using simplex_on (R := R) (h l hl)) hc

private theorem cons_on {P Q : List X → Prop} (x : X)
    (h : ∀ l, P l → Q (x :: l)) {c : Chains R X} (hc : c ∈ On P) :
    cons x c ∈ On Q :=
  lin_on _ (fun l hl => by simpa using simplex_on (R := R) (h l hl)) hc

private theorem prism_on (f g : X → Y) {P : List X → Prop} {Q : List Y → Prop}
    (h : ∀ l k, P l → k.length = l.length + 1 →
      (∀ y ∈ k, ∃ x ∈ l, y = f x ∨ y = g x) → Q k)
    {c : Chains R X} (hc : c ∈ On P) : prism f g c ∈ On Q := by
  apply lin_on _ _ hc
  intro l hl
  simp only [prism_simplex]
  have aux (l : List X) : prismList (R := R) f g l ∈
      On (fun k => k.length = l.length + 1 ∧ ∀ y ∈ k, ∃ x ∈ l, y = f x ∨ y = g x) := by
    induction l with
    | nil => exact zero_mem _
    | cons x l ih =>
      apply cons_on (P := fun k => k.length = l.length + 1 ∧
        ∀ y ∈ k, ∃ z ∈ x :: l, y = f z ∨ y = g z)
      · intro k hk
        obtain ⟨hl, hm⟩ := hk
        refine ⟨by simp [hl], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, by simp, Or.inl rfl⟩
        · exact hm y hy
      · apply sub_mem
        · apply simplex_on
          refine ⟨by simp, ?_⟩
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact ⟨z, hz, Or.inr rfl⟩
        · exact on_mono (fun k hk => ⟨hk.1, fun y hy => by
            obtain ⟨z, hz, he⟩ := hk.2 y hy
            exact ⟨z, List.mem_cons_of_mem _ hz, he⟩⟩) ih
  exact on_mono (fun k hk => h l k hl hk.1 hk.2) (aux l)

private theorem boundary_on {P Q : List X → Prop}
    (h : ∀ l k, P l → k.length + 1 = l.length → (∀ x ∈ k, x ∈ l) → Q k)
    {c : Chains R X} (hc : c ∈ On P) : boundary c ∈ On Q := by
  apply lin_on _ _ hc
  intro l hl
  have aux (l : List X) : faces (R := R) l ∈ On (fun k =>
      k.length + 1 = l.length ∧ ∀ x ∈ k, x ∈ l) := by
    induction l with
    | nil => exact zero_mem _
    | cons x l ih =>
      apply sub_mem
      · exact simplex_on ⟨rfl, fun y hy => List.mem_cons_of_mem _ hy⟩
      · apply cons_on (P := fun k => k.length + 1 = l.length ∧ ∀ y ∈ k, y ∈ l) x
          (fun k hk => ⟨by simpa using hk.1, fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hy
            · simp
            · exact List.mem_cons_of_mem _ (hk.2 y hy)⟩) ih
  simpa only [boundary_simplex] using on_mono (fun k hk => h l k hl hk.1 hk.2) (aux l)

variable [DecidableEq X]

private def shape (s : Finset X) (n : ℕ) (l : List (Finset X)) : Prop :=
  l.length = n ∧ l.Pairwise (fun a b => b.card < a.card) ∧ ∀ t ∈ l, t.Nonempty ∧ t ⊆ s

omit [DecidableEq X] in
private theorem shape_bound {s : Finset X} {n : ℕ} {l : List (Finset X)}
    (h : shape s n l) : n ≤ s.card := by
  rw [← h.1]
  have aux (l : List (Finset X)) (b : ℕ)
      (hp : l.Pairwise (fun a b => b.card < a.card))
      (hs : ∀ t ∈ l, 0 < t.card ∧ t.card ≤ b) : l.length ≤ b := by
    induction l generalizing b with
    | nil => exact Nat.zero_le _
    | cons t l ih =>
      obtain ⟨htr, hl⟩ := List.pairwise_cons.mp hp
      have hh := hs t (by simp)
      have ht := ih (t.card - 1) hl (fun u hu => ⟨(hs u (List.mem_cons_of_mem _ hu)).1,
        by have := htr u hu; omega⟩)
      simp only [List.length_cons]
      omega
  exact aux l s.card h.2.1 (fun t ht =>
    ⟨card_pos.mpr (h.2.2 t ht).1, card_le_card (h.2.2 t ht).2⟩)

/- The subdivision into flags omits repetitions of a face. Its dimension is bounded
by the number of labels in the original simplex. -/
private noncomputable def flagCone (s : Finset X) :
    Chains R (Finset X) →ₗ[R] Chains R (Finset X) :=
  lin fun l => if l.head? = some s then 0 else simplex (s :: l)

@[simp] private theorem flagCone_simplex (s : Finset X) (l : List (Finset X)) :
    flagCone (R := R) s (simplex l) =
      if l.head? = some s then 0 else simplex (s :: l) := lin_simplex _ _

private theorem flagCone_on {s : Finset X} (hs : s.Nonempty) {n : ℕ}
    {c : Chains R (Finset X)} (hc : c ∈ On (shape s n)) :
    flagCone s c ∈ On (shape s (n + 1)) := by
  apply lin_on _ _ hc
  intro l hl
  rw [flagCone_simplex]
  split
  · exact zero_mem _
  · rename_i hne
    refine simplex_on ⟨by simp [hl.1], List.pairwise_cons.mpr ⟨?_, hl.2.1⟩, ?_⟩
    · cases l with
      | nil => simp
      | cons a l =>
        have ha : a ⊆ s := (hl.2.2 a (by simp)).2
        have hneq : a ≠ s := by simpa using hne
        have hca := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ha, hneq⟩)
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hca
        · exact (List.pairwise_cons.mp hl.2.1).1 b hb |>.trans hca
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hs, Subset.rfl⟩
      · exact hl.2.2 a ha

private theorem flagCone_boundary {s : Finset X} {n : ℕ} {c : Chains R (Finset X)}
    (hc : c ∈ On (shape s n)) :
    boundary (flagCone s c) = c - flagCone s (boundary c) := by
  refine lin_eq_on (f := boundary.comp (flagCone s))
    (g := LinearMap.id - (flagCone s).comp boundary) ?_ hc
  intro l hl
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  cases l with
  | nil => simp [faces]
  | cons a l =>
    have hp := List.pairwise_cons.mp hl.2.1
    have hs (b : Finset X) (hb : b ∈ l) : b ≠ s :=
      fun h => (hp.1 _ hb).not_ge (h ▸ card_le_card (hl.2.2 a (by simp)).2)
    have hdiff : ∀ k : List (Finset X), (∀ b ∈ k, b ≠ s) → k.head? ≠ some s := by
      intro k hk
      cases k with
      | nil => simp
      | cons b k => simpa using hk b (by simp)
    by_cases h : a = s
    · subst a
      have hz : flagCone s (cons s (faces (R := R) l)) = 0 := by
        suffices (flagCone s).comp (cons s) = (0 : Chains R (Finset X) →ₗ[R] _) from
          DFunLike.congr_fun this _
        apply chains_ext
        simp
      simp only [flagCone_simplex, List.head?_cons, if_true, map_zero, boundary_simplex,
        faces, map_sub, hz, sub_zero, if_neg (hdiff l hs), sub_self]
    · have hnot (b : Finset X) (hb : b ∈ a :: l) : b ≠ s := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h
        · exact hs b hb
      have he : flagCone s (boundary (simplex (R := R) (a :: l))) =
          cons s (boundary (simplex (a :: l))) := by
        apply lin_eq_on (P := fun k => ∀ b ∈ k, b ≠ s)
        · intro k hk
          simp [hdiff k hk]
        · exact boundary_on (P := fun k => k = a :: l)
            (fun _ _ he _ hsub b hb => hnot b (he ▸ hsub b hb)) (simplex_on rfl)
      rw [he, flagCone_simplex, if_neg (hdiff _ hnot), ← cons_simplex, boundary_cons]

private noncomputable def flags (R X : Type) [CommRing R] [DecidableEq X] :
    ℕ → (Chains R X →ₗ[R] Chains R (Finset X))
  | 0 => lin fun _ => simplex []
  | n + 1 => lin fun l => flagCone l.toFinset (flags R X n (faces l))

@[simp] private theorem flags_zero (l : List X) : flags R X 0 (simplex l) = simplex [] :=
  lin_simplex _ _

@[simp] private theorem flags_succ (n : ℕ) (l : List X) :
    flags R X (n+1) (simplex l) = flagCone l.toFinset (flags R X n (faces l)) :=
  lin_simplex _ _

private theorem flags_on (n : ℕ) (s : Finset X) {c : Chains R X}
    (hc : c ∈ On (fun l => l.length = n ∧ l.toFinset ⊆ s)) :
    flags R X n c ∈ On (shape s n) := by
  induction n generalizing s c with
  | zero =>
    apply lin_on _ _ hc
    intro l hl
    simpa only [flags_zero] using simplex_on (R := R) (show shape s 0 [] from by simp [shape])
  | succ n ih =>
    apply lin_on _ _ hc
    intro l hl
    rw [flags_succ]
    have hn : l.toFinset.Nonempty := by
      cases l <;> simp_all
    have hf : faces (R := R) l ∈ On (fun k => k.length = n ∧ k.toFinset ⊆ l.toFinset) := by
      rw [← boundary_simplex]
      exact boundary_on (P := fun k => k = l) (fun k u hk hu hsub =>
        ⟨by rw [hk, hl.1] at hu; omega, by
          intro a ha
          exact List.mem_toFinset.mpr (hk ▸ hsub a (List.mem_toFinset.mp ha))⟩) (simplex_on rfl)
    exact on_mono (fun k hk => ⟨hk.1, hk.2.1, fun t ht =>
      ⟨(hk.2.2 t ht).1, (hk.2.2 t ht).2.trans hl.2⟩⟩)
      (flagCone_on hn (ih l.toFinset hf))

private theorem flags_boundary (n : ℕ) {c : Chains R X} (hc : c ∈ On (fun l => l.length = n+1)) :
    boundary (flags R X (n+1) c) = flags R X n (boundary c) := by
  induction n generalizing c with
  | zero =>
    refine lin_eq_on (f := boundary.comp (flags R X 1)) (g := (flags R X 0).comp boundary) ?_ hc
    intro l hl
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    simp [faces]
  | succ n ih =>
    refine lin_eq_on (f := boundary.comp (flags R X (n+2))) (g := (flags R X (n+1)).comp boundary)
      ?_ hc
    intro l hl
    simp only [LinearMap.comp_apply, flags_succ, boundary_simplex]
    have hf : faces (R := R) l ∈ On (fun k => k.length = n+1 ∧ k.toFinset ⊆ l.toFinset) := by
      rw [← boundary_simplex]
      exact boundary_on (P := fun k => k = l) (fun k u hk hu hsub =>
        ⟨by rw [hk, hl] at hu; omega, by
          intro a ha
          exact List.mem_toFinset.mpr (hk ▸ hsub a (List.mem_toFinset.mp ha))⟩) (simplex_on rfl)
    rw [flagCone_boundary (flags_on _ _ hf), ih (on_mono (fun _ hk => hk.1) hf)]
    rw [← boundary_simplex l, boundary_boundary, map_zero, map_zero, sub_zero]

private theorem flagCone_map (e : X ≃ X) (s : Finset X) (c : Chains R (Finset X)) :
    onMap (Finset.map e.toEmbedding) (flagCone s c) =
      flagCone (s.map e.toEmbedding) (onMap (Finset.map e.toEmbedding) c) := by
  suffices (onMap (Finset.map e.toEmbedding)).comp (flagCone s) =
      ((flagCone (s.map e.toEmbedding)).comp (onMap (Finset.map e.toEmbedding)) :
        Chains R (Finset X) →ₗ[R] _) from DFunLike.congr_fun this c
  apply chains_ext
  intro l
  rcases l with _ | ⟨a, k⟩
  · simp
  · simp only [LinearMap.comp_apply, flagCone_simplex, List.head?_cons, Option.some.injEq,
      onMap_simplex, List.map_cons, Finset.map_inj]
    split <;> simp

private theorem flags_map (e : X ≃ X) (n : ℕ) (c : Chains R X) :
    flags R X n (onMap e c) = onMap (Finset.map e.toEmbedding) (flags R X n c) := by
  induction n generalizing c with
  | zero =>
    suffices (flags R X 0).comp (onMap e) =
        (onMap (Finset.map e.toEmbedding)).comp (flags R X 0) from DFunLike.congr_fun this c
    apply chains_ext
    simp
  | succ n ih =>
    suffices (flags R X (n+1)).comp (onMap e) =
        (onMap (Finset.map e.toEmbedding)).comp (flags R X (n+1)) from
      DFunLike.congr_fun this c
    apply chains_ext
    intro l
    simp only [LinearMap.comp_apply, onMap_simplex, flags_succ]
    have hset : (l.map e).toFinset = l.toFinset.map e.toEmbedding := by
      ext a
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.toEmbedding_apply]
    rw [hset, ← boundary_simplex (l.map e), ← onMap_simplex e l, ← map_boundary, ih,
      flagCone_map, boundary_simplex]

end Chains

private structure Rotation (p : ℕ) (X : Type) where
  act : ZMod p → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ a b x, act (a + b) x = act a (act b x)

/- The difference and norm operators form a periodic complex. On chains supported on
free orbits, an equivariant phase gives a representative for each orbit and proves exactness. -/
section CyclicChains

variable {p : ℕ} [NeZero p] {X Y : Type}

private def Rotation.perm (A : Rotation p X) (a : (ZMod p)) : X ≃ X where
  toFun := A.act a
  invFun := A.act (-a)
  left_inv x := by rw [← A.add, neg_add_cancel, A.zero]
  right_inv x := by rw [← A.add, add_neg_cancel, A.zero]

private noncomputable def rotate (A : Rotation p X) (a : (ZMod p)) : Chains (ZMod p) X →ₗ[(ZMod p)] Chains (ZMod p) X :=
  onMap (A.act a)

omit [NeZero p] in
private theorem rotate_zero (A : Rotation p X) (c : Chains (ZMod p) X) : rotate A 0 c = c := by
  rw [rotate, show A.act 0 = id from funext A.zero, map_id]

omit [NeZero p] in
private theorem rotate_add (A : Rotation p X) (a b : (ZMod p)) (c : Chains (ZMod p) X) :
    rotate A (a+b) c = rotate A a (rotate A b c) := by
  simp only [rotate, map_map]
  rw [show A.act (a+b) = A.act a ∘ A.act b from funext (A.add a b)]

private noncomputable def difference (A : Rotation p X) : Chains (ZMod p) X →ₗ[(ZMod p)] Chains (ZMod p) X :=
  rotate A 1 - LinearMap.id

private noncomputable def normSum (A : Rotation p X) : Chains (ZMod p) X →ₗ[(ZMod p)] Chains (ZMod p) X :=
  ∑ a : (ZMod p), rotate A a

private theorem normSum_apply (A : Rotation p X) (c : Chains (ZMod p) X) :
    normSum A c = ∑ a : (ZMod p), rotate A a c := by simp [normSum]

private noncomputable def alternatingOp (A : Rotation p X) (n : ℕ) : Chains (ZMod p) X →ₗ[(ZMod p)] Chains (ZMod p) X :=
  if n % 2 = 0 then difference A else normSum A

private theorem norm_rotate (A : Rotation p X) (a : (ZMod p)) (c : Chains (ZMod p) X) :
    normSum A (rotate A a c) = normSum A c := by
  simp only [normSum_apply, ← rotate_add]
  exact Equiv.sum_comp (Equiv.addRight a) (fun b => rotate A b c)

private theorem rotate_norm (A : Rotation p X) (a : (ZMod p)) (c : Chains (ZMod p) X) :
    rotate A a (normSum A c) = normSum A c := by
  simp only [normSum_apply, map_sum, ← rotate_add]
  exact Equiv.sum_comp (Equiv.addLeft a) (fun b => rotate A b c)

private theorem alternating_zero (A : Rotation p X) (n : ℕ) (c : Chains (ZMod p) X) :
    alternatingOp A (n+1) (alternatingOp A n c) = 0 := by
  by_cases hn : n % 2 = 0
  · have hh : ¬ (n+1) % 2 = 0 := by omega
    simp [alternatingOp, hn, hh, difference, norm_rotate]
  · have hh : (n+1) % 2 = 0 := by omega
    simp [alternatingOp, hn, hh, difference, rotate_norm]

private theorem alternating_boundary (A : Rotation p X) (n : ℕ) (c : Chains (ZMod p) X) :
    boundary (alternatingOp A n c) = alternatingOp A n (boundary c) := by
  by_cases hn : n % 2 = 0
  · simp [alternatingOp, hn, difference, rotate, map_boundary]
  · simp [alternatingOp, hn, normSum_apply, rotate, map_boundary]

private theorem alternating_map (A : Rotation p X) (B : Rotation p Y)
    {f : X → Y} (hf : ∀ a x, f (A.act a x) = B.act a (f x)) (n : ℕ) (c : Chains (ZMod p) X) :
    onMap f (alternatingOp A n c) = alternatingOp B n (onMap f c) := by
  have he (a : (ZMod p)) : onMap f (rotate A a c) = rotate B a (onMap f c) := by
    simp only [rotate, map_map]
    rw [show f ∘ A.act a = B.act a ∘ f from funext (hf a)]
  by_cases hn : n % 2 = 0 <;> simp [alternatingOp, hn, difference, normSum_apply, he]

private theorem alternating_on (A : Rotation p X) (n : ℕ) {P : List X → Prop}
    (hP : ∀ a l, P l → P (l.map (A.act a))) {c : Chains (ZMod p) X} (hc : c ∈ On P) :
    alternatingOp A n c ∈ On P := by
  by_cases hn : n % 2 = 0
  · rw [alternatingOp, if_pos hn]
    exact (On (R := ZMod p) P).sub_mem (map_on (A.act 1) (hP 1) hc) hc
  · rw [alternatingOp, if_neg hn, normSum_apply]
    exact (On (R := ZMod p) P).sum_mem fun a _ => map_on (A.act a) (hP a) hc

private theorem constant_alternating (A : Rotation p X) (n : ℕ) (x : Y) (c : Chains (ZMod p) X) :
    onMap (fun _ : X => x) (alternatingOp A n c) = 0 := by
  have he (a : (ZMod p)) : onMap (fun _ : X => x) (rotate A a c) = onMap (fun _ : X => x) c :=
    map_map _ _ _
  by_cases hn : n % 2 = 0
  · simp [alternatingOp, hn, difference, he]
  · simp [alternatingOp, hn, normSum_apply, he, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p)]

private theorem norm_empty (A : Rotation p X) {c : Chains (ZMod p) X} (hc : c ∈ On (fun l => l.length = 0)) :
    normSum A c = 0 := by
  have he (a : (ZMod p)) : rotate A a c = c := by
    refine lin_eq_on (g := LinearMap.id) (fun l hl => ?_) hc
    obtain rfl := List.length_eq_zero_iff.mp hl
    simp [rotate]
  simp [normSum_apply, he, ZMod.card, ← Nat.cast_smul_eq_nsmul (ZMod p)]

omit [NeZero p] in
private theorem rotate_value (A : Rotation p X) (a : ZMod p) (c : Chains (ZMod p) X)
    (l : List X) : rotate A a c (l.map (A.act a)) = c l := by
  have he : rotate A a = Finsupp.lmapDomain (ZMod p) (ZMod p) (List.map (A.act a)) := by
    apply chains_ext
    intro k
    rw [rotate, onMap_simplex]
    simp [simplex, Finsupp.lmapDomain_apply]
  rw [he, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply]
  exact List.map_injective_iff.mpr (A.perm a).injective

omit [NeZero p] in
private theorem list_cancel (A : Rotation p X) (a : ZMod p) (l : List X) :
    (l.map (A.act (-a))).map (A.act a) = l := by
  rw [List.map_map, show A.act a ∘ A.act (-a) = A.act (a + -a) from (funext (A.add _ _)).symm,
    add_neg_cancel, show A.act 0 = id from funext A.zero, List.map_id]

omit [NeZero p] in
private theorem rotate_value' (A : Rotation p X) (a : ZMod p) (c : Chains (ZMod p) X)
    (l : List X) : rotate A a c l = c (l.map (A.act (-a))) := by
  simpa only [list_cancel] using rotate_value A a c (l.map (A.act (-a)))

private theorem partition_chains (A : Rotation p X) {P : List X → Prop}
    (phase : List X → ZMod p)
    (hphase : ∀ a l, P l → phase (l.map (A.act a)) = a + phase l)
    {c : Chains (ZMod p) X} (hc : c ∈ On P) :
    (∑ a : ZMod p, rotate A a ((rotate A (-a) c).filter (fun l => phase l = 0))) = c := by
  apply Finsupp.ext
  intro l
  change (Finsupp.lapply l : Chains (ZMod p) X →ₗ[ZMod p] ZMod p) (∑ a : ZMod p,
    rotate A a ((rotate A (-a) c).filter (fun l => phase l = 0))) = c l
  rw [map_sum]
  simp only [Finsupp.lapply_apply, rotate_value', Finsupp.filter_apply, neg_neg, list_cancel]
  by_cases hl : P l
  · simp only [hphase _ _ hl, neg_add_eq_zero]
    rw [Finset.sum_ite_eq']
    simp
  · have hz : c l = 0 := (Finsupp.mem_supported' _ _).mp hc l hl
    simp [hz]

private theorem difference_kernel (A : Rotation p X) {P : List X → Prop}
    (phase : List X → ZMod p)
    (hphase : ∀ a l, P l → phase (l.map (A.act a)) = a + phase l)
    {c : Chains (ZMod p) X} (hc : c ∈ On P) (h : difference A c = 0) :
    ∃ b ∈ On P, normSum A b = c := by
  have he : rotate A 1 c = c := sub_eq_zero.mp h
  have hen (n : ℕ) : rotate A (n : ZMod p) c = c := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using rotate_zero A c
    | succ n ih => rw [Nat.cast_succ, rotate_add, he, ih]
  have hall (a : ZMod p) : rotate A a c = c := by
    simpa only [ZMod.natCast_zmod_val] using hen a.val
  refine ⟨c.filter (fun l => phase l = 0), ?_, ?_⟩
  · exact (Finsupp.mem_supported' _ _).mpr fun l hl => by
      simp only [Finsupp.filter_apply, (Finsupp.mem_supported' _ _).mp hc l hl, ite_self]
  · simpa only [hall, ← normSum_apply] using partition_chains A phase hphase hc

omit [NeZero p] in
private theorem difference_telescope (A : Rotation p X) (j : ℕ) (u : Chains (ZMod p) X) :
    difference A (∑ i ∈ range j, rotate A (i : ZMod p) u) = rotate A (j : ZMod p) u - u := by
  simp only [difference, LinearMap.sub_apply, LinearMap.id_apply, map_sum, ← rotate_add,
    add_comm (1 : ZMod p), ← Nat.cast_succ,
    Finset.sum_range_sub (fun i : ℕ => rotate A (i : ZMod p) u), Nat.cast_zero, rotate_zero]

private theorem norm_kernel (A : Rotation p X) {P : List X → Prop}
    (hP : ∀ a l, P l → P (l.map (A.act a))) (phase : List X → ZMod p)
    (hphase : ∀ a l, P l → phase (l.map (A.act a)) = a + phase l)
    {c : Chains (ZMod p) X} (hc : c ∈ On P) (h : normSum A c = 0) :
    ∃ b ∈ On P, difference A b = c := by
  let v (a : ZMod p) := (rotate A (-a) c).filter (fun l => phase l = 0)
  have hv (a : ZMod p) : v a ∈ On P := by
    have hr := map_on (A.act (-a)) (hP (-a)) hc
    exact (Finsupp.mem_supported' _ _).mpr fun l hl => by
      simp only [v, Finsupp.filter_apply, rotate, (Finsupp.mem_supported' _ _).mp hr l hl, ite_self]
  refine ⟨∑ a : ZMod p, ∑ i ∈ range a.val, rotate A (i : ZMod p) (v a), ?_, ?_⟩
  · exact (On (R := ZMod p) P).sum_mem fun a _ => (On (R := ZMod p) P).sum_mem fun i _ =>
      map_on (A.act (i : ZMod p)) (hP _) (hv a)
  · have he : ∑ a : ZMod p, v a = 0 := by
      simp only [v, ← Finsupp.filter_sum]
      have hn : (∑ a : ZMod p, rotate A (-a) c) = ∑ a : ZMod p, rotate A a c :=
        Equiv.sum_comp (Equiv.neg (ZMod p)) (fun a => rotate A a c)
      rw [hn, ← normSum_apply, h, Finsupp.filter_zero]
    rw [map_sum]
    simp only [difference_telescope, ZMod.natCast_zmod_val, Finset.sum_sub_distrib, he, sub_zero]
    exact partition_chains A phase hphase hc

private theorem alternating_kernel (A : Rotation p X) {P : List X → Prop}
    (hP : ∀ a l, P l → P (l.map (A.act a))) (phase : List X → ZMod p)
    (hphase : ∀ a l, P l → phase (l.map (A.act a)) = a + phase l)
    {n : ℕ} {c : Chains (ZMod p) X} (hc : c ∈ On P) (h : alternatingOp A (n+1) c = 0) :
    ∃ b ∈ On P, alternatingOp A n b = c := by
  by_cases hn : n % 2 = 0
  · have hn' : ¬ (n+1) % 2 = 0 := by omega
    rw [alternatingOp, if_neg hn'] at h
    simpa only [alternatingOp, if_pos hn] using norm_kernel A hP phase hphase hc h
  · have hn' : (n+1) % 2 = 0 := by omega
    rw [alternatingOp, if_pos hn'] at h
    simpa only [alternatingOp, if_neg hn] using difference_kernel A phase hphase hc h

end CyclicChains


/- A sufficiently fine partition of the homotopy parameter gives prisms with small
diameter. The prisms successively fill the alternating difference and norm cycles. -/
section ShortChains

variable {p : ℕ} [NeZero p] {X : Type} [MetricSpace X] [CompactSpace X]

omit [NeZero p] in
private theorem uniform_prisms (H : unitInterval × X → X) (hH : Continuous H)
    (x₀ : X) (h₁ : ∀ x, H (1, x) = x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ P : Chains (ZMod p) X →ₗ[ZMod p] Chains (ZMod p) X,
      (∀ n (c : Chains (ZMod p) X), c ∈ On (closeList δ n) → onMap (fun x => H (0,x)) c ∈ On (closeList ε n)) ∧
      (∀ n (c : Chains (ZMod p) X), c ∈ On (closeList δ n) → P c ∈ On (closeList ε (n+1))) ∧
      ∀ c, boundary c = 0 →
        boundary (P c) = onMap (fun x => H (0,x)) c - onMap (fun _ : X => x₀) c := by
  obtain ⟨δ, hδ, hδH⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hH) ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let m := N + 1
  have hm : 0 < (m : ℝ) := by positivity
  let t (j : ℕ) : unitInterval := ⟨(min j m : ℕ) / (m : ℝ), by
    constructor
    · positivity
    · apply (div_le_iff₀ hm).mpr
      simpa only [one_mul] using (show (↑(min j m) : ℝ) ≤ ↑m by exact_mod_cast min_le_right j m)⟩
  have ht₀ : t 0 = 0 := by apply Subtype.ext; simp [t]
  have ht₁ : t m = 1 := by apply Subtype.ext; simp [t, hm.ne']
  have ht (j : ℕ) (hj : j < m) : dist (t (j+1)) (t j) < δ := by
    change dist ((min (j+1) m : ℕ) / (m : ℝ)) ((min j m : ℕ) / (m : ℝ)) < δ
    have hh : min (j+1) m = j+1 := min_eq_left (by omega)
    rw [hh, min_eq_left hj.le, Real.dist_eq, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
    simpa only [m, Nat.cast_add, Nat.cast_one] using hN
  let slice (j : ℕ) (x : X) := H (t j, x)
  let P : Chains (ZMod p) X →ₗ[ZMod p] Chains (ZMod p) X :=
    ∑ j ∈ range m, prism (slice (j+1)) (slice j)
  refine ⟨δ, hδ, P, ?_, ?_, ?_⟩
  · intro n c hc
    exact map_on _ (fun l hl => ⟨by simpa using hl.1, fun a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact hδH (by rw [Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hδ, hl.2 x hx y hy⟩)⟩) hc
  · intro n c hc
    simp only [P, LinearMap.sum_apply]
    apply (On (closeList ε (n+1))).sum_mem
    intro j hj
    exact prism_on _ _ (fun l k hl hlen hmem => ⟨by rw [hlen, hl.1], fun a ha b hb => by
      obtain ⟨x, hx, rfl | rfl⟩ := hmem a ha <;>
        obtain ⟨y, hy, rfl | rfl⟩ := hmem b hb <;>
        apply hδH <;> rw [Prod.dist_eq, max_lt_iff] <;> refine ⟨?_, hl.2 x hx y hy⟩
      · simpa only [dist_self] using hδ
      · exact ht j (mem_range.mp hj)
      · rw [dist_comm]; exact ht j (mem_range.mp hj)
      · simpa only [dist_self] using hδ⟩) hc
  · intro c hc
    have hstep (j : ℕ) : boundary (prism (slice (j+1)) (slice j) c) =
        onMap (slice j) c - onMap (slice (j+1)) c := by
      simpa only [hc, map_zero, add_zero] using prism_boundary (slice (j+1)) (slice j) c
    simp only [P, LinearMap.sum_apply, map_sum, hstep]
    rw [Finset.sum_range_sub' (fun j => onMap (slice j) c)]
    simp only [slice, ht₀, ht₁, h₁]

private theorem short_cyclic_chains (A : Rotation p X) (hiso : ∀ a, Isometry (A.act a))
    (H : unitInterval × X → X) (hcont : Continuous H)
    (heq : ∀ a x, H (0, A.act a x) = A.act a (H (0,x)))
    (x₀ : X) (hcst : ∀ x, H (1,x) = x₀)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → Chains (ZMod p) X, boundary (c 0) = simplex [] ∧
      (∀ j ≤ n, c j ∈ On (closeList ε (j+1))) ∧
      ∀ j < n, boundary (c (j+1)) = alternatingOp A j (c j) := by
  induction n generalizing ε with
  | zero =>
    refine ⟨fun _ => simplex [x₀], by simp [faces], ?_, by omega⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    apply simplex_on
    simp [closeList, hε]
  | succ n ih =>
    obtain ⟨δ, hδ, P, hmap, hP, hbd⟩ := uniform_prisms (p := p) H hcont x₀ hcst hε
    obtain ⟨c, hc₀, hc, hrec⟩ := ih hδ
    let h (x : X) := H (0,x)
    let w := alternatingOp A n (c n)
    have hw : w ∈ On (closeList δ (n+1)) := by
      apply alternating_on A n _ (hc n le_rfl)
      intro a l hl
      refine ⟨by simpa using hl.1, ?_⟩
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
      rw [(hiso a).dist_eq]
      exact hl.2 u hu v hv
    have hw₀ : boundary w = 0 := by
      rw [show w = alternatingOp A n (c n) from rfl, alternating_boundary]
      cases n with
      | zero => rw [hc₀]; simp [alternatingOp, difference, rotate]
      | succ k => rw [hrec k (Nat.lt_succ_self _), alternating_zero]
    have htop : boundary (P w) = onMap h w := by
      rw [hbd w hw₀, constant_alternating, sub_zero]
    let d (j : ℕ) := if j = n+1 then P w else onMap h (c j)
    refine ⟨d, ?_, ?_, ?_⟩
    · change boundary (onMap h (c 0)) = simplex []
      rw [← map_boundary, hc₀]
      simp
    · intro j hj
      by_cases hj' : j = n+1
      · subst j
        simpa only [d, if_pos rfl] using hP (n+1) w hw
      · simpa only [d, if_neg hj'] using hmap (j+1) (c j) (hc j (by omega))
    · intro j hj
      have hh : j ≠ n+1 := by omega
      by_cases hj' : j = n
      · subst j
        rw [show d (n+1) = P w by simp [d], show d n = onMap h (c n) by simp [d], htop]
        exact alternating_map A A heq _ _
      · have he : j+1 ≠ n+1 := by omega
        simp only [d, if_neg he, if_neg hh]
        rw [← map_boundary, hrec j (by omega), alternating_map A A heq]

end ShortChains


private noncomputable def pick {X : Type} (s : {s : Set X // s.Nonempty}) : X :=
  s.property.choose

private theorem pick_mem {X : Type} (s : {s : Set X // s.Nonempty}) : pick s ∈ s.val :=
  s.property.choose_spec

/- Small translated balls label each sufficiently small simplex with at most one phase
for each center. A nonempty face of such labels has trivial cyclic stabilizer. -/
private theorem finite_labels {p : ℕ} [NeZero p] {X : Type} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (A : Rotation p X) (hiso : ∀ a, Isometry (A.act a))
    (hfree : ∀ a ≠ 0, ∀ x, A.act a x ≠ x) :
    ∃ (I : Type) (_ : Finite I) (ε : ℝ), 0 < ε ∧
      ∃ label : X → I × ZMod p,
        (∀ a x, label (A.act a x) = ((label x).1, a + (label x).2)) ∧
        ∀ x y, dist x y < ε → (label x).1 = (label y).1 → (label x).2 = (label y).2 := by
  classical
  have hex (a : ZMod p) : ∃ d : ℝ, 0 < d ∧ ∀ x, a ≠ 0 → d ≤ dist x (A.act a x) := by
    by_cases ha : a = 0
    · exact ⟨1, zero_lt_one, fun _ hn => (hn ha).elim⟩
    · obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (continuous_id.dist (hiso a).continuous).continuousOn
      exact ⟨dist x (A.act a x), dist_pos.mpr (Ne.symm (hfree a ha x)),
        fun y _ => hx (Set.mem_univ y)⟩
  choose d hd hb using hex
  let m := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (ZMod p)).Nonempty) d
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr fun a _ => hd a
  have hmin (a : ZMod p) (ha : a ≠ 0) (x : X) : m ≤ dist x (A.act a x) :=
    (Finset.inf'_le d (Finset.mem_univ a)).trans (hb a x ha)
  let ε := m / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨s, _, hs, hcov⟩ := (isCompact_univ (X := X)).finite_cover_balls hε
  let places (x : X) : Set s := {i | ∃ a : ZMod p, dist x (A.act a i.val) < ε}
  have hplaces (x : X) : (places x).Nonempty := by
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, 0, by rwa [A.zero]⟩
  let idx (x : X) : s := pick ⟨places x, hplaces x⟩
  have idx_mem (x : X) : idx x ∈ places x := pick_mem ⟨places x, hplaces x⟩
  have dist_rotate (a b : ZMod p) (x : X) (i : s) :
      dist (A.act a x) (A.act (a+b) i.val) = dist x (A.act b i.val) := by
    rw [A.add, (hiso a).dist_eq]
  have idx_shift (a : ZMod p) (x : X) : idx (A.act a x) = idx x := by
    apply congrArg pick
    apply Subtype.ext
    ext i
    change (∃ b : ZMod p, dist (A.act a x) (A.act b i.val) < ε) ↔
      (∃ b : ZMod p, dist x (A.act b i.val) < ε)
    constructor
    · rintro ⟨b, hb'⟩
      refine ⟨b-a, ?_⟩
      rw [← dist_rotate a (b-a), show a + (b-a) = b by abel]
      exact hb'
    · rintro ⟨b, hb'⟩
      exact ⟨a+b, (dist_rotate a b x i).trans_lt hb'⟩
  have same (x y : X) (i : s) (a b : ZMod p) (hx : dist x (A.act a i.val) < ε)
      (hy : dist y (A.act b i.val) < ε) (hxy : dist x y < ε) : a = b := by
    by_contra hn
    have hc : dist (A.act a i.val) (A.act b i.val) < m := by
      have ht := dist_triangle (A.act a i.val) x (A.act b i.val)
      have hu := dist_triangle x y (A.act b i.val)
      rw [dist_comm (A.act a i.val) x] at ht
      dsimp [ε] at hx hy hxy
      linarith
    have hn' : -a + b ≠ 0 := by
      intro h
      apply hn
      calc
        a = a + (-a + b) := by rw [h, add_zero]
        _ = b := by abel
    have hd' := hmin ((-a)+b) hn' i.val
    rw [← (hiso (-a)).dist_eq (A.act a i.val) (A.act b i.val), ← A.add, ← A.add,
      neg_add_cancel, A.zero] at hc
    exact hd'.not_gt hc
  let phase (x : X) : ZMod p := (idx_mem x).choose
  have hphase (x : X) : dist x (A.act (phase x) (idx x).val) < ε := (idx_mem x).choose_spec
  refine ⟨s, hs.to_subtype, ε, hε, fun x => (idx x, phase x), ?_, ?_⟩
  · intro a x
    have he := idx_shift a x
    refine Prod.ext he (same (A.act a x) (A.act a x) (idx x)
      (phase (A.act a x)) (a + phase x) ?_ ?_ (by simpa using hε))
    · rw [← he]
      exact hphase _
    · rw [dist_rotate]
      exact hphase x
  · intro x y hxy h
    change idx x = idx y at h
    exact same x y (idx x) (phase x) (phase y) (hphase x) (by rw [h]; exact hphase y) hxy

private def Rotation.onList {p : ℕ} {X : Type} (A : Rotation p X) : Rotation p (List X) where
  act a := List.map (A.act a)
  zero l := by simp [show A.act 0 = id from funext A.zero]
  add a b l := by rw [List.map_map, show A.act (a+b) = A.act a ∘ A.act b from funext (A.add a b)]

private theorem phase_of_free {p : ℕ} {X : Type} (A : Rotation p X) (Q : X → Prop)
    (hfree : ∀ a x, Q x → A.act a x = x → a = 0) :
    ∃ phase : X → ZMod p, ∀ a x, Q x → phase (A.act a x) = a + phase x := by
  let orbit (x : X) : Set X := Set.range fun a => A.act a x
  have hm (x : X) : (orbit x).Nonempty := ⟨A.act 0 x, ⟨0, rfl⟩⟩
  let ctr (x : X) : X := pick ⟨orbit x, hm x⟩
  have hctr (a : ZMod p) (x : X) : ctr (A.act a x) = ctr x := by
    apply congrArg pick
    apply Subtype.ext
    ext y
    change (∃ b, A.act b (A.act a x) = y) ↔ (∃ b, A.act b x = y)
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b+a, A.add _ _ _⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b-a, by rw [← A.add, sub_add_cancel]⟩
  have he (x : X) : ∃ a : ZMod p, A.act a (ctr x) = x := by
    obtain ⟨a, ha⟩ := (pick_mem ⟨orbit x, hm x⟩ : ctr x ∈ orbit x)
    change A.act a x = ctr x at ha
    exact ⟨-a, by rw [← ha, ← A.add, neg_add_cancel, A.zero]⟩
  let phase (x : X) := (he x).choose
  have hp (x : X) : A.act (phase x) (ctr x) = x := (he x).choose_spec
  refine ⟨phase, fun a x hx => ?_⟩
  have h : A.act (-a + phase (A.act a x) - phase x) x = x := by
    calc
      _ = A.act (-a + phase (A.act a x) - phase x) (A.act (phase x) (ctr x)) := by rw [hp]
      _ = A.act (-a) (A.act (phase (A.act a x)) (ctr (A.act a x))) := by
        rw [← A.add, sub_add_cancel, A.add, hctr]
      _ = x := by rw [hp, ← A.add, neg_add_cancel, A.zero]
  have hg := hfree _ _ hx h
  apply eq_of_sub_eq_zero
  rw [← hg]
  abel


section Obstruction

variable {p : ℕ} [Fact p.Prime] {X Y : Type}

private def Rotation.onFinset (A : Rotation p Y) : Rotation p (Finset Y) where
  act a := Finset.map (A.perm a).toEmbedding
  zero s := by
    have h : (A.perm 0).toEmbedding = Function.Embedding.refl Y :=
      Function.Embedding.ext A.zero
    simp [h]
  add a b s := by
    rw [Finset.map_map]
    congr 1
    ext x
    exact A.add a b x

private def labelRotation (I : Type) (p : ℕ) : Rotation p (I × ZMod p) where
  act a x := (x.1, a + x.2)
  zero x := by simp
  add a b x := by simp [add_assoc]

private def coherent {I : Type} (s : Finset (I × ZMod p)) : Prop :=
  ∀ i g h, (i,g) ∈ s → (i,h) ∈ s → g = h

omit [Fact p.Prime] in
private theorem coherent_mono {I : Type} {s t : Finset (I × ZMod p)}
    (h : coherent s) (ht : t ⊆ s) : coherent t :=
  fun i a b ha hb => h i a b (ht ha) (ht hb)

private theorem coherent_rotate {I : Type} (a : ZMod p) {s : Finset (I × ZMod p)}
    (h : coherent s) : coherent ((labelRotation I p).onFinset.act a s) := by
  intro i b c hb hc
  change (i,b) ∈ s.map ((labelRotation I p).perm a).toEmbedding at hb
  change (i,c) ∈ s.map ((labelRotation I p).perm a).toEmbedding at hc
  obtain ⟨⟨j,b'⟩, hb', e₁⟩ := Finset.mem_map.mp hb
  obtain ⟨⟨k,c'⟩, hc', e₂⟩ := Finset.mem_map.mp hc
  change (j, a + b') = (i,b) at e₁
  change (k, a + c') = (i,c) at e₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₂
  rw [h _ _ _ hb' hc']

private theorem coherent_no_fix {I : Type} {s : Finset (I × ZMod p)}
    (hn : s.Nonempty) (h : coherent s) (a : ZMod p)
    (he : (labelRotation I p).onFinset.act a s = s) : a = 0 := by
  obtain ⟨⟨i,b⟩, hb⟩ := hn
  have h' : (i,a+b) ∈ s := by
    rw [← he]
    exact Finset.mem_map.mpr ⟨(i,b), hb, rfl⟩
  exact add_right_cancel (show a + b = 0 + b by simpa only [zero_add] using h i _ _ h' hb)

private theorem flags_alternating [DecidableEq Y] (A : Rotation p Y) (m n : ℕ)
    (c : Chains (ZMod p) Y) :
    flags (ZMod p) Y m (alternatingOp A n c) =
      alternatingOp A.onFinset n (flags (ZMod p) Y m c) := by
  have h (a : ZMod p) : flags (ZMod p) Y m (rotate A a c) =
      rotate A.onFinset a (flags (ZMod p) Y m c) := flags_map (A.perm a) m c
  by_cases hn : n % 2 = 0
  · simp [alternatingOp, hn, difference, h]
  · simp [alternatingOp, hn, normSum_apply, h]

private theorem bounded_chain_obstruction (A : Rotation p Y) (Q : List Y → Prop)
    (hsub : ∀ l k, Q l → (∀ x ∈ k, x ∈ l) → Q k)
    (hQ : ∀ a l, Q l → Q (l.map (A.act a)))
    (hfree : ∀ a l, Q l → l ≠ [] → l.map (A.act a) = l → a = 0)
    (z : ℕ → Chains (ZMod p) Y) (n : ℕ)
    (hz₀ : boundary (z 0) = simplex []) (hzn : z n = 0)
    (hz : ∀ j ≤ n, z j ∈ On (fun l => l.length = j+1 ∧ Q l))
    (hrec : ∀ j < n, boundary (z (j+1)) = alternatingOp A j (z j)) : False := by
  obtain ⟨phase, hphase⟩ := phase_of_free A.onList (fun l => Q l ∧ l ≠ [])
    (fun a l hl he => hfree a l hl.1 hl.2 he)
  let B (m : ℕ) : List Y → Prop := fun l => l.length = m ∧ Q l
  have hB (m : ℕ) (a : ZMod p) (l : List Y) (hl : B m l) : B m (l.map (A.act a)) :=
    ⟨by simpa using hl.1, hQ a l hl.2⟩
  have hph (m : ℕ) (hm : 0 < m) (a : ZMod p) (l : List Y) (hl : B m l) :
      phase (l.map (A.act a)) = a + phase l :=
    hphase a l ⟨hl.2, fun eq => by
      have hh := hl.1
      rw [eq, List.length_nil] at hh
      omega⟩
  have hb (m : ℕ) {c : Chains (ZMod p) Y} (hc : c ∈ On (B (m+1))) :
      boundary c ∈ On (B m) :=
    boundary_on (fun l k hl hlen hmem => ⟨by have := hl.1; omega, hsub l k hl.2 hmem⟩) hc
  have desc (j : ℕ) (hj : j ≤ n) : ∃ w ∈ On (B (j+2)),
      alternatingOp A j (z j - boundary w) = 0 := by
    induction hj using Nat.decreasingInduction with
    | self => exact ⟨0, zero_mem _, by simp [hzn]⟩
    | of_succ j hj ih =>
      obtain ⟨w, hw, hzero⟩ := ih
      have hz' : z (j+1) - boundary w ∈ On (B (j+2)) :=
        (On (R := ZMod p) (B (j+2))).sub_mem (hz (j+1) hj) (hb _ hw)
      obtain ⟨v, hv, he⟩ := alternating_kernel A (hB _) phase (hph _ (by omega)) hz' hzero
      refine ⟨v, hv, ?_⟩
      have he' := congrArg (boundary (R := ZMod p) (X := Y)) he
      simp only [alternating_boundary, map_sub, hrec j hj, boundary_boundary, sub_zero] at he'
      simp only [map_sub, he', sub_self]
  obtain ⟨w, hw, hzero⟩ := desc 0 (Nat.zero_le _)
  have hc : z 0 - boundary w ∈ On (B 1) :=
    (On (R := ZMod p) (B 1)).sub_mem (hz 0 (Nat.zero_le _)) (hb _ hw)
  obtain ⟨v, hv, he⟩ := difference_kernel A phase (hph _ (by omega)) hc
    (by simpa [alternatingOp] using hzero)
  have he' := congrArg (boundary (R := ZMod p) (X := Y)) he
  have hn : boundary (normSum A v) = normSum A (boundary v) := by
    simpa [alternatingOp] using alternating_boundary A 1 v
  have hvb : boundary v ∈ On (fun l => l.length = 0) := on_mono (fun _ hl => hl.1) (hb 0 hv)
  rw [hn, norm_empty A hvb, map_sub, hz₀, boundary_boundary, sub_zero] at he'
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) he'.symm

private theorem no_equivariant_contraction [MetricSpace X] [CompactSpace X]
    (A : Rotation p X) (hiso : ∀ a, Isometry (A.act a))
    (hfree : ∀ a ≠ 0, ∀ x, A.act a x ≠ x)
    (H : unitInterval × X → X) (hcont : Continuous H)
    (heq : ∀ a x, H (0, A.act a x) = A.act a (H (0,x)))
    (x₀ : X) (hcst : ∀ x, H (1,x) = x₀) : False := by
  classical
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨I, hI, ε, hε, label, he, hlabel⟩ := finite_labels A hiso hfree
  let _ : Fintype I := Fintype.ofFinite I
  let n := Fintype.card (I × ZMod p)
  let B := labelRotation I p
  let Q (l : List (Finset (I × ZMod p))) : Prop := ∀ s ∈ l, s.Nonempty ∧ coherent s
  obtain ⟨c, hc₀, hc, hrec⟩ := short_cyclic_chains A hiso H hcont heq x₀ hcst n hε
  let u (j : ℕ) := onMap label (c j)
  let z (j : ℕ) := flags (ZMod p) (I × ZMod p) (j+1) (u j)
  have hu (j : ℕ) (hj : j ≤ n) : u j ∈ On (fun l => l.length = j+1 ∧ coherent l.toFinset) := by
    refine map_on label (fun l hl => ⟨by simpa using hl.1, ?_⟩) (hc j hj)
    intro i a b ha hb
    obtain ⟨x, hx, ex⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨y, hy, ey⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    simpa [ex, ey] using hlabel x y (hl.2 x hx y hy) (by simp [ex, ey])
  have hz (j : ℕ) (hj : j ≤ n) : z j ∈ On (fun l => l.length = j+1 ∧ Q l) := by
    refine lin_on _ (f := flags (ZMod p) (I × ZMod p) (j+1)) (fun l hl => ?_) (hu j hj)
    have h := flags_on (R := ZMod p) (j+1) l.toFinset (simplex_on ⟨hl.1, Subset.rfl⟩)
    exact on_mono (fun k hk => ⟨hk.1, fun s hs =>
      ⟨(hk.2.2 s hs).1, coherent_mono hl.2 (hk.2.2 s hs).2⟩⟩) h
  have hzn : z n = 0 := by
    have h := flags_on (R := ZMod p) (n+1) Finset.univ
      (on_mono (Q := fun l => l.length = n+1 ∧ l.toFinset ⊆ Finset.univ)
        (fun l hl => ⟨hl.1, Finset.subset_univ _⟩) (hu n le_rfl))
    apply Finsupp.ext
    intro l
    exact (Finsupp.mem_supported' _ _).mp h l (fun hl => by
      have hbad := shape_bound hl
      rw [Finset.card_univ] at hbad
      exact (Nat.not_succ_le_self n) hbad)
  have hz₀ : boundary (z 0) = simplex [] := by
    change boundary (flags (ZMod p) (I × ZMod p) 1 (u 0)) = _
    rw [flags_boundary 0 (on_mono (fun _ hl => hl.1) (hu 0 (Nat.zero_le _)))]
    change flags (ZMod p) (I × ZMod p) 0 (boundary (onMap label (c 0))) = _
    rw [← map_boundary, hc₀, onMap_simplex, List.map_nil, flags_zero]
  have hzb (j : ℕ) (hj : j < n) :
      boundary (z (j+1)) = alternatingOp B.onFinset j (z j) := by
    have h' := on_mono (fun _ hl => hl.1) (hu (j+1) (Nat.succ_le_of_lt hj))
    change boundary (flags (ZMod p) (I × ZMod p) (j+1+1) (u (j+1))) = _
    rw [flags_boundary _ h']
    change flags (ZMod p) (I × ZMod p) (j+1) (boundary (onMap label (c (j+1)))) = _
    rw [← map_boundary, hrec j hj, alternating_map A B he, flags_alternating]
  refine bounded_chain_obstruction B.onFinset Q (fun l k hl hk s hs => hl s (hk s hs))
    (fun a l hl s hs => ?_) (fun a l hl hn hfix => ?_) z n hz₀ hzn hz hzb
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact ⟨(hl t ht).1.map, coherent_rotate a (hl t ht).2⟩
  · cases l with
    | nil => exact (hn rfl).elim
    | cons s l =>
      have hh := (List.cons.inj (show B.onFinset.act a s :: l.map (B.onFinset.act a) = s :: l from hfix)).1
      exact coherent_no_fix (hl s (by simp)).1 (hl s (by simp)).2 a hh

end Obstruction

end MarkerChains

namespace MarkerCounterexample

open Function Set Filter
open scoped Topology Uniformity

/- The waiting time counts successive misses before the next return to the marker. -/
private def waiting {X : Type} (T : X → X) (w : X → ℝ) : ℕ → X → ℝ
  | 0, _ => 0
  | m + 1, x => (1 - w (T x)) * (1 + waiting T w m (T x))

private theorem continuous_waiting {X : Type} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) {w : X → ℝ} (hw : Continuous w) (m : ℕ) :
    Continuous (waiting T w m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    exact (continuous_const.sub (hw.comp hT)).mul (continuous_const.add (ih.comp hT))

private theorem waiting_stable {X : Type} (T : X → X) (w : X → ℝ)
    {m : ℕ} (x : X) (h : ∃ j < m, w (T^[j + 1] x) = 1) :
    waiting T w (m + 1) x = waiting T w m x := by
  induction m generalizing x with
  | zero => obtain ⟨j, hj, _⟩ := h; omega
  | succ m ih =>
    obtain ⟨j, hj, hw⟩ := h
    cases j with
    | zero =>
      simp only [zero_add, iterate_one] at hw
      simp [waiting, hw]
    | succ j =>
      have hw' : w (T^[j + 1] (T x)) = 1 := by
        simpa only [iterate_succ_apply] using hw
      change (1 - w (T x)) * (1 + waiting T w (m + 1) (T x)) =
        (1 - w (T x)) * (1 + waiting T w m (T x))
      rw [ih (T x) ⟨j, by omega, hw'⟩]

private theorem marker_clock {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {T : X → X} (hT : Continuous T) {U : Set X} (hU : IsOpen U)
    (hM : OMA.S_mo_79716.IsMarker T 2 U) :
    ∃ f : X → ℂ, Continuous f ∧ (∀ x, ‖f x‖ = 1) ∧
      ∀ x, 2 ≤ max (dist (f x) (f (T x))) (dist (f (T x)) (f (T (T x)))) := by
  obtain ⟨hdisj, m, _, hcover⟩ := hM
  let V (i : Fin m) : Set X := T^[i.val + 1] ⁻¹' U
  have hVo (i : Fin m) : IsOpen (V i) := hU.preimage (hT.iterate _)
  have hVu : ⋃ i, V i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨j, hj₁, hj₂, hjx⟩ := hcover x
    have e : j - 1 + 1 = j := by omega
    exact mem_iUnion.mpr ⟨⟨j - 1, by omega⟩, by change T^[j - 1 + 1] x ∈ U; rwa [e]⟩
  obtain ⟨K, hKu, hKc, hKV⟩ :=
    exists_iUnion_eq_closed_subset hVo (fun _ => Set.toFinite _) hVu
  let L : Set X := ⋃ i : Fin m, T^[i.val + 1] '' K i
  have hLc : IsClosed L := isClosed_iUnion_of_finite fun i =>
    ((hKc i).isCompact.image (hT.iterate _)).isClosed
  have hLU : L ⊆ U := by
    intro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact hKV i hx
  obtain ⟨w, hw₀, hw₁, _⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hLc (disjoint_compl_left_iff_subset.mpr hLU)
  have hh (x : X) : ∃ j < m, w (T^[j + 1] x) = 1 := by
    have hx : x ∈ ⋃ i, K i := by rw [hKu]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, i.isLt, hw₁ (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hi⟩)⟩
  let a := waiting T w m
  have ha (x : X) (hx : T x ∉ U) : a x = a (T x) + 1 := by
    dsimp [a]
    have hzero : w (T x) = 0 := hw₀ hx
    rw [← waiting_stable T w x (hh x), waiting, hzero, sub_zero, one_mul]
    ring
  let f (x : X) : ℂ := Complex.exp ((a x : ℂ) * (Real.pi * Complex.I))
  have hfn (x : X) : ‖f x‖ = 1 := by simp [f, Complex.norm_exp, Complex.mul_re]
  have hfd (x : X) (hx : T x ∉ U) : dist (f x) (f (T x)) = 2 := by
    have hneg : f x = - f (T x) := by
      dsimp [f]
      rw [ha x hx, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    rw [dist_eq_norm, hneg, sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℂ, norm_smul, hfn]
    norm_num
  refine ⟨f, Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_waiting hT w.continuous m)).mul
      continuous_const), hfn, fun x => ?_⟩
  by_cases hx : T x ∈ U
  · have hy : T (T x) ∉ U := fun hy =>
      Set.disjoint_left.mp (hdisj 1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide)) (by simpa using hx) (by simpa [iterate_succ_apply] using hy)
    exact (hfd (T x) hy).ge.trans (le_max_right _ _)
  · exact (hfd x hx).ge.trans (le_max_left _ _)

private theorem finite_coordinates {ι : Type} {A : ι → Type} [∀ i, UniformSpace (A i)]
    [∀ i, CompactSpace (A i)] {B : Type} [MetricSpace B] {f : (∀ i, A i) → B}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ x y, (∀ i ∈ s, x i = y i) → dist (f x) (f y) < ε := by
  classical
  have h : {z : (∀ i, A i) × (∀ i, A i) | dist (f z.1) (f z.2) < ε} ∈
      𝓤 (∀ i, A i) :=
    (uniformContinuous_iff_eventually.mp (CompactSpace.uniformContinuous_of_continuous hf))
      _ (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity, Filter.mem_iInf] at h
  obtain ⟨s, hs, t, ht, he⟩ := h
  refine ⟨hs.toFinset, fun x y hxy => ?_⟩
  change (x, y) ∈ {z : (∀ i, A i) × (∀ i, A i) | dist (f z.1) (f z.2) < ε}
  rw [he]
  apply Set.mem_iInter.mpr
  intro i
  obtain ⟨r, hr, hrt⟩ := Filter.mem_comap.mp (ht i)
  exact hrt (by
    simp only [mem_preimage, hxy i (by simpa only [Set.Finite.mem_toFinset] using i.property)]
    exact refl_mem_uniformity hr)


private abbrev E := (ℂ × ℂ) × ℝ
private abbrev Alphabet := Metric.closedBall (0 : E) 2

/- The factor at distance k excludes all points of period k. -/
private def separated (k : ℕ) : Set (ℕ → Alphabet) :=
  {u | ∀ j, (1 / 2 : ℝ) ≤ dist (u j).val (u (j + k)).val}

private abbrev Factor (k : ℕ) := separated (k + 1)

private theorem closed_separated (k : ℕ) : IsClosed (separated k) := by
  rw [show separated k = ⋂ j : ℕ, {u : ℕ → Alphabet |
    (1 / 2 : ℝ) ≤ dist (u j).val (u (j + k)).val} by ext u; simp [separated]]
  exact isClosed_iInter fun j => isClosed_le continuous_const
    ((continuous_subtype_val.comp (continuous_apply j)).dist
      (continuous_subtype_val.comp (continuous_apply (j + k))))

private instance (k : ℕ) : CompactSpace (Factor k) :=
  isCompact_iff_compactSpace.mp (closed_separated (k + 1)).isCompact

private def shiftFactor {k : ℕ} (u : Factor k) : Factor k :=
  ⟨fun j => u.val (j + 1), fun j => by simpa [add_right_comm] using u.property (j + 1)⟩

private abbrev System := ∀ k : ℕ, Factor k
private def step (u : System) : System := fun k => shiftFactor (u k)

private theorem continuous_step : Continuous step := by
  apply continuous_pi
  intro k
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (continuous_apply (j + 1)).comp (continuous_subtype_val.comp (continuous_apply k))

private theorem iterate_step (n : ℕ) (u : System) (k j : ℕ) :
    ((step^[n] u) k).val j = (u k).val (j + n) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, ih]
    rfl

private theorem aperiodic_step (u : System) (k : ℕ) (hk : 1 ≤ k) : step^[k] u ≠ u := by
  intro eq
  have he := congrArg (fun (x : System) => ((x (k - 1)).val 0).val) eq
  have h := (u (k - 1)).property 0
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub, zero_add] at h
  change (((step^[k] u) (k - 1)).val 0).val = _ at he
  rw [iterate_step, zero_add] at he
  rw [he, dist_self] at h
  norm_num at h

private theorem parity_dist (v : ℕ) :
    dist (↑(v % 2) : ℝ) (↑((v + 1) % 2) : ℝ) = 1 := by
  have h : (v % 2 = 0 ∧ (v + 1) % 2 = 1) ∨ (v % 2 = 1 ∧ (v + 1) % 2 = 0) := by omega
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> norm_num [h₀, h₁, Real.dist_eq]

private noncomputable def defaultFactor (k : ℕ) : Factor k := by
  let c (j : ℕ) : ℝ := ↑((j / (k + 1)) % 2)
  have hc : ∀ j, ‖c j‖ ≤ 1 := by
    intro j
    have h : j / (k + 1) % 2 ≤ 1 := by omega
    simpa [c] using (show (↑(j / (k + 1) % 2) : ℝ) ≤ 1 by exact_mod_cast h)
  refine ⟨fun j => ⟨(0, c j), ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, norm_zero, max_le_iff]
    exact ⟨by norm_num, (hc j).trans (by norm_num)⟩
  · intro j
    have hd : (j + (k + 1)) / (k + 1) = j / (k + 1) + 1 := by
      exact Nat.add_div_right j (Nat.succ_pos k)
    change (1 / 2 : ℝ) ≤ dist ((0, c j) : E) (0, c (j + (k + 1)))
    rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist (c j) _)]
    simp only [c, hd, parity_dist]
    norm_num

section Periodic

variable (p : ℕ) [Fact p.Prime]

private noncomputable def color (i : ZMod p) : ℝ :=
  if i.val + 1 = p then 2 else ↑(i.val % 2)

omit [Fact p.Prime] in
private theorem color_bounds (i : ZMod p) : 0 ≤ color p i ∧ color p i ≤ 2 := by
  have h : i.val % 2 ≤ 1 := by omega
  have h' : (↑(i.val % 2) : ℝ) ≤ 1 := by exact_mod_cast h
  unfold color
  split
  · norm_num
  · exact ⟨by positivity, h'.trans (by norm_num)⟩

private theorem color_dist (i : ZMod p) : 1 ≤ dist (color p i) (color p (i + 1)) := by
  have hp := (Fact.out : p.Prime).two_le
  have : Fact (1 < p) := ⟨by omega⟩
  have hi := ZMod.val_lt i
  have hv : (i + 1).val = (i.val + 1) % p := by
    rw [ZMod.val_add, ZMod.val_one]
  rw [color, color, hv]
  by_cases h : i.val + 1 = p
  · rw [if_pos h, h, Nat.mod_self]
    have hn : ¬ 0 + 1 = p := by omega
    norm_num [hn, Real.dist_eq]
  · have hh : i.val + 1 < p := by omega
    rw [if_neg h, Nat.mod_eq_of_lt hh]
    by_cases h' : i.val + 1 + 1 = p
    · rw [if_pos h', Real.dist_eq, abs_of_nonpos]
      · have hb : (↑(i.val % 2) : ℝ) ≤ 1 := by exact_mod_cast (show i.val % 2 ≤ 1 by omega)
        linarith
      · have hb : (↑(i.val % 2) : ℝ) ≤ 1 := by exact_mod_cast (show i.val % 2 ≤ 1 by omega)
        linarith
    · rw [if_neg h', parity_dist]

private abbrev Disk := Metric.closedBall (0 : ℂ) 1

private def periodicSet : Set (ZMod p → Disk) :=
  {z | ∀ j, 1 ≤ max (dist (z j).val (z (j + 1)).val)
    (dist (z (j + 1)).val (z (j + 1 + 1)).val)}

private abbrev Periodic := periodicSet p

private theorem closed_periodicSet : IsClosed (periodicSet p) := by
  rw [show periodicSet p = ⋂ j : ZMod p, {z : ZMod p → Disk |
    1 ≤ max (dist (z j).val (z (j + 1)).val)
      (dist (z (j + 1)).val (z (j + 1 + 1)).val)} by ext u; simp [periodicSet]]
  apply isClosed_iInter
  intro j
  have hc (i : ZMod p) : Continuous (fun z : ZMod p → Disk => (z i).val) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact isClosed_le continuous_const (((hc j).dist (hc (j + 1))).max
    ((hc (j + 1)).dist (hc (j + 1 + 1))))

private instance : CompactSpace (Periodic p) :=
  isCompact_iff_compactSpace.mp (closed_periodicSet p).isCompact

private noncomputable def colorPoint : Periodic p := by
  let q (j : ZMod p) : ℂ := (↑(color p j - 1) : ℂ)
  have hq (j : ZMod p) : ‖q j‖ ≤ 1 := by
    rw [show ‖q j‖ = |color p j - 1| by simp only [q, Complex.norm_real, Real.norm_eq_abs], abs_le]
    obtain ⟨h₁, h₂⟩ := color_bounds p j
    constructor <;> linarith
  refine ⟨fun j => ⟨q j, by simpa [Metric.mem_closedBall] using hq j⟩, ?_⟩
  intro j
  have hd : dist (q j) (q (j + 1)) = dist (color p j) (color p (j + 1)) := by
    rw [show dist (q j) (q (j + 1)) = dist (color p j - 1) (color p (j + 1) - 1) from
      Complex.isometry_ofReal.dist_eq _ _, dist_sub_right]
  exact ((color_dist p j).trans_eq hd.symm).trans (le_max_left _ _)

private abbrev Nonzero := {a : ZMod p // a ≠ 0}
private abbrev Family := Nonzero p → Periodic p

private def translate (a : ZMod p) (z : Periodic p) : Periodic p :=
  ⟨fun j => z.val (j + a), fun j => by simpa only [add_right_comm] using z.property (j + a)⟩

private def action (a : ZMod p) (z : Family p) : Family p :=
  fun i => translate p (i.val * a) (z i)

private theorem action_zero (z : Family p) : action p 0 z = z := by
  funext i
  apply Subtype.ext
  funext j
  change (z i).val (j + i.val * 0) = _
  rw [mul_zero, add_zero]

private theorem action_add (a b : ZMod p) (z : Family p) :
    action p (a + b) z = action p a (action p b z) := by
  funext i
  apply Subtype.ext
  funext j
  change (z i).val (j + i.val * (a + b)) = (z i).val (j + i.val * a + i.val * b)
  rw [mul_add, add_assoc]

private theorem continuous_action (a : ZMod p) : Continuous (action p a) := by
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (continuous_apply (j + i.val * a)).comp
    (continuous_subtype_val.comp (continuous_apply i))

private theorem action_free {a : ZMod p} (ha : a ≠ 0) (z : Family p) : action p a z ≠ z := by
  intro he
  let i : Nonzero p := ⟨a⁻¹, inv_ne_zero ha⟩
  have hh (j : ZMod p) : (z i).val (j + 1) = (z i).val j := by
    have e := congrArg (fun x : Family p => (x i).val j) he
    change (z i).val (j + a⁻¹ * a) = (z i).val j at e
    simpa [inv_mul_cancel₀ ha] using e
  have h := (z i).property 0
  rw [hh (0 + 1), hh 0, dist_self] at h
  norm_num at h

private def reindex (a : Nonzero p) (z : Family p) : Family p :=
  fun i => z ⟨a.val * i.val, mul_ne_zero a.property i.property⟩

private theorem continuous_reindex (a : Nonzero p) : Continuous (reindex p a) :=
  continuous_pi fun i =>
    continuous_apply (⟨a.val * i.val, mul_ne_zero a.property i.property⟩ : Nonzero p)

private theorem reindex_action (a : Nonzero p) (b : ZMod p) (z : Family p) :
    reindex p a (action p b z) = action p (a.val * b) (reindex p a z) := by
  funext i
  apply Subtype.ext
  funext j
  change (z ⟨a.val * i.val, _⟩).val (j + (a.val * i.val) * b) =
    (z ⟨a.val * i.val, _⟩).val (j + i.val * (a.val * b))
  apply congrArg ((z (⟨a.val * i.val, mul_ne_zero a.property i.property⟩ : Nonzero p)).val)
  ring

private theorem isometry_action (a : ZMod p) : Isometry (action p a) := by
  apply Isometry.of_dist_eq
  intro x y
  have hh (u v : Family p) (b : ZMod p) : dist (action p b u) (action p b v) ≤ dist u v := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    change dist (fun j => (u i).val (j + i.val * b))
      (fun j => (v i).val (j + i.val * b)) ≤ dist u v
    exact (dist_pi_le_iff dist_nonneg).mpr (fun j =>
      (dist_le_pi_dist (u i).val (v i).val (j + i.val * b)).trans (dist_le_pi_dist u v i))
  refine le_antisymm (hh x y a) ?_
  simpa only [← action_add, neg_add_cancel, action_zero] using hh (action p a x) (action p a y) (-a)

/- The clock coordinates and the cyclic three-coloring each give unit separation at
the required step. Throughout the interpolation one of the two weights is at least one half. -/
private noncomputable def sample (a : Nonzero p) (w : unitInterval × Family p)
    (j : ZMod p) : E :=
  let t : ℝ := w.1
  let z := (w.2 a).val
  ((1-t) • ((z (j * a.val)).val, (z (j * a.val + 1)).val), t * color p (j * a.val))

private theorem norm_sample (a : Nonzero p) (w : unitInterval × Family p) (j : ZMod p) :
    ‖sample p a w j‖ ≤ 2 := by
  have ht := w.1.property
  have hz (i : ZMod p) : ‖((w.2 a).val i).val‖ ≤ 1 := by
    have hr := ((w.2 a).val i).property
    rwa [Metric.mem_closedBall, dist_zero_right] at hr
  have hn : ‖((((w.2 a).val (j * a.val)).val, (((w.2 a).val (j * a.val + 1)).val)) :
      ℂ × ℂ)‖ ≤ 1 :=
    (max_le_iff.mpr ⟨hz _, hz _⟩)
  obtain ⟨hc₀, hc₁⟩ := color_bounds p (j * a.val)
  dsimp only [sample]
  rw [Prod.norm_def, max_le_iff, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg (mul_nonneg ht.1 hc₀)]
  constructor
  · have := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ht.2)
    linarith [ht.1]
  · have := mul_le_mul_of_nonneg_right ht.2 hc₀
    linarith

private theorem dist_sample {k : ℕ} (a : Nonzero p) (ha : ((k + 1 : ℕ) : ZMod p) * a.val = 1)
    (w : unitInterval × Family p) (j : ZMod p) :
    (1/2 : ℝ) ≤ dist (sample p a w j) (sample p a w (j + ((k + 1 : ℕ) : ZMod p))) := by
  have ht := w.1.property
  have he : (j + ((k + 1 : ℕ) : ZMod p)) * a.val = j * a.val + 1 := by rw [add_mul, ha]
  dsimp only [sample]
  rw [he, Prod.dist_eq]
  by_cases h : (w.1.val : ℝ) ≤ 1 / 2
  · apply le_trans _ (le_max_left _ _)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), Prod.dist_eq]
    have hh := (w.2 a).property (j * a.val)
    change 1 ≤ max (dist _ _) (dist _ _) at hh
    have := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht.2)
    linarith
  · apply le_trans _ (le_max_right _ _)
    rw [← smul_eq_mul w.1.val, ← smul_eq_mul w.1.val, dist_smul₀, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have := mul_le_mul_of_nonneg_left (color_dist p (j * a.val)) ht.1
    linarith

private theorem continuous_sample (a : Nonzero p) (j : ZMod p) :
    Continuous (fun w : unitInterval × Family p => sample p a w j) := by
  have ht : Continuous (fun w : unitInterval × Family p => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hz (i : ZMod p) : Continuous (fun w : unitInterval × Family p => ((w.2 a).val i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp
      (continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd)))
  exact ((continuous_const.sub ht).smul ((hz _).prodMk (hz _))).prodMk (ht.mul continuous_const)

private noncomputable def inverseStep (k : ℕ) (hk : k + 1 < p) : Nonzero p :=
  ⟨(↑(k + 1 : ℕ) : ZMod p)⁻¹, inv_ne_zero (by
    intro e
    have hh := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at hh
    omega)⟩

private theorem step_inverse (k : ℕ) (hk : k + 1 < p) :
    (↑(k + 1 : ℕ) : ZMod p) * (inverseStep p k hk).val = 1 :=
  mul_inv_cancel₀ (fun h => (inverseStep p k hk).property (by simp [inverseStep, h]))

private noncomputable def periodicFactor (k : ℕ) (hk : k + 1 < p)
    (w : unitInterval × Family p) (b : ZMod p) : Factor k :=
  ⟨fun j => ⟨sample p (inverseStep p k hk) w (b + j), by
      simpa [Metric.mem_closedBall] using norm_sample p (inverseStep p k hk) w (b + j)⟩,
    fun j => by
      simpa only [Nat.cast_add, add_assoc] using
        dist_sample p (inverseStep p k hk) (step_inverse p k hk) w (b + j)⟩

private theorem continuous_periodicFactor (k : ℕ) (hk : k + 1 < p) (b : ZMod p) :
    Continuous (fun w : unitInterval × Family p => periodicFactor p k hk w b) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  exact (continuous_sample p (inverseStep p k hk) (b + j)).subtype_mk _

private theorem periodicFactor_shift (k : ℕ) (hk : k + 1 < p)
    (w : unitInterval × Family p) (b : ZMod p) :
    shiftFactor (periodicFactor p k hk w b) = periodicFactor p k hk w (b + 1) := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  simp only [shiftFactor, periodicFactor, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

private theorem periodicFactor_zero (k : ℕ) (hk : k + 1 < p) (z : Family p) (b c : ZMod p) :
    periodicFactor p k hk (0, action p c z) b = periodicFactor p k hk (0, z) (b + c) := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  have hzero : ((0 : unitInterval) : ℝ) = 0 := rfl
  simp only [periodicFactor, sample, hzero, sub_zero, one_smul, zero_mul, action,
    translate, Prod.mk.injEq, and_true]
  have he (r : ZMod p) :
      (b + (j : ZMod p)) * (inverseStep p k hk).val + r + (inverseStep p k hk).val * c =
        (b + c + (j : ZMod p)) * (inverseStep p k hk).val + r := by ring
  let value (r : ZMod p) := ((z (inverseStep p k hk)).val r).val
  exact ⟨congrArg value (by simpa only [add_zero] using he 0), congrArg value (he 1)⟩

private theorem periodicFactor_one (k : ℕ) (hk : k + 1 < p) (z z' : Family p) (b : ZMod p) :
    periodicFactor p k hk (1, z) b = periodicFactor p k hk (1, z') b := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  simp [periodicFactor, sample]

private noncomputable def filling (s : Finset ℕ) (hs : ∀ k ∈ s, k + 1 < p)
    (w : unitInterval × Family p) (b : ZMod p) : System :=
  fun k => if h : k ∈ s then periodicFactor p k (hs k h) w b else defaultFactor k

private theorem continuous_filling (s : Finset ℕ) (hs : ∀ k ∈ s, k + 1 < p) (b : ZMod p) :
    Continuous (fun w : unitInterval × Family p => filling p s hs w b) := by
  apply continuous_pi
  intro k
  by_cases h : k ∈ s
  · simpa only [filling, dif_pos h] using continuous_periodicFactor p k (hs k h) b
  · simpa only [filling, dif_neg h] using
      (continuous_const : Continuous (fun _ : unitInterval × Family p => defaultFactor k))

private theorem clock_extension {f : System → ℂ} (hf : Continuous f) (hn : ∀ x, ‖f x‖ = 1)
    (hgap : ∀ x, 2 ≤ max (dist (f x) (f (step x))) (dist (f (step x)) (f (step (step x)))))
    (s : Finset ℕ) (hs : ∀ k ∈ s, k + 1 < p)
    (hc : ∀ x y, (∀ i ∈ s, x i = y i) → dist (f x) (f y) < 1 / 4) :
    ∃ H : unitInterval × Family p → Family p, Continuous H ∧
      (∀ a z, H (0, action p a z) = action p a (H (0, z))) ∧
      ∃ z₀, ∀ z, H (1, z) = z₀ := by
  let u := filling p s hs
  have hstep (w : unitInterval × Family p) (j : ZMod p) (i : ℕ) (hi : i ∈ s) :
      step (u w j) i = u w (j+1) i := by
    simpa only [u, step, filling, dif_pos hi] using periodicFactor_shift p i (hs i hi) w j
  have h₁ (w : unitInterval × Family p) (j : ZMod p) :
      dist (f (step (u w j))) (f (u w (j+1))) < 1 / 4 := hc _ _ (hstep w j)
  have h₂ (w : unitInterval × Family p) (j : ZMod p) :
      dist (f (step (step (u w j)))) (f (u w (j+1+1))) < 1 / 4 := by
    apply hc
    intro i hi
    change shiftFactor (step (u w j) i) = _
    rw [hstep w j i hi]
    exact hstep w (j+1) i hi
  let F (w : unitInterval × Family p) : Periodic p := ⟨fun j => ⟨f (u w j), by
      simp [Metric.mem_closedBall, hn]⟩, fun j => by
    change 1 ≤ max (dist (f (u w j)) (f (u w (j+1))))
      (dist (f (u w (j+1))) (f (u w (j+1+1))))
    rcases le_max_iff.mp (hgap (u w j)) with h | h
    · apply le_trans _ (le_max_left _ _)
      linarith [h₁ w j, dist_triangle (f (u w j)) (f (u w (j+1))) (f (step (u w j))),
        dist_comm (f (u w (j+1))) (f (step (u w j)))]
    · apply le_trans _ (le_max_right _ _)
      linarith [h₁ w j, h₂ w j, dist_triangle (f (step (u w j))) (f (u w (j+1)))
        (f (step (step (u w j)))), dist_triangle (f (u w (j+1))) (f (u w (j+1+1)))
        (f (step (step (u w j)))),
        dist_comm (f (u w (j+1+1))) (f (step (step (u w j))))]⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (hf.comp (continuous_filling p s hs j)).subtype_mk _
  let H (w : unitInterval × Family p) : Family p := fun a => F (w.1, reindex p a w.2)
  refine ⟨H, continuous_pi fun a => hF.comp
    (continuous_fst.prodMk ((continuous_reindex p a).comp continuous_snd)), ?_, ?_⟩
  · intro b z
    funext a
    apply Subtype.ext
    funext j
    apply Subtype.ext
    change f (u (0, reindex p a (action p b z)) j) =
      f (u (0, reindex p a z) (j + a.val * b))
    rw [reindex_action]
    congr 1
    funext k
    by_cases h : k ∈ s
    · simp only [u, filling, dif_pos h, periodicFactor_zero]
    · simp only [u, filling, dif_neg h]
  · refine ⟨H (1, fun _ => colorPoint p), fun z => ?_⟩
    funext a
    apply Subtype.ext
    funext j
    apply Subtype.ext
    change f (u (1, reindex p a z) j) = f (u (1, reindex p a (fun _ => colorPoint p)) j)
    congr 1
    funext k
    by_cases h : k ∈ s
    · simp only [u, filling, dif_pos h, periodicFactor_one p k (hs k h)
        (reindex p a z) (reindex p a (fun _ => colorPoint p)) j]
    · simp only [u, filling, dif_neg h]

end Periodic

end MarkerCounterexample

open MarkerCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_79716.main) := by
  intro h
  obtain ⟨U, hU, hM⟩ := h System step continuous_step aperiodic_step 2 (by decide)
  obtain ⟨f, hf, hn, hgap⟩ := marker_clock continuous_step hU hM
  obtain ⟨s, hc⟩ := finite_coordinates hf (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨p, hp, hpPrime⟩ := Nat.exists_infinite_primes (s.sup id + 2)
  have : Fact p.Prime := ⟨hpPrime⟩
  have hs (k : ℕ) (hk : k ∈ s) : k + 1 < p := by
    have := Finset.le_sup (f := id) hk
    dsimp at this
    omega
  obtain ⟨H, hH, heq, x₀, hcst⟩ := clock_extension p hf hn hgap s hs hc
  let A : MarkerChains.Rotation p (Family p) := ⟨action p, action_zero p, action_add p⟩
  exact MarkerChains.no_equivariant_contraction A (isometry_action p) (fun a ha => action_free p ha)
    H hH heq x₀ hcst
