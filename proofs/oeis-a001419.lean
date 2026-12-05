import OMAStatements.S_oeis_a001419

open OMA.S_oeis_a001419

namespace OMA.A001419Proof

open scoped Classical
noncomputable section

/-! Section 1: Basic Lattice Geometry, Connectivity, and Isometries -/

lemma adj4_symm {p q : ℤ × ℤ} (h : Adj4 p q) : Adj4 q p := by
  unfold Adj4 at h ⊢
  omega

lemma adj4_irrefl (p : ℤ × ℤ) : ¬ Adj4 p p := by
  unfold Adj4
  omega

def Reachable (S : Set (ℤ × ℤ)) (p q : ℤ × ℤ) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj4 u v) p q

lemma reachable_refl (S : Set (ℤ × ℤ)) (p : ℤ × ℤ) : Reachable S p p :=
  Relation.ReflTransGen.refl

lemma reachable_trans {S : Set (ℤ × ℤ)} {p q r : ℤ × ℤ}
    (h1 : Reachable S p q) (h2 : Reachable S q r) : Reachable S p r :=
  Relation.ReflTransGen.trans h1 h2

lemma reachable_of_step {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hp : p ∈ S) (hq : q ∈ S) (hadj : Adj4 p q) : Reachable S p q :=
  Relation.ReflTransGen.single ⟨hp, hq, hadj⟩

lemma reachable_symm {S : Set (ℤ × ℤ)} {p q : ℤ × ℤ} (h : Reachable S p q) :
    Reachable S q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, adj4_symm hstep.2.2⟩) ih

lemma reachable_mono {S T : Set (ℤ × ℤ)} (hST : S ⊆ T) {p q : ℤ × ℤ}
    (h : Reachable S p q) : Reachable T p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih ⟨hST hstep.1, hST hstep.2.1, hstep.2.2⟩

lemma reachable_horiz (S : Set (ℤ × ℤ)) (x₁ x₂ y : ℤ) (hx : x₁ ≤ x₂)
    (h : ∀ x, x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S) : Reachable S (x₁, y) (x₂, y) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, x₂ = x₁ + d := ⟨(x₂ - x₁).toNat, by omega⟩
  subst hd
  induction d generalizing x₁ with
  | zero => simpa using reachable_refl S (x₁, y)
  | succ d ih =>
    have hstep : Reachable S (x₁, y) (x₁ + 1, y) := by
      refine reachable_of_step (h x₁ (by omega) (by omega)) (h (x₁ + 1) (by omega) (by omega)) ?_
      unfold Adj4
      omega
    have hrest : Reachable S (x₁ + 1, y) (x₁ + 1 + d, y) :=
      ih (x₁ + 1) (by omega) (fun x h1 h2 => h x (by omega) (by omega))
    have heq : (x₁ + 1 + (d : ℤ), y) = (x₁ + ((d + 1 : ℕ) : ℤ), y) := by
      ext <;> push_cast <;> omega
    rw [heq] at hrest
    exact reachable_trans hstep hrest

lemma reachable_vert (S : Set (ℤ × ℤ)) (x y₁ y₂ : ℤ) (hy : y₁ ≤ y₂)
    (h : ∀ y, y₁ ≤ y → y ≤ y₂ → (x, y) ∈ S) : Reachable S (x, y₁) (x, y₂) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, y₂ = y₁ + d := ⟨(y₂ - y₁).toNat, by omega⟩
  subst hd
  induction d generalizing y₁ with
  | zero => simpa using reachable_refl S (x, y₁)
  | succ d ih =>
    have hstep : Reachable S (x, y₁) (x, y₁ + 1) := by
      refine reachable_of_step (h y₁ (by omega) (by omega)) (h (y₁ + 1) (by omega) (by omega)) ?_
      unfold Adj4
      omega
    have hrest : Reachable S (x, y₁ + 1) (x, y₁ + 1 + d) :=
      ih (y₁ + 1) (by omega) (fun y h1 h2 => h y (by omega) (by omega))
    have heq : (x, y₁ + 1 + (d : ℤ)) = (x, y₁ + ((d + 1 : ℕ) : ℤ)) := by
      ext <;> push_cast <;> omega
    rw [heq] at hrest
    exact reachable_trans hstep hrest

def iso (tx ty sx sy : ℤ) (swap : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if swap then (sx * p.2 + tx, sy * p.1 + ty) else (sx * p.1 + tx, sy * p.2 + ty)

lemma iso_inv_exists (tx ty sx sy : ℤ) (swap : Bool)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    ∃ (tx' ty' sx' sy' : ℤ) (swap' : Bool),
      (sx' = 1 ∨ sx' = -1) ∧ (sy' = 1 ∨ sy' = -1) ∧
      (∀ p, iso tx' ty' sx' sy' swap' (iso tx ty sx sy swap p) = p) ∧
      (∀ p, iso tx ty sx sy swap (iso tx' ty' sx' sy' swap' p) = p) := by
  cases swap with
  | false =>
    refine ⟨-sx * tx, -sy * ty, sx, sy, false, hsx, hsy, ?_, ?_⟩
    · intro p
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        ext <;> simp [iso]
    · intro p
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        ext <;> simp [iso]
  | true =>
    refine ⟨-sy * ty, -sx * tx, sy, sx, true, hsy, hsx, ?_, ?_⟩
    · intro p
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        ext <;> simp [iso]
    · intro p
      rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
        ext <;> simp [iso]

lemma iso_injective {tx ty sx sy : ℤ} {swap : Bool}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    Function.Injective (iso tx ty sx sy swap) := by
  obtain ⟨tx', ty', sx', sy', swap', _, _, hleft, _⟩ := iso_inv_exists tx ty sx sy swap hsx hsy
  intro p q hpq
  have := congrArg (iso tx' ty' sx' sy' swap') hpq
  simpa [hleft] using this

lemma iso_adj4 {tx ty sx sy : ℤ} {swap : Bool}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (p q : ℤ × ℤ) :
    Adj4 (iso tx ty sx sy swap p) (iso tx ty sx sy swap q) ↔ Adj4 p q := by
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> cases swap <;>
    simp [iso, Adj4] <;> omega

lemma congruent_iff_iso {P Q : Finset (ℤ × ℤ)} :
    Congruent P Q ↔
      ∃ (tx ty sx sy : ℤ) (swap : Bool),
        (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
        Q = P.image (iso tx ty sx sy swap) :=
  Iff.rfl

lemma congruent_refl (P : Finset (ℤ × ℤ)) : Congruent P P := by
  refine ⟨0, 0, 1, 1, false, Or.inl rfl, Or.inl rfl, ?_⟩
  ext p
  simp

lemma congruent_symm {P Q : Finset (ℤ × ℤ)} (h : Congruent P Q) : Congruent Q P := by
  rcases congruent_iff_iso.mp h with ⟨tx, ty, sx, sy, swap, hsx, hsy, rfl⟩
  obtain ⟨tx', ty', sx', sy', swap', hsx', hsy', hleft, _⟩ :=
    iso_inv_exists tx ty sx sy swap hsx hsy
  rw [congruent_iff_iso]
  refine ⟨tx', ty', sx', sy', swap', hsx', hsy', ?_⟩
  ext p
  simp only [Finset.mem_image]
  constructor
  · intro hp
    exact ⟨iso tx ty sx sy swap p, ⟨p, hp, rfl⟩, hleft p⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    rw [hleft r]
    exact hr

lemma congruent_trans {P Q R : Finset (ℤ × ℤ)}
    (h1 : Congruent P Q) (h2 : Congruent Q R) : Congruent P R := by
  rcases h1 with ⟨tx₁, ty₁, sx₁, sy₁, swap₁, hsx₁, hsy₁, rfl⟩
  rcases h2 with ⟨tx₂, ty₂, sx₂, sy₂, swap₂, hsx₂, hsy₂, rfl⟩
  cases swap₂ with
  | false =>
    refine ⟨sx₂ * tx₁ + tx₂, sy₂ * ty₁ + ty₂, sx₂ * sx₁, sy₂ * sy₁, swap₁, ?_, ?_, ?_⟩
    · rcases hsx₂ with rfl | rfl <;> rcases hsx₁ with rfl | rfl <;> simp
    · rcases hsy₂ with rfl | rfl <;> rcases hsy₁ with rfl | rfl <;> simp
    · rw [Finset.image_image]
      congr 1
      funext p
      cases swap₁ <;> ext <;> simp <;> ring
  | true =>
    refine ⟨sx₂ * ty₁ + tx₂, sy₂ * tx₁ + ty₂, sx₂ * sy₁, sy₂ * sx₁, !swap₁, ?_, ?_, ?_⟩
    · rcases hsx₂ with rfl | rfl <;> rcases hsy₁ with rfl | rfl <;> simp
    · rcases hsy₂ with rfl | rfl <;> rcases hsx₁ with rfl | rfl <;> simp
    · rw [Finset.image_image]
      congr 1
      funext p
      cases swap₁ <;> ext <;> simp <;> ring

lemma congruent_equivalence : Equivalence Congruent :=
  ⟨congruent_refl, @congruent_symm, @congruent_trans⟩

lemma reachable_image_of_iso {tx ty sx sy : ℤ} {swap : Bool}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    {S T : Set (ℤ × ℤ)}
    (hmem : ∀ x, x ∈ S → iso tx ty sx sy swap x ∈ T)
    {p q : ℤ × ℤ} (h : Reachable S p q) :
    Reachable T (iso tx ty sx sy swap p) (iso tx ty sx sy swap q) := by
  induction h with
  | refl => exact reachable_refl T _
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨hmem _ hstep.1, hmem _ hstep.2.1, (iso_adj4 hsx hsy _ _).2 hstep.2.2⟩

lemma connectedIn_of_congruent {P Q : Finset (ℤ × ℤ)} (h : Congruent P Q)
    (hc : ConnectedIn (P : Set (ℤ × ℤ))) : ConnectedIn (Q : Set (ℤ × ℤ)) := by
  rcases h with ⟨tx, ty, sx, sy, swap, hsx, hsy, rfl⟩
  intro p hp q hq
  simp only [Finset.mem_coe, Finset.mem_image] at hp hq
  rcases hp with ⟨p', hp', rfl⟩
  rcases hq with ⟨q', hq', rfl⟩
  exact reachable_image_of_iso hsx hsy
    (fun x hx => by
      simp only [Finset.mem_coe, Finset.mem_image]
      exact ⟨x, hx, rfl⟩)
    (hc p' hp' q' hq')

lemma connectedIn_compl_of_congruent {P Q : Finset (ℤ × ℤ)} (h : Congruent P Q)
    (hc : ConnectedIn ((P : Set (ℤ × ℤ))ᶜ)) : ConnectedIn ((Q : Set (ℤ × ℤ))ᶜ) := by
  rcases congruent_iff_iso.mp h with ⟨tx, ty, sx, sy, swap, hsx, hsy, rfl⟩
  obtain ⟨tx', ty', sx', sy', swap', _, _, _, hright⟩ :=
    iso_inv_exists tx ty sx sy swap hsx hsy
  let f := iso tx ty sx sy swap
  let g := iso tx' ty' sx' sy' swap'
  have hfg : ∀ x, x ∈ (P : Set (ℤ × ℤ))ᶜ → f x ∈ ((P.image f : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ := by
    intro x hx hmem
    simp only [Finset.mem_coe, Finset.mem_image] at hmem
    rcases hmem with ⟨y, hy, hyx⟩
    have : y = x := iso_injective hsx hsy hyx
    subst this
    exact hx hy
  have hgf : ∀ y, y ∈ ((P.image f : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ → g y ∈ (P : Set (ℤ × ℤ))ᶜ := by
    intro y hy hmem
    apply hy
    simp only [Finset.mem_coe, Finset.mem_image]
    exact ⟨g y, hmem, hright y⟩
  intro p hp q hq
  have hr := reachable_image_of_iso hsx hsy hfg (hc (g p) (hgf p hp) (g q) (hgf q hq))
  rw [show iso tx ty sx sy swap (g p) = p from hright p,
      show iso tx ty sx sy swap (g q) = q from hright q] at hr
  exact hr

lemma congruent_hasHole {P Q : Finset (ℤ × ℤ)} (h : Congruent P Q) :
    HasHole P ↔ HasHole Q := by
  constructor
  · intro hp hq
    exact hp (connectedIn_compl_of_congruent (congruent_symm h) hq)
  · intro hq hp
    exact hq (connectedIn_compl_of_congruent h hp)

lemma congruent_isFixedPolyomino {n : ℕ} {P Q : Finset (ℤ × ℤ)} (h : Congruent P Q) :
    IsFixedPolyomino n P ↔ IsFixedPolyomino n Q := by
  constructor
  · rintro ⟨hcard, hc⟩
    refine ⟨?_, connectedIn_of_congruent h hc⟩
    rcases congruent_iff_iso.mp h with ⟨tx, ty, sx, sy, swap, hsx, hsy, rfl⟩
    rw [Finset.card_image_of_injective _ (iso_injective hsx hsy)]
    exact hcard
  · rintro ⟨hcard, hc⟩
    have h' := congruent_symm h
    refine ⟨?_, connectedIn_of_congruent h' hc⟩
    rcases congruent_iff_iso.mp h' with ⟨tx, ty, sx, sy, swap, hsx, hsy, hP⟩
    rw [hP, Finset.card_image_of_injective _ (iso_injective hsx hsy)]
    exact hcard

def translate (dx dy : ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.image (fun p => (p.1 + dx, p.2 + dy))

lemma congruent_translate (dx dy : ℤ) (P : Finset (ℤ × ℤ)) :
    Congruent P (translate dx dy P) := by
  refine ⟨dx, dy, 1, 1, false, Or.inl rfl, Or.inl rfl, ?_⟩
  unfold translate
  congr 1
  funext p
  simp

lemma translate_injective (dx dy : ℤ) :
    Function.Injective (fun p : ℤ × ℤ => (p.1 + dx, p.2 + dy)) := by
  intro p q h
  ext <;> simp only [Prod.mk.injEq] at h <;> omega

lemma translate_card (dx dy : ℤ) (P : Finset (ℤ × ℤ)) :
    (translate dx dy P).card = P.card :=
  Finset.card_image_of_injective _ (translate_injective dx dy)

/-! Section 2: Lexicographic Order, Bounding Box, and Canonical Fixed Sets -/

def lexLE (p q : ℤ × ℤ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

lemma lexLE_refl (p : ℤ × ℤ) : lexLE p p := by
  unfold lexLE; omega

lemma lexLE_trans {p q r : ℤ × ℤ} (h1 : lexLE p q) (h2 : lexLE q r) : lexLE p r := by
  unfold lexLE at *; omega

lemma lexLE_antisymm {p q : ℤ × ℤ} (h1 : lexLE p q) (h2 : lexLE q p) : p = q := by
  unfold lexLE at *
  ext <;> omega

lemma lexLE_total (p q : ℤ × ℤ) : lexLE p q ∨ lexLE q p := by
  unfold lexLE; omega

lemma exists_lexMin (P : Finset (ℤ × ℤ)) (hP : P.Nonempty) :
    ∃ m ∈ P, ∀ p ∈ P, lexLE m p := by
  induction P using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hP)
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hle⟩ := ih hs
      rcases lexLE_total a m with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact lexLE_refl p
        · exact lexLE_trans ham (hle p hps)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact hma
        · exact hle p hps
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun p hp => by
        rw [Finset.mem_singleton.mp hp]; exact lexLE_refl a⟩

lemma exists_lexMax (P : Finset (ℤ × ℤ)) (hP : P.Nonempty) :
    ∃ m ∈ P, ∀ p ∈ P, lexLE p m := by
  induction P using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hP)
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hle⟩ := ih hs
      rcases lexLE_total a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact ham
        · exact hle p hps
      · refine ⟨a, Finset.mem_insert_self a s, fun p hp => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · exact lexLE_refl p
        · exact lexLE_trans (hle p hps) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun p hp => by
        rw [Finset.mem_singleton.mp hp]; exact lexLE_refl a⟩

def lexMin (P : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : P.Nonempty then Classical.choose (exists_lexMin P h) else (0, 0)

def lexMax (P : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : P.Nonempty then Classical.choose (exists_lexMax P h) else (0, 0)

lemma lexMin_mem {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) : lexMin P ∈ P := by
  unfold lexMin
  rw [dif_pos hP]
  exact (Classical.choose_spec (exists_lexMin P hP)).1

lemma lexMin_le {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) {p : ℤ × ℤ} (hp : p ∈ P) :
    lexLE (lexMin P) p := by
  unfold lexMin
  rw [dif_pos hP]
  exact (Classical.choose_spec (exists_lexMin P hP)).2 p hp

lemma lexMin_eq_of {P : Finset (ℤ × ℤ)} {m : ℤ × ℤ}
    (hm : m ∈ P) (hle : ∀ p ∈ P, lexLE m p) : lexMin P = m := by
  have hP : P.Nonempty := ⟨m, hm⟩
  exact lexLE_antisymm (lexMin_le hP hm) (hle (lexMin P) (lexMin_mem hP))

lemma lexMin_translate {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) (dx dy : ℤ) :
    lexMin (translate dx dy P) = ((lexMin P).1 + dx, (lexMin P).2 + dy) := by
  apply lexMin_eq_of
  · exact Finset.mem_image.mpr ⟨lexMin P, lexMin_mem hP, rfl⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hle := lexMin_le hP hq
    unfold lexLE at hle ⊢
    omega

lemma lexMax_mem {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) : lexMax P ∈ P := by
  unfold lexMax
  rw [dif_pos hP]
  exact (Classical.choose_spec (exists_lexMax P hP)).1

lemma le_lexMax {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) {p : ℤ × ℤ} (hp : p ∈ P) :
    lexLE p (lexMax P) := by
  unfold lexMax
  rw [dif_pos hP]
  exact (Classical.choose_spec (exists_lexMax P hP)).2 p hp

def IsRooted (P : Finset (ℤ × ℤ)) : Prop :=
  (0, 0) ∈ P ∧ ∀ p ∈ P, lexLE (0, 0) p

def shiftToOrigin (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  translate (-(lexMin P).1) (-(lexMin P).2) P

lemma isRooted_shiftToOrigin {P : Finset (ℤ × ℤ)} (hP : P.Nonempty) :
    IsRooted (shiftToOrigin P) := by
  constructor
  · unfold shiftToOrigin translate
    refine Finset.mem_image.mpr ⟨lexMin P, lexMin_mem hP, ?_⟩
    ext <;> simp
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    have hle := lexMin_le hP hq
    unfold lexLE at hle ⊢
    omega

lemma shiftToOrigin_translate {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (dx dy : ℤ) :
    shiftToOrigin (translate dx dy S) = shiftToOrigin S := by
  unfold shiftToOrigin
  rw [lexMin_translate hS dx dy]
  unfold translate
  rw [Finset.image_image]
  congr 1
  funext p
  ext <;> simp

lemma shiftToOrigin_of_isRooted {P : Finset (ℤ × ℤ)} (h : IsRooted P) :
    shiftToOrigin P = P := by
  have hmin : lexMin P = (0, 0) := lexMin_eq_of h.1 h.2
  unfold shiftToOrigin translate
  rw [hmin]
  ext p
  simp

def ball (r : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : ℕ → Finset (ℤ × ℤ)
  | 0 => {r}
  | k + 1 => ball r P k ∪ P.filter (fun q => ∃ p ∈ ball r P k, Adj4 p q)

lemma ball_subset {r : ℤ × ℤ} {P : Finset (ℤ × ℤ)} (hr : r ∈ P) (k : ℕ) :
    ball r P k ⊆ P := by
  induction k with
  | zero =>
    intro x hx
    rw [ball, Finset.mem_singleton] at hx
    rwa [hx]
  | succ k ih =>
    intro x hx
    rw [ball, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih hx
    · exact (Finset.mem_filter.mp hx).1

lemma ball_mono (r : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (k : ℕ) :
    ball r P k ⊆ ball r P (k + 1) :=
  Finset.subset_union_left

lemma mem_ball_zero (r : ℤ × ℤ) (P : Finset (ℤ × ℤ)) : r ∈ ball r P 0 :=
  Finset.mem_singleton_self r

lemma mem_ball_self (r : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (k : ℕ) : r ∈ ball r P k := by
  induction k with
  | zero => exact mem_ball_zero r P
  | succ k ih => exact ball_mono r P k ih

lemma ball_dist (r : ℤ × ℤ) (P : Finset (ℤ × ℤ)) (k : ℕ) :
    ∀ p ∈ ball r P k, (p.1 - r.1).natAbs + (p.2 - r.2).natAbs ≤ k := by
  induction k with
  | zero =>
    intro p hp
    rw [ball, Finset.mem_singleton] at hp
    subst hp
    simp
  | succ k ih =>
    intro p hp
    rw [ball, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact (ih p hp).trans (Nat.le_succ k)
    · rcases (Finset.mem_filter.mp hp).2 with ⟨q, hq, hadj⟩
      have hqd := ih q hq
      unfold Adj4 at hadj
      omega

lemma ball_reachable {r : ℤ × ℤ} {P : Finset (ℤ × ℤ)} (hr : r ∈ P) (k : ℕ) :
    ∀ p ∈ ball r P k, Reachable (ball r P k : Set (ℤ × ℤ)) r p := by
  induction k with
  | zero =>
    intro p hp
    rw [ball, Finset.mem_singleton] at hp
    subst hp
    exact reachable_refl _ _
  | succ k ih =>
    intro p hp
    rw [ball, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact reachable_mono (Finset.coe_subset.mpr (ball_mono r P k)) (ih p hp)
    · rcases (Finset.mem_filter.mp hp).2 with ⟨q, hq, hadj⟩
      have h1 : Reachable (ball r P (k + 1) : Set (ℤ × ℤ)) r q :=
        reachable_mono (Finset.coe_subset.mpr (ball_mono r P k)) (ih q hq)
      have h2 : Reachable (ball r P (k + 1) : Set (ℤ × ℤ)) q p :=
        reachable_of_step
          (Finset.mem_coe.mpr (ball_mono r P k hq))
          (Finset.mem_coe.mpr (Finset.mem_union_right _ hp))
          hadj
      exact reachable_trans h1 h2

lemma ball_covers_or_card {r : ℤ × ℤ} {P : Finset (ℤ × ℤ)}
    (hr : r ∈ P) (hc : ConnectedIn (P : Set (ℤ × ℤ))) (k : ℕ) :
    P ⊆ ball r P k ∨ k + 1 ≤ (ball r P k).card := by
  induction k with
  | zero =>
    right
    simp [ball]
  | succ k ih =>
    rcases ih with hcov | hcard
    · left
      exact hcov.trans (ball_mono r P k)
    · by_cases heq : ball r P (k + 1) = ball r P k
      · left
        have hmem_all : ∀ q, Reachable (P : Set (ℤ × ℤ)) r q → q ∈ ball r P k := by
          intro q hreach
          induction hreach with
          | refl => exact mem_ball_self r P k
          | @tail b c _ hstep ihq =>
            have hin : c ∈ ball r P (k + 1) := by
              rw [ball]
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hstep.2.1, b, ihq, hstep.2.2⟩)
            rwa [heq] at hin
        intro q hq
        exact ball_mono r P k (hmem_all q (hc r hr q hq))
      · right
        have hss : ball r P k ⊂ ball r P (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨ball_mono r P k, Ne.symm heq⟩
        have hlt := Finset.card_lt_card hss
        omega

lemma subset_ball_card {r : ℤ × ℤ} {P : Finset (ℤ × ℤ)}
    (hr : r ∈ P) (hc : ConnectedIn (P : Set (ℤ × ℤ))) :
    P ⊆ ball r P P.card := by
  rcases ball_covers_or_card hr hc P.card with hcov | hcard
  · exact hcov
  · exfalso
    have hle : (ball r P P.card).card ≤ P.card := Finset.card_le_card (ball_subset hr P.card)
    omega

def box (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n

lemma subset_box_of_origin_conn {n : ℕ} {P : Finset (ℤ × ℤ)}
    (h0 : (0, 0) ∈ P) (hc : ConnectedIn (P : Set (ℤ × ℤ))) (hcard : P.card = n) :
    P ⊆ box n := by
  intro p hp
  have hpball : p ∈ ball (0, 0) P P.card := subset_ball_card h0 hc hp
  have hd := ball_dist (0, 0) P P.card p hpball
  rw [hcard] at hd
  unfold box
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

def Fixed (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (box n).powerset.filter (fun P => IsFixedPolyomino n P ∧ IsRooted P)

def HoleFree (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Fixed n).filter (fun P => ¬ HasHole P)

def OriginConn (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (box n).powerset.filter (fun P => IsFixedPolyomino n P ∧ (0, 0) ∈ P)

def a (n : ℕ) : ℕ := (Fixed n).card
def B (n : ℕ) : ℕ := (HoleFree n).card

lemma mem_Fixed_iff {n : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ Fixed n ↔ IsFixedPolyomino n P ∧ IsRooted P := by
  unfold Fixed
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨hfix, hroot⟩
    exact ⟨subset_box_of_origin_conn hroot.1 hfix.2 hfix.1, hfix, hroot⟩

lemma mem_HoleFree_iff {n : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ HoleFree n ↔ IsFixedPolyomino n P ∧ IsRooted P ∧ ¬ HasHole P := by
  unfold HoleFree
  rw [Finset.mem_filter, mem_Fixed_iff]
  tauto

lemma mem_OriginConn_iff {n : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ OriginConn n ↔ IsFixedPolyomino n P ∧ (0, 0) ∈ P := by
  unfold OriginConn
  rw [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨hfix, h0⟩
    exact ⟨subset_box_of_origin_conn h0 hfix.2 hfix.1, hfix, h0⟩

def bar (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range n).image (fun k : ℕ => ((k : ℤ), 0))

lemma bar_mem_Fixed {n : ℕ} (hn : 1 ≤ n) : bar n ∈ Fixed n := by
  rw [mem_Fixed_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold bar
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro i j h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      exact h.1
  · intro p hp q hq
    simp only [Finset.mem_coe, bar, Finset.mem_image, Finset.mem_range] at hp hq
    rcases hp with ⟨i, hi, rfl⟩
    rcases hq with ⟨j, hj, rfl⟩
    have hsub : ∀ x : ℤ, 0 ≤ x → x < n → (x, 0) ∈ (bar n : Set (ℤ × ℤ)) := by
      intro x hx1 hx2
      simp only [Finset.mem_coe, bar, Finset.mem_image, Finset.mem_range]
      exact ⟨x.toNat, by omega, by ext; simp; omega; simp⟩
    by_cases hij : i ≤ j
    · exact reachable_horiz _ i j 0 (by omega) (fun x h1 h2 => hsub x (by omega) (by omega))
    · exact reachable_symm
        (reachable_horiz _ j i 0 (by omega) (fun x h1 h2 => hsub x (by omega) (by omega)))
  · unfold bar
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    unfold lexLE
    omega

lemma one_le_a {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n :=
  Finset.card_pos.mpr ⟨bar n, bar_mem_Fixed hn⟩

lemma card_OriginConn_le {n : ℕ} : (OriginConn n).card ≤ n * a n := by
  let S := (Fixed n).sigma (fun R => R)
  let f : (Σ _ : Finset (ℤ × ℤ), ℤ × ℤ) → Finset (ℤ × ℤ) :=
    fun x => translate (-x.2.1) (-x.2.2) x.1
  have hsub : OriginConn n ⊆ S.image f := by
    intro Q hQ
    rw [mem_OriginConn_iff] at hQ
    rcases hQ with ⟨hfix, h0⟩
    have hne : Q.Nonempty := ⟨(0, 0), h0⟩
    let m := lexMin Q
    let R := shiftToOrigin Q
    have hRfix : IsFixedPolyomino n R :=
      (congruent_isFixedPolyomino (congruent_translate (-m.1) (-m.2) Q)).mp hfix
    have hRmem : R ∈ Fixed n := mem_Fixed_iff.mpr ⟨hRfix, isRooted_shiftToOrigin hne⟩
    have hr : (-m.1, -m.2) ∈ R := by
      refine Finset.mem_image.mpr ⟨(0, 0), h0, ?_⟩
      ext <;> simp [m]
    refine Finset.mem_image.mpr ⟨⟨R, (-m.1, -m.2)⟩, Finset.mem_sigma.mpr ⟨hRmem, hr⟩, ?_⟩
    show translate (-(-m.1)) (-(-m.2)) (translate (-m.1) (-m.2) Q) = Q
    unfold translate
    rw [Finset.image_image]
    ext p
    simp
  have h1 : (OriginConn n).card ≤ (S.image f).card := Finset.card_le_card hsub
  have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
  have h3 : S.card = a n * n := by
    rw [Finset.card_sigma]
    have hsum : ∑ R ∈ Fixed n, R.card = ∑ _R ∈ Fixed n, n := by
      refine Finset.sum_congr rfl fun R hR => ?_
      exact (mem_Fixed_iff.mp hR).1.1
    rw [hsum, Finset.sum_const, smul_eq_mul]
    rfl
  linarith

/-! Section 3: Free Polyominoes vs Canonical Fixed Polyominoes -/

abbrev FreeType (n : ℕ) :=
  Quot (fun (P Q : {P : Finset (ℤ × ℤ) // IsFixedPolyomino n P}) => Congruent P.1 Q.1)

abbrev HoleyFreeType (n : ℕ) :=
  Quot (fun (P Q : {P : Finset (ℤ × ℤ) // IsFixedPolyomino n P ∧ HasHole P}) =>
    Congruent P.1 Q.1)

abbrev HoleFreeFreeType (n : ℕ) :=
  Quot (fun (P Q : {P : Finset (ℤ × ℤ) // IsFixedPolyomino n P ∧ ¬ HasHole P}) =>
    Congruent P.1 Q.1)

lemma finite_FreeType {n : ℕ} (hn : 1 ≤ n) : Finite (FreeType n) := by
  let f : {P : Finset (ℤ × ℤ) // P ∈ Fixed n} → FreeType n :=
    fun P => Quot.mk _ ⟨P.1, (mem_Fixed_iff.mp P.2).1⟩
  have hsurj : Function.Surjective f := by
    intro c
    induction c using Quot.ind with
    | _ P =>
      have hcard : P.1.card = n := P.2.1
      have hne : P.1.Nonempty := Finset.card_pos.mp (by omega)
      let Q := shiftToOrigin P.1
      have hcong : Congruent P.1 Q := congruent_translate _ _ P.1
      have hQfix : IsFixedPolyomino n Q := (congruent_isFixedPolyomino hcong).mp P.2
      have hQmem : Q ∈ Fixed n := mem_Fixed_iff.mpr ⟨hQfix, isRooted_shiftToOrigin hne⟩
      refine ⟨⟨Q, hQmem⟩, ?_⟩
      have hq : Quot.mk (fun (X Y : {P : Finset (ℤ × ℤ) // IsFixedPolyomino n P}) =>
          Congruent X.1 Y.1) P = Quot.mk _ ⟨Q, hQfix⟩ := Quot.sound hcong
      exact hq.symm
  exact Finite.of_surjective f hsurj

lemma finite_HoleFreeFreeType_and_card {n : ℕ} (hn : 1 ≤ n) :
    Finite (HoleFreeFreeType n) ∧ Nat.card (HoleFreeFreeType n) ≤ B n := by
  let f : {P : Finset (ℤ × ℤ) // P ∈ HoleFree n} → HoleFreeFreeType n :=
    fun P => Quot.mk _ ⟨P.1, (mem_HoleFree_iff.mp P.2).1, (mem_HoleFree_iff.mp P.2).2.2⟩
  have hsurj : Function.Surjective f := by
    intro c
    induction c using Quot.ind with
    | _ P =>
      have hcard : P.1.card = n := P.2.1.1
      have hne : P.1.Nonempty := Finset.card_pos.mp (by omega)
      let Q := shiftToOrigin P.1
      have hcong : Congruent P.1 Q := congruent_translate _ _ P.1
      have hQfix : IsFixedPolyomino n Q := (congruent_isFixedPolyomino hcong).mp P.2.1
      have hQnh : ¬ HasHole Q := by
        intro hh
        exact P.2.2 ((congruent_hasHole hcong).mpr hh)
      have hQmem : Q ∈ HoleFree n :=
        mem_HoleFree_iff.mpr ⟨hQfix, isRooted_shiftToOrigin hne, hQnh⟩
      refine ⟨⟨Q, hQmem⟩, ?_⟩
      have hq : Quot.mk (fun (X Y : {P : Finset (ℤ × ℤ) // IsFixedPolyomino n P ∧ ¬ HasHole P}) =>
          Congruent X.1 Y.1) P = Quot.mk _ ⟨Q, hQfix, hQnh⟩ := Quot.sound hcong
      exact hq.symm
  refine ⟨Finite.of_surjective f hsurj, ?_⟩
  have hle := Nat.card_le_card_of_surjective f hsurj
  have hB : Nat.card {P : Finset (ℤ × ℤ) // P ∈ HoleFree n} = B n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl
  exact hle.trans_eq hB

def freeSplitEquiv (n : ℕ) : FreeType n ≃ HoleyFreeType n ⊕ HoleFreeFreeType n where
  toFun := Quot.lift
    (fun P =>
      if h : HasHole P.1 then Sum.inl (Quot.mk _ ⟨P.1, P.2, h⟩)
      else Sum.inr (Quot.mk _ ⟨P.1, P.2, h⟩))
    (fun P Q hcong => by
      have hiff := congruent_hasHole hcong
      by_cases hP : HasHole P.1
      · have hQ : HasHole Q.1 := hiff.mp hP
        simp only [dif_pos hP, dif_pos hQ]
        exact congrArg Sum.inl (Quot.sound hcong)
      · have hQ : ¬ HasHole Q.1 := fun h => hP (hiff.mpr h)
        simp only [dif_neg hP, dif_neg hQ]
        exact congrArg Sum.inr (Quot.sound hcong))
  invFun := Sum.elim
    (Quot.lift (fun P => Quot.mk _ ⟨P.1, P.2.1⟩) (fun _ _ h => Quot.sound h))
    (Quot.lift (fun P => Quot.mk _ ⟨P.1, P.2.1⟩) (fun _ _ h => Quot.sound h))
  left_inv c := by
    induction c using Quot.ind with
    | _ P =>
      by_cases hP : HasHole P.1 <;> simp [hP]
  right_inv x := by
    rcases x with c | c
    · induction c using Quot.ind with
      | _ P => simp [P.2.2]
    · induction c using Quot.ind with
      | _ P => simp [P.2.2]

lemma numPolyominoes_eq_add {n : ℕ} (hn : 1 ≤ n) :
    numPolyominoes n = numHoleyPolyominoes n + Nat.card (HoleFreeFreeType n) := by
  have : Finite (FreeType n) := finite_FreeType hn
  have : Finite (HoleyFreeType n ⊕ HoleFreeFreeType n) :=
    Finite.of_equiv (FreeType n) (freeSplitEquiv n)
  have : Finite (HoleyFreeType n) :=
    Finite.of_injective (Sum.inl : HoleyFreeType n → HoleyFreeType n ⊕ HoleFreeFreeType n)
      Sum.inl_injective
  have : Finite (HoleFreeFreeType n) :=
    Finite.of_injective (Sum.inr : HoleFreeFreeType n → HoleyFreeType n ⊕ HoleFreeFreeType n)
      Sum.inr_injective
  unfold numPolyominoes numHoleyPolyominoes
  rw [Nat.card_congr (freeSplitEquiv n), Nat.card_sum]

abbrev D4 := Bool × Bool × Bool

def rotD4 (d : D4) (p : ℤ × ℤ) : ℤ × ℤ :=
  iso 0 0 (if d.1 then -1 else 1) (if d.2.1 then -1 else 1) d.2.2 p

lemma a_le_eight_mul_numPolyominoes {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ 8 * numPolyominoes n := by
  have : Finite (FreeType n) := finite_FreeType hn
  let Φ : FreeType n × D4 → Finset (ℤ × ℤ) :=
    fun x => shiftToOrigin ((Quot.out x.1).1.image (rotD4 x.2))
  let ψ : FreeType n × D4 → {P : Finset (ℤ × ℤ) // P ∈ Fixed n} :=
    fun x => if h : Φ x ∈ Fixed n then ⟨Φ x, h⟩ else ⟨bar n, bar_mem_Fixed hn⟩
  have hsurj : Function.Surjective ψ := by
    rintro ⟨P, hP⟩
    let hPfix := (mem_Fixed_iff.mp hP).1
    let hProot := (mem_Fixed_iff.mp hP).2
    let c : FreeType n := Quot.mk _ ⟨P, hPfix⟩
    have hqeq : Quot.mk _ (Quot.out c) = c := Quot.out_eq c
    have hcong_all : ∀ {X Y : {Q : Finset (ℤ × ℤ) // IsFixedPolyomino n Q}},
        Quot.mk (fun (A B : {Q : Finset (ℤ × ℤ) // IsFixedPolyomino n Q}) => Congruent A.1 B.1) X =
        Quot.mk _ Y → Congruent X.1 Y.1 := by
      intro X Y hXY
      have heqv := Quot.eq.mp hXY
      clear hXY
      induction heqv with
      | rel _ _ h => exact h
      | refl _ => exact congruent_refl _
      | symm _ _ _ ih => exact congruent_symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact congruent_trans ih1 ih2
    have hcong : Congruent (Quot.out c).1 P := hcong_all hqeq
    rcases hcong with ⟨tx, ty, sx, sy, swap, hsx, hsy, hPeq⟩
    let d : D4 := (decide (sx = -1), decide (sy = -1), swap)
    have hsx_eq : (if d.1 then (-1 : ℤ) else 1) = sx := by
      rcases hsx with rfl | rfl <;> simp [d]
    have hsy_eq : (if d.2.1 then (-1 : ℤ) else 1) = sy := by
      rcases hsy with rfl | rfl <;> simp [d]
    have hP_trans : P = translate tx ty ((Quot.out c).1.image (rotD4 d)) := by
      rw [hPeq]
      unfold translate
      rw [Finset.image_image]
      congr 1
      funext p
      unfold rotD4 iso
      rw [hsx_eq, hsy_eq]
      cases swap <;> simp [d]
    have hSne : ((Quot.out c).1.image (rotD4 d)).Nonempty := by
      have hne : (Quot.out c).1.Nonempty := by
        have hc : (Quot.out c).1.card = n := (Quot.out c).2.1
        exact Finset.card_pos.mp (by omega)
      exact hne.image _
    have hΦ : Φ (c, d) = P := by
      show shiftToOrigin ((Quot.out c).1.image (rotD4 d)) = P
      rw [← shiftToOrigin_translate hSne tx ty, ← hP_trans, shiftToOrigin_of_isRooted hProot]
    refine ⟨(c, d), ?_⟩
    have hmem : Φ (c, d) ∈ Fixed n := hΦ ▸ hP
    simp only [ψ, dif_pos hmem]
    exact Subtype.ext hΦ
  have hle := Nat.card_le_card_of_surjective ψ hsurj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_prod] at hle
  have hD4 : Nat.card D4 = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hD4] at hle
  change a n ≤ numPolyominoes n * 8 at hle
  linarith

lemma numPolyominoes_pos {n : ℕ} (hn : 1 ≤ n) : 0 < numPolyominoes n := by
  have h1 := one_le_a hn
  have h2 := a_le_eight_mul_numPolyominoes hn
  omega

lemma one_sub_ratio_le {n : ℕ} (hn : 1 ≤ n) :
    1 - (numHoleyPolyominoes n : ℝ) / (numPolyominoes n : ℝ) ≤
      8 * ((B n : ℝ) / (a n : ℝ)) := by
  have hposN : (0 : ℝ) < (numPolyominoes n : ℝ) := Nat.cast_pos.mpr (numPolyominoes_pos hn)
  have hposA : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (by have := one_le_a hn; omega)
  have hadd : (numPolyominoes n : ℝ) =
      (numHoleyPolyominoes n : ℝ) + (Nat.card (HoleFreeFreeType n) : ℝ) := by
    exact_mod_cast numPolyominoes_eq_add hn
  have hB : (Nat.card (HoleFreeFreeType n) : ℝ) ≤ (B n : ℝ) :=
    Nat.cast_le.mpr (finite_HoleFreeFreeType_and_card hn).2
  have h8 : (a n : ℝ) ≤ 8 * (numPolyominoes n : ℝ) := by
    exact_mod_cast a_le_eight_mul_numPolyominoes hn
  have hsub : 1 - (numHoleyPolyominoes n : ℝ) / (numPolyominoes n : ℝ) =
      (Nat.card (HoleFreeFreeType n) : ℝ) / (numPolyominoes n : ℝ) := by
    field_simp
    linarith
  rw [hsub]
  have hmul : (Nat.card (HoleFreeFreeType n) : ℝ) * (a n : ℝ) ≤
      8 * (B n : ℝ) * (numPolyominoes n : ℝ) := by
    calc (Nat.card (HoleFreeFreeType n) : ℝ) * (a n : ℝ)
        ≤ (B n : ℝ) * (8 * (numPolyominoes n : ℝ)) :=
          mul_le_mul hB h8 (le_of_lt hposA) (Nat.cast_nonneg _)
      _ = 8 * (B n : ℝ) * (numPolyominoes n : ℝ) := by ring
  rw [mul_div_assoc', div_le_div_iff₀ hposN hposA]
  exact hmul

lemma ratio_le_one {n : ℕ} (hn : 1 ≤ n) :
    (numHoleyPolyominoes n : ℝ) / (numPolyominoes n : ℝ) ≤ 1 := by
  have hposN : (0 : ℝ) < (numPolyominoes n : ℝ) := Nat.cast_pos.mpr (numPolyominoes_pos hn)
  have hle : numHoleyPolyominoes n ≤ numPolyominoes n := by
    rw [numPolyominoes_eq_add hn]
    omega
  rw [div_le_one hposN]
  exact Nat.cast_le.mpr hle

/-! Section 4: Supermultiplicativity, Upper Bound 16^n, and Fekete Lemma -/

def glue (P Q : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P ∪ translate ((lexMax P).1 + 1) (lexMax P).2 Q

lemma glue_mem_Fixed {m n : ℕ} {P Q : Finset (ℤ × ℤ)}
    (hP : P ∈ Fixed m) (hQ : Q ∈ Fixed n) :
    glue P Q ∈ Fixed (m + n) := by
  rw [mem_Fixed_iff] at hP hQ ⊢
  rcases hP with ⟨⟨hPcard, hPconn⟩, hP0, hPlex⟩
  rcases hQ with ⟨⟨hQcard, hQconn⟩, hQ0, hQlex⟩
  have hPne : P.Nonempty := ⟨(0, 0), hP0⟩
  let M := lexMax P
  let Q' := translate (M.1 + 1) M.2 Q
  have hMmem : M ∈ P := lexMax_mem hPne
  have hM0 : 0 ≤ M.1 := by
    have := hPlex M hMmem
    unfold lexLE at this
    omega
  have hPbound : ∀ p ∈ P, p.1 ≤ M.1 := by
    intro p hp
    have : lexLE p M := le_lexMax hPne hp
    unfold lexLE at this
    omega
  have hQ'bound : ∀ q ∈ Q', M.1 + 1 ≤ q.1 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    have := hQlex r hr
    unfold lexLE at this
    omega
  have hdisj : Disjoint P Q' := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := hPbound p hp
    have h2 := hQ'bound p hq
    omega
  have hQ'conn : ConnectedIn (Q' : Set (ℤ × ℤ)) :=
    connectedIn_of_congruent (congruent_translate (M.1 + 1) M.2 Q) hQconn
  have hbridge : (M.1 + 1, M.2) ∈ Q' := by
    refine Finset.mem_image.mpr ⟨(0, 0), hQ0, ?_⟩
    ext <;> simp
  have hadj : Adj4 M (M.1 + 1, M.2) := by
    unfold Adj4; omega
  have hconn : ConnectedIn ((P ∪ Q' : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    have hPsub : (P : Set (ℤ × ℤ)) ⊆ ((P ∪ Q' : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      Finset.coe_subset.mpr Finset.subset_union_left
    have hQsub : (Q' : Set (ℤ × ℤ)) ⊆ ((P ∪ Q' : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
      Finset.coe_subset.mpr Finset.subset_union_right
    have hstep1 : Reachable ((P ∪ Q' : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) M (M.1 + 1, M.2) :=
      reachable_of_step (hPsub hMmem) (hQsub hbridge) hadj
    have hstep2 : Reachable ((P ∪ Q' : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) (M.1 + 1, M.2) M :=
      reachable_symm hstep1
    intro u hu v hv
    simp only [Finset.mem_coe, Finset.mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact reachable_mono hPsub (hPconn u hu v hv)
    · exact reachable_trans
        (reachable_mono hPsub (hPconn u hu M hMmem))
        (reachable_trans hstep1 (reachable_mono hQsub (hQ'conn (M.1 + 1, M.2) hbridge v hv)))
    · exact reachable_trans
        (reachable_mono hQsub (hQ'conn u hu (M.1 + 1, M.2) hbridge))
        (reachable_trans hstep2 (reachable_mono hPsub (hPconn M hMmem v hv)))
    · exact reachable_mono hQsub (hQ'conn u hu v hv)
  refine ⟨⟨?_, hconn⟩, ?_, ?_⟩
  · unfold glue
    rw [Finset.card_union_of_disjoint hdisj, translate_card, hPcard, hQcard]
  · exact Finset.mem_union_left _ hP0
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hPlex p hp
    · have h1 := hQ'bound p hp
      unfold lexLE
      omega

lemma a_supermul {m n : ℕ} :
    a m * a n ≤ a (m + n) := by
  have hmap : ((Fixed m ×ˢ Fixed n).image (fun x => glue x.1 x.2)) ⊆ Fixed (m + n) := by
    intro R hR
    rcases Finset.mem_image.mp hR with ⟨⟨P, Q⟩, hPQ, rfl⟩
    rcases Finset.mem_product.mp hPQ with ⟨hP, hQ⟩
    exact glue_mem_Fixed hP hQ
  have hinj : Set.InjOn (fun x : Finset (ℤ × ℤ) × Finset (ℤ × ℤ) => glue x.1 x.2)
      ((Fixed m ×ˢ Fixed n : Finset _) : Set _) := by
    rintro ⟨P₁, Q₁⟩ h1 ⟨P₂, Q₂⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hP1 := mem_Fixed_iff.mp h1.1
    have hP2 := mem_Fixed_iff.mp h2.1
    have hQ1 := mem_Fixed_iff.mp h1.2
    have hQ2 := mem_Fixed_iff.mp h2.2
    have hP1ne : P₁.Nonempty := ⟨(0, 0), hP1.2.1⟩
    have hP2ne : P₂.Nonempty := ⟨(0, 0), hP2.2.1⟩
    have hM1 : ∀ p ∈ P₁, p.1 ≤ (lexMax P₁).1 := fun p hp => by
      have := le_lexMax hP1ne hp; unfold lexLE at this; omega
    have hM2 : ∀ p ∈ P₂, p.1 ≤ (lexMax P₂).1 := fun p hp => by
      have := le_lexMax hP2ne hp; unfold lexLE at this; omega
    have hQ1b : ∀ q ∈ translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₁,
        (lexMax P₁).1 + 1 ≤ q.1 := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
      have := hQ1.2.2 r hr; unfold lexLE at this; omega
    have hQ2b : ∀ q ∈ translate ((lexMax P₂).1 + 1) (lexMax P₂).2 Q₂,
        (lexMax P₂).1 + 1 ≤ q.1 := fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
      have := hQ2.2.2 r hr; unfold lexLE at this; omega
    have hPeq : P₁ = P₂ := by
      have hsub_or : P₁ ⊆ P₂ ∨ P₂ ⊆ P₁ := by
        by_contra hnot
        push Not at hnot
        rcases Finset.not_subset.mp hnot.1 with ⟨p₁, hp₁1, hp₁2⟩
        rcases Finset.not_subset.mp hnot.2 with ⟨p₂, hp₂2, hp₂1⟩
        have hp₁in : p₁ ∈ glue P₂ Q₂ := heq ▸ Finset.mem_union_left _ hp₁1
        have hp₁Q : p₁ ∈ translate ((lexMax P₂).1 + 1) (lexMax P₂).2 Q₂ :=
          (Finset.mem_union.mp hp₁in).resolve_left hp₁2
        have hp₂in : p₂ ∈ glue P₁ Q₁ := heq.symm ▸ Finset.mem_union_left _ hp₂2
        have hp₂Q : p₂ ∈ translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₁ :=
          (Finset.mem_union.mp hp₂in).resolve_left hp₂1
        have hlt1 : (lexMax P₂).1 + 1 ≤ (lexMax P₁).1 := (hQ2b p₁ hp₁Q).trans (hM1 p₁ hp₁1)
        have hlt2 : (lexMax P₁).1 + 1 ≤ (lexMax P₂).1 := (hQ1b p₂ hp₂Q).trans (hM2 p₂ hp₂2)
        omega
      rcases hsub_or with hsub | hsub
      · exact Finset.eq_of_subset_of_card_le hsub (by rw [hP1.1.1, hP2.1.1])
      · exact (Finset.eq_of_subset_of_card_le hsub (by rw [hP1.1.1, hP2.1.1])).symm
    subst hPeq
    have hdisj1 : Disjoint P₁ (translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₁) := by
      rw [Finset.disjoint_left]
      intro p hp hq; have := hM1 p hp; have := hQ1b p hq; omega
    have hdisj2 : Disjoint P₁ (translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₂) := by
      rw [Finset.disjoint_left]
      intro p hp hq; have := hM1 p hp; have := hQ2b p hq; omega
    have hQ'eq : translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₁ =
        translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₂ := by
      ext p
      constructor
      · intro hp
        have hnotP : p ∉ P₁ := Finset.disjoint_right.mp hdisj1 hp
        have hin : p ∈ glue P₁ Q₂ := heq ▸ Finset.mem_union_right _ hp
        exact (Finset.mem_union.mp hin).resolve_left hnotP
      · intro hp
        have hnotP : p ∉ P₁ := Finset.disjoint_right.mp hdisj2 hp
        have hin : p ∈ glue P₁ Q₁ := heq.symm ▸ Finset.mem_union_right _ hp
        exact (Finset.mem_union.mp hin).resolve_left hnotP
    have hQeq : Q₁ = Q₂ := by
      ext q
      have hinjT := translate_injective ((lexMax P₁).1 + 1) (lexMax P₁).2
      constructor
      · intro hq
        have hmem : (q.1 + ((lexMax P₁).1 + 1), q.2 + (lexMax P₁).2) ∈
            translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₂ :=
          hQ'eq ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨q', hq', heq'⟩
        rwa [hinjT heq'] at hq'
      · intro hq
        have hmem : (q.1 + ((lexMax P₁).1 + 1), q.2 + (lexMax P₁).2) ∈
            translate ((lexMax P₁).1 + 1) (lexMax P₁).2 Q₁ :=
          hQ'eq.symm ▸ Finset.mem_image.mpr ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨q', hq', heq'⟩
        rwa [hinjT heq'] at hq'
    exact Prod.ext rfl hQeq
  calc a m * a n = (Fixed m ×ˢ Fixed n).card := (Finset.card_product _ _).symm
    _ = ((Fixed m ×ˢ Fixed n).image (fun x => glue x.1 x.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fixed (m + n)).card := Finset.card_le_card hmap

def step (d : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  match d.1 with
  | 0 => (p.1 + 1, p.2)
  | 1 => (p.1 - 1, p.2)
  | 2 => (p.1, p.2 + 1)
  | _ => (p.1, p.2 - 1)

def opp (d : Fin 4) : Fin 4 :=
  match d.1 with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨0, by omega⟩
  | 2 => ⟨3, by omega⟩
  | _ => ⟨2, by omega⟩

lemma step_opp (d : Fin 4) (p : ℤ × ℤ) : step (opp d) (step d p) = p := by
  fin_cases d <;> ext <;> simp [step, opp]

lemma exists_step_of_adj4 {p q : ℤ × ℤ} (h : Adj4 p q) : ∃ d : Fin 4, step d p = q := by
  unfold Adj4 at h
  by_cases h1 : q.1 = p.1 + 1 ∧ q.2 = p.2
  · exact ⟨⟨0, by omega⟩, by ext <;> simp [step, h1.1, h1.2]⟩
  · by_cases h2 : q.1 = p.1 - 1 ∧ q.2 = p.2
    · exact ⟨⟨1, by omega⟩, by ext <;> simp [step, h2.1, h2.2]⟩
    · by_cases h3 : q.1 = p.1 ∧ q.2 = p.2 + 1
      · exact ⟨⟨2, by omega⟩, by ext <;> simp [step, h3.1, h3.2]⟩
      · refine ⟨⟨3, by omega⟩, ?_⟩
        ext <;> simp [step] <;> omega

def walkEnd (r : ℤ × ℤ) : List (Fin 4) → ℤ × ℤ
  | [] => r
  | d :: ds => walkEnd (step d r) ds

def walkVisited (r : ℤ × ℤ) : List (Fin 4) → Finset (ℤ × ℤ)
  | [] => {r}
  | d :: ds => insert r (walkVisited (step d r) ds)

lemma walkEnd_append (r : ℤ × ℤ) (w₁ w₂ : List (Fin 4)) :
    walkEnd r (w₁ ++ w₂) = walkEnd (walkEnd r w₁) w₂ := by
  induction w₁ generalizing r with
  | nil => rfl
  | cons d ds ih => exact ih (step d r)

lemma walkVisited_append (r : ℤ × ℤ) (w₁ w₂ : List (Fin 4)) :
    walkVisited r (w₁ ++ w₂) = walkVisited r w₁ ∪ walkVisited (walkEnd r w₁) w₂ := by
  induction w₁ generalizing r with
  | nil =>
    simp [walkVisited, walkEnd]
    have hmem : r ∈ walkVisited r w₂ := by
      cases w₂ <;> simp [walkVisited]
    exact (Finset.insert_eq_of_mem hmem).symm
  | cons d ds ih =>
    simp [walkVisited, walkEnd, ih (step d r), Finset.insert_union]

lemma exists_split_of_mem_walkVisited {r w : ℤ × ℤ} {ws : List (Fin 4)}
    (hw : w ∈ walkVisited r ws) :
    ∃ w₁ w₂, ws = w₁ ++ w₂ ∧ walkEnd r w₁ = w := by
  induction ws generalizing r with
  | nil =>
    simp only [walkVisited, Finset.mem_singleton] at hw
    exact ⟨[], [], rfl, hw.symm⟩
  | cons d ds ih =>
    simp only [walkVisited, Finset.mem_insert] at hw
    rcases hw with rfl | hmem
    · exact ⟨[], d :: ds, rfl, rfl⟩
    · obtain ⟨w₁, w₂, hsplit, hend⟩ := ih hmem
      exact ⟨d :: w₁, w₂, by simp [hsplit], hend⟩

lemma exists_noncut {r : ℤ × ℤ} {P : Finset (ℤ × ℤ)}
    (hcard : 2 ≤ P.card) (hr : r ∈ P) (hc : ConnectedIn (P : Set (ℤ × ℤ))) :
    ∃ u ∈ P, u ≠ r ∧ ConnectedIn ((P.erase u : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ∧
      ∃ w ∈ P.erase u, Adj4 w u := by
  have hex : ∃ k, P ⊆ ball r P k := ⟨P.card, subset_ball_card hr hc⟩
  let k := Nat.find hex
  have hk : P ⊆ ball r P k := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    have hle : P.card ≤ (ball r P 0).card := Finset.card_le_card hk
    simp [ball] at hle
    omega
  let k' := k - 1
  have hk_eq : k = k' + 1 := by omega
  have hnot : ¬ P ⊆ ball r P k' := Nat.find_min hex (by omega)
  rcases Finset.not_subset.mp hnot with ⟨u, huP, huNot⟩
  have hur : u ≠ r := by
    intro heq
    subst heq
    exact huNot (mem_ball_self u P k')
  have hsub_erase : ball r P k' ⊆ P.erase u := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, ball_subset hr k' hx⟩
    intro hxu
    subst hxu
    exact huNot hx
  have huIn : u ∈ ball r P (k' + 1) := hk_eq ▸ hk huP
  rw [ball, Finset.mem_union] at huIn
  have huFilt : u ∈ P.filter (fun q => ∃ p ∈ ball r P k', Adj4 p q) :=
    huIn.resolve_left huNot
  rcases (Finset.mem_filter.mp huFilt).2 with ⟨w, hwBall, hwAdj⟩
  have hconn_erase : ConnectedIn ((P.erase u : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    have hto_r : ∀ v ∈ P.erase u, Reachable ((P.erase u : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) r v := by
      intro v hv
      have hvP : v ∈ P := Finset.mem_of_mem_erase hv
      have hvIn : v ∈ ball r P (k' + 1) := hk_eq ▸ hk hvP
      rw [ball, Finset.mem_union] at hvIn
      rcases hvIn with hvBall | hvFilt
      · exact reachable_mono (Finset.coe_subset.mpr hsub_erase) (ball_reachable hr k' v hvBall)
      · rcases (Finset.mem_filter.mp hvFilt).2 with ⟨y, hyBall, hyAdj⟩
        have h1 := reachable_mono (Finset.coe_subset.mpr hsub_erase) (ball_reachable hr k' y hyBall)
        have h2 := reachable_of_step
          (Finset.mem_coe.mpr (hsub_erase hyBall))
          (Finset.mem_coe.mpr hv)
          hyAdj
        exact reachable_trans h1 h2
    intro p hp q hq
    exact reachable_trans (reachable_symm (hto_r p hp)) (hto_r q hq)
  exact ⟨u, huP, hur, hconn_erase, w, hsub_erase hwBall, hwAdj⟩

lemma exists_closed_walk :
    ∀ n : ℕ, 1 ≤ n → ∀ (r : ℤ × ℤ) (P : Finset (ℤ × ℤ)),
      P.card = n → r ∈ P → ConnectedIn (P : Set (ℤ × ℤ)) →
      ∃ ws : List (Fin 4),
        ws.length = 2 * (n - 1) ∧ walkEnd r ws = r ∧ walkVisited r ws = P := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ m ih =>
    intro _ r P hcard hr hc
    by_cases hm : m = 0
    · subst hm
      have hPeq : P = {r} := Finset.card_eq_one.mp hcard |> fun ⟨x, hx⟩ => by
        rw [hx, Finset.mem_singleton] at hr
        rwa [← hr] at hx
      refine ⟨[], by simp, rfl, ?_⟩
      simp [walkVisited, hPeq]
    · have hm1 : 1 ≤ m := by omega
      obtain ⟨u, huP, hur, hc', w, hw', hadj⟩ := exists_noncut (by omega) hr hc
      let P' := P.erase u
      have hcard' : P'.card = m := by
        rw [Finset.card_erase_of_mem huP, hcard]
        omega
      have hr' : r ∈ P' := Finset.mem_erase.mpr ⟨hur.symm, hr⟩
      obtain ⟨ws, hlen, hend, hvis⟩ := ih hm1 r P' hcard' hr' hc'
      have hwvis : w ∈ walkVisited r ws := hvis.symm ▸ hw'
      obtain ⟨w₁, w₂, hsplit, hend₁⟩ := exists_split_of_mem_walkVisited hwvis
      obtain ⟨d, hstep⟩ := exists_step_of_adj4 hadj
      have hback : step (opp d) u = w := by
        rw [← hstep]
        exact step_opp d w
      let ws' := w₁ ++ [d, opp d] ++ w₂
      refine ⟨ws', ?_, ?_, ?_⟩
      · have hlen_split : w₁.length + w₂.length = 2 * (m - 1) := by
          rw [← List.length_append, ← hsplit, hlen]
        simp only [ws', List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [ws', walkEnd_append, hend₁, walkEnd, hstep, hback]
        rw [← hend₁, ← walkEnd_append, ← hsplit]
        exact hend
      · have hend12 : walkEnd r (w₁ ++ [d, opp d]) = w := by
          simp only [walkEnd_append, hend₁, walkEnd, hstep, hback]
        have h1 : walkVisited r ws' =
            walkVisited r w₁ ∪ walkVisited w [d, opp d] ∪ walkVisited w w₂ := by
          simp only [ws', walkVisited_append, hend₁, hend12]
        have h2 : walkVisited w [d, opp d] = {w, u} := by
          simp only [walkVisited, hstep, hback]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
        have h3 : walkVisited r w₁ ∪ walkVisited w w₂ = P' := by
          rw [← hend₁, ← walkVisited_append, ← hsplit]
          exact hvis
        rw [h1, h2]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hx | rfl | rfl) | hx)
          · exact Finset.mem_of_mem_erase (h3 ▸ Finset.mem_union_left _ hx)
          · exact Finset.mem_of_mem_erase hw'
          · exact huP
          · exact Finset.mem_of_mem_erase (h3 ▸ Finset.mem_union_right _ hx)
        · intro hx
          by_cases hxu : x = u
          · left; right; right; exact hxu
          · have hx' : x ∈ P' := Finset.mem_erase.mpr ⟨hxu, hx⟩
            rw [← h3, Finset.mem_union] at hx'
            rcases hx' with hx1 | hx2
            · left; left; exact hx1
            · right; exact hx2

lemma a_le_sixteen_pow {n : ℕ} (hn : 1 ≤ n) : a n ≤ 16 ^ n := by
  let S : Finset (Fin (2 * (n - 1)) → Fin 4) := Finset.univ
  let f : (Fin (2 * (n - 1)) → Fin 4) → Finset (ℤ × ℤ) :=
    fun g => walkVisited (0, 0) (List.ofFn g)
  have hsub : Fixed n ⊆ S.image f := by
    intro P hP
    rcases mem_Fixed_iff.mp hP with ⟨⟨hcard, hc⟩, h0, _⟩
    obtain ⟨ws, hlen, _, hvis⟩ := exists_closed_walk n hn (0, 0) P hcard h0 hc
    let g : Fin (2 * (n - 1)) → Fin 4 := fun i => ws.get ⟨i.1, by omega⟩
    have hofFn : List.ofFn g = ws := by
      refine List.ext_get (by simp [hlen]) fun i hi1 hi2 => ?_
      simp [g]
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ g, ?_⟩
    simp [f, hofFn, hvis]
  have h1 : a n ≤ (S.image f).card := Finset.card_le_card hsub
  have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
  have h3 : S.card = 4 ^ (2 * (n - 1)) := by
    simp [S]
  have h4 : 4 ^ (2 * (n - 1)) ≤ 16 ^ n := by
    calc 4 ^ (2 * (n - 1)) = (4 ^ 2) ^ (n - 1) := by rw [pow_mul]
      _ = 16 ^ (n - 1) := by norm_num
      _ ≤ 16 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le n 1)
  exact h1.trans (h2.trans (h3.le.trans h4))

def uSeq (n : ℕ) : ℝ :=
  if n = 0 then 0 else -Real.log (a n : ℝ)

lemma uSeq_subadditive : Subadditive uSeq := by
  intro m n
  by_cases hm : m = 0
  · subst hm; simp [uSeq]
  · by_cases hn : n = 0
    · subst hn; simp [uSeq]
    · have hmn : m + n ≠ 0 := by omega
      simp only [uSeq, hm, hn, hmn, ↓reduceIte]
      have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      have ha_m : (0 : ℝ) < (a m : ℝ) := Nat.cast_pos.mpr (by have := one_le_a hm1; omega)
      have ha_n : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (by have := one_le_a hn1; omega)
      have hmul : (a m : ℝ) * (a n : ℝ) ≤ (a (m + n) : ℝ) := by
        exact_mod_cast a_supermul (m := m) (n := n)
      have hlog : Real.log (a m : ℝ) + Real.log (a n : ℝ) ≤ Real.log (a (m + n) : ℝ) := by
        rw [← Real.log_mul ha_m.ne' ha_n.ne']
        exact Real.log_le_log (mul_pos ha_m ha_n) hmul
      linarith

lemma uSeq_div_lower (n : ℕ) : -Real.log 16 ≤ uSeq n / (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    simp only [uSeq, ↓reduceIte, Nat.cast_zero, div_zero]
    have : (0 : ℝ) ≤ Real.log 16 := Real.log_nonneg (by norm_num)
    linarith
  · have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (by have := one_le_a hn1; omega)
    have hle : (a n : ℝ) ≤ (16 : ℝ) ^ n := by
      exact_mod_cast a_le_sixteen_pow hn1
    have hlog : Real.log (a n : ℝ) ≤ (n : ℝ) * Real.log 16 := by
      calc Real.log (a n : ℝ) ≤ Real.log ((16 : ℝ) ^ n) := Real.log_le_log ha_pos hle
        _ = (n : ℝ) * Real.log 16 := Real.log_pow 16 n
    simp only [uSeq, hn, ↓reduceIte]
    rw [le_div_iff₀ hnpos]
    linarith

lemma uSeq_bddBelow : BddBelow (Set.range fun n => uSeq n / (n : ℝ)) := by
  refine ⟨-Real.log 16, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact uSeq_div_lower n

lemma fekete_limit :
    ∃ L : ℝ, -Real.log 16 ≤ L ∧ L ≤ 0 ∧
      Filter.Tendsto (fun n : ℕ => uSeq n / (n : ℝ)) Filter.atTop (nhds L) ∧
      ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ (Real.exp (-L)) ^ n := by
  refine ⟨uSeq_subadditive.lim, ?_, ?_, uSeq_subadditive.tendsto_lim uSeq_bddBelow, ?_⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (uSeq_subadditive.tendsto_lim uSeq_bddBelow)
      (Filter.Eventually.of_forall uSeq_div_lower)
  · have h1 := uSeq_subadditive.lim_le_div uSeq_bddBelow (n := 1) (by omega)
    have ha1 : (1 : ℝ) ≤ (a 1 : ℝ) := by exact_mod_cast one_le_a (le_refl 1)
    have hlog1 : 0 ≤ Real.log (a 1 : ℝ) := Real.log_nonneg ha1
    simp only [uSeq, one_ne_zero, ↓reduceIte, Nat.cast_one, div_one] at h1
    linarith
  · intro n hn
    have hlim := uSeq_subadditive.lim_le_div uSeq_bddBelow (n := n) (by omega)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (by have := one_le_a hn; omega)
    simp only [uSeq, show n ≠ 0 by omega, ↓reduceIte] at hlim
    rw [le_div_iff₀ hnpos] at hlim
    have hlog : Real.log (a n : ℝ) ≤ (n : ℝ) * (-uSeq_subadditive.lim) := by linarith
    calc (a n : ℝ) = Real.exp (Real.log (a n : ℝ)) := (Real.exp_log ha_pos).symm
      _ ≤ Real.exp ((n : ℝ) * (-uSeq_subadditive.lim)) := Real.exp_le_exp.mpr hlog
      _ = (Real.exp (-uSeq_subadditive.lim)) ^ n := Real.exp_nat_mul _ n

/-! Section 5: 5x5 Hollow-Box Replacement, Double Counting, and Asymptotics -/

def tileOf (p : ℤ × ℤ) : ℤ × ℤ := (p.1 / 5, p.2 / 5)

def tile (τ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico (5 * τ.1) (5 * τ.1 + 5) ×ˢ Finset.Ico (5 * τ.2) (5 * τ.2 + 5)

def center (τ : ℤ × ℤ) : ℤ × ℤ := (5 * τ.1 + 2, 5 * τ.2 + 2)
def corner (τ : ℤ × ℤ) : ℤ × ℤ := (5 * τ.1, 5 * τ.2)
def hollow (τ : ℤ × ℤ) : Finset (ℤ × ℤ) := (tile τ).erase (center τ)

lemma mem_tile_iff {p τ : ℤ × ℤ} : p ∈ tile τ ↔ tileOf p = τ := by
  unfold tile tileOf
  simp only [Finset.mem_product, Finset.mem_Ico, Prod.ext_iff]
  omega

lemma center_mem_tile (τ : ℤ × ℤ) : center τ ∈ tile τ := by
  rw [mem_tile_iff]
  unfold tileOf center
  ext <;> simp <;> omega

lemma corner_mem_hollow (τ : ℤ × ℤ) : corner τ ∈ hollow τ := by
  unfold hollow
  refine Finset.mem_erase.mpr ⟨?_, ?_⟩
  · unfold corner center
    intro h
    simp only [Prod.mk.injEq] at h
    omega
  · rw [mem_tile_iff]
    unfold tileOf corner
    ext <;> simp

lemma tileOf_of_mem_hollow {p τ : ℤ × ℤ} (h : p ∈ hollow τ) : tileOf p = τ :=
  mem_tile_iff.mp (Finset.mem_of_mem_erase h)

lemma card_tile (τ : ℤ × ℤ) : (tile τ).card = 25 := by
  unfold tile
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico]
  have h1 : 5 * τ.1 + 5 - 5 * τ.1 = 5 := by ring
  have h2 : 5 * τ.2 + 5 - 5 * τ.2 = 5 := by ring
  rw [h1, h2]
  rfl

lemma card_hollow (τ : ℤ × ℤ) : (hollow τ).card = 24 := by
  unfold hollow
  rw [Finset.card_erase_of_mem (center_mem_tile τ), card_tile]

lemma pairwiseDisjoint_tile (S : Set (ℤ × ℤ)) : S.PairwiseDisjoint tile := by
  intro τ₁ _ τ₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p h1 h2
  rw [mem_tile_iff] at h1 h2
  exact hne (h1.symm.trans h2)

lemma pairwiseDisjoint_hollow (S : Set (ℤ × ℤ)) : S.PairwiseDisjoint hollow := by
  intro τ₁ _ τ₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro p h1 h2
  exact hne ((tileOf_of_mem_hollow h1).symm.trans (tileOf_of_mem_hollow h2))

lemma connectedIn_hollow (τ : ℤ × ℤ) : ConnectedIn (hollow τ : Set (ℤ × ℤ)) := by
  have hto_corner : ∀ p ∈ hollow τ, Reachable (hollow τ : Set (ℤ × ℤ)) (corner τ) p := by
    intro p hp
    have hpt : p ∈ tile τ := Finset.mem_of_mem_erase hp
    have hpne : p ≠ center τ := (Finset.mem_erase.mp hp).1
    unfold tile at hpt
    simp only [Finset.mem_product, Finset.mem_Ico] at hpt
    have hmem : ∀ x y : ℤ,
        5 * τ.1 ≤ x → x < 5 * τ.1 + 5 →
        5 * τ.2 ≤ y → y < 5 * τ.2 + 5 →
        (x, y) ≠ center τ → (x, y) ∈ (hollow τ : Set (ℤ × ℤ)) := by
      intro x y hx1 hx2 hy1 hy2 hne
      simp only [Finset.mem_coe, hollow, Finset.mem_erase, tile, Finset.mem_product, Finset.mem_Ico]
      exact ⟨hne, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    by_cases hx : p.1 = 5 * τ.1 + 2
    · have hy : p.2 ≠ 5 * τ.2 + 2 := by
        intro hy
        apply hpne
        ext <;> simp [center, hx, hy]
      have h1 : Reachable (hollow τ : Set (ℤ × ℤ)) (5 * τ.1, 5 * τ.2) (5 * τ.1, p.2) :=
        reachable_vert _ (5 * τ.1) (5 * τ.2) p.2 hpt.2.1 (fun y h1 h2 =>
          hmem (5 * τ.1) y (by omega) (by omega) (by omega) (by omega)
            (fun hc => by simp [center] at hc))
      have h2 : Reachable (hollow τ : Set (ℤ × ℤ)) (5 * τ.1, p.2) (p.1, p.2) :=
        reachable_horiz _ (5 * τ.1) p.1 p.2 hpt.1.1 (fun x h1 h2 =>
          hmem x p.2 (by omega) (by omega) (by omega) (by omega)
            (fun hc => by simp [center] at hc; omega))
      exact reachable_trans h1 h2
    · have h1 : Reachable (hollow τ : Set (ℤ × ℤ)) (5 * τ.1, 5 * τ.2) (p.1, 5 * τ.2) :=
        reachable_horiz _ (5 * τ.1) p.1 (5 * τ.2) hpt.1.1 (fun x h1 h2 =>
          hmem x (5 * τ.2) (by omega) (by omega) (by omega) (by omega)
            (fun hc => by simp [center] at hc))
      have h2 : Reachable (hollow τ : Set (ℤ × ℤ)) (p.1, 5 * τ.2) (p.1, p.2) :=
        reachable_vert _ p.1 (5 * τ.2) p.2 hpt.2.1 (fun y h1 h2 =>
          hmem p.1 y (by omega) (by omega) (by omega) (by omega)
            (fun hc => by simp [center] at hc; omega))
      exact reachable_trans h1 h2
  intro p hp q hq
  exact reachable_trans (reachable_symm (hto_corner p hp)) (hto_corner q hq)

lemma adj4_boundary_mem_hollow {τ u v : ℤ × ℤ}
    (hu : u ∈ tile τ) (hv : v ∉ tile τ) (hadj : Adj4 u v) : u ∈ hollow τ := by
  refine Finset.mem_erase.mpr ⟨?_, hu⟩
  intro huc
  subst huc
  apply hv
  unfold center tile Adj4 at *
  simp only [Finset.mem_product, Finset.mem_Ico]
  omega

lemma hasHole_of_inter_tile_eq_hollow {P : Finset (ℤ × ℤ)} {τ : ℤ × ℤ}
    (h : P ∩ tile τ = hollow τ) : HasHole P := by
  have hc_not : center τ ∉ P := by
    intro hcP
    have hmem : center τ ∈ P ∩ tile τ := Finset.mem_inter.mpr ⟨hcP, center_mem_tile τ⟩
    rw [h] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  obtain ⟨out, hout⟩ := Infinite.exists_notMem_finset (insert (center τ) P)
  have hout_ne : out ≠ center τ := fun heq => hout (Finset.mem_insert.mpr (Or.inl heq))
  have hout_notP : out ∉ P := fun hP => hout (Finset.mem_insert.mpr (Or.inr hP))
  intro hconn
  have hreach := hconn (center τ) hc_not out hout_notP
  rcases Relation.ReflTransGen.cases_head hreach with heq | ⟨v, ⟨_, hvnotP, hadj⟩, _⟩
  · exact hout_ne heq.symm
  · have hv_tile : v ∈ tile τ := by
      unfold center tile Adj4 at *
      simp only [Finset.mem_product, Finset.mem_Ico]
      omega
    have hv_ne : v ≠ center τ := fun heq => adj4_irrefl (center τ) (heq ▸ hadj)
    have hv_hol : v ∈ hollow τ := Finset.mem_erase.mpr ⟨hv_ne, hv_tile⟩
    rw [← h] at hv_hol
    exact hvnotP (Finset.mem_inter.mp hv_hol).1

def usedTiles (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (P.image tileOf).erase (0, 0)

lemma card_le_usedTiles (P : Finset (ℤ × ℤ)) :
    P.card ≤ 25 * ((usedTiles P).card + 1) := by
  have hsub : P ⊆ (P.image tileOf).biUnion tile := by
    intro p hp
    exact Finset.mem_biUnion.mpr ⟨tileOf p, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      mem_tile_iff.mpr rfl⟩
  have h1 : P.card ≤ ((P.image tileOf).biUnion tile).card := Finset.card_le_card hsub
  have h2 : ((P.image tileOf).biUnion tile).card = 25 * (P.image tileOf).card := by
    rw [Finset.card_biUnion (pairwiseDisjoint_tile _)]
    simp [card_tile, mul_comm]
  have h3 : (P.image tileOf).card ≤ (usedTiles P).card + 1 := by
    unfold usedTiles
    have := Finset.card_erase_add_one (s := P.image tileOf) (a := (0, 0))
    by_cases h0 : (0, 0) ∈ P.image tileOf
    · have := this h0; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  omega

def replace (P S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.filter (fun p => tileOf p ∉ S) ∪ S.biUnion hollow

lemma mem_replace_of_mem {P S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (h : tileOf p ∈ S) :
    p ∈ replace P S ↔ p ∈ hollow (tileOf p) := by
  unfold replace
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (⟨_, hnot⟩ | ⟨τ, hτS, hpτ⟩)
    · exact False.elim (hnot h)
    · rw [tileOf_of_mem_hollow hpτ]
      exact hpτ
  · intro hp
    exact Or.inr ⟨tileOf p, h, hp⟩

lemma mem_replace_of_notMem {P S : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (h : tileOf p ∉ S) :
    p ∈ replace P S ↔ p ∈ P := by
  unfold replace
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (⟨hp, _⟩ | ⟨τ, hτS, hpτ⟩)
    · exact hp
    · rw [← tileOf_of_mem_hollow hpτ] at hτS
      exact False.elim (h hτS)
  · intro hp
    exact Or.inl ⟨hp, h⟩

lemma replace_inter_tile_of_mem {P S : Finset (ℤ × ℤ)} {τ : ℤ × ℤ} (h : τ ∈ S) :
    replace P S ∩ tile τ = hollow τ := by
  ext p
  simp only [Finset.mem_inter, mem_tile_iff]
  constructor
  · rintro ⟨hp, rfl⟩
    exact (mem_replace_of_mem h).mp hp
  · intro hp
    have ht : tileOf p = τ := tileOf_of_mem_hollow hp
    refine ⟨(mem_replace_of_mem (ht.symm ▸ h)).mpr (ht.symm ▸ hp), ht⟩

lemma replace_inter_tile_of_notMem {P S : Finset (ℤ × ℤ)} {τ : ℤ × ℤ} (h : τ ∉ S) :
    replace P S ∩ tile τ = P ∩ tile τ := by
  ext p
  simp only [Finset.mem_inter, mem_tile_iff]
  constructor
  · rintro ⟨hp, rfl⟩
    exact ⟨(mem_replace_of_notMem h).mp hp, rfl⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨(mem_replace_of_notMem h).mpr hp, rfl⟩

lemma origin_mem_replace {P S : Finset (ℤ × ℤ)} (h0 : (0, 0) ∈ P) (hS : (0, 0) ∉ S) :
    (0, 0) ∈ replace P S := by
  have ht : tileOf (0, 0) = (0, 0) := by unfold tileOf; simp
  exact (mem_replace_of_notMem (ht.symm ▸ hS)).mpr h0

lemma connectedIn_replace {P S : Finset (ℤ × ℤ)}
    (hc : ConnectedIn (P : Set (ℤ × ℤ)))
    (hne : ∀ τ ∈ S, (P ∩ tile τ).Nonempty) :
    ConnectedIn (replace P S : Set (ℤ × ℤ)) := by
  let Q := replace P S
  let rep : ℤ × ℤ → ℤ × ℤ := fun x => if tileOf x ∈ S then corner (tileOf x) else x
  have hhollow_sub : ∀ τ ∈ S, (hollow τ : Set (ℤ × ℤ)) ⊆ (Q : Set (ℤ × ℤ)) := by
    intro τ hτ x hx
    have ht : tileOf x = τ := tileOf_of_mem_hollow hx
    exact Finset.mem_coe.mpr ((mem_replace_of_mem (ht.symm ▸ hτ)).mpr (ht.symm ▸ hx))
  have hrep_mem : ∀ x ∈ P, rep x ∈ Q := by
    intro x hx
    by_cases hS : tileOf x ∈ S
    · simp only [rep, if_pos hS]
      exact hhollow_sub (tileOf x) hS (corner_mem_hollow (tileOf x))
    · simp only [rep, if_neg hS]
      exact (mem_replace_of_notMem hS).mpr hx
  have hstep_rep : ∀ p ∈ P, ∀ q ∈ P, Adj4 p q →
      Reachable (Q : Set (ℤ × ℤ)) (rep p) (rep q) := by
    intro p hp q hq hadj
    by_cases hsame : tileOf p = tileOf q
    · by_cases hS : tileOf p ∈ S
      · simp only [rep, if_pos hS, ← hsame]
        exact reachable_refl _ _
      · have hSq : tileOf q ∉ S := hsame ▸ hS
        simp only [rep, if_neg hS, if_neg hSq]
        exact reachable_of_step
          ((mem_replace_of_notMem hS).mpr hp)
          ((mem_replace_of_notMem hSq).mpr hq)
          hadj
    · have hp_hol : p ∈ hollow (tileOf p) :=
        adj4_boundary_mem_hollow (mem_tile_iff.mpr rfl)
          (fun h => hsame (mem_tile_iff.mp h).symm) hadj
      have hq_hol : q ∈ hollow (tileOf q) :=
        adj4_boundary_mem_hollow (mem_tile_iff.mpr rfl)
          (fun h => hsame (mem_tile_iff.mp h)) (adj4_symm hadj)
      have hpQ : p ∈ Q := by
        by_cases hSp : tileOf p ∈ S
        · exact hhollow_sub (tileOf p) hSp hp_hol
        · exact (mem_replace_of_notMem hSp).mpr hp
      have hqQ : q ∈ Q := by
        by_cases hSq : tileOf q ∈ S
        · exact hhollow_sub (tileOf q) hSq hq_hol
        · exact (mem_replace_of_notMem hSq).mpr hq
      have h1 : Reachable (Q : Set (ℤ × ℤ)) (rep p) p := by
        by_cases hSp : tileOf p ∈ S
        · simp only [rep, if_pos hSp]
          exact reachable_mono (hhollow_sub (tileOf p) hSp)
            (connectedIn_hollow (tileOf p) (corner (tileOf p))
              (corner_mem_hollow (tileOf p)) p hp_hol)
        · simp only [rep, if_neg hSp]
          exact reachable_refl _ _
      have h2 : Reachable (Q : Set (ℤ × ℤ)) p q :=
        reachable_of_step hpQ hqQ hadj
      have h3 : Reachable (Q : Set (ℤ × ℤ)) q (rep q) := by
        by_cases hSq : tileOf q ∈ S
        · simp only [rep, if_pos hSq]
          exact reachable_mono (hhollow_sub (tileOf q) hSq)
            (connectedIn_hollow (tileOf q) q hq_hol (corner (tileOf q))
              (corner_mem_hollow (tileOf q)))
        · simp only [rep, if_neg hSq]
          exact reachable_refl _ _
      exact reachable_trans h1 (reachable_trans h2 h3)
  have hpath_rep : ∀ x y, Reachable (P : Set (ℤ × ℤ)) x y →
      Reachable (Q : Set (ℤ × ℤ)) (rep x) (rep y) := by
    intro x y hr
    induction hr with
    | refl => exact reachable_refl _ _
    | tail _ hstep ih =>
      exact reachable_trans ih (hstep_rep _ hstep.1 _ hstep.2.1 hstep.2.2)
  have hto_rep : ∀ u ∈ Q, ∃ x ∈ P, Reachable (Q : Set (ℤ × ℤ)) u (rep x) := by
    intro u hu
    by_cases hS : tileOf u ∈ S
    · obtain ⟨x, hx⟩ := hne (tileOf u) hS
      rcases Finset.mem_inter.mp hx with ⟨hxP, hxTile⟩
      have htx : tileOf x = tileOf u := mem_tile_iff.mp hxTile
      have hu_hol : u ∈ hollow (tileOf u) := (mem_replace_of_mem hS).mp hu
      refine ⟨x, hxP, ?_⟩
      simp only [rep, htx, if_pos hS]
      exact reachable_mono (hhollow_sub (tileOf u) hS)
        (connectedIn_hollow (tileOf u) u hu_hol (corner (tileOf u))
          (corner_mem_hollow (tileOf u)))
    · refine ⟨u, (mem_replace_of_notMem hS).mp hu, ?_⟩
      simp only [rep, if_neg hS]
      exact reachable_refl _ _
  intro u hu v hv
  obtain ⟨x, hxP, hux⟩ := hto_rep u hu
  obtain ⟨y, hyP, hvy⟩ := hto_rep v hv
  exact reachable_trans hux (reachable_trans (hpath_rep x y (hc x hxP y hyP)) (reachable_symm hvy))

lemma card_replace_bounds {P S : Finset (ℤ × ℤ)} (hS : S ⊆ usedTiles P) :
    P.card ≤ (replace P S).card + S.card ∧ (replace P S).card ≤ P.card + 23 * S.card := by
  let Pout := P.filter (fun p => tileOf p ∉ S)
  let Pin := P.filter (fun p => tileOf p ∈ S)
  have hdisjQ : Disjoint Pout (S.biUnion hollow) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hnot : tileOf p ∉ S := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_biUnion.mp hp2 with ⟨τ, hτ, hpτ⟩
    exact hnot (tileOf_of_mem_hollow hpτ ▸ hτ)
  have hQcard : (replace P S).card = Pout.card + 24 * S.card := by
    unfold replace
    rw [Finset.card_union_of_disjoint hdisjQ, Finset.card_biUnion (pairwiseDisjoint_hollow _)]
    simp [Pout, card_hollow, mul_comm]
  have hPcard : Pout.card + Pin.card = P.card := by
    have hdisjP : Disjoint Pout Pin := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunionP : Pout ∪ Pin = P := by
      ext p
      simp only [Pout, Pin, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisjP, hunionP]
  have hPin_eq : Pin = S.biUnion (fun τ => P ∩ tile τ) := by
    ext p
    simp only [Pin, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter, mem_tile_iff]
    constructor
    · rintro ⟨hp, ht⟩
      exact ⟨tileOf p, ht, hp, rfl⟩
    · rintro ⟨τ, hτ, hp, rfl⟩
      exact ⟨hp, hτ⟩
  have hPin_disj : (S : Set (ℤ × ℤ)).PairwiseDisjoint (fun τ => P ∩ tile τ) := by
    intro τ₁ _ τ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    have t1 := mem_tile_iff.mp (Finset.mem_inter.mp h1).2
    have t2 := mem_tile_iff.mp (Finset.mem_inter.mp h2).2
    exact hne (t1.symm.trans t2)
  have hPin_card : Pin.card = ∑ τ ∈ S, (P ∩ tile τ).card := by
    rw [hPin_eq, Finset.card_biUnion hPin_disj]
  have hPin_lo : S.card ≤ Pin.card := by
    rw [hPin_card]
    calc S.card = ∑ _τ ∈ S, 1 := by simp
      _ ≤ ∑ τ ∈ S, (P ∩ tile τ).card := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        have hτu : τ ∈ usedTiles P := hS hτ
        have hτim : τ ∈ P.image tileOf := Finset.mem_of_mem_erase hτu
        rcases Finset.mem_image.mp hτim with ⟨p, hpP, rfl⟩
        exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨hpP, mem_tile_iff.mpr rfl⟩⟩
  have hPin_hi : Pin.card ≤ 25 * S.card := by
    rw [hPin_card]
    calc ∑ τ ∈ S, (P ∩ tile τ).card ≤ ∑ _τ ∈ S, 25 := by
          refine Finset.sum_le_sum fun τ _ => ?_
          exact (Finset.card_le_card Finset.inter_subset_right).trans (card_tile τ).le
      _ = 25 * S.card := by simp [mul_comm]
  omega

def hollowTiles (Q : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (Q.image tileOf).filter (fun τ => Q ∩ tile τ = hollow τ)

lemma hollowTiles_replace {P S : Finset (ℤ × ℤ)}
    (hnh : ¬ HasHole P) :
    hollowTiles (replace P S) = S := by
  ext τ
  simp only [hollowTiles, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, heq⟩
    by_contra hnot
    rw [replace_inter_tile_of_notMem hnot] at heq
    exact hnh (hasHole_of_inter_tile_eq_hollow heq)
  · intro hτ
    refine ⟨?_, replace_inter_tile_of_mem hτ⟩
    refine ⟨corner τ, ?_, tileOf_of_mem_hollow (corner_mem_hollow τ)⟩
    have ht : tileOf (corner τ) = τ := tileOf_of_mem_hollow (corner_mem_hollow τ)
    exact (mem_replace_of_mem (ht.symm ▸ hτ)).mpr (ht.symm ▸ corner_mem_hollow τ)

lemma pow_le_choose (c : ℕ) (hc : 1 ≤ c) :
    ∀ k m : ℕ, c * k ≤ m → c ^ k ≤ m.choose k := by
  intro k
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by
      have : 1 ≤ c * (k + 1) := by nlinarith
      omega⟩
    have hm' : c * k ≤ m' := by nlinarith
    have hih := ih m' hm'
    have hstep := Nat.add_one_mul_choose_eq m' k
    have hmul : c ^ (k + 1) * (k + 1) ≤ (m' + 1).choose (k + 1) * (k + 1) := by
      calc c ^ (k + 1) * (k + 1)
          = c ^ k * (c * (k + 1)) := by ring
        _ ≤ m'.choose k * (m' + 1) := Nat.mul_le_mul hih hm
        _ = (m' + 1) * m'.choose k := by ring
        _ = (m' + 1).choose (k + 1) * (k + 1) := hstep
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)

def Mconst : ℕ := 25 * 2 ^ 120

lemma B_upper_bound {L : ℝ} (hL_lo : -Real.log 16 ≤ L) (hL_hi : L ≤ 0)
    (ha_le : ∀ m : ℕ, 1 ≤ m → (a m : ℝ) ≤ (Real.exp (-L)) ^ m)
    {n : ℕ} (hn : 2 * Mconst ≤ n) :
    (B n : ℝ) ≤ (24 * (n : ℝ) + 1) ^ 2 * (Real.exp (-L)) ^ n * (1 / 4 : ℝ) ^ (n / Mconst) := by
  let k := n / Mconst
  have hk_ge : 2 ≤ k := by
    have hMpos : 0 < Mconst := by unfold Mconst; positivity
    exact (Nat.le_div_iff_mul_le hMpos).mpr (by omega)
  have hMk_le : Mconst * k ≤ n := Nat.mul_div_le n Mconst
  have hk_lt_n : k < n := by
    have h2M : 2 ≤ Mconst := by unfold Mconst; norm_num
    nlinarith
  let Pairs := (HoleFree n).sigma (fun P => (usedTiles P).powersetCard k)
  let Targets := (Finset.Icc (n - k) (n + 23 * k)).biUnion OriginConn
  let F : (Σ _ : Finset (ℤ × ℤ), Finset (ℤ × ℤ)) → Finset (ℤ × ℤ) :=
    fun x => replace x.1 x.2
  have hLHS : B n * (2 ^ 119) ^ k ≤ Pairs.card := by
    rw [Finset.card_sigma]
    calc B n * (2 ^ 119) ^ k = ∑ _P ∈ HoleFree n, (2 ^ 119) ^ k := by
          simp [B]
      _ ≤ ∑ P ∈ HoleFree n, ((usedTiles P).powersetCard k).card := by
        refine Finset.sum_le_sum fun P hP => ?_
        rw [Finset.card_powersetCard]
        apply pow_le_choose (2 ^ 119) (by norm_num)
        have hcardP : P.card = n := (mem_HoleFree_iff.mp hP).1.1
        have hu := card_le_usedTiles P
        rw [hcardP] at hu
        have h1 : 25 * 2 ^ 120 * k ≤ 25 * ((usedTiles P).card + 1) := by
          have : 25 * 2 ^ 120 * k = Mconst * k := by unfold Mconst; ring
          omega
        have h2 : 2 ^ 120 * k ≤ (usedTiles P).card + 1 := by omega
        have h3 : 2 ^ 119 * k + 1 ≤ 2 ^ 120 * k := by
          have : 2 ^ 120 = 2 * 2 ^ 119 := by ring
          have hpow : 1 ≤ 2 ^ 119 := by norm_num
          nlinarith
        omega
  have hF_maps : ∀ x ∈ Pairs, F x ∈ Targets := by
    rintro ⟨P, S⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hP, hS⟩
    rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
    rcases mem_HoleFree_iff.mp hP with ⟨⟨hPcard, hPconn⟩, ⟨hP0, _⟩, _⟩
    have h0notS : (0, 0) ∉ S := fun h0S =>
      (Finset.mem_erase.mp (hSsub h0S)).1 rfl
    have hne : ∀ τ ∈ S, (P ∩ tile τ).Nonempty := fun τ hτ => by
      have hτim : τ ∈ P.image tileOf := Finset.mem_of_mem_erase (hSsub hτ)
      rcases Finset.mem_image.mp hτim with ⟨p, hpP, rfl⟩
      exact ⟨p, Finset.mem_inter.mpr ⟨hpP, mem_tile_iff.mpr rfl⟩⟩
    have hQ0 : (0, 0) ∈ replace P S := origin_mem_replace hP0 h0notS
    have hQconn : ConnectedIn (replace P S : Set (ℤ × ℤ)) := connectedIn_replace hPconn hne
    have hbounds := card_replace_bounds hSsub
    dsimp only at hPcard hScard hbounds ⊢
    rw [hPcard, hScard] at hbounds
    have hlo : n - k ≤ (replace P S).card := by omega
    refine Finset.mem_biUnion.mpr ⟨(replace P S).card, ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hlo, hbounds.2⟩
    · exact mem_OriginConn_iff.mpr ⟨⟨rfl, hQconn⟩, hQ0⟩
  have hfiber : ∀ Q ∈ Targets, (Pairs.filter (fun x => F x = Q)).card ≤ (2 ^ 25) ^ k := by
    intro Q _
    by_cases hempty : (Pairs.filter (fun x => F x = Q)).Nonempty
    · obtain ⟨⟨P₀, S₀⟩, hx₀⟩ := hempty
      rcases Finset.mem_filter.mp hx₀ with ⟨hx₀P, hFx₀⟩
      rcases Finset.mem_sigma.mp hx₀P with ⟨hP₀, hS₀⟩
      rcases Finset.mem_powersetCard.mp hS₀ with ⟨hS₀sub, hS₀card⟩
      have hS₀_eq : hollowTiles Q = S₀ := by
        rw [← hFx₀]
        exact hollowTiles_replace (mem_HoleFree_iff.mp hP₀).2.2
      let Tset := (hollowTiles Q).biUnion tile
      let G : (Σ _ : Finset (ℤ × ℤ), Finset (ℤ × ℤ)) → Finset (ℤ × ℤ) :=
        fun x => x.1 ∩ Tset
      have hG_maps : ∀ x ∈ Pairs.filter (fun x => F x = Q), G x ∈ Tset.powerset := by
        intro x _
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      have hG_inj : Set.InjOn G ((Pairs.filter (fun x => F x = Q) : Finset _) : Set _) := by
        rintro ⟨P₁, S₁⟩ h1 ⟨P₂, S₂⟩ h2 hGeq
        simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
        rcases Finset.mem_sigma.mp h1.1 with ⟨hP₁, hS₁⟩
        rcases Finset.mem_sigma.mp h2.1 with ⟨hP₂, hS₂⟩
        rcases Finset.mem_powersetCard.mp hS₁ with ⟨hS₁sub, _⟩
        rcases Finset.mem_powersetCard.mp hS₂ with ⟨hS₂sub, _⟩
        have hS1 : S₁ = hollowTiles Q := by
          rw [← h1.2]
          exact (hollowTiles_replace (mem_HoleFree_iff.mp hP₁).2.2).symm
        have hS2 : S₂ = hollowTiles Q := by
          rw [← h2.2]
          exact (hollowTiles_replace (mem_HoleFree_iff.mp hP₂).2.2).symm
        have hS12 : S₁ = S₂ := hS1.trans hS2.symm
        have hP12 : P₁ = P₂ := by
          ext p
          by_cases ht : tileOf p ∈ hollowTiles Q
          · have hpT : p ∈ Tset :=
              Finset.mem_biUnion.mpr ⟨tileOf p, ht, mem_tile_iff.mpr rfl⟩
            have hmem1 : p ∈ P₁ ↔ p ∈ G ⟨P₁, S₁⟩ := by
              simp [G, hpT]
            have hmem2 : p ∈ P₂ ↔ p ∈ G ⟨P₂, S₂⟩ := by
              simp [G, hpT]
            rw [hmem1, hGeq, ← hmem2]
          · have ht1 : tileOf p ∉ S₁ := hS1.symm ▸ ht
            have ht2 : tileOf p ∉ S₂ := hS2.symm ▸ ht
            have h1' : p ∈ P₁ ↔ p ∈ replace P₁ S₁ := (mem_replace_of_notMem ht1).symm
            have h2' : p ∈ P₂ ↔ p ∈ replace P₂ S₂ := (mem_replace_of_notMem ht2).symm
            rw [h1', show replace P₁ S₁ = Q from h1.2,
              ← show replace P₂ S₂ = Q from h2.2, ← h2']
        cases hP12
        cases hS12
        rfl
      have hcard_le : (Pairs.filter (fun x => F x = Q)).card ≤ Tset.powerset.card :=
        Finset.card_le_card_of_injOn G (fun x hx => hG_maps x hx) hG_inj
      have hTcard : Tset.card = 25 * k := by
        unfold Tset
        rw [Finset.card_biUnion (pairwiseDisjoint_tile _)]
        simp [card_tile, hS₀_eq, hS₀card, mul_comm]
      rw [Finset.card_powerset, hTcard, pow_mul] at hcard_le
      exact hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  have hRHS_nat : Pairs.card ≤ Targets.card * (2 ^ 25) ^ k := by
    rw [Finset.card_eq_sum_card_fiberwise hF_maps]
    calc ∑ Q ∈ Targets, (Pairs.filter (fun x => F x = Q)).card
        ≤ ∑ _Q ∈ Targets, (2 ^ 25) ^ k := Finset.sum_le_sum hfiber
      _ = Targets.card * (2 ^ 25) ^ k := by simp
  let lam := Real.exp (-L)
  have hlam_ge1 : (1 : ℝ) ≤ lam := Real.one_le_exp (by linarith)
  have hlam_le16 : lam ≤ 16 := by
    calc lam = Real.exp (-L) := rfl
      _ ≤ Real.exp (Real.log 16) := Real.exp_le_exp.mpr (by linarith)
      _ = 16 := Real.exp_log (by norm_num)
  have hTargets_real : (Targets.card : ℝ) ≤
      (24 * (n : ℝ) + 1) ^ 2 * lam ^ (n + 23 * k) := by
    have hTle : Targets.card ≤ ∑ N ∈ Finset.Icc (n - k) (n + 23 * k), (OriginConn N).card :=
      Finset.card_biUnion_le
    have hcast : (Targets.card : ℝ) ≤
        ∑ N ∈ Finset.Icc (n - k) (n + 23 * k), ((OriginConn N).card : ℝ) := by
      exact_mod_cast hTle
    have hterm : ∀ N ∈ Finset.Icc (n - k) (n + 23 * k),
        ((OriginConn N).card : ℝ) ≤ (24 * (n : ℝ) + 1) * lam ^ (n + 23 * k) := by
      intro N hN
      rcases Finset.mem_Icc.mp hN with ⟨hNlo, hNhi⟩
      have hN1 : 1 ≤ N := by omega
      have hOc : ((OriginConn N).card : ℝ) ≤ (N : ℝ) * (a N : ℝ) := by
        exact_mod_cast card_OriginConn_le (n := N)
      have hN_le : (N : ℝ) ≤ 24 * (n : ℝ) + 1 := by
        have : N ≤ 24 * n + 1 := by omega
        exact_mod_cast this
      have hpow : lam ^ N ≤ lam ^ (n + 23 * k) :=
        pow_le_pow_right₀ hlam_ge1 hNhi
      calc ((OriginConn N).card : ℝ)
          ≤ (N : ℝ) * (a N : ℝ) := hOc
        _ ≤ (24 * (n : ℝ) + 1) * lam ^ N :=
            mul_le_mul hN_le (ha_le N hN1) (Nat.cast_nonneg _) (by positivity)
        _ ≤ (24 * (n : ℝ) + 1) * lam ^ (n + 23 * k) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hIcc_card : ((Finset.Icc (n - k) (n + 23 * k)).card : ℝ) ≤ 24 * (n : ℝ) + 1 := by
      have hc : (Finset.Icc (n - k) (n + 23 * k)).card ≤ 24 * n + 1 := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast hc
    calc (Targets.card : ℝ)
        ≤ ∑ N ∈ Finset.Icc (n - k) (n + 23 * k), ((OriginConn N).card : ℝ) := hcast
      _ ≤ ∑ _N ∈ Finset.Icc (n - k) (n + 23 * k), ((24 * (n : ℝ) + 1) * lam ^ (n + 23 * k)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (n - k) (n + 23 * k)).card : ℝ) *
            ((24 * (n : ℝ) + 1) * lam ^ (n + 23 * k)) := by simp
      _ ≤ (24 * (n : ℝ) + 1) * ((24 * (n : ℝ) + 1) * lam ^ (n + 23 * k)) :=
          mul_le_mul_of_nonneg_right hIcc_card (by positivity)
      _ = (24 * (n : ℝ) + 1) ^ 2 * lam ^ (n + 23 * k) := by ring
  have hcombine_nat : B n * (2 ^ 119) ^ k ≤ Targets.card * (2 ^ 25) ^ k :=
    hLHS.trans hRHS_nat
  have hcombine : (B n : ℝ) * ((2 : ℝ) ^ 119) ^ k ≤ (Targets.card : ℝ) * ((2 : ℝ) ^ 25) ^ k := by
    exact_mod_cast hcombine_nat
  have hbase : lam ^ 23 * (2 : ℝ) ^ 25 ≤ (2 : ℝ) ^ 117 := by
    calc lam ^ 23 * (2 : ℝ) ^ 25 ≤ (16 : ℝ) ^ 23 * (2 : ℝ) ^ 25 := by
          gcongr
      _ = (2 : ℝ) ^ 117 := by norm_num
  have hRHS_all : (B n : ℝ) * ((2 : ℝ) ^ 119) ^ k ≤
      (24 * (n : ℝ) + 1) ^ 2 * lam ^ n * ((2 : ℝ) ^ 117) ^ k := by
    calc (B n : ℝ) * ((2 : ℝ) ^ 119) ^ k
        ≤ (Targets.card : ℝ) * ((2 : ℝ) ^ 25) ^ k := hcombine
      _ ≤ ((24 * (n : ℝ) + 1) ^ 2 * lam ^ (n + 23 * k)) * ((2 : ℝ) ^ 25) ^ k :=
          mul_le_mul_of_nonneg_right hTargets_real (by positivity)
      _ = (24 * (n : ℝ) + 1) ^ 2 * lam ^ n * (lam ^ 23 * (2 : ℝ) ^ 25) ^ k := by
          rw [pow_add, pow_mul, mul_pow]
          ring
      _ ≤ (24 * (n : ℝ) + 1) ^ 2 * lam ^ n * ((2 : ℝ) ^ 117) ^ k := by
          have hpow : (lam ^ 23 * (2 : ℝ) ^ 25) ^ k ≤ ((2 : ℝ) ^ 117) ^ k :=
            pow_le_pow_left₀ (by positivity) hbase k
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ 119) ^ k := by positivity
  have hdiv : ((2 : ℝ) ^ 117) ^ k / ((2 : ℝ) ^ 119) ^ k = (1 / 4 : ℝ) ^ k := by
    rw [← div_pow]
    congr 1
    norm_num
  rw [← le_div_iff₀ hpos] at hRHS_all
  calc (B n : ℝ) ≤ (24 * (n : ℝ) + 1) ^ 2 * lam ^ n * ((2 : ℝ) ^ 117) ^ k / ((2 : ℝ) ^ 119) ^ k :=
        hRHS_all
    _ = (24 * (n : ℝ) + 1) ^ 2 * lam ^ n * (((2 : ℝ) ^ 117) ^ k / ((2 : ℝ) ^ 119) ^ k) := by ring
    _ = (24 * (n : ℝ) + 1) ^ 2 * lam ^ n * (1 / 4 : ℝ) ^ k := by rw [hdiv]

lemma tendsto_B_div_a :
    Filter.Tendsto (fun n : ℕ => (B n : ℝ) / (a n : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨L, hL_lo, hL_hi, hFekete, ha_le⟩ := fekete_limit
  have hMpos : (0 : ℝ) < (Mconst : ℝ) := by
    unfold Mconst; positivity
  let δ : ℝ := Real.log 4 / (2 * (Mconst : ℝ))
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hδpos : 0 < δ := div_pos hlog4 (by positivity)
  have hev_a : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ Real.exp ((n : ℝ) * (-L - δ)) < (a n : ℝ) := by
    have hlt : ∀ᶠ n : ℕ in Filter.atTop, uSeq n / (n : ℝ) < L + δ :=
      hFekete.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hlt, Filter.eventually_ge_atTop 1] with n hn h1
    refine ⟨h1, ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_pos : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (by have := one_le_a h1; omega)
    simp only [uSeq, show n ≠ 0 by omega, ↓reduceIte] at hn
    rw [div_lt_iff₀ hnpos] at hn
    have hlog : (n : ℝ) * (-L - δ) < Real.log (a n : ℝ) := by linarith
    calc Real.exp ((n : ℝ) * (-L - δ)) < Real.exp (Real.log (a n : ℝ)) :=
          Real.exp_lt_exp.mpr hlog
      _ = (a n : ℝ) := Real.exp_log ha_pos
  let r : ℝ := Real.exp (-δ)
  have hr_nonneg : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hupper : Filter.Tendsto
      (fun n : ℕ => 4 * (24 * (n : ℝ) + 1) ^ 2 * r ^ n) Filter.atTop (nhds 0) := by
    have h2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 2 hr_nonneg hr_lt1
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_nonneg hr_lt1
    have h0 : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
    have hcomb : Filter.Tendsto
        (fun n : ℕ =>
          2304 * ((n : ℝ) ^ 2 * r ^ n) + 192 * ((n : ℝ) ^ 1 * r ^ n) + 4 * r ^ n)
        Filter.atTop (nhds (2304 * 0 + 192 * 0 + 4 * 0)) :=
      ((h2.const_mul 2304).add (h1.const_mul 192)).add (h0.const_mul 4)
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero] at hcomb
    refine hcomb.congr fun n => ?_
    ring
  refine squeeze_zero' ?_ ?_ hupper
  · exact Filter.Eventually.of_forall fun n =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [hev_a, Filter.eventually_ge_atTop (2 * Mconst)] with n ⟨_, ha_gt⟩ hn
    have hB := B_upper_bound hL_lo hL_hi ha_le hn
    have hdiv_bound : (n : ℝ) / (Mconst : ℝ) - 1 ≤ ((n / Mconst : ℕ) : ℝ) := by
      have hnat : n < Mconst * (n / Mconst + 1) := by
        have hM : 0 < Mconst := by unfold Mconst; positivity
        have hmod := Nat.mod_lt n hM
        have hdm := Nat.div_add_mod n Mconst
        rw [Nat.mul_add, mul_one]
        omega
      have hreal : (n : ℝ) ≤ (Mconst : ℝ) * (((n / Mconst : ℕ) : ℝ) + 1) := by
        exact_mod_cast hnat.le
      rw [sub_le_iff_le_add, div_le_iff₀ hMpos]
      linarith
    have hquarter : (1 / 4 : ℝ) ^ (n / Mconst) ≤ 4 * Real.exp (-((n : ℝ) * (2 * δ))) := by
      have hq : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        ring
      rw [hq, ← Real.exp_nat_mul]
      have hexp_le : ((n / Mconst : ℕ) : ℝ) * (-Real.log 4) ≤
          Real.log 4 + -((n : ℝ) * (2 * δ)) := by
        have hmul : ((n : ℝ) / (Mconst : ℝ) - 1) * Real.log 4 ≤
            ((n / Mconst : ℕ) : ℝ) * Real.log 4 :=
          mul_le_mul_of_nonneg_right hdiv_bound (le_of_lt hlog4)
        have h2δ : (n : ℝ) * (2 * δ) = (n : ℝ) / (Mconst : ℝ) * Real.log 4 := by
          dsimp only [δ]
          field_simp
        linarith
      calc Real.exp (((n / Mconst : ℕ) : ℝ) * (-Real.log 4))
          ≤ Real.exp (Real.log 4 + -((n : ℝ) * (2 * δ))) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (Real.log 4) * Real.exp (-((n : ℝ) * (2 * δ))) := Real.exp_add _ _
        _ = 4 * Real.exp (-((n : ℝ) * (2 * δ))) := by rw [Real.exp_log (by norm_num)]
    have hB' : (B n : ℝ) ≤
        4 * (24 * (n : ℝ) + 1) ^ 2 * Real.exp ((n : ℝ) * (-L - 2 * δ)) := by
      calc (B n : ℝ)
          ≤ (24 * (n : ℝ) + 1) ^ 2 * (Real.exp (-L)) ^ n * (1 / 4 : ℝ) ^ (n / Mconst) := hB
        _ ≤ (24 * (n : ℝ) + 1) ^ 2 * (Real.exp (-L)) ^ n *
              (4 * Real.exp (-((n : ℝ) * (2 * δ)))) :=
            mul_le_mul_of_nonneg_left hquarter (by positivity)
        _ = 4 * (24 * (n : ℝ) + 1) ^ 2 *
              (Real.exp ((n : ℝ) * (-L)) * Real.exp (-((n : ℝ) * (2 * δ)))) := by
            rw [← Real.exp_nat_mul]
            ring
        _ = 4 * (24 * (n : ℝ) + 1) ^ 2 * Real.exp ((n : ℝ) * (-L - 2 * δ)) := by
            rw [← Real.exp_add]
            congr 2
            ring
    have hexp_pos : (0 : ℝ) < Real.exp ((n : ℝ) * (-L - δ)) := Real.exp_pos _
    calc (B n : ℝ) / (a n : ℝ)
        ≤ (4 * (24 * (n : ℝ) + 1) ^ 2 * Real.exp ((n : ℝ) * (-L - 2 * δ))) /
            Real.exp ((n : ℝ) * (-L - δ)) :=
          div_le_div₀ (by positivity) hB' hexp_pos ha_gt.le
      _ = 4 * (24 * (n : ℝ) + 1) ^ 2 *
            (Real.exp ((n : ℝ) * (-L - 2 * δ)) / Real.exp ((n : ℝ) * (-L - δ))) := by ring
      _ = 4 * (24 * (n : ℝ) + 1) ^ 2 * Real.exp ((n : ℝ) * (-δ)) := by
          rw [← Real.exp_sub]
          congr 2
          ring
      _ = 4 * (24 * (n : ℝ) + 1) ^ 2 * r ^ n := by
          rw [Real.exp_nat_mul]

lemma main_proof :
    Filter.Tendsto (fun n : ℕ => (numHoleyPolyominoes n : ℝ) / (numPolyominoes n : ℝ))
      Filter.atTop (nhds 1) := by
  have hdiff : Filter.Tendsto
      (fun n : ℕ => 1 - (numHoleyPolyominoes n : ℝ) / (numPolyominoes n : ℝ))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun n : ℕ => 8 * ((B n : ℝ) / (a n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_B_div_a.const_mul 8
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      linarith [ratio_le_one hn]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact one_sub_ratio_le hn
  have h1 : Filter.Tendsto
      (fun n : ℕ => 1 - (1 - (numHoleyPolyominoes n : ℝ) / (numPolyominoes n : ℝ)))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hdiff
  rw [sub_zero] at h1
  refine h1.congr fun n => by ring

end
end OMA.A001419Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a001419.main :=
  OMA.A001419Proof.main_proof
