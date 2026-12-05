import OMAStatements.S_mo_313465
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Ring

namespace OMA.S_mo_313465

noncomputable section

private abbrev Uses {G : Type} (S : Finset G) (w : List G) :=
  ∀ t ∈ w, t ∈ S

private theorem uses_append {G : Type} {S : Finset G} {u v : List G}
    (hu : Uses S u) (hv : Uses S v) : Uses S (u ++ v) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hu t) (hv t)

private def wordSubgroup {G : Type} [Group G] (S : Finset G)
    (hS : ∀ {g}, g ∈ S → g⁻¹ ∈ S) : Subgroup G where
  carrier := { g | ∃ w, Uses S w ∧ w.prod = g }
  one_mem' := ⟨[], by simp [Uses], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, uses_append hu hv, List.prod_append⟩
  inv_mem' := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(u.map Inv.inv).reverse, ?_, ?_⟩
    · intro t ht
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
      exact hS (hu v hv)
    · exact (List.prod_inv_reverse u).symm

private theorem generator_mem_wordSubgroup {G : Type} [Group G] (S : Finset G)
    (hS : ∀ {g}, g ∈ S → g⁻¹ ∈ S) {g : G} (hg : g ∈ S) :
    g ∈ wordSubgroup S hS :=
  ⟨[g], by simpa [Uses], by simp⟩

private theorem near_mono {G : MarkedGroup} {r s : ℕ} {x y : G.carrier}
    (hrs : r ≤ s) (h : G.near r x y) : G.near s x y := by
  obtain ⟨w, hw, hr, he⟩ := h
  exact ⟨w, hw, hr.trans hrs, he⟩

private theorem near_refl (G : MarkedGroup) (x : G.carrier) : G.near 0 x x :=
  ⟨[], by simp, by simp, by simp⟩

private theorem near_trans {G : MarkedGroup} {r s : ℕ} {x y z : G.carrier}
    (h : G.near r x y) (k : G.near s y z) : G.near (r + s) x z := by
  obtain ⟨u, hu, hr, rfl⟩ := h
  obtain ⟨v, hv, hs, he⟩ := k
  exact ⟨u ++ v, uses_append hu hv, by simpa using Nat.add_le_add hr hs,
    by simpa [List.prod_append, mul_assoc] using he⟩

private theorem near_symm {G : MarkedGroup} {r : ℕ} {x y : G.carrier}
    (h : G.near r x y) : G.near r y x := by
  obtain ⟨w, hw, hr, rfl⟩ := h
  refine ⟨(w.map Inv.inv).reverse, ?_, by simpa using hr, ?_⟩
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ht)
    exact G.symmetric (hw v hv)
  · rw [← List.prod_inv_reverse]
    simp

private theorem near_generator {G : MarkedGroup} (x : G.carrier) {s : G.carrier}
    (hs : s ∈ G.generators) : G.near 1 x (x * s) :=
  ⟨[s], by simpa [Uses], by simp, by simp⟩

private theorem map_near {G H : MarkedGroup} (f : G.carrier → H.carrier) (k : ℕ)
    (step : ∀ x s, s ∈ G.generators → H.near k (f x) (f (x * s)))
    {r x y} (h : G.near r x y) : H.near (k * r) (f x) (f y) := by
  obtain ⟨w, hw, hr, rfl⟩ := h
  apply near_mono (Nat.mul_le_mul_left k hr)
  clear hr r
  induction w generalizing x with
  | nil => simpa using near_refl H (f x)
  | cons s w ih =>
    have hs := step x s (hw s (by simp))
    have ht := ih (x := x * s) (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    simpa [List.prod_cons, mul_assoc, Nat.mul_succ, Nat.add_comm] using near_trans hs ht

private def shift (A : Type) [AddCommGroup A] :
    Multiplicative ℤ →* MulAut (Multiplicative (ℤ →₀ A)) where
  toFun z :=
    { toFun := fun a => Multiplicative.ofAdd (Finsupp.domCongr (Equiv.addLeft z.toAdd) a.toAdd)
      invFun := fun a =>
        Multiplicative.ofAdd ((Finsupp.domCongr (Equiv.addLeft z.toAdd)).symm a.toAdd)
      left_inv := fun a => (Finsupp.domCongr (Equiv.addLeft z.toAdd)).left_inv a.toAdd
      right_inv := fun a => (Finsupp.domCongr (Equiv.addLeft z.toAdd)).right_inv a.toAdd
      map_mul' := fun a b =>
        (Finsupp.domCongr (Equiv.addLeft z.toAdd)).map_add a.toAdd b.toAdd }
  map_one' := by
    ext a i
    simp [Finsupp.domCongr, Finsupp.equivMapDomain_apply, Equiv.addLeft]
  map_mul' z t := by
    ext a i
    simp [Finsupp.domCongr, Finsupp.equivMapDomain_apply, Equiv.addLeft,
      add_assoc, add_comm]

private abbrev Lamp (A : Type) [AddCommGroup A] :=
  SemidirectProduct (Multiplicative (ℤ →₀ A)) (Multiplicative ℤ) (shift A)

private def cursor {A : Type} [AddCommGroup A] (x : Lamp A) : ℤ := x.right.toAdd

private def lamps {A : Type} [AddCommGroup A] (x : Lamp A) : ℤ →₀ A := x.left.toAdd

private def travel {A : Type} [AddCommGroup A] (i : ℤ) : Lamp A :=
  SemidirectProduct.inr (Multiplicative.ofAdd i)

private def light {A : Type} [AddCommGroup A] (i : ℤ) (a : A) : Lamp A :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single i a))

private theorem shift_single {A : Type} [AddCommGroup A] (z i : ℤ) (a : A) :
    shift A (Multiplicative.ofAdd z) (Multiplicative.ofAdd (Finsupp.single i a)) =
      Multiplicative.ofAdd (Finsupp.single (z + i) a) := by
  exact Finsupp.equivMapDomain_single _ _ _

private theorem travel_inv {A : Type} [AddCommGroup A] (i : ℤ) :
    (travel i : Lamp A)⁻¹ = travel (-i) :=
  ((SemidirectProduct.inr : Multiplicative ℤ →* Lamp A).map_inv
    (Multiplicative.ofAdd i)).symm

private theorem cursor_travel {A : Type} [AddCommGroup A] (x : Lamp A) (i : ℤ) :
    cursor (x * travel i) = cursor x + i := rfl

private theorem lamps_travel {A : Type} [AddCommGroup A] (x : Lamp A) (i : ℤ) :
    lamps (x * travel i) = lamps x := by
  change lamps x + Multiplicative.toAdd (shift A x.right 1) = lamps x
  rw [map_one]
  exact add_zero _

private theorem cursor_light {A : Type} [AddCommGroup A] (x : Lamp A) (a : A) :
    cursor (x * light 0 a) = cursor x := add_zero _

private theorem lamps_light {A : Type} [AddCommGroup A] (x : Lamp A) (a : A) :
    lamps (x * light 0 a) = lamps x + Finsupp.single (cursor x) a := by
  change lamps x + Multiplicative.toAdd (shift A x.right
    (Multiplicative.ofAdd (Finsupp.single 0 a))) = _
  rw [show x.right = Multiplicative.ofAdd (cursor x) from rfl, shift_single, add_zero]
  rfl

private theorem light_inv {A : Type} [AddCommGroup A] (i : ℤ) (a : A) :
    (light i a)⁻¹ = light i (-a) := by
  unfold light
  rw [← map_inv]
  congr 1
  change -Finsupp.single i a = Finsupp.single i (-a)
  simp

private theorem light_conj {A : Type} [AddCommGroup A] (i : ℤ) (a : A) :
    light i a = travel i * light 0 a * (travel i)⁻¹ := by
  unfold travel light
  rw [← map_inv, ← SemidirectProduct.inl_aut, shift_single, add_zero]

private theorem lamp_ext {A : Type} [AddCommGroup A] {x y : Lamp A}
    (hl : lamps x = lamps y) (hc : cursor x = cursor y) : x = y :=
  SemidirectProduct.ext (congrArg Multiplicative.ofAdd hl) (congrArg Multiplicative.ofAdd hc)

private def lampMoves {A : Type} [AddCommGroup A] (B : Finset A) : Finset (Lamp A) := by
  classical
  exact {travel 1, travel (-1)} ∪ B.image (light 0)

private theorem lampMoves_cases {A : Type} [AddCommGroup A] {B : Finset A}
    {s : Lamp A} (h : s ∈ lampMoves B) :
    s = travel 1 ∨ s = travel (-1) ∨ ∃ a ∈ B, s = light 0 a := by
  simpa [lampMoves, eq_comm, or_assoc] using h

private theorem travel_one_mem {A : Type} [AddCommGroup A] (B : Finset A) :
    travel 1 ∈ lampMoves B := by simp [lampMoves]

private theorem travel_neg_one_mem {A : Type} [AddCommGroup A] (B : Finset A) :
    travel (-1) ∈ lampMoves B := by simp [lampMoves]

private theorem light_mem {A : Type} [AddCommGroup A] {B : Finset A} {a : A}
    (h : a ∈ B) : light 0 a ∈ lampMoves B := by
  classical
  unfold lampMoves
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)

private theorem lampMoves_symm {A : Type} [AddCommGroup A] {B : Finset A}
    (hB : ∀ a ∈ B, -a ∈ B) {s : Lamp A} (hs : s ∈ lampMoves B) :
    s⁻¹ ∈ lampMoves B := by
  rcases lampMoves_cases hs with rfl | rfl | ⟨a, ha, rfl⟩
  · rw [travel_inv]
    exact travel_neg_one_mem B
  · rw [travel_inv, neg_neg]
    exact travel_one_mem B
  · rw [light_inv]
    exact light_mem (hB a ha)

private theorem all_travel_mem {A : Type} [AddCommGroup A]
    (K : Subgroup (Lamp A)) (h : travel 1 ∈ K) (i : ℤ) : travel i ∈ K := by
  have e : (travel i : Lamp A) = travel 1 ^ i := by
    simpa [travel, ← map_zpow] using
      congrArg (SemidirectProduct.inr : Multiplicative ℤ →* Lamp A)
        (show Multiplicative.ofAdd i = (Multiplicative.ofAdd (1 : ℤ)) ^ i by
          change i = i * 1
          simp)
  rw [e]
  exact K.zpow_mem h i

private theorem all_lamps_mem {A : Type} [AddCommGroup A]
    (K : Subgroup (Lamp A)) (ht : travel 1 ∈ K)
    (hl : ∀ a, light 0 a ∈ K) (x : Lamp A) : x ∈ K := by
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  apply K.mul_mem _ (all_travel_mem K ht (cursor x))
  change SemidirectProduct.inl (Multiplicative.ofAdd (lamps x)) ∈ K
  induction lamps x using Finsupp.induction with
  | zero => simp
  | single_add i a f _ _ ih =>
    change SemidirectProduct.inl
      (Multiplicative.ofAdd (Finsupp.single i a) * Multiplicative.ofAdd f) ∈ K
    rw [map_mul]
    apply K.mul_mem _ ih
    change light i a ∈ K
    rw [light_conj]
    exact K.mul_mem (K.mul_mem (all_travel_mem K ht i) (hl a))
      (K.inv_mem (all_travel_mem K ht i))

private abbrev lampMarked {A : Type} [AddCommGroup A] (B : Finset A)
    (hB : ∀ a ∈ B, -a ∈ B)
    (hgen : ∀ K : Subgroup (Lamp A), (∀ a ∈ B, light 0 a ∈ K) → ∀ a, light 0 a ∈ K) :
    MarkedGroup where
  carrier := Lamp A
  group := inferInstance
  generators := lampMoves B
  symmetric := lampMoves_symm hB
  generates x :=
    all_lamps_mem (wordSubgroup _ (lampMoves_symm hB))
      (generator_mem_wordSubgroup _ _ (travel_one_mem B))
      (hgen _ (fun _ ha => generator_mem_wordSubgroup _ _ (light_mem ha))) x

private abbrev finiteLampMarked (p : ℕ) [NeZero p] : MarkedGroup :=
  lampMarked (A := ZMod p) Finset.univ (by simp) (fun _ h a => h a (Finset.mem_univ _))

private abbrev integerLampMarked : MarkedGroup :=
  lampMarked (A := ℤ) {1, -1} (by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp)
    (by
      intro K h a
      have e : (light 0 a : Lamp ℤ) = light 0 1 ^ a := by
        rw [light, light, ← map_zpow]
        congr 1
        change Finsupp.single 0 a = a • Finsupp.single (M := ℤ) 0 1
        simp [Finsupp.smul_single]
      rw [e]
      exact K.zpow_mem (h 1 (by simp)) a)

private def productMoves (G H : MarkedGroup) : Finset (G.carrier × H.carrier) := by
  classical
  exact G.generators.image (fun g => (g, 1)) ∪ H.generators.image (fun h => (1, h))

private theorem productMoves_left (G H : MarkedGroup) {g : G.carrier}
    (hg : g ∈ G.generators) : (g, 1) ∈ productMoves G H := by
  simp [productMoves, hg]

private theorem productMoves_right (G H : MarkedGroup) {h : H.carrier}
    (hh : h ∈ H.generators) : (1, h) ∈ productMoves G H := by
  simp [productMoves, hh]

private theorem productMoves_cases {G H : MarkedGroup} {s : G.carrier × H.carrier}
    (hs : s ∈ productMoves G H) :
    (∃ g ∈ G.generators, (g, 1) = s) ∨ (∃ h ∈ H.generators, (1, h) = s) := by
  classical
  simpa [productMoves] using hs

private abbrev productMarked (G H : MarkedGroup) : MarkedGroup where
  carrier := G.carrier × H.carrier
  group := inferInstance
  generators := productMoves G H
  symmetric := by
    intro s hs
    rcases productMoves_cases hs with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
    · simpa using productMoves_left G H (G.symmetric hg)
    · simpa using productMoves_right G H (H.symmetric hh)
  generates := by
    rintro ⟨g, h⟩
    obtain ⟨u, hu, rfl⟩ := G.generates g
    obtain ⟨v, hv, rfl⟩ := H.generates h
    let L := (MonoidHom.inl G.carrier H.carrier)
    let R := (MonoidHom.inr G.carrier H.carrier)
    refine ⟨u.map L ++ v.map R, uses_append ?_ ?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact productMoves_left G H (hu t ht)
    · intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact productMoves_right G H (hv t ht)
    · rw [List.prod_append, ← L.map_list_prod, ← R.map_list_prod]
      simp [L, R]

private theorem near_product_left (G H : MarkedGroup) {r x y} (h : G.near r x y)
    (z : H.carrier) : (productMarked G H).near r (x, z) (y, z) := by
  obtain ⟨w, hw, hl, he⟩ := h
  let L := MonoidHom.inl G.carrier H.carrier
  refine ⟨w.map L, ?_, by simpa only [List.length_map] using hl, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact productMoves_left G H (hw t ht)
  · change (x, z) * (List.map L w).prod = (y, z)
    rw [← L.map_list_prod]
    simp [L, he]

private def freeLetter (a : Bool × Bool) : FreeGroup Bool := FreeGroup.mk [a]

private def freeMoves : Finset (FreeGroup Bool) :=
  Finset.univ.image freeLetter

private theorem freeLetter_mem (a : Bool × Bool) : freeLetter a ∈ freeMoves := by
  classical
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩

private theorem freeLetter_inv (a : Bool × Bool) :
    (freeLetter a)⁻¹ = freeLetter (a.1, !a.2) := by
  rcases a with ⟨i, s⟩
  simp [freeLetter, FreeGroup.inv_mk, FreeGroup.invRev]

private abbrev freeMarked : MarkedGroup where
  carrier := FreeGroup Bool
  group := inferInstance
  generators := freeMoves
  symmetric := by
    intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    rw [freeLetter_inv]
    exact freeLetter_mem _
  generates := by
    rintro ⟨w⟩
    refine ⟨w.map freeLetter, ?_, ?_⟩
    · intro s hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hs
      exact freeLetter_mem a
    · change (List.map freeLetter w).prod = FreeGroup.mk w
      induction w with
      | nil => rfl
      | cons a w ih => simp [freeLetter, ih, FreeGroup.mul_mk]

private abbrev host : MarkedGroup := productMarked integerLampMarked freeMarked

private def padding (w : List (Bool × Bool)) : Bool :=
  match w with
  | [] => false
  | a :: _ => !a.1

private theorem padding_reduced {w : List (Bool × Bool)} (hw : FreeGroup.IsReduced w) :
    FreeGroup.IsReduced ((padding w, true) :: w) := by
  cases w with
  | nil => exact FreeGroup.IsReduced.singleton
  | cons a w =>
    rw [FreeGroup.isReduced_cons_cons]
    exact ⟨by simp [padding], hw⟩

private def freeBranch (b : Bool) (x : FreeGroup Bool) : FreeGroup Bool :=
  (FreeGroup.mk ((b, true) :: (padding x⁻¹.toWord, true) :: x⁻¹.toWord))⁻¹

private theorem freeBranch_injective :
    Function.Injective (fun a : Bool × FreeGroup Bool => freeBranch a.1 a.2) := by
  rintro ⟨b, x⟩ ⟨c, y⟩ h
  have decode (d : Bool) (z : FreeGroup Bool) :
      (freeBranch d z)⁻¹.toWord = (d, true) :: (padding z⁻¹.toWord, true) :: z⁻¹.toWord := by
    rw [freeBranch, inv_inv, FreeGroup.toWord_mk]
    apply FreeGroup.IsReduced.reduce_eq
    exact FreeGroup.isReduced_cons_cons.2
      ⟨fun _ => rfl, padding_reduced FreeGroup.isReduced_toWord⟩
  have h' := congrArg (fun z : FreeGroup Bool => z⁻¹.toWord) h
  simp only [decode, List.cons.injEq, Prod.mk.injEq] at h'
  exact Prod.ext h'.1.1 (inv_injective (FreeGroup.toWord_injective h'.2.2))

private theorem freeBranch_word (b : Bool) (x : FreeGroup Bool) :
    freeBranch b x =
      x * (freeLetter (padding x⁻¹.toWord, true))⁻¹ * (freeLetter (b, true))⁻¹ := by
  unfold freeBranch freeLetter
  rw [show (b, true) :: (padding x⁻¹.toWord, true) :: x⁻¹.toWord =
    [(b, true)] ++ ([(padding x⁻¹.toWord, true)] ++ x⁻¹.toWord) from rfl]
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord, mul_inv_rev, mul_inv_rev, inv_inv]

private def branch (b : Bool) (x : host.carrier) : host.carrier :=
  (x.1, freeBranch b x.2)

private theorem branch_injective :
    Function.Injective (fun a : Bool × host.carrier => branch a.1 a.2) := by
  rintro ⟨b, x, u⟩ ⟨c, y, v⟩ h
  have h' : (b, u) = (c, v) := freeBranch_injective (congrArg Prod.snd h)
  have hb : b = c := congrArg Prod.fst h'
  have hv : u = v := congrArg Prod.snd h'
  have hx : x = y := congrArg Prod.fst h
  exact Prod.ext hb (Prod.ext hx hv)

private theorem branch_near (b : Bool) (x : host.carrier) : host.near 2 x (branch b x) := by
  let s₁ : host.carrier := (1, (freeLetter (padding x.2⁻¹.toWord, true))⁻¹)
  let s₂ : host.carrier := (1, (freeLetter (b, true))⁻¹)
  have hs₁ : s₁ ∈ host.generators :=
    productMoves_right _ _ (freeMarked.symmetric (freeLetter_mem _))
  have hs₂ : s₂ ∈ host.generators :=
    productMoves_right _ _ (freeMarked.symmetric (freeLetter_mem _))
  have h := near_trans (near_generator x hs₁) (near_generator (x * s₁) hs₂)
  have he : x * s₁ * s₂ = branch b x := by
    apply Prod.ext
    · change x.1 * 1 * 1 = x.1
      simp
    · exact (freeBranch_word b x.2).symm
  exact he ▸ h

private def expand : (n : ℕ) → (Fin n → Bool) → host.carrier → host.carrier
  | 0, _, x => x
  | n + 1, word, x => branch (word 0) (expand n (Fin.tail word) x)

private theorem expand_injective (n : ℕ) :
    Function.Injective (fun a : (Fin n → Bool) × host.carrier => expand n a.1 a.2) := by
  induction n with
  | zero =>
    intro a b h
    exact Prod.ext (Subsingleton.elim _ _) h
  | succ n ih =>
    intro a b h
    have e : (a.1 0, expand n (Fin.tail a.1) a.2) =
        (b.1 0, expand n (Fin.tail b.1) b.2) := branch_injective h
    have e' : (Fin.tail a.1, a.2) = (Fin.tail b.1, b.2) := ih (congrArg Prod.snd e)
    have he : a.2 = b.2 := congrArg (fun q : (Fin n → Bool) × host.carrier => q.2) e'
    refine Prod.ext (funext fun i => ?_) he
    exact Fin.cases (congrArg Prod.fst e)
      (fun j => congrFun (congrArg Prod.fst e') j) i

private theorem expand_near (n : ℕ) (w : Fin n → Bool) (x : host.carrier) :
    host.near (2 * n) x (expand n w x) := by
  induction n with
  | zero => exact near_refl host x
  | succ n ih =>
    simpa [expand, Nat.mul_succ] using
      near_trans (ih (Fin.tail w)) (branch_near (w 0) (expand n (Fin.tail w) x))

private def lampPoint {A : Type} [AddCommGroup A] (a : ℤ →₀ A) (i : ℤ) : Lamp A :=
  ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd i⟩

private theorem near_pow {G : MarkedGroup} {s : G.carrier} (hs : s ∈ G.generators)
    (n : ℕ) (x : G.carrier) : G.near n x (x * s ^ n) := by
  refine ⟨List.replicate n s, ?_, by simp, by simp⟩
  intro t ht
  obtain rfl := (List.mem_replicate.mp ht).2
  exact hs

private theorem near_zpow {G : MarkedGroup} {s : G.carrier} (hs : s ∈ G.generators)
    (n : ℤ) (x : G.carrier) : G.near n.natAbs x (x * s ^ n) := by
  cases n with
  | ofNat n => simpa using near_pow hs n x
  | negSucc n => simpa [zpow_negSucc, inv_pow] using near_pow (G.symmetric hs) (n + 1) x

private theorem light_zero_zpow (a : ℤ) :
    light 0 (1 : ℤ) ^ a = light 0 a := by
  rw [light, light, ← map_zpow]
  congr 1
  change a • Finsupp.single (M := ℤ) 0 1 = Finsupp.single 0 a
  simp [Finsupp.smul_single]

private def sectionConfig (p : ℕ) (a : ℤ →₀ ZMod p) : ℤ →₀ ℤ :=
  a.mapRange (fun t => (t.val : ℤ)) (by simp)

private def reduceConfig (p : ℕ) (a : ℤ →₀ ℤ) : ℤ →₀ ZMod p :=
  a.mapRange (fun t : ℤ => (t : ZMod p)) (by simp)

private def sectionLamp (p : ℕ) (x : Lamp (ZMod p)) : Lamp ℤ :=
  lampPoint (sectionConfig p (lamps x)) (cursor x)

private def reduceLamp (p : ℕ) (x : Lamp ℤ) : Lamp (ZMod p) :=
  lampPoint (reduceConfig p (lamps x)) (cursor x)

private theorem reduce_section (p : ℕ) [NeZero p] (x : Lamp (ZMod p)) :
    reduceLamp p (sectionLamp p x) = x := by
  refine lamp_ext ?_ (show cursor (reduceLamp p (sectionLamp p x)) = cursor x from rfl)
  ext i
  change (reduceConfig p (sectionConfig p (lamps x))) i = lamps x i
  simp [reduceConfig, sectionConfig]

private theorem section_travel (p : ℕ) (x : Lamp (ZMod p)) (d : ℤ) :
    sectionLamp p (x * travel d) = sectionLamp p x * travel d := by
  apply lamp_ext
  · rw [lamps_travel]
    change sectionConfig p (lamps (x * travel d)) = sectionConfig p (lamps x)
    rw [lamps_travel]
  · exact cursor_travel x d

private theorem section_light (p : ℕ) [NeZero p] (x : Lamp (ZMod p)) (a : ZMod p) :
    ∃ d : ℤ, d.natAbs ≤ p ∧ sectionLamp p (x * light 0 a) = sectionLamp p x * light 0 d := by
  let d : ℤ := ↑((lamps x (cursor x) + a).val) - ↑((lamps x (cursor x)).val)
  refine ⟨d, ?_, lamp_ext ?_ ?_⟩
  · have h₁ := ZMod.val_lt (lamps x (cursor x) + a)
    have h₂ := ZMod.val_lt (lamps x (cursor x))
    dsimp [d]
    omega
  · rw [lamps_light]
    change sectionConfig p (lamps (x * light 0 a)) =
      sectionConfig p (lamps x) + Finsupp.single (cursor x) d
    rw [lamps_light]
    ext i
    by_cases h : i = cursor x
    · subst i
      simp [sectionConfig, d]
    · simp [sectionConfig, Finsupp.single_eq_of_ne h]
  · rw [cursor_light]
    exact cursor_light x a

private theorem reduce_travel (p : ℕ) (x : Lamp ℤ) (d : ℤ) :
    reduceLamp p (x * travel d) = reduceLamp p x * travel d := by
  apply lamp_ext
  · rw [lamps_travel]
    change reduceConfig p (lamps (x * travel d)) = reduceConfig p (lamps x)
    rw [lamps_travel]
  · exact cursor_travel x d

private theorem reduce_light (p : ℕ) (x : Lamp ℤ) (a : ℤ) :
    reduceLamp p (x * light 0 a) = reduceLamp p x * light 0 (a : ZMod p) := by
  apply lamp_ext
  · rw [lamps_light]
    change reduceConfig p (lamps (x * light 0 a)) =
      reduceConfig p (lamps x) + Finsupp.single (cursor x) (a : ZMod p)
    rw [lamps_light]
    ext i
    by_cases h : i = cursor x
    · subst i
      simp [reduceConfig, Int.cast_add]
    · simp [reduceConfig, Finsupp.single_eq_of_ne h]
  · rw [cursor_light]
    exact cursor_light x a

private theorem section_step (p : ℕ) [NeZero p] (x s : Lamp (ZMod p))
    (hs : s ∈ (finiteLampMarked p).generators) :
    integerLampMarked.near p (sectionLamp p x) (sectionLamp p (x * s)) := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  rcases lampMoves_cases hs with rfl | rfl | ⟨a, _, rfl⟩
  · rw [section_travel]
    exact near_mono hp (near_generator _ (travel_one_mem _))
  · rw [section_travel]
    exact near_mono hp (near_generator _ (travel_neg_one_mem _))
  · obtain ⟨d, hd, he⟩ := section_light p x a
    rw [he, ← light_zero_zpow]
    exact near_mono hd (near_zpow (G := integerLampMarked) (light_mem (by simp)) d _)

private theorem reduce_step (p : ℕ) [NeZero p] (x s : Lamp ℤ)
    (hs : s ∈ integerLampMarked.generators) :
    (finiteLampMarked p).near 1 (reduceLamp p x) (reduceLamp p (x * s)) := by
  rcases lampMoves_cases hs with rfl | rfl | ⟨a, _, rfl⟩
  · rw [reduce_travel]
    exact near_generator _ (travel_one_mem _)
  · rw [reduce_travel]
    exact near_generator _ (travel_neg_one_mem _)
  · rw [reduce_light]
    exact near_generator _ (light_mem (Finset.mem_univ _))

private theorem lamp_embedding (p : ℕ) [NeZero p] :
    ∃ f : (finiteLampMarked p).carrier → host.carrier,
      QuasiEmbedding (finiteLampMarked p).near host.near f := by
  let f : (finiteLampMarked p).carrier → host.carrier := fun x => (sectionLamp p x, 1)
  let g : host.carrier → (finiteLampMarked p).carrier := fun x => reduceLamp p x.1
  refine ⟨f, ⟨p, 0, ?_⟩, 1, 0, ?_⟩
  · intro r x y h
    simpa only [Nat.add_zero, host, f] using
      near_product_left integerLampMarked freeMarked
        (map_near (G := finiteLampMarked p) (H := integerLampMarked)
          (sectionLamp p) p (section_step p) h) 1
  · intro r x y h
    have step (z s : host.carrier) (hs : s ∈ host.generators) :
        (finiteLampMarked p).near 1 (g z) (g (z * s)) := by
      rcases productMoves_cases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact reduce_step p _ _ ht
      · have he : g (z * (1, t)) = g z := by
          change reduceLamp p (z.1 * 1) = reduceLamp p z.1
          rw [mul_one]
        rw [he]
        exact near_mono (Nat.zero_le _) (near_refl (finiteLampMarked p) (g z))
    have ex : g (f x) = x := reduce_section p x
    have ey : g (f y) = y := reduce_section p y
    have hr := map_near g 1 step h
    rw [ex, ey, Nat.one_mul] at hr
    simpa only [Nat.one_mul, Nat.add_zero] using hr

private abbrev Ball (G : MarkedGroup) (r : ℕ) := {x : G.carrier // G.near r 1 x}

private def displacement {G : MarkedGroup} {r : ℕ} {x y : G.carrier}
    (h : G.near r x y) : Ball G r := by
  refine ⟨x⁻¹ * y, ?_⟩
  obtain ⟨w, hw, hr, rfl⟩ := h
  exact ⟨w, hw, hr, by simp⟩

private theorem displacement_recovers {G : MarkedGroup} {r : ℕ} {x y : G.carrier}
    (h : G.near r x y) : x * (displacement h).val = y := by
  simp [displacement]

private instance ballFinite (G : MarkedGroup) (r : ℕ) : Finite (Ball G r) := by
  let W := {w : List (↥G.generators) // w.length ≤ r}
  have : Finite W := (List.finite_length_le (↥G.generators) r).to_subtype
  let value : W → Ball G r := fun w =>
    ⟨(w.val.map Subtype.val).prod, ⟨w.val.map Subtype.val, by
      intro t ht
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
      exact u.property, by simpa using w.property, by simp⟩⟩
  refine Finite.of_surjective value ?_
  intro x
  obtain ⟨w, hw, hr, he⟩ := x.property
  let u := w.attach.map (fun t : {g // g ∈ w} => ⟨t.val, hw t.val t.property⟩ :
    {g // g ∈ w} → ↥G.generators)
  have hmap : u.map Subtype.val = w := by simp [u, List.map_map]
  refine ⟨⟨u, by simpa [← hmap] using hr⟩, Subtype.ext ?_⟩
  simpa [value, hmap] using he

private abbrev Window (n : ℕ) := ↥(Finset.Icc (-(n : ℤ)) (n : ℤ))

private theorem window_card (n : ℕ) : Nat.card (Window n) = 2 * n + 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
  omega

private abbrev within (n : ℕ) (i : ℤ) : Prop := i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)

private theorem within_iff (n : ℕ) (i : ℤ) : within n i ↔ -(n : ℤ) ≤ i ∧ i ≤ n := by
  simp [within]

private abbrev Box (A : Type) (m k : ℕ) := (Window m → A) × Window k

private def boxLamps {A : Type} [AddCommGroup A] {m : ℕ} (f : Window m → A) : ℤ →₀ A :=
  Finsupp.onFinset (Finset.Icc (-(m : ℤ)) (m : ℤ))
    (fun i => if hi : within m i then f ⟨i, hi⟩ else 0)
    (fun i hi => by
      by_contra he
      exact hi (dif_neg he))

private def boxPoint {A : Type} [AddCommGroup A] {m k : ℕ} (x : Box A m k) : Lamp A :=
  lampPoint (boxLamps x.1) x.2.val

private theorem boxPoint_injective {A : Type} [AddCommGroup A] {m k : ℕ} :
    Function.Injective (boxPoint : Box A m k → Lamp A) := by
  intro x y h
  apply Prod.ext
  · ext i
    have he := congrArg (fun z : Lamp A => lamps z i.val) h
    change boxLamps x.1 i.val = boxLamps y.1 i.val at he
    simp only [boxLamps, Finsupp.onFinset_apply, dif_pos i.property] at he
    exact he
  · exact Subtype.ext (congrArg cursor h)

private def asBox {A : Type} [AddCommGroup A] {m k : ℕ} (x : Lamp A)
    (hc : within k (cursor x)) : Box A m k :=
  (fun i => lamps x i.val, ⟨cursor x, hc⟩)

private theorem asBox_recovers {A : Type} [AddCommGroup A] {m k : ℕ} (x : Lamp A)
    (hc : within k (cursor x)) (hl : ∀ i, ¬ within m i → lamps x i = 0) :
    boxPoint (asBox x hc : Box A m k) = x := by
  refine lamp_ext ?_ (show cursor (boxPoint (asBox x hc : Box A m k)) = cursor x from rfl)
  ext i
  change boxLamps (fun j : Window m => lamps x j.val) i = lamps x i
  by_cases hi : within m i
  · simp only [boxLamps, Finsupp.onFinset_apply, dif_pos hi]
  · simp only [boxLamps, Finsupp.onFinset_apply, dif_neg hi, hl i hi]

private theorem boxPoint_support {A : Type} [AddCommGroup A] {m k : ℕ} (x : Box A m k)
    (i : ℤ) (hi : ¬ within m i) : lamps (boxPoint x) i = 0 := by
  change boxLamps x.1 i = 0
  simp only [boxLamps, Finsupp.onFinset_apply, dif_neg hi]

private theorem move_inside {A : Type} [AddCommGroup A] {B : Finset A} {m k : ℕ}
    (x s : Lamp A) (hs : s ∈ lampMoves B)
    (hc : within k (cursor x)) (hk : k ≤ m)
    (hl : ∀ i, ¬ within m i → lamps x i = 0) :
    within (k + 1) (cursor (x * s)) ∧
      ∀ i, ¬ within m i → lamps (x * s) i = 0 := by
  have hc' := (within_iff _ _).1 hc
  rcases lampMoves_cases hs with rfl | rfl | ⟨a, _, rfl⟩
  · refine ⟨(within_iff _ _).2 ?_, by simpa only [lamps_travel] using hl⟩
    rw [cursor_travel]
    omega
  · refine ⟨(within_iff _ _).2 ?_, by simpa only [lamps_travel] using hl⟩
    rw [cursor_travel]
    omega
  · refine ⟨(within_iff _ _).2 ?_, ?_⟩
    · rw [cursor_light]
      omega
    · intro i hi
      have hcm : within m (cursor x) := (within_iff _ _).2 (by omega)
      have hn : i ≠ cursor x := fun he => hi (he ▸ hcm)
      simp [lamps_light, hl i hi, Finsupp.single_eq_of_ne hn]

private theorem word_inside {A : Type} [AddCommGroup A] {B : Finset A} {m : ℕ}
    (w : List (Lamp A)) (hw : Uses (lampMoves B) w) (x : Lamp A) (k : ℕ)
    (hk : k + w.length ≤ m) (hc : within k (cursor x))
    (hl : ∀ i, ¬ within m i → lamps x i = 0) :
    within (k + w.length) (cursor (x * w.prod)) ∧
      ∀ i, ¬ within m i → lamps (x * w.prod) i = 0 := by
  induction w generalizing x k with
  | nil => simpa using And.intro hc hl
  | cons s w ih =>
    obtain ⟨hc', hl'⟩ := move_inside x s (hw s (by simp)) hc (by simpa using
      (show k ≤ m by have : (s :: w).length ≥ 0 := Nat.zero_le _; omega)) hl
    have h := ih (x := x * s) (fun t ht => hw t (List.mem_cons_of_mem _ ht)) (k + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk) hc' hl'
    simpa [List.prod_cons, mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem near_box {p : ℕ} [NeZero p] {r k m : ℕ} (hkm : k + r ≤ m)
    (x : Box (ZMod p) m k) (y : Lamp (ZMod p))
    (h : (finiteLampMarked p).near r (boxPoint x) y) :
    ∃ z : Box (ZMod p) m (k + r), boxPoint z = y := by
  change ∃ w : List (Lamp (ZMod p)), Uses (lampMoves Finset.univ) w ∧
    w.length ≤ r ∧ boxPoint x * w.prod = y at h
  obtain ⟨w, hw, hr, rfl⟩ := h
  have hword := word_inside w hw (boxPoint x) k ((Nat.add_le_add_left hr k).trans hkm)
    x.2.property (boxPoint_support x)
  have hc := (within_iff _ _).1 hword.1
  have hb : within (k + r) (cursor (boxPoint x * w.prod)) := (within_iff _ _).2 (by omega)
  exact ⟨asBox _ hb, asBox_recovers _ hb hword.2⟩

private theorem box_card (A : Type) [Finite A] (m k : ℕ) :
    Nat.card (Box A m k) = Nat.card (Window m → A) * (2 * k + 1) := by
  rw [Nat.card_prod, window_card]

/-- A large box in the finite lamplighter stays inside a box with at most
twice as many points after any prescribed thickening. The free factor of
the host instead doubles the number of points at each expansion step. -/
private theorem not_equivalent_host (p : ℕ) [NeZero p] :
    ¬ QuasiEquivalent (finiteLampMarked p).near host.near := by
  rintro ⟨f, g, c, _, ⟨a, b, hg⟩, hgf, hfg⟩
  let G := finiteLampMarked p
  let D := Nat.card (Ball host c) * Nat.card (Ball G c)
  let n := 2 * D + 1
  let r := c + (a * (2 * n) + b)
  let m := r + r
  let Inner := Box (ZMod p) m r
  let Outer := Box (ZMod p) m (r + r)
  let y (w : Fin n → Bool) (x : Inner) := expand n w (f (boxPoint x))
  have hOut (w : Fin n → Bool) (x : Inner) :
      ∃ z : Outer, boxPoint z = g (y w x) := by
    have h := near_trans (near_symm (hgf (boxPoint x))) (hg _ _ _ (expand_near n w (f (boxPoint x))))
    exact near_box (show r + r ≤ m by rfl) x _ h
  let encode : (Fin n → Bool) × Inner → Outer × (Ball host c × Ball G c) := fun (w, x) =>
    ⟨(hOut w x).choose, displacement (hfg (y w x)), displacement (hgf (boxPoint x))⟩
  have henc : Function.Injective encode := by
    rintro ⟨w, x⟩ ⟨v, z⟩ he
    have h₁ := congrArg (fun t => boxPoint t.1) he
    change boxPoint (hOut w x).choose = boxPoint (hOut v z).choose at h₁
    rw [(hOut w x).choose_spec, (hOut v z).choose_spec] at h₁
    have h₂ : (displacement (hfg (y w x))).val = (displacement (hfg (y v z))).val :=
      congrArg (fun t => t.2.1.val) he
    have hy : y w x = y v z := calc
      y w x = f (g (y w x)) * (displacement (hfg (y w x))).val :=
        (displacement_recovers (hfg (y w x))).symm
      _ = f (g (y v z)) * (displacement (hfg (y v z))).val :=
        congrArg₂ (· * ·) (congrArg f h₁) h₂
      _ = y v z := displacement_recovers (hfg (y v z))
    have h₃ : (w, f (boxPoint x)) = (v, f (boxPoint z)) := expand_injective n hy
    have hw : w = v := congrArg Prod.fst h₃
    have hf : f (boxPoint x) = f (boxPoint z) := congrArg Prod.snd h₃
    have hd : (displacement (hgf (boxPoint x))).val = (displacement (hgf (boxPoint z))).val :=
      congrArg (fun t => t.2.2.val) he
    have hxz : boxPoint x = boxPoint z := calc
      boxPoint x = g (f (boxPoint x)) * (displacement (hgf (boxPoint x))).val :=
        (displacement_recovers (hgf (boxPoint x))).symm
      _ = g (f (boxPoint z)) * (displacement (hgf (boxPoint z))).val :=
        congrArg₂ (· * ·) (congrArg g hf) hd
      _ = boxPoint z := displacement_recovers (hgf (boxPoint z))
    exact Prod.ext hw (boxPoint_injective hxz)
  have : Finite (Ball host c) := ballFinite host c
  have : Finite (Ball G c) := ballFinite G c
  have : Finite Outer := by dsimp only [Outer]; infer_instance
  have hcount := Nat.card_le_card_of_injective encode henc
  have hpow : Nat.card (Fin n → Bool) = 2 ^ n := by
    simp [Nat.card_eq_fintype_card]
  have hcount' : 2 ^ n * Nat.card Inner ≤ Nat.card Outer * D := by
    simpa only [Nat.card_prod, hpow, D] using hcount
  have hboxes : Nat.card Outer ≤ 2 * Nat.card Inner := by
    change Nat.card (Box (ZMod p) m (r + r)) ≤ 2 * Nat.card (Box (ZMod p) m r)
    rw [box_card, box_card, mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have : Nonempty Inner := ⟨fun _ => 0, ⟨0, (within_iff _ _).2 (by omega)⟩⟩
  have hi : 0 < Nat.card Inner := Nat.card_pos
  have hc : 2 ^ n ≤ 2 * D := by
    refine Nat.le_of_mul_le_mul_right ?_ hi
    calc
      2 ^ n * Nat.card Inner ≤ Nat.card Outer * D := hcount'
      _ ≤ (2 * Nat.card Inner) * D := Nat.mul_le_mul_right _ hboxes
      _ = (2 * D) * Nat.card Inner := by ac_rfl
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

private theorem travel_zpow (A : Type) [AddCommGroup A] (a : ℤ) :
    (travel 1 : Lamp A) ^ a = travel a := by
  rw [travel, travel, ← map_zpow]
  congr 1
  change a * 1 = a
  simp

private def testPoint (p : ℕ) {n : ℕ} (i j : Fin n) : Lamp (ZMod p) :=
  light (i.val : ℤ) 1 * travel (j.val : ℤ)

private theorem testPoint_injective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Injective (fun a : Fin n × Fin n => testPoint p a.1 a.2) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  have hj := congrArg cursor h
  change cursor (light (i.val : ℤ) (1 : ZMod p) * travel (j.val : ℤ)) =
    cursor (light (k.val : ℤ) (1 : ZMod p) * travel (l.val : ℤ)) at hj
  rw [cursor_travel, cursor_travel] at hj
  change (0 : ℤ) + j.val = 0 + l.val at hj
  have hj' : (j.val : ℤ) = l.val := by simpa only [zero_add] using hj
  have hi : i = k := by
    by_contra hn
    have hn' : (i.val : ℤ) ≠ k.val := by exact_mod_cast (fun e => hn (Fin.ext e))
    have he := congrArg (fun x : Lamp (ZMod p) => lamps x i.val) h
    change lamps (light (i.val : ℤ) (1 : ZMod p) * travel (j.val : ℤ)) i.val =
      lamps (light (k.val : ℤ) (1 : ZMod p) * travel (l.val : ℤ)) i.val at he
    rw [lamps_travel, lamps_travel] at he
    change Finsupp.single (i.val : ℤ) (1 : ZMod p) i.val =
      Finsupp.single (k.val : ℤ) (1 : ZMod p) i.val at he
    simp [Finsupp.single_eq_of_ne hn'] at he
  exact Prod.ext hi (Fin.ext (by exact_mod_cast hj'))

private theorem testPoint_near (p : ℕ) [NeZero p] {n : ℕ} (i j : Fin n) :
    (finiteLampMarked p).near (3 * n) 1 (testPoint p i j) := by
  let G := finiteLampMarked p
  have h₁ (z : Lamp (ZMod p)) (a : ℤ) : G.near a.natAbs z (z * travel a) := by
    rw [← travel_zpow (ZMod p)]
    exact near_zpow (G := G) (travel_one_mem _) a z
  have h₂ : G.near 1 (travel (i.val : ℤ)) (travel (i.val : ℤ) * light 0 1) :=
    near_generator _ (light_mem (Finset.mem_univ _))
  have hx : G.near i.val 1 (travel (i.val : ℤ)) := by
    simpa only [one_mul, Int.natAbs_natCast] using h₁ 1 (i.val : ℤ)
  have h₃ := near_trans hx h₂
  have h₄ := near_trans h₃ (h₁ (travel (i.val : ℤ) * light 0 1) (-(i.val : ℤ)))
  have h₅ : G.near (i.val + 1 + i.val) 1 (light (i.val : ℤ) 1) := by
    rw [light_conj, travel_inv]
    simpa only [Int.natAbs_natCast, Int.natAbs_neg] using h₄
  have h₆ := near_trans h₅ (h₁ (light (i.val : ℤ) 1) (j.val : ℤ))
  apply near_mono _ h₆
  have hi := i.isLt
  have hj := j.isLt
  simp only [Int.natAbs_natCast]
  omega

private theorem not_equivalent_integer (p : ℕ) [Fact p.Prime] [NeZero p] :
    ¬ QuasiEquivalent (finiteLampMarked p).near integerNear := by
  rintro ⟨f, g, c, ⟨a, b, hf⟩, _, hgf, _⟩
  let G := finiteLampMarked p
  let C := Nat.card (Ball G c)
  let n := (6 * a + 2 * b + 1) * C + 1
  let r := a * (3 * n) + b
  let I := ↥(Finset.Icc (f 1 - (r : ℤ)) (f 1 + (r : ℤ)))
  let point (t : Fin n × Fin n) : G.carrier := testPoint p t.1 t.2
  have fg (t : Fin n × Fin n) :
      f (point t) ∈ Finset.Icc (f 1 - (r : ℤ)) (f 1 + (r : ℤ)) := by
    have h := hf (3 * n) 1 (point t) (testPoint_near p t.1 t.2)
    change (f (point t) - f 1).natAbs ≤ r at h
    rw [Finset.mem_Icc]
    omega
  let encode (t : Fin n × Fin n) : I × Ball G c :=
    (⟨f (point t), fg t⟩, displacement (hgf (point t)))
  have he : Function.Injective encode := by
    intro x y h
    have h₁ : f (point x) = f (point y) := congrArg (fun t => t.1.val) h
    have h₂ : (displacement (hgf (point x))).val = (displacement (hgf (point y))).val :=
      congrArg (fun t => t.2.val) h
    apply testPoint_injective p n
    change point x = point y
    calc
      point x = g (f (point x)) * (displacement (hgf (point x))).val :=
        (displacement_recovers (hgf (point x))).symm
      _ = g (f (point y)) * (displacement (hgf (point y))).val :=
        congrArg₂ (· * ·) (congrArg g h₁) h₂
      _ = point y := displacement_recovers (hgf (point y))
  have hcardI : Nat.card I = 2 * r + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    omega
  have : Finite (Ball G c) := ballFinite G c
  have : Finite I := by dsimp only [I]; infer_instance
  have hcount : n * n ≤ (2 * r + 1) * C := by
    simpa only [Nat.card_prod, Nat.card_fin, hcardI] using Nat.card_le_card_of_injective encode he
  have hr : 2 * r + 1 ≤ (6 * a + 2 * b + 1) * n := by
    have hn : 1 ≤ n := by simp [n]
    dsimp [r]
    calc
      2 * (a * (3 * n) + b) + 1 = (6 * a) * n + (2 * b + 1) := by ring
      _ ≤ (6 * a) * n + (2 * b + 1) * n := by
        exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (2 * b + 1) hn) _
      _ = (6 * a + 2 * b + 1) * n := by ring
  have ht := hcount.trans (Nat.mul_le_mul_right C hr)
  have heq : ((6 * a + 2 * b + 1) * n) * C = ((6 * a + 2 * b + 1) * C) * n := by ac_rfl
  rw [heq] at ht
  have hc := Nat.le_of_mul_le_mul_right ht (show 0 < n by simp [n])
  omega

private theorem power_one_data {A : Type} [AddCommGroup A] {n : ℕ}
    (hn : n ≠ 0) (x : Lamp A) (hx : x ^ n = 1) :
    cursor x = 0 ∧ ∀ i, n • lamps x i = 0 := by
  let R : Lamp A →* Multiplicative ℤ := SemidirectProduct.rightHom
  have hr : R x ^ n = 1 := by
    simpa only [map_pow, map_one] using congrArg R hx
  have hc : n • cursor x = 0 := congrArg Multiplicative.toAdd hr
  have hc' : cursor x = 0 := by
    rw [nsmul_eq_mul, mul_eq_zero] at hc
    exact hc.resolve_left (by exact_mod_cast hn)
  have he : x = (SemidirectProduct.inl (Multiplicative.ofAdd (lamps x)) : Lamp A) :=
    lamp_ext rfl hc'
  refine ⟨hc', fun i => ?_⟩
  have hp := hx
  rw [he, ← map_pow] at hp
  have hp' : (n • lamps x : ℤ →₀ A) = 0 :=
    congrArg Multiplicative.toAdd (SemidirectProduct.inl_injective (hp.trans (map_one _).symm))
  simpa [Finsupp.smul_apply] using DFunLike.congr_fun hp' i

private theorem host_power_one {p : ℕ} (hp : p ≠ 0) (x : host.carrier)
    (h : x ^ p = 1) : x = 1 := by
  have hl : x.1 ^ p = 1 := congrArg Prod.fst h
  have hr : x.2 ^ p = 1 := congrArg Prod.snd h
  obtain ⟨hc, ha⟩ := power_one_data hp x.1 hl
  apply Prod.ext _ ((pow_eq_one_iff_left hp).1 hr)
  refine lamp_ext (Finsupp.ext fun i => ?_) hc
  have hi := ha i
  rw [nsmul_eq_mul, mul_eq_zero] at hi
  exact hi.resolve_left (by exact_mod_cast hp)

private theorem distinct_prime_power_one {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (hn : p ≠ q) [Fact q.Prime] (x : Lamp (ZMod q)) (h : x ^ p = 1) : x = 1 := by
  obtain ⟨hc, ha⟩ := power_one_data pp.ne_zero x h
  refine lamp_ext (Finsupp.ext fun i => ?_) hc
  have hi := ha i
  rw [nsmul_eq_mul, mul_eq_zero] at hi
  exact hi.resolve_left (fun hzero => hn ((Nat.prime_dvd_prime_iff_eq qp pp).1
    ((ZMod.natCast_eq_zero_iff p q).1 hzero)).symm)

private theorem subgroup_has_lamp_torsion (p : ℕ) [Fact p.Prime]
    (K : Subgroup (Lamp (ZMod p))) [K.FiniteIndex] :
    ∃ x : K, x ≠ 1 ∧ x ^ p = 1 := by
  let position (i : ℤ) : Lamp (ZMod p) ⧸ K := (light i 1 : Lamp (ZMod p))
  have hni : ¬ Function.Injective position := by
    intro h
    have := Finite.of_injective position h
    exact not_finite ℤ
  obtain ⟨i, j, hij, hn⟩ := Function.not_injective_iff.mp hni
  have hm : (light i (1 : ZMod p))⁻¹ * light j 1 ∈ K := QuotientGroup.eq.mp hij
  let x : K := ⟨_, hm⟩
  refine ⟨x, ?_, ?_⟩
  · intro he
    have hval : (light i (1 : ZMod p))⁻¹ * light j 1 = 1 := congrArg Subtype.val he
    have hlight : light i (1 : ZMod p) = light j 1 := by
      have e := congrArg (fun z => light i (1 : ZMod p) * z) hval
      simpa [mul_assoc] using e.symm
    have heval := congrArg (fun z => lamps z i) hlight
    simp [lamps, light, Finsupp.single_eq_of_ne hn] at heval
  · apply Subtype.ext
    change ((light i (1 : ZMod p))⁻¹ * light j 1) ^ p = 1
    unfold light
    rw [← map_inv, ← map_mul, ← map_pow]
    have e : ((Multiplicative.ofAdd (Finsupp.single i (1 : ZMod p)))⁻¹ *
        Multiplicative.ofAdd (Finsupp.single j (1 : ZMod p))) ^ p = 1 := by
      change p • (- Finsupp.single i (1 : ZMod p) + Finsupp.single j 1) = 0
      ext k
      simp [nsmul_eq_mul]
    rw [e, map_one]

private theorem no_commensurable_of_power (p : ℕ) [Fact p.Prime] [NeZero p]
    (G : MarkedGroup) (hG : ∀ x : G.carrier, x ^ p = 1 → x = 1) :
    ¬ HasCommensurableSubgroup G (finiteLampMarked p) := by
  rintro ⟨K, hK, f, hf⟩
  obtain ⟨x, hn, he⟩ := @subgroup_has_lamp_torsion p ‹Fact p.Prime› K hK
  have hpow : f x ^ p = 1 := by rw [← map_pow, he, map_one]
  have hone : f x = 1 := hG (f x) hpow
  exact hn (hf (hone.trans (f.map_one).symm))

private def primeLamps (p : {p : ℕ // p.Prime}) : MarkedGroup :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  finiteLampMarked p.val

end
end OMA.S_mo_313465

open OMA.S_mo_313465 in
theorem OMA.solution : type_of% @OMA.S_mo_313465.main := by
  refine ⟨host, primeLamps, ?_, ?_⟩
  · intro p
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    exact ⟨lamp_embedding p.val, no_commensurable_of_power p.val host
      (host_power_one p.property.ne_zero), not_equivalent_host p.val, not_equivalent_integer p.val⟩
  · intro p q hpq
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    let : Fact p.val.Prime := ⟨p.property⟩
    let : Fact q.val.Prime := ⟨q.property⟩
    exact no_commensurable_of_power p.val (primeLamps q)
      (distinct_prime_power_one p.property q.property (fun h => hpq (Subtype.ext h)))
