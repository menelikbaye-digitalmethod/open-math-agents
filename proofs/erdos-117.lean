import OMAStatements.S_erdos_117
import Mathlib

-- module ErdosProblems.Erdos117.Basic

namespace Erdos117

open scoped BigOperators

variable {G : Type*} [Group G]

def NoncommutingBound (G : Type*) [Group G] (n : ℕ) : Prop :=
  ∀ s : Finset G, (s : Set G).Pairwise (fun x y => ¬ Commute x y) → s.card ≤ n

def AbelianCover (G : Type*) [Group G] (ι : Type*) (A : ι → Subgroup G) : Prop :=
  (∀ i, IsMulCommutative (A i)) ∧ ∀ x : G, ∃ i, x ∈ A i

def HasAbelianCover (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ A : Fin k → Subgroup G, AbelianCover G (Fin k) A

theorem noncommutingBound_mono {n m : ℕ} (h : NoncommutingBound G n)
    (hnm : n ≤ m) : NoncommutingBound G m :=
  fun s hs => (h s hs).trans hnm

theorem one_le_of_noncommutingBound {n : ℕ} (h : NoncommutingBound G n) : 1 ≤ n := by
  classical
  simpa using h {1} (by simp)

theorem NoncommutingBound.card_le {n : ℕ} (h : NoncommutingBound G n)
    {ι : Type*} [Fintype ι] {a : ι → G}
    (ha : ∀ i j, i ≠ j → ¬Commute (a i) (a j)) : Fintype.card ι ≤ n := by
  classical
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact ha i j hne (hij ▸ Commute.refl _)
  have hs := h (Finset.univ.image a) (by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ha i j (fun h => hxy (congrArg a h)))
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at hs

theorem NoncommutingBound.subgroup {n : ℕ} (h : NoncommutingBound G n) (H : Subgroup G) :
    NoncommutingBound H n := by
  classical
  intro s hs
  have hfamily : ∀ x y : s, x ≠ y → ¬Commute (x.val : G) (y.val : G) := by
    intro x y hxy hc
    exact hs x.2 y.2 (fun h => hxy (Subtype.ext h)) (Subtype.ext hc.eq)
  have hc := h.card_le hfamily
  simpa using hc

theorem abelianCover_of_commuting_coloring {ι : Type*} (c : G → ι)
    (hc : ∀ x y, c x = c y → Commute x y) :
    AbelianCover G ι (fun i => Subgroup.closure {x | c x = i}) := by
  constructor
  · intro i
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy
    exact (hc x y (hx.trans hy.symm)).eq
  · intro x
    exact ⟨c x, Subgroup.subset_closure rfl⟩

theorem commuting_coloring_of_abelianCover {ι : Type*} {A : ι → Subgroup G}
    (h : AbelianCover G ι A) :
    ∃ c : G → ι, ∀ x y, c x = c y → Commute x y := by
  classical
  choose c hc using h.2
  refine ⟨c, fun x y hxy => ?_⟩
  have := h.1 (c x)
  have hy : y ∈ A (c x) := hxy ▸ hc y
  exact congrArg Subtype.val (mul_comm' (⟨x, hc x⟩ : A (c x)) ⟨y, hy⟩)

theorem hasAbelianCover_iff_coloring (k : ℕ) :
    HasAbelianCover G k ↔
      ∃ c : G → Fin k, ∀ x y, c x = c y → Commute x y := by
  constructor
  · rintro ⟨A, hA⟩
    exact commuting_coloring_of_abelianCover hA
  · rintro ⟨c, hc⟩
    exact ⟨_, abelianCover_of_commuting_coloring c hc⟩

theorem hasAbelianCover_mono {k l : ℕ} (h : HasAbelianCover G k) (hkl : k ≤ l) :
    HasAbelianCover G l := by
  obtain ⟨c, hc⟩ := (hasAbelianCover_iff_coloring k).mp h
  apply (hasAbelianCover_iff_coloring l).mpr
  exact ⟨fun x => Fin.castLE hkl (c x), fun x y hxy =>
    hc x y (Fin.castLE_injective hkl hxy)⟩

theorem hasAbelianCover_of_commute_reflecting {H : Type*} [Group H] (f : G → H)
    (hf : ∀ x y, Commute (f x) (f y) → Commute x y) {k : ℕ}
    (h : HasAbelianCover H k) : HasAbelianCover G k := by
  obtain ⟨c, hc⟩ := (hasAbelianCover_iff_coloring k).mp h
  apply (hasAbelianCover_iff_coloring k).mpr
  exact ⟨c ∘ f, fun x y hxy => hf x y (hc _ _ hxy)⟩

theorem noncommutingBound_of_commute_reflecting {H : Type*} [Group H] (f : G → H)
    (hf : ∀ x y, Commute (f x) (f y) → Commute x y) {n : ℕ}
    (h : NoncommutingBound H n) : NoncommutingBound G n := by
  classical
  intro s hs
  have hinj : Set.InjOn f s := by
    intro x hx y hy hxy
    by_contra hne
    exact hs hx hy hne (hf x y (hxy ▸ Commute.refl (f x)))
  have hp : ((s.image f : Finset H) : Set H).Pairwise (fun x y => ¬ Commute x y) := by
    intro x hx y hy hne hcomm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hs hu hv (fun h => hne (congrArg f h)) (hf u v hcomm)
  simpa only [Finset.card_image_of_injOn hinj] using h _ hp

theorem noncommutingBound_of_surjective {H : Type*} [Group H] (f : G → H)
    (hs : Function.Surjective f) (hf : ∀ x y, Commute x y → Commute (f x) (f y))
    {n : ℕ} (h : NoncommutingBound G n) : NoncommutingBound H n := by
  classical
  choose g hg using hs
  exact noncommutingBound_of_commute_reflecting g (fun x y hc => by
    simpa only [hg] using hf (g x) (g y) hc) h

theorem hasAbelianCover_of_surjective {H : Type*} [Group H] (f : G → H)
    (hs : Function.Surjective f) (hf : ∀ x y, Commute x y → Commute (f x) (f y))
    {k : ℕ} (h : HasAbelianCover G k) : HasAbelianCover H k := by
  classical
  choose g hg using hs
  exact hasAbelianCover_of_commute_reflecting g (fun x y hc => by
    simpa only [hg] using hf (g x) (g y) hc) h

theorem commute_mulEquiv_iff {H : Type*} [Group H] (e : G ≃* H) (x y : G) :
    Commute (e x) (e y) ↔ Commute x y := by
  rw [commute_iff_eq, commute_iff_eq, ← e.map_mul, ← e.map_mul, e.injective.eq_iff]

theorem noncommutingBound_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    {n : ℕ} (h : NoncommutingBound G n) : NoncommutingBound H n := by
  classical
  intro s hs
  have hp : ((s.image e.symm : Finset G) : Set G).Pairwise
      (fun x y => ¬ Commute x y) := by
    intro x hx y hy hxy hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hs ha hb (fun h => hxy (congrArg e.symm h))
      ((commute_mulEquiv_iff e.symm a b).mp hc)
  simpa only [Finset.card_image_of_injective _ e.symm.injective] using h _ hp

theorem hasAbelianCover_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    {k : ℕ} (h : HasAbelianCover G k) : HasAbelianCover H k := by
  obtain ⟨c, hc⟩ := (hasAbelianCover_iff_coloring k).mp h
  apply (hasAbelianCover_iff_coloring k).mpr
  exact ⟨fun x => c (e.symm x), fun x y hxy =>
    (commute_mulEquiv_iff e.symm x y).mp (hc _ _ hxy)⟩

theorem noncommutingBound_of_abelianCover {k : ℕ} (h : HasAbelianCover G k) :
    NoncommutingBound G k := by
  classical
  obtain ⟨c, hc⟩ := (hasAbelianCover_iff_coloring k).mp h
  intro s hs
  have hi : Set.InjOn c s := by
    intro x hx y hy hxy
    by_contra hn
    exact hs hx hy hn (hc x y hxy)
  calc
    s.card = (s.image c).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ Fintype.card (Fin k) := Finset.card_le_univ _
    _ = k := Fintype.card_fin k

theorem card_le_sum_card_of_cover [Fintype G] {ι : Type*} [Fintype ι]
    (A : ι → Subgroup G) [∀ i, Fintype (A i)]
    (h : ∀ x : G, ∃ i, x ∈ A i) :
    Fintype.card G ≤ ∑ i, Fintype.card (A i) := by
  let f : (Σ i, A i) → G := fun a => a.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := h x
    exact ⟨⟨i, x, hi⟩, rfl⟩
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_surjective f hf

end Erdos117

-- module ErdosProblems.Erdos117.Symplectic

namespace Erdos117

open Finset Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem card_le_finrank_add_one_of_pairing
    (B : LinearMap.BilinForm K V) (halt : B.IsAlt) (s : Finset V)
    (hs : (s : Set V).Pairwise (fun x y => B x y = 1)) :
    s.card ≤ finrank K V + 1 := by
  classical
  by_contra h
  obtain ⟨f, hv, hf, x, hx, hfx⟩ :=
    Module.exists_nontrivial_relation_sum_zero_of_finrank_succ_lt_card
      (R := K) (lt_of_not_ge h)
  have hp : ∑ y ∈ s, f y * B x y = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using
      congrArg (B x) hv
  have he : ∑ y ∈ s.erase x, f y = 0 := by
    rw [← sum_erase_add _ _ hx, halt x, mul_zero, add_zero] at hp
    convert hp using 1
    apply sum_congr rfl
    intro y hy
    rw [hs hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm, mul_one]
  rw [← sum_erase_add _ _ hx, he, zero_add] at hf
  exact hfx hf

theorem twice_finrank_le_of_isotropic
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (W : Submodule K V) (hW : ∀ x ∈ W, ∀ y ∈ W, B x y = 0) :
    2 * finrank K W ≤ finrank K V := by
  have hle : W ≤ B.orthogonal W := by
    intro y hy x hx
    exact hW x hx y hy
  have hdim := Submodule.finrank_mono hle
  rw [B.finrank_orthogonal hB] at hdim
  have hamb := Submodule.finrank_le W
  omega

theorem finrank_le_restrict_rank_add_twice_codim
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hrefl : B.IsRefl)
    (W : Submodule K V) :
    finrank K V ≤ finrank K (LinearMap.range (B.restrict W)) +
      2 * (finrank K V - finrank K W) := by
  have hle : (LinearMap.ker (B.restrict W)).map W.subtype ≤ B.orthogonal W := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    intro w hw
    apply hrefl v w
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨w, hw⟩
  have hdim := Submodule.finrank_mono hle
  rw [Submodule.finrank_map_subtype_eq, B.finrank_orthogonal hB] at hdim
  have hrank := (B.restrict W).finrank_range_add_finrank_ker
  have hW := Submodule.finrank_le W
  omega

end Erdos117

-- module ErdosProblems.Erdos117.Heisenberg

namespace Erdos117

open Matrix Module

structure Heisenberg (m : ℕ) where
  x : Fin m → ZMod 2
  y : Fin m → ZMod 2
  z : ZMod 2
  deriving DecidableEq, Fintype

namespace Heisenberg

theorem ext {m : ℕ} {a b : Heisenberg m} (hx : a.x = b.x) (hy : a.y = b.y)
    (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

variable {m : ℕ}

instance : Group (Heisenberg m) where
  mul a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z + dotProduct a.x b.y⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.x, -a.y, -a.z + dotProduct a.x a.y⟩
  mul_assoc a b c := by
    apply Heisenberg.ext
    · exact add_assoc a.x b.x c.x
    · exact add_assoc a.y b.y c.y
    · change a.z + b.z + dotProduct a.x b.y + c.z +
        dotProduct (a.x + b.x) c.y =
        a.z + (b.z + c.z + dotProduct b.x c.y) + dotProduct a.x (b.y + c.y)
      rw [add_dotProduct, dotProduct_add]
      ring
  one_mul a := by
    apply Heisenberg.ext
    · exact zero_add a.x
    · exact zero_add a.y
    · change 0 + a.z + dotProduct 0 a.y = a.z
      simp
  mul_one a := by
    apply Heisenberg.ext
    · exact add_zero a.x
    · exact add_zero a.y
    · change a.z + 0 + dotProduct a.x 0 = a.z
      simp
  inv_mul_cancel a := by
    apply Heisenberg.ext
    · exact neg_add_cancel a.x
    · exact neg_add_cancel a.y
    · change -a.z + dotProduct a.x a.y + a.z + dotProduct (-a.x) a.y = 0
      rw [neg_dotProduct]
      ring

@[simp] theorem mul_x (a b : Heisenberg m) : (a * b).x = a.x + b.x := rfl
@[simp] theorem mul_y (a b : Heisenberg m) : (a * b).y = a.y + b.y := rfl
@[simp] theorem mul_z (a b : Heisenberg m) :
    (a * b).z = a.z + b.z + dotProduct a.x b.y := rfl

abbrev Space (m : ℕ) := (Fin m → ZMod 2) × (Fin m → ZMod 2)

def project (a : Heisenberg m) : Space m := (a.x, a.y)

def form (m : ℕ) : LinearMap.BilinForm (ZMod 2) (Space m) where
  toFun a :=
    { toFun := fun b => dotProduct a.1 b.2 - dotProduct b.1 a.2
      map_add' := fun b c => by
        simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]
        ring
      map_smul' := fun r b => by
        simp [dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_sub] }
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change dotProduct (a + b).1 c.2 - dotProduct c.1 (a + b).2 =
      (dotProduct a.1 c.2 - dotProduct c.1 a.2) +
      (dotProduct b.1 c.2 - dotProduct c.1 b.2)
    simp only [Prod.fst_add, Prod.snd_add,
      dotProduct_add, add_dotProduct]
    ring
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    change dotProduct (r • a).1 b.2 - dotProduct b.1 (r • a).2 = _
    simp [dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_sub]

@[simp] theorem form_apply (a b : Space m) :
    form m a b = dotProduct a.1 b.2 - dotProduct b.1 a.2 := rfl

theorem form_isAlt (m : ℕ) : (form m).IsAlt := by
  intro a
  simp

theorem form_nondegenerate (m : ℕ) : (form m).Nondegenerate := by
  apply (form_isAlt m).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro a ha
  apply Prod.ext
  · exact dotProduct_eq_zero a.1 (fun b => by simpa using ha (0, b))
  · exact dotProduct_eq_zero a.2 (fun b => by
      have hb := ha (b, 0)
      simpa [dotProduct_comm] using hb)

theorem commute_iff (a b : Heisenberg m) :
    Commute a b ↔ form m (project a) (project b) = 0 := by
  change a * b = b * a ↔ _
  simp only [form_apply, project, sub_eq_zero]
  constructor
  · intro h
    have hz := congrArg Heisenberg.z h
    simpa [add_comm b.z a.z] using hz
  · intro h
    apply Heisenberg.ext <;> simp [h, add_comm]

theorem form_eq_one_of_not_commute {a b : Heisenberg m} (h : ¬ Commute a b) :
    form m (project a) (project b) = 1 := by
  have hn := mt (commute_iff a b).mpr h
  have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  exact (h01 _).resolve_left hn

theorem project_injOn_noncommuting (s : Finset (Heisenberg m))
    (hs : (s : Set (Heisenberg m)).Pairwise (fun a b => ¬ Commute a b)) :
    Set.InjOn project (s : Set (Heisenberg m)) := by
  intro a ha b hb hp
  by_contra hn
  apply hs ha hb hn
  rw [commute_iff, hp]
  exact form_isAlt m _

theorem noncommutingBound (m : ℕ) : NoncommutingBound (Heisenberg m) (2 * m + 1) := by
  classical
  intro s hs
  have hi := project_injOn_noncommuting s hs
  have hp : ((s.image project : Finset (Space m)) : Set (Space m)).Pairwise
      (fun a b => form m a b = 1) := by
    intro a ha b hb hab
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
    apply form_eq_one_of_not_commute
    exact hs ha' hb' (fun h => hab (congrArg project h))
  have hdim := card_le_finrank_add_one_of_pairing (form m) (form_isAlt m)
    (s.image project) hp
  rw [Finset.card_image_of_injOn hi] at hdim
  simpa [Space, Module.finrank_prod, Module.finrank_pi, two_mul] using hdim

def projectedSubspace (A : Subgroup (Heisenberg m)) : Submodule (ZMod 2) (Space m) where
  carrier := {v | ∃ a ∈ A, project a = v}
  zero_mem' := ⟨1, A.one_mem, rfl⟩
  add_mem' := by
    rintro v w ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, A.mul_mem ha hb, rfl⟩
  smul_mem' := by
    intro r v hv
    have h01 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
    rcases h01 r with rfl | rfl
    · exact ⟨1, A.one_mem, by rw [zero_smul]; rfl⟩
    · simpa using hv

theorem projectedSubspace_isotropic (A : Subgroup (Heisenberg m))
    [IsMulCommutative A] :
    ∀ v ∈ projectedSubspace A, ∀ w ∈ projectedSubspace A, form m v w = 0 := by
  rintro v ⟨a, ha, rfl⟩ w ⟨b, hb, rfl⟩
  apply (commute_iff a b).mp
  exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : A) ⟨b, hb⟩)

theorem projectedSubspace_finrank_le (A : Subgroup (Heisenberg m))
    [IsMulCommutative A] : finrank (ZMod 2) (projectedSubspace A) ≤ m := by
  have hdim := twice_finrank_le_of_isotropic (form m) (form_nondegenerate m)
    (projectedSubspace A) (projectedSubspace_isotropic A)
  change 2 * finrank (ZMod 2) (projectedSubspace A) ≤ finrank (ZMod 2) (Space m) at hdim
  have hspace : finrank (ZMod 2) (Space m) = 2 * m := by
    simp [Space, Module.finrank_prod, two_mul]
  rw [hspace] at hdim
  omega

theorem card_abelian_subgroup_le (A : Subgroup (Heisenberg m))
    [IsMulCommutative A] [Fintype A] : Fintype.card A ≤ 2 ^ (m + 1) := by
  classical
  let W := projectedSubspace A
  let : Fintype W := Fintype.ofFinite W
  let f : A → W × ZMod 2 := fun a => (⟨project a, a, a.2, rfl⟩, a.1.z)
  have hf : Function.Injective f := by
    intro a b hab
    have hxy := congrArg (fun t : W × ZMod 2 => t.1.val) hab
    have hz := congrArg Prod.snd hab
    apply Subtype.ext
    exact Heisenberg.ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy) hz
  calc
    Fintype.card A ≤ Fintype.card (W × ZMod 2) := Fintype.card_le_of_injective f hf
    _ = 2 ^ finrank (ZMod 2) W * 2 := by
      rw [Fintype.card_prod, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2
      (Nat.pow_le_pow_right (by decide) (projectedSubspace_finrank_le A))
    _ = 2 ^ (m + 1) := (pow_succ 2 m).symm

theorem card (m : ℕ) : Fintype.card (Heisenberg m) = 2 ^ (2 * m + 1) := by
  let e : Heisenberg m ≃ Space m × ZMod 2 :=
    { toFun := fun a => (project a, a.z)
      invFun := fun a => ⟨a.1.1, a.1.2, a.2⟩
      left_inv := fun a => rfl
      right_inv := fun a => rfl }
  rw [Fintype.card_congr e]
  simp [Space, Fintype.card_prod, ZMod.card, pow_add, two_mul]

theorem pow_le_cover_size {k : ℕ} (h : HasAbelianCover (Heisenberg m) k) :
    2 ^ m ≤ k := by
  classical
  obtain ⟨A, hA, hcover⟩ := h
  let (i : Fin k) : Fintype (A i) := Fintype.ofFinite (A i)
  have hc := card_le_sum_card_of_cover A hcover
  have hb : ∑ i, Fintype.card (A i) ≤ k * 2 ^ (m + 1) := by
    calc
      ∑ i, Fintype.card (A i) ≤ ∑ _i : Fin k, 2 ^ (m + 1) := by
        apply Finset.sum_le_sum
        intro i _
        have := hA i
        exact card_abelian_subgroup_le (A i)
      _ = k * 2 ^ (m + 1) := by simp
  rw [card] at hc
  have hp : 2 ^ m * 2 ^ (m + 1) ≤ k * 2 ^ (m + 1) := by
    rw [← pow_add, show m + (m + 1) = 2 * m + 1 by omega]
    exact hc.trans hb
  have hpos : 0 < 2 ^ (m + 1) := by positivity
  nlinarith

end Heisenberg
end Erdos117

-- module ErdosProblems.Erdos117.Compression

namespace Erdos117

open Finset

variable {G : Type*} [Group G]

theorem exists_maximum_noncommuting_set {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ s : Finset G, (s : Set G).Pairwise (fun x y => ¬ Commute x y) ∧
      ∀ t : Finset G, (t : Set G).Pairwise (fun x y => ¬ Commute x y) → t.card ≤ s.card := by
  classical
  let P : ℕ → Prop := fun k => ∃ s : Finset G,
    (s : Set G).Pairwise (fun x y => ¬ Commute x y) ∧ s.card = k
  have hzero : P 0 := ⟨∅, by simp, rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le n) hzero
  refine ⟨s, hs, fun t ht => ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (hn t ht) ⟨t, ht, rfl⟩

private theorem commute_of_mul_left {a x y : G} (ha : Commute a y)
    (h : Commute (a * x) y) : Commute x y := by
  simpa only [inv_mul_cancel_left] using ha.inv_left.mul_left h

theorem centralizer_eq_center_of_maximum {s : Finset G}
    (hs : (s : Set G).Pairwise (fun x y => ¬ Commute x y))
    (hmax : ∀ t : Finset G, (t : Set G).Pairwise (fun x y => ¬ Commute x y) →
      t.card ≤ s.card) :
    Subgroup.centralizer (s : Set G) = Subgroup.center G := by
  classical
  apply le_antisymm _ (Subgroup.center_le_centralizer _)
  intro a ha
  apply Subgroup.mem_center_iff.mpr
  intro b
  by_contra hab
  have hab' : ¬ Commute a b := fun h => hab h.symm.eq
  have has : ∀ x ∈ s, Commute a x := fun x hx => (ha x hx).symm
  let f : G → G := fun x => if Commute x b then a * x else x
  have haf : ∀ x ∈ s, Commute a (f x) := by
    intro x hx
    dsimp [f]
    split_ifs
    · exact (Commute.refl a).mul_right (has x hx)
    · exact has x hx
  have hcancel : ∀ x ∈ s, ∀ y ∈ s, Commute (f x) (f y) → Commute x y := by
    intro x hx y hy h
    have hxy : Commute x (f y) := by
      by_cases hxb : Commute x b
      · have hfx : f x = a * x := if_pos hxb
        rw [hfx] at h
        exact commute_of_mul_left (haf y hy) h
      · have hfx : f x = x := if_neg hxb
        rwa [hfx] at h
    by_cases hyb : Commute y b
    · have h' : Commute (a * y) x := by simpa only [f, if_pos hyb] using hxy.symm
      exact (commute_of_mul_left (has x hx) h').symm
    · simpa only [f, if_neg hyb] using hxy
  have hinj : Set.InjOn f s := by
    intro x hx y hy hxy
    by_contra hne
    exact hs hx hy hne (hcancel x hx y hy (hxy ▸ Commute.refl (f x)))
  have hfb : ∀ x ∈ s, ¬ Commute (f x) b := by
    intro x hx h
    by_cases hxb : Commute x b
    · have h' : Commute (a * x) b := by simpa only [f, if_pos hxb] using h
      exact hab' (by simpa only [mul_inv_cancel_right] using h'.mul_left hxb.inv_left)
    · exact hxb (by simpa only [f, if_neg hxb] using h)
  have hp : ((s.image f : Finset G) : Set G).Pairwise (fun x y => ¬ Commute x y) := by
    intro x hx y hy hne hcomm
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hs hu hv (fun h => hne (congrArg f h)) (hcancel u hu v hv hcomm)
  have hb : b ∉ s.image f := by
    rintro hb
    obtain ⟨x, hx, hxb⟩ := mem_image.mp hb
    exact hfb x hx (hxb ▸ Commute.refl b)
  have hp' : ((insert b (s.image f) : Finset G) : Set G).Pairwise
      (fun x y => ¬ Commute x y) := by
    rw [coe_insert, Set.pairwise_insert_of_notMem hb]
    refine ⟨hp, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ⟨fun h => hfb y hy h.symm, hfb y hy⟩
  have hm := hmax _ hp'
  rw [card_insert_of_notMem hb, card_image_of_injOn hinj] at hm
  omega

theorem exists_commuting_dominating_set (X : Finset G) :
    ∃ s : Finset G, s ⊆ X ∧
      (s : Set G).Pairwise (fun x y => ¬ Commute x y) ∧
      ∀ x ∈ X, ∃ y ∈ s, Commute x y := by
  classical
  let C := X.powerset.filter
    (fun s : Finset G => (s : Set G).Pairwise (fun x y => ¬ Commute x y))
  have hC : C.Nonempty := ⟨∅, by simp [C]⟩
  obtain ⟨s, hs, hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨hsX, hsp⟩ := mem_filter.mp hs
  have hsX' := mem_powerset.mp hsX
  refine ⟨s, hsX', hsp, ?_⟩
  intro x hx
  by_contra hn
  have hnc : ∀ y ∈ s, ¬ Commute x y := by simpa using hn
  have hxs : x ∉ s := fun h => hnc x h (Commute.refl x)
  have hp : ((insert x s : Finset G) : Set G).Pairwise (fun a b => ¬ Commute a b) := by
    rw [coe_insert, Set.pairwise_insert_of_notMem hxs]
    exact ⟨hsp, fun y hy => ⟨hnc y hy, fun h => hnc y hy h.symm⟩⟩
  have hi : insert x s ∈ C := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsX'), hp⟩
  have hm := hmax (insert x s) hi
  rw [card_insert_of_notMem hxs] at hm
  omega

noncomputable def centralizerIndex (x : G) : ℕ := (Subgroup.centralizer {x}).index

theorem centralizerIndex_mul_le [Finite G] (x y : G) :
    centralizerIndex (x * y) ≤ centralizerIndex x * centralizerIndex y := by
  have hle : Subgroup.centralizer ({x} : Set G) ⊓ Subgroup.centralizer {y} ≤
      Subgroup.centralizer {x * y} := by
    intro z hz
    rw [Subgroup.mem_centralizer_singleton_iff] at *
    have hx : Commute z x := (Subgroup.mem_centralizer_singleton_iff.mp hz.1)
    have hy : Commute z y := (Subgroup.mem_centralizer_singleton_iff.mp hz.2)
    exact (hx.mul_right hy).eq
  exact (Subgroup.index_antitone hle).trans Subgroup.index_inf_le

theorem centralizerIndex_inv (x : G) : centralizerIndex x⁻¹ = centralizerIndex x := by
  unfold centralizerIndex
  congr 1
  ext z
  simp only [Subgroup.mem_centralizer_singleton_iff]
  change Commute z x⁻¹ ↔ Commute z x
  exact ⟨fun h => by simpa using h.inv_right, fun h => h.inv_right⟩

section Finite

variable [Fintype G]

private noncomputable def centralizerFinset (x : G) : Finset G :=
  @Finset.filter _ (fun y => Commute y x) (Classical.decPred _) Finset.univ

private theorem centralizerIndex_mul_card (x : G) :
    centralizerIndex x * (centralizerFinset x).card = Fintype.card G := by
  classical
  let : Fintype (Subgroup.centralizer ({x} : Set G)) := Fintype.ofFinite _
  have hc : Nat.card (Subgroup.centralizer ({x} : Set G)) =
      (centralizerFinset x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext y
    simp only [centralizerFinset, mem_filter, mem_univ, true_and]
    exact Subgroup.mem_centralizer_singleton_iff
  rw [centralizerIndex, ← hc, Subgroup.index_mul_card, Nat.card_eq_fintype_card]

private theorem card_le_sum_centralizers (X : Finset G) (s : Finset G)
    (h : ∀ x ∈ X, ∃ y ∈ s, Commute x y) :
    X.card ≤ ∑ y ∈ s, (centralizerFinset y).card := by
  classical
  have hs : X ⊆ s.biUnion centralizerFinset := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact mem_biUnion.mpr ⟨y, hy, by simp [centralizerFinset, hxy]⟩
  exact (card_le_card hs).trans (card_biUnion_le)

private theorem majority_small_centralizerIndex {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ Y : Finset G, Fintype.card G < 2 * Y.card ∧
      ∀ y ∈ Y, centralizerIndex y ≤ 2 * n := by
  classical
  let X := univ.filter (fun x : G => 2 * n < centralizerIndex x)
  let Y := univ.filter (fun x : G => centralizerIndex x ≤ 2 * n)
  obtain ⟨s, hsX, hsp, hdom⟩ := exists_commuting_dominating_set X
  have hs : s.card ≤ n := hn s hsp
  have hc := card_le_sum_centralizers X s hdom
  have hb : (2 * n + 1) * X.card ≤ n * Fintype.card G := by
    calc
      (2 * n + 1) * X.card ≤ (2 * n + 1) * ∑ y ∈ s, (centralizerFinset y).card :=
        Nat.mul_le_mul_left _ hc
      _ = ∑ y ∈ s, (2 * n + 1) * (centralizerFinset y).card := mul_sum _ _ _
      _ ≤ ∑ _y ∈ s, Fintype.card G := by
        apply sum_le_sum
        intro y hy
        have hyX : 2 * n < centralizerIndex y := (mem_filter.mp (hsX hy)).2
        exact (Nat.mul_le_mul_right _ hyX).trans_eq (centralizerIndex_mul_card y)
      _ = s.card * Fintype.card G := by simp
      _ ≤ n * Fintype.card G := Nat.mul_le_mul_right _ hs
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hx : 2 * X.card < Fintype.card G := by nlinarith
  have hsum : X.card + Y.card = Fintype.card G := by
    simpa only [X, Y, not_lt, card_univ] using
      card_filter_add_card_filter_not (s := univ) (fun x : G => 2 * n < centralizerIndex x)
  refine ⟨Y, by omega, fun y hy => (mem_filter.mp hy).2⟩

private theorem exists_div_of_majority (Y : Finset G)
    (hY : Fintype.card G < 2 * Y.card) (g : G) :
    ∃ u ∈ Y, ∃ v ∈ Y, g = u * v⁻¹ := by
  classical
  let T := Y.image (fun v => g * v)
  have hT : T.card = Y.card := card_image_of_injective _ (mul_right_injective g)
  have hsum := card_union_add_card_inter Y T
  have hu : (Y ∪ T).card ≤ Fintype.card G := card_le_univ _
  have hi : 0 < (Y ∩ T).card := by omega
  obtain ⟨u, hu⟩ := card_pos.mp hi
  obtain ⟨huY, huT⟩ := mem_inter.mp hu
  obtain ⟨v, hv, huv⟩ := mem_image.mp huT
  refine ⟨u, huY, v, hv, ?_⟩
  rw [← huv, mul_assoc, mul_inv_cancel, mul_one]

end Finite

theorem centralizerIndex_le [Finite G] {n : ℕ} (hn : NoncommutingBound G n) (g : G) :
    centralizerIndex g ≤ (2 * n) ^ 2 := by
  let := Fintype.ofFinite G
  obtain ⟨Y, hY, hsmall⟩ := majority_small_centralizerIndex hn
  obtain ⟨u, hu, v, hv, rfl⟩ := exists_div_of_majority Y hY g
  calc
    centralizerIndex (u * v⁻¹) ≤ centralizerIndex u * centralizerIndex v⁻¹ :=
      centralizerIndex_mul_le u v⁻¹
    _ = centralizerIndex u * centralizerIndex v := by rw [centralizerIndex_inv]
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul (hsmall u hu) (hsmall v hv)
    _ = (2 * n) ^ 2 := (pow_two _).symm

theorem centerIndex_le_of_centralizerIndex_le {n B : ℕ}
    (hn : NoncommutingBound G n) (hB : 0 < B)
    (hb : ∀ x : G, centralizerIndex x ≤ B) :
    (Subgroup.center G).index ≤ B ^ n := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximum_noncommuting_set hn
  have heq : (⨅ x : s, Subgroup.centralizer ({(x : G)} : Set G)) = Subgroup.center G := by
    rw [← centralizer_eq_center_of_maximum hs hmax]
    ext g
    simp only [Subgroup.mem_iInf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq, Subtype.forall, mem_coe]
  calc
    (Subgroup.center G).index =
        (⨅ x : s, Subgroup.centralizer ({(x : G)} : Set G)).index := congrArg _ heq.symm
    _ ≤ ∏ x : s, centralizerIndex (x : G) := Subgroup.index_iInf_le _
    _ ≤ ∏ _x : s, B := prod_le_prod' (fun x _ => hb x)
    _ = B ^ s.card := by simp
    _ ≤ B ^ n := Nat.pow_le_pow_right hB (hn s hs)

theorem centerIndex_le [Finite G] {n : ℕ} (hn : NoncommutingBound G n) :
    (Subgroup.center G).index ≤ ((2 * n) ^ 2) ^ n := by
  have hnpos := one_le_of_noncommutingBound hn
  exact centerIndex_le_of_centralizerIndex_le hn (by positivity) (centralizerIndex_le hn)

end Erdos117

-- module ErdosProblems.Erdos1098

namespace Erdos1098

theorem conjugate_eq_of_commuting_mul {G : Type*} [Group G] (g a b : G)
    (hab : a * b = b * a) (h : a * g * b = b * g * a) :
    a⁻¹ * g * a = b⁻¹ * g * b := by
  have hba_inv : b⁻¹ * a = a * b⁻¹ := by
    calc
      b⁻¹ * a = b⁻¹ * (a * b) * b⁻¹ := by group
      _ = b⁻¹ * (b * a) * b⁻¹ := by rw [hab]
      _ = a * b⁻¹ := by group
  have hc : (a * b⁻¹) * g = g * (a * b⁻¹) := by
    calc
      (a * b⁻¹) * g = b⁻¹ * (a * g * b) * b⁻¹ := by
        rw [← hba_inv]
        group
      _ = b⁻¹ * (b * g * a) * b⁻¹ := by rw [h]
      _ = g * (a * b⁻¹) := by group
  have h3 : b⁻¹ * g = a⁻¹ * g * a * b⁻¹ := by
    calc
      b⁻¹ * g = a⁻¹ * ((a * b⁻¹) * g) := by group
      _ = a⁻¹ * (g * (a * b⁻¹)) := by rw [hc]
      _ = a⁻¹ * g * a * b⁻¹ := by group
  have hbconj : b⁻¹ * g * b = a⁻¹ * g * a := by
    calc
      b⁻¹ * g * b = (a⁻¹ * g * a * b⁻¹) * b := by rw [h3]
      _ = a⁻¹ * g * a := by group
  exact hbconj.symm

theorem _root_.Set.Infinite.exists_infinite_partition {α : Type*} {S : Set α}
    (hS : S.Infinite) (P : α → Prop) :
    (S ∩ {x | P x}).Infinite ∨ (S ∩ {x | ¬P x}).Infinite := by
  exact Classical.or_iff_not_imp_left.2 fun h => by
    exact (hS.sdiff (Set.not_infinite.1 h)).mono fun x hx =>
      ⟨hx.1, fun hPx => hx.2 ⟨hx.1, hPx⟩⟩

theorem ramsey_step (S : Set ℕ) (hS : S.Infinite) (r : ℕ → ℕ → Prop) :
    ∃ x ∈ S, ∃ T ⊆ S, T.Infinite ∧ (∀ t ∈ T, x < t) ∧
      ((∀ t ∈ T, r x t) ∨ (∀ t ∈ T, ¬r x t)) := by
  obtain ⟨x, hx⟩ : ∃ x ∈ S, (S ∩ {t | x < t}).Infinite := by
    obtain ⟨x, hx⟩ := hS.nonempty
    exact ⟨x, hx, hS.sdiff (Set.finite_le_nat x) |> Set.Infinite.mono fun y hy => by aesop⟩
  obtain ⟨T, hT⟩ : ∃ T ⊆ S ∩ {t | x < t}, T.Infinite ∧
      ((∀ t ∈ T, r x t) ∨ (∀ t ∈ T, ¬r x t)) := by
    have := Set.Infinite.exists_infinite_partition hx.2 (fun t => r x t)
    exact this.elim (fun h => ⟨_, Set.inter_subset_left, h, Or.inl fun t ht => ht.2⟩)
      fun h => ⟨_, Set.inter_subset_left, h, Or.inr fun t ht => ht.2⟩
  exact ⟨x, hx.1, T, fun t ht => hT.1 ht |>.1, hT.2.1, fun t ht => hT.1 ht |>.2, hT.2.2⟩

theorem ramsey_sequence (r : ℕ → ℕ → Prop) :
    ∃ (x : ℕ → ℕ) (S : ℕ → Set ℕ) (c : ℕ → Bool),
      StrictMono x ∧
      (∀ n, (S n).Infinite) ∧
      (∀ n, S (n + 1) ⊆ S n) ∧
      (∀ n, x n ∈ S n) ∧
      (∀ n, ∀ t ∈ S (n + 1), x n < t) ∧
      (∀ n, if c n then ∀ t ∈ S (n + 1), r (x n) t
                   else ∀ t ∈ S (n + 1), ¬r (x n) t) := by
  classical
  have h_step : ∀ S : Set ℕ, S.Infinite → ∃ x ∈ S, ∃ T ⊆ S, T.Infinite ∧
      (∀ t ∈ T, x < t) ∧ ((∀ t ∈ T, r x t) ∨ (∀ t ∈ T, ¬r x t)) := by
    exact fun S hS => ramsey_step S hS r
  choose! x hx T hT hT' hT'' hT''' using h_step
  have h_seq : ∃ (S : ℕ → Set ℕ), S 0 = Set.univ ∧ (∀ n, (S n).Infinite) ∧
      (∀ n, S (n + 1) = T (S n)) := by
    use fun n => Nat.recOn n Set.univ fun n ih => T ih
    exact ⟨rfl, fun n => Nat.recOn n Set.infinite_univ fun n ih => hT' _ ih, fun n => rfl⟩
  obtain ⟨S, hS₀, hS₁, hS₂⟩ := h_seq
  use fun n => x (S n), S, fun n => if (∀ t ∈ S (n + 1), r (x (S n)) t) then true else false
  refine ⟨strictMono_nat_of_lt_succ ?_, hS₁, ?_, ?_, ?_, ?_⟩
  · grind
  · aesop
  · exact fun n => hx _ (hS₁ n)
  · grind
  · grind

theorem exists_monochromatic_subsequence (c : ℕ → Bool) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ b : Bool, ∀ n, c (f n) = b := by
  classical
  by_contra h_contra
  obtain ⟨b, hb⟩ : ∃ b : Bool, Set.Infinite {n : ℕ | c n = b} := by
    by_cases h_finite : ∀ b : Bool, Set.Finite {n : ℕ | c n = b}
    · exact absurd (Set.Finite.subset (Set.Finite.union (h_finite Bool.true)
        (h_finite Bool.false)) fun x hx => by cases h : c x <;> aesop) Set.infinite_univ
    · push Not at h_finite
      exact h_finite
  exact h_contra ⟨fun n => Nat.recOn n (Nat.find hb.nonempty)
    fun n ih => Nat.find (hb.exists_gt ih),
    strictMono_nat_of_lt_succ fun n => Nat.find_spec (hb.exists_gt _) |>.2,
    b, fun n => Nat.recOn n (Nat.find_spec hb.nonempty) fun n _ =>
      Nat.find_spec (hb.exists_gt _) |>.1⟩

theorem ramsey_infinite_pairs (r : ℕ → ℕ → Prop) (hr : Std.Symm r) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∀ i j, i ≠ j → r (f i) (f j)) ∨ (∀ i j, i ≠ j → ¬r (f i) (f j))) := by
  let : Std.Symm r := hr
  obtain ⟨x, S, c, hx_mono, hS_inf, hS_sub, hx_mem, hx_lt, hc⟩ := ramsey_sequence r
  obtain ⟨f, hf_mono, b, hb⟩ := exists_monochromatic_subsequence c
  refine ⟨fun n => x (f n), hx_mono.comp hf_mono, ?_⟩

  by_cases hb_true : b = true
  ·
    have h_subset : ∀ i j, i < j → S (f j) ⊆ S (f i + 1) := by
      exact fun i j hij =>
        Set.Subset.trans
          (show S (f j) ⊆ S (f i + 1) from
            Nat.le_induction (by tauto) (fun k hk IH => by tauto) _
              (show f j ≥ f i + 1 from Nat.succ_le_of_lt (hf_mono hij)))
          (by tauto)
    left
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi : ∀ t ∈ S (f i + 1), r (x (f i)) t := by
        simpa [hb i, hb_true] using hc (f i)
      exact hi (x (f j))
        (Set.mem_of_subset_of_mem (h_subset i j hlt) (hx_mem _))
    · have hj : ∀ t ∈ S (f j + 1), r (x (f j)) t := by
        simpa [hb j, hb_true] using hc (f j)
      exact (Std.Symm.iff (r := r) (x (f i)) (x (f j))).2 <| hj (x (f i))
        (Set.mem_of_subset_of_mem (h_subset j i hgt) (hx_mem _))
  · refine Or.inr ?_
    have hb_false : b = false := by
      cases b
      · rfl
      · contradiction
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hi : ∀ t ∈ S (f i + 1), ¬r (x (f i)) t := by
        simpa [hb i, hb_false] using hc (f i)
      refine hi (x (f j)) ?_
      exact Set.mem_of_subset_of_mem
        (show S (f j) ⊆ S (f i + 1) from
          Nat.le_induction (by tauto) (fun k hk ih ↦ by tauto) _
            (show f j ≥ f i + 1 from Nat.succ_le_of_lt (hf_mono hlt)))
        (hx_mem _)
    · have hj : ∀ t ∈ S (f j + 1), ¬r (x (f j)) t := by
        simpa [hb j, hb_false] using hc (f j)
      intro h
      exact hj (x (f i))
        (Set.mem_of_subset_of_mem
          (show S (f i) ⊆ S (f j + 1) from
            Nat.le_induction (by tauto) (fun k hk ih ↦ by tauto) _
              (show f i ≥ f j + 1 from Nat.succ_le_of_lt (hf_mono hgt)))
          (hx_mem _))
        ((Std.Symm.iff (r := r) (x (f i)) (x (f j))).1 h)

variable {G : Type*} [Group G]

def _root_.Set.PairwiseNonCommuting (S : Set G) : Prop :=
  S.Pairwise fun x y => x * y ≠ y * x

def IsPEGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.PairwiseNonCommuting → S.Finite

def IsFCGroup (G : Type*) [Group G] : Prop :=
  ∀ g : G, (Subgroup.centralizer {g}).FiniteIndex

def IsFIZGroup (G : Type*) [Group G] : Prop :=
  (Subgroup.center G).FiniteIndex

theorem IsFIZGroup.isFCGroup (h : IsFIZGroup G) : IsFCGroup G := by
  intro g
  have : (Subgroup.center G).FiniteIndex := h
  exact Subgroup.finiteIndex_of_le (Subgroup.center_le_centralizer _)

theorem IsPEGroup.isFCGroup (h : IsPEGroup G) : IsFCGroup G := by
  classical
  have h_ramsey : ∀ (r : ℕ → ℕ → Prop), Std.Symm r → ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∀ i j, i ≠ j → r (f i) (f j)) ∨ (∀ i j, i ≠ j → ¬r (f i) (f j))) := by
    exact ramsey_infinite_pairs
  intro g
  by_contra h_not_finite_index
  have h_infinite_conjugates : Set.Infinite {g' : G | ∃ u : G, u⁻¹ * g * u = g'} := by
    contrapose! h_not_finite_index
    have h_finite_index :
        (Subgroup.centralizer {g}).index = Nat.card (MulAction.orbit (ConjAct G) g) := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) g)]
      congr
      ext
      simp +decide [Subgroup.mem_centralizer_iff]
      simp +decide [MulAction.stabilizer]
      simp +decide [MulAction.stabilizerSubmonoid, ConjAct.smul_def]
      simp +decide [mul_inv_eq_iff_eq_mul]
      exact comm
    have h_finite_orbit : Set.Finite (MulAction.orbit (ConjAct G) g) := by
      convert h_not_finite_index using 1
      ext
      simp [MulAction.orbit]
      simp +decide [ConjAct.smul_def, mul_assoc]
      exact ⟨
        fun ⟨ y, hy ⟩ =>
          ⟨(ConjAct.ofConjAct y)⁻¹, by simpa [mul_assoc] using hy⟩,
        fun ⟨ y, hy ⟩ =>
          ⟨ConjAct.toConjAct y⁻¹,
            by simpa [ConjAct.ofConjAct_toConjAct, mul_assoc] using hy⟩ ⟩
    have h_finite_orbit : Nat.card (MulAction.orbit (ConjAct G) g) ≠ 0 := by
      simp +decide only [Nat.card_coe_set_eq, ne_eq]
      rw [@Set.ncard_eq_zero]
      · exact Set.Nonempty.ne_empty ⟨_, MulAction.mem_orbit_self _⟩
      · exact h_finite_orbit
    exact ⟨ by aesop ⟩

  obtain ⟨f, hf_inj⟩ : ∃ f : ℕ → G, Function.Injective f ∧
      ∀ i j, i ≠ j → (f i)⁻¹ * g * (f i) ≠ (f j)⁻¹ * g * (f j) := by
    have h_infinite_conjugates : ∃ f : ℕ → G, Function.Injective f ∧
        ∀ i, (f i)⁻¹ * g * (f i) ∈ {g' : G | ∃ u : G, u⁻¹ * g * u = g'} ∧
        ∀ i j, i ≠ j → (f i)⁻¹ * g * (f i) ≠ (f j)⁻¹ * g * (f j) := by
      have h_infinite_conjugates :
          Set.Infinite (Set.image (fun u : G => u⁻¹ * g * u) Set.univ) := by
        aesop
      have := h_infinite_conjugates.natEmbedding
      choose f hf using fun i => this i |>.2
      refine ⟨f, ?_, ?_⟩
      · simp_all +decide [Function.Injective]
        grind
      · exact fun i =>
          ⟨⟨f i, rfl⟩, fun i j hij h =>
            hij <| this.injective <| Subtype.ext (by
              calc
                (this i : G) = (f i)⁻¹ * g * f i := (hf i).2.symm
                _ = (f j)⁻¹ * g * f j := h
                _ = (this j : G) := (hf j).2)⟩
    exact ⟨ h_infinite_conjugates.choose, h_infinite_conjugates.choose_spec.1,
      fun i j hij => h_infinite_conjugates.choose_spec.2 i |>.2 i j hij ⟩

  obtain ⟨f', hf'_mono, hf'_comm⟩ : ∃ f' : ℕ → ℕ, StrictMono f' ∧
      ((∀ i j, i ≠ j → (f (f' i)) * (f (f' j)) = (f (f' j)) * (f (f' i))) ∨
        (∀ i j, i ≠ j → ¬((f (f' i)) * (f (f' j)) = (f (f' j)) * (f (f' i))))) := by
    convert h_ramsey ( fun i j => f i * f j = f j * f i ) ( by
      exact ⟨fun _ _ h => h.symm⟩ ) using 1
  rcases hf'_comm with hf'_comm | hf'_comm
  · have h_infinite_noncommuting : Set.Infinite {x : G | ∃ i : ℕ, x = g * (f (f' i))}
        ∧ Set.Pairwise {x : G | ∃ i : ℕ, x = g * (f (f' i))} (fun x y => x * y ≠ y * x) := by
      refine ⟨?_, ?_⟩
      · exact Set.infinite_of_injective_forall_mem
          (fun i j hij => hf'_mono.injective (hf_inj.1 (by simpa using hij)))
          fun i => ⟨i, rfl⟩
      · rintro x ⟨ i, rfl ⟩ y ⟨ j, rfl ⟩ hij
        intro hmul
        have hijnat : i ≠ j := by
          intro hEq
          exact hij (by rw [hEq])
        have hcancel : f (f' i) * g * f (f' j) = f (f' j) * g * f (f' i) := by
          have hmul' : g * (f (f' i) * g * f (f' j)) =
              g * (f (f' j) * g * f (f' i)) := by
            simpa [mul_assoc] using hmul
          exact mul_left_cancel hmul'
        have hf'ne : f' i ≠ f' j := fun h => hijnat (hf'_mono.injective h)
        exact hf_inj.2 (f' i) (f' j) hf'ne
          (conjugate_eq_of_commuting_mul g (f (f' i)) (f (f' j)) (hf'_comm i j hijnat) hcancel)
    exact h_infinite_noncommuting.1 ( h _ h_infinite_noncommuting.2 )
  · have := h ( Set.range ( fun i => f ( f' i ) ) ) ?_
    · exact this.not_infinite <|
        Set.infinite_range_of_injective <| hf_inj.1.comp hf'_mono.injective
    · exact fun x hx y hy hxy => by
        obtain ⟨ i, rfl ⟩ := hx
        obtain ⟨ j, rfl ⟩ := hy
        exact hf'_comm i j (by
          rintro rfl
          exact hxy rfl)

theorem IsFCGroup.isFIZGroup_of_abelian_finite_index (hFC : IsFCGroup G)
    (A : Subgroup G) (hA : A.FiniteIndex) (hAb : ∀ a b : A, a * b = b * a) :
    IsFIZGroup G := by
  classical

  obtain ⟨g_set, hg_set⟩ : ∃ g_set : Finset G, ∀ g : G, ∃ g' ∈ g_set, ∃ a ∈ A, g = g' * a := by
    obtain ⟨g_set, hg_set⟩ :
        ∃ g_set : Set G, g_set.Finite ∧ ∀ g : G, ∃ g' ∈ g_set, g'⁻¹ * g ∈ A := by
      refine ⟨Set.range (fun g : G ⧸ A => Quotient.out g), Set.finite_range _, ?_⟩
      intro g
      simp +decide [← QuotientGroup.eq]
    exact ⟨ hg_set.1.toFinset, fun g => by
      obtain ⟨ g', hg', hg'' ⟩ := hg_set.2 g
      exact ⟨g', hg_set.1.mem_toFinset.2 hg', g'⁻¹ * g, hg'', by group⟩ ⟩
  have h_center : Subgroup.centralizer (g_set : Set G) ⊓ A ≤ Subgroup.center G := by
    intro x hx
    simp [Subgroup.mem_center_iff] at hx ⊢
    intro g
    obtain ⟨ g', hg', a, ha, rfl ⟩ := hg_set g
    simp_all +decide [Subgroup.mem_centralizer_iff, mul_assoc]
    simp +decide only [← mul_assoc, hx.1 g' hg']
  have h_center_finite_index : (Subgroup.centralizer (g_set : Set G)).FiniteIndex := by
    have h_center_finite_index : (⨅ g ∈ g_set, Subgroup.centralizer {g}).FiniteIndex := by
      exact Subgroup.finiteIndex_iInf' (fun i => Subgroup.centralizer {i}) fun i a => hFC i
    convert h_center_finite_index using 1
    ext x
    simp [Subgroup.mem_centralizer_iff]
  exact Subgroup.finiteIndex_of_le h_center

theorem fc_not_fiz_no_abelian_finite_index (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G)
    (A : Subgroup G) (hA : A.FiniteIndex) : ∃ a b : A, a * b ≠ b * a := by
  by_contra h
  push Not at h
  exact hnFIZ (hFC.isFIZGroup_of_abelian_finite_index A hA h)

theorem IsFCGroup.centralizer_finiteIndex (hFC : IsFCGroup G) (S : Finset G) :
    (Subgroup.centralizer (S : Set G)).FiniteIndex := by
  have : Subgroup.centralizer (S : Set G) = ⨅ s ∈ S, Subgroup.centralizer ({s} : Set G) := by
    ext
    simp [Subgroup.mem_centralizer_iff]
  rw [this]
  exact Subgroup.finiteIndex_iInf' _ (fun g _ => hFC g)

theorem commute_list_prod (x : G) (l : List G)
    (hcomm : ∀ y ∈ l, x * y = y * x) :
    x * l.prod = l.prod * x := by
  induction l with
  | nil =>
      simp
  | cons y l ih =>
      simp_all +decide [mul_assoc]
      grind

theorem noncommute_prod_of_single {n : ℕ} (a : G) (b : Fin n → G) (i : Fin n)
    (hcomm : ∀ j : Fin n, j ≠ i → a * b j = b j * a)
    (hnoncomm : a * b i ≠ b i * a)
    (hbb : ∀ j k : Fin n, b j * b k = b k * b j) :
    a * (List.ofFn b).prod ≠ (List.ofFn b).prod * a := by
  induction n with
  | zero =>
      exact Fin.elim0 i
  | succ n ih =>
    by_cases hi : i = 0
    · simp_all +decide [← mul_assoc]
      intro h

      have h_comm : a * b 0 * (List.ofFn fun i => b i.succ).prod
          = b 0 * a * (List.ofFn fun i => b i.succ).prod := by
        rw [h, mul_assoc]
        rw [mul_assoc, commute_list_prod]
        simp +decide [List.mem_ofFn, hcomm]
      exact hnoncomm (by simpa using h_comm)
    · contrapose! ih
      refine ⟨fun j => b j.succ, Fin.pred i hi, ?_, ?_, ?_, ?_⟩
      all_goals simp_all +decide [List.ofFn_succ]
      · grind
      · simp_all +decide [← mul_assoc]
        simp_all +decide [mul_assoc, hcomm 0 (ne_of_lt (Fin.pos_iff_ne_zero.mpr hi))]

private noncomputable def fgAux (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G) :
    ℕ → G × G :=
  letI := Classical.decEq G
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    let prev_f : Fin n → G := fun k => (ih k k.isLt).1
    let prev_g : Fin n → G := fun k => (ih k k.isLt).2
    let S : Finset G := Finset.univ.image prev_f ∪ Finset.univ.image prev_g
    let hC : (Subgroup.centralizer (S : Set G)).FiniteIndex := hFC.centralizer_finiteIndex S
    let hex := fc_not_fiz_no_abelian_finite_index hFC hnFIZ _ hC
    let α : G := hex.choose.1
    let β : G := hex.choose_spec.choose.1
    (α * (List.ofFn prev_g).prod, β)

private theorem fgAux_unfold (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G) (n : ℕ) :
    fgAux hFC hnFIZ n =
      letI := Classical.decEq G
      let prev_f : Fin n → G := fun k => (fgAux hFC hnFIZ k).1
      let prev_g : Fin n → G := fun k => (fgAux hFC hnFIZ k).2
      let S : Finset G := Finset.univ.image prev_f ∪ Finset.univ.image prev_g
      let hC := hFC.centralizer_finiteIndex S
      let hex := fc_not_fiz_no_abelian_finite_index hFC hnFIZ _ hC
      let α : G := hex.choose.1
      let β : G := hex.choose_spec.choose.1
      (α * (List.ofFn prev_g).prod, β) := by
  classical
  unfold fgAux
  rw [WellFounded.fix_eq]

private theorem fgAux_alpha_beta_props (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G) (n : ℕ) :
    letI := Classical.decEq G
    let S := Finset.univ.image (fun k : Fin n => (fgAux hFC hnFIZ k).1) ∪
             Finset.univ.image (fun k : Fin n => (fgAux hFC hnFIZ k).2)
    let hC := hFC.centralizer_finiteIndex S
    let hex := fc_not_fiz_no_abelian_finite_index hFC hnFIZ _ hC
    let α := hex.choose.1
    let β := hex.choose_spec.choose.1
    (fgAux hFC hnFIZ n).1 = α * (List.ofFn (fun k : Fin n => (fgAux hFC hnFIZ k).2)).prod ∧
    (fgAux hFC hnFIZ n).2 = β ∧
    (∀ x ∈ (S : Set G), α * x = x * α) ∧
    (∀ x ∈ (S : Set G), β * x = x * β) ∧
    α * β ≠ β * α := by
  classical
  dsimp
  constructor
  · rw [fgAux_unfold]
  constructor
  · convert congr_arg Prod.snd (fgAux_unfold hFC hnFIZ n) using 1
  constructor
  · intro x hx
    grind +suggestions
  constructor
  · intro x hx
    have := Subgroup.mem_centralizer_iff.mp ( Classical.choose_spec
      ( fc_not_fiz_no_abelian_finite_index hFC hnFIZ _ ( hFC.centralizer_finiteIndex
        ( Finset.image ( fun k : Fin n => ( fgAux hFC hnFIZ k ).1 ) Finset.univ ∪ Finset.image
          ( fun k : Fin n => ( fgAux hFC hnFIZ k ).2 ) Finset.univ ) ) ) ).choose.2 x
    exact this hx ▸ rfl
  · convert ( fc_not_fiz_no_abelian_finite_index hFC hnFIZ _ ( hFC.centralizer_finiteIndex _ )
      ).choose_spec.choose_spec
    swap
    · exact Finset.univ.image ( fun k : Fin n => ( fgAux hFC hnFIZ k ).1 ) ∪
        Finset.univ.image ( fun k : Fin n => ( fgAux hFC hnFIZ k ).2 )
    · simp +decide [ Subtype.ext_iff ]

private noncomputable def seqF (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G) (n : ℕ) : G :=
  (fgAux hFC hnFIZ n).1

private noncomputable def seqG (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G) (n : ℕ) : G :=
  (fgAux hFC hnFIZ n).2

private theorem seqG_commute (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G)
    (i j : ℕ) : seqG hFC hnFIZ i * seqG hFC hnFIZ j = seqG hFC hnFIZ j * seqG hFC hnFIZ i := by
  classical

  have h_centralizer : ∀ i, seqG hFC hnFIZ i ∈ Subgroup.centralizer (Set.range
      (fun k : Fin i => seqF hFC hnFIZ k) ∪ Set.range
        (fun k : Fin i => seqG hFC hnFIZ k)) := by
    intro i
    have hprops := fgAux_alpha_beta_props hFC hnFIZ i
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have hx' :
        x ∈ (Finset.univ.image (fun k : Fin i => (fgAux hFC hnFIZ k).1) ∪
          Finset.univ.image (fun k : Fin i => (fgAux hFC hnFIZ k).2) : Finset G) := by
      rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Finset.mem_union.mpr <| Or.inl <| by
          change (fgAux hFC hnFIZ k).1 ∈
            Finset.univ.image (fun k : Fin i => (fgAux hFC hnFIZ k).1)
          exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      · exact Finset.mem_union.mpr <| Or.inr <| by
          change (fgAux hFC hnFIZ k).2 ∈
            Finset.univ.image (fun k : Fin i => (fgAux hFC hnFIZ k).2)
          exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    simpa [seqG, hprops.2.1] using (hprops.2.2.2.1 x hx').symm
  rcases lt_trichotomy i j with ( hij | rfl | hij ) <;>
    simp_all +decide [ Subgroup.mem_centralizer_iff ]
  · exact h_centralizer j _ ( Or.inr ⟨ ⟨ i, hij ⟩, rfl ⟩ ) ▸ rfl
  · rw [ ← h_centralizer _ _ ( Or.inr ⟨ ⟨ j, hij ⟩, rfl ⟩ ) ]

private theorem seqF_commutes_seqG (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G)
    (i j : ℕ) (hij : i ≠ j) :
    seqF hFC hnFIZ i * seqG hFC hnFIZ j = seqG hFC hnFIZ j * seqF hFC hnFIZ i := by
  classical
  by_cases h_cases : i < j
  · have hprops := fgAux_alpha_beta_props hFC hnFIZ j
    have hmem :
        seqF hFC hnFIZ i ∈
          (Finset.univ.image (fun k : Fin j => (fgAux hFC hnFIZ k).1) ∪
            Finset.univ.image (fun k : Fin j => (fgAux hFC hnFIZ k).2) : Finset G) := by
      exact Finset.mem_union.mpr <| Or.inl <| by
        change (fgAux hFC hnFIZ (⟨i, h_cases⟩ : Fin j)).1 ∈
          Finset.univ.image (fun k : Fin j => (fgAux hFC hnFIZ k).1)
        exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, h_cases⟩ : Fin j))
    have hcomm :=
      hprops.2.2.2.1 (seqF hFC hnFIZ i) hmem
    simpa [seqF, seqG, hprops.2.1] using hcomm.symm
  · have := fgAux_alpha_beta_props hFC hnFIZ i
    simp +zetaDelta at this
    simp only [seqF, seqG]
    rw [this.1]
    rw [ ← mul_assoc, ← this.2.2.1 _ ( Or.inr ⟨ ⟨ j, by omega ⟩, rfl ⟩ ), mul_assoc ]
    rw [ ← commute_list_prod ]
    · rw [ mul_assoc ]
    · intro y hy
      rw [List.mem_ofFn] at hy
      obtain ⟨k, rfl⟩ := hy
      exact seqG_commute hFC hnFIZ _ _

private theorem seqF_noncommutes_seqG (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G)
    (i : ℕ) : seqF hFC hnFIZ i * seqG hFC hnFIZ i ≠ seqG hFC hnFIZ i * seqF hFC hnFIZ i := by
  classical
  have := fgAux_alpha_beta_props hFC hnFIZ i
  simp +zetaDelta at *
  contrapose! this
  intro h1 h2 h3 h4
  convert
      congr_arg
        (fun x => x * (List.ofFn fun k : Fin i => (fgAux hFC hnFIZ k).2).prod⁻¹)
        this using
      1 <;> simp +decide [ mul_assoc ]
  · unfold seqF seqG
    simp +decide [ h1, h2, mul_assoc ]
    rw [ ← mul_assoc, eq_comm ]
    rw [ mul_inv_eq_iff_eq_mul ]
    rw [ commute_list_prod ]
    simp +decide [ List.mem_ofFn ]
    exact fun a => h4 _ ( Or.inr ⟨ a, rfl ⟩ )
  · simp +decide [ ← mul_assoc, ← h2, seqF, seqG ]
    simp +decide [ h1, h2, mul_assoc ]

private theorem seqF_noncommute (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G)
    (i j : ℕ) (hij : i ≠ j) :
    seqF hFC hnFIZ i * seqF hFC hnFIZ j ≠ seqF hFC hnFIZ j * seqF hFC hnFIZ i := by
  classical

  suffices h_wlog : ∀ {i j : ℕ}, i < j → seqF hFC hnFIZ i * seqF hFC hnFIZ j
      ≠ seqF hFC hnFIZ j * seqF hFC hnFIZ i by
    cases lt_or_gt_of_ne hij <;> tauto
  intro i j hij

  obtain ⟨α_j, prod_j, hα_j, hprod_j⟩ : ∃ α_j prod_j : G, seqF hFC hnFIZ j = α_j * prod_j ∧
      (∀ x ∈ (Finset.univ.image (fun k : Fin j => seqF hFC hnFIZ k) ∪
        Finset.univ.image (fun k : Fin j => seqG hFC hnFIZ k) : Set G), α_j * x = x * α_j) ∧
      prod_j = (List.ofFn (fun k : Fin j => seqG hFC hnFIZ k)).prod := by
    have := fgAux_alpha_beta_props hFC hnFIZ j
    refine ⟨_, _, this.1, ?_, rfl⟩
    intro x hx
    exact this.2.2.1 x (by simpa [seqF, seqG] using hx)

  have h_noncommute : seqF hFC hnFIZ i * prod_j ≠ prod_j * seqF hFC hnFIZ i := by
    convert noncommute_prod_of_single ( seqF hFC hnFIZ i )
      ( fun k : Fin j => seqG hFC hnFIZ k ) ⟨ i, hij ⟩ _ _ _ using 1
    · rw [ hprod_j.2 ]
    · rw [ hprod_j.2 ]
    · exact fun k hk =>
        seqF_commutes_seqG hFC hnFIZ i k (by simpa [Fin.ext_iff] using Ne.symm hk)
    · exact seqF_noncommutes_seqG hFC hnFIZ i
    · exact fun i j => seqG_commute hFC hnFIZ _ _
  simp_all +decide [ mul_assoc ]
  simp_all +decide [ ← mul_assoc, ← hprod_j.1 _ ( Or.inl ⟨ ⟨ i, hij ⟩, rfl ⟩ ) ]
  simp_all +decide [ mul_assoc ]

theorem exists_infinite_noncommuting_seq (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G) :
    ∃ f : ℕ → G, Function.Injective f ∧ ∀ i j, i ≠ j → f i * f j ≠ f j * f i := by
  refine ⟨seqF hFC hnFIZ, ?_, seqF_noncommute hFC hnFIZ⟩
  intro i j heq
  by_contra hij
  exact seqF_noncommute hFC hnFIZ i j hij (by rw [heq])

theorem fc_not_fiz_not_pe (hFC : IsFCGroup G) (hnFIZ : ¬IsFIZGroup G) : ¬IsPEGroup G := by
  obtain ⟨f, hf_inj, hf_comm⟩ := exists_infinite_noncommuting_seq hFC hnFIZ
  intro hPE
  exact (Set.infinite_range_of_injective hf_inj) (hPE _ (fun x hx y hy hxy => by
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hf_comm i j (fun h => hxy (h ▸ rfl))))

theorem IsFIZGroup.isPEGroup (h : IsFIZGroup G) : IsPEGroup G := by
  classical

  intros S hS
  have h_finite_quotient : Set.Finite (S.image (QuotientGroup.mk' (Subgroup.center G))) := by

    have h_quotient_finite : Finite (G ⧸ Subgroup.center G) :=
      Subgroup.finiteIndex_iff_finite_quotient.mp h
    exact Set.toFinite _
  generalize_proofs at *
  convert h_finite_quotient.of_finite_image _
  intro x hx y hy
  have := hS hx hy
  simp_all +decide [ QuotientGroup.eq, Subgroup.mem_center_iff ]
  intro h
  specialize h x
  simp_all +decide [ mul_assoc, eq_inv_mul_iff_mul_eq ]

theorem pe_iff_fiz : IsPEGroup G ↔ IsFIZGroup G := by
  constructor
  · intro hPE
    by_contra hnFIZ
    exact fc_not_fiz_not_pe hPE.isFCGroup hnFIZ hPE
  · exact IsFIZGroup.isPEGroup

theorem erdos_1098 (G : Type*) [Group G]
    (h : ∀ S : Set G, S.PairwiseNonCommuting → S.Finite) :
    ∃ n : ℕ, ∀ S : Finset G,
      (↑S : Set G).PairwiseNonCommuting → S.card ≤ n := by
  have h_finite_index : (Subgroup.center G).FiniteIndex := by
    convert pe_iff_fiz.symm
    exact Iff.symm (iff_true_right h)

  use Nat.card (G ⧸ Subgroup.center G)
  intro S hS
  have h_quotient :
      Function.Injective
        (fun x : S => QuotientGroup.mk x.val : S → G ⧸ Subgroup.center G) := by
    intro x y hxy
    have := hS x.2 y.2
    simp_all +decide [ QuotientGroup.eq ]
    simp_all +decide [ Subgroup.mem_center_iff, mul_assoc ]
    exact Classical.not_not.1 fun h => this h <| by
      have := hxy x
      simp_all +decide [ eq_inv_mul_iff_mul_eq ]
  have h_card_quotient : Nat.card (Set.range
      (fun x : S => QuotientGroup.mk x.val : S → G ⧸ Subgroup.center G))
      ≤ Nat.card (G ⧸ Subgroup.center G) := by
    apply_rules [ Nat.card_le_card_of_injective ]
    swap
    exacts [
      fun x => x,
      by
        rintro ⟨ x, hx ⟩ ⟨ y, hy ⟩ hxy
        exact Subtype.ext hxy
    ]
  rw [ Nat.card_range_of_injective ] at h_card_quotient <;> aesop

end Erdos1098

alias _root_.Erdos1098.erdos1098 := _root_.Erdos1098.erdos_1098

-- module ErdosProblems.Erdos117.FiniteReduction

universe u

namespace Erdos117

open scoped commutatorElement

variable {G : Type u} [Group G]

theorem exists_finiteIndex_without_torsion (A : Type*) [CommGroup A] [Group.FG A] :
    ∃ K : Subgroup A, K.FiniteIndex ∧ ∀ x ∈ K, IsOfFinOrder x → x = 1 := by
  obtain ⟨ι, j, _, _, p, hp, e, ⟨f⟩⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  let T := (i : ι) → Multiplicative (ZMod (p i ^ e i))
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let q : A →* T := (MonoidHom.snd (j → Multiplicative ℤ) T).comp f.toMonoidHom
  refine ⟨q.ker, inferInstance, ?_⟩
  intro x hx hfin
  have hfirst : (f x).1 = 1 :=
    (((MonoidHom.fst (j → Multiplicative ℤ) T).comp f.toMonoidHom).isOfFinOrder hfin).eq_one'
  apply f.injective
  rw [map_one]
  exact Prod.ext hfirst (show (f x).2 = 1 from hx)

theorem commutator_mul_center_left (z x y : G) (hz : z ∈ Subgroup.center G) :
    ⁅z * x, y⁆ = ⁅x, y⁆ := by
  have hzy : Commute z y := (Subgroup.mem_center_iff.mp hz y).symm
  have hzc : Commute z ⁅x, y⁆ := (Subgroup.mem_center_iff.mp hz _).symm
  rw [commutatorElement_mul_left_eq_conj_mul,
    commutatorElement_eq_one_iff_mul_comm.mpr hzy.eq, mul_one, hzc.mul_inv_cancel]

theorem commutator_eq_of_center_quotient_eq {x x' y : G}
    (h : (x : G ⧸ Subgroup.center G) = x') : ⁅x, y⁆ = ⁅x', y⁆ := by
  have hz := QuotientGroup.eq_iff_div_mem.mp h
  simpa only [div_mul_cancel] using commutator_mul_center_left (x / x') x' y hz

theorem finite_commutatorSet_of_finiteIndex_center [(Subgroup.center G).FiniteIndex] :
    Finite (commutatorSet G) := by
  let Q := G ⧸ Subgroup.center G
  let f : Q × Q → commutatorSet G := fun q =>
    ⟨⁅q.1.out, q.2.out⁆, commutator_mem_commutatorSet _ _⟩
  apply Finite.of_surjective f
  intro c
  obtain ⟨x, y, hxy⟩ := mem_commutatorSet_iff.mp c.2
  refine ⟨((x : Q), (y : Q)), Subtype.ext ?_⟩
  dsimp [f]
  rw [commutator_eq_of_center_quotient_eq (Quotient.out_eq' (x : Q))]
  rw [← inv_inj, commutatorElement_inv]
  rw [commutator_eq_of_center_quotient_eq (Quotient.out_eq' (y : Q))]
  simpa only [commutatorElement_inv] using congrArg Inv.inv hxy

theorem exists_finite_commutation_quotient [Group.FG G]
    [(Subgroup.center G).FiniteIndex] :
    ∃ N : Subgroup G, ∃ _ : N.Normal, N.FiniteIndex ∧
      ∀ x y : G, Commute (QuotientGroup.mk' N x) (QuotientGroup.mk' N y) ↔ Commute x y := by
  let Z := Subgroup.center G
  let : CommGroup Z := { (inferInstance : Group Z) with mul_comm := mul_comm' }
  obtain ⟨K, hK, hKfree⟩ := exists_finiteIndex_without_torsion Z
  let N := K.map Z.subtype
  have hNZ : N ≤ Z := Subgroup.map_le_range _ _ |>.trans_eq Z.range_subtype
  have hN : N.Normal := ⟨fun x hx g => by
    have hcomm : Commute g x := Subgroup.mem_center_iff.mp (hNZ hx) g
    simpa only [hcomm.mul_inv_cancel] using hx⟩
  have hNindex : N.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hK.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hNfree : ∀ x ∈ N, IsOfFinOrder x → x = 1 := by
    intro x hx hfin
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
    have hzfin : IsOfFinOrder z := Z.subtype_injective.isOfFinOrder_iff.mp hfin
    exact congrArg Subtype.val (hKfree z hz hzfin)
  have : Finite (commutatorSet G) := finite_commutatorSet_of_finiteIndex_center
  refine ⟨N, hN, hNindex, fun x y => ⟨?_, fun h => h.map (QuotientGroup.mk' N)⟩⟩
  intro hxy
  have hcN : ⁅x, y⁆ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact (map_commutatorElement (QuotientGroup.mk' N) x y).trans hxy.commutator_eq
  have hcD : ⁅x, y⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hcfin : IsOfFinOrder ⁅x, y⁆ :=
    (commutator G).subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨⁅x, y⁆, hcD⟩)
  exact commutatorElement_eq_one_iff_commute.mp (hNfree _ hcN hcfin)

theorem commutator_eq_of_center_quotient_eq₂ {x x' y y' : G}
    (hx : (x : G ⧸ Subgroup.center G) = x')
    (hy : (y : G ⧸ Subgroup.center G) = y') : ⁅x, y⁆ = ⁅x', y'⁆ := by
  rw [commutator_eq_of_center_quotient_eq hx]
  simpa only [commutatorElement_inv] using
    congrArg Inv.inv (commutator_eq_of_center_quotient_eq (y := x') hy)

theorem hasAbelianCover_centerIndex [(Subgroup.center G).FiniteIndex] :
    HasAbelianCover G (Subgroup.center G).index := by
  let Q := G ⧸ Subgroup.center G
  let := Fintype.ofFinite Q
  let e : Q ≃ Fin (Subgroup.center G).index :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  apply (hasAbelianCover_iff_coloring _).mpr
  refine ⟨fun x => e (x : Q), fun x y hxy => ?_⟩
  have hq : (x : Q) = y := e.injective hxy
  apply commutatorElement_eq_one_iff_commute.mp
  rw [commutator_eq_of_center_quotient_eq hq]
  exact (Commute.refl y).commutator_eq

theorem exists_fg_commutation_subgroup [(Subgroup.center G).FiniteIndex] :
    ∃ K : Subgroup G, Group.FG K ∧ (Subgroup.center K).FiniteIndex ∧
      ∃ f : G → K, ∀ x y, Commute (f x) (f y) ↔ Commute x y := by
  classical
  let Q := G ⧸ Subgroup.center G
  let r : Q → G := Quotient.out
  let K := Subgroup.closure (Set.range r)
  have hZK : (Subgroup.center G).subgroupOf K ≤ Subgroup.center K := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext (Subgroup.mem_center_iff.mp hx y)
  have hKcenter : (Subgroup.center K).FiniteIndex := Subgroup.finiteIndex_of_le hZK
  let f : G → K := fun x => ⟨r (x : Q), Subgroup.subset_closure (Set.mem_range_self _)⟩
  refine ⟨K, inferInstance, hKcenter, f, ?_⟩
  intro x y
  rw [commute_iff_eq, Subtype.ext_iff]
  change Commute (r (x : Q)) (r (y : Q)) ↔ Commute x y
  rw [← commutatorElement_eq_one_iff_commute, ← commutatorElement_eq_one_iff_commute,
    commutator_eq_of_center_quotient_eq₂ (Quotient.out_eq' (x : Q))
      (Quotient.out_eq' (y : Q))]

theorem finiteIndex_center_of_noncommutingBound {n : ℕ} (hn : NoncommutingBound G n) :
    (Subgroup.center G).FiniteIndex := by
  apply Erdos1098.pe_iff_fiz.mp
  intro S hS
  by_contra hfin
  obtain ⟨s, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin (n + 1)
  have hs : (s : Set G).Pairwise (fun x y => ¬ Commute x y) := hS.mono hsub
  have hc := hn s hs
  omega

theorem finite_reduction {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ (H : Type u) (_ : Group H) (_ : Finite H),
      (∀ m, NoncommutingBound H m ↔ NoncommutingBound G m) ∧
      (∀ k, HasAbelianCover H k ↔ HasAbelianCover G k) := by
  have := finiteIndex_center_of_noncommutingBound hn
  obtain ⟨K, hKfg, hKcenter, f, hf⟩ := exists_fg_commutation_subgroup (G := G)
  obtain ⟨N, hN, hNindex, hq⟩ := exists_finite_commutation_quotient (G := K)
  let H := K ⧸ N
  let q : K →* H := QuotientGroup.mk' N
  have hqsurj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hsub : ∀ x y : K, Commute (x : G) (y : G) → Commute x y :=
    fun x y h => Subtype.ext h.eq
  refine ⟨H, inferInstance, inferInstance, ?_, ?_⟩
  · intro m
    constructor
    · intro h
      exact noncommutingBound_of_commute_reflecting f (fun x y h => (hf x y).mp h)
        (noncommutingBound_of_commute_reflecting q (fun x y h => (hq x y).mp h) h)
    · intro h
      exact noncommutingBound_of_surjective q hqsurj (fun x y h => h.map q)
        (noncommutingBound_of_commute_reflecting Subtype.val hsub h)
  · intro k
    constructor
    · intro h
      exact hasAbelianCover_of_commute_reflecting f (fun x y h => (hf x y).mp h)
        (hasAbelianCover_of_commute_reflecting q (fun x y h => (hq x y).mp h) h)
    · intro h
      exact hasAbelianCover_of_surjective q hqsurj (fun x y h => h.map q)
        (hasAbelianCover_of_commute_reflecting Subtype.val hsub h)

end Erdos117

-- module ErdosProblems.Erdos117.DerivedCentralizer

namespace Erdos117

open scoped commutatorElement

variable {G : Type*} [Group G]

end Erdos117

-- module ErdosProblems.Erdos117.FiniteCover

namespace Erdos117

open Finset

variable {α ι : Type*} [DecidableEq α]

theorem exists_half_cover (N : ι → Finset α) {B : ℕ} (hB : 0 < B)
    (hcover : ∀ Y : Finset α, ∃ i, Y.card ≤ B * (Y ∩ N i).card) (Y : Finset α) :
    ∃ s : Finset ι, s.card ≤ 2 * B ∧ 2 * (Y \ s.biUnion N).card ≤ Y.card := by
  classical
  have hstep : ∀ t : ℕ, ∃ s : Finset ι, s.card ≤ t ∧
      (2 * (Y \ s.biUnion N).card ≤ Y.card ∨
        2 * B * (Y \ s.biUnion N).card + t * Y.card ≤ 2 * B * Y.card) := by
    intro t
    induction t with
    | zero => exact ⟨∅, by simp, Or.inr (by simp)⟩
    | succ t ih =>
      obtain ⟨s, hs, hrest⟩ := ih
      by_cases hsmall : 2 * (Y \ s.biUnion N).card ≤ Y.card
      · exact ⟨s, hs.trans (Nat.le_succ _), Or.inl hsmall⟩
      have hbudget := hrest.resolve_left hsmall
      let R := Y \ s.biUnion N
      obtain ⟨i, hi⟩ := hcover R
      have hnew : Y \ (insert i s).biUnion N = R \ N i := by
        ext x
        simp only [mem_sdiff, mem_biUnion, mem_insert, forall_eq_or_imp, not_exists,
          not_and, R]
        tauto
      refine ⟨insert i s, (card_insert_le _ _).trans (Nat.succ_le_succ hs), Or.inr ?_⟩
      rw [hnew]
      have hcard := card_sdiff_add_card_inter R (N i)
      have hlarge : Y.card < 2 * R.card := Nat.lt_of_not_ge hsmall
      change 2 * B * R.card + t * Y.card ≤ 2 * B * Y.card at hbudget
      nlinarith
  obtain ⟨s, hs, hrest⟩ := hstep (2 * B)
  refine ⟨s, hs, ?_⟩
  rcases hrest with h | h
  · exact h
  · nlinarith

theorem exists_logarithmic_cover (N : ι → Finset α) {B : ℕ} (hB : 0 < B)
    (hcover : ∀ Y : Finset α, ∃ i, Y.card ≤ B * (Y ∩ N i).card) (Y : Finset α) :
    ∃ s : Finset ι, s.card ≤ 2 * B * (Nat.log 2 Y.card + 1) ∧ Y ⊆ s.biUnion N := by
  classical
  generalize hm : Y.card = m
  induction m using Nat.strong_induction_on generalizing Y with
  | h m ih =>
    by_cases hY : Y = ∅
    · subst Y
      exact ⟨∅, by simp, by simp⟩
    have hmpos : 0 < m := hm ▸ card_pos.mpr (nonempty_iff_ne_empty.mpr hY)
    obtain ⟨s, hs, hhalf⟩ := exists_half_cover N hB hcover Y
    let R := Y \ s.biUnion N
    have hRsmall : R.card < m := by dsimp [R]; omega
    by_cases hR : R = ∅
    · refine ⟨s, ?_, ?_⟩
      · nlinarith
      · exact sdiff_eq_empty_iff_subset.mp hR
    obtain ⟨t, ht, hcoverR⟩ := ih R.card hRsmall R rfl
    have hlog : Nat.log 2 R.card + 1 ≤ Nat.log 2 m := by
      rw [← Nat.log_mul_base (by decide : 1 < 2)
        (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hR))]
      apply Nat.log_mono_right
      dsimp [R]
      omega
    refine ⟨s ∪ t, ?_, ?_⟩
    · have hcard := card_union_le s t
      nlinarith
    · intro x hx
      by_cases hxs : x ∈ s.biUnion N
      · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxs
        exact mem_biUnion.mpr ⟨i, mem_union_left t hi, hxi⟩
      · have hxR : x ∈ R := mem_sdiff.mpr ⟨hx, hxs⟩
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hcoverR hxR)
        exact mem_biUnion.mpr ⟨i, mem_union_right s hi, hxi⟩

theorem exists_large_intersection [Fintype α] [Nonempty α] (N : α → Finset α)
    (hsymm : ∀ x y, x ∈ N y ↔ y ∈ N x) {B : ℕ}
    (hdegree : ∀ x, Fintype.card α ≤ B * (N x).card) (Y : Finset α) :
    ∃ x, Y.card ≤ B * (Y ∩ N x).card := by
  have haux (x : α) : (Y ∩ N x).card = ∑ y ∈ Y, if x ∈ N y then 1 else 0 := by
    rw [sum_boole]
    congr 1
    ext y
    simp only [mem_inter, mem_filter, hsymm]
  have hsum : ∑ x : α, (Y ∩ N x).card = ∑ y ∈ Y, (N y).card := by
    simp_rw [haux]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    simp
  by_contra h
  have hbad : ∀ x, B * (Y ∩ N x).card < Y.card := by simpa only [not_exists, not_le] using h
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset α)) univ_nonempty
    (fun x _ => hbad x)
  have hself : Fintype.card α * Y.card < Fintype.card α * Y.card := by
    calc
      Fintype.card α * Y.card = ∑ _y ∈ Y, Fintype.card α := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ Y, B * (N y).card := sum_le_sum (fun y _ => hdegree y)
      _ = B * ∑ y ∈ Y, (N y).card := (mul_sum _ _ _).symm
      _ = ∑ x : α, B * (Y ∩ N x).card := by rw [← mul_sum, hsum]
      _ < Fintype.card α * Y.card := by simpa using hlt
  exact (lt_irrefl _ hself)

omit [DecidableEq α] in

theorem exists_logarithmic_dominating_set [Fintype α] [Nonempty α]
    (N : α → Finset α) (hsymm : ∀ x y, x ∈ N y ↔ y ∈ N x)
    {B : ℕ} (hB : 0 < B) (hdegree : ∀ x, Fintype.card α ≤ B * (N x).card) :
    ∃ s : Finset α, s.card ≤ 2 * B * (Nat.log 2 (Fintype.card α) + 1) ∧
      ∀ x : α, ∃ y ∈ s, x ∈ N y := by
  classical
  obtain ⟨s, hs, hcov⟩ := exists_logarithmic_cover N hB
    (exists_large_intersection N hsymm hdegree) univ
  refine ⟨s, by simpa using hs, fun x => ?_⟩
  exact mem_biUnion.mp (hcov (mem_univ x))

end Erdos117

-- module ErdosProblems.Erdos117.TernaryClique

namespace Erdos117

def ternaryForm : LinearMap.BilinForm (ZMod 3) (Fin 6 → ZMod 3) where
  toFun x :=
    { toFun := fun y => x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2 +
        x 4 * y 5 - x 5 * y 4
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (x 0 + y 0) * z 1 - (x 1 + y 1) * z 0 + (x 2 + y 2) * z 3 -
      (x 3 + y 3) * z 2 + (x 4 + y 4) * z 5 - (x 5 + y 5) * z 4 =
      (x 0 * z 1 - x 1 * z 0 + x 2 * z 3 - x 3 * z 2 + x 4 * z 5 - x 5 * z 4) +
      (y 0 * z 1 - y 1 * z 0 + y 2 * z 3 - y 3 * z 2 + y 4 * z 5 - y 5 * z 4)
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro y
    change (a * x 0) * y 1 - (a * x 1) * y 0 + (a * x 2) * y 3 - (a * x 3) * y 2 +
      (a * x 4) * y 5 - (a * x 5) * y 4 =
      a * (x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2 + x 4 * y 5 - x 5 * y 4)
    ring

theorem ternaryForm_isAlt : ternaryForm.IsAlt := by
  intro x
  change x 0 * x 1 - x 1 * x 0 + x 2 * x 3 - x 3 * x 2 +
    x 4 * x 5 - x 5 * x 4 = 0
  ring

theorem ternaryForm_nondegenerate : ternaryForm.Nondegenerate := by
  apply ternaryForm_isAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  funext i
  fin_cases i
  · simpa [ternaryForm] using hx ![0, 1, 0, 0, 0, 0]
  · simpa [ternaryForm] using hx ![1, 0, 0, 0, 0, 0]
  · simpa [ternaryForm] using hx ![0, 0, 0, 1, 0, 0]
  · simpa [ternaryForm] using hx ![0, 0, 1, 0, 0, 0]
  · simpa [ternaryForm] using hx ![0, 0, 0, 0, 0, 1]
  · simpa [ternaryForm] using hx ![0, 0, 0, 0, 1, 0]

def ternaryClique : Fin 13 → Fin 6 → ZMod 3 :=
  ![![1, 2, 0, 2, 1, 1], ![0, 1, 1, 0, 0, 2], ![0, 1, 0, 1, 0, 0],
    ![0, 1, 1, 2, 2, 1], ![1, 2, 1, 0, 2, 0], ![1, 1, 0, 1, 2, 2],
    ![1, 0, 0, 1, 2, 0], ![1, 0, 1, 1, 2, 1], ![1, 1, 1, 0, 0, 1],
    ![1, 2, 0, 0, 2, 1], ![1, 0, 0, 1, 1, 1], ![1, 0, 1, 1, 1, 1],
    ![1, 2, 0, 1, 1, 0]]

theorem ternaryClique_pairwise :
    ∀ i j : Fin 13, i ≠ j → ternaryForm (ternaryClique i) (ternaryClique j) ≠ 0 := by
  intro i
  fin_cases i <;> decide

end Erdos117

-- module ErdosProblems.Erdos117.CosetExtension

namespace Erdos117

open Finset
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem coset_coloring_of_dominating_family (F : Subgroup G) (g : G)
    {ι κ : Type*} (a : ι → F)
    (hdom : ∀ x : F, ∃ i, Commute (g * (a i : G)) (g * (x : G)))
    (c : F → κ) (hc : ∀ x y, c x = c y → Commute x y) :
    ∃ d : F → ι × κ, ∀ x y, d x = d y → Commute (g * (x : G)) (g * (y : G)) := by
  classical
  choose i hi using hdom
  let r : F → F := fun x => (a (i x))⁻¹ * x
  have hsplit (x : F) : g * (x : G) = (g * (a (i x) : G)) * (r x : G) := by
    simp [r, mul_assoc]
  have hcomm (x : F) : Commute (g * (a (i x) : G)) (r x : G) := by
    have h := (Commute.refl (g * (a (i x) : G))).inv_right.mul_right (hi x)
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, r, Subgroup.coe_mul,
      Subgroup.coe_inv] using h
  refine ⟨fun x => (i x, c (r x)), fun x y hxy => ?_⟩
  have hi_eq : i x = i y := congrArg Prod.fst hxy
  have hc_eq : c (r x) = c (r y) := congrArg Prod.snd hxy
  have hr : Commute (r x : G) (r y : G) := (hc _ _ hc_eq).map F.subtype
  rw [hsplit x, hsplit y, ← hi_eq]
  have hay : Commute (g * (a (i x) : G)) (r y : G) := hi_eq ▸ hcomm y
  exact ((Commute.refl _).mul_right hay).mul_left ((hcomm x).symm.mul_right hr)

theorem ambient_center_quotient_eq (F : Subgroup G) {x y : F}
    (h : (x : F ⧸ (Subgroup.center G).subgroupOf F) = y) :
    ((x : G) : G ⧸ Subgroup.center G) = (y : G) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  have hh : x / y ∈ (Subgroup.center G).subgroupOf F := QuotientGroup.eq_iff_div_mem.mp h
  exact hh

theorem coset_commute_of_quotient_eq (F : Subgroup G) (g : G) {x x' y y' : F}
    (hx : (x : F ⧸ (Subgroup.center G).subgroupOf F) = x')
    (hy : (y : F ⧸ (Subgroup.center G).subgroupOf F) = y') :
    Commute (g * (x : G)) (g * (y : G)) ↔ Commute (g * (x' : G)) (g * (y' : G)) := by
  have hx' := congrArg (fun q : G ⧸ Subgroup.center G => (g : G ⧸ Subgroup.center G) * q)
    (ambient_center_quotient_eq F hx)
  have hy' := congrArg (fun q : G ⧸ Subgroup.center G => (g : G ⧸ Subgroup.center G) * q)
    (ambient_center_quotient_eq F hy)
  rw [← commutatorElement_eq_one_iff_commute, ← commutatorElement_eq_one_iff_commute,
    commutator_eq_of_center_quotient_eq₂ hx' hy']

abbrev CentralCosets (F : Subgroup G) := F ⧸ (Subgroup.center G).subgroupOf F

private theorem commute_mul_self_left_iff (a b : G) :
    Commute a (a * b) ↔ Commute a b := by
  constructor
  · intro h
    simpa only [inv_mul_cancel_left] using (Commute.refl a).inv_right.mul_right h
  · intro h
    exact (Commute.refl a).mul_right h

theorem coset_neighborhood_iff (F : Subgroup G) (g : G) (q r : CentralCosets F) :
    Commute (g * (q.out : G)) (g * (r.out : G)) ↔
      q⁻¹ * r ∈ ((Subgroup.centralizer ({g * (q.out : G)} : Set G)).subgroupOf F).map
        (QuotientGroup.mk' ((Subgroup.center G).subgroupOf F)) := by
  let Z := (Subgroup.center G).subgroupOf F
  let π : F →* CentralCosets F := QuotientGroup.mk' Z
  let C := (Subgroup.centralizer ({g * (q.out : G)} : Set G)).subgroupOf F
  have hZC : π.ker ≤ C := by
    rw [QuotientGroup.ker_mk']
    intro z hz
    change (z : G) ∈ Subgroup.centralizer {g * (q.out : G)}
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact (Subgroup.mem_center_iff.mp hz _).symm
  have hmap (x : F) : π x ∈ C.map π ↔ x ∈ C := by
    change x ∈ (C.map π).comap π ↔ x ∈ C
    rw [Subgroup.comap_map_eq_self hZC]
  have hπ : π (q.out⁻¹ * r.out) = q⁻¹ * r := by
    have hq : π q.out = q := Quotient.out_eq' q
    have hr : π r.out = r := Quotient.out_eq' r
    rw [map_mul, map_inv, hq, hr]
  rw [← hπ, hmap]
  simp only [C, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.coe_mul, Subgroup.coe_inv]
  change Commute (g * (q.out : G)) (g * (r.out : G)) ↔
    Commute ((q.out : G)⁻¹ * (r.out : G)) (g * (q.out : G))
  have heq : g * (r.out : G) = (g * (q.out : G)) * ((q.out : G)⁻¹ * (r.out : G)) := by
    simp only [mul_assoc, mul_inv_cancel_left]
  rw [heq, commute_mul_self_left_iff, commute_iff_eq, commute_iff_eq]
  exact eq_comm

theorem coset_neighborhood_card (F : Subgroup G) (g : G) (q : CentralCosets F) :
    Nat.card {r : CentralCosets F // Commute (g * (q.out : G)) (g * (r.out : G))} =
      Nat.card (((Subgroup.centralizer ({g * (q.out : G)} : Set G)).subgroupOf F).map
        (QuotientGroup.mk' ((Subgroup.center G).subgroupOf F))) := by
  let C := ((Subgroup.centralizer ({g * (q.out : G)} : Set G)).subgroupOf F).map
    (QuotientGroup.mk' ((Subgroup.center G).subgroupOf F))
  let e : C ≃ {r : CentralCosets F // Commute (g * (q.out : G)) (g * (r.out : G))} :=
    (Equiv.mulLeft q).subtypeEquiv (fun x => by
      rw [coset_neighborhood_iff]
      change x ∈ C ↔ q⁻¹ * (q * x) ∈ C
      rw [inv_mul_cancel_left])
  exact Nat.card_congr e.symm

theorem coset_neighborhood_density [Finite G] (F : Subgroup G) (g : G) {B : ℕ}
    (hB : ∀ x : G, centralizerIndex x ≤ B) (q : CentralCosets F) :
    Nat.card (CentralCosets F) ≤ B *
      Nat.card {r : CentralCosets F // Commute (g * (q.out : G)) (g * (r.out : G))} := by
  let Z := (Subgroup.center G).subgroupOf F
  let π : F →* CentralCosets F := QuotientGroup.mk' Z
  let A := Subgroup.centralizer ({g * (q.out : G)} : Set G)
  let C := A.subgroupOf F
  have hZC : π.ker ≤ C := by
    rw [QuotientGroup.ker_mk']
    intro z hz
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact (Subgroup.mem_center_iff.mp hz _).symm
  have hindex : (C.map π).index = C.index :=
    C.index_map_eq (QuotientGroup.mk'_surjective Z) hZC
  have hC : C.index ≤ B := by
    have hrel : A.relIndex F ≤ A.index := by
      have hne : A.relIndex ⊤ ≠ 0 := by
        simpa using (Subgroup.index_ne_zero_of_finite (H := A))
      simpa using (Subgroup.relIndex_le_of_le_right (H := A) (K := F) (L := ⊤) le_top hne)
    exact hrel.trans (hB _)
  rw [coset_neighborhood_card]
  calc
    Nat.card (CentralCosets F) = (C.map π).index * Nat.card (C.map π) :=
      (Subgroup.index_mul_card _).symm
    _ ≤ B * Nat.card (C.map π) := Nat.mul_le_mul_right _ (hindex.trans_le hC)

noncomputable def cosetCoverCost (F : Subgroup G) (B : ℕ) : ℕ :=
  2 * B * (Nat.log 2 (Nat.card (CentralCosets F)) + 1)

theorem exists_coset_dominating_set [Finite G] (F : Subgroup G) (g : G) {B : ℕ}
    (hBpos : 0 < B) (hB : ∀ x : G, centralizerIndex x ≤ B) :
    ∃ s : Finset (CentralCosets F), s.card ≤ cosetCoverCost F B ∧
      ∀ x : F, ∃ q ∈ s, Commute (g * (q.out : G)) (g * (x : G)) := by
  classical
  let Q := CentralCosets F
  let := Fintype.ofFinite Q
  let N : Q → Finset Q := fun q => univ.filter
    (fun r => Commute (g * (q.out : G)) (g * (r.out : G)))
  have hsymm : ∀ q r, q ∈ N r ↔ r ∈ N q := by
    intro q r
    simp only [N, mem_filter, mem_univ, true_and, commute_iff_eq, eq_comm]
  have hdegree : ∀ q, Fintype.card Q ≤ B * (N q).card := by
    intro q
    have h := coset_neighborhood_density F g hB q
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, N] using h
  obtain ⟨s, hs, hdom⟩ := exists_logarithmic_dominating_set N hsymm hBpos hdegree
  refine ⟨s, by simpa only [cosetCoverCost, Nat.card_eq_fintype_card] using hs, ?_⟩
  intro x
  obtain ⟨q, hq, hx⟩ := hdom (x : Q)
  have hx' : Commute (g * (q.out : G)) (g * ((x : Q).out : G)) := (mem_filter.mp hx).2
  exact ⟨q, hq, (coset_commute_of_quotient_eq F g (x := q.out) (x' := q.out)
    rfl (Quotient.out_eq' (x : Q))).mp hx'⟩

theorem exists_coset_coloring [Finite G] (F : Subgroup G) (g : G) {B k : ℕ}
    (hBpos : 0 < B) (hB : ∀ x : G, centralizerIndex x ≤ B)
    (hF : HasAbelianCover F k) :
    ∃ c : F → Fin (cosetCoverCost F B * k),
      ∀ x y, c x = c y → Commute (g * (x : G)) (g * (y : G)) := by
  classical
  obtain ⟨s, hs, hdom⟩ := exists_coset_dominating_set F g hBpos hB
  obtain ⟨c, hc⟩ := (hasAbelianCover_iff_coloring k).mp hF
  obtain ⟨d, hd⟩ := coset_coloring_of_dominating_family F g
    (fun q : s => q.1.out) (fun x => by
      obtain ⟨q, hq, hx⟩ := hdom x
      exact ⟨⟨q, hq⟩, hx⟩) c hc
  have hcard : Fintype.card (s × Fin k) ≤ cosetCoverCost F B * k := by
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using
      Nat.mul_le_mul_right k hs
  let e : s × Fin k ↪ Fin (cosetCoverCost F B * k) :=
    (Fintype.equivFin (s × Fin k)).toEmbedding.trans (Fin.castLEEmb hcard)
  exact ⟨fun x => e (d x), fun x y hxy => hd x y (e.injective hxy)⟩

theorem hasAbelianCover_extension [Finite G] (F : Subgroup G) {B k : ℕ}
    (hBpos : 0 < B) (hB : ∀ x : G, centralizerIndex x ≤ B)
    (hF : HasAbelianCover F k) :
    HasAbelianCover G (F.index * (cosetCoverCost F B * k)) := by
  classical
  let Q := G ⧸ F
  let := Fintype.ofFinite Q
  have hcoset : ∀ q : Q, ∃ c : F → Fin (cosetCoverCost F B * k),
      ∀ x y, c x = c y → Commute (q.out * (x : G)) (q.out * (y : G)) :=
    fun q => exists_coset_coloring F q.out hBpos hB hF
  choose c hc using hcoset
  let r : G → F := fun x => ⟨(x : Q).out⁻¹ * x,
    QuotientGroup.leftRel_apply.mp (Quotient.exact' (Quotient.out_eq' (x : Q)))⟩
  have hsplit (x : G) : (x : Q).out * (r x : G) = x := by
    dsimp [r]
    exact mul_inv_cancel_left _ _
  let d : G → Q × Fin (cosetCoverCost F B * k) := fun x => ((x : Q), c (x : Q) (r x))
  let e : Q × Fin (cosetCoverCost F B * k) ≃ Fin (F.index * (cosetCoverCost F B * k)) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact congrArg (fun m => m * (cosetCoverCost F B * k))
        (Nat.card_eq_fintype_card (α := Q)).symm)
  apply (hasAbelianCover_iff_coloring _).mpr
  refine ⟨fun x => e (d x), fun x y hxy => ?_⟩
  have hd : d x = d y := e.injective hxy
  have hq : (x : Q) = (y : Q) := congrArg Prod.fst hd
  have hcol : c (x : Q) (r x) = c (y : Q) (r y) := congrArg Prod.snd hd
  rw [← hq] at hcol
  have h := hc (x : Q) (r x) (r y) hcol
  rw [hsplit x, hq, hsplit y] at h
  exact h

theorem cosetCoverCost_le_centerIndex [Finite G] (F : Subgroup G) (B : ℕ) :
    cosetCoverCost F B ≤ 2 * B * (Nat.log 2 (Subgroup.center G).index + 1) := by
  have hrel : Nat.card (CentralCosets F) ≤ (Subgroup.center G).index := by
    have hne : (Subgroup.center G).relIndex ⊤ ≠ 0 := by
      simpa using (Subgroup.index_ne_zero_of_finite (H := Subgroup.center G))
    exact (Subgroup.relIndex_le_of_le_right (H := Subgroup.center G) (K := F) (L := ⊤)
      le_top hne).trans_eq (Subgroup.relIndex_top_right _)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hrel) 1)

theorem cosetCoverCost_le_polynomial [Finite G] (F : Subgroup G) {n : ℕ}
    (hn : NoncommutingBound G n) :
    cosetCoverCost F ((2 * n) ^ 2) ≤
      2 * (2 * n) ^ 2 * ((2 * n) ^ 2 * n + 1) := by
  have hpow : ((2 * n) ^ 2) ^ n ≤ 2 ^ ((2 * n) ^ 2 * n) := by
    calc
      ((2 * n) ^ 2) ^ n ≤ (2 ^ ((2 * n) ^ 2)) ^ n :=
        Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
      _ = 2 ^ ((2 * n) ^ 2 * n) := (pow_mul _ _ _).symm
  have hlog : Nat.log 2 (Subgroup.center G).index ≤ (2 * n) ^ 2 * n := by
    have h := Nat.log_mono_right (b := 2) ((centerIndex_le hn).trans hpow)
    simpa only [Nat.log_pow (by decide : 1 < 2)] using h
  exact (cosetCoverCost_le_centerIndex F _).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1))

theorem hasAbelianCover_extension_polynomial [Finite G] (F : Subgroup G) {n k : ℕ}
    (hn : NoncommutingBound G n) (hF : HasAbelianCover F k) :
    HasAbelianCover G (F.index * (2 * (2 * n) ^ 2 * ((2 * n) ^ 2 * n + 1) * k)) := by
  have hnpos := one_le_of_noncommutingBound hn
  apply hasAbelianCover_mono
    (hasAbelianCover_extension F (by positivity) (centralizerIndex_le hn) hF)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (cosetCoverCost_le_polynomial F hn))

end Erdos117

-- module ErdosProblems.Erdos117.AlternatingDecomposition

namespace Erdos117

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def hyperbolicPlaneMap (e f : V) : (K × K) →ₗ[K] V :=
  (LinearMap.toSpanSingleton K V e).coprod (LinearMap.toSpanSingleton K V f)

@[simp] theorem hyperbolicPlaneMap_apply (e f : V) (a : K × K) :
    hyperbolicPlaneMap e f a = a.1 • e + a.2 • f := rfl

theorem hyperbolicPlaneMap_pairing (B : LinearMap.BilinForm K V) (halt : B.IsAlt)
    {e f : V} (hef : B e f = 1) (a b : K × K) :
    B (hyperbolicPlaneMap e f a) (hyperbolicPlaneMap e f b) = a.1 * b.2 - a.2 * b.1 := by
  have hfe : B f e = -1 := by rw [← halt.neg_eq, hef]
  simp only [hyperbolicPlaneMap_apply, map_add, map_smul, smul_eq_mul,
    LinearMap.add_apply, LinearMap.smul_apply, halt e, halt f, hef, hfe]
  ring

theorem hyperbolicPlaneMap_injective (B : LinearMap.BilinForm K V) (halt : B.IsAlt)
    {e f : V} (hef : B e f = 1) : Function.Injective (hyperbolicPlaneMap (K := K) e f) := by
  intro a b hab
  have h₁ := congrArg (fun x => B x (hyperbolicPlaneMap (K := K) e f (0, 1))) hab
  have h₂ := congrArg (fun x => B x (hyperbolicPlaneMap (K := K) e f (1, 0))) hab
  simp only [hyperbolicPlaneMap_pairing B halt hef, mul_one, mul_zero, sub_zero,
    zero_sub, neg_inj] at h₁ h₂
  exact Prod.ext h₁ h₂

theorem hyperbolicPlaneMap_range_nondegenerate (B : LinearMap.BilinForm K V)
    (halt : B.IsAlt) {e f : V} (hef : B e f = 1) :
    (B.restrict (hyperbolicPlaneMap (K := K) e f).range).Nondegenerate := by
  have hAlt : (B.restrict (hyperbolicPlaneMap (K := K) e f).range).IsAlt := fun x => halt x
  apply hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  obtain ⟨a, ha⟩ := x.2
  have hz (b : K × K) : B (hyperbolicPlaneMap e f a) (hyperbolicPlaneMap e f b) = 0 := by
    rw [ha]
    exact hx ⟨_, LinearMap.mem_range_self _ b⟩
  have h₁ := hz (0, 1)
  have h₂ := hz (1, 0)
  simp only [hyperbolicPlaneMap_pairing B halt hef, mul_one, mul_zero, sub_zero,
    zero_sub, neg_eq_zero] at h₁ h₂
  have ha0 : a = 0 := Prod.ext h₁ h₂
  apply Subtype.ext
  rw [← ha, ha0, map_zero]
  rfl

variable [FiniteDimensional K V]

theorem exists_hyperbolic_pair (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (hV : 0 < finrank K V) : ∃ e f : V, B e f = 1 := by
  classical
  have : Nontrivial V := finrank_pos_iff.mp hV
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ : ∃ f : V, B e f ≠ 0 := by
    by_contra h
    push Not at h
    exact he (hB.1 e h)
  refine ⟨e, (B e f)⁻¹ • f, ?_⟩
  simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]

theorem exists_hyperbolic_complement (B : LinearMap.BilinForm K V)
    (halt : B.IsAlt) (hB : B.Nondegenerate) (hV : 0 < finrank K V) :
    ∃ e f : V, B e f = 1 ∧
      let P := (hyperbolicPlaneMap (K := K) e f).range
      IsCompl P (B.orthogonal P) ∧ (B.restrict (B.orthogonal P)).Nondegenerate ∧
        finrank K P = 2 ∧ finrank K (B.orthogonal P) + 2 = finrank K V := by
  obtain ⟨e, f, hef⟩ := exists_hyperbolic_pair B hB hV
  let P := (hyperbolicPlaneMap (K := K) e f).range
  have hP := hyperbolicPlaneMap_range_nondegenerate B halt hef
  have hcompl : IsCompl P (B.orthogonal P) :=
    B.isCompl_orthogonal_of_restrict_nondegenerate halt.isRefl hP
  have horth : (B.restrict (B.orthogonal P)).Nondegenerate := by
    apply B.nondegenerate_restrict_of_disjoint_orthogonal halt.isRefl
    rw [B.orthogonal_orthogonal hB halt.isRefl]
    exact hcompl.disjoint.symm
  have hdim : finrank K P = 2 := by
    rw [LinearMap.finrank_range_of_inj (hyperbolicPlaneMap_injective B halt hef)]
    simp
  refine ⟨e, f, hef, hcompl, horth, hdim, ?_⟩
  have hle := Submodule.finrank_le P
  rw [B.finrank_orthogonal hB, hdim]
  omega

theorem even_finrank_of_nondegenerate_alt (B : LinearMap.BilinForm K V)
    (halt : B.IsAlt) (hB : B.Nondegenerate) : Even (finrank K V) := by
  generalize hd : finrank K V = d
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hd0 : d = 0
    · simp [hd0]
    have hpos : 0 < finrank K V := by omega
    obtain ⟨e, f, hef, hcompl, horth, hdim, hdimQ⟩ :=
      exists_hyperbolic_complement B halt hB hpos
    let P := (hyperbolicPlaneMap (K := K) e f).range
    let Q := B.orthogonal P
    have hQlt : finrank K Q < d := by dsimp [Q, P]; omega
    have hEven : Even (finrank K Q) :=
      ih (finrank K Q) hQlt (B.restrict Q) (fun x => halt x) horth rfl
    obtain ⟨m, hm⟩ := hEven
    exact ⟨m + 1, by dsimp [Q, P] at hm; omega⟩

omit [FiniteDimensional K V] in
theorem pairing_add_orthogonal (B : LinearMap.BilinForm K V) (hrefl : B.IsRefl)
    (P : Submodule K V) (x y : P × B.orthogonal P) :
    B ((x.1 : V) + x.2) ((y.1 : V) + y.2) =
      B (x.1 : V) (y.1 : V) + B (x.2 : V) (y.2 : V) := by
  have h₁ : B (x.1 : V) (y.2 : V) = 0 := y.2.2 x.1 x.1.2
  have h₂ : B (x.2 : V) (y.1 : V) = 0 := hrefl _ _ (x.2.2 y.1 y.1.2)
  simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero, zero_add]

variable {W : Type*} [AddCommGroup W] [Module K W]

omit [FiniteDimensional K V] in
theorem hyperbolic_planes_isometric (B : LinearMap.BilinForm K V)
    (C : LinearMap.BilinForm K W) (hB : B.IsAlt) (hC : C.IsAlt)
    {e f : V} {e' f' : W} (hef : B e f = 1) (hef' : C e' f' = 1) :
    ∃ i : (hyperbolicPlaneMap (K := K) e f).range ≃ₗ[K]
        (hyperbolicPlaneMap (K := K) e' f').range,
      ∀ x y, C (i x : W) (i y : W) = B (x : V) (y : V) := by
  let iV := LinearEquiv.ofInjective (hyperbolicPlaneMap (K := K) e f)
    (hyperbolicPlaneMap_injective B hB hef)
  let iW := LinearEquiv.ofInjective (hyperbolicPlaneMap (K := K) e' f')
    (hyperbolicPlaneMap_injective C hC hef')
  refine ⟨iV.symm.trans iW, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := iV.surjective x
  obtain ⟨b, rfl⟩ := iV.surjective y
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change C (hyperbolicPlaneMap e' f' a) (hyperbolicPlaneMap e' f' b) =
    B (hyperbolicPlaneMap e f a) (hyperbolicPlaneMap e f b)
  rw [hyperbolicPlaneMap_pairing B hB hef, hyperbolicPlaneMap_pairing C hC hef']

theorem alternating_isometry_of_finrank_eq [FiniteDimensional K W]
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsAlt) (hC : C.IsAlt) (hBn : B.Nondegenerate) (hCn : C.Nondegenerate)
    (hdim : finrank K V = finrank K W) :
    ∃ i : V ≃ₗ[K] W, ∀ x y, C (i x) (i y) = B x y := by
  classical
  generalize hd : finrank K V = d
  induction d using Nat.strong_induction_on generalizing V W with
  | h d ih =>
    by_cases hd0 : d = 0
    · have : Subsingleton V := finrank_zero_iff.mp (hd.trans hd0)
      have : Subsingleton W := finrank_zero_iff.mp (hdim.symm.trans (hd.trans hd0))
      refine ⟨LinearEquiv.ofSubsingleton V W, fun x y => ?_⟩
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx]
    have hposV : 0 < finrank K V := by omega
    have hposW : 0 < finrank K W := by omega
    obtain ⟨e, f, hef, hcV, hnV, hdP, hdQ⟩ :=
      exists_hyperbolic_complement B hB hBn hposV
    obtain ⟨e', f', hef', hcW, hnW, hdP', hdQ'⟩ :=
      exists_hyperbolic_complement C hC hCn hposW
    let P := (hyperbolicPlaneMap (K := K) e f).range
    let Q := B.orthogonal P
    let P' := (hyperbolicPlaneMap (K := K) e' f').range
    let Q' := C.orthogonal P'
    have hdQQ : finrank K Q = finrank K Q' := by dsimp [Q, Q', P, P']; omega
    have hdQlt : finrank K Q < d := by dsimp [Q, P]; omega
    obtain ⟨j, hj⟩ := ih (finrank K Q) hdQlt (B.restrict Q) (C.restrict Q')
      (fun x => hB x) (fun x => hC x) hnV hnW hdQQ rfl
    obtain ⟨i, hi⟩ := hyperbolic_planes_isometric B C hB hC hef hef'
    let v : (P × Q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl P Q hcV
    let w : (P' × Q') ≃ₗ[K] W := Submodule.prodEquivOfIsCompl P' Q' hcW
    refine ⟨v.symm.trans ((i.prodCongr j).trans w), ?_⟩
    intro x y
    obtain ⟨a, rfl⟩ := v.surjective x
    obtain ⟨b, rfl⟩ := v.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply]
    change C ((i a.1 : W) + j a.2) ((i b.1 : W) + j b.2) =
      B ((a.1 : V) + a.2) ((b.1 : V) + b.2)
    rw [pairing_add_orthogonal C hC.isRefl P' (i a.1, j a.2) (i b.1, j b.2),
      pairing_add_orthogonal B hB.isRefl P a b]
    exact congrArg₂ (· + ·) (hi a.1 b.1) (hj a.2 b.2)

theorem alternating_embedding_of_finrank_le [FiniteDimensional K W]
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsAlt) (hC : C.IsAlt) (hBn : B.Nondegenerate) (hCn : C.Nondegenerate)
    (hdim : finrank K V ≤ finrank K W) :
    ∃ i : V →ₗ[K] W, ∀ x y, C (i x) (i y) = B x y := by
  classical
  generalize hd : finrank K V = d
  induction d using Nat.strong_induction_on generalizing V W with
  | h d ih =>
    by_cases hd0 : d = 0
    · have : Subsingleton V := finrank_zero_iff.mp (hd.trans hd0)
      refine ⟨0, fun x y => ?_⟩
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx]
    have hposV : 0 < finrank K V := by omega
    have hposW : 0 < finrank K W := by omega
    obtain ⟨e, f, hef, hcV, hnV, hdP, hdQ⟩ :=
      exists_hyperbolic_complement B hB hBn hposV
    obtain ⟨e', f', hef', hcW, hnW, hdP', hdQ'⟩ :=
      exists_hyperbolic_complement C hC hCn hposW
    let P := (hyperbolicPlaneMap (K := K) e f).range
    let Q := B.orthogonal P
    let P' := (hyperbolicPlaneMap (K := K) e' f').range
    let Q' := C.orthogonal P'
    have hdQQ : finrank K Q ≤ finrank K Q' := by dsimp [Q, Q', P, P']; omega
    have hdQlt : finrank K Q < d := by dsimp [Q, P]; omega
    obtain ⟨j, hj⟩ := ih (finrank K Q) hdQlt (B.restrict Q) (C.restrict Q')
      (fun x => hB x) (fun x => hC x) hnV hnW hdQQ rfl
    obtain ⟨i, hi⟩ := hyperbolic_planes_isometric B C hB hC hef hef'
    let v : (P × Q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl P Q hcV
    let w : (P' × Q') ≃ₗ[K] W := Submodule.prodEquivOfIsCompl P' Q' hcW
    refine ⟨w.toLinearMap.comp ((i.toLinearMap.prodMap j).comp v.symm.toLinearMap), ?_⟩
    intro x y
    obtain ⟨a, rfl⟩ := v.surjective x
    obtain ⟨b, rfl⟩ := v.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply]
    change C ((i a.1 : W) + j a.2) ((i b.1 : W) + j b.2) =
      B ((a.1 : V) + a.2) ((b.1 : V) + b.2)
    rw [pairing_add_orthogonal C hC.isRefl P' (i a.1, j a.2) (i b.1, j b.2),
      pairing_add_orthogonal B hB.isRefl P a b]
    exact congrArg₂ (· + ·) (hi a.1 b.1) (hj a.2 b.2)

theorem exists_isometric_complement [FiniteDimensional K W]
    (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W)
    (hB : B.IsAlt) (hC : C.IsAlt) (hBn : B.Nondegenerate) (hCn : C.Nondegenerate)
    (hdim : finrank K V ≤ finrank K W) :
    ∃ i : V →ₗ[K] W, (∀ x y, C (i x) (i y) = B x y) ∧
      (C.restrict i.range).Nondegenerate ∧ IsCompl i.range (C.orthogonal i.range) ∧
      (C.restrict (C.orthogonal i.range)).Nondegenerate ∧
      finrank K i.range = finrank K V ∧
      finrank K (C.orthogonal i.range) + finrank K V = finrank K W := by
  obtain ⟨i, hi⟩ := alternating_embedding_of_finrank_le B C hB hC hBn hCn hdim
  have hinj : Function.Injective i := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hBn.1
    intro z
    rw [← hi, map_sub, hxy, sub_self]
    simp
  have hP : (C.restrict i.range).Nondegenerate := by
    have haltP : (C.restrict i.range).IsAlt := fun x => hC x
    apply haltP.isRefl.nondegenerate_iff_separatingLeft.mpr
    intro x hx
    obtain ⟨a, ha⟩ := x.2
    have ha0 : a = 0 := hBn.1 a (fun b => by
      rw [← hi, ha]
      exact hx ⟨i b, LinearMap.mem_range_self i b⟩)
    apply Subtype.ext
    rw [← ha, ha0, map_zero]
    rfl
  have hcompl := C.isCompl_orthogonal_of_restrict_nondegenerate hC.isRefl hP
  have hQ : (C.restrict (C.orthogonal i.range)).Nondegenerate := by
    apply C.nondegenerate_restrict_of_disjoint_orthogonal hC.isRefl
    rw [C.orthogonal_orthogonal hCn hC.isRefl]
    exact hcompl.disjoint.symm
  have hdimP : finrank K i.range = finrank K V := LinearMap.finrank_range_of_inj hinj
  refine ⟨i, hi, hP, hcompl, hQ, hdimP, ?_⟩
  rw [C.finrank_orthogonal hCn, hdimP]
  omega

theorem exists_nondegenerate_model (B : LinearMap.BilinForm K V) (halt : B.IsAlt) :
    ∃ (W : Submodule K V) (π : V →ₗ[K] W),
      (B.restrict W).Nondegenerate ∧ finrank K W = finrank K B.range ∧
        ∀ x y, B (π x : V) (π y : V) = B x y := by
  obtain ⟨W, hW⟩ := (LinearMap.ker B).exists_isCompl
  have hzero : ∀ x ∈ W, ∀ y ∈ LinearMap.ker B, B x y = 0 := by
    intro x hx y hy
    exact halt.isRefl y x (LinearMap.congr_fun (LinearMap.mem_ker.mp hy) x)
  have hker := LinearMap.BilinForm.ker_restrict_eq_of_codisjoint hW.symm.codisjoint hzero
  have hAltW : (B.restrict W).IsAlt := fun x => halt x
  have hnondeg : (B.restrict W).Nondegenerate := by
    apply hAltW.isRefl.nondegenerate_iff_separatingLeft.mpr
    intro x hx
    have hxker : x ∈ LinearMap.ker (B.restrict W) :=
      LinearMap.mem_ker.mpr (LinearMap.ext hx)
    rw [hker] at hxker
    have hxinf : (x : V) ∈ LinearMap.ker B ⊓ W := ⟨hxker, x.2⟩
    rw [hW.inf_eq_bot] at hxinf
    exact Subtype.ext (by simpa using hxinf)
  have hdim : finrank K W = finrank K B.range := by
    have h₁ := Submodule.finrank_add_eq_of_isCompl hW
    have h₂ := B.finrank_range_add_finrank_ker
    omega
  let e : (LinearMap.ker B × W) ≃ₗ[K] V :=
    Submodule.prodEquivOfIsCompl _ _ hW
  let π : V →ₗ[K] W := (LinearMap.snd K (LinearMap.ker B) W).comp e.symm.toLinearMap
  refine ⟨W, π, hnondeg, hdim, ?_⟩
  intro x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  have hπ (a : LinearMap.ker B × W) : π (e a) = a.2 := by simp [π]
  rw [hπ, hπ]
  change B (a.2 : V) (b.2 : V) = B ((a.1 : V) + a.2) ((b.1 : V) + b.2)
  have h₁ : B (a.1 : V) ((b.1 : V) + b.2) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp a.1.2) _
  have h₂ : B (a.2 : V) (b.1 : V) = 0 := hzero a.2 a.2.2 b.1 b.1.2
  rw [LinearMap.BilinForm.add_left, h₁, zero_add, map_add, h₂, zero_add]

theorem even_rank_of_alt (B : LinearMap.BilinForm K V) (halt : B.IsAlt) :
    Even (finrank K B.range) := by
  obtain ⟨W, π, hW, hdim, hπ⟩ := exists_nondegenerate_model B halt
  rw [← hdim]
  exact even_finrank_of_nondegenerate_alt (B.restrict W) (fun x => halt x) hW

end Erdos117

-- module ErdosProblems.Erdos117.Spread

namespace Erdos117

open Module

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

def fieldPlaneForm (φ : E →ₗ[K] K) : LinearMap.BilinForm K (E × E) where
  toFun x :=
    { toFun := fun y => φ (x.1 * y.2 - y.1 * x.2)
      map_add' := by
        intro y z
        rw [← map_add]
        congr 1
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := by
        intro a y
        simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc,
          ← smul_sub, map_smul, RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change φ ((x.1 + y.1) * z.2 - z.1 * (x.2 + y.2)) =
      φ (x.1 * z.2 - z.1 * x.2) + φ (y.1 * z.2 - z.1 * y.2)
    rw [← map_add]
    congr 1
    ring
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro y
    change φ ((a • x.1) * y.2 - y.1 * (a • x.2)) = a • φ (x.1 * y.2 - y.1 * x.2)
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul]

@[simp] theorem fieldPlaneForm_apply (φ : E →ₗ[K] K) (x y : E × E) :
    fieldPlaneForm φ x y = φ (x.1 * y.2 - y.1 * x.2) := rfl

theorem fieldPlaneForm_isAlt (φ : E →ₗ[K] K) : (fieldPlaneForm φ).IsAlt := by
  intro x
  simp

theorem fieldPlaneForm_nondegenerate (φ : E →ₗ[K] K) (hφ : φ 1 = 1) :
    (fieldPlaneForm φ).Nondegenerate := by
  apply (fieldPlaneForm_isAlt φ).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  have h₁ : x.1 = 0 := by
    by_contra h
    have hz := hx (0, x.1⁻¹)
    simp [h, hφ] at hz
  have h₂ : x.2 = 0 := by
    by_contra h
    have hz := hx (x.2⁻¹, 0)
    simp [h, hφ] at hz
  exact Prod.ext h₁ h₂

def fieldPlaneLine (t : Option E) : Submodule K (E × E) :=
  match t with
  | none => (LinearMap.fst K E E).ker
  | some a => (LinearMap.mulLeft K a).graph

theorem fieldPlaneLine_isotropic (φ : E →ₗ[K] K) (t : Option E)
    {x y : E × E} (hx : x ∈ fieldPlaneLine (K := K) t)
    (hy : y ∈ fieldPlaneLine (K := K) t) : fieldPlaneForm φ x y = 0 := by
  cases t with
  | none =>
    change x.1 = 0 at hx
    change y.1 = 0 at hy
    simp [hx, hy]
  | some a =>
    change x.2 = a * x.1 at hx
    change y.2 = a * y.1 at hy
    rw [fieldPlaneForm_apply, hx, hy]
    have heq : x.1 * (a * y.1) - y.1 * (a * x.1) = 0 := by ring
    rw [heq, map_zero]

theorem fieldPlaneLine_cover (x : E × E) :
    ∃ t : Option E, x ∈ fieldPlaneLine (K := K) t := by
  by_cases hx : x.1 = 0
  · exact ⟨none, hx⟩
  · refine ⟨some (x.2 / x.1), ?_⟩
    change x.2 = (x.2 / x.1) * x.1
    exact (div_mul_cancel₀ _ hx).symm

variable {V : Type*} [AddCommGroup V] [Module K V]

def IsotropicCover (B : LinearMap.BilinForm K V) {ι : Type*}
    (A : ι → Submodule K V) : Prop :=
  (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, B x y = 0) ∧ ∀ x, ∃ i, x ∈ A i

theorem exists_isotropic_cover_nondegenerate {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (halt : B.IsAlt) (hB : B.Nondegenerate)
    {m : ℕ} (hdim : finrank (ZMod p) V = 2 * m) :
    ∃ A : Fin (p ^ m + 1) → Submodule (ZMod p) V, IsotropicCover B A := by
  classical
  by_cases hm : m = 0
  · subst m
    have : Subsingleton V := finrank_zero_iff.mp (by simpa using hdim)
    refine ⟨fun _ => ⊤, ?_, fun x => ⟨0, Submodule.mem_top⟩⟩
    intro i x hx y hy
    have hx0 : x = 0 := Subsingleton.elim _ _
    simp [hx0]
  let E := GaloisField p m
  let := Fintype.ofFinite E
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod p)
    (show (1 : E) ≠ 0 from one_ne_zero)
  have hdimE : finrank (ZMod p) V = finrank (ZMod p) (E × E) := by
    rw [Module.finrank_prod]
    change finrank (ZMod p) V = finrank (ZMod p) (GaloisField p m) +
      finrank (ZMod p) (GaloisField p m)
    rw [GaloisField.finrank p hm, hdim]
    omega
  obtain ⟨e, he⟩ := alternating_isometry_of_finrank_eq B (fieldPlaneForm φ) halt
    (fieldPlaneForm_isAlt φ) hB (fieldPlaneForm_nondegenerate φ hφ) hdimE
  let j : Option E ≃ Fin (p ^ m + 1) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_option]
    exact congrArg (· + 1) ((Nat.card_eq_fintype_card (α := E)).symm.trans
      (GaloisField.card p m hm)))
  let A : Fin (p ^ m + 1) → Submodule (ZMod p) V := fun i =>
    (fieldPlaneLine (K := ZMod p) (j.symm i)).comap e.toLinearMap
  refine ⟨A, ?_, ?_⟩
  · intro i x hx y hy
    rw [← he x y]
    exact fieldPlaneLine_isotropic φ (j.symm i) hx hy
  · intro x
    obtain ⟨t, ht⟩ := fieldPlaneLine_cover (K := ZMod p) (e x)
    refine ⟨j t, ?_⟩
    change e x ∈ fieldPlaneLine (j.symm (j t))
    rwa [j.symm_apply_apply]

theorem exists_isotropic_cover_of_rank {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (halt : B.IsAlt)
    {m : ℕ} (hrank : finrank (ZMod p) B.range = 2 * m) :
    ∃ A : Fin (p ^ m + 1) → Submodule (ZMod p) V, IsotropicCover B A := by
  obtain ⟨W, π, hW, hdim, hπ⟩ := exists_nondegenerate_model B halt
  obtain ⟨C, hC⟩ := exists_isotropic_cover_nondegenerate (B.restrict W)
    (fun x => halt x) hW (hdim.trans hrank)
  refine ⟨fun i => (C i).comap π, ?_, ?_⟩
  · intro i x hx y hy
    rw [← hπ x y]
    exact hC.1 i (π x) hx (π y) hy
  · intro x
    exact hC.2 (π x)

theorem exists_isotropic_cover {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (halt : B.IsAlt) :
    ∃ A : Fin (p ^ (finrank (ZMod p) B.range / 2) + 1) → Submodule (ZMod p) V,
      IsotropicCover B A := by
  apply exists_isotropic_cover_of_rank B halt
  obtain ⟨m, hm⟩ := even_rank_of_alt B halt
  omega

end Erdos117

-- module ErdosProblems.Erdos117.ScalarCliques

namespace Erdos117

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def NonorthogonalFamily (B : LinearMap.BilinForm K V) {ι : Type*} (f : ι → V) : Prop :=
  ∀ i j, i ≠ j → B (f i) (f j) ≠ 0

theorem NonorthogonalFamily.injective {B : LinearMap.BilinForm K V} (halt : B.IsAlt)
    {ι : Type*} {f : ι → V} (hf : NonorthogonalFamily B f) : Function.Injective f := by
  intro i j hij
  by_contra hne
  exact hf i j hne (hij ▸ halt (f j))

theorem NonorthogonalFamily.comp {B : LinearMap.BilinForm K V}
    {ι κ : Type*} {f : ι → V} (hf : NonorthogonalFamily B f)
    {e : κ → ι} (he : Function.Injective e) : NonorthogonalFamily B (f ∘ e) := by
  intro i j hij
  exact hf _ _ (fun h => hij (he h))

def orthogonalSum (B : LinearMap.BilinForm K V) (C : LinearMap.BilinForm K W) :
    LinearMap.BilinForm K (V × W) :=
  B.comp (LinearMap.fst K V W) (LinearMap.fst K V W) +
    C.comp (LinearMap.snd K V W) (LinearMap.snd K V W)

@[simp] theorem orthogonalSum_apply (B : LinearMap.BilinForm K V)
    (C : LinearMap.BilinForm K W) (x y : V × W) :
    orthogonalSum B C x y = B x.1 y.1 + C x.2 y.2 := rfl

def orthogonalAnchorFamily {ι κ : Type*} (u : ι → V) (v : κ → W) (a : ι) :
    {i : ι // i ≠ a} ⊕ κ → V × W
  | .inl i => (u i, 0)
  | .inr j => (u a, v j)

theorem nonorthogonal_orthogonalAnchorFamily (B : LinearMap.BilinForm K V)
    (C : LinearMap.BilinForm K W) (halt : B.IsAlt) {ι κ : Type*}
    {u : ι → V} {v : κ → W} (hu : NonorthogonalFamily B u)
    (hv : NonorthogonalFamily C v) (a : ι) :
    NonorthogonalFamily (orthogonalSum B C) (orthogonalAnchorFamily u v a) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hne : (i : ι) ≠ j := fun h => hij (congrArg Sum.inl (Subtype.ext h))
      simpa [orthogonalAnchorFamily] using hu i j hne
    | inr j =>
      simpa [orthogonalAnchorFamily] using hu i a i.2
  | inr i =>
    cases j with
    | inl j =>
      simpa [orthogonalAnchorFamily] using hu a j (Ne.symm j.2)
    | inr j =>
      have hne : i ≠ j := fun h => hij (congrArg Sum.inr h)
      simpa [orthogonalAnchorFamily, halt (u a)] using hv i j hne

def scalarPlaneClique : Option K → K × K
  | none => (0, 1)
  | some t => (1, t)

theorem scalarPlaneClique_nonorthogonal :
    NonorthogonalFamily (fieldPlaneForm (LinearMap.id : K →ₗ[K] K))
      (scalarPlaneClique (K := K)) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some t => simp [scalarPlaneClique]
  | some s =>
    cases j with
    | none => simp [scalarPlaneClique]
    | some t =>
      have hne : t ≠ s := fun h => hij (congrArg Option.some h.symm)
      simpa [scalarPlaneClique] using sub_ne_zero.mpr hne

theorem exists_scalar_clique_nondegenerate [Fintype K] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (halt : B.IsAlt) (hB : B.Nondegenerate)
    {m : ℕ} (hdim : finrank K V = 2 * m) :
    ∃ f : Fin (Fintype.card K * m + 1) → V, NonorthogonalFamily B f := by
  classical
  induction m generalizing V with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro i j hij
    apply (hij ?_).elim
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  | succ m ih =>
    obtain ⟨e, f, hef, hcompl, hQ, hdimP, hdimQ⟩ :=
      exists_hyperbolic_complement B halt hB (by omega)
    let P := (hyperbolicPlaneMap (K := K) e f).range
    let Q := B.orthogonal P
    have hdQ : finrank K Q = 2 * m := by dsimp [Q, P]; omega
    obtain ⟨v, hv⟩ := ih (B.restrict Q) (fun x => halt x) hQ hdQ
    let u : Option K → P := fun i =>
      ⟨hyperbolicPlaneMap e f (scalarPlaneClique i), LinearMap.mem_range_self _ _⟩
    have hu : NonorthogonalFamily (B.restrict P) u := by
      intro i j hij
      have h := scalarPlaneClique_nonorthogonal (K := K) i j hij
      change B (hyperbolicPlaneMap e f (scalarPlaneClique i))
        (hyperbolicPlaneMap e f (scalarPlaneClique j)) ≠ 0
      rw [hyperbolicPlaneMap_pairing B halt hef]
      simpa only [fieldPlaneForm_apply, LinearMap.id_apply, mul_comm] using h
    let a := orthogonalAnchorFamily u v none
    have ha := nonorthogonal_orthogonalAnchorFamily (B.restrict P) (B.restrict Q)
      (fun x => halt x) hu hv none
    let j : ({i : Option K // i ≠ none} ⊕ Fin (Fintype.card K * m + 1)) ≃
        Fin (Fintype.card K * (m + 1) + 1) := Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_option, Nat.add_sub_cancel,
        Fintype.card_fin]
      ring)
    let w : (P × Q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl P Q hcompl
    refine ⟨fun i => w (a (j.symm i)), ?_⟩
    intro i k hik
    have h := ha (j.symm i) (j.symm k) (fun h => hik (j.symm.injective h))
    change B (((a (j.symm i)).1 : V) + (a (j.symm i)).2)
      (((a (j.symm k)).1 : V) + (a (j.symm k)).2) ≠ 0
    rw [pairing_add_orthogonal B halt.isRefl P]
    exact h

theorem exists_scalar_clique_of_rank [Fintype K] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (halt : B.IsAlt) :
    ∃ f : Fin (Fintype.card K * (finrank K B.range / 2) + 1) → V,
      NonorthogonalFamily B f := by
  obtain ⟨W, π, hW, hdim, hπ⟩ := exists_nondegenerate_model B halt
  obtain ⟨m, hm⟩ := even_rank_of_alt B halt
  have hdimW : finrank K W = 2 * (finrank K B.range / 2) := by omega
  obtain ⟨f, hf⟩ := exists_scalar_clique_nondegenerate (B.restrict W)
    (fun x => halt x) hW hdimW
  exact ⟨fun i => f i, hf⟩

theorem exists_ternary_clique_blocks {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (B : LinearMap.BilinForm (ZMod 3) V) (halt : B.IsAlt) (hB : B.Nondegenerate)
    {k m : ℕ} (hdim : finrank (ZMod 3) V = 6 * k + 2 * m) :
    ∃ f : Fin (12 * k + 3 * m + 1) → V, NonorthogonalFamily B f := by
  classical
  induction k generalizing V with
  | zero =>
    have h := exists_scalar_clique_nondegenerate B halt hB (m := m) (by simpa using hdim)
    rw [ZMod.card] at h
    have hc : 12 * 0 + 3 * m + 1 = 3 * m + 1 := by omega
    rw [hc]
    exact h
  | succ k ih =>
    obtain ⟨i, hi, hP, hcompl, hQ, hdimP, hdimQ⟩ :=
      exists_isometric_complement ternaryForm B ternaryForm_isAlt halt
        ternaryForm_nondegenerate hB (by simp; omega)
    let P := i.range
    let Q := B.orthogonal P
    have hdQ : finrank (ZMod 3) Q = 6 * k + 2 * m := by
      dsimp [Q, P]
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdimQ
      omega
    obtain ⟨v, hv⟩ := ih (B.restrict Q) (fun x => halt x) hQ hdQ
    let u : Fin 13 → P := fun j => ⟨i (ternaryClique j), LinearMap.mem_range_self _ _⟩
    have hu : NonorthogonalFamily (B.restrict P) u := by
      intro j k hjk
      change B (i (ternaryClique j)) (i (ternaryClique k)) ≠ 0
      rw [hi]
      exact ternaryClique_pairwise j k hjk
    let a := orthogonalAnchorFamily u v 0
    have ha := nonorthogonal_orthogonalAnchorFamily (B.restrict P) (B.restrict Q)
      (fun x => halt x) hu hv 0
    let j : ({i : Fin 13 // i ≠ 0} ⊕ Fin (12 * k + 3 * m + 1)) ≃
        Fin (12 * (k + 1) + 3 * m + 1) := Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_sum, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
      omega)
    let w : (P × Q) ≃ₗ[ZMod 3] V := Submodule.prodEquivOfIsCompl P Q hcompl
    refine ⟨fun i => w (a (j.symm i)), ?_⟩
    intro i k hik
    have h := ha (j.symm i) (j.symm k) (fun h => hik (j.symm.injective h))
    change B (((a (j.symm i)).1 : V) + (a (j.symm i)).2)
      (((a (j.symm k)).1 : V) + (a (j.symm k)).2) ≠ 0
    rw [pairing_add_orthogonal B halt.isRefl P]
    exact h

theorem exists_ternary_clique_of_rank {V : Type*} [AddCommGroup V]
    [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
    (B : LinearMap.BilinForm (ZMod 3) V) (halt : B.IsAlt) :
    ∃ (c : ℕ) (f : Fin (c + 1) → V), NonorthogonalFamily B f ∧
      2 * finrank (ZMod 3) B.range ≤ c + 2 := by
  obtain ⟨W, π, hW, hdim, hπ⟩ := exists_nondegenerate_model B halt
  obtain ⟨m, hm⟩ := even_rank_of_alt B halt
  have hdW : finrank (ZMod 3) W = 6 * (m / 3) + 2 * (m % 3) := by omega
  obtain ⟨f, hf⟩ := exists_ternary_clique_blocks (B.restrict W)
    (fun x => halt x) hW hdW
  refine ⟨12 * (m / 3) + 3 * (m % 3), fun i => f i, hf, ?_⟩
  omega

def scalarCreditRate (p : ℕ) : ℕ := if p = 3 then 4 else p

def scalarDefect (p : ℕ) : ℕ := if p = 3 then 2 else 0

theorem exists_scalar_credit {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (B : LinearMap.BilinForm (ZMod p) V) (halt : B.IsAlt) :
    ∃ (c : ℕ) (f : Fin (c + 1) → V), NonorthogonalFamily B f ∧
      scalarCreditRate p * (finrank (ZMod p) B.range / 2) ≤ c + scalarDefect p := by
  by_cases hp : p = 3
  · subst p
    obtain ⟨c, f, hf, hrank⟩ := exists_ternary_clique_of_rank B halt
    refine ⟨c, f, hf, ?_⟩
    change 4 * (finrank (ZMod 3) B.range / 2) ≤ c + 2
    omega
  · have h := exists_scalar_clique_of_rank B halt
    rw [ZMod.card] at h
    obtain ⟨f, hf⟩ := h
    refine ⟨p * (finrank (ZMod p) B.range / 2), f, hf, ?_⟩
    simp [scalarCreditRate, scalarDefect, hp]

end Erdos117

-- module ErdosProblems.Erdos117.TransversalClique

namespace Erdos117

open Module
open scoped BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exists_dual_vectors [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (U : Submodule K V) {ι : Type*} (b : Basis ι K U) :
    ∃ x : ι → V, ∀ i (y : U), B (x i) y = b.coord i y := by
  have hinj : Function.Injective B := LinearMap.ker_eq_bot.mp hB.ker_eq_bot
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hinj
  have h (i : ι) : ∃ x : V, ∀ y : U, B x y = b.coord i y := by
    obtain ⟨φ, hφ⟩ := Subspace.dualRestrict_surjective (W := U) (b.coord i)
    obtain ⟨x, hx⟩ := hsurj φ
    refine ⟨x, fun y => ?_⟩
    rw [hx]
    exact LinearMap.congr_fun hφ y
  exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩

noncomputable def transversalCorrection {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V) (i : Fin d) : V :=
  ∑ j ∈ Finset.Iio i, (1 - B (x j) (x i)) • y j

noncomputable def transversalFamily {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V) : Option (Fin d) → V
  | none => ∑ j, y j
  | some i => x i + transversalCorrection B x y i

theorem transversalCorrection_pairing_right {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0) (i j : Fin d) :
    B (x i) (transversalCorrection B x y j) =
      if i < j then 1 - B (x i) (x j) else 0 := by
  classical
  simp [transversalCorrection, hxy]

theorem transversalCorrection_pairing_isotropic {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V)
    (hyy : ∀ i j, B (y i) (y j) = 0) (i j : Fin d) :
    B (transversalCorrection B x y i) (y j) = 0 := by
  classical
  simp [transversalCorrection, LinearMap.sum_apply, LinearMap.smul_apply, hyy]

theorem transversalCorrection_pairing {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V)
    (hyy : ∀ i j, B (y i) (y j) = 0) (i j : Fin d) :
    B (transversalCorrection B x y i) (transversalCorrection B x y j) = 0 := by
  classical
  simp [transversalCorrection, LinearMap.sum_apply, LinearMap.smul_apply, hyy]

theorem transversalFamily_pairing_some {d : ℕ}
    (B : LinearMap.BilinForm K V) (halt : B.IsAlt) (x y : Fin d → V)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (hyy : ∀ i j, B (y i) (y j) = 0) {i j : Fin d} (hij : i < j) :
    B (transversalFamily B x y (some i)) (transversalFamily B x y (some j)) = 1 := by
  have hji : ¬j < i := not_lt_of_ge (le_of_lt hij)
  have hc : B (transversalCorrection B x y i) (x j) = 0 := by
    rw [← halt.neg_eq, transversalCorrection_pairing_right B x y hxy, if_neg hji, neg_zero]
  simp only [transversalFamily, map_add, LinearMap.add_apply,
    transversalCorrection_pairing_right B x y hxy, if_pos hij, hc,
    transversalCorrection_pairing B x y hyy, add_zero]
  ring

theorem transversalFamily_pairing_none {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (hyy : ∀ i j, B (y i) (y j) = 0) (i : Fin d) :
    B (transversalFamily B x y (some i)) (transversalFamily B x y none) = 1 := by
  classical
  simp [transversalFamily, LinearMap.add_apply, hxy,
    transversalCorrection_pairing_isotropic B x y hyy]

theorem transversalFamily_nonorthogonal {d : ℕ}
    (B : LinearMap.BilinForm K V) (halt : B.IsAlt) (x y : Fin d → V)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (hyy : ∀ i j, B (y i) (y j) = 0) :
    NonorthogonalFamily B (transversalFamily B x y) := by
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j =>
      rw [← halt.neg_eq, transversalFamily_pairing_none B x y hxy hyy]
      exact neg_ne_zero.mpr one_ne_zero
  | some i =>
    cases j with
    | none =>
      rw [transversalFamily_pairing_none B x y hxy hyy]
      exact one_ne_zero
    | some j =>
      have hne : i ≠ j := fun h => hij (congrArg Option.some h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [transversalFamily_pairing_some B halt x y hxy hyy hlt]
        exact one_ne_zero
      · rw [← halt.neg_eq, transversalFamily_pairing_some B halt x y hxy hyy hgt]
        exact neg_ne_zero.mpr one_ne_zero

theorem transversalFamily_pairing_vector {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (hyy : ∀ i j, B (y i) (y j) = 0) (i : Option (Fin d)) (j : Fin d) :
    B (transversalFamily B x y i) (y j) = if i = some j then 1 else 0 := by
  classical
  cases i with
  | none => simp [transversalFamily, LinearMap.sum_apply, hyy]
  | some i =>
    simp [transversalFamily, LinearMap.add_apply, hxy,
      transversalCorrection_pairing_isotropic B x y hyy]

theorem transversalFamily_distinct_cosets {d : ℕ}
    (B : LinearMap.BilinForm K V) (x y : Fin d → V)
    (hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0)
    (U : Submodule K V) (hy : ∀ i, y i ∈ U)
    (hU : ∀ u ∈ U, ∀ v ∈ U, B u v = 0) :
    ∀ i j, i ≠ j → transversalFamily B x y i - transversalFamily B x y j ∉ U := by
  have hyy : ∀ i j, B (y i) (y j) = 0 := fun i j => hU _ (hy i) _ (hy j)
  intro i j hij hmem
  have hpair (k : Fin d) :
      (if i = some k then (1 : K) else 0) = if j = some k then 1 else 0 := by
    have hz := hU _ hmem _ (hy k)
    rw [LinearMap.BilinForm.sub_left,
      transversalFamily_pairing_vector B x y hxy hyy,
      transversalFamily_pairing_vector B x y hxy hyy] at hz
    exact sub_eq_zero.mp hz
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some j => simpa using hpair j
  | some i =>
    cases j with
    | none => simpa using hpair i
    | some j =>
      have hne : j ≠ i := fun h => hij (congrArg Option.some h.symm)
      simpa [hne] using hpair i

theorem exists_transversal_clique [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (halt : B.IsAlt) (hB : B.Nondegenerate)
    (U : Submodule K V) (hU : ∀ u ∈ U, ∀ v ∈ U, B u v = 0)
    {d : ℕ} (hd : d ≤ finrank K U) :
    ∃ f : Fin (d + 1) → V, NonorthogonalFamily B f ∧
      ∀ i j, i ≠ j → f i - f j ∉ U := by
  classical
  let b := finBasis K U
  obtain ⟨a, ha⟩ := exists_dual_vectors B hB U b
  let x : Fin d → V := fun i => a (Fin.castLE hd i)
  let y : Fin d → V := fun i => b (Fin.castLE hd i)
  have hxy : ∀ i j, B (x i) (y j) = if i = j then 1 else 0 := by
    intro i j
    dsimp [x, y]
    rw [ha]
    simp [Finsupp.single_apply, eq_comm]
  have hy : ∀ i, y i ∈ U := fun i => (b (Fin.castLE hd i)).2
  have hyy : ∀ i j, B (y i) (y j) = 0 := fun i j => hU _ (hy i) _ (hy j)
  let e : Option (Fin d) ≃ Fin (d + 1) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨transversalFamily B x y ∘ e.symm, ?_, ?_⟩
  · exact (transversalFamily_nonorthogonal B halt x y hxy hyy).comp e.symm.injective
  · intro i j hij
    exact transversalFamily_distinct_cosets B x y hxy U hy hU _ _
      (fun h => hij (e.symm.injective h))

end Erdos117

-- module ErdosProblems.Erdos117.CentralForm

namespace Erdos117

variable (G : Type*) [Group G] (p : ℕ)

structure AlternatingBicharacter where
  toFun : G → G → ZMod p
  mul_left : ∀ x y z, toFun (x * y) z = toFun x z + toFun y z
  mul_right : ∀ x y z, toFun x (y * z) = toFun x y + toFun x z
  self : ∀ x, toFun x x = 0

namespace AlternatingBicharacter

variable {G p} (β : AlternatingBicharacter G p)

theorem one_left (x : G) : β.toFun 1 x = 0 := by
  have h := β.mul_left 1 1 x
  simpa using h

theorem one_right (x : G) : β.toFun x 1 = 0 := by
  have h := β.mul_right x 1 1
  simpa using h

theorem neg_swap (x y : G) : -β.toFun x y = β.toFun y x := by
  have h := β.self (x * y)
  rw [β.mul_left, β.mul_right, β.mul_right, β.self, β.self, zero_add, add_zero] at h
  exact (eq_neg_of_add_eq_zero_right h).symm

def rowHom : Additive G →+ (G → ZMod p) where
  toFun x := β.toFun x.toMul
  map_zero' := funext β.one_left
  map_add' x y := funext (β.mul_left x.toMul y.toMul)

def rowSpace : Submodule (ZMod p) (G → ZMod p) :=
  AddSubgroup.toZModSubmodule p β.rowHom.range

def row (x : G) : β.rowSpace := ⟨β.toFun x, ⟨Additive.ofMul x, rfl⟩⟩

theorem row_surjective : Function.Surjective β.row := by
  intro v
  obtain ⟨x, hx⟩ := v.2
  exact ⟨x.toMul, Subtype.ext hx⟩

@[simp] theorem row_apply (x y : G) : (β.row x).val y = β.toFun x y := rfl

@[simp] theorem row_one : β.row 1 = 0 := Subtype.ext (funext β.one_left)

@[simp] theorem row_mul (x y : G) : β.row (x * y) = β.row x + β.row y :=
  Subtype.ext (funext (β.mul_left x y))

noncomputable def representative (v : β.rowSpace) : G := (β.row_surjective v).choose

@[simp] theorem row_representative (v : β.rowSpace) : β.row (β.representative v) = v :=
  (β.row_surjective v).choose_spec

noncomputable def pairing (v w : β.rowSpace) : ZMod p := v.val (β.representative w)

theorem pairing_row_right (v : β.rowSpace) (x : G) : β.pairing v (β.row x) = v.val x := by
  obtain ⟨a, rfl⟩ := β.row_surjective v
  have h := congrArg (fun v : β.rowSpace => v.val a) (β.row_representative (β.row x))
  change β.toFun (β.representative (β.row x)) a = β.toFun x a at h
  change β.toFun a (β.representative (β.row x)) = β.toFun a x
  rw [← β.neg_swap a (β.representative (β.row x)), ← β.neg_swap a x] at h
  exact neg_injective h

@[simp] theorem pairing_row (x y : G) :
    β.pairing (β.row x) (β.row y) = β.toFun x y := β.pairing_row_right _ _

theorem pairing_neg_swap (v w : β.rowSpace) : -β.pairing v w = β.pairing w v := by
  obtain ⟨x, rfl⟩ := β.row_surjective v
  obtain ⟨y, rfl⟩ := β.row_surjective w
  simpa only [pairing_row] using β.neg_swap x y

noncomputable def pairingAddHom (v : β.rowSpace) : β.rowSpace →+ ZMod p where
  toFun := β.pairing v
  map_zero' := by
    rw [← β.row_one, β.pairing_row_right]
    obtain ⟨x, rfl⟩ := β.row_surjective v
    exact β.one_right x
  map_add' w z := by
    rw [← β.pairing_neg_swap, ← β.pairing_neg_swap w v, ← β.pairing_neg_swap z v]
    exact neg_add _ _

noncomputable def form : LinearMap.BilinForm (ZMod p) β.rowSpace where
  toFun v := (β.pairingAddHom v).toZModLinearMap p
  map_add' _ _ := LinearMap.ext (fun _ => rfl)
  map_smul' _ _ := LinearMap.ext (fun _ => rfl)

@[simp] theorem form_apply (v w : β.rowSpace) : β.form v w = β.pairing v w := rfl

theorem form_isAlt : β.form.IsAlt := by
  intro v
  obtain ⟨x, rfl⟩ := β.row_surjective v
  simpa only [form_apply, pairing_row] using β.self x

theorem form_nondegenerate : β.form.Nondegenerate := by
  apply β.form_isAlt.isRefl.nondegenerate_iff_separatingLeft.mpr
  intro v hv
  apply Subtype.ext
  funext x
  exact (β.pairing_row_right v x).symm.trans (hv (β.row x))

def rowMonoidHom : G →* Multiplicative β.rowSpace where
  toFun x := Multiplicative.ofAdd (β.row x)
  map_one' := β.row_one
  map_mul' := β.row_mul

def subgroupOfSubspace (W : Submodule (ZMod p) β.rowSpace) : Subgroup G :=
  W.toAddSubgroup.toSubgroup.comap β.rowMonoidHom

@[simp] theorem mem_subgroupOfSubspace (W : Submodule (ZMod p) β.rowSpace) (x : G) :
    x ∈ β.subgroupOfSubspace W ↔ β.row x ∈ W := Iff.rfl

theorem form_rank [Finite G] [Fact p.Prime] :
    Module.finrank (ZMod p) β.form.range = Module.finrank (ZMod p) β.rowSpace := by
  classical
  let := Fintype.ofFinite G
  have h := β.form.finrank_range_add_finrank_ker
  rw [β.form_nondegenerate.ker_eq_bot] at h
  simpa using h

theorem exists_subgroup_cover [Finite G] [Fact p.Prime] :
    ∃ A : Fin (p ^ (Module.finrank (ZMod p) β.rowSpace / 2) + 1) → Subgroup G,
      (∀ x, ∃ i, x ∈ A i) ∧
      ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, β.toFun x y = 0 := by
  classical
  let := Fintype.ofFinite G
  have hcover := exists_isotropic_cover β.form β.form_isAlt
  rw [β.form_rank] at hcover
  obtain ⟨W, hW⟩ := hcover
  refine ⟨fun i => β.subgroupOfSubspace (W i), ?_, ?_⟩
  · intro x
    exact hW.2 (β.row x)
  · intro i x hx y hy
    rw [← β.pairing_row, ← β.form_apply]
    exact hW.1 i (β.row x) hx (β.row y) hy

theorem clique_card_le [Fact p.Prime] {n : ℕ} (hn : NoncommutingBound G n)
    (hcomm : ∀ x y, Commute x y → β.toFun x y = 0)
    {ι : Type*} [Fintype ι] {f : ι → β.rowSpace} (hf : NonorthogonalFamily β.form f) :
    Fintype.card ι ≤ n := by
  classical
  let a : ι → G := fun i => β.representative (f i)
  have ha : ∀ i j, i ≠ j → ¬Commute (a i) (a j) := by
    intro i j hij hc
    apply hf i j hij
    have heq := hcomm (a i) (a j) hc
    rw [← β.pairing_row, β.row_representative, β.row_representative] at heq
    exact heq
  have hinj : Function.Injective a := by
    intro i j h
    by_contra hij
    exact ha i j hij (h ▸ Commute.refl _)
  have h := hn (Finset.univ.image a) (by
    intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ha i j (fun h => hxy (congrArg a h)))
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h

theorem scalar_credit_bound [Finite G] [Fact p.Prime]
    {n : ℕ} (hn : NoncommutingBound G n)
    (hcomm : ∀ x y, Commute x y → β.toFun x y = 0) :
    scalarCreditRate p * (Module.finrank (ZMod p) β.rowSpace / 2) ≤ n - 1 + scalarDefect p := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨c, f, hf, hcredit⟩ := exists_scalar_credit β.form β.form_isAlt
  have hc := β.clique_card_le hn hcomm hf
  rw [Fintype.card_fin] at hc
  rw [β.form_rank] at hcredit
  omega

end AlternatingBicharacter

open scoped commutatorElement

variable {G p}

def centralCommutator (N : Subgroup G) (hD : commutator G ≤ N) (x y : G) : N :=
  ⟨⁅x, y⁆, hD (Subgroup.commutator_mem_commutator
    (Subgroup.mem_top _) (Subgroup.mem_top _))⟩

theorem centralCommutator_mul_left (N : Subgroup G) (hD : commutator G ≤ N)
    (hN : N ≤ Subgroup.center G) (x y z : G) :
    centralCommutator N hD (x * y) z =
      centralCommutator N hD x z * centralCommutator N hD y z := by
  have hc (a b c : G) : c * ⁅a, b⁆ = ⁅a, b⁆ * c :=
    Subgroup.mem_center_iff.mp (hN (centralCommutator N hD a b).2) c
  apply Subtype.ext
  change ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆
  rw [commutatorElement_mul_left_eq_conj_mul, hc y z x, mul_inv_cancel_right]
  exact (hc y z ⁅x, z⁆).symm

theorem centralCommutator_mul_right (N : Subgroup G) (hD : commutator G ≤ N)
    (hN : N ≤ Subgroup.center G) (x y z : G) :
    centralCommutator N hD x (y * z) =
      centralCommutator N hD x y * centralCommutator N hD x z := by
  have hc : y * ⁅x, z⁆ = ⁅x, z⁆ * y :=
    Subgroup.mem_center_iff.mp (hN (centralCommutator N hD x z).2) y
  apply Subtype.ext
  change ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆
  calc
    ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
      rw [commutatorElement_mul_right_eq_mul_conj]
      group
    _ = ⁅x, y⁆ * ⁅x, z⁆ := by rw [hc, mul_inv_cancel_right]

end Erdos117

-- module ErdosProblems.Erdos117.CentralSeries

namespace Erdos117

theorem exists_prime_character {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommGroup A] [Finite A] [Nontrivial A] (hA : IsPGroup p A) :
    ∃ χ : A →* Multiplicative (ZMod p), Function.Surjective χ ∧
      χ.ker.index = p ∧ Nat.card χ.ker * p = Nat.card A := by
  classical
  obtain ⟨M, hM⟩ := IsCoatomic.exists_coatom (α := Subgroup A)
  have : Nontrivial (A ⧸ M) := not_subsingleton_iff_nontrivial.mp (fun h =>
    hM.ne_top (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  have : IsSimpleOrder (Set.Ici M) := Set.isSimpleOrder_Ici_iff_isCoatom.mpr hM
  let eM : Subgroup (A ⧸ M) ≃o Set.Ici M := QuotientGroup.comapMk'OrderIso M
  have : IsSimpleOrder (Subgroup (A ⧸ M)) :=
    eM.isSimpleOrder_iff.mpr inferInstance
  have : IsSimpleGroup (A ⧸ M) :=
    ⟨fun H _ => IsSimpleOrder.eq_bot_or_eq_top H⟩
  have hprime : (Nat.card (A ⧸ M)).Prime := IsSimpleGroup.prime_card
  have hdiv : p ∣ Nat.card (A ⧸ M) :=
    ((hA.to_quotient M).card_eq_or_dvd).resolve_left hprime.ne_one
  have hcard : Nat.card (A ⧸ M) = p :=
    ((Nat.dvd_prime hprime).mp hdiv |>.resolve_left (Fact.out : p.Prime).ne_one).symm
  let e : (A ⧸ M) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hcard (by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let χ := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hχ : Function.Surjective χ := e.surjective.comp (QuotientGroup.mk'_surjective M)
  have hindex : χ.ker.index = p := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ,
      Nat.card_congr Subgroup.topEquiv.toEquiv]
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine ⟨χ, hχ, hindex, ?_⟩
  calc
    Nat.card χ.ker * p = Nat.card χ.ker * χ.ker.index := congrArg (Nat.card χ.ker * ·) hindex.symm
    _ = Nat.card A := χ.ker.card_mul_index

theorem exists_prime_series {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommGroup A] [Finite A] (hA : IsPGroup p A) :
    ∃ (L : ℕ) (S : ℕ → Subgroup A), S 0 = ⊤ ∧ S L = ⊥ ∧
      (∀ j < L, S (j + 1) ≤ S j ∧ (S (j + 1)).relIndex (S j) = p) ∧
      Nat.card A = p ^ L := by
  classical
  generalize hcard : Nat.card A = d
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    rcases subsingleton_or_nontrivial A with htriv | hnontriv
    · let := htriv
      refine ⟨0, fun _ => ⊤, rfl, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
      · ext x
        simp only [Subgroup.mem_top, Subgroup.mem_bot, true_iff]
        exact Subsingleton.elim _ _
      · rw [← hcard, pow_zero]
        exact Nat.card_eq_one_iff_unique.mpr ⟨htriv, ⟨1⟩⟩
    · let := hnontriv
      obtain ⟨χ, hχ, hindex, hmul⟩ := exists_prime_character hA
      let M := χ.ker
      have hMlt : Nat.card M < d := by
        have hpos : 0 < Nat.card M := Nat.card_pos
        have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
        dsimp [M] at hpos ⊢
        nlinarith
      obtain ⟨L, S, hS0, hSL, hstep, hcardM⟩ :=
        ih (Nat.card M) hMlt (hA.of_injective M.subtype M.subtype_injective) rfl
      let T : ℕ → Subgroup A
        | 0 => ⊤
        | j + 1 => (S j).map M.subtype
      refine ⟨L + 1, T, rfl, ?_, ?_, ?_⟩
      · change (S L).map M.subtype = ⊥
        rw [hSL, Subgroup.map_bot]
      · intro j hj
        cases j with
        | zero =>
          refine ⟨le_top, ?_⟩
          change ((S 0).map M.subtype).relIndex ⊤ = p
          rw [hS0, ← MonoidHom.range_eq_map, M.range_subtype, Subgroup.relIndex_top_right]
          exact hindex
        | succ j =>
          obtain ⟨hinc, hidx⟩ := hstep j (by omega)
          refine ⟨Subgroup.map_mono hinc, ?_⟩
          change ((S (j + 1)).map M.subtype).relIndex ((S j).map M.subtype) = p
          rw [Subgroup.relIndex_map_map_of_injective _ _ M.subtype_injective]
          exact hidx
      · rw [← hcard, ← hmul]
        change Nat.card M * p = p ^ (L + 1)
        rw [hcardM, pow_succ]

theorem exists_character_of_prime_index {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommGroup A] (M : Subgroup A) (hM : M.index = p) :
    ∃ χ : A →* Multiplicative (ZMod p), Function.Surjective χ ∧ χ.ker = M := by
  classical
  let e : (A ⧸ M) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hM (by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])
  let χ := e.toMonoidHom.comp (QuotientGroup.mk' M)
  refine ⟨χ, e.surjective.comp (QuotientGroup.mk'_surjective M), ?_⟩
  ext x
  change e ((QuotientGroup.mk' M) x) = 1 ↔ x ∈ M
  rw [← e.map_one, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff x

theorem exists_central_prime_series {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (N : Subgroup G)
    (hN : N ≤ Subgroup.center G) (hP : IsPGroup p N) :
    ∃ (L : ℕ) (S : ℕ → Subgroup G), S 0 = N ∧ S L = ⊥ ∧
      (∀ j, S j ≤ N) ∧
      (∀ j < L, S (j + 1) ≤ S j ∧ (S (j + 1)).relIndex (S j) = p) ∧
      Nat.card N = p ^ L := by
  let : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hN y.2) x) }
  obtain ⟨L, S, hS0, hSL, hstep, hcard⟩ := exists_prime_series hP
  refine ⟨L, fun j => (S j).map N.subtype, ?_, ?_, ?_, ?_, hcard⟩
  · change (S 0).map N.subtype = N
    rw [hS0, ← MonoidHom.range_eq_map, N.range_subtype]
  · change (S L).map N.subtype = ⊥
    rw [hSL, Subgroup.map_bot]
  · intro j x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    exact y.2
  · intro j hj
    refine ⟨Subgroup.map_mono (hstep j hj).1, ?_⟩
    rw [Subgroup.relIndex_map_map_of_injective _ _ N.subtype_injective]
    exact (hstep j hj).2

end Erdos117

-- module ErdosProblems.Erdos117.CoverTree

namespace Erdos117

variable {G : Type*} [Group G]

theorem hasAbelianCover_of_subgroup_cover {r k : ℕ} (A : Fin r → Subgroup G)
    (hcover : ∀ x, ∃ i, x ∈ A i) (hA : ∀ i, HasAbelianCover (A i) k) :
    HasAbelianCover G (r * k) := by
  classical
  choose B hB using hA
  let C : Fin r × Fin k → Subgroup G := fun i => (B i.1 i.2).map (A i.1).subtype
  have hC : AbelianCover G (Fin r × Fin k) C := by
    constructor
    · intro i
      have := (hB i.1).1 i.2
      exact Subgroup.map_isMulCommutative (H := B i.1 i.2) (A i.1).subtype
    · intro x
      obtain ⟨i, hi⟩ := hcover x
      obtain ⟨j, hj⟩ := (hB i).2 ⟨x, hi⟩
      exact ⟨(i, j), Subgroup.mem_map.mpr ⟨⟨x, hi⟩, hj, rfl⟩⟩
  let e : (Fin r × Fin k) ≃ Fin (r * k) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun i => C (e.symm i), (fun i => hC.1 _), ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hC.2 x
  exact ⟨e i, by simpa using hi⟩

theorem hasAbelianCover_of_nested_cover (A : Subgroup G) {r k : ℕ}
    (C : Fin r → Subgroup G) (hle : ∀ i, C i ≤ A)
    (hcover : ∀ x ∈ A, ∃ i, x ∈ C i) (hC : ∀ i, HasAbelianCover (C i) k) :
    HasAbelianCover A (r * k) := by
  apply hasAbelianCover_of_subgroup_cover (fun i => (C i).subgroupOf A)
  · intro x
    exact hcover x x.2
  · intro i
    exact hasAbelianCover_mulEquiv (Subgroup.subgroupOfEquivOfLe (hle i)).symm (hC i)

inductive ScalarCoverTree (G : Type*) [Group G] (p : ℕ) : Subgroup G → ℕ → Type _
  | leaf (A : Subgroup G) (hA : IsMulCommutative A) : ScalarCoverTree G p A 0
  | node (A : Subgroup G) (m : ℕ) {L : ℕ}
      (C : Fin (p ^ m + 1) → Subgroup G) (hle : ∀ i, C i ≤ A)
      (hcover : ∀ x ∈ A, ∃ i, x ∈ C i)
      (children : ∀ i, ScalarCoverTree G p (C i) L) : ScalarCoverTree G p A (L + 1)

namespace ScalarCoverTree

variable {p : ℕ}

def Branch {A : Subgroup G} {L : ℕ} (t : ScalarCoverTree G p A L) :
    List (Subgroup G × ℕ) → Prop :=
  match t with
  | .leaf _ _ => fun b => b = []
  | .node A m _ _ _ children => fun b =>
      ∃ i c, (children i).Branch c ∧ b = (A, m) :: c

def cost (p : ℕ) (b : List (Subgroup G × ℕ)) : ℕ :=
  (b.map (fun x => p ^ x.2 + 1)).prod

def Satisfies (P : ℕ → Subgroup G → ℕ → Prop) {A : Subgroup G} {L : ℕ}
    (t : ScalarCoverTree G p A L) (j : ℕ) : Prop :=
  match t with
  | .leaf _ _ => True
  | .node A m _ _ _ children => P j A m ∧ ∀ i, (children i).Satisfies P (j + 1)

theorem branch_length {A : Subgroup G} {L : ℕ} (t : ScalarCoverTree G p A L)
    {b : List (Subgroup G × ℕ)} (hb : t.Branch b) : b.length = L := by
  induction t generalizing b with
  | leaf A hA => rw [hb]; rfl
  | node A m C hle hcover children ih =>
    obtain ⟨i, c, hc, rfl⟩ := hb
    simp only [List.length_cons, ih i hc]

theorem branch_le_root {A : Subgroup G} {L : ℕ} (t : ScalarCoverTree G p A L)
    {b : List (Subgroup G × ℕ)} (hb : t.Branch b) : ∀ a ∈ b, a.1 ≤ A := by
  induction t generalizing b with
  | leaf A hA => simp [Branch] at hb; simp [hb]
  | node A m C hle hcover children ih =>
    obtain ⟨i, c, hc, rfl⟩ := hb
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · exact (ih i hc a ha).trans (hle i)

theorem satisfies_branch {P : ℕ → Subgroup G → ℕ → Prop}
    {A : Subgroup G} {L j : ℕ} (t : ScalarCoverTree G p A L)
    (ht : t.Satisfies P j) {b : List (Subgroup G × ℕ)} (hb : t.Branch b) :
    ∀ i : Fin b.length, P (j + i.val) (b.get i).1 (b.get i).2 := by
  induction t generalizing j b with
  | leaf A hA =>
    subst b
    exact fun i => Fin.elim0 i
  | node A m C hle hcover children ih =>
    obtain ⟨k, c, hc, rfl⟩ := hb
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using ht.1
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih k (ht.2 k) hc i

theorem branch_antitone {A : Subgroup G} {L : ℕ} (t : ScalarCoverTree G p A L)
    {b : List (Subgroup G × ℕ)} (hb : t.Branch b) :
    Antitone (fun i : Fin b.length => (b.get i).1) := by
  induction t generalizing b with
  | leaf A hA =>
    subst b
    exact fun i => Fin.elim0 i
  | node A m C hle hcover children ih =>
    obtain ⟨k, c, hc, rfl⟩ := hb
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j =>
        let jj : Fin c.length := ⟨j, by simp only [List.length_cons] at hj; omega⟩
        exact ((children k).branch_le_root hc (c.get jj) (List.get_mem c jj)).trans (hle k)
    | succ i =>
      cases j with
      | zero => exact (Nat.not_succ_le_zero i hij).elim
      | succ j =>
        let ii : Fin c.length := ⟨i, by simp only [List.length_cons] at hi; omega⟩
        let jj : Fin c.length := ⟨j, by simp only [List.length_cons] at hj; omega⟩
        exact ih k hc (show ii ≤ jj from by simpa [ii, jj, Fin.le_iff_val_le_val] using hij)

theorem exists_branch_cover {A : Subgroup G} {L : ℕ} (t : ScalarCoverTree G p A L) :
    ∃ b, t.Branch b ∧ HasAbelianCover A (cost p b) := by
  classical
  induction t with
  | leaf A hA =>
    let := hA
    refine ⟨[], rfl, ?_⟩
    apply (hasAbelianCover_iff_coloring 1).mpr
    exact ⟨fun _ => 0, fun x y _ => mul_comm' x y⟩
  | node A m C hle hcover children ih =>
    choose b hb hB using ih
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => cost p (b i))
      Finset.univ_nonempty
    refine ⟨(A, m) :: b i, ⟨i, b i, hb i, rfl⟩, ?_⟩
    change HasAbelianCover A ((p ^ m + 1) * cost p (b i))
    apply hasAbelianCover_of_nested_cover A C hle hcover
    intro j
    exact hasAbelianCover_mono (hB j) (hmax j (Finset.mem_univ j))

theorem cost_le (hp : 1 ≤ p) (b : List (Subgroup G × ℕ)) :
    cost p b ≤ 2 ^ b.length * p ^ (b.map Prod.snd).sum := by
  induction b with
  | nil => simp [cost]
  | cons a b ih =>
    have hpw : 1 ≤ p ^ a.2 := one_le_pow₀ hp
    calc
      cost p (a :: b) = (p ^ a.2 + 1) * cost p b := rfl
      _ ≤ (2 * p ^ a.2) * (2 ^ b.length * p ^ (b.map Prod.snd).sum) :=
        Nat.mul_le_mul (by omega) ih
      _ = 2 ^ (a :: b).length * p ^ ((a :: b).map Prod.snd).sum := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, pow_succ, pow_add]
        ring

theorem exists_branch_exponential_cover (hp : 1 ≤ p)
    {A : Subgroup G} {L : ℕ} (t : ScalarCoverTree G p A L) :
    ∃ b, t.Branch b ∧ HasAbelianCover A (2 ^ L * p ^ (b.map Prod.snd).sum) := by
  obtain ⟨b, hb, hcover⟩ := t.exists_branch_cover
  refine ⟨b, hb, hasAbelianCover_mono hcover ?_⟩
  simpa only [t.branch_length hb] using cost_le hp b

end ScalarCoverTree

end Erdos117

-- module ErdosProblems.Erdos117.CentralRecursion

namespace Erdos117

open scoped commutatorElement

variable {G : Type*} [Group G] {p : ℕ}

def subgroupCommutatorValue (A N : Subgroup G) (hD : ⁅A, A⁆ ≤ N) (x y : A) : N :=
  ⟨⁅(x : G), (y : G)⁆, hD (Subgroup.commutator_mem_commutator x.2 y.2)⟩

theorem subgroupCommutatorValue_mul_left (A N : Subgroup G) (hD : ⁅A, A⁆ ≤ N)
    (hN : N ≤ Subgroup.center G) (x y z : A) :
    subgroupCommutatorValue A N hD (x * y) z =
      subgroupCommutatorValue A N hD x z * subgroupCommutatorValue A N hD y z := by
  have hc (a b : A) (c : G) : c * ⁅(a : G), (b : G)⁆ = ⁅(a : G), (b : G)⁆ * c :=
    Subgroup.mem_center_iff.mp (hN (subgroupCommutatorValue A N hD a b).2) c
  apply Subtype.ext
  change ⁅(x : G) * y, (z : G)⁆ = ⁅(x : G), (z : G)⁆ * ⁅(y : G), (z : G)⁆
  rw [commutatorElement_mul_left_eq_conj_mul, hc y z x, mul_inv_cancel_right]
  exact (hc y z ⁅(x : G), (z : G)⁆).symm

theorem subgroupCommutatorValue_mul_right (A N : Subgroup G) (hD : ⁅A, A⁆ ≤ N)
    (hN : N ≤ Subgroup.center G) (x y z : A) :
    subgroupCommutatorValue A N hD x (y * z) =
      subgroupCommutatorValue A N hD x y * subgroupCommutatorValue A N hD x z := by
  have hc : (y : G) * ⁅(x : G), (z : G)⁆ = ⁅(x : G), (z : G)⁆ * y :=
    Subgroup.mem_center_iff.mp (hN (subgroupCommutatorValue A N hD x z).2) y
  apply Subtype.ext
  change ⁅(x : G), (y : G) * z⁆ = ⁅(x : G), (y : G)⁆ * ⁅(x : G), (z : G)⁆
  calc
    ⁅(x : G), (y : G) * z⁆ = ⁅(x : G), (y : G)⁆ *
        ((y : G) * ⁅(x : G), (z : G)⁆ * (y : G)⁻¹) := by
      rw [commutatorElement_mul_right_eq_mul_conj]
      group
    _ = ⁅(x : G), (y : G)⁆ * ⁅(x : G), (z : G)⁆ := by
      rw [hc, mul_inv_cancel_right]

def subgroupCentralBicharacter (A N : Subgroup G) (hD : ⁅A, A⁆ ≤ N)
    (hN : N ≤ Subgroup.center G) (χ : N →* Multiplicative (ZMod p)) :
    AlternatingBicharacter A p where
  toFun x y := (χ (subgroupCommutatorValue A N hD x y)).toAdd
  mul_left x y z := by rw [subgroupCommutatorValue_mul_left A N hD hN, map_mul]; rfl
  mul_right x y z := by rw [subgroupCommutatorValue_mul_right A N hD hN, map_mul]; rfl
  self x := by
    have h : subgroupCommutatorValue A N hD x x = 1 :=
      Subtype.ext (commutatorElement_self (x : G))
    rw [h, map_one]
    rfl

theorem subgroupCentralBicharacter_zero_iff (A N K : Subgroup G) (hD : ⁅A, A⁆ ≤ N)
    (hN : N ≤ Subgroup.center G) (χ : N →* Multiplicative (ZMod p))
    (hχ : χ.ker = K.subgroupOf N) (x y : A) :
    (subgroupCentralBicharacter A N hD hN χ).toFun x y = 0 ↔
      ⁅(x : G), (y : G)⁆ ∈ K := by
  change subgroupCommutatorValue A N hD x y ∈ χ.ker ↔ _
  rw [hχ]
  rfl

theorem exists_central_descent [Finite G] [Fact p.Prime]
    (A N K : Subgroup G) (hD : ⁅A, A⁆ ≤ N) (hN : N ≤ Subgroup.center G)
    (χ : N →* Multiplicative (ZMod p)) (hχ : χ.ker = K.subgroupOf N) :
    let β := subgroupCentralBicharacter A N hD hN χ
    ∃ (m : ℕ) (C : Fin (p ^ m + 1) → Subgroup G),
      Module.finrank (ZMod p) β.rowSpace = 2 * m ∧
      (∀ i, C i ≤ A) ∧ (∀ x ∈ A, ∃ i, x ∈ C i) ∧ ∀ i, ⁅C i, C i⁆ ≤ K := by
  classical
  let β := subgroupCentralBicharacter A N hD hN χ
  let := Fintype.ofFinite A
  let m := Module.finrank (ZMod p) β.rowSpace / 2
  have hdim : Module.finrank (ZMod p) β.rowSpace = 2 * m := by
    obtain ⟨a, ha⟩ := even_finrank_of_nondegenerate_alt β.form β.form_isAlt β.form_nondegenerate
    dsimp [m]
    omega
  obtain ⟨B, hcover, hzero⟩ := β.exists_subgroup_cover
  refine ⟨m, fun i => (B i).map A.subtype, hdim, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    exact y.2
  · intro x hx
    obtain ⟨i, hi⟩ := hcover ⟨x, hx⟩
    exact ⟨i, Subgroup.mem_map.mpr ⟨⟨x, hx⟩, hi, rfl⟩⟩
  · intro i
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
    exact (subgroupCentralBicharacter_zero_iff A N K hD hN χ hχ a b).mp (hzero i a ha b hb)

structure CentralChain (G : Type*) [Group G] (p : ℕ) where
  length : ℕ
  term : ℕ → Subgroup G
  central : ∀ j, term j ≤ Subgroup.center G
  last : term length = ⊥
  step_le : ∀ j < length, term (j + 1) ≤ term j
  character : (j : Fin length) → term j →* Multiplicative (ZMod p)
  character_surjective : ∀ j, Function.Surjective (character j)
  character_ker : ∀ j, (character j).ker = (term (j + 1)).subgroupOf (term j)

theorem exists_derived_central_chain [Finite G] [Fact p.Prime]
    (hP : IsPGroup p G) (hcentral : commutator G ≤ Subgroup.center G) :
    ∃ D : CentralChain G p, D.term 0 = commutator G ∧
      Nat.card (commutator G) = p ^ D.length := by
  classical
  obtain ⟨L, S, hS0, hSL, hSN, hstep, hcard⟩ := exists_central_prime_series
    (commutator G) hcentral (hP.of_injective _ (commutator G).subtype_injective)
  have hc : ∀ j, S j ≤ Subgroup.center G := fun j => (hSN j).trans hcentral
  have hchar (j : Fin L) : ∃ χ : S j →* Multiplicative (ZMod p),
      Function.Surjective χ ∧ χ.ker = (S (j + 1)).subgroupOf (S j) := by
    let : CommGroup (S j) := { (inferInstance : Group (S j)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc j y.2) x) }
    exact exists_character_of_prime_index _ (hstep j j.2).2
  choose χ hχ hker using hchar
  let D : CentralChain G p := {
    length := L
    term := S
    central := hc
    last := hSL
    step_le := fun j hj => (hstep j hj).1
    character := χ
    character_surjective := hχ
    character_ker := hker }
  exact ⟨D, hS0, hcard⟩

namespace CentralChain

variable (D : CentralChain G p)

def NodeRank (j : ℕ) (A : Subgroup G) (m : ℕ) : Prop :=
  ∃ (hj : j < D.length) (hA : ⁅A, A⁆ ≤ D.term j),
    Module.finrank (ZMod p)
      (subgroupCentralBicharacter A (D.term j) hA (D.central j)
        (D.character ⟨j, hj⟩)).rowSpace = 2 * m

theorem exists_cover_tree [Finite G] [Fact p.Prime]
    {j L : ℕ} (hjL : j + L = D.length) (A : Subgroup G) (hA : ⁅A, A⁆ ≤ D.term j) :
    ∃ t : ScalarCoverTree G p A L, t.Satisfies D.NodeRank j := by
  classical
  induction L generalizing j A with
  | zero =>
    have hj : j = D.length := by omega
    have hcomm : IsMulCommutative A := by
      apply IsMulCommutative.of_comm
      intro x y
      apply Subtype.ext
      apply commutatorElement_eq_one_iff_mul_comm.mp
      have h := hA (Subgroup.commutator_mem_commutator x.2 y.2)
      rw [hj, D.last] at h
      exact h
    exact ⟨.leaf A hcomm, trivial⟩
  | succ L ih =>
    have hj : j < D.length := by omega
    obtain ⟨m, C, hdim, hle, hcover, hnext⟩ := exists_central_descent
      A (D.term j) (D.term (j + 1)) hA (D.central j)
      (D.character ⟨j, hj⟩) (D.character_ker ⟨j, hj⟩)
    have hchild (i : Fin (p ^ m + 1)) :
        ∃ t : ScalarCoverTree G p (C i) L, t.Satisfies D.NodeRank (j + 1) :=
      ih (by omega) (C i) (hnext i)
    choose children hchildren using hchild
    refine ⟨.node A m C hle hcover children, ?_⟩
    exact ⟨⟨hj, hA, hdim⟩, hchildren⟩

end CentralChain

theorem exists_class_two_branch_cover [Finite G] [Fact p.Prime]
    (hP : IsPGroup p G) (hcentral : commutator G ≤ Subgroup.center G) :
    ∃ (D : CentralChain G p) (b : List (Subgroup G × ℕ)),
      D.term 0 = commutator G ∧ Nat.card (commutator G) = p ^ D.length ∧
      b.length = D.length ∧ Antitone (fun i : Fin b.length => (b.get i).1) ∧
      (∀ i : Fin b.length, D.NodeRank i.val (b.get i).1 (b.get i).2) ∧
      HasAbelianCover G (2 ^ D.length * p ^ (b.map Prod.snd).sum) := by
  obtain ⟨D, hD0, hcard⟩ := exists_derived_central_chain hP hcentral
  have htop : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ D.term 0 := by
    change commutator G ≤ D.term 0
    rw [hD0]
  obtain ⟨t, ht⟩ := D.exists_cover_tree (j := 0) (L := D.length) (by omega) ⊤ htop
  obtain ⟨b, hb, hcover⟩ := t.exists_branch_exponential_cover
    (Nat.le_of_lt (Fact.out : p.Prime).one_lt)
  refine ⟨D, b, hD0, hcard, t.branch_length hb, t.branch_antitone hb, ?_, ?_⟩
  · intro i
    simpa only [Nat.zero_add] using t.satisfies_branch ht hb i
  · exact hasAbelianCover_mulEquiv Subgroup.topEquiv hcover

end Erdos117

-- module ErdosProblems.Erdos117.InteractionSpaces

namespace Erdos117

variable {p : ℕ} {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod p) V]

def subgroupImageSpace (f : G →* Multiplicative V) (H : Subgroup G) :
    Submodule (ZMod p) V :=
  AddSubgroup.toZModSubmodule p (H.map f).toAddSubgroup

@[simp] theorem mem_subgroupImageSpace (f : G →* Multiplicative V)
    (H : Subgroup G) (v : V) :
    v ∈ subgroupImageSpace (p := p) f H ↔ Multiplicative.ofAdd v ∈ H.map f := Iff.rfl

theorem card_subgroupImageSpace (f : G →* Multiplicative V) (H : Subgroup G) :
    Nat.card (subgroupImageSpace (p := p) f H) = Nat.card (H.map f) := rfl

theorem mem_subgroupImageSpace_iff (f : G →* Multiplicative V)
    (H : Subgroup G) (v : V) :
    v ∈ subgroupImageSpace (p := p) f H ↔ ∃ x ∈ H, (f x).toAdd = v := by
  rw [mem_subgroupImageSpace]
  exact Iff.rfl

def subgroupImageHom (f : G →* Multiplicative V) (H : Subgroup G) :
    H →* Multiplicative (subgroupImageSpace (p := p) f H) where
  toFun x := Multiplicative.ofAdd
    ⟨(f x).toAdd, (mem_subgroupImageSpace_iff f H _).mpr ⟨x, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one f)
  map_mul' x y := Subtype.ext (map_mul f (x : G) (y : G))

theorem subgroupImageHom_surjective (f : G →* Multiplicative V) (H : Subgroup G) :
    Function.Surjective (subgroupImageHom (p := p) f H) := by
  intro v
  obtain ⟨x, hx, heq⟩ := (mem_subgroupImageSpace_iff f H v.toAdd.val).mp v.toAdd.2
  exact ⟨⟨x, hx⟩, Subtype.ext heq⟩

theorem subgroupImageHom_ker_index [Fact p.Prime] [Finite V]
    (f : G →* Multiplicative V) (H : Subgroup G) :
    (subgroupImageHom (p := p) f H).ker.index =
      p ^ Module.finrank (ZMod p) (subgroupImageSpace (p := p) f H) := by
  classical
  let U := subgroupImageSpace (p := p) f H
  let := Fintype.ofFinite U
  rw [Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (subgroupImageHom_surjective (p := p) f H),
    Nat.card_congr Subgroup.topEquiv.toEquiv]
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]

theorem exists_nonorthogonal_family_in_subgroup [Fact p.Prime]
    (f : G →* Multiplicative V) (B : LinearMap.BilinForm (ZMod p) V)
    (H : Subgroup G) {ι : Type*} {a : ι → subgroupImageSpace (p := p) f H}
    (ha : NonorthogonalFamily (B.restrict (subgroupImageSpace (p := p) f H)) a) :
    ∃ b : ι → H, NonorthogonalFamily B (fun i => (f (b i)).toAdd) := by
  have hsurj := subgroupImageHom_surjective (p := p) f H
  choose b hb using fun i => hsurj (Multiplicative.ofAdd (a i))
  refine ⟨b, ?_⟩
  intro i j hij
  have hval (i : ι) : (f (b i)).toAdd = (a i).val := congrArg (fun v => v.toAdd.val) (hb i)
  change B (f (b i)).toAdd (f (b j)).toAdd ≠ 0
  rw [hval i, hval j]
  exact ha i j hij

theorem subgroupImageSpace_index [Fact p.Prime] [Finite V]
    (f : G →* Multiplicative V) (H : Subgroup G) :
    (H.map f).index = p ^ (Module.finrank (ZMod p) V -
      Module.finrank (ZMod p) (subgroupImageSpace (p := p) f H)) := by
  classical
  let U := subgroupImageSpace (p := p) f H
  let := Fintype.ofFinite V
  let := Fintype.ofFinite U
  have hU : Nat.card (H.map f) = p ^ Module.finrank (ZMod p) U := by
    rw [← card_subgroupImageSpace (p := p)]
    change Nat.card U = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hV : Nat.card (Multiplicative V) = p ^ Module.finrank (ZMod p) V := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have h := (H.map f).card_mul_index
  rw [hU, hV] at h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _)
  calc
    p ^ Module.finrank (ZMod p) U * (H.map f).index = p ^ Module.finrank (ZMod p) V := h
    _ = p ^ Module.finrank (ZMod p) U *
        p ^ (Module.finrank (ZMod p) V - Module.finrank (ZMod p) U) := by
      rw [← pow_add, Nat.add_sub_of_le (Submodule.finrank_le U)]

theorem subgroupImageSpace_codim_le [Fact p.Prime] [Finite G] [Finite V]
    (f : G →* Multiplicative V) (hf : Function.Surjective f)
    (H : Subgroup G) {c : ℕ} (hH : H.index ≤ p ^ c) :
    Module.finrank (ZMod p) V -
      Module.finrank (ZMod p) (subgroupImageSpace (p := p) f H) ≤ c := by
  have hindex : (H.map f).index ≤ H.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H)))
      (H.index_map_dvd hf)
  have h := hindex.trans hH
  rw [subgroupImageSpace_index (p := p)] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h

theorem subgroupImageSpace_rank_loss [Fact p.Prime] [Finite G] [Finite V]
    (f : G →* Multiplicative V) (hf : Function.Surjective f)
    (B : LinearMap.BilinForm (ZMod p) V) (hB : B.Nondegenerate) (hrefl : B.IsRefl)
    (H : Subgroup G) {c : ℕ} (hH : H.index ≤ p ^ c) :
    Module.finrank (ZMod p) V ≤
      Module.finrank (ZMod p) (B.restrict (subgroupImageSpace (p := p) f H)).range + 2 * c := by
  have hcodim := subgroupImageSpace_codim_le f hf H hH
  have hrank := finrank_le_restrict_rank_add_twice_codim B hB hrefl
    (subgroupImageSpace (p := p) f H)
  omega

theorem exists_restricted_scalar_family [Fact p.Prime] [Finite G] [Finite V]
    (f : G →* Multiplicative V) (hf : Function.Surjective f)
    (B : LinearMap.BilinForm (ZMod p) V) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (H : Subgroup G) {q : ℕ} (hH : H.index ≤ p ^ q) :
    ∃ (c : ℕ) (a : Fin (c + 1) → H),
      NonorthogonalFamily B (fun i => (f (a i)).toAdd) ∧
      scalarCreditRate p * (Module.finrank (ZMod p) V / 2) ≤
        c + scalarDefect p + scalarCreditRate p * q := by
  let U := subgroupImageSpace (p := p) f H
  obtain ⟨c, a, ha, hcredit⟩ := exists_scalar_credit (B.restrict U) (fun x => halt x)
  obtain ⟨b, hb⟩ := exists_nonorthogonal_family_in_subgroup f B H ha
  refine ⟨c, b, hb, ?_⟩
  have hrank := subgroupImageSpace_rank_loss f hf B hB halt.isRefl H hH
  have hhalf : Module.finrank (ZMod p) V / 2 ≤
      Module.finrank (ZMod p) (B.restrict U).range / 2 + q := by
    dsimp [U]
    omega
  calc
    scalarCreditRate p * (Module.finrank (ZMod p) V / 2) ≤
        scalarCreditRate p * (Module.finrank (ZMod p) (B.restrict U).range / 2 + q) :=
      Nat.mul_le_mul_left _ hhalf
    _ = scalarCreditRate p * (Module.finrank (ZMod p) (B.restrict U).range / 2) +
        scalarCreditRate p * q := Nat.mul_add _ _ _
    _ ≤ c + scalarDefect p + scalarCreditRate p * q := Nat.add_le_add_right hcredit _

theorem exists_restricted_scalar_clique [Fact p.Prime] [Finite G] [Finite V]
    (f : G →* Multiplicative V) (hf : Function.Surjective f)
    (B : LinearMap.BilinForm (ZMod p) V) (hB : B.Nondegenerate) (halt : B.IsAlt)
    (hcomm : ∀ x y : G, Commute x y → B (f x).toAdd (f y).toAdd = 0)
    (H : Subgroup G) {q : ℕ} (hH : H.index ≤ p ^ q) :
    ∃ (c : ℕ) (a : Fin (c + 1) → H),
      (∀ i j, i ≠ j → ¬Commute (a i) (a j)) ∧
      scalarCreditRate p * (Module.finrank (ZMod p) V / 2) ≤
        c + scalarDefect p + scalarCreditRate p * q := by
  obtain ⟨c, a, ha, hcredit⟩ := exists_restricted_scalar_family f hf B hB halt H hH
  exact ⟨c, a, fun i j hij hc => ha i j hij (hcomm _ _ (hc.map H.subtype)), hcredit⟩

end Erdos117

-- module ErdosProblems.Erdos117.CliqueComposition

namespace Erdos117

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem commutator_mul_left_of_class_two (hG : commutator G ≤ Subgroup.center G)
    (x y z : G) : ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ :=
  congrArg Subtype.val (centralCommutator_mul_left (Subgroup.center G) hG le_rfl x y z)

theorem commutator_mul_right_of_class_two (hG : commutator G ≤ Subgroup.center G)
    (x y z : G) : ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ :=
  congrArg Subtype.val (centralCommutator_mul_right (Subgroup.center G) hG le_rfl x y z)

theorem commutator_mul_mul_of_cross_commute (hG : commutator G ≤ Subgroup.center G)
    {a b c d : G} (had : Commute a d) (hcb : Commute c b) :
    ⁅a * c, b * d⁆ = ⁅a, b⁆ * ⁅c, d⁆ := by
  rw [commutator_mul_left_of_class_two hG, commutator_mul_right_of_class_two hG,
    commutator_mul_right_of_class_two hG, had.commutator_eq, hcb.commutator_eq,
    mul_one, one_mul]

theorem commutator_same_anchor (hG : commutator G ≤ Subgroup.center G)
    {a x y : G} (hx : Commute a x) (hy : Commute a y) :
    ⁅a * x, a * y⁆ = ⁅x, y⁆ := by
  rw [commutator_mul_mul_of_cross_commute hG hy hx.symm,
    commutatorElement_self, one_mul]

theorem mul_not_one_of_notMem_of_mem (K : Subgroup G) {x y : G}
    (hx : x ∉ K) (hy : y ∈ K) : x * y ≠ 1 := by
  intro h
  apply hx
  rw [eq_inv_of_mul_eq_one_left h]
  exact K.inv_mem hy

theorem layered_product_clique (hG : commutator G ≤ Subgroup.center G)
    (K : Subgroup G) {ι κ : Type*} (t : ι → G) (d : κ → G)
    (ht : ∀ i j, i ≠ j → ⁅t i, t j⁆ ∉ K)
    (hd : ∀ i j, i ≠ j → ¬Commute (d i) (d j))
    (hdK : ∀ i j, ⁅d i, d j⁆ ∈ K) (hcross : ∀ i j, Commute (t i) (d j)) :
    ∀ i j : ι × κ, i ≠ j → ¬Commute (t i.1 * d i.2) (t j.1 * d j.2) := by
  intro i j hij hc
  have h := hc.commutator_eq
  rw [commutator_mul_mul_of_cross_commute hG (hcross i.1 j.2) (hcross j.1 i.2).symm] at h
  by_cases hfirst : i.1 = j.1
  · have hsecond : i.2 ≠ j.2 := fun heq => hij (Prod.ext hfirst heq)
    rw [hfirst, commutatorElement_self, one_mul] at h
    exact hd i.2 j.2 hsecond (commutatorElement_eq_one_iff_commute.mp h)
  · exact mul_not_one_of_notMem_of_mem K (ht i.1 j.1 hfirst) (hdK i.2 j.2) h

theorem layered_product_card_le (hG : commutator G ≤ Subgroup.center G)
    {n : ℕ} (hn : NoncommutingBound G n) (K : Subgroup G)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (t : ι → G) (d : κ → G)
    (ht : ∀ i j, i ≠ j → ⁅t i, t j⁆ ∉ K)
    (hd : ∀ i j, i ≠ j → ¬Commute (d i) (d j))
    (hdK : ∀ i j, ⁅d i, d j⁆ ∈ K) (hcross : ∀ i j, Commute (t i) (d j)) :
    Fintype.card ι * Fintype.card κ ≤ n := by
  simpa only [Fintype.card_prod] using
    hn.card_le (layered_product_clique hG K t d ht hd hdK hcross)

end Erdos117

-- module ErdosProblems.Erdos117.InteractionIndex

namespace Erdos117

open scoped BigOperators

variable {G : Type*} [Group G]

theorem centralizer_subgroup_index_le [Finite G] (A : Subgroup G) (x : G) :
    ((Subgroup.centralizer ({x} : Set G)).subgroupOf A).index ≤ centralizerIndex x := by
  let C := Subgroup.centralizer ({x} : Set G)
  change C.relIndex A ≤ C.index
  rw [← C.relIndex_top_right]
  apply Subgroup.relIndex_le_of_le_right le_top
  rw [Subgroup.relIndex_top_right]
  exact Subgroup.index_ne_zero_of_finite

def simultaneousCentralizer (A : Subgroup G) {ι : Type*} (a : ι → G) : Subgroup A :=
  ⨅ i, (Subgroup.centralizer ({a i} : Set G)).subgroupOf A

theorem mem_simultaneousCentralizer (A : Subgroup G) {ι : Type*} (a : ι → G) (x : A) :
    x ∈ simultaneousCentralizer A a ↔ ∀ i, Commute (a i) (x : G) := by
  constructor
  · intro hx i
    exact (Subgroup.mem_centralizer_singleton_iff.mp ((Subgroup.mem_iInf.mp hx) i)).symm
  · intro hx
    exact Subgroup.mem_iInf.mpr (fun i =>
      Subgroup.mem_centralizer_singleton_iff.mpr (hx i).symm.eq)

theorem simultaneousCentralizer_index_le [Finite G]
    (A : Subgroup G) {ι : Type*} [Fintype ι] (a : ι → G)
    {B : ℕ} (hB : ∀ x : G, centralizerIndex x ≤ B) :
    (simultaneousCentralizer A a).index ≤ B ^ Fintype.card ι := by
  calc
    (simultaneousCentralizer A a).index ≤
        ∏ i, ((Subgroup.centralizer ({a i} : Set G)).subgroupOf A).index :=
      Subgroup.index_iInf_le _
    _ ≤ ∏ _i : ι, B := Finset.prod_le_prod' (fun i _ =>
      (centralizer_subgroup_index_le A (a i)).trans (hB (a i)))
    _ = B ^ Fintype.card ι := by simp

theorem index_iInf_le_pow_sum {ι : Type*} [Fintype ι] (H : ι → Subgroup G)
    (p : ℕ) (c : ι → ℕ) (hH : ∀ i, (H i).index ≤ p ^ c i) :
    (⨅ i, H i).index ≤ p ^ ∑ i, c i := by
  calc
    (⨅ i, H i).index ≤ ∏ i, (H i).index := Subgroup.index_iInf_le H
    _ ≤ ∏ i, p ^ c i := Finset.prod_le_prod' (fun i _ => hH i)
    _ = p ^ ∑ i, c i := Finset.prod_pow_eq_pow_sum _ _ _

theorem simultaneousCentralizer_index_le_pow [Finite G]
    {p : ℕ} [Fact p.Prime] (A : Subgroup G) {ι : Type*} [Fintype ι] (a : ι → G)
    {B : ℕ} (hB : ∀ x : G, centralizerIndex x ≤ B) :
    (simultaneousCentralizer A a).index ≤
      p ^ (Fintype.card ι * Nat.clog p B) := by
  calc
    (simultaneousCentralizer A a).index ≤ B ^ Fintype.card ι :=
      simultaneousCentralizer_index_le A a hB
    _ ≤ (p ^ Nat.clog p B) ^ Fintype.card ι :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (Fact.out : p.Prime).one_lt B) _
    _ = p ^ (Fintype.card ι * Nat.clog p B) := by rw [← pow_mul, Nat.mul_comm]

end Erdos117

-- module ErdosProblems.Erdos117.InteractionArithmetic

namespace Erdos117

theorem scalarCreditRate_pos {p : ℕ} [Fact p.Prime] : 0 < scalarCreditRate p := by
  by_cases hp : p = 3
  · simp [scalarCreditRate, hp]
  · simpa [scalarCreditRate, hp] using (Fact.out : p.Prime).pos

theorem scalarDefect_le_quarter_credit (p : ℕ) {m : ℕ} (hm : 0 < m) :
    4 * scalarDefect p ≤ scalarCreditRate p * m + 4 := by
  by_cases hp : p = 3
  · simp only [scalarCreditRate, scalarDefect, if_pos hp]
    omega
  · simp [scalarCreditRate, scalarDefect, hp]

theorem three_quarters_scalar_credit (p : ℕ) {m n : ℕ} (hm : 0 < m)
    (hcredit : scalarCreditRate p * m ≤ n - 1 + scalarDefect p) :
    3 * (scalarCreditRate p * m) ≤ 4 * n := by
  by_cases hp : p = 3
  · simp only [scalarCreditRate, scalarDefect, if_pos hp] at hcredit ⊢
    omega
  · simp only [scalarCreditRate, scalarDefect, if_neg hp, Nat.add_zero] at hcredit ⊢
    omega

theorem interaction_small_of_expensive {w m n ell delta t : ℕ}
    (hw : 0 < w) (hm : 0 < m) (hscalar : 3 * (w * m) ≤ 4 * n)
    (hdelta : 4 * delta ≤ w * m + 4)
    (hexpensive : 128 * n * ell ≤ w * m * m)
    (hproduct : ∀ d ≤ t, ∃ c : ℕ,
      w * m ≤ c + delta + w * ((d + 1) * ell) ∧ (d + 1) * (c + 1) ≤ n) :
    t * (w * m) ≤ 4 * n := by
  let s := w * m
  have hs : 0 < s := Nat.mul_pos hw hm
  change t * s ≤ 4 * n
  by_contra hbad
  have hbad' : 4 * n < t * s := Nat.lt_of_not_ge hbad
  let d := 4 * n / s + 1
  let q := d + 1
  have hdt : d ≤ t := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hs).mpr hbad')
  obtain ⟨c, hcredit, hcard⟩ := hproduct d hdt
  have hm96 : 96 * ell ≤ m := by
    refine Nat.le_of_mul_le_mul_left ?_ hs
    calc
      s * (96 * ell) = 32 * ell * (3 * (w * m)) := by dsimp [s]; ring
      _ ≤ 32 * ell * (4 * n) := Nat.mul_le_mul_left _ hscalar
      _ = 128 * n * ell := by ring
      _ ≤ s * m := hexpensive
  have hm16 : 16 * ell ≤ m := by omega
  have hn32 : 32 * n * ell ≤ s * m := by
    calc
      32 * n * ell ≤ 128 * n * ell :=
        Nat.mul_le_mul_right ell (Nat.mul_le_mul_right n (by decide))
      _ ≤ s * m := hexpensive
  have hq : s * q ≤ 4 * n + 2 * s := by
    have hdiv := Nat.div_mul_le_self (4 * n) s
    dsimp [q, d]
    nlinarith
  have hrhs : 4 * w * ell * (4 * n + 2 * s) ≤ s * s := by
    refine Nat.le_of_mul_le_mul_left ?_ (show (0 : ℕ) < 2 by decide)
    calc
      2 * (4 * w * ell * (4 * n + 2 * s)) =
          w * (32 * n * ell) + (w * s) * (16 * ell) := by ring
      _ ≤ w * (s * m) + (w * s) * m :=
        Nat.add_le_add (Nat.mul_le_mul_left w hn32) (Nat.mul_le_mul_left (w * s) hm16)
      _ = 2 * (s * s) := by dsimp [s]; ring
  have hdebt : 4 * (w * (q * ell)) ≤ s := by
    refine Nat.le_of_mul_le_mul_left ?_ hs
    calc
      s * (4 * (w * (q * ell))) = (4 * w * ell) * (s * q) := by ring
      _ ≤ (4 * w * ell) * (4 * n + 2 * s) := Nat.mul_le_mul_left _ hq
      _ ≤ s * s := hrhs
  have hhalf : s ≤ 2 * (c + 1) := by
    change s ≤ c + delta + w * (q * ell) at hcredit
    change 4 * delta ≤ s + 4 at hdelta
    omega
  have hupper : q * s ≤ 2 * n := by
    calc
      q * s ≤ q * (2 * (c + 1)) := Nat.mul_le_mul_left q hhalf
      _ = 2 * (q * (c + 1)) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hcard
  have hlower : 4 * n < q * s := by
    calc
      4 * n < s * d := Nat.lt_mul_div_succ _ hs
      _ ≤ s * q := Nat.mul_le_mul_left s (Nat.le_succ d)
      _ = q * s := Nat.mul_comm _ _
  omega

end Erdos117

-- module ErdosProblems.Erdos117.InteractionProduct

namespace Erdos117

open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem interaction_product_inequality
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n)
    (A H K : Subgroup G) (hHK : ⁅H, H⁆ ≤ K)
    (β : AlternatingBicharacter A p) (γ : AlternatingBicharacter H p)
    (hβ : ∀ x y : A, β.toFun x y = 0 ↔ ⁅(x : G), (y : G)⁆ ∈ K)
    (hγ : ∀ x y : H, Commute x y → γ.toFun x y = 0)
    {d : ℕ} (hd : d ≤ Module.finrank (ZMod p)
      (subgroupImageSpace (p := p) β.rowMonoidHom (H.subgroupOf A))) :
    ∃ c : ℕ,
      scalarCreditRate p * (Module.finrank (ZMod p) γ.rowSpace / 2) ≤
        c + scalarDefect p + scalarCreditRate p * ((d + 1) * Nat.clog p ((2 * n) ^ 2)) ∧
      (d + 1) * (c + 1) ≤ n := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite H
  let U := subgroupImageSpace (p := p) β.rowMonoidHom (H.subgroupOf A)
  have hU : ∀ u ∈ U, ∀ v ∈ U, β.form u v = 0 := by
    intro u hu v hv
    obtain ⟨x, hx, rfl⟩ := (mem_subgroupImageSpace_iff β.rowMonoidHom (H.subgroupOf A) u).mp hu
    obtain ⟨y, hy, rfl⟩ := (mem_subgroupImageSpace_iff β.rowMonoidHom (H.subgroupOf A) v).mp hv
    change β.form (β.row x) (β.row y) = 0
    rw [β.form_apply, β.pairing_row]
    exact (hβ x y).mpr (hHK (Subgroup.commutator_mem_commutator hx hy))
  obtain ⟨v, hv, htransversal⟩ := exists_transversal_clique β.form β.form_isAlt
    β.form_nondegenerate U hU hd
  choose t ht using fun i => β.row_surjective (v i)
  let T : Fin (d + 1) → G := fun i => t i
  have hT : ∀ i j, i ≠ j → ⁅T i, T j⁆ ∉ K := by
    intro i j hij hmem
    apply hv i j hij
    rw [← ht i, ← ht j, β.form_apply, β.pairing_row]
    exact (hβ (t i) (t j)).mpr hmem
  let C := simultaneousCentralizer H T
  have hC : C.index ≤ p ^ ((d + 1) * Nat.clog p ((2 * n) ^ 2)) := by
    simpa only [Fintype.card_fin] using
      simultaneousCentralizer_index_le_pow (p := p) H T (centralizerIndex_le hn)
  have hγcomm : ∀ x y : H, Commute x y →
      γ.form (γ.rowMonoidHom x).toAdd (γ.rowMonoidHom y).toAdd = 0 := by
    intro x y hxy
    change γ.form (γ.row x) (γ.row y) = 0
    rw [γ.form_apply, γ.pairing_row]
    exact hγ x y hxy
  obtain ⟨c, a, ha, hcredit⟩ := exists_restricted_scalar_clique γ.rowMonoidHom
    γ.row_surjective γ.form γ.form_nondegenerate γ.form_isAlt hγcomm C hC
  let D : Fin (c + 1) → G := fun i => ((a i : H) : G)
  have hD : ∀ i j, i ≠ j → ¬Commute (D i) (D j) := by
    intro i j hij hc
    exact ha i j hij (Subtype.ext (Subtype.ext hc.eq))
  have hDK : ∀ i j, ⁅D i, D j⁆ ∈ K := fun i j =>
    hHK (Subgroup.commutator_mem_commutator (a i).val.2 (a j).val.2)
  have hcross : ∀ i j, Commute (T i) (D j) := fun i j =>
    (mem_simultaneousCentralizer H T (a j).val).mp (a j).2 i
  refine ⟨c, hcredit, ?_⟩
  simpa only [Fintype.card_fin] using
    layered_product_card_le hG hn K T D hT hD hDK hcross

theorem expensive_stage_interaction
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n)
    (A H K : Subgroup G) (hHK : ⁅H, H⁆ ≤ K)
    (β : AlternatingBicharacter A p) (γ : AlternatingBicharacter H p)
    (hβ : ∀ x y : A, β.toFun x y = 0 ↔ ⁅(x : G), (y : G)⁆ ∈ K)
    (hγ : ∀ x y : H, Commute x y → γ.toFun x y = 0)
    (hm : 0 < Module.finrank (ZMod p) γ.rowSpace / 2)
    (hexpensive : 128 * n * Nat.clog p ((2 * n) ^ 2) ≤
      scalarCreditRate p * (Module.finrank (ZMod p) γ.rowSpace / 2) *
        (Module.finrank (ZMod p) γ.rowSpace / 2)) :
    Module.finrank (ZMod p)
        (subgroupImageSpace (p := p) β.rowMonoidHom (H.subgroupOf A)) *
      (scalarCreditRate p * (Module.finrank (ZMod p) γ.rowSpace / 2)) ≤ 4 * n := by
  have hcredit := γ.scalar_credit_bound (hn.subgroup H) hγ
  apply interaction_small_of_expensive scalarCreditRate_pos hm
    (three_quarters_scalar_credit p hm hcredit) (scalarDefect_le_quarter_credit p hm) hexpensive
  intro d hd
  exact interaction_product_inequality hG hn A H K hHK β γ hβ hγ hd

end Erdos117

-- module ErdosProblems.Erdos117.CentralBranch

namespace Erdos117

open scoped commutatorElement BigOperators

variable {G : Type*} [Group G] {p : ℕ}

theorem CentralChain.term_le_of_le (D : CentralChain G p) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ D.length) : D.term j ≤ D.term i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction k with
  | zero => simp
  | succ k ih =>
    exact (D.step_le (i + k) (by omega)).trans (ih (by omega))

structure CentralBranch (D : CentralChain G p) where
  length : ℕ
  length_eq : length = D.length
  group : Fin length → Subgroup G
  antitone : Antitone group
  halfRank : Fin length → ℕ
  derived_le : ∀ j, ⁅group j, group j⁆ ≤ D.term j
  halfRank_eq : ∀ j, Module.finrank (ZMod p)
    (subgroupCentralBicharacter (group j) (D.term j) (derived_le j) (D.central j)
      (D.character ⟨j, by rw [← length_eq]; exact j.2⟩)).rowSpace = 2 * halfRank j

namespace CentralBranch

variable {D : CentralChain G p} (B : CentralBranch D)

def pairing (j : Fin B.length) : AlternatingBicharacter (B.group j) p :=
  subgroupCentralBicharacter (B.group j) (D.term j) (B.derived_le j) (D.central j)
    (D.character ⟨j, by rw [← B.length_eq]; exact j.2⟩)

theorem pairing_dimension (j : Fin B.length) :
    Module.finrank (ZMod p) (B.pairing j).rowSpace = 2 * B.halfRank j := B.halfRank_eq j

theorem pairing_half_dimension (j : Fin B.length) :
    Module.finrank (ZMod p) (B.pairing j).rowSpace / 2 = B.halfRank j := by
  rw [B.pairing_dimension]
  omega

theorem pairing_zero_iff (j : Fin B.length) (x y : B.group j) :
    (B.pairing j).toFun x y = 0 ↔ ⁅(x : G), (y : G)⁆ ∈ D.term (j + 1) :=
  subgroupCentralBicharacter_zero_iff _ _ _ _ _ _ (D.character_ker _) x y

theorem pairing_commute (j : Fin B.length) (x y : B.group j) (hxy : Commute x y) :
    (B.pairing j).toFun x y = 0 := by
  have hc : Commute (x : G) (y : G) := hxy.map (B.group j).subtype
  rw [B.pairing_zero_iff, hc.commutator_eq]
  exact Subgroup.one_mem _

noncomputable def interactionRank (j k : Fin B.length) : ℕ :=
  Module.finrank (ZMod p) (subgroupImageSpace (p := p)
    (B.pairing j).rowMonoidHom ((B.group k).subgroupOf (B.group j)))

theorem later_derived_le {j k : Fin B.length} (hjk : j < k) :
    ⁅B.group k, B.group k⁆ ≤ D.term (j + 1) := by
  apply (B.derived_le k).trans
  apply D.term_le_of_le (by simpa using hjk)
  rw [← B.length_eq]
  exact Nat.le_of_lt k.2

theorem scalar_credit_bound [Finite G] [Fact p.Prime]
    {n : ℕ} (hn : NoncommutingBound G n) (j : Fin B.length) :
    scalarCreditRate p * B.halfRank j ≤ n - 1 + scalarDefect p := by
  have h := (B.pairing j).scalar_credit_bound (hn.subgroup (B.group j)) (B.pairing_commute j)
  rwa [B.pairing_half_dimension] at h

theorem expensive_interaction [Finite G] [Fact p.Prime]
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n)
    {j k : Fin B.length} (hjk : j < k) (hm : 0 < B.halfRank k)
    (hexpensive : 128 * n * Nat.clog p ((2 * n) ^ 2) ≤
      scalarCreditRate p * B.halfRank k * B.halfRank k) :
    B.interactionRank j k * (scalarCreditRate p * B.halfRank k) ≤ 4 * n := by
  have h := expensive_stage_interaction hG hn (B.group j) (B.group k) (D.term (j + 1))
    (B.later_derived_le hjk) (B.pairing j) (B.pairing k)
    (B.pairing_zero_iff j) (B.pairing_commute k)
    (by rwa [B.pairing_half_dimension]) (by rwa [B.pairing_half_dimension])
  rwa [B.pairing_half_dimension] at h

end CentralBranch

theorem exists_indexed_branch_cover [Finite G] [Fact p.Prime]
    (hP : IsPGroup p G) (hcentral : commutator G ≤ Subgroup.center G) :
    ∃ (D : CentralChain G p) (B : CentralBranch D),
      D.term 0 = commutator G ∧ Nat.card (commutator G) = p ^ B.length ∧
      HasAbelianCover G (2 ^ B.length * p ^ ∑ j, B.halfRank j) := by
  classical
  obtain ⟨D, b, hD0, hcard, hlen, hanti, hrank, hcover⟩ :=
    exists_class_two_branch_cover hP hcentral
  choose hj hderived hdim using hrank
  let B : CentralBranch D := {
    length := b.length
    length_eq := hlen
    group := fun j => (b.get j).1
    antitone := hanti
    halfRank := fun j => (b.get j).2
    derived_le := hderived
    halfRank_eq := hdim }
  have hsum : (∑ j : Fin b.length, (b.get j).2) = (b.map Prod.snd).sum := by
    rw [← List.sum_ofFn]
    congr 1
    rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  refine ⟨D, B, hD0, ?_, ?_⟩
  · change Nat.card (commutator G) = p ^ b.length
    rwa [hlen]
  · change HasAbelianCover G (2 ^ b.length * p ^ ∑ j : Fin b.length, (b.get j).2)
    rwa [hsum, hlen]

end Erdos117

-- module ErdosProblems.Erdos117.NestedAnchor

namespace Erdos117

open scoped commutatorElement BigOperators

variable {G : Type*} [Group G]

def anchorPrefix (a : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => anchorPrefix a k * a k

theorem commute_anchorPrefix (a : ℕ → G) (x : G) (k : ℕ)
    (h : ∀ i < k, Commute x (a i)) : Commute x (anchorPrefix a k) := by
  induction k with
  | zero => exact Commute.one_right x
  | succ k ih =>
    exact (ih (fun i hi => h i (by omega))).mul_right (h k (Nat.lt_succ_self k))

theorem mul_notMem_of_notMem_of_mem (K : Subgroup G) {x y : G}
    (hx : x ∉ K) (hy : y ∈ K) : x * y ∉ K := by
  intro h
  apply hx
  simpa only [mul_inv_cancel_right] using K.mul_mem h (K.inv_mem hy)

structure LayeredCliques (G : Type*) [Group G] (N : ℕ) where
  credit : ℕ → ℕ
  point : (k : ℕ) → Fin (credit k + 1) → G
  layer : ℕ → Subgroup G
  stage : ∀ k < N, ∀ u v, u ≠ v → ⁅point k u, point k v⁆ ∉ layer k
  centralizes_anchor : ∀ i j, i < j → j < N → ∀ v,
    Commute (point i 0) (point j v)
  later_layer : ∀ i j, i < j → j < N → ∀ u v,
    ⁅point i u, point j v⁆ ∈ layer i

namespace LayeredCliques

variable {N : ℕ} (C : LayeredCliques G N)

def anchor (k : ℕ) : G := C.point k 0

theorem anchors_commute {i j : ℕ} (hi : i < N) (hj : j < N) :
    Commute (C.anchor i) (C.anchor j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact C.centralizes_anchor i j hij hj 0
  · exact Commute.refl _
  · exact (C.centralizes_anchor j i hji hi 0).symm

theorem prefixes_commute {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    Commute (anchorPrefix C.anchor i) (anchorPrefix C.anchor j) := by
  apply commute_anchorPrefix
  intro k hk
  apply Commute.symm
  apply commute_anchorPrefix
  intro l hl
  exact C.anchors_commute (by omega) (by omega)

theorem prefix_point_commute {i j : ℕ} (hij : i ≤ j) (hj : j < N)
    (v : Fin (C.credit j + 1)) : Commute (anchorPrefix C.anchor i) (C.point j v) := by
  apply Commute.symm
  apply commute_anchorPrefix
  intro k hk
  exact (C.centralizes_anchor k j (by omega) hj v).symm

theorem point_prefix_notMem (hG : commutator G ≤ Subgroup.center G)
    {i j : ℕ} (hij : i < j) (hj : j ≤ N) (u : Fin (C.credit i + 1)) (hu : u ≠ 0) :
    ⁅C.point i u, anchorPrefix C.anchor j⁆ ∉ C.layer i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst j
      rw [anchorPrefix, commutator_mul_right_of_class_two hG,
        (C.prefix_point_commute le_rfl (by omega) u).symm.commutator_eq, one_mul]
      exact C.stage i (by omega) u 0 hu
    · have hlt : i < j := by omega
      rw [anchorPrefix, commutator_mul_right_of_class_two hG]
      exact mul_notMem_of_notMem_of_mem (C.layer i) (ih hlt (by omega))
        (C.later_layer i j hlt (by omega) u 0)

theorem vertex_later_notMem (hG : commutator G ≤ Subgroup.center G)
    {i j : ℕ} (hij : i < j) (hj : j < N)
    (u : Fin (C.credit i + 1)) (hu : u ≠ 0) (v : Fin (C.credit j + 1)) :
    ⁅anchorPrefix C.anchor i * C.point i u, anchorPrefix C.anchor j * C.point j v⁆ ∉
      C.layer i := by
  rw [commutator_mul_left_of_class_two hG, commutator_mul_right_of_class_two hG,
    commutator_mul_right_of_class_two hG,
    (C.prefixes_commute (by omega) (by omega)).commutator_eq,
    (C.prefix_point_commute (by omega) hj v).commutator_eq, one_mul, one_mul]
  exact mul_notMem_of_notMem_of_mem (C.layer i)
    (C.point_prefix_notMem hG hij (by omega) u hu) (C.later_layer i j hij hj u v)

theorem vertex_final_notMem (hG : commutator G ≤ Subgroup.center G)
    {i : ℕ} (hi : i < N) (u : Fin (C.credit i + 1)) (hu : u ≠ 0) :
    ⁅anchorPrefix C.anchor i * C.point i u, anchorPrefix C.anchor N⁆ ∉ C.layer i := by
  rw [commutator_mul_left_of_class_two hG,
    (C.prefixes_commute (by omega) le_rfl).commutator_eq, one_mul]
  exact C.point_prefix_notMem hG hi le_rfl u hu

def family : Option ((k : Fin N) × Fin (C.credit k)) → G
  | none => anchorPrefix C.anchor N
  | some ⟨k, u⟩ => anchorPrefix C.anchor k * C.point k u.succ

theorem family_noncommuting (hG : commutator G ≤ Subgroup.center G) :
    ∀ i j, i ≠ j → ¬Commute (C.family i) (C.family j) := by
  intro i j hij hc
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some j =>
      simp only [family] at hc
      apply C.vertex_final_notMem hG j.1.2 j.2.succ (Fin.succ_ne_zero _)
      rw [hc.symm.commutator_eq]
      exact Subgroup.one_mem _
  | some i =>
    cases j with
    | none =>
      simp only [family] at hc
      apply C.vertex_final_notMem hG i.1.2 i.2.succ (Fin.succ_ne_zero _)
      rw [hc.commutator_eq]
      exact Subgroup.one_mem _
    | some j =>
      rcases i with ⟨i, u⟩
      rcases j with ⟨j, v⟩
      simp only [family] at hc
      rcases lt_trichotomy i j with hlt | heq | hgt
      · apply C.vertex_later_notMem hG hlt j.2 u.succ (Fin.succ_ne_zero _) v.succ
        rw [hc.commutator_eq]
        exact Subgroup.one_mem _
      · subst j
        have huv : u ≠ v := by
          intro h
          subst v
          exact hij rfl
        have hpair := hc.commutator_eq
        change ⁅anchorPrefix C.anchor i * C.point i u.succ,
          anchorPrefix C.anchor i * C.point i v.succ⁆ = 1 at hpair
        rw [commutator_same_anchor hG (C.prefix_point_commute le_rfl i.2 u.succ)
          (C.prefix_point_commute le_rfl i.2 v.succ)] at hpair
        apply C.stage i i.2 u.succ v.succ (fun h => huv (Fin.succ_injective _ h))
        rw [hpair]
        exact Subgroup.one_mem _
      · apply C.vertex_later_notMem hG hgt i.2 v.succ (Fin.succ_ne_zero _) u.succ
        rw [hc.symm.commutator_eq]
        exact Subgroup.one_mem _

theorem total_credit_le (hG : commutator G ≤ Subgroup.center G)
    {n : ℕ} (hn : NoncommutingBound G n) :
    1 + ∑ k : Fin N, C.credit k ≤ n := by
  have h := hn.card_le (C.family_noncommuting hG)
  simpa [Fintype.card_sigma, Nat.add_comm] using h

end LayeredCliques

theorem layered_credit_le_of_fin (hG : commutator G ≤ Subgroup.center G)
    {n M : ℕ} (hn : NoncommutingBound G n) (credit : Fin M → ℕ)
    (point : (k : Fin M) → Fin (credit k + 1) → G) (layer : Fin M → Subgroup G)
    (hstage : ∀ k u v, u ≠ v → ⁅point k u, point k v⁆ ∉ layer k)
    (hanchor : ∀ i j, i < j → ∀ v, Commute (point i 0) (point j v))
    (hlayer : ∀ i j, i < j → ∀ u v, ⁅point i u, point j v⁆ ∈ layer i) :
    1 + ∑ k, credit k ≤ n := by
  classical
  let S : ℕ → (c : ℕ) × (Fin (c + 1) → G) := fun k =>
    if hk : k < M then ⟨credit ⟨k, hk⟩, point ⟨k, hk⟩⟩ else ⟨0, fun _ => 1⟩
  let K : ℕ → Subgroup G := fun k => if hk : k < M then layer ⟨k, hk⟩ else ⊥
  let C : LayeredCliques G M := {
    credit := fun k => (S k).1
    point := fun k => (S k).2
    layer := K
    stage := by
      intro k hk
      rw [show S k = ⟨credit ⟨k, hk⟩, point ⟨k, hk⟩⟩ from dif_pos hk]
      simpa only [K, dif_pos hk] using hstage ⟨k, hk⟩
    centralizes_anchor := by
      intro i j hij hj
      have hi : i < M := lt_trans hij hj
      rw [show S i = ⟨credit ⟨i, hi⟩, point ⟨i, hi⟩⟩ from dif_pos hi,
        show S j = ⟨credit ⟨j, hj⟩, point ⟨j, hj⟩⟩ from dif_pos hj]
      exact hanchor ⟨i, hi⟩ ⟨j, hj⟩ hij
    later_layer := by
      intro i j hij hj
      have hi : i < M := lt_trans hij hj
      rw [show S i = ⟨credit ⟨i, hi⟩, point ⟨i, hi⟩⟩ from dif_pos hi,
        show S j = ⟨credit ⟨j, hj⟩, point ⟨j, hj⟩⟩ from dif_pos hj]
      simpa only [K, dif_pos hi] using hlayer ⟨i, hi⟩ ⟨j, hj⟩ hij }
  have h := C.total_credit_le hG hn
  change 1 + ∑ k : Fin M, (S k).1 ≤ n at h
  have hsum : (∑ k : Fin M, (S k).1) = ∑ k, credit k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [S, dif_pos k.2]
  rwa [hsum] at h

end Erdos117

-- module ErdosProblems.Erdos117.BranchRestriction

namespace Erdos117

open scoped commutatorElement BigOperators

variable {G : Type*} [Group G] {p : ℕ} {D : CentralChain G p}

namespace CentralBranch

variable (B : CentralBranch D)

def interactionHom (j k : Fin B.length) (hjk : j ≤ k) :
    B.group k →* Multiplicative (B.pairing j).rowSpace :=
  (B.pairing j).rowMonoidHom.comp (Subgroup.inclusion (B.antitone hjk))

def interactionKernel (j k : Fin B.length) (hjk : j ≤ k) : Subgroup (B.group k) :=
  (B.interactionHom j k hjk).ker

theorem interactionKernel_index [Finite G] [Fact p.Prime]
    (j k : Fin B.length) (hjk : j ≤ k) :
    (B.interactionKernel j k hjk).index = p ^ B.interactionRank j k := by
  classical
  let := Fintype.ofFinite (B.group j)
  let H := (B.group k).subgroupOf (B.group j)
  let f := (B.pairing j).rowMonoidHom
  let e : H ≃* B.group k := Subgroup.subgroupOfEquivOfLe (B.antitone hjk)
  let ψ := subgroupImageHom (p := p) f H
  have hker : ψ.ker.map e.toMonoidHom = B.interactionKernel j k hjk := by
    ext x
    rw [Subgroup.mem_map_equiv]
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  rw [← hker]
  exact (Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective ψ.ker).trans
    (subgroupImageHom_ker_index f H)

theorem mem_interactionKernel_iff (j k : Fin B.length) (hjk : j ≤ k) (x : B.group k) :
    x ∈ B.interactionKernel j k hjk ↔
      ∀ y : B.group j, ⁅(y : G), (x : G)⁆ ∈ D.term (j + 1) := by
  let x' : B.group j := Subgroup.inclusion (B.antitone hjk) x
  constructor
  · intro hx y
    have hrow : (B.pairing j).row x' = 0 := hx
    have hz := congrArg (fun v : (B.pairing j).rowSpace => v.val y) hrow
    change (B.pairing j).toFun x' y = 0 at hz
    apply (B.pairing_zero_iff j y x').mp
    rw [← (B.pairing j).neg_swap x' y, hz, neg_zero]
  · intro hx
    change (B.pairing j).row x' = 0
    apply Subtype.ext
    funext y
    change (B.pairing j).toFun x' y = 0
    have hz := (B.pairing_zero_iff j y x').mpr (hx y)
    rw [← (B.pairing j).neg_swap y x', hz, neg_zero]

def stageRestriction (k : Fin B.length) {ι : Type*} (r : ι → Fin B.length)
    (hr : ∀ i, r i ≤ k) (a : ι → G) : Subgroup (B.group k) :=
  (⨅ i, B.interactionKernel (r i) k (hr i)) ⊓ simultaneousCentralizer (B.group k) a

theorem stageRestriction_index [Finite G] [Fact p.Prime]
    {n : ℕ} (hn : NoncommutingBound G n) (k : Fin B.length)
    {ι : Type*} [Fintype ι] (r : ι → Fin B.length) (hr : ∀ i, r i ≤ k) (a : ι → G) :
    (B.stageRestriction k r hr a).index ≤ p ^
      ((∑ i, B.interactionRank (r i) k) + Fintype.card ι * Nat.clog p ((2 * n) ^ 2)) := by
  have hk : (⨅ i, B.interactionKernel (r i) k (hr i)).index ≤
      p ^ ∑ i, B.interactionRank (r i) k :=
    index_iInf_le_pow_sum _ p _ (fun i => (B.interactionKernel_index (r i) k (hr i)).le)
  have hc := simultaneousCentralizer_index_le_pow (p := p) (B.group k) a
    (centralizerIndex_le hn)
  calc
    (B.stageRestriction k r hr a).index ≤
        (⨅ i, B.interactionKernel (r i) k (hr i)).index *
          (simultaneousCentralizer (B.group k) a).index := Subgroup.index_inf_le
    _ ≤ (p ^ ∑ i, B.interactionRank (r i) k) *
        p ^ (Fintype.card ι * Nat.clog p ((2 * n) ^ 2)) := Nat.mul_le_mul hk hc
    _ = _ := (pow_add _ _ _).symm

structure StageClique (k : Fin B.length) where
  credit : ℕ
  point : Fin (credit + 1) → G
  mem_group : ∀ u, point u ∈ B.group k
  leading : ∀ u v, u ≠ v → ⁅point u, point v⁆ ∉ D.term (k + 1)

theorem exists_stage_clique [Finite G] [Fact p.Prime]
    {n : ℕ} (hn : NoncommutingBound G n) (k : Fin B.length)
    {ι : Type*} [Fintype ι] (r : ι → Fin B.length) (hr : ∀ i, r i ≤ k) (a : ι → G) :
    ∃ C : B.StageClique k,
      (∀ i u, Commute (a i) (C.point u)) ∧
      (∀ i (y : B.group (r i)) u, ⁅(y : G), C.point u⁆ ∈ D.term (r i + 1)) ∧
      scalarCreditRate p * B.halfRank k ≤ C.credit + scalarDefect p + scalarCreditRate p *
        ((∑ i, B.interactionRank (r i) k) + Fintype.card ι * Nat.clog p ((2 * n) ^ 2)) := by
  classical
  let := Fintype.ofFinite (B.group k)
  let β := B.pairing k
  let H := B.stageRestriction k r hr a
  obtain ⟨c, f, hf, hcredit⟩ := exists_restricted_scalar_family β.rowMonoidHom
    β.row_surjective β.form β.form_nondegenerate β.form_isAlt H
    (B.stageRestriction_index hn k r hr a)
  let C : B.StageClique k := {
    credit := c
    point := fun u => ((f u : B.group k) : G)
    mem_group := fun u => (f u).val.2
    leading := by
      intro u v huv hmem
      apply hf u v huv
      change β.form (β.row (f u)) (β.row (f v)) = 0
      rw [β.form_apply, β.pairing_row]
      exact (B.pairing_zero_iff k (f u) (f v)).mpr hmem }
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i u
    exact (mem_simultaneousCentralizer (B.group k) a (f u).val).mp (f u).2.2 i
  · intro i y u
    have hker := (Subgroup.mem_iInf.mp (f u).2.1) i
    exact (B.mem_interactionKernel_iff (r i) k (hr i) (f u).val).mp hker y
  · change scalarCreditRate p * B.halfRank k ≤ c + scalarDefect p + _
    rwa [B.pairing_half_dimension] at hcredit

end CentralBranch

end Erdos117

-- module ErdosProblems.Erdos117.SelectedStages

namespace Erdos117

open scoped commutatorElement BigOperators

def selectedPrevious {M N : ℕ} (e : Fin M → Fin N) (k : Fin M) (i : Fin k.val) : Fin N :=
  e ⟨i, lt_trans i.2 k.2⟩

variable {G : Type*} [Group G] {p : ℕ} {D : CentralChain G p}

namespace CentralBranch

variable (B : CentralBranch D)

noncomputable def selectedInteractionSum {M : ℕ} (e : Fin M → Fin B.length) (k : Fin M) : ℕ :=
  ∑ i : Fin k.val, B.interactionRank (selectedPrevious e k i) (e k)

theorem exists_selected_stage_cliques [Finite G] [Fact p.Prime]
    {n : ℕ} (hn : NoncommutingBound G n) {M : ℕ}
    (e : Fin M → Fin B.length) (he : StrictMono e) :
    ∃ C : (k : Fin M) → B.StageClique (e k),
      (∀ i j, i < j → ∀ v, Commute ((C i).point 0) ((C j).point v)) ∧
      (∀ i j, i < j → ∀ u v,
        ⁅(C i).point u, (C j).point v⁆ ∈ D.term (e i + 1)) ∧
      ∀ k, scalarCreditRate p * B.halfRank (e k) ≤ (C k).credit + scalarDefect p +
        scalarCreditRate p * (B.selectedInteractionSum e k +
          k.val * Nat.clog p ((2 * n) ^ 2)) := by
  classical
  induction M with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ M ih =>
    let e' : Fin M → Fin B.length := fun i => e i.castSucc
    have he' : StrictMono e' := fun i j hij => he hij
    obtain ⟨C, hanchor, hlayer, hcredit⟩ := ih e' he'
    have hr : ∀ i : Fin M, e' i ≤ e (Fin.last M) := fun i =>
      (he (Fin.castSucc_lt_last i)).le
    obtain ⟨C_last, hlast_anchor, hlast_layer, hlast_credit⟩ :=
      B.exists_stage_clique hn (e (Fin.last M)) e' hr (fun i => (C i).point 0)
    let C_all : (k : Fin (M + 1)) → B.StageClique (e k) := Fin.snoc C C_last
    have hinit (i : Fin M) : C_all i.castSucc = C i :=
      Fin.snoc_castSucc (α := fun k : Fin (M + 1) => B.StageClique (e k)) C_last C i
    have hlast : C_all (Fin.last M) = C_last :=
      Fin.snoc_last (α := fun k : Fin (M + 1) => B.StageClique (e k)) C_last C
    refine ⟨C_all, ?_, ?_, ?_⟩
    · intro i j
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases with
        | last => intro h; exact (lt_irrefl _ h).elim
        | cast i =>
          rw [hinit i, hlast]
          intro h v
          exact hlast_anchor i v
      | cast j =>
        cases i using Fin.lastCases with
        | last => intro h; exact (not_lt_of_ge (Fin.castSucc_lt_last j).le h).elim
        | cast i =>
          rw [hinit i, hinit j]
          exact hanchor i j
    · intro i j
      cases j using Fin.lastCases with
      | last =>
        cases i using Fin.lastCases with
        | last => intro h; exact (lt_irrefl _ h).elim
        | cast i =>
          rw [hinit i, hlast]
          intro h u v
          exact hlast_layer i ⟨(C i).point u, (C i).mem_group u⟩ v
      | cast j =>
        cases i using Fin.lastCases with
        | last => intro h; exact (not_lt_of_ge (Fin.castSucc_lt_last j).le h).elim
        | cast i =>
          rw [hinit i, hinit j]
          exact hlayer i j
    · intro k
      cases k using Fin.lastCases with
      | last =>
        rw [hlast]
        change scalarCreditRate p * B.halfRank (e (Fin.last M)) ≤
          C_last.credit + scalarDefect p + scalarCreditRate p *
            ((∑ i : Fin M, B.interactionRank (e' i) (e (Fin.last M))) +
              M * Nat.clog p ((2 * n) ^ 2))
        simpa only [Fintype.card_fin] using hlast_credit
      | cast k =>
        rw [hinit k]
        exact hcredit k

theorem selected_stage_credit_bound [Finite G] [Fact p.Prime]
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n)
    {M : ℕ} (e : Fin M → Fin B.length) (he : StrictMono e) :
    scalarCreditRate p * (∑ k, B.halfRank (e k)) ≤
      n - 1 + M * scalarDefect p + scalarCreditRate p *
        ((∑ k, B.selectedInteractionSum e k) + M * M * Nat.clog p ((2 * n) ^ 2)) := by
  classical
  obtain ⟨C, hanchor, hlayer, hcredit⟩ := B.exists_selected_stage_cliques hn e he
  have htotal := layered_credit_le_of_fin hG hn (fun k => (C k).credit)
    (fun k => (C k).point) (fun k => D.term (e k + 1)) (fun k => (C k).leading)
    hanchor hlayer
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hcredit k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hc : (∑ k, (C k).credit) ≤ n - 1 := by omega
  have hlevels : (∑ k : Fin M, k.val) ≤ M * M := by
    calc
      (∑ k : Fin M, k.val) ≤ ∑ _k : Fin M, M :=
        Finset.sum_le_sum (fun k _ => Nat.le_of_lt k.2)
      _ = M * M := by simp
  refine hsum.trans ?_
  exact Nat.add_le_add (Nat.add_le_add_right hc _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlevels) _))

end CentralBranch

end Erdos117

-- module ErdosProblems.Erdos117.RankSum

namespace Erdos117

open scoped BigOperators

namespace CentralBranch

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  {D : CentralChain G p} (B : CentralBranch D)

theorem selected_interaction_mul_le
    (hG : commutator G ≤ Subgroup.center G) {n R : ℕ}
    (hn : NoncommutingBound G n) (hR : 0 < R)
    (hcut : 128 * n * Nat.clog p ((2 * n) ^ 2) ≤ scalarCreditRate p * R * R)
    {M : ℕ} (e : Fin M → Fin B.length) (he : StrictMono e)
    (hm : ∀ k, R ≤ B.halfRank (e k)) :
    (∑ k, B.selectedInteractionSum e k) * (scalarCreditRate p * R) ≤
      M * M * (4 * n) := by
  have hpair (k : Fin M) (i : Fin k.val) :
      B.interactionRank (selectedPrevious e k i) (e k) *
        (scalarCreditRate p * R) ≤ 4 * n := by
    have hik : selectedPrevious e k i < e k := he i.2
    have hexp := B.expensive_interaction hG hn hik (hR.trans_le (hm k))
      (hcut.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hm k)) (hm k)))
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hm k))).trans hexp
  have hlevel (k : Fin M) :
      B.selectedInteractionSum e k * (scalarCreditRate p * R) ≤ M * (4 * n) := by
    calc
      _ = ∑ i : Fin k.val, B.interactionRank (selectedPrevious e k i) (e k) *
          (scalarCreditRate p * R) := by rw [selectedInteractionSum, Finset.sum_mul]
      _ ≤ ∑ _i : Fin k.val, 4 * n := Finset.sum_le_sum (fun i _ => hpair k i)
      _ = k.val * (4 * n) := by simp
      _ ≤ M * (4 * n) := Nat.mul_le_mul_right _ (Nat.le_of_lt k.2)
  calc
    _ = ∑ k, B.selectedInteractionSum e k * (scalarCreditRate p * R) :=
      Finset.sum_mul _ _ _
    _ ≤ ∑ _k : Fin M, M * (4 * n) := Finset.sum_le_sum (fun k _ => hlevel k)
    _ = M * M * (4 * n) := by simp [Nat.mul_assoc]

theorem rank_sum_cutoff
    (hG : commutator G ≤ Subgroup.center G) {n R : ℕ}
    (hn : NoncommutingBound G n) (hR : 0 < R)
    (hcut : 128 * n * Nat.clog p ((2 * n) ^ 2) ≤ scalarCreditRate p * R * R) :
    scalarCreditRate p * R * (∑ k, B.halfRank k) ≤
      R * (n + B.length * scalarDefect p) +
      scalarCreditRate p * B.length * R * R + 4 * n * B.length * B.length +
      scalarCreditRate p * R * B.length * B.length * Nat.clog p ((2 * n) ^ 2) := by
  classical
  let E : Finset (Fin B.length) := Finset.univ.filter (fun k => R ≤ B.halfRank k)
  let e : Fin E.card ↪o Fin B.length := E.orderEmbOfFin rfl
  have hm (k : Fin E.card) : R ≤ B.halfRank (e k) := by
    have hk := E.orderEmbOfFin_mem rfl k
    exact (Finset.mem_filter.mp hk).2
  have hcard : E.card ≤ B.length := by
    simpa using Finset.card_le_card (Finset.filter_subset (fun k => R ≤ B.halfRank k)
      (Finset.univ : Finset (Fin B.length)))
  have hsum : (∑ k : Fin E.card, B.halfRank (e k)) = ∑ k ∈ E, B.halfRank k := by
    calc
      _ = ∑ k ∈ Finset.univ.map e.toEmbedding, B.halfRank k := by rw [Finset.sum_map]; rfl
      _ = _ := by rw [show Finset.univ.map e.toEmbedding = E from E.map_orderEmbOfFin_univ rfl]
  have hselected := B.selected_stage_credit_bound hG hn e e.strictMono
  rw [hsum] at hselected
  have hint := B.selected_interaction_mul_le hG hn hR hcut e e.strictMono hm
  have hexpensive : scalarCreditRate p * R * (∑ k ∈ E, B.halfRank k) ≤
      R * (n + B.length * scalarDefect p) + 4 * n * B.length * B.length +
        scalarCreditRate p * R * B.length * B.length * Nat.clog p ((2 * n) ^ 2) := by
    have hscaled := Nat.mul_le_mul_left R hselected
    have hbase : R * (n - 1 + E.card * scalarDefect p) ≤
        R * (n + B.length * scalarDefect p) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_right _ hcard))
    have hsize : E.card * E.card ≤ B.length * B.length := Nat.mul_le_mul hcard hcard
    have hint' : (∑ k, B.selectedInteractionSum e k) * (scalarCreditRate p * R) ≤
        4 * n * B.length * B.length :=
      hint.trans (by nlinarith [Nat.mul_le_mul_right (4 * n) hsize])
    have hlevels : scalarCreditRate p * R * E.card * E.card * Nat.clog p ((2 * n) ^ 2) ≤
        scalarCreditRate p * R * B.length * B.length * Nat.clog p ((2 * n) ^ 2) := by
      nlinarith [Nat.mul_le_mul_left (scalarCreditRate p * R * Nat.clog p ((2 * n) ^ 2)) hsize]
    nlinarith
  have hcheap : (∑ k ∈ Eᶜ, B.halfRank k) ≤ B.length * R := by
    calc
      _ ≤ ∑ _k ∈ Eᶜ, R := by
        apply Finset.sum_le_sum
        intro k hk
        have hnot : ¬ R ≤ B.halfRank k := by
          simpa only [E, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] using hk
        omega
      _ = Eᶜ.card * R := by simp
      _ ≤ B.length * R := Nat.mul_le_mul_right _ (by simpa using Eᶜ.card_le_univ)
  have htotal := Finset.sum_add_sum_compl E B.halfRank
  have hcheap' := Nat.mul_le_mul_left (scalarCreditRate p * R) hcheap
  rw [← htotal, Nat.mul_add]
  nlinarith only [hexpensive, hcheap']

end CentralBranch

end Erdos117

-- module ErdosProblems.Erdos117.RankOptimization

namespace Erdos117

open scoped BigOperators

theorem optimize_rank_cutoff {w n L ell delta S : ℕ}
    (hw : 0 < w) (hwn : w ≤ 2 * n)
    (hcutoff : ∀ R : ℕ, 0 < R → 128 * n * ell ≤ w * R * R →
      w * R * S ≤ R * (n + L * delta) + w * L * R * R +
        4 * n * L * L + w * R * L * L * ell) :
    (S : ℝ) ≤ (n : ℝ) / w + (L : ℝ) * delta / w +
      24 * ((L : ℝ) + ell + 1) * Real.sqrt ((n : ℝ) * (L + ell + 1) / w) +
      (L : ℝ) * L * ell := by
  let H : ℝ := (L : ℝ) + ell + 1
  let x : ℝ := Real.sqrt ((n : ℝ) * H / w)
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hwn' : (w : ℝ) ≤ 2 * n := by exact_mod_cast hwn
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hell : (0 : ℝ) ≤ ell := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hLH : (L : ℝ) ≤ H := by dsimp [H]; linarith
  have hellH : (ell : ℝ) ≤ H := by dsimp [H]; linarith
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = (n : ℝ) * H / w := Real.sq_sqrt (by positivity)
  have hxx : (w : ℝ) * x * x = (n : ℝ) * H := by
    have h := (eq_div_iff hw'.ne').mp hx_sq
    nlinarith only [h]
  have hquarter : (1 : ℝ) / 4 ≤ x ^ 2 := by
    rw [hx_sq]
    apply (le_div_iff₀ hw').mpr
    have h := mul_le_mul_of_nonneg_left hH hn
    nlinarith only [h, hwn', hw']
  have hxhalf : (1 : ℝ) / 2 ≤ x := by nlinarith only [hx, hquarter]
  let R : ℕ := ⌈16 * x⌉₊ + 1
  have hR : 0 < R := Nat.succ_pos _
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hRlo : 16 * x ≤ (R : ℝ) := by
    have h := Nat.le_ceil (16 * x)
    dsimp [R]
    push_cast
    linarith
  have hRhi : (R : ℝ) ≤ 20 * x := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 16 * x by positivity)
    dsimp [R]
    push_cast
    linarith
  have hxR : x ≤ (R : ℝ) := by linarith
  have hcut' : (128 : ℝ) * n * ell ≤ (w : ℝ) * R * R := by
    calc
      _ ≤ 256 * n * H := by
        have he := mul_le_mul_of_nonneg_left hellH hn
        have hnonneg := mul_nonneg hn (show 0 ≤ H by linarith)
        nlinarith only [he, hnonneg]
      _ = (w : ℝ) * (16 * x) * (16 * x) := by nlinarith only [hxx]
      _ ≤ (w : ℝ) * R * R := by gcongr
  have hcut : 128 * n * ell ≤ w * R * R := by exact_mod_cast hcut'
  have hmain := hcutoff R hR hcut
  have hmain' : (w : ℝ) * R * S ≤ (R : ℝ) * (n + L * delta) +
      (w : ℝ) * L * R * R + 4 * (n : ℝ) * L * L + (w : ℝ) * R * L * L * ell := by
    exact_mod_cast hmain
  have hcheap : (w : ℝ) * L * R * R ≤ (w : ℝ) * R * (20 * H * x) := by
    calc
      _ = (w : ℝ) * R * ((L : ℝ) * R) := by ring
      _ ≤ (w : ℝ) * R * (H * (20 * x)) := by gcongr
      _ = _ := by ring
  have hinteraction : 4 * (n : ℝ) * L * L ≤ (w : ℝ) * R * (4 * H * x) := by
    calc
      _ ≤ 4 * (n : ℝ) * H * H := by gcongr
      _ = (w : ℝ) * x * (4 * H * x) := by
        nlinarith only [congrArg (fun z => z * H) hxx]
      _ ≤ (w : ℝ) * R * (4 * H * x) := by gcongr
  refine le_of_mul_le_mul_left ?_ (mul_pos hw' hR')
  change (w : ℝ) * R * S ≤ (w : ℝ) * R *
    ((n : ℝ) / w + (L : ℝ) * delta / w + 24 * H * x + (L : ℝ) * L * ell)
  calc
    _ ≤ (R : ℝ) * (n + L * delta) + (w : ℝ) * R * (20 * H * x) +
        (w : ℝ) * R * (4 * H * x) + (w : ℝ) * R * L * L * ell := by
      linarith only [hmain', hcheap, hinteraction]
    _ = _ := by field_simp; ring

namespace CentralBranch

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  {D : CentralChain G p} (B : CentralBranch D)

theorem creditRate_le_twice_bound {n : ℕ} (hn : NoncommutingBound G n)
    (hpos : ∃ j, 0 < B.halfRank j) : scalarCreditRate p ≤ 2 * n := by
  obtain ⟨j, hj⟩ := hpos
  have h := B.scalar_credit_bound hn j
  have hn1 := one_le_of_noncommutingBound hn
  have hw : scalarCreditRate p ≤ scalarCreditRate p * B.halfRank j :=
    Nat.le_mul_of_pos_right _ hj
  have hd : scalarDefect p ≤ 2 := by unfold scalarDefect; split <;> omega
  omega

theorem rank_sum_optimized_of_pos
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n)
    (hpos : ∃ j, 0 < B.halfRank j) :
    ((∑ k, B.halfRank k) : ℝ) ≤ (n : ℝ) / scalarCreditRate p +
      (B.length : ℝ) * scalarDefect p / scalarCreditRate p +
      24 * ((B.length : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) *
        Real.sqrt ((n : ℝ) * (B.length + Nat.clog p ((2 * n) ^ 2) + 1) /
          scalarCreditRate p) +
      (B.length : ℝ) * B.length * Nat.clog p ((2 * n) ^ 2) := by
  simpa only [Nat.cast_sum] using
    optimize_rank_cutoff scalarCreditRate_pos (B.creditRate_le_twice_bound hn hpos)
      (fun _ hR hcut => B.rank_sum_cutoff hG hn hR hcut)

theorem rank_sum_optimized
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n) :
    ((∑ k, B.halfRank k) : ℝ) ≤ (n : ℝ) / scalarCreditRate p +
      (B.length : ℝ) * scalarDefect p / scalarCreditRate p +
      24 * ((B.length : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) *
        Real.sqrt ((n : ℝ) * (B.length + Nat.clog p ((2 * n) ^ 2) + 1) /
          scalarCreditRate p) +
      (B.length : ℝ) * B.length * Nat.clog p ((2 * n) ^ 2) := by
  by_cases hpos : ∃ j, 0 < B.halfRank j
  · exact B.rank_sum_optimized_of_pos hG hn hpos
  · have hzero (j : Fin B.length) : B.halfRank j = 0 := by
      by_contra h
      exact hpos ⟨j, Nat.pos_of_ne_zero h⟩
    simp only [hzero, Nat.cast_zero, Finset.sum_const_zero]
    positivity

end CentralBranch

end Erdos117

-- module ErdosProblems.Erdos117.PrimeCoverBound

namespace Erdos117

open scoped BigOperators

theorem nat_sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    nlinarith

theorem prime_sq_le_two_pow_credit {p : ℕ} [Fact p.Prime] :
    p * p ≤ 2 ^ scalarCreditRate p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases h2 : p = 2
  · subst p; norm_num [scalarCreditRate]
  by_cases h3 : p = 3
  · subst p; norm_num [scalarCreditRate]
  simpa only [scalarCreditRate, if_neg h3] using nat_sq_le_two_pow (by omega : 4 ≤ p)

theorem prime_le_scalarCreditRate (p : ℕ) : p ≤ scalarCreditRate p := by
  unfold scalarCreditRate
  split <;> omega

theorem log_prime_div_credit_le {p : ℕ} [Fact p.Prime] :
    Real.log p / scalarCreditRate p ≤ Real.log 2 / 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw : (0 : ℝ) < scalarCreditRate p := by exact_mod_cast scalarCreditRate_pos (p := p)
  have hpow : (p : ℝ) * p ≤ 2 ^ scalarCreditRate p := by
    exact_mod_cast prime_sq_le_two_pow_credit (p := p)
  have hlog := Real.log_le_log (mul_pos hp hp) hpow
  rw [Real.log_mul hp.ne' hp.ne', Real.log_pow] at hlog
  apply (div_le_iff₀ hw).mpr
  linarith

theorem log_prime_div_sqrt_credit_le {p : ℕ} [Fact p.Prime] :
    Real.log p / Real.sqrt (scalarCreditRate p) ≤ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw : (0 : ℝ) < scalarCreditRate p := by exact_mod_cast scalarCreditRate_pos (p := p)
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at hs
  have hroot : Real.sqrt p ≤ Real.sqrt (scalarCreditRate p) :=
    Real.sqrt_le_sqrt (by exact_mod_cast prime_le_scalarCreditRate p)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hw)).mpr
  linarith

theorem logarithmic_rank_bound {p n L ell S : ℕ} [Fact p.Prime]
    (hrank : (S : ℝ) ≤ (n : ℝ) / scalarCreditRate p +
      (L : ℝ) * scalarDefect p / scalarCreditRate p +
      24 * ((L : ℝ) + ell + 1) *
        Real.sqrt ((n : ℝ) * (L + ell + 1) / scalarCreditRate p) +
      (L : ℝ) * L * ell) :
    (L : ℝ) * Real.log 2 + (S : ℝ) * Real.log p ≤
      Real.log 2 / 2 * n + 2 * L +
        48 * Real.sqrt n * ((L : ℝ) + ell + 1) * Real.sqrt ((L : ℝ) + ell + 1) +
        Real.log p * L * L * ell := by
  let H : ℝ := (L : ℝ) + ell + 1
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hlp : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  have hl2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlead : (n : ℝ) / scalarCreditRate p * Real.log p ≤ Real.log 2 / 2 * n := by
    have h := mul_le_mul_of_nonneg_right (log_prime_div_credit_le (p := p)) hn
    calc
      _ = (Real.log p / scalarCreditRate p) * n := by ring
      _ ≤ _ := h
  have hdefect : (L : ℝ) * scalarDefect p / scalarCreditRate p * Real.log p ≤ L := by
    have hd : scalarDefect p ≤ 2 := by unfold scalarDefect; split <;> omega
    have hd' : (scalarDefect p : ℝ) ≤ 2 := by exact_mod_cast hd
    have hratio : Real.log p / scalarCreditRate p ≤ 1 / 2 :=
      (log_prime_div_credit_le (p := p)).trans (by linarith)
    have h := mul_le_mul hratio hd' (by positivity : (0 : ℝ) ≤ scalarDefect p)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h' := mul_le_mul_of_nonneg_left h hL
    calc
      _ = (L : ℝ) * (Real.log p / scalarCreditRate p * scalarDefect p) := by ring
      _ ≤ (L : ℝ) * (1 / 2 * 2) := h'
      _ = L := by ring
  have herr : 24 * H * Real.sqrt ((n : ℝ) * H / scalarCreditRate p) * Real.log p ≤
      48 * Real.sqrt n * H * Real.sqrt H := by
    rw [Real.sqrt_div (mul_nonneg hn hH), Real.sqrt_mul hn]
    have h := mul_le_mul_of_nonneg_left (log_prime_div_sqrt_credit_le (p := p))
      (show 0 ≤ 24 * Real.sqrt n * H * Real.sqrt H by positivity)
    calc
      _ = (24 * Real.sqrt n * H * Real.sqrt H) *
          (Real.log p / Real.sqrt (scalarCreditRate p)) := by ring
      _ ≤ (24 * Real.sqrt n * H * Real.sqrt H) * 2 := h
      _ = _ := by ring
  have hmain := mul_le_mul_of_nonneg_right hrank hlp
  have hlength := mul_le_mul_of_nonneg_left hl2 hL
  change 24 * H * Real.sqrt ((n : ℝ) * H / scalarCreditRate p) * Real.log p ≤ _ at herr
  change (L : ℝ) * Real.log 2 + (S : ℝ) * Real.log p ≤
    Real.log 2 / 2 * n + 2 * L + 48 * Real.sqrt n * H * Real.sqrt H +
      Real.log p * L * L * ell
  change (S : ℝ) * Real.log p ≤ ((n : ℝ) / scalarCreditRate p +
    (L : ℝ) * scalarDefect p / scalarCreditRate p +
      24 * H * Real.sqrt ((n : ℝ) * H / scalarCreditRate p) + (L : ℝ) * L * ell) *
        Real.log p at hmain
  nlinarith only [hmain, hlength, hlead, hdefect, herr]

namespace CentralBranch

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  {D : CentralChain G p} (B : CentralBranch D)

theorem log_cover_cost_le
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n) :
    Real.log (2 ^ B.length * p ^ (∑ k, B.halfRank k) : ℕ) ≤
      Real.log 2 / 2 * n + 2 * B.length +
        48 * Real.sqrt n * ((B.length : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) *
          Real.sqrt ((B.length : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) +
        Real.log p * B.length * B.length * Nat.clog p ((2 * n) ^ 2) := by
  have h := logarithmic_rank_bound (p := p) (S := ∑ k, B.halfRank k)
    (by simpa only [Nat.cast_sum] using B.rank_sum_optimized hG hn)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul (pow_ne_zero _ (show (2 : ℝ) ≠ 0 by norm_num)) (pow_ne_zero _ hp),
    Real.log_pow, Real.log_pow]
  exact h

end CentralBranch

theorem exists_class_two_prime_cover {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p G)
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ L k : ℕ, Nat.card (commutator G) = p ^ L ∧ HasAbelianCover G k ∧
      Real.log k ≤ Real.log 2 / 2 * n + 2 * L +
        48 * Real.sqrt n * ((L : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) *
          Real.sqrt ((L : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) +
        Real.log p * L * L * Nat.clog p ((2 * n) ^ 2) := by
  obtain ⟨D, B, hD, hcard, hcover⟩ := exists_indexed_branch_cover hP hG
  exact ⟨B.length, _, hcard, hcover, B.log_cover_cost_le hG hn⟩

end Erdos117

-- module ErdosProblems.Erdos117.DirectProducts

namespace Erdos117

open scoped BigOperators

theorem hasAbelianCover_one {G : Type*} [Group G] [IsMulCommutative G] :
    HasAbelianCover G 1 := by
  refine ⟨fun _ => ⊤, fun _ => inferInstance, fun x => ⟨0, ?_⟩⟩
  trivial

theorem class_two_subgroup {G : Type*} [Group G]
    (hG : commutator G ≤ Subgroup.center G) (H : Subgroup G) :
    commutator H ≤ Subgroup.center H := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply Subgroup.mem_center_iff.mpr
  intro z
  apply Subtype.ext
  exact Subgroup.mem_center_iff.mp
    (hG (Subgroup.commutator_mem_commutator (Subgroup.mem_top (x : G))
      (Subgroup.mem_top (y : G)))) (z : G)

theorem isNilpotent_of_class_two {G : Type*} [Group G]
    (hG : commutator G ≤ Subgroup.center G) : Group.IsNilpotent G := by
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨2, ?_⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
    Subgroup.commutator_top_right_eq_bot_iff_le_center]
  exact hG

theorem exists_exact_clique_bound {G : Type*} [Group G] {n : ℕ}
    (hn : NoncommutingBound G n) :
    ∃ k ≤ n, NoncommutingBound G k ∧
      ∃ a : Fin k → G, ∀ i j, i ≠ j → ¬Commute (a i) (a j) := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_maximum_noncommuting_set hn
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, hn s hs, hmax, fun i => (e.symm i).val, ?_⟩
  intro i j hij hc
  exact hs (e.symm i).2 (e.symm j).2
    (fun h => hij (e.symm.injective (Subtype.ext h))) hc

theorem hasAbelianCover_pi {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] {k : ι → ℕ}
    (hk : ∀ i, HasAbelianCover (G i) (k i)) :
    HasAbelianCover (∀ i, G i) (∏ i, k i) := by
  classical
  choose c hc using fun i => (hasAbelianCover_iff_coloring (k i)).mp (hk i)
  let e : (∀ i, Fin (k i)) ≃ Fin (∏ i, k i) := Fintype.equivFinOfCardEq (by simp)
  apply (hasAbelianCover_iff_coloring _).mpr
  refine ⟨fun x => e (fun i => c i (x i)), ?_⟩
  intro x y hxy
  have h := e.injective hxy
  exact funext (fun i => (hc i (x i) (y i) (congrFun h i)).eq)

theorem pi_noncommuting_family {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {k : ι → ℕ} (a : ∀ i, Fin (k i) → G i)
    (ha : ∀ i u v, u ≠ v → ¬Commute (a i u) (a i v)) :
    ∀ u v : (∀ i, Fin (k i)), u ≠ v →
      ¬Commute (fun i => a i (u i)) (fun i => a i (v i)) := by
  intro u v huv hc
  apply huv
  funext i
  by_contra hne
  exact ha i (u i) (v i) hne (congrFun hc.eq i)

theorem product_clique_card_le {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ}
    (hn : NoncommutingBound (∀ i, G i) n) {k : ι → ℕ}
    (a : ∀ i, Fin (k i) → G i)
    (ha : ∀ i u v, u ≠ v → ¬Commute (a i u) (a i v)) :
    (∏ i, k i) ≤ n := by
  classical
  simpa using hn.card_le (pi_noncommuting_family a ha)

theorem three_le_of_nonabelian {G : Type*} [Group G] {n : ℕ}
    (hn : NoncommutingBound G n) (hG : ¬IsMulCommutative G) : 3 ≤ n := by
  classical
  obtain ⟨x, y, hxy⟩ : ∃ x y : G, ¬Commute x y := by
    by_contra h
    apply hG
    apply IsMulCommutative.of_comm
    intro x y
    by_contra hxy
    exact h ⟨x, y, hxy⟩
  have hxxy : ¬Commute x (x * y) := by
    intro h
    apply hxy
    simpa only [inv_mul_cancel_left] using (Commute.refl x).inv_right.mul_right h
  have hyxy : ¬Commute y (x * y) := by
    intro h
    apply hxy
    have h' : Commute y x := by
      simpa only [mul_inv_cancel_right] using h.mul_right (Commute.refl y).inv_right
    exact h'.symm
  let a : Fin 3 → G := ![x, y, x * y]
  have ha : ∀ i j, i ≠ j → ¬Commute (a i) (a j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hxy
    · exact hxxy
    · exact fun h => hxy h.symm
    · exact (hij rfl).elim
    · exact hyxy
    · exact fun h => hxxy h.symm
    · exact fun h => hyxy h.symm
    · exact (hij rfl).elim
  simpa using hn.card_le ha

theorem exists_factor_clique_bounds {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ}
    (hn : NoncommutingBound (∀ i, G i) n) :
    ∃ k : ι → ℕ, (∀ i, NoncommutingBound (G i) (k i)) ∧
      (∀ i, 1 ≤ k i) ∧ (∀ i, ¬IsMulCommutative (G i) → 3 ≤ k i) ∧ (∏ i, k i) ≤ n := by
  classical
  have hfactor (i : ι) : NoncommutingBound (G i) n :=
    noncommutingBound_of_surjective (fun x : ∀ i, G i => x i)
      (fun x => ⟨Function.update 1 i x, by simp⟩)
      (fun _ _ h => congrFun h.eq i) hn
  choose k hkn hk a ha using fun i => exists_exact_clique_bound (hfactor i)
  exact ⟨k, hk, fun i => one_le_of_noncommutingBound (hk i),
    fun i => three_le_of_nonabelian (hk i), product_clique_card_le hn a ha⟩

noncomputable def nilpotentSylowEquiv {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] :
    (∀ p : (Nat.card G).primeFactors, (default : Sylow p.val G)) ≃* G := by
  let e := Sylow.directProductOfNormal (G := G) (fun {p} hp P => inferInstance)
  let e' : (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p.val G, P) ≃*
      (∀ p : (Nat.card G).primeFactors, (default : Sylow p.val G)) :=
    MulEquiv.piCongrRight (fun p => by
      letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      letI := Sylow.unique_of_normal (default : Sylow p.val G) inferInstance
      exact MulEquiv.piUnique (fun P : Sylow p.val G => P))
  exact e'.symm.trans e

end Erdos117

-- module ErdosProblems.Erdos117.SylowCover

namespace Erdos117

open scoped BigOperators

noncomputable def primeCoverLogBound (p n L : ℕ) : ℝ :=
  Real.log 2 / 2 * n + 2 * L +
    48 * Real.sqrt n * ((L : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) *
      Real.sqrt ((L : ℝ) + Nat.clog p ((2 * n) ^ 2) + 1) +
    Real.log p * L * L * Nat.clog p ((2 * n) ^ 2)

open scoped Classical in

theorem exists_class_two_sylow_cover_exact {G : Type*} [Group G] [Finite G]
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ c L k : (Nat.card G).primeFactors → ℕ,
      (∀ p, NoncommutingBound (default : Sylow p.val G) (c p)) ∧
      (∀ p, 1 ≤ c p) ∧
      (∀ p, ¬IsMulCommutative (default : Sylow p.val G) → 3 ≤ c p) ∧
      (∏ p, c p) ≤ n ∧
      (∀ p, p.val ^ L p = Nat.card (commutator (default : Sylow p.val G))) ∧
      HasAbelianCover G (∏ p, k p) ∧
      Real.log (∏ p, k p : ℕ) ≤
        ∑ p, if IsMulCommutative (default : Sylow p.val G) then 0
          else primeCoverLogBound p.val (c p) (L p) := by
  classical
  have := isNilpotent_of_class_two hG
  let e := nilpotentSylowEquiv (G := G)
  obtain ⟨c, hc, hc1, hc3, hprod⟩ :=
    exists_factor_clique_bounds (noncommutingBound_mulEquiv e.symm hn)
  have hlocal (p : (Nat.card G).primeFactors) :
      ∃ L k : ℕ, p.val ^ L = Nat.card (commutator (default : Sylow p.val G)) ∧
        HasAbelianCover (default : Sylow p.val G) k ∧
        Real.log k ≤ if IsMulCommutative (default : Sylow p.val G) then 0
          else primeCoverLogBound p.val (c p) L := by
    have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    by_cases hcomm : IsMulCommutative (default : Sylow p.val G)
    · have := hcomm
      refine ⟨0, 1, ?_, hasAbelianCover_one, ?_⟩
      · rw [pow_zero, commutator_eq_bot]
        simp
      · simp [hcomm]
    · obtain ⟨L, k, hcard, hcover, hlog⟩ := exists_class_two_prime_cover
        (default : Sylow p.val G).isPGroup'
        (class_two_subgroup hG (default : Sylow p.val G)) (hc p)
      refine ⟨L, k, ?_, hcover, ?_⟩
      · exact hcard.symm
      · simpa only [if_neg hcomm, primeCoverLogBound] using hlog
  choose L k hcard hk hcost using hlocal
  refine ⟨c, L, k, hc, hc1, hc3, hprod, hcard, ?_, ?_⟩
  · exact hasAbelianCover_mulEquiv e (hasAbelianCover_pi hk)
  · have hk0 (p : (Nat.card G).primeFactors) : (k p : ℝ) ≠ 0 := by
      have hpos := one_le_of_noncommutingBound (noncommutingBound_of_abelianCover (hk p))
      exact_mod_cast (by omega : k p ≠ 0)
    rw [Nat.cast_prod, Real.log_prod (fun p _ => hk0 p)]
    exact Finset.sum_le_sum (fun p _ => hcost p)

end Erdos117

-- module ErdosProblems.Erdos117.ProductArithmetic

namespace Erdos117

open scoped BigOperators

theorem factor_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {i : ι} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  classical
  calc
    _ = ∏ j ∈ {i}, f j := by simp
    _ ≤ ∏ j ∈ s, f j := Finset.prod_le_prod_of_subset_of_one_le
      (Finset.singleton_subset_iff.mpr hi)
      (by intro j hj; have hji := Finset.mem_singleton.mp hj; subst j; linarith [hf i hi])
      (fun j hj _ => hf j hj)

theorem three_le_prod_of_nonempty {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 3 ≤ f i) : 3 ≤ ∏ i ∈ s, f i := by
  obtain ⟨i, hi⟩ := hs
  exact (hf i hi).trans (factor_le_prod_of_one_le s f (fun j hj => by linarith [hf j hj]) hi)

theorem sum_le_prod_of_three_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∀ i ∈ s, 3 ≤ f i) → (∑ i ∈ s, f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hf
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 3 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    by_cases hs : s = ∅
    · simp [hs]
    have hprod := three_le_prod_of_nonempty s f (Finset.nonempty_iff_ne_empty.mpr hs) hfs
    have hsum := ih hfs
    have hleft := mul_le_mul_of_nonneg_left (show 2 ≤ ∏ j ∈ s, f j by linarith)
      (show 0 ≤ f i by linarith)
    have hright := mul_le_mul_of_nonneg_right (show 2 ≤ f i by linarith)
      (show 0 ≤ ∏ j ∈ s, f j by linarith)
    nlinarith only [hleft, hright, hsum]

theorem sum_sqrt_le_twice_sqrt_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∀ i ∈ s, 3 ≤ f i) →
      (∑ i ∈ s, Real.sqrt (f i)) ≤ 2 * Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro hf
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, 3 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    by_cases hs : s = ∅
    · simp only [hs, Finset.sum_empty, Finset.prod_empty, add_zero, mul_one]
      nlinarith only [Real.sqrt_nonneg (f i)]
    have hprod := three_le_prod_of_nonempty s f (Finset.nonempty_iff_ne_empty.mpr hs) hfs
    have hsum := ih hfs
    have hsqrt_i : (3 : ℝ) / 2 ≤ Real.sqrt (f i) := by
      nlinarith only [Real.sq_sqrt (show 0 ≤ f i by linarith), Real.sqrt_nonneg (f i), hfi]
    have hsqrt_s : (3 : ℝ) / 2 ≤ Real.sqrt (∏ j ∈ s, f j) := by
      nlinarith only [Real.sq_sqrt (show 0 ≤ ∏ j ∈ s, f j by linarith),
        Real.sqrt_nonneg (∏ j ∈ s, f j), hprod]
    rw [Real.sqrt_mul (show 0 ≤ f i by linarith)]
    have hcross := mul_nonneg
      (show 0 ≤ Real.sqrt (∏ j ∈ s, f j) - 3 / 2 by linarith)
      (show 0 ≤ Real.sqrt (f i) - 1 by linarith)
    nlinarith only [hcross, hsqrt_i, hsum]

theorem sum_factor_cost_le {ι : Type*} (s : Finset ι) (c : ι → ℕ) (f : ι → ℝ)
    (hc : ∀ i ∈ s, 3 ≤ c i) {n : ℕ} (hprod : (∏ i ∈ s, c i) ≤ n)
    {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hf : ∀ i ∈ s, f i ≤ a * c i + b * Real.sqrt (c i) + d) :
    (∑ i ∈ s, f i) ≤ a * n + 2 * b * Real.sqrt n + d * Nat.log 2 n := by
  have hc' (i : ι) (hi : i ∈ s) : (3 : ℝ) ≤ c i := by exact_mod_cast hc i hi
  have hprod' : (∏ i ∈ s, (c i : ℝ)) ≤ n := by exact_mod_cast hprod
  have hsum : (∑ i ∈ s, (c i : ℝ)) ≤ n :=
    (sum_le_prod_of_three_le s (fun i => (c i : ℝ)) hc').trans hprod'
  have hroot : (∑ i ∈ s, Real.sqrt (c i)) ≤ 2 * Real.sqrt n :=
    (sum_sqrt_le_twice_sqrt_prod s (fun i => (c i : ℝ)) hc').trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod') (by norm_num))
  have hpow : 2 ^ s.card ≤ n := by
    calc
      _ = ∏ _i ∈ s, 2 := by simp
      _ ≤ ∏ i ∈ s, c i := Finset.prod_le_prod' (fun i hi => (by decide : 2 ≤ 3).trans (hc i hi))
      _ ≤ n := hprod
  have hn : n ≠ 0 := by
    have hpos : 0 < 2 ^ s.card := Nat.pow_pos (by decide)
    omega
  have hcard : s.card ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) hn).mpr hpow
  have hcard' : (s.card : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hcard
  calc
    _ ≤ ∑ i ∈ s, (a * c i + b * Real.sqrt (c i) + d) :=
      Finset.sum_le_sum (fun i hi => hf i hi)
    _ = a * (∑ i ∈ s, (c i : ℝ)) + b * (∑ i ∈ s, Real.sqrt (c i)) + s.card * d := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ a * n + b * (2 * Real.sqrt n) + Nat.log 2 n * d :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsum ha)
        (mul_le_mul_of_nonneg_left hroot hb)) (mul_le_mul_of_nonneg_right hcard' hd)
    _ = _ := by ring

end Erdos117

-- module ErdosProblems.Erdos117.ClassTwoCoverBound

namespace Erdos117

open scoped BigOperators

theorem primeCoverLogBound_le_uniform {p c n L q : ℕ} [Fact p.Prime]
    (hcn : c ≤ n) (hsize : p ^ L ≤ 2 ^ q) :
    primeCoverLogBound p c L ≤ Real.log 2 / 2 * c + 2 * q +
      48 * Real.sqrt c * ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) *
        Real.sqrt ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) +
      (q : ℝ) * q * Nat.clog 2 ((2 * n) ^ 2) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hLq : L ≤ q := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hp L).trans hsize)
  have hLq' : (L : ℝ) ≤ q := by exact_mod_cast hLq
  have hell : Nat.clog p ((2 * c) ^ 2) ≤ Nat.clog 2 ((2 * n) ^ 2) :=
    Nat.clog_mono (by decide) hp (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hcn) 2)
  have hell' : (Nat.clog p ((2 * c) ^ 2) : ℝ) ≤ Nat.clog 2 ((2 * n) ^ 2) := by
    exact_mod_cast hell
  have hlogsize : (L : ℝ) * Real.log p ≤ (q : ℝ) * Real.log 2 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hsize' : (p : ℝ) ^ L ≤ 2 ^ q := by exact_mod_cast hsize
    simpa only [Real.log_pow] using Real.log_le_log (pow_pos hp0 L) hsize'
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hweighted : Real.log p * L ≤ (q : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    nlinarith only [hlogsize, h]
  have htail : Real.log p * L * L * Nat.clog p ((2 * c) ^ 2) ≤
      (q : ℝ) * q * Nat.clog 2 ((2 * n) ^ 2) := by
    exact mul_le_mul
      (mul_le_mul hweighted hLq' (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hell' (Nat.cast_nonneg _) (by positivity)
  unfold primeCoverLogBound
  have hroot :
      48 * Real.sqrt c * ((L : ℝ) + Nat.clog p ((2 * c) ^ 2) + 1) *
        Real.sqrt ((L : ℝ) + Nat.clog p ((2 * c) ^ 2) + 1) ≤
      48 * Real.sqrt c * ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) *
        Real.sqrt ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) := by
    gcongr
  linarith only [hLq', hroot, htail]

open scoped Classical in

theorem exists_class_two_cover_bound_of_sylow_card_le {G : Type*} [Group G] [Finite G]
    (hG : commutator G ≤ Subgroup.center G) {n q : ℕ} (hn : NoncommutingBound G n)
    (hsylow : ∀ p : (Nat.card G).primeFactors,
      Nat.card (commutator (default : Sylow p.val G)) ≤ 2 ^ q) :
    let ell := Nat.clog 2 ((2 * n) ^ 2)
    ∃ k : ℕ, HasAbelianCover G k ∧
      Real.log k ≤ Real.log 2 / 2 * n +
        96 * Real.sqrt n * ((q : ℝ) + ell + 1) * Real.sqrt ((q : ℝ) + ell + 1) +
        (2 * (q : ℝ) + (q : ℝ) * q * ell) * Nat.log 2 n := by
  classical
  let ell := Nat.clog 2 ((2 * n) ^ 2)
  let H : ℝ := (q : ℝ) + ell + 1
  change ∃ k : ℕ, HasAbelianCover G k ∧
    Real.log k ≤ Real.log 2 / 2 * n + 96 * Real.sqrt n * H * Real.sqrt H +
      (2 * (q : ℝ) + (q : ℝ) * q * ell) * Nat.log 2 n
  obtain ⟨c, L, k, hc, hc1, hc3, hprod, hcard, hcover, hlog⟩ :=
    exists_class_two_sylow_cover_exact hG hn
  let J : Finset (Nat.card G).primeFactors := Finset.univ.filter
    (fun p => ¬IsMulCommutative (default : Sylow p.val G))
  have hJ3 (p : (Nat.card G).primeFactors) (hp : p ∈ J) : 3 ≤ c p :=
    hc3 p (Finset.mem_filter.mp hp).2
  have hprodJ : (∏ p ∈ J, c p) ≤ n := by
    apply le_trans ?_ hprod
    exact Finset.prod_le_prod_of_subset_of_one_le' J.subset_univ (fun p _ _ => hc1 p)
  have hcn (p : (Nat.card G).primeFactors) : c p ≤ n :=
    (Finset.single_le_prod' (fun p _ => hc1 p) (Finset.mem_univ p)).trans hprod
  have hsize (p : (Nat.card G).primeFactors) : p.val ^ L p ≤ 2 ^ q :=
    (hcard p).le.trans (hsylow p)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hlocal (p : (Nat.card G).primeFactors) (_hp : p ∈ J) :
      primeCoverLogBound p.val (c p) (L p) ≤
        (Real.log 2 / 2) * c p + (48 * H * Real.sqrt H) * Real.sqrt (c p) +
          (2 * (q : ℝ) + (q : ℝ) * q * ell) := by
    have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have h := primeCoverLogBound_le_uniform (hcn p) (hsize p)
    calc
      _ ≤ Real.log 2 / 2 * c p + 2 * q + 48 * Real.sqrt (c p) * H * Real.sqrt H +
          (q : ℝ) * q * ell := h
      _ = _ := by ring
  have hsum := sum_factor_cost_le J c (fun p => primeCoverLogBound p.val (c p) (L p))
    hJ3 hprodJ (by positivity : 0 ≤ Real.log 2 / 2)
    (by positivity : 0 ≤ 48 * H * Real.sqrt H)
    (by positivity : 0 ≤ 2 * (q : ℝ) + (q : ℝ) * q * ell) hlocal
  refine ⟨∏ p, k p, hcover, ?_⟩
  calc
    _ ≤ ∑ p ∈ J, primeCoverLogBound p.val (c p) (L p) := by
      simpa only [J, Finset.sum_filter, ite_not] using hlog
    _ ≤ Real.log 2 / 2 * n + 2 * (48 * H * Real.sqrt H) * Real.sqrt n +
        (2 * (q : ℝ) + (q : ℝ) * q * ell) * Nat.log 2 n := hsum
    _ = _ := by ring

end Erdos117

-- module ErdosProblems.Erdos117.GlobalCoverBound

namespace Erdos117

def coverExtensionPolynomial (n : ℕ) : ℕ := 2 * (2 * n) ^ 2 * ((2 * n) ^ 2 * n + 1)

end Erdos117

-- module ErdosProblems.Erdos117.LogScale

namespace Erdos117

open Filter Asymptotics
open scoped Topology

def logScale (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

theorem logScale_pos (n : ℕ) : 0 < logScale n := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
  by_contra hn
  have hz : logScale n = 0 := by omega
  change n + 2 ≤ 2 ^ logScale n at h
  rw [hz, pow_zero] at h
  omega

theorem le_two_pow_logScale (n : ℕ) : n + 2 ≤ 2 ^ logScale n :=
  Nat.le_pow_clog (by decide) _

theorem conjugacy_clog_le_logScale (n : ℕ) :
    Nat.clog 2 ((2 * n) ^ 2) ≤ 4 * logScale n := by
  have hn : 2 * n ≤ (n + 2) ^ 2 := by nlinarith
  apply Nat.clog_le_of_le_pow
  calc
    (2 * n) ^ 2 ≤ ((n + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left hn 2
    _ = (n + 2) ^ 4 := by ring
    _ ≤ (2 ^ logScale n) ^ 4 := Nat.pow_le_pow_left (le_two_pow_logScale n) 4
    _ = 2 ^ (4 * logScale n) := by rw [← pow_mul, Nat.mul_comm]

theorem floor_log_le_logScale (n : ℕ) : Nat.log 2 n ≤ logScale n :=
  (Nat.log_le_clog 2 n).trans (Nat.clog_mono_right 2 (by omega))

theorem coverExtensionPolynomial_le_pow (n : ℕ) :
    coverExtensionPolynomial n ≤ (n + 2) ^ 11 := by
  have hbase : 2 ≤ n + 2 := by omega
  have htwo : 2 * n ≤ (n + 2) ^ 2 := by nlinarith
  have hsquare : (2 * n) ^ 2 ≤ (n + 2) ^ 4 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left htwo 2
  have hterm : (2 * n) ^ 2 * n ≤ (n + 2) ^ 5 := by
    calc
      _ ≤ (n + 2) ^ 4 * (n + 2) := Nat.mul_le_mul hsquare (by omega)
      _ = _ := by ring
  have hone : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hterm' : (2 * n) ^ 2 * n + 1 ≤ (n + 2) ^ 6 := by
    calc
      _ ≤ 2 * (n + 2) ^ 5 := by omega
      _ ≤ (n + 2) * (n + 2) ^ 5 := Nat.mul_le_mul_right _ hbase
      _ = _ := by ring
  calc
    _ ≤ (n + 2) * (n + 2) ^ 4 * (n + 2) ^ 6 :=
      Nat.mul_le_mul (Nat.mul_le_mul hbase hsquare) hterm'
    _ = _ := by ring

theorem log_coverExtensionPolynomial_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (coverExtensionPolynomial n) ≤ 11 * logScale n := by
  have hC : 0 < coverExtensionPolynomial n := by unfold coverExtensionPolynomial; positivity
  have hpow : coverExtensionPolynomial n ≤ 2 ^ (11 * logScale n) := by
    calc
      _ ≤ (n + 2) ^ 11 := coverExtensionPolynomial_le_pow n
      _ ≤ (2 ^ logScale n) ^ 11 := Nat.pow_le_pow_left (le_two_pow_logScale n) 11
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  have hreal : (coverExtensionPolynomial n : ℝ) ≤ 2 ^ (11 * logScale n) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by exact_mod_cast hC) hreal
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  exact hlog.trans (by
    have h := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 11 * (logScale n : ℝ) by positivity)
    simpa only [mul_one] using h)

theorem logScale_le_log (n : ℕ) :
    (logScale n : ℝ) ≤ (2 / Real.log 2) * Real.log ((n : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : Real.log 2 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hratio : 1 ≤ Real.log ((n : ℝ) + 2) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr (by simpa using hbase)
  have hceil : (logScale n : ℝ) ≤ Real.log ((n : ℝ) + 2) / Real.log 2 + 1 := by
    have hnonneg : 0 ≤ Real.logb (2 : ℝ) ((n + 2 : ℕ) : ℝ) := by
      simp only [Real.logb, Nat.cast_add, Nat.cast_ofNat]
      positivity
    have h := (Nat.ceil_lt_add_one hnonneg).le
    have heq : ⌈Real.logb (2 : ℝ) ((n + 2 : ℕ) : ℝ)⌉₊ = logScale n := by
      simpa only [Nat.cast_ofNat, logScale] using Real.natCeil_logb_natCast 2 (n + 2)
    rw [heq] at h
    simpa only [Real.logb, Nat.cast_add, Nat.cast_ofNat, logScale] using h
  calc
    _ ≤ Real.log ((n : ℝ) + 2) / Real.log 2 + 1 := hceil
    _ ≤ 2 * (Real.log ((n : ℝ) + 2) / Real.log 2) := by linarith
    _ = _ := by ring

theorem logScale_isBigO_log :
    (fun n : ℕ => (logScale n : ℝ)) =O[atTop] (fun n : ℕ => Real.log ((n : ℝ) + 2)) := by
  apply IsBigO.of_bound (2 / Real.log 2)
  apply Filter.Eventually.of_forall
  intro n
  have hlog : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog] using
    logScale_le_log n

theorem sqrt_add_two_isBigO_sqrt :
    (fun n : ℕ => Real.sqrt ((n : ℝ) + 2)) =O[atTop] (fun n : ℕ => Real.sqrt n) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), hn']

theorem log_cube_isLittleO_sqrt :
    (fun n : ℕ => (Real.log ((n : ℝ) + 2)) ^ 3) =o[atTop] (fun n : ℕ => Real.sqrt n) := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto hshift
  change (fun n : ℕ => (Real.log ((n : ℝ) + 2)) ^ (3 : ℝ)) =o[atTop]
    (fun n : ℕ => ((n : ℝ) + 2) ^ (1 / 2 : ℝ)) at h
  have h' : (fun n : ℕ => (Real.log ((n : ℝ) + 2)) ^ 3) =o[atTop]
      (fun n : ℕ => Real.sqrt ((n : ℝ) + 2)) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_ofNat] using h
  exact h'.trans_isBigO sqrt_add_two_isBigO_sqrt

theorem logScale_cube_isLittleO_sqrt :
    (fun n : ℕ => (logScale n : ℝ) ^ 3) =o[atTop] (fun n : ℕ => Real.sqrt n) :=
  (logScale_isBigO_log.pow 3).trans_isLittleO log_cube_isLittleO_sqrt

theorem eventually_logScale_cube_le_sqrt :
    ∀ᶠ n : ℕ in atTop, (logScale n : ℝ) ^ 3 ≤ Real.sqrt n := by
  have h := logScale_cube_isLittleO_sqrt.def (by norm_num : (0 : ℝ) < 1)
  filter_upwards [h] with n hn
  simpa only [Real.norm_of_nonneg (show 0 ≤ (logScale n : ℝ) ^ 3 by positivity),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul] using hn

end Erdos117

-- module ErdosProblems.Erdos117.ErrorEnvelope

namespace Erdos117

open Filter
open scoped Topology

noncomputable def finiteCoverError (n q : ℕ) : ℝ :=
  96 * Real.sqrt n * ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) *
    Real.sqrt ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) +
  (2 * (q : ℝ) + (q : ℝ) * q * Nat.clog 2 ((2 * n) ^ 2)) * Nat.log 2 n +
  (q : ℝ) ^ 2 * Real.log 2 + Real.log (coverExtensionPolynomial n)

noncomputable def errorCoefficient (A : ℕ) : ℝ :=
  96 * ((A : ℝ) + 5) * Real.sqrt ((A : ℝ) + 5) + 2 * A + 5 * (A : ℝ) ^ 2 + 11

theorem errorCoefficient_nonneg (A : ℕ) : 0 ≤ errorCoefficient A := by
  unfold errorCoefficient
  positivity

theorem finiteCoverError_le_envelope {n q A : ℕ} (hn : 1 ≤ n)
    (hq : q ≤ A * logScale n ^ 2) :
    finiteCoverError n q ≤
      96 * ((A : ℝ) + 5) * Real.sqrt ((A : ℝ) + 5) * Real.sqrt n * (logScale n : ℝ) ^ 3 +
      (2 * (A : ℝ) + 5 * (A : ℝ) ^ 2 + 11) * (logScale n : ℝ) ^ 6 := by
  let T : ℝ := logScale n
  have hT : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast (Nat.succ_le_of_lt (logScale_pos n))
  have hT0 : 0 ≤ T := by linarith
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hq' : (q : ℝ) ≤ A * T ^ 2 := by dsimp [T]; exact_mod_cast hq
  have hell : (Nat.clog 2 ((2 * n) ^ 2) : ℝ) ≤ 4 * T := by
    dsimp [T]
    exact_mod_cast conjugacy_clog_le_logScale n
  have hfloor : (Nat.log 2 n : ℝ) ≤ T := by
    dsimp [T]
    exact_mod_cast floor_log_le_logScale n
  have hH : (q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1 ≤ ((A : ℝ) + 5) * T ^ 2 := by
    have hT2 : T ≤ T ^ 2 := by nlinarith only [hT]
    nlinarith only [hq', hell, hT2, hT]
  have hroot : Real.sqrt ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) ≤
      Real.sqrt ((A : ℝ) + 5) * T := by
    calc
      _ ≤ Real.sqrt (((A : ℝ) + 5) * T ^ 2) := Real.sqrt_le_sqrt hH
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hT0]
  have hlarge :
      96 * Real.sqrt n * ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) *
        Real.sqrt ((q : ℝ) + Nat.clog 2 ((2 * n) ^ 2) + 1) ≤
      96 * ((A : ℝ) + 5) * Real.sqrt ((A : ℝ) + 5) * Real.sqrt n * T ^ 3 := by
    calc
      _ ≤ 96 * Real.sqrt n * (((A : ℝ) + 5) * T ^ 2) *
          (Real.sqrt ((A : ℝ) + 5) * T) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hH (by positivity)) hroot
          (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have htail : (2 * (q : ℝ) + (q : ℝ) * q * Nat.clog 2 ((2 * n) ^ 2)) * Nat.log 2 n ≤
      2 * (A : ℝ) * T ^ 3 + 4 * (A : ℝ) ^ 2 * T ^ 6 := by
    calc
      _ ≤ (2 * ((A : ℝ) * T ^ 2) + ((A : ℝ) * T ^ 2) * ((A : ℝ) * T ^ 2) *
          (4 * T)) * T := by gcongr
      _ = _ := by ring
  have hqlog : (q : ℝ) ^ 2 * Real.log 2 ≤ (A : ℝ) ^ 2 * T ^ 4 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc
      _ ≤ ((A : ℝ) * T ^ 2) ^ 2 * 1 := by
        exact mul_le_mul (pow_le_pow_left₀ hq0 hq' 2) hlog2
          (Real.log_natCast_nonneg 2) (by positivity)
      _ = _ := by ring
  have hpow3 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ hT (by decide)
  have hpow4 : T ^ 4 ≤ T ^ 6 := pow_le_pow_right₀ hT (by decide)
  have hpow1 : T ≤ T ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ hT (by decide : 1 ≤ 6)
  have hsmall3 := mul_le_mul_of_nonneg_left hpow3 (show 0 ≤ 2 * (A : ℝ) by positivity)
  have hsmall4 := mul_le_mul_of_nonneg_left hpow4 (show 0 ≤ (A : ℝ) ^ 2 by positivity)
  have hpoly : Real.log (coverExtensionPolynomial n) ≤ 11 * T ^ 6 :=
    (log_coverExtensionPolynomial_le hn).trans (mul_le_mul_of_nonneg_left hpow1 (by norm_num))
  unfold finiteCoverError
  change _ ≤ 96 * ((A : ℝ) + 5) * Real.sqrt ((A : ℝ) + 5) * Real.sqrt n * T ^ 3 +
    (2 * (A : ℝ) + 5 * (A : ℝ) ^ 2 + 11) * T ^ 6
  nlinarith only [hlarge, htail, hqlog, hsmall3, hsmall4, hpoly]

theorem finiteCoverError_le_sqrt_cube {n q A : ℕ} (hn : 1 ≤ n)
    (hq : q ≤ A * logScale n ^ 2) (hgrowth : (logScale n : ℝ) ^ 3 ≤ Real.sqrt n) :
    finiteCoverError n q ≤ errorCoefficient A * Real.sqrt n * (logScale n : ℝ) ^ 3 := by
  have h := finiteCoverError_le_envelope hn hq
  have hnonneg : 0 ≤ 2 * (A : ℝ) + 5 * (A : ℝ) ^ 2 + 11 := by positivity
  have htail := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hgrowth (show 0 ≤ (logScale n : ℝ) ^ 3 by positivity)) hnonneg
  unfold errorCoefficient
  nlinarith only [h, htail]

theorem eventually_finiteCoverError_le (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ A * logScale n ^ 2 →
      finiteCoverError n q ≤ errorCoefficient A * Real.sqrt n * (logScale n : ℝ) ^ 3 := by
  filter_upwards [eventually_ge_atTop 1, eventually_logScale_cube_le_sqrt] with n hn hgrowth
  intro q hq
  exact finiteCoverError_le_sqrt_cube hn hq hgrowth

theorem eventually_finiteCoverError_le_log (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q ≤ A * logScale n ^ 2 →
      finiteCoverError n q ≤
        (errorCoefficient A * (2 / Real.log 2) ^ 3) *
          Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3 := by
  filter_upwards [eventually_finiteCoverError_le A] with n hn
  intro q hq
  calc
    _ ≤ errorCoefficient A * Real.sqrt n * (logScale n : ℝ) ^ 3 := hn q hq
    _ ≤ errorCoefficient A * Real.sqrt n *
        ((2 / Real.log 2) * Real.log ((n : ℝ) + 2)) ^ 3 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (logScale_le_log n) 3)
        (mul_nonneg (errorCoefficient_nonneg A) (Real.sqrt_nonneg _))
    _ = _ := by ring

end Erdos117

-- module ErdosProblems.Erdos117.LogAsymptotics

namespace Erdos117

open Filter Asymptotics
open scoped Topology

theorem sqrt_log_cube_isLittleO_id :
    (fun n : ℕ => Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have h := log_cube_isLittleO_sqrt.mul_isBigO
    (Asymptotics.isBigO_refl (fun n : ℕ => Real.sqrt n) atTop)
  simpa only [mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)] using h

theorem tendsto_sqrt_log_cube_div :
    Tendsto (fun n : ℕ =>
      (Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3) / n) atTop (𝓝 0) :=
  sqrt_log_cube_isLittleO_id.tendsto_div_nhds_zero

theorem eventually_one_le_sqrt_log_cube :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3 := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp hshift
  filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt n := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1'
  exact one_le_mul_of_one_le_of_one_le hsqrt (one_le_pow₀ hn)

theorem tendsto_log_div_of_sandwich {a : ℕ → ℝ} {C : ℝ}
    (hlower : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (Real.log 2 / 2) - Real.log 2 ≤ Real.log (a n))
    (hupper : ∀ᶠ n : ℕ in atTop,
      Real.log (a n) ≤ (n : ℝ) * (Real.log 2 / 2) +
        C * (Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3)) :
    Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 (Real.log 2 / 2)) := by
  have hlowlim : Tendsto (fun n : ℕ => Real.log 2 / 2 - Real.log 2 / n)
      atTop (𝓝 (Real.log 2 / 2)) := by
    have h := (tendsto_const_nhds (x := Real.log 2 / 2)).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (Real.log 2))
    simpa only [sub_zero] using h
  have hupperlim : Tendsto (fun n : ℕ => Real.log 2 / 2 +
      C * ((Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3) / n))
      atTop (𝓝 (Real.log 2 / 2)) := by
    have h := (tendsto_const_nhds (x := Real.log 2 / 2)).add
      (tendsto_sqrt_log_cube_div.const_mul C)
    simpa only [mul_zero, add_zero] using h
  apply hlowlim.squeeze' hupperlim
  · filter_upwards [hlower, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    apply (le_div_iff₀ hn0).mpr
    calc
      _ = (n : ℝ) * (Real.log 2 / 2) - Real.log 2 := by field_simp
      _ ≤ Real.log (a n) := hn
  · filter_upwards [hupper, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    apply (div_le_iff₀ hn0).mpr
    calc
      Real.log (a n) ≤ (n : ℝ) * (Real.log 2 / 2) +
          C * (Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3) := hn
      _ = _ := by field_simp

theorem tendsto_root_of_log_sandwich {a : ℕ → ℝ} {C : ℝ}
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hlower : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (Real.log 2 / 2) - Real.log 2 ≤ Real.log (a n))
    (hupper : ∀ᶠ n : ℕ in atTop,
      Real.log (a n) ≤ (n : ℝ) * (Real.log 2 / 2) +
        C * (Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3)) :
    Tendsto (fun n : ℕ => (a n) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
  have hlog := tendsto_log_div_of_sandwich hlower hupper
  have hroot := (Real.continuous_exp.tendsto (Real.log 2 / 2)).comp hlog
  have heq : Real.exp (Real.log 2 / 2) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [heq] at hroot
  apply hroot.congr'
  filter_upwards [hpos] with n hn
  change Real.exp (Real.log (a n) / n) = (a n) ^ (1 / (n : ℝ))
  rw [Real.rpow_def_of_pos hn]
  congr 1
  ring

end Erdos117

-- module ErdosProblems.Erdos117.ModuleLength

namespace Erdos117

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

noncomputable def moduleLength (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : ℕ :=
  (Module.length R M).toNat

theorem coe_moduleLength [Finite M] :
    (moduleLength R M : ℕ∞) = Module.length R M := by
  have : IsArtinian R M := isArtinian_of_finite
  exact ENat.natCast_toNat Module.length_ne_top

theorem moduleLength_eq_of_equiv (e : M ≃ₗ[R] N) :
    moduleLength R M = moduleLength R N := by
  unfold moduleLength
  rw [e.length_eq]

theorem moduleLength_le_of_injective [Finite M] [Finite N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) :
    moduleLength R M ≤ moduleLength R N := by
  have h := Module.length_le_of_injective f hf
  rw [← coe_moduleLength, ← coe_moduleLength] at h
  exact_mod_cast h

theorem moduleLength_le_of_surjective [Finite M] [Finite N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    moduleLength R N ≤ moduleLength R M := by
  have h := Module.length_le_of_surjective f hf
  rw [← coe_moduleLength, ← coe_moduleLength] at h
  exact_mod_cast h

theorem moduleLength_mono [Finite M] {A B : Submodule R M} (h : A ≤ B) :
    moduleLength R A ≤ moduleLength R B :=
  moduleLength_le_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem moduleLength_strictMono [Finite M] {A B : Submodule R M} (h : A < B) :
    moduleLength R A < moduleLength R B := by
  have : IsArtinian R M := isArtinian_of_finite
  have hlen := Submodule.height_strictMono h
  rw [← Module.length_submodule, ← Module.length_submodule,
    ← coe_moduleLength, ← coe_moduleLength] at hlen
  exact_mod_cast hlen

theorem moduleLength_eq_zero_iff [Finite M] :
    moduleLength R M = 0 ↔ Subsingleton M := by
  have h := Module.length_eq_zero_iff (R := R) (M := M)
  rw [← coe_moduleLength] at h
  exact_mod_cast h

theorem moduleLength_bot : moduleLength R (⊥ : Submodule R M) = 0 := by
  simp [moduleLength]

theorem moduleLength_top : moduleLength R (⊤ : Submodule R M) = moduleLength R M := by
  simp [moduleLength]

theorem moduleLength_eq_add_of_exact {P : Type*} [AddCommGroup P] [Module R P]
    [Finite M] [Finite N] [Finite P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    moduleLength R N = moduleLength R M + moduleLength R P := by
  have h := Module.length_eq_add_of_exact f g hf hg hfg
  rw [← coe_moduleLength, ← coe_moduleLength, ← coe_moduleLength, ← Nat.cast_add] at h
  exact_mod_cast h

theorem moduleLength_prod [Finite M] [Finite N] :
    moduleLength R (M × N) = moduleLength R M + moduleLength R N := by
  have h := Module.length_prod R M N
  rw [← coe_moduleLength, ← coe_moduleLength, ← coe_moduleLength, ← Nat.cast_add] at h
  exact_mod_cast h

theorem moduleLength_map_le [Finite M] [Finite N] (A : Submodule R M) (f : M →ₗ[R] N) :
    moduleLength R (A.map f) ≤ moduleLength R A := by
  let g : A →ₗ[R] A.map f := (f.comp A.subtype).codRestrict (A.map f)
    (fun x => ⟨x, x.property, rfl⟩)
  apply moduleLength_le_of_surjective g
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨⟨x, hx⟩, rfl⟩

theorem moduleLength_sup_add_inf [Finite M] (A B : Submodule R M) :
    moduleLength R ↥(A ⊔ B) + moduleLength R ↥(A ⊓ B) =
      moduleLength R A + moduleLength R B := by
  let f : ↥(A ⊓ B) →ₗ[R] A × B :=
    (Submodule.inclusion (inf_le_left : A ⊓ B ≤ A)).prod
      (-Submodule.inclusion (inf_le_right : A ⊓ B ≤ B))
  let g : A × B →ₗ[R] ↥(A ⊔ B) :=
    (Submodule.inclusion (le_sup_left : A ≤ A ⊔ B)).coprod
      (Submodule.inclusion (le_sup_right : B ≤ A ⊔ B))
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : A × B => (z.1 : M)) h)
  have hg : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have hfg : Function.Exact f g := by
    rintro ⟨x, y⟩
    constructor
    · intro h
      have heq : (x : M) + y = 0 := congrArg Subtype.val h
      have hy : (y : M) = -(x : M) := eq_neg_of_add_eq_zero_right heq
      refine ⟨⟨x, x.property, ?_⟩, ?_⟩
      · change (x : M) ∈ B
        rw [← neg_mem_iff, ← hy]
        exact y.property
      · apply Prod.ext
        · rfl
        · exact Subtype.ext hy.symm
    · rintro ⟨z, hz⟩
      rw [← hz]
      apply Subtype.ext
      exact add_neg_cancel (z : M)
  have h := moduleLength_eq_add_of_exact f g hf hg hfg
  rw [moduleLength_prod] at h
  omega

theorem moduleLength_sup_le [Finite M] (A B : Submodule R M) :
    moduleLength R ↥(A ⊔ B) ≤ moduleLength R A + moduleLength R B := by
  have h := moduleLength_sup_add_inf A B
  omega

theorem moduleLength_finset_sup_le [Finite M] {ι : Type*}
    (s : Finset ι) (A : ι → Submodule R M) :
    moduleLength R ↥(s.sup A) ≤ ∑ i ∈ s, moduleLength R (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, Finset.sum_empty, moduleLength_bot]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (moduleLength_sup_le _ _).trans (Nat.add_le_add_left ih _)

theorem moduleLength_pos_of_ne_bot [Finite M] {A : Submodule R M} (h : A ≠ ⊥) :
    0 < moduleLength R A := by
  have hlen := moduleLength_strictMono (bot_lt_iff_ne_bot.mpr h)
  simpa only [moduleLength_bot] using hlen

theorem moduleLength_submodule_eq_zero_iff [Finite M] (A : Submodule R M) :
    moduleLength R A = 0 ↔ A = ⊥ := by
  constructor
  · intro h
    by_contra hne
    have hpos := moduleLength_pos_of_ne_bot hne
    omega
  · intro h
    rw [h, moduleLength_bot]

theorem moduleLength_map_quotient_add_inf [Finite M] (A B : Submodule R M) :
    moduleLength R (A.map B.mkQ) + moduleLength R ↥(A ⊓ B) = moduleLength R A := by
  have : Finite (M ⧸ B) := Finite.of_surjective B.mkQ B.mkQ_surjective
  let f : ↥(A ⊓ B) →ₗ[R] A := Submodule.inclusion inf_le_left
  let g : A →ₗ[R] A.map B.mkQ := (B.mkQ.comp A.subtype).codRestrict (A.map B.mkQ)
    (fun x => ⟨x, x.property, rfl⟩)
  have hg : Function.Surjective g := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨⟨x, hx⟩, rfl⟩
  have hfg : Function.Exact f g := by
    intro x
    constructor
    · intro h
      have hx : (x : M) ∈ B := by
        have h0 : B.mkQ (x : M) = 0 := congrArg Subtype.val h
        exact B.ker_mkQ ▸ h0
      exact ⟨⟨x, x.property, hx⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      apply Subtype.ext
      have hz : (z : M) ∈ LinearMap.ker B.mkQ := B.ker_mkQ.symm ▸ z.property.2
      exact hz
  have h := moduleLength_eq_add_of_exact f g (Submodule.inclusion_injective _) hg hfg
  omega

theorem moduleLength_map_quotient_add [Finite M] {A B : Submodule R M} (h : B ≤ A) :
    moduleLength R (A.map B.mkQ) + moduleLength R B = moduleLength R A := by
  have heq : A ⊓ B = B := inf_eq_right.mpr h
  have hlen := moduleLength_map_quotient_add_inf A B
  rw [heq] at hlen
  exact hlen

theorem moduleLength_map_quotient_add_right [Finite M] (A B : Submodule R M) :
    moduleLength R (A.map B.mkQ) + moduleLength R B = moduleLength R ↥(A ⊔ B) := by
  have h := moduleLength_map_quotient_add (le_sup_right : B ≤ A ⊔ B)
  have heq : (A ⊔ B).map B.mkQ = A.map B.mkQ := by simp
  rw [heq] at h
  exact h

theorem moduleLength_map_quotient_sup [Finite M] (A B S : Submodule R M) :
    moduleLength R ((A.map S.mkQ).map (B.map S.mkQ).mkQ) =
      moduleLength R (A.map (S ⊔ B).mkQ) := by
  have : Finite (M ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
  have h₁ := moduleLength_map_quotient_add_right (A.map S.mkQ) (B.map S.mkQ)
  have h₂ := moduleLength_map_quotient_add_right (A ⊔ B) S
  have h₃ := moduleLength_map_quotient_add_right B S
  have h₄ := moduleLength_map_quotient_add_right A (S ⊔ B)
  have hmap : (A ⊔ B).map S.mkQ = A.map S.mkQ ⊔ B.map S.mkQ :=
    Submodule.map_sup A B S.mkQ
  have hsup : (A ⊔ B) ⊔ S = A ⊔ (S ⊔ B) := by ac_rfl
  have hcomm : B ⊔ S = S ⊔ B := sup_comm _ _
  rw [hmap, hsup] at h₂
  rw [hcomm] at h₃
  omega

theorem exists_small_spanning_subset [Finite M] (s : Set M) (hs : Submodule.span R s = ⊤) :
    ∃ t : Finset M, (t : Set M) ⊆ s ∧ t.card ≤ moduleLength R M ∧
      Submodule.span R (t : Set M) = ⊤ := by
  classical
  have aux : ∀ k : ℕ, ∀ t : Finset M, (t : Set M) ⊆ s →
      moduleLength R M ≤ moduleLength R (Submodule.span R (t : Set M)) + k →
      ∃ t' : Finset M, (t' : Set M) ⊆ s ∧ t'.card ≤ t.card + k ∧
        Submodule.span R (t' : Set M) = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro t ht hlen
      refine ⟨t, ht, by omega, ?_⟩
      by_contra hne
      have hlt := moduleLength_strictMono (lt_top_iff_ne_top.mpr hne)
      rw [moduleLength_top] at hlt
      omega
    | succ k ih =>
      intro t ht hlen
      by_cases htop : Submodule.span R (t : Set M) = ⊤
      · exact ⟨t, ht, by omega, htop⟩
      have hex : ∃ x ∈ s, x ∉ Submodule.span R (t : Set M) := by
        by_contra! h
        apply htop
        apply top_unique
        rw [← hs]
        exact Submodule.span_le.mpr h
      obtain ⟨x, hx, hxt⟩ := hex
      have hsub : Submodule.span R (t : Set M) <
          Submodule.span R ((insert x t : Finset M) : Set M) := by
        apply lt_of_le_of_ne
        · exact Submodule.span_mono (by simp)
        · intro heq
          apply hxt
          rw [heq]
          exact Submodule.subset_span (by simp)
      have hlt := moduleLength_strictMono hsub
      obtain ⟨t', ht', hcard, hspan⟩ := ih (insert x t) (by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · exact ht hy) (by omega)
      refine ⟨t', ht', ?_, hspan⟩
      have hc := Finset.card_insert_le x t
      omega
  obtain ⟨t, ht, hcard, hspan⟩ := aux (moduleLength R M) ∅ (by simp) (by simp)
  exact ⟨t, ht, by simpa using hcard, hspan⟩

end Erdos117

-- module ErdosProblems.Erdos117.BilinearLength

namespace Erdos117

variable {R U V W W' : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

def bilinearImage (β : U →ₗ[R] V →ₗ[R] W) : Submodule R W :=
  ⨆ u, LinearMap.range (β u)

theorem bilinearImage_le_iff (β : U →ₗ[R] V →ₗ[R] W) (S : Submodule R W) :
    bilinearImage β ≤ S ↔ ∀ u v, β u v ∈ S := by
  constructor
  · intro h u v
    exact h (le_iSup (fun x => LinearMap.range (β x)) u (LinearMap.mem_range_self _ _))
  · intro h
    apply iSup_le
    intro u w hw
    obtain ⟨v, rfl⟩ := hw
    exact h u v

theorem mem_bilinearImage (β : U →ₗ[R] V →ₗ[R] W) (u : U) (v : V) :
    β u v ∈ bilinearImage β :=
  (bilinearImage_le_iff β _).mp le_rfl u v

theorem bilinearImage_compr₂ (β : U →ₗ[R] V →ₗ[R] W) (f : W →ₗ[R] W') :
    bilinearImage (β.compr₂ f) = (bilinearImage β).map f := by
  unfold bilinearImage
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro u
  change LinearMap.range (f.comp (β u)) = _
  exact LinearMap.range_comp _ _

theorem bilinear_row_sup_add (β : U →ₗ[R] V →ₗ[R] W) (u v : U) :
    LinearMap.range (β u) ⊔ LinearMap.range (β (u + v)) =
      LinearMap.range (β u) ⊔ LinearMap.range (β v) := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rintro w ⟨x, rfl⟩
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _
      ((le_sup_left : LinearMap.range (β u) ≤ _) (LinearMap.mem_range_self _ _))
      ((le_sup_right : LinearMap.range (β v) ≤ _) (LinearMap.mem_range_self _ _))
  · apply sup_le le_sup_left
    rintro w ⟨x, rfl⟩
    have heq : β v x = β (u + v) x - β u x := by
      rw [map_add, LinearMap.add_apply]
      abel
    rw [heq]
    exact Submodule.sub_mem _
      ((le_sup_right : LinearMap.range (β (u + v)) ≤ _) (LinearMap.mem_range_self _ _))
      ((le_sup_left : LinearMap.range (β u) ≤ _) (LinearMap.mem_range_self _ _))

theorem bilinear_first_row_drop [Finite W] (β : U →ₗ[R] V →ₗ[R] W) {k : ℕ}
    (hrows : ∀ u, moduleLength R (LinearMap.range (β u)) ≤ k)
    (u₀ : U) (hmax : moduleLength R (LinearMap.range (β u₀)) = k)
    (u : U) (hx : ∃ x, β u₀ x = 0 ∧ β u x ≠ 0) :
    moduleLength R ((LinearMap.range (β u)).map (LinearMap.range (β u₀)).mkQ) + 1 ≤ k := by
  obtain ⟨x, hx₀, hxu⟩ := hx
  have hne : LinearMap.range (β u) ⊓ LinearMap.range (β (u + u₀)) ≠ ⊥ := by
    intro h
    have hmem : β u x ∈ LinearMap.range (β u) ⊓ LinearMap.range (β (u + u₀)) := by
      refine ⟨⟨x, rfl⟩, ⟨x, ?_⟩⟩
      simp only [map_add, LinearMap.add_apply, hx₀, add_zero]
    rw [h] at hmem
    exact hxu hmem
  have hpos := moduleLength_pos_of_ne_bot hne
  have hsum := moduleLength_sup_add_inf (LinearMap.range (β u))
    (LinearMap.range (β (u + u₀)))
  rw [bilinear_row_sup_add] at hsum
  have hquot := moduleLength_map_quotient_add_right (LinearMap.range (β u))
    (LinearMap.range (β u₀))
  have hu := hrows u
  have hu₀ := hrows (u + u₀)
  omega

theorem bilinear_later_row_drop [Finite W] (β : U →ₗ[R] V →ₗ[R] W) (u v : U)
    (h : moduleLength R (LinearMap.range (β (u + v))) <
      moduleLength R (LinearMap.range (β v))) :
    moduleLength R ((LinearMap.range (β u)).map (LinearMap.range (β v)).mkQ) <
      moduleLength R (LinearMap.range (β u)) := by
  have hsup := moduleLength_sup_le (LinearMap.range (β u))
    (LinearMap.range (β (u + v)))
  rw [bilinear_row_sup_add] at hsup
  have hquot := moduleLength_map_quotient_add_right (LinearMap.range (β u))
    (LinearMap.range (β v))
  omega

theorem bilinearImage_length_le_domain [Finite V] [Finite W]
    (β : U →ₗ[R] V →ₗ[R] W) (s : Set V) (hs : Submodule.span R s = ⊤)
    {l : ℕ} (hcol : ∀ v ∈ s, moduleLength R (LinearMap.range (β.flip v)) ≤ l) :
    moduleLength R (bilinearImage β) ≤ moduleLength R V * l := by
  classical
  obtain ⟨t, ht, hcard, hspan⟩ := exists_small_spanning_subset s hs
  let C := t.sup (fun v => LinearMap.range (β.flip v))
  have hle : bilinearImage β ≤ C := by
    apply (bilinearImage_le_iff β C).mpr
    intro u v
    have hsub : Submodule.span R (t : Set V) ≤ C.comap (β u) := by
      apply Submodule.span_le.mpr
      intro x hx
      exact (Finset.le_sup (f := fun v => LinearMap.range (β.flip v)) hx)
        (LinearMap.mem_range_self _ u)
    rw [hspan] at hsub
    exact hsub (Submodule.mem_top : v ∈ (⊤ : Submodule R V))
  calc
    moduleLength R (bilinearImage β) ≤ moduleLength R C := moduleLength_mono hle
    _ ≤ ∑ v ∈ t, moduleLength R (LinearMap.range (β.flip v)) :=
      moduleLength_finset_sup_le _ _
    _ ≤ ∑ _v ∈ t, l := Finset.sum_le_sum (fun v hv => hcol v (ht hv))
    _ = t.card * l := by simp
    _ ≤ moduleLength R V * l := Nat.mul_le_mul_right _ hcard

theorem bilinearImage_length_le_quotient [Finite V] [Finite W]
    (β : U →ₗ[R] V →ₗ[R] W) (X : Submodule R V)
    (hX : ∀ u x, x ∈ X → β u x = 0)
    (s : Set V) (hs : Submodule.span R s = ⊤)
    {l : ℕ} (hcol : ∀ v ∈ s, moduleLength R (LinearMap.range (β.flip v)) ≤ l) :
    moduleLength R (bilinearImage β) ≤ moduleLength R (V ⧸ X) * l := by
  have : Finite (V ⧸ X) := Finite.of_surjective X.mkQ X.mkQ_surjective
  have hker : X ≤ LinearMap.ker β.flip := by
    intro x hx
    ext u
    exact hX u x hx
  let γ : U →ₗ[R] (V ⧸ X) →ₗ[R] W := (X.liftQ β.flip hker).flip
  have hγ : ∀ u v, γ u (X.mkQ v) = β u v := by intros; rfl
  have hspan : Submodule.span R (X.mkQ '' s) = ⊤ := by
    rw [← Submodule.map_span, hs, Submodule.map_top, X.range_mkQ]
  have hcols : ∀ v ∈ X.mkQ '' s, moduleLength R (LinearMap.range (γ.flip v)) ≤ l := by
    rintro _ ⟨v, hv, rfl⟩
    exact hcol v hv
  have himg : bilinearImage γ = bilinearImage β := by
    apply le_antisymm
    · apply (bilinearImage_le_iff γ _).mpr
      intro u q
      obtain ⟨v, rfl⟩ := X.mkQ_surjective q
      rw [hγ]
      exact mem_bilinearImage β u v
    · apply (bilinearImage_le_iff β _).mpr
      intro u v
      rw [← hγ]
      exact mem_bilinearImage γ u (X.mkQ v)
  rw [← himg]
  exact bilinearImage_length_le_domain γ _ hspan hcols

theorem bilinear_stopping_submodule [Finite W]
    (β : U →ₗ[R] V →ₗ[R] W) (Y : Submodule R U) {k i : ℕ}
    (hrows : ∀ u, moduleLength R (LinearMap.range (β u)) ≤ k)
    (hi : i ≤ k) (S : Submodule R W)
    (hS : S ≤ bilinearImage (β.comp Y.subtype))
    (hlen : moduleLength R S ≤ i * k)
    (hout : ∀ u ∉ Y, moduleLength R ((LinearMap.range (β u)).map S.mkQ) ≤ k - i) :
    ∃ r : ℕ, i ≤ r ∧ r ≤ k ∧ ∃ T : Submodule R W,
      T ≤ bilinearImage (β.comp Y.subtype) ∧ moduleLength R T ≤ r * k ∧
      (∀ u ∉ Y, moduleLength R ((LinearMap.range (β u)).map T.mkQ) ≤ k - r) ∧
      (r = k ∨ ∀ u, moduleLength R ((LinearMap.range (β u)).map T.mkQ) ≤ k - r) := by
  classical
  have aux : ∀ j i : ℕ, i + j = k → ∀ S : Submodule R W,
      S ≤ bilinearImage (β.comp Y.subtype) → moduleLength R S ≤ i * k →
      (∀ u ∉ Y, moduleLength R ((LinearMap.range (β u)).map S.mkQ) ≤ k - i) →
      ∃ r : ℕ, i ≤ r ∧ r ≤ k ∧ ∃ T : Submodule R W,
        T ≤ bilinearImage (β.comp Y.subtype) ∧ moduleLength R T ≤ r * k ∧
        (∀ u ∉ Y, moduleLength R ((LinearMap.range (β u)).map T.mkQ) ≤ k - r) ∧
        (r = k ∨ ∀ u, moduleLength R ((LinearMap.range (β u)).map T.mkQ) ≤ k - r) := by
    intro j
    induction j with
    | zero =>
      intro i hik S hS hlen hout
      exact ⟨i, le_rfl, by omega, S, hS, hlen, hout, Or.inl (by omega)⟩
    | succ j ih =>
      intro i hik S hS hlen hout
      by_cases hall : ∀ u, moduleLength R ((LinearMap.range (β u)).map S.mkQ) ≤ k - i
      · exact ⟨i, le_rfl, by omega, S, hS, hlen, hout, Or.inr hall⟩
      push Not at hall
      obtain ⟨v, hvlen⟩ := hall
      have hv : v ∈ Y := by
        by_contra hv
        have h := hout v hv
        omega
      let T := S ⊔ LinearMap.range (β v)
      have hT : T ≤ bilinearImage (β.comp Y.subtype) := by
        apply sup_le hS
        rintro w ⟨x, rfl⟩
        exact mem_bilinearImage (β.comp Y.subtype) ⟨v, hv⟩ x
      have hTlen : moduleLength R T ≤ (i + 1) * k := by
        have hsum := moduleLength_sup_le S (LinearMap.range (β v))
        have hvr := hrows v
        dsimp [T]
        nlinarith
      have hTout : ∀ u ∉ Y,
          moduleLength R ((LinearMap.range (β u)).map T.mkQ) ≤ k - (i + 1) := by
        intro u hu
        have huv : u + v ∉ Y := by
          intro h
          apply hu
          simpa only [add_sub_cancel_right] using Y.sub_mem h hv
        have : Finite (W ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
        let γ := β.compr₂ S.mkQ
        have hγ : ∀ x, LinearMap.range (γ x) = (LinearMap.range (β x)).map S.mkQ := by
          intro x
          exact LinearMap.range_comp _ _
        have hsmall := hout (u + v) huv
        have hdrop := bilinear_later_row_drop γ u v (by rw [hγ, hγ]; omega)
        rw [hγ u, hγ v] at hdrop
        rw [moduleLength_map_quotient_sup] at hdrop
        have hu' := hout u hu
        dsimp [T]
        omega
      obtain ⟨r, hir, hrk, T', hT', hlen', hout', hstop⟩ :=
        ih (i + 1) (by omega) T hT hTlen hTout
      exact ⟨r, by omega, hrk, T', hT', hlen', hout', hstop⟩
  exact aux (k - i) i (by omega) S hS hlen hout

theorem bilinearImage_length_le [Finite V] [Finite W]
    (β : U →ₗ[R] V →ₗ[R] W) {k l : ℕ} (hkl : k ≤ l)
    (hrows : ∀ u, moduleLength R (LinearMap.range (β u)) ≤ k)
    (s : Set V) (hs : Submodule.span R s = ⊤)
    (hcols : ∀ v ∈ s, moduleLength R (LinearMap.range (β.flip v)) ≤ l) :
    moduleLength R (bilinearImage β) ≤ k * l := by
  classical
  induction k using Nat.strong_induction_on generalizing W with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have himg : bilinearImage β = ⊥ := by
        apply le_antisymm ((bilinearImage_le_iff β _).mpr ?_) bot_le
        intro u v
        have hrow : LinearMap.range (β u) = ⊥ :=
          (moduleLength_submodule_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero (hrows u))
        have hv := LinearMap.mem_range_self (β u) v
        rw [hrow] at hv
        exact hv
      rw [himg, moduleLength_bot]
      omega
    by_cases hex : ∃ u₀, moduleLength R (LinearMap.range (β u₀)) = k
    · obtain ⟨u₀, hmax⟩ := hex
      let X := LinearMap.ker (β u₀)
      let Y : Submodule R U :=
        { carrier := {u | ∀ x ∈ X, β u x = 0}
          zero_mem' := by simp
          add_mem' := by
            intro u v hu hv x hx
            simp only [map_add, LinearMap.add_apply, hu x hx, hv x hx, add_zero]
          smul_mem' := by
            intro a u hu x hx
            simp only [map_smul, LinearMap.smul_apply, hu x hx, smul_zero] }
      have hu₀ : u₀ ∈ Y := by
        intro x hx
        exact hx
      have hS : LinearMap.range (β u₀) ≤ bilinearImage (β.comp Y.subtype) := by
        rintro w ⟨x, rfl⟩
        exact mem_bilinearImage (β.comp Y.subtype) ⟨u₀, hu₀⟩ x
      have hout : ∀ u ∉ Y,
          moduleLength R ((LinearMap.range (β u)).map (LinearMap.range (β u₀)).mkQ) ≤ k - 1 := by
        intro u hu
        have hx : ∃ x, β u₀ x = 0 ∧ β u x ≠ 0 := by
          by_contra! h
          apply hu
          intro x hx
          exact h x hx
        have hdrop := bilinear_first_row_drop β hrows u₀ hmax u hx
        omega
      obtain ⟨r, hrpos, hrk, S, hS', hlen, hout', hstop⟩ :=
        bilinear_stopping_submodule β Y hrows (show 1 ≤ k by omega)
          (LinearMap.range (β u₀)) hS (by omega) hout
      have himgY : bilinearImage (β.comp Y.subtype) ≤ bilinearImage β := by
        apply (bilinearImage_le_iff _ _).mpr
        intro u v
        exact mem_bilinearImage β u v
      have : Finite (W ⧸ S) := Finite.of_surjective S.mkQ S.mkQ_surjective
      rcases hstop with hr | hsmall
      · have hle : bilinearImage β ≤ bilinearImage (β.comp Y.subtype) := by
          apply (bilinearImage_le_iff β _).mpr
          intro u v
          by_cases hu : u ∈ Y
          · exact mem_bilinearImage (β.comp Y.subtype) ⟨u, hu⟩ v
          · have hzero : (LinearMap.range (β u)).map S.mkQ = ⊥ := by
              apply (moduleLength_submodule_eq_zero_iff _).mp
              have h := hout' u hu
              omega
            have hv : S.mkQ (β u v) ∈ (LinearMap.range (β u)).map S.mkQ :=
              ⟨β u v, LinearMap.mem_range_self _ _, rfl⟩
            rw [hzero] at hv
            have hmem : β u v ∈ S := S.ker_mkQ ▸ hv
            exact hS' hmem
        have hX : ∀ (u : Y) x, x ∈ X → (β.comp Y.subtype) u x = 0 := by
          intro u x hx
          exact u.property x hx
        have hcolsY : ∀ v ∈ s,
            moduleLength R (LinearMap.range ((β.comp Y.subtype).flip v)) ≤ l := by
          intro v hv
          have hsub : LinearMap.range ((β.comp Y.subtype).flip v) ≤
              LinearMap.range (β.flip v) := by
            rintro w ⟨u, rfl⟩
            exact ⟨(u : U), rfl⟩
          exact (moduleLength_mono hsub).trans (hcols v hv)
        have hbound := bilinearImage_length_le_quotient (β.comp Y.subtype) X hX s hs hcolsY
        have hXlen : moduleLength R (V ⧸ X) = k :=
          (moduleLength_eq_of_equiv (β u₀).quotKerEquivRange).trans hmax
        rw [hXlen] at hbound
        exact (moduleLength_mono hle).trans hbound
      · let γ := β.compr₂ S.mkQ
        have hγ : ∀ u, LinearMap.range (γ u) = (LinearMap.range (β u)).map S.mkQ := by
          intro u
          exact LinearMap.range_comp _ _
        have hγrows : ∀ u, moduleLength R (LinearMap.range (γ u)) ≤ k - r := by
          intro u
          rw [hγ]
          exact hsmall u
        have hγcols : ∀ v ∈ s, moduleLength R (LinearMap.range (γ.flip v)) ≤ l := by
          intro v hv
          have heq : LinearMap.range (γ.flip v) = (LinearMap.range (β.flip v)).map S.mkQ :=
            LinearMap.range_comp (β.flip v) S.mkQ
          rw [heq]
          exact (moduleLength_map_le _ _).trans (hcols v hv)
        have hrec := ih (k - r) (by omega) γ (by omega) hγrows hγcols
        have htotal := moduleLength_map_quotient_add (hS'.trans himgY)
        rw [← bilinearImage_compr₂] at htotal
        have hkr : (k - r) + r = k := by omega
        have hmul : r * k ≤ r * l := Nat.mul_le_mul_left r hkl
        dsimp [γ] at hrec
        nlinarith
    · have hsmall : ∀ u, moduleLength R (LinearMap.range (β u)) ≤ k - 1 := by
        intro u
        have hu := hrows u
        have hne : moduleLength R (LinearMap.range (β u)) ≠ k := by
          intro h
          exact hex ⟨u, h⟩
        omega
      have hrec := ih (k - 1) (by omega) β (by omega) hsmall hcols
      exact hrec.trans (Nat.mul_le_mul_right l (Nat.sub_le _ _))

end Erdos117

-- module ErdosProblems.Erdos117.PGroupLength

namespace Erdos117

theorem moduleLength_int_zmod (p : ℕ) [Fact p.Prime] :
    moduleLength ℤ (ZMod p) = 1 := by
  have h : Module.length ℤ (ZMod p) = Module.length (ZMod p) (ZMod p) :=
    Module.length_eq_of_surjective (by exact ZMod.intCast_surjective)
  unfold moduleLength
  rw [h, Module.length_eq_one]
  rfl

theorem card_eq_pow_moduleLength {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommGroup A] [Finite A] (hA : IsPGroup p A) :
    Nat.card A = p ^ moduleLength ℤ (Additive A) := by
  classical
  generalize hcard : Nat.card A = d
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    rcases subsingleton_or_nontrivial A with htriv | hnontriv
    · have : Subsingleton A := htriv
      have : Subsingleton (Additive A) := inferInstance
      have hlen : moduleLength ℤ (Additive A) = 0 :=
        moduleLength_eq_zero_iff.mpr inferInstance
      rw [hlen, pow_zero, ← hcard]
      exact Nat.card_eq_one_iff_unique.mpr ⟨htriv, ⟨1⟩⟩
    · have : Nontrivial A := hnontriv
      obtain ⟨χ, hχ, _, hmul⟩ := exists_prime_character hA
      let K := χ.ker
      have hKlt : Nat.card K < d := by
        have hpos : 0 < Nat.card K := Nat.card_pos
        have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
        dsimp [K] at hpos ⊢
        nlinarith
      have hKcard := ih (Nat.card K) hKlt
        (hA.of_injective K.subtype K.subtype_injective) rfl
      let f : Additive K →ₗ[ℤ] Additive A := K.subtype.toAdditive.toIntLinearMap
      let g : Additive A →ₗ[ℤ] ZMod p := χ.toAdditiveLeft.toIntLinearMap
      have hf : Function.Injective f := K.subtype_injective
      have hg : Function.Surjective g := hχ
      have hfg : Function.Exact f g := by
        intro x
        constructor
        · intro hx
          exact ⟨Additive.ofMul ⟨x.toMul, hx⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact x.toMul.property
      have hlen := moduleLength_eq_add_of_exact f g hf hg hfg
      rw [moduleLength_int_zmod] at hlen
      rw [hlen, pow_succ, ← hKcard, ← hcard]
      exact hmul.symm

theorem moduleLength_int_le_of_card_le {p b : ℕ} [Fact p.Prime]
    {A : Type*} [AddCommGroup A] [Finite A]
    (hA : IsPGroup p (Multiplicative A)) (hcard : Nat.card A ≤ p ^ b) :
    moduleLength ℤ A ≤ b := by
  have h := card_eq_pow_moduleLength hA
  change Nat.card A = p ^ moduleLength ℤ A at h
  rw [h] at hcard
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard

end Erdos117

-- module ErdosProblems.Erdos117.CommutatorBilinear

namespace Erdos117

open scoped commutatorElement

variable {G A : Type*} [Group G] [CommGroup A]

def bihomBilinear (η : G →* (G →* A)) :
    Additive (Abelianization G) →ₗ[ℤ] Additive (Abelianization G) →ₗ[ℤ] Additive A :=
  ({ toFun := fun u =>
       (Abelianization.lift (Abelianization.lift η u.toMul)).toAdditive.toIntLinearMap
     map_zero' := by
       ext q
       induction q using QuotientGroup.induction_on with
       | H g =>
         change Additive.ofMul ((Abelianization.lift η) 1 g) = 0
         rw [map_one]
         rfl
     map_add' := by
       intro u v
       ext q
       induction q using QuotientGroup.induction_on with
       | H g =>
         change Additive.ofMul ((Abelianization.lift η) (u.toMul * v.toMul) g) =
           Additive.ofMul ((Abelianization.lift η) u.toMul g) +
             Additive.ofMul ((Abelianization.lift η) v.toMul g)
         rw [map_mul]
         rfl } : Additive (Abelianization G) →+
          (Additive (Abelianization G) →ₗ[ℤ] Additive A)).toIntLinearMap

def classTwoCommutatorHom (hG : commutator G ≤ Subgroup.center G)
    (ρ : commutator G →* A) : G →* (G →* A) where
  toFun x :=
    { toFun := fun y => ρ (centralCommutator (commutator G) le_rfl x y)
      map_one' := by
        have h : centralCommutator (commutator G) le_rfl x 1 = 1 :=
          Subtype.ext (commutatorElement_one_right x)
        rw [h, map_one]
      map_mul' y z := by
        rw [centralCommutator_mul_right _ _ hG, map_mul] }
  map_one' := by
    ext y
    have h : centralCommutator (commutator G) le_rfl 1 y = 1 :=
      Subtype.ext (commutatorElement_one_left y)
    change ρ (centralCommutator (commutator G) le_rfl 1 y) = 1
    rw [h, map_one]
  map_mul' x y := by
    ext z
    change ρ (centralCommutator (commutator G) le_rfl (x * y) z) =
      ρ (centralCommutator (commutator G) le_rfl x z) *
        ρ (centralCommutator (commutator G) le_rfl y z)
    rw [centralCommutator_mul_left _ _ hG, map_mul]

theorem class_two_derived_card_le {p b : ℕ} [Fact p.Prime] [Finite G]
    (hP : IsPGroup p G) (hG : commutator G ≤ Subgroup.center G)
    (hb : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).index ≤ p ^ b) :
    Nat.card (commutator G) ≤ p ^ (b * b) := by
  classical
  let D := commutator G
  let : CommGroup D := { (inferInstance : Group D) with
    mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hG y.property) x) }
  let q : G →* Abelianization G := Abelianization.of
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective (commutator G)
  have : Finite (Abelianization G) := Finite.of_surjective q hq
  let η := classTwoCommutatorHom hG (MonoidHom.id D)
  let β := bihomBilinear η
  have hβ (x y : G) : β (Additive.ofMul (q x)) (Additive.ofMul (q y)) =
      Additive.ofMul (centralCommutator D le_rfl x y) := rfl
  have hrows : ∀ u, moduleLength ℤ (LinearMap.range (β u)) ≤ b := by
    intro u
    obtain ⟨x, hx⟩ := hq u.toMul
    have hu : u = Additive.ofMul (q x) := congrArg Additive.ofMul hx.symm
    subst u
    have hsub : ∀ z ∈ LinearMap.range (β (Additive.ofMul (q x))), z.toMul ∈ (η x).range := by
      rintro z ⟨v, rfl⟩
      obtain ⟨y, hy⟩ := hq v.toMul
      have hv : v = Additive.ofMul (q y) := congrArg Additive.ofMul hy.symm
      subst v
      exact ⟨y, rfl⟩
    let f : LinearMap.range (β (Additive.ofMul (q x))) → (η x).range :=
      fun z => ⟨z.val.toMul, hsub z z.property⟩
    have hf : Function.Injective f := by
      intro z w h
      apply Subtype.ext
      have heq : z.val.toMul = w.val.toMul :=
        congrArg (fun t : (η x).range => (t : D)) h
      exact congrArg Additive.ofMul heq
    have hker : (η x).ker = Subgroup.centralizer ({x} : Set G) := by
      ext y
      change centralCommutator D le_rfl x y = 1 ↔ _
      rw [Subtype.ext_iff, Subgroup.mem_centralizer_singleton_iff]
      change ⁅x, y⁆ = 1 ↔ y * x = x * y
      rw [commutatorElement_eq_one_iff_mul_comm, eq_comm]
    have hcard : Nat.card (LinearMap.range (β (Additive.ofMul (q x)))) ≤ p ^ b := by
      calc
        _ ≤ Nat.card (η x).range := Nat.card_le_card_of_injective f hf
        _ = (η x).ker.index := (Subgroup.index_ker (η x)).symm
        _ ≤ p ^ b := by rw [hker]; exact hb x
    let ι : Multiplicative (LinearMap.range (β (Additive.ofMul (q x)))) →* G :=
      { toFun := fun z => z.toAdd.val.toMul.val
        map_one' := rfl
        map_mul' _ _ := rfl }
    have hι : Function.Injective ι := by
      intro z w h
      change z.toAdd = w.toAdd
      apply Subtype.ext
      change z.toAdd.val.toMul = w.toAdd.val.toMul
      exact Subtype.ext h
    exact moduleLength_int_le_of_card_le (hP.of_injective ι hι) hcard
  have hskew : ∀ u v, β u v = -(β v u) := by
    intro u v
    obtain ⟨x, hx⟩ := hq u.toMul
    obtain ⟨y, hy⟩ := hq v.toMul
    have hu : u = Additive.ofMul (q x) := congrArg Additive.ofMul hx.symm
    have hv : v = Additive.ofMul (q y) := congrArg Additive.ofMul hy.symm
    subst u v
    rw [hβ, hβ]
    change centralCommutator D le_rfl x y = (centralCommutator D le_rfl y x)⁻¹
    apply Subtype.ext
    exact (commutatorElement_inv y x).symm
  have hcols : ∀ v ∈ (Set.univ : Set (Additive (Abelianization G))),
      moduleLength ℤ (LinearMap.range (β.flip v)) ≤ b := by
    intro v _
    have heq : β.flip v = -(β v) := by
      apply LinearMap.ext
      intro u
      exact hskew u v
    rw [heq, LinearMap.range_neg]
    exact hrows v
  let I := bilinearImage β
  have hD : D ≤ I.toAddSubgroup.toSubgroup'.map D.subtype := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    refine ⟨centralCommutator D le_rfl x y, ?_, rfl⟩
    exact mem_bilinearImage β (Additive.ofMul (q x)) (Additive.ofMul (q y))
  have hI : I = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨w, hw, heq⟩ := hD z.toMul.property
    have hwz : w = z.toMul := Subtype.ext heq
    subst w
    exact hw
  have hlen := bilinearImage_length_le β le_rfl hrows Set.univ (by simp) hcols
  change moduleLength ℤ I ≤ b * b at hlen
  rw [hI, moduleLength_top] at hlen
  have hDP : IsPGroup p D := hP.of_injective D.subtype D.subtype_injective
  rw [card_eq_pow_moduleLength hDP]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hlen

theorem class_two_prime_derived_card_le_two_pow {p r : ℕ} [Fact p.Prime] [Finite G]
    (hP : IsPGroup p G) (hG : commutator G ≤ Subgroup.center G) (hr : 1 ≤ r)
    (hb : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).index ≤ r) :
    Nat.card (commutator G) ≤ 2 ^ ((Nat.clog 2 r) ^ 2) := by
  let b := Nat.log p r
  let ell := Nat.clog 2 r
  have hp : p.Prime := Fact.out
  have hpow : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).index ≤ p ^ b := by
    intro x
    obtain ⟨j, hj⟩ := hP.index (Subgroup.centralizer ({x} : Set G))
    rw [hj]
    apply Nat.pow_le_pow_right hp.pos
    apply Nat.le_log_of_pow_le hp.one_lt
    rw [← hj]
    exact hb x
  have hcard := class_two_derived_card_le hP hG hpow
  have hpb : p ^ b ≤ 2 ^ ell :=
    (Nat.pow_log_le_self p (by omega : r ≠ 0)).trans (Nat.le_pow_clog (by decide) r)
  have hbell : b ≤ ell :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le b).trans hpb)
  calc
    Nat.card (commutator G) ≤ p ^ (b * b) := hcard
    _ = (p ^ b) ^ b := by rw [pow_mul]
    _ ≤ (2 ^ ell) ^ b := Nat.pow_le_pow_left hpb b
    _ ≤ (2 ^ ell) ^ ell := Nat.pow_le_pow_right (by positivity) hbell
    _ = 2 ^ (ell ^ 2) := by rw [pow_two, pow_mul]

theorem class_two_prime_derived_card_le_clique {p n : ℕ} [Fact p.Prime] [Finite G]
    (hP : IsPGroup p G) (hG : commutator G ≤ Subgroup.center G)
    (hn : NoncommutingBound G n) :
    Nat.card (commutator G) ≤ 2 ^ ((Nat.clog 2 ((2 * n) ^ 2)) ^ 2) := by
  have hn1 := one_le_of_noncommutingBound hn
  apply class_two_prime_derived_card_le_two_pow hP hG (by nlinarith)
  exact fun x => centralizerIndex_le hn x

end Erdos117

-- module ErdosProblems.Erdos117.ClassTwoSharp

namespace Erdos117

open Filter

theorem exists_class_two_cover_clique_bound {G : Type*} [Group G] [Finite G]
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n) :
    let ell := Nat.clog 2 ((2 * n) ^ 2)
    let q := ell ^ 2
    ∃ k : ℕ, HasAbelianCover G k ∧
      Real.log k ≤ Real.log 2 / 2 * n +
        96 * Real.sqrt n * ((q : ℝ) + ell + 1) * Real.sqrt ((q : ℝ) + ell + 1) +
        (2 * (q : ℝ) + (q : ℝ) * q * ell) * Nat.log 2 n := by
  classical
  apply exists_class_two_cover_bound_of_sylow_card_le hG hn
  intro p
  have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact class_two_prime_derived_card_le_clique (default : Sylow p.val G).isPGroup'
    (class_two_subgroup hG (default : Sylow p.val G))
    (hn.subgroup ((default : Sylow p.val G) : Subgroup G))

theorem exists_class_two_cover_logScale {G : Type*} [Group G] [Finite G]
    (hG : commutator G ≤ Subgroup.center G) {n : ℕ} (hn : NoncommutingBound G n) :
    let ell := Nat.clog 2 ((2 * n) ^ 2)
    let q : ℕ := 16 * logScale n ^ 2
    ∃ k : ℕ, HasAbelianCover G k ∧
      Real.log k ≤ Real.log 2 / 2 * n +
        96 * Real.sqrt n * ((q : ℝ) + ell + 1) * Real.sqrt ((q : ℝ) + ell + 1) +
        (2 * (q : ℝ) + (q : ℝ) * q * ell) * Nat.log 2 n := by
  obtain ⟨k, hk, hlog⟩ := exists_class_two_cover_clique_bound hG hn
  have hq : (Nat.clog 2 ((2 * n) ^ 2)) ^ 2 ≤ 16 * logScale n ^ 2 := by
    have h := Nat.pow_le_pow_left (conjugacy_clog_le_logScale n) 2
    nlinarith
  have hq' : (((Nat.clog 2 ((2 * n) ^ 2)) ^ 2 : ℕ) : ℝ) ≤
      (16 * logScale n ^ 2 : ℕ) := by exact_mod_cast hq
  refine ⟨k, hk, hlog.trans ?_⟩
  gcongr

end Erdos117

-- module ErdosProblems.Erdos117.ClassTwoReduction

namespace Erdos117

open scoped commutatorElement

variable {G : Type*} [Group G]

theorem not_commute_mul_of_noncentral_commutator (K : Subgroup G) (a b z : K)
    (hz : ¬Commute (⁅(a : G), (b : G)⁆) (z : G))
    (u v : Subgroup.centralizer (K : Set G)) :
    ¬Commute ((a : G) * u) ((b : G) * v) := by
  let C := Subgroup.centralizer (K : Set G)
  let m : K × C →* G := K.subtype.noncommCoprod C.subtype (fun x y =>
    Subgroup.mem_centralizer_iff.mp y.property x x.property)
  intro hc
  have hprod : (⁅a, b⁆ : K).val * (⁅u, v⁆ : C).val = 1 := by
    change m ⁅(a, u), (b, v)⁆ = 1
    rw [map_commutatorElement]
    exact hc.commutator_eq
  have heq : (⁅a, b⁆ : K).val = (⁅u, v⁆ : C).val⁻¹ :=
    mul_eq_one_iff_eq_inv.mp hprod
  have hmem : ⁅(a : G), (b : G)⁆ ∈ C := by
    change (⁅a, b⁆ : K).val ∈ C
    rw [heq]
    exact C.inv_mem (⁅u, v⁆ : C).property
  exact hz (Subgroup.mem_centralizer_iff.mp hmem z z.property).symm

theorem commute_same_left_centralizer_iff (K : Subgroup G) (a : K)
    (u v : Subgroup.centralizer (K : Set G)) :
    Commute ((a : G) * u) ((a : G) * v) ↔ Commute u v := by
  let C := Subgroup.centralizer (K : Set G)
  let m : K × C →* G := K.subtype.noncommCoprod C.subtype (fun x y =>
    Subgroup.mem_centralizer_iff.mp y.property x x.property)
  have heq : ⁅(a : G) * u, (a : G) * v⁆ = (⁅u, v⁆ : C).val := by
    change ⁅m (a, u), m (a, v)⁆ = _
    rw [← map_commutatorElement]
    change (⁅a, a⁆ : K).val * (⁅u, v⁆ : C).val = _
    rw [commutatorElement_self]
    exact one_mul _
  rw [← commutatorElement_eq_one_iff_commute, heq,
    ← commutatorElement_eq_one_iff_commute]
  constructor
  · exact fun h => Subtype.ext h
  · exact fun h => congrArg (fun x : C => (x : G)) h

theorem noncommutingBound_centralizer_half {n : ℕ} (hn : NoncommutingBound G n)
    (K : Subgroup G) (a b z : K)
    (hz : ¬Commute (⁅(a : G), (b : G)⁆) (z : G)) :
    NoncommutingBound (Subgroup.centralizer (K : Set G)) (n / 2) := by
  classical
  let C := Subgroup.centralizer (K : Set G)
  intro s hs
  let f : Bool × s → G := fun t => (if t.1 then (a : G) else (b : G)) * t.2.val
  have hsame (c : K) (u v : s) (huv : (false, u) ≠ (false, v)) :
      ¬Commute ((c : G) * u.val) ((c : G) * v.val) := by
    intro h
    have h' := (commute_same_left_centralizer_iff K c u.val v.val).mp h
    apply hs u.property v.property ?_ h'
    intro heq
    exact huv (congrArg (fun w : s => (false, w)) (Subtype.ext heq))
  have hf : ∀ i j, i ≠ j → ¬Commute (f i) (f j) := by
    rintro ⟨i, u⟩ ⟨j, v⟩ hij
    cases i <;> cases j
    · exact hsame b u v hij
    · intro h
      exact not_commute_mul_of_noncentral_commutator K a b z hz v.val u.val h.symm
    · exact not_commute_mul_of_noncentral_commutator K a b z hz u.val v.val
    · apply hsame a u v
      intro heq
      apply hij
      exact congrArg (fun w : s => (true, w)) (Prod.mk.inj heq).2
  have hcard := hn.card_le hf
  have hdouble : 2 * s.card ≤ n := by simpa only [Fintype.card_prod,
    Fintype.card_bool, Fintype.card_coe] using hcard
  omega

theorem class_two_of_mulEquiv {H : Type*} [Group H] (e : G ≃* H)
    (hG : commutator G ≤ Subgroup.center G) :
    commutator H ≤ Subgroup.center H := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  apply Subgroup.mem_center_iff.mpr
  intro z
  have hc : Commute (e.symm z) ⁅e.symm x, e.symm y⁆ :=
    Subgroup.mem_center_iff.mp
      (hG (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))) _
  have h := hc.map e
  simpa only [map_commutatorElement, e.apply_symm_apply] using h.eq

theorem centralizer_triple_index_le [Finite G] (a b z : G) {B : ℕ}
    (hB : ∀ x : G, centralizerIndex x ≤ B) :
    (Subgroup.centralizer (Subgroup.closure ({a, b, z} : Set G) : Set G)).index ≤ B ^ 3 := by
  have heq : Subgroup.centralizer (Subgroup.closure ({a, b, z} : Set G) : Set G) =
      Subgroup.centralizer ({a} : Set G) ⊓
        (Subgroup.centralizer ({b} : Set G) ⊓ Subgroup.centralizer ({z} : Set G)) := by
    rw [Subgroup.centralizer_closure]
    ext x
    simp only [Subgroup.mem_centralizer_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, Subgroup.mem_inf]
  rw [heq]
  calc
    _ ≤ (Subgroup.centralizer ({a} : Set G)).index *
        (Subgroup.centralizer ({b} : Set G) ⊓ Subgroup.centralizer ({z} : Set G)).index :=
      Subgroup.index_inf_le
    _ ≤ B * (B * B) := Nat.mul_le_mul (hB a)
      (Subgroup.index_inf_le.trans (Nat.mul_le_mul (hB b) (hB z)))
    _ = B ^ 3 := by ring

theorem exists_class_two_subgroup_small_index [Finite G] {n B : ℕ}
    (hn : NoncommutingBound G n) (hB : ∀ x : G, centralizerIndex x ≤ B) :
    ∃ (d : ℕ) (F : Subgroup G), 2 ^ d ≤ n ∧
      commutator F ≤ Subgroup.center F ∧ F.index ≤ B ^ (3 * d) := by
  classical
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    have hn1 := one_le_of_noncommutingBound hn
    by_cases hG : commutator G ≤ Subgroup.center G
    · refine ⟨0, ⊤, by simpa using hn1, class_two_subgroup hG ⊤, ?_⟩
      simp
    have hex : ∃ a b z : G, ¬Commute ⁅a, b⁆ z := by
      by_contra! h
      apply hG
      apply Subgroup.commutator_le.mpr
      intro a _ b _
      apply Subgroup.mem_center_iff.mpr
      intro z
      exact (h a b z).symm.eq
    obtain ⟨a, b, z, hz⟩ := hex
    let K := Subgroup.closure ({a, b, z} : Set G)
    let C := Subgroup.centralizer (K : Set G)
    have haK : a ∈ K := Subgroup.subset_closure (by simp)
    have hbK : b ∈ K := Subgroup.subset_closure (by simp)
    have hzK : z ∈ K := Subgroup.subset_closure (by simp)
    have hhalf : NoncommutingBound C (n / 2) :=
      noncommutingBound_centralizer_half hn K ⟨a, haK⟩ ⟨b, hbK⟩ ⟨z, hzK⟩ hz
    have hBC : ∀ x : C, centralizerIndex x ≤ B := by
      intro x
      have heq : Subgroup.centralizer ({x} : Set C) =
          (Subgroup.centralizer ({(x : G)} : Set G)).subgroupOf C := by
        ext y
        simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_subgroupOf]
        exact Subtype.ext_iff
      change (Subgroup.centralizer ({x} : Set C)).index ≤ B
      rw [heq]
      exact (centralizer_subgroup_index_le C x).trans (hB x)
    obtain ⟨d, F, hd, hF, hidx⟩ := ih (n / 2) (by omega) hhalf hBC
    let e := F.equivMapOfInjective C.subtype C.subtype_injective
    refine ⟨d + 1, F.map C.subtype, ?_, class_two_of_mulEquiv e hF, ?_⟩
    · rw [pow_succ]
      omega
    · rw [Subgroup.index_map_subtype]
      have hC : C.index ≤ B ^ 3 := centralizer_triple_index_le a b z hB
      calc
        F.index * C.index ≤ B ^ (3 * d) * B ^ 3 := Nat.mul_le_mul hidx hC
        _ = B ^ (3 * (d + 1)) := by rw [← pow_add]; congr 1

end Erdos117

-- module ErdosProblems.Erdos117.SharpUpper

namespace Erdos117

open Filter

theorem exists_class_two_subgroup_logScale {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ F : Subgroup G, commutator F ≤ Subgroup.center F ∧
      F.index ≤ 2 ^ ((16 * logScale n ^ 2) ^ 2) := by
  obtain ⟨d, F, hd, hF, hindex⟩ := exists_class_two_subgroup_small_index hn
    (fun x => centralizerIndex_le hn x)
  have hdT : d ≤ logScale n :=
    (Nat.le_log_of_pow_le (by decide) hd).trans (floor_log_le_logScale n)
  have hB : (2 * n) ^ 2 ≤ 2 ^ (4 * logScale n) :=
    (Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (conjugacy_clog_le_logScale n))
  have hpow : logScale n ^ 2 ≤ logScale n ^ 4 :=
    Nat.pow_le_pow_right (logScale_pos n) (by decide)
  have hexp : 4 * logScale n * (3 * d) ≤ (16 * logScale n ^ 2) ^ 2 := by
    have hmul := Nat.mul_le_mul_left (12 * logScale n) hdT
    nlinarith
  refine ⟨F, hF, hindex.trans ?_⟩
  calc
    ((2 * n) ^ 2) ^ (3 * d) ≤ (2 ^ (4 * logScale n)) ^ (3 * d) :=
      Nat.pow_le_pow_left hB _
    _ = 2 ^ (4 * logScale n * (3 * d)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ((16 * logScale n ^ 2) ^ 2) := Nat.pow_le_pow_right (by decide) hexp

theorem exists_finite_cover_logScale {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ K : ℕ, HasAbelianCover G K ∧
      Real.log K ≤ Real.log 2 / 2 * n + finiteCoverError n (16 * logScale n ^ 2) := by
  classical
  let q := 16 * logScale n ^ 2
  let ell := Nat.clog 2 ((2 * n) ^ 2)
  let C := coverExtensionPolynomial n
  obtain ⟨F, hF, hindex⟩ := exists_class_two_subgroup_logScale hn
  obtain ⟨k, hk, hlog⟩ := exists_class_two_cover_logScale hF (hn.subgroup F)
  have hcover : HasAbelianCover G (2 ^ (q ^ 2) * (C * k)) :=
    hasAbelianCover_mono (hasAbelianCover_extension_polynomial F hn hk)
      (Nat.mul_le_mul_right _ hindex)
  have hn1 := one_le_of_noncommutingBound hn
  have hn0 : 0 < n := by omega
  have hC : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos (by decide) hn0) _))
      (Nat.succ_pos _)
  have hk1 := one_le_of_noncommutingBound (noncommutingBound_of_abelianCover hk)
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hcost : Real.log (2 ^ (q ^ 2) * (C * k) : ℕ) =
      (q : ℝ) ^ 2 * Real.log 2 + Real.log C + Real.log k := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (pow_ne_zero _ (show (2 : ℝ) ≠ 0 by norm_num)) (mul_ne_zero hC' hk'),
      Real.log_mul hC' hk', Real.log_pow, Nat.cast_pow]
    ring
  refine ⟨2 ^ (q ^ 2) * (C * k), hcover, ?_⟩
  rw [hcost]
  change _ ≤ Real.log 2 / 2 * n + finiteCoverError n q
  unfold finiteCoverError
  dsimp [C, ell] at hlog ⊢
  linarith only [hlog]

theorem exists_cover_logScale {G : Type u} [Group G]
    {n : ℕ} (hn : NoncommutingBound G n) :
    ∃ K : ℕ, HasAbelianCover G K ∧
      Real.log K ≤ Real.log 2 / 2 * n + finiteCoverError n (16 * logScale n ^ 2) := by
  obtain ⟨H, hHgroup, hHfinite, hclique, hcover⟩ := finite_reduction hn
  obtain ⟨K, hK, hlog⟩ := exists_finite_cover_logScale ((hclique n).mpr hn)
  exact ⟨K, (hcover K).mp hK, hlog⟩

end Erdos117

-- module ErdosProblems.Erdos117

namespace Erdos117

open Filter Asymptotics
open scoped Topology

def UniversalAbelianCoverBound (n k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], NoncommutingBound G n → HasAbelianCover G k

noncomputable def h (n : ℕ) : ℕ∞ :=
  ⨅ k : {k : ℕ // UniversalAbelianCoverBound.{u} n k}, (k.1 : ℕ∞)

theorem coarse_upper_bound (n : ℕ) :
    UniversalAbelianCoverBound.{u} n (((2 * n) ^ 2) ^ n) := by
  intro G inst hG
  obtain ⟨H, hHgroup, hHfinite, hclique, hcover⟩ := finite_reduction hG
  apply (hcover _).mp
  exact hasAbelianCover_mono hasAbelianCover_centerIndex
    (centerIndex_le ((hclique n).mpr hG))

theorem coarse_upper_bound_h (n : ℕ) :
    h.{u} n ≤ ((((2 * n) ^ 2) ^ n : ℕ) : ℕ∞) := by
  exact iInf_le (fun k : {k : ℕ // UniversalAbelianCoverBound.{u} n k} => (k.1 : ℕ∞))
    ⟨_, coarse_upper_bound n⟩

theorem h_lt_top (n : ℕ) : h.{u} n < ⊤ :=
  (coarse_upper_bound_h n).trans_lt (ENat.natCast_lt_top _)

theorem lower_bound_at_odd {m k : ℕ} (hk : UniversalAbelianCoverBound.{u} (2 * m + 1) k) :
    2 ^ m ≤ k := by
  let e : ULift.{u} (Heisenberg m) ≃* Heisenberg m := MulEquiv.ulift
  have hbound := noncommutingBound_mulEquiv e.symm (Heisenberg.noncommutingBound m)
  exact Heisenberg.pow_le_cover_size (hasAbelianCover_mulEquiv e (hk _ hbound))

theorem lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk : UniversalAbelianCoverBound.{u} n k) :
    2 ^ ((n - 1) / 2) ≤ k := by
  let m := (n - 1) / 2
  have hm : 2 * m + 1 ≤ n := by dsimp [m]; omega
  apply lower_bound_at_odd.{u} (m := m)
  intro G inst hG
  exact hk G (noncommutingBound_mono hG hm)

theorem lower_bound_h {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ ((n - 1) / 2) : ℕ∞) ≤ h.{u} n := by
  apply le_iInf
  intro k
  exact_mod_cast lower_bound hn k.2

theorem lower_log_bound_h {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 2 - 1 ≤ Real.log (h.{u} n).toNat / Real.log 2 := by
  have hnat : 2 ^ ((n - 1) / 2) ≤ (h.{u} n).toNat := by
    have ht := ENat.toNat_le_toNat (lower_bound_h.{u} hn) (h_lt_top n).ne
    change ENat.toNatHom ((2 : ℕ∞) ^ ((n - 1) / 2)) ≤ (h.{u} n).toNat at ht
    rw [map_pow] at ht
    exact ht
  have hreal : (2 : ℝ) ^ ((n - 1) / 2) ≤ (h.{u} n).toNat := by exact_mod_cast hnat
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) hreal
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquot : (((n - 1) / 2 : ℕ) : ℝ) ≤ Real.log (h.{u} n).toNat / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog
  have hfloor : n ≤ 2 * ((n - 1) / 2) + 2 := by omega
  have hfloor' : (n : ℝ) ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hfloor
  linarith

theorem h_is_universal_bound (n : ℕ) :
    UniversalAbelianCoverBound.{u} n (h.{u} n).toNat := by
  have : Nonempty {k : ℕ // UniversalAbelianCoverBound.{u} n k} :=
    ⟨⟨_, coarse_upper_bound n⟩⟩
  obtain ⟨k, hk⟩ := ENat.exists_eq_iInf
    (fun k : {k : ℕ // UniversalAbelianCoverBound.{u} n k} => (k.1 : ℕ∞))
  have hnat : k.val = (h.{u} n).toNat := congrArg ENat.toNat hk
  rw [← hnat]
  exact k.property

theorem h_le_iff_universal {n k : ℕ} :
    h.{u} n ≤ (k : ℕ∞) ↔ UniversalAbelianCoverBound.{u} n k := by
  constructor
  · intro hnk G _ hG
    exact hasAbelianCover_mono (h_is_universal_bound n G hG)
      (ENat.toNat_le_of_le_natCast hnk)
  · intro hk
    exact iInf_le
      (fun k : {k : ℕ // UniversalAbelianCoverBound.{u} n k} => (k.1 : ℕ∞)) ⟨k, hk⟩

theorem h_toNat_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (h.{u} n).toNat :=
  (Nat.pow_pos (by decide : 0 < 2)).trans_le (lower_bound hn (h_is_universal_bound n))

theorem sharp_upper_bound (n : ℕ) :
    UniversalAbelianCoverBound.{u} n
      ⌊Real.exp (Real.log 2 / 2 * n + finiteCoverError n (16 * logScale n ^ 2))⌋₊ := by
  intro G _ hG
  obtain ⟨k, hk, hlog⟩ := exists_cover_logScale hG
  have hk1 := one_le_of_noncommutingBound (noncommutingBound_of_abelianCover hk)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk1)
  apply hasAbelianCover_mono hk
  apply Nat.le_floor
  calc
    (k : ℝ) = Real.exp (Real.log k) := (Real.exp_log hk0).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

theorem upper_log_bound_h {n : ℕ} (hn : 1 ≤ n) :
    Real.log (h.{u} n).toNat ≤
      Real.log 2 / 2 * n + finiteCoverError n (16 * logScale n ^ 2) := by
  have hh := h_le_iff_universal.mpr (sharp_upper_bound.{u} n)
  have hnat := ENat.toNat_le_of_le_natCast hh
  have hreal : ((h.{u} n).toNat : ℝ) ≤
      Real.exp (Real.log 2 / 2 * n + finiteCoverError n (16 * logScale n ^ 2)) :=
    (Nat.cast_le.mpr hnat).trans (Nat.floor_le (Real.exp_pos _).le)
  have hpos : (0 : ℝ) < (h.{u} n).toNat := by exact_mod_cast h_toNat_pos hn
  have hlog := Real.log_le_log hpos hreal
  rwa [Real.log_exp] at hlog

theorem eventual_upper_log_bound_h :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      Real.log (h.{u} n).toNat ≤ Real.log 2 / 2 * n +
        C * (Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3) := by
  refine ⟨errorCoefficient 16 * (2 / Real.log 2) ^ 3, ?_, ?_⟩
  · exact mul_nonneg (errorCoefficient_nonneg _) (by positivity)
  filter_upwards [eventually_finiteCoverError_le_log 16, eventually_ge_atTop 1] with n hn hn1
  apply (upper_log_bound_h hn1).trans
  have herr := hn (16 * logScale n ^ 2) le_rfl
  simpa only [mul_assoc] using add_le_add (le_refl (Real.log 2 / 2 * n)) herr

theorem h_log_asymptotic :
    (fun n : ℕ => Real.log (h.{u} n).toNat / Real.log 2 - (n : ℝ) / 2) =O[atTop]
      (fun n : ℕ => Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3) := by
  obtain ⟨C, hC, hupper⟩ := eventual_upper_log_bound_h.{u}
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D := C / Real.log 2 + 1
  have hD : 1 ≤ D := by
    have hdiv := div_nonneg hC hlog2.le
    dsimp [D]
    linarith
  apply Asymptotics.IsBigO.of_bound D
  filter_upwards [hupper, eventually_ge_atTop 1, eventually_one_le_sqrt_log_cube]
    with n hn hn1 hE
  let E := Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3
  have hE0 : 0 ≤ E := by dsimp [E]; linarith only [hE]
  have hlower := lower_log_bound_h.{u} hn1
  have hupper' : Real.log (h.{u} n).toNat / Real.log 2 ≤
      (n : ℝ) / 2 + (C / Real.log 2) * E := by
    apply (div_le_iff₀ hlog2).mpr
    calc
      _ ≤ Real.log 2 / 2 * n + C * E := hn
      _ = ((n : ℝ) / 2 + (C / Real.log 2) * E) * Real.log 2 := by
        field_simp
  have hDE : 1 ≤ D * E := one_le_mul_of_one_le_of_one_le hD hE
  have hCE : (C / Real.log 2) * E ≤ D * E :=
    mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hE0
  change ‖Real.log (h.{u} n).toNat / Real.log 2 - (n : ℝ) / 2‖ ≤ D * ‖E‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hE0]
  apply abs_le.mpr
  constructor <;> linarith only [hlower, hupper', hDE, hCE]

theorem h_root_limit :
    Tendsto (fun n : ℕ => ((h.{u} n).toNat : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.sqrt 2)) := by
  obtain ⟨C, _, hupper⟩ := eventual_upper_log_bound_h.{u}
  apply tendsto_root_of_log_sandwich (C := C)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast h_toNat_pos.{u} hn
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlow := lower_log_bound_h.{u} hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := (le_div_iff₀ hlog2).mp hlow
    nlinarith only [h]
  · filter_upwards [hupper] with n hn
    simpa only [mul_comm (Real.log 2 / 2) (n : ℝ)] using hn

theorem erdos_117 :
    (∀ n : ℕ, h.{u} n < ⊤) ∧
    (∀ n : ℕ, 1 ≤ n → (2 ^ ((n - 1) / 2) : ℕ∞) ≤ h.{u} n) ∧
    ((fun n : ℕ => Real.log (h.{u} n).toNat / Real.log 2 - (n : ℝ) / 2) =O[atTop]
      (fun n : ℕ => Real.sqrt n * (Real.log ((n : ℝ) + 2)) ^ 3)) ∧
    Tendsto (fun n : ℕ => ((h.{u} n).toNat : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.sqrt 2)) :=
  ⟨h_lt_top, fun _ hn => lower_bound_h hn, h_log_asymptotic, h_root_limit⟩

end Erdos117

theorem OMA.solution : type_of% @OMA.S_erdos_117.main := by
  exact ⟨Erdos117.erdos_117.1, Erdos117.erdos_117.2.2.1, Erdos117.erdos_117.2.2.2⟩
