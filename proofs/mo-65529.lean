import OMAStatements.S_mo_65529
/- References:
Brian Conrad, Math 632. Cech Cohomology and Alternating Cochains, 2010, https://math.stanford.edu/~conrad/papers/cech.pdf
The Stacks Project Authors, The alternating Čech complex, Lemmas 20.23.3–20.23.6, 2026, https://stacks.math.columbia.edu/tag/01FG
-/
import Mathlib

-- Problem: mo-65529 (statement written in this run, statements/mo-65529.lean)
-- Credit: @julianibarz

namespace OMA.CechComparison

open Function

abbrev Ch (I : Type) (n : ℕ) := (Fin n → I) →₀ ℤ

noncomputable def lift {A : Type} {M : Type} [AddCommGroup M] (f : A → M) :
    (A →₀ ℤ) →ₗ[ℤ] M :=
  Finsupp.lsum ℤ (fun a => (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight (f a))

noncomputable abbrev basis {A : Type} (a : A) : A →₀ ℤ := Finsupp.single a 1

@[simp] theorem lift_basis {A M : Type} [AddCommGroup M] (f : A → M) (a : A) :
    lift f (basis a) = f a := by simp [lift]

theorem lin_ext {A M : Type} [AddCommGroup M] {f g : (A →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ a, f (basis a) = g (basis a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a b
  have he : Finsupp.single a b = b • basis a := by simp
  rw [he, map_smul, map_smul, h]

abbrev sgn {n : ℕ} (i : Fin n) : ℤ := (-1)^i.val

-- Use augmented chains, with the empty tuple in length zero.
noncomputable def bd {I : Type} (n : ℕ) : Ch I (n+1) →ₗ[ℤ] Ch I n :=
  lift fun σ => ∑ k : Fin (n+1), sgn k • basis (σ ∘ k.succAbove)

noncomputable def cone {I : Type} {n : ℕ} (a : I) : Ch I n →ₗ[ℤ] Ch I (n+1) :=
  lift fun σ => basis (Fin.cons a σ)

@[simp] theorem bd_basis {I : Type} {n : ℕ} (σ : Fin (n+1) → I) :
    bd n (basis σ) = ∑ k : Fin (n+1), sgn k • basis (σ ∘ k.succAbove) := lift_basis _ _

@[simp] theorem cone_basis {I : Type} {n : ℕ} (a : I) (σ : Fin n → I) :
    cone a (basis σ) = basis (Fin.cons a σ) := lift_basis _ _

theorem face_cons {I : Type} {n : ℕ} (a : I) (σ : Fin (n+1) → I) (k : Fin (n+1)) :
    Fin.cons a σ ∘ k.succ.succAbove = Fin.cons a (σ ∘ k.succAbove) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : k.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp)
    simp [Function.comp_apply, h]
  · have h : k.succ.succAbove j.succ = (k.succAbove j).succ := by
      by_cases h : j.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h),
          Fin.succAbove_of_castSucc_lt _ _ h]
        rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using (le_of_not_gt h)),
          Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    simp [Function.comp_apply, h]

theorem bd_cone_basis {I : Type} {n : ℕ} (a : I) (σ : Fin (n+1) → I) :
    bd (n+1) (basis (Fin.cons a σ)) = basis σ - cone a (bd n (basis σ)) := by
  rw [bd_basis, bd_basis, Fin.sum_univ_succ, map_sum]
  simp only [sgn, Fin.succAbove_zero, Fin.val_zero, pow_zero, one_smul, face_cons,
    Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_smul, cone_basis,
    Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

theorem bd_cone {I : Type} {n : ℕ} (a : I) (x : Ch I (n+1)) :
    bd (n+1) (cone a x) = x - cone a (bd n x) := by
  have h : (bd (n+1)).comp (cone a) =
      LinearMap.id - (cone a).comp (bd n) := by
    apply lin_ext
    intro σ
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, cone_basis]
      using bd_cone_basis a σ
  exact DFunLike.congr_fun h x

theorem bd_zero_basis {I : Type} (σ : Fin 1 → I) :
    bd 0 (basis σ) = basis (fun j : Fin 0 => Fin.elim0 j) := by
  rw [bd_basis, Fin.sum_univ_succ]
  simp only [sgn, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero, pow_zero, one_smul]
  congr
  funext j
  exact Fin.elim0 j

theorem bd_bd {I : Type} (n : ℕ) (x : Ch I (n+2)) : bd n (bd (n+1) x) = 0 := by
  induction n with
  | zero =>
    have h : (bd 0 : Ch I 1 →ₗ[ℤ] Ch I 0).comp (bd 1) = 0 := by
      apply lin_ext
      intro σ
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [bd_basis, Fin.sum_univ_succ]
      simp only [Fin.sum_univ_one, sgn, Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
        zero_add, pow_one, neg_one_zsmul, map_add, map_neg, bd_zero_basis, add_neg_cancel]
    exact DFunLike.congr_fun h x
  | succ n ih =>
    have h : (bd (n+1) : Ch I (n+2) →ₗ[ℤ] Ch I (n+1)).comp (bd (n+2)) = 0 := by
      apply lin_ext
      intro σ
      let τ := σ ∘ Fin.succ
      have hs : σ = Fin.cons (σ 0) τ := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      conv_lhs => rw [hs]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, bd_cone_basis, map_sub, bd_cone,
        ih, map_zero, sub_zero, sub_self]
    exact DFunLike.congr_fun h x

noncomputable def push {I J : Type} {n : ℕ} (f : I → J) : Ch I n →ₗ[ℤ] Ch J n :=
  lift fun σ => basis (f ∘ σ)

@[simp] theorem push_basis {I J : Type} {n : ℕ} (f : I → J) (σ : Fin n → I) :
    push f (basis σ) = basis (f ∘ σ) := lift_basis _ _

theorem bd_push {I J : Type} {n : ℕ} (f : I → J) (x : Ch I (n+1)) :
    bd n (push f x) = push f (bd n x) := by
  have h : (bd n).comp (push f) = (push f).comp (bd n) := by
    apply lin_ext
    intro σ
    simp only [LinearMap.comp_apply, push_basis, bd_basis, map_sum, map_smul, Function.comp_assoc]
  exact DFunLike.congr_fun h x

theorem push_cone {I J : Type} {n : ℕ} (f : I → J) (a : I) (x : Ch I n) :
    push f (cone a x) = cone (f a) (push f x) := by
  have h : (push f).comp (cone (n := n) a) = (cone (f a)).comp (push f) := by
    apply lin_ext
    intro σ
    simp only [LinearMap.comp_apply, push_basis, cone_basis]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  exact DFunLike.congr_fun h x

end OMA.CechComparison
namespace OMA.CechComparison

open Function

noncomputable def carr {I : Type} {n : ℕ} (q : (Fin n → I) → Prop) : Submodule ℤ (Ch I n) :=
  Submodule.span ℤ (basis '' {σ | q σ})

theorem mem_carr {I : Type} {n : ℕ} {q : (Fin n → I) → Prop} {σ : Fin n → I}
    (h : q σ) : basis σ ∈ carr q :=
  Submodule.subset_span ⟨σ, h, rfl⟩

theorem on_carr {I : Type} {n : ℕ} {q : (Fin n → I) → Prop}
    {M : Type} [AddCommGroup M] (f g : Ch I n →ₗ[ℤ] M)
    (h : ∀ σ, q σ → f (basis σ) = g (basis σ)) {x : Ch I n} (hx : x ∈ carr q) :
    f x = g x := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨σ, hσ, rfl⟩ := hy; exact h σ hσ
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

theorem map_carr {I J : Type} {n m : ℕ} {q : (Fin n → I) → Prop}
    {r : (Fin m → J) → Prop} (f : Ch I n →ₗ[ℤ] Ch J m)
    (h : ∀ σ, q σ → f (basis σ) ∈ carr r) {x : Ch I n} (hx : x ∈ carr q) :
    f x ∈ carr r := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨σ, hσ, rfl⟩ := hy; exact h σ hσ
  | zero => simp
  | add y z _ _ hy hz => exact map_add f y z ▸ (carr r).add_mem hy hz
  | smul b y _ hy => exact map_smul f b y ▸ (carr r).smul_mem b hy

noncomputable def mn {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n+1) → I) : I :=
  (Finset.univ.image σ).min' ⟨σ 0, Finset.mem_image_of_mem σ (Finset.mem_univ 0)⟩

theorem mn_le {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n+1) → I) (i : Fin (n+1)) :
    mn σ ≤ σ i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem σ (Finset.mem_univ i))

theorem mn_mem {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n+1) → I) :
    ∃ i, σ i = mn σ := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image σ) _)
  exact ⟨i, hi⟩

theorem mn_push {I J : Type} [LinearOrder I] [LinearOrder J] {n : ℕ} (f : I ↪o J)
    (σ : Fin (n+1) → I) : mn (f ∘ σ) = f (mn σ) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := mn_mem σ
    rw [← hi]
    exact mn_le (f ∘ σ) i
  · obtain ⟨i, hi⟩ := mn_mem (f ∘ σ)
    rw [← hi]
    exact f.monotone (mn_le σ i)

noncomputable def oc {I : Type} [LinearOrder I] {n : ℕ} (a : I) :
    Ch I n →ₗ[ℤ] Ch I (n+1) :=
  lift fun σ => by
    classical
    exact if StrictMono (Fin.cons a σ) then basis (Fin.cons a σ) else 0

theorem oc_pos {I : Type} [LinearOrder I] {n : ℕ} {a : I} {σ : Fin n → I}
    (h : StrictMono (Fin.cons a σ)) : oc a (basis σ) = basis (Fin.cons a σ) := by
  classical
  simp [oc, h]

theorem oc_neg {I : Type} [LinearOrder I] {n : ℕ} {a : I} {σ : Fin n → I}
    (h : ¬ StrictMono (Fin.cons a σ)) : oc a (basis σ) = 0 := by
  classical
  simp [oc, h]

theorem oc_carried {I : Type} [LinearOrder I] {n : ℕ} {p : I → Prop} {a : I}
    (ha : p a) (x : Ch I n)
    (hx : x ∈ carr (fun σ => StrictMono σ ∧ ∀ i, p (σ i))) :
    oc a x ∈ carr (fun σ => StrictMono σ ∧ ∀ i, p (σ i)) := by
  apply map_carr (oc a) _ hx
  intro σ hσ
  by_cases h : StrictMono (Fin.cons a σ)
  · rw [oc_pos h]
    exact mem_carr ⟨h, fun i => Fin.cases ha (fun j => hσ.2 j) i⟩
  · rw [oc_neg h]
    exact Submodule.zero_mem _

theorem push_oc {I J : Type} [LinearOrder I] [LinearOrder J] {n : ℕ}
    (f : I ↪o J) (a : I) (x : Ch I n) :
    push f (oc a x) = oc (f a) (push f x) := by
  have h : (push (⇑f)).comp (oc (n := n) a) = (oc (f a)).comp (push (⇑f)) := by
    apply lin_ext
    intro σ
    have he : f ∘ Fin.cons a σ = Fin.cons (f a) (f ∘ σ) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hm : StrictMono (Fin.cons (f a) (f ∘ σ)) ↔ StrictMono (Fin.cons a σ) := by
      rw [← he]
      exact ⟨fun h i j hij => f.lt_iff_lt.mp (h hij), fun h => f.strictMono.comp h⟩
    by_cases hs : StrictMono (Fin.cons a σ)
    · simp only [LinearMap.comp_apply, oc_pos hs, push_basis, he, oc_pos (hm.mpr hs)]
    · simp only [LinearMap.comp_apply, oc_neg hs, map_zero, push_basis, oc_neg (hs ∘ hm.mp)]
  exact DFunLike.congr_fun h x

theorem bd_oc_zero {I : Type} [LinearOrder I] (a : I) (x : Ch I 0) :
    bd 0 (oc a x) = x := by
  have h : (bd 0).comp (oc a) = (LinearMap.id : Ch I 0 →ₗ[ℤ] Ch I 0) := by
    apply lin_ext
    intro σ
    have hs : StrictMono (Fin.cons a σ) := Fin.strictMono_cons.mpr
      ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
    simp only [LinearMap.comp_apply, oc_pos hs, bd_zero_basis, LinearMap.id_apply]
    congr 1
    funext i
    exact Fin.elim0 i
  exact DFunLike.congr_fun h x

theorem bd_oc_basis {I : Type} [LinearOrder I] {n : ℕ} (a : I)
    (σ : Fin (n+1) → I) (hs : StrictMono σ) (ha : ∀ i, a ≤ σ i) :
    bd (n+1) (oc a (basis σ)) + oc a (bd n (basis σ)) = basis σ := by
  by_cases hlt : a < σ 0
  · have hall : ∀ i, a < σ i := fun i => hlt.trans_le (hs.monotone (Fin.zero_le i))
    rw [oc_pos (Fin.strictMono_cons.mpr ⟨hall, hs⟩), bd_cone_basis]
    suffices he : oc a (bd n (basis σ)) = cone a (bd n (basis σ)) by rw [he]; abel
    rw [bd_basis, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, oc_pos, cone_basis]
    exact Fin.strictMono_cons.mpr ⟨fun i => hall _, hs.comp (Fin.succAboveOrderEmb k).strictMono⟩
  · have he : a = σ 0 := le_antisymm (ha 0) (le_of_not_gt hlt)
    rw [oc_neg (fun hh => hlt ((Fin.strictMono_cons.mp hh).1 0)), map_zero, zero_add,
      bd_basis, Fin.sum_univ_succ, map_add, map_sum]
    have h0 : StrictMono (Fin.cons a (σ ∘ (0 : Fin (n+1)).succAbove)) := by
      rw [Fin.succAbove_zero, he]
      convert hs using 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have e0 : Fin.cons a (σ ∘ (0 : Fin (n+1)).succAbove) = σ := by
      rw [Fin.succAbove_zero, he]
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have hk (k : Fin n) : ¬ StrictMono (Fin.cons a (σ ∘ k.succ.succAbove)) := by
      cases n with
      | zero => exact Fin.elim0 k
      | succ n =>
        intro hh
        have hz : k.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (by simp)
        have h := (Fin.strictMono_cons.mp hh).1 0
        exact hlt (by simpa [Function.comp_apply, hz] using h)
    simp only [sgn, Fin.val_zero, pow_zero, one_smul, oc_pos h0, e0, map_smul, oc_neg (hk _),
      smul_zero, Finset.sum_const_zero, add_zero]

theorem bd_oc {I : Type} [LinearOrder I] {n : ℕ} (a : I) (x : Ch I (n+1))
    (hx : x ∈ carr (fun σ => StrictMono σ ∧ ∀ i, a ≤ σ i)) :
    bd (n+1) (oc a x) + oc a (bd n x) = x :=
  on_carr ((bd (n+1)).comp (oc a) + (oc a).comp (bd n)) LinearMap.id
    (fun σ h => bd_oc_basis a σ h.1 h.2) hx

-- Cone the projected boundary at the least vertex of the original tuple.
-- The projection lands in the ordered chains and preserves the vertex set.
noncomputable def proj {I : Type} [LinearOrder I] : (n : ℕ) → Ch I n →ₗ[ℤ] Ch I n
  | 0 => LinearMap.id
  | n+1 => lift fun σ => oc (mn σ) (proj n (bd n (basis σ)))

@[simp] theorem proj_basis {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n+1) → I) :
    proj (n+1) (basis σ) = oc (mn σ) (proj n (bd n (basis σ))) := lift_basis _ _

theorem proj_carried {I : Type} [LinearOrder I] (n : ℕ) (p : I → Prop)
    (x : Ch I n) (hx : x ∈ carr (fun σ => ∀ i, p (σ i))) :
    proj n x ∈ carr (fun σ => StrictMono σ ∧ ∀ i, p (σ i)) := by
  induction n generalizing p with
  | zero =>
    apply map_carr (proj 0) _ hx
    intro σ hσ
    exact mem_carr ⟨(fun {i} => Fin.elim0 i), hσ⟩
  | succ n ih =>
    apply map_carr (proj (n+1)) _ hx
    intro σ hσ
    rw [proj_basis]
    obtain ⟨i, hi⟩ := mn_mem σ
    apply oc_carried (hi ▸ hσ i)
    apply ih p
    rw [bd_basis]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    exact mem_carr (fun j => hσ _)

theorem bd_proj {I : Type} [LinearOrder I] (n : ℕ) (x : Ch I (n+1)) :
    bd n (proj (n+1) x) = proj n (bd n x) := by
  induction n with
  | zero =>
    have h : (bd 0).comp (proj 1) = (proj 0 : Ch I 0 →ₗ[ℤ] Ch I 0).comp (bd 0) := by
      apply lin_ext
      intro σ
      simp only [LinearMap.comp_apply, proj_basis, bd_oc_zero]
    exact DFunLike.congr_fun h x
  | succ n ih =>
    have h : (bd (n+1)).comp (proj (n+2)) = (proj (n+1) : Ch I (n+1) →ₗ[ℤ] _).comp (bd (n+1)) := by
      apply lin_ext
      intro σ
      simp only [LinearMap.comp_apply, proj_basis]
      let y := proj (n+1) (bd (n+1) (basis σ))
      have hy : y ∈ carr (fun τ => StrictMono τ ∧ ∀ i, mn σ ≤ τ i) := by
        apply proj_carried
        rw [bd_basis]
        apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        exact mem_carr (fun j => mn_le σ _)
      have hh := bd_oc (mn σ) y hy
      have he : bd n y = 0 := by
        dsimp [y]
        rw [ih, bd_bd, map_zero]
      rw [he, map_zero, add_zero] at hh
      exact hh
    exact DFunLike.congr_fun h x

theorem proj_ord {I : Type} [LinearOrder I] (n : ℕ) (σ : Fin n → I)
    (hs : StrictMono σ) : proj n (basis σ) = basis σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : proj n (bd n (basis σ)) = bd n (basis σ) := by
      rw [bd_basis, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hface : StrictMono (σ ∘ k.succAbove) :=
        hs.comp (Fin.succAboveOrderEmb k).strictMono
      rw [map_smul, ih _ hface]
    rw [proj_basis, he]
    cases n with
    | zero =>
      have hmin : mn σ = σ 0 := by
        obtain ⟨i, hi⟩ := mn_mem σ
        have : i = 0 := by
          apply Fin.ext
          have hi' := i.isLt
          change i.val = 0
          omega
        subst i
        exact hi.symm
      have hm : StrictMono (Fin.cons (mn σ) (fun j : Fin 0 => (Fin.elim0 j : I))) :=
        Fin.strictMono_cons.mpr ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
      rw [bd_zero_basis, oc_pos hm]
      congr 1
      funext i
      have : i = 0 := by
        apply Fin.ext
        have hi' := i.isLt
        change i.val = 0
        omega
      subst i
      exact hmin
    | succ n =>
      have hh := bd_oc_basis (mn σ) σ hs (mn_le σ)
      obtain ⟨i, hi⟩ := mn_mem σ
      have hmin : mn σ = σ 0 := le_antisymm (mn_le σ 0) (hi ▸ hs.monotone (Fin.zero_le i))
      have hn : ¬ StrictMono (Fin.cons (mn σ) σ) := by
        intro h
        simpa [hmin] using (Fin.strictMono_cons.mp h).1 0
      rwa [oc_neg hn, map_zero, zero_add] at hh

theorem push_proj {I J : Type} [LinearOrder I] [LinearOrder J] (f : I ↪o J)
    (n : ℕ) (x : Ch I n) : push f (proj n x) = proj n (push f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (push (⇑f)).comp (proj (I := I) (n+1)) = (proj (n+1)).comp (push (⇑f)) := by
      apply lin_ext
      intro σ
      simp only [LinearMap.comp_apply, proj_basis, push_basis, push_oc, mn_push, ih]
      rw [← push_basis, ← bd_push]
    exact DFunLike.congr_fun h x

end OMA.CechComparison
namespace OMA.CechComparison

open Function

-- Cone the residual cycle at the first vertex of the original tuple.
noncomputable def ht {I : Type} [LinearOrder I] : (n : ℕ) → Ch I n →ₗ[ℤ] Ch I (n+1)
  | 0 => 0
  | n+1 => lift fun σ =>
    cone (σ 0) (basis σ - proj (n+1) (basis σ) - ht n (bd n (basis σ)))

theorem ht_basis {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n+1) → I) :
    ht (n+1) (basis σ) =
      cone (σ 0) (basis σ - proj (n+1) (basis σ) - ht n (bd n (basis σ))) := lift_basis _ _

theorem push_ht {I J : Type} [LinearOrder I] [LinearOrder J] (f : I ↪o J)
    (n : ℕ) (x : Ch I n) : push f (ht n x) = ht n (push f x) := by
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    have h : (push (⇑f)).comp (ht (I := I) (n+1)) = (ht (n+1)).comp (push (⇑f)) := by
      apply lin_ext
      intro σ
      simp only [LinearMap.comp_apply, ht_basis, push_cone, map_sub, push_proj, ih,
        push_basis, Function.comp_apply]
      rw [← push_basis, ← bd_push]
    exact DFunLike.congr_fun h x

theorem ht_eq {I : Type} [LinearOrder I] (n : ℕ) (x : Ch I (n+1)) :
    bd (n+1) (ht (n+1) x) + ht n (bd n x) = x - proj (n+1) x := by
  induction n with
  | zero =>
    have h : (bd 1).comp (ht 1) + (ht 0).comp (bd 0) =
        (LinearMap.id : Ch I 1 →ₗ[ℤ] Ch I 1) - proj 1 := by
      apply lin_ext
      intro σ
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      have hσ : StrictMono σ := by
        intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        change i.val < j.val at hij
        omega
      rw [ht_basis, proj_ord 1 σ hσ]
      change bd 1 (cone (σ 0) (basis σ - basis σ - 0)) + 0 = basis σ - basis σ
      simp
    exact DFunLike.congr_fun h x
  | succ n ih =>
    have h : (bd (n+2)).comp (ht (n+2)) + (ht (n+1)).comp (bd (n+1)) =
        (LinearMap.id : Ch I (n+2) →ₗ[ℤ] Ch I (n+2)) - proj (n+2) := by
      apply lin_ext
      intro σ
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        ht_basis, bd_cone]
      have he := ih (bd (n+1) (basis σ))
      rw [bd_bd, map_zero, add_zero] at he
      have hz : bd (n+1) (basis σ - proj (n+2) (basis σ) -
          ht (n+1) (bd (n+1) (basis σ))) = 0 := by
        simp only [map_sub, bd_proj, he, sub_self]
      rw [hz, map_zero, sub_zero]
      abel
    exact DFunLike.congr_fun h x

end OMA.CechComparison
namespace OMA.CechComparison

open CategoryTheory TopologicalSpace Opposite
open OMA.S_mo_65529

section Presheaf

variable {X I : Type} [TopologicalSpace X] [LinearOrder I]
variable (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})

abbrev opening {n : ℕ} (σ : Fin n → I) : Opens (TopCat.of X) := ⨅ k, U (σ k)

abbrev Sec (V : Opens (TopCat.of X)) := ToType (F.obj (op V))

abbrev Vtx (V : Opens (TopCat.of X)) := {i : I // V ≤ U i}

def lower {V W : Opens (TopCat.of X)} (h : V ≤ W) : Vtx U W ↪o Vtx U V where
  toFun i := ⟨i.1, h.trans i.2⟩
  inj' _ _ he := Subtype.ext (congrArg (fun v : Vtx U V => v.val) he)
  map_rel_iff' := Iff.rfl

theorem faceLE {n : ℕ} (σ : Fin (n+1) → I) (k : Fin (n+1)) :
    opening U σ ≤ opening U (σ ∘ k.succAbove) :=
  le_iInf fun j => iInf_le (fun m => U (σ m)) (k.succAbove j)

def here {n : ℕ} (σ : Fin n → I) : Fin n → Vtx U (opening U σ) :=
  fun k => ⟨σ k, iInf_le (fun m => U (σ m)) k⟩

def res {V W : Opens (TopCat.of X)} (h : V ≤ W) : Sec F W →ₗ[ℤ] Sec F V :=
  (F.map (homOfLE h).op).hom.toIntLinearMap

theorem res_trans {V W Z : Opens (TopCat.of X)} (h : V ≤ W) (h' : W ≤ Z) (a : Sec F Z) :
    res F h (res F h' a) = res F (h.trans h') a := by
  change F.map (homOfLE h).op (F.map (homOfLE h').op a) =
    F.map (homOfLE (h.trans h')).op a
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem res_refl (V : Opens (TopCat.of X)) (a : Sec F V) :
    res F (le_refl V) a = a := by
  change F.map (𝟙 (op V)) a = a
  rw [CategoryTheory.Functor.map_id F (op V)]
  rfl

-- Evaluate a chain of tuples whose intersections all contain the same open.
noncomputable def ev (V : Opens (TopCat.of X)) {n : ℕ} (a : CechFull X I U F n) :
    Ch (Vtx U V) (n+1) →ₗ[ℤ] Sec F V :=
  lift fun σ => res F (le_iInf fun k => (σ k).2) (a (Subtype.val ∘ σ))

@[simp] theorem ev_basis (V : Opens (TopCat.of X)) {n : ℕ} (a : CechFull X I U F n)
    (σ : Fin (n+1) → Vtx U V) :
    ev U F V a (basis σ) = res F (le_iInf fun k => (σ k).2) (a (Subtype.val ∘ σ)) :=
  lift_basis _ _

theorem ev_here {n : ℕ} (a : CechFull X I U F n) (σ : Fin (n+1) → I) :
    ev U F (opening U σ) a (basis (here U σ)) = a σ := by
  rw [ev_basis]
  exact res_refl F _ _

theorem ev_lower {V W : Opens (TopCat.of X)} (h : V ≤ W) {n : ℕ}
    (a : CechFull X I U F n) (x : Ch (Vtx U W) (n+1)) :
    res F h (ev U F W a x) = ev U F V a (push (lower U h) x) := by
  have he : (res F h).comp (ev U F W a) = (ev U F V a).comp (push (lower U h)) := by
    apply lin_ext
    intro σ
    simp only [LinearMap.comp_apply, ev_basis, push_basis, res_trans]
    rfl
  exact DFunLike.congr_fun he x

theorem df_apply {n : ℕ} (a : CechFull X I U F n) (σ : Fin (n+2) → I) :
    dFull X I U F n a σ =
      ∑ k : Fin (n+2), sgn k • res F (faceLE U σ k) (a (σ ∘ k.succAbove)) := rfl

theorem ev_diff (V : Opens (TopCat.of X)) {n : ℕ} (a : CechFull X I U F n)
    (x : Ch (Vtx U V) (n+2)) :
    ev U F V (dFull X I U F n a) x = ev U F V a (bd (n+1) x) := by
  have he : ev U F V (dFull X I U F n a) = (ev U F V a).comp (bd (n+1)) := by
    apply lin_ext
    intro σ
    simp only [LinearMap.comp_apply, bd_basis, ev_basis, df_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro k _
    rw [res_trans]
    rfl
  exact DFunLike.congr_fun he x

theorem d_full_squared {n : ℕ} (a : CechFull X I U F n) :
    dFull X I U F (n+1) (dFull X I U F n a) = 0 := by
  funext σ
  rw [← ev_here U F (dFull X I U F (n+1) (dFull X I U F n a)) σ]
  rw [ev_diff, ev_diff, bd_bd, map_zero]
  rfl

-- Naturality under order embeddings lets the chain operators act on cochains.
noncomputable def dual {n m : ℕ}
    (T : ∀ (J : Type) [LinearOrder J], Ch J (n+1) →ₗ[ℤ] Ch J (m+1))
    (a : CechFull X I U F m) : CechFull X I U F n :=
  fun σ => ev U F (opening U σ) a (T _ (basis (here U σ)))

theorem d_dual {n m : ℕ}
    (T : ∀ (J : Type) [LinearOrder J], Ch J (n+1) →ₗ[ℤ] Ch J (m+1))
    (hT : ∀ {J K : Type} [LinearOrder J] [LinearOrder K] (f : J ↪o K) (x : Ch J (n+1)),
      push f (T J x) = T K (push f x))
    (a : CechFull X I U F m) (σ : Fin (n+2) → I) :
    dFull X I U F n (dual U F T a) σ =
      ev U F (opening U σ) a (T _ (bd (n+1) (basis (here U σ)))) := by
  simp only [df_apply, dual, bd_basis, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [ev_lower, hT, push_basis]
  rfl

noncomputable def project (n : ℕ) (a : CechFull X I U F n) : CechFull X I U F n :=
  dual U F (fun J _ => proj (I := J) (n+1)) a

noncomputable def homot (n : ℕ) (a : CechFull X I U F (n+1)) : CechFull X I U F n :=
  dual U F (fun J _ => ht (I := J) (n+1)) a

theorem d_project (n : ℕ) (a : CechFull X I U F n) :
    dFull X I U F n (project U F n a) = project U F (n+1) (dFull X I U F n a) := by
  funext σ
  rw [project, d_dual U F _ (fun f x => push_proj f _ x)]
  simp only [project, dual, ev_diff, bd_proj]

theorem project_restrict (n : ℕ) (a : CechFull X I U F n) :
    cechRestrict X I U F n (project U F n a) = cechRestrict X I U F n a := by
  funext σ
  change ev U F (opening U σ) a (proj (n+1) (basis (here U σ))) = a σ
  rw [proj_ord, ev_here]
  exact fun i j h => σ.strictMono h

theorem project_zero (n : ℕ) (a : CechFull X I U F n)
    (ha : cechRestrict X I U F n a = 0) : project U F n a = 0 := by
  funext σ
  change ev U F (opening U σ) a (proj (n+1) (basis (here U σ))) = 0
  let J := Vtx U (opening U σ)
  let x : Ch J (n+1) := basis (here U σ)
  have hx : x ∈ carr (fun _ : Fin (n+1) → J => ∀ _ : Fin (n+1), True) :=
    mem_carr (fun _ => trivial)
  have hp := proj_carried (n+1) (fun _ : J => True) x hx
  have he : ev U F (opening U σ) a (proj (n+1) x) =
      (0 : Ch J (n+1) →ₗ[ℤ] Sec F (opening U σ)) (proj (n+1) x) := by
    apply on_carr _ _ _ hp
    intro τ hτ
    let e : Fin (n+1) ↪o I := OrderEmbedding.ofStrictMono (Subtype.val ∘ τ)
      (fun i j hij => hτ.1 hij)
    have h' := congrFun ha e
    simp only [cechRestrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h'
    have h : a (Subtype.val ∘ τ) = 0 := by
      exact h'
    simp only [ev_basis, LinearMap.zero_apply, h, map_zero]
  exact he

theorem homot_identity (n : ℕ) (a : CechFull X I U F (n+1)) :
    homot U F (n+1) (dFull X I U F (n+1) a) + dFull X I U F n (homot U F n a) =
      a - project U F (n+1) a := by
  funext σ
  simp only [Pi.add_apply, Pi.sub_apply]
  have hd : dFull X I U F n (homot U F n a) σ =
      ev U F (opening U σ) a (ht (n+1) (bd (n+1) (basis (here U σ)))) :=
    d_dual U F (fun J _ => ht (I := J) (n+1)) (fun f x => push_ht f _ x) a σ
  rw [hd]
  change (ev U F (opening U σ) (dFull X I U F (n+1) a))
      (ht (n+2) (basis (here U σ))) +
      (ev U F (opening U σ) a) (ht (n+1) (bd (n+1) (basis (here U σ)))) =
      a σ - ev U F (opening U σ) a (proj (n+2) (basis (here U σ)))
  rw [ev_diff, ← map_add, ht_eq, map_sub, ev_here]

theorem restrict_diff (n : ℕ) (a : CechFull X I U F n) :
    cechRestrict X I U F (n+1) (dFull X I U F n a) =
      dOrd X I U F n (cechRestrict X I U F n a) := rfl

noncomputable def extend (n : ℕ) (a : CechOrd X I U F n) : CechFull X I U F n := fun σ => by
  classical
  exact if h : StrictMono σ then a (OrderEmbedding.ofStrictMono σ h) else 0

theorem restrict_extend (n : ℕ) (a : CechOrd X I U F n) :
    cechRestrict X I U F n (extend U F n a) = a := by
  funext σ
  change extend U F n a σ = a σ
  classical
  change (if h : StrictMono (σ : Fin (n+1) → I) then
      (a (OrderEmbedding.ofStrictMono (⇑σ) h) : Sec F (opening U (⇑σ))) else 0) = a σ
  refine (dif_pos σ.strictMono).trans ?_
  rfl

theorem homot_zero (n : ℕ) : homot U F n 0 = 0 := by
  funext σ
  have he : ev U F (opening U σ) (0 : CechFull X I U F (n+1)) = 0 := by
    apply lin_ext
    intro τ
    simp
  change ev U F (opening U σ) (0 : CechFull X I U F (n+1))
    (ht (n+1) (basis (here U σ))) = 0
  rw [he]
  rfl

end Presheaf
end OMA.CechComparison
open OMA.S_mo_65529 OMA.CechComparison

theorem OMA.solution : type_of% @OMA.S_mo_65529.main := by
  intro X I _ _ U F n
  constructor
  · apply (injective_iff_map_eq_zero (cechRestrictCohom X I U F n)).mpr
    intro a ha
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective a
    change QuotientAddGroup.mk (s := cohomSub (dOrd X I U F) n)
      (cechRestrictCocycle X I U F n α) = 0 at ha
    have hm := (QuotientAddGroup.eq_zero_iff (N := cohomSub (dOrd X I U F) n) _).mp ha
    have hα := AddMonoidHom.mem_ker.mp α.property
    apply (QuotientAddGroup.eq_zero_iff (N := cohomSub (dFull X I U F) n) α).mpr
    cases n with
    | zero =>
      change cechRestrictCocycle X I U F 0 α ∈ (⊥ : AddSubgroup
        (AddMonoidHom.ker (dOrd X I U F 0))) at hm
      have h0 := AddSubgroup.mem_bot.mp hm
      change α ∈ (⊥ : AddSubgroup (AddMonoidHom.ker (dFull X I U F 0)))
      apply AddSubgroup.mem_bot.mpr
      apply Subtype.ext
      funext σ
      have hs : StrictMono σ := by
        intro i j hij
        have hi := i.isLt
        have hj := j.isLt
        change i.val < j.val at hij
        omega
      let e := OrderEmbedding.ofStrictMono σ hs
      have hz := congrFun (congrArg Subtype.val h0) e
      change α.val σ = 0 at hz
      exact hz
    | succ n =>
      obtain ⟨β, hβ⟩ : ∃ β, dOrd X I U F n β = cechRestrict X I U F (n+1) α.val := hm
      let b := extend U F n β
      let c := α.val - dFull X I U F n b
      have cr : cechRestrict X I U F (n+1) c = 0 := by
        dsimp only [c, b]
        rw [map_sub, restrict_diff, restrict_extend, hβ, sub_self]
      have cd : dFull X I U F (n+1) c = 0 := by
        simp only [c, map_sub, hα, d_full_squared, sub_zero]
      have he := homot_identity U F n c
      rw [cd, homot_zero, zero_add, project_zero U F _ _ cr, sub_zero] at he
      refine ⟨homot U F n c + b, ?_⟩
      rw [map_add, he]
      dsimp only [c]
      abel
  · intro b
    obtain ⟨β, rfl⟩ := QuotientAddGroup.mk_surjective b
    let a := extend U F n β.val
    have ra : cechRestrict X I U F n a = β.val := restrict_extend U F n β.val
    have hda : cechRestrict X I U F (n+1) (dFull X I U F n a) = 0 := by
      rw [restrict_diff, ra]
      exact AddMonoidHom.mem_ker.mp β.property
    have hc : dFull X I U F n (project U F n a) = 0 := by
      rw [d_project, project_zero U F _ _ hda]
    let γ : AddMonoidHom.ker (dFull X I U F n) :=
      ⟨project U F n a, AddMonoidHom.mem_ker.mpr hc⟩
    refine ⟨QuotientAddGroup.mk (s := cohomSub (dFull X I U F) n) γ, ?_⟩
    change QuotientAddGroup.mk (s := cohomSub (dOrd X I U F) n)
      (cechRestrictCocycle X I U F n γ) = QuotientAddGroup.mk β
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    exact (project_restrict U F n a).trans ra
