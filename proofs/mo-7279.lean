-- Credit: @zhibuzhibu
import OMAStatements.S_mo_7279

namespace OMA.Work

noncomputable section
open scoped DirectSum
open CategoryTheory

universe u
abbrev K := ULift.{u} (ZMod 2)

def Block (n : ℕ) := (Fin (n + 1) → K.{u}) × (Fin n → K.{u})

instance (n : ℕ) : AddCommGroup (Block n) :=
  inferInstanceAs (AddCommGroup ((Fin (n + 1) → K) × (Fin n → K)))

instance (n : ℕ) : Mul (Block n) := ⟨fun x y =>
  (fun i => x.1 i * y.1 i,
   fun j => x.1 j.castSucc * y.2 j + x.2 j * y.1 j.succ)⟩

instance (n : ℕ) : One (Block n) := ⟨(fun _ => 1, 0)⟩

instance (n : ℕ) : Ring (Block n) where
  __ : AddCommGroup (Block n) := inferInstance
  mul_assoc x y z := by
    apply Prod.ext <;> funext i
    · change (x.1 i * y.1 i) * z.1 i = x.1 i * (y.1 i * z.1 i)
      ring
    · change (x.1 i.castSucc * y.1 i.castSucc) * z.2 i +
        (x.1 i.castSucc * y.2 i + x.2 i * y.1 i.succ) * z.1 i.succ =
        x.1 i.castSucc * (y.1 i.castSucc * z.2 i + y.2 i * z.1 i.succ) +
        x.2 i * (y.1 i.succ * z.1 i.succ)
      ring
  one_mul x := by
    apply Prod.ext
    · funext i; change 1 * x.1 i = x.1 i; simp
    · funext i; change 1 * x.2 i + 0 * x.1 i.succ = x.2 i; simp
  mul_one x := by
    apply Prod.ext
    · funext i; change x.1 i * 1 = x.1 i; simp
    · funext i; change x.1 i.castSucc * 0 + x.2 i * 1 = x.2 i; simp
  left_distrib x y z := by
    apply Prod.ext <;> funext i
    · change x.1 i * (y.1 i + z.1 i) = x.1 i * y.1 i + x.1 i * z.1 i
      ring
    · change x.1 i.castSucc * (y.2 i + z.2 i) + x.2 i * (y.1 i.succ + z.1 i.succ) =
        (x.1 i.castSucc * y.2 i + x.2 i * y.1 i.succ) +
        (x.1 i.castSucc * z.2 i + x.2 i * z.1 i.succ)
      ring
  right_distrib x y z := by
    apply Prod.ext <;> funext i
    · change (x.1 i + y.1 i) * z.1 i = x.1 i * z.1 i + y.1 i * z.1 i
      ring
    · change (x.1 i.castSucc + y.1 i.castSucc) * z.2 i + (x.2 i + y.2 i) * z.1 i.succ =
        (x.1 i.castSucc * z.2 i + x.2 i * z.1 i.succ) +
        (y.1 i.castSucc * z.2 i + y.2 i * z.1 i.succ)
      ring
  zero_mul x := by
    apply Prod.ext
    · funext i; change 0 * x.1 i = 0; simp
    · funext i; change 0 * x.2 i + 0 * x.1 i.succ = 0; simp
  mul_zero x := by
    apply Prod.ext
    · funext i; change x.1 i * 0 = 0; simp
    · funext i; change x.1 i.castSucc * 0 + x.2 i * 0 = 0; simp
  natCast m := (fun _ => m, 0)
  natCast_zero := rfl
  natCast_succ m := by
    apply Prod.ext
    · funext i; exact Nat.cast_succ m
    · funext i; exact (zero_add 0).symm
  intCast m := (fun _ => m, 0)
  intCast_ofNat m := rfl
  intCast_negSucc m := by
    apply Prod.ext
    · funext i; exact Int.cast_negSucc m
    · funext i; exact (neg_zero).symm

@[simp] lemma block_mul_diag {n} (x y : Block n) (i) : (x * y).1 i = x.1 i * y.1 i := rfl
@[simp] lemma block_mul_arrow {n} (x y : Block n) (j) :
    (x * y).2 j = x.1 j.castSucc * y.2 j + x.2 j * y.1 j.succ := rfl
@[simp] lemma block_one_diag {n} (i) : (1 : Block n).1 i = 1 := rfl
@[simp] lemma block_one_arrow {n} (j) : (1 : Block n).2 j = 0 := rfl

def scalarBlock (n : ℕ) : K →+* Block n where
  toFun a := (fun _ => a, 0)
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by apply Prod.ext <;> rfl
  map_mul' a b := by
    apply Prod.ext
    · rfl
    · funext i; change 0 = a * 0 + 0 * b; simp

def eventualRing : Subring (K × (∀ n, Block n)) where
  carrier := {x | ∃ s : Finset ℕ, ∀ n ∉ s, x.2 n = scalarBlock n x.1}
  zero_mem' := ⟨∅, by simp⟩
  one_mem' := ⟨∅, by intro n hn; exact (scalarBlock n).map_one.symm⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun n hn => ?_⟩
    have hn' := Finset.notMem_union.mp hn
    change a.2 n + b.2 n = scalarBlock n (a.1 + b.1)
    rw [hs n hn'.1, ht n hn'.2, map_add]
  neg_mem' := by
    rintro a ⟨s, hs⟩
    refine ⟨s, fun n hn => ?_⟩
    change -a.2 n = scalarBlock n (-a.1)
    rw [hs n hn, map_neg]
  mul_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun n hn => ?_⟩
    have hn' := Finset.notMem_union.mp hn
    change a.2 n * b.2 n = scalarBlock n (a.1 * b.1)
    rw [hs n hn'.1, ht n hn'.2, map_mul]

abbrev R := eventualRing

def aug : R →+* K := (RingHom.fst K (∀ n, Block n)).comp eventualRing.subtype
def block (n : ℕ) : R →+* Block n :=
  (Pi.evalRingHom (fun n => Block n) n).comp
    ((RingHom.snd K (∀ n, Block n)).comp eventualRing.subtype)

def scalar : K →+* R where
  toFun a := ⟨(a, fun n => scalarBlock n a), ∅, by simp⟩
  map_zero' := Subtype.ext (Prod.ext rfl (by funext n; exact (scalarBlock n).map_zero))
  map_one' := Subtype.ext (Prod.ext rfl (by funext n; exact (scalarBlock n).map_one))
  map_add' a b := Subtype.ext (Prod.ext rfl (by funext n; exact (scalarBlock n).map_add a b))
  map_mul' a b := Subtype.ext (Prod.ext rfl (by funext n; exact (scalarBlock n).map_mul a b))

@[simp] lemma aug_scalar (a) : aug (scalar a) = a := rfl
@[simp] lemma block_scalar (a) (n) : block n (scalar a) = scalarBlock n a := rfl

def put (n : ℕ) (b : Block n) : R :=
  ⟨(0, Function.update 0 n b), {n}, by
    intro m hm
    have hmn : m ≠ n := by simpa using hm
    simp [Function.update_of_ne hmn]⟩

@[simp] lemma aug_put (n) (b) : aug (put n b) = 0 := rfl
@[simp] lemma block_put_self (n) (b) : block n (put n b) = b := by simp [block, put]
@[simp] lemma block_put_ne {n m} (h : m ≠ n) (b) : block m (put n b) = 0 := by
  simp [block, put, Function.update_of_ne h]

def e (n : ℕ) : R := put n 1

lemma ring_ext {x y : R} (h₀ : aug x = aug y)
    (h : ∀ n, block n x = block n y) : x = y :=
  Subtype.ext (Prod.ext h₀ (funext h))

lemma e_central (n : ℕ) (r : R) : e n * r = r * e n := by
  apply ring_ext
  · simp [e]
  · intro m
    by_cases h : m = n
    · subst m; simp [e, map_mul]
    · simp [e, map_mul, block_put_ne h]

@[simp] lemma e_idem (n : ℕ) : e n * e n = e n := by
  apply ring_ext
  · simp [e]
  · intro m
    by_cases h : m = n
    · subst m; simp [e, map_mul]
    · simp [e, map_mul, block_put_ne h]

lemma e_orth {n m : ℕ} (h : n ≠ m) : e n * e m = 0 := by
  apply ring_ext
  · simp [e]
  · intro k
    by_cases hk : k = n
    · subst k; simp [e, map_mul, block_put_ne h]
    · simp [e, map_mul, block_put_ne hk]

@[simp] lemma block_e (n m : ℕ) : block m (e n) = if m = n then 1 else 0 := by
  classical
  by_cases h : m = n
  · subst m; simp [e]
  · simp [e, block_put_ne h, h]

lemma aug_zero_decomp (r : R) (hr : aug r = 0) :
    ∃ s : Finset ℕ, r = ∑ n ∈ s, e n * r := by
  classical
  obtain ⟨s, hs⟩ := r.property
  refine ⟨s, ring_ext ?_ ?_⟩
  · simp [map_sum, map_mul, e, hr]
  · intro n
    by_cases hn : n ∈ s
    · simp [map_sum, map_mul, block_e, hn]
    · have hz : block n r = 0 := by
        change r.val.1 = 0 at hr
        change r.val.2 n = 0
        simpa [hr] using hs n hn
      simp [map_sum, map_mul, block_e, hn, hz]

variable (M : Type u) [AddCommGroup M] [Module R.{u} M]

def act (n : ℕ) : M →ₗ[R] M where
  toFun x := e n • x
  map_add' := smul_add _
  map_smul' r x := by
    change e n • (r • x) = r • (e n • x)
    rw [← mul_smul, ← mul_smul, e_central]

def fixed (n : ℕ) : Submodule R M where
  carrier := {x | e n • x = x}
  zero_mem' := smul_zero _
  add_mem' hx hy := by simp_all [smul_add]
  smul_mem' r x hx := by
    change e n • (r • x) = r • x
    rw [← mul_smul, e_central, mul_smul, hx]

def project (n : ℕ) : M →ₗ[R] fixed M n :=
  (act M n).codRestrict _ (fun x => by change e n • (e n • x) = e n • x; rw [← mul_smul, e_idem])

@[simp] lemma project_coe (n) (x : M) : (project M n x : M) = e n • x := rfl
@[simp] lemma fixed_smul (n) (x : fixed M n) : e n • (x : M) = x := x.property

instance (n : ℕ) : Finite (Block.{u} n) :=
  inferInstanceAs (Finite ((Fin (n + 1) → K) × (Fin n → K)))

instance finite_fixed_ring (n : ℕ) : Finite (fixed R n) := by
  apply Finite.of_injective (fun x : fixed R n => block n x.val)
  intro x y h
  apply Subtype.ext
  rw [← x.property, ← y.property]
  apply ring_ext
  · simp [map_mul, e]
  · intro m
    by_cases hm : m = n
    · subst m; simpa [map_mul] using h
    · simp [map_mul, block_e, hm]

def annihilated : Submodule R M := ⨅ n, (act M n).ker

lemma mem_annihilated (x : M) : x ∈ annihilated M ↔ ∀ n, e n • x = 0 := by
  simp [annihilated, act, LinearMap.mem_ker]

lemma kernel_smul_zero (h : ∀ n (x : M), e n • x = 0)
    (r : R) (hr : aug r = 0) (x : M) : r • x = 0 := by
  obtain ⟨s, hs⟩ := aug_zero_decomp r hr
  rw [hs, Finset.sum_smul]
  exact Finset.sum_eq_zero fun n hn => by rw [mul_smul, h]

lemma aug_binary (a : K) : a = 0 ∨ a = 1 := by
  have ha := a.down.val_lt
  have : a.down.val = 0 ∨ a.down.val = 1 := by omega
  rcases this with h | h
  · left; apply ULift.ext; exact (ZMod.val_eq_zero _).mp h
  · right; apply ULift.ext
    exact ZMod.val_injective 2 (h.trans (by decide))

lemma annihilated_injective (h : ∀ n (x : M), e n • x = 0) :
    Module.Injective R M := by
  apply Module.Baer.injective
  intro I g
  have hgzero (x : I) (hx : aug x.val = 0) : g x = 0 := by
    obtain ⟨s, hs⟩ := aug_zero_decomp x.val hx
    have heq : x = ∑ n ∈ s, e n • x := by
      apply Subtype.ext
      simpa using hs
    rw [heq, map_sum]
    exact Finset.sum_eq_zero fun n hn => by rw [map_smul, h]
  by_cases hz : ∀ x : I, aug x.val = 0
  · exact ⟨0, fun x hx => (hgzero ⟨x, hx⟩ (hz _)).symm⟩
  · obtain ⟨x, hx⟩ := not_forall.mp hz
    have hx1 : aug x.val = 1 := (aug_binary _).resolve_left hx
    refine ⟨LinearMap.toSpanSingleton R M (g x), fun y hy => ?_⟩
    change y • (g x) = g ⟨y, hy⟩
    rcases aug_binary (aug y) with hy0 | hy1
    · rw [kernel_smul_zero M h y hy0, hgzero ⟨y, hy⟩ hy0]
    · have hxy : g (⟨y, hy⟩ - x) = 0 :=
        hgzero _ (by simp [map_sub, hy1, hx1])
      have hact := kernel_smul_zero M h (y - 1) (by simp [hy1]) (g x)
      have hyx : g ⟨y, hy⟩ = g x := by simpa [map_sub, sub_eq_zero] using hxy
      rw [hyx]
      simpa [sub_smul, sub_eq_zero] using hact

lemma fixed_other {n m : ℕ} (h : m ≠ n) (x : fixed M n) : e m • (x : M) = 0 := by
  rw [← x.property, ← mul_smul, e_orth h, zero_smul]

lemma ann_smul (n : ℕ) (x : annihilated M) : e n • x = 0 := by
  apply Subtype.ext
  exact (mem_annihilated M x.val).mp x.property n

lemma ann_injective : Module.Injective R (annihilated M) :=
  annihilated_injective _ (ann_smul M)

lemma injective_pair {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Module R.{u} A] [Module R.{u} B]
    (hA : Module.Injective R A) (hB : Module.Injective R B) :
    Module.Injective R (A × B) := by
  apply Module.Baer.injective
  intro J g
  obtain ⟨a, ha⟩ := Module.Baer.of_injective hA J ((LinearMap.fst R A B).comp g)
  obtain ⟨b, hb⟩ := Module.Baer.of_injective hB J ((LinearMap.snd R A B).comp g)
  exact ⟨a.prod b, fun x hx => Prod.ext (ha x hx) (hb x hx)⟩

lemma one_step (hi : ∀ n, Module.Injective R (fixed M n)) :
    OMA.S_mo_7279.InjDimLE R 1 M := by
  classical
  let A := annihilated M
  have hA : Module.Injective R A := ann_injective M
  obtain ⟨p, hp⟩ := hA.out A.subtype A.injective_subtype (LinearMap.id)
  let I := A × (∀ n, fixed M n)
  letI : ∀ n, Module.Injective R (fixed M n) := hi
  have hI : Module.Injective R I := injective_pair hA inferInstance
  let f : M →ₗ[R] I := p.prod (LinearMap.pi fun n => project M n)
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hz : f x = 0 := hx
    have hxA : x ∈ A := by
      apply (mem_annihilated M x).mpr
      intro n
      exact congrArg (fun z : I => (z.2 n : M)) hz
    have hp0 : p x = 0 := congrArg Prod.fst hz
    have hpx : p x = ⟨x, hxA⟩ := hp ⟨x, hxA⟩
    exact congrArg Subtype.val (hpx.symm.trans hp0)
  refine ⟨I, inferInstance, inferInstance, f, hf, hI, ?_⟩
  change Module.Injective R (I ⧸ f.range)
  apply annihilated_injective
  intro n q
  obtain ⟨z, rfl⟩ := f.range.mkQ_surjective q
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(z.2 n : M), ?_⟩
  apply Prod.ext
  · change p (z.2 n) = e n • z.1
    rw [ann_smul M]
    calc
      p (z.2 n) = p (e n • (z.2 n : M)) := congrArg p (z.2 n).property.symm
      _ = e n • p (z.2 n) := p.map_smul _ _
      _ = 0 := ann_smul M _ _
  · funext m
    apply Subtype.ext
    change e m • (z.2 n : M) = e n • (z.2 m : M)
    by_cases hmn : m = n
    · subst m; rfl
    · rw [fixed_other M hmn, fixed_other M (Ne.symm hmn)]

lemma sum_fixed_injective (N : ℕ → Type u) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R.{u} (N i)] (hi : ∀ i, Module.Injective R (N i)) (n : ℕ) :
    Module.Injective R (fixed (DirectSum ℕ N) n) := by
  classical
  let S := DirectSum ℕ N
  apply Module.Baer.injective
  intro J g
  let g' : J →ₗ[R] S := (fixed S n).subtype.comp g
  have hge (x : J) : g' (e n • x) = g' x := by
    change (g (e n • x) : S) = (g x : S)
    rw [map_smul]
    exact (g x).property
  let v : fixed R n → S := fun x => if h : x.val ∈ J then g' ⟨x.val, h⟩ else 0
  let s : Finset ℕ := (Set.finite_range v).toFinset.biUnion (fun y => y.support)
  have hs (x : J) : (g' x).support ⊆ s := by
    let y : fixed R n := ⟨e n * x.val, by
      change e n * (e n * x.val) = e n * x.val
      rw [← mul_assoc, e_idem]⟩
    have hy : v y = g' x := by
      have hym : y.val ∈ J := J.smul_mem (e n) x.property
      change (if h : y.val ∈ J then g' ⟨y.val, h⟩ else 0) = g' x
      rw [dif_pos hym]
      exact hge x
    intro k hk
    apply Finset.mem_biUnion.mpr
    exact ⟨v y, (Set.Finite.mem_toFinset _).mpr ⟨y, rfl⟩, by simpa [hy] using hk⟩
  choose f hf using fun i => Module.Baer.of_injective (hi i) J
    ((DirectSum.component R ℕ N i).comp g')
  let F : R →ₗ[R] S := ∑ i ∈ s, (DirectSum.lof R ℕ N i).comp (f i)
  have hF (x : R) (hx : x ∈ J) : F x = g' ⟨x, hx⟩ := by
    apply DirectSum.ext_component R
    intro i
    by_cases his : i ∈ s
    · simpa [F, map_sum, DirectSum.component.of, his] using hf i x hx
    · have hz : g' ⟨x, hx⟩ i = 0 := by
        apply DFinsupp.notMem_support_iff.mp
        exact fun h => his (hs ⟨x, hx⟩ h)
      change (DirectSum.component R ℕ N i) (F x) = _
      have hzi : (DirectSum.component R ℕ N i) (g' ⟨x, hx⟩) = 0 := hz
      simp [F, map_sum, DirectSum.component.of, his, hzi]
  refine ⟨(project S n).comp F, fun x hx => ?_⟩
  apply Subtype.ext
  change e n • F x = (g ⟨x, hx⟩ : S)
  rw [hF x hx]
  exact (g ⟨x, hx⟩).property

lemma scalar_central (c : K.{u}) (r : R) : scalar c * r = r * scalar c := by
  apply ring_ext
  · simp [map_mul, mul_comm]
  · intro n
    simp only [map_mul, block_scalar]
    apply Prod.ext
    · funext i; change c * (block n r).1 i = (block n r).1 i * c; ring
    · funext j
      change c * (block n r).2 j + 0 * (block n r).1 j.succ =
        (block n r).1 j.castSucc * 0 + (block n r).2 j * c
      ring

instance : Algebra K.{u} R := scalar.toAlgebra' scalar_central

@[simp] lemma block_smul (c : K.{u}) (r : R.{u}) (n : ℕ) :
    block n (c • r) = scalarBlock n c * block n r := by
  change block n (scalar c * r) = _
  rw [map_mul, block_scalar]

lemma aug_smul (c : K.{u}) (r : R.{u}) : aug (c • r) = c * aug r := rfl

def vertex (n : ℕ) (i : Fin (n + 1)) : R := put n (Pi.single i 1, 0)
def arrow (n : ℕ) (j : Fin n) : R := put n (0, Pi.single j 1)

lemma aug_vertex (n : ℕ) (i : Fin (n + 1)) : aug (vertex.{u} n i) = 0 := rfl
lemma aug_arrow (n : ℕ) (j : Fin n) : aug (arrow.{u} n j) = 0 := rfl

lemma vertex_diag (n : ℕ) (i k : Fin (n + 1)) :
    (block n (vertex n i)).1 k = (Pi.single i (1 : K.{u}) : Fin (n + 1) → K) k :=
  congrArg (fun b : Block n => b.1 k) (block_put_self n (Pi.single i 1, 0))

lemma vertex_arrow (n : ℕ) (i : Fin (n + 1)) (j : Fin n) :
    (block n (vertex n i)).2 j = (0 : K.{u}) :=
  congrArg (fun b : Block n => b.2 j) (block_put_self n (Pi.single i 1, 0))

lemma arrow_diag (n : ℕ) (j : Fin n) (i : Fin (n + 1)) :
    (block n (arrow n j)).1 i = (0 : K.{u}) :=
  congrArg (fun b : Block n => b.1 i) (block_put_self n (0, Pi.single j 1))

lemma arrow_arrow (n : ℕ) (j k : Fin n) :
    (block n (arrow n j)).2 k = (Pi.single j (1 : K.{u}) : Fin n → K) k :=
  congrArg (fun b : Block n => b.2 k) (block_put_self n (0, Pi.single j 1))

def chi (n : ℕ) (i : Fin (n + 1)) : R →+* K where
  toFun r := (block n r).1 i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma chi_scalar (n i) (c : K.{u}) : chi n i (scalar c) = c := rfl

def Simple (n : ℕ) (i : Fin (n + 1)) := K.{u}
instance (n i) : AddCommGroup (Simple.{u} n i) := inferInstanceAs (AddCommGroup K)
instance (n i) : One (Simple.{u} n i) := inferInstanceAs (One K)
instance (n i) : Module R (Simple.{u} n i) := Module.compHom K (chi n i)

def simpleEquiv (n i) : Simple.{u} n i ≃+ K where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma simple_smul (n i) (r : R) (x : Simple.{u} n i) :
    r • x = ((block n r).1 i * simpleEquiv n i x : K) := rfl

def Edge (n : ℕ) (j : Fin n) := K.{u} × K.{u}
instance (n j) : AddCommGroup (Edge.{u} n j) := inferInstanceAs (AddCommGroup (K × K))

def edgeEquiv (n j) : Edge.{u} n j ≃+ (K × K) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance (n j) : Module R (Edge.{u} n j) where
  smul r x := ((block n r).1 j.castSucc * x.1 + (block n r).2 j * x.2,
    (block n r).1 j.succ * x.2)
  one_smul x := by
    apply Prod.ext
    · change (block n (1 : R)).1 j.castSucc * x.1 + (block n (1 : R)).2 j * x.2 = x.1
      simp only [map_one, block_one_diag, block_one_arrow, one_mul, zero_mul, add_zero]
    · change (block n (1 : R)).1 j.succ * x.2 = x.2
      simp only [map_one, block_one_diag, one_mul]
  mul_smul r s x := by
    apply Prod.ext
    · change ((block n (r * s)).1 j.castSucc * x.1 + (block n (r * s)).2 j * x.2) =
        (block n r).1 j.castSucc * ((block n s).1 j.castSucc * x.1 + (block n s).2 j * x.2) +
        (block n r).2 j * ((block n s).1 j.succ * x.2)
      simp only [map_mul, block_mul_diag, block_mul_arrow]
      ring
    · change (block n (r * s)).1 j.succ * x.2 =
        (block n r).1 j.succ * ((block n s).1 j.succ * x.2)
      simp [map_mul, mul_assoc]
  smul_zero r := by
    apply Prod.ext
    · change (block n r).1 j.castSucc * 0 + (block n r).2 j * 0 = 0
      simp
    · change (block n r).1 j.succ * 0 = 0
      simp
  smul_add r x y := by
    apply Prod.ext
    · change (block n r).1 j.castSucc * (x.1 + y.1) + (block n r).2 j * (x.2 + y.2) = _
      change _ = ((block n r).1 j.castSucc * x.1 + (block n r).2 j * x.2) +
        ((block n r).1 j.castSucc * y.1 + (block n r).2 j * y.2)
      ring
    · change (block n r).1 j.succ * (x.2 + y.2) = _
      exact mul_add _ _ _
  zero_smul x := by
    apply Prod.ext
    · change (block n (0 : R)).1 j.castSucc * x.1 + (block n (0 : R)).2 j * x.2 = 0
      rw [map_zero]; change 0 * x.1 + 0 * x.2 = 0; simp
    · change (block n (0 : R)).1 j.succ * x.2 = 0
      rw [map_zero]; change 0 * x.2 = 0; simp
  add_smul r s x := by
    apply Prod.ext
    · change (block n (r + s)).1 j.castSucc * x.1 + (block n (r + s)).2 j * x.2 = _
      change _ = ((block n r).1 j.castSucc * x.1 + (block n r).2 j * x.2) +
        ((block n s).1 j.castSucc * x.1 + (block n s).2 j * x.2)
      simp only [map_add]
      change ((block n r).1 j.castSucc + (block n s).1 j.castSucc) * x.1 +
        ((block n r).2 j + (block n s).2 j) * x.2 = _
      ring
    · change (block n (r + s)).1 j.succ * x.2 = _
      simp only [map_add]
      exact add_mul _ _ _

@[simp] lemma edge_smul_fst (n j) (r : R) (x : Edge.{u} n j) :
    (r • x).1 = (block n r).1 j.castSucc * x.1 + (block n r).2 j * x.2 := rfl
@[simp] lemma edge_smul_snd (n j) (r : R) (x : Edge.{u} n j) :
    (r • x).2 = (block n r).1 j.succ * x.2 := rfl

lemma vertex_row (n : ℕ) (j : Fin n) (r : R.{u}) :
    vertex n j.castSucc * r = (block n r).1 j.castSucc • vertex n j.castSucc +
      (block n r).2 j • arrow n j := by
  classical
  apply ring_ext
  · simp only [map_add, map_mul, aug_smul, aug_vertex, aug_arrow,
      zero_mul, mul_zero, add_zero]
  · intro m
    simp only [map_add, map_mul, block_smul]
    by_cases hm : m = n
    · subst m
      apply Prod.ext
      · funext i
        change (block n (vertex n j.castSucc)).1 i * (block n r).1 i =
          (block n r).1 j.castSucc * (block n (vertex n j.castSucc)).1 i +
          (block n r).2 j * (block n (arrow n j)).1 i
        rw [vertex_diag, arrow_diag]
        by_cases hi : i = j.castSucc
        · subst i; simp
        · simp [Pi.single_apply, hi, Ne.symm hi]
      · funext k
        change (block n (vertex n j.castSucc)).1 k.castSucc * (block n r).2 k +
          (block n (vertex n j.castSucc)).2 k * (block n r).1 k.succ =
          ((block n r).1 j.castSucc * (block n (vertex n j.castSucc)).2 k +
            0 * (block n (vertex n j.castSucc)).1 k.succ) +
          ((block n r).2 j * (block n (arrow n j)).2 k + 0 * (block n (arrow n j)).1 k.succ)
        rw [vertex_diag, vertex_arrow, arrow_arrow, arrow_diag]
        by_cases hk : k = j
        · subst k; simp
        · have hc : k.castSucc ≠ j.castSucc := fun h => hk (Fin.castSucc_injective n h)
          simp [Pi.single_apply, hk, Ne.symm hk, hc, Ne.symm hc]
    · have hv : block m (vertex n j.castSucc) = 0 := block_put_ne hm _
      have ha : block m (arrow n j) = 0 := block_put_ne hm _
      rw [hv, ha, zero_mul, mul_zero, mul_zero, add_zero]

lemma arrow_row (n : ℕ) (j : Fin n) (r : R.{u}) :
    arrow n j * r = (block n r).1 j.succ • arrow n j := by
  classical
  apply ring_ext
  · simp only [map_mul, aug_smul, aug_arrow, zero_mul, mul_zero]
  · intro m
    simp only [map_mul, block_smul]
    by_cases hm : m = n
    · subst m
      apply Prod.ext
      · funext i
        change (block n (arrow n j)).1 i * (block n r).1 i =
          (block n r).1 j.succ * (block n (arrow n j)).1 i
        rw [arrow_diag, zero_mul, mul_zero]
      · funext k
        change (block n (arrow n j)).1 k.castSucc * (block n r).2 k +
          (block n (arrow n j)).2 k * (block n r).1 k.succ =
          (block n r).1 j.succ * (block n (arrow n j)).2 k +
            0 * (block n (arrow n j)).1 k.succ
        rw [arrow_diag, arrow_arrow, arrow_diag]
        by_cases hk : k = j
        · subst k; simp
        · simp [Pi.single_apply, hk, Ne.symm hk]
    · have ha : block m (arrow n j) = 0 := block_put_ne hm _
      rw [ha, zero_mul, mul_zero]

lemma last_row (n : ℕ) (r : R.{u}) :
    vertex n (Fin.last n) * r = (block n r).1 (Fin.last n) • vertex n (Fin.last n) := by
  classical
  apply ring_ext
  · simp only [map_mul, aug_smul, aug_vertex, zero_mul, mul_zero]
  · intro m
    simp only [map_mul, block_smul]
    by_cases hm : m = n
    · subst m
      apply Prod.ext
      · funext i
        change (block n (vertex n (Fin.last n))).1 i * (block n r).1 i =
          (block n r).1 (Fin.last n) * (block n (vertex n (Fin.last n))).1 i
        rw [vertex_diag]
        by_cases hi : i = Fin.last n
        · subst i; simp
        · simp [Pi.single_apply, hi, Ne.symm hi]
      · funext k
        change (block n (vertex n (Fin.last n))).1 k.castSucc * (block n r).2 k +
          (block n (vertex n (Fin.last n))).2 k * (block n r).1 k.succ =
          (block n r).1 (Fin.last n) * (block n (vertex n (Fin.last n))).2 k +
            0 * (block n (vertex n (Fin.last n))).1 k.succ
        rw [vertex_diag, vertex_arrow]
        have hk : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
        simp [Pi.single_apply, hk, Ne.symm hk]
    · have hv : block m (vertex n (Fin.last n)) = 0 := block_put_ne hm _
      rw [hv, zero_mul, mul_zero]

lemma edge_injective (n : ℕ) (j : Fin n) : Module.Injective R (Edge.{u} n j) := by
  classical
  apply Module.Baer.injective
  intro J g
  let q : J.restrictScalars K →ₗ[K] K :=
    { toFun x := (edgeEquiv n j (g ⟨x.val, x.property⟩)).1
      map_add' x y := by
        change (edgeEquiv n j (g (⟨x.val, x.property⟩ + ⟨y.val, y.property⟩))).1 = _
        rw [map_add]; rfl
      map_smul' c x := by
        change (edgeEquiv n j (g (scalar c • (⟨x.val, x.property⟩ : J)))).1 =
          c * ((edgeEquiv n j (g ⟨x.val, x.property⟩)).1)
        rw [g.map_smul]
        change c * ((edgeEquiv n j (g ⟨x.val, x.property⟩)).1) +
          0 * ((edgeEquiv n j (g ⟨x.val, x.property⟩)).2) = _
        simp only [zero_mul, add_zero] }
  obtain ⟨F, hF⟩ := q.exists_extend
  have hext (x : R) (hx : x ∈ J) : F x = (edgeEquiv n j (g ⟨x, hx⟩)).1 :=
    LinearMap.congr_fun hF ⟨x, hx⟩
  let H : R →ₗ[R] Edge n j :=
    { toFun r := (edgeEquiv n j).symm (F (vertex n j.castSucc * r), F (arrow n j * r))
      map_add' r s := by
        apply (edgeEquiv n j).injective
        apply Prod.ext <;> simp [mul_add, map_add]
      map_smul' s r := by
        apply (edgeEquiv n j).injective
        apply Prod.ext
        · change F (vertex n j.castSucc * (s * r)) =
            (block n s).1 j.castSucc * F (vertex n j.castSucc * r) +
            (block n s).2 j * F (arrow n j * r)
          rw [← mul_assoc, vertex_row, add_mul, smul_mul_assoc, smul_mul_assoc,
            map_add, map_smul, map_smul]
          rfl
        · change F (arrow n j * (s * r)) =
            (block n s).1 j.succ * F (arrow n j * r)
          rw [← mul_assoc, arrow_row, smul_mul_assoc, map_smul]
          rfl }
  refine ⟨H, fun x hx => ?_⟩
  apply (edgeEquiv n j).injective
  apply Prod.ext
  · change F (vertex n j.castSucc * x) = (edgeEquiv n j (g ⟨x, hx⟩)).1
    rw [hext (vertex n j.castSucc * x) (J.smul_mem (vertex n j.castSucc) hx)]
    change (edgeEquiv n j (g (vertex n j.castSucc • (⟨x, hx⟩ : J)))).1 = _
    rw [g.map_smul]
    change (block n (vertex n j.castSucc)).1 j.castSucc *
      (edgeEquiv n j (g ⟨x, hx⟩)).1 +
      (block n (vertex n j.castSucc)).2 j * (edgeEquiv n j (g ⟨x, hx⟩)).2 = _
    simp only [vertex_diag, vertex_arrow, Pi.single_eq_same, one_mul, zero_mul, add_zero]
  · change F (arrow n j * x) = (edgeEquiv n j (g ⟨x, hx⟩)).2
    rw [hext (arrow n j * x) (J.smul_mem (arrow n j) hx)]
    change (edgeEquiv n j (g (arrow n j • (⟨x, hx⟩ : J)))).1 = _
    rw [g.map_smul]
    change (block n (arrow n j)).1 j.castSucc *
      (edgeEquiv n j (g ⟨x, hx⟩)).1 +
      (block n (arrow n j)).2 j * (edgeEquiv n j (g ⟨x, hx⟩)).2 = _
    simp only [arrow_diag, arrow_arrow, Pi.single_eq_same, zero_mul, one_mul, zero_add]

lemma last_injective (n : ℕ) : Module.Injective R (Simple.{u} n (Fin.last n)) := by
  classical
  apply Module.Baer.injective
  intro J g
  let q : J.restrictScalars K →ₗ[K] K :=
    { toFun x := simpleEquiv n (Fin.last n) (g ⟨x.val, x.property⟩)
      map_add' x y := by
        change simpleEquiv n (Fin.last n)
          (g (⟨x.val, x.property⟩ + ⟨y.val, y.property⟩)) = _
        rw [map_add, map_add]
      map_smul' c x := by
        change simpleEquiv n (Fin.last n) (g (scalar c • (⟨x.val, x.property⟩ : J))) =
          c * simpleEquiv n (Fin.last n) (g ⟨x.val, x.property⟩)
        rw [map_smul]
        rfl }
  obtain ⟨F, hF⟩ := q.exists_extend
  have hext (x : R) (hx : x ∈ J) :
      F x = simpleEquiv n (Fin.last n) (g ⟨x, hx⟩) :=
    LinearMap.congr_fun hF ⟨x, hx⟩
  let H : R →ₗ[R] Simple n (Fin.last n) :=
    { toFun r := (simpleEquiv n (Fin.last n)).symm (F (vertex n (Fin.last n) * r))
      map_add' r s := by simp [mul_add, map_add]
      map_smul' s r := by
        apply (simpleEquiv n (Fin.last n)).injective
        change F (vertex n (Fin.last n) * (s * r)) =
          (block n s).1 (Fin.last n) * F (vertex n (Fin.last n) * r)
        rw [← mul_assoc, last_row, smul_mul_assoc, map_smul]
        rfl }
  refine ⟨H, fun x hx => ?_⟩
  apply (simpleEquiv n (Fin.last n)).injective
  change F (vertex n (Fin.last n) * x) = simpleEquiv n (Fin.last n) (g ⟨x, hx⟩)
  rw [hext (vertex n (Fin.last n) * x) (J.smul_mem (vertex n (Fin.last n)) hx)]
  change simpleEquiv n (Fin.last n) (g (vertex n (Fin.last n) • (⟨x, hx⟩ : J))) = _
  rw [g.map_smul]
  change (block n (vertex n (Fin.last n))).1 (Fin.last n) *
    simpleEquiv n (Fin.last n) (g ⟨x, hx⟩) = simpleEquiv n (Fin.last n) (g ⟨x, hx⟩)
  simp only [vertex_diag, Pi.single_eq_same, one_mul]

def inclusion (n : ℕ) (j : Fin n) : Simple.{u} n j.castSucc →ₗ[R] Edge n j where
  toFun x := (edgeEquiv n j).symm (simpleEquiv n j.castSucc x, 0)
  map_add' x y := by
    apply (edgeEquiv n j).injective
    apply Prod.ext
    · rfl
    · change (0 : K) = 0 + 0
      exact (zero_add 0).symm
  map_smul' r x := by
    apply (edgeEquiv n j).injective
    apply Prod.ext
    · change (block n r).1 j.castSucc * simpleEquiv n j.castSucc x =
        (block n r).1 j.castSucc * simpleEquiv n j.castSucc x + (block n r).2 j * 0
      simp
    · change 0 = (block n r).1 j.succ * 0
      simp

def projection (n : ℕ) (j : Fin n) : Edge.{u} n j →ₗ[R] Simple n j.succ where
  toFun x := (simpleEquiv n j.succ).symm (edgeEquiv n j x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inclusion_injective (n : ℕ) (j : Fin n) : Function.Injective (inclusion.{u} n j) :=
  fun _ _ h => (simpleEquiv n j.castSucc).injective
    (congrArg (fun x => (edgeEquiv n j x).1) h)

lemma simple_not_injective (n : ℕ) (j : Fin n) :
    ¬ Module.Injective R (Simple.{u} n j.castSucc) := by
  classical
  intro h
  obtain ⟨f, hf⟩ := h.out (inclusion n j) (inclusion_injective n j) (LinearMap.id)
  let x : Edge n j := (edgeEquiv n j).symm (0, 1)
  let y : Edge n j := (edgeEquiv n j).symm (1, 0)
  have h1 : f y = (1 : Simple n j.castSucc) := hf 1
  have ha : arrow n j • x = y := by
    apply (edgeEquiv n j).injective
    apply Prod.ext
    · change (block n (arrow n j)).1 j.castSucc * 0 +
        (block n (arrow n j)).2 j * 1 = (1 : K)
      simp only [arrow_diag, arrow_arrow, Pi.single_eq_same, zero_mul, one_mul, zero_add]
    · change (block n (arrow n j)).1 j.succ * 1 = (0 : K)
      simp only [arrow_diag, zero_mul]
  have hz : f y = 0 := by
    rw [← ha, map_smul]
    apply (simpleEquiv n j.castSucc).injective
    change (block n (arrow n j)).1 j.castSucc * simpleEquiv n j.castSucc (f x) = (0 : K)
    simp only [arrow_diag, zero_mul]
  exact (one_ne_zero : (1 : K) ≠ 0)
    (congrArg (simpleEquiv n j.castSucc) (h1.symm.trans hz))

def edgeComplex (n : ℕ) (j : Fin n) : ShortComplex (ModuleCat R) :=
  ShortComplex.moduleCatMk (inclusion.{u} n j) (projection n j) (by ext x; rfl)

lemma edge_exact (n : ℕ) (j : Fin n) : (edgeComplex.{u} n j).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro x
    constructor
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
    · rintro ⟨x, rfl⟩; rfl
  · exact inclusion_injective n j
  · intro x; exact ⟨(0, x), rfl⟩

lemma dimension_bridge (T : Type u) [Ring T] (d : ℕ) (X : Type u)
    [AddCommGroup X] [Module T X] :
    OMA.S_mo_7279.InjDimLE T d X ↔
      HasInjectiveDimensionLT (ModuleCat.of T X) (d + 1) := by
  induction d generalizing X with
  | zero =>
    exact (Module.injective_iff_injective_object T X).trans
      injective_iff_hasInjectiveDimensionLT_one
  | succ d ih =>
    constructor
    · rintro ⟨I, hI, mI, f, hf, hi, hq⟩
      letI := hI
      letI := mI
      let S := ModuleCat.shortComplexOfCompEqZero f f.range.mkQ
        f.exact_map_mkQ_range.linearMap_comp_eq_zero
      have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S
        f.exact_map_mkQ_range hf f.range.mkQ_surjective
      have hi' : CategoryTheory.Injective (ModuleCat.of T I) :=
        (Module.injective_iff_injective_object T I).mp hi
      exact (hs.hasInjectiveDimensionLT_X₃_iff d hi').mp ((ih _).mp hq)
    · intro h
      obtain ⟨P⟩ := EnoughInjectives.presentation (ModuleCat.of T X)
      let f := P.f.hom
      have hf : Function.Injective f := (ModuleCat.mono_iff_injective P.f).mp P.mono
      let S := ModuleCat.shortComplexOfCompEqZero f f.range.mkQ
        f.exact_map_mkQ_range.linearMap_comp_eq_zero
      have hs : S.ShortExact := ModuleCat.shortComplex_shortExact S
        f.exact_map_mkQ_range hf f.range.mkQ_surjective
      have hi : Module.Injective T P.J :=
        (Module.injective_iff_injective_object T P.J).mpr P.injective
      refine ⟨P.J, inferInstance, inferInstance, f, hf, hi, (ih _).mpr ?_⟩
      exact (hs.hasInjectiveDimensionLT_X₃_iff d P.injective).mpr h
lemma sum_injectives (N : ℕ → Type u) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R.{u} (N i)] (hi : ∀ i, Module.Injective R (N i)) :
    ∃ d, OMA.S_mo_7279.InjDimLE R d (DirectSum ℕ N) :=
  ⟨1, one_step _ (sum_fixed_injective N hi)⟩

lemma simple_upper (d n : ℕ) (i : Fin (n + 1)) (h : i.val + d = n) :
    HasInjectiveDimensionLT (ModuleCat.of R (Simple.{u} n i)) (d + 1) := by
  induction d generalizing i with
  | zero =>
    have hi : i = Fin.last n := Fin.ext (by simpa using h)
    subst i
    exact injective_iff_hasInjectiveDimensionLT_one.mp
      ((Module.injective_iff_injective_object _ _).mp (last_injective n))
  | succ d ih =>
    let j : Fin n := ⟨i.val, by omega⟩
    have hj : j.castSucc = i := Fin.ext rfl
    rw [← hj]
    have hnext := ih j.succ (by simp [j]; omega)
    have hinj := (Module.injective_iff_injective_object _ _).mp (edge_injective n j)
    exact ((edge_exact n j).hasInjectiveDimensionLT_X₃_iff d hinj).mp hnext

lemma simple_lower (d n : ℕ) (i : Fin (n + 1)) (h : i.val + d < n) :
    ¬ HasInjectiveDimensionLT (ModuleCat.of R (Simple.{u} n i)) (d + 1) := by
  induction d generalizing i with
  | zero =>
    intro hi
    let j : Fin n := ⟨i.val, by omega⟩
    have hj : j.castSucc = i := Fin.ext rfl
    apply simple_not_injective n j
    rw [hj]
    exact (Module.injective_iff_injective_object _ _).mpr
      (injective_iff_hasInjectiveDimensionLT_one.mpr hi)
  | succ d ih =>
    intro hi
    let j : Fin n := ⟨i.val, by omega⟩
    have hj : j.castSucc = i := Fin.ext rfl
    have hinj := (Module.injective_iff_injective_object _ _).mp (edge_injective n j)
    rw [← hj] at hi
    have hnext := ((edge_exact n j).hasInjectiveDimensionLT_X₃_iff d hinj).mpr
      (show HasInjectiveDimensionLT (ModuleCat.of R (Simple n j.castSucc)) (d + 2) by
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hi)
    exact ih j.succ (by simp [j]; omega) hnext

lemma simple_finite (n : ℕ) (i : Fin (n + 1)) :
    ∃ d, OMA.S_mo_7279.InjDimLE R d (Simple.{u} n i) := by
  refine ⟨n - i.val, (dimension_bridge _ _ _).mpr ?_⟩
  exact simple_upper _ _ _ (by omega)

def family (n : ℕ) := Simple.{u} (n + 1) 0
instance (n : ℕ) : AddCommGroup (family.{u} n) := inferInstanceAs (AddCommGroup (Simple (n+1) 0))
instance (n : ℕ) : Module R (family.{u} n) := inferInstanceAs (Module R (Simple (n+1) 0))

lemma family_unbounded (d : ℕ) :
    ¬ OMA.S_mo_7279.InjDimLE R d (DirectSum ℕ family.{u}) := by
  intro h
  letI := (dimension_bridge _ _ _).mp h
  let r : Retract (ModuleCat.of R (family d)) (ModuleCat.of R (DirectSum ℕ family)) :=
    { i := ModuleCat.ofHom (DirectSum.lof R ℕ family d)
      r := ModuleCat.ofHom (DirectSum.component R ℕ family d)
      retract := by ext x; simp }
  exact simple_lower d (d + 1) 0 (by simp) (r.hasInjectiveDimensionLT (d + 1))

end
end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_7279.main) := by
  classical
  intro h
  have hsum := (h OMA.Work.R).mp OMA.Work.sum_injectives
  obtain ⟨d, hd⟩ := hsum OMA.Work.family (fun n => OMA.Work.simple_finite (n + 1) 0)
  exact OMA.Work.family_unbounded d hd
