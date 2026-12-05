import OMAStatements.S_mo_377176

namespace OMA.Mo377176

open OMA.S_mo_377176
open scoped Topology

abbrev A := Multiplicative ℕ

def H := (A × A) × ℝ

instance : TopologicalSpace H :=
  inferInstanceAs (TopologicalSpace ((A × A) × ℝ))

def base (x : H) : A × A := Prod.fst x

def height (x : H) : ℝ := Prod.snd x

def point (q : A × A) (z : ℝ) : H := (q, z)

noncomputable def twist (q r : A × A) : ℝ :=
  (q.1.toAdd : ℝ) * (r.2.toAdd : ℝ)

noncomputable def product (x y : H) : H :=
  point (base x * base y) (height x + height y + twist (base x) (base y))

noncomputable instance : Monoid H where
  one := point 1 0
  mul := product
  one_mul x := by
    change point (1 * base x) (0 + height x + twist 1 (base x)) = x
    simp only [twist, Prod.fst_one, toAdd_one, Nat.cast_zero, one_mul, zero_add,
      zero_mul, add_zero]
    rfl
  mul_one x := by
    change point (base x * 1) (height x + 0 + twist (base x) 1) = x
    simp only [twist, Prod.snd_one, toAdd_one, Nat.cast_zero, mul_one, add_zero, mul_zero]
    rfl
  mul_assoc x y z := by
    change
      point ((base x * base y) * base z)
        (height x + height y + twist (base x) (base y) + height z +
          twist (base x * base y) (base z)) =
      point (base x * (base y * base z))
        (height x + (height y + height z + twist (base y) (base z)) +
          twist (base x) (base y * base z))
    rw [mul_assoc]
    congr 1
    simp only [twist, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Nat.cast_add]
    ring

theorem continuous_base : Continuous base := continuous_fst

theorem continuous_height : Continuous height := continuous_snd

instance : ContinuousMul H where
  continuous_mul := by
    change Continuous ((fun xy =>
      (base xy.1 * base xy.2, height xy.1 + height xy.2 +
        ((base xy.1).1.toAdd : ℝ) * ((base xy.2).2.toAdd : ℝ))) : H × H → (A × A) × ℝ)
    have hc : Continuous (fun a : A => (a.toAdd : ℝ)) := continuous_of_discreteTopology
    exact ((continuous_base.comp continuous_fst).mul (continuous_base.comp continuous_snd)).prodMk
      (((continuous_height.comp continuous_fst).add (continuous_height.comp continuous_snd)).add
        ((hc.comp ((continuous_base.comp continuous_fst).fst)).mul
          (hc.comp ((continuous_base.comp continuous_snd).snd))))

noncomputable def projection : H →ₜ* (A × A) where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_base

theorem projection_acyclic : AcyclicFibration projection := by
  intro n u v h
  have hi : Topology.IsClosedEmbedding (inclusion n) := by
    apply Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal
    exact Metric.isClosed_sphere.isClosedEmbedding_subtypeVal
  obtain ⟨g, hg⟩ := (ContinuousMap.mk height continuous_height |>.comp u).exists_extension' hi
  let l : C(Disk n, H) := ⟨fun d => point (v d) (g d), v.continuous.prodMk g.continuous⟩
  refine ⟨l, ?_, rfl⟩
  apply ContinuousMap.ext
  intro b
  have hb := congrArg (fun f : C(Boundary n, A × A) => f b) h
  have hz := congrFun hg b
  change point (v (inclusion n b)) (g (inclusion n b)) = u b
  change base (u b) = v (inclusion n b) at hb
  change g (inclusion n b) = height (u b) at hz
  rw [← hb, hz]
  rfl

theorem acyclic_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Monoid X] [Monoid Y] (p : X →ₜ* Y) (hp : AcyclicFibration p) :
    Function.Surjective p := by
  intro y
  have empty (b : Boundary 0) : False := by
    have hb : b.val = 0 := Subsingleton.elim _ _
    have hd := Metric.mem_sphere.mp b.property
    rw [hb, dist_self] at hd
    norm_num at hd
  obtain ⟨l, _, hl⟩ := hp 0 (ContinuousMap.const _ 1) (ContinuousMap.const _ y)
    (ContinuousMap.ext fun b => (empty b).elim)
  let o : Disk 0 := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
  exact ⟨l o, congrArg (fun f : C(Disk 0, Y) => f o) hl⟩

theorem cofibrant_A : Cofibrant A := by
  intro X Y _ _ _ _ _ _ p hp u v _
  let gen : A := Multiplicative.ofAdd 1
  obtain ⟨a, ha⟩ := acyclic_surjective p hp (v gen)
  let l : A →ₜ* X :=
    { toFun := fun n => a ^ n.toAdd
      map_one' := pow_zero a
      map_mul' := fun m n => pow_add a m.toAdd n.toAdd
      continuous_toFun := continuous_of_discreteTopology }
  refine ⟨l, ?_, ?_⟩
  · apply ContinuousMonoidHom.ext
    intro x
    rw [Subsingleton.elim x 1, map_one, map_one]
  · apply ContinuousMonoidHom.ext
    intro n
    have hgen : gen ^ n.toAdd = n := by
      apply Multiplicative.toAdd.injective
      simp [gen, toAdd_pow]
    change p (a ^ n.toAdd) = v n
    rw [map_pow, ha, ← map_pow, hgen]

noncomputable def side : (PUnit × A) →ₜ* H where
  toFun x := point (1, x.2) 0
  map_one' := rfl
  map_mul' x y := by
    change point (1, x.2 * y.2) 0 =
      point (1 * 1, x.2 * y.2) (0 + 0 + twist (1, x.2) (1, y.2))
    simp [twist]
  continuous_toFun := continuous_of_discreteTopology

end OMA.Mo377176

open OMA.S_mo_377176 OMA.Mo377176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377176.main) := by
  intro claim
  let i : PUnit →ₜ* A := 1
  let j := i.prodMap (ContinuousMonoidHom.id A)
  have hc : Cofibration j := claim PUnit A A i cofibrant_A cofibrant_A
  have square : projection.comp side = (ContinuousMonoidHom.id (A × A)).comp j := rfl
  obtain ⟨l, _, hl⟩ :=
    hc H (A × A) projection projection_acyclic side (ContinuousMonoidHom.id _) square
  let gen : A := Multiplicative.ofAdd 1
  let x : H := l (gen, 1)
  let y : H := l (1, gen)
  have hx : base x = (gen, 1) := congrArg (fun f : (A × A) →ₜ* (A × A) => f (gen, 1)) hl
  have hy : base y = (1, gen) := congrArg (fun f : (A × A) →ₜ* (A × A) => f (1, gen)) hl
  have hxy : x * y = y * x := by
    change l (gen, 1) * l (1, gen) = l (1, gen) * l (gen, 1)
    rw [← map_mul, ← map_mul, mul_comm]
  have h := congrArg height hxy
  change height x + height y + twist (base x) (base y) =
    height y + height x + twist (base y) (base x) at h
  rw [hx, hy] at h
  norm_num [twist, gen] at h
  linarith
