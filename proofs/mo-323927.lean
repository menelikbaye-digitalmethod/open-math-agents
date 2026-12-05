import OMAStatements.S_mo_323927

/-!
Represent a six-dimensional solvable algebra on four-variable polynomials. Two successive
commutator calculations prove faithfulness of the representation of its enveloping algebra.
-/
namespace OMA.MO323927
open Finset Function MvPolynomial
noncomputable section

private abbrev L := Fin 6 → ℂ
private def br (x y : L) : L :=
  let d (i j : Fin 6) := x i*y j-y i*x j
  ![0,d 0 1,20*d 0 2,21*d 0 3+d 1 2,22*d 0 4+d 1 3,23*d 0 5+d 1 4]

private instance lieL : LieRing L where
  __ := (inferInstance : AddCommGroup L)
  bracket := br
  add_lie x y z := by funext i; fin_cases i <;> simp [br] <;> ring
  lie_add x y z := by funext i; fin_cases i <;> simp [br] <;> ring
  lie_self x := by funext i; fin_cases i <;> simp [br]
  leibniz_lie x y z := by funext i; fin_cases i <;> simp [br] <;> ring

private instance lieAlg : LieAlgebra ℂ L where
  __ := (inferInstance : Module ℂ L)
  lie_smul c x y := by change br x (c • y) = c • br x y; funext i; fin_cases i <;> simp [br] <;> ring

private abbrev V := MvPolynomial (Fin 4) ℂ
private abbrev E := Module.End ℂ V
private abbrev U := UniversalEnvelopingAlgebra ℂ L
private instance : LieRing E := LieRing.ofAssociativeRing
private instance : LieRing U := LieRing.ofAssociativeRing

private def basisVec (i : Fin 6) : L := Pi.single i 1
private def gen (i : Fin 6) : U := UniversalEnvelopingAlgebra.ι ℂ (basisVec i)
private def vi (j : Fin 4) : Fin 6 := ⟨j.val+2,by omega⟩
private def us (j : Fin 4) := gen (vi j)
private def weight (j : Fin 4) : ℕ := 20+j.val
private def nextV : Fin 4 → V := ![X 1,X 2,X 3,0]
private def shift : Derivation ℂ V V := mkDerivation ℂ nextV
private def ht : Derivation ℂ V V := mkDerivation ℂ (fun j => (weight j : ℂ) • X j)

private theorem ht_shift (p : V) : ht (shift p) - shift (ht p) = shift p := by
  have e : ⁅ht,shift⁆ = shift := by
    apply derivation_ext
    intro j
    change ht (shift (X j)) - shift (ht (X j)) = shift (X j)
    fin_cases j <;> simp [ht,shift,nextV,weight,map_smul] <;> module
  exact congrArg (fun d : Derivation ℂ V V => d p) e

private def linpart (x : L) : V := C (x 2)*X 0 + C (x 3)*X 1 + C (x 4)*X 2 + C (x 5)*X 3
private def act (x : L) : E :=
  x 0 • ht.toLinearMap + x 1 • shift.toLinearMap + Algebra.lmul ℂ V (linpart x)

private theorem act_apply (x : L) (p : V) :
    act x p = C (x 0)*ht p + C (x 1)*shift p + linpart x*p := by
  change x 0 • ht p + x 1 • shift p + linpart x*p = _
  simp only [MvPolynomial.smul_eq_C_mul]

private def rep : L →ₗ⁅ℂ⁆ E where
  toFun := act
  map_add' x y := by apply LinearMap.ext; intro p; simp [act_apply,linpart,add_mul]; ring
  map_smul' c x := by
    apply LinearMap.ext
    intro p
    change act (c • x) p = c • act x p
    rw [MvPolynomial.smul_eq_C_mul]
    simp [act_apply,linpart]; ring
  map_lie' {x y} := by
    apply LinearMap.ext
    intro p
    change act (br x y) p = act x (act y p) - act y (act x p)
    have hh := ht_shift p
    simp only [act_apply,linpart, map_add, Derivation.leibniz, 
      smul_eq_mul, mul_zero, add_zero, zero_add]
    simp [br,ht,shift,nextV,weight,Algebra.smul_def,map_add,map_sub,map_mul] at hh ⊢
    have cc (n : ℕ) : (C (n:ℂ) : V) = n := map_natCast _ _
    simp only [show (C 20 : V) = 20 from cc 20, show (C 21 : V) = 21 from cc 21,
      show (C 22 : V) = 22 from cc 22,show (C 23 : V) = 23 from cc 23] at hh ⊢
    linear_combination -(C (x 0)*C (y 1)-C (y 0)*C (x 1))*hh

private def rho : U →ₐ[ℂ] E := UniversalEnvelopingAlgebra.lift ℂ rep
private theorem rho_gen (i : Fin 6) : rho (gen i) = act (basisVec i) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ rep _
private theorem rho_t : rho (gen 0) = ht.toLinearMap := by
  rw [rho_gen]; apply LinearMap.ext; intro p; simp [act_apply,linpart,basisVec,Pi.single_apply,Fin.ext_iff]
private theorem rho_n : rho (gen 1) = shift.toLinearMap := by
  rw [rho_gen]; apply LinearMap.ext; intro p; simp [act_apply,linpart,basisVec]
private theorem rho_v (i : Fin 4) : rho (us i) = Algebra.lmul ℂ V (X i) := by
  rw [us,rho_gen]; apply LinearMap.ext; intro p; fin_cases i <;> simp [vi,act_apply,linpart,basisVec,Pi.single_apply,Fin.ext_iff,Algebra.lmul]

private theorem trace_ad (x : L) : LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) = 87*x 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 6))]
  simp [Matrix.trace,LinearMap.toMatrix_apply,Fin.sum_univ_succ,LieAlgebra.ad_apply,
    show (fun y : L => ⁅x,y⁆) = br x from rfl,br,Pi.basisFun_apply] <;> ring

private theorem gen_comm (i j : Fin 6) :
    gen i * gen j - gen j * gen i = UniversalEnvelopingAlgebra.ι ℂ (br (basisVec i) (basisVec j)) :=
  ((UniversalEnvelopingAlgebra.ι ℂ (L:=L)).map_lie (basisVec i) (basisVec j)).symm

private theorem vv (i j : Fin 4) : us i * us j = us j * us i := by
  apply sub_eq_zero.mp
  rw [us,us,gen_comm]
  have e : br (basisVec (vi i)) (basisVec (vi j)) = 0 := by
    funext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [br,basisVec,vi,Pi.single_apply,Fin.ext_iff]
  rw [e,map_zero]

private theorem tv (i : Fin 4) : gen 0 * us i - us i * gen 0 = (weight i : ℂ) • us i := by
  rw [us,gen_comm,gen,← map_smul]
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> norm_num [weight,vi,br,basisVec,Pi.single_apply,Fin.ext_iff]

private theorem nv (i : Fin 4) : gen 1 * us i - us i * gen 1 = (![us 1,us 2,us 3,0] : Fin 4 → U) i := by
  rw [us,gen_comm]
  have e : br (basisVec 1) (basisVec (vi i)) =
      (![basisVec (vi 1),basisVec (vi 2),basisVec (vi 3),0] : Fin 4 → L) i := by
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [vi,br,basisVec,Pi.single_apply,Fin.ext_iff]
  rw [e]
  fin_cases i <;> simp [us,gen]

private theorem tn : gen 0 * gen 1 - gen 1 * gen 0 = gen 1 := by
  rw [gen_comm]
  congr 1
  funext j
  fin_cases j <;> norm_num [br,basisVec,Pi.single_apply,Fin.ext_iff]


section Tower
variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

private def fall (x : A) (c : ℂ) : ℕ → A
  | 0 => 1
  | n+1 => x*fall x c n - ((n:ℂ)*c) • fall x c n

private def delta (y : A) : A →ₗ[ℂ] A := LinearMap.mulRight ℂ y - LinearMap.mulLeft ℂ y
private theorem delta_apply (y p : A) : delta y p = p*y-y*p := rfl
private theorem delta_mul (y p q : A) : delta y (p*q) = p*delta y q + delta y p*q := by
  simp only [delta_apply]; noncomm_ring

private theorem map_fall (ρ : A →ₐ[ℂ] B) (x : A) (c : ℂ) (n : ℕ) :
    ρ (fall x c n) = fall (ρ x) c n := by
  induction n with
  | zero => simp [fall]
  | succ n ih => simp [fall,ih]

private theorem delta_fall (x y r : B) (c : ℂ) (hxy : delta y x = r)
    (hxr : x*r = r*x+c • r) (n : ℕ) :
    delta y (fall x c (n+1)) = (n+1:ℂ) • (r*fall x c n) := by
  induction n with
  | zero => simpa [fall,delta_apply] using hxy
  | succ n ih =>
    rw [fall, map_sub, map_smul, delta_mul,hxy,ih]
    simp only [fall, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hxr, add_mul,
      Nat.cast_succ,smul_add,smul_sub,smul_smul]
    module

private def termMap (S : Subalgebra ℂ A) (x : A) (c : ℂ) (n : ℕ) : S →ₗ[ℂ] A :=
  (LinearMap.mulRight ℂ (fall x c n)).comp S.val.toLinearMap
private def expand (S : Subalgebra ℂ A) (x : A) (c : ℂ) : (ℕ →₀ S) →ₗ[ℂ] A :=
  Finsupp.lsum ℂ (termMap S x c)

private theorem term_in (S : Subalgebra ℂ A) (x : A) (c : ℂ) (a : S) (n : ℕ) :
    (a:A)*fall x c n ∈ LinearMap.range (expand S x c) := by
  exact ⟨Finsupp.single n a, by simp [expand,termMap]⟩

private def stabilize (J : Submodule ℂ A) : Subalgebra ℂ A where
  carrier := {a | ∀ z ∈ J, a*z ∈ J}
  algebraMap_mem' c z hz := by simpa [Algebra.smul_def] using J.smul_mem c hz
  add_mem' {a b} ha hb z hz := by rw [add_mul]; exact J.add_mem (ha z hz) (hb z hz)
  mul_mem' {a b} ha hb z hz := by rw [mul_assoc]; exact ha _ (hb z hz)

private def tower (S : Subalgebra ℂ A) (x : A) := Algebra.adjoin ℂ ((S : Set A) ∪ {x})

private theorem normal (S : Subalgebra ℂ A) (x : A) (c : ℂ)
    (hx : ∀ a ∈ S, x*a-a*x ∈ S) {z : A} (hz : z ∈ tower S x) :
    ∃ (n : ℕ) (a : ℕ → S), z = ∑ k ∈ range n, (a k : A)*fall x c k := by
  classical
  let J := LinearMap.range (expand S x c)
  have ind (b : A) (h : ∀ (a : S) (k : ℕ), b*((a:A)*fall x c k) ∈ J) : b ∈ stabilize J := by
    rintro _ ⟨f,rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp [J]
    | add f g hf hg => rw [map_add,mul_add]; exact J.add_mem hf hg
    | single k a => simpa [expand,termMap] using h a k
  have hs : tower S x ≤ stabilize J := by
    apply Algebra.adjoin_le
    rintro b (hb | hb)
    · apply ind
      intro a k
      rw [← mul_assoc]
      exact term_in S x c (⟨b,hb⟩*a) k
    · have hbx : b=x := hb
      subst b
      apply ind
      intro a k
      let d : S := ⟨x*a-a*x,hx a a.2⟩
      have he : x*((a:A)*fall x c k) = (d:A)*fall x c k +
          (a:A)*fall x c (k+1) + ((k:ℂ)*c) • ((a:A)*fall x c k) := by
        simp only [d,fall,sub_mul,mul_sub,mul_smul_comm,mul_assoc]
        abel
      rw [he]
      exact J.add_mem (J.add_mem (term_in _ _ _ _ _) (term_in _ _ _ _ _)) (J.smul_mem _ (term_in _ _ _ _ _))
  have h1 : (1:A) ∈ J := by simpa only [J,fall,Subalgebra.coe_one,mul_one] using term_in S x c 1 0
  have hz' : z ∈ J := by simpa using (hs hz : ∀ a ∈ J, z*a ∈ J) 1 h1
  obtain ⟨f,hf⟩ := hz'
  obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range f.support
  refine ⟨n,f,hf.symm.trans ?_⟩
  exact Finsupp.sum_of_support_subset f hn _ (fun _ _ => by simp [termMap])

private theorem independent (ρ : A →ₐ[ℂ] B) (S : Subalgebra ℂ A) (x : A) (c : ℂ)
    (y r : B) (hy : ∀ a : S, delta y (ρ a) = 0) (hr : ∀ a : S, ρ a*r = r*ρ a)
    (hxy : delta y (ρ x) = r) (hxr : ρ x*r = r*ρ x+c • r)
    (hc : ∀ b, r*b=0 → b=0) (hS : ∀ a : S, ρ a = 0 → a = 0)
    (N : ℕ) (a : ℕ → S) (h : ∑ k ∈ range N, ρ (a k)*fall (ρ x) c k = 0) :
    ∀ k < N, a k = 0 := by
  induction N generalizing a with
  | zero => simp
  | succ n ih =>
    let a' (k : ℕ) : S := (k+1:ℂ) • a (k+1)
    have hd (k : ℕ) : delta y (ρ (a (k+1))*fall (ρ x) c (k+1)) =
        r*(ρ (a' k)*fall (ρ x) c k) := by
      rw [delta_mul,hy,zero_mul,add_zero,delta_fall _ _ _ _ hxy hxr]
      simp only [a',SetLike.val_smul,map_smul,smul_mul_assoc,mul_smul_comm,← mul_assoc,hr]
    have he' : ∑ k ∈ range n, r*(ρ (a' k)*fall (ρ x) c k) = 0 := by
      simp_rw [← hd]
      have h0 : delta y (ρ (a 0)*fall (ρ x) c 0) = 0 := by simpa [fall] using hy (a 0)
      have hh := congrArg (delta y) h
      rw [map_sum,map_zero,Finset.sum_range_succ',h0,add_zero] at hh
      exact hh
    rw [← Finset.mul_sum] at he'
    have htail (k : ℕ) (hk : k < n) : a (k+1)=0 := by
      have ha := ih a' (hc _ he') k hk
      exact (smul_eq_zero.mp ha).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)
    have hzero : a 0 = 0 := by
      apply hS
      rw [Finset.sum_range_succ'] at h
      have hh : ∑ k ∈ range n, ρ (a (k+1))*fall (ρ x) c (k+1) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp [htail k (mem_range.mp hk)])
      rw [hh,zero_add] at h
      simpa [fall] using h
    intro k hk
    cases k with
    | zero => exact hzero
    | succ k => exact htail k (by omega)

private theorem tower_faithful (ρ : A →ₐ[ℂ] B) (S : Subalgebra ℂ A) (x : A) (c : ℂ)
    (hx : ∀ a ∈ S, x*a-a*x ∈ S)
    (y r : B) (hy : ∀ a : S, delta y (ρ a) = 0) (hr : ∀ a : S, ρ a*r = r*ρ a)
    (hxy : delta y (ρ x) = r) (hxr : ρ x*r = r*ρ x+c • r)
    (hc : ∀ b, r*b=0 → b=0) (hS : ∀ a ∈ S, ρ a = 0 → a = 0) :
    ∀ z ∈ tower S x, ρ z = 0 → z = 0 := by
  intro z hz he
  obtain ⟨n,a,rfl⟩ := normal S x c hx hz
  simp only [map_sum,map_mul,map_fall] at he
  have h := independent ρ S x c y r hy hr hxy hxr hc
    (fun b hb => Subtype.ext (hS b b.2 hb)) n a he
  exact Finset.sum_eq_zero (fun k hk => by simp [h k (mem_range.mp hk)])
end Tower


private def base : Subalgebra ℂ U := Algebra.adjoin ℂ (Set.range us)
private theorem vmem (i : Fin 4) : us i ∈ base := Algebra.subset_adjoin ⟨i,rfl⟩
open scoped IsMulCommutative
private instance : IsMulCommutative base := Algebra.isMulCommutative_adjoin ℂ
  (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩; exact vv i j)
private def poly : V →ₐ[ℂ] U := base.val.comp (MvPolynomial.aeval (fun i => (⟨us i,vmem i⟩ : base)))
private theorem poly_X (i : Fin 4) : poly (X i) = us i := by simp [poly]
private theorem base_poly {a : U} (ha : a ∈ base) : ∃ p : V, poly p = a := by
  apply (show base ≤ poly.range from Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩; exact ⟨X i,poly_X i⟩)) ha
private theorem rho_poly : rho.comp poly = Algebra.lmul ℂ V :=
  MvPolynomial.algHom_ext (fun i => by simp [poly_X,rho_v])
private theorem base_faithful (a : U) (ha : a ∈ base) (h : rho a = 0) : a = 0 := by
  obtain ⟨p,rfl⟩ := base_poly ha
  change rho.comp poly p = 0 at h
  rw [rho_poly] at h
  have hp := congrArg (fun v : E => v 1) h
  change p*1 = 0 at hp
  simp at hp
  simp [hp]

private theorem comm_base {a : U} (ha : a ∈ base) (i : Fin 4) :
    Commute a (us i) :=
  congrArg (fun v : base => (v:U)) (mul_comm (⟨a,ha⟩ : base) ⟨us i,vmem i⟩)

private theorem baseChange {x : U} {s : Set U} {D : Subalgebra ℂ U}
    (hs : Algebra.adjoin ℂ s ≤ D)
    (hx : ∀ z ∈ s, x*z-z*x ∈ D) : ∀ z ∈ Algebra.adjoin ℂ s, x*z-z*x ∈ D := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z h => exact hx z h
  | algebraMap r => rw [← Algebra.commutes,sub_self]; exact D.zero_mem
  | add a b _ _ ha hb =>
    convert D.add_mem ha hb using 1
    noncomm_ring
  | mul a b h₁ h₂ ha hb =>
    convert D.add_mem (D.mul_mem (hs h₁) hb) (D.mul_mem ha (hs h₂)) using 1
    noncomm_ring

private def low := tower base (gen 1)
private def allU := tower low (gen 0)
private theorem sub_tower (S : Subalgebra ℂ U) (x : U) : S ≤ tower S x :=
  fun _ ha => Algebra.subset_adjoin (Or.inl ha)
private theorem mem_tower (S : Subalgebra ℂ U) (x : U) : x ∈ tower S x :=
  Algebra.subset_adjoin (Or.inr rfl)

private theorem normal_n : ∀ a ∈ base, gen 1*a-a*gen 1 ∈ base := by
  apply baseChange le_rfl
  rintro _ ⟨i,rfl⟩
  rw [nv]
  fin_cases i <;> first | exact vmem _ | exact base.zero_mem
private theorem normal_t0 : ∀ a ∈ base, gen 0*a-a*gen 0 ∈ base := by
  apply baseChange le_rfl
  rintro _ ⟨i,rfl⟩
  rw [tv]
  exact base.smul_mem (vmem _) _
private theorem normal_t : ∀ a ∈ low, gen 0*a-a*gen 0 ∈ low := by
  apply baseChange le_rfl
  rintro a (ha|ha)
  · exact sub_tower _ _ (normal_t0 a ha)
  · rw [show a=gen 1 from ha,tn]; exact mem_tower _ _

private theorem all_mem (z : U) : z ∈ allU := by
  have hg (i : Fin 6) : gen i ∈ allU := by
    fin_cases i
    · exact mem_tower _ _
    · exact sub_tower _ _ (mem_tower _ _)
    · exact sub_tower _ _ (sub_tower _ _ (vmem 0))
    · exact sub_tower _ _ (sub_tower _ _ (vmem 1))
    · exact sub_tower _ _ (sub_tower _ _ (vmem 2))
    · exact sub_tower _ _ (sub_tower _ _ (vmem 3))
  have hι (x : L) : UniversalEnvelopingAlgebra.ι ℂ x ∈ allU := by
    have he : x = ∑ i : Fin 6, x i • basisVec i := by
      funext j
      simp [basisVec,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,Finset.sum_ite_eq']
    rw [he,map_sum]
    exact allU.sum_mem (fun i _ => by rw [map_smul]; exact allU.smul_mem (hg i) _)
  obtain ⟨w,rfl⟩ : ∃ w, UniversalEnvelopingAlgebra.mkAlgHom ℂ L w = z :=
    (UniversalEnvelopingAlgebra.ringCon ℂ L).mkₐ_surjective z
  induction w using TensorAlgebra.induction with
  | algebraMap r => simpa using allU.algebraMap_mem r
  | add a b ha hb => simpa using allU.add_mem ha hb
  | mul a b ha hb => simpa using allU.mul_mem ha hb
  | ι x => exact hι x

private theorem comm_last {a : U} (ha : a ∈ low) : Commute a (us 3) := by
  induction ha using Algebra.adjoin_induction with
  | mem a h =>
    rcases h with h|h
    · exact comm_base h _
    · rw [show a = gen 1 from h]
      exact sub_eq_zero.mp (nv 3)
  | algebraMap r => exact Algebra.commutes r _
  | add a b _ _ ha hb => exact ha.add_left hb
  | mul a b _ _ ha hb => exact ha.mul_left hb

private theorem mul_v_inj (a : E) (h : rho (us 3)*a = 0) : a = 0 := by
  apply LinearMap.ext
  intro p
  rw [rho_v] at h
  have he := congrArg (fun z : E => z p) h
  change X (3 : Fin 4)*a p = 0 at he
  exact (mul_eq_zero.mp he).resolve_left (X_ne_zero _)

private theorem low_faithful : ∀ a ∈ low, rho a = 0 → a = 0 := by
  apply tower_faithful rho base (gen 1) 0 normal_n (rho (us 2)) (rho (us 3))
  · intro a; exact sub_eq_zero.mpr ((comm_base a.2 2).map rho).eq
  · intro a; exact ((comm_base a.2 3).map rho).eq
  · have he := congrArg rho (nv 2)
    change rho (gen 1*us 2 - us 2*gen 1) = rho (us 3) at he
    simpa only [delta_apply,map_sub,map_mul] using he
  · simp only [zero_smul,add_zero]
    have he := congrArg rho (nv 3)
    change rho (gen 1*us 3 - us 3*gen 1) = rho 0 at he
    apply sub_eq_zero.mp
    simpa only [map_sub,map_mul,map_zero] using he
  · exact mul_v_inj
  · exact base_faithful

private theorem faithful (a : U) (ha : rho a = 0) : a = 0 := by
  have hcomm : rho (gen 0)*rho (us 3) - rho (us 3)*rho (gen 0) = (23:ℂ) • rho (us 3) := by
    have he := congrArg rho (tv 3)
    simpa [weight] using he
  apply tower_faithful rho low (gen 0) 23 normal_t (rho (us 3)) ((23:ℂ) • rho (us 3))
    _ _ hcomm _ _ low_faithful a (all_mem a) ha
  · intro a; exact sub_eq_zero.mpr ((comm_last a.2).map rho).eq
  · intro a; rw [mul_smul_comm,smul_mul_assoc,((comm_last a.2).map rho).eq]
  · rw [mul_smul_comm,smul_mul_assoc,← smul_add,add_comm (rho (us 3)*rho (gen 0)),← eq_add_of_sub_eq hcomm]
  · intro b hb
    rw [smul_mul_assoc] at hb
    exact mul_v_inj b ((smul_eq_zero.mp hb).resolve_left (by norm_num))


private abbrev Exp := Fin 4 →₀ ℕ
private def mon (a b c d : ℕ) : Exp := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
private theorem m0 (a b c d : ℕ) : mon a b c d 0 = a := rfl
private theorem m1 (a b c d : ℕ) : mon a b c d 1 = b := rfl
private theorem m2 (a b c d : ℕ) : mon a b c d 2 = c := rfl
private theorem m3 (a b c d : ℕ) : mon a b c d 3 = d := rfl
private theorem exp_eta (m : Exp) : mon (m 0) (m 1) (m 2) (m 3) = m := by
  ext i; fin_cases i <;> rfl

private theorem shift_formula (p : V) :
    shift p = X 1*pderiv 0 p + X 2*pderiv 1 p + X 3*pderiv 2 p := by
  have e : shift = (X 1 : V) • (pderiv 0 : Derivation ℂ V V) + (X 2 : V) • (pderiv 1 : Derivation ℂ V V) + (X 3 : V) • (pderiv 2 : Derivation ℂ V V) := by
    apply derivation_ext
    intro i
    fin_cases i <;> simp [shift,nextV,Pi.single_apply,Fin.ext_iff]
  exact congrArg (fun d : Derivation ℂ V V => d p) e

private theorem weight_formula (p : V) :
    ht p = (20:ℂ) • (X 0*pderiv 0 p) + (21:ℂ) • (X 1*pderiv 1 p) +
      (22:ℂ) • (X 2*pderiv 2 p) + (23:ℂ) • (X 3*pderiv 3 p) := by
  have e : ht = (20:ℂ) • ((X 0 : V) • (pderiv 0 : Derivation ℂ V V)) + (21:ℂ) • ((X 1 : V) • (pderiv 1 : Derivation ℂ V V)) +
      (22:ℂ) • ((X 2 : V) • (pderiv 2 : Derivation ℂ V V)) + (23:ℂ) • ((X 3 : V) • (pderiv 3 : Derivation ℂ V V)) := by
    apply derivation_ext
    intro i
    fin_cases i <;> norm_num [ht,weight,Pi.single_apply,Fin.ext_iff]
  exact congrArg (fun d : Derivation ℂ V V => d p) e

private theorem euler_coeff (p : V) (m : Exp) (i : Fin 4) :
    coeff m (X i*pderiv i p) = (m i:ℂ)*coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,mul_add,coeff_add,hp,hq]
  | monomial d r =>
    rw [X_mul_pderiv_monomial,coeff_smul]
    by_cases h : d=m
    · subst d; simp [nsmul_eq_mul]
    · simp [coeff_monomial,h]

private theorem possible (p : V) (he : ht p = (87:ℂ) • p) {m : Exp} (hc : coeff m p ≠ 0) :
    m = mon 0 1 3 0 ∨ m = mon 0 2 1 1 ∨ m = mon 1 0 2 1 ∨ m = mon 1 1 0 2 := by
  have hh := congrArg (coeff m) he
  rw [weight_formula] at hh
  simp only [coeff_add,coeff_smul,euler_coeff,smul_eq_mul] at hh
  have wz : (20*(m 0:ℂ)+21*(m 1:ℂ)+22*(m 2:ℂ)+23*(m 3:ℂ)-87)*coeff m p=0 := by
    linear_combination hh
  have h := (mul_eq_zero.mp wz).resolve_right hc
  have hn : 20*m 0 + 21*m 1 + 22*m 2 + 23*m 3 = 87 := by
    exact_mod_cast sub_eq_zero.mp h
  have ht : m 0+m 1+m 2+m 3=4 := by omega
  have hm : (m 0=0 ∧ m 1=1 ∧ m 2=3 ∧ m 3=0) ∨ (m 0=0 ∧ m 1=2 ∧ m 2=1 ∧ m 3=1) ∨
      (m 0=1 ∧ m 1=0 ∧ m 2=2 ∧ m 3=1) ∨ (m 0=1 ∧ m 1=1 ∧ m 2=0 ∧ m 3=2) := by omega
  rcases hm with h|h|h|h <;> rw [← exp_eta m,h.1,h.2.1,h.2.2.1,h.2.2.2] <;> tauto

private theorem tr0 (a b c d : ℕ) :
    mon a b c d - Finsupp.single (1:Fin 4) 1 + Finsupp.single 0 1 =
      mon (a+1) (b-1) c d := by
  ext j
  fin_cases j <;> simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply] <;> norm_num [Fin.ext_iff] <;> rfl

private theorem tr1 (a b c d : ℕ) :
    mon a b c d - Finsupp.single (2:Fin 4) 1 + Finsupp.single 1 1 =
      mon a (b+1) (c-1) d := by
  ext j
  fin_cases j <;> simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply] <;> norm_num [Fin.ext_iff] <;> rfl

private theorem tr2 (a b c d : ℕ) :
    mon a b c d - Finsupp.single (3:Fin 4) 1 + Finsupp.single 2 1 =
      mon a b (c+1) (d-1) := by
  ext j
  fin_cases j <;> simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply] <;> norm_num [Fin.ext_iff] <;> rfl

private theorem no_eigen (p : V) (he : ht p = (87:ℂ) • p) (hd : shift p = 0) : p=0 := by
  classical
  have row (a b c d : ℕ) := congrArg (coeff (mon a b c d)) hd
  simp only [shift_formula,coeff_add,coeff_X_mul',Finsupp.mem_support_iff,coeff_pderiv,
    tr0,tr1,tr2,m0,m1,m2,m3,coeff_zero,Finsupp.tsub_apply,Finsupp.single_apply] at row
  have h1 := row 0 0 4 0
  have h2 := row 0 1 2 1
  have h3 := row 0 2 0 2
  have h4 := row 1 0 1 2
  norm_num [Fin.ext_iff] at h1 h2 h3 h4
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  by_contra h
  rcases possible p he h with rfl|rfl|rfl|rfl <;> apply h
  · exact h1
  · linear_combination (2*h2-6*h1+h3-h4)/5
  · linear_combination (h2-3*h1-2*h3+2*h4)/5
  · linear_combination (4*h3-2*h2+6*h1+h4)/5


private theorem finish_e (e : U) (h : ∀ x : L, UniversalEnvelopingAlgebra.ι ℂ x*e -
    e*UniversalEnvelopingAlgebra.ι ℂ x = LinearMap.trace ℂ L (LieAlgebra.ad ℂ L x) • e) : e=0 := by
  let T := rho e
  let p := T 1
  have eqn (i : Fin 6) : rho (gen i)*T-T*rho (gen i) = (87*basisVec i 0) • T := by
    have hh := congrArg rho (h (basisVec i))
    simpa only [map_sub,map_mul,map_smul,trace_ad,gen,T] using hh
  have hv (i : Fin 4) : Algebra.lmul ℂ V (X i)*T = T*Algebra.lmul ℂ V (X i) := by
    apply sub_eq_zero.mp
    have hh := eqn (vi i)
    rw [← us,rho_v] at hh
    have h0 : basisVec (vi i) 0 = 0 := Pi.single_eq_of_ne (by intro e; have := congrArg Fin.val e; dsimp [vi] at this; omega) _
    simpa only [h0,mul_zero,zero_smul] using hh
  have mulform (v : V) : T v = v*p := by
    induction v using MvPolynomial.induction_on with
    | C r =>
      rw [C_eq_smul_one,map_smul,smul_mul_assoc,one_mul]
    | add v w hv hw => simp [hv,hw,add_mul]
    | mul_X v i ih =>
      have hh := congrArg (fun z : E => z v) (hv i)
      change X i*T v=T (X i*v) at hh
      rw [mul_comm v,← hh,ih,mul_assoc]
  have he : ht p=(87:ℂ) • p := by
    have hh := eqn 0
    rw [rho_t] at hh
    have hz := congrArg (fun z : E => z 1) hh
    change ht p - T (ht 1) = (87*basisVec 0 0) • p at hz
    simpa [basisVec] using hz
  have hd : shift p=0 := by
    have hh := eqn 1
    rw [rho_n] at hh
    have hz := congrArg (fun z : E => z 1) hh
    change shift p - T (shift 1) = (87*basisVec 1 0) • p at hz
    simpa [basisVec,Pi.single_apply,Fin.ext_iff] using hz
  apply faithful
  apply LinearMap.ext
  intro z
  simpa [no_eigen p he hd] using mulform z

end
end OMA.MO323927

open OMA.MO323927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323927.main) := by
  intro h
  obtain ⟨e,he,hh⟩ := h L
  exact he (finish_e e hh)
