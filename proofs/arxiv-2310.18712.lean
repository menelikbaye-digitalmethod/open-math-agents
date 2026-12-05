import OMAStatements.S_arxiv_2310_18712

open OMA.S_arxiv_2310_18712

namespace AtomicCounterexample

abbrev E := ℕ × ℕ × ℤ × ℤ

def allowed (v : E) : Prop :=
  v.2.1 ≤ v.1 ∧
    (v.1 = 0 → v.2.2.1 = 0 ∧ 0 ≤ v.2.2.2) ∧
    (v.1 = 1 → -|v.2.2.1| ≤ v.2.2.2)

def exponents : AddSubmonoid E where
  carrier := {v | allowed v}
  zero_mem' := by simp [allowed]
  add_mem' := by
    rintro ⟨n,j,s,t⟩ ⟨m,i,u,v⟩ ⟨hj,h0,h1⟩ ⟨hi,g0,g1⟩
    change j + i ≤ n + m ∧ (_ → s + u = 0 ∧ 0 ≤ t + v) ∧ (_ → -|s+u| ≤ t+v)
    change (n = 0 → s = 0 ∧ 0 ≤ t) at h0
    change (m = 0 → u = 0 ∧ 0 ≤ v) at g0
    change (n = 1 → -|s| ≤ t) at h1
    change (m = 1 → -|u| ≤ v) at g1
    refine ⟨Nat.add_le_add hj hi, ?_, ?_⟩
    · change n + m = 0 → _
      intro h
      obtain ⟨hs, ht⟩ := h0 (by omega)
      obtain ⟨hu, hv⟩ := g0 (by omega)
      exact ⟨by omega, by omega⟩
    · change n + m = 1 → _
      intro h
      rcases Nat.eq_zero_or_pos n with hn|hn
      · obtain ⟨hs,ht⟩ := h0 hn
        rw [hs, zero_add]
        have := g1 (by omega)
        omega
      · obtain ⟨hu,hv⟩ := g0 (by omega)
        rw [hu, add_zero]
        have := h1 (by omega)
        omega

abbrev M := ↥exponents
abbrev R := AddMonoidAlgebra ℝ M

def point (n j : ℕ) (s t : ℤ) (h : allowed (n,j,s,t)) : M := ⟨(n,j,s,t),h⟩

private def basis : M := point 0 0 0 1 (by simp [allowed])
private def edge (j : ℕ) (hj : j ≤ 1) (s : ℤ) : M :=
  point 1 j s (-|s|) ⟨hj, by simp, by simp⟩

private theorem unit_zero {x : M} (h : IsAddUnit x) : x = 0 := by
  have aux : ∃ y : M, x+y=0 := by
    obtain ⟨u,rfl⟩ := h
    exact ⟨(-u : AddUnits M), by simp⟩
  obtain ⟨y, hy⟩ := aux
  have eq := congrArg Subtype.val hy
  rcases x with ⟨⟨n,j,s,t⟩,hj,h0,h1⟩
  rcases y with ⟨⟨m,i,u,v⟩,hi,g0,g1⟩
  change (n+m,j+i,s+u,t+v) = ((0,0,0,0) : E) at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨h,hh,_,ht⟩ := eq
  obtain ⟨hs,ht₁⟩ := h0 (show n = 0 by omega)
  obtain ⟨_,ht₂⟩ := g0 (show m = 0 by omega)
  dsimp only at ht₁ ht₂ hs
  apply Subtype.ext
  change (n,j,s,t) = ((0,0,0,0) : E)
  simp only [Prod.mk.injEq]
  exact ⟨by omega,by omega,hs,by omega⟩

private theorem unitOfZero (x : M) (hx : x = 0) : IsAddUnit x := by
  subst x
  exact isAddUnit_zero

private theorem atom_basis : AddAtom basis := by
  constructor
  · intro h
    have := unit_zero h
    exact (by decide : basis ≠ 0) this
  · rintro ⟨⟨n,j,s,t⟩,hj,h0,h1⟩ ⟨⟨m,i,u,v⟩,hi,g0,g1⟩ h
    have eq := congrArg Subtype.val h
    change (n+m,j+i,s+u,t+v) = ((0,0,0,1) : E) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨hn,hj',_,ht⟩ := eq
    obtain ⟨hs,ht₁⟩ := h0 (show n = 0 by omega)
    obtain ⟨hu,ht₂⟩ := g0 (show m = 0 by omega)
    dsimp only at ht₁ ht₂ hs hu
    have split : t = 0 ∨ v = 0 := by omega
    rcases split with h|h
    · left
      apply unitOfZero
      apply Subtype.ext
      change (n,j,s,t) = ((0,0,0,0) : E)
      simp only [Prod.mk.injEq]
      omega
    · right
      apply unitOfZero
      apply Subtype.ext
      change (m,i,u,v) = ((0,0,0,0) : E)
      simp only [Prod.mk.injEq]
      omega

private theorem kill_left {a b : M} {j : ℕ} {hj : j ≤ 1} {s : ℤ}
    (h : a+b = edge j hj s) (hzero : a.val.1 = 0) : IsAddUnit a := by
  rcases a with ⟨⟨n,i,u,v⟩,hi,h0,h1⟩
  rcases b with ⟨⟨m,k,w,z⟩,hk,g0,g1⟩
  change n = 0 at hzero
  subst n
  have eq := congrArg Subtype.val h
  change (0+m,i+k,u+w,v+z) = ((1,j,s,-|s|) : E) at eq
  simp only [zero_add,Prod.mk.injEq] at eq
  obtain ⟨rfl,_,hw,hz⟩ := eq
  obtain ⟨hu,hv⟩ := h0 rfl
  have gz : -|w| ≤ z := g1 rfl
  dsimp only at hv
  change u=0 at hu
  subst u
  simp only [zero_add] at hw
  subst w
  have hvzero : v = 0 := by linarith only [hv,hz,gz]
  apply unitOfZero
  apply Subtype.ext
  change (0,i,0,v) = ((0,0,0,0) : E)
  change i ≤ 0 at hi
  rw [Nat.eq_zero_of_le_zero hi, hvzero]

private theorem atom_edge (j : ℕ) (hj : j ≤ 1) (s : ℤ) : AddAtom (edge j hj s) := by
  constructor
  · intro h
    have bad := congrArg (fun x : M => x.val.1) (unit_zero h)
    exact Nat.one_ne_zero bad
  · intro a b h
    have hn := congrArg (fun x : M => x.val.1) h
    change a.val.1 + b.val.1 = 1 at hn
    by_cases ha : a.val.1 = 0
    · exact Or.inl (kill_left h ha)
    · exact Or.inr (kill_left (by rwa [add_comm]) (show b.val.1 = 0 by omega))

private abbrev atoms := AddSubmonoid.closure {a : M | AddAtom a}

private theorem grade_one_mem (j : ℕ) (hj : j ≤ 1) (s t : ℤ) (h : -|s| ≤ t) :
    point 1 j s t ⟨hj, by simp, fun _ => h⟩ ∈ atoms := by
  have he : edge j hj s ∈ atoms := AddSubmonoid.subset_closure (atom_edge ..)
  have hc : basis ∈ atoms := AddSubmonoid.subset_closure atom_basis
  let r := (t + |s|).toNat
  have hr : (r : ℤ) = t + |s| := Int.toNat_of_nonneg (by omega)
  convert atoms.add_mem he (atoms.nsmul_mem hc r) using 1
  apply Subtype.ext
  change (1,j,s,t) = ((1,j,s,-|s|) : E) + r • ((0,0,0,1) : E)
  simp [Prod.ext_iff, hr, Prod.smul_fst, Prod.smul_snd]

private theorem all_atomic : AddAtomic M := by
  rintro ⟨⟨n,j,s,t⟩,h⟩
  right
  induction n using Nat.strong_induction_on generalizing j s t with
  | h n ih =>
    rcases h with ⟨hj,h0,h1⟩
    change j ≤ n at hj
    match n with
    | 0 =>
      have hst : s = 0 ∧ 0 ≤ t := h0 rfl
      have hc : basis ∈ atoms := AddSubmonoid.subset_closure atom_basis
      convert atoms.nsmul_mem hc t.toNat using 1
      apply Subtype.ext
      change (0,j,s,t) = t.toNat • ((0,0,0,1) : E)
      simp [Prod.ext_iff, hst.1, Nat.eq_zero_of_le_zero hj, Int.toNat_of_nonneg hst.2]
    | 1 => exact grade_one_mem j hj s t (h1 rfl)
    | n+2 =>
      let b := min j 1
      have hb : b ≤ 1 := Nat.min_le_right .. 
      have hjb : j-b ≤ n+1 := by dsimp [b]; omega
      let u := |t|
      let e := edge b hb u
      have he : e ∈ atoms := AddSubmonoid.subset_closure (atom_edge ..)
      have hu : 0 ≤ t + |u| := by dsimp [u]; rw [abs_abs]; linarith [neg_abs_le t]
      have hok : allowed (n+1,j-b,s-u,t+|u|) :=
        ⟨hjb,by simp, fun _ => le_trans (neg_nonpos.mpr (abs_nonneg _)) hu⟩
      have hf := ih (n+1) (by omega) (j-b) (s-u) (t+|u|) hok
      convert atoms.add_mem he hf using 1
      apply Subtype.ext
      change (n+2,j,s,t) = ((1+(n+1),b+(j-b),u+(s-u),- |u|+(t+|u|)) : E)
      simp only [Prod.mk.injEq]
      dsimp [b]
      omega

noncomputable section

private def embed : M →+ (Fin 4 → ℚ) where
  toFun v := ![v.val.1, v.val.2.1, v.val.2.2.1, v.val.2.2.2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp

private theorem embed_inj : Function.Injective embed := by
  intro a b h
  apply Subtype.ext
  rcases a with ⟨⟨n,j,s,t⟩,ha⟩
  rcases b with ⟨⟨m,k,u,v⟩,hb⟩
  change (n,j,s,t) = ((m,k,u,v) : E)
  have h0 : (n:ℚ) = (m:ℚ) := congrFun h 0
  have h1 : (j:ℚ) = (k:ℚ) := congrFun h 1
  have h2 : (s:ℚ) = (u:ℚ) := congrFun h 2
  have h3 : (t:ℚ) = (v:ℚ) := congrFun h 3
  simp only [Prod.mk.injEq]
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

private abbrev B := AddMonoidAlgebra ℝ (ℕ × ℤ × ℤ)
private def grad : R →+* Polynomial B :=
  ((Polynomial.toFinsuppIso B).symm.toRingHom.comp AddMonoidAlgebra.curryRingEquiv.toRingHom).comp
    (AddMonoidAlgebra.mapDomainRingHom ℝ exponents.subtype)

private theorem grad_coeff (f : R) (v : M) :
    ((grad f).coeff v.val.1).coeff v.val.2 = f.coeff v := by
  change (Finsupp.mapDomain ((↑) : M → E) f.coeff) v.val = _
  exact Finsupp.mapDomain_apply Subtype.val_injective _ _

private def slot : M →+ ℕ := (AddMonoidHom.fst ℕ (ℤ × ℤ)).comp
  ((AddMonoidHom.snd ℕ (ℕ × ℤ × ℤ)).comp exponents.subtype)

private def readSlot : R →+* Polynomial ℝ :=
  (Polynomial.toFinsuppIso ℝ).symm.toRingHom.comp (AddMonoidAlgebra.mapDomainRingHom ℝ slot)

private theorem slot_support (f : R) {j : ℕ} (h : j ∈ (readSlot f).support) :
    ∃ v ∈ f.coeff.support, v.val.2.1 = j := by
  classical
  change j ∈ (Finsupp.mapDomain slot f.coeff).support at h
  exact Finset.mem_image.mp (Finsupp.mapDomain_support h)

private def v0 : M := point 2 0 0 0 (by simp [allowed])
private def v2 : M := point 2 2 0 0 (by simp [allowed])
private def witness : R := AddMonoidAlgebra.single v0 1 + AddMonoidAlgebra.single v2 1

private def topCoeff : B := AddMonoidAlgebra.single (0,0,0) 1 + AddMonoidAlgebra.single (2,0,0) 1
private theorem top_ne : topCoeff ≠ 0 := by
  intro h
  have bad := congrArg (fun f : B => f.coeff (0,0,0)) h
  norm_num [topCoeff,AddMonoidAlgebra.coeff_single,Finsupp.single_apply] at bad

private theorem grad_witness : grad witness = Polynomial.monomial 2 topCoeff := by
  rw [witness,map_add,topCoeff,map_add]
  congr 1 <;> simp [grad, v0, v2, point, Polynomial.ofFinsupp_single]

private theorem read_witness : readSlot witness = Polynomial.X ^ 2 + 1 := by
  rw [witness,map_add]
  simp [readSlot,slot,v0,v2,point,Polynomial.ofFinsupp_single,Polynomial.X_pow_eq_monomial,add_comm]

private theorem high_factor (f : R) (hd : f ∣ witness) (hdeg : 2 ≤ (readSlot f).natDegree) :
    ∀ v ∈ f.coeff.support, 2 ≤ v.val.1 := by
  obtain ⟨g,hg⟩ := hd
  have hmul : grad f * grad g = Polynomial.monomial 2 topCoeff := by
    rw [← map_mul, ← hg, grad_witness]
  have hn : grad f * grad g ≠ 0 := by rw [hmul]; simp [top_ne]
  obtain ⟨hf,hg'⟩ := mul_ne_zero_iff.mp hn
  have hmax := congrArg Polynomial.natDegree hmul
  have hmin := congrArg Polynomial.natTrailingDegree hmul
  rw [Polynomial.natDegree_mul hf hg', Polynomial.natDegree_monomial_eq _ top_ne] at hmax
  rw [Polynomial.natTrailingDegree_mul hf hg', Polynomial.natTrailingDegree_monomial top_ne] at hmin
  have lowf := (grad f).natTrailingDegree_le_natDegree
  have lowg := (grad g).natTrailingDegree_le_natDegree
  have ht : (grad f).natDegree = (grad f).natTrailingDegree := by omega
  have assoc (v : M) (hv : v ∈ f.coeff.support) : v.val.1 = (grad f).natDegree := by
    have hc : (grad f).coeff v.val.1 ≠ 0 := by
      intro h
      have hh := grad_coeff f v
      rw [h] at hh
      exact (Finsupp.mem_support_iff.mp hv) hh.symm
    have := Polynomial.le_natDegree_of_ne_zero hc
    have := Polynomial.natTrailingDegree_le_of_ne_zero hc
    omega
  have nz : readSlot f ≠ 0 := by intro h; simp [h] at hdeg
  obtain ⟨w,hw,hj⟩ := slot_support f (Polynomial.natDegree_mem_support_of_nonzero nz)
  have hle : w.val.2.1 ≤ w.val.1 := w.property.1
  intro v hv
  rw [assoc v hv, ← assoc w hw]
  omega

private def tag : R := AddMonoidAlgebra.of' ℝ M basis

private theorem tag_nonunit : ¬ IsUnit tag := by
  intro hu
  obtain ⟨g,hg⟩ := (hu.dvd : tag ∣ (1:R))
  have hnone : ∀ a : M, basis+a ≠ 0 := by
    intro a h
    have h0 : IsAddUnit basis := isAddUnit_iff_exists.mpr ⟨a,h, by rwa [add_comm]⟩
    exact atom_basis.1 h0
  have bad := congrArg (fun f : R => f.coeff 0) hg
  change (1:R).coeff 0 = (AddMonoidAlgebra.single basis 1 * g).coeff 0 at bad
  rw [AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne] at bad
  · simpa using bad
  · exact hnone

private theorem tag_sq_dvd (f : R) (hf : ∀ v ∈ f.coeff.support, 2 ≤ v.val.1) :
    tag * tag ∣ f := by
  classical
  have htag : tag * tag = AddMonoidAlgebra.of' ℝ M (basis+basis) := by
    simp [tag, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  rw [htag, AddMonoidAlgebra.of'_dvd_iff_modOf_eq_zero]
  ext x
  by_cases hx : ∃ d : M, x = basis+basis+d
  · simp [AddMonoidAlgebra.coeff_modOf_of_exists_add f _ x hx]
  rw [AddMonoidAlgebra.coeff_modOf_of_not_exists_add f _ x hx]
  apply Finsupp.notMem_support_iff.mp
  intro hmem
  have hn := hf x hmem
  obtain ⟨⟨n,j,s,t⟩,h⟩ := x
  change 2 ≤ n at hn
  have hok : allowed (n,j,s,t-2) := ⟨h.1,by omega,by omega⟩
  apply hx
  refine ⟨point n j s (t-2) hok, Subtype.ext ?_⟩
  change (n,j,s,t) = ((0+0+n,0+0+j,0+0+s,1+1+(t-2)) : E)
  simp [Prod.ext_iff]

private theorem linear_factor (f : R) (hd : f ∣ witness) (ha : Irreducible f) :
    (readSlot f).natDegree = 0 := by
  by_contra h
  by_cases hl : (readSlot f).natDegree = 1
  · have hne : readSlot f ≠ 0 := by intro hz; rw [hz,Polynomial.natDegree_zero] at hl; omega
    have hone : (readSlot f).degree = 1 := by rw [Polynomial.degree_eq_natDegree hne,hl]; rfl
    obtain ⟨x,hx⟩ := Polynomial.exists_root_of_degree_eq_one hone
    obtain ⟨g,hg⟩ := hd
    have eq : (readSlot witness).eval x = (readSlot (f*g)).eval x :=
      congrArg (fun z : R => (readSlot z).eval x) hg
    have root : (readSlot f).eval x = 0 := hx
    rw [read_witness,map_mul,Polynomial.eval_mul,root,zero_mul] at eq
    simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one] at eq
    nlinarith [sq_nonneg x]
  · obtain ⟨g,hg⟩ := tag_sq_dvd f (high_factor f hd (by omega))
    rw [mul_assoc] at hg
    exact (ha.isUnit_or_isUnit hg).elim tag_nonunit (fun u => tag_nonunit (isUnit_of_mul_isUnit_left u))

private theorem non_atomic : ¬ AtomicDomain R := by
  intro hall
  have hw : witness ≠ 0 := by
    intro h
    have hh := grad_witness
    rw [h,map_zero] at hh
    exact ((show Polynomial.monomial 2 topCoeff ≠ 0 by simp [top_ne])) hh.symm
  have degree_two : (readSlot witness).natDegree = 2 := by
    rw [read_witness, ← Polynomial.C_1]
    exact Polynomial.natDegree_X_pow_add_C
  rcases hall witness hw with hu|⟨s,ha,hs⟩
  · have hh := hu.map readSlot
    have := Polynomial.natDegree_eq_zero_of_isUnit hh
    omega
  · have hz : ∀ a ∈ s, (readSlot a).natDegree = 0 := by
      intro a hm
      apply linear_factor a _ (ha _ hm)
      rw [← hs]
      exact Multiset.dvd_prod hm
    have product_zero (t : Multiset R) (ht : ∀ a ∈ t, (readSlot a).natDegree = 0) :
        (readSlot t.prod).natDegree = 0 := by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.prod_cons,map_mul]
        have h1 := ht a (Multiset.mem_cons_self ..)
        have h2 := ih (fun b hb => ht b (Multiset.mem_cons_of_mem hb))
        have h3 := Polynomial.natDegree_mul_le (p := readSlot a) (q := readSlot t.prod)
        omega
    have hbad := product_zero s hz
    rw [hs,degree_two] at hbad
    omega

private theorem finite_rank : ∃ (d : ℕ) (ι : M →+ (Fin d → ℚ)), Function.Injective ι :=
  ⟨4, embed, embed_inj⟩

end
end AtomicCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2310_18712.main) := by
  intro h
  apply AtomicCounterexample.non_atomic
  exact @h AtomicCounterexample.M inferInstance AtomicCounterexample.finite_rank
    AtomicCounterexample.all_atomic ℝ inferInstance inferInstance
