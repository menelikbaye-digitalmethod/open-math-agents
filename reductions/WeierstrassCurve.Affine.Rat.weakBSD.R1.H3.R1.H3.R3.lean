import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

/-!
# A cofinal size criterion for the Taylor-order step of weak BSD

Write D for the order of E(Q)/2E(Q), T for the order of E(Q)[2],
and s(n) for the order of Sha[2^n]. H1 asks for first-level finiteness,
and H2 for a plateau of the rational two-power torsion. Under these
arithmetic assumptions, the original step is equivalent to a bounded
comparison between D^n s(n) and (2^a T)^n along a cofinal subsequence.
Here a is the least order of a nonzero central Taylor derivative.

The arithmetic uses the effective identity
  d(n+1) T = d(n) D
at every level from the first verified rational torsion plateau onwards.
The proof of the eventual Sha multiplier is olenzma's torsion_growth,
from team note 485751 and PR 116850 (commit a7980c7fbcd401b4e7f3c4c6f6163506decedc5a).
The analytic comparison remains a hypothesis.
-/

-- uses note #485751

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

theorem positive_index (A : Type*) [AddCommGroup A] {p : ℕ}
    (finite : (nsmulAddMonoidHom (α:=A) p).range.index≠0) (n : ℕ) :
    (nsmulAddMonoidHom (α:=A) (p^n)).range.index≠0 := by
  let R (k : ℕ) := (nsmulAddMonoidHom (α:=A) (p^k)).range
  change (R n).index≠0
  induction n with
  | zero =>
    have eq : R 0=⊤ := by
      apply top_unique
      exact fun x _ => ⟨x,by change p^0 • x=x; simp⟩
    simp [eq]
  | succ n ih =>
    let B := (R (n+1)).comap (nsmulAddMonoidHom (α:=A) (p^n))
    have sub : (nsmulAddMonoidHom (α:=A) p).range≤B := by
      rintro _ ⟨y,rfl⟩
      exact ⟨y,by change p^(n+1) • y = p^n • (p • y); rw [pow_succ,mul_smul]⟩
    have k := ne_zero_of_dvd_ne_zero finite (AddSubgroup.index_dvd_of_le sub)
    have le := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A:=A) p n
    have step : B.index*(R n).index=(R (n+1)).index := by
      dsimp only [B]
      rw [AddSubgroup.index_comap]
      exact AddSubgroup.relIndex_mul_index le
    rw [←step]
    exact Nat.mul_ne_zero k ih


/-- When adjacent p-power torsion kernels agree at b, every layer from b
onwards has index given by the same two level-one cardinalities. -/
theorem plateau_balance (A : Type*) [AddCommGroup A] (p b n : ℕ) (le : b≤n)
    (plateau : ∀x : A, p^(b+1) • x=0 → p^b • x=0) :
    (nsmulAddMonoidHom (α:=A) (p^(n+1))).range.index * Nat.card (nsmulAddMonoidHom (α:=A) p).ker =
    (nsmulAddMonoidHom (α:=A) (p^n)).range.index * (nsmulAddMonoidHom (α:=A) p).range.index := by
  let R (i : ℕ) := (nsmulAddMonoidHom (α:=A) (p^i)).range
  let f := nsmulAddMonoidHom (α:=A) p
  let H := R n
  have down : Antitone (R) := antitone_nat_of_succ_le
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A:=A) p)
  have dis : H ⊓ f.ker=⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨y,hy⟩ := down le hx.1
    change p^b • y=x at hy
    change x=0
    rw [←hy]
    apply plateau
    rw [pow_succ',mul_smul,hy]
    exact hx.2
  have grid : H.relIndex f.ker=Nat.card f.ker := by
    rw [← AddSubgroup.inf_relIndex_right H f.ker,dis,AddSubgroup.relIndex_bot_left]
  have size : Nat.card f.ker * (H ⊔ f.ker).index = H.index := by
    have h := AddSubgroup.relIndex_mul_index (show H≤H ⊔ f.ker from le_sup_left)
    rw [AddSubgroup.relIndex_sup_left,grid] at h
    exact h
  have im : H.map f = R (n+1) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,by change p^(n+1) • y=p • (p^n • y); rw [pow_succ',mul_smul]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨p^n • y,⟨y,rfl⟩,by change p • (p^n • y)=p^(n+1) • y; rw [pow_succ',mul_smul]⟩
  change (R (n+1)).index * Nat.card f.ker = H.index * f.range.index
  rw [←im,AddSubgroup.index_map]
  calc _ = (Nat.card f.ker * (H ⊔ f.ker).index)*f.range.index := by ac_rfl
       _ = _ := by rw [size]

/-- Multiplication by pⁿ maps A[pⁿ⁺¹] onto A[p] ∩ pⁿA with kernel A[pⁿ].
The finite descending sequence of images attains its intersection. -/
theorem torsion_growth (A : Type*) [AddCommGroup A] (p : ℕ)
    (hfin : Finite {x : A // p • x = 0}) :
    let V := (nsmulAddMonoidHom (α := A) p).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := A) (p^n)).range
    let s := fun n : ℕ ↦ Nat.card {x : A // (p^n) • x = 0}
    (∀ n, 0 < s n) ∧ ∃ N, ∀ n ≥ N, s (n+1) = Nat.card V * s n := by
  let T (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).ker
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) p).ker ⊓
    (nsmulAddMonoidHom (α := A) (p^n)).range
  let g (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).comp (T (n+1)).subtype
  have hrange n : (g n).range = K n := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨?_, ⟨y.1, rfl⟩⟩
      change p • ((p^n) • y.val) = 0
      rw [← mul_smul, ← pow_succ']
      exact y.property
    · rintro ⟨hx, y, rfl⟩
      refine ⟨⟨y, ?_⟩, rfl⟩
      change p^(n+1) • y = 0
      rw [pow_succ', mul_smul]
      exact hx
  have hker (n : ℕ) : (g n).ker ≃ T n :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, by
        change p^(n+1) • x.val = 0
        rw [pow_succ', mul_smul, show p^n • x.val = 0 from x.property, smul_zero]⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have step n : Nat.card (T (n+1)) = Nat.card (K n) * Nat.card (T n) := by
    rw [← hrange, ← Nat.card_congr (hker n), ← AddSubgroup.index_ker]
    exact (g n).ker.index_mul_card.symm
  have anti : Antitone K := by
    apply antitone_nat_of_succ_le
    rintro n x ⟨hx, y, hy⟩
    refine ⟨hx, ⟨p • y, ?_⟩⟩
    change p^n • p • y = x
    rw [← mul_smul, ← pow_succ]
    exact hy
  let : Finite (nsmulAddMonoidHom (α := A) p).ker := hfin
  have fin (n : ℕ) : Finite (K n) := Finite.of_injective _
    (AddSubgroup.inclusion_injective (show K n ≤ (nsmulAddMonoidHom (α := A) p).ker from inf_le_left))
  constructor
  · intro n
    change 0 < Nat.card (T n)
    induction n with
    | zero =>
      have ht : T 0 = ⊥ := by ext x; simp [T, AddMonoidHom.mem_ker]
      rw [ht]
      exact Nat.card_pos
    | succ n ih => rw [step]; exact Nat.mul_pos Nat.card_pos ih
  · let k (n : ℕ) := Nat.card (K n)
    obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty k)
    have stab {n : ℕ} (hn : N ≤ n) : K n = K N :=
      AddSubgroup.eq_of_le_of_card_ge (anti hn) (hN.trans_le (Nat.sInf_le ⟨n, rfl⟩))
    have hlim : K N = ⨅ n, K n := by
      apply le_antisymm _ (iInf_le _ N)
      apply le_iInf
      intro n
      exact (stab (le_max_left N n)).symm.le.trans (anti (le_max_right N n))
    refine ⟨N, fun n hn ↦ ?_⟩
    change Nat.card (T (n+1)) = _ * Nat.card (T n)
    rw [step, stab hn, hlim]
    simp only [K, ← inf_iInf]


/-- A larger positive integral base eventually beats any fixed multiple
of the smaller base. The explicit linear threshold avoids real logarithms. -/
theorem beats (x y C : ℕ) (hx : 0<x) (lt : x<y) :
    ∀ k ≥ C*x+1, C*x^k < y^k := by
  have gap (k : ℕ) : (x+k)*x^k ≤ x*y^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have one : (x+(k+1))*x ≤ (x+k)*(x+1) := by nlinarith
      have two : (x+k)*(x+1) ≤ (x+k)*y := Nat.mul_le_mul_left _ lt
      calc (x+(k+1))*x^(k+1) = ((x+(k+1))*x)*x^k := by ring
           _ ≤ ((x+k)*y)*x^k := Nat.mul_le_mul_right _ (one.trans two)
           _ = ((x+k)*x^k)*y := by ring
           _ ≤ (x*y^k)*y := Nat.mul_le_mul_right _ ih
           _ = x*y^(k+1) := by ring
  intro k big
  have greater : C*x<x+k := by omega
  have h := (Nat.mul_lt_mul_of_pos_right greater (pow_pos hx k)).trans_le (gap k)
  have eq : C*x*x^k=x*(C*x^k) := by ring
  rw [eq] at h
  exact Nat.lt_of_mul_lt_mul_left h

/-- Two exact geometric sequences that stay within a fixed multiplicative
factor at arbitrarily large common indices have equal bases. -/
theorem identify (x y U V C : ℕ) (hx : 0<x) (hy : 0<y) (hu : 0<U) (hv : 0<V)
    (along : ∀ N, ∃ k≥N, U*x^k ≤ C*(V*y^k) ∧ V*y^k ≤ C*(U*x^k)) : x=y := by
  rcases lt_trichotomy x y with low|eq|high
  · obtain ⟨k,hk,_,vb⟩ := along ((C*U)*x+1)
    have z := beats x y (C*U) hx low k hk
    rw [Nat.mul_assoc] at z
    exact False.elim (z.not_ge ((Nat.le_mul_of_pos_left _ hv).trans vb))
  · exact eq
  · obtain ⟨k,hk,ub,_⟩ := along ((C*V)*y+1)
    have z := beats y x (C*V) hy high k hk
    rw [Nat.mul_assoc] at z
    exact False.elim (z.not_ge ((Nat.le_mul_of_pos_left _ hu).trans ub))

theorem identify_sha_rate {s : ℕ → ℕ} {D B l m C : ℕ}
    (hD : 0<D) (hB : 0<B) (hl : 0<l)
    (tail : ∀ n≥m, 0<s n ∧ s (n+1)=l*s n)
    (window : ∀N,∃n≥N, D^n*s n ≤ C*B^n ∧ B^n ≤ C*(D^n*s n)) :
    D*l=B := by
  have closed (k : ℕ) : s (m+k)=s m*l^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, (tail (m+k) (by omega)).2, ih, pow_succ]
      ring
  apply identify (D*l) B (D^m*s m) (B^m) C (Nat.mul_pos hD hl) hB
    (Nat.mul_pos (pow_pos hD _) (tail m le_rfl).1) (pow_pos hB _)
  intro N
  obtain ⟨n,ge,up,dn⟩ := window (m+N)
  let k := n-m
  have e : n=m+k := by dsimp [k]; omega
  have e1 : D^n*s n=(D^m*s m)*(D*l)^k := by
    rw [e, pow_add,closed,mul_pow]; ring
  have e2 : B^n=B^m*B^k := by conv_lhs => rw [e,pow_add]
  exact ⟨k,by dsimp [k]; omega,by rw [←e1,←e2]; exact up,by rw [←e1,←e2]; exact dn⟩

/-- Conversely the correct rate keeps the normalized quantities within
a constant factor at every sufficiently late level. -/
theorem window_of_rate {s : ℕ → ℕ} {D B l m : ℕ} (hD : 0<D) (hB : 0<B)
    (tail : ∀ n≥m, 0<s n ∧ s (n+1)=l*s n) (rate : D*l=B) :
    ∃ C : ℕ, ∀ N, ∃ n≥N, D^n*s n ≤ C*B^n ∧ B^n ≤ C*(D^n*s n) := by
  let U := D^m*s m
  let V := B^m
  have u : 1≤U := Nat.mul_pos (pow_pos hD _) (tail m le_rfl).1
  have v : 1≤V := pow_pos hB _
  have eq (k : ℕ) : D^(m+k)*s (m+k)=U*B^k := by
    induction k with
    | zero => simp [U]
    | succ k ih =>
      rw [Nat.add_succ, pow_succ, (tail (m+k) (by omega)).2]
      calc _ = (D^(m+k)*s (m+k))*(D*l) := by ring
           _ = _ := by rw [ih,rate,pow_succ]; ring
  refine ⟨max U V,fun N => ⟨m+N,by omega,?_⟩⟩
  rw [eq,pow_add B m N]
  change U*B^N ≤ max U V*(V*B^N) ∧ V*B^N ≤ max U V*(U*B^N)
  have a : U ≤ max U V*V := (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ v)
  have b : V ≤ max U V*U := (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ u)
  exact ⟨by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (B^N) a,
         by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (B^N) b⟩



theorem cofinal_criterion {d s : ℕ → ℕ} {D T l v b m : ℕ}
    (dpos : ∀ n, 0 < d n) (Dpos : 0<D) (Tpos : 0<T) (lpos : 0<l) (vpos : 0<v)
    (balance : ∀ n≥b, d (n+1)*T=d n*D)
    (tail : ∀ n≥m, 0<s n ∧ s (n+1)=l*s n) :
    (∃ C : ℕ, ∀ N, ∃ n≥N, D^n*s n≤C*(v*T)^n ∧ (v*T)^n≤C*(D^n*s n)) ↔
    ∃ M, ∀ n≥M, d n*s n≠0 ∧ d (n+1)*s (n+1)=v*(d n*s n) := by
  constructor
  · rintro ⟨C,w⟩
    have rate := identify_sha_rate Dpos (Nat.mul_pos vpos Tpos) lpos tail w
    refine ⟨max b m, fun n late => ?_⟩
    obtain ⟨sp,hs⟩ := tail n ((le_max_right _ _).trans late)
    have hd := balance n ((le_max_left _ _).trans late)
    refine ⟨(Nat.mul_pos (dpos _) sp).ne', Nat.eq_of_mul_eq_mul_right Tpos ?_⟩
    calc d (n+1)*s (n+1)*T = (d (n+1)*T)*(l*s n) := by rw [hs]; ring
         _ = (D*l)*(d n*s n) := by rw [hd]; ring
         _ = v*(d n*s n)*T := by rw [rate]; ring
  · rintro ⟨M,h⟩
    let n := max b (max m M)
    have nb : b≤n := le_max_left _ _
    have nm : m≤n := (le_max_left m M).trans (le_max_right _ _)
    have nl : M≤n := (le_max_right m M).trans (le_max_right _ _)
    obtain ⟨sp,hs⟩ := tail n nm
    have hd := balance n nb
    have rate : D*l=v*T := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (dpos n) sp)
      calc D*l*(d n*s n) = (d n*D)*(l*s n) := by ring
           _ = (d (n+1)*s (n+1))*T := by rw [←hd,←hs]; ring
           _ = (v*T)*(d n*s n) := by rw [(h _ nl).2]; ring
    exact window_of_rate Dpos (Nat.mul_pos vpos Tpos) tail rate


/-- Finiteness at the first 2-descent level. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range) ∧
    Finite {x : E.tateShafarevich // (2:ℕ) • x=0}

/-- The rational 2-power torsion tower has two consecutive equal kernels.
Mazur's torsion theorem over Q gives b=3. Only existence is needed. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ b : ℕ, ∀x : E.Point, (2^(b+1):ℕ) • x=0 → (2^b:ℕ) • x=0

/-- A bounded comparison along a cofinal subsequence of levels.
Only the level-one quotient and rational 2-torsion occur on the point side. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1≤n → (UpperHalfPlane.qExpansion 1 f).coeff n=(E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α:=E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2^n:ℕ) • x=0}
    ∃ a : ℕ, (∀j<a, iteratedDeriv j (ModularForm.L (two_pos : (0:ℤ)<2) f) 1=0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0:ℤ)<2) f) 1≠0 ∧
      ∃ C : ℕ, ∀ K : ℕ, ∃ n≥K,
        D^n*s n≤C*(2^a*T)^n ∧ (2^a*T)^n≤C*(D^n*s n)

theorem arithmetic_criterion (one : H1) (two : H2) (E : WeierstrassCurve.Affine ℚ)
    [E.IsElliptic] (a : ℕ) :
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α:=E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2^n:ℕ) • x=0}
    let d := fun n : ℕ => Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^n)).range)
    (∃ C : ℕ, ∀ K : ℕ, ∃ n≥K, D^n*s n≤C*(2^a*T)^n ∧ (2^a*T)^n≤C*(D^n*s n)) ↔
      ∃ M, ∀n≥M, d n*s n≠0 ∧ d (n+1)*s (n+1)=2^a*(d n*s n) := by
  intro D T s d
  obtain ⟨modTwo,shaTwo⟩ := one E
  obtain ⟨b,plateau⟩ := two E
  have Dpos : 0<D := @Nat.card_pos _ _ modTwo
  have dpos (n : ℕ) : 0<d n := Nat.pos_of_ne_zero (positive_index E.Point Dpos.ne' n)
  have bal (n : ℕ) (nb : b≤n) : d (n+1)*T=d n*D := plateau_balance E.Point 2 b n nb plateau
  have Tpos : 0<T := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bad := (bal b le_rfl).symm
    rw [zero,Nat.mul_zero] at bad
    exact (Nat.mul_pos (dpos b) Dpos).ne' bad
  obtain ⟨sp,m,stable⟩ := torsion_growth E.tateShafarevich 2 shaTwo
  let V := (nsmulAddMonoidHom (α:=E.tateShafarevich) 2).ker ⊓
    ⨅ j : ℕ,(nsmulAddMonoidHom (α:=E.tateShafarevich) (2^j)).range
  have mass : 0<Nat.card V := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bad := stable m le_rfl
    change s (m+1)=Nat.card V*s m at bad
    rw [zero,Nat.zero_mul] at bad
    exact (sp (m+1)).ne' bad
  exact cofinal_criterion dpos Dpos Tpos mass (pow_pos (by decide : 0<2) a)
    bal (fun n late => ⟨sp n,stable n late⟩)

theorem comparison_iff (one : H1) (two : H2) : H3 ↔ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  constructor
  · intro comparison E hE N hN f coeff
    obtain ⟨a,vanishes,first,window⟩ := comparison E N f coeff
    exact ⟨a,vanishes,first,(arithmetic_criterion one two E a).mp window⟩
  · intro original E hE N hN f coeff
    obtain ⟨a,vanishes,first,eventual⟩ := original E N f coeff
    exact ⟨a,vanishes,first,(arithmetic_criterion one two E a).mpr eventual⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 :=
  fun one two => (comparison_iff one two).mp


end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3
