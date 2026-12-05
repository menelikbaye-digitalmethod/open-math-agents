import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1

/-!
# A single finite descent count for the Taylor lower bound

For abelian groups A and B, write X(k) for the product of the orders of
A/p^k A and B[p^k]. The ratio between consecutive positive X values
is the product of the two finite-level multipliers below. Its limiting
counterpart divides each multiplier product. Thus one positive transition
with X(k+1) ≤ c X(k) certifies an upper bound c on the limiting size.

At a first nonzero central derivative of order j ≥ 2, the new input asks only
for one n ≥ 1 with 0 < X(n) < 2^((j+2)n). The stable multiplier to the n-th
power divides X(n). With finite first layers the single-count test is also
necessary: the exact growth rate on the tail implies that every larger
exponential eventually exceeds X(n). No stabilization index is required of
the witness. Orders zero and one use the classical low-analytic-rank input.

The two exact-sequence computations are taken from @olenzma's growth lemmas
as incorporated by @perturbedmuffin in the parent reduction (#122361).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1

theorem torsion_step (B : Type*) [AddCommGroup B] (p n : ℕ) :
    Nat.card {x : B // p^(n+1) • x = 0} =
      Nat.card ((nsmulAddMonoidHom (α:=B) p).ker ⊓ (nsmulAddMonoidHom (α:=B) (p^n)).range : AddSubgroup B) *
        Nat.card {x : B // p^n • x = 0} := by
  let T (n : ℕ) := (nsmulAddMonoidHom (α := B) (p^n)).ker
  let K (n : ℕ) := (nsmulAddMonoidHom (α := B) p).ker ⊓
    (nsmulAddMonoidHom (α := B) (p^n)).range
  let g (n : ℕ) := (nsmulAddMonoidHom (α := B) (p^n)).comp (T (n+1)).subtype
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
  exact step n

theorem quotient_step (A : Type*) [AddCommGroup A] (p n : ℕ) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (p^(n+1))).range) =
      Nat.card (A ⧸ ((nsmulAddMonoidHom (α:=A) p).range ⊔ (nsmulAddMonoidHom (α:=A) (p^n)).ker)) *
        Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (p^n)).range) := by
  let R (n : ℕ) := (nsmulAddMonoidHom (α := A) (p^n)).range
  let B (n : ℕ) := (R (n+1)).comap (nsmulAddMonoidHom (α := A) (p^n))
  have hB n : B n = (nsmulAddMonoidHom (α := A) p).range ⊔
      (nsmulAddMonoidHom (α := A) (p^n)).ker := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      change p^(n+1) • y = p^n • x at hy
      apply AddSubgroup.mem_sup.mpr
      refine ⟨p • y, ⟨y, rfl⟩, x - p • y, ?_, by abel⟩
      change p^n • (x - p • y) = 0
      rw [nsmul_sub, ← mul_smul, ← pow_succ, hy, sub_self]
    · intro hx
      obtain ⟨z, ⟨y, rfl⟩, w, hw, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine ⟨y, ?_⟩
      change p^(n+1) • y = p^n • (p • y + w)
      rw [nsmul_add, show p^n • w = 0 from hw, add_zero, ← mul_smul, pow_succ]
  have step n : (R (n+1)).index = (B n).index * (R n).index := by
    dsimp only [B]
    rw [AddSubgroup.index_comap]
    apply (AddSubgroup.relIndex_mul_index _).symm
    rintro x ⟨y, rfl⟩
    exact ⟨p • y, by change p^n • p • y = p^(n+1) • y; rw [← mul_smul, ← pow_succ]⟩
  simpa only [hB, AddSubgroup.index_eq_card] using step n

theorem descent_step (A B : Type*) [AddCommGroup A] [AddCommGroup B] (p n : ℕ) :
    let X := fun k : ℕ => Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (p^k)).range) *
      Nat.card {x : B // p^k • x = 0}
    let U := (nsmulAddMonoidHom (α:=A) p).range ⊔ (nsmulAddMonoidHom (α:=A) (p^n)).ker
    let V := (nsmulAddMonoidHom (α:=B) p).ker ⊓ (nsmulAddMonoidHom (α:=B) (p^n)).range
    X (n+1) = (Nat.card (A ⧸ U) * Nat.card V) * X n := by
  dsimp only
  rw [quotient_step A p n, torsion_step B p n]
  ring

/-- No prior finiteness or stabilization assumption is needed: positivity is
required explicitly because the natural cardinality of an infinite group is zero. -/
theorem bound_of_one_transition (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (p n c : ℕ) :
    let X := fun k : ℕ => Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (p^k)).range) *
      Nat.card {x : B // p^k • x = 0}
    let U := (nsmulAddMonoidHom (α:=A) p).range ⊔ ⨆ k : ℕ, (nsmulAddMonoidHom (α:=A) (p^k)).ker
    let V := (nsmulAddMonoidHom (α:=B) p).ker ⊓ ⨅ k : ℕ, (nsmulAddMonoidHom (α:=B) (p^k)).range
    0 < X n → 0 < X (n+1) → X (n+1) ≤ c * X n → Nat.card (A ⧸ U) * Nat.card V ≤ c := by
  intro X U V hn hs cap
  let U' := (nsmulAddMonoidHom (α:=A) p).range ⊔ (nsmulAddMonoidHom (α:=A) (p^n)).ker
  let V' := (nsmulAddMonoidHom (α:=B) p).ker ⊓ (nsmulAddMonoidHom (α:=B) (p^n)).range
  have ud : Nat.card (A ⧸ U) ∣ Nat.card (A ⧸ U') :=
    AddSubgroup.index_dvd_of_le (show U' ≤ U from sup_le_sup_left (le_iSup (fun k : ℕ => (nsmulAddMonoidHom (α:=A) (p^k)).ker) n) _)
  have vd : Nat.card V ∣ Nat.card V' := AddSubgroup.card_dvd_of_le
    (show V ≤ V' from inf_le_inf_left _ (iInf_le (fun k : ℕ => (nsmulAddMonoidHom (α:=B) (p^k)).range) n))
  have step : X (n+1) = (Nat.card (A ⧸ U') * Nat.card V') * X n := descent_step A B p n
  rw [step] at hs cap
  have pos : 0 < Nat.card (A ⧸ U') * Nat.card V' := Nat.pos_of_ne_zero (fun zero => by
    rw [zero,zero_mul] at hs
    exact (Nat.lt_irrefl 0) hs)
  exact (Nat.le_of_dvd pos (mul_dvd_mul ud vd)).trans (Nat.le_of_mul_le_mul_right cap hn)

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1 (quotient_growth torsion_growth)
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 (index_range_nsmul_eq relIndex_torsion_bound
  card_quotient_range_nsmul_pow_succ eventually_const_of_monotone_of_le)

/-- Finite two-primary torsion and a Mordell–Weil rank bound supply the finite-level witness
with the sharper factor 2^j instead of 2^(j+1). -/
theorem transition_of_rank_bound (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ A] (j : ℕ) (rank : Module.finrank ℤ A ≤ j)
    (torsFinite : Finite {x : B // ∃ k : ℕ, (2^k : ℕ) • x = 0}) :
    let X := fun k : ℕ => Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (2^k)).range) *
      Nat.card {x : B // (2^k : ℕ) • x = 0}
    ∃ n, 0 < X n ∧ 0 < X (n+1) ∧ X (n+1) ≤ 2^j * X n := by
  intro X
  let D (k : ℕ) := Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (2^k)).range)
  let S (k : ℕ) := Nat.card {x : B // (2^k : ℕ) • x = 0}
  let T := {x : B // ∃ k : ℕ, (2^k : ℕ) • x = 0}
  letI : Finite T := torsFinite
  let intoT (k : ℕ) (x : {x : B // (2^k : ℕ) • x = 0}) : T := ⟨x.1,⟨k,x.2⟩⟩
  have inject (k : ℕ) : Function.Injective (intoT k) := fun _ _ e => Subtype.ext (congrArg (fun z : T => z.1) e)
  have finiteLayer (k : ℕ) : Finite {x : B // (2^k : ℕ) • x = 0} := Finite.of_injective _ (inject k)
  have pointPos (k : ℕ) : 0 < D k := by
    change 0 < (nsmulAddMonoidHom (α:=A) (2^k)).range.index
    rw [index_range_nsmul_eq]
    exact Nat.mul_pos (Nat.pos_of_ne_zero (relIndex_torsion_bound _).1) (by positivity)
  have shaPos (k : ℕ) : 0 < S k := by
    letI : Nonempty {x : B // (2^k : ℕ) • x = 0} := ⟨⟨0,by simp⟩⟩
    letI := finiteLayer k
    exact Nat.card_pos
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k
    let inc : {x : B // (2^k : ℕ) • x = 0} → {x : B // (2^(k+1) : ℕ) • x = 0} :=
      fun x => ⟨x.1,by rw [pow_succ',mul_smul,x.property,smul_zero]⟩
    letI := finiteLayer (k+1)
    exact Nat.card_le_card_of_injective inc (fun _ _ e => Subtype.ext
      (congrArg (fun t : {x : B // (2^(k+1) : ℕ) • x = 0} => t.1) e))
  have bound (k : ℕ) : S k ≤ Nat.card T := Nat.card_le_card_of_injective _ (inject k)
  obtain ⟨i,pointGrowth⟩ := card_quotient_range_nsmul_pow_succ (A:=A)
  obtain ⟨l,shaGrowth⟩ := eventually_const_of_monotone_of_le S mono (Nat.card T) bound
  let n := max i l
  have dp : D (n+1) = 2^Module.finrank ℤ A * D n := pointGrowth n (le_max_left _ _)
  have sp : S (n+1) = S n := (shaGrowth (n+1) ((le_max_right i l).trans (Nat.le_succ n))).trans
    (shaGrowth n (le_max_right _ _)).symm
  refine ⟨n,Nat.mul_pos (pointPos _) (shaPos _),Nat.mul_pos (pointPos _) (shaPos _),?_⟩
  change D (n+1) * S (n+1) ≤ 2^j * (D n * S n)
  rw [dp,sp,mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) rank)

/-- The n-th power of the stable multiplier divides the entire n-th raw count.
This statement uses no finiteness assumption on either group. -/
theorem stable_power_dvd (A B : Type*) [AddCommGroup A] [AddCommGroup B] (p : ℕ) :
    let X := fun k : ℕ => Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (p^k)).range) *
      Nat.card {x : B // p^k • x = 0}
    let U := (nsmulAddMonoidHom (α:=A) p).range ⊔ ⨆ k : ℕ, (nsmulAddMonoidHom (α:=A) (p^k)).ker
    let V := (nsmulAddMonoidHom (α:=B) p).ker ⊓ ⨅ k : ℕ, (nsmulAddMonoidHom (α:=B) (p^k)).range
    ∀ n, (Nat.card (A ⧸ U) * Nat.card V)^n ∣ X n := by
  intro X U V n
  induction n with
  | zero => exact one_dvd _
  | succ n ih =>
    let U' := (nsmulAddMonoidHom (α:=A) p).range ⊔ (nsmulAddMonoidHom (α:=A) (p^n)).ker
    let V' := (nsmulAddMonoidHom (α:=B) p).ker ⊓ (nsmulAddMonoidHom (α:=B) (p^n)).range
    have ud : Nat.card (A ⧸ U) ∣ Nat.card (A ⧸ U') := AddSubgroup.index_dvd_of_le
      (show U' ≤ U from sup_le_sup_left (le_iSup (fun k : ℕ => (nsmulAddMonoidHom (α:=A) (p^k)).ker) n) _)
    have vd : Nat.card V ∣ Nat.card V' := AddSubgroup.card_dvd_of_le
      (show V ≤ V' from inf_le_inf_left _ (iInf_le (fun k : ℕ => (nsmulAddMonoidHom (α:=B) (p^k)).range) n))
    have step : X (n+1) = (Nat.card (A ⧸ U') * Nat.card V') * X n := descent_step A B p n
    rw [pow_succ',step]
    exact mul_dvd_mul (mul_dvd_mul ud vd) ih

/-- When both first layers are finite, one positive raw count below c^n
is equivalent to the strict inequality on the stable multiplier. -/
theorem one_count_iff (A B : Type*) [AddCommGroup A] [AddCommGroup B] (p c : ℕ)
    (fa : Finite (A ⧸ (nsmulAddMonoidHom (α:=A) p).range))
    (fb : Finite {x : B // p • x = 0}) :
    let X := fun k : ℕ => Nat.card (A ⧸ (nsmulAddMonoidHom (α:=A) (p^k)).range) *
      Nat.card {x : B // p^k • x = 0}
    let U := (nsmulAddMonoidHom (α:=A) p).range ⊔ ⨆ k : ℕ, (nsmulAddMonoidHom (α:=A) (p^k)).ker
    let V := (nsmulAddMonoidHom (α:=B) p).ker ⊓ ⨅ k : ℕ, (nsmulAddMonoidHom (α:=B) (p^k)).range
    let m := Nat.card (A ⧸ U) * Nat.card V
    m < c ↔ ∃ n : ℕ, 0 < n ∧ 0 < X n ∧ X n < c^n := by
  intro X U V m
  constructor
  · intro lt
    obtain ⟨positiveA,i,ai⟩ := quotient_growth A p fa
    obtain ⟨positiveB,j,bj⟩ := torsion_growth B p fb
    let N := max i j + 1
    have xpos (k : ℕ) : 0 < X k := Nat.mul_pos (positiveA _) (positiveB _)
    have step (k : ℕ) (h : N ≤ k) : X (k+1) = m * X k := by
      have da := ai k ((le_max_left i j).trans ((Nat.le_succ _).trans h))
      have db := bj k ((le_max_right i j).trans ((Nat.le_succ _).trans h))
      dsimp only at da db
      dsimp only [X,m,U,V]
      rw [da,db]; ring
    have mpos : 0 < m := Nat.pos_of_ne_zero (fun z => by
      have h := xpos (N+1)
      rw [step N le_rfl,z,zero_mul] at h
      exact (Nat.lt_irrefl 0) h)
    have tail (k : ℕ) : X (N+k) = X N * m^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [← Nat.add_assoc,step _ (Nat.le_add_right _ _),ih,pow_succ]; ring
    have mp : 0 < (m:ℝ) := by exact_mod_cast mpos
    have ratio : 1 < (c:ℝ)/m := (one_lt_div mp).mpr (by exact_mod_cast lt)
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (X N : ℝ) ratio
    rw [div_pow,lt_div_iff₀ (pow_pos mp k)] at hk
    have bound : X N * m^k < c^k := by exact_mod_cast hk
    refine ⟨N+k,by dsimp [N]; omega,xpos _,?_⟩
    rw [tail]
    exact bound.trans_le (Nat.pow_le_pow_right (mpos.trans lt) (Nat.le_add_left _ _))
  · rintro ⟨n,_,pos,small⟩
    by_contra! ge
    exact small.not_ge ((Nat.pow_le_pow_left ge n).trans (Nat.le_of_dvd pos (stable_power_dvd A B p n)))

/-- The low-order arithmetic input. Gross–Zagier and Kolyvagin give the
rank statement and finiteness of Sha for analytic order zero or one; only its
two-primary torsion is needed here. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∀ j : ℕ, j ≤ 1 → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
      Module.Finite ℤ E.Point ∧ Module.finrank ℤ E.Point ≤ j ∧
        Finite {x : E.tateShafarevich // ∃ k : ℕ, (2^k : ℕ) • x = 0}

/-- At higher analytic order, exhibit one positive raw descent count below
the indicated threshold. Its level may depend on the curve and the order. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let X := fun n : ℕ => Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α:=E.Point) (2^n)).range) *
      Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    ∀ j : ℕ, 2 ≤ j → (∀ i < j, iteratedDeriv i F 1 = 0) → iteratedDeriv j F 1 ≠ 0 →
      ∃ n : ℕ, 0 < n ∧ 0 < X n ∧ X n < 2^((j+2)*n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1.H3 := by
  classical
  intro low high E instE N instN f coeff U V r j range
  let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  change iteratedDeriv j F 1 = 0
  by_contra nonzero
  have witness : ∃ i : ℕ, iteratedDeriv i F 1 ≠ 0 := ⟨j,nonzero⟩
  let k := Nat.find witness
  have leading : iteratedDeriv k F 1 ≠ 0 := Nat.find_spec witness
  have earlier : ∀ i < k, iteratedDeriv i F 1 = 0 := by
    intro i less
    by_contra hit
    exact (not_le_of_gt less) (Nat.find_min' witness hit)
  have estimate : r ≤ k+1 := by
    by_cases short : k ≤ 1
    · obtain ⟨fg,rank,finiteSha⟩ := low E N f coeff k short earlier leading
      letI : Module.Finite ℤ E.Point := fg
      obtain ⟨n,h₀,h₁,cap⟩ := transition_of_rank_bound E.Point E.tateShafarevich k rank finiteSha
      have size := bound_of_one_transition E.Point E.tateShafarevich 2 n (2^k) h₀ h₁ cap
      change Nat.card (E.Point ⧸ U) * Nat.card V ≤ 2^k at size
      have logs := Nat.log_mono_right (b:=2) size
      rw [Nat.log_pow (by decide : 1 < 2)] at logs
      exact logs.trans (Nat.le_succ k)
    · obtain ⟨n,_,pos,below⟩ := high E N f coeff k (by omega) earlier leading
      have divisor := stable_power_dvd E.Point E.tateShafarevich 2 n
      have floor := Nat.le_of_dvd pos divisor
      rw [pow_mul] at below
      have strict : Nat.card (E.Point ⧸ U) * Nat.card V < 2^(k+2) := by
        by_contra! ge
        exact below.not_ge ((Nat.pow_le_pow_left ge n).trans floor)
      exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (by omega : k+2 ≠ 0) strict)
  have kj : k ≤ j := Nat.find_min' witness nonzero
  exact (not_le_of_gt range) (estimate.trans (Nat.add_le_add_right kj 1))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1
