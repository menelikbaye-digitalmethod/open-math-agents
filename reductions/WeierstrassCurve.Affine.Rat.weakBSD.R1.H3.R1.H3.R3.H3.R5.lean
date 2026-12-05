import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

/-! A finite descent and Taylor-derivative criterion for the cofinal BSD comparison.

At each descent level the first hypothesis asks for some nonzero derivative
of sufficiently small order. At just one level the second asks for enough
vanishing derivatives. The first nonzero Taylor order then realizes the minimum
of the finite descent bounds. Neither test requires knowing a stabilization index.

The image-and-kernel argument comes from @olenzma (desk note #485751), as
credited in @borisgith's merged parent. Credit for this reduction: @Cameron-Lyons.
-/
-- uses note #485751
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R5
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3

private theorem jets (A : Type*) [AddCommGroup A] (v : ℕ → ℂ) (D T : ℕ) :
    let size := fun n : ℕ => Nat.card {x : A // (2^n : ℕ) • x = 0}
    (∀ m, ∃ j, v j ≠ 0 ∧ (2^j*T)*size m ≤ D*size (m+1)) →
    (∃ m j, (∀ i < j, v i = 0) ∧ 0 < D*size (m+1) ∧
        D*size (m+1) ≤ (2^j*T)*size m) →
    ∃ a : ℕ, (∀ i < a, v i = 0) ∧ v a ≠ 0 ∧
        ∃ C : ℕ, ∀ K, ∃ n ≥ K, D^n*size n ≤ C*(2^a*T)^n ∧ (2^a*T)^n ≤ C*(D^n*size n) := by
  classical
  intro size upper lower
  let p : ℕ := 2
  let imageLevel (n : ℕ) := (nsmulAddMonoidHom (α := A) p).ker ⊓
    (nsmulAddMonoidHom (α := A) (p^n)).range
  let multiplier (n : ℕ) := Nat.card (imageLevel n)
  have exact_step (n : ℕ) : size (n+1) = multiplier n * size n := by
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
    exact step n

  have decreases (hfin : Finite {x : A // p • x = 0}) : Antitone (multiplier) := by
    let : Finite (nsmulAddMonoidHom (α := A) p).ker := hfin
    let fin (n : ℕ) : Finite (imageLevel n) := Finite.of_injective _
      (AddSubgroup.inclusion_injective (show imageLevel n ≤ (nsmulAddMonoidHom (α:=A) p).ker from inf_le_left))
    have anti : Antitone (fun n : ℕ => (nsmulAddMonoidHom (α := A) (p^n)).range) :=
      antitone_nat_of_succ_le (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le (A:=A) p)
    intro i j hij
    exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective
      (show imageLevel j ≤ imageLevel i from inf_le_inf_left _ (anti hij)))

  let Window (s : ℕ → ℕ) (D B : ℕ) :=
    ∃ C : ℕ, ∀ K, ∃ n ≥ K, D^n*s n ≤ C*B^n ∧ B^n ≤ C*(D^n*s n)

  /- The comparison base is the attained minimum of the finite-level bases. -/
  have window_iff_least (hfin : Finite {x : A // p • x = 0}) {D B : ℕ}
      (hD : 0 < D) (hB : 0 < B) : Window (size) D B ↔
      IsLeast (Set.range (fun n => D * multiplier n)) B := by
    have pos : ∀ n, 0 < size n := (torsion_growth A p hfin).1
    obtain ⟨m,hm⟩ := Nat.sInf_mem (Set.range_nonempty (multiplier))
    have min (n : ℕ) : multiplier m ≤ multiplier n := by
      rw [hm]; exact Nat.sInf_le ⟨n,rfl⟩
    have tail (n : ℕ) (hn : m ≤ n) : 0 < size n ∧
        size (n+1) = multiplier m * size n := by
      have eq := le_antisymm (decreases hfin hn) (min n)
      exact ⟨pos n, by rw [exact_step,eq]⟩
    have mpos : 0 < multiplier m := by
      have z := pos (m+1)
      rw [exact_step] at z
      exact Nat.pos_of_mul_pos_right z
    have least : IsLeast (Set.range (fun n => D * multiplier n)) (D*multiplier m) :=
      ⟨⟨m,rfl⟩, fun _ ⟨n,he⟩ => he ▸ Nat.mul_le_mul_left D (min n)⟩
    constructor
    · rintro ⟨C,win⟩
      have eq := identify_sha_rate hD hB mpos tail win
      exact eq ▸ least
    · intro h
      exact window_of_rate hD hB tail (least.unique h)

  let Fits (s : ℕ → ℕ) (D B : ℕ) : Prop :=
    (∀ n, B * s n ≤ D * s (n+1)) ∧ ∃ m, B * s m = D * s (m+1)

  have window_iff_fits (hfin : Finite {x : A // p • x = 0}) {D B : ℕ}
      (hD : 0 < D) : Window (size) D B ↔ Fits (size) D B := by
    have pos : ∀ n, 0 < size n := (torsion_growth A p hfin).1
    by_cases hB : 0 < B
    · rw [window_iff_least hfin hD hB]
      have step (n : ℕ) : D * size (n+1) = (D * multiplier n) * size n := by
        rw [exact_step,Nat.mul_assoc]
      constructor
      · rintro ⟨⟨m,hm⟩,lo⟩
        exact ⟨fun n => by rw [step]; exact Nat.mul_le_mul_right _ (lo ⟨n,rfl⟩),
          m,by rw [step]; exact congrArg (fun k => k * size m) hm.symm⟩
      · rintro ⟨lo,m,hm⟩
        rw [step] at hm
        have e := Nat.eq_of_mul_eq_mul_right (pos m) hm
        refine ⟨⟨m,e.symm⟩,?_⟩
        rintro _ ⟨n,rfl⟩
        exact Nat.le_of_mul_le_mul_right (step n ▸ lo n) (pos n)
    · obtain rfl : B = 0 := by omega
      constructor
      · rintro ⟨C,win⟩
        obtain ⟨n,hn,h,_⟩ := win 1
        have zero : 0^n = 0 := Nat.zero_pow (by omega)
        simp only [zero,Nat.mul_zero,Nat.le_zero] at h
        exact False.elim ((Nat.mul_pos (pow_pos hD _) (pos n)).ne' h)
      · rintro ⟨_,m,hm⟩
        rw [Nat.zero_mul] at hm
        exact False.elim ((Nat.mul_pos hD (pos _)).ne' hm.symm)
  obtain ⟨m,j,van,pos,at_m⟩ := lower
  have dpos : 0 < D := Nat.pos_of_mul_pos_right pos
  have cardpos : 0 < size (m+1) := Nat.pos_of_mul_pos_left pos
  have large : Finite {x : A // (2:ℕ)^(m+1) • x=0} := Nat.finite_of_card_ne_zero cardpos.ne'
  let inc (x : {x : A // (2:ℕ) • x=0}) : {x : A // (2:ℕ)^(m+1) • x=0} :=
    ⟨x.val,by rw [pow_succ,mul_smul,x.property,smul_zero]⟩
  have small : Finite {x : A // (2:ℕ) • x=0} := Finite.of_injective inc
    (fun x y h => Subtype.ext (congrArg (fun t : {x : A // (2:ℕ)^(m+1) • x=0} => t.val) h))
  obtain ⟨j₀,nz,_⟩ := upper 0
  have ex : ∃ i, v i ≠ 0 := ⟨j₀,nz⟩
  let a := Nat.find ex
  have nz_a : v a ≠ 0 := Nat.find_spec ex
  have first (i : ℕ) (hi : i<a) : v i=0 := by
    by_contra h
    exact (Nat.not_le_of_gt hi) (Nat.find_min' ex h)
  have ja : j≤a := by
    by_contra! h
    exact nz_a (van a h)
  refine ⟨a,first,nz_a,(window_iff_fits small dpos).mpr ?_⟩
  have all_le (n : ℕ) : (2^a*T)*size n ≤ D*size (n+1) := by
    obtain ⟨i,nonzero,ub⟩ := upper n
    have le : a ≤ i := Nat.find_min' ex nonzero
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right T (Nat.pow_le_pow_right (by decide) le))).trans ub
  refine ⟨all_le,m,le_antisymm (all_le m) ?_⟩
  exact at_m.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right T (Nat.pow_le_pow_right (by decide) ja)))


/-- A nonvanishing derivative below each finite descent bound. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    let v := fun j : ℕ => iteratedDeriv j (ModularForm.L (two_pos : (0:ℤ)<2) f) 1
    ∀ m, ∃ j, v j ≠ 0 ∧ (2^j*T)*s m ≤ D*s (m+1)

/-- A single finite descent whose lower-order derivatives vanish. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let s := fun n : ℕ => Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
    let v := fun j : ℕ => iteratedDeriv j (ModularForm.L (two_pos : (0:ℤ)<2) f) 1
    ∃ m j, (∀ i < j, v i = 0) ∧ 0 < D*s (m+1) ∧ D*s (m+1) ≤ (2^j*T)*s m

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3.H3 := by
  intro upper lower E _ N _ f matchf
  exact jets E.tateShafarevich _ _ _ (upper E N f matchf) (lower E N f matchf)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R5
