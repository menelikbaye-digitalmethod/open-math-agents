import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

/-!
A reduction of the Taylor-order comparison to two first-level finiteness theorems
and an equality of orders involving fixed groups. For an abelian group A the
successive multipliers of |A/2ⁿA| and |A[2ⁿ]| stabilize under the respective
first-level finiteness assumptions. Their limits are the orders of
A/(2A + A[2^∞]) and A[2] ∩ ⋂ₙ 2ⁿA. The proofs below identify both multipliers
without assuming finite generation or finiteness of the full torsion group.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2
-- Credit: @olenzma

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2

/-- Weak Mordell–Weil at 2. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)

/-- The 2-torsion in Sha is finite, as would follow from finiteness of the 2-Selmer group. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Compare the first nonzero Taylor coefficient with two fixed groups. The
first quotient removes all rational 2-power torsion before reduction modulo 2.
The second group consists of the elements of Sha[2] divisible by every power of 2 in Sha. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ∃ a : ℕ, (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∧
      2^a = Nat.card (E.Point ⧸ U) * Nat.card V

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

/-- The quotient pⁿA/pⁿ⁺¹A has order [A : pA + A[pⁿ]]. The subgroups
pA + A[pⁿ] increase and stabilize when pA has finite index. -/
theorem quotient_growth (A : Type*) [AddCommGroup A] (p : ℕ)
    (hfin : Finite (A ⧸ (nsmulAddMonoidHom (α := A) p).range)) :
    let U := (nsmulAddMonoidHom (α := A) p).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (p^n)).ker
    let D := fun n : ℕ ↦ Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) (p^n)).range)
    (∀ n, 0 < D n) ∧ ∃ N, ∀ n ≥ N, D (n+1) = Nat.card (A ⧸ U) * D n := by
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
  have mono : Monotone B := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hB, hB]
    apply sup_le_sup_left
    intro x hx
    change p^(n+1) • x = 0
    rw [pow_succ', mul_smul, show p^n • x = 0 from hx, smul_zero]
  have pos n : 0 < (B n).index := by
    have h : (nsmulAddMonoidHom (α := A) p).range ≤ B n := (hB n).symm ▸ le_sup_left
    exact Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le h)
      (@Nat.card_pos (A ⧸ (nsmulAddMonoidHom (α := A) p).range) _ hfin)
  constructor
  · intro n
    change 0 < (R n).index
    induction n with
    | zero =>
      have hr : R 0 = ⊤ := by
        apply AddMonoidHom.range_eq_top.mpr
        intro x
        exact ⟨x, by change (p^0) • x = x; simp⟩
      rw [hr, AddSubgroup.index_top]
      decide
    | succ n ih => rw [step]; exact Nat.mul_pos (pos _) ih
  · let k (n : ℕ) := (B n).index
    obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty k)
    have stab {n : ℕ} (hn : N ≤ n) : B N = B n := by
      have : (B N).FiniteIndex := ⟨(pos N).ne'⟩
      apply (mono hn).eq_of_not_lt
      exact fun h ↦ (hN.trans_le (Nat.sInf_le ⟨n, rfl⟩)).not_gt (AddSubgroup.index_strictAnti h)
    have hlim : (⨆ n, B n) = B N := by
      apply le_antisymm _ (le_iSup _ N)
      apply iSup_le
      intro n
      exact (mono (le_max_right N n)).trans (stab (le_max_left N n)).symm.le
    refine ⟨N, fun n hn ↦ ?_⟩
    change (R (n+1)).index = _ * (R n).index
    rw [step, ← stab hn, ← hlim]
    simp only [hB, ← sup_iSup, AddSubgroup.index_eq_card]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 h3 E hE N hN f hc
  obtain ⟨a, hlo, hne, ha⟩ := h3 E N f hc
  obtain ⟨dpos, Nd, hd⟩ := quotient_growth E.Point 2 (h1 E)
  obtain ⟨spos, Ns, hs⟩ := torsion_growth E.tateShafarevich 2 (h2 E)
  refine ⟨a, hlo, hne, max Nd Ns, fun n hn ↦ ⟨(Nat.mul_pos (dpos n) (spos n)).ne', ?_⟩⟩
  rw [hd n ((le_max_left _ _).trans hn), hs n ((le_max_right _ _).trans hn), ha]
  ring

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2
