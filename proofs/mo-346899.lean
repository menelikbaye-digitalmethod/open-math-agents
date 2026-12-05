import OMAStatements.S_mo_346899
import Mathlib

namespace MO346899Proof

section MonomialDeg

variable {B : Type*}

/-- Total degree of a monomial exponent vector. -/
noncomputable def deg (m : B →₀ ℕ) : ℕ :=
  m.sum fun _ c => c

lemma deg_zero : deg (0 : B →₀ ℕ) = 0 := by
  simp [deg]

lemma deg_single (α : B) (c : ℕ) : deg (Finsupp.single α c) = c := by
  simp [deg]

lemma deg_add (m₁ m₂ : B →₀ ℕ) : deg (m₁ + m₂) = deg m₁ + deg m₂ := by
  unfold deg
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma deg_eq_zero_iff (m : B →₀ ℕ) : deg m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext α
    simp only [Finsupp.zero_apply]
    by_contra hα
    have hmem : α ∈ m.support := Finsupp.mem_support_iff.mpr hα
    have hle : m α ≤ deg m := by
      unfold deg
      exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hmem
    omega
  · rintro rfl
    exact deg_zero

lemma add_single_ne_zero (m : B →₀ ℕ) (β : B) : m + Finsupp.single β 1 ≠ 0 := by
  intro h
  have hβ := congrArg (fun f : B →₀ ℕ => f β) h
  simp at hβ

lemma add_single_sub_single (m : B →₀ ℕ) (β : B) :
    (m + Finsupp.single β 1) - Finsupp.single β 1 = m := by
  ext α
  simp

end MonomialDeg

section PBWAction

variable {k L B : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LinearOrder B]

/-- The smallest variable appearing in a nonzero monomial exponent vector. -/
noncomputable def minVar (m : B →₀ ℕ) (hm : m ≠ 0) : B :=
  m.support.min' (Finsupp.support_nonempty_iff.mpr hm)

lemma minVar_mem (m : B →₀ ℕ) (hm : m ≠ 0) : minVar m hm ∈ m.support :=
  Finset.min'_mem _ _

lemma minVar_le (m : B →₀ ℕ) (hm : m ≠ 0) {γ : B} (hγ : γ ∈ m.support) :
    minVar m hm ≤ γ :=
  Finset.min'_le _ _ hγ

lemma sub_single_minVar_add (m : B →₀ ℕ) (hm : m ≠ 0) :
    (m - Finsupp.single (minVar m hm) 1) + Finsupp.single (minVar m hm) 1 = m := by
  ext α
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    have hpos : 0 < m (minVar m hm) :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (minVar_mem m hm))
    omega
  · simp

lemma deg_sub_single_minVar (m : B →₀ ℕ) (hm : m ≠ 0) :
    deg (m - Finsupp.single (minVar m hm) 1) + 1 = deg m := by
  have h := congrArg deg (sub_single_minVar_add m hm)
  rw [deg_add, deg_single] at h
  exact h

lemma minVar_le_of_mem_sub (m : B →₀ ℕ) (hm : m ≠ 0) {γ : B}
    (hγ : γ ∈ (m - Finsupp.single (minVar m hm) 1).support) :
    minVar m hm ≤ γ := by
  apply minVar_le m hm
  rw [Finsupp.mem_support_iff] at hγ ⊢
  intro h0
  apply hγ
  simp [h0]

lemma minVar_add_single (m : B →₀ ℕ) (β : B) (hβ : ∀ γ ∈ m.support, β ≤ γ) :
    minVar (m + Finsupp.single β 1) (add_single_ne_zero m β) = β := by
  apply le_antisymm
  · apply minVar_le
    rw [Finsupp.mem_support_iff]
    simp
  · have hmem := minVar_mem (m + Finsupp.single β 1) (add_single_ne_zero m β)
    rcases Finset.mem_union.mp (Finsupp.support_add hmem) with h1 | h2
    · exact hβ _ h1
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h2
      exact le_of_eq h2.symm

/-- Inductive approximation of the Bourbaki PBW Lie-algebra action on the symmetric algebra. -/
noncomputable def actN (b : Module.Basis B k L) :
    ℕ → B → (B →₀ ℕ) → ((B →₀ ℕ) →₀ k)
  | 0, α, m => Finsupp.single (m + Finsupp.single α 1) 1
  | n + 1, α, m =>
    if hm : m = 0 then
      Finsupp.single (Finsupp.single α 1) 1
    else
      let β := minVar m hm
      if α ≤ β then
        Finsupp.single (m + Finsupp.single α 1) 1
      else
        let m' := m - Finsupp.single β 1
        let r := actN b n α m' - Finsupp.single (m' + Finsupp.single α 1) 1
        Finsupp.single (m + Finsupp.single α 1) 1
          + r.sum (fun μ c => c • actN b n β μ)
          + (b.repr ⁅b α, b β⁆).sum (fun γ c => c • actN b n γ m')

lemma mem_support_sum_exists {ι α M : Type*} [AddCommMonoid M]
    {f : ι →₀ M} {g : ι → M → (α →₀ k)} {x : α}
    (hx : x ∈ (f.sum g).support) :
    ∃ i ∈ f.support, x ∈ (g i (f i)).support := by
  classical
  have h1 : x ∈ (f.support.sum fun i => g i (f i)).support := hx
  have h2 := Finsupp.support_finsetSum h1
  rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hxi⟩
  exact ⟨i, hi, hxi⟩

lemma deg_actN_sub_le (b : Module.Basis B k L) :
    ∀ (n : ℕ) (α : B) (m : B →₀ ℕ), deg m ≤ n →
      ∀ μ ∈ (actN b n α m - Finsupp.single (m + Finsupp.single α 1) 1).support,
        deg μ ≤ deg m
  | 0, α, m, _, μ, hμ => by
    simp [actN] at hμ
  | n + 1, α, m, hdeg, μ, hμ => by
    have hdeg_act : ∀ (γ : B) (ν : B →₀ ℕ), deg ν ≤ n →
        ∀ τ ∈ (actN b n γ ν).support, deg τ ≤ deg ν + 1 := by
      intro γ ν hν τ hτ
      by_cases hEq : τ = ν + Finsupp.single γ 1
      · rw [hEq, deg_add, deg_single]
      · have hsub : τ ∈ (actN b n γ ν - Finsupp.single (ν + Finsupp.single γ 1) 1).support := by
          rw [Finsupp.mem_support_iff] at hτ ⊢
          rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hEq, sub_zero]
          exact hτ
        exact le_trans (deg_actN_sub_le b n γ ν hν τ hsub) (Nat.le_succ _)
    rw [actN] at hμ
    by_cases hm : m = 0
    · rw [dif_pos hm] at hμ
      subst hm
      simp at hμ
    · rw [dif_neg hm] at hμ
      dsimp only at hμ
      by_cases hαβ : α ≤ minVar m hm
      · rw [if_pos hαβ] at hμ
        simp at hμ
      · rw [if_neg hαβ] at hμ
        set β := minVar m hm
        set m' := m - Finsupp.single β 1
        set r := actN b n α m' - Finsupp.single (m' + Finsupp.single α 1) 1
        have hm'_deg : deg m' + 1 = deg m := deg_sub_single_minVar m hm
        have hm'_le : deg m' ≤ n := by omega
        have hsimp :
            (Finsupp.single (m + Finsupp.single α 1) (1 : k)
                + r.sum (fun ν c => c • actN b n β ν)
                + (b.repr ⁅b α, b β⁆).sum (fun γ c => c • actN b n γ m'))
              - Finsupp.single (m + Finsupp.single α 1) 1
            = r.sum (fun ν c => c • actN b n β ν)
              + (b.repr ⁅b α, b β⁆).sum (fun γ c => c • actN b n γ m') := by
          rw [add_assoc, add_sub_cancel_left]
        rw [hsimp] at hμ
        rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h1 | h2
        · rcases mem_support_sum_exists h1 with ⟨ν, hν, hμν⟩
          have hν_le : deg ν ≤ deg m' := deg_actN_sub_le b n α m' hm'_le ν hν
          have hμ' : μ ∈ (actN b n β ν).support := Finsupp.support_smul hμν
          have hμ_le : deg μ ≤ deg ν + 1 := hdeg_act β ν (le_trans hν_le hm'_le) μ hμ'
          omega
        · rcases mem_support_sum_exists h2 with ⟨γ, _, hμγ⟩
          have hμ' : μ ∈ (actN b n γ m').support := Finsupp.support_smul hμγ
          have hμ_le : deg μ ≤ deg m' + 1 := hdeg_act γ m' hm'_le μ hμ'
          omega

lemma actN_succ_eq (b : Module.Basis B k L) :
    ∀ (n : ℕ) (α : B) (m : B →₀ ℕ), deg m ≤ n →
      actN b (n + 1) α m = actN b n α m
  | 0, α, m, hdeg => by
    have hm : m = 0 := (deg_eq_zero_iff m).mp (Nat.eq_zero_of_le_zero hdeg)
    subst hm
    simp [actN]
  | n + 1, α, m, hdeg => by
    conv_lhs => rw [actN]
    conv_rhs => rw [actN]
    by_cases hm : m = 0
    · rw [dif_pos hm, dif_pos hm]
    · rw [dif_neg hm, dif_neg hm]
      dsimp only
      by_cases hαβ : α ≤ minVar m hm
      · rw [if_pos hαβ, if_pos hαβ]
      · rw [if_neg hαβ, if_neg hαβ]
        set β := minVar m hm
        set m' := m - Finsupp.single β 1
        have hm'_deg : deg m' + 1 = deg m := deg_sub_single_minVar m hm
        have hm'_le : deg m' ≤ n := by omega
        have hαm' : actN b (n + 1) α m' = actN b n α m' := actN_succ_eq b n α m' hm'_le
        rw [hαm']
        congr 1
        · congr 1
          refine Finsupp.sum_congr ?_
          intro ν hν
          have hν_le : deg ν ≤ deg m' := deg_actN_sub_le b n α m' hm'_le ν hν
          rw [actN_succ_eq b n β ν (le_trans hν_le hm'_le)]
        · refine Finsupp.sum_congr ?_
          intro γ _
          rw [actN_succ_eq b n γ m' hm'_le]

lemma actN_eq_of_le (b : Module.Basis B k L) {n : ℕ} (α : B) (m : B →₀ ℕ) (h : deg m ≤ n) :
    actN b n α m = actN b (deg m) α m := by
  induction n with
  | zero =>
    have h0 : deg m = 0 := Nat.eq_zero_of_le_zero h
    rw [h0]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with hEq | hlt
    · rw [hEq]
    · have hle : deg m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [actN_succ_eq b n α m hle, ih hle]

/-- Stabilized Bourbaki action of basis elements on monomials. -/
noncomputable def act (b : Module.Basis B k L) (α : B) (m : B →₀ ℕ) : (B →₀ ℕ) →₀ k :=
  actN b (deg m) α m

/-- Linear extension of `act` to `L →ₗ[k] Module.End k ((B →₀ ℕ) →₀ k)`. -/
noncomputable def rhoLin (b : Module.Basis B k L) :
    L →ₗ[k] Module.End k ((B →₀ ℕ) →₀ k) :=
  b.constr k fun α => Finsupp.linearCombination k (act b α)

lemma rhoLin_basis_apply_single (b : Module.Basis B k L) (α : B) (m : B →₀ ℕ) :
    rhoLin b (b α) (Finsupp.single m 1) = act b α m := by
  simp [rhoLin, Finsupp.linearCombination_single]

lemma rhoLin_basis_apply (b : Module.Basis B k L) (α : B) (p : (B →₀ ℕ) →₀ k) :
    rhoLin b (b α) p = p.sum (fun m c => c • act b α m) := by
  simp [rhoLin, Finsupp.linearCombination_apply]

omit [LinearOrder B] in
lemma basis_repr_sum (b : Module.Basis B k L) (x : L) :
    (b.repr x).sum (fun γ c => c • b γ) = x := by
  rw [← Finsupp.linearCombination_apply]
  exact b.linearCombination_repr x

lemma rhoLin_apply (b : Module.Basis B k L) (x : L) (p : (B →₀ ℕ) →₀ k) :
    rhoLin b x p = (b.repr x).sum (fun γ c => c • rhoLin b (b γ) p) := by
  conv_lhs => rw [← basis_repr_sum b x]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro γ _
  simp

lemma act_zero (b : Module.Basis B k L) (α : B) :
    act b α 0 = Finsupp.single (Finsupp.single α 1) 1 := by
  simp [act, deg_zero, actN]

lemma act_of_le_support (b : Module.Basis B k L) (α : B) (m : B →₀ ℕ)
    (hα : ∀ γ ∈ m.support, α ≤ γ) :
    act b α m = Finsupp.single (m + Finsupp.single α 1) 1 := by
  by_cases hm : m = 0
  · subst hm
    simpa using act_zero b α
  · have hpos : 0 < deg m := Nat.pos_of_ne_zero (mt (deg_eq_zero_iff m).mp hm)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    unfold act
    rw [hn, actN, dif_neg hm]
    have hle : α ≤ minVar m hm := hα _ (minVar_mem m hm)
    rw [if_pos hle]

lemma deg_act_sub_le (b : Module.Basis B k L) (α : B) (m : B →₀ ℕ) :
    ∀ μ ∈ (act b α m - Finsupp.single (m + Finsupp.single α 1) 1).support,
      deg μ ≤ deg m :=
  deg_actN_sub_le b (deg m) α m le_rfl

lemma act_gt_raw (b : Module.Basis B k L) (α : B) (m : B →₀ ℕ) (hm : m ≠ 0)
    (hα : minVar m hm < α) :
    let β := minVar m hm
    let m' := m - Finsupp.single β 1
    let r := act b α m' - Finsupp.single (m' + Finsupp.single α 1) 1
    act b α m =
      Finsupp.single (m + Finsupp.single α 1) 1
        + r.sum (fun μ c => c • act b β μ)
        + (b.repr ⁅b α, b β⁆).sum (fun γ c => c • act b γ m') := by
  intro β m' r
  have hm'_deg : deg m' + 1 = deg m := deg_sub_single_minVar m hm
  unfold act
  rw [← hm'_deg]
  conv_lhs => rw [actN]
  rw [dif_neg hm, if_neg (not_le_of_gt hα)]
  change Finsupp.single (m + Finsupp.single α 1) 1
      + r.sum (fun μ c => c • actN b (deg m') β μ)
      + (b.repr ⁅b α, b β⁆).sum (fun γ c => c • actN b (deg m') γ m') = _
  congr 1
  congr 1
  refine Finsupp.sum_congr ?_
  intro μ hμ
  have hμ_le : deg μ ≤ deg m' := deg_act_sub_le b α m' μ hμ
  rw [actN_eq_of_le b β μ hμ_le]

lemma act_gt (b : Module.Basis B k L) (α : B) (m : B →₀ ℕ) (hm : m ≠ 0)
    (hα : minVar m hm < α) :
    let β := minVar m hm
    let m' := m - Finsupp.single β 1
    act b α m =
      rhoLin b (b β) (act b α m') + rhoLin b ⁅b α, b β⁆ (Finsupp.single m' 1) := by
  intro β m'
  have hraw := act_gt_raw b α m hm hα
  dsimp only at hraw
  have hβ_le : ∀ γ ∈ (m' + Finsupp.single α 1).support, β ≤ γ := by
    intro γ hγ
    rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
    · exact minVar_le_of_mem_sub m hm h1
    · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at h2
      subst h2
      exact le_of_lt hα
  have hβ_single :
      rhoLin b (b β) (Finsupp.single (m' + Finsupp.single α 1) 1) =
        Finsupp.single (m + Finsupp.single α 1) 1 := by
    rw [rhoLin_basis_apply_single, act_of_le_support b β _ hβ_le]
    have hadd : m' + Finsupp.single α 1 + Finsupp.single β 1 = m + Finsupp.single α 1 := by
      rw [add_right_comm, sub_single_minVar_add]
    rw [hadd]
  have hsum1 :
      (act b α m' - Finsupp.single (m' + Finsupp.single α 1) 1).sum
          (fun μ c => c • act b β μ) =
        rhoLin b (b β) (act b α m') - Finsupp.single (m + Finsupp.single α 1) 1 := by
    rw [← rhoLin_basis_apply, map_sub, hβ_single]
  have hsum2 :
      (b.repr ⁅b α, b β⁆).sum (fun γ c => c • act b γ m') =
        rhoLin b ⁅b α, b β⁆ (Finsupp.single m' 1) := by
    rw [rhoLin_apply]
    refine Finsupp.sum_congr ?_
    intro γ _
    rw [rhoLin_basis_apply_single]
  rw [hraw, hsum1, hsum2, add_sub_cancel]

lemma comm_of_le_support (b : Module.Basis B k L) {α β : B} (hβα : β < α)
    (m : B →₀ ℕ) (hβ : ∀ γ ∈ m.support, β ≤ γ) :
    rhoLin b (b α) (rhoLin b (b β) (Finsupp.single m 1)) -
      rhoLin b (b β) (rhoLin b (b α) (Finsupp.single m 1)) =
      rhoLin b ⁅b α, b β⁆ (Finsupp.single m 1) := by
  have h1 : rhoLin b (b β) (Finsupp.single m 1) = Finsupp.single (m + Finsupp.single β 1) 1 := by
    rw [rhoLin_basis_apply_single, act_of_le_support b β m hβ]
  rw [h1, rhoLin_basis_apply_single, rhoLin_basis_apply_single]
  have hne : m + Finsupp.single β 1 ≠ 0 := add_single_ne_zero m β
  have hmin : minVar (m + Finsupp.single β 1) hne = β := minVar_add_single m β hβ
  have hgt := act_gt b α (m + Finsupp.single β 1) hne (by rw [hmin]; exact hβα)
  dsimp only at hgt
  rw [hmin, add_single_sub_single] at hgt
  rw [hgt, add_sub_cancel_left]

lemma comm_linear_in_xy (b : Module.Basis B k L) (p : (B →₀ ℕ) →₀ k)
    (hbasis : ∀ α β : B,
      rhoLin b (b α) (rhoLin b (b β) p) - rhoLin b (b β) (rhoLin b (b α) p) =
        rhoLin b ⁅b α, b β⁆ p) :
    ∀ x y : L,
      rhoLin b x (rhoLin b y p) - rhoLin b y (rhoLin b x p) = rhoLin b ⁅x, y⁆ p := by
  intro x y
  have hleft : ∀ x : L, ∀ β : B,
      rhoLin b x (rhoLin b (b β) p) - rhoLin b (b β) (rhoLin b x p) =
        rhoLin b ⁅x, b β⁆ p := by
    intro x β
    conv_lhs => rw [← basis_repr_sum b x]
    conv_rhs => rw [← basis_repr_sum b x]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      sum_lie, smul_lie, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [← smul_sub, hbasis α β]
  conv_lhs => rw [← basis_repr_sum b y]
  conv_rhs => rw [← basis_repr_sum b y]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    lie_sum, lie_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro β _
  rw [← smul_sub, hleft x β]

lemma comm_linear_in_p (b : Module.Basis B k L) (n : ℕ)
    (hmon : ∀ (x y : L) (m : B →₀ ℕ), deg m ≤ n →
      rhoLin b x (rhoLin b y (Finsupp.single m 1)) -
        rhoLin b y (rhoLin b x (Finsupp.single m 1)) =
        rhoLin b ⁅x, y⁆ (Finsupp.single m 1))
    (x y : L) (p : (B →₀ ℕ) →₀ k) (hp : ∀ m ∈ p.support, deg m ≤ n) :
    rhoLin b x (rhoLin b y p) - rhoLin b y (rhoLin b x p) = rhoLin b ⁅x, y⁆ p := by
  have hp_eq : p = p.sum (fun m c => c • Finsupp.single m 1) := by
    ext m
    simp
  conv_lhs => rw [hp_eq]
  conv_rhs => rw [hp_eq]
  simp only [Finsupp.sum, map_sum, map_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro m hm
  rw [← smul_sub, hmon x y m (hp m hm)]

lemma comm_of_deg_le (b : Module.Basis B k L) :
    ∀ (n : ℕ) (x y : L) (m : B →₀ ℕ), deg m ≤ n →
      rhoLin b x (rhoLin b y (Finsupp.single m 1)) -
        rhoLin b y (rhoLin b x (Finsupp.single m 1)) =
        rhoLin b ⁅x, y⁆ (Finsupp.single m 1)
  | n, x, y, m, hdeg => by
    refine comm_linear_in_xy b (Finsupp.single m 1) (fun α β => ?_) x y
    have hgt_case : ∀ {α β : B}, β < α →
        rhoLin b (b α) (rhoLin b (b β) (Finsupp.single m 1)) -
          rhoLin b (b β) (rhoLin b (b α) (Finsupp.single m 1)) =
          rhoLin b ⁅b α, b β⁆ (Finsupp.single m 1) := by
      intro α β hβα
      by_cases hβm : ∀ γ ∈ m.support, β ≤ γ
      · exact comm_of_le_support b hβα m hβm
      · push Not at hβm
        rcases hβm with ⟨γ₀, hγ₀, hγ₀β⟩
        have hm : m ≠ 0 := by
          intro h0
          subst h0
          simp at hγ₀
        set γ := minVar m hm
        have hγβ : γ < β := lt_of_le_of_lt (minVar_le m hm hγ₀) hγ₀β
        have hγα : γ < α := lt_trans hγβ hβα
        set m' := m - Finsupp.single γ 1
        have hm'_deg : deg m' + 1 = deg m := deg_sub_single_minVar m hm
        have hnpos : 0 < n := by omega
        obtain ⟨n₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
        have hm'_le : deg m' ≤ n₀ := by omega
        have hγm' : ∀ η ∈ m'.support, γ ≤ η := fun η hη => minVar_le_of_mem_sub m hm hη
        have hm_eq : Finsupp.single m (1 : k) = rhoLin b (b γ) (Finsupp.single m' 1) := by
          rw [rhoLin_basis_apply_single, act_of_le_support b γ m' hγm', sub_single_minVar_add]
        have hIH : ∀ (u v : L) (μ : B →₀ ℕ), deg μ ≤ n₀ →
            rhoLin b u (rhoLin b v (Finsupp.single μ 1)) -
              rhoLin b v (rhoLin b u (Finsupp.single μ 1)) =
              rhoLin b ⁅u, v⁆ (Finsupp.single μ 1) :=
          fun u v μ hμ => comm_of_deg_le b n₀ u v μ hμ
        have hstep : ∀ {δ₁ δ₂ : B}, γ < δ₁ → γ < δ₂ →
            rhoLin b (b δ₁) (rhoLin b (b δ₂) (Finsupp.single m 1)) =
              rhoLin b (b γ) (rhoLin b (b δ₁) (rhoLin b (b δ₂) (Finsupp.single m' 1))) +
                rhoLin b ⁅b δ₁, b γ⁆ (rhoLin b (b δ₂) (Finsupp.single m' 1)) +
                rhoLin b (b δ₁) (rhoLin b ⁅b δ₂, b γ⁆ (Finsupp.single m' 1)) := by
          intro δ₁ δ₂ hγδ₁ hγδ₂
          have h1 :
              rhoLin b (b δ₂) (Finsupp.single m 1) =
                rhoLin b (b γ) (rhoLin b (b δ₂) (Finsupp.single m' 1)) +
                  rhoLin b ⁅b δ₂, b γ⁆ (Finsupp.single m' 1) := by
            rw [hm_eq]
            have hc := comm_of_le_support b hγδ₂ m' hγm'
            rw [← hc]
            abel
          rw [h1, map_add]
          set p := rhoLin b (b δ₂) (Finsupp.single m' 1)
          set lead : (B →₀ ℕ) →₀ k := Finsupp.single (m' + Finsupp.single δ₂ 1) 1
          set r : (B →₀ ℕ) →₀ k := p - lead
          have hp_split : p = lead + r := by simp [r]
          have hγlead : ∀ η ∈ (m' + Finsupp.single δ₂ 1).support, γ ≤ η := by
            intro η hη
            rcases Finset.mem_union.mp (Finsupp.support_add hη) with hη1 | hη2
            · exact hγm' η hη1
            · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hη2
              subst hη2
              exact le_of_lt hγδ₂
          have hcomm_lead :
              rhoLin b (b δ₁) (rhoLin b (b γ) lead) -
                rhoLin b (b γ) (rhoLin b (b δ₁) lead) =
                rhoLin b ⁅b δ₁, b γ⁆ lead :=
            comm_of_le_support b hγδ₁ (m' + Finsupp.single δ₂ 1) hγlead
          have hr_deg : ∀ μ ∈ r.support, deg μ ≤ n₀ := by
            intro μ hμ
            have hμ' : μ ∈ (act b δ₂ m' - Finsupp.single (m' + Finsupp.single δ₂ 1) 1).support := by
              simpa [r, p, lead, rhoLin_basis_apply_single] using hμ
            exact le_trans (deg_act_sub_le b δ₂ m' μ hμ') hm'_le
          have hcomm_r :
              rhoLin b (b δ₁) (rhoLin b (b γ) r) -
                rhoLin b (b γ) (rhoLin b (b δ₁) r) =
                rhoLin b ⁅b δ₁, b γ⁆ r :=
            comm_linear_in_p b n₀ hIH (b δ₁) (b γ) r hr_deg
          have hcomm_p :
              rhoLin b (b δ₁) (rhoLin b (b γ) p) =
                rhoLin b (b γ) (rhoLin b (b δ₁) p) + rhoLin b ⁅b δ₁, b γ⁆ p := by
            rw [hp_split, map_add, map_add, map_add, map_add, map_add]
            rw [← hcomm_lead, ← hcomm_r]
            abel
          rw [hcomm_p]
        have hA := hstep hγα hγβ
        have hB := hstep hγβ hγα
        have hc1 := hIH (b α) (b β) m' hm'_le
        have hc2 := hIH ⁅b α, b γ⁆ (b β) m' hm'_le
        have hc3 := hIH (b α) ⁅b β, b γ⁆ m' hm'_le
        have hc4 := hIH (b γ) ⁅b α, b β⁆ m' hm'_le
        have hjac :
            ⁅b γ, ⁅b α, b β⁆⁆ + ⁅⁅b α, b γ⁆, b β⁆ + ⁅b α, ⁅b β, b γ⁆⁆ = 0 := by
          have hleib := leibniz_lie (b α) (b β) (b γ)
          have hs1 : ⁅⁅b α, b β⁆, b γ⁆ = -⁅b γ, ⁅b α, b β⁆⁆ := by
            rw [← lie_skew]
          have hs2 : ⁅b β, ⁅b α, b γ⁆⁆ = -⁅⁅b α, b γ⁆, b β⁆ := by
            rw [← lie_skew]
          rw [hleib, hs1, hs2]
          abel
        have hjac_app :
            rhoLin b ⁅b γ, ⁅b α, b β⁆⁆ (Finsupp.single m' 1) +
              rhoLin b ⁅⁅b α, b γ⁆, b β⁆ (Finsupp.single m' 1) +
              rhoLin b ⁅b α, ⁅b β, b γ⁆⁆ (Finsupp.single m' 1) = 0 := by
          rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add, hjac,
            map_zero, LinearMap.zero_apply]
        have hcombine :
            rhoLin b (b α) (rhoLin b (b β) (Finsupp.single m 1)) -
              rhoLin b (b β) (rhoLin b (b α) (Finsupp.single m 1))
            = rhoLin b (b γ) (rhoLin b (b α) (rhoLin b (b β) (Finsupp.single m' 1)) -
                rhoLin b (b β) (rhoLin b (b α) (Finsupp.single m' 1)))
              + (rhoLin b ⁅b α, b γ⁆ (rhoLin b (b β) (Finsupp.single m' 1)) -
                  rhoLin b (b β) (rhoLin b ⁅b α, b γ⁆ (Finsupp.single m' 1)))
              + (rhoLin b (b α) (rhoLin b ⁅b β, b γ⁆ (Finsupp.single m' 1)) -
                  rhoLin b ⁅b β, b γ⁆ (rhoLin b (b α) (Finsupp.single m' 1))) := by
          rw [hA, hB, map_sub]
          abel
        rw [hcombine, hc1, hc2, hc3]
        have hstep4 :
            rhoLin b (b γ) (rhoLin b ⁅b α, b β⁆ (Finsupp.single m' 1)) =
              rhoLin b ⁅b α, b β⁆ (Finsupp.single m 1) +
                rhoLin b ⁅b γ, ⁅b α, b β⁆⁆ (Finsupp.single m' 1) := by
          rw [hm_eq, ← hc4]
          abel
        rw [hstep4]
        calc
          rhoLin b ⁅b α, b β⁆ (Finsupp.single m 1) +
              rhoLin b ⁅b γ, ⁅b α, b β⁆⁆ (Finsupp.single m' 1) +
              rhoLin b ⁅⁅b α, b γ⁆, b β⁆ (Finsupp.single m' 1) +
              rhoLin b ⁅b α, ⁅b β, b γ⁆⁆ (Finsupp.single m' 1)
            = rhoLin b ⁅b α, b β⁆ (Finsupp.single m 1) +
                (rhoLin b ⁅b γ, ⁅b α, b β⁆⁆ (Finsupp.single m' 1) +
                  rhoLin b ⁅⁅b α, b γ⁆, b β⁆ (Finsupp.single m' 1) +
                  rhoLin b ⁅b α, ⁅b β, b γ⁆⁆ (Finsupp.single m' 1)) := by abel
          _ = rhoLin b ⁅b α, b β⁆ (Finsupp.single m 1) := by rw [hjac_app, add_zero]
    rcases lt_trichotomy α β with hαβ | rfl | hβα
    · have h := hgt_case hαβ
      have hskew : ⁅b α, b β⁆ = -⁅b β, b α⁆ := by rw [← lie_skew]
      rw [hskew, map_neg, LinearMap.neg_apply, ← h, neg_sub]
    · simp
    · exact hgt_case hβα

local instance (A : Type*) [Ring A] : LieRing A := LieRing.ofAssociativeRing

/-- The Bourbaki PBW Lie algebra representation `L →ₗ⁅k⁆ Module.End k ((B →₀ ℕ) →₀ k)`. -/
noncomputable def rho (b : Module.Basis B k L) :
    L →ₗ⁅k⁆ Module.End k ((B →₀ ℕ) →₀ k) where
  toLinearMap := rhoLin b
  map_lie' {x y} := by
    apply Finsupp.lhom_ext'
    intro m
    apply LinearMap.ext_ring
    exact (comm_of_deg_le b (deg m) x y m le_rfl).symm

end PBWAction

section SubalgebraIntersection

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]

local instance (A : Type*) [Ring A] : LieRing A := LieRing.ofAssociativeRing

/-- Support predicate: monomial uses only variables from the left summand `I`. -/
def OnlyInl {I J : Type*} (m : (I ⊕ J) →₀ ℕ) : Prop :=
  ∀ j : J, m (Sum.inr j) = 0

/-- Support predicate: polynomial uses only monomials in `OnlyInl`. -/
def PolyOnlyInl {I J : Type*} (p : ((I ⊕ J) →₀ ℕ) →₀ k) : Prop :=
  ∀ m ∈ p.support, OnlyInl m

lemma polyOnlyInl_zero {I J : Type*} : PolyOnlyInl (k := k) (I := I) (J := J) 0 := by
  intro m hm
  simp at hm

lemma polyOnlyInl_add {I J : Type*} {p q : ((I ⊕ J) →₀ ℕ) →₀ k}
    (hp : PolyOnlyInl p) (hq : PolyOnlyInl q) : PolyOnlyInl (p + q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h1 | h2
  · exact hp m h1
  · exact hq m h2

lemma polyOnlyInl_sub {I J : Type*} {p q : ((I ⊕ J) →₀ ℕ) →₀ k}
    (hp : PolyOnlyInl p) (hq : PolyOnlyInl q) : PolyOnlyInl (p - q) := by
  rw [sub_eq_add_neg]
  apply polyOnlyInl_add hp
  intro m hm
  exact hq m (by simpa using hm)

lemma polyOnlyInl_smul {I J : Type*} (c : k) {p : ((I ⊕ J) →₀ ℕ) →₀ k}
    (hp : PolyOnlyInl p) : PolyOnlyInl (c • p) := by
  intro m hm
  exact hp m (Finsupp.support_smul hm)

lemma polyOnlyInl_sum {ι I J M : Type*} [AddCommMonoid M]
    (f : ι →₀ M) (g : ι → M → (((I ⊕ J) →₀ ℕ) →₀ k))
    (hg : ∀ i ∈ f.support, PolyOnlyInl (g i (f i))) :
    PolyOnlyInl (f.sum g) := by
  intro m hm
  rcases mem_support_sum_exists hm with ⟨i, hi, hmi⟩
  exact hg i hi m hmi

lemma onlyInl_add_single_inl {I J : Type*} {m : (I ⊕ J) →₀ ℕ} (hm : OnlyInl m) (i : I) :
    OnlyInl (m + Finsupp.single (Sum.inl i) 1) := by
  intro j
  simp [hm j]

lemma act_onlyInl {I J : Type*} [LinearOrder (I ⊕ J)]
    (H : LieSubalgebra k L) (b : Module.Basis (I ⊕ J) k L)
    (hb_inl : ∀ i : I, b (Sum.inl i) ∈ H)
    (hrepr_H : ∀ h ∈ H, ∀ j : J, b.repr h (Sum.inr j) = 0) :
    ∀ (n : ℕ) (i : I) (m : (I ⊕ J) →₀ ℕ), deg m ≤ n → OnlyInl m →
      PolyOnlyInl (act b (Sum.inl i) m)
  | n, i, m, hdeg, hm_inl => by
    by_cases hm : m = 0
    · subst hm
      rw [act_zero]
      intro μ hμ
      have hμ' : μ = Finsupp.single (Sum.inl i) 1 := by
        simpa [Finsupp.support_single, one_ne_zero] using hμ
      subst hμ'
      intro j
      simp
    · set β := minVar m hm
      have hβ_mem : β ∈ m.support := minVar_mem m hm
      have hβ_inl : ∃ i' : I, β = Sum.inl i' := by
        cases hβ : β with
        | inl i' => exact ⟨i', rfl⟩
        | inr j =>
          exfalso
          have h0 : m (Sum.inr j) = 0 := hm_inl j
          rw [← hβ] at h0
          exact Finsupp.mem_support_iff.mp hβ_mem h0
      rcases hβ_inl with ⟨i', hβ_eq⟩
      by_cases hle : Sum.inl i ≤ β
      · have hαm : ∀ γ ∈ m.support, Sum.inl i ≤ γ :=
          fun γ hγ => le_trans hle (minVar_le m hm hγ)
        rw [act_of_le_support b (Sum.inl i) m hαm]
        intro μ hμ
        have hμ' : μ = m + Finsupp.single (Sum.inl i) 1 := by
          simpa [Finsupp.support_single, one_ne_zero] using hμ
        subst hμ'
        exact onlyInl_add_single_inl hm_inl i
      · have hgt : β < Sum.inl i := lt_of_not_ge hle
        set m' := m - Finsupp.single β 1
        have hm'_deg : deg m' + 1 = deg m := deg_sub_single_minVar m hm
        have hnpos : 0 < n := by omega
        obtain ⟨n₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
        have hm'_le : deg m' ≤ n₀ := by omega
        have hm'_inl : OnlyInl m' := by
          intro j
          have h0 : m (Sum.inr j) = 0 := hm_inl j
          simp [m', h0]
        have hraw := act_gt_raw b (Sum.inl i) m hm hgt
        dsimp only at hraw
        rw [hraw]
        apply polyOnlyInl_add
        · apply polyOnlyInl_add
          · intro μ hμ
            have hμ' : μ = m + Finsupp.single (Sum.inl i) 1 := by
              simpa [Finsupp.support_single, one_ne_zero] using hμ
            subst hμ'
            exact onlyInl_add_single_inl hm_inl i
          · apply polyOnlyInl_sum
            intro μ hμ
            apply polyOnlyInl_smul
            have hμ_deg : deg μ ≤ deg m' := deg_act_sub_le b (Sum.inl i) m' μ hμ
            have hact_m' : PolyOnlyInl (act b (Sum.inl i) m') :=
              act_onlyInl H b hb_inl hrepr_H n₀ i m' hm'_le hm'_inl
            have hlead_inl : PolyOnlyInl (Finsupp.single (m' + Finsupp.single (Sum.inl i) 1) (1 : k)) := by
              intro τ hτ
              have hτ' : τ = m' + Finsupp.single (Sum.inl i) 1 := by
                simpa [Finsupp.support_single, one_ne_zero] using hτ
              subst hτ'
              exact onlyInl_add_single_inl hm'_inl i
            have hμ_inl : OnlyInl μ := (polyOnlyInl_sub hact_m' hlead_inl) μ hμ
            change PolyOnlyInl (act b β μ)
            rw [hβ_eq]
            exact act_onlyInl H b hb_inl hrepr_H n₀ i' μ (le_trans hμ_deg hm'_le) hμ_inl
        · apply polyOnlyInl_sum
          intro γ hγ
          apply polyOnlyInl_smul
          have hlie_mem : ⁅b (Sum.inl i), b β⁆ ∈ H := by
            rw [hβ_eq]
            exact H.lie_mem (hb_inl i) (hb_inl i')
          have hγ_inl : ∃ i'' : I, γ = Sum.inl i'' := by
            cases hγ_eq : γ with
            | inl i'' => exact ⟨i'', rfl⟩
            | inr j =>
              exfalso
              have h0 := hrepr_H _ hlie_mem j
              rw [← hγ_eq] at h0
              exact Finsupp.mem_support_iff.mp hγ h0
          rcases hγ_inl with ⟨i'', rfl⟩
          exact act_onlyInl H b hb_inl hrepr_H n₀ i'' m' hm'_le hm'_inl

/-- Key PBW consequence: if `ι z` lies in the subalgebra of `U(L)` generated by `ι '' H`,
then `z ∈ H`. -/
lemma mem_of_iota_mem_adjoin (H : LieSubalgebra k L) (z : L)
    (hz : UniversalEnvelopingAlgebra.ι k z ∈
      Algebra.adjoin k (UniversalEnvelopingAlgebra.ι k '' (H : Set L))) :
    z ∈ H := by
  classical
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl H.toSubmodule
  let I := Module.Basis.ofVectorSpaceIndex k H.toSubmodule
  let J := Module.Basis.ofVectorSpaceIndex k K
  let bH : Module.Basis I k H.toSubmodule := Module.Basis.ofVectorSpace k H.toSubmodule
  let bK : Module.Basis J k K := Module.Basis.ofVectorSpace k K
  let eHK := Submodule.prodEquivOfIsCompl H.toSubmodule K hK
  let b : Module.Basis (I ⊕ J) k L := (bH.prod bK).map eHK
  let _ : LinearOrder (I ⊕ J) := linearOrderOfSTO WellOrderingRel
  have hb_inl : ∀ i : I, b (Sum.inl i) ∈ H := by
    intro i
    simp [b, eHK]
  have hrepr_H : ∀ h ∈ H, ∀ j : J, b.repr h (Sum.inr j) = 0 := by
    intro h hh j
    have hesymm : eHK.symm h = (⟨h, hh⟩, 0) := by
      apply eHK.injective
      rw [eHK.apply_symm_apply]
      simp [eHK]
    simp [b, hesymm]
  let rhoU : UniversalEnvelopingAlgebra k L →ₐ[k]
      Module.End k (((I ⊕ J) →₀ ℕ) →₀ k) :=
    UniversalEnvelopingAlgebra.lift k (rho b)
  let T : Subalgebra k (UniversalEnvelopingAlgebra k L) :=
    { carrier := { u | ∀ p, PolyOnlyInl p → PolyOnlyInl (rhoU u p) }
      mul_mem' := fun ha hb p hp => by
        rw [map_mul, Module.End.mul_apply]
        exact ha _ (hb p hp)
      one_mem' := fun p hp => by
        simpa [map_one] using hp
      add_mem' := fun ha hb p hp => by
        rw [map_add, LinearMap.add_apply]
        exact polyOnlyInl_add (ha p hp) (hb p hp)
      zero_mem' := fun p _ => by
        simpa [map_zero] using polyOnlyInl_zero
      algebraMap_mem' := fun c p hp => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
          Module.End.one_apply]
        exact polyOnlyInl_smul c hp }
  have hH_le_T : Algebra.adjoin k (UniversalEnvelopingAlgebra.ι k '' (H : Set L)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    rintro u ⟨h, hh, rfl⟩
    intro p hp
    have hlift : rhoU (UniversalEnvelopingAlgebra.ι k h) = rhoLin b h :=
      UniversalEnvelopingAlgebra.lift_ι_apply k (rho b) h
    rw [hlift, rhoLin_apply]
    apply polyOnlyInl_sum
    intro α hα
    apply polyOnlyInl_smul
    have hα_inl : ∃ i, α = Sum.inl i := by
      cases hα_eq : α with
      | inl i => exact ⟨i, rfl⟩
      | inr j =>
        exfalso
        have h0 := hrepr_H h hh j
        rw [← hα_eq] at h0
        exact Finsupp.mem_support_iff.mp hα h0
    rcases hα_inl with ⟨i, rfl⟩
    rw [rhoLin_basis_apply]
    apply polyOnlyInl_sum
    intro m hm
    apply polyOnlyInl_smul
    exact act_onlyInl H b hb_inl hrepr_H (deg m) i m le_rfl (hp m hm)
  have hzT : UniversalEnvelopingAlgebra.ι k z ∈ T := hH_le_T hz
  have h1_inl : PolyOnlyInl (k := k) (Finsupp.single (0 : (I ⊕ J) →₀ ℕ) (1 : k)) := by
    intro m hm
    have hm0 : m = 0 := by
      simpa [Finsupp.support_single, one_ne_zero] using hm
    subst hm0
    intro j
    simp
  have hz_inl : PolyOnlyInl (rhoU (UniversalEnvelopingAlgebra.ι k z) (Finsupp.single 0 1)) :=
    hzT _ h1_inl
  have hlift_z : rhoU (UniversalEnvelopingAlgebra.ι k z) = rhoLin b z :=
    UniversalEnvelopingAlgebra.lift_ι_apply k (rho b) z
  rw [hlift_z] at hz_inl
  have hrepr_z : ∀ j : J, b.repr z (Sum.inr j) = 0 := by
    intro j
    set m_j : (I ⊕ J) →₀ ℕ := Finsupp.single (Sum.inr j) 1
    have hnot : ¬ OnlyInl m_j := by
      intro h
      have h0 := h j
      simp [m_j] at h0
    have hcoeff0 : (rhoLin b z (Finsupp.single 0 1)) m_j = 0 := by
      by_contra hne
      exact hnot (hz_inl m_j (Finsupp.mem_support_iff.mpr hne))
    have hval : (rhoLin b z (Finsupp.single 0 1)) m_j = b.repr z (Sum.inr j) := by
      rw [rhoLin_apply]
      simp only [rhoLin_basis_apply_single, act_zero, Finsupp.sum_apply, Finsupp.smul_apply,
        smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      have hsum :
          (b.repr z).sum (fun α c => if Finsupp.single α 1 = m_j then c else 0) =
            b.repr z (Sum.inr j) := by
        rw [Finsupp.sum]
        have hEq : ∀ α, (Finsupp.single α (1 : ℕ) = m_j) ↔ α = Sum.inr j := by
          intro α
          constructor
          · intro h
            exact Finsupp.single_left_injective (Nat.one_ne_zero) h
          · rintro rfl
            rfl
        simp only [hEq]
        by_cases hmem : Sum.inr j ∈ (b.repr z).support
        · rw [Finset.sum_ite_eq' _ _ (fun x => b.repr z x), if_pos hmem]
        · rw [Finset.sum_ite_eq' _ _ (fun x => b.repr z x), if_neg hmem]
          exact (Finsupp.notMem_support_iff.mp hmem).symm
      exact hsum
    rw [← hval]
    exact hcoeff0
  rw [← basis_repr_sum b z, Finsupp.sum]
  refine Submodule.sum_mem H.toSubmodule ?_
  intro α hα
  cases hα_eq : α with
  | inl i =>
    exact Submodule.smul_mem H.toSubmodule _ (hb_inl i)
  | inr j =>
    exfalso
    have h0 := hrepr_z j
    rw [← hα_eq] at h0
    exact Finsupp.mem_support_iff.mp hα h0

end SubalgebraIntersection

end MO346899Proof

theorem OMA.solution : type_of% @OMA.S_mo_346899.main := by
  intro k X _ Y hY
  let _ : LieRing (FreeAlgebra k X) := LieRing.ofAssociativeRing
  ext a
  constructor
  · rintro ⟨haA, haL⟩
    let g := FreeLieAlgebra k X
    let e : UniversalEnvelopingAlgebra k g ≃ₐ[k] FreeAlgebra k X :=
      FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
    let φ : g →ₗ⁅k⁆ FreeAlgebra k X := FreeLieAlgebra.lift k (FreeAlgebra.ι k)
    have he_ι : ∀ z : g, e (UniversalEnvelopingAlgebra.ι k z) = φ z := by
      intro z
      change UniversalEnvelopingAlgebra.lift k φ (UniversalEnvelopingAlgebra.ι k z) = φ z
      exact UniversalEnvelopingAlgebra.lift_ι_apply k φ z
    have hLX_le_range :
        LieSubalgebra.lieSpan k (FreeAlgebra k X) (Set.range (FreeAlgebra.ι k)) ≤ φ.range := by
      rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨FreeLieAlgebra.of k x, FreeLieAlgebra.lift_of_apply _ x⟩
    obtain ⟨z, hz⟩ : ∃ z : g, φ z = a := hLX_le_range haL
    let H : LieSubalgebra k g :=
      { carrier := { w | φ w ∈ LieSubalgebra.lieSpan k (FreeAlgebra k X) Y }
        add_mem' := fun hx hy => by simpa [map_add] using add_mem hx hy
        zero_mem' := by simp
        smul_mem' := fun c _ hx => by
          simpa [map_smul] using SMulMemClass.smul_mem c hx
        lie_mem' := fun hx hy => by
          simpa [φ.map_lie] using LieSubalgebra.lie_mem _ hx hy }
    have hY_img : e.symm '' Y ⊆ UniversalEnvelopingAlgebra.ι k '' (H : Set g) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw⟩ : ∃ w : g, φ w = y := hLX_le_range (hY hy)
      refine ⟨w, ?_, ?_⟩
      · change φ w ∈ LieSubalgebra.lieSpan k (FreeAlgebra k X) Y
        rw [hw]
        exact LieSubalgebra.subset_lieSpan hy
      · apply e.injective
        rw [e.apply_symm_apply, he_ι, hw]
    have ha_img : e.symm a ∈ Algebra.adjoin k (e.symm '' Y) := by
      have hmem : e.symm a ∈ (Algebra.adjoin k Y).map e.symm.toAlgHom := ⟨a, haA, rfl⟩
      simpa [AlgHom.map_adjoin] using hmem
    have hz_adjoin :
        UniversalEnvelopingAlgebra.ι k z ∈
          Algebra.adjoin k (UniversalEnvelopingAlgebra.ι k '' (H : Set g)) := by
      have hEq : e.symm a = UniversalEnvelopingAlgebra.ι k z := by
        apply e.injective
        rw [e.apply_symm_apply, he_ι, hz]
      rw [← hEq]
      exact Algebra.adjoin_mono hY_img ha_img
    have hzH : z ∈ H := MO346899Proof.mem_of_iota_mem_adjoin H z hz_adjoin
    rw [← hz]
    exact hzH
  · intro ha
    refine ⟨?_, ?_⟩
    · have hle :
          LieSubalgebra.lieSpan k (FreeAlgebra k X) Y ≤
            lieSubalgebraOfSubalgebra k (FreeAlgebra k X) (Algebra.adjoin k Y) := by
        rw [LieSubalgebra.lieSpan_le]
        exact Algebra.subset_adjoin
      exact hle ha
    · exact (LieSubalgebra.lieSpan_le.mpr hY) ha
