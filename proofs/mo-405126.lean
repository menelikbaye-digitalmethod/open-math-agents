import OMAStatements.S_mo_405126
import Mathlib

open Module

namespace MO405126

variable {F : Type} [Field F]

def Wq {V : Type} [AddCommGroup V] [Module F V] (a : Module.End F V) (q : F) :
    Submodule F (Module.End F V) where
  carrier := {b | a * b = q • (b * a)}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, add_mul, hx, hy, smul_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_smul_comm, smul_mul_assoc, hx, smul_comm]

theorem mem_Wq {V : Type} [AddCommGroup V] [Module F V] (a : Module.End F V) (q : F)
    (b : Module.End F V) : b ∈ Wq a q ↔ ∀ v, a (b v) = q • b (a v) := by
  change a * b = q • (b * a) ↔ _
  constructor
  · intro h v; exact LinearMap.congr_fun h v
  · intro h; ext v; exact h v

def Sk {V : Type} [AddCommGroup V] [Module F V] (a : Module.End F V) :
    Submodule F (Module.End F V) :=
  LinearMap.ker (LinearMap.mulLeft F a) ⊓ LinearMap.ker (LinearMap.mulRight F a)

theorem mem_Sk {V : Type} [AddCommGroup V] [Module F V] (a : Module.End F V)
    (b : Module.End F V) : b ∈ Sk a ↔ (∀ v, a (b v) = 0) ∧ ∀ v, b (a v) = 0 := by
  simp only [Sk, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun v => LinearMap.congr_fun h1 v, fun v => LinearMap.congr_fun h2 v⟩
  · rintro ⟨h1, h2⟩
    exact ⟨LinearMap.ext h1, LinearMap.ext h2⟩

theorem step {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : Module.End F V) (q : F) (hq : q ≠ 0) :
    finrank F (Wq a q) = finrank F (Sk a) +
      finrank F (Wq (a.rangeRestrict ∘ₗ (LinearMap.range a).subtype) q) := by
  set U := LinearMap.range a
  set ι := U.subtype
  set a' := a.rangeRestrict
  have ha : ∀ v, ι (a' v) = a v := fun v => rfl
  obtain ⟨π, hπ⟩ := ι.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨s, hs⟩ := a'.exists_rightInverse_of_surjective a.range_rangeRestrict
  have hπ' : ∀ u, π (ι u) = u := fun u => LinearMap.congr_fun hπ u
  have hs' : ∀ u, a' (s u) = u := fun u => LinearMap.congr_fun hs u
  set aU := a' ∘ₗ ι
  let Φ : Module.End F V →ₗ[F] Module.End F U :=
    { toFun := fun b => π ∘ₗ b ∘ₗ ι
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hΦ : ∀ b u, Φ b u = π (b (ι u)) := fun _ _ => rfl
  set W := Wq a q
  have hmaps : ∀ b ∈ W, ∀ u : U, ι (π (b (ι u))) = b (ι u) := by
    intro b hb u
    rw [mem_Wq] at hb
    obtain ⟨v, hv⟩ := u.2
    have hx : b (ι u) ∈ U := by
      have : b (ι u) = q⁻¹ • a (b v) := by
        rw [hb v, smul_smul, inv_mul_cancel₀ hq, one_smul]; simp [ι, hv]
      rw [this]; exact U.smul_mem _ (LinearMap.mem_range_self a _)
    exact congrArg ι (hπ' ⟨_, hx⟩)
  have e1 : ∀ x : U, ι (aU x) = a (ι x) := fun x => rfl
  have hrange : W.map Φ = Wq aU q := by
    apply le_antisymm
    · rintro _ ⟨b, hb, rfl⟩
      rw [mem_Wq]
      intro u
      have hb' := (mem_Wq a q b).1 hb
      apply U.subtype_injective
      show ι (aU (π (b (ι u)))) = ι (q • π (b (ι (aU u))))
      rw [e1, hmaps b hb u, hb', map_smul, hmaps b hb, e1]
    · intro c hc
      have hc'' : ∀ w, a' (ι (c w)) = q • c (a' (ι w)) := (mem_Wq aU q c).1 hc
      set b : Module.End F V := ι ∘ₗ c ∘ₗ π + s ∘ₗ (q • c ∘ₗ a' - a' ∘ₗ ι ∘ₗ c ∘ₗ π) with hbdef
      have hbv : ∀ v, b v = ι (c (π v)) + s (q • c (a' v) - a' (ι (c (π v)))) := fun v => rfl
      have hbι : ∀ w, b (ι w) = ι (c w) := by
        intro w; rw [hbv, hπ', hc'', sub_self, map_zero, add_zero]
      have hba : ∀ v, a' (b v) = q • c (a' v) := by
        intro v; rw [hbv, map_add, hs', add_sub_cancel]
      refine ⟨b, ?_, ?_⟩
      · refine (mem_Wq a q b).2 fun v => ?_
        rw [← ha (b v), hba, ← ha v, hbι, map_smul]
      · ext u; rw [hΦ, hbι, hπ']
  have hker : W ⊓ LinearMap.ker Φ = Sk a := by
    ext b
    rw [Submodule.mem_inf, LinearMap.mem_ker, mem_Sk]
    constructor
    · rintro ⟨hb, hk⟩
      have h0 : ∀ u, b (ι u) = 0 := by
        intro u
        rw [← hmaps b hb u, ← hΦ, hk]; simp
      have h2 : ∀ v, b (a v) = 0 := fun v => by rw [← ha v, h0]
      refine ⟨fun v => ?_, h2⟩
      rw [(mem_Wq a q b).1 hb v, h2, smul_zero]
    · rintro ⟨h1, h2⟩
      have h0 : ∀ u : U, b (ι u) = 0 := by
        intro u
        obtain ⟨v, hv⟩ := u.2
        have : ι u = a v := hv.symm
        rw [this, h2]
      refine ⟨(mem_Wq a q b).2 fun v => by rw [h1, h2, smul_zero], ?_⟩
      ext u; rw [hΦ, h0]; simp
  have h1 := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict W)
  rw [LinearMap.range_domRestrict, hrange, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, hker] at h1

  exact h1.symm.trans (add_comm _ _)

theorem indep : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
    finrank F V = n → ∀ a : Module.End F V, IsNilpotent a → ∀ q q' : F, q ≠ 0 → q' ≠ 0 →
      finrank F (Wq a q) = finrank F (Wq a q') := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ hn a ha q q' hq hq'
  by_cases hU : finrank F (LinearMap.range a) < finrank F V
  · rw [step a q hq, step a q' hq']
    congr 1
    obtain ⟨k, hk⟩ := ha
    have hcomm : ∀ (m : ℕ) (x : LinearMap.range a),
        ((a.rangeRestrict ∘ₗ (LinearMap.range a).subtype) ^ m) x = ((a ^ m) x.1) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ihm =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ihm]
        rfl
    have hnil : IsNilpotent (a.rangeRestrict ∘ₗ (LinearMap.range a).subtype) := by
      refine ⟨k, ?_⟩
      ext x
      rw [hcomm, hk]; simp
    exact ih _ (hn ▸ hU) _ rfl _ hnil q q' hq hq'
  · have htop : LinearMap.range a = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      exact le_antisymm (Submodule.finrank_le _) (not_lt.1 hU)
    obtain ⟨k, hk⟩ := ha
    have hsurj : Function.Surjective (a ^ k) := by
      rw [Module.End.coe_pow]
      exact (LinearMap.range_eq_top.1 htop).iterate k
    have hsub : Subsingleton V := by
      constructor
      intro x y
      obtain ⟨x', rfl⟩ := hsurj x
      obtain ⟨y', rfl⟩ := hsurj y
      rw [hk]; rfl
    have : Subsingleton (Module.End F V) := inferInstance
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

theorem final : ∀ (F : Type) [Field F] [Finite F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    IsNilpotent A → ∀ q q' : F, q ≠ 0 → q' ≠ 0 →
      Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = q • (B * A)} =
        Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = q' • (B * A)} := by
  intro F _ _ n A hA q q' hq hq'
  have key : ∀ r : F, Nat.card {B : Matrix (Fin n) (Fin n) F // A * B = r • (B * A)} =
      Nat.card F ^ finrank F (Wq (Matrix.toLinAlgEquiv' A) r) := by
    intro r
    rw [← Module.natCard_eq_pow_finrank (K := F) (V := Wq (Matrix.toLinAlgEquiv' A) r)]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)).toEquiv ?_
    intro B
    show _ ↔ Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' B =
      r • (Matrix.toLinAlgEquiv' B * Matrix.toLinAlgEquiv' A)
    rw [← map_mul, ← map_mul, ← map_smul, (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)).injective.eq_iff]
  rw [key, key, indep _ _ rfl _ (hA.map Matrix.toLinAlgEquiv') q q' hq hq']

end MO405126

theorem OMA.solution : type_of% @OMA.S_mo_405126.main := by
  exact MO405126.final
