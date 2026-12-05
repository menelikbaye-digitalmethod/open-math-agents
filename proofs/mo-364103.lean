import OMAStatements.S_mo_364103
import Mathlib

namespace MO364103
open OMA.S_mo_364103 TrivSqZeroExt

abbrev A := ℕ → ℚ
abbrev R := DualNumber A

noncomputable def ε : R := DualNumber.eps

noncomputable def I : Ideal R := Ideal.span {ε}

noncomputable def J : Ideal R :=
  Ideal.span {r | ∃ n : ℕ, r = inr (Pi.single n (1 : ℚ))}

lemma mul_eps (r : R) : r * ε = inr r.fst := by
  ext <;> simp [ε]

lemma inr_eq (a : A) : (inr a : R) = inl a * ε := by
  ext <;> simp [ε]

lemma eps_sq : ε * ε = 0 := by
  rw [mul_eps]; ext <;> simp [ε]

lemma mem_I_iff (r : R) : r ∈ I ↔ r.fst = 0 := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp h
    simp [mul_eps]
  · intro h
    have : r = inr r.snd := by ext <;> simp [h]
    rw [this, inr_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ε)

lemma J_le_I : J ≤ I := by
  rw [J, Ideal.span_le]
  rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, mem_I_iff]; simp

/-- property: in `I`-shape with second coordinate vanishing from `N` on -/
def Pn (N : ℕ) (r : R) : Prop := r.fst = 0 ∧ ∀ n, N ≤ n → r.snd n = 0

lemma Pn_mul (N : ℕ) (s r : R) (hr : Pn N r) : Pn N (s * r) := by
  refine ⟨by simp [hr.1], fun n hn => ?_⟩
  simp [hr.1, hr.2 n hn]

lemma Pn_mono {N M : ℕ} (h : N ≤ M) {r : R} (hr : Pn N r) : Pn M r :=
  ⟨hr.1, fun n hn => hr.2 n (le_trans h hn)⟩

lemma J_Pn (r : R) (hr : r ∈ J) : ∃ N, Pn N r := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    refine ⟨n + 1, by simp, fun m hm => ?_⟩
    simp [Pi.single_apply, show m ≠ n by omega]
  | zero => exact ⟨0, by simp, fun n _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, ?_⟩
    have a := Pn_mono (le_max_left N₁ N₂) h₁
    have b := Pn_mono (le_max_right N₁ N₂) h₂
    exact ⟨by simp [a.1, b.1], fun n hn => by simp [a.2 n hn, b.2 n hn]⟩
  | smul s x _ hx =>
    obtain ⟨N, h⟩ := hx
    exact ⟨N, Pn_mul N s x h⟩

lemma span_Pn (N : ℕ) (T : Set R) (hT : ∀ t ∈ T, Pn N t) (r : R) (hr : r ∈ Ideal.span T) :
    Pn N r := by
  induction hr using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => exact ⟨by simp, fun n _ => by simp⟩
  | add x y _ _ hx hy => exact ⟨by simp [hx.1, hy.1], fun n hn => by simp [hx.2 n hn, hy.2 n hn]⟩
  | smul s x _ hx => exact Pn_mul N s x hx

lemma J_not_fg : ¬ (J : Submodule R R).FG := by
  rintro ⟨T, hT⟩
  have hmem : ∀ t ∈ (T : Set R), ∃ N, Pn N t := fun t ht =>
    J_Pn t (hT ▸ Submodule.subset_span ht)
  choose! Nf hNf using hmem
  set N := T.sup Nf
  have hall : ∀ t ∈ (T : Set R), Pn N t := fun t ht =>
    Pn_mono (Finset.le_sup (f := Nf) ht) (hNf t ht)
  have hx : (inr (Pi.single N (1 : ℚ)) : R) ∈ J := Ideal.subset_span ⟨N, rfl⟩
  rw [← hT] at hx
  have := (span_Pn N T hall _ hx).2 N le_rfl
  simp at this

lemma I_nil : IsNilpotent I := by
  refine ⟨2, ?_⟩
  rw [I, Ideal.span_singleton_pow, sq, eps_sq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]

noncomputable def lI : R →ₗ[R] I where
  toFun r := ⟨r * ε, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self ε)⟩
  map_add' x y := by ext1; simp [add_mul]
  map_smul' c x := by ext1; simp [mul_assoc]

lemma I_fp : Module.FinitePresentation R I := by
  refine Module.finitePresentation_of_surjective lI ?_ ?_
  · rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a, rfl⟩
  · have hker : LinearMap.ker lI = (I : Submodule R R) := by
      ext r
      rw [LinearMap.mem_ker, mem_I_iff]
      constructor
      · intro h
        have h' := congrArg (fun z : I => ((z : R)).snd) h
        simpa [lI, mul_eps] using h'
      · intro h
        ext1
        simp [lI, mul_eps, h]
    rw [hker]
    exact ⟨{ε}, by simp [I]⟩

lemma quot_fp : Module.FinitePresentation R ((R ⧸ J) ⧸ (I • ⊤ : Submodule R (R ⧸ J))) := by
  set l : R →ₗ[R] (R ⧸ J) ⧸ (I • ⊤ : Submodule R (R ⧸ J)) :=
    (I • ⊤ : Submodule R (R ⧸ J)).mkQ ∘ₗ J.mkQ
  refine Module.finitePresentation_of_surjective l ?_ ?_
  · exact (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  · have hker : LinearMap.ker l = (I : Submodule R R) := by
      ext r
      simp only [l, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro h
        have hle : (I • ⊤ : Submodule R (R ⧸ J)) ≤
            LinearMap.ker (Submodule.factor (p := (J : Submodule R R)) (p' := I) J_le_I) := by
          rw [Submodule.smul_le]
          intro i hi m _
          obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ m
          rw [LinearMap.mem_ker, ← Submodule.Quotient.mk_smul]
          change (Submodule.Quotient.mk (i • s) : R ⧸ (I : Submodule R R)) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Ideal.mul_mem_right _ _ hi
        have := hle h
        rw [LinearMap.mem_ker] at this
        change (Submodule.Quotient.mk r : R ⧸ (I : Submodule R R)) = 0 at this
        rwa [Submodule.Quotient.mk_eq_zero] at this
      · intro h
        have : (Submodule.Quotient.mk r : R ⧸ J) = r • Submodule.Quotient.mk 1 := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem_smul h trivial
    rw [hker]
    exact ⟨{ε}, by simp [I]⟩

theorem disproof : ¬ (∀ (R : Type) [CommRing R] (I : Ideal R) (M : Type) [AddCommGroup M]
    [Module R M], IsNilpotent I → Module.FinitePresentation R I →
    Module.FinitePresentation R (M ⧸ (I • ⊤ : Submodule R M)) →
    Module.FinitePresentation R M) := by
  intro h
  have hM := h R I (R ⧸ J) I_nil I_fp quot_fp
  have := Module.FinitePresentation.fg_ker (J : Submodule R R).mkQ (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ] at this
  exact J_not_fg this

end MO364103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364103.main) := MO364103.disproof
