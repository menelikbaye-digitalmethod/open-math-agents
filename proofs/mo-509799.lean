import OMAStatements.S_mo_509799
import Mathlib

/-!
Disproof of MathOverflow 509799:
For k = 2, no constants 0 < c <= C allow arbitrarily large n with m in [c log_2 n, C log_2 n],
q : F_2^n -> F_2^m, and alternating bilinear form B(v, w) = q(v + w) + q(v) + q(w) satisfying
both the subspace-rank condition and the zero-pair basis condition.
-/

namespace MO509799Proof

open scoped BigOperators
open Classical

section LinearAlgebra

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma fun_zmod2_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

lemma zmod2_eq_add_eq_zero {ι : Type*} (x y : ι → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc
      x = x + (y + y) := by rw [fun_zmod2_add_self, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl
    exact fun_zmod2_add_self x

lemma q_zero_of_B {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w) : q 0 = 0 := by
  have h0 := hB 0 0
  simp only [map_zero, zero_add] at h0
  rw [add_assoc, fun_zmod2_add_self, add_zero] at h0
  exact h0.symm

lemma q_add_add_q_add {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (x y z : Fin n → ZMod 2) :
    q (x + z) + q (y + z) = q x + q y + B (x + y) z := by
  have hx : q (x + z) = B x z + q x + q z := by
    rw [hB x z]
    calc
      q (x + z) = q (x + z) + (q x + q x) + (q z + q z) := by
        simp [fun_zmod2_add_self]
      _ = q (x + z) + q x + q z + q x + q z := by ac_rfl
  have hy : q (y + z) = B y z + q y + q z := by
    rw [hB y z]
    calc
      q (y + z) = q (y + z) + (q y + q y) + (q z + q z) := by
        simp [fun_zmod2_add_self]
      _ = q (y + z) + q y + q z + q y + q z := by ac_rfl
  rw [hx, hy, map_add, LinearMap.add_apply]
  calc
    B x z + q x + q z + (B y z + q y + q z)
      = q x + q y + (B x z + B y z) + (q z + q z) := by ac_rfl
    _ = q x + q y + (B x z + B y z) := by rw [fun_zmod2_add_self, add_zero]

def dotLin (m : ℕ) : (Fin m → ZMod 2) →ₗ[ZMod 2] ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun ℓ :=
    { toFun := fun w => ∑ i : Fin m, ℓ i * w i
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp [Finset.mul_sum]
        congr 1
        ext i
        ring }
  map_add' a b := by
    ext w
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext w
    simp [Finset.mul_sum]
    congr 1
    ext i
    ring

lemma dotLin_injective (m : ℕ) : Function.Injective (dotLin m) := by
  intro a b hab
  ext i
  have h := LinearMap.congr_fun hab (Pi.single i 1)
  simp [dotLin, Pi.single_apply] at h
  exact h

lemma linearMap_eq_dotLin {m : ℕ} (φ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ α : Fin m → ZMod 2, dotLin m α = φ := by
  refine ⟨fun i => φ (Pi.single i 1), ?_⟩
  apply LinearMap.ext
  intro w
  have hw : w = ∑ i : Fin m, w i • Pi.single i (1 : ZMod 2) := by
    ext j
    rw [Finset.sum_apply]
    symm
    trans (w j • Pi.single j (1 : ZMod 2)) j
    · exact Finset.sum_eq_single j (fun i _ hij => by simp [hij.symm])
        (fun h => absurd (Finset.mem_univ j) h)
    · simp
  calc
    dotLin m (fun i => φ (Pi.single i 1)) w
      = ∑ i : Fin m, φ (Pi.single i 1) * w i := rfl
    _ = ∑ i : Fin m, w i * φ (Pi.single i 1) := by
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ i : Fin m, φ (w i • Pi.single i (1 : ZMod 2)) := by
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    _ = φ (∑ i : Fin m, w i • Pi.single i (1 : ZMod 2)) := (map_sum φ _ _).symm
    _ = φ w := by rw [← hw]

def phiLin {n m : ℕ}
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (ℓ : Fin m → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) where
  toFun v := (dotLin m ℓ).comp (B v)
  map_add' u v := by
    ext w
    simp [map_add]
  map_smul' c v := by
    ext w
    simp [map_smul]

lemma phiLin_apply {n m : ℕ}
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (ℓ : Fin m → ZMod 2) (v w : Fin n → ZMod 2) :
    phiLin B ℓ v w = dotLin m ℓ (B v w) := rfl

lemma finrank_iInf_ker_add_sum_rank {n m : ℕ}
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (F : Finset (Fin m → ZMod 2)) :
    n ≤ Module.finrank (ZMod 2) ↥(⨅ ℓ ∈ F, LinearMap.ker (phiLin B ℓ)) +
      ∑ ℓ ∈ F, Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)) := by
  induction F using Finset.induction_on with
  | empty =>
    have htop : (⨅ ℓ ∈ (∅ : Finset (Fin m → ZMod 2)), LinearMap.ker (phiLin B ℓ)) = ⊤ := by simp
    rw [htop, finrank_top, Module.finrank_fin_fun, Finset.sum_empty, add_zero]
  | @insert a s has ih =>
    rw [Finset.iInf_insert, Finset.sum_insert has, inf_comm]
    set U' := ⨅ ℓ ∈ s, LinearMap.ker (phiLin B ℓ)
    set K := LinearMap.ker (phiLin B a)
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq U' K
    have hle_n : Module.finrank (ZMod 2) ↥(U' ⊔ K) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U' ⊔ K)
    have hker : Module.finrank (ZMod 2) (LinearMap.range (phiLin B a)) +
        Module.finrank (ZMod 2) ↥K = n := by
      simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker (phiLin B a)
    omega

lemma exists_good_dual_subspace {n m : ℕ} (_hm : 1 ≤ m)
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (h1 : ∀ U : Submodule (ZMod 2) (Fin n → ZMod 2),
      (n : ℝ) / 2 ≤ Module.finrank (ZMod 2) U →
      (m : ℝ) * (1 - 1 / (2 : ℝ)) ≤
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) {z | ∃ u ∈ U, ∃ w ∈ U, B u w = z})) :
    ∃ M : Submodule (ZMod 2) (Fin m → ZMod 2),
      (m : ℝ) / 2 ≤ Module.finrank (ZMod 2) M ∧
      ∀ ℓ ∈ M, ℓ ≠ 0 →
        n / (2 * m) ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)) := by
  set R : ℕ := n / (2 * m)
  let t : Set (Fin m → ZMod 2) := {ℓ | Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)) < R}
  obtain ⟨S, hSt, hSspan, hSli⟩ := exists_linearIndependent (ZMod 2) t
  set L : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) t
  have hSfin : S.Finite := Set.Finite.subset Set.finite_univ (Set.subset_univ S)
  let SF : Finset (Fin m → ZMod 2) := hSfin.toFinset
  have hSF_eq : (SF : Set (Fin m → ZMod 2)) = S := hSfin.coe_toFinset
  have hS_card : SF.card = Module.finrank (ZMod 2) L := by
    let b := Module.Basis.span hSli
    have hspan_eq : Submodule.span (ZMod 2) (Set.range (Subtype.val : S → Fin m → ZMod 2)) = L := by
      simpa [Subtype.range_coe] using hSspan
    rw [← hspan_eq, Module.finrank_eq_card_basis b]
    have heqv : S ≃ SF := Equiv.setCongr hSF_eq.symm
    rw [Fintype.card_congr heqv, Fintype.card_coe]
  have hL_le_m : Module.finrank (ZMod 2) L ≤ m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le L
  have hSF_le_m : SF.card ≤ m := hS_card ▸ hL_le_m
  set U : Submodule (ZMod 2) (Fin n → ZMod 2) := ⨅ ℓ ∈ SF, LinearMap.ker (phiLin B ℓ)
  have hU_dim : (n : ℝ) / 2 ≤ Module.finrank (ZMod 2) U := by
    have hsum_le : ∑ ℓ ∈ SF, Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)) ≤ SF.card * R := by
      calc
        ∑ ℓ ∈ SF, Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ))
          ≤ ∑ _ℓ ∈ SF, R := Finset.sum_le_sum fun ℓ hℓ => by
            have hℓS : ℓ ∈ S := by simpa [SF] using hℓ
            exact le_of_lt (hSt hℓS)
        _ = SF.card * R := by simp
    have hSF_R : SF.card * R ≤ n / 2 := by
      have hmR : m * R ≤ n / 2 := by
        have h2 : (m * R) * 2 ≤ n := by
          change (m * (n / (2 * m))) * 2 ≤ n
          rw [mul_comm (m * (n / (2 * m))) 2, ← mul_assoc]
          exact Nat.mul_div_le n (2 * m)
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h2
      exact le_trans (Nat.mul_le_mul_right R hSF_le_m) hmR
    have hsum_n2 : ∑ ℓ ∈ SF, Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)) ≤ n / 2 :=
      le_trans hsum_le hSF_R
    have hfin := finrank_iInf_ker_add_sum_rank B SF
    change n ≤ Module.finrank (ZMod 2) U +
      ∑ ℓ ∈ SF, Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)) at hfin
    have hU_nat : n - n / 2 ≤ Module.finrank (ZMod 2) U := by omega
    have hreal : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
      have hdiv : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      rw [Nat.cast_sub (by omega)]
      have : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
        linarith
      linarith
    exact le_trans hreal (by exact_mod_cast hU_nat)
  have hBU := h1 U hU_dim
  set Wsub : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    Submodule.span (ZMod 2) {z | ∃ u ∈ U, ∃ w ∈ U, B u w = z}
  have hL_ann : ∀ ℓ ∈ L, Wsub ≤ LinearMap.ker (dotLin m ℓ) := by
    intro ℓ hℓ
    rw [Submodule.span_le]
    rintro z ⟨u, hu, w, hw, rfl⟩
    change dotLin m ℓ (B u w) = 0
    let evalB : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.applyₗ (B u w)).comp (dotLin m)
    have hSF_ker : (SF : Set (Fin m → ZMod 2)) ⊆ LinearMap.ker evalB := by
      intro f hf
      have hfS : f ∈ S := by simpa [SF] using hf
      have huK : u ∈ LinearMap.ker (phiLin B f) := by
        have hmem := (Submodule.mem_iInf _).mp hu f
        exact (Submodule.mem_iInf _).mp hmem (by simpa [SF] using hfS)
      have h0 : phiLin B f u w = 0 := by
        rw [LinearMap.mem_ker.mp huK, LinearMap.zero_apply]
      simpa [evalB, phiLin_apply] using h0
    have hL_ker : L ≤ LinearMap.ker evalB := by
      rw [← hSspan, ← hSF_eq]
      exact Submodule.span_le.mpr hSF_ker
    exact LinearMap.mem_ker.mp (hL_ker hℓ)
  let Phi : L →ₗ[ZMod 2] ((Fin m → ZMod 2) ⧸ Wsub →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun ℓ => Submodule.liftQ Wsub (dotLin m ℓ.1) (hL_ann ℓ.1 ℓ.2)
      map_add' := fun a b => by
        ext ⟨w⟩
        simp
      map_smul' := fun c a => by
        ext ⟨w⟩
        simp }
  have hPhi_inj : Function.Injective Phi := by
    rw [injective_iff_map_eq_zero]
    intro ℓ hℓ
    have hdot : dotLin m ℓ.1 = 0 := by
      apply LinearMap.ext
      intro w
      have hw := LinearMap.congr_fun hℓ (Wsub.mkQ w)
      change dotLin m ℓ.1 w = 0 at hw
      exact hw
    exact Subtype.ext (dotLin_injective m (by simpa using hdot))
  have hL_le_quot : Module.finrank (ZMod 2) L ≤
      Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ Wsub) := by
    calc
      Module.finrank (ZMod 2) L
        ≤ Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ Wsub →ₗ[ZMod 2] ZMod 2) :=
          LinearMap.finrank_le_finrank_of_injective hPhi_inj
      _ = Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ Wsub) := Subspace.dual_finrank_eq
  have hquot_add : Module.finrank (ZMod 2) ((Fin m → ZMod 2) ⧸ Wsub) +
      Module.finrank (ZMod 2) Wsub = m := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_quotient_add_finrank Wsub
  obtain ⟨M, hLM⟩ := Submodule.exists_isCompl L
  have hLM_add : Module.finrank (ZMod 2) L + Module.finrank (ZMod 2) M = m := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L M
    rw [hLM.sup_eq_top, hLM.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun] at hsup
    omega
  refine ⟨M, ?_, ?_⟩
  · have hW_le_M : Module.finrank (ZMod 2) Wsub ≤ Module.finrank (ZMod 2) M := by omega
    have hW_real : (m : ℝ) / 2 ≤ (Module.finrank (ZMod 2) Wsub : ℝ) := by
      have : (m : ℝ) * (1 - 1 / (2 : ℝ)) = (m : ℝ) / 2 := by ring
      linarith
    exact le_trans hW_real (by exact_mod_cast hW_le_M)
  · intro ℓ hℓM hℓne
    by_contra hlt
    push Not at hlt
    have hℓt : ℓ ∈ t := hlt
    have hℓL : ℓ ∈ L := Submodule.subset_span hℓt
    have hbot : ℓ ∈ L ⊓ M := ⟨hℓL, hℓM⟩
    rw [hLM.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hℓne hbot

end LinearAlgebra

section FourierDiscrepancy

def chi (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

lemma chi_zero : chi 0 = 1 := by simp [chi]

lemma chi_add (x y : ZMod 2) : chi (x + y) = chi x * chi y := by
  have hx : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
  have hy : y = 0 ∨ y = 1 := by fin_cases y <;> [left; right] <;> rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [chi, h10, h11]

lemma sum_chi_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    (φ : E →ₗ[ZMod 2] ZMod 2) :
    ∑ x : E, chi (φ x) = if φ = 0 then (Fintype.card E : ℝ) else 0 := by
  split_ifs with hφ
  · simp [hφ, chi_zero]
  · have hex : ∃ x₀ : E, φ x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hex
    have hphi_x0 : φ x₀ = 1 := by
      generalize hval : φ x₀ = y
      fin_cases y
      · exact absurd hval hx₀
      · rfl
    have hchi_x0 : chi (φ x₀) = -1 := by simp [hphi_x0, chi]
    have hbij : ∑ x : E, chi (φ (x + x₀)) = ∑ x : E, chi (φ x) :=
      Fintype.sum_equiv (Equiv.addRight x₀) _ _ fun _ => rfl
    have hneg : ∑ x : E, chi (φ (x + x₀)) = - ∑ x : E, chi (φ x) := by
      calc
        ∑ x : E, chi (φ (x + x₀))
          = ∑ x : E, chi (φ x) * chi (φ x₀) := by
            refine Finset.sum_congr rfl fun x _ => by rw [map_add, chi_add]
        _ = (∑ x : E, chi (φ x)) * chi (φ x₀) := by rw [Finset.sum_mul]
        _ = - ∑ x : E, chi (φ x) := by rw [hchi_x0]; ring
    linarith

def qbar {n m : ℕ} (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (v : Fin n → ZMod 2) (ℓ : M) : ZMod 2 :=
  dotLin m ℓ.1 (q v)

lemma qbar_zero_of_q_zero {n m : ℕ} (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2)) {v : Fin n → ZMod 2}
    (hv : q v = 0) : qbar q M v = 0 := by
  ext ℓ
  simp [qbar, hv]

lemma qbar_add_add_qbar_add {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (x y z : Fin n → ZMod 2) (ℓ : M) :
    qbar q M (x + z) ℓ + qbar q M (y + z) ℓ =
      dotLin m ℓ.1 (q x + q y) + phiLin B ℓ.1 (x + y) z := by
  dsimp [qbar]
  rw [← map_add, q_add_add_q_add q B hB x y z, map_add, phiLin_apply]

lemma indicator_eq_char_sum {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (x y : Fin n → ZMod 2) :
    (if qbar q M (x + y) = 0 then (0 : ℝ) else 1) -
      (1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) =
      - ((2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) *
        ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ) := by
  set d := Module.finrank (ZMod 2) M
  let φ : M →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun ℓ => qbar q M (x + y) ℓ
      map_add' := fun a b => by
        dsimp [qbar]
        change dotLin m (a.1 + b.1) (q (x + y)) = _
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun c a => by
        dsimp [qbar]
        change dotLin m (c • a.1) (q (x + y)) = _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hcard : (Fintype.card M : ℝ) = (2 : ℝ) ^ d := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := M)
    rw [ZMod.card] at hc
    exact_mod_cast hc
  have hsum := sum_chi_linear φ
  have hφ_eq : φ = 0 ↔ qbar q M (x + y) = 0 := by
    constructor
    · intro h
      ext ℓ
      exact LinearMap.congr_fun h ℓ
    · intro h
      ext ℓ
      exact congrFun h ℓ
  simp only [hφ_eq, hcard] at hsum
  have hsplit : ∑ ℓ : M, chi (qbar q M (x + y) ℓ) =
      1 + ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun ℓ : M => chi (qbar q M (x + y) ℓ)) (Finset.mem_univ 0)]
    have h0 : qbar q M (x + y) 0 = 0 := by simp [qbar]
    rw [h0, chi_zero]
  have hsum' : 1 + ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ) =
      if qbar q M (x + y) = 0 then (2 : ℝ) ^ d else 0 := by
    rw [← hsplit]
    exact hsum
  have hpow_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  by_cases hz : qbar q M (x + y) = 0
  · rw [if_pos hz] at hsum' ⊢
    have hsum_er : ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ) = (2 : ℝ) ^ d - 1 := by
      linarith
    rw [hsum_er, inv_pow]
    field_simp
    ring
  · rw [if_neg hz] at hsum' ⊢
    have hsum_er : ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ) = -1 := by
      linarith
    rw [hsum_er]
    ring

lemma op_norm_single_char {n m R : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (ℓ : M) (hR : R ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ.1)))
    (f : (Fin n → ZMod 2) → ℝ) :
    ∑ z : Fin n → ZMod 2, (∑ x : Fin n → ZMod 2, chi (qbar q M (x + z) ℓ) * f x) ^ 2 ≤
      (2 : ℝ) ^ (2 * n - R) * ∑ x : Fin n → ZMod 2, f x ^ 2 := by
  set K := LinearMap.ker (phiLin B ℓ.1)
  have hrk : Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ.1)) +
      Module.finrank (ZMod 2) K = n := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker (phiLin B ℓ.1)
  have hker_dim : Module.finrank (ZMod 2) K ≤ n - R := by omega
  have hRn : R ≤ n := by omega
  have hK_card : (Fintype.card K : ℝ) ≤ (2 : ℝ) ^ (n - R) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [ZMod.card] at hc
    have hle : Fintype.card K ≤ 2 ^ (n - R) := by
      rw [hc]
      exact Nat.pow_le_pow_right (by norm_num) hker_dim
    exact_mod_cast hle
  have hexpand :
      ∑ z : Fin n → ZMod 2, (∑ x : Fin n → ZMod 2, chi (qbar q M (x + z) ℓ) * f x) ^ 2 =
        ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
          f x * f y * chi (dotLin m ℓ.1 (q x + q y)) *
            ∑ z : Fin n → ZMod 2, chi (phiLin B ℓ.1 (x + y) z) := by
    calc
      ∑ z : Fin n → ZMod 2, (∑ x : Fin n → ZMod 2, chi (qbar q M (x + z) ℓ) * f x) ^ 2
        = ∑ z : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
            f x * f y * (chi (qbar q M (x + z) ℓ) * chi (qbar q M (y + z) ℓ)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
            f x * f y * chi (dotLin m ℓ.1 (q x + q y)) * chi (phiLin B ℓ.1 (x + y) z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          rw [← chi_add, qbar_add_add_qbar_add q B hB M x y z ℓ, chi_add]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [← Finset.mul_sum]
  have hinner : ∀ x y : Fin n → ZMod 2,
      ∑ z : Fin n → ZMod 2, chi (phiLin B ℓ.1 (x + y) z) =
        if x + y ∈ K then (2 : ℝ) ^ n else 0 := by
    intro x y
    have hs := sum_chi_linear (phiLin B ℓ.1 (x + y))
    have hcard_V : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by
      simp [ZMod.card]
    have hmem : phiLin B ℓ.1 (x + y) = 0 ↔ x + y ∈ K := LinearMap.mem_ker.symm
    simp only [hcard_V, hmem] at hs
    exact hs
  rw [hexpand]
  have hle_abs :
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        f x * f y * chi (dotLin m ℓ.1 (q x + q y)) *
          ∑ z : Fin n → ZMod 2, chi (phiLin B ℓ.1 (x + y) z) ≤
      (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        if x + y ∈ K then |f x| * |f y| else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [hinner x y]
    split_ifs with hxy
    · have hchi : |chi (dotLin m ℓ.1 (q x + q y))| = 1 := by
        dsimp [chi]
        split_ifs <;> norm_num
      have h2n_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      calc
        f x * f y * chi (dotLin m ℓ.1 (q x + q y)) * (2 : ℝ) ^ n
          ≤ |f x * f y * chi (dotLin m ℓ.1 (q x + q y)) * (2 : ℝ) ^ n| := le_abs_self _
        _ = |f x| * |f y| * |chi (dotLin m ℓ.1 (q x + q y))| * |(2 : ℝ) ^ n| := by
            rw [abs_mul, abs_mul, abs_mul]
        _ = (2 : ℝ) ^ n * (|f x| * |f y|) := by
            rw [hchi, abs_of_nonneg h2n_nonneg]
            ring
    · simp
  have hcoset :
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (if x + y ∈ K then |f x| * |f y| else 0) =
      ∑ k : K, ∑ x : Fin n → ZMod 2, |f x| * |f (x + k.1)| := by
    calc
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (if x + y ∈ K then |f x| * |f y| else 0)
        = ∑ x : Fin n → ZMod 2, ∑ k : K, |f x| * |f (x + k.1)| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun y hy => ⟨x + y, (Finset.mem_filter.mp hy).2⟩) ?_ ?_ ?_ ?_
          · intro y _; exact Finset.mem_univ _
          · intro y₁ _ y₂ _ h
            have heq : x + y₁ = x + y₂ := congrArg Subtype.val h
            exact add_left_cancel heq
          · intro k _
            refine ⟨x + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [← add_assoc, fun_zmod2_add_self, zero_add]
              exact k.2
            · apply Subtype.ext
              dsimp
              rw [← add_assoc, fun_zmod2_add_self, zero_add]
          · intro y _
            dsimp
            congr 2
            rw [← add_assoc, fun_zmod2_add_self, zero_add]
      _ = ∑ k : K, ∑ x : Fin n → ZMod 2, |f x| * |f (x + k.1)| := Finset.sum_comm
  have hshift_bound : ∀ k : K,
      ∑ x : Fin n → ZMod 2, |f x| * |f (x + k.1)| ≤ ∑ x : Fin n → ZMod 2, f x ^ 2 := by
    intro k
    have h2 : 2 * ∑ x : Fin n → ZMod 2, |f x| * |f (x + k.1)| ≤
        ∑ x : Fin n → ZMod 2, (f x ^ 2 + f (x + k.1) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hsq : 0 ≤ (|f x| - |f (x + k.1)|) ^ 2 := sq_nonneg _
      have ha : |f x| ^ 2 = f x ^ 2 := sq_abs _
      have hb : |f (x + k.1)| ^ 2 = f (x + k.1) ^ 2 := sq_abs _
      linarith
    have hsum_shift : ∑ x : Fin n → ZMod 2, f (x + k.1) ^ 2 = ∑ x : Fin n → ZMod 2, f x ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight k.1) _ _ fun _ => rfl
    rw [Finset.sum_add_distrib, hsum_shift] at h2
    linarith
  have hcoset_le :
      ∑ x : Fin n → ZMod 2, ∑ y : Fin n → ZMod 2,
        (if x + y ∈ K then |f x| * |f y| else 0) ≤
      (2 : ℝ) ^ (n - R) * ∑ x : Fin n → ZMod 2, f x ^ 2 := by
    rw [hcoset]
    calc
      ∑ k : K, ∑ x : Fin n → ZMod 2, |f x| * |f (x + k.1)|
        ≤ ∑ _k : K, ∑ x : Fin n → ZMod 2, f x ^ 2 :=
          Finset.sum_le_sum fun k _ => hshift_bound k
      _ = (Fintype.card K : ℝ) * ∑ x : Fin n → ZMod 2, f x ^ 2 := by simp
      _ ≤ (2 : ℝ) ^ (n - R) * ∑ x : Fin n → ZMod 2, f x ^ 2 :=
          mul_le_mul_of_nonneg_right hK_card (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpow_eq : (2 : ℝ) ^ n * (2 : ℝ) ^ (n - R) = (2 : ℝ) ^ (2 * n - R) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (n - R) * ∑ x, f x ^ 2) :=
        le_trans hle_abs (mul_le_mul_of_nonneg_left hcoset_le (by positivity))
    _ = (2 : ℝ) ^ (2 * n - R) * ∑ x, f x ^ 2 := by
        rw [← mul_assoc, hpow_eq]

lemma sum_E_bound {n m R : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hM_rank : ∀ ℓ ∈ M, ℓ ≠ 0 → R ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)))
    (S Z : Finset (Fin n → ZMod 2)) :
    |∑ x ∈ S, ∑ y ∈ Z,
      ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) -
        (1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M))| ≤
      Real.sqrt ((S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R)) := by
  set d := Module.finrank (ZMod 2) M
  have hrewrite :
      ∑ x ∈ S, ∑ y ∈ Z,
        ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - (1 - (2 : ℝ)⁻¹ ^ d)) =
        - ((2 : ℝ)⁻¹ ^ d) *
          ∑ ℓ ∈ (Finset.univ : Finset M).erase 0,
            ∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ) := by
    calc
      ∑ x ∈ S, ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - (1 - (2 : ℝ)⁻¹ ^ d))
        = ∑ x ∈ S, ∑ y ∈ Z,
            (- ((2 : ℝ)⁻¹ ^ d) *
              ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          exact indicator_eq_char_sum q M x y
      _ = - ((2 : ℝ)⁻¹ ^ d) *
            ∑ x ∈ S, ∑ y ∈ Z,
              ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ) := by
          simp only [← Finset.mul_sum]
      _ = - ((2 : ℝ)⁻¹ ^ d) *
            ∑ ℓ ∈ (Finset.univ : Finset M).erase 0,
              ∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ) := by
          congr 1
          have h1 : ∀ x,
              (∑ y ∈ Z, ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, chi (qbar q M (x + y) ℓ)) =
              ∑ ℓ ∈ (Finset.univ : Finset M).erase 0, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ) :=
            fun _ => Finset.sum_comm
          simp_rw [h1]
          exact Finset.sum_comm
  rw [hrewrite, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hterm : ∀ ℓ ∈ (Finset.univ : Finset M).erase 0,
      |∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)| ≤
        Real.sqrt ((S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R)) := by
    intro ℓ hℓ
    have hℓne : ℓ.1 ≠ 0 := fun h => (Finset.mem_erase.mp hℓ).1 (Subtype.ext h)
    have hR := hM_rank ℓ.1 ℓ.2 hℓne
    let f : (Fin n → ZMod 2) → ℝ := fun y => if y ∈ Z then 1 else 0
    have hf_sum : ∑ y : Fin n → ZMod 2, f y ^ 2 = (Z.card : ℝ) := by simp [f]
    have hinner_eq : ∀ x, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ) =
        ∑ y : Fin n → ZMod 2, chi (qbar q M (y + x) ℓ) * f y := by
      intro x
      calc
        ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)
          = ∑ y : Fin n → ZMod 2, if y ∈ Z then chi (qbar q M (x + y) ℓ) else 0 := by
            rw [← Finset.sum_filter]
            congr 1
            ext y
            simp
        _ = ∑ y : Fin n → ZMod 2, chi (qbar q M (y + x) ℓ) * f y := by
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [f]
            rw [add_comm x y]
            split_ifs <;> ring
    have hcs :
        (∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)) ^ 2 ≤
          (S.card : ℝ) * ∑ x ∈ S, (∑ y ∈ Z, chi (qbar q M (x + y) ℓ)) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
        (fun x => ∑ y ∈ Z, chi (qbar q M (x + y) ℓ))
      simpa using this
    have hop := op_norm_single_char q B hB M ℓ hR f
    have hsub : ∑ x ∈ S, (∑ y ∈ Z, chi (qbar q M (x + y) ℓ)) ^ 2 ≤
        ∑ x : Fin n → ZMod 2, (∑ y : Fin n → ZMod 2, chi (qbar q M (y + x) ℓ) * f y) ^ 2 := by
      calc
        ∑ x ∈ S, (∑ y ∈ Z, chi (qbar q M (x + y) ℓ)) ^ 2
          = ∑ x ∈ S, (∑ y : Fin n → ZMod 2, chi (qbar q M (y + x) ℓ) * f y) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => by rw [hinner_eq x]
        _ ≤ ∑ x : Fin n → ZMod 2, (∑ y : Fin n → ZMod 2, chi (qbar q M (y + x) ℓ) * f y) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg _
    have hsq_le : (∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)) ^ 2 ≤
        (S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R) := by
      calc
        (∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)) ^ 2
          ≤ (S.card : ℝ) * ((2 : ℝ) ^ (2 * n - R) * (Z.card : ℝ)) := by
            refine le_trans hcs (mul_le_mul_of_nonneg_left (le_trans hsub ?_) (Nat.cast_nonneg _))
            simpa [hf_sum] using hop
        _ = (S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R) := by ring
    exact Real.abs_le_sqrt hsq_le
  have htri :
      |∑ ℓ ∈ (Finset.univ : Finset M).erase 0,
        ∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)| ≤
      ∑ ℓ ∈ (Finset.univ : Finset M).erase 0,
        |∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)| := Finset.abs_sum_le_sum_abs _ _
  have hcard_er : (((Finset.univ : Finset M).erase 0).card : ℝ) ≤ (2 : ℝ) ^ d := by
    have hle : ((Finset.univ : Finset M).erase 0).card ≤ Fintype.card M :=
      (Finset.erase_subset 0 Finset.univ).trans (Finset.subset_univ _) |> Finset.card_le_card
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := M)
    rw [ZMod.card] at hc
    rw [hc] at hle
    exact_mod_cast hle
  calc
    (2 : ℝ)⁻¹ ^ d * |∑ ℓ ∈ (Finset.univ : Finset M).erase 0,
        ∑ x ∈ S, ∑ y ∈ Z, chi (qbar q M (x + y) ℓ)|
      ≤ (2 : ℝ)⁻¹ ^ d *
          (∑ _ℓ ∈ (Finset.univ : Finset M).erase 0,
            Real.sqrt ((S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R))) := by
        refine mul_le_mul_of_nonneg_left (le_trans htri (Finset.sum_le_sum hterm)) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ d * ((((Finset.univ : Finset M).erase 0).card : ℝ) *
          Real.sqrt ((S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R))) := by simp
    _ ≤ (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d *
          Real.sqrt ((S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcard_er (Real.sqrt_nonneg _)) (by positivity)
    _ = Real.sqrt ((S.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R)) := by
        have hpow : (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d = 1 := by
          rw [← mul_pow]
          norm_num
        rw [← mul_assoc, hpow, one_mul]

lemma card_BMinus_le {n m R : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hM_rank : ∀ ℓ ∈ M, ℓ ≠ 0 → R ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)))
    (Z : Finset (Fin n → ZMod 2)) {ε : ℝ} (hε : 0 < ε) :
    ((Z.filter fun v =>
      ((Z.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ) <
        ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε) * Z.card).card : ℝ) ≤
      (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * Z.card) := by
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = 1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M := ⟨_, rfl⟩
  rw [← hp_def]
  set BMinus := Z.filter fun v =>
    ((Z.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ) < (p - ε) * Z.card
  by_cases hB0 : BMinus.card = 0
  · rw [hB0, Nat.cast_zero]; positivity
  have hBpos : (0 : ℝ) < BMinus.card := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hZne : Z.card ≠ 0 := by
    intro h0
    have : BMinus.card ≤ Z.card := Finset.card_filter_le _ _
    omega
  have hZpos : (0 : ℝ) < Z.card := by exact_mod_cast Nat.pos_of_ne_zero hZne
  have hsum_neg :
      ∑ x ∈ BMinus, ∑ y ∈ Z,
        ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p) ≤
      - (ε * BMinus.card * Z.card) := by
    have hrow : ∀ x ∈ BMinus,
        ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p) ≤ - (ε * Z.card) := by
      intro x hx
      have hx_lt : ((Z.filter fun w => qbar q M (x + w) ≠ 0).card : ℝ) < (p - ε) * Z.card :=
        (Finset.mem_filter.mp hx).2
      have hcard_eq :
          ∑ y ∈ Z, (if qbar q M (x + y) = 0 then (0 : ℝ) else 1) =
            ((Z.filter fun w => qbar q M (x + w) ≠ 0).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all
      rw [Finset.sum_sub_distrib, hcard_eq, Finset.sum_const, nsmul_eq_mul]
      linarith
    calc
      ∑ x ∈ BMinus, ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p)
        ≤ ∑ _x ∈ BMinus, (- (ε * Z.card)) := Finset.sum_le_sum hrow
      _ = - (ε * BMinus.card * Z.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hdisc : |∑ x ∈ BMinus, ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p)| ≤
      Real.sqrt ((BMinus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R)) := by
    rw [hp_def]
    exact sum_E_bound q B hB M hM_rank BMinus Z
  have habs : ε * BMinus.card * Z.card ≤
      Real.sqrt ((BMinus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R)) := by
    have hneg_le : ε * BMinus.card * Z.card ≤
        |∑ x ∈ BMinus, ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p)| := by
      rw [abs_of_nonpos (by linarith [show 0 ≤ ε * BMinus.card * Z.card by positivity])]
      linarith
    exact le_trans hneg_le hdisc
  have hsq : (ε * BMinus.card * Z.card) ^ 2 ≤
      (BMinus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R) := by
    calc
      (ε * BMinus.card * Z.card) ^ 2
        ≤ (Real.sqrt ((BMinus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) habs 2
      _ = (BMinus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R) :=
          Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hmul : (BMinus.card : ℝ) * Z.card * ((BMinus.card : ℝ) * (ε ^ 2 * Z.card)) ≤
      (BMinus.card : ℝ) * Z.card * (2 : ℝ) ^ (2 * n - R) := by
    have heq : (BMinus.card : ℝ) * Z.card * ((BMinus.card : ℝ) * (ε ^ 2 * Z.card)) =
        (ε * BMinus.card * Z.card) ^ 2 := by ring
    rw [heq]
    exact hsq
  exact le_of_mul_le_mul_left hmul (by positivity)

lemma card_BPlus_le {n m R : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hM_rank : ∀ ℓ ∈ M, ℓ ≠ 0 → R ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)))
    (Z : Finset (Fin n → ZMod 2)) {ε : ℝ} (hε : 0 < ε) :
    ((Z.filter fun v =>
      ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) + ε) * Z.card <
        ((Z.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * Z.card) := by
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = 1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M := ⟨_, rfl⟩
  rw [← hp_def]
  set BPlus := Z.filter fun v =>
    (p + ε) * Z.card < ((Z.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ)
  by_cases hB0 : BPlus.card = 0
  · rw [hB0, Nat.cast_zero]; positivity
  have hBpos : (0 : ℝ) < BPlus.card := by exact_mod_cast Nat.pos_of_ne_zero hB0
  have hZne : Z.card ≠ 0 := by
    intro h0
    have : BPlus.card ≤ Z.card := Finset.card_filter_le _ _
    omega
  have hZpos : (0 : ℝ) < Z.card := by exact_mod_cast Nat.pos_of_ne_zero hZne
  have hsum_pos :
      ε * BPlus.card * Z.card ≤
      ∑ x ∈ BPlus, ∑ y ∈ Z,
        ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p) := by
    have hrow : ∀ x ∈ BPlus,
        ε * Z.card ≤ ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p) := by
      intro x hx
      have hx_gt : (p + ε) * Z.card < ((Z.filter fun w => qbar q M (x + w) ≠ 0).card : ℝ) :=
        (Finset.mem_filter.mp hx).2
      have hcard_eq :
          ∑ y ∈ Z, (if qbar q M (x + y) = 0 then (0 : ℝ) else 1) =
            ((Z.filter fun w => qbar q M (x + w) ≠ 0).card : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp_all
      rw [Finset.sum_sub_distrib, hcard_eq, Finset.sum_const, nsmul_eq_mul]
      linarith
    calc
      ε * BPlus.card * Z.card = ∑ _x ∈ BPlus, (ε * Z.card) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ BPlus, ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p) :=
          Finset.sum_le_sum hrow
  have hdisc : |∑ x ∈ BPlus, ∑ y ∈ Z, ((if qbar q M (x + y) = 0 then (0 : ℝ) else 1) - p)| ≤
      Real.sqrt ((BPlus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R)) := by
    rw [hp_def]
    exact sum_E_bound q B hB M hM_rank BPlus Z
  have habs : ε * BPlus.card * Z.card ≤
      Real.sqrt ((BPlus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R)) :=
    le_trans hsum_pos (le_trans (le_abs_self _) hdisc)
  have hsq : (ε * BPlus.card * Z.card) ^ 2 ≤
      (BPlus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R) := by
    calc
      (ε * BPlus.card * Z.card) ^ 2
        ≤ (Real.sqrt ((BPlus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) habs 2
      _ = (BPlus.card : ℝ) * (Z.card : ℝ) * (2 : ℝ) ^ (2 * n - R) :=
          Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hmul : (BPlus.card : ℝ) * Z.card * ((BPlus.card : ℝ) * (ε ^ 2 * Z.card)) ≤
      (BPlus.card : ℝ) * Z.card * (2 : ℝ) ^ (2 * n - R) := by
    have heq : (BPlus.card : ℝ) * Z.card * ((BPlus.card : ℝ) * (ε ^ 2 * Z.card)) =
        (ε * BPlus.card * Z.card) ^ 2 := by ring
    rw [heq]
    exact hsq
  exact le_of_mul_le_mul_left hmul (by positivity)

end FourierDiscrepancy

section CliqueCounting

noncomputable def cliques {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (Z : Finset (Fin n → ZMod 2)) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    ∑ v ∈ Z, cliques q M (Z.filter fun w => qbar q M (v + w) ≠ 0) k

lemma cliques_le_tuples {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (Z : Finset (Fin n → ZMod 2)) (k : ℕ) :
    cliques q M Z k ≤
      (Finset.univ.filter fun f : Fin k → (Fin n → ZMod 2) =>
        (∀ i, f i ∈ Z) ∧ ∀ i j : Fin k, i < j → qbar q M (f i + f j) ≠ 0).card := by
  induction k generalizing Z with
  | zero =>
    simp [cliques]
  | succ k ih =>
    rw [cliques]
    have hstep :
        ∑ v ∈ Z, cliques q M (Z.filter fun w => qbar q M (v + w) ≠ 0) k ≤
        ∑ v ∈ Z, (Finset.univ.filter fun g : Fin k → (Fin n → ZMod 2) =>
          (∀ i, g i ∈ Z.filter fun w => qbar q M (v + w) ≠ 0) ∧
          ∀ i j : Fin k, i < j → qbar q M (g i + g j) ≠ 0).card :=
      Finset.sum_le_sum fun v _ => ih _
    refine le_trans hstep ?_
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => Fin.cons p.1 p.2) ?_ ?_
    · rintro ⟨v, g⟩ hp
      have hp' := Finset.mem_sigma.mp hp
      have hv : v ∈ Z := hp'.1
      have hg := (Finset.mem_filter.mp hp'.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro i
        refine Fin.cases hv (fun j => ?_) i
        exact (Finset.mem_filter.mp (hg.1 j)).1
      · intro i j hij
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact (Fin.not_lt_zero _ hij).elim
        · simpa using (Finset.mem_filter.mp (hg.1 j')).2
        · exact (Fin.not_lt_zero _ hij).elim
        · simpa using hg.2 i' j' (Fin.succ_lt_succ_iff.mp hij)
    · rintro ⟨v₁, g₁⟩ _ ⟨v₂, g₂⟩ _ h
      have hv : v₁ = v₂ := by simpa using congrFun h 0
      subst hv
      congr 1
      ext j x
      simpa using congrFun (congrFun h j.succ) x

lemma cliques_lower_bound {n m R T : ℕ} (hRn : R ≤ n)
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hM_rank : ∀ ℓ ∈ M, ℓ ≠ 0 → R ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpε_pos : 0 < (1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε)
    (hpε_le : (1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε ≤ 1)
    (hmaster : 1 ≤ ε ^ 3 * ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε) ^ (2 * T) * (2 : ℝ) ^ R)
    (k : ℕ) (hk : k ≤ T) (X : Finset (Fin n → ZMod 2))
    (hX : ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε) ^ (T - k) * (2 : ℝ) ^ n ≤ X.card) :
    (1 - ε) ^ k *
      ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε) ^ (Nat.choose k 2) *
      (X.card : ℝ) ^ k ≤ cliques q M X k := by
  obtain ⟨qval, hqval_def⟩ : ∃ qval : ℝ,
      qval = (1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε := ⟨_, rfl⟩
  rw [← hqval_def] at hpε_pos hpε_le hmaster hX ⊢
  induction k generalizing X with
  | zero =>
    simp [cliques]
  | succ k ih =>
    have hk_le : k ≤ T := by omega
    obtain ⟨BMinus, hBM_def⟩ : ∃ BMinus : Finset (Fin n → ZMod 2),
        BMinus = X.filter fun v =>
          ((X.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ) < qval * X.card := ⟨_, rfl⟩
    obtain ⟨Xgood, hXg_def⟩ : ∃ Xgood : Finset (Fin n → ZMod 2),
        Xgood = X.filter fun v =>
          qval * X.card ≤ ((X.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ) := ⟨_, rfl⟩
    have hsplit : X.card = BMinus.card + Xgood.card := by
      have hXg_not : Xgood = X.filter fun v =>
          ¬ ((X.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ) < qval * X.card := by
        rw [hXg_def]
        ext v
        simp only [Finset.mem_filter, not_lt]
      rw [hBM_def, hXg_not]
      exact (Finset.card_filter_add_card_filter_not (s := X)
        (p := fun v => ((X.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ) < qval * X.card)).symm
    have hX_pos : (0 : ℝ) < X.card := by
      have hpos1 : 0 < qval ^ (T - (k + 1)) * (2 : ℝ) ^ n :=
        mul_pos (pow_pos hpε_pos _) (pow_pos zero_lt_two _)
      linarith
    have hX_ge_qT : qval ^ T * (2 : ℝ) ^ n ≤ X.card := by
      have hpow : qval ^ T ≤ qval ^ (T - (k + 1)) :=
        pow_le_pow_of_le_one (le_of_lt hpε_pos) hpε_le (by omega)
      exact le_trans (mul_le_mul_of_nonneg_right hpow (pow_nonneg zero_lt_two.le _)) hX
    have hBM_le : (BMinus.card : ℝ) ≤ ε * X.card := by
      have hdisc : (BMinus.card : ℝ) ≤ (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * X.card) := by
        rw [hBM_def, hqval_def]
        exact card_BMinus_le q B hB M hM_rank X hε
      have hpow_2R : (2 : ℝ) ^ (2 * n - R) ≤ (2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ R := by
        rw [le_div_iff₀ (pow_pos zero_lt_two _), ← pow_add, Nat.sub_add_cancel (by omega)]
      have hX2 : qval ^ (2 * T) * ((2 : ℝ) ^ n) ^ 2 ≤ (X.card : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hpε_pos.le _) (pow_nonneg zero_lt_two.le _))
          hX_ge_qT 2
        rw [mul_pow, ← pow_mul, mul_comm T 2] at h
        exact h
      have h2n_eq : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by
        rw [← pow_mul, mul_comm n 2]
      have hX_ne : (X.card : ℝ) ≠ 0 := ne_of_gt hX_pos
      have hden_pos : 0 < ε ^ 2 * (2 : ℝ) ^ R * X.card :=
        mul_pos (mul_pos (sq_pos_of_pos hε) (pow_pos zero_lt_two _)) hX_pos
      have hden_pos' : 0 < ε ^ 2 * X.card := mul_pos (sq_pos_of_pos hε) hX_pos
      have hdiv_eq : ((X.card : ℝ) ^ 2 / qval ^ (2 * T)) / (ε ^ 2 * (2 : ℝ) ^ R * X.card) =
          (X.card : ℝ) / (ε ^ 2 * qval ^ (2 * T) * (2 : ℝ) ^ R) := by
        calc
          ((X.card : ℝ) ^ 2 / qval ^ (2 * T)) / (ε ^ 2 * (2 : ℝ) ^ R * X.card)
            = ((X.card : ℝ) * X.card) / (qval ^ (2 * T) * (ε ^ 2 * (2 : ℝ) ^ R * X.card)) := by
              rw [sq, div_div]
          _ = ((X.card : ℝ) * X.card) / ((qval ^ (2 * T) * (ε ^ 2 * (2 : ℝ) ^ R)) * X.card) := by
              ring_nf
          _ = (X.card : ℝ) / (qval ^ (2 * T) * (ε ^ 2 * (2 : ℝ) ^ R)) :=
              mul_div_mul_right _ _ hX_ne
          _ = (X.card : ℝ) / (ε ^ 2 * qval ^ (2 * T) * (2 : ℝ) ^ R) := by ring_nf
      have hdiv_eps : (X.card : ℝ) / (1 / ε) = ε * X.card := by
        rw [div_div_eq_mul_div, div_one, mul_comm]
      calc
        (BMinus.card : ℝ) ≤ (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * X.card) := hdisc
        _ ≤ ((2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ R) / (ε ^ 2 * X.card) :=
          div_le_div_of_nonneg_right hpow_2R hden_pos'.le
        _ = ((2 : ℝ) ^ n) ^ 2 / (ε ^ 2 * (2 : ℝ) ^ R * X.card) := by
          rw [h2n_eq]; ring
        _ ≤ ((X.card : ℝ) ^ 2 / qval ^ (2 * T)) / (ε ^ 2 * (2 : ℝ) ^ R * X.card) := by
          refine div_le_div_of_nonneg_right ?_ hden_pos.le
          rw [le_div_iff₀ (pow_pos hpε_pos _), mul_comm]
          exact hX2
        _ = (X.card : ℝ) / (ε ^ 2 * qval ^ (2 * T) * (2 : ℝ) ^ R) := hdiv_eq
        _ ≤ (X.card : ℝ) / (1 / ε) := by
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (one_div_pos.mpr hε) ?_
          rw [div_le_iff₀ hε]
          calc
            1 ≤ ε ^ 3 * qval ^ (2 * T) * (2 : ℝ) ^ R := hmaster
            _ = ε ^ 2 * qval ^ (2 * T) * (2 : ℝ) ^ R * ε := by ring
        _ = ε * X.card := hdiv_eps
    have hXgood_ge : (1 - ε) * X.card ≤ Xgood.card := by
      have hs : (X.card : ℝ) = BMinus.card + Xgood.card := by exact_mod_cast hsplit
      linarith
    have hsum_sub :
        ∑ v ∈ Xgood, (cliques q M (X.filter fun w => qbar q M (v + w) ≠ 0) k : ℝ) ≤
        ∑ v ∈ X, (cliques q M (X.filter fun w => qbar q M (v + w) ≠ 0) k : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      rw [hXg_def]
      exact Finset.filter_subset _ _
    have hterm_ge : ∀ v ∈ Xgood,
        (1 - ε) ^ k * qval ^ (Nat.choose k 2) * (qval * X.card) ^ k ≤
          (cliques q M (X.filter fun w => qbar q M (v + w) ≠ 0) k : ℝ) := by
      intro v hv
      rw [hXg_def] at hv
      set Xv := X.filter fun w => qbar q M (v + w) ≠ 0
      have hv_deg : qval * X.card ≤ Xv.card := (Finset.mem_filter.mp hv).2
      have hXv_pow : qval ^ (T - k) * (2 : ℝ) ^ n ≤ Xv.card := by
        have hexp : T - k = 1 + (T - (k + 1)) := by omega
        calc
          qval ^ (T - k) * (2 : ℝ) ^ n
            = qval * (qval ^ (T - (k + 1)) * (2 : ℝ) ^ n) := by
              rw [hexp, pow_add, pow_one, mul_assoc]
          _ ≤ qval * X.card := mul_le_mul_of_nonneg_left hX (le_of_lt hpε_pos)
          _ ≤ Xv.card := hv_deg
      have hih := ih hk_le Xv hXv_pow
      have hpow_le : (qval * X.card) ^ k ≤ (Xv.card : ℝ) ^ k :=
        pow_le_pow_left₀ (mul_nonneg hpε_pos.le (Nat.cast_nonneg _)) hv_deg k
      have hc0 : 0 ≤ (1 - ε) ^ k * qval ^ Nat.choose k 2 :=
        mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hpε_pos.le _)
      exact le_trans (mul_le_mul_of_nonneg_left hpow_le hc0) hih
    have hcho : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
      simp only [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hnonneg_tail : 0 ≤ (1 - ε) ^ k * qval ^ Nat.choose k 2 * (qval * X.card) ^ k :=
      mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hpε_pos.le _))
        (pow_nonneg (mul_nonneg hpε_pos.le (Nat.cast_nonneg _)) _)
    calc
      (1 - ε) ^ (k + 1) * qval ^ Nat.choose (k + 1) 2 * (X.card : ℝ) ^ (k + 1)
        = ((1 - ε) * X.card) * ((1 - ε) ^ k * qval ^ Nat.choose k 2 * (qval * X.card) ^ k) := by
          rw [hcho, pow_add, pow_succ, pow_succ, mul_pow]
          ring
      _ ≤ (Xgood.card : ℝ) * ((1 - ε) ^ k * qval ^ Nat.choose k 2 * (qval * X.card) ^ k) :=
          mul_le_mul_of_nonneg_right hXgood_ge hnonneg_tail
      _ = ∑ _v ∈ Xgood, ((1 - ε) ^ k * qval ^ Nat.choose k 2 * (qval * X.card) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Xgood, (cliques q M (X.filter fun w => qbar q M (v + w) ≠ 0) k : ℝ) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ v ∈ X, (cliques q M (X.filter fun w => qbar q M (v + w) ≠ 0) k : ℝ) := hsum_sub
      _ = (cliques q M X (k + 1) : ℝ) := by
          rw [cliques]
          exact (Nat.cast_sum _ _).symm

section HyperplaneUpper

noncomputable def ZOf {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (H : Finset (Fin n → ZMod 2)) {k : ℕ} (g : Fin k → (Fin n → ZMod 2)) (r : ℕ) :
    Finset (Fin n → ZMod 2) :=
  H.filter fun w => ∀ i : Fin k, (i : ℕ) < r → qbar q M (g i + w) ≠ 0

lemma ZOf_zero {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (H : Finset (Fin n → ZMod 2)) {k : ℕ} (g : Fin k → (Fin n → ZMod 2)) :
    ZOf q M H g 0 = H := by
  ext w
  simp [ZOf]

lemma ZOf_succ {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (H : Finset (Fin n → ZMod 2)) {k : ℕ} (g : Fin k → (Fin n → ZMod 2))
    {r : ℕ} (hr : r < k) :
    ZOf q M H g (r + 1) = (ZOf q M H g r).filter fun w => qbar q M (g ⟨r, hr⟩ + w) ≠ 0 := by
  ext w
  simp only [ZOf, Finset.mem_filter]
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨⟨hw, fun i hi => h i (by omega)⟩, h ⟨r, hr⟩ (by simp)⟩
  · rintro ⟨⟨hw, h⟩, hlast⟩
    refine ⟨hw, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact h i hlt
    · have : i = ⟨r, hr⟩ := Fin.ext heq
      subst this
      exact hlast

lemma ZOf_init {n m : ℕ}
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (H : Finset (Fin n → ZMod 2)) {k : ℕ} (g : Fin (k + 1) → (Fin n → ZMod 2))
    {r : ℕ} (hr : r ≤ k) :
    ZOf q M H (fun i : Fin k => g i.castSucc) r = ZOf q M H g r := by
  ext w
  simp only [ZOf, Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro h i hi
    have hi' : (i : ℕ) < k := by omega
    simpa using h ⟨i.1, hi'⟩ hi
  · intro h i hi
    exact h i.castSucc hi

lemma ZOf_prefix {n m T s : ℕ} (hs : s ≤ T)
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (H : Finset (Fin n → ZMod 2)) (f : Fin T → (Fin n → ZMod 2))
    {r : ℕ} (hr : r ≤ s) :
    ZOf q M H (fun i : Fin s => f (Fin.castLE hs i)) r = ZOf q M H f r := by
  ext w
  simp only [ZOf, Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro h i hi
    have hi' : (i : ℕ) < s := by omega
    simpa using h ⟨i.1, hi'⟩ hi
  · intro h i hi
    exact h (Fin.castLE hs i) hi

noncomputable def nonJ (T : ℕ) (J₀ : Finset (Fin T)) (s : ℕ) : ℕ :=
  ((Finset.range s).filter fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀).card

lemma nonJ_zero (T : ℕ) (J₀ : Finset (Fin T)) : nonJ T J₀ 0 = 0 := by
  simp [nonJ]

lemma nonJ_succ (T : ℕ) (J₀ : Finset (Fin T)) {s : ℕ} (hs : s < T) :
    nonJ T J₀ (s + 1) = nonJ T J₀ s + if (⟨s, hs⟩ : Fin T) ∈ J₀ then 0 else 1 := by
  unfold nonJ
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hmem : (⟨s, hs⟩ : Fin T) ∈ J₀
  · have hnot : ¬ (¬ ∃ h : s < T, ⟨s, h⟩ ∈ J₀) := fun hc => hc ⟨hs, hmem⟩
    rw [if_neg hnot, if_pos hmem, add_zero]
  · have hyes : ¬ ∃ h : s < T, ⟨s, h⟩ ∈ J₀ := fun ⟨_, hc⟩ => hmem hc
    rw [if_pos hyes, if_neg hmem, Finset.card_insert_of_notMem (by simp)]

lemma sum_nonJ_lower (T : ℕ) (J₀ : Finset (Fin T)) {t₀ : ℕ} (ht₀ : t₀ ≤ T) :
    Nat.choose t₀ 2 ≤
      (∑ r ∈ (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀), nonJ T J₀ r) +
        2 * T * J₀.card := by
  by_cases hT0 : T = 0
  · subst hT0
    have ht0 : t₀ = 0 := by omega
    subst ht0
    simp
  have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
  have hr_le : ∀ r : ℕ, r ≤ nonJ T J₀ r + J₀.card := by
    intro r
    have hsplit := (Finset.card_filter_add_card_filter_not (s := Finset.range r)
      (p := fun x => ∃ h : x < T, ⟨x, h⟩ ∈ J₀)).symm
    rw [Finset.card_range] at hsplit
    have hinj : ((Finset.range r).filter (fun x => ∃ h : x < T, ⟨x, h⟩ ∈ J₀)).card ≤ J₀.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => if h : x < T then ⟨x, h⟩ else ⟨0, hTpos⟩) ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hxT, hmem⟩
        simp [hxT, hmem]
      · intro x₁ hx₁ x₂ hx₂ heq
        rcases (Finset.mem_filter.mp hx₁).2 with ⟨h1, _⟩
        rcases (Finset.mem_filter.mp hx₂).2 with ⟨h2, _⟩
        simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
        exact heq
    have hnonJ_eq : ((Finset.range r).filter (fun x => ¬ ∃ h : x < T, ⟨x, h⟩ ∈ J₀)).card =
        nonJ T J₀ r := rfl
    rw [hnonJ_eq] at hsplit
    omega
  have hcho : ∑ r ∈ Finset.range t₀, r = Nat.choose t₀ 2 := by
    induction t₀ with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), Nat.choose_succ_succ, show Nat.succ 1 = 2 from rfl,
        Nat.choose_one_right, add_comm]
  obtain ⟨A, hA_eq⟩ : ∃ A, A = (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀) :=
    ⟨_, rfl⟩
  obtain ⟨Bset, hB_eq⟩ : ∃ Bset, Bset = (Finset.range t₀).filter (fun r => ∃ h : r < T, ⟨r, h⟩ ∈ J₀) :=
    ⟨_, rfl⟩
  have hsum_range : Nat.choose t₀ 2 = (∑ r ∈ Bset, r) + ∑ r ∈ A, r := by
    rw [← hcho, hB_eq, hA_eq]
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range t₀)
      (fun r => ∃ h : r < T, ⟨r, h⟩ ∈ J₀) (fun r : ℕ => r)).symm
  have hB_card : Bset.card ≤ J₀.card := by
    rw [hB_eq]
    refine Finset.card_le_card_of_injOn
      (fun x => if h : x < T then ⟨x, h⟩ else ⟨0, hTpos⟩) ?_ ?_
    · intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxT, hmem⟩
      simp [hxT, hmem]
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases (Finset.mem_filter.mp hx₁).2 with ⟨h1, _⟩
      rcases (Finset.mem_filter.mp hx₂).2 with ⟨h2, _⟩
      simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      exact heq
  have hB_sum : ∑ r ∈ Bset, r ≤ T * J₀.card := by
    calc
      ∑ r ∈ Bset, r ≤ ∑ _r ∈ Bset, T := Finset.sum_le_sum fun r hr => by
        rw [hB_eq] at hr
        have : r < t₀ := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        omega
      _ = Bset.card * T := by simp
      _ ≤ J₀.card * T := Nat.mul_le_mul_right T hB_card
      _ = T * J₀.card := mul_comm _ _
  have hA_card : A.card ≤ T := by
    rw [hA_eq]
    calc
      ((Finset.range t₀).filter _).card ≤ (Finset.range t₀).card := Finset.card_filter_le _ _
      _ = t₀ := Finset.card_range t₀
      _ ≤ T := ht₀
  have hA_sum : ∑ r ∈ A, r ≤ (∑ r ∈ A, nonJ T J₀ r) + T * J₀.card := by
    calc
      ∑ r ∈ A, r ≤ ∑ r ∈ A, (nonJ T J₀ r + J₀.card) :=
        Finset.sum_le_sum fun r _ => hr_le r
      _ = (∑ r ∈ A, nonJ T J₀ r) + A.card * J₀.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ (∑ r ∈ A, nonJ T J₀ r) + T * J₀.card :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hA_card) _
  have h2TJ : 2 * T * J₀.card = T * J₀.card + T * J₀.card := by ring
  rw [← hA_eq]
  omega

lemma choose_diff_le_mul (t₀ T : ℕ) (ht₀ : t₀ ≤ T) :
    Nat.choose T 2 ≤ Nat.choose t₀ 2 + (T - t₀) * T := by
  have hsum : ∀ k : ℕ, ∑ r ∈ Finset.range k, r = Nat.choose k 2 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, show Nat.succ 1 = 2 from rfl,
        Nat.choose_one_right, add_comm]
  rw [← hsum T, ← hsum t₀]
  have hsplit : Finset.range T = Finset.range t₀ ∪ Finset.Ico t₀ T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range t₀) (Finset.Ico t₀ T) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range] at hx1
    simp only [Finset.mem_Ico] at hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hIco : ∑ r ∈ Finset.Ico t₀ T, r ≤ (T - t₀) * T := by
    calc
      ∑ r ∈ Finset.Ico t₀ T, r ≤ ∑ _r ∈ Finset.Ico t₀ T, T :=
        Finset.sum_le_sum fun r hr => le_of_lt (Finset.mem_Ico.mp hr).2
      _ = (T - t₀) * T := by simp
  omega

lemma prod_one_add_le_exp (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    (1 + a) ^ k ≤ Real.exp (k * a) := by
  have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  calc
    (1 + a) ^ k ≤ (Real.exp a) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp (k * a) := (Real.exp_nat_mul a k).symm

lemma geom_sum_one_eighth_le (T : ℕ) :
    ∑ k ∈ Finset.range T, ((1 : ℝ) / 8) ^ k ≤ 2 := by
  have hbound : ∀ k : ℕ, ∑ i ∈ Finset.range k, ((1 : ℝ) / 8) ^ i ≤ 2 - 2 * ((1 : ℝ) / 8) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hsucc : ((1 : ℝ) / 8) ^ (k + 1) = ((1 : ℝ) / 8) ^ k * (1 / 8) := pow_succ _ _
      have hpow0 : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ k := by positivity
      linarith
  have h0 : 0 ≤ ((1 : ℝ) / 8) ^ T := by positivity
  linarith [hbound T]

lemma tuples_hyperplane_upper_bound {n m R T : ℕ} (hT : 1 ≤ T)
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hM_rank : ∀ ℓ ∈ M, ℓ ≠ 0 → R ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)))
    (H : Finset (Fin n → ZMod 2))
    (hH_pos : 1 ≤ H.card)
    {ε L₀ : ℝ} (hε : 0 < ε) (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ H.card)
    (hη₁ : (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * H.card) *
      (min (1 : ℝ) ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) + ε))⁻¹ ^ (2 * T) ≤
      1 / (8 * (T : ℝ)))
    (hη₂ : (L₀ / H.card) *
      (min (1 : ℝ) ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) + ε))⁻¹ ^ T ≤ 1 / 8) :
    ((Finset.univ.filter fun f : Fin T → (Fin n → ZMod 2) =>
       (∀ i, f i ∈ H) ∧ ∀ i j : Fin T, i < j → qbar q M (f i + f j) ≠ 0).card : ℝ) ≤
      4 * (min (1 : ℝ) ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) + ε)) ^ (Nat.choose T 2) *
        (H.card : ℝ) ^ T := by
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = 1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M := ⟨_, rfl⟩
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ, θ = min 1 (p + ε) := ⟨_, rfl⟩
  have hθ_orig : θ = min (1 : ℝ) ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) + ε) := by
    rw [hθ_def, hp_def]
  rw [← hθ_orig] at hη₁ hη₂ ⊢
  have hp_nonneg : 0 ≤ p := by
    rw [hp_def]
    have hle : (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M ≤ 1 :=
      pow_le_one₀ (by positivity) (by norm_num)
    linarith
  have hθ_pos : 0 < θ := by
    rw [hθ_def]
    exact lt_min zero_lt_one (by linarith)
  have hθ_le_one : θ ≤ 1 := by
    rw [hθ_def]
    exact min_le_left _ _
  have hH_real_pos : (0 : ℝ) < H.card := by exact_mod_cast hH_pos
  let S : Finset (Fin T → (Fin n → ZMod 2)) :=
    Finset.univ.filter fun f =>
      (∀ i, f i ∈ H) ∧ ∀ i j : Fin T, i < j → qbar q M (f i + f j) ≠ 0
  let BPlus (Z : Finset (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
    Z.filter fun v => (p + ε) * Z.card < ((Z.filter fun w => qbar q M (v + w) ≠ 0).card : ℝ)
  let tstar (f : Fin T → (Fin n → ZMod 2)) : ℕ :=
    if h : ∃ t ≤ T, ((ZOf q M H f t).card : ℝ) < L₀ then Nat.find h else T
  let JOf (f : Fin T → (Fin n → ZMod 2)) : Finset (Fin T) :=
    Finset.univ.filter fun t => (t : ℕ) < tstar f ∧ f t ∈ BPlus (ZOf q M H f t)
  have htstar_bounds : ∀ f : Fin T → (Fin n → ZMod 2), 1 ≤ tstar f ∧ tstar f ≤ T := by
    intro f
    by_cases h : ∃ t ≤ T, ((ZOf q M H f t).card : ℝ) < L₀
    · simp only [tstar, dif_pos h]
      refine ⟨?_, (Nat.find_spec h).1⟩
      by_contra h0
      have hz : Nat.find h = 0 := by omega
      have hlt := (Nat.find_spec h).2
      rw [hz, ZOf_zero] at hlt
      linarith
    · simp only [tstar, dif_neg h]
      exact ⟨hT, le_rfl⟩
  have htstar_ge : ∀ f r, r < tstar f → L₀ ≤ ((ZOf q M H f r).card : ℝ) := by
    intro f r hr
    by_cases h : ∃ t ≤ T, ((ZOf q M H f t).card : ℝ) < L₀
    · simp only [tstar, dif_pos h] at hr
      by_contra hlt
      push Not at hlt
      have hrT : r ≤ T := le_trans (le_of_lt hr) (Nat.find_spec h).1
      exact Nat.lt_le_asymm hr (Nat.find_min' h ⟨hrT, hlt⟩)
    · simp only [tstar, dif_neg h] at hr
      push Not at h
      exact h r (by omega)
  have htstar_lt : ∀ f, tstar f < T → ((ZOf q M H f (tstar f)).card : ℝ) < L₀ := by
    intro f hlt
    by_cases h : ∃ t ≤ T, ((ZOf q M H f t).card : ℝ) < L₀
    · simp only [tstar, dif_pos h]
      exact (Nat.find_spec h).2
    · simp only [tstar, dif_neg h] at hlt
      omega
  let prefixSet (t₀ : ℕ) (ht₀ : t₀ ≤ T) (J₀ : Finset (Fin T)) (s : ℕ) (hs : s ≤ t₀) :
      Finset (Fin s → (Fin n → ZMod 2)) :=
    Finset.univ.filter fun g =>
      (∀ i : Fin s, g i ∈ H) ∧
      (∀ i j : Fin s, i < j → qbar q M (g i + g j) ≠ 0) ∧
      (∀ r : ℕ, r ≤ s → r < t₀ → L₀ ≤ ((ZOf q M H g r).card : ℝ)) ∧
      (∀ r : Fin s, (⟨r.1, by omega⟩ : Fin T) ∈ J₀ ↔ g r ∈ BPlus (ZOf q M H g r))
  have hZ_prefix_bound : ∀ (t₀ : ℕ) (ht₀ : t₀ ≤ T) (J₀ : Finset (Fin T))
      (s : ℕ) (hs : s ≤ t₀) (g : Fin s → (Fin n → ZMod 2)),
      g ∈ prefixSet t₀ ht₀ J₀ s hs →
      ((ZOf q M H g s).card : ℝ) ≤ θ ^ nonJ T J₀ s * (H.card : ℝ) := by
    intro t₀ ht₀ J₀ s
    induction s with
    | zero =>
      intro _ g _
      rw [ZOf_zero, nonJ_zero, pow_zero, one_mul]
    | succ s ih =>
      intro hs g hg
      have hs' : s ≤ t₀ := by omega
      have hsT : s < T := by omega
      let g' : Fin s → (Fin n → ZMod 2) := fun i => g i.castSucc
      have hg' : g' ∈ prefixSet t₀ ht₀ J₀ s hs' := by
        have hg_spec := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · intro i; exact hg_spec.1 i.castSucc
        · intro i j hij; exact hg_spec.2.1 i.castSucc j.castSucc hij
        · intro r hrs hrt
          rw [ZOf_init q M H g hrs]
          exact hg_spec.2.2.1 r (by omega) hrt
        · intro r
          rw [ZOf_init q M H g (by omega)]
          exact hg_spec.2.2.2 r.castSucc
      have hih := ih hs' g' hg'
      have hZ_eq : ZOf q M H g' s = ZOf q M H g s := ZOf_init q M H g le_rfl
      rw [ZOf_succ q M H g (by omega), ← hZ_eq]
      rw [nonJ_succ T J₀ hsT]
      have hg_spec := (Finset.mem_filter.mp hg).2
      split_ifs with hmem
      · rw [add_zero]
        have hsub : ((ZOf q M H g' s).filter fun w => qbar q M (g ⟨s, by simp⟩ + w) ≠ 0).card ≤
            (ZOf q M H g' s).card := Finset.card_filter_le _ _
        exact le_trans (by exact_mod_cast hsub) hih
      · have hnotB : g ⟨s, by simp⟩ ∉ BPlus (ZOf q M H g s) := by
          intro hb
          exact hmem ((hg_spec.2.2.2 ⟨s, by simp⟩).mpr hb)
        have hg_mem_Z : g ⟨s, by simp⟩ ∈ ZOf q M H g s := by
          simp only [ZOf, Finset.mem_filter]
          refine ⟨hg_spec.1 ⟨s, by simp⟩, fun i hi => ?_⟩
          exact hg_spec.2.1 i ⟨s, by simp⟩ hi
        have hdeg_le :
            (((ZOf q M H g s).filter fun w => qbar q M (g ⟨s, by simp⟩ + w) ≠ 0).card : ℝ) ≤
              (p + ε) * (ZOf q M H g s).card := by
          by_contra hgt
          push Not at hgt
          exact hnotB (Finset.mem_filter.mpr ⟨hg_mem_Z, hgt⟩)
        have hcard_le :
            (((ZOf q M H g s).filter fun w => qbar q M (g ⟨s, by simp⟩ + w) ≠ 0).card : ℝ) ≤
              1 * (ZOf q M H g s).card := by
          rw [one_mul]
          exact Nat.cast_le.mpr (Finset.card_filter_le _ _)
        have hθ_mul :
            (((ZOf q M H g s).filter fun w => qbar q M (g ⟨s, by simp⟩ + w) ≠ 0).card : ℝ) ≤
              θ * (ZOf q M H g s).card := by
          rw [hθ_def, min_mul_of_nonneg _ _ (Nat.cast_nonneg _)]
          exact le_min hcard_le hdeg_le
        rw [← hZ_eq] at hθ_mul
        calc
          _ ≤ θ * ((ZOf q M H g' s).card : ℝ) := hθ_mul
          _ ≤ θ * (θ ^ nonJ T J₀ s * (H.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hih (le_of_lt hθ_pos)
          _ = θ ^ (nonJ T J₀ s + 1) * (H.card : ℝ) := by
            rw [pow_add, pow_one]; ring
  let stepFactor (J₀ : Finset (Fin T)) (r : ℕ) : ℝ :=
    if h : r < T then
      if (⟨r, h⟩ : Fin T) ∈ J₀ then (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀)
      else θ ^ nonJ T J₀ r * (H.card : ℝ)
    else 1
  have hprefix_card : ∀ (t₀ : ℕ) (ht₀ : t₀ ≤ T) (J₀ : Finset (Fin T))
      (s : ℕ) (hs : s ≤ t₀),
      ((prefixSet t₀ ht₀ J₀ s hs).card : ℝ) ≤ ∏ r ∈ Finset.range s, stepFactor J₀ r := by
    intro t₀ ht₀ J₀ s
    induction s with
    | zero =>
      intro _
      have hcard1 : (prefixSet t₀ ht₀ J₀ 0 (Nat.zero_le _)).card ≤ 1 := by
        have hle := Finset.card_le_univ (prefixSet t₀ ht₀ J₀ 0 (Nat.zero_le _))
        simpa using hle
      simpa using (by exact_mod_cast hcard1 : ((_ : ℕ) : ℝ) ≤ 1)
    | succ s ih =>
      intro hs
      have hs' : s ≤ t₀ := by omega
      have hsT : s < T := by omega
      have hs_lt_t0 : s < t₀ := by omega
      have hih := ih hs'
      let extSet (g : Fin s → (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) :=
        if (⟨s, hsT⟩ : Fin T) ∈ J₀ then BPlus (ZOf q M H g s) else ZOf q M H g s
      have hinj :
          (prefixSet t₀ ht₀ J₀ (s + 1) hs).card ≤
            ((prefixSet t₀ ht₀ J₀ s hs').sigma extSet).card := by
        refine Finset.card_le_card_of_injOn
          (fun g => ⟨fun i : Fin s => g i.castSucc, g ⟨s, by simp⟩⟩) ?_ ?_
        · intro g hg
          have hg_spec := (Finset.mem_filter.mp hg).2
          have hg_prev : (fun i : Fin s => g i.castSucc) ∈ prefixSet t₀ ht₀ J₀ s hs' := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
            · intro i; exact hg_spec.1 i.castSucc
            · intro i j hij; exact hg_spec.2.1 i.castSucc j.castSucc hij
            · intro r hrs hrt
              rw [ZOf_init q M H g hrs]
              exact hg_spec.2.2.1 r (by omega) hrt
            · intro r
              rw [ZOf_init q M H g (by omega)]
              exact hg_spec.2.2.2 r.castSucc
          refine Finset.mem_sigma.mpr ⟨hg_prev, ?_⟩
          have hg_mem_Z : g ⟨s, by simp⟩ ∈ ZOf q M H (fun i : Fin s => g i.castSucc) s := by
            rw [ZOf_init q M H g le_rfl]
            simp only [ZOf, Finset.mem_filter]
            exact ⟨hg_spec.1 ⟨s, by simp⟩, fun i hi => hg_spec.2.1 i ⟨s, by simp⟩ hi⟩
          dsimp [extSet]
          split_ifs with hmem
          · have hb := (hg_spec.2.2.2 ⟨s, by simp⟩).mp hmem
            simpa [ZOf_init q M H g le_rfl] using hb
          · exact hg_mem_Z
        · intro g₁ _ g₂ _ heq
          have hhead : (fun i : Fin s => g₁ i.castSucc) = (fun i : Fin s => g₂ i.castSucc) :=
            congrArg Sigma.fst heq
          have hlast : g₁ ⟨s, by simp⟩ = g₂ ⟨s, by simp⟩ := by
            simpa using congrArg Sigma.snd heq
          ext i j
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hlt | hlast_i
          · have := congrFun (congrFun hhead ⟨i.1, hlt⟩) j
            simpa using this
          · have hi : i = ⟨s, by simp⟩ := Fin.ext hlast_i
            subst hi
            exact congrFun hlast j
      have hext_bound : ∀ g ∈ prefixSet t₀ ht₀ J₀ s hs',
          ((extSet g).card : ℝ) ≤ stepFactor J₀ s := by
        intro g hg
        dsimp [extSet, stepFactor]
        rw [dif_pos hsT]
        split_ifs with hmem
        · have hB_le : ((BPlus (ZOf q M H g s)).card : ℝ) ≤
              (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * (ZOf q M H g s).card) := by
            dsimp [BPlus]
            rw [hp_def]
            exact card_BPlus_le q B hB M hM_rank (ZOf q M H g s) hε
          have hL_le : L₀ ≤ ((ZOf q M H g s).card : ℝ) := by
            have hg_spec := (Finset.mem_filter.mp hg).2
            exact hg_spec.2.2.1 s le_rfl hs_lt_t0
          calc
            ((BPlus (ZOf q M H g s)).card : ℝ)
              ≤ (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * (ZOf q M H g s).card) := hB_le
            _ ≤ (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hL_le (by positivity))
        · exact hZ_prefix_bound t₀ ht₀ J₀ s hs' g hg
      have hsigma_real :
          (((prefixSet t₀ ht₀ J₀ s hs').sigma extSet).card : ℝ) ≤
            ((prefixSet t₀ ht₀ J₀ s hs').card : ℝ) * stepFactor J₀ s := by
        rw [Finset.card_sigma]
        push_cast
        calc
          ∑ g ∈ prefixSet t₀ ht₀ J₀ s hs', ((extSet g).card : ℝ)
            ≤ ∑ _g ∈ prefixSet t₀ ht₀ J₀ s hs', stepFactor J₀ s :=
              Finset.sum_le_sum hext_bound
          _ = ((prefixSet t₀ ht₀ J₀ s hs').card : ℝ) * stepFactor J₀ s := by
            rw [Finset.sum_const, nsmul_eq_mul]
      rw [Finset.prod_range_succ]
      have hsf_nonneg : 0 ≤ stepFactor J₀ s := by
        dsimp [stepFactor]
        rw [dif_pos hsT]
        split_ifs
        · positivity
        · exact mul_nonneg (pow_nonneg (le_of_lt hθ_pos) _) (Nat.cast_nonneg _)
      exact le_trans (by exact_mod_cast hinj)
        (le_trans hsigma_real (mul_le_mul_of_nonneg_right hih hsf_nonneg))
  have hfiber_bound : ∀ t₀ ∈ Finset.Icc 1 T,
      ∀ J₀ ∈ (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset,
      ((S.filter fun f => tstar f = t₀ ∧ JOf f = J₀).card : ℝ) ≤
        θ ^ (Nat.choose T 2) * (H.card : ℝ) ^ T *
          (1 / (8 * (T : ℝ))) ^ J₀.card * ((1 : ℝ) / 8) ^ (T - t₀) := by
    intro t₀ ht₀_mem J₀ hJ₀_mem
    have ht₀_ge : 1 ≤ t₀ := (Finset.mem_Icc.mp ht₀_mem).1
    have ht₀_le : t₀ ≤ T := (Finset.mem_Icc.mp ht₀_mem).2
    have hJ₀_sub : ∀ t ∈ J₀, (t : ℕ) < t₀ := fun t ht =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp hJ₀_mem ht)).2
    set Sfiber := S.filter fun f => tstar f = t₀ ∧ JOf f = J₀
    set Pgood := (prefixSet t₀ ht₀_le J₀ t₀ le_rfl).filter fun g =>
      t₀ = T ∨ ((ZOf q M H g t₀).card : ℝ) < L₀
    have hinj_fiber :
        Sfiber.card ≤
          (Pgood.sigma fun g => Fintype.piFinset fun _ : Fin (T - t₀) => ZOf q M H g t₀).card := by
      refine Finset.card_le_card_of_injOn
        (fun f => ⟨fun i : Fin t₀ => f (Fin.castLE ht₀_le i),
          fun j : Fin (T - t₀) => f ⟨t₀ + j.1, by omega⟩⟩) ?_ ?_
      · intro f hf
        have hfS := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
        have hft : tstar f = t₀ := (Finset.mem_filter.mp hf).2.1
        have hfJ : JOf f = J₀ := (Finset.mem_filter.mp hf).2.2
        have hgP : (fun i : Fin t₀ => f (Fin.castLE ht₀_le i)) ∈ Pgood := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, ?_⟩
          · intro i; exact hfS.1 _
          · intro i j hij; exact hfS.2 _ _ hij
          · intro r hrs hrt
            rw [ZOf_prefix ht₀_le q M H f hrs]
            exact htstar_ge f r (by rw [hft]; exact hrt)
          · intro r
            rw [ZOf_prefix ht₀_le q M H f (by omega), ← hfJ]
            simp only [JOf, Finset.mem_filter, Finset.mem_univ, true_and, hft]
            exact ⟨fun h => h.2, fun hb => ⟨r.2, hb⟩⟩
          · by_cases hT_eq : t₀ = T
            · left; exact hT_eq
            · right
              rw [ZOf_prefix ht₀_le q M H f le_rfl, ← hft]
              exact htstar_lt f (by omega)
        refine Finset.mem_sigma.mpr ⟨hgP, Fintype.mem_piFinset.mpr fun j => ?_⟩
        rw [ZOf_prefix ht₀_le q M H f le_rfl]
        simp only [ZOf, Finset.mem_filter]
        refine ⟨hfS.1 _, fun i hi => ?_⟩
        exact hfS.2 i ⟨t₀ + j.1, by omega⟩ (by simp [Fin.lt_def]; omega)
      · intro f₁ _ f₂ _ heq
        have hfst : (fun i : Fin t₀ => f₁ (Fin.castLE ht₀_le i)) =
            (fun i : Fin t₀ => f₂ (Fin.castLE ht₀_le i)) := congrArg Sigma.fst heq
        have hsnd : (fun j : Fin (T - t₀) => f₁ ⟨t₀ + j.1, by omega⟩) =
            (fun j : Fin (T - t₀) => f₂ ⟨t₀ + j.1, by omega⟩) := by
          simpa using congrArg Sigma.snd heq
        ext i x
        by_cases hi : (i : ℕ) < t₀
        · have := congrFun (congrFun hfst ⟨i.1, hi⟩) x
          simpa using this
        · have hj : i.1 - t₀ < T - t₀ := by omega
          have := congrFun (congrFun hsnd ⟨i.1 - t₀, hj⟩) x
          have hid : (⟨t₀ + (i.1 - t₀), by omega⟩ : Fin T) = i := by
            ext; simp; omega
          simpa [hid] using this
    have hsigma_le :
        ((Pgood.sigma fun g => Fintype.piFinset fun _ : Fin (T - t₀) => ZOf q M H g t₀).card : ℝ) ≤
          ((prefixSet t₀ ht₀_le J₀ t₀ le_rfl).card : ℝ) * L₀ ^ (T - t₀) := by
      rw [Finset.card_sigma]
      push_cast
      have htail : ∀ g ∈ Pgood,
          ((Fintype.piFinset fun _ : Fin (T - t₀) => ZOf q M H g t₀).card : ℝ) ≤ L₀ ^ (T - t₀) := by
        intro g hg
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
        push_cast
        rcases (Finset.mem_filter.mp hg).2 with hT_eq | hlt
        · simp [hT_eq]
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_of_lt hlt) (T - t₀)
      calc
        ∑ g ∈ Pgood, ((Fintype.piFinset fun _ : Fin (T - t₀) => ZOf q M H g t₀).card : ℝ)
          ≤ ∑ _g ∈ Pgood, L₀ ^ (T - t₀) := Finset.sum_le_sum htail
        _ = (Pgood.card : ℝ) * L₀ ^ (T - t₀) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((prefixSet t₀ ht₀_le J₀ t₀ le_rfl).card : ℝ) * L₀ ^ (T - t₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_filter_le _ _
    have hprod_step :
        ∏ r ∈ Finset.range t₀, stepFactor J₀ r =
          (H.card : ℝ) ^ t₀ *
            ((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) ^ J₀.card *
            θ ^ (∑ r ∈ (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀), nonJ T J₀ r) := by
      set A := (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀)
      set Bset := (Finset.range t₀).filter (fun r => ∃ h : r < T, ⟨r, h⟩ ∈ J₀)
      have hB_card : Bset.card = J₀.card := by
        refine Finset.card_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2.choose⟩) ?_ ?_ ?_
        · intro r hr; exact (Finset.mem_filter.mp hr).2.choose_spec
        · intro r₁ _ r₂ _ h; exact Fin.mk.inj h
        · intro t ht
          exact ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hJ₀_sub t ht), ⟨t.2, ht⟩⟩,
            Fin.ext rfl⟩
      have hsplit_prod :
          ∏ r ∈ Finset.range t₀, stepFactor J₀ r =
            (∏ r ∈ Bset, stepFactor J₀ r) * (∏ r ∈ A, stepFactor J₀ r) :=
        (Finset.prod_filter_mul_prod_filter_not (Finset.range t₀)
          (fun r => ∃ h : r < T, ⟨r, h⟩ ∈ J₀) (stepFactor J₀)).symm
      have hB_prod :
          ∏ r ∈ Bset, stepFactor J₀ r =
            (H.card : ℝ) ^ J₀.card *
              ((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) ^ J₀.card := by
        have hterm : ∀ r ∈ Bset,
            stepFactor J₀ r = (H.card : ℝ) * ((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) := by
          intro r hr
          have hrT : r < T := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) ht₀_le
          obtain ⟨h, hmem⟩ := (Finset.mem_filter.mp hr).2
          dsimp [stepFactor]
          rw [dif_pos hrT, if_pos (by convert hmem)]
          field_simp [ne_of_gt hH_real_pos]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, hB_card, mul_pow]
      have hA_prod :
          ∏ r ∈ A, stepFactor J₀ r =
            (H.card : ℝ) ^ A.card *
              θ ^ (∑ r ∈ A, nonJ T J₀ r) := by
        have hterm : ∀ r ∈ A, stepFactor J₀ r = (H.card : ℝ) * θ ^ nonJ T J₀ r := by
          intro r hr
          have hrT : r < T := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) ht₀_le
          have hnot : ¬ (⟨r, hrT⟩ : Fin T) ∈ J₀ := fun hc =>
            (Finset.mem_filter.mp hr).2 ⟨hrT, hc⟩
          dsimp [stepFactor]
          rw [dif_pos hrT, if_neg hnot]
          ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_pow_eq_pow_sum]
      have hAB_card : Bset.card + A.card = t₀ := by
        simpa [A, Bset] using Finset.card_filter_add_card_filter_not (s := Finset.range t₀)
          (p := fun r => ∃ h : r < T, ⟨r, h⟩ ∈ J₀)
      rw [hsplit_prod, hB_prod, hA_prod]
      have hH_pow : (H.card : ℝ) ^ J₀.card * (H.card : ℝ) ^ A.card = (H.card : ℝ) ^ t₀ := by
        rw [← pow_add, ← hB_card, hAB_card]
      calc
        ((H.card : ℝ) ^ J₀.card * ((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) ^ J₀.card) *
            ((H.card : ℝ) ^ A.card * θ ^ (∑ r ∈ A, nonJ T J₀ r))
          = ((H.card : ℝ) ^ J₀.card * (H.card : ℝ) ^ A.card) *
              ((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) ^ J₀.card *
              θ ^ (∑ r ∈ A, nonJ T J₀ r) := by ring
        _ = _ := by rw [hH_pow]
    have hθ_exp :
        θ ^ (∑ r ∈ (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀), nonJ T J₀ r) ≤
          θ ^ Nat.choose T 2 * (θ⁻¹ ^ (2 * T)) ^ J₀.card * (θ⁻¹ ^ T) ^ (T - t₀) := by
      have hsum_nat :
          Nat.choose T 2 ≤
            (∑ r ∈ (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀), nonJ T J₀ r) +
              (2 * T * J₀.card + (T - t₀) * T) := by
        have h1 := sum_nonJ_lower T J₀ ht₀_le
        have h2 := choose_diff_le_mul t₀ T ht₀_le
        omega
      have hle1 :
          θ ^ ((∑ r ∈ (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀), nonJ T J₀ r) +
            (2 * T * J₀.card + (T - t₀) * T)) ≤
          θ ^ Nat.choose T 2 :=
        pow_le_pow_of_le_one (le_of_lt hθ_pos) hθ_le_one hsum_nat
      rw [pow_add, pow_add] at hle1
      have hpos1 : 0 < θ ^ (2 * T * J₀.card) := by positivity
      have hpos2 : 0 < θ ^ ((T - t₀) * T) := by positivity
      calc
        θ ^ (∑ r ∈ (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀), nonJ T J₀ r)
          ≤ θ ^ Nat.choose T 2 * (θ ^ (2 * T * J₀.card))⁻¹ * (θ ^ ((T - t₀) * T))⁻¹ := by
            have hdiv := div_le_div_of_nonneg_right hle1 (mul_nonneg hpos1.le hpos2.le)
            rw [mul_div_cancel_right₀ _ (mul_pos hpos1 hpos2).ne', div_eq_mul_inv, mul_inv] at hdiv
            calc
              _ ≤ θ ^ Nat.choose T 2 * ((θ ^ (2 * T * J₀.card))⁻¹ * (θ ^ ((T - t₀) * T))⁻¹) := hdiv
              _ = θ ^ Nat.choose T 2 * (θ ^ (2 * T * J₀.card))⁻¹ * (θ ^ ((T - t₀) * T))⁻¹ := by ring
        _ = θ ^ Nat.choose T 2 * (θ⁻¹ ^ (2 * T)) ^ J₀.card * (θ⁻¹ ^ T) ^ (T - t₀) := by
            rw [← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm T (T - t₀)]
    have hL₀_pow : L₀ ^ (T - t₀) = (L₀ / (H.card : ℝ)) ^ (T - t₀) * (H.card : ℝ) ^ (T - t₀) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hH_real_pos.ne')]
    have hH_pow_T : (H.card : ℝ) ^ t₀ * (H.card : ℝ) ^ (T - t₀) = (H.card : ℝ) ^ T := by
      rw [← pow_add, Nat.add_sub_of_le ht₀_le]
    have hnonneg_L0 : 0 ≤ L₀ ^ (T - t₀) := pow_nonneg hL₀_pos.le _
    have hnonneg_base : 0 ≤ (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ)) * θ⁻¹ ^ (2 * T) :=
      mul_nonneg (div_nonneg (pow_nonneg zero_lt_two.le _)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hL₀_pos.le) (Nat.cast_nonneg _)))
        (pow_nonneg (inv_nonneg.mpr hθ_pos.le) _)
    have hnonneg_tail2 : 0 ≤ (L₀ / (H.card : ℝ)) * θ⁻¹ ^ T :=
      mul_nonneg (div_nonneg hL₀_pos.le (Nat.cast_nonneg _)) (pow_nonneg (inv_nonneg.mpr hθ_pos.le) _)
    have hc0 : 0 ≤ θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T :=
      mul_nonneg (pow_nonneg hθ_pos.le _) (pow_nonneg (Nat.cast_nonneg _) _)
    calc
      (Sfiber.card : ℝ)
        ≤ ((prefixSet t₀ ht₀_le J₀ t₀ le_rfl).card : ℝ) * L₀ ^ (T - t₀) :=
          le_trans (by exact_mod_cast hinj_fiber) hsigma_le
      _ ≤ (∏ r ∈ Finset.range t₀, stepFactor J₀ r) * L₀ ^ (T - t₀) :=
          mul_le_mul_of_nonneg_right (hprefix_card t₀ ht₀_le J₀ t₀ le_rfl) hnonneg_L0
      _ = ((H.card : ℝ) ^ t₀ * (H.card : ℝ) ^ (T - t₀)) *
            ((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) ^ J₀.card *
            (L₀ / (H.card : ℝ)) ^ (T - t₀) *
            θ ^ (∑ r ∈ (Finset.range t₀).filter (fun r => ¬ ∃ h : r < T, ⟨r, h⟩ ∈ J₀), nonJ T J₀ r) := by
          rw [hprod_step, hL₀_pow]
          ring
      _ ≤ (H.card : ℝ) ^ T *
            ((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) ^ J₀.card *
            (L₀ / (H.card : ℝ)) ^ (T - t₀) *
            (θ ^ Nat.choose T 2 * (θ⁻¹ ^ (2 * T)) ^ J₀.card * (θ⁻¹ ^ T) ^ (T - t₀)) := by
          rw [hH_pow_T]
          exact mul_le_mul_of_nonneg_left hθ_exp (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg (div_nonneg (pow_nonneg zero_lt_two.le _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) hL₀_pos.le) (Nat.cast_nonneg _))) _))
            (pow_nonneg (div_nonneg hL₀_pos.le (Nat.cast_nonneg _)) _))
      _ = θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T *
            (((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) * θ⁻¹ ^ (2 * T)) ^ J₀.card *
            ((L₀ / (H.card : ℝ)) * θ⁻¹ ^ T) ^ (T - t₀) := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T *
            (1 / (8 * (T : ℝ))) ^ J₀.card * ((1 : ℝ) / 8) ^ (T - t₀) := by
          have hb1 : (((2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * (H.card : ℝ))) * θ⁻¹ ^ (2 * T)) ^ J₀.card ≤
              (1 / (8 * (T : ℝ))) ^ J₀.card :=
            pow_le_pow_left₀ hnonneg_base hη₁ _
          have hb2 : ((L₀ / (H.card : ℝ)) * θ⁻¹ ^ T) ^ (T - t₀) ≤ ((1 : ℝ) / 8) ^ (T - t₀) :=
            pow_le_pow_left₀ hnonneg_tail2 hη₂ _
          have h8T : 0 ≤ (1 / (8 * (T : ℝ))) ^ J₀.card := by
            refine pow_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) _
          have h8pow : 0 ≤ ((1 : ℝ) / 8) ^ (T - t₀) := pow_nonneg (by norm_num) _
          exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 hc0) hb2 (pow_nonneg hnonneg_tail2 _)
            (mul_nonneg hc0 h8T)
  have hS_part :
      (S.card : ℝ) ≤
        ∑ t₀ ∈ Finset.Icc 1 T,
          ∑ J₀ ∈ (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset,
            ((S.filter fun f => tstar f = t₀ ∧ JOf f = J₀).card : ℝ) := by
    have hnat :
        S.card ≤
          ∑ t₀ ∈ Finset.Icc 1 T,
            ∑ J₀ ∈ (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset,
              (S.filter fun f => tstar f = t₀ ∧ JOf f = J₀).card := by
      have hcov : S ⊆
          (Finset.Icc 1 T).biUnion fun t₀ =>
            (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset.biUnion fun J₀ =>
              S.filter fun f => tstar f = t₀ ∧ JOf f = J₀ := by
        intro f hf
        refine Finset.mem_biUnion.mpr ⟨tstar f, Finset.mem_Icc.mpr (htstar_bounds f), ?_⟩
        refine Finset.mem_biUnion.mpr ⟨JOf f, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro t ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
        · exact Finset.mem_filter.mpr ⟨hf, rfl, rfl⟩
      calc
        S.card ≤ _ := Finset.card_le_card hcov
        _ ≤ ∑ t₀ ∈ Finset.Icc 1 T,
              ((Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset.biUnion fun J₀ =>
                S.filter fun f => tstar f = t₀ ∧ JOf f = J₀).card := Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum fun t₀ _ => Finset.card_biUnion_le
    exact_mod_cast hnat
  have hsum_J : ∀ t₀ ∈ Finset.Icc 1 T,
      ∑ J₀ ∈ (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset,
        (1 / (8 * (T : ℝ))) ^ J₀.card ≤ 2 := by
    intro t₀ _
    obtain ⟨A, hA_def⟩ : ∃ A : Finset (Fin T),
        A = Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀ := ⟨_, rfl⟩
    rw [← hA_def]
    have hprod : ∑ J₀ ∈ A.powerset, (1 / (8 * (T : ℝ))) ^ J₀.card =
        (1 + 1 / (8 * (T : ℝ))) ^ A.card := by
      have h0 := (Finset.prod_one_add (f := fun _ : Fin T => 1 / (8 * (T : ℝ))) A).symm
      rw [Finset.prod_const] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun J₀ _ => ?_
      rw [Finset.prod_const]
    have hA_le : A.card ≤ T := by
      rw [hA_def]
      calc
        (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).card
          ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
        _ = T := Fintype.card_fin T
    have hexp_le : (1 + 1 / (8 * (T : ℝ))) ^ A.card ≤ Real.exp (1 / 8) := by
      have h1 : (1 + 1 / (8 * (T : ℝ))) ^ A.card ≤ (1 + 1 / (8 * (T : ℝ))) ^ T :=
        pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 1 / (8 * (T : ℝ)) by positivity]) hA_le
      have h2 := prod_one_add_le_exp (1 / (8 * (T : ℝ))) (by positivity) T
      have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
      have h3 : (T : ℝ) * (1 / (8 * (T : ℝ))) = 1 / 8 := by
        field_simp [ne_of_gt hT_pos]
      rw [h3] at h2
      exact le_trans h1 h2
    have hexp_2 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
      have h8 : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hlt : Real.exp (1 / 8 : ℝ) ^ 8 < 2 ^ 8 := by
        rw [h8]
        linarith [Real.exp_one_lt_d9]
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 8 (by norm_num) hlt)
    rw [hprod]
    exact le_trans hexp_le hexp_2
  have hsum_t0 : ∑ t₀ ∈ Finset.Icc 1 T, ((1 : ℝ) / 8) ^ (T - t₀) ≤ 2 := by
    have heq : ∑ t₀ ∈ Finset.Icc 1 T, ((1 : ℝ) / 8) ^ (T - t₀) =
        ∑ k ∈ Finset.range T, ((1 : ℝ) / 8) ^ k := by
      refine Finset.sum_bij (fun t₀ _ => T - t₀) ?_ ?_ ?_ ?_
      · intro t₀ ht₀
        have := Finset.mem_Icc.mp ht₀
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        refine ⟨T - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [heq]
    exact geom_sum_one_eighth_le T
  calc
    (S.card : ℝ)
      ≤ ∑ t₀ ∈ Finset.Icc 1 T,
          ∑ J₀ ∈ (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset,
            (θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T *
              (1 / (8 * (T : ℝ))) ^ J₀.card * ((1 : ℝ) / 8) ^ (T - t₀)) :=
        le_trans hS_part (Finset.sum_le_sum fun t₀ ht₀ => Finset.sum_le_sum fun J₀ hJ₀ =>
          hfiber_bound t₀ ht₀ J₀ hJ₀)
    _ = (θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T) *
          ∑ t₀ ∈ Finset.Icc 1 T, (((1 : ℝ) / 8) ^ (T - t₀) *
            ∑ J₀ ∈ (Finset.univ.filter fun t : Fin T => (t : ℕ) < t₀).powerset,
              (1 / (8 * (T : ℝ))) ^ J₀.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₀ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J₀ _ => by ring
    _ ≤ (θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T) *
          ∑ t₀ ∈ Finset.Icc 1 T, (((1 : ℝ) / 8) ^ (T - t₀) * 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t₀ ht₀ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hsum_J t₀ ht₀) (by positivity)
    _ = (θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T) *
          (2 * ∑ t₀ ∈ Finset.Icc 1 T, ((1 : ℝ) / 8) ^ (T - t₀)) := by
        rw [← Finset.sum_mul, mul_comm _ 2]
    _ ≤ (θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T) * (2 * 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_t0 (by norm_num)) (by positivity)
    _ = 4 * θ ^ Nat.choose T 2 * (H.card : ℝ) ^ T := by ring

end HyperplaneUpper

end CliqueCounting

section MainDisproof

lemma hyperplane_card {n : ℕ} (α : Fin n → ZMod 2) (hα : α ≠ 0) :
    ((Finset.univ.filter fun v : Fin n → ZMod 2 => dotLin n α v = 0).card : ℝ) =
      (2 : ℝ) ^ (n - 1) := by
  have hker : ((Finset.univ.filter fun v : Fin n → ZMod 2 => dotLin n α v = 0).card) =
      Fintype.card (LinearMap.ker (dotLin n α)) := by
    rw [Fintype.card_subtype]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (LinearMap.mem_ker (f := dotLin n α)).symm
  rw [hker]
  have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (dotLin n α))
  rw [ZMod.card] at hcard
  have hsurj : LinearMap.range (dotLin n α) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := Function.ne_iff.mp hα
    have hi1 : α i = 1 := by
      generalize hval : α i = a
      fin_cases a
      · exact absurd hval hi
      · rfl
    refine ⟨y • Pi.single i (1 : ZMod 2), ?_⟩
    simp only [dotLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    have hsum : ∑ x : Fin n, α x * (y * if x = i then (1 : ZMod 2) else 0) =
        α i * (y * if i = i then (1 : ZMod 2) else 0) :=
      Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)
    rw [hsum, if_pos rfl, hi1, one_mul, mul_one]
  have hrk := LinearMap.finrank_range_add_finrank_ker (dotLin n α)
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self (ZMod 2)] at hrk
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker (dotLin n α)) = n - 1 := by omega
  rw [hdim] at hcard
  exact_mod_cast hcard

lemma basis_of_not_in_any_hyperplane {n T : ℕ} (f : Fin T → (Fin n → ZMod 2))
    (hspan_not_hyper : ∀ α : Fin n → ZMod 2, α ≠ 0 → ∃ i : Fin T, dotLin n α (f i) ≠ 0) :
    ∃ b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2),
      ∀ k : Fin n, b k ∈ Set.range f := by
  set W0 := Submodule.span (ZMod 2) (Set.range f)
  have hW0_top : W0 = ⊤ := by
    by_contra hne
    have : Nontrivial ((Fin n → ZMod 2) ⧸ W0) := Submodule.Quotient.nontrivial_iff.mpr hne
    have hq_pos : 0 < Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ W0) := Module.finrank_pos
    let qb := Module.Basis.ofVectorSpace (ZMod 2) ((Fin n → ZMod 2) ⧸ W0)
    have hne_empty : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod 2) ((Fin n → ZMod 2) ⧸ W0)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ W0) = 0 := by
        rw [Module.finrank_eq_card_basis qb]
        simp
      omega
    obtain ⟨idx⟩ := hne_empty
    let ψ : ((Fin n → ZMod 2) ⧸ W0) →ₗ[ZMod 2] ZMod 2 := qb.coord idx
    let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp W0.mkQ
    obtain ⟨α, hα_eq⟩ := linearMap_eq_dotLin φ
    have hα_ne : α ≠ 0 := by
      intro h0
      have hφ0 : φ = 0 := by rw [← hα_eq, h0, map_zero]
      have hψ0 : ψ (qb idx) = 0 := by
        obtain ⟨v, hv⟩ := Submodule.mkQ_surjective W0 (qb idx)
        have := LinearMap.congr_fun hφ0 v
        simpa [φ, hv] using this
      have hψ1 : ψ (qb idx) = 1 := by simp [ψ]
      rw [hψ1] at hψ0
      norm_num at hψ0
    obtain ⟨i, hi⟩ := hspan_not_hyper α hα_ne
    have hfi : f i ∈ W0 := Submodule.subset_span ⟨i, rfl⟩
    have h0 : dotLin n α (f i) = 0 := by
      rw [hα_eq]
      simp [φ, (Submodule.Quotient.mk_eq_zero W0).mpr hfi]
    exact hi h0
  obtain ⟨S, hSsub, hSspan, hSli⟩ := exists_linearIndependent (ZMod 2) (Set.range f)
  let bS := Module.Basis.span hSli
  have hS_top : Submodule.span (ZMod 2) (Set.range (Subtype.val : S → Fin n → ZMod 2)) = ⊤ := by
    simpa [Subtype.range_coe, W0, hW0_top] using hSspan
  let eTop : ↥(Submodule.span (ZMod 2) (Set.range (Subtype.val : S → Fin n → ZMod 2))) ≃ₗ[ZMod 2]
      (Fin n → ZMod 2) :=
    (LinearEquiv.ofEq _ _ hS_top).trans Submodule.topEquiv
  let bV : Module.Basis S (ZMod 2) (Fin n → ZMod 2) := bS.map eTop
  have hSfin : Finite S := Subtype.finite
  have hcard : Fintype.card S = n := by
    have := Module.finrank_eq_card_basis bV
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let eqv : S ≃ Fin n := Fintype.equivFinOfCardEq hcard
  refine ⟨bV.reindex eqv, ?_⟩
  intro k
  have hmem : bV (eqv.symm k) = (eqv.symm k).1 := by
    simp [bV, bS, eTop]
  simpa [Module.Basis.reindex_apply, hmem] using hSsub (eqv.symm k).2

lemma exp_ge_sq_div_four {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 4 ≤ Real.exp y := by
  have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : (y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (Real.exp (y / 2)) ^ 2 = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

lemma exp_ge_cube_div_twentyseven {y : ℝ} (hy : 0 ≤ y) : y ^ 3 / 27 ≤ Real.exp y := by
  have h1 : y / 3 ≤ Real.exp (y / 3) := by linarith [Real.add_one_le_exp (y / 3)]
  have h2 : (y / 3) ^ 3 ≤ (Real.exp (y / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (Real.exp (y / 3)) ^ 3 = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

lemma inv_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith
  exact le_trans h1 (by linarith [Real.add_one_le_exp (2 * x)])

lemma bernoulli_one_sub (ε : ℝ) (hε : ε ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * ε ≤ (1 - ε) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h0 : 0 ≤ 1 - ε := by linarith
    have hmul : (1 - (k : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ k * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih h0
    have hε2 : 0 ≤ (k : ℝ) * ε ^ 2 := by positivity
    nlinarith

lemma asymp_poly_bound {n L C : ℝ} (hL1 : 1 ≤ L) (hC : 0 < C)
    (hlog2 : 0 < Real.log 2)
    (hn_cube : (Real.log 2 * L) ^ 3 / 27 ≤ n)
    (hL_bound : 12000 * C * (Real.log 2 + 1) ≤ L * Real.log 2 ^ 4) :
    (24 + 7 * L) * Real.log 2 + 1 + 2 * Real.log 2 ≤ n * Real.log 2 / (12 * C * L) := by
  have hLHS : (24 + 7 * L) * Real.log 2 + 1 + 2 * Real.log 2 ≤ 34 * L * (Real.log 2 + 1) := by
    nlinarith
  have hRHS : (Real.log 2 ^ 4 * L ^ 2) / (324 * C) ≤ n * Real.log 2 / (12 * C * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hn_cube (show 0 ≤ Real.log 2 * (324 * C) by positivity)
    have heq : (Real.log 2 * L) ^ 3 / 27 * (Real.log 2 * (324 * C)) =
        Real.log 2 ^ 4 * L ^ 2 * (12 * C * L) := by ring
    linarith
  have hmid : 34 * L * (Real.log 2 + 1) ≤ (Real.log 2 ^ 4 * L ^ 2) / (324 * C) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : 12000 * C * (Real.log 2 + 1) * L ≤ L * Real.log 2 ^ 4 * L :=
      mul_le_mul_of_nonneg_right hL_bound (by positivity)
    have hpos_CL : 0 ≤ C * (Real.log 2 + 1) * L := by positivity
    have hmul' : 34 * L * (Real.log 2 + 1) * (324 * C) ≤ 12000 * C * (Real.log 2 + 1) * L := by
      linarith
    have heq : L * Real.log 2 ^ 4 * L = Real.log 2 ^ 4 * L ^ 2 := by ring
    linarith
  exact le_trans hLHS (le_trans hmid hRHS)

lemma asymp_delta_bound {n T L C α δ : ℝ} (hL1 : 1 ≤ L) (hC : 0 < C)
    (hα : 0 < α) (_hlog2 : 0 < Real.log 2) (hn_pos : 0 < n) (hδ_nonneg : 0 ≤ δ)
    (hT_le : T ≤ 2 * n)
    (hδ_exp : δ ≤ Real.exp (- (α * L)))
    (hL_bound : 4000 * C ≤ L * (α ^ 2 * Real.log 2)) :
    4 * T * δ ≤ n * Real.log 2 / (12 * C * L) := by
  have hα_sq : (α * L) ^ 2 / 4 ≤ Real.exp (α * L) := exp_ge_sq_div_four (by positivity)
  have hδ_sq : δ ≤ 4 / (α ^ 2 * L ^ 2) := by
    have hexp_inv : (Real.exp (α * L))⁻¹ ≤ 4 / (α ^ 2 * L ^ 2) := by
      rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have hmul : (α * L) ^ 2 / 4 * (4 / (α ^ 2 * L ^ 2)) = 1 := by
        field_simp
      have hpos_div : (0 : ℝ) ≤ 4 / (α ^ 2 * L ^ 2) := by positivity
      calc
        (1 : ℝ) = (α * L) ^ 2 / 4 * (4 / (α ^ 2 * L ^ 2)) := hmul.symm
        _ ≤ Real.exp (α * L) * (4 / (α ^ 2 * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hα_sq hpos_div
        _ = (4 / (α ^ 2 * L ^ 2)) * Real.exp (α * L) := mul_comm _ _
    rw [Real.exp_neg] at hδ_exp
    exact le_trans hδ_exp hexp_inv
  have h4T : 4 * T * δ ≤ 32 * n / (α ^ 2 * L ^ 2) := by
    calc
      4 * T * δ ≤ 4 * (2 * n) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_le (by norm_num)) hδ_nonneg
      _ = 8 * n * δ := by ring
      _ ≤ 8 * n * (4 / (α ^ 2 * L ^ 2)) := mul_le_mul_of_nonneg_left hδ_sq (by positivity)
      _ = 32 * n / (α ^ 2 * L ^ 2) := by ring
  have hcmp : 32 * n / (α ^ 2 * L ^ 2) ≤ n * Real.log 2 / (12 * C * L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 4000 * C * (n * L) ≤ L * (α ^ 2 * Real.log 2) * (n * L) :=
      mul_le_mul_of_nonneg_right hL_bound (by positivity)
    have hpos_CnL : 0 ≤ C * (n * L) := by positivity
    have heq1 : 32 * n * (12 * C * L) = 384 * (C * (n * L)) := by ring
    have heq2 : n * Real.log 2 * (α ^ 2 * L ^ 2) = L * (α ^ 2 * Real.log 2) * (n * L) := by ring
    linarith
  exact le_trans h4T hcmp

lemma disproof_contra {n m R T : ℕ} (hn16 : 16 ≤ n) (hT_def : T = n + 5) (hRn : R ≤ n)
    (hR3_ge4 : 4 ≤ R / 3)
    (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
    (hB : ∀ v w, B v w = q (v + w) + q v + q w)
    (M : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hM_rank : ∀ ℓ ∈ M, ℓ ≠ 0 → R ≤ Module.finrank (ZMod 2) (LinearMap.range (phiLin B ℓ)))
    (h2 : ∀ b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2),
      ∃ i j : Fin n, i ≠ j ∧ q (b i + b j) = 0)
    {δ p ε θ : ℝ}
    (hp_def : p = 1 - δ) (hδ_def : δ = (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M)
    (hε_def : ε = 1 / (16 * (T : ℝ) ^ 2)) (hθ_def : θ = min 1 (p + ε))
    (hT_pos : (0 : ℝ) < T) (hε_pos : 0 < ε) (hδ_le : δ ≤ 1 / 4) (hε_le : ε ≤ 1 / 16)
    (hpε_pos : 0 < p - ε) (hpε_le_one : p - ε ≤ 1) (hθ_pos : 0 < θ)
    (hmaster_exp :
      32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) ≤ (2 : ℝ) ^ (R / 3))
    (hpε_inv_2T : (p - ε)⁻¹ ^ (2 * T) ≤ Real.exp (4 * (T : ℝ) * δ + 1))
    (hθ_inv_2T : θ⁻¹ ^ (2 * T) ≤ (p - ε)⁻¹ ^ (2 * T))
    (hθ_inv_T : θ⁻¹ ^ T ≤ θ⁻¹ ^ (2 * T))
    (hmaster_lb : 1 ≤ ε ^ 3 * (p - ε) ^ (2 * T) * (2 : ℝ) ^ R) : False := by
  have hp_orig : p - ε = (1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) - ε := by
    rw [hp_def, hδ_def]
  have hθ_orig : θ = min (1 : ℝ) ((1 - (2 : ℝ)⁻¹ ^ Module.finrank (ZMod 2) M) + ε) := by
    rw [hθ_def, hp_def, hδ_def]
  have hcliques_V :
      (1 - ε) ^ T * (p - ε) ^ Nat.choose T 2 * ((2 : ℝ) ^ n) ^ T ≤
        (cliques q M Finset.univ T : ℝ) := by
    have hV_card : ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) = (2 : ℝ) ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_cast
    have hV_cond : (p - ε) ^ (T - T) * (2 : ℝ) ^ n ≤
        ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) := by
      rw [Nat.sub_self, pow_zero, one_mul, hV_card]
    have hcl := cliques_lower_bound hRn q B hB M hM_rank hε_pos (by linarith only [hε_le])
      (hp_orig ▸ hpε_pos) (hp_orig ▸ hpε_le_one) (hp_orig ▸ hmaster_lb) T le_rfl
      Finset.univ (hp_orig ▸ hV_cond)
    rw [← hp_orig, hV_card] at hcl
    exact hcl
  have h1_sub_ε_T : (1 / 2 : ℝ) ≤ (1 - ε) ^ T := by
    have hTε : (T : ℝ) * ε ≤ 1 / 2 := by
      have hden_pos : 0 < 16 * (T : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hT_pos)
      rw [hε_def, mul_one_div, div_le_div_iff₀ hden_pos (by norm_num)]
      have hT1 : (1 : ℝ) ≤ T := by
        have : 1 ≤ T := by omega
        exact_mod_cast this
      have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT1]
      nlinarith only [hT1, hT2]
    linarith only [hTε, bernoulli_one_sub ε (by linarith only [hε_le]) T]
  have hθ_cmp : θ ^ Nat.choose T 2 ≤ 2 * (p - ε) ^ Nat.choose T 2 := by
    have hratio : θ / (p - ε) ≤ 1 + 8 * ε := by
      have hθ_le_pε : θ ≤ p + ε := by rw [hθ_def]; exact min_le_right _ _
      have h1_div : θ / (p - ε) ≤ (p + ε) / (p - ε) :=
        div_le_div_of_nonneg_right hθ_le_pε (le_of_lt hpε_pos)
      have h2_div : (p + ε) / (p - ε) ≤ 1 + 8 * ε := by
        rw [div_le_iff₀ hpε_pos]
        have hp_ge : 3 / 4 ≤ p := by rw [hp_def]; linarith only [hδ_le]
        nlinarith only [hp_ge, hε_pos, hε_le]
      exact le_trans h1_div h2_div
    have hexp_ratio : (θ / (p - ε)) ^ Nat.choose T 2 ≤ 2 := by
      have hpow := pow_le_pow_left₀ (div_nonneg hθ_pos.le hpε_pos.le) hratio (Nat.choose T 2)
      have h1_exp := prod_one_add_le_exp (8 * ε) (mul_nonneg (by norm_num) hε_pos.le) (Nat.choose T 2)
      have hcho_le : (Nat.choose T 2 : ℝ) * (8 * ε) ≤ 1 / 4 := by
        have h2cho : 2 * Nat.choose T 2 ≤ T ^ 2 := by
          have hsub : T * (T - 1) ≤ T * T := Nat.mul_le_mul_left T (Nat.sub_le T 1)
          have hdiv := Nat.div_mul_le_self (T * (T - 1)) 2
          rw [Nat.choose_two_right]
          nlinarith only [hsub, hdiv, show T * T = T ^ 2 by ring]
        have h2choR : (2 : ℝ) * (Nat.choose T 2 : ℝ) ≤ (T : ℝ) ^ 2 := by exact_mod_cast h2cho
        rw [hε_def, show (Nat.choose T 2 : ℝ) * (8 * (1 / (16 * (T : ℝ) ^ 2))) =
          (2 * (Nat.choose T 2 : ℝ)) / (4 * (T : ℝ) ^ 2) by ring]
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hT_pos)) (by norm_num)]
        linarith only [h2choR]
      have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlt : Real.exp (1 / 4 : ℝ) ^ 4 < 2 ^ 4 := by
          rw [h4]; linarith only [Real.exp_one_lt_d9]
        exact le_of_lt (lt_of_pow_lt_pow_left₀ 4 (by norm_num) hlt)
      exact le_trans hpow (le_trans h1_exp (le_trans (Real.exp_le_exp.mpr hcho_le) hexp4))
    have hdiv : θ ^ Nat.choose T 2 / (p - ε) ^ Nat.choose T 2 ≤ 2 := by
      rwa [← div_pow]
    rwa [div_le_iff₀ (pow_pos hpε_pos _)] at hdiv
  let tuplesOf (Z : Finset (Fin n → ZMod 2)) : Finset (Fin T → (Fin n → ZMod 2)) :=
    Finset.univ.filter fun f => (∀ i, f i ∈ Z) ∧ ∀ i j : Fin T, i < j → qbar q M (f i + f j) ≠ 0
  have hV_lb : (1 / 4 : ℝ) * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * n) ≤ (tuplesOf Finset.univ).card := by
    have h1_lb : (1 / 4 : ℝ) * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * n) ≤
        (1 - ε) ^ T * (p - ε) ^ Nat.choose T 2 * ((2 : ℝ) ^ n) ^ T := by
      have hpow_Tn : ((2 : ℝ) ^ n) ^ T = (2 : ℝ) ^ (T * n) := by rw [← pow_mul, mul_comm]
      rw [hpow_Tn]
      have h12 : (1 / 4 : ℝ) * θ ^ Nat.choose T 2 ≤ (1 - ε) ^ T * (p - ε) ^ Nat.choose T 2 := by
        have hθ_half : (1 / 2 : ℝ) * θ ^ Nat.choose T 2 ≤ (p - ε) ^ Nat.choose T 2 := by
          linarith only [hθ_cmp]
        have h1me_nn : 0 ≤ (1 - ε) ^ T := pow_nonneg (by linarith only [hε_le]) _
        have hθh_nn : 0 ≤ (1 / 2 : ℝ) * θ ^ Nat.choose T 2 :=
          mul_nonneg (by norm_num) (pow_nonneg hθ_pos.le _)
        calc
          (1 / 4 : ℝ) * θ ^ Nat.choose T 2
            = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * θ ^ Nat.choose T 2) := by ring
          _ ≤ (1 - ε) ^ T * (p - ε) ^ Nat.choose T 2 :=
            mul_le_mul h1_sub_ε_T hθ_half hθh_nn h1me_nn
      exact mul_le_mul_of_nonneg_right h12 (pow_nonneg zero_lt_two.le _)
    have h2_lb : (cliques q M Finset.univ T : ℝ) ≤ (tuplesOf Finset.univ).card := by
      exact_mod_cast cliques_le_tuples q M Finset.univ T
    exact le_trans h1_lb (le_trans hcliques_V h2_lb)
  have hhyper_sum :
      (∑ α ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0,
        ((tuplesOf (Finset.univ.filter fun v => dotLin n α v = 0)).card : ℝ)) <
      (tuplesOf Finset.univ).card := by
    have heach : ∀ α ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0,
        ((tuplesOf (Finset.univ.filter fun v => dotLin n α v = 0)).card : ℝ) ≤
          4 * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * (n - 1)) := by
      intro α hα
      have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
      set H := Finset.univ.filter fun v : Fin n → ZMod 2 => dotLin n α v = 0
      have hH_card : (H.card : ℝ) = (2 : ℝ) ^ (n - 1) := hyperplane_card α hα_ne
      have hH_pos : 1 ≤ H.card := by
        have : (1 : ℝ) ≤ (H.card : ℝ) := by rw [hH_card]; exact one_le_pow₀ (by norm_num)
        exact_mod_cast this
      obtain ⟨L₀, hL₀_def⟩ : ∃ L₀ : ℝ, L₀ = (2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3) := ⟨_, rfl⟩
      have h2R3_pos : (0 : ℝ) < (2 : ℝ) ^ (R / 3) := pow_pos zero_lt_two _
      have hL₀_pos : 0 < L₀ := by rw [hL₀_def]; exact div_pos (pow_pos zero_lt_two _) h2R3_pos
      have hL₀_le : L₀ ≤ H.card := by
        rw [hH_card, hL₀_def, div_le_iff₀ h2R3_pos, ← pow_add]
        refine pow_le_pow_right₀ (by norm_num) (by omega)
      have h2R_R3 : (2 : ℝ) ^ (2 * n - R) / ((2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3) * (2 : ℝ) ^ (n - 1)) ≤
          2 / (2 : ℝ) ^ (R / 3) := by
        have hR3_2 : 3 * (R / 3) ≤ R := Nat.mul_div_le R 3
        have hpow_le : (2 : ℝ) ^ (2 * n - R) * (2 : ℝ) ^ (R / 3) * (2 : ℝ) ^ (R / 3) ≤
            2 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) := by
          have h2rhs : (2 : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (1 + n + (n - 1)) := by
            rw [pow_add, pow_add, pow_one]
          rw [← pow_add, ← pow_add, h2rhs]
          refine pow_le_pow_right₀ (by norm_num) (by omega)
        have hden_pos : 0 < (2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3) * (2 : ℝ) ^ (n - 1) :=
          mul_pos (div_pos (pow_pos zero_lt_two _) h2R3_pos) (pow_pos zero_lt_two _)
        rw [div_le_div_iff₀ hden_pos h2R3_pos]
        calc
          (2 : ℝ) ^ (2 * n - R) * (2 : ℝ) ^ (R / 3) ≤
              ((2 : ℝ) ^ (2 * n - R) * (2 : ℝ) ^ (R / 3) * (2 : ℝ) ^ (R / 3)) / (2 : ℝ) ^ (R / 3) := by
            rw [mul_div_cancel_right₀ _ h2R3_pos.ne']
          _ ≤ (2 * (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1)) / (2 : ℝ) ^ (R / 3) :=
            div_le_div_of_nonneg_right hpow_le h2R3_pos.le
          _ = 2 * ((2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3) * (2 : ℝ) ^ (n - 1)) := by ring
      have hη₁ : (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * L₀ * H.card) * θ⁻¹ ^ (2 * T) ≤
          1 / (8 * (T : ℝ)) := by
        rw [hH_card, hL₀_def]
        have hstep1 :
            (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * ((2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3)) * (2 : ℝ) ^ (n - 1)) * θ⁻¹ ^ (2 * T) ≤
              (2 / (2 : ℝ) ^ (R / 3)) * (1 / ε ^ 2) * Real.exp (4 * (T : ℝ) * δ + 1) := by
          have ha : (2 : ℝ) ^ (2 * n - R) / (ε ^ 2 * ((2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3)) * (2 : ℝ) ^ (n - 1)) =
              ((2 : ℝ) ^ (2 * n - R) / ((2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3) * (2 : ℝ) ^ (n - 1))) * (1 / ε ^ 2) := by ring
          rw [ha]
          have h1ε_nn : 0 ≤ (1 : ℝ) / ε ^ 2 := div_nonneg zero_le_one (sq_nonneg _)
          have hb : (2 : ℝ) ^ (2 * n - R) / ((2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3) * (2 : ℝ) ^ (n - 1)) * (1 / ε ^ 2) ≤
              (2 / (2 : ℝ) ^ (R / 3)) * (1 / ε ^ 2) :=
            mul_le_mul_of_nonneg_right h2R_R3 h1ε_nn
          have hc : θ⁻¹ ^ (2 * T) ≤ Real.exp (4 * (T : ℝ) * δ + 1) :=
            le_trans hθ_inv_2T hpε_inv_2T
          exact mul_le_mul hb hc (pow_nonneg (inv_nonneg.mpr hθ_pos.le) _)
            (mul_nonneg (div_nonneg (by norm_num) h2R3_pos.le) h1ε_nn)
        have hstep2 :
            (2 / (2 : ℝ) ^ (R / 3)) * (1 / ε ^ 2) * Real.exp (4 * (T : ℝ) * δ + 1) ≤
              1 / (8 * (T : ℝ)) := by
          have hε2 : (1 / ε) ^ 2 ≤ (16 * (T : ℝ) ^ 2) ^ 3 := by
            have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
            have hT2 : (1 : ℝ) ≤ 16 * (T : ℝ) ^ 2 := by nlinarith only [hT1]
            rw [hε_def, one_div_one_div]
            exact pow_le_pow_right₀ hT2 (by norm_num)
          rw [show (1 / ε ^ 2 : ℝ) = (1 / ε) ^ 2 by ring]
          rw [show (2 / (2 : ℝ) ^ (R / 3)) * (1 / ε) ^ 2 * Real.exp (4 * (T : ℝ) * δ + 1) =
            (2 * (1 / ε) ^ 2 * Real.exp (4 * (T : ℝ) * δ + 1)) / (2 : ℝ) ^ (R / 3) by ring]
          rw [div_le_div_iff₀ h2R3_pos (mul_pos (by norm_num) hT_pos)]
          have hexp_nn : 0 ≤ (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) :=
            mul_nonneg hT_pos.le (Real.exp_pos _).le
          have hstep2a : 16 * (1 / ε) ^ 2 * ((T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1)) ≤
              16 * (16 * (T : ℝ) ^ 2) ^ 3 * ((T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε2 (by norm_num : (0 : ℝ) ≤ 16)) hexp_nn
          have hstep2b : 0 ≤ (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) :=
            mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) _) hT_pos.le)
              (Real.exp_pos _).le
          calc
            2 * (1 / ε) ^ 2 * Real.exp (4 * (T : ℝ) * δ + 1) * (8 * (T : ℝ))
              = 16 * (1 / ε) ^ 2 * ((T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1)) := by ring
            _ ≤ 16 * (16 * (T : ℝ) ^ 2) ^ 3 * ((T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1)) := hstep2a
            _ ≤ 32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) := by
              linarith only [hstep2b]
            _ ≤ 1 * (2 : ℝ) ^ (R / 3) := by linarith only [hmaster_exp]
        exact le_trans hstep1 hstep2
      have hη₂ : (L₀ / H.card) * θ⁻¹ ^ T ≤ 1 / 8 := by
        rw [hH_card, hL₀_def]
        have hL_div : ((2 : ℝ) ^ n / (2 : ℝ) ^ (R / 3)) / (2 : ℝ) ^ (n - 1) = 2 / (2 : ℝ) ^ (R / 3) := by
          have hn1 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          rw [hn1, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
        rw [hL_div]
        have hstep1 : (2 / (2 : ℝ) ^ (R / 3)) * θ⁻¹ ^ T ≤
            (2 / (2 : ℝ) ^ (R / 3)) * Real.exp (4 * (T : ℝ) * δ + 1) :=
          mul_le_mul_of_nonneg_left (le_trans hθ_inv_T (le_trans hθ_inv_2T hpε_inv_2T))
            (div_nonneg (by norm_num) h2R3_pos.le)
        have hstep2 : (2 / (2 : ℝ) ^ (R / 3)) * Real.exp (4 * (T : ℝ) * δ + 1) ≤ 1 / 8 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ h2R3_pos (by norm_num)]
          have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
          have h1_lb : (1 : ℝ) ≤ (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) := by
            have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith only [hT1]
            have h16 : (1 : ℝ) ≤ 16 * (T : ℝ) ^ 2 := by linarith only [hT2]
            exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h16) hT1
          have h2_lb := mul_le_mul_of_nonneg_right h1_lb (Real.exp_pos (4 * (T : ℝ) * δ + 1)).le
          have hexp_pos' : 0 ≤ Real.exp (4 * (T : ℝ) * δ + 1) := (Real.exp_pos _).le
          linarith only [h2_lb, hexp_pos', hmaster_exp]
        exact le_trans hstep1 hstep2
      have hub := tuples_hyperplane_upper_bound (by omega : 1 ≤ T) q B hB M hM_rank
        H hH_pos hε_pos hL₀_pos hL₀_le (hθ_orig ▸ hη₁) (hθ_orig ▸ hη₂)
      rw [← hθ_orig] at hub
      have hpow_eq : (H.card : ℝ) ^ T = (2 : ℝ) ^ (T * (n - 1)) := by
        rw [hH_card, ← pow_mul, mul_comm]
      simpa [tuplesOf, H, hpow_eq] using hub
    have hcard_eras : (((Finset.univ : Finset (Fin n → ZMod 2)).erase 0).card : ℝ) ≤ (2 : ℝ) ^ n := by
      have hle : ((Finset.univ : Finset (Fin n → ZMod 2)).erase 0).card ≤
          Fintype.card (Fin n → ZMod 2) :=
        Finset.card_le_univ _
      have hc : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
      exact_mod_cast (hle.trans_eq hc)
    have hsum_le :
        (∑ α ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0,
          ((tuplesOf (Finset.univ.filter fun v => dotLin n α v = 0)).card : ℝ)) ≤
        (1 / 8 : ℝ) * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * n) := by
      have hnn_term : 0 ≤ 4 * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * (n - 1)) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hθ_pos.le _)) (pow_nonneg zero_lt_two.le _)
      calc
        _ ≤ ∑ _α ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0,
              (4 * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * (n - 1))) :=
            Finset.sum_le_sum heach
        _ = (((Finset.univ : Finset (Fin n → ZMod 2)).erase 0).card : ℝ) *
              (4 * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * (n - 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ n * (4 * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * (n - 1))) :=
            mul_le_mul_of_nonneg_right hcard_eras hnn_term
        _ = (4 / 32 : ℝ) * θ ^ Nat.choose T 2 * ((2 : ℝ) ^ (n + 5) * (2 : ℝ) ^ (T * (n - 1))) := by
            have : (2 : ℝ) ^ (n + 5) = 32 * (2 : ℝ) ^ n := by rw [pow_add]; norm_num; ring
            rw [this]; ring
        _ = (1 / 8 : ℝ) * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * n) := by
            have hexp : n + 5 + T * (n - 1) = T * n := by
              have hT_eq : T = n + 5 := hT_def
              rw [hT_eq]
              have : (n + 5) * n = (n + 5) + (n + 5) * (n - 1) := by
                cases n with
                | zero => omega
                | succ k => simp; ring
              linarith only [this]
            rw [← pow_add, hexp]
            norm_num
    have hlt : (1 / 8 : ℝ) * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * n) <
        (1 / 4 : ℝ) * θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * n) := by
      have hp : 0 < θ ^ Nat.choose T 2 * (2 : ℝ) ^ (T * n) :=
        mul_pos (pow_pos hθ_pos _) (pow_pos zero_lt_two _)
      linarith only [hp]
    exact lt_of_le_of_lt hsum_le (lt_of_lt_of_le hlt hV_lb)
  have hex_good : ∃ f ∈ tuplesOf Finset.univ,
      ∀ α ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0,
        f ∉ tuplesOf (Finset.univ.filter fun v => dotLin n α v = 0) := by
    by_contra hnone
    push Not at hnone
    have hcov : tuplesOf Finset.univ ⊆
        ((Finset.univ : Finset (Fin n → ZMod 2)).erase 0).biUnion fun α =>
          tuplesOf (Finset.univ.filter fun v => dotLin n α v = 0) := by
      intro f hf
      obtain ⟨α, hα, hfα⟩ := hnone f hf
      exact Finset.mem_biUnion.mpr ⟨α, hα, hfα⟩
    have hcard_le :
        ((tuplesOf Finset.univ).card : ℝ) ≤
          ∑ α ∈ (Finset.univ : Finset (Fin n → ZMod 2)).erase 0,
            ((tuplesOf (Finset.univ.filter fun v => dotLin n α v = 0)).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    linarith only [hcard_le, hhyper_sum]
  obtain ⟨f, hf_mem, hf_not⟩ := hex_good
  have hf_clique : ∀ i j : Fin T, i < j → qbar q M (f i + f j) ≠ 0 :=
    (Finset.mem_filter.mp hf_mem).2.2
  have hf_not_hyper : ∀ α : Fin n → ZMod 2, α ≠ 0 → ∃ i : Fin T, dotLin n α (f i) ≠ 0 := by
    intro α hα
    by_contra hzero
    push Not at hzero
    have hf_in : f ∈ tuplesOf (Finset.univ.filter fun v => dotLin n α v = 0) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hf_clique⟩
      intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero i⟩
    exact hf_not α (Finset.mem_erase.mpr ⟨hα, Finset.mem_univ _⟩) hf_in
  obtain ⟨b, hb_range⟩ := basis_of_not_in_any_hyperplane f hf_not_hyper
  obtain ⟨i, j, hij, hq0⟩ := h2 b
  have hbi_ne_bj : b i ≠ b j := b.injective.ne hij
  obtain ⟨ti, hti⟩ := hb_range i
  obtain ⟨tj, htj⟩ := hb_range j
  have hti_ne : ti ≠ tj := by
    rintro rfl
    exact hbi_ne_bj (hti.symm.trans htj)
  have hqbar0 : qbar q M (f ti + f tj) = 0 := by
    rw [hti, htj]
    exact qbar_zero_of_q_zero q M hq0
  rcases lt_or_gt_of_ne hti_ne with hlt | hgt
  · exact hf_clique ti tj hlt hqbar0
  · rw [add_comm] at hqbar0
    exact hf_clique tj ti hgt hqbar0

theorem disproof : ¬ (∀ k : ℕ, 1 ≤ k →
      ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
        ∀ N : ℕ, ∃ (n m : ℕ), N ≤ n ∧ 1 ≤ m ∧
          c * Real.logb 2 n ≤ m ∧ (m : ℝ) ≤ C * Real.logb 2 n ∧
          ∃ (q : (Fin n → ZMod 2) → (Fin m → ZMod 2))
            (B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)),
            (∀ v w, B v w = q (v + w) + q v + q w) ∧
            (∀ U : Submodule (ZMod 2) (Fin n → ZMod 2),
              (n : ℝ) / k ≤ Module.finrank (ZMod 2) U →
              (m : ℝ) * (1 - 1 / (k : ℝ)) ≤
                Module.finrank (ZMod 2)
                  (Submodule.span (ZMod 2) {z | ∃ u ∈ U, ∃ w ∈ U, B u w = z})) ∧
            (∀ b : Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2),
              ∃ i j : Fin n, i ≠ j ∧ q (b i + b j) = 0)) := by
  intro hmain
  obtain ⟨c, C, hc_pos, hcC, hN_all⟩ := hmain 2 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = c / 2 * Real.log 2 := ⟨_, rfl⟩
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  obtain ⟨Lmin, hLmin_def⟩ : ∃ Lmin : ℝ,
      Lmin = max 10 (max (4 / c) (max (12000 * C * (Real.log 2 + 1) / (Real.log 2 ^ 4))
        (4000 * C / (α ^ 2 * Real.log 2)))) := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = Nat.ceil ((2 : ℝ) ^ Lmin) + 16 := ⟨_, rfl⟩
  obtain ⟨n, m, hnN, hm1, hm_lb, hm_ub, q, B, hB, h1, h2⟩ := hN_all N
  rw [hN_def] at hnN
  have hn16 : 16 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.logb 2 n := ⟨_, rfl⟩
  have h2_L : (2 : ℝ) ^ L = (n : ℝ) := by
    rw [hL_def]
    exact Real.rpow_logb (by norm_num) (by norm_num) hn_pos
  have hL_ge : Lmin ≤ L := by
    have hpow : (2 : ℝ) ^ Lmin ≤ (n : ℝ) := by
      have hceil : (2 : ℝ) ^ Lmin ≤ (Nat.ceil ((2 : ℝ) ^ Lmin) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil ((2 : ℝ) ^ Lmin) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil ((2 : ℝ) ^ Lmin) ≤ n)
      exact le_trans hceil hcast
    rw [hL_def, ← Real.logb_rpow (b := 2) (x := Lmin) (by norm_num) (by norm_num)]
    exact (Real.logb_le_logb (by norm_num) (by positivity) hn_pos).mpr hpow
  have hL10 : 10 ≤ L := by
    have h1 : 10 ≤ Lmin := by rw [hLmin_def]; exact le_max_left _ _
    exact le_trans h1 hL_ge
  have hcL4 : 4 ≤ c * L := by
    have h4c : 4 / c ≤ L := by
      have h1 : 4 / c ≤ Lmin := by rw [hLmin_def]; exact le_max_of_le_right (le_max_left _ _)
      exact le_trans h1 hL_ge
    rwa [div_le_iff₀ hc_pos, mul_comm] at h4c
  have hm_lb' : c * L ≤ (m : ℝ) := by rw [hL_def]; exact hm_lb
  have hm_ub' : (m : ℝ) ≤ C * L := by rw [hL_def]; exact hm_ub
  have hm4 : 4 ≤ m := by
    have : (4 : ℝ) ≤ (m : ℝ) := le_trans hcL4 hm_lb'
    exact_mod_cast this
  have h1' : ∀ U : Submodule (ZMod 2) (Fin n → ZMod 2),
      (n : ℝ) / 2 ≤ Module.finrank (ZMod 2) U →
      (m : ℝ) * (1 - 1 / (2 : ℝ)) ≤
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) {z | ∃ u ∈ U, ∃ w ∈ U, B u w = z}) := by
    intro U hU
    simpa using h1 U (by simpa using hU)
  obtain ⟨M, hd_lb, hM_rank⟩ := exists_good_dual_subspace hm1 B h1'
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = Module.finrank (ZMod 2) M := ⟨_, rfl⟩
  obtain ⟨R, hR_def⟩ : ∃ R : ℕ, R = n / (2 * m) := ⟨_, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = n + 5 := ⟨_, rfl⟩
  rw [← hd_def] at hd_lb
  rw [← hR_def] at hM_rank
  have hd2 : 2 ≤ d := by
    have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have : (2 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hRn : R ≤ n := by rw [hR_def]; exact Nat.div_le_self n (2 * m)
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = (2 : ℝ)⁻¹ ^ d := ⟨_, rfl⟩
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = 1 - δ := ⟨_, rfl⟩
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 1 / (16 * (T : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ, θ = min 1 (p + ε) := ⟨_, rfl⟩
  have hT_pos : (0 : ℝ) < T := by
    have hT_gt : 0 < T := by omega
    exact_mod_cast hT_gt
  have hε_pos : 0 < ε := by rw [hε_def]; positivity
  have hδ_le : δ ≤ 1 / 4 := by
    rw [hδ_def]
    have hpow : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hd2
    have hsq : ((2 : ℝ)⁻¹ ^ 2 : ℝ) = 1 / 4 := by norm_num
    exact le_trans hpow (le_of_eq hsq)
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hε_le : ε ≤ 1 / 16 := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    rw [hε_def, div_le_iff₀ (by positivity)]
    linarith
  have hδε_le : δ + ε ≤ 1 / 2 := by linarith
  have hpε_pos : 0 < p - ε := by rw [hp_def]; linarith
  have hpε_le_one : p - ε ≤ 1 := by rw [hp_def]; linarith
  have hθ_pos : 0 < θ := by rw [hθ_def]; exact lt_min zero_lt_one (by rw [hp_def]; linarith)
  have hθ_le_one : θ ≤ 1 := by rw [hθ_def]; exact min_le_left _ _
  have hδ_exp : δ ≤ Real.exp (- (α * L)) := by
    have hd_real : (c / 2) * L ≤ (d : ℝ) := by
      have : (c / 2) * L ≤ (m : ℝ) / 2 := by linarith
      exact le_trans this hd_lb
    have h1_pow : (2 : ℝ) ^ ((c / 2) * L) ≤ (2 : ℝ) ^ (d : ℕ) := by
      rw [← Real.rpow_natCast (2 : ℝ) d]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_real
    have h2_pow : (2 : ℝ) ^ ((c / 2) * L) = Real.exp (α * L) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1
      rw [hα_def]
      ring
    have hpow_inv : δ = ((2 : ℝ) ^ (d : ℕ))⁻¹ := by
      rw [hδ_def, inv_pow]
    rw [hpow_inv, Real.exp_neg]
    exact inv_anti₀ (by positivity) (le_trans (le_of_eq h2_pow.symm) h1_pow)
  have hR3_lb : n / (6 * C * L) - 2 ≤ ((R / 3 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hL_pos : 0 < L := by linarith only [hL10]
    have h1_lt : (n : ℝ) / (2 * (m : ℝ)) - 1 < (R : ℝ) := by
      have := Nat.lt_div_mul_add (a := n) (b := 2 * m) (by omega)
      rw [← hR_def] at this
      have hcast : (n : ℝ) < ((R : ℝ) * (2 * (m : ℝ)) + 2 * (m : ℝ)) := by exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      linarith only [hcast]
    have h2_lt : (R : ℝ) / 3 - 1 < ((R / 3 : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := R) (b := 3) (by norm_num)
      have hcast : (R : ℝ) < ((R / 3 : ℕ) : ℝ) * 3 + 3 := by exact_mod_cast this
      linarith
    have h3_le : (n : ℝ) / (6 * C * L) ≤ (n : ℝ) / (6 * (m : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith
    have hdiv3 : (n : ℝ) / (6 * (m : ℝ)) = ((n : ℝ) / (2 * (m : ℝ))) / 3 := by ring
    linarith
  have hmaster_exp :
      32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) ≤
        (2 : ℝ) ^ (R / 3) := by
    have hn_exp : (n : ℝ) = Real.exp (Real.log 2 * L) := by
      rw [← h2_L, Real.rpow_def_of_pos zero_lt_two]
    have hT_le_2n : (T : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : T ≤ 2 * n)
    have hpoly : 32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) ≤ Real.exp ((24 + 7 * L) * Real.log 2) := by
      have hT7 : (T : ℝ) ^ 7 ≤ (2 * (n : ℝ)) ^ 7 := pow_le_pow_left₀ (by positivity) hT_le_2n 7
      have hpow_24 : (2 : ℝ) ^ 24 * (n : ℝ) ^ 7 = Real.exp ((24 + 7 * L) * Real.log 2) := by
        rw [hn_exp, ← Real.exp_nat_mul]
        have h24 : (2 : ℝ) ^ 24 = Real.exp (24 * Real.log 2) := by
          rw [← Real.rpow_natCast (2 : ℝ) 24, Real.rpow_def_of_pos zero_lt_two]
          simp [mul_comm]
        rw [h24, ← Real.exp_add]
        congr 1
        ring
      have hcoef : 32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) = (2 : ℝ) ^ 17 * (T : ℝ) ^ 7 := by ring
      rw [hcoef, ← hpow_24]
      calc
        (2 : ℝ) ^ 17 * (T : ℝ) ^ 7 ≤ (2 : ℝ) ^ 17 * (2 * (n : ℝ)) ^ 7 :=
          mul_le_mul_of_nonneg_left hT7 (by positivity)
        _ = (2 : ℝ) ^ 24 * (n : ℝ) ^ 7 := by ring
    have hexp_lhs :
        32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) ≤
          Real.exp ((24 + 7 * L) * Real.log 2 + (4 * (T : ℝ) * δ + 1)) := by
      conv_rhs => rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right hpoly (by positivity)
    have hexp_rhs : (2 : ℝ) ^ (R / 3) = Real.exp (((R / 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast (2 : ℝ) (R / 3), Real.rpow_def_of_pos zero_lt_two]
      congr 1
      ring
    rw [hexp_rhs]
    refine le_trans hexp_lhs (Real.exp_le_exp.mpr ?_)
    have hn_cube : (Real.log 2 * L) ^ 3 / 27 ≤ (n : ℝ) := by
      rw [hn_exp]
      exact exp_ge_cube_div_twentyseven (by positivity)
    have hC_pos : 0 < C := lt_of_lt_of_le hc_pos hcC
    have hbound_L : 12000 * C * (Real.log 2 + 1) ≤ L * Real.log 2 ^ 4 := by
      have h1 : 12000 * C * (Real.log 2 + 1) / (Real.log 2 ^ 4) ≤ Lmin := by
        rw [hLmin_def]
        exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      have h2 := le_trans h1 hL_ge
      rwa [div_le_iff₀ (pow_pos hlog2_pos 4)] at h2
    have hbound_α : 4000 * C ≤ L * (α ^ 2 * Real.log 2) := by
      have h1 : 4000 * C / (α ^ 2 * Real.log 2) ≤ Lmin := by
        rw [hLmin_def]
        exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
      have h2 := le_trans h1 hL_ge
      rwa [div_le_iff₀ (mul_pos (sq_pos_of_pos hα_pos) hlog2_pos)] at h2
    have hterm1 := asymp_poly_bound (by linarith) hC_pos hlog2_pos hn_cube hbound_L
    have hterm2 := asymp_delta_bound (by linarith) hC_pos hα_pos hlog2_pos hn_pos
      (le_of_lt hδ_pos) hT_le_2n hδ_exp hbound_α
    have hrhs_lb : (n : ℝ) * Real.log 2 / (6 * C * L) - 2 * Real.log 2 ≤
        ((R / 3 : ℕ) : ℝ) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hR3_lb (le_of_lt hlog2_pos)
      calc
        (n : ℝ) * Real.log 2 / (6 * C * L) - 2 * Real.log 2
          = ((n : ℝ) / (6 * C * L) - 2) * Real.log 2 := by ring
        _ ≤ ((R / 3 : ℕ) : ℝ) * Real.log 2 := hmul
    have hadd_div : (n : ℝ) * Real.log 2 / (12 * C * L) + (n : ℝ) * Real.log 2 / (12 * C * L) =
        (n : ℝ) * Real.log 2 / (6 * C * L) := by ring
    linarith
  have h2R3_ge16 : (16 : ℝ) ≤ (2 : ℝ) ^ (R / 3) := by
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have h1 : (1 : ℝ) ≤ (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) := by
      have hT2 : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
      have h16 : (1 : ℝ) ≤ 16 * (T : ℝ) ^ 2 := by linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h16) hT1
    have h2_exp : (1 : ℝ) ≤ Real.exp (4 * (T : ℝ) * δ + 1) := by
      rw [Real.one_le_exp_iff]
      positivity
    have h32 : (16 : ℝ) ≤ 32 * ((16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ)) * Real.exp (4 * (T : ℝ) * δ + 1) := by
      have hm := one_le_mul_of_one_le_of_one_le h1 h2_exp
      linarith
    calc
      (16 : ℝ) ≤ 32 * ((16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ)) * Real.exp (4 * (T : ℝ) * δ + 1) := h32
      _ = 32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) := by ring
      _ ≤ (2 : ℝ) ^ (R / 3) := hmaster_exp
  have hR3_ge4 : 4 ≤ R / 3 := by
    by_contra hlt
    push Not at hlt
    have hle : (2 : ℝ) ^ (R / 3) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpε_inv_2T : (p - ε)⁻¹ ^ (2 * T) ≤ Real.exp (4 * (T : ℝ) * δ + 1) := by
    have h1 : (p - ε)⁻¹ ≤ Real.exp (2 * (δ + ε)) := by
      rw [hp_def, sub_sub]
      exact inv_one_sub_le_exp (add_nonneg hδ_pos.le hε_pos.le) hδε_le
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr hpε_pos.le) h1 (2 * T)
    rw [← Real.exp_nat_mul] at hpow
    have hexp_le : (↑(2 * T) : ℝ) * (2 * (δ + ε)) ≤ 4 * (T : ℝ) * δ + 1 := by
      have h4Tε : 4 * (T : ℝ) * ε ≤ 1 := by
        rw [hε_def]
        have hT1 : (1 : ℝ) ≤ T := by
          have : 1 ≤ T := by omega
          exact_mod_cast this
        have hden_pos : 0 < 16 * (T : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hT_pos)
        rw [mul_one_div, div_le_one hden_pos]
        nlinarith only [hT1]
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith only [h4Tε]
    exact le_trans hpow (Real.exp_le_exp.mpr hexp_le)
  have hθ_inv_2T : θ⁻¹ ^ (2 * T) ≤ (p - ε)⁻¹ ^ (2 * T) :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hpε_pos (by rw [hθ_def]; exact le_min (by linarith) (by linarith))) _
  have hθ_inv_T : θ⁻¹ ^ T ≤ θ⁻¹ ^ (2 * T) :=
    pow_le_pow_right₀ (by rw [one_le_inv₀ hθ_pos]; exact hθ_le_one) (by omega)
  have hmaster_lb : 1 ≤ ε ^ 3 * (p - ε) ^ (2 * T) * (2 : ℝ) ^ R := by
    have h2R_ge : (2 : ℝ) ^ (R / 3) ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) (by omega)
    have hε3_inv : (1 / ε) ^ 3 = (16 * (T : ℝ) ^ 2) ^ 3 := by
      rw [hε_def, one_div_one_div]
    have h1_pow : (1 / ε) ^ 3 * (p - ε)⁻¹ ^ (2 * T) ≤ (2 : ℝ) ^ R := by
      have hT1 : (1 : ℝ) ≤ T := by
        have : 1 ≤ T := by omega
        exact_mod_cast this
      have h32T : (1 : ℝ) ≤ 32 * (T : ℝ) := by linarith only [hT1]
      have hpow16_nn : 0 ≤ (16 * (T : ℝ) ^ 2) ^ 3 :=
        pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) _
      have hexp_nn : 0 ≤ Real.exp (4 * (T : ℝ) * δ + 1) := (Real.exp_pos _).le
      calc
        (1 / ε) ^ 3 * (p - ε)⁻¹ ^ (2 * T)
          ≤ 32 * (16 * (T : ℝ) ^ 2) ^ 3 * (T : ℝ) * Real.exp (4 * (T : ℝ) * δ + 1) := by
            rw [hε3_inv]
            calc
              (16 * (T : ℝ) ^ 2) ^ 3 * (p - ε)⁻¹ ^ (2 * T)
                ≤ (16 * (T : ℝ) ^ 2) ^ 3 * Real.exp (4 * (T : ℝ) * δ + 1) :=
                  mul_le_mul_of_nonneg_left hpε_inv_2T hpow16_nn
              _ ≤ (32 * (T : ℝ)) * ((16 * (T : ℝ) ^ 2) ^ 3 * Real.exp (4 * (T : ℝ) * δ + 1)) :=
                  le_mul_of_one_le_left (mul_nonneg hpow16_nn hexp_nn) h32T
              _ = _ := by ring
        _ ≤ (2 : ℝ) ^ (R / 3) := hmaster_exp
        _ ≤ (2 : ℝ) ^ R := h2R_ge
    have hcancel1 : ε ^ 3 * (1 / ε) ^ 3 = 1 := by
      rw [div_pow, one_pow, mul_one_div, div_self (pow_ne_zero _ hε_pos.ne')]
    have hcancel2 : (p - ε) ^ (2 * T) * (p - ε)⁻¹ ^ (2 * T) = 1 := by
      rw [inv_pow]
      exact mul_inv_cancel₀ (pow_ne_zero _ hpε_pos.ne')
    calc
      1 = (ε ^ 3 * (1 / ε) ^ 3) * ((p - ε) ^ (2 * T) * (p - ε)⁻¹ ^ (2 * T)) := by
        rw [hcancel1, hcancel2, mul_one]
      _ = ε ^ 3 * (p - ε) ^ (2 * T) * ((1 / ε) ^ 3 * (p - ε)⁻¹ ^ (2 * T)) := by ring
      _ ≤ ε ^ 3 * (p - ε) ^ (2 * T) * (2 : ℝ) ^ R :=
        mul_le_mul_of_nonneg_left h1_pow (mul_nonneg (pow_nonneg hε_pos.le _) (pow_nonneg hpε_pos.le _))
  exact disproof_contra hn16 hT_def hRn hR3_ge4 q B hB M hM_rank h2 hp_def (by rw [hδ_def, hd_def])
    hε_def hθ_def hT_pos hε_pos hδ_le hε_le hpε_pos hpε_le_one hθ_pos
    hmaster_exp hpε_inv_2T hθ_inv_2T hθ_inv_T hmaster_lb

end MainDisproof

end MO509799Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509799.main) := @MO509799Proof.disproof
