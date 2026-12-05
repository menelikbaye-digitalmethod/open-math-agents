import OMAStatements.S_arxiv_2610_12489

/-!
Proof for arXiv:2610.12489: osp(1|2) admits no compatible left-symmetric superalgebra
structure over a field of characteristic different from 2.

Evaluating the axioms on the basis E, F, H, T₊, T₋ gives polynomial equations in the
structure constants of the product: parity kills the constants of wrong degree, the
supercommutator condition fixes the remaining ones up to 33 free values (dividing by 2 for
the squares of odd basis vectors), and the graded left-symmetric identity gives 270
quadratic equations. These equations have no common solution in any field; `grind` finds
the Gröbner-basis refutation.
-/

namespace OMA.P_arxiv_2610_12489

open OMA.S_arxiv_2610_12489

universe u

variable {K : Type*} [Field K]

def bv (i : Fin 5) : Fin 5 → K := fun j => if i = j then 1 else 0

def brk : Fin 5 → Fin 5 → Fin 5 → K :=
![![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![-2, 0, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, -1, 0]],
  ![![0, 0, -1, 0, 0], ![0, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 0, 0, -1], ![0, 0, 0, 0, 0]],
  ![![2, 0, 0, 0, 0], ![0, -2, 0, 0, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, -1]],
  ![![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, -1, 0], ![2, 0, 0, 0, 0], ![0, 0, 1, 0, 0]],
  ![![0, 0, 0, 1, 0], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 1, 0, 0], ![0, -2, 0, 0, 0]]]

lemma embed_eq (v : Fin 5 → K) :
    embed K v = !![v 2, v 0, v 3; v 1, -v 2, -v 4; v 4, v 3, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embed, matE, matF, matH, matTp, matTm]

lemma embed_inj {v w : Fin 5 → K} (h : embed K v = embed K w) : v = w := by
  rw [embed_eq, embed_eq] at h
  have h0 := congrArg (fun M => M 0 1) h
  have h1 := congrArg (fun M => M 1 0) h
  have h2 := congrArg (fun M => M 0 0) h
  have h3 := congrArg (fun M => M 0 2) h
  have h4 := congrArg (fun M => M 2 0) h
  simp at h0 h1 h2 h3 h4
  funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

lemma hom_bv (i : Fin 5) : IsHomogeneous K (parity i) (bv i) := by
  intro j hj; simp only [bv]; rw [if_neg]; rintro rfl; exact hj rfl

lemma mul_left_expand (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, x m • mul (bv m) y := by
  conv_lhs => rw [pi_eq_sum_univ x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]; rfl

lemma mul_right_expand (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (x y : Fin 5 → K) : mul x y = ∑ m, y m • mul x (bv m) := by
  conv_lhs => rw [pi_eq_sum_univ y]
  simp only [map_sum, map_smul]; rfl

set_option maxHeartbeats 4000000 in
lemma brk_spec (i j : Fin 5) :
    embed K (fun k => brk i j k) = embed K (bv i) * embed K (bv j) -
      superSign K (parity i) (parity j) • (embed K (bv j) * embed K (bv i)) := by
  simp only [embed_eq]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    fin_cases i <;> fin_cases j <;> simp [bv, brk, superSign, parity] <;> ring

theorem bridge (mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K))
    (h : IsCompatibleLSSA K mul) :
    (∀ i j k, parity k ≠ parity i + parity j → mul (bv i) (bv j) k = 0) ∧
    (∀ i j k, mul (bv i) (bv j) k - superSign K (parity i) (parity j) * mul (bv j) (bv i) k
        = brk i j k) ∧
    (∀ a b d k, (∑ m, mul (bv a) (bv b) m * mul (bv m) (bv d) k) -
        (∑ m, mul (bv b) (bv d) m * mul (bv a) (bv m) k) =
        superSign K (parity a) (parity b) * ((∑ m, mul (bv b) (bv a) m * mul (bv m) (bv d) k) -
        ∑ m, mul (bv a) (bv d) m * mul (bv b) (bv m) k)) := by
  obtain ⟨hhom, hcomp, hls⟩ := h
  refine ⟨fun i j k hk => hhom _ _ _ _ (hom_bv i) (hom_bv j) k hk, fun i j k => ?_, fun a b d k => ?_⟩
  · have := embed_inj ((hcomp _ _ _ _ (hom_bv i) (hom_bv j)).trans (brk_spec i j).symm)
    have := congrFun this k
    simpa using this
  · have := congrFun (hls _ _ _ _ _ _ (hom_bv a) (hom_bv b) (hom_bv d)) k
    rw [mul_left_expand mul (mul (bv a) (bv b)), mul_right_expand mul (bv a) (mul (bv b) (bv d)),
      mul_left_expand mul (mul (bv b) (bv a)), mul_right_expand mul (bv b) (mul (bv a) (bv d))]
      at this
    simpa [Finset.sum_apply, smul_eq_mul] using this

set_option maxHeartbeats 8000000 in
theorem main_proof : ∀ (K : Type u) [Field K], ringChar K ≠ 2 →
    ¬ ∃ mul : (Fin 5 → K) →ₗ[K] (Fin 5 → K) →ₗ[K] (Fin 5 → K), IsCompatibleLSSA K mul := by
  intro K _ hK
  rintro ⟨mul, hmul⟩
  have h2 : (2:K) ≠ 0 := by
    intro h
    have hd : ringChar K ∣ 2 := ringChar.dvd (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact CharP.ringChar_ne_one h1
    · exact hK h1
  obtain ⟨hpz, hcm, hls⟩ := bridge mul hmul
  have sg_0_0 : superSign K (parity 0) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_1 : superSign K (parity 0) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_2 : superSign K (parity 0) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_3 : superSign K (parity 0) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_0_4 : superSign K (parity 0) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_0 : superSign K (parity 1) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_1 : superSign K (parity 1) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_2 : superSign K (parity 1) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_3 : superSign K (parity 1) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_1_4 : superSign K (parity 1) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_0 : superSign K (parity 2) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_1 : superSign K (parity 2) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_2 : superSign K (parity 2) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_3 : superSign K (parity 2) (parity 3) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_2_4 : superSign K (parity 2) (parity 4) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_0 : superSign K (parity 3) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_1 : superSign K (parity 3) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_2 : superSign K (parity 3) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_3_3 : superSign K (parity 3) (parity 3) = -1 := by rw [superSign, if_pos (by decide)]
  have sg_3_4 : superSign K (parity 3) (parity 4) = -1 := by rw [superSign, if_pos (by decide)]
  have sg_4_0 : superSign K (parity 4) (parity 0) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_4_1 : superSign K (parity 4) (parity 1) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_4_2 : superSign K (parity 4) (parity 2) = 1 := by rw [superSign, if_neg (by decide)]
  have sg_4_3 : superSign K (parity 4) (parity 3) = -1 := by rw [superSign, if_pos (by decide)]
  have sg_4_4 : superSign K (parity 4) (parity 4) = -1 := by rw [superSign, if_pos (by decide)]
  have z_0_0_3 : mul (bv 0) (bv 0) 3 = 0 := hpz 0 0 3 (by decide)
  have z_0_0_4 : mul (bv 0) (bv 0) 4 = 0 := hpz 0 0 4 (by decide)
  have z_0_1_3 : mul (bv 0) (bv 1) 3 = 0 := hpz 0 1 3 (by decide)
  have z_0_1_4 : mul (bv 0) (bv 1) 4 = 0 := hpz 0 1 4 (by decide)
  have z_0_2_3 : mul (bv 0) (bv 2) 3 = 0 := hpz 0 2 3 (by decide)
  have z_0_2_4 : mul (bv 0) (bv 2) 4 = 0 := hpz 0 2 4 (by decide)
  have z_0_3_0 : mul (bv 0) (bv 3) 0 = 0 := hpz 0 3 0 (by decide)
  have z_0_3_1 : mul (bv 0) (bv 3) 1 = 0 := hpz 0 3 1 (by decide)
  have z_0_3_2 : mul (bv 0) (bv 3) 2 = 0 := hpz 0 3 2 (by decide)
  have z_0_4_0 : mul (bv 0) (bv 4) 0 = 0 := hpz 0 4 0 (by decide)
  have z_0_4_1 : mul (bv 0) (bv 4) 1 = 0 := hpz 0 4 1 (by decide)
  have z_0_4_2 : mul (bv 0) (bv 4) 2 = 0 := hpz 0 4 2 (by decide)
  have v_1_0_0 : mul (bv 1) (bv 0) 0 = (1) * (mul (bv 0) (bv 1) 0 - (0)) := by
    have h := hcm 0 1 0; rw [sg_0_1, show brk 0 1 0 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_1_0_1 : mul (bv 1) (bv 0) 1 = (1) * (mul (bv 0) (bv 1) 1 - (0)) := by
    have h := hcm 0 1 1; rw [sg_0_1, show brk 0 1 1 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_1_0_2 : mul (bv 1) (bv 0) 2 = (1) * (mul (bv 0) (bv 1) 2 - (1)) := by
    have h := hcm 0 1 2; rw [sg_0_1, show brk 0 1 2 = (1 : K) from rfl] at h
    linear_combination (-1) * h
  have z_1_0_3 : mul (bv 1) (bv 0) 3 = 0 := hpz 1 0 3 (by decide)
  have z_1_0_4 : mul (bv 1) (bv 0) 4 = 0 := hpz 1 0 4 (by decide)
  have z_1_1_3 : mul (bv 1) (bv 1) 3 = 0 := hpz 1 1 3 (by decide)
  have z_1_1_4 : mul (bv 1) (bv 1) 4 = 0 := hpz 1 1 4 (by decide)
  have z_1_2_3 : mul (bv 1) (bv 2) 3 = 0 := hpz 1 2 3 (by decide)
  have z_1_2_4 : mul (bv 1) (bv 2) 4 = 0 := hpz 1 2 4 (by decide)
  have z_1_3_0 : mul (bv 1) (bv 3) 0 = 0 := hpz 1 3 0 (by decide)
  have z_1_3_1 : mul (bv 1) (bv 3) 1 = 0 := hpz 1 3 1 (by decide)
  have z_1_3_2 : mul (bv 1) (bv 3) 2 = 0 := hpz 1 3 2 (by decide)
  have z_1_4_0 : mul (bv 1) (bv 4) 0 = 0 := hpz 1 4 0 (by decide)
  have z_1_4_1 : mul (bv 1) (bv 4) 1 = 0 := hpz 1 4 1 (by decide)
  have z_1_4_2 : mul (bv 1) (bv 4) 2 = 0 := hpz 1 4 2 (by decide)
  have v_2_0_0 : mul (bv 2) (bv 0) 0 = (1) * (mul (bv 0) (bv 2) 0 - (-2)) := by
    have h := hcm 0 2 0; rw [sg_0_2, show brk 0 2 0 = (-2 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_0_1 : mul (bv 2) (bv 0) 1 = (1) * (mul (bv 0) (bv 2) 1 - (0)) := by
    have h := hcm 0 2 1; rw [sg_0_2, show brk 0 2 1 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_0_2 : mul (bv 2) (bv 0) 2 = (1) * (mul (bv 0) (bv 2) 2 - (0)) := by
    have h := hcm 0 2 2; rw [sg_0_2, show brk 0 2 2 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_2_0_3 : mul (bv 2) (bv 0) 3 = 0 := hpz 2 0 3 (by decide)
  have z_2_0_4 : mul (bv 2) (bv 0) 4 = 0 := hpz 2 0 4 (by decide)
  have v_2_1_0 : mul (bv 2) (bv 1) 0 = (1) * (mul (bv 1) (bv 2) 0 - (0)) := by
    have h := hcm 1 2 0; rw [sg_1_2, show brk 1 2 0 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_1_1 : mul (bv 2) (bv 1) 1 = (1) * (mul (bv 1) (bv 2) 1 - (2)) := by
    have h := hcm 1 2 1; rw [sg_1_2, show brk 1 2 1 = (2 : K) from rfl] at h
    linear_combination (-1) * h
  have v_2_1_2 : mul (bv 2) (bv 1) 2 = (1) * (mul (bv 1) (bv 2) 2 - (0)) := by
    have h := hcm 1 2 2; rw [sg_1_2, show brk 1 2 2 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_2_1_3 : mul (bv 2) (bv 1) 3 = 0 := hpz 2 1 3 (by decide)
  have z_2_1_4 : mul (bv 2) (bv 1) 4 = 0 := hpz 2 1 4 (by decide)
  have z_2_2_3 : mul (bv 2) (bv 2) 3 = 0 := hpz 2 2 3 (by decide)
  have z_2_2_4 : mul (bv 2) (bv 2) 4 = 0 := hpz 2 2 4 (by decide)
  have z_2_3_0 : mul (bv 2) (bv 3) 0 = 0 := hpz 2 3 0 (by decide)
  have z_2_3_1 : mul (bv 2) (bv 3) 1 = 0 := hpz 2 3 1 (by decide)
  have z_2_3_2 : mul (bv 2) (bv 3) 2 = 0 := hpz 2 3 2 (by decide)
  have z_2_4_0 : mul (bv 2) (bv 4) 0 = 0 := hpz 2 4 0 (by decide)
  have z_2_4_1 : mul (bv 2) (bv 4) 1 = 0 := hpz 2 4 1 (by decide)
  have z_2_4_2 : mul (bv 2) (bv 4) 2 = 0 := hpz 2 4 2 (by decide)
  have z_3_0_0 : mul (bv 3) (bv 0) 0 = 0 := hpz 3 0 0 (by decide)
  have z_3_0_1 : mul (bv 3) (bv 0) 1 = 0 := hpz 3 0 1 (by decide)
  have z_3_0_2 : mul (bv 3) (bv 0) 2 = 0 := hpz 3 0 2 (by decide)
  have v_3_0_3 : mul (bv 3) (bv 0) 3 = (1) * (mul (bv 0) (bv 3) 3 - (0)) := by
    have h := hcm 0 3 3; rw [sg_0_3, show brk 0 3 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_0_4 : mul (bv 3) (bv 0) 4 = (1) * (mul (bv 0) (bv 3) 4 - (0)) := by
    have h := hcm 0 3 4; rw [sg_0_3, show brk 0 3 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_3_1_0 : mul (bv 3) (bv 1) 0 = 0 := hpz 3 1 0 (by decide)
  have z_3_1_1 : mul (bv 3) (bv 1) 1 = 0 := hpz 3 1 1 (by decide)
  have z_3_1_2 : mul (bv 3) (bv 1) 2 = 0 := hpz 3 1 2 (by decide)
  have v_3_1_3 : mul (bv 3) (bv 1) 3 = (1) * (mul (bv 1) (bv 3) 3 - (0)) := by
    have h := hcm 1 3 3; rw [sg_1_3, show brk 1 3 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_1_4 : mul (bv 3) (bv 1) 4 = (1) * (mul (bv 1) (bv 3) 4 - (-1)) := by
    have h := hcm 1 3 4; rw [sg_1_3, show brk 1 3 4 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have z_3_2_0 : mul (bv 3) (bv 2) 0 = 0 := hpz 3 2 0 (by decide)
  have z_3_2_1 : mul (bv 3) (bv 2) 1 = 0 := hpz 3 2 1 (by decide)
  have z_3_2_2 : mul (bv 3) (bv 2) 2 = 0 := hpz 3 2 2 (by decide)
  have v_3_2_3 : mul (bv 3) (bv 2) 3 = (1) * (mul (bv 2) (bv 3) 3 - (1)) := by
    have h := hcm 2 3 3; rw [sg_2_3, show brk 2 3 3 = (1 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_2_4 : mul (bv 3) (bv 2) 4 = (1) * (mul (bv 2) (bv 3) 4 - (0)) := by
    have h := hcm 2 3 4; rw [sg_2_3, show brk 2 3 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_3_3_0 : mul (bv 3) (bv 3) 0 = (1) := by
    have h := hcm 3 3 0; rw [sg_3_3, show brk 3 3 0 = (2 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_3_3_1 : mul (bv 3) (bv 3) 1 = (0) := by
    have h := hcm 3 3 1; rw [sg_3_3, show brk 3 3 1 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_3_3_2 : mul (bv 3) (bv 3) 2 = (0) := by
    have h := hcm 3 3 2; rw [sg_3_3, show brk 3 3 2 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z_3_3_3 : mul (bv 3) (bv 3) 3 = 0 := hpz 3 3 3 (by decide)
  have z_3_3_4 : mul (bv 3) (bv 3) 4 = 0 := hpz 3 3 4 (by decide)
  have z_3_4_3 : mul (bv 3) (bv 4) 3 = 0 := hpz 3 4 3 (by decide)
  have z_3_4_4 : mul (bv 3) (bv 4) 4 = 0 := hpz 3 4 4 (by decide)
  have z_4_0_0 : mul (bv 4) (bv 0) 0 = 0 := hpz 4 0 0 (by decide)
  have z_4_0_1 : mul (bv 4) (bv 0) 1 = 0 := hpz 4 0 1 (by decide)
  have z_4_0_2 : mul (bv 4) (bv 0) 2 = 0 := hpz 4 0 2 (by decide)
  have v_4_0_3 : mul (bv 4) (bv 0) 3 = (1) * (mul (bv 0) (bv 4) 3 - (-1)) := by
    have h := hcm 0 4 3; rw [sg_0_4, show brk 0 4 3 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_0_4 : mul (bv 4) (bv 0) 4 = (1) * (mul (bv 0) (bv 4) 4 - (0)) := by
    have h := hcm 0 4 4; rw [sg_0_4, show brk 0 4 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_4_1_0 : mul (bv 4) (bv 1) 0 = 0 := hpz 4 1 0 (by decide)
  have z_4_1_1 : mul (bv 4) (bv 1) 1 = 0 := hpz 4 1 1 (by decide)
  have z_4_1_2 : mul (bv 4) (bv 1) 2 = 0 := hpz 4 1 2 (by decide)
  have v_4_1_3 : mul (bv 4) (bv 1) 3 = (1) * (mul (bv 1) (bv 4) 3 - (0)) := by
    have h := hcm 1 4 3; rw [sg_1_4, show brk 1 4 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_1_4 : mul (bv 4) (bv 1) 4 = (1) * (mul (bv 1) (bv 4) 4 - (0)) := by
    have h := hcm 1 4 4; rw [sg_1_4, show brk 1 4 4 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have z_4_2_0 : mul (bv 4) (bv 2) 0 = 0 := hpz 4 2 0 (by decide)
  have z_4_2_1 : mul (bv 4) (bv 2) 1 = 0 := hpz 4 2 1 (by decide)
  have z_4_2_2 : mul (bv 4) (bv 2) 2 = 0 := hpz 4 2 2 (by decide)
  have v_4_2_3 : mul (bv 4) (bv 2) 3 = (1) * (mul (bv 2) (bv 4) 3 - (0)) := by
    have h := hcm 2 4 3; rw [sg_2_4, show brk 2 4 3 = (0 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_2_4 : mul (bv 4) (bv 2) 4 = (1) * (mul (bv 2) (bv 4) 4 - (-1)) := by
    have h := hcm 2 4 4; rw [sg_2_4, show brk 2 4 4 = (-1 : K) from rfl] at h
    linear_combination (-1) * h
  have v_4_3_0 : mul (bv 4) (bv 3) 0 = (-1) * (mul (bv 3) (bv 4) 0 - (0)) := by
    have h := hcm 3 4 0; rw [sg_3_4, show brk 3 4 0 = (0 : K) from rfl] at h
    linear_combination (1) * h
  have v_4_3_1 : mul (bv 4) (bv 3) 1 = (-1) * (mul (bv 3) (bv 4) 1 - (0)) := by
    have h := hcm 3 4 1; rw [sg_3_4, show brk 3 4 1 = (0 : K) from rfl] at h
    linear_combination (1) * h
  have v_4_3_2 : mul (bv 4) (bv 3) 2 = (-1) * (mul (bv 3) (bv 4) 2 - (1)) := by
    have h := hcm 3 4 2; rw [sg_3_4, show brk 3 4 2 = (1 : K) from rfl] at h
    linear_combination (1) * h
  have z_4_3_3 : mul (bv 4) (bv 3) 3 = 0 := hpz 4 3 3 (by decide)
  have z_4_3_4 : mul (bv 4) (bv 3) 4 = 0 := hpz 4 3 4 (by decide)
  have v_4_4_0 : mul (bv 4) (bv 4) 0 = (0) := by
    have h := hcm 4 4 0; rw [sg_4_4, show brk 4 4 0 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_4_4_1 : mul (bv 4) (bv 4) 1 = (-1) := by
    have h := hcm 4 4 1; rw [sg_4_4, show brk 4 4 1 = (-2 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have v_4_4_2 : mul (bv 4) (bv 4) 2 = (0) := by
    have h := hcm 4 4 2; rw [sg_4_4, show brk 4 4 2 = (0 : K) from rfl] at h
    exact mul_left_cancel₀ h2 (by linear_combination h)
  have z_4_4_3 : mul (bv 4) (bv 4) 3 = 0 := hpz 4 4 3 (by decide)
  have z_4_4_4 : mul (bv 4) (bv 4) 4 = 0 := hpz 4 4 4 (by decide)
  have l_0 := hls 0 1 0 0; rw [sg_0_1] at l_0
  have l_1 := hls 0 1 0 1; rw [sg_0_1] at l_1
  have l_2 := hls 0 1 0 2; rw [sg_0_1] at l_2
  have l_3 := hls 0 1 1 0; rw [sg_0_1] at l_3
  have l_4 := hls 0 1 1 1; rw [sg_0_1] at l_4
  have l_5 := hls 0 1 1 2; rw [sg_0_1] at l_5
  have l_6 := hls 0 1 2 0; rw [sg_0_1] at l_6
  have l_7 := hls 0 1 2 1; rw [sg_0_1] at l_7
  have l_8 := hls 0 1 2 2; rw [sg_0_1] at l_8
  have l_9 := hls 0 1 3 3; rw [sg_0_1] at l_9
  have l_10 := hls 0 1 3 4; rw [sg_0_1] at l_10
  have l_11 := hls 0 1 4 3; rw [sg_0_1] at l_11
  have l_12 := hls 0 1 4 4; rw [sg_0_1] at l_12
  have l_13 := hls 0 2 0 0; rw [sg_0_2] at l_13
  have l_14 := hls 0 2 0 1; rw [sg_0_2] at l_14
  have l_15 := hls 0 2 0 2; rw [sg_0_2] at l_15
  have l_16 := hls 0 2 1 0; rw [sg_0_2] at l_16
  have l_17 := hls 0 2 1 1; rw [sg_0_2] at l_17
  have l_18 := hls 0 2 1 2; rw [sg_0_2] at l_18
  have l_19 := hls 0 2 2 0; rw [sg_0_2] at l_19
  have l_20 := hls 0 2 2 1; rw [sg_0_2] at l_20
  have l_21 := hls 0 2 2 2; rw [sg_0_2] at l_21
  have l_22 := hls 0 2 3 3; rw [sg_0_2] at l_22
  have l_23 := hls 0 2 3 4; rw [sg_0_2] at l_23
  have l_24 := hls 0 2 4 3; rw [sg_0_2] at l_24
  have l_25 := hls 0 2 4 4; rw [sg_0_2] at l_25
  have l_26 := hls 0 3 0 3; rw [sg_0_3] at l_26
  have l_27 := hls 0 3 0 4; rw [sg_0_3] at l_27
  have l_28 := hls 0 3 1 3; rw [sg_0_3] at l_28
  have l_29 := hls 0 3 1 4; rw [sg_0_3] at l_29
  have l_30 := hls 0 3 2 3; rw [sg_0_3] at l_30
  have l_31 := hls 0 3 2 4; rw [sg_0_3] at l_31
  have l_32 := hls 0 3 3 0; rw [sg_0_3] at l_32
  have l_33 := hls 0 3 3 1; rw [sg_0_3] at l_33
  have l_34 := hls 0 3 3 2; rw [sg_0_3] at l_34
  have l_35 := hls 0 3 4 0; rw [sg_0_3] at l_35
  have l_36 := hls 0 3 4 1; rw [sg_0_3] at l_36
  have l_37 := hls 0 3 4 2; rw [sg_0_3] at l_37
  have l_38 := hls 0 4 0 3; rw [sg_0_4] at l_38
  have l_39 := hls 0 4 0 4; rw [sg_0_4] at l_39
  have l_40 := hls 0 4 1 3; rw [sg_0_4] at l_40
  have l_41 := hls 0 4 1 4; rw [sg_0_4] at l_41
  have l_42 := hls 0 4 2 3; rw [sg_0_4] at l_42
  have l_43 := hls 0 4 2 4; rw [sg_0_4] at l_43
  have l_44 := hls 0 4 3 0; rw [sg_0_4] at l_44
  have l_45 := hls 0 4 3 1; rw [sg_0_4] at l_45
  have l_46 := hls 0 4 3 2; rw [sg_0_4] at l_46
  have l_47 := hls 0 4 4 0; rw [sg_0_4] at l_47
  have l_48 := hls 0 4 4 1; rw [sg_0_4] at l_48
  have l_49 := hls 0 4 4 2; rw [sg_0_4] at l_49
  have l_50 := hls 1 0 0 0; rw [sg_1_0] at l_50
  have l_51 := hls 1 0 0 1; rw [sg_1_0] at l_51
  have l_52 := hls 1 0 0 2; rw [sg_1_0] at l_52
  have l_53 := hls 1 0 1 0; rw [sg_1_0] at l_53
  have l_54 := hls 1 0 1 1; rw [sg_1_0] at l_54
  have l_55 := hls 1 0 1 2; rw [sg_1_0] at l_55
  have l_56 := hls 1 0 2 0; rw [sg_1_0] at l_56
  have l_57 := hls 1 0 2 1; rw [sg_1_0] at l_57
  have l_58 := hls 1 0 2 2; rw [sg_1_0] at l_58
  have l_59 := hls 1 0 3 3; rw [sg_1_0] at l_59
  have l_60 := hls 1 0 3 4; rw [sg_1_0] at l_60
  have l_61 := hls 1 0 4 3; rw [sg_1_0] at l_61
  have l_62 := hls 1 0 4 4; rw [sg_1_0] at l_62
  have l_63 := hls 1 2 0 0; rw [sg_1_2] at l_63
  have l_64 := hls 1 2 0 1; rw [sg_1_2] at l_64
  have l_65 := hls 1 2 0 2; rw [sg_1_2] at l_65
  have l_66 := hls 1 2 1 0; rw [sg_1_2] at l_66
  have l_67 := hls 1 2 1 1; rw [sg_1_2] at l_67
  have l_68 := hls 1 2 1 2; rw [sg_1_2] at l_68
  have l_69 := hls 1 2 2 0; rw [sg_1_2] at l_69
  have l_70 := hls 1 2 2 1; rw [sg_1_2] at l_70
  have l_71 := hls 1 2 2 2; rw [sg_1_2] at l_71
  have l_72 := hls 1 2 3 3; rw [sg_1_2] at l_72
  have l_73 := hls 1 2 3 4; rw [sg_1_2] at l_73
  have l_74 := hls 1 2 4 3; rw [sg_1_2] at l_74
  have l_75 := hls 1 2 4 4; rw [sg_1_2] at l_75
  have l_76 := hls 1 3 0 3; rw [sg_1_3] at l_76
  have l_77 := hls 1 3 0 4; rw [sg_1_3] at l_77
  have l_78 := hls 1 3 1 3; rw [sg_1_3] at l_78
  have l_79 := hls 1 3 1 4; rw [sg_1_3] at l_79
  have l_80 := hls 1 3 2 3; rw [sg_1_3] at l_80
  have l_81 := hls 1 3 2 4; rw [sg_1_3] at l_81
  have l_82 := hls 1 3 3 0; rw [sg_1_3] at l_82
  have l_83 := hls 1 3 3 1; rw [sg_1_3] at l_83
  have l_84 := hls 1 3 3 2; rw [sg_1_3] at l_84
  have l_85 := hls 1 3 4 0; rw [sg_1_3] at l_85
  have l_86 := hls 1 3 4 1; rw [sg_1_3] at l_86
  have l_87 := hls 1 3 4 2; rw [sg_1_3] at l_87
  have l_88 := hls 1 4 0 3; rw [sg_1_4] at l_88
  have l_89 := hls 1 4 0 4; rw [sg_1_4] at l_89
  have l_90 := hls 1 4 1 3; rw [sg_1_4] at l_90
  have l_91 := hls 1 4 1 4; rw [sg_1_4] at l_91
  have l_92 := hls 1 4 2 3; rw [sg_1_4] at l_92
  have l_93 := hls 1 4 2 4; rw [sg_1_4] at l_93
  have l_94 := hls 1 4 3 0; rw [sg_1_4] at l_94
  have l_95 := hls 1 4 3 1; rw [sg_1_4] at l_95
  have l_96 := hls 1 4 3 2; rw [sg_1_4] at l_96
  have l_97 := hls 1 4 4 0; rw [sg_1_4] at l_97
  have l_98 := hls 1 4 4 1; rw [sg_1_4] at l_98
  have l_99 := hls 1 4 4 2; rw [sg_1_4] at l_99
  have l_100 := hls 2 0 0 0; rw [sg_2_0] at l_100
  have l_101 := hls 2 0 0 1; rw [sg_2_0] at l_101
  have l_102 := hls 2 0 0 2; rw [sg_2_0] at l_102
  have l_103 := hls 2 0 1 0; rw [sg_2_0] at l_103
  have l_104 := hls 2 0 1 1; rw [sg_2_0] at l_104
  have l_105 := hls 2 0 1 2; rw [sg_2_0] at l_105
  have l_106 := hls 2 0 2 0; rw [sg_2_0] at l_106
  have l_107 := hls 2 0 2 1; rw [sg_2_0] at l_107
  have l_108 := hls 2 0 2 2; rw [sg_2_0] at l_108
  have l_109 := hls 2 0 3 3; rw [sg_2_0] at l_109
  have l_110 := hls 2 0 3 4; rw [sg_2_0] at l_110
  have l_111 := hls 2 0 4 3; rw [sg_2_0] at l_111
  have l_112 := hls 2 0 4 4; rw [sg_2_0] at l_112
  have l_113 := hls 2 1 0 0; rw [sg_2_1] at l_113
  have l_114 := hls 2 1 0 1; rw [sg_2_1] at l_114
  have l_115 := hls 2 1 0 2; rw [sg_2_1] at l_115
  have l_116 := hls 2 1 1 0; rw [sg_2_1] at l_116
  have l_117 := hls 2 1 1 1; rw [sg_2_1] at l_117
  have l_118 := hls 2 1 1 2; rw [sg_2_1] at l_118
  have l_119 := hls 2 1 2 0; rw [sg_2_1] at l_119
  have l_120 := hls 2 1 2 1; rw [sg_2_1] at l_120
  have l_121 := hls 2 1 2 2; rw [sg_2_1] at l_121
  have l_122 := hls 2 1 3 3; rw [sg_2_1] at l_122
  have l_123 := hls 2 1 3 4; rw [sg_2_1] at l_123
  have l_124 := hls 2 1 4 3; rw [sg_2_1] at l_124
  have l_125 := hls 2 1 4 4; rw [sg_2_1] at l_125
  have l_126 := hls 2 3 0 3; rw [sg_2_3] at l_126
  have l_127 := hls 2 3 0 4; rw [sg_2_3] at l_127
  have l_128 := hls 2 3 1 3; rw [sg_2_3] at l_128
  have l_129 := hls 2 3 1 4; rw [sg_2_3] at l_129
  have l_130 := hls 2 3 2 3; rw [sg_2_3] at l_130
  have l_131 := hls 2 3 2 4; rw [sg_2_3] at l_131
  have l_132 := hls 2 3 3 0; rw [sg_2_3] at l_132
  have l_133 := hls 2 3 3 1; rw [sg_2_3] at l_133
  have l_134 := hls 2 3 3 2; rw [sg_2_3] at l_134
  have l_135 := hls 2 3 4 0; rw [sg_2_3] at l_135
  have l_136 := hls 2 3 4 1; rw [sg_2_3] at l_136
  have l_137 := hls 2 3 4 2; rw [sg_2_3] at l_137
  have l_138 := hls 2 4 0 3; rw [sg_2_4] at l_138
  have l_139 := hls 2 4 0 4; rw [sg_2_4] at l_139
  have l_140 := hls 2 4 1 3; rw [sg_2_4] at l_140
  have l_141 := hls 2 4 1 4; rw [sg_2_4] at l_141
  have l_142 := hls 2 4 2 3; rw [sg_2_4] at l_142
  have l_143 := hls 2 4 2 4; rw [sg_2_4] at l_143
  have l_144 := hls 2 4 3 0; rw [sg_2_4] at l_144
  have l_145 := hls 2 4 3 1; rw [sg_2_4] at l_145
  have l_146 := hls 2 4 3 2; rw [sg_2_4] at l_146
  have l_147 := hls 2 4 4 0; rw [sg_2_4] at l_147
  have l_148 := hls 2 4 4 1; rw [sg_2_4] at l_148
  have l_149 := hls 2 4 4 2; rw [sg_2_4] at l_149
  have l_150 := hls 3 0 0 3; rw [sg_3_0] at l_150
  have l_151 := hls 3 0 0 4; rw [sg_3_0] at l_151
  have l_152 := hls 3 0 1 3; rw [sg_3_0] at l_152
  have l_153 := hls 3 0 1 4; rw [sg_3_0] at l_153
  have l_154 := hls 3 0 2 3; rw [sg_3_0] at l_154
  have l_155 := hls 3 0 2 4; rw [sg_3_0] at l_155
  have l_156 := hls 3 0 3 0; rw [sg_3_0] at l_156
  have l_157 := hls 3 0 3 1; rw [sg_3_0] at l_157
  have l_158 := hls 3 0 3 2; rw [sg_3_0] at l_158
  have l_159 := hls 3 0 4 0; rw [sg_3_0] at l_159
  have l_160 := hls 3 0 4 1; rw [sg_3_0] at l_160
  have l_161 := hls 3 0 4 2; rw [sg_3_0] at l_161
  have l_162 := hls 3 1 0 3; rw [sg_3_1] at l_162
  have l_163 := hls 3 1 0 4; rw [sg_3_1] at l_163
  have l_164 := hls 3 1 1 3; rw [sg_3_1] at l_164
  have l_165 := hls 3 1 1 4; rw [sg_3_1] at l_165
  have l_166 := hls 3 1 2 3; rw [sg_3_1] at l_166
  have l_167 := hls 3 1 2 4; rw [sg_3_1] at l_167
  have l_168 := hls 3 1 3 0; rw [sg_3_1] at l_168
  have l_169 := hls 3 1 3 1; rw [sg_3_1] at l_169
  have l_170 := hls 3 1 3 2; rw [sg_3_1] at l_170
  have l_171 := hls 3 1 4 0; rw [sg_3_1] at l_171
  have l_172 := hls 3 1 4 1; rw [sg_3_1] at l_172
  have l_173 := hls 3 1 4 2; rw [sg_3_1] at l_173
  have l_174 := hls 3 2 0 3; rw [sg_3_2] at l_174
  have l_175 := hls 3 2 0 4; rw [sg_3_2] at l_175
  have l_176 := hls 3 2 1 3; rw [sg_3_2] at l_176
  have l_177 := hls 3 2 1 4; rw [sg_3_2] at l_177
  have l_178 := hls 3 2 2 3; rw [sg_3_2] at l_178
  have l_179 := hls 3 2 2 4; rw [sg_3_2] at l_179
  have l_180 := hls 3 2 3 0; rw [sg_3_2] at l_180
  have l_181 := hls 3 2 3 1; rw [sg_3_2] at l_181
  have l_182 := hls 3 2 3 2; rw [sg_3_2] at l_182
  have l_183 := hls 3 2 4 0; rw [sg_3_2] at l_183
  have l_184 := hls 3 2 4 1; rw [sg_3_2] at l_184
  have l_185 := hls 3 2 4 2; rw [sg_3_2] at l_185
  have l_186 := hls 3 3 0 0; rw [sg_3_3] at l_186
  have l_187 := hls 3 3 0 1; rw [sg_3_3] at l_187
  have l_188 := hls 3 3 0 2; rw [sg_3_3] at l_188
  have l_189 := hls 3 3 1 0; rw [sg_3_3] at l_189
  have l_190 := hls 3 3 1 1; rw [sg_3_3] at l_190
  have l_191 := hls 3 3 1 2; rw [sg_3_3] at l_191
  have l_192 := hls 3 3 2 0; rw [sg_3_3] at l_192
  have l_193 := hls 3 3 2 1; rw [sg_3_3] at l_193
  have l_194 := hls 3 3 2 2; rw [sg_3_3] at l_194
  have l_195 := hls 3 3 4 3; rw [sg_3_3] at l_195
  have l_196 := hls 3 3 4 4; rw [sg_3_3] at l_196
  have l_197 := hls 3 4 0 0; rw [sg_3_4] at l_197
  have l_198 := hls 3 4 0 1; rw [sg_3_4] at l_198
  have l_199 := hls 3 4 0 2; rw [sg_3_4] at l_199
  have l_200 := hls 3 4 1 0; rw [sg_3_4] at l_200
  have l_201 := hls 3 4 1 1; rw [sg_3_4] at l_201
  have l_202 := hls 3 4 1 2; rw [sg_3_4] at l_202
  have l_203 := hls 3 4 2 0; rw [sg_3_4] at l_203
  have l_204 := hls 3 4 2 1; rw [sg_3_4] at l_204
  have l_205 := hls 3 4 2 2; rw [sg_3_4] at l_205
  have l_206 := hls 3 4 3 3; rw [sg_3_4] at l_206
  have l_207 := hls 3 4 3 4; rw [sg_3_4] at l_207
  have l_208 := hls 3 4 4 3; rw [sg_3_4] at l_208
  have l_209 := hls 3 4 4 4; rw [sg_3_4] at l_209
  have l_210 := hls 4 0 0 3; rw [sg_4_0] at l_210
  have l_211 := hls 4 0 0 4; rw [sg_4_0] at l_211
  have l_212 := hls 4 0 1 3; rw [sg_4_0] at l_212
  have l_213 := hls 4 0 1 4; rw [sg_4_0] at l_213
  have l_214 := hls 4 0 2 3; rw [sg_4_0] at l_214
  have l_215 := hls 4 0 2 4; rw [sg_4_0] at l_215
  have l_216 := hls 4 0 3 0; rw [sg_4_0] at l_216
  have l_217 := hls 4 0 3 1; rw [sg_4_0] at l_217
  have l_218 := hls 4 0 3 2; rw [sg_4_0] at l_218
  have l_219 := hls 4 0 4 0; rw [sg_4_0] at l_219
  have l_220 := hls 4 0 4 1; rw [sg_4_0] at l_220
  have l_221 := hls 4 0 4 2; rw [sg_4_0] at l_221
  have l_222 := hls 4 1 0 3; rw [sg_4_1] at l_222
  have l_223 := hls 4 1 0 4; rw [sg_4_1] at l_223
  have l_224 := hls 4 1 1 3; rw [sg_4_1] at l_224
  have l_225 := hls 4 1 1 4; rw [sg_4_1] at l_225
  have l_226 := hls 4 1 2 3; rw [sg_4_1] at l_226
  have l_227 := hls 4 1 2 4; rw [sg_4_1] at l_227
  have l_228 := hls 4 1 3 0; rw [sg_4_1] at l_228
  have l_229 := hls 4 1 3 1; rw [sg_4_1] at l_229
  have l_230 := hls 4 1 3 2; rw [sg_4_1] at l_230
  have l_231 := hls 4 1 4 0; rw [sg_4_1] at l_231
  have l_232 := hls 4 1 4 1; rw [sg_4_1] at l_232
  have l_233 := hls 4 1 4 2; rw [sg_4_1] at l_233
  have l_234 := hls 4 2 0 3; rw [sg_4_2] at l_234
  have l_235 := hls 4 2 0 4; rw [sg_4_2] at l_235
  have l_236 := hls 4 2 1 3; rw [sg_4_2] at l_236
  have l_237 := hls 4 2 1 4; rw [sg_4_2] at l_237
  have l_238 := hls 4 2 2 3; rw [sg_4_2] at l_238
  have l_239 := hls 4 2 2 4; rw [sg_4_2] at l_239
  have l_240 := hls 4 2 3 0; rw [sg_4_2] at l_240
  have l_241 := hls 4 2 3 1; rw [sg_4_2] at l_241
  have l_242 := hls 4 2 3 2; rw [sg_4_2] at l_242
  have l_243 := hls 4 2 4 0; rw [sg_4_2] at l_243
  have l_244 := hls 4 2 4 1; rw [sg_4_2] at l_244
  have l_245 := hls 4 2 4 2; rw [sg_4_2] at l_245
  have l_246 := hls 4 3 0 0; rw [sg_4_3] at l_246
  have l_247 := hls 4 3 0 1; rw [sg_4_3] at l_247
  have l_248 := hls 4 3 0 2; rw [sg_4_3] at l_248
  have l_249 := hls 4 3 1 0; rw [sg_4_3] at l_249
  have l_250 := hls 4 3 1 1; rw [sg_4_3] at l_250
  have l_251 := hls 4 3 1 2; rw [sg_4_3] at l_251
  have l_252 := hls 4 3 2 0; rw [sg_4_3] at l_252
  have l_253 := hls 4 3 2 1; rw [sg_4_3] at l_253
  have l_254 := hls 4 3 2 2; rw [sg_4_3] at l_254
  have l_255 := hls 4 3 3 3; rw [sg_4_3] at l_255
  have l_256 := hls 4 3 3 4; rw [sg_4_3] at l_256
  have l_257 := hls 4 3 4 3; rw [sg_4_3] at l_257
  have l_258 := hls 4 3 4 4; rw [sg_4_3] at l_258
  have l_259 := hls 4 4 0 0; rw [sg_4_4] at l_259
  have l_260 := hls 4 4 0 1; rw [sg_4_4] at l_260
  have l_261 := hls 4 4 0 2; rw [sg_4_4] at l_261
  have l_262 := hls 4 4 1 0; rw [sg_4_4] at l_262
  have l_263 := hls 4 4 1 1; rw [sg_4_4] at l_263
  have l_264 := hls 4 4 1 2; rw [sg_4_4] at l_264
  have l_265 := hls 4 4 2 0; rw [sg_4_4] at l_265
  have l_266 := hls 4 4 2 1; rw [sg_4_4] at l_266
  have l_267 := hls 4 4 2 2; rw [sg_4_4] at l_267
  have l_268 := hls 4 4 3 3; rw [sg_4_4] at l_268
  have l_269 := hls 4 4 3 4; rw [sg_4_4] at l_269
  simp only [Fin.sum_univ_five, z_0_0_3, z_0_0_4, z_0_1_3, z_0_1_4, z_0_2_3, z_0_2_4, z_0_3_0, z_0_3_1, z_0_3_2, z_0_4_0, z_0_4_1, z_0_4_2, v_1_0_0, v_1_0_1, v_1_0_2, z_1_0_3, z_1_0_4, z_1_1_3, z_1_1_4, z_1_2_3, z_1_2_4, z_1_3_0, z_1_3_1, z_1_3_2, z_1_4_0, z_1_4_1, z_1_4_2, v_2_0_0, v_2_0_1, v_2_0_2, z_2_0_3, z_2_0_4, v_2_1_0, v_2_1_1, v_2_1_2, z_2_1_3, z_2_1_4, z_2_2_3, z_2_2_4, z_2_3_0, z_2_3_1, z_2_3_2, z_2_4_0, z_2_4_1, z_2_4_2, z_3_0_0, z_3_0_1, z_3_0_2, v_3_0_3, v_3_0_4, z_3_1_0, z_3_1_1, z_3_1_2, v_3_1_3, v_3_1_4, z_3_2_0, z_3_2_1, z_3_2_2, v_3_2_3, v_3_2_4, v_3_3_0, v_3_3_1, v_3_3_2, z_3_3_3, z_3_3_4, z_3_4_3, z_3_4_4, z_4_0_0, z_4_0_1, z_4_0_2, v_4_0_3, v_4_0_4, z_4_1_0, z_4_1_1, z_4_1_2, v_4_1_3, v_4_1_4, z_4_2_0, z_4_2_1, z_4_2_2, v_4_2_3, v_4_2_4, v_4_3_0, v_4_3_1, v_4_3_2, z_4_3_3, z_4_3_4, v_4_4_0, v_4_4_1, v_4_4_2, z_4_4_3, z_4_4_4] at l_0 l_1 l_2 l_3 l_4 l_5 l_6 l_7 l_8 l_9 l_10 l_11 l_12 l_13 l_14 l_15 l_16 l_17 l_18 l_19 l_20 l_21 l_22 l_23 l_24 l_25 l_26 l_27 l_28 l_29 l_30 l_31 l_32 l_33 l_34 l_35 l_36 l_37 l_38 l_39 l_40 l_41 l_42 l_43 l_44 l_45 l_46 l_47 l_48 l_49 l_50 l_51 l_52 l_53 l_54 l_55 l_56 l_57 l_58 l_59 l_60 l_61 l_62 l_63 l_64 l_65 l_66 l_67 l_68 l_69 l_70 l_71 l_72 l_73 l_74 l_75 l_76 l_77 l_78 l_79 l_80 l_81 l_82 l_83 l_84 l_85 l_86 l_87 l_88 l_89 l_90 l_91 l_92 l_93 l_94 l_95 l_96 l_97 l_98 l_99 l_100 l_101 l_102 l_103 l_104 l_105 l_106 l_107 l_108 l_109 l_110 l_111 l_112 l_113 l_114 l_115 l_116 l_117 l_118 l_119 l_120 l_121 l_122 l_123 l_124 l_125 l_126 l_127 l_128 l_129 l_130 l_131 l_132 l_133 l_134 l_135 l_136 l_137 l_138 l_139 l_140 l_141 l_142 l_143 l_144 l_145 l_146 l_147 l_148 l_149 l_150 l_151 l_152 l_153 l_154 l_155 l_156 l_157 l_158 l_159 l_160 l_161 l_162 l_163 l_164 l_165 l_166 l_167 l_168 l_169 l_170 l_171 l_172 l_173 l_174 l_175 l_176 l_177 l_178 l_179 l_180 l_181 l_182 l_183 l_184 l_185 l_186 l_187 l_188 l_189 l_190 l_191 l_192 l_193 l_194 l_195 l_196 l_197 l_198 l_199 l_200 l_201 l_202 l_203 l_204 l_205 l_206 l_207 l_208 l_209 l_210 l_211 l_212 l_213 l_214 l_215 l_216 l_217 l_218 l_219 l_220 l_221 l_222 l_223 l_224 l_225 l_226 l_227 l_228 l_229 l_230 l_231 l_232 l_233 l_234 l_235 l_236 l_237 l_238 l_239 l_240 l_241 l_242 l_243 l_244 l_245 l_246 l_247 l_248 l_249 l_250 l_251 l_252 l_253 l_254 l_255 l_256 l_257 l_258 l_259 l_260 l_261 l_262 l_263 l_264 l_265 l_266 l_267 l_268 l_269
  grind

end OMA.P_arxiv_2610_12489

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12489.main :=
  OMA.P_arxiv_2610_12489.main_proof
