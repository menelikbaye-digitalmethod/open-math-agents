import OMAStatements.S_mo_503265
import Mathlib

-- Disproof: in S_4 take f the indicator of {(2 3), (0 1 2), (0 2 1)}, rho_1 the sign and rho_2 the
-- standard representation as symmetries of a regular tetrahedron; the trace equals -7 / 24^6.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_503265
open OMA.S_mo_503265 Matrix

/-- Vertices of a regular tetrahedron centred at the origin, as integer vectors. -/
def v : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

lemma v_inner (i k : Fin 4) : ∑ c, v i c * v k c = 4 * (if i = k then 1 else 0) - 1 := by
  fin_cases i <;> fin_cases k <;> simp [v, Fin.sum_univ_three]

lemma v_sum (b : Fin 3) : ∑ j, v j b = 0 := by
  fin_cases b <;> simp [v, Fin.sum_univ_four]

lemma v_outer (a b : Fin 3) : ∑ i, v i a * v i b = if a = b then 4 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [v, Fin.sum_univ_four]

/-- Four times the matrix of `σ` in the standard representation: the linear map sending
vertex `v i` to vertex `v (σ i)`. -/
def stdZ (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun a b => ∑ i, v (σ i) a * v i b

lemma stdZ_mul (σ τ : Equiv.Perm (Fin 4)) (a b : Fin 3) :
    ∑ c, stdZ σ a c * stdZ τ c b = 4 * stdZ (σ * τ) a b := by
  have h1 : ∀ c, stdZ σ a c * stdZ τ c b =
      ∑ i, ∑ j, v (σ i) a * v j b * (v i c * v (τ j) c) := by
    intro c
    simp only [stdZ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [h1]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (γ := Fin 3), ← Finset.mul_sum, v_inner]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero]
  have h2 : ∑ i, ∑ j, v (σ i) a * v j b = 0 := by
    simp [← Finset.mul_sum, v_sum]
  rw [h2, sub_zero]
  rw [Finset.sum_comm]
  simp only [stdZ, Equiv.Perm.coe_mul, Function.comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (τ j)]
  · simp; ring
  · intro i _ hi; simp [hi]
  · simp


/-- The 3-dimensional standard representation of `S_4` (symmetries of the tetrahedron). -/
noncomputable def std (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => (stdZ σ a b : ℂ) / 4

lemma std_mul (σ τ : Equiv.Perm (Fin 4)) : std (σ * τ) = std σ * std τ := by
  ext a b
  have h := stdZ_mul σ τ a b
  have h' : (∑ c, (stdZ σ a c : ℂ) * (stdZ τ c b : ℂ)) = 4 * (stdZ (σ * τ) a b : ℂ) := by
    exact_mod_cast h
  simp only [std, Matrix.mul_apply]
  rw [show (∑ c, (stdZ σ a c : ℂ) / 4 * ((stdZ τ c b : ℂ) / 4)) =
      (∑ c, (stdZ σ a c : ℂ) * (stdZ τ c b : ℂ)) / 16 by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => ?_; ring, h']
  ring

lemma stdZ_transpose (σ : Equiv.Perm (Fin 4)) (a b : Fin 3) : stdZ σ b a = stdZ σ⁻¹ a b := by
  simp only [stdZ]
  rw [← Equiv.sum_comp σ (fun i => v (σ⁻¹ i) a * v i b)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

lemma std_one : std 1 = 1 := by
  ext a b
  simp only [std, stdZ, Equiv.Perm.coe_one, id, v_outer]
  by_cases h : a = b <;> simp [h, Matrix.one_apply]

lemma std_star (σ : Equiv.Perm (Fin 4)) : star (std σ) = std σ⁻¹ := by
  ext a b
  simp only [Matrix.star_apply, std]
  rw [← stdZ_transpose]
  simp

lemma std_rep : IsUnitaryRep std := by
  refine ⟨std_mul, fun x => ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, std_star, ← std_mul, mul_inv_cancel, std_one]

/-- The sign representation of `S_4` as `1 × 1` matrices. -/
noncomputable def sgnR (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)

lemma sgnR_rep : IsUnitaryRep sgnR := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · ext i j
    simp [sgnR, Matrix.mul_apply, Equiv.Perm.sign_mul]
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have h : ((Equiv.Perm.sign x : ℤ) : ℂ) * ((Equiv.Perm.sign x : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    fin_cases i; fin_cases j
    simp [sgnR, Matrix.mul_apply, Matrix.star_apply, h]


def d1 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
def d2 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
def d3 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
def cyc : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

lemma std_d1 : std d1 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, d1, v, Fin.sum_univ_four]
lemma std_d2 : std d2 = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, d2, v, Fin.sum_univ_four]
lemma std_d3 : std d3 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, d3, v, Fin.sum_univ_four]
lemma std_cyc : std cyc = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, cyc, v, Fin.sum_univ_four]

lemma proj_mem {W : Submodule ℂ (Fin 3 → ℂ)} (hW : ∀ x, ∀ w ∈ W, std x *ᵥ w ∈ W)
    {u : Fin 3 → ℂ} (hu : u ∈ W) (j : Fin 3) : u j • (Pi.single j (1 : ℂ) : Fin 3 → ℂ) ∈ W := by
  have key : ∀ D : Equiv.Perm (Fin 4), (2 : ℂ)⁻¹ • (u + std D *ᵥ u) ∈ W :=
    fun D => W.smul_mem _ (W.add_mem hu (hW D u hu))
  fin_cases j
  · convert key d1 using 1
    rw [std_d1]; funext i; fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    ring
  · convert key d2 using 1
    rw [std_d2]; funext i; fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    ring
  · convert key d3 using 1
    rw [std_d3]; funext i; fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    ring

lemma cyc_mulVec (u : Fin 3 → ℂ) : std cyc *ᵥ u = ![u 2, u 0, u 1] := by
  rw [std_cyc]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma std_irr : IsIrrUnitaryRep std := by
  refine ⟨std_rep, by norm_num, fun W hW => ?_⟩
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hC : ∀ u ∈ W, (![u 2, u 0, u 1] : Fin 3 → ℂ) ∈ W := fun u hu => by
    rw [← cyc_mulVec]; exact hW _ _ hu
  have w1 := hC w hw
  have w2 := hC _ w1
  have hall : ∀ j k, w k • (Pi.single j (1 : ℂ) : Fin 3 → ℂ) ∈ W := by
    intro j k
    fin_cases j <;> fin_cases k
    · simpa using proj_mem hW hw 0
    · simpa using proj_mem hW w2 0
    · simpa using proj_mem hW w1 0
    · simpa using proj_mem hW w1 1
    · simpa using proj_mem hW hw 1
    · simpa using proj_mem hW w2 1
    · simpa using proj_mem hW w2 2
    · simpa using proj_mem hW w1 2
    · simpa using proj_mem hW hw 2
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  have he : ∀ j, (Pi.single j (1 : ℂ) : Fin 3 → ℂ) ∈ W := fun j => by
    have := W.smul_mem (w k)⁻¹ (hall j k)
    rwa [smul_smul, inv_mul_cancel₀ hk, one_smul] at this
  rw [Submodule.eq_top_iff']
  intro u
  rw [pi_eq_sum_univ u]
  refine W.sum_mem fun i _ => W.smul_mem _ ?_
  convert he i using 1
  funext j; simp [Pi.single_apply, eq_comm]

lemma sgnR_irr : IsIrrUnitaryRep sgnR := by
  refine ⟨sgnR_rep, by norm_num, fun W _ => ?_⟩
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have h0 : w 0 ≠ 0 := fun h => hw0 (funext fun i => by fin_cases i; exact h)
  rw [Submodule.eq_top_iff']
  intro u
  convert W.smul_mem (u 0 / w 0) hw using 1
  funext i; fin_cases i; simp [div_mul_cancel₀ _ h0]


/-- The transposition `(2 3)`. -/
def pa : Equiv.Perm (Fin 4) := ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
/-- The 3-cycle `0 -> 1 -> 2 -> 0`. -/
def pb : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
/-- The 3-cycle `0 -> 2 -> 1 -> 0`, inverse of `pb`. -/
def pc : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩

def supp : Finset (Equiv.Perm (Fin 4)) := {pa, pb, pc}

/-- The witness: the indicator of `{pa, pb, pc}`, closed under inversion. -/
noncomputable def wf (x : Equiv.Perm (Fin 4)) : ℂ := if x ∈ supp then 1 else 0

lemma wf_bool (x : Equiv.Perm (Fin 4)) : wf x = 0 ∨ wf x = 1 := by
  unfold wf; split_ifs <;> simp

lemma pa_inv : pa⁻¹ = pa := Equiv.ext fun i => by fin_cases i <;> rfl
lemma pb_inv : pb⁻¹ = pc := Equiv.ext fun i => by fin_cases i <;> rfl
lemma pc_inv : pc⁻¹ = pb := Equiv.ext fun i => by fin_cases i <;> rfl

lemma wf_inv (x : Equiv.Perm (Fin 4)) : wf x⁻¹ = wf x := by
  have : x⁻¹ ∈ supp ↔ x ∈ supp := by
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, inv_eq_iff_eq_inv, pa_inv, pb_inv,
      pc_inv]
    tauto
  unfold wf; simp only [this]

lemma card_perm4 : (Fintype.card (Equiv.Perm (Fin 4)) : ℂ) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]

lemma fhat_eq {ι : Type*} [Fintype ι] (σ : Equiv.Perm (Fin 4) → Matrix ι ι ℂ) :
    fhat wf σ = (24 : ℂ)⁻¹ • ((σ pa)ᴴ + (σ pb)ᴴ + (σ pc)ᴴ) := by
  unfold fhat
  rw [card_perm4]
  congr 1
  simp only [wf, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, supp, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), add_assoc]

lemma sign_pa : Equiv.Perm.sign pa = -1 := by decide
lemma sign_pb : Equiv.Perm.sign pb = 1 := by decide
lemma sign_pc : Equiv.Perm.sign pc = 1 := by decide

lemma std_pa : std pa = !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, pa, v, Fin.sum_univ_four]
lemma std_pb : std pb = !![0, 1, 0; 0, 0, -1; -1, 0, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, pb, v, Fin.sum_univ_four]
lemma std_pc : std pc = !![0, 0, -1; 1, 0, 0; 0, -1, 0] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, pc, v, Fin.sum_univ_four]


lemma A1_eq : fhat wf sgnR = !![(24 : ℂ)⁻¹] := by
  rw [fhat_eq]; ext i j; fin_cases i; fin_cases j
  simp [sgnR, sign_pa, sign_pb, sign_pc]

lemma A2_eq : fhat wf std = (24 : ℂ)⁻¹ • !![1, 1, -1; 1, 0, 0; -1, 0, 0] := by
  rw [fhat_eq, std_pa, std_pb, std_pc]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

lemma B_eq : fhat wf (fun x => Matrix.kronecker (sgnR x) (std x)) =
    Matrix.kronecker !![(1 : ℂ)] ((24 : ℂ)⁻¹ • !![-1, 1, -1; 1, 0, -2; -1, -2, 0]) := by
  rw [fhat_eq]
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1; fin_cases j1
  fin_cases i2 <;> fin_cases j2 <;>
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, sgnR, sign_pa,
      sign_pb, sign_pc, std_pa, std_pb, std_pc] <;> norm_num

lemma key : ((Matrix.kronecker (fhat wf sgnR) (fhat wf std) *
    fhat wf (fun x => Matrix.kronecker (sgnR x) (std x))) ^ 2).trace = -7 / 191102976 := by
  rw [A1_eq, A2_eq, B_eq]
  unfold Matrix.kronecker
  rw [← Matrix.mul_kronecker_mul, sq, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]
  simp [Matrix.trace, Fin.sum_univ_three]
  norm_num

theorem solution : ¬ (∀ (n : ℕ) (f : Equiv.Perm (Fin n) → ℂ),
    (∀ x, f x = 0 ∨ f x = 1) → (∀ x, f x⁻¹ = f x) →
    ∀ (d₁ d₂ : ℕ) (ρ₁ : Equiv.Perm (Fin n) → Matrix (Fin d₁) (Fin d₁) ℂ)
      (ρ₂ : Equiv.Perm (Fin n) → Matrix (Fin d₂) (Fin d₂) ℂ),
      IsIrrUnitaryRep ρ₁ → IsIrrUnitaryRep ρ₂ →
      0 ≤ ((Matrix.kronecker (fhat f ρ₁) (fhat f ρ₂) *
        fhat f (fun x => Matrix.kronecker (ρ₁ x) (ρ₂ x))) ^ 2).trace.re) := by
  intro h
  have := h 4 wf wf_bool wf_inv 1 3 sgnR std sgnR_irr std_irr
  rw [key] at this
  norm_num at this

end OMA.P_mo_503265

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503265.main) := OMA.P_mo_503265.solution
