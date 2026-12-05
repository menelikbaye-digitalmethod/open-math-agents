import OMAStatements.S_mo_196474
import Mathlib

namespace OMA.S_mo_196474

variable {p : ℕ} [Fact p.Prime]

lemma pne : ((p : ℚ_[p])) ≠ 0 := by
  have := (Fact.out : p.Prime).ne_zero
  exact_mod_cast this

lemma ppos : (0 : ℝ) < p := by
  have := (Fact.out : p.Prime).pos
  exact_mod_cast this

lemma smul_eq' (r : ℤ_[p]) (q : ℚ_[p]) : r • q = (r : ℚ_[p]) * q := by
  rw [Algebra.smul_def, PadicInt.algebraMap_apply]

noncomputable def phi (a : ℤ_[p]) : (Fin 4 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 4 → ℚ_[p]) where
  toFun c := ![(c 0 : ℚ_[p]) / p, (c 1 : ℚ_[p]) / p,
    (c 0 : ℚ_[p]) / p + (c 1 : ℚ_[p]) / p + (c 2 : ℚ_[p]),
    (c 0 : ℚ_[p]) / p + (a : ℚ_[p]) * (c 1 : ℚ_[p]) / p + (c 3 : ℚ_[p])]
  map_add' c d := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' r c := by
    funext i
    fin_cases i <;> simp [smul_eq'] <;> ring

noncomputable def LL (a : ℤ_[p]) : Lattice p 4 := LinearMap.range (phi a)

lemma na {x y : ℚ_[p]} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  le_trans (Padic.nonarchimedean x y) (max_le hx hy)

lemma na' {x y : ℚ_[p]} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by
  rw [sub_eq_add_neg]; exact na hx (by rwa [norm_neg])

lemma norm_div_p (x : ℚ_[p]) : ‖x / p‖ = ‖x‖ * p := by
  rw [norm_div, Padic.norm_p, div_inv_eq_mul]

lemma memLL (a : ℤ_[p]) (x : Fin 4 → ℚ_[p]) : x ∈ LL a ↔
    (‖x 0‖ ≤ p ∧ ‖x 1‖ ≤ p ∧ ‖x 2 - x 0 - x 1‖ ≤ 1 ∧ ‖x 3 - x 0 - a * x 1‖ ≤ 1) := by
  constructor
  · rintro ⟨c, rfl⟩
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [norm_div_p]
      have := PadicInt.norm_le_one (c 0)
      rw [PadicInt.norm_def] at this
      nlinarith [ppos (p := p)]
    · rw [norm_div_p]
      have := PadicInt.norm_le_one (c 1)
      rw [PadicInt.norm_def] at this
      nlinarith [ppos (p := p)]
    · have : (c 0 : ℚ_[p]) / p + (c 1 : ℚ_[p]) / p + (c 2 : ℚ_[p]) - (c 0 : ℚ_[p]) / p -
          (c 1 : ℚ_[p]) / p = c 2 := by ring
      rw [this]; exact PadicInt.norm_le_one (c 2)
    · have : (c 0 : ℚ_[p]) / p + (a : ℚ_[p]) * (c 1 : ℚ_[p]) / p + (c 3 : ℚ_[p]) -
          (c 0 : ℚ_[p]) / p - a * ((c 1 : ℚ_[p]) / p) = c 3 := by ring
      rw [this]; exact PadicInt.norm_le_one (c 3)
  · rintro ⟨h0, h1, h2, h3⟩
    have hP := pne (p := p)
    have k0 : ‖(p : ℚ_[p]) * x 0‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p]
      rw [inv_mul_le_iff₀ ppos]; simpa using h0
    have k1 : ‖(p : ℚ_[p]) * x 1‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p]
      rw [inv_mul_le_iff₀ ppos]; simpa using h1
    refine ⟨![⟨_, k0⟩, ⟨_, k1⟩, ⟨_, h2⟩, ⟨_, h3⟩], ?_⟩
    funext i
    fin_cases i <;> simp [phi] <;> field_simp <;> ring

lemma fullLL (a : ℤ_[p]) : Full (LL a) := by
  refine ⟨by unfold LL; infer_instance, ?_⟩
  rw [eq_top_iff]
  have hb : ∀ i : Fin 4, Pi.single i 1 ∈ Submodule.span ℚ_[p] ((LL a : Set (Fin 4 → ℚ_[p]))) := by
    intro i
    apply Submodule.subset_span
    show Pi.single i (1 : ℚ_[p]) ∈ LL a
    rw [memLL]
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have ha : ‖(a : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one a
    fin_cases i <;> simp [Pi.single_apply] <;> norm_num [h1, ha, (Fact.out : p.Prime).one_lt.le, PadicInt.norm_le_one]
  intro x _
  have : x = ∑ i, x i • Pi.single i (1 : ℚ_[p]) := by
    funext j; simp [Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hb i))

lemma rel_inv {a b : ℤ_[p]} (u : Fin 4 → ℚ_[p]ˣ) (h : Related u (LL a) (LL b)) :
    Related (fun i => (u i)⁻¹) (LL b) (LL a) := by
  intro x
  rw [h]
  have : (fun i => (u i : ℚ_[p]) * (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * x i) = x := by
    funext i; simp
  simp only [← mul_assoc, this]

lemma nec {a b : ℤ_[p]} (u : Fin 4 → ℚ_[p]ˣ) (h : Related u (LL a) (LL b)) :
    ‖(u 0 : ℚ_[p])‖ ≤ 1 ∧ ‖(u 1 : ℚ_[p])‖ ≤ 1 ∧ ‖(u 2 : ℚ_[p]) - u 0‖ ≤ (p : ℝ)⁻¹ ∧
    ‖(u 3 : ℚ_[p]) - u 0‖ ≤ (p : ℝ)⁻¹ ∧ ‖(u 2 : ℚ_[p]) - u 1‖ ≤ (p : ℝ)⁻¹ ∧
    ‖(a : ℚ_[p]) * u 3 - b * u 1‖ ≤ (p : ℝ)⁻¹ := by
  have hP := pne (p := p)
  have pp := ppos (p := p)
  have hx1 : (![1 / p, 0, 1 / p, 1 / p] : Fin 4 → ℚ_[p]) ∈ LL a := ⟨Pi.single 0 1, by
    funext i; fin_cases i <;> simp [phi]⟩
  have hx2 : (![0, 1 / p, 1 / p, a / p] : Fin 4 → ℚ_[p]) ∈ LL a := ⟨Pi.single 1 1, by
    funext i; fin_cases i <;> simp [phi]⟩
  have y1 := (h _).mp hx1
  have y2 := (h _).mp hx2
  rw [memLL] at y1 y2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
    mul_zero, sub_zero] at y1 y2
  obtain ⟨a0, -, a2, a3⟩ := y1
  obtain ⟨-, b1, b2, b3⟩ := y2
  have e1 : ∀ z : ℚ_[p], z * (1 / p) = z / p := fun z => by ring
  simp only [e1, zero_sub] at a0 a2 a3 b1 b2 b3
  have f : ∀ z : ℚ_[p], ‖z / p‖ ≤ 1 → ‖z‖ ≤ (p : ℝ)⁻¹ := fun z hz => by
    rw [norm_div_p] at hz
    calc ‖z‖ = (‖z‖ * p) * (p : ℝ)⁻¹ := by field_simp
      _ ≤ 1 * (p : ℝ)⁻¹ := by gcongr
      _ = (p : ℝ)⁻¹ := one_mul _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_div_p] at a0; nlinarith
  · rw [norm_div_p] at b1; nlinarith
  · apply f; rw [sub_div]; exact a2
  · apply f; rw [sub_div]; exact a3
  · apply f; rw [sub_div]; exact b2
  · apply f
    have e : ((a : ℚ_[p]) * u 3 - b * u 1) / p = u 3 * (a / p) - b * (u 1 / p) := by ring
    rw [e]; exact b3


lemma bnd {d x : ℚ_[p]} (hd : ‖d‖ ≤ (p : ℝ)⁻¹) (hx : ‖x‖ ≤ p) : ‖d * x‖ ≤ 1 := by
  have pp := ppos (p := p)
  rw [norm_mul]
  calc ‖d‖ * ‖x‖ ≤ (p : ℝ)⁻¹ * p := mul_le_mul hd hx (norm_nonneg _) (inv_nonneg.mpr pp.le)
    _ = 1 := inv_mul_cancel₀ pp.ne'

def Q (u : Fin 4 → ℚ_[p]ˣ) : Prop :=
  ‖(u 0 : ℚ_[p])‖ = 1 ∧ ‖(u 1 : ℚ_[p])‖ = 1 ∧ ‖(u 2 : ℚ_[p])‖ = 1 ∧ ‖(u 3 : ℚ_[p])‖ = 1 ∧
    ‖(u 2 : ℚ_[p]) - u 0‖ ≤ (p : ℝ)⁻¹ ∧ ‖(u 3 : ℚ_[p]) - u 0‖ ≤ (p : ℝ)⁻¹ ∧
    ‖(u 2 : ℚ_[p]) - u 1‖ ≤ (p : ℝ)⁻¹

lemma Qsuff (a : ℤ_[p]) (u : Fin 4 → ℚ_[p]ˣ) (hQ : Q u) (x : Fin 4 → ℚ_[p]) (hx : x ∈ LL a) :
    (fun i => (u i : ℚ_[p]) * x i) ∈ LL a := by
  obtain ⟨h0, h1, h2, h3, d20, d30, d21⟩ := hQ
  rw [memLL] at hx ⊢
  obtain ⟨x0, x1, x2, x3⟩ := hx
  have ha : ‖(a : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one a
  have d31 : ‖(u 3 : ℚ_[p]) - u 1‖ ≤ (p : ℝ)⁻¹ := by
    have e : (u 3 : ℚ_[p]) - u 1 = ((u 3 : ℚ_[p]) - u 0) - ((u 2 : ℚ_[p]) - u 0) +
        ((u 2 : ℚ_[p]) - u 1) := by ring
    rw [e]; exact na (na' d30 d20) d21
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_mul, h0, one_mul]; exact x0
  · rw [norm_mul, h1, one_mul]; exact x1
  · have e : (u 2 : ℚ_[p]) * x 2 - u 0 * x 0 - u 1 * x 1 =
        u 2 * (x 2 - x 0 - x 1) + (((u 2 : ℚ_[p]) - u 0) * x 0 + ((u 2 : ℚ_[p]) - u 1) * x 1) := by
      ring
    rw [e]
    refine na ?_ (na (bnd d20 x0) (bnd d21 x1))
    rw [norm_mul, h2, one_mul]; exact x2
  · have e : (u 3 : ℚ_[p]) * x 3 - u 0 * x 0 - a * (u 1 * x 1) =
        u 3 * (x 3 - x 0 - a * x 1) + (((u 3 : ℚ_[p]) - u 0) * x 0 +
          a * (((u 3 : ℚ_[p]) - u 1) * x 1)) := by
      ring
    rw [e]
    refine na ?_ (na (bnd d30 x0) ?_)
    · rw [norm_mul, h3, one_mul]; exact x3
    · rw [norm_mul]
      calc ‖(a : ℚ_[p])‖ * ‖((u 3 : ℚ_[p]) - u 1) * x 1‖ ≤ 1 * 1 :=
            mul_le_mul ha (bnd d31 x1) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

lemma Qinv (u : Fin 4 → ℚ_[p]ˣ) (hQ : Q u) : Q (fun i => (u i)⁻¹) := by
  obtain ⟨h0, h1, h2, h3, d20, d30, d21⟩ := hQ
  have key : ∀ i j : Fin 4, ‖(u i : ℚ_[p])‖ = 1 → ‖(u j : ℚ_[p])‖ = 1 →
      ‖(((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) - (((u j)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = ‖(u i : ℚ_[p]) - u j‖ := by
    intro i j hi hj
    have hi0 : (u i : ℚ_[p]) ≠ 0 := Units.ne_zero _
    have hj0 : (u j : ℚ_[p]) ≠ 0 := Units.ne_zero _
    have e : (((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) - (((u j)⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) =
        ((u j : ℚ_[p]) - u i) * ((u i : ℚ_[p])⁻¹ * (u j : ℚ_[p])⁻¹) := by
      rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]; field_simp
    rw [e, norm_mul, norm_mul, norm_inv, norm_inv, hi, hj, norm_sub_rev]; simp
  have nn : ∀ i : Fin 4, ‖(u i : ℚ_[p])‖ = 1 → ‖(((u i)⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    intro i hi; rw [Units.val_inv_eq_inv_val, norm_inv, hi, inv_one]
  exact ⟨nn 0 h0, nn 1 h1, nn 2 h2, nn 3 h3, by rw [key 2 0 h2 h0]; exact d20,
    by rw [key 3 0 h3 h0]; exact d30, by rw [key 2 1 h2 h1]; exact d21⟩

lemma allnorm {a b : ℤ_[p]} (u : Fin 4 → ℚ_[p]ˣ) (h : Related u (LL a) (LL b)) :
    ‖(u 0 : ℚ_[p])‖ ≤ 1 ∧ ‖(u 1 : ℚ_[p])‖ ≤ 1 ∧ ‖(u 2 : ℚ_[p])‖ ≤ 1 ∧ ‖(u 3 : ℚ_[p])‖ ≤ 1 := by
  obtain ⟨h0, h1, d20, d30, -, -⟩ := nec u h
  have pi1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨h0, h1, ?_, ?_⟩
  · have e : (u 2 : ℚ_[p]) = ((u 2 : ℚ_[p]) - u 0) + u 0 := by ring
    rw [e]; exact na (d20.trans pi1) h0
  · have e : (u 3 : ℚ_[p]) = ((u 3 : ℚ_[p]) - u 0) + u 0 := by ring
    rw [e]; exact na (d30.trans pi1) h0

lemma eq_one_of {z : ℚ_[p]ˣ} (h1 : ‖(z : ℚ_[p])‖ ≤ 1) (h2 : ‖(((z⁻¹ : ℚ_[p]ˣ)) : ℚ_[p])‖ ≤ 1) :
    ‖(z : ℚ_[p])‖ = 1 := by
  rw [Units.val_inv_eq_inv_val, norm_inv] at h2
  have hpos : 0 < ‖(z : ℚ_[p])‖ := norm_pos_iff.mpr (Units.ne_zero z)
  have : 1 ≤ ‖(z : ℚ_[p])‖ := by
    by_contra hc
    have := one_lt_inv₀ hpos |>.mpr (lt_of_not_ge hc)
    linarith
  linarith

lemma stab (a : ℤ_[p]) (u : Fin 4 → ℚ_[p]ˣ) : Related u (LL a) (LL a) ↔ Q u := by
  constructor
  · intro h
    obtain ⟨-, -, d20, d30, d21, -⟩ := nec u h
    obtain ⟨n0, n1, n2, n3⟩ := allnorm u h
    obtain ⟨m0, m1, m2, m3⟩ := allnorm _ (rel_inv u h)
    exact ⟨eq_one_of n0 m0, eq_one_of n1 m1, eq_one_of n2 m2, eq_one_of n3 m3, d20, d30, d21⟩
  · intro hQ x
    constructor
    · exact Qsuff a u hQ x
    · intro hx
      have := Qsuff a _ (Qinv u hQ) _ hx
      have e : (fun i => ((((u i)⁻¹ : ℚ_[p]ˣ)) : ℚ_[p]) * ((u i : ℚ_[p]) * x i)) = x := by
        funext i; rw [← mul_assoc, Units.inv_mul, one_mul]
      rwa [e] at this

end OMA.S_mo_196474

open OMA.S_mo_196474 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  intro h
  obtain ⟨u, hu⟩ := h 3 (by norm_num) 4 (LL 0) (LL 1) (fullLL 0) (fullLL 1)
    (fun u => (stab 0 u).trans (stab 1 u).symm)
  obtain ⟨-, -, -, -, -, hb⟩ := nec u hu
  obtain ⟨-, m1, -, -⟩ := allnorm _ (rel_inv u hu)
  have n1 := eq_one_of (allnorm u hu).2.1 m1
  simp only [PadicInt.coe_zero, PadicInt.coe_one, zero_mul, one_mul, zero_sub, norm_neg] at hb
  rw [n1] at hb
  norm_num at hb
