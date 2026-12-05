import OMAStatements.S_mo_393013
import Mathlib

-- Positive answer: in such a basis every e other than 1 satisfies e * e = -1, distinct ones
-- anticommute, so a fourth one would be a multiple of e2 * e1; dimension 2 is commutative.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_393013
open OMA.S_mo_393013 Matrix

section Aux
variable {A : Type} [Ring A] [Algebra ℚ A] {n : ℕ} (b : Module.Basis (Fin n) ℚ A)

/-- The dot product of coordinate vectors in the basis `b`. -/
noncomputable def ip (x y : A) : ℚ := ⇑(b.repr x) ⬝ᵥ ⇑(b.repr y)

lemma ip_comm (x y : A) : ip b x y = ip b y x := dotProduct_comm _ _

lemma ip_add_left (x y z : A) : ip b (x + y) z = ip b x z + ip b y z := by
  simp [ip, add_dotProduct]

lemma ip_sub_left (x y z : A) : ip b (x - y) z = ip b x z - ip b y z := by
  simp [ip, sub_dotProduct]

lemma ip_smul_left (c : ℚ) (x z : A) : ip b (c • x) z = c * ip b x z := by
  simp [ip, smul_dotProduct]

lemma ip_neg_left (x z : A) : ip b (-x) z = -ip b x z := by
  simp [ip, neg_dotProduct]

lemma ip_add_right (x y z : A) : ip b x (y + z) = ip b x y + ip b x z := by
  rw [ip_comm, ip_add_left, ip_comm b y, ip_comm b z]

lemma ip_sub_right (x y z : A) : ip b x (y - z) = ip b x y - ip b x z := by
  rw [ip_comm, ip_sub_left, ip_comm b y, ip_comm b z]

lemma ip_smul_right (c : ℚ) (x z : A) : ip b x (c • z) = c * ip b x z := by
  rw [ip_comm, ip_smul_left, ip_comm b z]

lemma ip_neg_right (x z : A) : ip b x (-z) = -ip b x z := by
  rw [ip_comm, ip_neg_left, ip_comm b z]

lemma ip_self_eq_zero {x : A} (h : ip b x x = 0) : x = 0 := by
  have h1 : ⇑(b.repr x) = 0 := dotProduct_self_eq_zero.mp h
  have h2 : b.repr x = 0 := by
    ext i
    simpa using congrFun h1 i
  exact b.repr.injective (h2.trans (map_zero _).symm)

lemma ip_basis_self (i : Fin n) : ip b (b i) (b i) = 1 := by
  simp [ip, Module.Basis.repr_self, Finsupp.single_eq_pi_single]

lemma ip_basis_ne {i j : Fin n} (h : i ≠ j) : ip b (b i) (b j) = 0 := by
  simp [ip, Module.Basis.repr_self, Finsupp.single_eq_pi_single, h]

lemma ip_basis_right (x : A) (i : Fin n) : ip b x (b i) = b.repr x i := by
  simp [ip, Module.Basis.repr_self, Finsupp.single_eq_pi_single, dotProduct_single]

lemma repr_mul (a x : A) : ⇑(b.repr (a * x)) = regMat b a *ᵥ ⇑(b.repr x) := by
  simp only [regMat]
  rw [LinearMap.toMatrix_mulVec_repr, LinearMap.mulLeft_apply]

/-- `a` acts skew-adjointly for `ip`. -/
def Sk (a : A) : Prop := ∀ x y : A, ip b (a * x) y = -ip b x (a * y)

/-- `a` acts self-adjointly for `ip`. -/
def Sy (a : A) : Prop := ∀ x y : A, ip b (a * x) y = ip b x (a * y)

lemma sk_of_mat {a : A} (h : (regMat b a).transpose = -regMat b a) : Sk b a := by
  intro x y
  simp only [ip, repr_mul]
  rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, neg_neg]

lemma sk_zero : Sk b (0 : A) := by
  intro x y
  simp [ip]

lemma sk_add {a c : A} (ha : Sk b a) (hc : Sk b c) : Sk b (a + c) := by
  intro x y
  rw [add_mul, add_mul, ip_add_left, ha, hc, ip_add_right]
  ring

lemma sk_smul (c : ℚ) {a : A} (ha : Sk b a) : Sk b (c • a) := by
  intro x y
  rw [smul_mul_assoc, smul_mul_assoc, ip_smul_left, ha, ip_smul_right]
  ring

lemma sk_of_coord {i₀ : Fin n} (h1 : b i₀ = 1) (hb : ∀ i, i ≠ i₀ → Sk b (b i)) {a : A}
    (ha : ip b a 1 = 0) : Sk b a := by
  have hc : b.repr a i₀ = 0 := by rw [← ip_basis_right, h1]; exact ha
  rw [← b.sum_repr a]
  refine Finset.sum_induction _ (Sk b) (fun x y hx hy => sk_add b hx hy) (sk_zero b) ?_
  intro i _
  by_cases hi : i = i₀
  · rw [hi, hc, zero_smul]
    exact sk_zero b
  · exact sk_smul b _ (hb i hi)

lemma sk_sy_zero {d : A} (hk : Sk b d) (hy : Sy b d) : d = 0 := by
  apply ip_self_eq_zero b
  have e1 := hk 1 d
  have e2 := hy 1 d
  rw [mul_one] at e1 e2
  linarith

lemma sy_sub_smul_one {a : A} (ha : Sy b a) (c : ℚ) : Sy b (a - c • 1) := by
  intro x y
  rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, ip_sub_left,
    ip_smul_left, ha, ip_sub_right, ip_smul_right]

lemma sy_scalar {i₀ : Fin n} (h1 : b i₀ = 1) (hb : ∀ i, i ≠ i₀ → Sk b (b i)) {a : A}
    (ha : Sy b a) : a = ip b a 1 • (1 : A) := by
  have h11 : ip b (1 : A) 1 = 1 := by rw [← h1]; exact ip_basis_self b i₀
  have hd : ip b (a - ip b a 1 • 1) 1 = 0 := by
    rw [ip_sub_left, ip_smul_left, h11, mul_one, sub_self]
  exact sub_eq_zero.mp (sk_sy_zero b (sk_of_coord b h1 hb hd) (sy_sub_smul_one b ha _))

lemma sy_anti {e f : A} (he : Sk b e) (hf : Sk b f) : Sy b (e * f + f * e) := by
  intro x y
  simp only [add_mul, mul_assoc]
  rw [ip_add_left, ip_add_right, he (f * x) y, hf x (e * y), hf (e * x) y, he x (f * y)]
  ring

lemma anti_eq {i₀ : Fin n} (h1 : b i₀ = 1) (hb : ∀ i, i ≠ i₀ → Sk b (b i)) {e f : A}
    (he : Sk b e) (hf : Sk b f) : e * f + f * e = (-(2 * ip b e f)) • (1 : A) := by
  have h := sy_scalar b h1 hb (sy_anti b he hf)
  have hc : ip b (e * f + f * e) 1 = -(2 * ip b e f) := by
    have k1 := he f 1
    have k2 := hf e 1
    rw [mul_one] at k1 k2
    rw [ip_add_left, k1, k2, ip_comm b f e]
    ring
  rw [hc] at h
  exact h

lemma sy_comm {e f : A} (he : Sk b e) (hf : Sk b f) (hc : f * e = e * f) : Sy b (e * f) := by
  intro x y
  rw [mul_assoc, he (f * x) y, hf x (e * y), ← mul_assoc f e y, hc, neg_neg]

lemma comm_scalar {i₀ : Fin n} (h1 : b i₀ = 1) (hb : ∀ i, i ≠ i₀ → Sk b (b i)) {e f : A}
    (he : Sk b e) (hf : Sk b f) (hc : f * e = e * f) : e * f = (-ip b e f) • (1 : A) := by
  have h := sy_scalar b h1 hb (sy_comm b he hf hc)
  have k1 := he f 1
  rw [mul_one, ip_comm b f e] at k1
  rw [k1] at h
  exact h

lemma sk_mul_anti {e f : A} (he : Sk b e) (hf : Sk b f) (hc : f * e = -(e * f)) :
    Sk b (e * f) := by
  intro x y
  rw [mul_assoc, he (f * x) y, hf x (e * y), ← mul_assoc f e y, hc, neg_mul, ip_neg_right]
  ring

lemma no_four {i₀ i j k l : Fin n} (h1 : b i₀ = 1) (hb : ∀ i, i ≠ i₀ → Sk b (b i))
    (hi : i ≠ i₀) (hj : j ≠ i₀) (hk : k ≠ i₀) (hl : l ≠ i₀)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    False := by
  have sq : ∀ m, m ≠ i₀ → b m * b m = -1 := by
    intro m hm
    rw [comm_scalar b h1 hb (hb m hm) (hb m hm) rfl, ip_basis_self, neg_one_smul]
  have anti : ∀ m m', m ≠ i₀ → m' ≠ i₀ → m ≠ m' → b m' * b m = -(b m * b m') := by
    intro m m' hm hm' hmm
    have h := anti_eq b h1 hb (hb m hm) (hb m' hm')
    rw [ip_basis_ne b hmm, mul_zero, neg_zero, zero_smul] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h
  have hg : Sk b (b i * b j) := sk_mul_anti b (hb i hi) (hb j hj) (anti i j hi hj hij)
  have hw : b j * b i * (b i * b j) = 1 := by
    calc b j * b i * (b i * b j) = b j * (b i * b i) * b j := by simp only [mul_assoc]
      _ = 1 := by rw [sq i hi, mul_neg_one, neg_mul, sq j hj, neg_neg]
  have key : ∀ m, m ≠ i₀ → i ≠ m → j ≠ m → ∃ s : ℚ, b m = s • (b j * b i) := by
    intro m hm him hjm
    have hcomm : b m * (b i * b j) = b i * b j * b m := by
      calc b m * (b i * b j) = b m * b i * b j := (mul_assoc _ _ _).symm
        _ = -(b i * b m) * b j := by rw [anti i m hi hm him]
        _ = -(b i * (b m * b j)) := by rw [neg_mul, mul_assoc]
        _ = -(b i * -(b j * b m)) := by rw [anti j m hj hm hjm]
        _ = b i * b j * b m := by rw [mul_neg, neg_neg, mul_assoc]
    have hgm := comm_scalar b h1 hb hg (hb m hm) hcomm
    refine ⟨-ip b (b i * b j) (b m), ?_⟩
    calc b m = b j * b i * (b i * b j) * b m := by rw [hw, one_mul]
      _ = b j * b i * (b i * b j * b m) := mul_assoc (b j * b i) (b i * b j) (b m)
      _ = b j * b i * ((-ip b (b i * b j) (b m)) • (1 : A)) := by rw [hgm]
      _ = (-ip b (b i * b j) (b m)) • (b j * b i) := by rw [mul_smul_comm, mul_one]
  obtain ⟨s, hs⟩ := key k hk hik hjk
  obtain ⟨t, ht⟩ := key l hl hil hjl
  have e1 := ip_basis_ne b hkl
  have e2 := ip_basis_self b k
  have e3 := ip_basis_self b l
  rw [hs, ht, ip_smul_left, ip_smul_right] at e1
  rw [hs, ip_smul_left, ip_smul_right] at e2
  rw [ht, ip_smul_left, ip_smul_right] at e3
  have : (s * (t * ip b (b j * b i) (b j * b i))) ^ 2
      = (s * (s * ip b (b j * b i) (b j * b i))) * (t * (t * ip b (b j * b i) (b j * b i))) := by
    ring
  rw [e1, e2, e3] at this
  norm_num at this

lemma fin2_other : ∀ i₀ : Fin 2, ∃ j : Fin 2, j ≠ i₀ ∧ ∀ k : Fin 2, k = i₀ ∨ k = j := by
  decide

end Aux

theorem solution : ∀ (A : Type) [DivisionRing A] [Algebra ℚ A] [Algebra.IsCentral ℚ A]
    (n : ℕ) (b : Module.Basis (Fin n) ℚ A) (i₀ : Fin n), b i₀ = 1 →
    (∀ i : Fin n, i ≠ i₀ → (regMat b (b i)).transpose = -regMat b (b i)) →
    Even n → n = 4 := by
  intro A _ _ _ n b i₀ h1 hskew heven
  have hb : ∀ i, i ≠ i₀ → Sk b (b i) := fun i hi => sk_of_mat b (hskew i hi)
  obtain ⟨r, hr⟩ := heven
  have hn : 0 < n := Fin.pos i₀
  by_contra hne
  rcases (show n = 2 ∨ 5 ≤ n by omega) with h2 | h5
  · subst h2
    obtain ⟨j, hj, hk⟩ := fin2_other i₀
    have hbk : ∀ k, b k * b j = b j * b k := by
      intro k
      rcases hk k with h | h
      · rw [h, h1, one_mul, mul_one]
      · rw [h]
    have hcen : b j ∈ Subalgebra.center ℚ A := by
      rw [Subalgebra.mem_center_iff]
      intro z
      rw [← b.sum_repr z, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [smul_mul_assoc, mul_smul_comm, hbk k]
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hcen)
    have e2 : ip b (b j) (b j) = 0 := by
      calc ip b (b j) (b j) = ip b (b j) (q • b i₀) := by
            rw [h1, ← Algebra.algebraMap_eq_smul_one, hq]
        _ = 0 := by rw [ip_smul_right, ip_basis_ne b hj, mul_zero]
    rw [ip_basis_self] at e2
    exact one_ne_zero e2
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hne' : ∀ a c : Fin m, a.val ≠ c.val → i₀.succAbove a ≠ i₀.succAbove c := by
      intro a c hac h
      exact hac (congrArg Fin.val (Fin.succAbove_right_injective h))
    exact no_four b h1 hb (i := i₀.succAbove ⟨0, by omega⟩) (j := i₀.succAbove ⟨1, by omega⟩)
      (k := i₀.succAbove ⟨2, by omega⟩) (l := i₀.succAbove ⟨3, by omega⟩)
      (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
      (hne' _ _ (by simp)) (hne' _ _ (by simp)) (hne' _ _ (by simp)) (hne' _ _ (by simp))
      (hne' _ _ (by simp)) (hne' _ _ (by simp))

end OMA.P_mo_393013

theorem OMA.solution : type_of% @OMA.S_mo_393013.main := OMA.P_mo_393013.solution
