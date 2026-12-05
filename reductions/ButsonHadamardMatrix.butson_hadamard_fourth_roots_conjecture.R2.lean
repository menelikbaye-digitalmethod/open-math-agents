import FormalConjectures.Wikipedia.ButsonHadamardMatrix

/-! Quaternary Legendre pairs give a second construction route, through the
doubly bordered array of Kotsireas and Winterhof (arXiv:2212.10953).
Doubling removes even half-orders. The Paley construction, reused from the
merged R1 reduction, handles odd prime-power orders plus one.

The eight remaining explicit lengths in H2 come from Lebedev
(arXiv:2609.04589) and Verma (arXiv:2609.25573). H3 asks for normalized
pairs only beyond those eight lengths and the Paley family. -/

namespace ButsonLegendrePaley

/-- The quadratic characters of two translates have correlation minus one
off the diagonal. At equal translates every nonzero argument contributes one. -/
theorem correlation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x y : F) :
    (∑ t : F, quadraticChar F (x-t) * quadraticChar F (y-t)) =
      if x=y then (Fintype.card F : ℤ)-1 else -1 := by
  by_cases hxy : x = y
  · subst y
    rw [if_pos rfl]
    have term (t : F) : quadraticChar F (x-t) * quadraticChar F (x-t) =
        1 - (if t=x then 1 else 0 : ℤ) := by
      by_cases ht : t=x
      · subst t; simp
      · simpa [ht, ← pow_two] using quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm ht))
    simp_rw [term]
    simp [Finset.sum_sub_distrib]
  · rw [if_neg hxy]
    let e : F ≃ F := ((Equiv.subLeft y).trans (Equiv.divLeft₀ (x-y) (sub_ne_zero.mpr hxy))).trans
      (Equiv.addLeft 1)
    have he (t : F) : e t = 1 + (x-y)/(y-t) := rfl
    have term (t : F) : quadraticChar F (x-t) * quadraticChar F (y-t) =
        quadraticChar F (e t) - (if t=y then 1 else 0 : ℤ) := by
      by_cases ht : t=y
      · subst t; simp [he]
      · have hz : y-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have split_product : (x-t)*(y-t) = e t * (y-t)^2 := by
          rw [he]
          field_simp [hz]
          ring
        rw [← map_mul, split_product, map_mul, quadraticChar_sq_one' hz, mul_one,
          if_neg ht, sub_zero]
    simp_rw [term]
    rw [Finset.sum_sub_distrib, e.sum_comp (quadraticChar F), quadraticChar_sum_zero hF]
    simp

end ButsonLegendrePaley

namespace ButsonLegendrePaley

/-- A symmetric conference matrix is completed with an imaginary diagonal, and a
skew-symmetric conference matrix with a real diagonal. -/
private lemma complete_conference {S : Type*} [Fintype S] [DecidableEq S] (C : Matrix S S ℤ)
    (q ε : ℤ) (hε : ε=1 ∨ ε = -1) (hd : ∀ i, C i i=0)
    (ho : ∀ i j, i≠j → C i j=1 ∨ C i j = -1) (ht : ∀ i j, C j i=ε*C i j)
    (hgram : ∀ i j, (∑ t, C i t*C j t) = if i=j then q else 0) :
    ∃ H : Matrix S S ℂ, (∀ i j, H i j^4=1) ∧
      ∀ i j, (∑ t, H i t*star (H j t)) = if i=j then (q : ℂ)+1 else 0 := by
  classical
  let E (i j : S) : ℂ := C i j
  have hreal (i j : S) : star (E i j)=E i j := star_intCast _
  have hg (i j : S) : (∑ t, E i t*E j t)=if i=j then (q : ℂ) else 0 := by
    have h := congrArg (fun z : ℤ => (z : ℂ)) (hgram i j)
    by_cases hij : i=j <;> simpa only [hij,ite_true,ite_false,Int.cast_sum,Int.cast_mul,Int.cast_zero,E] using h
  have he (i j : S) : E j i = (ε : ℂ)*E i j := by
    dsimp only [E]
    exact_mod_cast ht i j
  obtain ⟨d,hfour,hnorm,hcancel⟩ : ∃ d : ℂ, d^4=1 ∧ d*star d=1 ∧ star d+d*(ε : ℂ)=0 := by
    rcases hε with rfl|rfl
    · refine ⟨Complex.I,Complex.I_pow_four,?_,?_⟩ <;> simp
    · refine ⟨1,?_,?_,?_⟩ <;> norm_num
  let D (i t : S) : ℂ := if i=t then d else 0
  let H : Matrix S S ℂ := fun i j => E i j + D i j
  refine ⟨H,?_,?_⟩
  · intro i j
    by_cases hij : i=j
    · subst j
      simpa [H,E,D,hd] using hfour
    · rcases ho i j hij with h|h <;> norm_num [H,E,D,hij,h]
  · intro i j
    have col (f : S → ℂ) (l : S) : (∑ t, f t*star (D l t))=f l*star d := by
      simp [D,apply_ite,Finset.sum_ite_eq]
    have row (f : S → ℂ) (l : S) : (∑ t, D l t*f t)=d*f l := by
      simp [D,ite_mul,Finset.sum_ite_eq]
    have ddiag : (∑ t, D i t*star (D j t))=if i=j then 1 else 0 := by
      rw [row]
      by_cases hij : i=j
      · subst j
        simpa only [D,if_true] using hnorm
      · simp only [D,if_neg (Ne.symm hij),if_neg hij,star_zero,mul_zero]
    have hc : E i j * star d + d * E j i=0 := by
      rw [he i j,show E i j * star d + d*((ε : ℂ)*E i j) = E i j*(star d+d*ε) by ring,hcancel,mul_zero]
    simp only [H,star_add,hreal,add_mul,mul_add,Finset.sum_add_distrib]
    rw [hg,col,row,ddiag]
    by_cases hij : i=j <;> simp only [hij,ite_true,ite_false] at hc ⊢ <;> linear_combination hc

/-- The Paley conference construction for any finite field of odd characteristic. -/
lemma field_order_of_correlation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2)
    (cor : ∀ x y : F, (∑ t : F, quadraticChar F (x-t)*quadraticChar F (y-t)) =
      if x=y then (Fintype.card F : ℤ)-1 else -1) :
    ∃ M, ButsonHadamardMatrix.IsButsonHadamard (n:=Fintype.card F+1) 4 M := by
  classical
  let ε := quadraticChar F (-1)
  let C : Matrix (Option F) (Option F) ℤ
    | none,none => 0
    | none,some _ => 1
    | some _,none => ε
    | some i,some j => quadraticChar F (i-j)
  have hε : ε=1 ∨ ε = -1 := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0))
  have hs : ε*ε=1 := by rcases hε with h|h <;> rw [h] <;> norm_num
  have hzero (x : F) : (∑ t : F, quadraticChar F (x-t))=0 :=
    ((Equiv.subLeft x).sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have hd (i : Option F) : C i i=0 := by cases i <;> simp [C]
  have ho (i j : Option F) (hne : i≠j) : C i j=1 ∨ C i j = -1 := by
    rcases i with _|i <;> rcases j with _|j
    · exact (hne rfl).elim
    · exact Or.inl rfl
    · exact hε
    · exact quadraticChar_dichotomy (sub_ne_zero.mpr (fun h => hne (congrArg some h)))
  have ht (i j : Option F) : C j i=ε*C i j := by
    rcases i with _|i <;> rcases j with _|j
    · simp [C]
    · simp [C]
    · exact hs.symm
    · change quadraticChar F (j-i)=quadraticChar F (-1)*quadraticChar F (i-j)
      rw [← map_mul,neg_one_mul,neg_sub]
  have hg (i j : Option F) : (∑ t, C i t*C j t)=if i=j then (Fintype.card F : ℤ) else 0 := by
    rcases i with _|i <;> rcases j with _|j
    · simp [Fintype.sum_option,C]
    · simpa [Fintype.sum_option,C] using hzero j
    · simpa [Fintype.sum_option,C] using hzero i
    · simp only [Fintype.sum_option,C,hs,cor,Option.some.injEq]
      by_cases h : i=j <;> simp [h]
  obtain ⟨H,hfour,hgram⟩ := complete_conference C (Fintype.card F) ε hε hd ho ht hg
  let e : Fin (Fintype.card F+1) ≃ Option F := Fintype.equivOfCardEq (by simp)
  refine ⟨H.submatrix e e,by decide,fun i j => hfour (e i) (e j),?_⟩
  ext i j
  change (∑ t, H (e i) (e t)*star (H (e j) (e t))) = _
  rw [e.sum_comp (fun t => H (e i) t*star (H (e j) t)),hgram]
  simp [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite]

/-- Every odd prime power gives a fourth-root Hadamard matrix of the next order. -/
lemma prime_power_order (p k : ℕ) (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k) :
    ∃ M, ButsonHadamardMatrix.IsButsonHadamard (n:=p^k+1) 4 M := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hF : ringChar (GaloisField p k) ≠ 2 := by rw [ringChar.eq _ p]; exact ho
  have hcard : Fintype.card (GaloisField p k)=p^k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  rw [← hcard]
  exact field_order_of_correlation hF (correlation hF)

end ButsonLegendrePaley

namespace ButsonLegendreTensor

open ButsonHadamardMatrix
open scoped Kronecker

/-- Kronecker multiplication preserves fourth-root entries and the scalar Gram matrix. -/
lemma product {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsButsonHadamard 4 A) (hB : IsButsonHadamard 4 B) :
    ∃ H, IsButsonHadamard (n := m*n) 4 H := by
  classical
  let e : Fin (m*n) ≃ Fin m × Fin n := Fintype.equivOfCardEq (by simp)
  let P := A ⊗ₖ B
  have hP : P * P.conjTranspose = ((m*n : ℕ) : ℂ) • 1 := by
    dsimp only [P]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.2.2, hB.2.2,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, Nat.cast_mul]
  refine ⟨P.submatrix e e, by decide, ?_, ?_⟩
  · intro i j
    change (A (e i).1 (e j).1 * B (e i).2 (e j).2)^4 = 1
    rw [mul_pow, hA.2.1, hB.2.1, one_mul]
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hP]
    change ((m*n : ℕ) : ℂ) • ((1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ).submatrix e e) = _
    rw [Matrix.submatrix_one_equiv]

end ButsonLegendreTensor

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2

open ButsonHadamardMatrix

/-- The doubly bordered construction from a normalized quaternary Legendre pair. -/
def H1 : Prop :=
  ∀ l : ℕ, 0 < l → ∀ a b : Fin l → ℂ,
    (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) →
    (∑ j, a j) = 0 →
    (∑ j, b j) = 1 + Complex.I →
    (∀ i k : Fin l, i ≠ k →
      (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
        b (j + i) * star (b (j + k)))) = -2) →
    ∃ M, IsButsonHadamard (n := 2 * (l + 1)) 4 M

/-- Eight explicit Legendre-pair lengths outside the Paley family. -/
def H2 : Prop :=
  ∀ l : ℕ, l ∈ ({42, 46, 52, 58, 64, 66, 72, 80} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

/-- Normalized Legendre pairs at the residual positive even lengths. -/
def H3 : Prop :=
  ∀ l : ℕ, 0 < l → Even l →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * (l + 1) = p ^ k + 1) →
    l ∉ ({42, 46, 52, 58, 64, 66, 72, 80} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

theorem main :
    H1 → H2 → H3 → type_of% @ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture := by
  classical
  intro construct certificates residual m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases base : m = 1
    · subst m
      exact exists_isButsonHadamard_four_two
    by_cases even : Even m
    · obtain ⟨k, hk⟩ := even
      obtain ⟨B, hB⟩ := ih k (by omega) (by omega)
      obtain ⟨A, hA⟩ := exists_isButsonHadamard_four_two
      rw [show m = 2 * k by omega]
      exact ButsonLegendreTensor.product hA hB
    by_cases paley : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * m = p ^ k + 1
    · obtain ⟨p, k, hp, ho, hk, he⟩ := paley
      rw [he]
      exact ButsonLegendrePaley.prime_power_order p k hp ho hk
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp even
    have lengthPositive : 0 < 2 * k := by omega
    have halfOrder : m = 2 * k + 1 := by omega
    rw [halfOrder] at paley ⊢
    by_cases known : 2 * k ∈ ({42, 46, 52, 58, 64, 66, 72, 80} : Finset ℕ)
    · obtain ⟨a, b, roots, sumA, sumB, correlation⟩ := certificates (2 * k) known
      exact construct (2 * k) lengthPositive a b roots sumA sumB correlation
    · obtain ⟨a, b, roots, sumA, sumB, correlation⟩ :=
        residual (2 * k) lengthPositive ⟨k, by omega⟩ paley known
      exact construct (2 * k) lengthPositive a b roots sumA sumB correlation

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2
