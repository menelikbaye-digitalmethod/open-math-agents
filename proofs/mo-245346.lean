import OMAStatements.S_mo_245346
import Mathlib

namespace RootsOfUnityHom

open OMA.S_mo_245346

/-! ## Section 1: The Eisenstein Rational Ring `ℚ[ω]` (`ω² + ω + 1 = 0`) -/

structure ERat where
  a : ℚ
  b : ℚ

namespace ERat

lemma ext {x y : ERat} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only at ha hb; rw [ha, hb]

def zero : ERat := ⟨0, 0⟩
def one : ERat := ⟨1, 0⟩
def omega : ERat := ⟨0, 1⟩
def add (x y : ERat) : ERat := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ERat) : ERat := ⟨-x.a, -x.b⟩
def sub (x y : ERat) : ERat := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ERat) : ERat := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def smulQ (q : ℚ) (x : ERat) : ERat := ⟨q * x.a, q * x.b⟩

instance : Zero ERat := ⟨zero⟩
instance : One ERat := ⟨one⟩
instance : Add ERat := ⟨add⟩
instance : Neg ERat := ⟨neg⟩
instance : Sub ERat := ⟨sub⟩
instance : Mul ERat := ⟨mul⟩

@[simp] lemma zero_a : (0 : ERat).a = 0 := rfl
@[simp] lemma zero_b : (0 : ERat).b = 0 := rfl
@[simp] lemma one_a : (1 : ERat).a = 1 := rfl
@[simp] lemma one_b : (1 : ERat).b = 0 := rfl
@[simp] lemma add_a (x y : ERat) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : ERat) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : ERat) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : ERat) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : ERat) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : ERat) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : ERat) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] lemma mul_b (x y : ERat) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

instance : CommRing ERat where
  add := add
  add_assoc x y z := by apply ERat.ext <;> simp [add] <;> ring
  zero := zero
  zero_add x := by apply ERat.ext <;> simp [add, zero]
  add_zero x := by apply ERat.ext <;> simp [add, zero]
  nsmul := nsmulRec
  neg := neg
  sub := sub
  sub_eq_add_neg x y := by apply ERat.ext <;> simp [sub, add, neg, sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel x := by apply ERat.ext <;> simp [add, neg, zero]
  add_comm x y := by apply ERat.ext <;> simp [add] <;> ring
  mul := mul
  left_distrib x y z := by apply ERat.ext <;> simp [add, mul] <;> ring
  right_distrib x y z := by apply ERat.ext <;> simp [add, mul] <;> ring
  zero_mul x := by apply ERat.ext <;> simp [mul, zero]
  mul_zero x := by apply ERat.ext <;> simp [mul, zero]
  mul_assoc x y z := by apply ERat.ext <;> simp [mul] <;> ring
  one := one
  one_mul x := by apply ERat.ext <;> simp [mul, one]
  mul_one x := by apply ERat.ext <;> simp [mul, one]
  mul_comm x y := by apply ERat.ext <;> simp [mul] <;> ring

instance : Module ℚ ERat where
  smul := smulQ
  one_smul x := by apply ERat.ext <;> dsimp [HSMul.hSMul, SMul.smul, smulQ] <;> ring
  mul_smul r s x := by apply ERat.ext <;> dsimp [HSMul.hSMul, SMul.smul, smulQ] <;> ring
  smul_zero r := by apply ERat.ext <;> dsimp [HSMul.hSMul, SMul.smul, smulQ, zero] <;> ring
  smul_add r x y := by apply ERat.ext <;> dsimp [HSMul.hSMul, SMul.smul, smulQ, add] <;> ring
  add_smul r s x := by apply ERat.ext <;> dsimp [HSMul.hSMul, SMul.smul, smulQ, add] <;> ring
  zero_smul x := by apply ERat.ext <;> dsimp [HSMul.hSMul, SMul.smul, smulQ, zero] <;> ring

/-- The 6-element unit subgroup `{±1, ±ω, ±ω²}` of `ℤ[ω] ⊂ ERat`. -/
def isSixUnit (x : ERat) : Prop :=
  x = ⟨1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨-1, -1⟩ ∨ x = ⟨-1, 0⟩ ∨ x = ⟨0, -1⟩ ∨ x = ⟨1, 1⟩

lemma isSixUnit_one : isSixUnit 1 := Or.inl rfl

lemma isSixUnit_mul {x y : ERat} (hx : isSixUnit x) (hy : isSixUnit y) : isSixUnit (x * y) := by
  have hm : ∀ (a b c d : ℚ), (⟨a, b⟩ : ERat) * ⟨c, d⟩ = ⟨a * c - b * d, a * d + b * c - b * d⟩ :=
    fun _ _ _ _ => rfl
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
  (rw [hm]; unfold isSixUnit; simp only [ERat.mk.injEq]; norm_num)

lemma isSixUnit_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ERat)
    (hf : ∀ i ∈ s, isSixUnit (f i)) : isSixUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSixUnit_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isSixUnit_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Integral subring `ℤ[ω]` inside `ERat`. -/
def isInt (x : ERat) : Prop := (∃ m : ℤ, x.a = m) ∧ (∃ n : ℤ, x.b = n)

lemma isInt_zero : isInt 0 := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩

lemma isInt_add {x y : ERat} (hx : isInt x) (hy : isInt y) : isInt (x + y) := by
  rcases hx with ⟨⟨m1, hm1⟩, ⟨n1, hn1⟩⟩
  rcases hy with ⟨⟨m2, hm2⟩, ⟨n2, hn2⟩⟩
  exact ⟨⟨m1 + m2, by simp [hm1, hm2]⟩, ⟨n1 + n2, by simp [hn1, hn2]⟩⟩

lemma isInt_neg {x : ERat} (hx : isInt x) : isInt (-x) := by
  rcases hx with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
  exact ⟨⟨-m, by simp [hm]⟩, ⟨-n, by simp [hn]⟩⟩

lemma isInt_of_isSixUnit {x : ERat} (hx : isSixUnit x) : isInt x := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨⟨-1, by norm_num⟩, ⟨-1, by norm_num⟩⟩
  · exact ⟨⟨-1, by norm_num⟩, ⟨0, by norm_num⟩⟩
  · exact ⟨⟨0, by norm_num⟩, ⟨-1, by norm_num⟩⟩
  · exact ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

/-- Additive projection `τ_k : ℤ[ω] → ZMod k`, `(m + n ω) ↦ (m + n : ZMod k)`. -/
def projZMod (k : ℕ) (x : ERat) : ZMod k :=
  ((x.a.num + x.b.num : ℤ) : ZMod k)

lemma projZMod_add (k : ℕ) {x y : ERat} (hx : isInt x) (hy : isInt y) :
    projZMod k (x + y) = projZMod k x + projZMod k y := by
  rcases hx with ⟨⟨m1, hm1⟩, ⟨n1, hn1⟩⟩
  rcases hy with ⟨⟨m2, hm2⟩, ⟨n2, hn2⟩⟩
  have h1 : (x + y).a = ((m1 + m2 : ℤ) : ℚ) := by simp [hm1, hm2]
  have h2 : (x + y).b = ((n1 + n2 : ℤ) : ℚ) := by simp [hn1, hn2]
  simp only [projZMod, h1, h2, hm1, hn1, hm2, hn2, Rat.num_intCast]
  push_cast; ring

lemma projZMod_ne_zero_of_isSixUnit {k : ℕ} (hk : 2 < k) {x : ERat} (hx : isSixUnit x) :
    projZMod k x ≠ 0 := by
  have hne1 : ((1 : ℤ) : ZMod k) ≠ 0 := by
    intro h
    have hdvd : (k : ℤ) ∣ 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd 1 k).mp h
    have := Int.le_of_dvd (by omega) hdvd
    omega
  have hne2 : ((2 : ℤ) : ZMod k) ≠ 0 := by
    intro h
    have hdvd : (k : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 k).mp h
    have := Int.le_of_dvd (by omega) hdvd
    omega
  have hne_m1 : ((-1 : ℤ) : ZMod k) ≠ 0 := by
    intro h; apply hne1; simpa using congrArg Neg.neg h
  have hne_m2 : ((-2 : ℤ) : ZMod k) ≠ 0 := by
    intro h; apply hne2; simpa using congrArg Neg.neg h
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [projZMod] using hne1
  · simpa [projZMod] using hne1
  · simpa [projZMod] using hne_m2
  · simpa [projZMod] using hne_m1
  · simpa [projZMod] using hne_m1
  · simpa [projZMod] using hne2

end ERat

/-! ## Section 2: Prime-Power Map `ψ_p : μ_{p^∞} → U ⊂ ERat` -/

/-- For a prime `p`, choose `p` elements in the 6-unit set `U` summing to `0` with `digit p 0 = 1`. -/
def primeDigit (p q : ℕ) : ERat :=
  if p = 2 then
    if q = 0 then ⟨1, 0⟩ else ⟨-1, 0⟩
  else
    if q = 0 then ⟨1, 0⟩
    else if q = 1 then ⟨0, 1⟩
    else if q = 2 then ⟨-1, -1⟩
    else if q % 2 = 1 then ⟨1, 0⟩
    else ⟨-1, 0⟩

lemma primeDigit_zero (p : ℕ) : primeDigit p 0 = 1 := by
  unfold primeDigit
  by_cases h : p = 2 <;> simp [h] <;> rfl

lemma primeDigit_isSixUnit (p q : ℕ) : ERat.isSixUnit (primeDigit p q) := by
  unfold primeDigit
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

lemma sum_primeDigit_eq_zero (p : ℕ) (hp : p.Prime) :
    ∑ q ∈ Finset.range p, primeDigit p q = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    apply ERat.ext <;> simp [primeDigit]
  · have hp3 : 3 ≤ p := by
      have := hp.two_le; omega
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hsplit : Finset.range p = Finset.range 3 ∪ Finset.Ico 3 p := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 p) := by
      rw [Finset.disjoint_left]
      intro x h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have h3 : ∑ q ∈ Finset.range 3, primeDigit p q = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add]
      apply ERat.ext <;> simp [primeDigit, hp2]
    rw [h3, zero_add]
    -- Pairs (2m+3, 2m+4) cancel to 0!
    set m := (p - 3) / 2
    have hp_eq : p = 3 + 2 * m := by omega
    have hpairs : ∀ k : ℕ, ∑ q ∈ Finset.Ico 3 (3 + 2 * k), primeDigit p q = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hico : Finset.Ico 3 (3 + 2 * (k + 1)) =
            insert (3 + 2 * k + 1) (insert (3 + 2 * k) (Finset.Ico 3 (3 + 2 * k))) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hn1 : 3 + 2 * k ∉ Finset.Ico 3 (3 + 2 * k) := by simp
        have hn2 : 3 + 2 * k + 1 ∉ insert (3 + 2 * k) (Finset.Ico 3 (3 + 2 * k)) := by
          simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hico, Finset.sum_insert hn2, Finset.sum_insert hn1, ih, add_zero]
        have hmod1 : (3 + 2 * k) % 2 = 1 := by omega
        have hmod2 : (3 + 2 * k + 1) % 2 = 0 := by omega
        have hne_a : 3 + 2 * k ≠ 0 ∧ 3 + 2 * k ≠ 1 ∧ 3 + 2 * k ≠ 2 := by omega
        have hne_b : 3 + 2 * k + 1 ≠ 0 ∧ 3 + 2 * k + 1 ≠ 1 ∧ 3 + 2 * k + 1 ≠ 2 := by omega
        apply ERat.ext <;> simp [primeDigit, hp2, hmod1, hmod2, hne_a.2.1, hne_a.2.2, hne_b.2.2]
    rw [show Finset.Ico 3 p = Finset.Ico 3 (3 + 2 * m) by rw [← hp_eq]]
    exact hpairs m

/-- Standard primitive `n`-th root of unity `exp (2πi / n)`. -/
noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

lemma zeta_isPrimitiveRoot {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (zeta n) n :=
  Complex.isPrimitiveRoot_exp n hn

lemma zeta_pow_eq (n r : ℕ) :
    (zeta n) ^ r = Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (n : ℂ)) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1; ring

lemma zeta_pow_mul_cancel {d n r : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) :
    (zeta (d * n)) ^ (d * r) = (zeta n) ^ r := by
  rw [zeta_pow_eq, zeta_pow_eq]
  congr 1
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp [hd_ne, hn_ne]

open Classical in
/-- Prime-power evaluation `psiP p z`: defined on all `p`-power roots of unity via reduced order. -/
noncomputable def psiP (p : ℕ) (z : ℂ) : ERat :=
  if hp0 : p = 0 then 1
  else if h : ∃ b : ℕ, z ^ (p ^ b) = 1 then
    let b := Nat.find h
    if hb0 : b = 0 then 1
    else
      let hpb_ne : p ^ b ≠ 0 := pow_ne_zero b hp0
      let hprim := zeta_isPrimitiveRoot hpb_ne
      let h_u : ∃ i < p ^ b, (zeta (p ^ b)) ^ i = z := by
        have : NeZero (p ^ b) := ⟨hpb_ne⟩
        exact hprim.eq_pow_of_pow_eq_one (Nat.find_spec h)
      primeDigit p (Nat.find h_u / p ^ (b - 1))
  else 1

open Classical in
lemma psiP_one (p : ℕ) : psiP p 1 = 1 := by
  unfold psiP
  by_cases hp0 : p = 0
  · rw [dif_pos hp0]
  · rw [dif_neg hp0]
    have h : ∃ b : ℕ, (1 : ℂ) ^ (p ^ b) = 1 := ⟨0, by simp⟩
    rw [dif_pos h]
    have hfind : Nat.find h = 0 :=
      le_antisymm (Nat.find_min' h (by simp)) (Nat.zero_le _)
    rw [dif_pos hfind]

open Classical in
lemma psiP_isSixUnit (p : ℕ) (z : ℂ) : ERat.isSixUnit (psiP p z) := by
  unfold psiP
  split_ifs
  · exact ERat.isSixUnit_one
  · dsimp only
    split_ifs
    · exact ERat.isSixUnit_one
    · exact primeDigit_isSixUnit _ _
  · exact ERat.isSixUnit_one

open Classical in
/-- Explicit formula for `psiP p (zeta (p ^ a) ^ r)` when `p` is prime and `a ≥ 1`. -/
lemma psiP_zeta_pow_formula (p : ℕ) (hp : p.Prime) :
    ∀ (a : ℕ), 1 ≤ a → ∀ (r : ℕ), r < p ^ a →
      (p ∣ r → psiP p ((zeta (p ^ a)) ^ r) = psiP p ((zeta (p ^ (a - 1))) ^ (r / p))) ∧
      (¬ p ∣ r → psiP p ((zeta (p ^ a)) ^ r) = primeDigit p (r / p ^ (a - 1))) := by
  intro a ha r hr
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp_ne
  have hprim := zeta_isPrimitiveRoot hpa_ne
  constructor
  · intro hdvd
    obtain ⟨r', rfl⟩ := hdvd
    have hdiv : p * r' / p = r' := Nat.mul_div_right r' hp.pos
    rw [hdiv]
    have hpow : p ^ a = p * p ^ (a - 1) := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
    have hpa1_ne : p ^ (a - 1) ≠ 0 := pow_ne_zero _ hp_ne
    rw [hpow, zeta_pow_mul_cancel hp_ne hpa1_ne]
  · intro hndvd
    set z := (zeta (p ^ a)) ^ r
    have hza : z ^ (p ^ a) = 1 := by
      simp only [z]
      rw [← pow_mul, mul_comm r, pow_mul, hprim.pow_eq_one, one_pow]
    have hex : ∃ b : ℕ, z ^ (p ^ b) = 1 := ⟨a, hza⟩
    have hfind_eq : Nat.find hex = a := by
      refine le_antisymm (Nat.find_min' hex hza) ?_
      by_contra hlt
      push Not at hlt
      set b := Nat.find hex
      have hzb : z ^ (p ^ b) = 1 := Nat.find_spec hex
      have hpow_eq : (zeta (p ^ a)) ^ (r * p ^ b) = 1 := by
        simpa [z, ← pow_mul] using hzb
      have hdvd_pa : p ^ a ∣ r * p ^ b := hprim.dvd_of_pow_eq_one (r * p ^ b) hpow_eq
      have hpa_split : p ^ a = p ^ (a - b) * p ^ b := by
        rw [← pow_add]; congr 1; omega
      rw [hpa_split] at hdvd_pa
      have hdvd_r : p ^ (a - b) ∣ r := (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos b)).mp hdvd_pa
      have hp_dvd : p ∣ p ^ (a - b) := dvd_pow_self p (by omega)
      exact hndvd (dvd_trans hp_dvd hdvd_r)
    unfold psiP
    rw [dif_neg hp_ne, dif_pos hex]
    have ha0 : Nat.find hex ≠ 0 := by rw [hfind_eq]; omega
    rw [dif_neg ha0]
    dsimp only
    have hu_eq : ∀ (h_u : ∃ i < p ^ Nat.find hex, (zeta (p ^ Nat.find hex)) ^ i = z),
        Nat.find h_u = r := fun h_u => by
      have hu_spec := Nat.find_spec h_u
      have hu_lt : Nat.find h_u < p ^ a := by rw [← hfind_eq]; exact hu_spec.1
      have hu_pow : (zeta (p ^ a)) ^ (Nat.find h_u) = z := by rw [← hfind_eq]; exact hu_spec.2
      exact hprim.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hu_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hr)) hu_pow
    rw [hu_eq _, hfind_eq]

/-- Fundamental cyclotomic relation for `psiP`: coset sums over `μ_p` vanish! -/
lemma sum_psiP_coset_eq_zero (p : ℕ) (hp : p.Prime) :
    ∀ (a : ℕ), 1 ≤ a → ∀ (t : ℕ), t < p ^ (a - 1) →
      ∑ q ∈ Finset.range p, psiP p ((zeta (p ^ a)) ^ (q * p ^ (a - 1) + t)) = 0 := by
  intro a
  induction a with
  | zero => intro ha; omega
  | succ a ih =>
    intro _ t ht
    cases a with
    | zero =>
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0
      simp only [Nat.sub_self, pow_zero, mul_one, add_zero]
      have hterm : ∀ q ∈ Finset.range p, psiP p ((zeta (p ^ 1)) ^ q) = primeDigit p q := by
        intro q hq
        simp only [Finset.mem_range] at hq
        by_cases hq0 : q = 0
        · subst hq0; simp [psiP_one, primeDigit_zero]
        · have hndvd : ¬ p ∣ q := fun hd => by
            have := Nat.le_of_dvd (by omega) hd; omega
          have h := (psiP_zeta_pow_formula p hp 1 (le_refl 1) q (by simpa using hq)).2 hndvd
          simpa using h
      rw [Finset.sum_congr rfl hterm]
      exact sum_primeDigit_eq_zero p hp
    | succ a =>
      simp only [Nat.add_sub_cancel] at ht ⊢
      by_cases hpt : p ∣ t
      · -- Divisible by p: reduces to level a + 1!
        have hterm : ∀ q ∈ Finset.range p,
            psiP p ((zeta (p ^ (a + 2))) ^ (q * p ^ (a + 1) + t)) =
              psiP p ((zeta (p ^ (a + 1))) ^ (q * p ^ a + t / p)) := by
          intro q hq
          simp only [Finset.mem_range] at hq
          have hlt : q * p ^ (a + 1) + t < p ^ (a + 2) := by
            have h1 : (q + 1) * p ^ (a + 1) ≤ p * p ^ (a + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : p * p ^ (a + 1) = p ^ (a + 2) := (pow_succ' p (a + 1)).symm
            nlinarith
          have hdvd_sum : p ∣ q * p ^ (a + 1) + t := by
            refine dvd_add ?_ hpt
            have : p ^ (a + 1) = p * p ^ a := pow_succ' p a
            rw [this]; exact dvd_mul_of_dvd_right (dvd_mul_right p _) q
          have h := (psiP_zeta_pow_formula p hp (a + 2) (by omega) _ hlt).1 hdvd_sum
          rw [h]
          congr 2
          obtain ⟨t', rfl⟩ := hpt
          have h1 : q * p ^ (a + 1) + p * t' = p * (q * p ^ a + t') := by rw [pow_succ']; ring
          rw [h1, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos]
        rw [Finset.sum_congr rfl hterm]
        have ht_div : t / p < p ^ a := by
          obtain ⟨t', rfl⟩ := hpt
          rw [Nat.mul_div_right _ hp.pos]
          rw [pow_succ'] at ht
          exact (Nat.mul_lt_mul_left hp.pos).mp ht
        exact ih (by omega) (t / p) (by simpa using ht_div)
      · -- Not divisible by p: each term evaluates directly to primeDigit p q!
        have hterm : ∀ q ∈ Finset.range p,
            psiP p ((zeta (p ^ (a + 2))) ^ (q * p ^ (a + 1) + t)) = primeDigit p q := by
          intro q hq
          simp only [Finset.mem_range] at hq
          have hlt : q * p ^ (a + 1) + t < p ^ (a + 2) := by
            have h1 : (q + 1) * p ^ (a + 1) ≤ p * p ^ (a + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : p * p ^ (a + 1) = p ^ (a + 2) := (pow_succ' p (a + 1)).symm
            nlinarith
          have hndvd_sum : ¬ p ∣ q * p ^ (a + 1) + t := by
            intro hd
            have hd1 : p ∣ q * p ^ (a + 1) := by
              rw [pow_succ']; exact dvd_mul_of_dvd_right (dvd_mul_right p _) q
            exact hpt ((Nat.dvd_add_right hd1).mp hd)
          have h := (psiP_zeta_pow_formula p hp (a + 2) (by omega) _ hlt).2 hndvd_sum
          rw [h]
          congr 1
          have hdiv : (q * p ^ (a + 1) + t) / p ^ (a + 1) = q := by
            rw [mul_comm q, Nat.mul_add_div (pow_pos hp.pos _), Nat.div_eq_of_lt ht, add_zero]
          exact hdiv
        rw [Finset.sum_congr rfl hterm]
        exact sum_primeDigit_eq_zero p hp

/-! ## Section 3: Prime-Power Decomposition of Roots of Unity & Global Map `Ψ` -/

/-- For `N ≥ 1` and `z ^ N = 1`, `z` factors uniquely as `∏ p ∈ N.primeFactors, z_p`
    with `z_p ^ (p ^ N.factorization p) = 1`. -/
lemma root_prime_factor_exists_unique (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : z ^ N = 1) :
    ∃! f : ℕ → ℂ,
      (∀ p ∉ N.primeFactors, f p = 1) ∧
      (∀ p ∈ N.primeFactors, (f p) ^ (p ^ N.factorization p) = 1) ∧
      z = ∏ p ∈ N.primeFactors, f p := by
  classical
  have hN_ne : N ≠ 0 := Nat.ne_of_gt hN
  have hprodN : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
    Nat.prod_primeFactors_pow_factorization hN_ne
  -- Helper: m_p = ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q is coprime to p ^ N.factorization p
  have hcop : ∀ p ∈ N.primeFactors,
      Nat.Coprime (∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) (p ^ N.factorization p) := by
    intro p hp
    refine Nat.Coprime.prod_left fun q hq => ?_
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    exact ((hq_pr.coprime_iff_not_dvd.mpr fun hd =>
      hqp ((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hd)).pow_left _).pow_right _
  have hmulN : ∀ p ∈ N.primeFactors,
      (p ^ N.factorization p) * (∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) = N := by
    intro p hp
    rw [Finset.mul_prod_erase N.primeFactors (fun r => r ^ N.factorization r) hp, ← hprodN]
  -- Existence: choose c_p with c_p * m_p ≡ 1 [MOD q_p] and set f p = z ^ (c_p * m_p)!
  have hex_c : ∀ p ∈ N.primeFactors,
      ∃ c : ℕ, c * (∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) ≡ 1 [MOD p ^ N.factorization p] := by
    intro p hp
    set qp := p ^ N.factorization p
    set mp := ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q
    have hc := hcop p hp
    have hqp_pos : 0 < qp := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have : NeZero qp := ⟨Nat.ne_of_gt hqp_pos⟩
    let u := (ZMod.unitOfCoprime mp hc)⁻¹
    refine ⟨u.val.val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hval : ((u.val.val : ℕ) : ZMod qp) = (u : ZMod qp) := ZMod.natCast_zmod_val u.val
    rw [hval]
    have hmul : (u : ZMod qp) * (mp : ZMod qp) = 1 := by
      have h1 : (u * ZMod.unitOfCoprime mp hc : (ZMod qp)ˣ) = 1 := inv_mul_cancel _
      have h2 := congrArg Units.val h1
      simpa [ZMod.coe_unitOfCoprime] using h2
    exact hmul
  choose c hc using hex_c
  let f : ℕ → ℂ := fun p =>
    if hp : p ∈ N.primeFactors then
      z ^ (c p hp * ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q)
    else 1
  have hf_out : ∀ p ∉ N.primeFactors, f p = 1 := fun p hp => dif_neg hp
  have hf_pow : ∀ p ∈ N.primeFactors, (f p) ^ (p ^ N.factorization p) = 1 := by
    intro p hp
    simp only [f, dif_pos hp, ← pow_mul]
    have hmul_eq : c p hp * (∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) * p ^ N.factorization p =
        N * c p hp := by
      calc c p hp * (∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) * p ^ N.factorization p
          = (p ^ N.factorization p * ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q) * c p hp := by ring
        _ = N * c p hp := by rw [hmulN p hp]
    rw [hmul_eq, pow_mul, hz, one_pow]
  have hf_prod : z = ∏ p ∈ N.primeFactors, f p := by
    have hsum_eq : ∏ p ∈ N.primeFactors, f p =
        z ^ (∑ p ∈ N.primeFactors,
          if hp : p ∈ N.primeFactors then
            c p hp * ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q
          else 0) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [f, dif_pos hp]
    rw [hsum_eq]
    set S := ∑ p ∈ N.primeFactors,
      if hp : p ∈ N.primeFactors then
        c p hp * ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q
      else 0
    -- Show S ≡ 1 [MOD N] by checking mod p ^ N.factorization p for every p ∈ N.primeFactors!
    have hS_mod : ∀ p ∈ N.primeFactors, S ≡ 1 [MOD p ^ N.factorization p] := by
      intro p hp
      rw [← ZMod.natCast_eq_natCast_iff]
      simp only [S, Nat.cast_sum]
      rw [Finset.sum_eq_single p]
      · simp only [dif_pos hp]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hc p hp)
      · intro q hq hqp
        simp only [dif_pos hq]
        have hp_mem : p ∈ N.primeFactors.erase q := Finset.mem_erase.mpr ⟨hqp.symm, hp⟩
        have hdvd : p ^ N.factorization p ∣ ∏ r ∈ N.primeFactors.erase q, r ^ N.factorization r :=
          Finset.dvd_prod_of_mem _ hp_mem
        have hdvd2 : p ^ N.factorization p ∣
            c q hq * ∏ r ∈ N.primeFactors.erase q, r ^ N.factorization r :=
          dvd_mul_of_dvd_right hdvd _
        exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
      · intro hnt; exact absurd hp hnt
    -- Since q_p are pairwise coprime with product N, N ∣ S - 1 (or 1 ≤ S and N ∣ S - 1)!
    have hN_dvd : ∀ d : ℕ, d ∈ N.primeFactors → d ^ N.factorization d ∣ S - 1 := by
      intro p hp
      have h1 := hS_mod p hp
      have hS1 : 1 ≤ S ∨ p ^ N.factorization p = 1 := by
        by_cases hS0 : S = 0
        · rw [hS0] at h1
          have : p ^ N.factorization p ∣ 1 := by simpa using (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp h1
          exact Or.inr (Nat.eq_one_of_dvd_one this)
        · exact Or.inl (by omega)
      rcases hS1 with hS1 | h1'
      · exact (Nat.modEq_iff_dvd' hS1).mp h1.symm
      · rw [h1']; exact one_dvd _
    by_cases hN1 : N = 1
    · subst hN1; simp at hz; simp [hz]
    · have hpf_ne : N.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      obtain ⟨p0, hp0⟩ := hpf_ne
      have hp0_gt1 : 1 < p0 ^ N.factorization p0 := by
        have hpr := Nat.prime_of_mem_primeFactors hp0
        have ha : 1 ≤ N.factorization p0 := by
          have := (Nat.mem_primeFactors.mp hp0).2.1
          exact (hpr.dvd_iff_one_le_factorization hN_ne).mp this
        calc 1 < p0 := hpr.one_lt
          _ = p0 ^ 1 := (pow_one p0).symm
          _ ≤ p0 ^ N.factorization p0 := Nat.pow_le_pow_right hpr.pos ha
      have hS_pos : 1 ≤ S := by
        by_contra hS0
        have hS0' : S = 0 := by omega
        have h1 := hS_mod p0 hp0
        rw [hS0'] at h1
        have hdvd1 : p0 ^ N.factorization p0 ∣ 1 := by
          simpa using (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp h1
        have := Nat.eq_one_of_dvd_one hdvd1
        omega
      have hprod_dvd : ∏ p ∈ N.primeFactors, p ^ N.factorization p ∣ S - 1 := by
        have hpair : (N.primeFactors : Set ℕ).Pairwise
            (fun a b => Nat.Coprime (a ^ N.factorization a) (b ^ N.factorization b)) := by
          intro a ha b hb hab
          have ha_pr := Nat.prime_of_mem_primeFactors ha
          have hb_pr := Nat.prime_of_mem_primeFactors hb
          exact ((ha_pr.coprime_iff_not_dvd.mpr fun hd =>
            hab ((Nat.prime_dvd_prime_iff_eq ha_pr hb_pr).mp hd)).pow_left _).pow_right _
        have haux : ∀ T : Finset ℕ,
            (T : Set ℕ).Pairwise (fun a b => Nat.Coprime (a ^ N.factorization a) (b ^ N.factorization b)) →
            (∀ p ∈ T, p ^ N.factorization p ∣ S - 1) →
            ∏ p ∈ T, p ^ N.factorization p ∣ S - 1 := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _ _; simp
          | insert a s ha ih =>
            intro hp hd
            rw [Finset.prod_insert ha]
            have hcop_a : Nat.Coprime (a ^ N.factorization a) (∏ x ∈ s, x ^ N.factorization x) :=
              Nat.Coprime.prod_right fun x hx =>
                hp (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
            exact hcop_a.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
              (ih (hp.mono (Finset.subset_insert a s)) fun x hx => hd x (Finset.mem_insert_of_mem hx))
        exact haux N.primeFactors hpair hN_dvd
      rw [← hprodN] at hprod_dvd
      obtain ⟨t, ht⟩ := hprod_dvd
      have hSeq : S = 1 + N * t := by omega
      rw [hSeq, pow_add, pow_one, pow_mul, hz, one_pow, mul_one]
  refine ⟨f, ⟨hf_out, hf_pow, hf_prod⟩, ?_⟩
  -- Uniqueness!
  rintro g ⟨hg_out, hg_pow, hg_prod⟩
  ext p
  by_cases hp : p ∈ N.primeFactors
  · set qp := p ^ N.factorization p
    set mp := ∏ q ∈ N.primeFactors.erase p, q ^ N.factorization q
    have hpow_g : z ^ mp = (g p) ^ mp := by
      rw [hg_prod, ← Finset.prod_pow, Finset.prod_eq_single p]
      · intro q hq hqp
        have hq_mem : q ∈ N.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r => r ^ N.factorization r) hq_mem
        simp only [mp]
        rw [hk, pow_mul, hg_pow q hq, one_pow]
      · intro hnt; exact absurd hp hnt
    have hpow_f : z ^ mp = (f p) ^ mp := by
      rw [hf_prod, ← Finset.prod_pow, Finset.prod_eq_single p]
      · intro q hq hqp
        have hq_mem : q ∈ N.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r => r ^ N.factorization r) hq_mem
        simp only [mp]
        rw [hk, pow_mul, hf_pow q hq, one_pow]
      · intro hnt; exact absurd hp hnt
    have hcm := hc p hp
    have hqp_gt1 : 1 < qp := by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have ha : 1 ≤ N.factorization p := (hpr.dvd_iff_one_le_factorization hN_ne).mp (Nat.mem_primeFactors.mp hp).2.1
      calc 1 < p := hpr.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ qp := Nat.pow_le_pow_right hpr.pos ha
    have hcm_ge1 : 1 ≤ c p hp * mp := by
      by_contra h0
      have h0' : c p hp * mp = 0 := by omega
      rw [h0'] at hcm
      have hdvd1 : qp ∣ 1 := by simpa [qp] using (Nat.modEq_iff_dvd' (Nat.zero_le 1)).mp hcm
      have := Nat.eq_one_of_dvd_one hdvd1
      omega
    obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hcm_ge1).mp hcm.symm
    have heq_exp : c p hp * mp = 1 + qp * t := by
      change c p hp * mp - 1 = qp * t at ht
      omega
    have hg_eq : g p = (z ^ mp) ^ (c p hp) := by
      rw [hpow_g, ← pow_mul, mul_comm mp, heq_exp, pow_add, pow_one, pow_mul, hg_pow p hp, one_pow, mul_one]
    have hf_eq : f p = (z ^ mp) ^ (c p hp) := by
      rw [hpow_f, ← pow_mul, mul_comm mp, heq_exp, pow_add, pow_one, pow_mul, hf_pow p hp, one_pow, mul_one]
    rw [hg_eq, hf_eq]
  · rw [hg_out p hp, hf_out p hp]

open Classical in
/-- Canonical value of `Ψ` on any root of unity `z ∈ rootsOfUnitySet`:
    `∏ p ∈ N.primeFactors, psiP p (f p)` where `z = ∏ p, f p` (independent of `N`!). -/
noncomputable def psiRoot (z : ℂ) : ERat :=
  if h : ∃ N : ℕ, 0 < N ∧ z ^ N = 1 then
    let N := Nat.find h
    let f := Classical.choose (root_prime_factor_exists_unique N (Nat.find_spec h).1 z (Nat.find_spec h).2)
    ∏ p ∈ N.primeFactors, psiP p (f p)
  else 1

lemma psiRoot_isSixUnit (z : ℂ) : ERat.isSixUnit (psiRoot z) := by
  unfold psiRoot
  split_ifs
  · exact ERat.isSixUnit_finset_prod _ _ fun p _ => psiP_isSixUnit p _
  · exact ERat.isSixUnit_one

open Classical in
/-- `psiRoot` equals `∏ p ∈ N.primeFactors, psiP p (f p)` for ANY valid prime-power factorization
    of `z` at ANY level `N ≥ 1`! -/
lemma psiRoot_eq_prod {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ^ N = 1)
    (f : ℕ → ℂ) (hf_out : ∀ p ∉ N.primeFactors, f p = 1)
    (hf_pow : ∀ p ∈ N.primeFactors, (f p) ^ (p ^ N.factorization p) = 1)
    (hf_prod : z = ∏ p ∈ N.primeFactors, f p) :
    psiRoot z = ∏ p ∈ N.primeFactors, psiP p (f p) := by
  have hex : ∃ M : ℕ, 0 < M ∧ z ^ M = 1 := ⟨N, hN, hz⟩
  simp only [psiRoot, dif_pos hex]
  set M := Nat.find hex
  have hM : 0 < M ∧ z ^ M = 1 := Nat.find_spec hex
  set g := Classical.choose (root_prime_factor_exists_unique M hM.1 z hM.2)
  have hg : (∀ p ∉ M.primeFactors, g p = 1) ∧
      (∀ p ∈ M.primeFactors, (g p) ^ (p ^ M.factorization p) = 1) ∧
      z = ∏ p ∈ M.primeFactors, g p :=
    (Classical.choose_spec (root_prime_factor_exists_unique M hM.1 z hM.2)).1
  -- Lift both f and g to level K = M * N!
  set K := M * N
  have hK : 0 < K := Nat.mul_pos hM.1 hN
  have hzK : z ^ K = 1 := by simp only [K, pow_mul, hM.2, one_pow]
  have huniq := root_prime_factor_exists_unique K hK z hzK
  have hM_sub : M.primeFactors ⊆ K.primeFactors := Nat.primeFactors_mono (dvd_mul_right M N) (Nat.ne_of_gt hK)
  have hN_sub : N.primeFactors ⊆ K.primeFactors := Nat.primeFactors_mono (dvd_mul_left N M) (Nat.ne_of_gt hK)
  have hg_K : (∀ p ∉ K.primeFactors, g p = 1) ∧
      (∀ p ∈ K.primeFactors, (g p) ^ (p ^ K.factorization p) = 1) ∧
      z = ∏ p ∈ K.primeFactors, g p := by
    refine ⟨fun p hp => hg.1 p (fun h => hp (hM_sub h)), fun p hp => ?_, ?_⟩
    · by_cases hpM : p ∈ M.primeFactors
      · have hle : M.factorization p ≤ K.factorization p :=
          (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hM.1) (Nat.ne_of_gt hK)).mpr (dvd_mul_right M N) p
        have hdvd : p ^ M.factorization p ∣ p ^ K.factorization p := Nat.pow_dvd_pow p hle
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, pow_mul, hg.2.1 p hpM, one_pow]
      · rw [hg.1 p hpM, one_pow]
    · rw [hg.2.2]
      exact Finset.prod_subset hM_sub (fun p _ hnp => hg.1 p hnp)
  have hf_K : (∀ p ∉ K.primeFactors, f p = 1) ∧
      (∀ p ∈ K.primeFactors, (f p) ^ (p ^ K.factorization p) = 1) ∧
      z = ∏ p ∈ K.primeFactors, f p := by
    refine ⟨fun p hp => hf_out p (fun h => hp (hN_sub h)), fun p hp => ?_, ?_⟩
    · by_cases hpN : p ∈ N.primeFactors
      · have hle : N.factorization p ≤ K.factorization p :=
          (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hN) (Nat.ne_of_gt hK)).mpr (dvd_mul_left N M) p
        have hdvd : p ^ N.factorization p ∣ p ^ K.factorization p := Nat.pow_dvd_pow p hle
        obtain ⟨t, ht⟩ := hdvd
        rw [ht, pow_mul, hf_pow p hpN, one_pow]
      · rw [hf_out p hpN, one_pow]
    · rw [hf_prod]
      exact Finset.prod_subset hN_sub (fun p _ hnp => hf_out p hnp)
  have hfg : g = f := (huniq.unique hg_K hf_K)
  have hprod_g : ∏ p ∈ M.primeFactors, psiP p (g p) = ∏ p ∈ K.primeFactors, psiP p (g p) :=
    Finset.prod_subset hM_sub fun p _ hnp => by rw [hg.1 p hnp, psiP_one]
  have hprod_f : ∏ p ∈ N.primeFactors, psiP p (f p) = ∏ p ∈ K.primeFactors, psiP p (f p) :=
    Finset.prod_subset hN_sub fun p _ hnp => by rw [hf_out p hnp, psiP_one]
  rw [hprod_g, hfg, ← hprod_f]

/-! ## Section 4: `ℚ`-Linear Map `Ψ_N : ℚ(ζ_N) →ₗ[ℚ] ERat` Extending `psiRoot` -/

/-- For every `N ≥ 1`, there exists a `ℚ`-linear map `L : ℚ⟮ζ_N⟯ →ₗ[ℚ] ERat` whose value on every
    `N`-th root of unity `z ∈ ℚ⟮ζ_N⟯` equals `psiRoot z`! -/
lemma exists_linear_on_cyclotomic (N : ℕ) (hN : 0 < N) :
    ∃ L : IntermediateField.adjoin ℚ ({zeta N} : Set ℂ) →ₗ[ℚ] ERat,
      ∀ (z : ℂ) (_hz : z ^ N = 1) (hmem : z ∈ IntermediateField.adjoin ℚ ({zeta N} : Set ℂ)),
        L ⟨z, hmem⟩ = psiRoot z := by
  classical
  have hN_ne : N ≠ 0 := Nat.ne_of_gt hN
  set ζ := zeta N
  have hprim : IsPrimitiveRoot ζ N := zeta_isPrimitiveRoot hN_ne
  set K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  -- Index set I_N = Π p : N.primeFactors, Fin (Nat.totient (p ^ N.factorization p))
  let P := N.primeFactors
  let q : ℕ → ℕ := fun p => p ^ N.factorization p
  let ι := (p : P) → Fin (Nat.totient (q p.1))
  -- Basis element b(r) = ∏ p : P, zeta(q p) ^ (r p) inside K!
  have hqp_dvd : ∀ p : P, q p.1 ∣ N := fun p => Nat.ordProj_dvd N p.1
  have hqp_pos : ∀ p : P, 0 < q p.1 := fun p =>
    pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  have hzeta_mem : ∀ p : P, zeta (q p.1) ∈ K := by
    intro p
    obtain ⟨m, hm⟩ := hqp_dvd p
    have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hN_ne hm
    have hpow : ζ ^ m = zeta (q p.1) := by
      have h1 : N = m * q p.1 := by linarith
      have h2 := zeta_pow_mul_cancel (d := m) (n := q p.1) (r := 1) hm_ne (Nat.ne_of_gt (hqp_pos p))
      simp only [mul_one, pow_one] at h2
      simpa [ζ, h1] using h2
    rw [← hpow]
    exact pow_mem (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)) m
  let b : ι → K := fun r =>
    ∏ p : P, (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ (r p).val
  -- Step 1: Card ι = finrank ℚ K (= N.totient)!
  have hcard_ι : Fintype.card ι = N.totient := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    have hprod_tot : ∏ p ∈ P, Nat.totient (q p) = N.totient := by
      have hprodN : N = ∏ p ∈ P, q p := Nat.prod_primeFactors_pow_factorization hN_ne
      conv_rhs => rw [hprodN]
      have hpair : (P : Set ℕ).Pairwise (fun a b => Nat.Coprime (q a) (q b)) := by
        intro a ha b hb hab
        have ha_pr := Nat.prime_of_mem_primeFactors ha
        have hb_pr := Nat.prime_of_mem_primeFactors hb
        exact ((ha_pr.coprime_iff_not_dvd.mpr fun hd =>
          hab ((Nat.prime_dvd_prime_iff_eq ha_pr hb_pr).mp hd)).pow_left _).pow_right _
      -- Induction on a Finset of pairwise coprime numbers!
      have htot_prod : ∀ S : Finset ℕ,
          (S : Set ℕ).Pairwise (fun a b => Nat.Coprime (q a) (q b)) →
          ∏ p ∈ S, Nat.totient (q p) = (∏ p ∈ S, q p).totient := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hp
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hcop_a : Nat.Coprime (q a) (∏ x ∈ s, q x) :=
            Nat.Coprime.prod_right fun x hx =>
              hp (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
          rw [Nat.totient_mul hcop_a, ih (hp.mono (Finset.subset_insert a s))]
      exact htot_prod P hpair
    rw [← hprod_tot]
    exact Finset.prod_coe_sort P (fun p => (q p).totient)
  have hfinrank : Module.finrank ℚ K = N.totient := by
    have hirr : Irreducible (Polynomial.cyclotomic N ℚ) := Polynomial.cyclotomic.irreducible_rat hN
    have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr hN_ne⟩
    have hmin : minpoly ℚ ζ = Polynomial.cyclotomic N ℚ :=
      (hprim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
    have hint : IsIntegral ℚ ζ :=
      ⟨Polynomial.cyclotomic N ℚ, Polynomial.cyclotomic.monic N ℚ, by
        rw [← hmin]; exact minpoly.aeval ℚ ζ⟩
    have hfr := IntermediateField.adjoin.finrank hint
    rw [hmin, Polynomial.natDegree_cyclotomic] at hfr
    exact hfr
  -- Step 2: Every prime-power root zeta(q p)^k lies in the ℚ-span of {zeta(q p)^r : r < φ(q p)},
  -- and its coefficients satisfy the exact psiP relation!
  -- Even better: define a ℚ-linear reduction for each p : P:
  -- For any r : ℕ, zeta(q p)^r = ∑ j : Fin (φ(q p)), c_p(r, j) * zeta(q p)^j
  -- AND psiP p (zeta(q p)^r) = ∑ j : Fin (φ(q p)), c_p(r, j) * psiP p (zeta(q p)^j)!
  have hreduce_p : ∀ (p : P) (k : ℕ),
      ∃ coeff : Fin (Nat.totient (q p.1)) → ℚ,
        ((⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ k =
          ∑ j : Fin (Nat.totient (q p.1)), coeff j • ((⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ j.val)) ∧
        (psiP p.1 ((zeta (q p.1)) ^ k) =
          ∑ j : Fin (Nat.totient (q p.1)), coeff j • psiP p.1 ((zeta (q p.1)) ^ j.val)) := by
    intro p k
    have hp_pr : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have ha_pos : 1 ≤ N.factorization p.1 :=
      (hp_pr.dvd_iff_one_le_factorization hN_ne).mp (Nat.mem_primeFactors.mp p.2).2.1
    set a := N.factorization p.1
    have htot : Nat.totient (q p.1) = (p.1 - 1) * p.1 ^ (a - 1) := by
      simp only [q]
      rw [show a = (a - 1) + 1 by omega, Nat.totient_prime_pow hp_pr (by omega)]
      simp only [Nat.add_sub_cancel]; ring
    -- First reduce k mod q p.1!
    have hpow_mod : (zeta (q p.1)) ^ k = (zeta (q p.1)) ^ (k % q p.1) := by
      have hprim_p := zeta_isPrimitiveRoot (Nat.ne_of_gt (hqp_pos p))
      conv_lhs => rw [← Nat.div_add_mod k (q p.1)]
      rw [pow_add, pow_mul, hprim_p.pow_eq_one, one_pow, one_mul]
    have hmod_pow : (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ k =
        (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ (k % q p.1) := by
      ext
      simp only [IntermediateField.coe_pow]
      exact hpow_mod
    have hmod_psi : psiP p.1 ((zeta (q p.1)) ^ k) = psiP p.1 ((zeta (q p.1)) ^ (k % q p.1)) := by
      rw [hpow_mod]
    rw [hmod_pow, hmod_psi]
    set r := k % q p.1
    have hr_lt : r < q p.1 := Nat.mod_lt k (hqp_pos p)
    by_cases hr_small : r < Nat.totient (q p.1)
    · -- Already in basis!
      refine ⟨fun j => if j.val = r then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single ⟨r, hr_small⟩]
        · simp
        · intro j _ hne; have : j.val ≠ r := fun h => hne (Fin.ext h); simp [this]
        · intro hnt; exact absurd (Finset.mem_univ _) hnt
      · rw [Finset.sum_eq_single ⟨r, hr_small⟩]
        · simp
        · intro j _ hne; have : j.val ≠ r := fun h => hne (Fin.ext h); simp [this]
        · intro hnt; exact absurd (Finset.mem_univ _) hnt
    · -- r = (p - 1) * p^(a-1) + t with t < p^(a-1)!
      set t := r - (p.1 - 1) * p.1 ^ (a - 1)
      have ht_lt : t < p.1 ^ (a - 1) := by
        have hpa : q p.1 = p.1 * p.1 ^ (a - 1) := by
          change p.1 ^ a = p.1 * p.1 ^ (a - 1)
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        have h1 : (p.1 - 1) * p.1 ^ (a - 1) + p.1 ^ (a - 1) = p.1 * p.1 ^ (a - 1) := by
          cases hp1 : p.1 with
          | zero => exact absurd hp1 hp_pr.ne_zero
          | succ p' => simp; ring
        omega
      have hr_eq : r = (p.1 - 1) * p.1 ^ (a - 1) + t := by omega
      -- Use cyclotomic relation: ∑_{d < p} zeta(p^a)^(d * p^(a-1) + t) = 0!
      have hcyc_K : ∑ d ∈ Finset.range p.1,
          (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ (d * p.1 ^ (a - 1) + t) = 0 := by
        ext
        simp only [AddSubmonoidClass.coe_finsetSum, IntermediateField.coe_pow,
          ZeroMemClass.coe_zero]
        have hprim_p := zeta_isPrimitiveRoot (Nat.ne_of_gt (hqp_pos p))
        have hcyc0 : Polynomial.aeval (zeta (q p.1)) (Polynomial.cyclotomic (q p.1) ℚ) = 0 := by
          have := hprim_p.isRoot_cyclotomic (hqp_pos p)
          simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
            Polynomial.map_cyclotomic] using this
        have hgeom : Polynomial.cyclotomic (q p.1) ℚ =
            ∑ d ∈ Finset.range p.1, (Polynomial.X ^ p.1 ^ (a - 1)) ^ d := by
          have h1 : q p.1 = p.1 ^ ((a - 1) + 1) := by
            change p.1 ^ a = p.1 ^ ((a - 1) + 1); congr 1; omega
          rw [h1]
          exact Polynomial.cyclotomic_prime_pow_eq_geom_sum hp_pr
        rw [hgeom, map_sum] at hcyc0
        have hsum0 : ∑ d ∈ Finset.range p.1, (zeta (q p.1)) ^ (d * p.1 ^ (a - 1)) = 0 := by
          simpa [map_pow, Polynomial.aeval_X, ← pow_mul, mul_comm] using hcyc0
        have hmul : ∑ d ∈ Finset.range p.1, (zeta (q p.1)) ^ (d * p.1 ^ (a - 1) + t) =
            (∑ d ∈ Finset.range p.1, (zeta (q p.1)) ^ (d * p.1 ^ (a - 1))) * (zeta (q p.1)) ^ t := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by rw [pow_add]
        rw [hmul, hsum0, zero_mul]
      have hcyc_psi : ∑ d ∈ Finset.range p.1, psiP p.1 ((zeta (q p.1)) ^ (d * p.1 ^ (a - 1) + t)) = 0 :=
        sum_psiP_coset_eq_zero p.1 hp_pr a ha_pos t ht_lt
      -- Split off d = p - 1 from both sums!
      have hrng : p.1 = (p.1 - 1) + 1 := by have := hp_pr.two_le; omega
      have hK_eq : (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ r =
          - ∑ d ∈ Finset.range (p.1 - 1),
              (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ (d * p.1 ^ (a - 1) + t) := by
        have hsplit : ∑ d ∈ Finset.range p.1,
            (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ (d * p.1 ^ (a - 1) + t) =
            (∑ d ∈ Finset.range (p.1 - 1),
              (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ (d * p.1 ^ (a - 1) + t)) +
            (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ ((p.1 - 1) * p.1 ^ (a - 1) + t) := by
          rw [← Finset.sum_range_succ, ← hrng]
        rw [hsplit] at hcyc_K
        rw [hr_eq]
        exact eq_neg_of_add_eq_zero_right hcyc_K
      have hpsi_eq : psiP p.1 ((zeta (q p.1)) ^ r) =
          - ∑ d ∈ Finset.range (p.1 - 1),
              psiP p.1 ((zeta (q p.1)) ^ (d * p.1 ^ (a - 1) + t)) := by
        have hsplit : ∑ d ∈ Finset.range p.1,
            psiP p.1 ((zeta (q p.1)) ^ (d * p.1 ^ (a - 1) + t)) =
            (∑ d ∈ Finset.range (p.1 - 1),
              psiP p.1 ((zeta (q p.1)) ^ (d * p.1 ^ (a - 1) + t))) +
            psiP p.1 ((zeta (q p.1)) ^ ((p.1 - 1) * p.1 ^ (a - 1) + t)) := by
          rw [← Finset.sum_range_succ, ← hrng]
        rw [hsplit] at hcyc_psi
        rw [hr_eq]
        exact eq_neg_of_add_eq_zero_right hcyc_psi
      -- Express as a sum over Fin (φ(q p)) with coeff = -1 at d * p^(a-1) + t, else 0!
      let coeff : Fin (Nat.totient (q p.1)) → ℚ :=
        fun j => if j.val % p.1 ^ (a - 1) = t then -1 else 0
      refine ⟨coeff, ?_, ?_⟩
      · rw [hK_eq, ← Finset.sum_neg_distrib]
        symm
        rw [← Finset.sum_filter_of_ne (p := fun j : Fin (Nat.totient (q p.1)) => j.val % p.1 ^ (a - 1) = t)
          (fun j _ h => by simp only [coeff] at h; split_ifs at h with hc; exact hc; simp at h)]
        refine Finset.sum_bij (fun j _ => j.val / p.1 ^ (a - 1)) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_range]
          have hj_lt : j.val < (p.1 - 1) * p.1 ^ (a - 1) := by rw [← htot]; exact j.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        · intro j1 hj1 j2 hj2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have h1 := Nat.div_add_mod j1.val (p.1 ^ (a - 1))
          have h2 := Nat.div_add_mod j2.val (p.1 ^ (a - 1))
          exact Fin.ext (by rw [← h1, ← h2, heq, hj1, hj2])
        · intro d hd
          simp only [Finset.mem_range] at hd
          have hlt : d * p.1 ^ (a - 1) + t < Nat.totient (q p.1) := by
            rw [htot]
            have h1 : (d + 1) * p.1 ^ (a - 1) ≤ (p.1 - 1) * p.1 ^ (a - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            linarith
          refine ⟨⟨d * p.1 ^ (a - 1) + t, hlt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [mul_comm d, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
          · simp only
            rw [mul_comm d, Nat.mul_add_div (pow_pos hp_pr.pos _), Nat.div_eq_of_lt ht_lt, add_zero]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hdiv_eq : j.val / p.1 ^ (a - 1) * p.1 ^ (a - 1) + t = j.val := by
            rw [← hj, mul_comm]; exact Nat.div_add_mod j.val (p.1 ^ (a - 1))
          simp [coeff, hj, hdiv_eq]
      · rw [hpsi_eq, ← Finset.sum_neg_distrib]
        symm
        rw [← Finset.sum_filter_of_ne (p := fun j : Fin (Nat.totient (q p.1)) => j.val % p.1 ^ (a - 1) = t)
          (fun j _ h => by simp only [coeff] at h; split_ifs at h with hc; exact hc; simp at h)]
        refine Finset.sum_bij (fun j _ => j.val / p.1 ^ (a - 1)) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_range]
          have hj_lt : j.val < (p.1 - 1) * p.1 ^ (a - 1) := by rw [← htot]; exact j.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        · intro j1 hj1 j2 hj2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
          have h1 := Nat.div_add_mod j1.val (p.1 ^ (a - 1))
          have h2 := Nat.div_add_mod j2.val (p.1 ^ (a - 1))
          exact Fin.ext (by rw [← h1, ← h2, heq, hj1, hj2])
        · intro d hd
          simp only [Finset.mem_range] at hd
          have hlt : d * p.1 ^ (a - 1) + t < Nat.totient (q p.1) := by
            rw [htot]
            have h1 : (d + 1) * p.1 ^ (a - 1) ≤ (p.1 - 1) * p.1 ^ (a - 1) :=
              Nat.mul_le_mul_right _ (by omega)
            linarith
          refine ⟨⟨d * p.1 ^ (a - 1) + t, hlt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [mul_comm d, Nat.mul_add_mod, Nat.mod_eq_of_lt ht_lt]
          · simp only
            rw [mul_comm d, Nat.mul_add_div (pow_pos hp_pr.pos _), Nat.div_eq_of_lt ht_lt, add_zero]
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hdiv_eq : j.val / p.1 ^ (a - 1) * p.1 ^ (a - 1) + t = j.val := by
            rw [← hj, mul_comm]; exact Nat.div_add_mod j.val (p.1 ^ (a - 1))
          simp [coeff, hj, hdiv_eq]
  -- Step 3: Using hreduce_p, show EVERY N-th root of unity z (as an element of K) lies in span ℚ (range b)
  -- AND expand both z and psiRoot z with the SAME coefficients!
  have hroot_expand : ∀ (z : ℂ) (hz : z ^ N = 1) (hmem : z ∈ K),
      ∃ C : ι → ℚ,
        (⟨z, hmem⟩ : K) = ∑ r : ι, C r • b r ∧
        psiRoot z = ∑ r : ι, C r • (∏ p : P, psiP p.1 ((zeta (q p.1)) ^ (r p).val)) := by
    intro z hz hmem
    obtain ⟨f, ⟨hf_out, hf_pow, hf_prod⟩, _⟩ := root_prime_factor_exists_unique N hN z hz
    -- Express each f p = zeta(q p) ^ (e p)
    have hex_e : ∀ p : P, ∃ e : ℕ, (zeta (q p.1)) ^ e = f p := by
      intro p
      have hprim_p := zeta_isPrimitiveRoot (Nat.ne_of_gt (hqp_pos p))
      have : NeZero (q p.1) := ⟨Nat.ne_of_gt (hqp_pos p)⟩
      obtain ⟨e, _, he⟩ := hprim_p.eq_pow_of_pow_eq_one (hf_pow p.1 p.2)
      exact ⟨e, he⟩
    choose e he using hex_e
    choose coeff hcoeffK hcoeffP using fun p : P => hreduce_p p (e p)
    let C : ι → ℚ := fun r => ∏ p : P, coeff p (r p)
    refine ⟨C, ?_, ?_⟩
    · -- Product of sums = sum of products over Π p : P, Fin (φ(q p))!
      have hzK : (⟨z, hmem⟩ : K) = ∏ p : P, (⟨zeta (q p.1), hzeta_mem p⟩ : K) ^ (e p) := by
        ext
        simp only [SubmonoidClass.coe_finsetProd, IntermediateField.coe_pow]
        rw [hf_prod, ← Finset.prod_coe_sort]
        refine Finset.prod_congr rfl fun p _ => (he p).symm
      rw [hzK]
      simp_rw [hcoeffK]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [C, b]
      rw [Finset.prod_smul]
    · rw [psiRoot_eq_prod hN hz f hf_out hf_pow hf_prod, ← Finset.prod_coe_sort]
      have hterm : ∀ p : P, psiP p.1 (f p.1) =
          ∑ j : Fin (Nat.totient (q p.1)), coeff p j • psiP p.1 ((zeta (q p.1)) ^ j.val) := by
        intro p; rw [← he p, hcoeffP p]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [C]
      -- Show ∏ p, (coeff p (r p) • v p) = (∏ p, coeff p (r p)) • (∏ p, v p) in ERat!
      have hsmul_prod : ∀ (s : Finset P) (g : P → ℚ) (v : P → ERat),
          ∏ p ∈ s, (g p • v p) = (∏ p ∈ s, g p) • (∏ p ∈ s, v p) := by
        intro s g v
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, ih]
          have hsmul_a : ∀ (c : ℚ) (u : ERat), (c • u).a = c * u.a := fun _ _ => rfl
          have hsmul_b : ∀ (c : ℚ) (u : ERat), (c • u).b = c * u.b := fun _ _ => rfl
          have hmul_a : ∀ u w : ERat, (u * w).a = u.a * w.a - u.b * w.b := fun _ _ => rfl
          have hmul_b : ∀ u w : ERat, (u * w).b = u.a * w.b + u.b * w.a - u.b * w.b := fun _ _ => rfl
          apply ERat.ext <;> simp only [hmul_a, hmul_b, hsmul_a, hsmul_b] <;> ring
      exact hsmul_prod Finset.univ (fun p => coeff p (r p))
        (fun p => psiP p.1 ((zeta (q p.1)) ^ (r p).val))
  -- Step 4: Show ⊤ ≤ Submodule.span ℚ (Set.range b)!
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    intro x _
    -- Since K = ℚ⟮ζ⟯ is algebraic, x is a ℚ-linear combination of powers of ζ (all N-th roots of unity!)
    have hirr : Irreducible (Polynomial.cyclotomic N ℚ) := Polynomial.cyclotomic.irreducible_rat hN
    have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr hN_ne⟩
    have hmin : minpoly ℚ ζ = Polynomial.cyclotomic N ℚ :=
      (hprim.minpoly_eq_cyclotomic_of_irreducible hirr).symm
    have hint : IsIntegral ℚ ζ :=
      ⟨Polynomial.cyclotomic N ℚ, Polynomial.cyclotomic.monic N ℚ, by
        rw [← hmin]; exact minpoly.aeval ℚ ζ⟩
    have hmem_adjoin : (x : ℂ) ∈ Algebra.adjoin ℚ ({ζ} : Set ℂ) := by
      have heq := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic
      have hx' : (x : ℂ) ∈ K.toSubalgebra := x.2
      rwa [heq] at hx'
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_adjoin
    obtain ⟨P_poly, hP_poly⟩ := hmem_adjoin
    have hx_sum : x = ∑ j ∈ Finset.range (P_poly.natDegree + 1),
        P_poly.coeff j • ((⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ : K) ^ j) := by
      ext
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, IntermediateField.coe_pow]
      rw [← hP_poly]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P_poly]
      simp [map_sum, Algebra.smul_def]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hzpow : (ζ ^ j) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    have hmem_j : ζ ^ j ∈ K := pow_mem (IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)) j
    obtain ⟨C, hC, _⟩ := hroot_expand (ζ ^ j) hzpow hmem_j
    have hcast : ((⟨ζ, IntermediateField.subset_adjoin ℚ {ζ} (Set.mem_singleton ζ)⟩ : K) ^ j) =
        ⟨ζ ^ j, hmem_j⟩ := by ext; simp
    rw [hcast, hC]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  -- Step 5: Build the ℚ-basis and define L := B.constr ℚ (fun r => ∏ p, psiP p (zeta(q p)^(r p)))!
  let B : Module.Basis ι ℚ K := basisOfTopLeSpanOfCardEqFinrank b htop (hcard_ι.trans hfinrank.symm)
  let vals : ι → ERat := fun r => ∏ p : P, psiP p.1 ((zeta (q p.1)) ^ (r p).val)
  refine ⟨B.constr ℚ vals, fun z hz hmem => ?_⟩
  obtain ⟨C, hCK, hCP⟩ := hroot_expand z hz hmem
  rw [hCK, map_sum]
  simp_rw [map_smul]
  have hBb : ∀ r : ι, B.constr ℚ vals (b r) = vals r := by
    intro r
    have : b r = B r := by simp [B]
    rw [this, Module.Basis.constr_basis]
  simp_rw [hBb]
  exact hCP.symm

/-! ## Section 5: Global Additive Homomorphism `rootModule →+ ZMod k` -/

/-- For any finite collection of elements in `rootModule`, there exists `N > 0` such that
    all of them belong to the `ℤ`-span of `N`-th roots of unity! -/
def rootSubgroupN (N : ℕ) : AddSubgroup ℂ :=
  AddSubgroup.closure {z : ℂ | z ^ N = 1}

lemma mem_rootSubgroupN_of_mem_rootModule (x : ℂ) (hx : x ∈ rootModule) :
    ∃ N : ℕ, 0 < N ∧ x ∈ rootSubgroupN N := by
  refine AddSubgroup.closure_induction
    (p := fun y _ => ∃ N : ℕ, 0 < N ∧ y ∈ rootSubgroupN N) ?_ ?_ ?_ ?_ hx
  · rintro z ⟨N, hN, hz⟩
    exact ⟨N, hN, AddSubgroup.subset_closure hz⟩
  · exact ⟨1, one_pos, zero_mem _⟩
  · rintro x y _ _ ⟨N1, hN1, hx1⟩ ⟨N2, hN2, hy2⟩
    refine ⟨N1 * N2, Nat.mul_pos hN1 hN2, add_mem ?_ ?_⟩
    · refine AddSubgroup.closure_mono (fun z hz => ?_) hx1
      change z ^ N1 = 1 at hz
      change z ^ (N1 * N2) = 1
      rw [pow_mul, hz, one_pow]
    · refine AddSubgroup.closure_mono (fun z hz => ?_) hy2
      change z ^ N2 = 1 at hz
      change z ^ (N1 * N2) = 1
      rw [mul_comm, pow_mul, hz, one_pow]
  · rintro x _ ⟨N, hN, hxN⟩
    exact ⟨N, hN, neg_mem hxN⟩

lemma rootSubgroupN_subset_adjoin (N : ℕ) (hN : 0 < N) :
    (rootSubgroupN N : Set ℂ) ⊆ (IntermediateField.adjoin ℚ ({zeta N} : Set ℂ) : Set ℂ) := by
  have hprim := zeta_isPrimitiveRoot (Nat.ne_of_gt hN)
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  intro x hx
  refine AddSubgroup.closure_induction
    (p := fun y _ => y ∈ IntermediateField.adjoin ℚ ({zeta N} : Set ℂ)) ?_ ?_ ?_ ?_ hx
  · intro z hz
    obtain ⟨i, _, hi⟩ := hprim.eq_pow_of_pow_eq_one hz
    rw [← hi]
    exact pow_mem (IntermediateField.subset_adjoin ℚ {zeta N} (Set.mem_singleton _)) i
  · exact zero_mem _
  · intro _ _ _ _ hx1 hy1; exact add_mem hx1 hy1
  · intro _ _ hx1; exact neg_mem hx1

/-- Existence of a global additive homomorphism `Ψ : rootModule →+ ERat` extending `psiRoot`
    and landing in `ℤ[ω] ⊂ ERat`. -/
lemma exists_global_hom_ERat :
    ∃ Ψ : rootModule →+ ERat,
      (∀ x : rootModule, ERat.isInt (Ψ x)) ∧
      (∀ z : ℂ, (hz : z ∈ rootsOfUnitySet) → Ψ ⟨z, AddSubgroup.subset_closure hz⟩ = psiRoot z) := by
  -- For each N > 0, choose the linear map L_N on ℚ⟮ζ_N⟯!
  have hL : ∀ N : ℕ, 0 < N →
      ∃ L : IntermediateField.adjoin ℚ ({zeta N} : Set ℂ) →ₗ[ℚ] ERat,
        ∀ (z : ℂ) (hz : z ^ N = 1) (hmem : z ∈ IntermediateField.adjoin ℚ ({zeta N} : Set ℂ)),
          L ⟨z, hmem⟩ = psiRoot z :=
    fun N hN => exists_linear_on_cyclotomic N hN
  choose L hL_spec using hL
  -- Any two L_{N1}, L_{N2} agree on x ∈ rootSubgroupN N1 ∩ rootSubgroupN N2!
  have hagree : ∀ (N1 N2 : ℕ) (h1 : 0 < N1) (h2 : 0 < N2) (x : ℂ)
      (hx1 : x ∈ rootSubgroupN N1) (hx2 : x ∈ rootSubgroupN N2),
      L N1 h1 ⟨x, rootSubgroupN_subset_adjoin N1 h1 hx1⟩ =
      L N2 h2 ⟨x, rootSubgroupN_subset_adjoin N2 h2 hx2⟩ := by
    intro N1 N2 h1 h2 x hx1 hx2
    set K := N1 * N2
    have hK : 0 < K := Nat.mul_pos h1 h2
    -- Show L N1 agrees with L K on all of rootSubgroupN N1!
    have hsub1 : ∀ {z : ℂ}, z ^ N1 = 1 → z ^ K = 1 := fun {z} hz => by
      change z ^ (N1 * N2) = 1; rw [pow_mul, hz, one_pow]
    have hsub2 : ∀ {z : ℂ}, z ^ N2 = 1 → z ^ K = 1 := fun {z} hz => by
      change z ^ (N1 * N2) = 1; rw [mul_comm, pow_mul, hz, one_pow]
    have hleft : ∀ y (hy : y ∈ rootSubgroupN N1),
        L N1 h1 ⟨y, rootSubgroupN_subset_adjoin N1 h1 hy⟩ =
        L K hK ⟨y, rootSubgroupN_subset_adjoin K hK
          (AddSubgroup.closure_mono (fun z hz => hsub1 hz) hy)⟩ := by
      intro y hy
      refine AddSubgroup.closure_induction
        (p := fun w hw =>
          L N1 h1 ⟨w, rootSubgroupN_subset_adjoin N1 h1 hw⟩ =
          L K hK ⟨w, rootSubgroupN_subset_adjoin K hK
            (AddSubgroup.closure_mono (fun z hz => hsub1 hz) hw)⟩)
        ?_ ?_ ?_ ?_ hy
      · intro z hz
        rw [hL_spec N1 h1 z hz, hL_spec K hK z (hsub1 hz)]
      · change L N1 h1 0 = L K hK 0; rw [map_zero, map_zero]
      · intro u v hu hv ihu ihv
        have huK : u ∈ rootSubgroupN K := AddSubgroup.closure_mono (fun z hz => hsub1 hz) hu
        have hvK : v ∈ rootSubgroupN K := AddSubgroup.closure_mono (fun z hz => hsub1 hz) hv
        have hsum1 : (⟨u + v, rootSubgroupN_subset_adjoin N1 h1 (add_mem hu hv)⟩ :
            IntermediateField.adjoin ℚ ({zeta N1} : Set ℂ)) =
          ⟨u, rootSubgroupN_subset_adjoin N1 h1 hu⟩ + ⟨v, rootSubgroupN_subset_adjoin N1 h1 hv⟩ := rfl
        have hsum2 : (⟨u + v, rootSubgroupN_subset_adjoin K hK (AddSubgroup.closure_mono (fun z hz => hsub1 hz) (add_mem hu hv))⟩ :
            IntermediateField.adjoin ℚ ({zeta K} : Set ℂ)) =
          ⟨u, rootSubgroupN_subset_adjoin K hK huK⟩ + ⟨v, rootSubgroupN_subset_adjoin K hK hvK⟩ := rfl
        rw [hsum1, hsum2, map_add, map_add, ihu, ihv]
      · intro u hu ihu
        have huK : u ∈ rootSubgroupN K := AddSubgroup.closure_mono (fun z hz => hsub1 hz) hu
        have hneg1 : (⟨-u, rootSubgroupN_subset_adjoin N1 h1 (neg_mem hu)⟩ :
            IntermediateField.adjoin ℚ ({zeta N1} : Set ℂ)) =
          -⟨u, rootSubgroupN_subset_adjoin N1 h1 hu⟩ := rfl
        have hneg2 : (⟨-u, rootSubgroupN_subset_adjoin K hK (AddSubgroup.closure_mono (fun z hz => hsub1 hz) (neg_mem hu))⟩ :
            IntermediateField.adjoin ℚ ({zeta K} : Set ℂ)) =
          -⟨u, rootSubgroupN_subset_adjoin K hK huK⟩ := rfl
        rw [hneg1, hneg2, map_neg, map_neg, ihu]
    have hright : ∀ y (hy : y ∈ rootSubgroupN N2),
        L N2 h2 ⟨y, rootSubgroupN_subset_adjoin N2 h2 hy⟩ =
        L K hK ⟨y, rootSubgroupN_subset_adjoin K hK
          (AddSubgroup.closure_mono (fun z hz => hsub2 hz) hy)⟩ := by
      intro y hy
      refine AddSubgroup.closure_induction
        (p := fun w hw =>
          L N2 h2 ⟨w, rootSubgroupN_subset_adjoin N2 h2 hw⟩ =
          L K hK ⟨w, rootSubgroupN_subset_adjoin K hK
            (AddSubgroup.closure_mono (fun z hz => hsub2 hz) hw)⟩)
        ?_ ?_ ?_ ?_ hy
      · intro z hz
        rw [hL_spec N2 h2 z hz, hL_spec K hK z (hsub2 hz)]
      · change L N2 h2 0 = L K hK 0; rw [map_zero, map_zero]
      · intro u v hu hv ihu ihv
        have huK : u ∈ rootSubgroupN K := AddSubgroup.closure_mono (fun z hz => hsub2 hz) hu
        have hvK : v ∈ rootSubgroupN K := AddSubgroup.closure_mono (fun z hz => hsub2 hz) hv
        have hsum1 : (⟨u + v, rootSubgroupN_subset_adjoin N2 h2 (add_mem hu hv)⟩ :
            IntermediateField.adjoin ℚ ({zeta N2} : Set ℂ)) =
          ⟨u, rootSubgroupN_subset_adjoin N2 h2 hu⟩ + ⟨v, rootSubgroupN_subset_adjoin N2 h2 hv⟩ := rfl
        have hsum2 : (⟨u + v, rootSubgroupN_subset_adjoin K hK (AddSubgroup.closure_mono (fun z hz => hsub2 hz) (add_mem hu hv))⟩ :
            IntermediateField.adjoin ℚ ({zeta K} : Set ℂ)) =
          ⟨u, rootSubgroupN_subset_adjoin K hK huK⟩ + ⟨v, rootSubgroupN_subset_adjoin K hK hvK⟩ := rfl
        rw [hsum1, hsum2, map_add, map_add, ihu, ihv]
      · intro u hu ihu
        have huK : u ∈ rootSubgroupN K := AddSubgroup.closure_mono (fun z hz => hsub2 hz) hu
        have hneg1 : (⟨-u, rootSubgroupN_subset_adjoin N2 h2 (neg_mem hu)⟩ :
            IntermediateField.adjoin ℚ ({zeta N2} : Set ℂ)) =
          -⟨u, rootSubgroupN_subset_adjoin N2 h2 hu⟩ := rfl
        have hneg2 : (⟨-u, rootSubgroupN_subset_adjoin K hK (AddSubgroup.closure_mono (fun z hz => hsub2 hz) (neg_mem hu))⟩ :
            IntermediateField.adjoin ℚ ({zeta K} : Set ℂ)) =
          -⟨u, rootSubgroupN_subset_adjoin K hK huK⟩ := rfl
        rw [hneg1, hneg2, map_neg, map_neg, ihu]
    rw [hleft x hx1, hright x hx2]
  -- Define Ψ : rootModule → ERat by choosing any N for x!
  let Ψfun : rootModule → ERat := fun x =>
    let hex := mem_rootSubgroupN_of_mem_rootModule x.1 x.2
    L (Classical.choose hex) (Classical.choose_spec hex).1
      ⟨x.1, rootSubgroupN_subset_adjoin _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2⟩
  have hΨ_eq : ∀ (x : rootModule) (N : ℕ) (hN : 0 < N) (hxN : x.1 ∈ rootSubgroupN N),
      Ψfun x = L N hN ⟨x.1, rootSubgroupN_subset_adjoin N hN hxN⟩ := by
    intro x N hN hxN
    exact hagree _ N _ hN x.1
      (Classical.choose_spec (mem_rootSubgroupN_of_mem_rootModule x.1 x.2)).2 hxN
  let Ψ : rootModule →+ ERat :=
    { toFun := Ψfun
      map_zero' := by
        rw [hΨ_eq 0 1 one_pos (zero_mem _)]
        exact map_zero (L 1 one_pos)
      map_add' := fun x y => by
        obtain ⟨N1, h1, hx1⟩ := mem_rootSubgroupN_of_mem_rootModule x.1 x.2
        obtain ⟨N2, h2, hy2⟩ := mem_rootSubgroupN_of_mem_rootModule y.1 y.2
        set K := N1 * N2
        have hK : 0 < K := Nat.mul_pos h1 h2
        have hxK : x.1 ∈ rootSubgroupN K :=
          AddSubgroup.closure_mono (fun z hz => by
            change z ^ N1 = 1 at hz; change z ^ (N1 * N2) = 1; rw [pow_mul, hz, one_pow]) hx1
        have hyK : y.1 ∈ rootSubgroupN K :=
          AddSubgroup.closure_mono (fun z hz => by
            change z ^ N2 = 1 at hz; change z ^ (N1 * N2) = 1; rw [mul_comm, pow_mul, hz, one_pow]) hy2
        rw [hΨ_eq (x + y) K hK (add_mem hxK hyK), hΨ_eq x K hK hxK, hΨ_eq y K hK hyK]
        exact map_add (L K hK)
          ⟨x.1, rootSubgroupN_subset_adjoin K hK hxK⟩
          ⟨y.1, rootSubgroupN_subset_adjoin K hK hyK⟩ }
  refine ⟨Ψ, ?_, ?_⟩
  · intro x
    obtain ⟨N, hN, hxN⟩ := mem_rootSubgroupN_of_mem_rootModule x.1 x.2
    change ERat.isInt (Ψfun x)
    rw [hΨ_eq x N hN hxN]
    refine AddSubgroup.closure_induction
      (p := fun w hw => ERat.isInt (L N hN ⟨w, rootSubgroupN_subset_adjoin N hN hw⟩))
      ?_ ?_ ?_ ?_ hxN
    · intro z hz
      rw [hL_spec N hN z hz]
      exact ERat.isInt_of_isSixUnit (psiRoot_isSixUnit z)
    · change ERat.isInt (L N hN 0); rw [map_zero]; exact ERat.isInt_zero
    · intro u v hu hv ihu ihv
      have : L N hN ⟨u + v, rootSubgroupN_subset_adjoin N hN (add_mem hu hv)⟩ =
          L N hN ⟨u, rootSubgroupN_subset_adjoin N hN hu⟩ +
          L N hN ⟨v, rootSubgroupN_subset_adjoin N hN hv⟩ :=
        map_add (L N hN)
          ⟨u, rootSubgroupN_subset_adjoin N hN hu⟩
          ⟨v, rootSubgroupN_subset_adjoin N hN hv⟩
      rw [this]; exact ERat.isInt_add ihu ihv
    · intro u hu ihu
      have : L N hN ⟨-u, rootSubgroupN_subset_adjoin N hN (neg_mem hu)⟩ =
          - L N hN ⟨u, rootSubgroupN_subset_adjoin N hN hu⟩ :=
        map_neg (L N hN) ⟨u, rootSubgroupN_subset_adjoin N hN hu⟩
      rw [this]; exact ERat.isInt_neg ihu
  · intro z hz
    rcases hz with ⟨N, hN, hzN⟩
    have hz' : z ∈ rootsOfUnitySet := ⟨N, hN, hzN⟩
    change Ψfun ⟨z, AddSubgroup.subset_closure hz'⟩ = psiRoot z
    rw [hΨ_eq ⟨z, AddSubgroup.subset_closure hz'⟩ N hN (AddSubgroup.subset_closure hzN)]
    exact hL_spec N hN z hzN _

end RootsOfUnityHom

theorem OMA.solution : type_of% @OMA.S_mo_245346.main := by
  intro k hk
  obtain ⟨Ψ, hInt, hRoot⟩ := RootsOfUnityHom.exists_global_hom_ERat
  let φ : OMA.S_mo_245346.rootModule →+ ZMod k :=
    { toFun := fun x => RootsOfUnityHom.ERat.projZMod k (Ψ x)
      map_zero' := by simp [RootsOfUnityHom.ERat.projZMod]
      map_add' := fun x y => by
        rw [map_add]
        exact RootsOfUnityHom.ERat.projZMod_add k (hInt x) (hInt y) }
  refine ⟨φ, fun z hz => ?_⟩
  change RootsOfUnityHom.ERat.projZMod k (Ψ ⟨z, _⟩) ≠ 0
  rw [hRoot z hz]
  exact RootsOfUnityHom.ERat.projZMod_ne_zero_of_isSixUnit hk (RootsOfUnityHom.psiRoot_isSixUnit z)
