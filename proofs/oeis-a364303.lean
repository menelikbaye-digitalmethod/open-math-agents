import OMAStatements.S_oeis_a364303
import Mathlib
-- oeis-a364303: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-! Jacobsthal-Kazandzidis type congruence C(a p^r, b p^r) = C(a p^(r-1), b p^(r-1)) mod p^(3r), p >= 5. Base lemmas adapted from proofs/oeis-a375180.R1.H4.lean. -/

namespace LtsJacobsthal
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- `D p e x` : the rational `x` lies in `p^e * ℤ_(p)`. -/
def D (p e : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ)

lemma D.zero (e : ℕ) : D p e 0 := ⟨0, 1, hp.out.not_dvd_one, by simp⟩

omit hp in
lemma D.neg {e : ℕ} {x : ℚ} (hx : D p e x) : D p e (-x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  exact ⟨-a, b, hb, by push_cast; linear_combination -h⟩

lemma D.add {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x + y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (b' : ℚ) * h + (b : ℚ) * h'

lemma D.sub {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma D.mul {e f : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * a', b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    rw [pow_add]
    linear_combination (y * (b' : ℚ)) * h + ((p : ℚ) ^ e * (a : ℚ)) * h'

omit hp in
lemma D.le {e f : ℕ} {x : ℚ} (hx : D p e x) (hfe : f ≤ e) : D p f x := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hfe
  exact ⟨(p : ℤ) ^ c * a, b, hb, by push_cast; rw [h, pow_add]; ring⟩

lemma D.int (z : ℤ) : D p 0 (z : ℚ) := ⟨z, 1, hp.out.not_dvd_one, by simp⟩

lemma D.nat (n : ℕ) : D p 0 (n : ℚ) := ⟨(n : ℤ), 1, hp.out.not_dvd_one, by simp⟩

lemma D.one : D p 0 (1 : ℚ) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.ppow (e : ℕ) : D p e ((p : ℚ) ^ e) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.mul0 {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p 0 y) : D p e (x * y) :=
  (hx.mul hy).le (by omega)

lemma D.mul0' {e : ℕ} {x y : ℚ} (hy : D p 0 y) (hx : D p e x) : D p e (y * x) :=
  (hy.mul hx).le (by omega)

omit hp in
lemma D.inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h
    apply hu
    have h0 : u = 0 := by exact_mod_cast h
    rw [h0]; exact dvd_zero p
  exact ⟨1, u, hu, by rw [inv_mul_cancel₀ hu0]; simp⟩

lemma D.sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (D p e) (fun _ _ ha hb => ha.add hb) (D.zero e) h

lemma D.pow {e : ℕ} {x : ℚ} (hx : D p e x) (n : ℕ) : D p (e * n) (x ^ n) := by
  induction n with
  | zero => simpa using (D.one (p := p))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

lemma D.cancel {e c : ℕ} {x : ℚ} (h : D p (e + c) ((p : ℚ) ^ c * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, b, hb, ?_⟩
  have hpc : ((p : ℚ) ^ c) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply mul_left_cancel₀ hpc
  rw [pow_add] at h
  linear_combination h

lemma D.ucancel {e u : ℕ} {x : ℚ} (hu : ¬ p ∣ u) (h : D p e ((u : ℚ) * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, u * b, ?_, by push_cast; linear_combination h⟩
  intro hd
  rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
  · exact hu h1
  · exact hb h1

lemma D.dvd {e : ℕ} {z : ℤ} (h : D p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  obtain ⟨a, b, hb, h⟩ := h
  have h2 : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast h
  have hc : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
    have h3 : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hb)
    have h4 := Nat.isCoprime_iff_coprime.mpr h3
    simpa using h4
  exact hc.dvd_of_dvd_mul_right ⟨a, h2⟩

/-! ### index sets -/

/-- the integers `0 < i < L` prime to `p` -/
def U (p L : ℕ) : Finset ℕ := (Finset.range L).filter (fun i => ¬ p ∣ i)

lemma mem_U {p L i : ℕ} : i ∈ U p L ↔ i < L ∧ ¬ p ∣ i := by
  simp [U]

omit hp in
lemma sum_U_blocks {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) (t : ℕ) :
    ∑ i ∈ U p (t * q), f i = ∑ h ∈ Finset.range t, ∑ u ∈ U p q, f (h * q + u) := by
  induction t with
  | zero => simp [U]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold U
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_one_mul,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p ∣ t * q + x ↔ p ∣ x := Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)
    simp only [h1]

lemma prod_range_mul_split {M : Type*} [CommMonoid M] (m n : ℕ) (hm : 0 < m)
    (f : ℕ → M) :
    ∏ k ∈ Finset.range (m * n), f k =
      (∏ k ∈ (Finset.range (m * n)).filter (fun k => ¬ m ∣ k), f k) *
        ∏ c ∈ Finset.range n, f (m * c) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (m * n)) (fun k => m ∣ k), mul_comm]
  congr 1
  have h1 : (Finset.range (m * n)).filter (fun k => m ∣ k) =
      (Finset.range n).image (fun c => m * c) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, c, rfl⟩
      exact ⟨c, lt_of_mul_lt_mul_left hk (Nat.zero_le m), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right m c⟩
  rw [h1, Finset.prod_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hm h

/-! ### binomials as products -/

/-- `Gp n m = ∏_{0 < i < m} (1 - n / i)` (the factor `i = 0` is `1`). -/
def Gp (n : ℚ) (m : ℕ) : ℚ := ∏ i ∈ Finset.range m, (1 - n / (i : ℚ))

omit hp in
lemma choose_mul_eq (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n : ℚ) * (-1) ^ k * Gp n (k + 1) := by
  induction k with
  | zero => simp [Gp]
  | succ k ih =>
    have h1 : (n.choose (k + 1 + 1) : ℚ) * ((k : ℚ) + 1 + 1) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by
      rcases le_or_gt (k + 1) n with h | h
      · have h2 := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq n (k + 1))
        push_cast [Nat.cast_sub h] at h2
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1 + 1), Nat.choose_eq_zero_of_lt h]
        simp
    have hG : Gp n (k + 1 + 1) = Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1)) := by
      unfold Gp
      rw [Finset.prod_range_succ]
      push_cast
      ring
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h3 : (n : ℚ) * (-1) ^ (k + 1) * (Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1))) =
        ((n : ℚ) * (-1) ^ k * Gp n (k + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) := by
      field_simp
      ring
    have h4 : ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by
      field_simp
    push_cast
    rw [hG, h3, ← ih, h4, ← h1]

omit hp in
lemma choose_mul_eq' (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℚ) * (k : ℚ) = -((n : ℚ) * (-1) ^ k * Gp n k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := choose_mul_eq n k'
  push_cast
  rw [h, pow_succ]
  ring

/-- `R p x L = ∏_{0 < i < L, p ∤ i} (1 - x / i)` -/
def R (p : ℕ) (x : ℚ) (L : ℕ) : ℚ := ∏ i ∈ U p L, (1 - x / (i : ℚ))

omit hp in
lemma Gp_split (hp0 : 0 < p) (x : ℚ) (j : ℕ) :
    Gp x (p * j) = R p x (p * j) * Gp (x / p) j := by
  unfold Gp R U
  rw [prod_range_mul_split p j hp0]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  push_cast
  rw [div_div]

lemma choose_ratio (hp2 : p ≠ 2) (n j : ℕ) :
    ((p * n).choose (p * j) : ℚ) = (n.choose j : ℚ) * R p ((p * n : ℕ) : ℚ) (p * j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [R, U]
  have hp0 : 0 < p := hp.out.pos
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h1 := choose_mul_eq' (p * n) (p * j) (by nlinarith)
  have h2 := choose_mul_eq' n j hj
  have h3 := Gp_split hp0 ((p * n : ℕ) : ℚ) j
  have h4 : ((p * n : ℕ) : ℚ) / (p : ℚ) = (n : ℚ) := by
    push_cast
    field_simp
  have h5 : (-1 : ℚ) ^ (p * j) = (-1) ^ j := by
    rw [pow_mul, hodd.neg_one_pow]
  rw [h3, h4, h5] at h1
  have hpj : ((p * j : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p * j := Nat.mul_pos hp0 hj
    positivity
  have hj0 : (j : ℚ) ≠ 0 := by positivity
  have hpq : (p : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hpj
  rw [h1]
  push_cast
  have h6 : (n : ℚ) * (-1) ^ j * Gp n j = -((n.choose j : ℚ) * (j : ℚ)) := by rw [h2]; ring
  linear_combination (-(p : ℚ) * R p ((p : ℚ) * (n : ℚ)) (p * j)) * h6

/-! ### expansions of `1/(u+a)^j` -/

lemma D.pow0 {x : ℚ} (hx : D p 0 x) (n : ℕ) : D p 0 (x ^ n) :=
  (hx.pow n).le (Nat.zero_le _)

lemma D.two : D p 0 (2 : ℚ) := by simpa using D.nat (p := p) 2

lemma D.three : D p 0 (3 : ℚ) := by simpa using D.nat (p := p) 3

lemma exp1_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (4 * s) (v⁻¹ - (u⁻¹ - a * u⁻¹ ^ 2 + a ^ 2 * u⁻¹ ^ 3 - a ^ 3 * u⁻¹ ^ 4)) := by
  have h1 : v⁻¹ - (u⁻¹ - a * u⁻¹ ^ 2 + a ^ 2 * u⁻¹ ^ 3 - a ^ 3 * u⁻¹ ^ 4) =
      a ^ 4 * u⁻¹ ^ 4 * v⁻¹ := by
    subst h
    field_simp
    ring
  rw [h1]
  exact (((ha.pow 4).mul0 (hu.pow0 4)).mul0 hv).le (by omega)

lemma exp2_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hu' : D p 0 u) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (2 * s) (v⁻¹ ^ 2 - (u⁻¹ ^ 2 - 2 * a * u⁻¹ ^ 3)) := by
  have h1 : v⁻¹ ^ 2 - (u⁻¹ ^ 2 - 2 * a * u⁻¹ ^ 3) =
      a ^ 2 * ((3 * u + 2 * a) * u⁻¹ ^ 3 * v⁻¹ ^ 2) := by
    subst h
    field_simp
    ring
  rw [h1]
  have ha0 : D p 0 a := ha.le (Nat.zero_le _)
  have h2 : D p 0 (3 * u + 2 * a) := (D.three.mul0 hu').add (D.two.mul0 ha0)
  exact ((ha.pow 2).mul0 ((h2.mul0 (hu.pow0 3)).mul0 (hv.pow0 2))).le (by omega)

lemma exp3_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hu' : D p 0 u) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (2 * s) (v⁻¹ ^ 3 - (u⁻¹ ^ 3 - 3 * a * u⁻¹ ^ 4)) := by
  have h1 : v⁻¹ ^ 3 - (u⁻¹ ^ 3 - 3 * a * u⁻¹ ^ 4) =
      a ^ 2 * ((2 * (3 * u ^ 2) + 2 * (2 * (2 * (u * a))) + 3 * a ^ 2) * u⁻¹ ^ 4 * v⁻¹ ^ 3) := by
    subst h
    field_simp
    ring
  rw [h1]
  have ha0 : D p 0 a := ha.le (Nat.zero_le _)
  have h2 : D p 0 (2 * (3 * u ^ 2) + 2 * (2 * (2 * (u * a))) + 3 * a ^ 2) :=
    ((D.two.mul0 (D.three.mul0 (hu'.pow0 2))).add
      (D.two.mul0 (D.two.mul0 (D.two.mul0 (hu'.mul0 ha0))))).add (D.three.mul0 (ha0.pow0 2))
  exact ((ha.pow 2).mul0 ((h2.mul0 (hu.pow0 4)).mul0 (hv.pow0 3))).le (by omega)

/-! ### products -/

lemma prod_expand2 {ι : Type*} [DecidableEq ι] (hp2 : ¬ p ∣ 2) (s : Finset ι)
    (a : ι → ℚ) (x : ℚ) (hx : D p 0 x) (ha : ∀ i ∈ s, D p 0 (a i)) :
    ∃ W : ℚ, D p 0 W ∧ ∏ i ∈ s, (1 - x * a i) =
      1 - x * (∑ i ∈ s, a i) + x ^ 2 * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) +
        x ^ 3 * W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, D.zero 0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨W, hW, hprod⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hab := ha b (Finset.mem_insert_self b s)
    have hS1 : D p 0 (∑ i ∈ s, a i) :=
      D.sum s a fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS2 : D p 0 (∑ i ∈ s, a i ^ 2) :=
      D.sum s _ fun i hi => (ha i (Finset.mem_insert_of_mem hi)).pow0 2
    have h2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
    have hE : D p 0 (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) := by
      rw [div_eq_mul_inv]
      exact ((hS1.pow0 2).sub hS2).mul0 h2
    refine ⟨W - a b * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) - x * a b * W, ?_, ?_⟩
    · exact (hW.sub (hab.mul0 hE)).sub ((hx.mul0 hab).mul0 hW)
    · rw [Finset.prod_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, hprod]
      ring

/-! ### symmetries of `U p q` -/

omit hp in
lemma sum_U_reflect {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f u = ∑ u ∈ U p q, f (q - u) := by
  symm
  have hmem : ∀ u ∈ U p q, q - u ∈ U p q := by
    intro u hu
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hnd (dvd_zero p)
    refine mem_U.mpr ⟨by omega, ?_⟩
    intro hd
    have h1 : q - u + u = q := Nat.sub_add_cancel (le_of_lt hlt)
    have h2 : p ∣ q - u + u := by rw [h1]; exact hpq
    exact hnd ((Nat.dvd_add_right hd).mp h2)
  have hinv : ∀ u ∈ U p q, q - (q - u) = u := by
    intro u hu
    obtain ⟨hlt, _⟩ := mem_U.mp hu
    omega
  exact Finset.sum_nbij' (fun u => q - u) (fun u => q - u) hmem hmem hinv hinv
    (fun u _ => rfl)

omit hp in
lemma sum_U_double {q : ℕ} (hp' : p.Prime) (hp2 : ¬ p ∣ 2) (hpq : p ∣ q)
    (hq : Nat.Coprime q 2) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f (2 * u % q) = ∑ u ∈ U p q, f u := by
  have hinj : Set.InjOn (fun u => 2 * u % q) (U p q : Set ℕ) := by
    intro u hu v hv h
    have hu' := mem_U.mp (Finset.mem_coe.mp hu)
    have hv' := mem_U.mp (Finset.mem_coe.mp hv)
    have h1 : 2 * u ≡ 2 * v [MOD q] := h
    have h2 : u ≡ v [MOD q] := Nat.ModEq.cancel_left_of_coprime hq h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hu'.1 hv'.1
  have himg : (U p q).image (fun u => 2 * u % q) = U p q := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu' := mem_U.mp hu
      have hq0 : 0 < q := by omega
      refine mem_U.mpr ⟨Nat.mod_lt _ hq0, ?_⟩
      intro hd
      have h3 : p ∣ 2 * u := (Nat.dvd_mod_iff hpq).mp hd
      rcases (Nat.Prime.dvd_mul hp').mp h3 with h4 | h4
      · exact hp2 h4
      · exact hu'.2 h4
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ u ∈ U p q, f (2 * u % q)
      = ∑ w ∈ (U p q).image (fun u => 2 * u % q), f w := by
        rw [Finset.sum_image hinj]
    _ = ∑ u ∈ U p q, f u := by rw [himg]

lemma D_inv_pow_congr {s x y : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : D p s ((x : ℚ) - (y : ℚ))) (j : ℕ) :
    D p s (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) := by
  have hx0 : (x : ℚ) ≠ 0 := by
    intro h0
    apply hx
    have h1 : x = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hy0 : (y : ℚ) ≠ 0 := by
    intro h0
    apply hy
    have h1 : y = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hxx : (x : ℚ) * (x : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hx0
  have hyy : (y : ℚ) * (y : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hy0
  have h1 : D p s ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) := by
    have h2 : (x : ℚ)⁻¹ - (y : ℚ)⁻¹ = -(((x : ℚ) - (y : ℚ)) * ((x : ℚ)⁻¹ * (y : ℚ)⁻¹)) := by
      linear_combination (y : ℚ)⁻¹ * hxx - (x : ℚ)⁻¹ * hyy
    rw [h2]
    exact (h.mul0 (((D.inv hx).mul (D.inv hy)).le (by omega))).neg
  induction j with
  | zero => simpa using D.zero (p := p) s
  | succ j ih =>
    have h3 : ((x : ℚ)⁻¹) ^ (j + 1) - ((y : ℚ)⁻¹) ^ (j + 1) =
        (x : ℚ)⁻¹ * (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) +
          ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) * ((y : ℚ)⁻¹) ^ j := by ring
    rw [h3]
    exact ((D.inv hx).mul0' ih).add (h1.mul0 ((D.inv hy).pow0 j))

/-! ### power sums over the units below `p^s` -/

/-- `sg p q j = ∑_{0<u<q, p ∤ u} u^(-j)` -/
def sg (p q j : ℕ) : ℚ := ∑ u ∈ U p q, ((u : ℚ)⁻¹) ^ j

lemma sg_scale (hp2 : ¬ p ∣ 2) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    D p s (((2 : ℚ) ^ j - 1) * sg p (p ^ s) j) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hq2 : Nat.Coprime (p ^ s) 2 :=
    Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp2)
  have h1 : sg p (p ^ s) j = ∑ u ∈ U p (p ^ s), (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ j := by
    unfold sg
    exact (sum_U_double hp.out hp2 hpq hq2 (fun w => ((w : ℚ)⁻¹) ^ j)).symm
  have h2 : D p s (∑ u ∈ U p (p ^ s),
      ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ j - (((2 * u : ℕ) : ℚ)⁻¹) ^ j)) := by
    apply D.sum
    intro u hu
    have hu' := mem_U.mp hu
    have h2u : ¬ p ∣ 2 * u := by
      intro hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with h4 | h4
      · exact hp2 h4
      · exact hu'.2 h4
    have hmod : ¬ p ∣ 2 * u % p ^ s := fun hd => h2u ((Nat.dvd_mod_iff hpq).mp hd)
    apply D_inv_pow_congr hmod h2u
    have h5 : ((2 * u % p ^ s : ℕ) : ℚ) - ((2 * u : ℕ) : ℚ) =
        -((p : ℚ) ^ s * ((2 * u / p ^ s : ℕ) : ℚ)) := by
      have h6 := Nat.div_add_mod (2 * u) (p ^ s)
      have h7 : ((p ^ s * (2 * u / p ^ s) + 2 * u % p ^ s : ℕ) : ℚ) = ((2 * u : ℕ) : ℚ) := by
        rw [h6]
      push_cast at h7 ⊢
      linarith
    rw [h5]
    exact ((D.ppow s).mul0 (D.nat _)).neg
  rw [Finset.sum_sub_distrib, ← h1] at h2
  have h3 : ∑ u ∈ U p (p ^ s), (((2 * u : ℕ) : ℚ)⁻¹) ^ j = ((2 : ℚ)⁻¹) ^ j * sg p (p ^ s) j := by
    unfold sg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    push_cast
    rw [mul_inv, mul_pow]
  rw [h3] at h2
  have h4 : ((2 : ℚ) ^ j - 1) * sg p (p ^ s) j =
      (2 : ℚ) ^ j * (sg p (p ^ s) j - ((2 : ℚ)⁻¹) ^ j * sg p (p ^ s) j) := by
    have h5 : (2 : ℚ) ^ j * ((2 : ℚ)⁻¹) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (sg p (p ^ s) j) * h5
  rw [h4]
  exact (D.two.pow0 j).mul0' h2

/-- generic shifted sums: `v = u + a` with `a ∈ p^s ℤ_(p)` -/
lemma shift_sums {s : ℕ} (a : ℚ) (ha : D p s a) (v : ℕ → ℚ)
    (hv : ∀ u ∈ U p (p ^ s), v u = (u : ℚ) + a ∧ v u ≠ 0 ∧ D p 0 (v u)⁻¹) :
    D p (4 * s) (∑ u ∈ U p (p ^ s), (v u)⁻¹ -
      (sg p (p ^ s) 1 - a * sg p (p ^ s) 2 + a ^ 2 * sg p (p ^ s) 3 - a ^ 3 * sg p (p ^ s) 4)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 2 -
      (sg p (p ^ s) 2 - 2 * a * sg p (p ^ s) 3)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 3 -
      (sg p (p ^ s) 3 - 3 * a * sg p (p ^ s) 4)) := by
  have hu : ∀ u ∈ U p (p ^ s), (u : ℚ) ≠ 0 ∧ D p 0 ((u : ℚ)⁻¹) := by
    intro u hu
    obtain ⟨_, hnd⟩ := mem_U.mp hu
    refine ⟨?_, D.inv hnd⟩
    intro h0
    apply hnd
    have h1 : u = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∑ u ∈ U p (p ^ s), (v u)⁻¹ -
        (sg p (p ^ s) 1 - a * sg p (p ^ s) 2 + a ^ 2 * sg p (p ^ s) 3 - a ^ 3 * sg p (p ^ s) 4) =
        ∑ u ∈ U p (p ^ s), ((v u)⁻¹ - ((u : ℚ)⁻¹ - a * (u : ℚ)⁻¹ ^ 2 + a ^ 2 * (u : ℚ)⁻¹ ^ 3 -
          a ^ 3 * (u : ℚ)⁻¹ ^ 4)) := by
      simp only [sg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, pow_one]
    rw [h1]
    apply D.sum
    intro u hmem
    obtain ⟨h2, h3, h4⟩ := hv u hmem
    exact exp1_D (hu u hmem).1 h3 h2 (hu u hmem).2 h4 ha
  · have h1 : ∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 2 - (sg p (p ^ s) 2 - 2 * a * sg p (p ^ s) 3) =
        ∑ u ∈ U p (p ^ s), ((v u)⁻¹ ^ 2 - ((u : ℚ)⁻¹ ^ 2 - 2 * a * (u : ℚ)⁻¹ ^ 3)) := by
      simp only [sg, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1]
    apply D.sum
    intro u hmem
    obtain ⟨h2, h3, h4⟩ := hv u hmem
    exact exp2_D (hu u hmem).1 h3 h2 (hu u hmem).2 (D.nat u) h4 ha
  · have h1 : ∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 3 - (sg p (p ^ s) 3 - 3 * a * sg p (p ^ s) 4) =
        ∑ u ∈ U p (p ^ s), ((v u)⁻¹ ^ 3 - ((u : ℚ)⁻¹ ^ 3 - 3 * a * (u : ℚ)⁻¹ ^ 4)) := by
      simp only [sg, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1]
    apply D.sum
    intro u hmem
    obtain ⟨h2, h3, h4⟩ := hv u hmem
    exact exp3_D (hu u hmem).1 h3 h2 (hu u hmem).2 (D.nat u) h4 ha
/-! ### derived power sum facts -/

omit hp in
lemma D.congr {e : ℕ} {x y : ℚ} (h : D p e x) (hxy : x = y) : D p e y := hxy ▸ h

lemma sg_D0 (q j : ℕ) : D p 0 (sg p q j) :=
  D.sum _ _ fun _ hu => (D.inv (mem_U.mp hu).2).pow0 j

/-- `Eps p ε`: `ε = 0` and `p ∤ 15`, or `ε = 1` and `p = 5`. -/
def Eps (p ε : ℕ) : Prop := (ε = 0 ∧ ¬ p ∣ 15) ∨ (ε = 1 ∧ p = 5)

omit hp in
lemma Eps.le_one {ε : ℕ} (h : Eps p ε) : ε ≤ 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

lemma sg2 (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) : D p s (sg p (p ^ s) 2) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have hp3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have h := sg_scale hp2 hs 2
  exact D.ucancel hp3 (h.congr (by push_cast; ring))

lemma sg4 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p s ((p : ℚ) ^ ε * sg p (p ^ s) 4) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have hp3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have h := sg_scale hp2 hs 4
  rcases hε with ⟨rfl, h15⟩ | ⟨rfl, h55⟩
  · have h6 : D p s (sg p (p ^ s) 4) := D.ucancel h15 (h.congr (by push_cast; ring))
    exact h6.congr (by ring)
  · have h6 : D p s (((3 : ℕ) : ℚ) * ((p : ℚ) ^ 1 * sg p (p ^ s) 4)) := by
      refine h.congr ?_
      rw [h55]
      push_cast
      ring
    exact D.ucancel hp3 h6

lemma refl_sums {s : ℕ} (hs : 1 ≤ s) :
    D p (4 * s) (2 * sg p (p ^ s) 1 + (p : ℚ) ^ s * sg p (p ^ s) 2 +
      ((p : ℚ) ^ s) ^ 2 * sg p (p ^ s) 3 + ((p : ℚ) ^ s) ^ 3 * sg p (p ^ s) 4) ∧
    D p (2 * s) (2 * sg p (p ^ s) 3 + 3 * (p : ℚ) ^ s * sg p (p ^ s) 4) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hv : ∀ u ∈ U p (p ^ s), (-(((p ^ s - u : ℕ) : ℚ))) = (u : ℚ) + (-(p : ℚ) ^ s) ∧
      (-(((p ^ s - u : ℕ) : ℚ))) ≠ 0 ∧ D p 0 (-(((p ^ s - u : ℕ) : ℚ)))⁻¹ := by
    intro u hu
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hw : ¬ p ∣ p ^ s - u := by
      intro hd
      have h1 : p ^ s - u + u = p ^ s := Nat.sub_add_cancel (le_of_lt hlt)
      have h2 : p ∣ p ^ s - u + u := by rw [h1]; exact hpq
      exact hnd ((Nat.dvd_add_right hd).mp h2)
    have hw0 : ((p ^ s - u : ℕ) : ℚ) ≠ 0 := by
      have h1 : p ^ s - u ≠ 0 := by omega
      exact_mod_cast h1
    refine ⟨?_, neg_ne_zero.mpr hw0, ?_⟩
    · rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast
      ring
    · rw [inv_neg]
      exact (D.inv hw).neg
  obtain ⟨h1, _, h3⟩ :=
    shift_sums (-(p : ℚ) ^ s) (D.ppow s).neg (fun u => -(((p ^ s - u : ℕ) : ℚ))) hv
  have hr1 : ∑ u ∈ U p (p ^ s), (-(((p ^ s - u : ℕ) : ℚ)))⁻¹ = -sg p (p ^ s) 1 := by
    have h := sum_U_reflect hpq (fun w => (w : ℚ)⁻¹ ^ 1)
    simp only [sg]
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inv_neg, pow_one]
  have hr3 : ∑ u ∈ U p (p ^ s), (-(((p ^ s - u : ℕ) : ℚ)))⁻¹ ^ 3 = -sg p (p ^ s) 3 := by
    have h := sum_U_reflect hpq (fun w => (w : ℚ)⁻¹ ^ 3)
    simp only [sg]
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inv_neg]
    ring
  rw [hr1] at h1
  rw [hr3] at h3
  exact ⟨h1.neg.congr (by ring), h3.neg.congr (by ring)⟩

lemma sg3 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p s (sg p (p ^ s) 3) ∧ D p (2 * s) ((p : ℚ) ^ ε * sg p (p ^ s) 3) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨_, h3⟩ := refl_sums (p := p) hs
  have h4 := sg4 h5 hε hs
  have hσ4 : D p 0 (sg p (p ^ s) 4) := sg_D0 _ _
  constructor
  · have h6 : D p s (((2 : ℕ) : ℚ) * sg p (p ^ s) 3) := by
      have h7 := (h3.le (by omega : s ≤ 2 * s)).sub (D.three.mul0' ((D.ppow s).mul0 hσ4))
      exact h7.congr (by push_cast; ring)
    exact D.ucancel hp2 h6
  · have h6 : D p (2 * s) (((2 : ℕ) : ℚ) * ((p : ℚ) ^ ε * sg p (p ^ s) 3)) := by
      have h7 := (((D.ppow (p := p) ε).le (Nat.zero_le _)).mul0' h3).sub
        (D.three.mul0' (((D.ppow s).mul h4).le (by omega : 2 * s ≤ s + s)))
      exact h7.congr (by push_cast; ring)
    exact D.ucancel hp2 h6

lemma sg1 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p (4 * s) ((p : ℚ) ^ ε * (2 * sg p (p ^ s) 1 + (p : ℚ) ^ s * sg p (p ^ s) 2)) := by
  obtain ⟨h1, _⟩ := refl_sums (p := p) hs
  obtain ⟨_, h3⟩ := sg3 h5 hε hs
  have h4 := sg4 h5 hε hs
  have h7 := ((((D.ppow (p := p) ε).le (Nat.zero_le _)).mul0' h1).sub
    ((((D.ppow s).pow 2).mul h3).le (by omega : 4 * s ≤ s * 2 + 2 * s))).sub
    ((((D.ppow s).pow 3).mul h4).le (by omega : 4 * s ≤ s * 3 + s))
  exact h7.congr (by ring)

lemma trans_sums {s : ℕ} (hs : 1 ≤ s) (h : ℕ) :
    D p (4 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ -
      (sg p (p ^ s) 1 - ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 2 +
        ((h : ℚ) * (p : ℚ) ^ s) ^ 2 * sg p (p ^ s) 3 -
        ((h : ℚ) * (p : ℚ) ^ s) ^ 3 * sg p (p ^ s) 4)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 2 -
      (sg p (p ^ s) 2 - 2 * ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 3)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 3 -
      (sg p (p ^ s) 3 - 3 * ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 4)) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  apply shift_sums ((h : ℚ) * (p : ℚ) ^ s) ((D.nat h).mul0' (D.ppow s))
    (fun u => ((h * p ^ s + u : ℕ) : ℚ))
  intro u hu
  obtain ⟨hlt, hnd⟩ := mem_U.mp hu
  have hw : ¬ p ∣ h * p ^ s + u :=
    fun hd => hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq h)).mp hd)
  refine ⟨by push_cast; ring, ?_, D.inv hw⟩
  intro h0
  have h1 : h * p ^ s + u = 0 := by exact_mod_cast h0
  apply hw
  rw [h1]
  exact dvd_zero p

/-- `h_1(t q) = -(q t^2 / 2) H_2(q)` to precision `4s - ε` -/
lemma hs1_blocks (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    D p (4 * s) ((p : ℚ) ^ ε *
      (2 * sg p (t * p ^ s) 1 + (p : ℚ) ^ s * (t : ℚ) ^ 2 * sg p (p ^ s) 2)) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have h1 := sg1 h5 hε hs
  obtain ⟨_, h3⟩ := sg3 h5 hε hs
  have h4 := sg4 h5 hε hs
  have hb : sg p (t * p ^ s) 1 =
      ∑ h ∈ Finset.range t, ∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ := by
    unfold sg
    rw [sum_U_blocks hpq]
    simp only [pow_one]
  rw [hb]
  clear hb
  induction t with
  | zero => exact (D.zero _).congr (by simp)
  | succ t ih =>
    obtain ⟨hT, _, _⟩ := trans_sums (p := p) hs t
    have hpe : D p 0 ((p : ℚ) ^ ε) := (D.ppow ε).le (Nat.zero_le _)
    have htq : D p s ((t : ℚ) * (p : ℚ) ^ s) := (D.nat t).mul0' (D.ppow s)
    have h7 := ih.add ((((D.two.mul0' (hpe.mul0' hT)).add h1).add
      (D.two.mul0' (((htq.pow 2).mul h3).le (by omega : 4 * s ≤ s * 2 + 2 * s)))).sub
      (D.two.mul0' (((htq.pow 3).mul h4).le (by omega : 4 * s ≤ s * 3 + s))))
    refine h7.congr ?_
    rw [Finset.sum_range_succ]
    push_cast
    ring

/-- `h_2(t q) = t H_2(q)` to precision `2s` -/
lemma hs2_blocks (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    D p (2 * s) (sg p (t * p ^ s) 2 - (t : ℚ) * sg p (p ^ s) 2) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hε : Eps p (if p = 5 then 1 else 0) := by
    by_cases h : p = 5
    · right; simp [h]
    · left
      refine ⟨by simp [h], ?_⟩
      intro hd
      have h15 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h15] at hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
      · have := Nat.le_of_dvd (by norm_num) h1; omega
      · have := Nat.le_of_dvd (by norm_num) h1; omega
  obtain ⟨h3, _⟩ := sg3 h5 hε hs
  have hb : sg p (t * p ^ s) 2 =
      ∑ h ∈ Finset.range t, ∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 2 := by
    unfold sg
    rw [sum_U_blocks hpq]
  rw [hb]
  clear hb
  induction t with
  | zero => exact (D.zero _).congr (by simp)
  | succ t ih =>
    obtain ⟨_, hT, _⟩ := trans_sums (p := p) hs t
    have h7 := ih.add (hT.sub (D.two.mul0' (((D.nat t).mul0' ((D.ppow s).mul h3)).le
      (by omega : 2 * s ≤ s + s))))
    refine h7.congr ?_
    rw [Finset.sum_range_succ]
    push_cast
    ring

/-! ### the non-unit part: auxiliary sums -/

lemma exists_eps (h5 : 5 ≤ p) : ∃ ε, Eps p ε := by
  by_cases h : p = 5
  · exact ⟨1, Or.inr ⟨rfl, h⟩⟩
  · refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
    intro hd
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15] at hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · have := Nat.le_of_dvd (by norm_num) h1
      omega
    · have := Nat.le_of_dvd (by norm_num) h1
      omega

/-! ### Wolstenholme type sums below `t p^s` -/

lemma S1_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) : D p (2 * s) (sg p (t * p ^ s) 1) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨ε, hε⟩ := exists_eps (p := p) h5
  have hε1 := hε.le_one
  have h1 := hs1_blocks h5 hε hs t
  have h2 : D p (4 * s - ε)
      (2 * sg p (t * p ^ s) 1 + (p : ℚ) ^ s * (t : ℚ) ^ 2 * sg p (p ^ s) 2) := by
    apply D.cancel (c := ε)
    rw [show 4 * s - ε + ε = 4 * s by omega]
    exact h1
  have h6 : D p (2 * s) (((2 : ℕ) : ℚ) * sg p (t * p ^ s) 1) := by
    have h7 := (h2.le (by omega : 2 * s ≤ 4 * s - ε)).sub
      ((((D.ppow s).mul0 ((D.nat t).pow0 2)).mul (sg2 h5 hs)).le (by omega : 2 * s ≤ s + s))
    exact h7.congr (by push_cast; ring)
  exact D.ucancel hp2 h6

lemma S2_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) : D p s (sg p (t * p ^ s) 2) := by
  have h := (hs2_blocks h5 hs t).le (by omega : s ≤ 2 * s)
  exact (h.add ((D.nat t).mul0' (sg2 h5 hs))).congr (by ring)

/-- `∏_{0<i<t p^s, p ∤ i} (1 - A p^s / i) ≡ 1 mod p^(3s)` -/
lemma R_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (A t : ℕ) :
    D p (3 * s) (R p ((A : ℚ) * (p : ℚ) ^ s) (t * p ^ s) - 1) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨W, hW, hprod⟩ := prod_expand2 hp2 (U p (t * p ^ s)) (fun i => (A : ℚ) * ((i : ℚ)⁻¹))
    ((p : ℚ) ^ s) ((D.ppow s).le (Nat.zero_le _))
    (fun i hi => (D.nat A).mul0 (D.inv (mem_U.mp hi).2))
  have hR : R p ((A : ℚ) * (p : ℚ) ^ s) (t * p ^ s) =
      ∏ i ∈ U p (t * p ^ s), (1 - (p : ℚ) ^ s * ((A : ℚ) * ((i : ℚ)⁻¹))) := by
    unfold R
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]; ring
  have h1 : ∑ i ∈ U p (t * p ^ s), (A : ℚ) * ((i : ℚ)⁻¹) = (A : ℚ) * sg p (t * p ^ s) 1 := by
    unfold sg; rw [Finset.mul_sum]; simp only [pow_one]
  have h2 : ∑ i ∈ U p (t * p ^ s), ((A : ℚ) * ((i : ℚ)⁻¹)) ^ 2 =
      (A : ℚ) ^ 2 * sg p (t * p ^ s) 2 := by
    unfold sg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hR, hprod, h1, h2]
  have hS1 := S1_D h5 hs t
  have hS2 := S2_D h5 hs t
  have hi2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
  have e1 : D p (3 * s) ((p : ℚ) ^ s * ((A : ℚ) * sg p (t * p ^ s) 1)) :=
    ((D.ppow s).mul ((D.nat A).mul0' hS1)).le (by omega)
  have e2 : D p (3 * s) (((p : ℚ) ^ s) ^ 2 *
      (((A : ℚ) * sg p (t * p ^ s) 1) ^ 2 - (A : ℚ) ^ 2 * sg p (t * p ^ s) 2)) := by
    have hin : D p s (((A : ℚ) * sg p (t * p ^ s) 1) ^ 2 - (A : ℚ) ^ 2 * sg p (t * p ^ s) 2) :=
      ((((D.nat A).mul0' hS1).pow 2).le (by omega)).sub (((D.nat A).pow0 2).mul0' hS2)
    exact (((D.ppow s).pow 2).mul hin).le (by omega)
  have e3 : D p (3 * s) (((p : ℚ) ^ s) ^ 3 * W) :=
    (((D.ppow s).pow 3).mul0 hW).le (by omega)
  exact ((e1.neg.add (e2.mul0 hi2)).add e3).congr (by ring)

/-! ### the main theorem -/

end LtsJacobsthal

namespace A364303P
open Finset LtsJacobsthal OMA.S_oeis_a364303

variable {p : ℕ} [hp : Fact p.Prime]

/-- generic row sum -/
def S (c1 c3 : ℕ → ℕ → ℚ) (k : ℕ) : ℚ := ∑ i ∈ range (k + 1), c1 k i ^ 2 * c3 k i

def c1 (n k i : ℕ) : ℚ := ((n * k).choose (k - i) : ℚ)
def c3A (n k i : ℕ) : ℚ := (-1) ^ i * (((2 - n) * k).choose i : ℚ)
def c3B (n k i : ℕ) : ℚ := (((n - 2) * k + i - 1).choose i : ℚ)

omit hp in
private lemma split_range (q K : ℕ) (hq : 0 < q) (F : ℕ → ℚ) :
    ∑ i ∈ range (q * K + 1), F i = ∑ l ∈ range (K + 1), F (q * l) +
      ∑ i ∈ (range (q * K + 1)).filter (fun i => ¬ q ∣ i), F i := by
  rw [← Finset.sum_filter_add_sum_filter_not (range (q * K + 1)) (fun i => q ∣ i)]
  congr 1
  have himg : (range (q * K + 1)).filter (fun i => q ∣ i) =
      (range (K + 1)).image (fun l => q * l) := by
    ext i
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hi, c, rfl⟩
      refine ⟨c, ?_, rfl⟩
      by_contra hc
      have : q * (K + 1) ≤ q * c := Nat.mul_le_mul_left q (by omega)
      rw [mul_add, mul_one] at this
      omega
    · rintro ⟨c, hc, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      have : q * c ≤ q * K := Nat.mul_le_mul_left q (by omega)
      omega
  rw [himg, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.eq_of_mul_eq_mul_left hq hxy

private lemma val_of_eq {a β u w : ℕ} {C X : ℚ} (hC : D p 0 C) (hX : D p 0 X) (hu : ¬ p ∣ u)
    (h : C * ((p : ℚ) ^ β * u) = ((p : ℚ) ^ a * w) * X) : D p (a - β) C := by
  by_cases hab : a ≤ β
  · rw [show a - β = 0 by omega]; exact hC
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hu0 : (u : ℚ) ≠ 0 := by
    have : u ≠ 0 := by rintro rfl; exact hu (dvd_zero p)
    exact_mod_cast this
  have hpa : (p : ℚ) ^ a = (p : ℚ) ^ (a - β) * (p : ℚ) ^ β := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hne : (p : ℚ) ^ β * u ≠ 0 := mul_ne_zero (pow_ne_zero _ hpq) hu0
  have key : C = (p : ℚ) ^ (a - β) * ((w : ℚ) * X * (u : ℚ)⁻¹) := by
    apply mul_right_cancel₀ hne
    rw [h, hpa]
    field_simp
  rw [key]
  exact (D.ppow _).mul0 (((D.nat w).mul0 hX).mul0 (D.inv hu))

private lemma val_choose {a β u w L : ℕ} (hL : L = p ^ β * u) (hu : ¬ p ∣ u) :
    D p (a - β) (((p ^ a * w).choose L : ℕ) : ℚ) := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero p)
  have hL1 : 1 ≤ L := by
    rw [hL]; exact Nat.mul_pos (pow_pos hp.out.pos _) (Nat.pos_of_ne_zero hu0)
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · rw [mul_zero, Nat.choose_eq_zero_of_lt (by omega : 0 < L)]
    simpa using D.zero (p := p) (a - β)
  have hN1 : 1 ≤ p ^ a * w := Nat.mul_pos (pow_pos hp.out.pos _) hw
  have key := Nat.add_one_mul_choose_eq (p ^ a * w - 1) (L - 1)
  rw [Nat.sub_add_cancel hN1, Nat.sub_add_cancel hL1] at key
  refine val_of_eq (w := w) (D.nat _) (D.nat ((p ^ a * w - 1).choose (L - 1))) hu ?_
  have k2 : (((p ^ a * w : ℕ) : ℚ)) * (((p ^ a * w - 1).choose (L - 1) : ℕ) : ℚ) =
      (((p ^ a * w).choose L : ℕ) : ℚ) * (L : ℚ) := by exact_mod_cast key
  have hLq : (L : ℚ) = (p : ℚ) ^ β * u := by rw [hL]; push_cast; ring
  rw [← hLq]
  push_cast at k2 ⊢
  linarith

private lemma hv1 (n a β u w i : ℕ) (hi : i = p ^ β * u) (hu : ¬ p ∣ u) (hβ : β < a)
    (hik : i ≤ p ^ a * w) : D p (a - β) (c1 n (p ^ a * w) i) := by
  have hpa : p ^ a = p ^ β * p ^ (a - β) := by rw [← pow_add]; congr 1; omega
  have hle : u ≤ p ^ (a - β) * w := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.out.pos β)
    calc p ^ β * u = i := hi.symm
      _ ≤ p ^ a * w := hik
      _ = p ^ β * (p ^ (a - β) * w) := by rw [hpa]; ring
  have hsub : p ^ a * w - i = p ^ β * (p ^ (a - β) * w - u) := by
    rw [mul_tsub, hi, hpa, mul_assoc]
  have hunit : ¬ p ∣ p ^ (a - β) * w - u := by
    intro h
    have hpX : p ∣ p ^ (a - β) * w := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) w
    have := Nat.dvd_sub hpX h
    rw [Nat.sub_sub_self hle] at this
    exact hu this
  unfold c1
  have e1 : n * (p ^ a * w) = p ^ a * (n * w) := by ring
  rw [e1]
  exact val_choose hsub hunit

private lemma hv3A (n a β u w i : ℕ) (hi : i = p ^ β * u) (hu : ¬ p ∣ u) :
    D p (a - β) (c3A n (p ^ a * w) i) := by
  unfold c3A
  have e1 : (2 - n) * (p ^ a * w) = p ^ a * ((2 - n) * w) := by ring
  rw [e1]
  have hs : D p 0 ((-1 : ℚ) ^ i) := by simpa using (D.int (p := p) (-1)).pow0 i
  exact D.mul0' hs (val_choose hi hu)

private lemma hv3B (n a β u w i : ℕ) (hi : i = p ^ β * u) (hu : ¬ p ∣ u) :
    D p (a - β) (c3B n (p ^ a * w) i) := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero p)
  have hi1 : 1 ≤ i := by
    rw [hi]; exact Nat.mul_pos (pow_pos hp.out.pos _) (Nat.pos_of_ne_zero hu0)
  unfold c3B
  set B := (n - 2) * (p ^ a * w) with hB
  have key := Nat.choose_succ_right_eq (B + i - 1) (i - 1)
  rw [Nat.sub_add_cancel hi1, show B + i - 1 - (i - 1) = B by omega] at key
  refine val_of_eq (w := (n - 2) * w) (D.nat _) (D.nat ((B + i - 1).choose (i - 1))) hu ?_
  have hBq : (B : ℚ) = (p : ℚ) ^ a * (((n - 2) * w : ℕ) : ℚ) := by rw [hB]; push_cast; ring
  have hiq : (i : ℚ) = (p : ℚ) ^ β * u := by rw [hi]; push_cast; ring
  have k2 : (((B + i - 1).choose i : ℕ) : ℚ) * (i : ℚ) =
      (((B + i - 1).choose (i - 1) : ℕ) : ℚ) * (B : ℚ) := by exact_mod_cast key
  rw [← hiq, ← hBq]
  linarith

private lemma hr1 (h5 : 5 ≤ p) (n s k0 l0 : ℕ) (hlk : l0 ≤ k0) :
    ∃ ρ, c1 n (p * (p ^ s * k0)) (p * (p ^ s * l0)) = c1 n (p ^ s * k0) (p ^ s * l0) * ρ ∧
      D p (3 * (s + 1)) (ρ - 1) := by
  have hp2 : p ≠ 2 := by omega
  refine ⟨R p (((n * k0 : ℕ) : ℚ) * (p : ℚ) ^ (s + 1)) ((k0 - l0) * p ^ (s + 1)), ?_,
    R_D h5 (by omega) _ _⟩
  unfold c1
  have e1 : n * (p * (p ^ s * k0)) = p * (n * (p ^ s * k0)) := by ring
  have e2 : p * (p ^ s * k0) - p * (p ^ s * l0) = p * (p ^ s * k0 - p ^ s * l0) :=
    (mul_tsub _ _ _).symm
  rw [e1, e2, choose_ratio hp2]
  congr 1
  congr 1
  · push_cast; ring
  · rw [← mul_tsub]; ring

private lemma hr3A (h5 : 5 ≤ p) (n s k0 l0 : ℕ) :
    ∃ ρ, c3A n (p * (p ^ s * k0)) (p * (p ^ s * l0)) = c3A n (p ^ s * k0) (p ^ s * l0) * ρ ∧
      D p (3 * (s + 1)) (ρ - 1) := by
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  refine ⟨R p ((((2 - n) * k0 : ℕ) : ℚ) * (p : ℚ) ^ (s + 1)) (l0 * p ^ (s + 1)), ?_,
    R_D h5 (by omega) _ _⟩
  unfold c3A
  have e1 : (2 - n) * (p * (p ^ s * k0)) = p * ((2 - n) * (p ^ s * k0)) := by ring
  rw [e1, choose_ratio hp2, pow_mul, hodd.neg_one_pow]
  have hR : R p ((p * ((2 - n) * (p ^ s * k0)) : ℕ) : ℚ) (p * (p ^ s * l0)) =
      R p ((((2 - n) * k0 : ℕ) : ℚ) * (p : ℚ) ^ (s + 1)) (l0 * p ^ (s + 1)) := by
    congr 1
    · push_cast; ring
    · ring
  rw [hR]
  ring

private lemma choose_pred_ratio (hp2 : p ≠ 2) (A L : ℕ) (hLA : L ≤ A) :
    ((p * A - 1).choose (p * L) : ℚ) = ((A - 1).choose L : ℚ) * R p ((p * A : ℕ) : ℚ) (p * L) := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · have : L = 0 := by omega
    subst this
    simp [R, U]
  have hp0 : 0 < p := hp.out.pos
  have hpA : 1 ≤ p * A := Nat.mul_pos hp0 hA
  have h1 := Nat.choose_mul_succ_eq (p * A - 1) (p * L)
  have h2 := Nat.choose_mul_succ_eq (A - 1) L
  rw [Nat.sub_add_cancel hpA] at h1
  rw [Nat.sub_add_cancel hA] at h2
  have hc := choose_ratio (p := p) hp2 A L
  have hLle : p * L ≤ p * A := Nat.mul_le_mul_left p hLA
  have h1q : ((p * A - 1).choose (p * L) : ℚ) * ((p : ℚ) * A) =
      ((p * A).choose (p * L) : ℚ) * ((p : ℚ) * A - p * L) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h1
    simp only [Nat.cast_mul, Nat.cast_sub hLle] at this
    exact this
  have h2q : ((A - 1).choose L : ℚ) * (A : ℚ) = (A.choose L : ℚ) * ((A : ℚ) - L) := by
    have := congrArg (fun x : ℕ => (x : ℚ)) h2
    simp only [Nat.cast_mul, Nat.cast_sub hLA] at this
    exact this
  have hne : (p : ℚ) * A ≠ 0 := by
    have h := Nat.pos_iff_ne_zero.mp hpA
    have : ((p * A : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h
    push_cast at this
    exact this
  apply mul_right_cancel₀ hne
  rw [h1q, hc]
  push_cast
  linear_combination (-(p : ℚ) * R p ((p : ℚ) * A) (p * L)) * h2q

private lemma hr3B (h5 : 5 ≤ p) (n s k0 l0 : ℕ) :
    ∃ ρ, c3B n (p * (p ^ s * k0)) (p * (p ^ s * l0)) = c3B n (p ^ s * k0) (p ^ s * l0) * ρ ∧
      D p (3 * (s + 1)) (ρ - 1) := by
  have hp2 : p ≠ 2 := by omega
  refine ⟨R p ((((n - 2) * k0 + l0 : ℕ) : ℚ) * (p : ℚ) ^ (s + 1)) (l0 * p ^ (s + 1)), ?_,
    R_D h5 (by omega) _ _⟩
  unfold c3B
  have e1 : (n - 2) * (p * (p ^ s * k0)) + p * (p ^ s * l0) =
      p * ((n - 2) * (p ^ s * k0) + p ^ s * l0) := by ring
  rw [e1, choose_pred_ratio hp2 _ _ (Nat.le_add_left _ _)]
  congr 1
  congr 1
  · push_cast; ring
  · ring

private lemma comb {t u : ℕ} {a b x y : ℚ} (ha : D p t a) (hb : D p t b) (hx : D p u (x - 1))
    (hy : D p u (y - 1)) : D p (3 * t + u) ((a * x) ^ 2 * (b * y) - a ^ 2 * b) := by
  have hx0 : D p 0 (x + 1) := (((hx.le (Nat.zero_le _)).add D.one).add D.one).congr (by ring)
  have hy0 : D p 0 y := ((hy.le (Nat.zero_le _)).add D.one).congr (by ring)
  have h1 : D p (3 * t) (a ^ 2 * b) := ((ha.pow 2).mul hb).le (by omega)
  have h2 : D p u ((x - 1) * (x + 1) * y + (y - 1)) := ((hx.mul0 hx0).mul0 hy0).add hy
  exact (h1.mul h2).congr (by ring)

private lemma gen (c1 c3 : ℕ → ℕ → ℚ)
    (hd1 : ∀ k i, D p 0 (c1 k i)) (hd3 : ∀ k i, D p 0 (c3 k i))
    (hv1 : ∀ a β u w i, i = p ^ β * u → ¬ p ∣ u → β < a → i ≤ p ^ a * w →
      D p (a - β) (c1 (p ^ a * w) i))
    (hv3 : ∀ a β u w i, i = p ^ β * u → ¬ p ∣ u → β < a → i ≤ p ^ a * w →
      D p (a - β) (c3 (p ^ a * w) i))
    (hr1 : ∀ s k0 l0, l0 ≤ k0 → ∃ ρ, c1 (p * (p ^ s * k0)) (p * (p ^ s * l0)) =
      c1 (p ^ s * k0) (p ^ s * l0) * ρ ∧ D p (3 * (s + 1)) (ρ - 1))
    (hr3 : ∀ s k0 l0, l0 ≤ k0 → ∃ ρ, c3 (p * (p ^ s * k0)) (p * (p ^ s * l0)) =
      c3 (p ^ s * k0) (p ^ s * l0) * ρ ∧ D p (3 * (s + 1)) (ρ - 1))
    (e m : ℕ) :
    D p (3 * (e + 1)) (S c1 c3 (p * (m * p ^ e)) - S c1 c3 (m * p ^ e)) := by
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨K, hK⟩ : ∃ K, K = m * p ^ e := ⟨_, rfl⟩
  rw [← hK]
  unfold S
  rw [split_range p K hp0]
  have hk : p * K = p ^ (e + 1) * m := by rw [hK]; ring
  have hU : D p (3 * (e + 1)) (∑ i ∈ (range (p * K + 1)).filter (fun i => ¬ p ∣ i),
      c1 (p * K) i ^ 2 * c3 (p * K) i) := by
    apply D.sum
    intro i hi
    rw [mem_filter, mem_range] at hi
    have hi' : i = p ^ 0 * i := by ring
    have hle : i ≤ p ^ (e + 1) * m := by rw [← hk]; exact Nat.lt_succ_iff.mp hi.1
    have h1 := hv1 (e + 1) 0 i m i hi' hi.2 (by omega) hle
    have h3 := hv3 (e + 1) 0 i m i hi' hi.2 (by omega) hle
    rw [hk]
    exact ((h1.pow 2).mul h3).le (by omega)
  have hP : D p (3 * (e + 1)) (∑ l ∈ range (K + 1),
      (c1 (p * K) (p * l) ^ 2 * c3 (p * K) (p * l) - c1 K l ^ 2 * c3 K l)) := by
    apply D.sum
    intro l hl
    rw [mem_range] at hl
    have hlK : l ≤ K := Nat.lt_succ_iff.mp hl
    have hK' : K = p ^ e * m := by rw [hK]; ring
    obtain ⟨s, k0, l0, hse, hKs, hls, hlk, h1, h3⟩ : ∃ s k0 l0, s ≤ e ∧ K = p ^ s * k0 ∧
        l = p ^ s * l0 ∧ l0 ≤ k0 ∧ D p (e - s) (c1 K l) ∧ D p (e - s) (c3 K l) := by
      by_cases hdiv : p ^ e ∣ l
      · obtain ⟨l0, hl0⟩ := hdiv
        refine ⟨e, m, l0, le_rfl, hK', hl0, ?_, by rw [Nat.sub_self]; exact hd1 K l,
          by rw [Nat.sub_self]; exact hd3 K l⟩
        apply Nat.le_of_mul_le_mul_left _ (pow_pos hp0 e)
        rw [← hl0, ← hK']
        exact hlK
      · have hl0 : l ≠ 0 := by rintro rfl; exact hdiv (dvd_zero _)
        obtain ⟨β, u, hu, hlu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hl0 p hp.out.one_lt.ne'
        have hβ : β < e := by
          by_contra hc
          apply hdiv
          rw [hlu]
          exact Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) u
        have hpe : p ^ e = p ^ β * p ^ (e - β) := by rw [← pow_add]; congr 1; omega
        have hKb : K = p ^ β * (m * p ^ (e - β)) := by rw [hK', hpe]; ring
        refine ⟨β, m * p ^ (e - β), u, hβ.le, hKb, hlu, ?_, ?_, ?_⟩
        · apply Nat.le_of_mul_le_mul_left _ (pow_pos hp0 β)
          rw [← hlu, ← hKb]
          exact hlK
        · rw [hK']
          exact hv1 e β u m l hlu hu hβ (hK' ▸ hlK)
        · rw [hK']
          exact hv3 e β u m l hlu hu hβ (hK' ▸ hlK)
    obtain ⟨ρ1, hρ1, hD1⟩ := hr1 s k0 l0 hlk
    obtain ⟨ρ3, hρ3, hD3⟩ := hr3 s k0 l0 hlk
    rw [hKs, hls] at h1 h3 ⊢
    rw [hρ1, hρ3]
    exact (comb h1 h3 hD1 hD3).le (by omega)
  refine (hP.add hU).congr ?_
  rw [Finset.sum_sub_distrib]
  ring

private lemma rcA (n k i : ℕ) (hn : n ≤ 1) :
    Ring.choose (((n : ℤ) - 2) * (k : ℤ) + (i : ℤ) - 1) i =
      (-1) ^ i * (((2 - n) * k).choose i : ℤ) := by
  have h := Ring.choose_neg ((((2 - n) * k : ℕ) : ℤ) - i + 1) i
  have e : -((((2 - n) * k : ℕ) : ℤ) - i + 1) = ((n : ℤ) - 2) * (k : ℤ) + (i : ℤ) - 1 := by
    push_cast [Nat.cast_sub (by omega : n ≤ 2)]; ring
  rw [e] at h
  rw [h]
  have e2 : (((2 - n) * k : ℕ) : ℤ) - i + 1 + i - 1 = (((2 - n) * k : ℕ) : ℤ) := by ring
  rw [e2, Ring.choose_natCast, Units.smul_def, smul_eq_mul, Int.negOnePow_def, zpow_natCast]
  simp

private lemma rcB (n k i : ℕ) (hn : 2 ≤ n) :
    Ring.choose (((n : ℤ) - 2) * (k : ℤ) + (i : ℤ) - 1) i =
      (((n - 2) * k + i - 1).choose i : ℤ) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [Ring.choose_zero_right]
  · have e : ((n : ℤ) - 2) * (k : ℤ) + (i : ℤ) - 1 = (((n - 2) * k + i - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_trans hi (Nat.le_add_left i _))]
      push_cast [Nat.cast_sub hn]
      ring
    rw [e, Ring.choose_natCast]

private lemma TA (n k : ℕ) (hn : n ≤ 1) : ((T n k : ℤ) : ℚ) = S (c1 n) (c3A n) k := by
  unfold T S c1 c3A
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rcA n k i hn]
  push_cast
  ring

private lemma TB (n k : ℕ) (hn : 2 ≤ n) : ((T n k : ℤ) : ℚ) = S (c1 n) (c3B n) k := by
  unfold T S c1 c3B
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rcB n k i hn]
  push_cast
  ring

theorem final : ∀ n p m r : ℕ, p.Prime → 5 ≤ p → 1 ≤ m → 1 ≤ r →
    ((p : ℤ) ^ (3 * r)) ∣ T n (m * p ^ r) - T n (m * p ^ (r - 1)) := by
  intro n p m r hp h5 hm hr
  haveI := Fact.mk hp
  obtain ⟨e, rfl⟩ : ∃ e, r = e + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hk : m * p ^ (e + 1) = p * (m * p ^ e) := by ring
  rw [hk]
  apply D.dvd
  push_cast
  rcases le_or_gt n 1 with hn | hn
  · rw [TA n _ hn, TA n _ hn]
    exact gen (c1 n) (c3A n) (fun k i => D.nat _)
      (fun k i => D.mul0' (by simpa using (D.int (p := p) (-1)).pow0 i) (D.nat _))
      (hv1 n) (fun a β u w i hi hu _ _ => hv3A n a β u w i hi hu)
      (hr1 h5 n) (fun s k0 l0 _ => hr3A h5 n s k0 l0) e m
  · rw [TB n _ hn, TB n _ hn]
    exact gen (c1 n) (c3B n) (fun k i => D.nat _) (fun k i => D.nat _)
      (hv1 n) (fun a β u w i hi hu _ _ => hv3B n a β u w i hi hu)
      (hr1 h5 n) (fun s k0 l0 _ => hr3B h5 n s k0 l0) e m

end A364303P

theorem OMA.solution : type_of% @OMA.S_oeis_a364303.main := A364303P.final
