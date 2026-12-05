import FormalConjectures.Wikipedia.Kakeya

/-!
# The sharp finite-field Kakeya bound

A polynomial is represented by its coefficients on a truncated set of monomials.
Restricting its horizontal Hasse derivatives to chosen lines produces univariate
polynomials. Their highest coefficients detect the highest homogeneous part by
interpolation on the direction grid. At a point, constraints below the first
degree cutoff use only its common Taylor coefficients, independently of the line.
Counting the resulting independent coordinates and taking the multiplicity
parameter to infinity gives the bound of Bukh and Chao.
-/

namespace KakeyaAux

open Polynomial

/-- The sum of root multiplicities bounds the degree needed for uniform vanishing. -/
theorem uni_zero {F : Type*} [Field F] [Fintype F] {f : Polynomial F} {r : ℕ}
    (hd : f.natDegree < Fintype.card F * r)
    (hz : ∀ t : F, ∀ j < r, (f.comp (C t + X)).coeff j = 0) : f = 0 := by
  classical
  by_contra hf
  have h (t : F) : r ≤ f.roots.count t := by
    rw [count_roots, rootMultiplicity_eq_natTrailingDegree]
    apply le_natTrailingDegree (mt comp_X_add_C_eq_zero_iff.mp hf)
    simpa only [add_comm X (C t)] using hz t
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun t _ => h t
  have hcount : ∑ t : F, f.roots.count t = f.roots.card :=
    Multiset.sum_count_eq_card fun _ _ => Finset.mem_univ _
  rw [hcount] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  exact (hd.not_ge (hsum.trans f.card_roots'))

theorem binom_coeff {F : Type*} [CommSemiring F] (t : F) (k j : ℕ) :
    ((C t + X) ^ k).coeff j = (k.choose j : F) * t ^ (k-j) := by
  rw [add_comm, coeff_X_add_C_pow, mul_comm]

noncomputable def jetFactor {F : Type*} [Field F] (a i : ℕ) (p b : F) : Polynomial F :=
  C (a.choose i : F) * (C p + C b * X) ^ (a - i)

def transFactor {F : Type*} [Field F] (a e : ℕ) (p : F) : F :=
  (a.choose e : F) * p ^ (a - e)

theorem jetFactor_expand {F : Type*} [Field F] {a B : ℕ} (ha : a < B) (i : ℕ) (p b : F) :
    jetFactor a i p b = ∑ e : Fin B, C (transFactor a e p) * jetFactor e i 0 b := by
  classical
  let v : Polynomial F := C b * X
  let f : Polynomial (Polynomial F) := (C (C p) + X) ^ a
  have hdeg : f.natDegree ≤ a := by
    apply (natDegree_pow_le_of_le a (p := C (C p) + X) (m := 1) ?_).trans
    · simp
    · exact natDegree_add_le_of_degree_le (by simp) (by simp)
  have h := congrArg (fun u : Polynomial (Polynomial F) => (u.comp (C v + X)).coeff i)
    (f.as_sum_range_C_mul_X_pow' (hdeg.trans_lt ha))
  rw [show f.comp (C v + X) = (C (C p + v) + X) ^ a by
    simp [f, pow_comp, add_comp, add_assoc]] at h
  rw [binom_coeff, sum_comp, finsetSum_coeff] at h
  simp only [C_mul_comp, X_pow_comp, coeff_C_mul, binom_coeff, f] at h
  rw [Fin.sum_univ_eq_sum_range (fun e : ℕ => C (transFactor a e p) * jetFactor e i 0 b)]
  simpa only [v, jetFactor, transFactor, map_mul, map_pow, _root_.map_natCast, map_zero, zero_add,
    mul_assoc] using h

end KakeyaAux

noncomputable section

namespace KakeyaLines

open Polynomial Finset KakeyaAux

variable {F : Type*} [Field F] {n : ℕ}

def weight (a : Fin n → ℕ) : ℕ := ∑ k, a k

/-- Restriction of the Hasse derivative of a monomial to the line through p in direction b. -/
def term (a i : Fin n → ℕ) (p b : Fin n → F) : Polynomial F :=
  ∏ k, jetFactor (a k) (i k) (p k) (b k)

def symbol (a i : Fin n → ℕ) (b : Fin n → F) : F :=
  ∏ k, transFactor (a k) (i k) (b k)

private theorem bad_factor {a i : Fin n → ℕ} (h : ¬ i ≤ a) (p b : Fin n → F) :
    term a i p b = 0 ∧ symbol a i b = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, a k < i k := by
    simpa only [Pi.le_def, not_forall, not_le] using h
  constructor <;> apply Finset.prod_eq_zero (Finset.mem_univ k) <;>
    simp [jetFactor, transFactor, Nat.choose_eq_zero_of_lt hk]

private theorem factor_degree (a i : ℕ) (p b : F) :
    (jetFactor a i p b).natDegree ≤ a - i := by
  have H : (C p + C b * X).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (a-i) H))

private theorem factor_top (a i : ℕ) (p b : F) :
    (jetFactor a i p b).coeff (a - i) = transFactor a i b := by
  have H : (C p + C b * X).natDegree ≤ 1 :=
    (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  simp only [jetFactor, transFactor, coeff_C_mul]
  congr 1
  simpa using (coeff_pow_of_natDegree_le (m := a-i) H)

private theorem top_product {α : Type*} (s : Finset α) (f : α → Polynomial F)
    (v : α → ℕ) (hf : ∀ k ∈ s, (f k).natDegree ≤ v k) :
    (∏ k ∈ s, f k).coeff (∑ k ∈ s, v k) = ∏ k ∈ s, (f k).coeff (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [prod_insert hk, sum_insert hk]
    rw [coeff_mul_add_eq_of_natDegree_le (hf k (by simp))
      ((natDegree_prod_le ..).trans (sum_le_sum fun l hl => hf l (by simp [hl])))]
    rw [ih fun l hl => hf l (by simp [hl])]

theorem term_coeff_top {a i : Fin n → ℕ} (p b : Fin n → F) (j : ℕ)
    (h : weight a ≤ weight i + j) :
    (term a i p b).coeff j =
      if weight a = weight i + j then symbol a i b else 0 := by
  classical
  by_cases H : i ≤ a
  · have he : (∑ k, (a k - i k)) + weight i = weight a := by
      simp only [weight, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (H k)
    by_cases heq : weight a = weight i + j
    · rw [if_pos heq, show j = ∑ k, (a k-i k) by omega]
      unfold term symbol
      rw [top_product _ _ _ (fun k _ => factor_degree ..)]
      exact Finset.prod_congr rfl fun k _ => factor_top ..
    · rw [if_neg heq]
      apply coeff_eq_zero_of_natDegree_lt
      exact ((natDegree_prod_le ..).trans (sum_le_sum fun k _ => factor_degree ..)).trans_lt (by omega)
  · rcases bad_factor H p b with ⟨h₁,h₂⟩
    simp [h₁,h₂]

theorem term_origin (a i : Fin n → ℕ) (b : Fin n → F) (j : ℕ)
    (hj : weight a ≠ weight i + j) : (term a i 0 b).coeff j = 0 := by
  classical
  by_cases H : i ≤ a
  · have he : (∑ k, (a k - i k)) + weight i = weight a := by
      simp only [weight, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (H k)
    have hval : term a i 0 b = C (symbol a i b) * X ^ (∑ k, (a k - i k)) := by
      unfold term symbol
      simp only [jetFactor, Pi.zero_apply, C_0, zero_add, mul_pow, ← mul_assoc,
        Finset.prod_mul_distrib, ← map_pow, ← map_mul, ← map_prod, transFactor,
        Finset.prod_pow_eq_pow_sum]
    rw [hval, C_mul_X_pow_eq_monomial, coeff_monomial, if_neg (by omega)]
  · simp [(bad_factor H (0 : Fin n → F) b).1]

theorem term_shift (a i : Fin n → ℕ) (p b : Fin n → F) (t : F) :
    (term a i p b).comp (C t + X) = term a i (p + t • b) b := by
  classical
  simp only [term, jetFactor, Polynomial.prod_comp, mul_comp, C_comp, pow_comp, add_comp, X_comp,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show C (p k) + C (b k) * (C t + X) = C (p k) + C t * C (b k) + C (b k) * X by ring]

end KakeyaLines

namespace KakeyaLines

open Polynomial Finset KakeyaAux

variable {F : Type*} [Field F] {n : ℕ} {A : Type*} [Fintype A]

def jet (a : A → Fin n → ℕ) (c : A → F) (i : Fin n → ℕ)
    (p b : Fin n → F) : Polynomial F :=
  ∑ u, C (c u) * term (a u) i p b

def localCoeff (a : A → Fin n → ℕ) (c : A → F) (e : Fin n → ℕ)
    (p : Fin n → F) : F :=
  ∑ u, c u * symbol (a u) e p

theorem jet_shift (a : A → Fin n → ℕ) (c : A → F) (i : Fin n → ℕ)
    (p b : Fin n → F) (t : F) :
    (jet a c i p b).comp (C t + X) = jet a c i (p + t • b) b := by
  simp only [jet, Polynomial.sum_comp, mul_comp, C_comp, term_shift]

private theorem term_expand {B : ℕ} (a i : Fin n → ℕ) (p b : Fin n → F)
    (ha : ∀ k, a k < B) :
    term a i p b = ∑ e : Fin n → Fin B,
      C (symbol a (fun k => e k) p) * term (fun k => e k) i 0 b := by
  classical
  unfold term
  conv_lhs => enter [2,k]; rw [jetFactor_expand (ha k)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.prod_mul_distrib, ← map_prod, symbol, Pi.zero_apply]

/-- A line coefficient of order j uses only Taylor coefficients of total order |i| + j. -/
theorem low_jet {B : ℕ} (a : A → Fin n → ℕ) (c : A → F) (i : Fin n → ℕ)
    (p b : Fin n → F) (j : ℕ) (ha : ∀ u k, a u k < B)
    (hz : ∀ e : Fin n → ℕ, weight e = weight i + j → localCoeff a c e p = 0) :
    (jet a c i p b).coeff j = 0 := by
  classical
  have hex : jet a c i p b = ∑ e : Fin n → Fin B,
      C (localCoeff a c (fun k => e k) p) * term (fun k => e k) i 0 b := by
    unfold jet localCoeff
    simp_rw [term_expand (p := p) (b := b) _ _ (ha := ha _), Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp only [map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [hex, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [coeff_C_mul]
  by_cases h : weight (fun k => (e k : ℕ)) = weight i + j
  · rw [hz _ h, zero_mul]
  · rw [term_origin _ _ _ _ h, mul_zero]

theorem jet_coeff (a : A → Fin n → ℕ) (c : A → F) (i : Fin n → ℕ)
    (p b : Fin n → F) (j : ℕ) :
    (jet a c i p b).coeff j = ∑ u, c u * (term (a u) i p b).coeff j := by
  simp only [jet, finsetSum_coeff, coeff_C_mul]

theorem line_zero [Fintype F] {B : ℕ} (a : A → Fin n → ℕ) (c : A → F)
    (i : Fin n → ℕ) (p b : Fin n → F)
    (hB : ∀ u, weight (a u) < Fintype.card F * B)
    (hz : ∀ (t : F) (j : ℕ), Fintype.card F * j + weight i < Fintype.card F * B →
      (jet a c i (p + t • b) b).coeff j = 0) : jet a c i p b = 0 := by
  classical
  let q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  by_contra hn
  let g := jet a c i p b
  let D := g.natDegree
  have hD : q * B > weight i + D := by
    by_contra! h
    have hzero : g.coeff D = 0 := by
      rw [show g = jet a c i p b from rfl, jet_coeff]
      refine Finset.sum_eq_zero fun u _ => ?_
      have hl : weight (a u) < weight i + D := (hB u).trans_le h
      rw [term_coeff_top _ _ _ hl.le, if_neg hl.ne, mul_zero]
    exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (by simpa [D, Polynomial.coeff_natDegree] using hzero)
  let s := weight i
  let R := B - s / q
  have hdiv : s / q < B := (Nat.div_lt_iff_lt_mul hq).2 (by
    rw [mul_comm]; change weight i < q * B; omega)
  have hlow : q * (s / q) ≤ s := Nat.mul_div_le s q
  have hsum : q * R + q * (s / q) = q * B := by
    rw [← Nat.mul_add]; congr 1; exact Nat.sub_add_cancel hdiv.le
  have hd : D < q * R := by change s + D < q * B at hD; omega
  apply hn
  apply KakeyaAux.uni_zero hd
  intro t j hj
  rw [jet_shift]
  apply hz
  have hj' : j + s / q < B := by dsimp [R] at hj; omega
  have h' : (s + j*q) / q < B := by
    rw [Nat.add_mul_div_right _ _ hq, add_comm]; exact hj'
  have hh := (Nat.div_lt_iff_lt_mul hq).1 h'
  change q*j + s < q*B
  simpa [mul_comm, add_comm] using hh

end KakeyaLines

namespace KCGrid

open Finset Polynomial

/-- Induct on the dimension using the highest exponent D in the first variable.
Testing derivatives through order D / q kills the corresponding polynomial in one variable.
The coefficient of degree D then inherits multiplicity at least r - D / q. -/
private theorem grid_aux {F : Type*} [Field F] [Fintype F]
    {ι : Type*} (d : ℕ) (s : Finset ι) (e : ι → Fin d → ℕ) (c : ι → F)
    (hc : ∀ x ∈ s, c x ≠ 0) (hne : s.Nonempty)
    (hin : Set.InjOn e s) (r : ℕ)
    (hd : ∀ x ∈ s, (∑ k, e x k) < Fintype.card F * r)
    (hz : ∀ (b : Fin d → F) (i : Fin d → ℕ), (∑ k, i k) < r →
      ∑ x ∈ s, c x * (∏ k, ((e x k).choose (i k) : F) * b k ^ (e x k - i k)) = 0) :
    False := by
  classical
  induction d generalizing s r with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    have hr : 0 < r := by
      by_contra! h
      simpa [show r = 0 by omega] using hd x hx
    have h := hz 0 0 (by simpa)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
    rw [Finset.sum_eq_single_of_mem x hx] at h
    · exact hc x hx h
    · intro y hy hyx
      exact (hyx (hin hy hx (Subsingleton.elim _ _))).elim
  | succ d ih =>
    let D := s.sup (fun x => e x 0)
    let q := Fintype.card F
    have hq : 0 < q := Fintype.card_pos
    obtain ⟨z, hzmem, hDz⟩ := Finset.exists_mem_eq_sup s hne (fun x => e x 0)
    have htop : e z 0 = D := hDz.symm
    have hmax (x) (hx : x ∈ s) : e x 0 ≤ D := Finset.le_sup (f := fun x => e x 0) hx
    let S := s.filter (fun x => e x 0 = D)
    have hS : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hzmem, htop⟩⟩
    let m := D / q
    have hmD : q * m ≤ D := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have hDlt : D < q * (m + 1) := by
      exact Nat.lt_mul_div_succ D hq
    have hmr : m < r := by
      have h := hd z hzmem
      rw [Fin.sum_univ_succ, htop] at h
      exact (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.mul_comm]; change D < Fintype.card F * r; omega)
    apply ih S (fun x k => e x k.succ) (fun x hx => hc x (Finset.mem_filter.mp hx).1) hS
      (r := r - m)
    · intro x hx y hy h
      obtain ⟨hxs, hxD⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys, hyD⟩ := Finset.mem_filter.mp hy
      apply hin hxs hys
      funext k
      exact Fin.cases (hxD.trans hyD.symm) (congrFun h) k
    · intro x hx
      obtain ⟨hxs, hxD⟩ := Finset.mem_filter.mp hx
      have h := hd x hxs
      rw [Fin.sum_univ_succ, hxD] at h
      change _ < q * (r - m)
      rw [Nat.mul_sub_left_distrib]
      change D + _ < q * r at h
      omega
    · intro b i hi
      let w (x : ι) : F := c x * ∏ k, ((e x k.succ).choose (i k) : F) *
        b k ^ (e x k.succ - i k)
      let f : Polynomial F := ∑ x ∈ s, monomial (e x 0) (w x)
      have hf : f = 0 := by
        apply KakeyaAux.uni_zero (r := m + 1)
        · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le s _ ?_) hDlt
          exact fun x hx => (natDegree_monomial_le _).trans (hmax x hx)
        · intro t j hj
          have hij : (∑ k, (Fin.cons j i) k) < r := by
            rw [Fin.sum_univ_succ]
            simpa using (show j + ∑ k, i k < r by omega)
          have v := hz (Fin.cons t b) (Fin.cons j i) hij
          simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at v
          dsimp only [f]
          rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff]
          convert v using 1
          apply Finset.sum_congr rfl
          intro x _
          rw [← C_mul_X_pow_eq_monomial, C_mul_comp, X_pow_comp, coeff_C_mul, KakeyaAux.binom_coeff]
          dsimp only [w]
          ring
      have hcoef := congrArg (fun g : Polynomial F => g.coeff D) hf
      change (∑ x ∈ s, monomial (e x 0) (w x)).coeff D = (0 : Polynomial F).coeff D at hcoef
      simpa only [S, Finset.sum_filter, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial, Polynomial.coeff_zero, w] using hcoef

theorem grid_vanish_on {F : Type*} [Field F] [Fintype F] {ι : Type*} {d r : ℕ}
    (s : Finset ι) (e : ι → Fin d → ℕ) (c : ι → F) (hin : Set.InjOn e s)
    (hd : ∀ x ∈ s, (∑ k, e x k) < Fintype.card F * r)
    (hz : ∀ (b : Fin d → F) (i : Fin d → ℕ), (∑ k, i k) < r →
      ∑ x ∈ s, c x * (∏ k, ((e x k).choose (i k) : F) * b k ^ (e x k - i k)) = 0) :
    ∀ x ∈ s, c x = 0 := by
  classical
  intro x hx
  by_contra hcx
  let S := s.filter (fun y => c y ≠ 0)
  apply grid_aux d S e c
    (fun y hy => (Finset.mem_filter.mp hy).2) ⟨x, Finset.mem_filter.mpr ⟨hx, hcx⟩⟩
    (hin.mono (Finset.filter_subset _ _)) r (fun y hy => hd y (Finset.mem_filter.mp hy).1)
  intro b i hi
  rw [← hz b i hi]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro y hys hy
  have hcy : c y = 0 := by simpa [S, hys] using hy
  rw [hcy, zero_mul]

end KCGrid

namespace KakeyaLines

open Finset Polynomial KakeyaAux

variable {F : Type*} [Field F] [Fintype F] {d : ℕ} {A : Type*} [Fintype A]

def powers (u : (Fin d → ℕ) × ℕ) : Fin (d+1) → ℕ := Fin.cons u.2 u.1

def dir (b : Fin d → F) : Fin (d+1) → F := Fin.cons 1 b

def orders (i : Fin d → ℕ) : Fin (d+1) → ℕ := Fin.cons 0 i

private theorem weight_powers (u : (Fin d → ℕ) × ℕ) :
    weight (powers u) = weight u.1 + u.2 := by
  simp [weight, powers, Fin.sum_univ_succ, add_comm]

private theorem weight_orders (i : Fin d → ℕ) : weight (orders i) = weight i := by
  simp [weight, orders, Fin.sum_univ_succ]

omit [Fintype F] in
private theorem symbol_dir (u : (Fin d → ℕ) × ℕ) (i : Fin d → ℕ) (b : Fin d → F) :
    symbol (powers u) (orders i) (dir b) =
      ∏ k, ((u.1 k).choose (i k) : F) * b k ^ (u.1 k-i k) := by
  simp [symbol, powers, orders, dir, transFactor, Fin.prod_univ_succ]

/-- Within one homogeneous part, the horizontal exponents determine the vertical exponent.
Use the line coefficients of highest possible degree to recover that part on the direction grid. -/
theorem recover {r : ℕ} (a : A → (Fin d → ℕ) × ℕ) (ha : Function.Injective a)
    (hdeg : ∀ u, weight (a u).1 < Fintype.card F * r) (c : A → F)
    (base : (Fin d → F) → Fin (d+1) → F)
    (hz : ∀ (b : Fin d → F) (i : Fin d → ℕ), weight i < r →
      jet (fun u => powers (a u)) c (orders i) (base b) (dir b) = 0) : c = 0 := by
  classical
  by_contra hc
  let deg (u : A) := weight (powers (a u))
  let S := Finset.univ.filter fun u => c u ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨u, hu⟩ : ∃ u, c u ≠ 0 := by simpa [funext_iff] using hc
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  obtain ⟨u₀, hu₀, hmax⟩ := S.exists_max_image deg hS
  let D := deg u₀
  let T := Finset.univ.filter fun u => deg u = D
  have hin : Set.InjOn (fun u => (a u).1) T := by
    intro x hx y hy he
    change (a x).1 = (a y).1 at he
    apply ha
    apply Prod.ext he
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hy).2
    dsimp [deg] at h₁ h₂
    rw [weight_powers, he] at h₁
    rw [weight_powers] at h₂
    omega
  have hzero := KCGrid.grid_vanish_on T (fun u => (a u).1) c hin (fun u _ => hdeg u)
  apply (Finset.mem_filter.mp hu₀).2
  apply hzero _ u₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  intro b i hi
  change weight i < r at hi
  simp_rw [← symbol_dir]
  by_cases hsmall : weight i ≤ D
  · let j := D - weight i
    have hj : weight (orders i) + j = D := by rw [weight_orders]; dsimp [j]; omega
    have h := congrArg (fun g : Polynomial F => g.coeff j) (hz b i hi)
    simp only [jet_coeff, coeff_zero] at h
    rw [← h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hcu : c u = 0
    · simp [hcu]
    · have hdu : deg u ≤ D := hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu⟩)
      rw [term_coeff_top _ _ _ (hj ▸ hdu), hj]
      change (if deg u = D then _ else _) = _ * (if deg u = D then _ else _)
      split_ifs <;> simp
  · refine Finset.sum_eq_zero fun u hu => ?_
    have hh := (Finset.mem_filter.mp hu).2
    have hbad : ¬ orders i ≤ powers (a u) := by
      intro he
      have hle : weight (orders i) ≤ deg u := Finset.sum_le_sum fun k _ => he k
      rw [weight_orders, hh] at hle
      exact hsmall hle
    rw [(bad_factor hbad (base b) (dir b)).2, mul_zero]

end KakeyaLines

namespace KakeyaCount

open KakeyaLines (weight)

abbrev A (d q m : ℕ) := {a : (Fin d → ℕ) × ℕ //
  weight a.1 + a.2 < ((2*q-1)*m)*q ∧ weight a.1 < (m*q)*q}

abbrev Low (d q m : ℕ) := {a : (Fin d → ℕ) × ℕ // weight a.1 + a.2 < (2*q-1)*m}

abbrev High (d q m : ℕ) := {a : (Fin d → ℕ) × ℕ //
  weight a.1 < m*q ∧ (2*q-1)*m ≤ weight a.1+a.2 ∧ q*a.2 + weight a.1 < q*((2*q-1)*m)}

private abbrev Ball (d t : ℕ) := {h : Fin d → ℕ // weight h < t}

private theorem coord_le_wt {d} (h : Fin d → ℕ) (i : Fin d) : h i ≤ weight h :=
  Finset.single_le_sum (fun j _ ↦ Nat.zero_le (h j)) (Finset.mem_univ i)

private noncomputable instance (d t : ℕ) : Fintype (Ball d t) := by
  let f (h : Ball d t) (i : Fin d) : Fin t := ⟨h.val i, (coord_le_wt _ i).trans_lt h.2⟩
  exact Fintype.ofInjective f fun a b e ↦ Subtype.ext (funext fun i ↦
    congrArg Fin.val (congrFun e i))

private def aEquiv (d q m : ℕ) :
    A d q m ≃ (Σ h : Ball d (m*q*q), Fin (((2*q-1)*m)*q - weight h.1)) where
  toFun a := ⟨⟨a.val.1,a.2.2⟩, ⟨a.val.2, by change a.val.2 < _ - weight a.val.1; have := a.2.1; omega⟩⟩
  invFun a := ⟨(a.1.1,a.2.val), by have := a.2.isLt; exact ⟨by change weight a.1.1 + a.2.val < _; omega, a.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (d q m : ℕ) : Fintype (A d q m) :=
  Fintype.ofEquiv _ (aEquiv d q m).symm

private def lowEquiv (d q m : ℕ) : Low d q m ≃ Ball (d+1) ((2*q-1)*m) where
  toFun a := ⟨Fin.cons a.val.2 a.val.1, by simpa [weight, Fin.sum_univ_succ, add_comm] using a.2⟩
  invFun h := ⟨(fun i ↦ h.val i.succ, h.val 0), by
    simpa [weight, Fin.sum_univ_succ, add_comm] using h.2⟩
  left_inv a := by apply Subtype.ext; apply Prod.ext <;> simp
  right_inv h := by apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

noncomputable instance (d q m : ℕ) : Fintype (Low d q m) :=
  Fintype.ofEquiv _ (lowEquiv d q m).symm

private def highMap {d q m : ℕ} (a : High d q m) :
    Σ _h : Ball d (m*q), Fin ((2*q-1)*m) :=
  ⟨⟨a.val.1,a.2.1⟩, ⟨a.val.2, by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    exact (Nat.le_add_right _ _).trans_lt a.2.2.2⟩⟩

noncomputable instance (d q m : ℕ) : Fintype (High d q m) :=
  Fintype.ofInjective highMap fun _a _b e ↦ Subtype.ext (Prod.ext
    (congrArg (fun z ↦ z.1.val) e) (congrArg (fun z ↦ z.2.val) e))

private def slackEquiv (d t : ℕ) : Ball d (t+1) ≃ {h : Fin (d+1) → ℕ // ∑ i, h i = t} where
  toFun h := ⟨Fin.cons (t - weight h.val) h.val, by
    have := h.2
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change t - weight h.val + weight h.val = t
    omega⟩
  invFun h := ⟨fun j ↦ h.val j.succ, by
    have := h.2
    rw [Fin.sum_univ_succ] at this
    change (∑ i : Fin d, h.val i.succ) < t+1
    omega⟩
  left_inv h := by apply Subtype.ext; funext j; simp
  right_inv h := by
    apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.cons_zero, weight]
      have := h.2
      rw [Fin.sum_univ_succ] at this
      omega
    · simp

private theorem cardBall (d t : ℕ) (ht : 0 < t) :
    Fintype.card (Ball d t) = (t+d-1).choose d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Fintype.card_congr ((slackEquiv d t).trans (Sym.equivNatSumOfFintype _ _).symm),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  simp only [Nat.succ_eq_add_one]
  rw [show d+1+t-1 = d+t by omega, show t+1+d-1 = d+t by omega, Nat.choose_symm_add]

private def ballFiber (d t : ℕ) :
    Ball (d+1) t ≃ (Σ h : Ball d t, Fin (t - weight h.val)) where
  toFun h := by
    have hp := h.2
    change (∑ i, h.val i) < t at hp
    rw [Fin.sum_univ_succ] at hp
    exact ⟨⟨fun j ↦ h.val j.succ, by change (∑ i : Fin d, h.val i.succ) < t; omega⟩,
      ⟨h.val 0, by change h.val 0 < t - ∑ i : Fin d, h.val i.succ; omega⟩⟩
  invFun a := ⟨Fin.cons a.2.val a.1.val, by
    have hp := a.2.isLt
    have hlt := a.1.2
    simp only [weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change a.2.val + weight a.1.val < t
    omega⟩
  left_inv h := by apply Subtype.ext; funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  right_inv a := by rfl

private theorem sumSlack (d t : ℕ) :
    ∑ h : Ball d t, (t - weight h.val) = Fintype.card (Ball (d+1) t) := by
  rw [Fintype.card_congr (ballFiber d t), Fintype.card_sigma]
  simp

private theorem cardA (d q m : ℕ) (hq : 2 ≤ q) :
    Fintype.card (A d q m) = ((2*q-1)*m*q-m*q*q) * Fintype.card (Ball d (m*q*q))
      + Fintype.card (Ball (d+1) (m*q*q)) := by
  have hle : m*q*q ≤ (2*q-1)*m*q := by
    apply Nat.mul_le_mul_right
    rw [Nat.mul_comm m]
    exact Nat.mul_le_mul_right m (by omega)
  rw [Fintype.card_congr (aEquiv d q m), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ = ∑ h : Ball d (m*q*q), (((2*q-1)*m*q-m*q*q) + (m*q*q - weight h.val)) := by
      apply Finset.sum_congr rfl
      intro h _
      have := h.2
      omega
    _ = _ := by rw [Finset.sum_add_distrib, sumSlack]; simp [mul_comm]


/-- Count vertical extensions of a horizontal exponent by adding a slack coordinate. -/
private theorem weightedBall (d r : ℕ) (hd : 0 < d) (hr : 0 < r) :
    (∑ h : Ball d r, (weight h.val + 1)) ≤ d * Fintype.card (Ball (d+1) r) := by
  have hh : (∑ h : Ball d r, (weight h.val + 1)) + Fintype.card (Ball (d+1) r)
      = (r+1) * Fintype.card (Ball d r) := by
    rw [← sumSlack, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _h : Ball d r, (r+1) := by
        apply Finset.sum_congr rfl
        intro h _
        have := h.2
        omega
      _ = _ := by simp [mul_comm]
  have hb : (r+d) * Fintype.card (Ball d r) = (d+1)*Fintype.card (Ball (d+1) r) := by
    rw [cardBall _ _ hr, cardBall _ _ hr]
    have e := Nat.add_one_mul_choose_eq (r+d-1) d
    rw [show r+d-1+1 = r+d by omega] at e
    rw [show r+(d+1)-1 = r+d by omega, mul_comm (d+1)]
    exact e
  have hl : (r+1)*Fintype.card (Ball d r) ≤ (r+d)*Fintype.card (Ball d r) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [hb, ← hh, Nat.add_mul d 1, one_mul] at hl
  omega

private theorem highWidth {d q m : ℕ} (hq : 2 ≤ q) (a : High d q m) :
    a.val.2 - ((2*q-1)*m - weight a.val.1) < weight a.val.1 - weight a.val.1/q := by
  let s := weight a.val.1
  let R := (2*q-1)*m
  have hs : s < m*q := a.2.1
  have hR : m*q ≤ R := by
    dsimp [R]
    rw [mul_comm m]
    exact Nat.mul_le_mul_right m (by omega)
  have hlow : R ≤ s+a.val.2 := a.2.2.1
  have hhigh : q*a.val.2 + s < q*R := a.2.2.2
  have he := Nat.mul_div_le s q
  have hdiv : s/q ≤ s := Nat.div_le_self _ _
  have hb : a.val.2 < R-s/q := by
    by_contra! hc
    have hc' := Nat.mul_le_mul_left q hc
    rw [Nat.mul_sub] at hc'
    omega
  change a.val.2 - (R-s) < s-s/q
  omega

private theorem widthIneq (s q : ℕ) (hq : 2 ≤ q) :
    q*(s-s/q) ≤ (q-1)*(s+1) := by
  have ht := Nat.mod_add_div s q
  have hm := Nat.mod_lt s (by omega : 0<q)
  have he := Nat.mul_div_le s q
  have hq' : q-1+1=q := by omega
  rw [Nat.mul_sub]
  have hs : q*(s/q) ≤ q*s := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
  have heq := Nat.sub_add_cancel hs
  nlinarith [congrArg (· * s) hq', Nat.le_of_lt_succ (show s%q < (q-1)+1 by omega)]

private theorem cardHigh (d q m : ℕ) (hd : 0 < d) (hq : 2 ≤ q) (hm : 0 < m) :
    q * Fintype.card (High d q m) ≤ (q-1)*d*Fintype.card (Ball (d+1) (m*q)) := by
  let f (a : High d q m) : Σ h : Ball d (m*q), Fin (weight h.val - weight h.val/q) :=
    ⟨⟨a.val.1,a.2.1⟩, ⟨_,highWidth hq a⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have e : a.val.1 = b.val.1 := congrArg (fun z ↦ z.1.val) hab
    have ej : a.val.2 - ((2*q-1)*m - weight a.val.1)
        = b.val.2 - ((2*q-1)*m - weight b.val.1) := congrArg (fun z ↦ z.2.val) hab
    have ha := a.2.2.1
    have hb := b.2.2.1
    rw [e] at ej ha
    exact Subtype.ext (Prod.ext e (by omega))
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  calc
    _ ≤ q * ∑ h : Ball d (m*q), (weight h.val-weight h.val/q) := Nat.mul_le_mul_left _ hc
    _ ≤ (q-1) * ∑ h : Ball d (m*q), (weight h.val+1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun h _ ↦ widthIneq _ _ hq
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (weightedBall _ _ hd (Nat.mul_pos hm (by omega)))

private theorem ballLower (d t : ℕ) (ht : 0<t) :
    t^d ≤ d.factorial * Fintype.card (Ball d t) := by
  rw [cardBall _ _ ht, ← Nat.ascFactorial_eq_factorial_mul_choose']
  exact Nat.pow_succ_le_ascFactorial _ _

private theorem ballUpper (d t : ℕ) (ht : 0<t) :
    d.factorial * Fintype.card (Ball d t) ≤ (t+d-1)^d := by
  rw [cardBall _ _ ht, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow _ _


private theorem finiteEstimate (d q m K : ℕ) (hd : 0 < d) (hq : 2 ≤ q) (hm : 0 < m)
    (h : Fintype.card (A d q m) ≤ K*Fintype.card (Low d q m)
      + q^(d+1)*Fintype.card (High d q m)) :
    q*((d+1)*((q-1)*m*q)*(m*q*q)^d + (m*q*q)^(d+1)) ≤
      K*q*((2*q-1)*m+d)^(d+1) + q^(d+1)*(q-1)*d*(m*q+d)^(d+1) := by
  have hr : 0 < m*q := Nat.mul_pos hm (by omega)
  have hs : 0 < m*q*q := Nat.mul_pos hr (by omega)
  have hR : 0 < (2*q-1)*m := Nat.mul_pos (by omega) hm
  have e : (2*q-1)*m*q-m*q*q = (q-1)*m*q := by
    rw [show 2*q-1 = q+(q-1) by omega, add_mul, add_mul, mul_comm q m, Nat.add_sub_cancel_left]
  have ha : (d+1)*((q-1)*m*q)*(m*q*q)^d + (m*q*q)^(d+1)
      ≤ (d+1).factorial * Fintype.card (A d q m) := by
    rw [cardA _ _ _ hq, e, Nat.mul_add]
    apply Nat.add_le_add _ (ballLower (d+1) _ hs)
    have hb := Nat.mul_le_mul_left ((d+1)*((q-1)*m*q)) (ballLower d _ hs)
    rw [Nat.factorial_succ]
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hb
  have hl : (d+1).factorial * Fintype.card (Low d q m) ≤ ((2*q-1)*m+d)^(d+1) := by
    rw [Fintype.card_congr (lowEquiv d q m)]
    simpa only [Nat.add_succ_sub_one] using ballUpper (d+1) _ hR
  have hh : q*(d+1).factorial * Fintype.card (High d q m) ≤
      (q-1)*d*(m*q+d)^(d+1) := by
    calc
      _ = (d+1).factorial * (q*Fintype.card (High d q m)) := by ring
      _ ≤ (d+1).factorial * ((q-1)*d*Fintype.card (Ball (d+1) (m*q))) :=
        Nat.mul_le_mul_left _ (cardHigh _ _ _ hd hq hm)
      _ = (q-1)*d*((d+1).factorial*Fintype.card (Ball (d+1) (m*q))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa only [Nat.add_succ_sub_one] using ballUpper (d+1) _ hr)
  calc
    _ ≤ q*((d+1).factorial * Fintype.card (A d q m)) := Nat.mul_le_mul_left _ ha
    _ ≤ q*((d+1).factorial * (K*Fintype.card (Low d q m)+q^(d+1)*Fintype.card (High d q m))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    _ = K*q*((d+1).factorial*Fintype.card (Low d q m))
      + q^(d+1)*(q*(d+1).factorial*Fintype.card (High d q m)) := by ring
    _ ≤ _ := by
      simpa only [mul_assoc] using Nat.add_le_add (Nat.mul_le_mul_left (K*q) hl)
        (Nat.mul_le_mul_left (q^(d+1)) hh)

open Filter Topology in
theorem finish {d q K : ℕ} (hd : 0 < d) (hq : 2 ≤ q)
    (h : ∀ m : ℕ, 0 < m → Fintype.card (A d q m) ≤ K * Fintype.card (Low d q m)
      + q^(d+1)*Fintype.card (High d q m)) :
    (q:ℚ)^(d+1)/(2-1/(q:ℚ))^d ≤ K := by
  let Q : ℚ := q
  let D : ℚ := d
  let N : ℚ := K
  have hQ : 2 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQ0 : 0 < Q := by linarith
  have hP : 0 < 2*Q-1 := by linarith
  have hlimit : Tendsto (fun m : ℕ ↦ D / (m:ℚ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have eQ : Tendsto (fun m : ℕ ↦ Q+D/(m:ℚ)) atTop (𝓝 Q) := by
    simpa using tendsto_const_nhds.add hlimit
  have eP : Tendsto (fun m : ℕ ↦ (2*Q-1)+D/(m:ℚ)) atTop (𝓝 (2*Q-1)) := by
    simpa using tendsto_const_nhds.add hlimit
  let L := Q*((D+1)*((Q-1)*Q)*(Q*Q)^d+(Q*Q)^(d+1))
  have main : L ≤ N*Q*(2*Q-1)^(d+1)+Q^(d+1)*(Q-1)*D*Q^(d+1) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_const_nhds.mul (eP.pow _)).add (tendsto_const_nhds.mul (eQ.pow _)))
    filter_upwards [eventually_gt_atTop 0] with m hm
    change L ≤ N*Q*((2*Q-1)+D/(m:ℚ))^(d+1)+Q^(d+1)*(Q-1)*D*(Q+D/(m:ℚ))^(d+1)
    have hq1 : 1 ≤ q := by omega
    have h2q : 1 ≤ 2*q := by omega
    have est := finiteEstimate d q m K hd hq hm (h m hm)
    have estQ : Q*((D+1)*((Q-1)*m*Q)*(m*Q*Q)^d + (m*Q*Q)^(d+1)) ≤
        N*Q*((2*Q-1)*m+D)^(d+1) + Q^(d+1)*(Q-1)*D*((m:ℚ)*Q+D)^(d+1) := by
      dsimp [Q,D,N]
      exact_mod_cast (by simpa only [Nat.cast_ofNat] using est)
    have hmp : 0 < (m:ℚ) := by exact_mod_cast hm
    apply (mul_le_mul_iff_left₀ (pow_pos hmp (d+1))).mp 
    calc
      L * (m:ℚ)^(d+1) = Q*((D+1)*((Q-1)*m*Q)*(m*Q*Q)^d + (m*Q*Q)^(d+1)) := by
        dsimp [L]
        simp only [pow_succ, mul_pow]
        ring
      _ ≤ _ := estQ
      _ = _ := by
        have ep : (2*Q-1)*m+D = ((2*Q-1)+D/(m:ℚ))*m := by field_simp
        have eq : (m:ℚ)*Q+D = (Q+D/(m:ℚ))*m := by field_simp
        rw [ep,eq,mul_pow,mul_pow]
        ring
  have hden : 2-1/Q = (2*Q-1)/Q := by field_simp
  change Q^(d+1)/(2-1/Q)^d ≤ N
  rw [hden]
  apply (div_le_iff₀ (pow_pos (div_pos hP hQ0) _)).2
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hQ0 _)).2
  apply (mul_le_mul_iff_right₀ (mul_pos hQ0 hP)).1
  dsimp [L] at main
  simp only [pow_succ, mul_pow] at main ⊢
  nlinarith only [main]

end KakeyaCount

namespace KakeyaLines

open KakeyaCount Finset Polynomial

private def rowMap {F I J : Type*} [Field F] [Fintype I] (w : J → I → F) :
    (I → F) →ₗ[F] (J → F) where
  toFun c j := ∑ u, c u * w j u
  map_add' c c' := by ext j; simp [add_mul, sum_add_distrib]
  map_smul' s c := by ext j; simp [mul_assoc, mul_sum]

private theorem dimension_bound {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (K : Finset (Fin (d+1) → F)) (hK : Kakeya.IsKakeyaFinite K) (m : ℕ) :
    Fintype.card (A d (Fintype.card F) m) ≤
      K.card * Fintype.card (Low d (Fintype.card F) m) +
      Fintype.card F ^ (d+1) * Fintype.card (High d (Fintype.card F) m) := by
  classical
  let q := Fintype.card F
  let r := m*q
  let B := (2*q-1)*m
  have hdir (b : Fin d → F) : dir b ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    simp [dir] at h₀
  choose base hbase using fun b : Fin d → F => hK (dir b) (hdir b)
  let pt (b : Fin d → F) (t : F) := base b + t • dir b
  let I := A d q m
  let a (u : I) := powers u.val
  -- Each point contributes its low Taylor coefficients once. For high coefficients,
  -- a direction and a field parameter specify the incidence on the chosen line.
  let J := (K × Low d q m) ⊕ (((Fin d → F) × F) × High d q m)
  let w : J → I → F := fun row u => match row with
    | .inl (p,e) => symbol (a u) (powers e.val) p.val
    | .inr ((b,t),ij) =>
      (term (a u) (orders ij.val.1) (pt b t) (dir b)).coeff ij.val.2
  let L := rowMap w
  have hiL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    refine recover (fun u : I => u.val) Subtype.val_injective (r := r) ?_ c base ?_
    · intro u
      change weight u.val.1 < q * (m*q)
      rw [mul_comm q (m*q)]
      exact u.property.2
    intro b i hi
    apply line_zero (B := B)
    · intro u
      rw [weight_powers]
      change weight u.val.1 + u.val.2 < q*B
      rw [mul_comm q B]
      exact u.property.1
    intro t j hj
    change (jet a c (orders i) (pt b t) (dir b)).coeff j = 0
    rw [weight_orders] at hj
    by_cases hs : weight i + j < B
    · apply low_jet (B := B*q)
      · intro u k
        have hh : a u k ≤ weight (a u) :=
          Finset.single_le_sum (fun l _ => Nat.zero_le (a u l)) (Finset.mem_univ k)
        have hdeg : weight (a u) < B*q := by
          rw [show a u = powers u.val from rfl, weight_powers]
          exact u.property.1
        exact hh.trans_lt hdeg
      intro e he
      let v := (fun l : Fin d => e l.succ, e 0)
      have hv : powers v = e := by
        funext l; refine Fin.cases ?_ (fun k => ?_) l <;> simp [powers, v]
      have hsize : weight v.1 + v.2 < B := by
        rw [← weight_powers, hv, he, weight_orders]
        exact hs
      let p : K := ⟨pt b t, hbase b t⟩
      let z : Low d q m := ⟨v, hsize⟩
      have H := congrFun hc (Sum.inl (p,z))
      change localCoeff a c (powers v) (pt b t) = 0 at H
      rwa [hv] at H
    · let ij : High d q m := ⟨(i,j), hi, Nat.le_of_not_gt hs, hj⟩
      have H := congrFun hc (Sum.inr ((b,t),ij))
      rw [jet_coeff]
      exact H
  have hrank := LinearMap.finrank_le_finrank_of_injective hiL
  simp only [Module.finrank_fintype_fun_eq_card] at hrank
  simpa [I, J, q, Fintype.card_prod, Fintype.card_fun, pow_succ] using hrank

end KakeyaLines

theorem OMA.solution : type_of% @Kakeya.kakeya_finite := by
  intro F _ _ n hn K hK
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases d with
  | zero =>
    obtain ⟨a, ha⟩ := hK (fun _ => 1) (by
      intro h; simpa using congrFun h (0 : Fin 1))
    let f (t : F) : K := ⟨_, ha t⟩
    have hf : Function.Injective f := by
      intro t s h
      have hh := congrArg (fun z : K => z.val 0) h
      simpa [f] using hh
    have hcard := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hcard
    simpa using (show (Fintype.card F : ℚ) ≤ K.card by exact_mod_cast hcard)
  | succ d =>
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    simpa using KakeyaCount.finish (d := d+1) (K := K.card) (by omega) hq
      (fun m _ => KakeyaLines.dimension_bound K hK m)

end
