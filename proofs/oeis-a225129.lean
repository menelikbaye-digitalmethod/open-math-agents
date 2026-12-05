import OMAStatements.S_oeis_a225129
namespace OMA.S_oeis_a225129
open Filter Finset Matrix
open Filter Finset Matrix

private structure PrimeStream where
  term : ℕ → ℕ
  increasing : StrictMono term
  prime (n : ℕ) : (term n).Prime

section
variable (s : PrimeStream)

private noncomputable def scaleInput : ℕ → ℤ
  | 0 => 1
  | n+1 => (s.term (n+1) : ℤ) * (s.term 0:ℤ)^n
private noncomputable def intSeries : PowerSeries ℤ :=
  (PowerSeries.mk (scaleInput s)).invOfUnit 1
private noncomputable def c (n : ℕ) : ℤ := PowerSeries.coeff n (intSeries s)
private theorem c_zero : c s 0 = 1 := by
  simp [c, intSeries, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
private theorem c_rec (n : ℕ) :
    (∑ i ∈ range (n+1), (s.term (i+1) : ℤ)*(s.term 0:ℤ)^i*c s (n-i)) + c s (n+1) = 0 := by
  have h := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_invOfUnit (PowerSeries.mk (scaleInput s)) 1 (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; rfl))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h
  simpa [scaleInput, c, intSeries] using h
private theorem b_rec (n : ℕ) :
    (∑ i ∈ range (n+1), (s.term (i+1) : ℚ)*reciprocal s.term (n-i)) + (s.term 0:ℚ)*reciprocal s.term (n+1) = 0 := by
  have h := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.mul_inv_cancel (primeSeries s.term) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [primeSeries, (s.prime 0).ne_zero]))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h
  simpa [reciprocal, primeSeries, (s.prime 0).ne_zero] using h
private theorem b_zero : reciprocal s.term 0 = 1/(s.term 0:ℚ) := by
  rw [reciprocal, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff, primeSeries, PowerSeries.coeff_mk]
  exact inv_eq_one_div _
private theorem c_scale (n : ℕ) : (c s n : ℚ) = (s.term 0:ℚ)^(n+1)*reciprocal s.term n := by
  have hd : (s.term 0:ℚ) ≠ 0 := by exact_mod_cast (s.prime 0).ne_zero
  induction n using Nat.strong_induction_on with
  | h n IH =>
    cases n with
    | zero => simp [c_zero s, b_zero s, hd]
    | succ n =>
      have hc : (∑ i ∈ range (n+1), (s.term (i+1):ℚ)*(s.term 0:ℚ)^i*(c s (n-i):ℚ)) + (c s (n+1):ℚ) = 0 := by
        exact_mod_cast c_rec s n
      have hs : (∑ i ∈ range (n+1), (s.term (i+1):ℚ)*(s.term 0:ℚ)^i*(c s (n-i):ℚ)) =
          (s.term 0:ℚ)^(n+1)*(∑ i ∈ range (n+1), (s.term (i+1):ℚ)*reciprocal s.term (n-i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [IH (n-i) (by omega)]
        have hpow : (s.term 0:ℚ)^i * (s.term 0:ℚ)^(n-i+1) = (s.term 0:ℚ)^(n+1) := by rw [← pow_add]; congr 1; omega
        linear_combination (s.term (i+1) : ℚ) * reciprocal s.term (n-i) * hpow
      rw [hs] at hc
      rw [pow_succ (s.term 0:ℚ) (n+1)]
      linear_combination hc - (s.term 0:ℚ)^(n+1)*b_rec s n
private theorem c_mod (n : ℕ) : (c s n : ZMod (s.term 0)) ≠ 0 := by
  let : Fact (Nat.Prime (s.term 0)) := ⟨s.prime 0⟩
  induction n with
  | zero => simp [c_zero s]
  | succ n ih =>
    have h := congrArg (Int.castRingHom (ZMod (s.term 0))) (c_rec s n)
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, Int.coe_castRingHom,
      Int.cast_natCast] at h
    rw [Finset.sum_range_succ'] at h
    simp at h
    intro hn
    rw [hn, add_zero, mul_eq_zero] at h
    apply h.elim _ ih
    intro he
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).1 he
    exact ((Nat.dvd_prime (s.prime 1)).1 hdiv).elim (s.prime 0).ne_one (s.increasing (by decide : 0<1)).ne
private theorem num_eq (n : ℕ) : numerator s.term n = c s n := by
  have co : (c s n).natAbs.Coprime (s.term 0) := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd (s.prime 0)]
    exact fun h => c_mod s n <| (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      (Int.dvd_natAbs.1 <| Int.natCast_dvd_natCast.2 h)
  have hn : 0 < (s.term 0:ℤ) := by exact_mod_cast (s.prime 0).pos
  have h := Rat.num_div_eq_of_coprime (a := c s n) (b := (s.term 0:ℤ)^(n+1)) (by positivity)
      (by simpa using co.pow_right (n+1))
  have he : reciprocal s.term n = (c s n : ℚ)/(s.term 0:ℚ)^(n+1) := by
    rw [c_scale s]; field_simp [ne_of_gt hn, (s.prime 0).ne_zero]
  simpa [numerator, he] using h
private theorem c_ne (n : ℕ) : c s n ≠ 0 := fun h => c_mod s n (by simp [h])
private theorem br_scale (n : ℕ) : (c s n : ℝ) = (s.term 0:ℝ)^(n+1)*(reciprocal s.term n : ℝ) := by
  exact_mod_cast c_scale s n
private theorem r_ne (n : ℕ) : (reciprocal s.term n : ℝ) ≠ 0 := by
  intro h
  have h' := br_scale s n
  rw [h, mul_zero, Int.cast_eq_zero] at h'
  exact c_ne s n h'
private theorem decay {L : ℝ}
    (hL : Tendsto (fun n => (numerator s.term (n+1):ℝ)/(numerator s.term n:ℝ)) atTop (nhds L))
    (hlt : |L| < (s.term 0:ℝ)) : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      ∀ n, |(reciprocal s.term n : ℝ)| ≤ C*r^n := by
  have hd : (0:ℝ) < s.term 0 := by exact_mod_cast (s.prime 0).pos
  simp only [num_eq s] at hL
  have hratio (n : ℕ) :
      |(c s (n+1) : ℝ)/(c s n : ℝ)|/(s.term 0:ℝ) = |(reciprocal s.term (n+1):ℝ)|/|(reciprocal s.term n : ℝ)| := by
    rw [br_scale s, br_scale s, pow_succ (s.term 0:ℝ) (n+1), abs_div]
    simp only [abs_mul, abs_pow, abs_of_pos hd]
    field_simp [ne_of_gt hd]
  have ht := hL.abs.div_const (s.term 0:ℝ)
  simp only [hratio] at ht
  let r := (|L|/(s.term 0:ℝ) + 1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; have hh := (div_lt_one hd).2 hlt; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (show |L|/(s.term 0:ℝ)<r by dsimp [r]; have hh := (div_lt_one hd).2 hlt; linarith))
  let g (n : ℕ) := |(reciprocal s.term n : ℝ)|/r^n
  have hg (n) (hn : N≤n) : g (n+1) ≤ g n := by
    have hb := ((div_lt_iff₀ (abs_pos.2 (r_ne s n))).1 (hN n hn)).le
    dsimp [g]
    rw [pow_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hb (pow_nonneg hr.le n)
  let C := 1+ ∑ i ∈ range (N+1), g i
  have g0 (i) : 0 ≤ g i := by dsimp [g]; positivity
  have hC (i) (hi : i≤N) : g i ≤ C := by
    have h := Finset.single_le_sum (f := g) (fun i _ => g0 i) (Finset.mem_range.2 (by omega : i<N+1))
    dsimp [C]; linarith
  have hpos : 0 < C := by
    dsimp [C]; linarith [Finset.sum_nonneg (s := range (N+1)) (fun i _ => g0 i)]
  refine ⟨C,r,hpos,hr,hr',fun n => ?_⟩
  apply (div_le_iff₀ (by positivity : 0<r^n)).1
  change g n ≤ C
  induction n with
  | zero => exact hC _ (Nat.zero_le _)
  | succ n ih => by_cases hn : N≤n
                 · exact (hg n hn).trans ih
                 · exact hC _ (by omega)

private def hank {R : Type*} (f : ℕ → R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  fun i j => f (i.val+j.val+1)
private def lower {R : Type*} [Zero R] (f : ℕ → R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  fun i j => if j.val ≤ i.val then f (i.val-j.val) else 0
private theorem lower_det {R : Type*} [CommRing R] (f : ℕ → R) (k : ℕ) :
    (lower f k).det = (f 0)^k := by
  rw [Matrix.det_of_isLowerTriangular _ (by intro i j hij; change i.val < j.val at hij; exact if_neg (by omega))]
  simp [lower]
private theorem trunc_sum {R : Type*} [AddCommMonoid R] (k i : ℕ) (hi : i<k) (f : ℕ → R) :
    (∑ l : Fin k, if l.val ≤ i then f l.val else 0) = ∑ l ∈ range (i+1), f l := by
  rw [Fin.sum_univ_eq_sum_range (fun l => if l ≤ i then f l else 0)]
  calc
    _ = ∑ l ∈ range (i+1), if l ≤ i then f l else 0 := by
      symm; apply Finset.sum_subset (Finset.range_mono (by omega))
      intro l _ hl; rw [Finset.mem_range] at hl; exact if_neg (by omega)
    _ = _ := Finset.sum_congr rfl fun l hl => if_pos (by have := Finset.mem_range.mp hl; omega)
private theorem b_conv (n : ℕ) :
    (∑ i ∈ range (n+1+1), reciprocal s.term i * (s.term (n+1-i) : ℚ)) = 0 := by
  have h := congrArg (PowerSeries.coeff (n+1))
    (PowerSeries.inv_mul_cancel (primeSeries s.term) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [primeSeries, (s.prime 0).ne_zero]))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa [reciprocal, primeSeries] using h
private theorem transfer (k : ℕ) :
    lower (reciprocal s.term) k * hank (fun t => (s.term t:ℚ)) k =
    -(hank (reciprocal s.term) k * (lower (fun t => (s.term t:ℚ)) k).transpose) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, lower, hank, ite_mul,
    mul_ite, zero_mul, mul_zero]
  rw [trunc_sum k i.val i.isLt (fun l => reciprocal s.term (i.val-l)*(s.term (l+j.val+1):ℚ)),
      trunc_sum k j.val j.isLt (fun l => reciprocal s.term (i.val+l+1)*(s.term (j.val-l):ℚ))]
  let I := i.val
  let J := j.val
  change (∑ l ∈ range (I+1), reciprocal s.term (I-l)*(s.term (l+J+1):ℚ)) =
    -(∑ l ∈ range (J+1), reciprocal s.term (I+l+1)*(s.term (J-l):ℚ))
  have h := b_conv s (I+J)
  rw [show I+J+1+1 = (I+1)+(J+1) by omega, Finset.sum_range_add] at h
  have hleft : (∑ l ∈ range (I+1), reciprocal s.term (I-l)*(s.term (l+J+1):ℚ)) =
      ∑ l ∈ range (I+1), reciprocal s.term l*(s.term (I+J+1-l):ℚ) := by
    rw [← Finset.sum_range_reflect (fun l => reciprocal s.term l*(s.term (I+J+1-l):ℚ))]
    apply Finset.sum_congr rfl; intro l hl
    have := Finset.mem_range.mp hl
    simp only [Nat.add_sub_cancel]
    congr 3; omega
  have hright : (∑ l ∈ range (J+1), reciprocal s.term (I+l+1)*(s.term (J-l):ℚ)) =
      ∑ l ∈ range (J+1), reciprocal s.term (I+1+l)*(s.term (I+J+1-(I+1+l)):ℚ) := by
    apply Finset.sum_congr rfl; intro l _
    rw [show I+l+1=I+1+l by omega, show I+J+1-(I+1+l)=J-l by omega]
  rw [hleft, hright]; linarith
private theorem det_transfer (k : ℕ) :
    |(hank (fun t => (s.term t:ℚ)) k).det| =
    ((s.term 0:ℚ)*(s.term 0))^k * |(hank (reciprocal s.term) k).det| := by
  have hd : (0:ℚ) < s.term 0 := by exact_mod_cast (s.prime 0).pos
  have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℚ => |M.det|) (transfer s k)
  simp only [Matrix.det_mul, Matrix.det_neg, Matrix.det_transpose, lower_det, b_zero s,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hd, abs_div] at h
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul] at h
  have hg := (div_eq_iff (by positivity)).1 h
  calc
    _ = |(hank (reciprocal s.term) k).det| * (s.term 0:ℚ)^k*(s.term 0:ℚ)^k := hg
    _ = _ := by rw [mul_pow]; ring

private theorem exponent_sum {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∑ i : Fin k, ((σ i).val+i.val+1) = k*k := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Equiv.sum_comp σ (fun i : Fin k => i.val), Fin.sum_univ_eq_sum_range (fun n => n)]
  have h := Finset.sum_range_id_mul_two k
  cases k with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel] at h; nlinarith
private theorem det_bound {C r : ℝ} (hC : 0<C) (hr : 0<r)
    (hb : ∀ n, |(reciprocal s.term n : ℝ)| ≤ C*r^n) (k : ℕ) :
    |(hank (fun t => (reciprocal s.term t:ℝ)) k).det| ≤ ((k:ℝ)*C*r^k)^k := by
  classical
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have term (σ : Equiv.Perm (Fin k)) :
      |Equiv.Perm.sign σ • ∏ i : Fin k, (reciprocal s.term ((σ i).val+i.val+1):ℝ)| ≤
       C^k * (r^k)^k := by
    change |((Equiv.Perm.sign σ : ℤ)) • (∏ i : Fin k, (reciprocal s.term ((σ i).val+i.val+1):ℝ))| ≤ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;>
      simp only [he, Units.val_one, Units.val_neg, one_zsmul, neg_smul, abs_neg, Finset.abs_prod]
    all_goals
      calc
        _ ≤ ∏ i : Fin k, C*r^((σ i).val+i.val+1) :=
          Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hb _)
        _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exponent_sum, pow_mul]; simp
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), C^k*(r^k)^k := Finset.sum_le_sum (fun σ _ => term σ)
    _ = (Nat.factorial k:ℝ) * (C^k*(r^k)^k) := by simp [Fintype.card_perm]
    _ ≤ (k:ℝ)^k * (C^k*(r^k)^k) := by
      gcongr; exact_mod_cast k.factorial_le_pow
    _ = _ := by rw [mul_pow, mul_pow]; ring
private theorem vanishing {C r : ℝ} (hC : 0<C) (hr : 0<r) (hr' : r<1)
    (hb : ∀ n, |(reciprocal s.term n : ℝ)| ≤ C*r^n) :
    ∀ᶠ k in atTop, (hank (fun t => (s.term t : ℚ)) k).det=0 := by
  have ht := (tendsto_self_mul_const_pow_of_lt_one hr.le hr').const_mul (((s.term 0:ℝ)*s.term 0)*C)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one, eventually_ge_atTop 1] with k hk hk1
  have hi : |((hank (fun t => (s.term t:ℤ)) k).det : ℝ)| < (1:ℝ) := by
    have hdet (f : ℕ → ℚ) : ((hank f k).det : ℝ) = (hank (fun t => (f t:ℝ)) k).det :=
      (Rat.castHom ℝ).map_det _
    have hcast : ((hank (fun t => (s.term t:ℤ)) k).det : ℝ) =
        ((hank (fun t => (s.term t:ℚ)) k).det : ℝ) := by
      rw [Int.cast_det, hdet]; congr 1
    rw [hcast]
    have htransfer : |((hank (fun t => (s.term t:ℚ)) k).det : ℝ)| =
        ((s.term 0:ℝ)*s.term 0)^k * |((hank (reciprocal s.term) k).det : ℝ)| := by exact_mod_cast det_transfer s k
    rw [htransfer, hdet]
    calc
      _ ≤ ((s.term 0:ℝ)*s.term 0)^k * (((k:ℝ)*C*r^k)^k) := mul_le_mul_of_nonneg_left (det_bound s hC hr hb k) (by positivity)
      _ = (((s.term 0:ℝ)*s.term 0)*C*((k:ℝ)*r^k))^k := by rw [← mul_pow]; congr 1; ring
      _ < 1 := pow_lt_one₀ (by positivity) hk (by omega)
  have hz : (hank (fun t => (s.term t:ℤ)) k).det = 0 := by
    rw [abs_lt] at hi
    obtain ⟨h1,h2⟩ := hi
    have h1' : (-1:ℤ) < (hank (fun t => (s.term t:ℤ)) k).det := by exact_mod_cast h1
    have h2' : (hank (fun t => (s.term t:ℤ)) k).det < (1:ℤ) := by exact_mod_cast h2
    omega
  have hh := congrArg (Int.castRingHom ℚ) hz
  rw [RingHom.map_det, map_zero] at hh
  exact hh

/-- A singular larger Hankel block cannot have a first nonzero residual
after a nonsingular leading block. -/
private theorem hankel_extend (a : ℕ → ℚ) (r s : ℕ) (hrs : r ≤ s) (u : Fin r → ℚ)
    (hdet : (Matrix.of (fun i j : Fin r => a (i.val+j.val))).det ≠ 0)
    (hs : (Matrix.of (fun i j : Fin (s+1) => a (i.val+j.val))).det = 0)
    (D : ℕ → ℚ) (hD : ∀ i, D i = a (i+r)-∑ h : Fin r, u h*a (i+h.val))
    (hbefore : ∀ i<s, D i=0) : D s=0 := by
  classical
  obtain ⟨v,hv,hker⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hs
  have col (j : ℕ) (hj : j ≤ s) : ∑ i : Fin (s+1), v i*a (i.val+j) = 0 :=
    congrFun hker (⟨j,by omega⟩ : Fin (s+1))
  have combo (l : ℕ) (hl : l+r ≤ s) : ∑ i : Fin (s+1), v i*D (i.val+l) = 0 := by
    simp_rw [hD, mul_sub, Finset.mul_sum, Nat.add_assoc]
    rw [Finset.sum_sub_distrib, col (l+r) hl, Finset.sum_comm]
    suffices h : ∀ h : Fin r, ∑ i : Fin (s+1), v i*(u h*a (i.val+(l+h.val))) = 0 by simp [h]
    intro h
    calc
      _ = u h*∑ i : Fin (s+1), v i*a (i.val+(l+h.val)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [col _ (by have := h.isLt; omega), mul_zero]
  let supp := Finset.univ.filter fun i : Fin (s+1) => v i ≠ 0
  have hne : supp.Nonempty := by
    by_contra! e
    apply hv
    funext i
    by_contra h
    have hm : i ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩
    rw [e] at hm; exact Finset.notMem_empty _ hm
  let t := supp.max' hne
  have htv : v t ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem supp hne)).2
  have hzero (i : Fin (s+1)) (hi : t < i) : v i=0 := by
    by_contra h
    exact (not_le_of_gt hi) (Finset.le_max' supp i (Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩))
  by_cases ht : r ≤ t.val
  · have ht' := t.isLt
    have e := combo (s-t.val) (by omega)
    rw [Finset.sum_eq_single t] at e
    · rw [show t.val+(s-t.val)=s by omega] at e
      exact (mul_eq_zero.mp e).resolve_left htv
    · intro i _ hne'
      rcases lt_or_gt_of_ne hne' with hi | hi
      · rw [hbefore _ (by change i.val<t.val at hi; omega), mul_zero]
      · rw [hzero i hi, zero_mul]
    · simp
  · let emb (i : Fin r) : Fin (s+1) := ⟨i.val, by have := i.isLt; omega⟩
    let w (i : Fin r) := v (emb i)
    have hw : w ≠ 0 := by
      intro hw
      have e := congrFun hw (⟨t.val,by omega⟩ : Fin r)
      exact htv e
    apply False.elim
    apply hdet
    apply Matrix.exists_vecMul_eq_zero_iff.1
    refine ⟨w,hw,?_⟩
    funext j
    change (∑ i : Fin r, v (emb i)*a (i.val+j.val)) = 0
    rw [← col j.val (by have := j.isLt; omega)]
    apply Finset.sum_of_injOn emb
    · intro i _ j _ h; exact Fin.ext (congrArg (fun k : Fin (s+1) => k.val) h)
    · simp
    · intro i _ hi
      have hir : r ≤ i.val := by
        by_contra! e
        exact hi ⟨⟨i.val,e⟩,Finset.mem_univ _,rfl⟩
      rw [hzero _ (by change t.val < i.val; omega),zero_mul]
    · simp [emb]
private theorem recurrence {a : ℕ → ℚ}
    (hvan : ∀ᶠ k in atTop, (Matrix.of (fun i j : Fin k => a (i.val+j.val))).det=0) :
    ∃ r : ℕ, ∃ u : Fin r → ℚ, ∀ i, a (i+r) = ∑ h : Fin r, u h*a (i+h.val) := by
  classical
  let H (k) := Matrix.of (fun i j : Fin k => a (i.val+j.val))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hvan
  let r := Nat.findGreatest (fun k => (H k).det ≠ 0) N
  have h0 : (H 0).det ≠ 0 := by rw [Matrix.det_fin_zero]; norm_num
  have hr : (H r).det ≠ 0 := Nat.findGreatest_spec (P := fun k => (H k).det ≠ 0) (Nat.zero_le N) h0
  have hlarge (k) (hk : r<k) : (H k).det = 0 := by
    by_cases hk' : k ≤ N
    · by_contra e
      exact (not_le_of_gt hk) (Nat.le_findGreatest (P := fun k => (H k).det ≠ 0) hk' e)
    · exact hN k (by omega)
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hr)) (fun i : Fin r => a (i.val+r))
  let D (i : ℕ) := a (i+r)-∑ h : Fin r, u h*a (i+h.val)
  have hsmall (i : ℕ) (hi : i<r) : D i=0 := by
    have h := congrFun hu (⟨i,hi⟩ : Fin r)
    change (∑ j : Fin r, a (i+j.val)*u j) = a (i+r) at h
    simp [D, ← h, mul_comm]
  refine ⟨r,u,fun i => sub_eq_zero.mp (show D i = 0 from ?_)⟩
  induction i using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s<r
    · exact hsmall s hs
    · exact hankel_extend a r s (by omega) u hr (hlarge (s+1) (by omega)) D (fun _ => rfl) ih

private theorem no_prime_relation {k : ℕ} (w : Fin k → ℤ)
    (hn : ∃ j, w j ≠ 0)
    (hr : ∀ n : ℕ, ∑ j : Fin k, w j * (s.term (n+j.val+1):ℤ) = 0) : False := by
  classical
  let S := Finset.univ.filter (fun j => w j ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let a := S.min' hs
  have ha : w a ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hs)).2
  have before (j : Fin k) (hj : j<a) : w j=0 := by
    by_contra h
    exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  let N := (w a).natAbs+1
  let p := s.term (N+a.val+1)
  have hp : p.Prime := s.prime _
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : (w a).natAbs < p := by
    have := s.increasing.id_le (N+a.val+1)
    dsimp [p,N] at *
    omega
  have hNZ : (w a : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (w a) p).mp he
    have hl := Int.natAbs_le_of_dvd_ne_zero hd ha
    simpa using (show ¬ (p:ℤ).natAbs ≤ (w a).natAbs by simpa using not_le.mpr hsmall) hl
  let v := fun i : ℕ => (s.term (N+i+1) : ZMod p)
  have eq0 (n : ℕ) : ∑ j : Fin k, (w j:ZMod p)*v (n+j.val)=0 := by
    have e := congrArg (fun z : ℤ => (z:ZMod p)) (hr (N+n))
    simpa [v,Nat.add_assoc] using e
  let state := fun n : ℕ => fun j : Fin k => v (n+a.val+j.val)
  have back {n m : ℕ} (he : state (n+1)=state (m+1)) : state n = state m := by
    have shift {i : ℕ} (lo : a.val < i) (hi : i < a.val+k+1) : v (n+i)=v (m+i) := by
      let j : Fin k := ⟨i-a.val-1, by omega⟩
      have e := congrFun he j
      change v (n+1+a.val+j.val) = v (m+1+a.val+j.val) at e
      have ei : 1+a.val+j.val=i := by dsimp [j]; omega
      have eqi : 1+(a.val+j.val)=i := by omega
      simpa only [Nat.add_assoc,eqi] using e
    have hh : ∑ j : Fin k, (w j:ZMod p)*(v (n+j.val)-v (m+j.val)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,eq0,eq0,sub_self]
    rw [Finset.sum_eq_single a] at hh
    · have hv := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hNZ)
      funext j
      by_cases hj : j.val=0
      · simpa [state,hj] using hv
      · change v (n+a.val+j.val)=v (m+a.val+j.val)
        simpa only [Nat.add_assoc] using shift (i:=a.val+j.val) (by omega) (by omega)
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h|h
      · simp [before j h]
      · rw [shift (i:=j.val) h (by omega),sub_self,mul_zero]
    · simp
  obtain ⟨s₀,t,hnst,he⟩ := Finite.exists_ne_map_eq_of_infinite state
  have rewind (s t : ℕ) (h : s < t) (hw : state s=state t) :
      ∃ k' > 0, state 0=state k' := by
    induction s generalizing t with
    | zero => exact ⟨t,h,hw⟩
    | succ s ih =>
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      exact ih u (by omega) (back hw)
  obtain ⟨d,hd,heq⟩ : ∃ d > 0, state 0=state d := by
    rcases lt_or_gt_of_ne hnst with h|h
    · exact rewind s₀ t h he
    · exact rewind t s₀ h he.symm
  let j : Fin k := ⟨0,by have := a.isLt; omega⟩
  have he := congrFun heq j
  have hzero : (s.term (N+(d+a.val)+1):ZMod p)=0 := by
    change (s.term (N+(0+a.val+j.val)+1):ZMod p) =
      (s.term (N+(d+a.val+j.val)+1):ZMod p) at he
    simpa [j,p] using he.symm
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have same := (Nat.dvd_prime (s.prime _)).mp hdiv
  rcases same with h|h
  · exact hp.ne_one h
  · exact (ne_of_lt (s.increasing (show N+a.val+1 < N+(d+a.val)+1 by omega))) h

private theorem prime_no_recurrence (r : ℕ) (u : Fin r → ℚ)
    (h : ∀ i : ℕ, (s.term (i+r+1) : ℚ) = ∑ j : Fin r, u j*(s.term (i+j.val+1) : ℚ)) : False := by
  classical
  let f : Fin (r+1) → ℚ := Fin.snoc u (-1)
  have hf (i : ℕ) : ∑ j : Fin (r+1), f j*(s.term (i+j.val+1):ℚ)=0 := by
    rw [Fin.sum_univ_castSucc]
    simp [f,←h i]
  let D : ℕ := ∏ j : Fin (r+1), (f j).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => (f j).den_nz)
  let w := fun j : Fin (r+1) => (f j).num *
    ((∏ i ∈ (Finset.univ.erase j), (f i).den : ℕ):ℤ)
  have hw (j : Fin (r+1)) : (w j:ℚ) = D * f j := by
    have e := Finset.prod_erase_mul (Finset.univ : Finset (Fin (r+1))) (fun i => (f i).den) (Finset.mem_univ j)
    change _ = (∏ i, (f i).den : ℕ) * (f j)
    rw [←e]
    push_cast
    dsimp [w]
    push_cast
    rw [←Rat.mul_den_eq_num (f j)]
    ring
  apply no_prime_relation s w
  · refine ⟨Fin.last r,fun he => ?_⟩
    have e := hw (Fin.last r)
    simp [he,f,hD] at e
  · intro n
    have e : (∑ j : Fin (r+1), (w j:ℚ)*(s.term (n+j.val+1):ℚ))=0 := by
      simp_rw [hw,mul_assoc]
      rw [←Finset.mul_sum,hf,mul_zero]
    exact_mod_cast e

/-- Any convergent sequence of reduced-numerator ratios has a limit
whose absolute value is at least the first prime. -/
private theorem limit_bound (L : ℝ)
    (hL : Tendsto (fun n => (numerator s.term (n+1):ℝ)/(numerator s.term n:ℝ)) atTop (nhds L)) :
    s.term 0 ≤ |L| := by
  by_contra! hlt
  obtain ⟨C,r,hC,hr,hr',hb⟩ := decay s hL hlt
  obtain ⟨k,u,hu⟩ := recurrence (a := fun n => (s.term (n+1):ℚ)) (vanishing s hC hr hr' hb)
  exact prime_no_recurrence s k u hu


end

/-- General numerator-ratio obstruction for strictly increasing sequences of primes. -/
theorem prime_numerator_limit_bound (p : ℕ → ℕ) (hmono : StrictMono p)
    (hprime : ∀ n, (p n).Prime) (L : ℝ)
    (h : Tendsto (fun n => (numerator p (n+1):ℝ)/(numerator p n:ℝ)) atTop (nhds L)) :
    (p 0 : ℝ) ≤ |L| := limit_bound ⟨p,hmono,hprime⟩ L h

private noncomputable def stream (q a : ℕ) (hq : q ≠ 0) (ha : a.Coprime q) : PrimeStream where
  term := primesIn q a
  increasing := Nat.nth_strictMono (Nat.infinite_setOfPred_prime_and_modEq hq ha)
  prime n := (Nat.nth_mem_of_infinite (Nat.infinite_setOfPred_prime_and_modEq hq ha) n).1

private theorem exclude (q a v d p : ℕ) (hq : q ≠ 0) (ha : a.Coprime q)
    (hp : primesIn q a 0 = p) (hv : ((v:ℝ)+1)/10^d < p) :
    ¬ prefixLimit (primesIn q a) v d := by
  rintro ⟨L,hlo,hhi,hL⟩
  have hb := limit_bound (stream q a hq ha) L hL
  change (primesIn q a 0 : ℝ) ≤ |L| at hb
  have h' : (0:ℝ) ≤ v / 10^d := by positivity
  rw [hp, abs_of_nonpos (by linarith : L ≤ 0)] at hb
  linarith

/-- Kimberling's proposed numerator-ratio limit for A225128 is impossible. -/
theorem disproof_a225128 : ¬ prefixLimit (primesIn 4 3) 1370819405 9 := by
  apply exclude 4 3 1370819405 9 3 (by decide) (by decide)
  · let f := fun t : ℕ => t.Prime ∧ t ≡ 3 [MOD 4]
    have h : Nat.count f 3 = 0 := by decide
    exact h ▸ Nat.nth_count (p := f) (n := 3) (by decide)
  · norm_num
/-- Kimberling's proposed numerator-ratio limit for A225130 is impossible. -/
theorem disproof_a225130 : ¬ prefixLimit (primesIn 6 5) 124066 5 := by
  apply exclude 6 5 124066 5 5 (by decide) (by decide)
  · let f := fun t : ℕ => t.Prime ∧ t ≡ 5 [MOD 6]
    have h : Nat.count f 5 = 0 := by decide
    exact h ▸ Nat.nth_count (p := f) (n := 5) (by decide)
  · norm_num
/-- Kimberling's proposed numerator-ratio limit for A225129 is impossible. -/
theorem result : ¬ Statement := by
  apply exclude 4 1 159045463062282 14 5 (by decide) (by decide)
  · let f := fun t : ℕ => t.Prime ∧ t ≡ 1 [MOD 4]
    have h : Nat.count f 5 = 0 := by decide
    exact h ▸ Nat.nth_count (p := f) (n := 5) (by decide)
  · norm_num

end OMA.S_oeis_a225129
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225129.main) := OMA.S_oeis_a225129.result
