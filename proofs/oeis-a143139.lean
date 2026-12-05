import OMAStatements.S_oeis_a143139

/-!
Robert Leshner, with Codex (GPT-6).
The neighboring proof by rothsa for A143138 (PR 39992) treats even columns
using falling-factorial shifts. Here the shift annihilator has consecutive
positive roots and applies through the endpoint column. The odd-column formula
is derived from the implicit power series equation.
-/

namespace OMA.S_oeis_a143139

/-! Reversion constructs the EGF. Its differentiated equation controls all powers. -/

open PowerSeries

private theorem exists_series : ∃ A, IsDefiningSeries A := by
  let F : PowerSeries ℚ := exp ℚ - 1
  let P : PowerSeries ℚ := X - F^2
  have hf : F.constantCoeff = 0 := by simp [F]
  have hp : P.constantCoeff = 0 := by simp [P, hf]
  have hp1 : IsUnit (P.coeff 1) := by
    have hz : (F^2).coeff 1 = 0 := coeff_of_lt_order _ <|
      lt_of_lt_of_le (by norm_num) (le_order_pow_of_constantCoeff_eq_zero 2 hf)
    simp [P, hz]
  let B := P.substInvOfIsUnit hp1
  have hb : B.constantCoeff = 0 := by simp [B]
  have hsub := HasSubst.of_constantCoeff_zero' hb
  have hB := P.subst_substInvOfIsUnit_right hp hp1
  change P.subst B = X at hB
  rw [show P = X - F^2 from rfl, subst_sub hsub, subst_pow hsub, subst_X hsub] at hB
  refine ⟨F.subst B, constantCoeff_subst_eq_zero hb _ hf, ?_⟩
  have hrel : X + (F.subst B)^2 = B := by linear_combination -hB
  rw [hrel, show F = exp ℚ - 1 from rfl, subst_sub hsub]
  rw [← coe_substAlgHom hsub, map_one]
  ring

private noncomputable def moment (A : PowerSeries ℚ) (n d : ℕ) : ℚ :=
  n.factorial * (A^d).coeff n

private theorem moment_zero_high {A : PowerSeries ℚ} (ha : A.constantCoeff = 0)
    {n d : ℕ} (hnd : n < d) : moment A n d = 0 := by
  have h := le_order_pow_of_constantCoeff_eq_zero d ha
  rw [moment, coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hnd) h), mul_zero]

private theorem moment_deriv (F : PowerSeries ℚ) (n : ℕ) :
    n.factorial * ((derivative ℚ) F).coeff n = (n+1).factorial * F.coeff (n+1) := by
  rw [coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

private theorem moment_rec {A : PowerSeries ℚ} (ha : IsDefiningSeries A) (n d : ℕ) :
    moment A (n+1) (d+1) / (d+1) =
      moment A n d + moment A n (d+1) +
      2 * (moment A (n+1) (d+2) / (d+2)) +
      2 * (moment A (n+1) (d+3) / (d+3)) := by
  obtain ⟨hc, he⟩ := ha
  have hs : HasSubst (X+A^2) := HasSubst.of_constantCoeff_zero' (by simp [hc])
  have hd := congrArg (derivative ℚ) he
  rw [map_add, derivative_one, add_zero, derivative_subst hs, derivative_exp,
    ← he, map_add, derivative_X, derivative_pow] at hd
  norm_num at hd
  let D := derivative ℚ A
  have hpr (l : ℕ) :
      moment A (n+1) (l+1) / (l+1) = n.factorial * (A^l * D).coeff n := by
    rw [moment, ← moment_deriv, derivative_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hmul : (((l:ℚ⟦X⟧)+1)* A^l * D) = ((l:ℚ)+1) • (A^l * D) := by
      simp only [Algebra.smul_def, map_add, map_natCast, map_one, mul_assoc]
    rw [hmul, map_smul]
    simp only [smul_eq_mul]
    field_simp
  have h2 := hpr (d+1)
  have h3 := hpr (d+2)
  push_cast at h2 h3
  rw [show (↑d+1+1 : ℚ) = ↑d+2 by ring] at h2
  rw [show (↑d+2+1 : ℚ) = ↑d+3 by ring] at h3
  rw [hpr d, h2, h3]
  have hid : A^d * D = A^d + A^(d+1) + 2*(A^(d+1)*D) + 2*(A^(d+2)*D) := by
    dsimp only [D]
    rw [pow_succ A (d+1), pow_succ A d]
    linear_combination A^d * hd
  rw [hid]
  simp only [moment, map_add, two_mul]
  ring

/-! The Stirling recurrence gives the same triangular system for Tani Akinari’s finite sums. -/

private def q (j d : ℕ) : ℚ := ((2*j+d).factorial : ℚ) / j.factorial

private lemma q_right (j d : ℕ) : q j (d+1) = (2*j+d+1) * q j d := by
  unfold q
  rw [← Nat.add_assoc, Nat.factorial_succ]
  push_cast
  ring

private lemma q_shift (j d : ℕ) : ((j:ℚ)+1) * q (j+1) d = q j (d+2) := by
  unfold q
  rw [show 2*(j+1)+d = 2*j+(d+2) by omega, Nat.factorial_succ]
  push_cast
  field_simp

private def term (j n d : ℕ) : ℚ :=
  q j d * Nat.stirlingSecond (n+j) (2*j+d+1)

private def col (j n d : ℕ) : ℚ :=
  q j d * Nat.stirlingSecond (n+j) (2*j+d)

private theorem term_step (j n d : ℕ) :
    term j (n+1) d = (2*j+d+1) * term j n d + col j n d := by
  unfold term col
  rw [show n+1+j = (n+j)+1 by omega, Nat.stirlingSecond_succ_succ]
  push_cast
  ring

private lemma term_degree (j n d : ℕ) : col j n (d+1) = (2*j+d+1)*term j n d := by
  simp only [col, term, q_right, ← Nat.add_assoc]
  ring

private lemma term_move (j n d : ℕ) :
    ((j:ℚ)+1)*term (j+1) n d = term j (n+1) (d+2) := by
  unfold term
  rw [← mul_assoc, q_shift, show n+(j+1)=n+1+j by omega,
    show 2*(j+1)+d+1 = 2*j+(d+2)+1 by omega]

private lemma col_move (j n : ℕ) :
    col (j+1) n 0 = 2*term j (n+1) 1 := by
  have h := q_shift j 0
  rw [show 0+2=1+1 by decide, q_right] at h
  have hq : q (j+1) 0 = 2*q j 1 := by
    have : ((j:ℚ)+1)*(q (j+1) 0 - 2*q j 1) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  simp only [col, term, hq, Nat.add_zero, ← mul_assoc]
  rw [show n+(j+1) = n+1+j by omega, show 2*(j+1) = 2*j+1+1 by omega]

private def initial (n : ℕ) : ℚ := Nat.stirlingSecond n 0

private def old (j n : ℕ) : ℕ → ℚ
  | 0 => if j = 0 then initial n else 0
  | d+1 => (d+1)*term j n d

private lemma term_start (n d : ℕ) :
    term 0 (n+1) d = (d+1)*term 0 n d + old 0 n d := by
  rw [term_step]
  simp only [Nat.cast_zero, mul_zero, zero_add, add_right_inj]
  cases d with
  | zero => simp [old, col, q, initial]
  | succ d => simpa [old] using term_degree 0 n d

private lemma term_next (j n d : ℕ) :
    term (j+1) (n+1) d = (d+1)*term (j+1) n d + old (j+1) n d +
      2*term j (n+1) (d+1) + 2*term j (n+1) (d+2) := by
  rw [term_step]
  have hm := term_move j n d
  push_cast
  cases d with
  | zero =>
    rw [col_move]
    simp only [old, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero]
    linear_combination 2 * hm
  | succ d =>
    rw [term_degree]
    simp only [old, Nat.cast_succ]
    linear_combination 2 * hm + 2 * term_move j n d

private def partialSum (m n d : ℕ) : ℚ := ∑ j ∈ Finset.range m, term j n d

private def oldSum (m n d : ℕ) : ℚ := ∑ j ∈ Finset.range m, old j n d

private theorem sum_step (m n d : ℕ) :
    partialSum (m+1) (n+1) d = (d+1)*partialSum (m+1) n d + oldSum (m+1) n d +
      2*partialSum m (n+1) (d+1) + 2*partialSum m (n+1) (d+2) := by
  induction m with
  | zero => simpa [partialSum, oldSum] using term_start n d
  | succ m ih =>
    simp only [partialSum, oldSum] at ih ⊢
    simp only [Finset.sum_range_succ] at ih ⊢
    linear_combination ih + term_next m n d

private lemma term_zero {j n d : ℕ} (h : n ≤ j+d) : term j n d = 0 := by
  simp [term, Nat.stirlingSecond_eq_zero_of_lt (show n+j < 2*j+d+1 by omega)]

private def joint (n d : ℕ) : ℚ := partialSum n n d

private theorem joint_high {n d : ℕ} (h : n ≤ d) : joint n d = 0 := by
  unfold joint partialSum
  exact Finset.sum_eq_zero fun j _ => term_zero (by omega)

private lemma sum_extra (n d : ℕ) : partialSum (n+1) n d = joint n d := by
  simp [partialSum, joint, Finset.sum_range_succ, term_zero (show n ≤ n+d by omega)]

private lemma sum_short (n d : ℕ) : partialSum n (n+1) (d+1) = joint (n+1) (d+1) := by
  simp [partialSum, joint, Finset.sum_range_succ, term_zero (show n+1 ≤ n+(d+1) by omega)]

private def older (n : ℕ) : ℕ → ℚ
  | 0 => initial n
  | d+1 => (d+1)*joint n d

private lemma joint_rec (n d : ℕ) :
    joint (n+1) d = older n d + (d+1)*joint n d +
      2*joint (n+1) (d+1) + 2*joint (n+1) (d+2) := by
  have hold : oldSum (n+1) n d = older n d := by
    cases d with
    | zero => simp [oldSum, old, older, Finset.sum_ite_eq']
    | succ d =>
      simp only [oldSum, old, older, ← Finset.mul_sum]
      exact congrArg _ (sum_extra n d)
  have h := sum_step n n d
  rw [hold, sum_extra, sum_short n d, sum_short n (d+1)] at h
  unfold joint at h ⊢
  linarith

/-! At fixed degree, solve for the coefficients in descending order of the exponent. -/

private theorem egf_bridge {A : PowerSeries ℚ} (ha : IsDefiningSeries A) (n d : ℕ) :
    moment A n (d+1) / (d+1) = joint n d := by
  induction n generalizing d with
  | zero => rw [moment_zero_high ha.1 (by omega), zero_div, joint_high (by omega)]
  | succ n ih =>
    generalize he : n+1-d = m
    induction m using Nat.strong_induction_on generalizing d with
    | h m ind =>
      by_cases h : n+1 ≤ d
      · rw [moment_zero_high ha.1 (by omega), zero_div, joint_high h]
      have later (l : ℕ) (hl : d < l) :
          moment A (n+1) (l+1) / (l+1) = joint (n+1) l :=
        ind (n+1-l) (by omega) l rfl
      have hn : moment A n (d+1) = (d+1)*joint n d := by
        have := ih d
        field_simp at this
        linarith
      have ho : moment A n d = older n d := by
        cases d with
        | zero =>
          cases n <;> simp [moment, older, initial, Nat.stirlingSecond_succ_zero]
        | succ d =>
          have := ih d
          field_simp at this
          simpa [older, mul_comm] using this
      have h2 := later (d+1) (by omega)
      have h3 := later (d+2) (by omega)
      push_cast at h2 h3
      rw [show (↑d+1+1 : ℚ) = ↑d+2 by ring] at h2
      rw [show (↑d+2+1 : ℚ) = ↑d+3 by ring] at h3
      rw [moment_rec ha, joint_rec, ho, hn, h2, h3]

private lemma sequence_eq_joint (n : ℕ) : (sequence n : ℚ) = joint n 0 := by
  unfold sequence joint partialSum
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  have h : j.factorial ∣ (2*j).factorial := Nat.factorial_dvd_factorial (by omega)
  simp only [term, q, weight, Nat.add_zero, Nat.cast_div h (by positivity : (j.factorial:ℚ) ≠ 0)]

private lemma series_coeff (A : PowerSeries ℚ) (ha : IsDefiningSeries A) (n : ℕ) :
    (sequence n : ℚ) = n.factorial * A.coeff n := by
  rw [sequence_eq_joint, ← egf_bridge ha n 0]
  simp [moment]

/-! Reduction modulo a prime and lifting in the integral polynomial quotient. -/

open Polynomial

private noncomputable def blocks (m : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C ((i+1:ℕ):ℤ))

private lemma weight_multiple {a j : ℕ} (ha : 0 < a) (h : a ≤ 2*j) : a ∣ weight j := by
  have hex : ∃ b, j < b ∧ b ≤ 2*j ∧ a ∣ b := by
    by_cases hja : j < a
    · exact ⟨a, hja, h, dvd_refl _⟩
    · have hdiv := Nat.mod_add_div j a
      have hrem := Nat.mod_lt j ha
      have hle := Nat.mul_div_le j a
      refine ⟨a * (j/a + 1), ?_, ?_, dvd_mul_right ..⟩ <;> rw [Nat.mul_add, Nat.mul_one] <;> omega
  obtain ⟨b,hb,hb',hab⟩ := hex
  rw [weight, two_mul, ← Nat.factorial_mul_ascFactorial, Nat.mul_div_cancel_left _ (Nat.factorial_pos _),
    Nat.ascFactorial_eq_prod_range]
  have hm : b - (j+1) ∈ Finset.range j := Finset.mem_range.mpr (by omega)
  have hd := Finset.dvd_prod_of_mem (fun i => j+1+i) hm
  rw [show j+1+(b-(j+1))=b by omega] at hd
  exact hab.trans hd

private theorem blocks_mod_prime {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (blocks (p^(t+1))).map (Int.castRingHom (ZMod p)) =
      Polynomial.X^(p^(t+1)) - Polynomial.X^(p^t) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F : ℕ → Polynomial (ZMod p) := fun i => Polynomial.X - Polynomial.C ((i+1:ℕ) : ZMod p)
  have hone : ∏ i ∈ Finset.range p, F i =
      ∏ x : ZMod p, (Polynomial.X - Polynomial.C x) := by
    apply Finset.prod_bij (fun i _ => ((i+1:ℕ) : ZMod p))
    · simp
    · intro a ha b hb he
      simp only [Nat.cast_add, Nat.cast_one, add_left_inj] at he
      have e := congrArg ZMod.val he
      simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] using e
    · intro b _
      refine ⟨(b-1).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      simp
    · intro a _
      rfl
  have hprod : ∏ i ∈ Finset.range p, F i = Polynomial.X^p - Polynomial.X := by
    have hs := GaloisField.splits_zmod_X_pow_sub_X p
    have hr := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rw [ZMod.card] at hr
    have hm : (Polynomial.X^p - Polynomial.X : Polynomial (ZMod p)).Monic :=
      Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hp.one_lt)
    have h := hs.eq_prod_roots_of_monic hm
    rw [hr] at h
    exact hone.trans h.symm
  have hblock (m : ℕ) : ∏ i ∈ Finset.range (m*p), F i =
      (Polynomial.X^p - Polynomial.X)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1
      simpa [F, Nat.cast_add, Nat.cast_mul] using hprod
  rw [blocks, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom,
    Int.cast_natCast]
  change ∏ i ∈ Finset.range (p^(t+1)), F i = _
  rw [pow_succ, hblock, sub_pow_char_pow, ← pow_mul, Nat.mul_comm]

private theorem lift_powers {R : Type*} [CommRing R] (p : ℕ) {u v : R}
    (h : (p:R) ∣ u-v) (b : ℕ) :
    (p:R)^(b+1) ∣ u^(p^b)-v^(p^b) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    have hd : (p:R) ∣ u^(p^b)-v^(p^b) :=
      (dvd_pow_self _ (Nat.succ_ne_zero _)).trans ih
    have hg := dvd_geom_sum₂_self hd
    rw [pow_succ p b, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ' (p:R)]
    exact mul_dvd_mul hg ih

private theorem poly_certificate {p : ℕ} (hp : p.Prime) (t b : ℕ) :
    ∃ U V : Polynomial ℤ,
      Polynomial.X^(p^(t+1)*p^b) - Polynomial.X^(p^t*p^b) =
        blocks (p^(t+1))*U + Polynomial.C ((p:ℤ)^(b+1))*V := by
  let B := blocks (p^(t+1))
  let f : ℤ →+* ZMod p := Int.castRingHom _
  let g : Polynomial ℤ := Polynomial.X^(p^(t+1)) - Polynomial.X^(p^t)
  have hmap : (g-B).map f = 0 := by
    simp [g, B, f, blocks_mod_prime hp]
  have hd : Polynomial.C (p:ℤ) ∣ g-B := by
    apply (Polynomial.C_dvd_iff_dvd_coeff ..).2
    intro i
    have hh := congrArg (fun T : Polynomial (ZMod p) => T.coeff i) hmap
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, f, Int.coe_castRingHom] using hh
  obtain ⟨W,hW⟩ := hd
  let z := AdjoinRoot.root B
  have hz : (p : AdjoinRoot B) ∣ z^(p^(t+1)) - z^(p^t) := by
    refine ⟨AdjoinRoot.mk B W, ?_⟩
    have h := congrArg (AdjoinRoot.mk B) hW
    simpa [g,z,AdjoinRoot.mk_X, AdjoinRoot.mk_C] using h
  obtain ⟨v,hv⟩ := lift_powers p hz b
  obtain ⟨V,rfl⟩ := AdjoinRoot.mk_surjective v
  let H : Polynomial ℤ := Polynomial.X^(p^(t+1)*p^b) - Polynomial.X^(p^t*p^b)
  have hh : AdjoinRoot.mk B (H - Polynomial.C ((p:ℤ)^(b+1))*V) = 0 := by
    simp only [H, map_sub, map_pow, map_mul, AdjoinRoot.mk_X, map_natCast]
    simpa [z, pow_mul] using sub_eq_zero.mpr hv
  obtain ⟨U,hU⟩ := AdjoinRoot.mk_eq_zero.mp hh
  refine ⟨U,V,?_⟩
  change H = B * U + _
  linear_combination hU

/-! The positive-root polynomial acts by forward shifts on positive Stirling rows. -/

private def advance : Module.End ℤ (ℕ → ℤ) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma advance_pow (a : ℕ) (f : ℕ → ℤ) (n : ℕ) : (advance^a) f n = f (n+a) := by
  induction a generalizing n with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (advance^a) f (n+1) = _
    rw [ih, show n+1+a=n+(a+1) by omega]

private def column (r n : ℕ) : ℤ := Nat.stirlingSecond (n+1) r

private lemma drop_column (r : ℕ) :
    Polynomial.aeval advance (Polynomial.X - Polynomial.C ((r+1:ℕ):ℤ))
      (column (r+1)) = column r := by
  ext n
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
    Pi.sub_apply, Module.algebraMap_end_apply, zsmul_eq_mul]
  change (Nat.stirlingSecond (n+1+1) (r+1) : ℤ) -
    ((r+1:ℕ):ℤ) * Nat.stirlingSecond (n+1) (r+1) = Nat.stirlingSecond (n+1) r
  rw [Nat.stirlingSecond_succ_succ]
  push_cast
  ring

private theorem annihilate (r : ℕ) :
    Polynomial.aeval advance (blocks r) (column r) = 0 := by
  induction r with
  | zero => ext n; simp [blocks, column]
  | succ r ih =>
    rw [blocks, Finset.prod_range_succ, map_mul, Module.End.mul_apply, drop_column]
    exact ih

private theorem annihilate_le {r M : ℕ} (hr : r ≤ M) :
    Polynomial.aeval advance (blocks M) (column r) = 0 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [blocks, Finset.prod_range_add, mul_comm, map_mul, Module.End.mul_apply]
  rw [show (Polynomial.aeval advance (∏ i ∈ Finset.range r,
      (Polynomial.X - Polynomial.C ((i+1:ℕ):ℤ)))) (column r) = 0 from annihilate r, map_zero]

private theorem column_congruence {p : ℕ} (hp : p.Prime) (t b r n : ℕ) (hr : r ≤ p^(t+1)) :
    (p:ℤ)^(b+1) ∣ (Nat.stirlingSecond (n+(p^(t+1)*p^b)+1) r : ℤ) -
      Nat.stirlingSecond (n+(p^t*p^b)+1) r := by
  obtain ⟨U,V,h⟩ := poly_certificate hp t b
  rw [mul_comm (blocks _) U] at h
  have hv := congrArg (fun T : Polynomial ℤ => (Polynomial.aeval advance T) (column r) n) h
  simp only [map_sub, map_pow, Polynomial.aeval_X, LinearMap.sub_apply, Pi.sub_apply,
    advance_pow, map_add, LinearMap.add_apply, Pi.add_apply, map_mul, Module.End.mul_apply,
    annihilate_le hr, map_zero, Pi.zero_apply, zero_add, Polynomial.aeval_C] at hv
  rw [← map_pow, Module.algebraMap_end_apply] at hv
  exact ⟨_, hv⟩

/-! Combine the column congruences with the factorial weights, then combine prime powers. -/

private def summand (j n : ℕ) : ℕ := weight j * Nat.stirlingSecond (n+j) (2*j+1)

private theorem weighted_mod {p : ℕ} (hp : p.Prime) (s j n : ℕ) (hn : p^(s+1) < n) :
    summand j n ≡ summand j (n+(p^(s+1)).totient) [MOD p^(s+1)] := by
  by_cases hj : j=0
  · subst j
    obtain ⟨n,rfl⟩ : ∃ m, n=m+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    simp [summand, Nat.succ_add, Nat.stirlingSecond_one_right, Nat.ModEq]
  rw [Nat.modEq_iff_dvd]
  simp only [summand, Nat.cast_mul, ← mul_sub, Nat.cast_pow]
  by_cases hlarge : p^(s+1) ≤ 2*j
  · apply dvd_mul_of_dvd_left
    exact_mod_cast weight_multiple (pow_pos hp.pos _) hlarge
  let t := Nat.log p (2*j)
  have hlo : p^t ≤ 2*j := Nat.pow_log_le_self _ (by omega)
  have hhi : 2*j+1 ≤ p^(t+1) := Nat.lt_pow_succ_log_self hp.one_lt _
  have hts : t ≤ s := by
    have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hlo (Nat.lt_of_not_ge hlarge))
    omega
  let b := s-t
  have htb : t+b=s := by dsimp [b]; omega
  have h0 : p^t * p^b = p^s := by rw [← pow_add, htb]
  have h1 : p^(t+1)*p^b = p^(s+1) := by rw [← pow_add, show t+1+b=s+1 by omega]
  have hps : p^s ≤ p^(s+1) := Nat.pow_le_pow_right hp.pos (by omega)
  let m := n+j-p^s-1
  have hm : m+p^s+1 = n+j := by dsimp [m]; omega
  have ht : (p^(s+1)).totient + p^s = p^(s+1) := by
    rw [Nat.totient_prime_pow hp (by omega), Nat.add_sub_cancel, pow_succ]
    change p^s * (p-1) + p^s = p^s * p
    calc
      _ = p^s*((p-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hd := column_congruence hp t b (2*j+1) m hhi
  rw [h1,h0,hm,show m+p^(s+1)+1 = n+(p^(s+1)).totient+j by omega] at hd
  have hw : (p:ℤ)^t ∣ (weight j:ℤ) := by exact_mod_cast weight_multiple (pow_pos hp.pos _) hlo
  have heq : (p:ℤ)^(s+1) = (p:ℤ)^t * p^(b+1) := by rw [← pow_add]; congr 1; omega
  rw [heq]
  exact mul_dvd_mul hw hd

private theorem padded (n T : ℕ) :
    ∑ j ∈ Finset.range (n+T), summand j n = sequence n := by
  rw [Finset.sum_range_add]
  have hz : ∑ j ∈ Finset.range T, summand (n+j) n = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [summand,Nat.stirlingSecond_eq_zero_of_lt (show n+(n+i)<2*(n+i)+1 by omega)]
  rw [hz, add_zero]
  rfl

private theorem prime_period {p : ℕ} (hp : p.Prime) (s n : ℕ) (hn : p^(s+1) < n) :
    sequence n ≡ sequence (n+(p^(s+1)).totient) [MOD p^(s+1)] := by
  rw [← padded n (p^(s+1)).totient]
  exact Nat.ModEq.sum fun j _ => weighted_mod hp s j n hn

private theorem all_period (k : ℕ) (hk : 0 < k) (T : ℕ) (hd : k.totient ∣ T)
    (n : ℕ) (hn : k < n) : sequence n ≡ sequence (n+T) [MOD k] := by
  induction k using Nat.recOnPosPrimePosCoprime generalizing T n with
  | zero => omega
  | one => simp [Nat.ModEq, Nat.mod_one]
  | prime_pow p e hp he =>
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨m,rfl⟩ := hd
    induction m with
    | zero => simp [Nat.ModEq]
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (prime_period hp s _ (Nat.lt_of_lt_of_le hn (Nat.le_add_right ..)))
  | coprime a b ha hb hc iha ihb =>
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    rw [Nat.totient_mul hc] at hd
    exact ⟨iha (by omega) T (dvd_of_mul_right_dvd hd) n (by nlinarith),
      ihb (by omega) T (dvd_of_mul_left_dvd hd) n (by nlinarith)⟩

end OMA.S_oeis_a143139

open OMA.S_oeis_a143139 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143139.main := by
  refine ⟨exists_series, series_coeff, ?_⟩
  intro k hk
  refine ⟨k+1, ?_⟩
  intro n hn
  exact (all_period k hk k.totient (dvd_refl _) n (by omega)).symm
