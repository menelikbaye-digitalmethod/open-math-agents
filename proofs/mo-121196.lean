import OMAStatements.S_mo_121196

/-!
# Simultaneous density for a binary formal power series and its inverse

Roland Bacher, MathOverflow question 121196 (2013).
Credit: @vaedprasad (Codex, GPT-6).

Put L = 4^h and P = 1 + X + X^(3L). The series V with constant term 1
and V = P V^4 satisfies P V^3 = 1. Set W = V/(1+X), H = P/(1+X)
and T = X^(2L) V^2. The reciprocal pair is H(1+T), H(1+T+T^2).
The Frobenius coefficient identities bound the number of deviations from
H in each member of the pair. H has every coefficient from degree 3L on.
Writing v and w for the support counts of V and W in an initial interval,
the two reciprocal series together have at most 6L + 2v + 5w zeros there.
The construction addresses the original question for arbitrary series.
-/

namespace B121
abbrev PS := PowerSeries (ZMod 2)
noncomputable def wt (S : PS) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => PowerSeries.coeff i S ≠ 0).card
end B121

namespace B121
open PowerSeries
noncomputable def ones : PS := PowerSeries.mk fun _ => 1
theorem coeff_ones (i : ℕ) : coeff i ones = 1 := by simp [ones]
theorem ones_inverse : ((1+X : PS) * ones) = 1 := by
  ext i
  rw [add_mul, one_mul, ← pow_one (X : PS)]
  rw [map_add, coeff_X_pow_mul', coeff_ones, coeff_one]
  split_ifs <;> first | omega | rfl | simp_all [coeff_ones]
  exact (by decide : (1 : ZMod 2) + 1 = 0)

private theorem ps_char : CharP PS 2 :=
  charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 2)) 2

private theorem unit_digit {z y : ZMod 2} (h : z*y=1) : z=1 := by
  fin_cases z
  · exact (zero_mul y).symm.trans h
  · rfl

private theorem sum_square (u v : PS) : (u+v)^2=u^2+v^2 := by
  let _ := ps_char
  exact CharTwo.add_sq u v

theorem series_identities {L : ℕ} (_hL : 0<L) (V : PS) (cV : constantCoeff V=1)
    (recV : V = (1+X+X^(3*L))*V^4) :
    ∃ A W : PS, constantCoeff A=1 ∧
      W = V^4+X^(3*L)*(1+X)^3*W^4 ∧
      A = (1+X^(3*L)*ones) +
        X^(2*L)*(V^2 + X^(3*L)*((1+X)*W^2)) ∧
      A⁻¹ = A + X^(4*L)*W := by
  let _ := ps_char
  let E : PS := 1+X
  let Z : PS := X^(3*L)
  let P : PS := E+Z
  let W := V*ones
  let H := P*ones
  let T : PS := X^(2*L)*V^2
  let A := H*(1+T)
  let B := H*(1+T+T^2)
  have eu : E*ones=1 := ones_inverse
  have rec' : V=P*V^4 := recV
  have vn : V≠0 := by rintro rfl; simp at cV
  have pv : P*V^3=1 := by
    apply mul_right_cancel₀ vn
    calc P*V^3*V = P*V^4 := by ring
         _ = 1*V := by rw [← rec', one_mul]
  have h1 : H=1+Z*ones := by unfold H P; rw [add_mul,eu]
  have wu2 : E*W^2=ones*V^2 := by
    change E*(V*ones)^2=ones*V^2
    calc _ = (E*ones)*(ones*V^2) := by ring
         _ = _ := by rw [eu,one_mul]
  have wu4 : E^3*W^4=ones*V^4 := by
    change E^3*(V*ones)^4=ones*V^4
    calc _ = (E*ones)^3*(ones*V^4) := by ring
         _ = _ := by rw [eu,one_pow,one_mul]
  have wrec : W=V^4+Z*E^3*W^4 := by
    change V*ones=_
    calc _ = (E+Z)*V^4*ones := congrArg (fun y => y*ones) rec'
         _ = (E*ones)*V^4 + Z*(ones*V^4) := by ring
         _ = _ := by rw [eu, ← wu4]; ring
  have scale2 : ((X : PS)^(2*L))^2=X^(4*L) := by rw [← pow_mul]; congr 1; omega
  have scale3 : ((X : PS)^(2*L))^3=Z^2 := by change _=((X : PS)^(3*L))^2; rw [← pow_mul, ← pow_mul]; congr 1; omega
  have t3 : P^2*T^3=Z^2 := by
    change P^2*((X^(2*L))*V^2)^3=_
    rw [mul_pow,scale3]
    calc _=Z^2*(P*V^3)^2 := by ring
         _=_ := by rw [pv,one_pow,mul_one]
  have pp : P^2+Z^2=E^2 := by
    rw [show P=E+Z from rfl, sum_square, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have prodc : (1+T)*(1+T+T^2)=1+T^3 := by
    calc _ = 1 + T^3 + (T+T^2) + (T+T^2) := by ring
         _ = _ := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have prod : A*B=1 := by
    change (H*(1+T))*(H*(1+T+T^2))=1
    calc _=H^2*((1+T)*(1+T+T^2)) := by ring
         _=ones^2*(P^2 + P^2*T^3) := by rw [prodc]; unfold H; ring
         _=1 := by rw [t3,pp,← mul_pow,mul_comm,eu,one_pow]
  have cA : constantCoeff A=1 := by
    have h := congrArg constantCoeff prod
    rw [map_mul,map_one] at h
    exact unit_digit h
  have ht : H*T=X^(2*L)*(V^2+Z*(E*W^2)) := by
    rw [h1,wu2]; unfold T; ring
  have hb : B=A+X^(4*L)*W := by
    change H*(1+T+T^2)=H*(1+T)+_
    rw [mul_add]
    congr 1
    change (P*ones)*(X^(2*L)*V^2)^2=_
    rw [mul_pow, scale2]
    calc _=X^(4*L)*((P*V^4)*ones) := by ring
         _=_ := by rw [←rec']
  refine ⟨A,W,cA,wrec,?_,?_⟩
  · change H*(1+T)=_
    rw [mul_add,mul_one,ht,h1]
  · rw [←hb]
    exact (PowerSeries.inv_eq_iff_mul_eq_one (φ := B) (ψ := A) (cA.trans_ne one_ne_zero)).2 (by simpa only [mul_comm B A] using prod)
end B121

open OMA.S_mo_121196 Filter
namespace B121

noncomputable def zeros (S : PS) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => PowerSeries.coeff i S = 0).card

theorem zeros_add_wt (S : PS) (n : ℕ) : zeros S n + wt S n = n := by
  simpa [zeros, wt] using (Finset.range n).card_filter_add_card_filter_not
    (fun i => PowerSeries.coeff i S = 0)

private theorem sum_digits (A : PS) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((PowerSeries.coeff i A).val : ℝ)) = wt A n := by
  unfold wt
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  let x := PowerSeries.coeff i A
  change (x.val : ℝ) = ((if x ≠ 0 then 1 else 0 : ℕ) : ℝ)
  by_cases hx : x = 0
  · simp [hx]
  · have : x.val = 1 := by
      have hl := x.val_lt
      have hz : x.val ≠ 0 := by simpa using hx
      omega
    simp [hx, this]

theorem partialDensity_eq (A : PS) {N : ℕ} (hN : 0 < N) :
    partialDensity A N = 1 - ((zeros A N + zeros A⁻¹ N : ℕ) : ℝ) / (2*N) := by
  unfold partialDensity
  rw [Finset.sum_add_distrib, sum_digits, sum_digits, Nat.cast_add]
  have h : ((zeros A N : ℝ) + wt A N) = N := by exact_mod_cast zeros_add_wt A N
  have h' : ((zeros A⁻¹ N : ℝ) + wt A⁻¹ N) = N := by exact_mod_cast zeros_add_wt A⁻¹ N
  field_simp
  linarith

private theorem partialDensity_le_one (A : PS) (N : ℕ) : partialDensity A N ≤ 1 := by
  cases N with
  | zero => simp [partialDensity]
  | succ n => rw [partialDensity_eq A (by omega : 0 < n + 1)]; linarith [show 0 ≤ ((zeros A (n+1) + zeros A⁻¹ (n+1) : ℕ) : ℝ) / (2*(n+1:ℕ)) by positivity]

private theorem pow_grows (k : ℕ) : k ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; have := Nat.two_pow_pos k; omega

theorem dense_of_bounds (H : ∀ h : ℕ, ∃ A : PS, PowerSeries.constantCoeff A = 1 ∧
    ∀ k : ℕ, zeros A (4^k*4^h) + zeros A⁻¹ (4^k*4^h) ≤ 6*4^h+6*(4^k*(2*2^h))) :
    ∀ ε : ℝ, 0 < ε → ∃ A : PS, PowerSeries.constantCoeff A = 1 ∧ 1 - ε < delta A := by
  intro ε hε
  obtain ⟨h, hh⟩ := exists_nat_gt (9 / ε)
  have hε' : (9 : ℝ) / 2^h < ε := by
    have hp : (9:ℝ) / ε < 2^h := hh.trans_le (by exact_mod_cast pow_grows h)
    have hmul := (div_lt_iff₀ hε).mp hp
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [mul_comm ε ((2:ℝ)^h)]
  obtain ⟨A, hA, hCount⟩ := H h
  refine ⟨A,hA,lt_of_lt_of_le (sub_lt_sub_left hε' 1) ?_⟩
  unfold delta
  apply le_limsup_of_frequently_le
  · apply frequently_atTop.2
    intro m
    let k := max m h
    let N := 4^k*4^h
    have hk : h ≤ k := le_max_right _ _
    have h42 : (2:ℕ)^h ≤ 4^k := (Nat.pow_le_pow_right (by decide : 0<2) hk).trans (Nat.pow_le_pow_left (by decide : 2≤4) k)
    have hm : m ≤ N := by
      calc m ≤ k := le_max_left _ _
           _ ≤ 2^k := pow_grows k
           _ ≤ 4^k := Nat.pow_le_pow_left (by decide) k
           _ ≤ N := Nat.le_mul_of_pos_right _ (by positivity)
    have Npos : 0 < N := by dsimp [N]; positivity
    refine ⟨N,hm,?_⟩
    have h4 : (2:ℕ)^h * 2^h = 4^h := by rw [← mul_pow]; norm_num
    have hs : (zeros A N + zeros A⁻¹ N) * 2^h ≤ 18*N := calc
      _ ≤ (6*4^h + 6*(4^k*(2*2^h))) * 2^h := Nat.mul_le_mul_right _ (hCount k)
      _ = 6*4^h*2^h + 12*4^k*(2^h*2^h) := by ring
      _ ≤ 6*4^h*4^k + 12*4^k*4^h := by rw [h4]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h42) _
      _ = 18*N := by dsimp [N]; ring
    rw [partialDensity_eq A Npos]
    apply sub_le_sub_left
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hreal : (((zeros A N + zeros A⁻¹ N : ℕ) : ℝ)) * 2^h ≤ 18*N := by exact_mod_cast hs
    linarith
  · exact ⟨1, Filter.eventually_map.2 (Eventually.of_forall (partialDensity_le_one A))⟩

end B121

namespace B121

open PowerSeries

private theorem frob_two_id : frobenius (ZMod 2) 2 = RingHom.id _ := Subsingleton.elim _ _

theorem expand_sq (S : PS) : S ^ 2 = expand 2 (by decide) S := by
  have h := MvPowerSeries.map_frobenius_expand (f := S) 2 (by decide)
  rw [frob_two_id, MvPowerSeries.map_id] at h
  exact h.symm

theorem coeff_sq (S : PS) (n : ℕ) :
    coeff n (S^2) = if 2 ∣ n then coeff (n/2) S else 0 := by
  rw [expand_sq, coeff_expand]

theorem expand_four (S : PS) : S ^ 4 = expand 4 (by decide) S := by
  calc
    S ^ 4 = (S ^ 2) ^ 2 := by ring
    _ = expand 2 (by decide) (expand 2 (by decide) S) := by rw [expand_sq (S^2), expand_sq S]
    _ = expand 4 (by decide) S := (PowerSeries.expand_mul 2 (by decide) 2 (by decide) S).symm

theorem coeff_four (S : PS) (n : ℕ) :
    coeff n (S^4) = if 4 ∣ n then coeff (n/4) S else 0 := by
  rw [expand_four, coeff_expand]

end B121

namespace B121

open PowerSeries

theorem wt_add_le (A B : PS) (n : ℕ) : wt (A+B) n ≤ wt A n + wt B n := by
  classical
  unfold wt
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range, map_add, Finset.mem_union] at *
  by_cases h : coeff i A = 0
  · exact Or.inr ⟨hi.1, by simpa [h] using hi.2⟩
  · exact Or.inl ⟨hi.1, h⟩

theorem wt_mono (S : PS) {m n : ℕ} (hm : m ≤ n) : wt S m ≤ wt S n := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono hm)

theorem wt_le_size (S : PS) (n : ℕ) : wt S n ≤ n := by
  unfold wt
  simpa only [Finset.card_range] using
    Finset.card_le_card (Finset.filter_subset (fun i => coeff i S ≠ 0) (Finset.range n))

theorem wt_shift_le (S : PS) (d n : ℕ) : wt (X^d*S) n ≤ wt S n := by
  classical
  apply Finset.card_le_card_of_injOn (fun i => i-d)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, coeff_X_pow_mul'] at *
    split at hi
    · exact ⟨by omega, hi.2⟩
    · exact False.elim (hi.2 rfl)
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, coeff_X_pow_mul'] at hi hj
    have h₁ : d ≤ i := by by_contra! h; simp [Nat.not_le.mpr h] at hi
    have h₂ : d ≤ j := by by_contra! h; simp [Nat.not_le.mpr h] at hj
    change i-d=j-d at hij
    omega

private theorem wt_expand_scaled (S : PS) (d n : ℕ) (hd : d ≠ 0) :
    wt (expand d hd S) (d*n) = wt S n := by
  classical
  unfold wt
  let f : ℕ ↪ ℕ := ⟨fun j => d*j, fun i j h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h⟩
  have eqs : ((Finset.range (d*n)).filter (fun i => coeff i (expand d hd S) ≠ 0)) =
      ((Finset.range n).filter (fun j => coeff j S ≠ 0)).map f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hi, hc⟩
      by_cases hdiv : d ∣ i
      · obtain ⟨j, rfl⟩ := hdiv
        exact ⟨j, ⟨(Nat.lt_of_mul_lt_mul_left hi), by simpa using hc⟩, rfl⟩
      · exact False.elim (hc (coeff_expand_of_not_dvd d hd S hdiv))
    · rintro ⟨j, ⟨hj, hc⟩, rfl⟩
      change d*j < d*n ∧ coeff (d*j) (expand d hd S) ≠ 0
      exact ⟨Nat.mul_lt_mul_of_pos_left hj (by omega), by simpa using hc⟩
  rw [eqs, Finset.card_map]

theorem wt_four (S : PS) (n : ℕ) : wt (S^4) (4*n) = wt S n := by
  rw [expand_four, wt_expand_scaled]

theorem wt_sq_le (S : PS) (n : ℕ) : wt (S^2) n ≤ wt S n := by
  rw [expand_sq]
  exact (wt_mono _ (show n ≤ 2*n by omega)).trans_eq (wt_expand_scaled S 2 n (by decide))

theorem wt_four_le (S : PS) (n : ℕ) : wt (S^4) n ≤ wt S n :=
  (wt_mono _ (show n ≤ 4*n by omega)).trans_eq (wt_four S n)

private theorem wt_late (A S : PS) (d n : ℕ) (h : n ≤ d) :
    wt (A+X^d*S) n = wt A n := by
  unfold wt
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hn := Finset.mem_range.mp hi
  simp [coeff_X_pow_mul', show ¬ d ≤ i by omega]

private theorem wt_two_terms (S : PS) (n : ℕ) :
    wt (S+X*S) n ≤ 2 * wt S n := by
  have h := wt_shift_le S 1 n
  simp only [pow_one] at h
  have := wt_add_le S (X*S) n
  omega

private theorem wt_four_terms (S : PS) (n : ℕ) :
    wt ((1+X)^3*S) n ≤ 4 * wt S n := by
  have hsq : (1+(X : PS))^2 = 1+X^2 := by
    rw [expand_sq, map_add, map_one, expand_X]
  have form : (1+X)^3*S = ((S+X*S)+X^2*S)+X^3*S := by
    rw [pow_succ (1+(X:PS)) 2, hsq]
    ring
  rw [form]
  have := wt_add_le ((S+X*S)+X^2*S) (X^3*S) n
  have := wt_add_le (S+X*S) (X^2*S) n
  have := wt_two_terms S n
  have := wt_shift_le S 2 n
  have := wt_shift_le S 3 n
  omega

theorem sparse_bound (h k : ℕ) (V W : PS)
    (hV : V=(1+X+X^(3*4^h))*V^4) (hW : W=V^4+X^(3*4^h)*(1+X)^3*W^4) :
    wt V (4^k*4^h)+wt W (4^k*4^h) ≤ 4^k*(2*2^h) := by
  let d := 3*4^h
  have vform : V = (V^4+X*V^4) + X^d*V^4 := hV.trans (by dsimp [d]; ring)
  have wform : W = V^4+X^d*((1+X)^3*W^4) := hW.trans (by dsimp [d]; ring)
  have smallV (r : ℕ) (hr : r ≤ h) : wt V (4^r) ≤ 2^r := by
    induction r with
    | zero => simpa using wt_le_size V 1
    | succ r ih =>
      have bound : 4^(r+1) ≤ d := by
        have := Nat.pow_le_pow_right (by decide : 0 < 4) hr
        dsimp [d]
        omega
      calc
        wt V (4^(r+1)) = wt (V^4 + X*V^4) (4^(r+1)) := by
          conv_lhs => rw [vform]
          exact wt_late _ _ _ _ bound
        _ ≤ 2*wt (V^4) (4^(r+1)) := wt_two_terms _ _
        _ = 2*wt V (4^r) := by rw [pow_succ' (4 : ℕ) r, wt_four]
        _ ≤ 2^(r+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 (ih (by omega))
  have smallW : wt W (4^h) ≤ 2^h := by
    calc
      wt W (4^h) = wt (V^4) (4^h) := by
        rw [wform]
        apply wt_late
        dsimp [d]
        omega
      _ ≤ wt V (4^h) := wt_four_le _ _
      _ ≤ 2^h := smallV h le_rfl
  have growV (n : ℕ) : wt V (4*n) ≤ 3*wt V n := by
    calc
      wt V (4*n) = wt ((V^4+X*V^4)+X^d*V^4) (4*n) := congrArg (fun S => wt S _) vform
      _ ≤ wt (V^4+X*V^4) (4*n) + wt (X^d*V^4) (4*n) := wt_add_le _ _ _
      _ ≤ 2*wt (V^4) (4*n) + wt (V^4) (4*n) := Nat.add_le_add (wt_two_terms _ _) (wt_shift_le _ _ _)
      _ = 3*wt V n := by rw [wt_four]; omega
  have growW (n : ℕ) : wt W (4*n) ≤ wt V n + 4*wt W n := by
    calc
      wt W (4*n) = wt (V^4+X^d*((1+X)^3*W^4)) (4*n) := congrArg (fun S => wt S _) wform
      _ ≤ wt (V^4) (4*n) + wt (X^d*((1+X)^3*W^4)) (4*n) := wt_add_le _ _ _
      _ ≤ wt (V^4) (4*n) + 4*wt (W^4) (4*n) :=
        Nat.add_le_add_left ((wt_shift_le _ _ _).trans (wt_four_terms _ _)) _
      _ = _ := by rw [wt_four, wt_four]
  induction k with
  | zero => simp only [pow_zero, one_mul]; have := smallV h le_rfl; omega
  | succ k ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.mul_assoc]
    have hv := growV (4^k*4^h)
    have hw := growW (4^k*4^h)
    omega

end B121

namespace B121
open PowerSeries

theorem zeros_add_le (T S : PS) (n : ℕ) : zeros (T+S) n ≤ zeros T n + wt S n := by
  classical
  unfold zeros wt
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_union, map_add] at *
  by_cases h : coeff i S = 0
  · exact Or.inl ⟨hi.1, by simpa [h] using hi.2⟩
  · exact Or.inr ⟨hi.1,h⟩

private theorem zeros_leading (p n : ℕ) (hp : 0<p) :
    zeros ((1 : PS)+X^p*ones) n ≤ p := by
  classical
  unfold zeros
  rw [← Finset.card_range p]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_range,Finset.mem_filter,map_add,coeff_one,coeff_X_pow_mul',coeff_ones] at *
  by_contra! h
  have hi' : i≠0 := by omega
  simp [h,hi'] at hi

theorem zero_bound (L : ℕ) (hp : 0<L) (V W A : PS)
    (ha : A=(1+X^(3*L)*ones) +
        X^(2*L)*(V^2+X^(3*L)*((1+X)*W^2)))
    (hb : A⁻¹=A+X^(4*L)*W) (n : ℕ) :
    zeros A n + zeros A⁻¹ n ≤ 6*L + 2*wt V n + 5*wt W n := by
  let E : PS := X^(2*L)*(V^2+X^(3*L)*((1+X)*W^2))
  have wlin : wt ((1+X)*W^2) n ≤ 2*wt W n := by
    rw [add_mul,one_mul]
    have h := wt_add_le (W^2) (X*W^2) n
    have hx := wt_shift_le (W^2) 1 n
    simp only [pow_one] at hx
    have hs := wt_sq_le W n
    omega
  have ew : wt E n ≤ wt V n + 2*wt W n := by
    unfold E
    apply (wt_shift_le _ _ _).trans
    apply (wt_add_le _ _ _).trans
    exact Nat.add_le_add (wt_sq_le V n) ((wt_shift_le _ _ _).trans wlin)
  have z := zeros_add_le (1+X^(3*L)*ones) E n
  change A=(1+X^(3*L)*ones)+E at ha
  rw [←ha] at z
  have zh := zeros_leading (3*L) n (by omega)
  have z' := zeros_add_le A (X^(4*L)*W) n
  rw [←hb] at z'
  have wtshift := wt_shift_le W (4*L) n
  omega

end B121

namespace B121
open PowerSeries
private def digit (p : ℕ) (n : ℕ) : ZMod 2 :=
  if _hn : n = 0 then 1 else
    (if 4 ∣ n then digit p (n/4) else 0) +
    (if 4 ∣ n-1 then digit p ((n-1)/4) else 0) +
    (if p ≤ n ∧ 4 ∣ n-p then digit p ((n-p)/4) else 0)
termination_by n
decreasing_by all_goals omega

theorem exists_series (four : ∀ (S : PS) (n : ℕ), coeff n (S^4) =
    if 4 ∣ n then coeff (n/4) S else 0) (p : ℕ) (hp : 0 < p) :
    ∃ V : PS, constantCoeff V = 1 ∧ V = (1+X+X^p)*V^4 := by
  let V : PS := PowerSeries.mk (digit p)
  have hv (n : ℕ) : coeff n V = digit p n := by simp [V]
  have d0 : digit p 0 = 1 := by rw [digit, dif_pos rfl]
  have hv0 : constantCoeff V = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hv, d0]
  refine ⟨V,hv0,?_⟩
  ext n
  rw [add_mul, add_mul, one_mul]
  simp only [map_add]
  conv_rhs => rw [show X * V^4 = (X : PS)^1 * V^4 by simp]
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [four, hv]
  rw [digit]
  split_ifs <;> first | omega | rfl | simp_all
end B121

theorem OMA.solution : type_of% @OMA.S_mo_121196.main := by
  apply B121.dense_of_bounds
  intro h
  let L := 4^h
  have pos : 0 < L := by dsimp [L]; positivity
  obtain ⟨V,cV,recV⟩ := B121.exists_series B121.coeff_four (3*L) (by omega)
  obtain ⟨A,W,cA,recW,ha,hb⟩ := B121.series_identities pos V cV recV
  refine ⟨A,cA,?_⟩
  intro k
  have hs := B121.sparse_bound h k V W recV recW
  have hz := B121.zero_bound L pos V W A ha hb (4^k*L)
  change B121.wt V (4^k*L) + B121.wt W (4^k*L) ≤ _ at hs
  change B121.zeros A (4^k*L)+B121.zeros A⁻¹ (4^k*L) ≤ 6*L+6*(4^k*(2*2^h))
  omega
