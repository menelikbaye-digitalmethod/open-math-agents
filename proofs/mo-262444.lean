import OMAStatements.S_mo_262444

open OMA.S_mo_262444 Filter Set
open scoped Topology

namespace OMA.Mo262444

theorem leading {q : ℝ} (hq : 0 < q) (hq' : q < 1) {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hs : ∀ x : ℝ, 0 < x → HasSum (fun n : ℕ => a n * (q^x)^(n+1)) (f x))
    (d : ℕ) (hd : ∀ j < d, a j = 0) (s : ℝ) :
    Tendsto (fun k : ℕ => f (k+s) / (q^(d+1))^k) atTop (𝓝 (a d * (q^s)^(d+1))) := by
  let term (k j : ℕ) := a (j+d) * (q^s)^(j+d+1) * (q^j)^k
  have eq (k j : ℕ) : a (j+d) * (q^((k:ℝ)+s))^(j+d+1) / (q^(d+1))^k = term k j := by
    rw [Real.rpow_add hq, Real.rpow_natCast, mul_pow]
    dsimp [term]
    apply (div_eq_iff (by positivity)).mpr
    ring
  have summ (k : ℕ) (hk : 0 < (k:ℝ)+s) :
      HasSum (term k) (f (k+s) / (q^(d+1))^k) := by
    have h := hs (k+s) hk
    have hz : ∑ j ∈ Finset.range d, a j * (q^((k:ℝ)+s))^(j+1) = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hd j (Finset.mem_range.mp hj), zero_mul])
    have ht : HasSum (fun j : ℕ => a (j+d) * (q^((k:ℝ)+s))^(j+d+1)) (f (k+s)) :=
      (hasSum_nat_add_iff (f := fun j : ℕ => a j * (q^((k:ℝ)+s))^(j+1)) d).2
        (by simpa only [hz, add_zero] using h)
    simpa only [eq] using ht.div_const ((q^(d+1))^k)
  obtain ⟨K,hK⟩ := exists_nat_gt (-s)
  have hsK := (summ K (by linarith)).summable.norm
  let limit (j : ℕ) := if j=0 then a d * (q^s)^(d+1) else 0
  have hlim (j : ℕ) : Tendsto (fun k => term k j) atTop (𝓝 (limit j)) := by
    by_cases hj : j=0
    · subst j; simp [term,limit]
    · have hp : q^j < 1 := pow_lt_one₀ hq.le hq' hj
      simpa [term, limit, hj] using
        (tendsto_const_nhds (x := a (j+d) * (q^s)^(j+d+1))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hq.le j) hp)
  have hbound : ∀ᶠ k in atTop, ∀ j, ‖term k j‖ ≤ ‖term K j‖ := by
    filter_upwards [eventually_ge_atTop K] with k hk j
    simp only [term, norm_mul, Real.norm_of_nonneg (pow_nonneg (pow_nonneg hq.le _) _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (pow_nonneg hq.le _) (pow_le_one₀ hq.le hq'.le) hk)
      (by positivity)
  have h := tendsto_tsum_of_dominated_convergence hsK hlim hbound
  have hsum : ∑' j, limit j = a d * (q^s)^(d+1) := by simp [limit]
  rw [hsum] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop K] with k hk
  have hKk : (K:ℝ) ≤ k := by exact_mod_cast hk
  exact (summ k (by linarith)).tsum_eq

noncomputable def diff (h : ℝ) (n : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  match n with
  | 0 => g
  | j+1 => fun x => diff h j g x - diff h j g (x+h)

noncomputable def signed (g : ℝ → ℝ) (l : ℕ) (x : ℝ) := (-1 : ℝ)^l * iteratedDeriv l g x

theorem diff_deriv {g : ℝ → ℝ} (hg : StrictCM g) {h : ℝ} (hh : 0 ≤ h) (n l : ℕ) :
    ∀ x : ℝ, 0 < x → HasDerivAt (diff h n (signed g l)) (-diff h n (signed g (l+1)) x) x := by
  induction n with
  | zero =>
    intro x hx
    have hp := hg (l+1) x hx
    rw [iteratedDeriv_succ] at hp
    have hn : deriv (iteratedDeriv l g) x ≠ 0 := (mul_ne_zero_iff.mp hp.ne').2
    have hd := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt.const_mul ((-1:ℝ)^l)
    change HasDerivAt (fun t => (-1:ℝ)^l * iteratedDeriv l g t) (-signed g (l+1) x) x
    simpa only [signed, iteratedDeriv_succ, pow_succ, mul_neg_one, neg_mul, neg_neg] using hd
  | succ j ih =>
    intro x hx
    have hw := (ih (x+h) (by linarith)).comp_add_const x h
    change HasDerivAt (fun t => diff h j (signed g l) t - diff h j (signed g l) (t+h))
      (-(diff h j (signed g (l+1)) x - diff h j (signed g (l+1)) (x+h))) x
    rw [neg_sub, sub_eq_add_neg]
    simpa only [sub_neg_eq_add, add_comm] using (ih x hx).fun_sub hw

theorem diff_nonneg {g : ℝ → ℝ} (hg : StrictCM g) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∀ l (x : ℝ), 0 < x → 0 ≤ diff h n (signed g l) x := by
  induction n with
  | zero => intro l x hx; exact (hg l x hx).le
  | succ j ih =>
    intro l x hx
    have hd := diff_deriv hg hh.le j l
    have hm : AntitoneOn (diff h j (signed g l)) (Ioi 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0:ℝ))
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx => neg_nonpos.mpr (ih (l+1) x (interior_subset hx)))
    exact sub_nonneg.mpr (hm hx (show 0 < x+h by linarith) (by linarith))

theorem diff_limit {g H : ℝ → ℝ} (r h : ℝ)
    (hc : ∀ x : ℝ, Tendsto (fun k : ℕ => g (k+x) / r^k) atTop (𝓝 (H x))) (n : ℕ) (x : ℝ) :
    Tendsto (fun k : ℕ => diff h n g (k+x) / r^k) atTop (𝓝 (diff h n H x)) := by
  induction n generalizing x with
  | zero => exact hc x
  | succ j ih => simpa [diff, sub_div, add_assoc] using (ih x).sub (ih (x+h))

theorem diff_half {H : ℝ → ℝ} {h b : ℝ} (hb : 0 < b)
    (hp : ∀ x, H (x+h+h) = b^2 * H x)
    (hn : ∀ j x, 0 ≤ diff h j H x) : ∀ x, H (x+h) = b * H x := by
  have shift (j : ℕ) (x : ℝ) : diff h j H (x+h+h) = b^2 * diff h j H x := by
    induction j generalizing x with
    | zero => exact hp x
    | succ j ih =>
      change diff h j H (x+h+h) - diff h j H (x+h+h+h) = b^2 * (_ - _)
      rw [ih x, ih (x+h)]
      ring
  have eig (j : ℕ) (x : ℝ) :
      diff h j H (x+h) - b * diff h j H x = (1+b)^j * (H (x+h) - b*H x) := by
    induction j with
    | zero => simp [diff]
    | succ j ih =>
      simp only [diff, shift, pow_succ]
      linear_combination (1+b)*ih
  have upper (j : ℕ) (x : ℝ) : diff h j H x ≤ H x := by
    induction j with
    | zero => rfl
    | succ j ih => exact (sub_le_self _ (hn j (x+h))).trans ih
  intro x
  by_contra hne
  have hp' : 0 < |H (x+h) - b * H x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((H (x+h) + b*H x) / |H (x+h) - b*H x|)
    (by linarith : 1 < 1+b)
  have hw := (div_lt_iff₀ hp').mp hj
  have he := congrArg abs (eig j x)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1+b) j)] at he
  have bound := abs_sub (diff h j H (x+h)) (b * diff h j H x)
  rw [abs_of_nonneg (hn _ _), abs_of_nonneg (mul_nonneg hb.le (hn _ _)), he] at bound
  nlinarith [upper j (x+h), mul_le_mul_of_nonneg_left (upper j x) hb.le]

theorem periods_force_constant {θ : ℝ → ℝ}
    (hm : Monotone (fun x => x+θ x))
    (hp : ∀ n : ℕ, Function.Periodic θ ((1/2 : ℝ)^n)) (x : ℝ) : θ x = θ 0 := by
  by_contra he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr he))
    (by norm_num : (1/2 : ℝ) < 1)
  let h := (1/2 : ℝ)^n
  have hh : 0 < h := by dsimp [h]; positivity
  let k := ⌊x/h⌋
  have hlo : (k:ℝ)*h ≤ x := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hhi : x < ((k:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  have hl := hm hlo
  have hu := hm hhi.le
  change (k:ℝ)*h + θ ((k:ℝ)*h) ≤ x + θ x at hl
  change x + θ x ≤ ((k:ℝ)+1)*h + θ (((k:ℝ)+1)*h) at hu
  have hp0 := (hp n).int_mul_eq k
  have hp1 := (hp n).int_mul_eq (k+1)
  change θ ((k:ℝ)*h) = θ 0 at hp0
  push_cast at hp1
  change θ (((k:ℝ)+1)*h) = θ 0 at hp1
  rw [hp0] at hl
  rw [hp1] at hu
  change h < |θ x - θ 0| at hn
  rcases lt_or_gt_of_ne he with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hn
    linarith [show ((k:ℝ)+1)*h = (k:ℝ)*h+h by ring]
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hn
    linarith [show ((k:ℝ)+1)*h = (k:ℝ)*h+h by ring]

end OMA.Mo262444

open OMA.Mo262444

theorem OMA.solution : type_of% @OMA.S_mo_262444.main := by
  classical
  intro q hq hq' a f θ hs hf per _ hg
  have ha : ∃ d : ℕ, a d ≠ 0 := by
    by_contra! h
    have hz := (hs 1 zero_lt_one).tsum_eq
    simp [h] at hz
    have hpos := hf 0 1 zero_lt_one
    simp [hz.symm] at hpos
  let d := Nat.find ha
  have hd : a d ≠ 0 := Nat.find_spec ha
  have hmin : ∀ j < d, a j = 0 := fun j hj => not_ne_iff.mp (Nat.find_min ha hj)
  let r := q^(d+1)
  have hr : 0 < r := pow_pos hq _
  have hr' : r < 1 := pow_lt_one₀ hq.le hq' (Nat.succ_ne_zero d)
  let H (x : ℝ) := a d * r ^ (x+θ x)
  let g (x : ℝ) := f (x+θ x)
  have hc (x : ℝ) : Tendsto (fun k : ℕ => g (k+x)/r^k) atTop (𝓝 (H x)) := by
    have hl := leading hq hq' hs d hmin (x+θ x)
    have hpow (s : ℝ) : (q^s)^(d+1) = r^s := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_natCast q,
        ← Real.rpow_mul hq.le, mul_comm]
    rw [hpow] at hl
    apply hl.congr
    intro k
    have he : θ ((k:ℝ)+x) = θ x := by simpa [add_comm x] using (per.nat_mul k x)
    simp [g, r, he, add_assoc]
  have hN {h : ℝ} (hh : 0 < h) (j : ℕ) (x : ℝ) : 0 ≤ diff h j H x := by
    apply ge_of_tendsto (diff_limit r h hc j x)
    obtain ⟨K,hK⟩ := exists_nat_gt (-x)
    filter_upwards [eventually_ge_atTop K] with k hk
    have hKk : (K:ℝ) ≤ k := by exact_mod_cast hk
    have hx : 0 < (k:ℝ)+x := by linarith
    have hdif := diff_nonneg hg hh j 0 (k+x) hx
    have hs0 : signed g 0 = g := by funext z; simp [signed]
    change 0 ≤ diff h j (signed g 0) _ at hdif
    rw [hs0] at hdif
    exact div_nonneg hdif (pow_nonneg hr.le _)
  have hA : 0 < a d := by
    have hz : 0 ≤ H 0 := hN (h:=1) zero_lt_one 0 0
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hr _)).mp hz) hd.symm
  have hm : Monotone (fun x => x+θ x) := by
    intro x y hxy
    obtain he | hl := eq_or_lt_of_le hxy
    · simp [he]
    have hz := hN (sub_pos.mpr hl) 1 x
    change 0 ≤ H x - H (x+(y-x)) at hz
    rw [show x+(y-x) = y by ring] at hz
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one hr hr').mp
      ((mul_le_mul_iff_right₀ hA).mp (sub_nonneg.mp hz))
  have halve {h : ℝ} (hh : 0 < h) (hper : Function.Periodic θ (h+h)) :
      Function.Periodic θ h := by
    let b := r^h
    have hb : 0 < b := Real.rpow_pos_of_pos hr _
    have ratio (x : ℝ) : H (x+h+h) = b^2 * H x := by
      have hp : θ (x+h+h) = θ x := by simpa [add_assoc] using hper x
      simp only [H, hp, b]
      rw [show x+h+h+θ x = (x+θ x)+h+h by ring, Real.rpow_add hr, Real.rpow_add hr]
      ring
    have hw := diff_half hb ratio (hN hh)
    intro x
    have he := hw x
    change a d * r^(x+h+θ (x+h)) = r^h * (a d * r^(x+θ x)) at he
    rw [show r^h * (a d * r^(x+θ x)) = a d * r^(x+θ x+h) by rw [Real.rpow_add hr (x+θ x) h]; ring] at he
    have hval := mul_left_cancel₀ hd he
    have h₁ := (Real.rpow_le_rpow_left_iff_of_base_lt_one hr hr').mp hval.le
    have h₂ := (Real.rpow_le_rpow_left_iff_of_base_lt_one hr hr').mp hval.ge
    linarith
  have hp (n : ℕ) : Function.Periodic θ ((1/2:ℝ)^n) := by
    induction n with
    | zero => simpa using per
    | succ n ih =>
      apply halve (by positivity)
      convert ih using 1
      rw [pow_succ]
      ring
  exact ⟨θ 0, periods_force_constant hm hp⟩
