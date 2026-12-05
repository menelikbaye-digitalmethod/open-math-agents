import OMAStatements.S_oeis_a160466

namespace OMA.S_oeis_a160466

def jump (m : ℕ) : Prop := m=2^(Nat.log 2 m)
instance (m : ℕ) : Decidable (jump m) := inferInstanceAs (Decidable (m=2^(Nat.log 2 m)))

theorem jump_log {m : ℕ} (hm : 2 ≤ m) (h : jump m) :
    Nat.log 2 m=Nat.log 2 (m-1)+1 ∧ Even m := by
  change m=2^(Nat.log 2 m) at h
  generalize he : Nat.log 2 m = e at h ⊢
  cases e with
  | zero => simp at h; omega
  | succ e =>
    rw [pow_succ] at h
    have hpos := Nat.two_pow_pos e
    have eq := Nat.log_eq_of_pow_le_of_lt_pow (b:=2) (m:=e) (n:=m-1)
      (by omega) (by rw [pow_succ]; omega)
    exact ⟨by omega,⟨2^e,by omega⟩⟩

private theorem nojump_log {m : ℕ} (hm : 2 ≤ m) (h : ¬jump m) :
    Nat.log 2 (m-1)=Nat.log 2 m := by
  have := Nat.log_eq_log_succ_iff (b:=2) (n:=m-1) (by decide) (by omega)
  rw [show m-1+1=m by omega] at this
  exact this.mpr (Ne.symm h)

theorem q_branch {n : ℕ} (hn : 3≤n) : q n=if jump (n-1) then 2 else 1 := by
  have he : n-1-1=n-2 := by omega
  split_ifs with h
  · obtain ⟨hl,hm⟩ := jump_log (by omega) h
    rw [he] at hl
    have ev : Even (n-3) := by obtain ⟨a,ha⟩ := hm; exact ⟨a-1,by omega⟩
    norm_num [q,hl,ev.neg_one_pow]
  · have hl := nojump_log (by omega) h
    rw [he] at hl; simp [q,hl]

theorem q_scale {n : ℕ} (hn : 3≤n) : q n * scale (n-1)=scale n := by
  rw [q_branch hn]
  unfold scale
  split_ifs with h
  · rw [(jump_log (by omega) h).1,pow_succ]; ring
  · rw [nojump_log (by omega) h,one_mul]

theorem jump_double {m : ℕ} (hm : 0 < m) : jump (2*m) ↔ jump m := by
  unfold jump
  rw [Nat.log_of_one_lt_of_le (b:=2) (n:=2*m) (by decide) (by omega),
    show 2*m/2=m by omega,pow_succ]
  omega

end OMA.S_oeis_a160466

namespace OMA.S_oeis_a160466

private theorem eta_end (n : ℕ) (hn : 2 ≤ n) : ∀ m, n ≤ m → eta n m = 0 := by
  induction n, hn using Nat.le_induction with
  | base => intro m hm; simp [eta, show m ≠ 1 by omega]
  | succ n hn ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
    intro m hm
    obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨m-2, by omega⟩
    change q _ * (-eta (j+2) (i+1) + _*eta (j+2) (i+2)) = 0
    rw [ih _ (by omega), ih _ (by omega)]
    ring

private theorem first_eta (t : ℕ) : eta (t+2) 1 = p (t+2)*c (t+2) := by
  cases t with
  | zero => norm_num [eta, p, scale, c, Nat.factorial, Nat.log]
  | succ t => rfl

private theorem row_step (t : ℕ) : rows (t+3) =
    p (t+3)*c (t+3) + q (t+3)*(-rows (t+2)+((t:ℚ)+2)^2*(rows (t+2)-eta (t+2) 1)) := by
  have middle : ∑ i ∈ Finset.range (t+1), eta (t+2) (i+2) = rows (t+2)-eta (t+2) 1 := by
    have h := Finset.sum_range_succ' (fun i => eta (t+2) (i+1)) t
    have hz := eta_end (t+2) (by omega) (t+2) (by omega)
    simp only [Finset.sum_range_succ, hz, add_zero]
    change _ = (∑ i ∈ Finset.range (t+1), eta (t+2) (i+1)) - _
    rw [h]; simp
  change (∑ i ∈ Finset.range (t+2), eta (t+3) (i+1)) = _
  rw [Finset.sum_range_succ']
  simp only [eta, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, middle]
  exact add_comm _ _

private theorem p_step (t : ℕ) (h : q (t+3)*scale (t+2)=scale (t+3)) :
    p (t+3) = q (t+3)*p (t+2)*(((t:ℚ)+2)*(2*t+5))/2 := by
  simp only [p, show 2*(t+3)-1=(2*t+3)+1+1 by omega,
    show 2*(t+2)-1=2*t+3 by omega, Nat.factorial_succ (2*t+3+1),
    Nat.factorial_succ (2*t+3), Nat.cast_mul, Nat.cast_succ, ← h]
  ring

private theorem cat_factorial (k : ℕ) :
    ((k+1:ℕ):ℚ)*(catalan k:ℚ)*(k.factorial:ℚ)^2 = ((2*k).factorial:ℚ) := by
  have H := Nat.add_choose_mul_factorial_mul_factorial k k
  rw [← two_mul, ← Nat.centralBinom, ← succ_mul_catalan_eq_centralBinom] at H
  exact_mod_cast (by simpa only [pow_two, ← mul_assoc] using H :
    (k+1)*catalan k*k.factorial^2 = (2*k).factorial)

def rowMultiplier (n : ℕ) : ℚ := scale n*(n.factorial:ℚ)*((n-2).factorial:ℚ)/2

private theorem multiplier_step (t : ℕ) (h : q (t+3)*scale (t+2)=scale (t+3)) :
    rowMultiplier (t+3) = q (t+3)*(((t:ℚ)+2)^2-1)*rowMultiplier (t+2) := by
  simp only [rowMultiplier, Nat.add_sub_cancel, show t+3-2=t+1 by omega,
    Nat.factorial_succ (t+2), Nat.factorial_succ t, Nat.cast_mul, Nat.cast_succ, ← h]
  ring

private theorem correction (t : ℕ) : rowMultiplier (t+3)*(catalan (t+2):ℚ)/4^(t+1)
    = p (t+3)/(((t:ℚ)+2)*(2*t+5)) := by
  have hc := cat_factorial (t+2)
  simp only [Nat.cast_succ] at hc
  have hf : ((t+2).factorial:ℚ) = ((t:ℚ)+2)*((t+1).factorial:ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hd : ((2*(t+3)-1).factorial:ℚ) = (2*(t:ℚ)+5)*((2*(t+2)).factorial:ℚ) := by
    rw [show 2*(t+3)-1=2*(t+2)+1 by omega, Nat.factorial_succ]; push_cast; ring
  rw [rowMultiplier, p, hd, ← hc, show t+3-2=t+1 by omega, Nat.factorial_succ (t+2)]
  push_cast
  rw [hf, show (4:ℚ)^(t+3)=4^(t+1)*16 by ring]
  field_simp
  ring

theorem row_closed (qs : ∀ n, 3 ≤ n → q n * scale (n-1) = scale n) (n : ℕ)
    (hn : 2 ≤ n) : rows n = -rowMultiplier n * partialCat (n-1) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [rowMultiplier, rows, eta, partialCat, catalan_one, scale, Nat.log, Nat.factorial]
  | succ n hn ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hs : q (t+3)*scale (t+2)=scale (t+3) := qs (t+3) (by omega)
    have hstep : rows (t+3) = q (t+3)*(((t:ℚ)+2)^2-1)*rows (t+2) -
        p (t+3)/(((t:ℚ)+2)*(2*t+5)) := by
      rw [row_step, first_eta, c, p_step t hs]
      field_simp
      ring
    have hu : partialCat (t+2) = partialCat (t+1)+(catalan (t+2):ℚ)/4^(t+1) := by
      simp only [partialCat, Finset.sum_range_succ]
    change rows (t+3) = -rowMultiplier (t+3)*partialCat (t+2)
    rw [show t+2-1=t+1 by omega] at ih
    rw [hstep, ih, hu, ← correction, ← mul_assoc, mul_neg, ← multiplier_step t hs]
    ring

end OMA.S_oeis_a160466

namespace OMA.S_oeis_a160466

theorem mostert (k : ℕ) : partialCat k = 4 - 2*(Nat.centralBinom (k+1):ℚ)/4^k := by
  induction k with
  | zero => norm_num [partialCat,Nat.centralBinom]
  | succ k ih =>
    have step : partialCat (k+1)=partialCat k+(catalan (k+1):ℚ)/4^k := by
      simp [partialCat,Finset.sum_range_succ]
    have a : ((k:ℚ)+2)*Nat.centralBinom (k+2)=2*(2*((k:ℚ)+1)+1)*Nat.centralBinom (k+1) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (k+1)
    have b : ((k:ℚ)+2)*catalan (k+1) = Nat.centralBinom (k+1) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k+1)
    rw [step,ih,pow_succ]
    field_simp
    have eq := congrArg (fun x : ℚ => x/((k:ℚ)+2)) (show ((k:ℚ)+2)*(4*catalan (k+1)+2*Nat.centralBinom (k+2)) = ((k:ℚ)+2)*(8*Nat.centralBinom (k+1)) by linear_combination 4*b+2*a)
    field_simp at eq
    linarith

def v₂ (n : ℕ) := n.factorization 2
def exponent (n : ℕ) := 2*n-3-v₂ (Nat.centralBinom n)

theorem central_v (n : ℕ) :
    v₂ (n+1)+v₂ (Nat.centralBinom (n+1))=1+v₂ (Nat.centralBinom n) := by
  have hv := congrArg (fun a : ℕ => a.factorization 2) (Nat.succ_mul_centralBinom_succ n)
  have odd : (2*n+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have p : (2:ℕ).factorization 2=1 := Nat.prime_two.factorization_self
  simpa [v₂,Nat.factorization_mul, Nat.centralBinom_ne_zero,odd,p,show 2*n+1≠0 by omega,
    show 2*(2*n+1)≠0 by positivity] using hv

theorem central_bound (n : ℕ) (hn : 2≤n) : v₂ (Nat.centralBinom n)≤2*n-3 := by
  induction n,hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih => have := central_v n; omega

theorem exponent_step (n : ℕ) (hn : 2≤n) :
    exponent (n+1)=exponent n+1+v₂ (n+1) := by
  have := central_v n; have := central_bound n hn; unfold exponent; omega

theorem nat_den {a b : ℕ} (hb : 0<b) (cop : a.Coprime b) : ((a:ℚ)/b).den=b := by
  have := Rat.den_div_eq_of_coprime (a:=(a:ℤ)) (b:=(b:ℤ)) (by exact_mod_cast hb) (by simpa using cop)
  apply Nat.cast_inj (R:=ℤ) |>.mp
  simpa only [Int.cast_natCast] using this

theorem partial_den (n : ℕ) (hn : 2≤n) : (partialCat (n-1)).den=2^exponent n := by
  have nc := Nat.centralBinom_ne_zero n
  let C := Nat.centralBinom n
  let O := C / 2^v₂ C
  have eq : 2^v₂ C * O = C := Nat.ordProj_mul_ordCompl_eq_self C 2
  have cop : O.Coprime (2^exponent n) :=
    ((Nat.coprime_ordCompl Nat.prime_two nc).symm).pow_right _
  have split : 2*(n-1)=1+v₂ C+exponent n := by
    have := central_bound n hn; dsimp [exponent,C]; omega
  have hnat : (4:ℕ)^(n-1)=2*(2^v₂ C*2^exponent n) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,split,pow_add,pow_add]; ring
  have hc : (2:ℚ)^v₂ C*(O:ℚ)=C := by exact_mod_cast eq
  have hd : (4:ℚ)^(n-1)=2*(2^v₂ C*2^exponent n) := by exact_mod_cast hnat
  rw [mostert,show n-1+1=n by omega,Rat.ofNat_sub_den]
  change (2*(C:ℚ)/4^(n-1)).den=_
  rw [hd,←hc,show 2*(2^v₂ C*(O:ℚ))/(2*(2^v₂ C*2^exponent n))=(O:ℚ)/(2^exponent n) by
    field_simp]
  exact_mod_cast nat_den (by positivity) cop

end OMA.S_oeis_a160466

namespace OMA.S_oeis_a160466

private theorem a_den_gcd (j : ℕ) : a045896 j * Nat.gcd 2 j = (j+1)*(j+2) := by
  let d := (j+1)*(j+2)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hq : (j:ℚ)/((j+1)*(j+2)) = mkRat (j:ℤ) d := by
    rw [Rat.mkRat_eq_div]; simp [d]
  have hg : d.gcd j = Nat.gcd 2 j := by
    dsimp [d]
    rw [show (j+1)*(j+2)=2+j*(j+3) by ring, Nat.gcd_add_mul_left_left]
  change ((j:ℚ)/((j+1)*(j+2))).den * Nat.gcd 2 j = d
  rw [hq, Rat.den_mkRat, if_neg hd, Int.natAbs_natCast, ← hg]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem a_even_factor (m : ℕ) (hm : 2 ≤ m) :
    (a045896 (m-2):ℚ)/a160467 m = (m:ℚ)*((m:ℚ)-1)/2^(m.factorization 2) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel, a160467, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add]
  have hh : (a045896 j:ℚ)*(Nat.gcd 2 j:ℚ)=((j:ℚ)+1)*(j+2) := by exact_mod_cast a_den_gcd j
  by_cases he : 2 ∣ j
  · have hg := Nat.gcd_eq_left he
    have hv := Nat.prime_two.factorization_pos_of_dvd (n:=j+2) (by omega) (by omega)
    have heq : (j+2).factorization 2 = ((j+2).factorization 2-1)+1 := by omega
    rw [hg] at hh
    rw [show (2:ℚ)^((j+2).factorization 2)=2^((j+2).factorization 2-1)*2 by
      conv_lhs => rw [heq,pow_succ]]
    field_simp
    push_cast at hh
    linear_combination hh
  · have hg : Nat.gcd 2 j = 1 := (Nat.coprime_two_left.mpr (by exact ⟨j/2,by omega⟩)).gcd_eq_one
    have hv : (j+2).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    simp [hv,hg] at hh ⊢
    linarith

end OMA.S_oeis_a160466

namespace OMA.S_oeis_a160466

theorem ratio_step (heven : ∀ m : ℕ, 2 ≤ m → (a045896 (m-2):ℚ)/a160467 m =
    (m:ℚ)*((m:ℚ)-1)/2^(m.factorization 2)) (n : ℕ) (hn : 3≤n) :
    sf n*(2*2^v₂ n)=q n*(n:ℚ)*((n:ℚ)-2) := by
  obtain ⟨m,hm⟩ : ∃ m, n=2*m ∨ n=2*m+1 := ⟨n/2,by omega⟩
  rcases hm with rfl|rfl
  · have hb : 2 ≤ m := by omega
    have hj : ¬jump (2*m-1) := by
      intro h; obtain ⟨a,ha⟩ := (jump_log (by omega) h).2; omega
    have hd : v₂ (2*m) = 1+m.factorization 2 := by
      rw [v₂,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,Nat.prime_two.factorization_self]
    rw [sf,if_pos (by omega),show 2*m/2=m by omega,heven m hb,q_branch hn,if_neg hj,hd,pow_add]
    push_cast; field_simp
  · have hm : 0 < m := by omega
    have hd : v₂ (2*m+1)=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    rw [sf,if_neg (by omega),show (2*m+1)/2=m by omega,hd,q_branch hn,
      show 2*m+1-1=2*m by omega,if_congr (jump_double hm) rfl rfl]
    unfold a043529 a000466
    rw [show m-1+1=m by omega]
    by_cases h : jump m
    · change m=2^(Nat.log 2 m) at h
      rw [if_pos h,if_pos (show jump m from h)]; push_cast; ring
    · change m≠2^(Nat.log 2 m) at h
      rw [if_neg h,if_neg (show ¬jump m from h)]; push_cast; ring

theorem ff_times_den (heven : ∀ m : ℕ, 2 ≤ m → (a045896 (m-2):ℚ)/a160467 m =
    (m:ℚ)*((m:ℚ)-1)/2^(m.factorization 2)) (n : ℕ) (hn : 2≤n) :
    ff n*2^exponent n=rowMultiplier n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [ff,rowMultiplier,scale,Nat.log,Nat.factorial,show exponent 2=0 by decide +kernel]
  | succ n hn ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hr := ratio_step heven (j+3) (by omega)
    have hs := q_scale (n:=j+3) (by omega)
    rw [show j+3-1=j+2 by omega] at hs
    have mulstep : rowMultiplier (j+3)=q (j+3)*((j:ℚ)+3)*((j:ℚ)+1)*rowMultiplier (j+2) := by
      simp only [rowMultiplier,show j+3-2=j+1 by omega,show j+2-2=j by omega,
        Nat.factorial_succ (j+2),Nat.factorial_succ j,Nat.cast_mul,Nat.cast_succ,←hs]; ring
    have eh := exponent_step (j+2) hn
    change ff (j+3)*2^exponent (j+3)=_
    rw [ff,eh,pow_add,pow_add,mulstep,←ih]
    push_cast at hr
    linear_combination (norm := ring) (ff (j+2)*2^exponent (j+2))*hr

theorem complete_factors (heven : ∀ m : ℕ, 2 ≤ m → (a045896 (m-2):ℚ)/a160467 m =
    (m:ℚ)*((m:ℚ)-1)/2^(m.factorization 2)) (n : ℕ) (hn : 2≤n) :
    rows n = -(a119951 (n-1):ℚ)*ff n := by
  have r := Rat.num_div_den (partialCat (n-1))
  have eq : (a119951 (n-1):ℚ) = partialCat (n-1)*2^exponent n := by
    rw [partial_den n hn] at r
    unfold a119951
    push_cast at r
    exact (div_eq_iff (by positivity)).mp r
  rw [row_closed (fun _ h => q_scale h) n hn,←ff_times_den heven n hn,eq]; ring

end OMA.S_oeis_a160466

open OMA.S_oeis_a160466 in
theorem OMA.solution : type_of% @OMA.S_oeis_a160466.main := complete_factors a_even_factor
