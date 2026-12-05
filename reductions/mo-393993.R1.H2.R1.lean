import OMAReductions.R_mo_393993_R1

-- Reduction mo-393993.R1.H2.R1 of step mo-393993.R1.H2
-- Credit: @git-xuan

namespace OMA.R_mo_393993_R1_H2_R1

open Finset

/- A fixed leading coefficient and offset give a period dividing four in the
   exponent of five, at every fixed decimal precision. The block factorization
   uses corrected_scale and corrected_factorial_separate of the parent. -/
private lemma full_power {k : ℕ} {x : ZMod (5^k)} (hx : IsUnit x) {b : ℕ}
    (hb : (5^k).totient ∣ b) : x^b = 1 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨z,hz⟩ := hb
  rw [hz, pow_mul, ← Units.val_pow_eq_pow_val, ← ZMod.card_units_eq_totient (5^k),
    pow_card_eq_one, Units.val_one, one_pow]

private theorem repeated_product {R : Type*} [CommMonoid R] (f : ℕ → R) (D : ℕ)
    (hf : ∀ c i, f (D*c+i) = f i) (c : ℕ) :
    (∏ i ∈ range (D*c), f i) = (∏ i ∈ range D, f i)^c := by
  induction c with
  | zero => simp
  | succ c ih => simp [Nat.mul_succ, prod_range_add, hf, ih, pow_succ]

/-- For a fixed leading block a, the strip-corrected factorial recurrence
modulo 5^k repeats after four exponent increments once j is at least 2k. -/
private theorem four_increments {k a j : ℕ} (hk : 0 < k) (hj : 2*k ≤ j)
    (F : ℕ → ZMod (5^k)) (B I : ZMod (5^k)) (hB : IsUnit B) (hI : IsUnit I)
    (step : ∀ r, k ≤ r → F (r+1) = F r * B^(a*5^(r-k)) * I^(a*5^r)) :
    F (j+4) = F j := by
  let M := B^(a*5^(j-k)) * I^(a*5^j)
  have phi (c : ℕ) (hc : k ≤ c) : (5^k).totient ∣ (a*5^c)*4 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
    refine ⟨a*5^(c-v),?_⟩
    have he : 5^v * 5^(c-v) = (5:ℕ)^c := by rw [←pow_add, Nat.add_sub_of_le (by omega)]
    calc
      _ = a*(5^v*5^(c-v))*4 := by rw [he]
      _ = _ := by ring
  have M4 : M^4 = 1 := by
    simp only [M, mul_pow, ←pow_mul, full_power hB (phi (j-k) (by omega)),
      full_power hI (phi j (by omega)), one_mul]
  have next (s : ℕ) : F (j+s+1) = F (j+s) * M^(5^s) := by
    rw [step _ (by omega), show j+s-k=(j-k)+s by omega, pow_add 5 (j-k) s, pow_add 5 j s]
    simp only [M, mul_pow, ←pow_mul, mul_assoc]
  have h0 : F (j+1) = F j*M := by simpa using next 0
  have h1 : F (j+2) = F (j+1)*M^5 := by simpa using next 1
  have h2 : F (j+3) = F (j+2)*M^25 := by simpa using next 2
  have h3 : F (j+4) = F (j+3)*M^125 := by simpa using next 3
  calc
    F (j+4) = F j*M^156 := by rw [h3,h2,h1,h0]; ring
    _ = F j := by rw [show (156:ℕ)=4*39 by decide,pow_mul,M4,one_pow,mul_one]

private theorem scale_four {k a j : ℕ} (hk : 0 < k) (hj : 2*k ≤ j) :
    (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^(j+4)) = (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^j) := by
  let W (i : ℕ) : ZMod (5^k) :=
    (5*(i : ZMod (5^k))+1)*(5*(i : ZMod (5^k))+2)*
      (5*(i : ZMod (5^k))+3)*(5*(i : ZMod (5^k))+4)
  let B := ∏ i ∈ range (5^k), W i
  have periodic (c i : ℕ) : W (5^k*c+i) = W i := by
    dsimp only [W]
    push_cast
    have h : (5 : ZMod (5^k))^k = 0 := by exact_mod_cast ZMod.natCast_self (5^k)
    simp [h]
  have unitW (i : ℕ) : IsUnit (W i) := by
    have unit (z : ℕ) (h : ¬5 ∣ 5*i+z) : IsUnit ((5*i+z : ℕ) : ZMod (5^k)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.pow_right _)
    simpa [W] using ((((unit 1 (by omega)).mul (unit 2 (by omega))).mul (unit 3 (by omega))).mul (unit 4 (by omega)))
  apply four_increments (a := a) hk hj (fun r => (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^r)) B
    (2 : ZMod (5^k))⁻¹ (IsUnit.prod_iff.mpr (fun i _ => unitW i)) (Fact393.inv_two_unit k)
  intro r hr
  rw [show a*5^(r+1)=5*(a*5^r) by ring]
  have eqn := Fact393.corrected_scale k (a*5^r)
  change (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (5*(a*5^r)) = (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^r) * (∏ i ∈ range (a*5^r), W i) *
    (2 : ZMod (5^k))⁻¹^(a*5^r) at eqn
  rw [eqn]
  congr 2
  have he : 5^k*5^(r-k) = (5 : ℕ)^r := by rw [←pow_add, Nat.add_sub_of_le hr]
  have hs : a*5^r = 5^k*(a*5^(r-k)) := by rw [←he]; ring
  simpa only [←hs, B] using repeated_product W (5^k) periodic (a*5^(r-k))

/-- The suffix of a factorial is periodic in the exponent even with an
arbitrary fixed leading coefficient and a nonnegative bounded offset. -/
private theorem shift_four {k a j e b : ℕ} (hk : 0 < k) (hj : 2*k ≤ j)
    (offset : b ≤ 5^e) (gap : k+e ≤ j) :
    (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^(j+4)+b) = (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^j+b) := by
  have separate (s : ℕ) (hs : k+e ≤ s) :
      (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^s+b) = (fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k (a*5^s)*(fun (k n : ℕ) => ((n.factorial / 5^(padicValNat 5 n.factorial) : ℕ) : ZMod (5^k)) * (2 : ZMod (5^k))⁻¹ ^ padicValNat 5 n.factorial) k b := by
    apply Fact393.corrected_factorial_separate hk offset
    exact (pow_dvd_pow 5 hs).trans (dvd_mul_left _ _)
  rw [separate (j+4) (by omega), separate j gap, scale_four hk hj]

private theorem decimal_shift_four {k a j e b : ℕ} (hk : 0 < k) (hj : 2*k ≤ j)
    (offset : b ≤ 5^e) (gap : k+e ≤ j) (large : 4*(k+1) ≤ a*5^j+b) :
    let stripped (n : ℕ) := n.factorial / 10^(padicValNat 10 n.factorial)
    stripped (a*5^(j+4)+b) % 10^k = stripped (a*5^j+b) % 10^k := by
  intro stripped
  have h := shift_four (a:=a) hk hj offset gap
  simp only [Fact393.corrected_factorial_eq] at h
  have h5 : stripped (a*5^(j+4)+b) ≡ stripped (a*5^j+b) [MOD 5^k] :=
    (ZMod.natCast_eq_natCast_iff ..).mp h
  have bigger : a*5^j+b ≤ a*5^(j+4)+b :=
    Nat.add_le_add_right (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) (by omega))) b
  have h2 : stripped (a*5^(j+4)+b) ≡ stripped (a*5^j+b) [MOD 2^k] :=
    (Nat.modEq_zero_iff_dvd.mpr (Fact393.stripped_divisible (large.trans bigger))).trans
      (Nat.modEq_zero_iff_dvd.mpr (Fact393.stripped_divisible large)).symm
  have hh := (Nat.modEq_and_modEq_iff_modEq_mul ((show Nat.Coprime 2 5 by decide).pow k k)).mp ⟨h2,h5⟩
  rwa [←mul_pow, show 2*5=10 by decide] at hh

private theorem digit_in_take {x q d : ℕ} (hd : d < q) (positive : 0 < x/10^d)
    (digit : x/10^d%10=0) : 0 ∈ (Nat.digits 10 x).take q := by
  induction d generalizing x q with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      simp only [pow_zero, Nat.div_one] at positive digit
      rw [Nat.digits_eq_cons_digits_div (by decide) positive.ne']
      simp [digit]
  | succ d ih =>
    cases q with
    | zero => omega
    | succ q =>
      have hx : x ≠ 0 := by rintro rfl; simp at positive
      rw [Nat.digits_eq_cons_digits_div (by decide) hx, List.take_succ_cons]
      apply List.mem_cons_of_mem
      apply ih (by omega)
      · simpa only [Nat.div_div_eq_div_mul, pow_succ'] using positive
      · simpa only [Nat.div_div_eq_div_mul, pow_succ'] using digit

private theorem finite_exponent {α : Type*} (F : ℕ → α) {start limit : ℕ}
    (bounds : start ≤ limit) (step : ∀ j, limit ≤ j → F (j+4) = F j)
    {j : ℕ} (hj : start ≤ j) : ∃ r, start ≤ r ∧ r < limit+4 ∧ F j = F r := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j < limit+4
    · exact ⟨j,hj,small,rfl⟩
    obtain ⟨r,hr,upper,eq⟩ := ih (j-4) (by omega) (by omega)
    exact ⟨r,hr,upper,(show F j = F (j-4) by simpa [Nat.sub_add_cancel (show 4 ≤ j by omega)] using step (j-4) (by omega)).trans eq⟩


private theorem suffix_in_family {j b : ℕ} (hj : 12 ≤ j) (hb' : b ≤ 100000)
    (table : ∀ r : ℕ, 12 ≤ r → r < 340 →
      let m := 5^r+b
      let tail := (m.factorial / 10^(padicValNat 10 m.factorial)) % 10^168
      ∃ d : ℕ, d < 168 ∧ tail / 10^d % 10 = 0) :
    let n := 5^j+b
    let X := n.factorial / 10^(padicValNat 10 n.factorial)
    0 ∈ (Nat.digits 10 X).take (32*(Nat.log 10 n+1)) := by
  intro n X
  let F (s : ℕ) := (5^s+b).factorial / 10^(padicValNat 10 (5^s+b).factorial) % 10^168
  have periodic (s : ℕ) (hs : 336 ≤ s) : F (s+4) = F s := by
    have sn : (5:ℕ)^5 ≤ 5^s := Nat.pow_le_pow_right (by decide) (by omega)
    have h := decimal_shift_four (k:=168) (a:=1) (j:=s) (e:=8) (b:=b)
      (by decide) (by omega) (by norm_num; omega) (by omega) (by norm_num at sn ⊢; omega)
    simpa only [F,one_mul] using h
  obtain ⟨r,hr,upper,feq⟩ := finite_exponent F (start:=12) (limit:=336) (by decide) periodic hj
  obtain ⟨d,hd,hzero⟩ := table r hr upper
  change F r / 10^d % 10 = 0 at hzero
  change X % 10^168 = F r at feq
  have hn : 100000000 < n := by
    have h : (5:ℕ)^12 ≤ 5^j := Nat.pow_le_pow_right (by decide) hj
    change 100000000 < 5^j+b
    norm_num at h
    omega
  have logn : 8 ≤ Nat.log 10 n := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hx : 100^d ≤ X := (Fact393.stripped_size (n:=n) (m:=d) (by omega)).2
  have den : 10^d ≤ X := (Nat.pow_le_pow_left (by decide : 10≤100) d).trans hx
  apply digit_in_take (d:=d) (by omega) (Nat.div_pos den (by positivity))
  have dv := pow_dvd_pow 10 (show d+1 ≤ 168 by omega)
  rw [←Nat.mod_mul_right_div_self,←pow_succ,←Nat.mod_mod_of_dvd X dv,feq,
    pow_succ,Nat.mod_mul_right_div_self,hzero]

/-- Finite modular witnesses in 328 exponent rows. -/
def H1 : Prop :=
  ∀ r b : ℕ, 12 ≤ r → r < 340 → 1 ≤ b → b ≤ 100000 →
    let n := 5^r+b
    let tail := (n.factorial / 10^(padicValNat 10 n.factorial)) % 10^168
    ∃ d : ℕ, d < 168 ∧ tail / 10^d % 10 = 0

/-- Outside the translated powers, only an integer leading block is needed. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000000 < n → (∀ j : ℕ, n ≠ 5^j) →
    (∀ j b : ℕ, 12 ≤ j → 1 ≤ b → b ≤ 100000 → n ≠ 5^j+b) →
    let q := 32*(Nat.log 10 n+1)
    0 ∉ (Nat.digits 10 (n.factorial/10^padicValNat 10 n.factorial)).take q →
    ∃ w e : ℕ, 0 < w ∧ (Nat.digits 10 w).length ≤ q ∧ ¬10 ∣ w ∧
      0 ∈ Nat.digits 10 w ∧ n.factorial/10^e = w

theorem main : H1 → H2 → OMA.R_mo_393993_R1.H2 := by
  intro table outside n hn pure
  dsimp only
  intro suffix
  have avoid (j b : ℕ) (hj : 12 ≤ j) (hb : 1 ≤ b) (hb' : b ≤ 100000) : n ≠ 5^j+b := by
    rintro rfl
    exact suffix (suffix_in_family hj hb' (fun r hr upper => table r b hr upper hb hb'))
  obtain ⟨w,e,hw,size,unit,digit,he⟩ := outside n hn pure avoid suffix
  refine ⟨w,e,hw,size,unit,digit,?_,?_⟩
  all_goals rw [Fact393.sum_decimal_logs]
  · have lower : w*10^e ≤ n.factorial := by rw [←he]; exact Nat.div_mul_le_self _ _
    have h := Real.logb_le_logb_of_le (b:=10) (by norm_num)
      (show 0 < (w:ℝ)*(10:ℝ)^e by positivity)
      (show (w:ℝ)*(10:ℝ)^e ≤ (n.factorial:ℝ) by exact_mod_cast lower)
    simpa only [Real.logb_mul (by positivity : (w:ℝ)≠0) (by positivity : (10:ℝ)^e≠0),
      Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<10),mul_one] using h
  · have upper : n.factorial < (w+1)*10^e := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    have h := Real.logb_lt_logb (b:=10) (by norm_num) (by positivity : 0<(n.factorial:ℝ))
      (show (n.factorial:ℝ) < ((w:ℝ)+1)*(10:ℝ)^e by exact_mod_cast upper)
    simpa only [Real.logb_mul (by positivity : (w:ℝ)+1≠0) (by positivity : (10:ℝ)^e≠0),
      Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ)<10),mul_one] using h

end OMA.R_mo_393993_R1_H2_R1
