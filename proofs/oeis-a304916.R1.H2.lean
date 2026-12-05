import OMAReductions.R_oeis_a304916_R1

namespace P156

theorem two_carries_sq_dvd (n p : ℕ) (hp : p.Prime)
    (h1 : p ≤ 2 * (n % p)) (h2 : p ^ 2 ≤ 2 * (n % p ^ 2)) :
    p ^ 2 ∣ n.centralBinom := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).2
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (b := Nat.log p (n + n) + 3) (by omega)]
  have hsub : ({1, 2} : Finset ℕ) ⊆
      (Finset.Ico 1 (Nat.log p (n + n) + 3)).filter
        (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_Ico, pow_one]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hc := Finset.card_le_card hsub
  simpa using hc

theorem div_eq_left_of_interval (n L U m : ℕ)
    (hLn : L ≤ n) (hnU : n ≤ U) (hdiv : L / m = U / m) :
    n / m = L / m := by
  apply le_antisymm
  · exact (Nat.div_le_div_right hnU).trans hdiv.ge
  · exact Nat.div_le_div_right hLn

theorem mod_le_of_interval (n L U m : ℕ)
    (hLn : L ≤ n) (hnU : n ≤ U) (hdiv : L / m = U / m) :
    L % m ≤ n % m := by
  have hquot := div_eq_left_of_interval n L U m hLn hnU hdiv
  rw [Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div, hquot]
  exact Nat.sub_le_sub_right hLn _

theorem prime_on_interval (n L U p : ℕ)
    (hLn : L ≤ n) (hnU : n ≤ U) (hp : p.Prime)
    (hdiv : L / p = U / p) (hdivsq : L / p ^ 2 = U / p ^ 2)
    (hcarry : p ≤ 2 * (L % p)) (hcarrysq : p ^ 2 ≤ 2 * (L % p ^ 2))
    (hU : U ≤ 5 * p ^ 2) :
    ∃ q : ℕ, q.Prime ∧ n ≤ 5 * q ^ 2 ∧ q ^ 2 ∣ n.centralBinom := by
  refine ⟨p, hp, hnU.trans hU, two_carries_sq_dvd n p hp ?_ ?_⟩
  · exact hcarry.trans (Nat.mul_le_mul_left 2 (mod_le_of_interval n L U p hLn hnU hdiv))
  · exact hcarrysq.trans
      (Nat.mul_le_mul_left 2 (mod_le_of_interval n L U (p ^ 2) hLn hnU hdivsq))

end P156


namespace P156

/-- A quotient-remainder decomposition identifies the remainder. -/
lemma mod_of_decomposition (n d a b : ℕ) (heq : n = a * d + b) (hb : b < d) :
    n % d = b := by
  rw [heq, Nat.add_mod, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt hb]

/-- Arithmetic bounds for the three-prime interval of Granville--Ramaré. -/
lemma triplet_bounds (m n q : ℕ) (hm : 5 ≤ m) (hq : q + 1 = 12 * m)
    (hlo : 96 * m ^ 2 ≤ n + 2 * m) (hhi : n + 2 ≤ 108 * m ^ 2 + 3 * m) :
    0 < q ∧ 8 * m * q + 6 * m ≤ n ∧ n < (9 * m + 1) * q ∧
    n < q ^ 2 ∧ q ^ 2 ≤ 2 * n ∧
    n < (12 * m + 1) ^ 2 ∧ (12 * m + 1) ^ 2 ≤ 2 * n ∧
    n < 3 * (6 * m + 1) ^ 2 := by
  have hmm : 5 * m ≤ m ^ 2 := by
    nlinarith only [Nat.mul_le_mul_right m hm]
  have hq8 := congrArg (fun x : ℕ => 8 * m * x) hq
  have hq9 := congrArg (fun x : ℕ => (9 * m + 1) * x) hq
  have hq2 := congrArg (fun x : ℕ => x ^ 2) hq
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Two carry positions are simultaneously available for one of the three
numbers `6*m+1`, `12*m-1`, `12*m+1` throughout the indicated interval.
The statement uses `q+1=12*m` to keep natural subtraction explicit. -/
theorem triplet_carries (m n q : ℕ) (hm : 5 ≤ m) (hq : q + 1 = 12 * m)
    (hlo : 96 * m ^ 2 ≤ n + 2 * m) (hhi : n + 2 ≤ 108 * m ^ 2 + 3 * m) :
    ((6 * m + 1 ≤ 2 * (n % (6 * m + 1))) ∧
      (6 * m + 1) ^ 2 ≤ 2 * (n % (6 * m + 1) ^ 2)) ∨
    ((q ≤ 2 * (n % q)) ∧ q ^ 2 ≤ 2 * (n % q ^ 2)) ∨
    ((12 * m + 1 ≤ 2 * (n % (12 * m + 1))) ∧
      (12 * m + 1) ^ 2 ≤ 2 * (n % (12 * m + 1) ^ 2)) := by
  rcases triplet_bounds m n q hm hq hlo hhi with
    ⟨hqpos, hlow, hupp, hnq, hqcarry, hnr, hrcarry, hnp⟩
  let t := n / q
  let u := n % q
  have hnu : n = t * q + u := by
    dsimp [t, u]
    exact by simpa only [Nat.mul_comm] using (Nat.div_add_mod n q).symm
  have hu : u < q := Nat.mod_lt n hqpos
  have htlo : 8 * m ≤ t := by
    apply (Nat.le_div_iff_mul_le hqpos).2
    omega
  have hthi : t ≤ 9 * m := by
    have := (Nat.div_lt_iff_lt_mul hqpos).2 hupp
    dsimp [t]
    omega
  have hqc : q ^ 2 ≤ 2 * (n % q ^ 2) := by
    simpa only [Nat.mod_eq_of_lt hnq] using hqcarry
  have hrc : (12 * m + 1) ^ 2 ≤ 2 * (n % (12 * m + 1) ^ 2) := by
    simpa only [Nat.mod_eq_of_lt hnr] using hrcarry
  by_cases hqu : q ≤ 2 * u
  · exact Or.inr (Or.inl ⟨hqu, hqc⟩)
  have husmall : u < 6 * m := by omega
  have htlo' : 8 * m + 1 ≤ t := by
    by_contra ht
    have he : t = 8 * m := by omega
    rw [he] at hnu
    omega
  by_cases hr : u + (12 * m + 1) < 2 * t
  · have hsub : 2 * t ≤ u + 2 * (12 * m + 1) := by omega
    have hv : u + 2 * (12 * m + 1) - 2 * t < 12 * m + 1 := by omega
    have hvcarry : 12 * m + 1 ≤ 2 * (u + 2 * (12 * m + 1) - 2 * t) := by omega
    have ht2 : 2 ≤ t := by omega
    have hj : t - 2 + 2 = t := Nat.sub_add_cancel ht2
    have hv' := Nat.sub_add_cancel hsub
    have hmul := congrArg (fun x : ℕ => x * (12 * m + 1)) hj
    have hqmul := congrArg (fun x : ℕ => t * x) hq
    have heq : n = (t - 2) * (12 * m + 1) +
        (u + 2 * (12 * m + 1) - 2 * t) := by
      nlinarith only [hnu, hv', hmul, hqmul]
    exact Or.inr (Or.inr ⟨by rw [mod_of_decomposition _ _ _ _ heq hv]; exact hvcarry,
      hrc⟩)
  · have hr' : 2 * t ≤ u + (12 * m + 1) := by omega
    have hsub : 3 * t ≤ u + 4 * (6 * m + 1) := by omega
    have hv : u + 4 * (6 * m + 1) - 3 * t < 6 * m + 1 := by omega
    have hvcarry : 6 * m + 1 ≤ 2 * (u + 4 * (6 * m + 1) - 3 * t) := by omega
    have ht4 : 4 ≤ 2 * t := by omega
    have hj : 2 * t - 4 + 4 = 2 * t := Nat.sub_add_cancel ht4
    have hv' := Nat.sub_add_cancel hsub
    have hmul := congrArg (fun x : ℕ => x * (6 * m + 1)) hj
    have hqmul := congrArg (fun x : ℕ => t * x) hq
    have heq : n = (2 * t - 4) * (6 * m + 1) +
        (u + 4 * (6 * m + 1) - 3 * t) := by
      nlinarith only [hnu, hv', hmul, hqmul]
    have hfirst : 6 * m + 1 ≤ 2 * (n % (6 * m + 1)) := by
      rw [mod_of_decomposition _ _ _ _ heq hv]
      exact hvcarry
    have htl := Nat.mul_le_mul_right (12 * m + 1) htlo'
    have hnlow : 8 * m * (12 * m + 1) ≤ n := by
      nlinarith only [hnu, hr', hqmul, htl]
    have hmm : 5 * m ≤ m ^ 2 := by
      nlinarith only [Nat.mul_le_mul_right m hm]
    have hp5 : 5 * (6 * m + 1) ^ 2 ≤ 2 * n := by
      nlinarith only [hnlow, hmm, hm]
    have hp2 : 2 * (6 * m + 1) ^ 2 ≤ n := by omega
    have hrem : n - 2 * (6 * m + 1) ^ 2 < (6 * m + 1) ^ 2 := by omega
    have hdecomp : n = 2 * ((6 * m + 1) ^ 2) + (n - 2 * (6 * m + 1) ^ 2) := by omega
    have hsecond : (6 * m + 1) ^ 2 ≤ 2 * (n % (6 * m + 1) ^ 2) := by
      rw [mod_of_decomposition _ _ _ _ hdecomp hrem]
      omega
    exact Or.inl ⟨hfirst, hsecond⟩

end P156


namespace P156

/-- A prime triple covers a whole quadratic interval. This is an independent
quotient-remainder proof of the covering proposition used by Granville--Ramaré. -/
theorem prime_triplet_interval (m n : ℕ) (hm : 5 ≤ m)
    (hp : (6 * m + 1).Prime) (hq : (12 * m - 1).Prime)
    (hr : (12 * m + 1).Prime)
    (hlo : 96 * m ^ 2 - 2 * m ≤ n)
    (hhi : n ≤ 108 * m ^ 2 + 3 * m - 2) :
    ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom := by
  have hqeq : 12 * m - 1 + 1 = 12 * m := by omega
  have hhi' : n + 2 ≤ 108 * m ^ 2 + 3 * m := by
    have : 2 ≤ 108 * m ^ 2 + 3 * m := by omega
    omega
  have hlo' : 96 * m ^ 2 ≤ n + 2 * m := by omega
  have hsmall : n ≤ 5 * (6 * m + 1) ^ 2 := by nlinarith only [hhi']
  have hpq : 6 * m + 1 ≤ 12 * m - 1 := by omega
  have hpr : 6 * m + 1 ≤ 12 * m + 1 := by omega
  rcases triplet_carries m n (12 * m - 1) hm hqeq hlo' hhi' with h | h | h
  · exact ⟨_, hp, hsmall, two_carries_sq_dvd n _ hp h.1 h.2⟩
  · refine ⟨_, hq, ?_, two_carries_sq_dvd n _ hq h.1 h.2⟩
    exact hsmall.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hpq 2))
  · refine ⟨_, hr, ?_, two_carries_sq_dvd n _ hr h.1 h.2⟩
    exact hsmall.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hpr 2))

end P156


namespace P156LowTrial

def trialBlock30 (n d : Nat) : Bool :=
  decide (n % (d + 0) ≠ 0) && (decide (n % (d + 4) ≠ 0) && (decide (n % (d + 6) ≠ 0) && (decide (n % (d + 10) ≠ 0) && (decide (n % (d + 12) ≠ 0) && (decide (n % (d + 16) ≠ 0) && (decide (n % (d + 22) ≠ 0) && (decide (n % (d + 24) ≠ 0))))))))

def trialWheel30 (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d => trialBlock30 n d && trialWheel30 n fuel (d + 30)

def primeTrial30 (n : Nat) : Bool :=
  if n ≤ 31 then decide (Nat.Prime n) else
    decide (n % 2 = 1) && decide (n % 3 ≠ 0) && decide (n % 5 ≠ 0) &&
      trialWheel30 n (Nat.sqrt n / 30 + 1) 7

end P156LowTrial


namespace P156LowTrial

theorem trialBlock30_sound (n d : ℕ) (h : trialBlock30 n d = true) :
    ∀ r ∈ [0, 4, 6, 10, 12, 16, 22, 24], ¬(d + r) ∣ n := by
  simp only [trialBlock30, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h4, h6, h10, h12, h16, h22, h24⟩ := h
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h0
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h4
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h6
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h10
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h12
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h16
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h22
  · exact mt Nat.dvd_iff_mod_eq_zero.mp h24

theorem trialWheel30_sound (n fuel d : ℕ) (h : trialWheel30 n fuel d = true) :
    ∀ j < fuel, ∀ r ∈ [0, 4, 6, 10, 12, 16, 22, 24], ¬(d + 30 * j + r) ∣ n := by
  induction fuel generalizing d with
  | zero => simp
  | succ fuel ih =>
    have hh : trialBlock30 n d = true ∧ trialWheel30 n fuel (d + 30) = true := by
      simpa only [trialWheel30, Bool.and_eq_true] using h
    obtain ⟨hblock, htail⟩ := hh
    intro j hj r hr
    cases j with
    | zero => simpa only [Nat.mul_zero, Nat.add_zero] using trialBlock30_sound n d hblock r hr
    | succ j =>
      have hh := ih (d + 30) htail j (by omega) r hr
      have heq : d + 30 * (j + 1) + r = d + 30 + 30 * j + r := by omega
      rw [heq]
      exact hh

theorem primeTrial30_sound (n : ℕ) (h : primeTrial30 n = true) : n.Prime := by
  by_cases hn31 : n ≤ 31
  · simpa only [primeTrial30, hn31, ↓reduceIte, decide_eq_true_eq] using h
  simp only [primeTrial30, hn31, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2, h3⟩, h5⟩, htrial⟩ := h
  by_contra hprime
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hprime
  have hple : p ≤ Nat.sqrt n := Nat.le_sqrt'.2 hpsq
  have hp2 : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with hp0 | hp1
    · have hh := (Nat.dvd_iff_mod_eq_zero.mpr hp0).trans hd
      have := Nat.dvd_iff_mod_eq_zero.mp hh
      omega
    · exact hp1
  have hp3 : p % 3 ≠ 0 := by
    intro hh
    exact h3 (Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_iff_mod_eq_zero.mpr hh).trans hd))
  have hp5 : p % 5 ≠ 0 := by
    intro hh
    exact h5 (Nat.dvd_iff_mod_eq_zero.mp ((Nat.dvd_iff_mod_eq_zero.mpr hh).trans hd))
  have hpne3 : p ≠ 3 := by intro hh; exact hp3 (by rw [hh])
  have hpne5 : p ≠ 5 := by intro hh; exact hp5 (by rw [hh])
  have hp7 : 7 ≤ p := by have := hp.two_le; omega
  have hr2 : (p % 30) % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 30)] using hp2
  have hr3 : (p % 30) % 3 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 30)] using hp3
  have hr5 : (p % 30) % 5 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)] using hp5
  have hrem : p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
      p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
    have hc : ∀ r : Fin 30, r.val % 2 = 1 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 →
        r.val = 1 ∨ r.val = 7 ∨ r.val = 11 ∨ r.val = 13 ∨
        r.val = 17 ∨ r.val = 19 ∨ r.val = 23 ∨ r.val = 29 := by decide +kernel
    exact hc ⟨p % 30, Nat.mod_lt _ (by decide)⟩ hr2 hr3 hr5
  have hrepr : ∃ j r, j < Nat.sqrt n / 30 + 1 ∧
      r ∈ [0, 4, 6, 10, 12, 16, 22, 24] ∧ 7 + 30 * j + r = p := by
    rcases hrem with h1 | h7 | h11 | h13 | h17 | h19 | h23 | h29
    · exact ⟨p / 30 - 1, 24, by omega, by simp, by omega⟩
    · exact ⟨p / 30, 0, by omega, by simp, by omega⟩
    · exact ⟨p / 30, 4, by omega, by simp, by omega⟩
    · exact ⟨p / 30, 6, by omega, by simp, by omega⟩
    · exact ⟨p / 30, 10, by omega, by simp, by omega⟩
    · exact ⟨p / 30, 12, by omega, by simp, by omega⟩
    · exact ⟨p / 30, 16, by omega, by simp, by omega⟩
    · exact ⟨p / 30, 22, by omega, by simp, by omega⟩
  obtain ⟨j, r, hj, hr, hpr⟩ := hrepr
  apply trialWheel30_sound n _ 7 htrial j hj r hr
  rwa [hpr]

theorem all_prime_of_all_true30 {xs : List ℕ} (h : xs.all primeTrial30 = true) :
    ∀ p ∈ xs, p.Prime := by
  intro p hp
  exact primeTrial30_sound p (List.all_eq_true.mp h p hp)

end P156LowTrial


namespace P156Packed

def get (width data index : Nat) : Nat :=
  (data >>> (width*index)) &&& ((1 <<< width)-1)

def singleEnd (L p : Nat) : Nat :=
  min (min (L+p-1-L%p) (L+p^2-1-L%(p^2))) (5*p^2)

def lowCheck (primeData tripleData : Nat) (L H : Nat) : Nat → Nat → Bool
  | 0, _ => decide (H < L)
  | count+1, data =>
      let x := data &&& 4095
      let rest := data >>> 12
      if x < 2589 then
        let p := get 16 primeData x
        let a := L%p
        let b := L%(p^2)
        let U := min H (min (min (L+p-1-a) (L+p^2-1-b)) (5*p^2))
        decide (L ≤ H ∧ L ≤ 5*p^2 ∧ p ≤ 2*a ∧ p^2 ≤ 2*b) &&
          lowCheck primeData tripleData (U+1) H count rest
      else
        let i := x-2589
        let m := get 27 tripleData i
        let U := min H (108*m^2+3*m-2)
        decide (i < 233 ∧ L ≤ H ∧ 5 ≤ m ∧ 96*m^2-2*m ≤ L ∧ L ≤ 108*m^2+3*m-2) &&
          lowCheck primeData tripleData (U+1) H count rest


def allPacked (test : Nat → Bool) (width : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | count+1, data =>
      test (get width data 0) && allPacked test width count (data >>> width)

theorem get_shift (width data i : Nat) :
    get width (data >>> width) i = get width data (i+1) := by
  simp only [get, Nat.mul_add, Nat.mul_one, ← Nat.shiftRight_add]
  rw [Nat.add_comm width (width*i)]

theorem allPacked_sound (test : Nat → Bool) (width count data : Nat)
    (h : allPacked test width count data = true) :
    ∀ i < count, test (get width data i) = true := by
  induction count generalizing data with
  | zero => intro i hi; omega
  | succ count ih =>
      have hh : test (get width data 0) = true ∧ allPacked test width count (data >>> width) = true := by
        simpa only [allPacked, Bool.and_eq_true] using h
      intro i hi
      cases i with
      | zero => exact hh.1
      | succ i =>
          have hv := ih (data >>> width) hh.2 i (by omega)
          simpa only [get_shift, Nat.succ_eq_add_one] using hv

theorem get_lt (width data i : Nat) : get width data i < 2^width := by
  simp only [get, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem interval_div_constant (L U p : Nat) (hp : 0 < p)
    (hLU : L ≤ U) (hU : U ≤ L+p-1-L%p) : L/p = U/p := by
  symm
  apply (Nat.div_eq_iff hp).2
  have he := Nat.mod_add_div L p
  rw [Nat.mul_comm p (L/p)] at he
  have hm := Nat.mod_lt L hp
  constructor <;> omega

theorem singleEnd_spec (L H p : Nat) (hp : 0 < p)
    (hLH : L ≤ H) (hL5 : L ≤ 5*p^2) :
    L ≤ min H (singleEnd L p) ∧
    L/p = min H (singleEnd L p)/p ∧
    L/p^2 = min H (singleEnd L p)/p^2 ∧
    min H (singleEnd L p) ≤ 5*p^2 := by
  have hp2 : 0 < p^2 := pow_pos hp 2
  have hm := Nat.mod_lt L hp
  have hm2 := Nat.mod_lt L hp2
  have ha : L ≤ L+p-1-L%p := by omega
  have hb : L ≤ L+p^2-1-L%(p^2) := by omega
  have hLU : L ≤ min H (singleEnd L p) :=
    le_min hLH (le_min (le_min ha hb) hL5)
  have hUp : min H (singleEnd L p) ≤ L+p-1-L%p :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hUp2 : min H (singleEnd L p) ≤ L+p^2-1-L%(p^2) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  exact ⟨hLU, interval_div_constant L _ p hp hLU hUp,
    interval_div_constant L _ (p^2) hp2 hLU hUp2,
    (min_le_right _ _).trans (min_le_right _ _)⟩

def TriplePrime (m : Nat) : Prop :=
  (6*m+1).Prime ∧ (12*m-1).Prime ∧ (12*m+1).Prime

theorem lowCheck_sound (primeData tripleData L H count data : Nat)
    (hp : ∀ i < 2589, (get 16 primeData i).Prime)
    (ht : ∀ i < 233, TriplePrime (get 27 tripleData i))
    (h : lowCheck primeData tripleData L H count data = true) :
    ∀ n, L ≤ n → n ≤ H →
      ∃ p : Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction count generalizing L data with
  | zero =>
      simp only [lowCheck, decide_eq_true_eq] at h
      intro n hLn hnH
      omega
  | succ count ih =>
      unfold lowCheck at h
      dsimp only at h
      split at h
      · rename_i hidx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hLH, hL5, hc1, hc2⟩, htail⟩ := h
        let p := get 16 primeData (data &&& 4095)
        let U := min H (singleEnd L p)
        have hprime : p.Prime := hp _ hidx
        obtain ⟨hLU, hdiv, hdiv2, hU5⟩ := singleEnd_spec L H p hprime.pos hLH hL5
        intro n hLn hnH
        by_cases hnU : n ≤ U
        · exact P156.prime_on_interval n L U p hLn hnU hprime hdiv hdiv2 hc1 hc2 hU5
        · exact ih (U+1) (data >>> 12) htail n (by omega) hnH
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hidx, hLH, hm, hlo, hhi⟩, htail⟩ := h
        let m := get 27 tripleData ((data &&& 4095)-2589)
        let U := min H (108*m^2+3*m-2)
        obtain ⟨hp0,hq0,hr0⟩ := ht _ hidx
        intro n hLn hnH
        by_cases hnU : n ≤ U
        · apply P156.prime_triplet_interval m n hm hp0 hq0 hr0 (hlo.trans hLn)
          exact hnU.trans (min_le_right _ _)
        · exact ih (U+1) (data >>> 12) htail n (by omega) hnH


structure LowBlock where
  lo : Nat
  hi : Nat
  count : Nat
  data : Nat

def coverCheck (primeData tripleData H : Nat) : Nat → List LowBlock → Bool
  | L, [] => decide (H < L)
  | L, ⟨lo,hi,c,d⟩::rest =>
      decide (lo ≤ L ∧ L ≤ hi) && lowCheck primeData tripleData lo hi c d &&
        coverCheck primeData tripleData H (hi+1) rest

theorem coverCheck_sound (primeData tripleData H L : Nat) (blocks : List LowBlock)
    (hp : ∀ i < 2589, (get 16 primeData i).Prime)
    (ht : ∀ i < 233, TriplePrime (get 27 tripleData i))
    (h : coverCheck primeData tripleData H L blocks = true) :
    ∀ n, L ≤ n → n ≤ H →
      ∃ p : Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction blocks generalizing L with
  | nil =>
      simp only [coverCheck, decide_eq_true_eq] at h
      intro n hLn hnH
      omega
  | cons b bs ih =>
      rcases b with ⟨lo,hi,c,d⟩
      simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hlo,hhi⟩, hblock⟩, hrest⟩ := h
      intro n hLn hnH
      by_cases hnhi : n ≤ hi
      · exact lowCheck_sound primeData tripleData lo hi c d hp ht hblock n
          (hlo.trans hLn) hnhi
      · exact ih (hi+1) hrest n (by omega) hnH

end P156Packed

namespace P156Packed

def primeData : Nat := 0xd58bd55fd549d537d535d531d523d513d50dd50bd4f9d4f5d4e7d4e3d4e1d4ddd4c5d4b1d4abd4a5d495d493d48dd489d483d481d469d463d45fd459d44bd43bd433d42fd427d415d40fd405d3fdd3ebd3c9d3b1d3a5d397d393d387d37bd375d369d355d34bd343d32bd321d315d2fdd2fbd2f1d2e9d2e3d2c7d2bfd2b3d2a7d2a3d29dd28bd289d283d27fd279d265d261d259d247d23bd235d21fd217d211d20dd1ffd1e3d1d7d1d5d1c3d1bdd1b1d199d195d187d181d17dd177d171d16bd169d15dd159d157d141d12fd12dd117d103d0ffd0e7d0cdd0c1d0bdd0abd0a3d09fd099d085d081d06fd069d04fd04bd03dd033d021d01fd015d013cff7cff1cfefcfd1cfcdcfc5cfb5cfb3cfa9cf9dcf9bcf89cf7dcf79cf6dcf65cf61cf5fcf55cf4dcf3bcf37cf19cf0bcf07cef5ceedcee7cee3ceddced7cec9ceb7cea7cea5ce99ce93ce8fce7dce7bce65ce51ce4dce47ce2fce21ce15ce0bcdfdcdf7cdf1cde7cde5cdd9cdd3cdc1cdbbcd9fcd97cd93cd81cd67cd63cd5bcd57cd51cd49cd3fcd3dcd31cd25cd1fcd15cd09cce9cce5ccd1cca7cca3cc9bcc91cc8bcc89cc61cc59cc4dcc43cc41cc2bcc23cc1dcc19cc0dcbffcbe9cbddcbd7cbd5cbd1cbc3cbb9cbb3cb9fcb99cb71cb65cb63cb59cb53cb35cb17cb09cb05cb03caedcae5cad9cac9cac3cabbcab5ca9fca9dca93ca8dca7fca75ca73ca69ca5bca55ca4bca39ca37ca25ca09ca07ca01c9ebc9e3c9dfc9d9c9cbc9b5c9afc997c98fc989c979c96bc95fc953c941c93dc91fc919c911c905c8f9c8efc8edc8e7c8e3c8dbc8cfc8b7c8a1c895c893c88fc88dc881c857c853c83fc839c829c81dc803c7fdc7bbc775c773c739c707c6b9c6b3c6a9c6a1c697c623c5fbc5dbc5c3c5a7c575c4f1c499a5dda5d9a5c5a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2d7a2d1a2bba2b3a2afa2a9a29ba295a291a28ba289a283a27da279a26ba24da247a231a22fa229a223a213a207a1fba1b7a1ada1aba1a5a18da187a17da175a11ba111a105a0f3a0e5a0dfa0dba0c9a0bda0b7a0b5a099a079a075a061a033a00d9fe59fc19fb39f919f7d9f779f439f3b9f379efb9ebf9ea19e8f9e819e6f9dc39da59d5b9c659b939b358b218b138af58ad78ad18ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d637d537d3f7d3b7d397d337d1b7d097d037cf77ced7ce57cdb7cd57ca37c8b7c817c737c697c677c497c377c197bef7beb7be97bb37ba97ba17b9b7b717b4f7b3b7b377b1d7b177aed7aa17a7d7a657a277a237a1579f379cd79a379576e036ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f69496947694369296917690d690b690168ff68ef68ed68e168d768d168c568bd68b168996871686b68696863685d6859684d684b6839682d681768116809680367e567df67856781673f671f670366e366b96689667d6673663b6607660165e365a565a164c764755d135cf95ced5cdd5cc95cc35cbf5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b551b550d550754fd54f754eb54e954df54d154c554b3549d5491548f5471546d546b5461545f545554535449543b54375435541954135411540d53f553f353ef53e953db53b953995395538f538753835381534b5347534553415323531d52eb52db52935273521f51df510750fb3d9d3d913d853d7b3d753d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39af39a7399b39953991398b397d3979396b395b394d3941393d392f392939253923390138ff38dd38d538c538a7388f387d3871386f385f385738533835380537f737df3707366d364f2e972e852e7f2e5b2e572e3f2e392e332e2d2e252e032e012ddf2dd32dc72dc52db52db32da92da12d892d652d4d2d492d432d3b2d1f2d1d2cff2cef2ce32ccb2c352c232c092be72b992b6f2b4b2ae32abb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f2543253125272519250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ef20ed20e720c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fbb1fb51fa51f9d1f971f911f751f671f511f491f391f1b1f0f1efd1ecb1ec51ea11e891e491e2f1df91de11ddb1ba71b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d174117331723170916f716eb16cf16c3169316451625161b16151613160f160915f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130712fd12df12d112cd12bf12b912b312af1297128f127912731271125f1241122b1223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b08830869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d0017
def tripleData : Nat := 0x5bc935aad13123465a56e6760e0c885f6988c16df01df8e9e640e8b94ea886c0f6b0cbc31398037f3ad47e555561e74a0ffb812f962ca3c74b643775887f37b88efe4e69c45ab7354fc3a6486d48bd8e2c165719b2a206984f6f56495c8f611a7331214991e3ec4868765d700df31951a4dcfa319a5245d88858b05e6414c931a2731e5c49e8c388b5f0c106cd3c1efa2083a694f86e245a0cfb188187a3f02e27d00570acc0a421a81357ecc247983044c740081b0fc0f491501cd2a483659f206680280c14e0816c84902af5bd05101fa098c48812014f021f60c0400a12078c24c0e3c7c01ad8710329ee805f74e40b4041015373c028019a04b742c08e483810c55201f9ffa03ba29007074c80d4149019008402f2ba005904c80a7e8c013c9dc02552b40466700084c3900fa64201d824c037a5d006906f00c63c20175f9c02c169005327e009cec001281fc022eaa0041d85007c2a600ea2f401ba91803434b006274600b9a8c015e19802943c004dd3c0092e000115008020bfd003dc3e00748f000dc198019f370031026005ca4800aeb300149830026e080049524008aac8010635001ef32003a9f8006ebe000d0fd0018abc002e8a0005882000a78f0013c86002550c0046a800085df000fd9a001df780038ae0006ca2000cdc00018744002e33800573a000a4a800137800024b88004574000841e000f94c001d628003796000690a000c68400176b0002c3e000538e0009eec001321800241800045ba00084d0000fa78001da600038ce0006b80000cba000186b0002e7200058e8000a9b800140a000268e0004a780008e080010c200020280003da800070d0000d7b00019a200032140005fd0000b3c00016460002a5c00050580008c600010e200020980003f9800075d0000e620001b9800035c00005f60000b4200015a800028f80005000000980000122400023a000041500007f80000f3c0001d1000038900006ba0000ca800018100002ef000055a000096400011a800022b000042400007fc0000da00001a9000033600005900000b1800014f000021e000036000006180000a10000138000021c00003c800006e

def blocks : List LowBlock := [
⟨2082,5394,128,0xe00d01000d00c01100d00c01100c00700f01000400f01000b00701000e00501000f00b00d00f00c00e00f00700e00c00d00b00c00d00c00f00700a00b00d00e00b00f00e00b00c00e00a00300b00d00b00a00c00b00a00c00b00900d00900c00d00600c00d00300c00d00100a00d00900b00800a00b00d00c00900a00c00400a00b00a00c00800900c00a00500c00a00800700900800b00700200900a00300900a00200900a00700800a009008007009008007006009008006003009006000⟩,
⟨5395,10959,128,0x1801401501600d00e01601701901501401801701901701601101301901701401901501201301401601801601101801600c01001601001101601101501301401701201501601501201401301601200c01500a01401600401101401601401301101200b01401500f01301001201501401301501200f01501201300a01201300f01400a01501300801501300e01501301201401001101401201501001101301101401200e01401100801401101001201001300e00f01100f007012010008012010⟩,
⟨10960,18744,128,0x1d01f02002202001902101801f02101e01b02001f02101901c01b01d02101201c02101d01e01a01b01e01d01802101b01901c01f01e01b01a01c02001e01901f01e01d01101901d01f01a01901e01901c01d01601c01d01c01e01b01901d01a01e01a01801901801d01801b01c01901a01c01901d01701801c01b01d01801a01901b01601c01b01901801a01801b00e01701a01701b01600a01901700e01b00f01501b01501901b00e01601b01601901b01601801a017013015017018016014⟩,
⟨18745,29055,128,0x2802302502702b02402602a02702502902602402202302902302102601f02a02102502701e02302702002602001d02902302602502201e02402602701e02302702602002102502102602101e02201f02302402002602002502002302601401e02602102001e02202602202402302502602502102202402602401d02502301502402202501f01e02401e02502202002302002502302001e02201e02301d02502201401302301201c02001c01e01b01d02301401f01c01d021023019020023021⟩,
⟨29056,41963,128,0x3003303103402702e03203003303002a02d02a03403002f03102c02703102803302c02d03102f03202f02e02902803202402c02902f02902d02e03102602802f02803102702603102e02d02f02402702402c02f02c02502902b02302c02202f02d02902e02502302b02702c02902a02d02802c02702a02b02802c02e02a02702d02c02602a02b02d02c02302702802d02b02a02901402702c02302902c02502002b02102802702302002a02802702902402a02802c02902702402502a02502c⟩,
⟨41964,57731,128,0x3403b03703603a03603b03603803503903a03903703103803603003102c03803a03503603203103603903403103703103803303903103003703503403603403702b03903603103803403003203003503003902c02f03702f03502f03103603203302e03502e03403702a03303203503602e02d03403103603502b03303202c03102e03303003403502d03303203403502903002903103503403202a03003503302a03103202b03403202d03302e03002e03503202603402f03003203102c02f⟩,
⟨57732,76178,128,0x4203c03e03f04004303c03a04103e04203e03f03403704304003f03e03504103503a04003c04103c04203c03803d03304103f03603b03604003703d03f03a03603e03d03f03304003803c03f03703303903c03a03d03603e03003f03d03703b03903f03c03103e03a03303703303503a03503d03503f03803903c03903e03702f03d03b03803903003e02e03803c03803903803503603703d03703403b03903c03a03803003303403603003902f03b03803303a03702f03802f03b03703902f⟩,
⟨76179,97250,128,0x4904604503d04703d04003e04104b04103e04904304b04604704804704903f03d04404004904204304103a04904704604203f04104704603f03904504704203e04403d04103d04004604903d03c03f03c04804604304704003e04603f04704504404603a03904504404603703f04504404604404303a04104503b03a03f04304504104204403d04603d04203804304204404004103f03d04404003b03f03904404204104303c04403a03f04203604304104003803d04203d04303a04403b03c⟩,
⟨97251,121793,128,0x4304c05205304405504404905305204a04d05003f04705404405004d05105305104d05204f04c03d05303d04b04e04804c05104a04104f04e04d04905104c04604f04804a04805104605204104b04f03f05104e05203e04a04f04304c04e04804504d05104904c04f04d05104803d04a04c05004d04404804c04f04c04504d03a04704c04804d04b04304904304c04304d04a04e04b04504804504603e04304b04404c04404d04404704503904804a04904b04704d03904304604804a04404c⟩,
⟨121794,149005,128,0x5905b05404805805705b05905605a05604905505805105305a04a05805a05404d05605805904905704c05005404805304805704804e05405804f05205705205305a05305205804c04905704b05305605504b04a05404f05005605305704e05804e05205105505704305804804905705204e05305405604d05805505004f04905605405705404304904805705004e05504d05705405305005205705204405405105505305604b04d05405005504d04b05304f05104b05504e03e05104f05504f⟩,
⟨149006,178796,128,0x5d05705a05f06206006305704905805f05c04d05e06105604b05b05e05005705506005005b05c05a05505d05f05d06005806105e05905c05906005b04f05505606005605c05b05805e05806005505105705c05e05a06005a04f05d05c05e05c06005905805d05305f05c05405705b05d05404805c05505d04605905605a05205305205505905d05b05605705605c05605d05604805b04d05405505705b05705c04a04b05b04b05905405205c05305905305a05705805c056054044048057056⟩,
⟨178797,212646,128,0x6a05a06706606d06006805a05d06d06106506106806a06505f06906706306406a06406606806606905706006706a06705d06805d06906606406306a06306206706106906606a05f06406706506906206006605e06106406705e06905805f06605f06806405d06505d06006306605905e06405e06505c06606306806106006406206505505805e05f06506005606305d06505f05e06206106305305a05f05e06305604c06206105d05e06505e05c04f05506306106506105f05306006205d063⟩,
⟨212647,249490,128,0x6707006206a05c07407207506f06806d06407006c07406c05f07205f07306107406e06406b06d07205706f07106807206d07306806b06806f07106c07206606906d06b07106f07306a06e06705d07306f06207006306c06607206606d06f05f06b05f07206e06c06706507006a06b05406807006d06706e06b06506c06f06c06506d05f05d06206a06b06606706906d06906206407006b06a06c06a06d06806e05e06506606706c06306d06a06e06305606806406c05d06e06505b06c053069⟩,
⟨249491,289037,128,0x7706707d07906a07a07607b06a07307907007b07807c07207107907407207107b07106306b07507607707b06906e07806d07906b07b07707606d07106b05f07405f06a07806a07207306206c07607806e06c07005e06d07207907606306f06b07706b06106907307406207806606907606f07707507807507407307207606307107507406f07207705d06c06d07407606807706c05c06606b05907007307006607506d06c07406e07107307505d07207405f07507307607306d06706f074072⟩,
⟨289038,331565,128,0x7d07c08408107507907e08207508307a07d06907307606e07b08107d07006f07508108007807507707907f07e08008206c06a07b07f08107c08208007907707207d07507b08007b07c07407a07f07d08007e07c07306d07f07d08007808107e07c07506e08007d06807e07907806306e07d07107e07107a07607f07c08007907807d07807506f07a06f06907907b06f07807207c07207d07207e07b07f06e06b07507707d07a07e07006e07606c07c06c07806f07506c07907c06506c07a06c⟩,
⟨331566,377130,128,0x8d08908807f08008a08008d08008308008708008808008108c08107407808808c08208607e08007e08707f07908508908606f08807608008508407f07d08707d07e06f08308608408807607808508308607e07d07a08908207b08607b08807b07207f08107f07808607908808307c08407c07907e08507e08807e07908008208408208007d08807f07508408208607507c07507b07f08208607608106408008307406e07c07f07706607808007808207107e07f07c07d07907608107e07f064⟩,
⟨377131,426731,128,0x8709308b09008c08a08008209408208f08b07309209109309108e08a08708608d09309108b08808e08808c08808f08a07908507708b07709008909108808108e07808f08108008908608e08608f08009108008c08008408e08d08f08409108508907408008608809008808a08008b08008c08f08208508708508208a08208408808b09008b08808408208d08206d08a08f08a07208c08707c08808608107f08c07d08208708207c08508808908808508b08508c08507e08207e08306f08c089⟩,
⟨426732,478585,128,0x9008609c09309609909409509209b09208b09808f09909609b09408209808208909608c09709509409309909609008608209909308609608f09709208c09509908d09408d08c09308c09008c09908c07e09209409709109309108f08b08a08e09009709409809409209008e08109309508309708708d08707c09509308508e08508909209608808208409209609308b09409008e08c08309107b09408f07709208d09308a09508f08408b08e09408d09108407908f08c09308c090089091086⟩,
⟨478586,534487,128,0x970a509709b0970980a009609d0960a309f09a09c0810a009e0a108a09d09f09d0900990a109e0960910950a00950a209a09c09e08c09f09809b0980a109e09c08109d09509809309209c09f09309609d09909f09c0a009508e09109609e09609309c09309209809d09109709b09709109509c08e09609a09e09a09f09009109409109c08909d09709e09709009a09009b09009c09009d09609808909109309109b09909c09109009209809a09509d09908f08e09308e09809b08c09208a086⟩,
⟨534488,593814,128,0xa80ab0a409b0940830a90920970a70ab0a80a309309809e09c0aa09f0ab0970a60a10a30a90a30a40910a50a70920a009e0aa09e0ab0a209f09b0960a70a10980960ab0940970a20a40a80a50aa0a109e0970990a809b0aa0a00a20920a30a60970a109c0a80970990a409909e0a20a00a30a00990a80960a10960970a50970a60a20960970a009d09c0a40a10a509c0a60950970a309409f0940a609e09108a0a00a60a10950a209d08909809c0a009f0a108e0a30940a509a07c0a10970a2⟩,
⟨593815,656165,128,0x940a40a20b30ab0a80b10af0ac09c0b209c0b30b00b409b0ae0b109e0a50a70ac09e0b40a60ad0a30a00b20af0b40a00a40b00a40a90ab0a00ae0a70af0900b00a209a0ad0b30ab0a90af0aa0b00920b10a70a30ae08e0ab0a50a60a50b20aa0a00ae0a00af0a00b00a20a80ac09f0ad0970af0a60b10a60a308b0a70ae0a80af0a80b00a808f0960a20ac0ab0ae0a20b00a50a90a30990af0ab0940a40a60a70a909f0aa0ac0aa0a20ab0a009c0a90a70990a80ab0a509e0a209d0aa0a70a6⟩,
⟨656166,721695,128,0xba0ad0ac0b80aa0b40b10ba0b70bb0b70b00b10b50b30b60b80b60b30b00b90b209f0940b50b80aa0b30ad0af0a70ac0b80b50ae0a50b30b709f0b80b10b20b50b20b60a60af0ad0b70a60ac0b30ac0b50ac09d0b20b70b20b80b20aa0b00a60b60af0b30af0b80af0a30a40a00b20ab0b60b10ac0a80b30a80a60b50b40980ae0b30a20b00b60b40b209c0a10b10b30a60b40a60ac0b20aa0af0aa0ab0b109b0ad0a70ae09b0a30a90b309b0b40ad0ab0aa0b00b20b00ae0a30b30b10af0a7⟩,
⟨721696,790301,128,0xc10bb0c20b60ba0af0a10c10bd0c20be0c30b50af0b30ba0c00ba0c10b80c20a90bc0be0b90b00b30bb0b30c20b30a40be0bc0bf0b40c00b40c20b50ae0be0b20bf0b20af0b10b80b90bb0bd0af0bf0af0b10bc0ba0a20b40bd0bb0be0b60bf0b60b90b40b70ae0a40bf0a10b00a109e0bf0a60a10af0ae0b80ae0be0ba0a20bb0a60b30b40bd0b40b50ba0b60bb0b60b709b0bd0b90ad0ba0b80bb0b50b70b60b20b90af0ba0a20bb0b80bc0af0b00b50b70b90b00ba0b00bc0ab0b30b90b7⟩,
⟨790302,862414,128,0xc40c30ca0ba0bd0c50a40b80bb0c90c00ca0c00cd0bb0b80c60b80c70b80c80b30cc0b20b10c50c40bc0c20c70b00ca0a20c10ae0be0c60be0c70c40c90b70ba0c20ba0bb0bd0c70c10bf0bc0a70be0a70c80c00b90c40b90bd0b80ba0c30c50c30c70a90ac0c00b00c10b00bd0b50c20b90be0b90bc0b40c30b40bf0c20c40a70ab0a70c10ba0b90c40c20bf0bd0b30b50c00be0a90bc0c20bc0af0ba0bd0ba0c30c00c40c10b30b60b10a60a50a40b50b40c20b90ad0bf0c40b40b70c00bd⟩,
⟨862415,937118,128,0xcd0c70c50c40b40c30b40bf0ca0c80af0c90d00bc0c20c50c40c60c00ca0bd0d00bd0cb0b30af0cf0af0d00c80cb0c90c70ce0bb0c00bb0ca0b50c60c80cb0ce0cc0be0c70d00bd0c30bf0cb0cf0cc0b80b50ca0b50c50ce0cb0c80cc0d00cc0c80c60c90cd0c10c20ae0d00cb0be0c50be0cd0c90c60b50cf0ca0ac0cc0c30cd0c80c50c20bc0b90bb0cc0bb0cd0c80cf0c90be0c30be0bf0c40cc0c70cd0b60c20c80bd0c10c50ca0c60cb0bd0cd0c70b30c90b30ca0c50cd0c20be0bc0ba⟩,
⟨937119,1014187,128,0xc30c70d20c70b80d00d30d10c80d50bd0d60a60c50cb0d30d10ce0c90cd0d00ca0d20d60d40cb0cd0c30cf0c30d50d30d60c90ae0bf0c80d50d30cd0cb0d10d40be0c90d20d50c00cc0d30a00d00ce0be0cd0cb0d30c60d40be0b90c90d00ce0b90d40c50c10cb0c70c40d00d30d00d40c10c60c10cf0c10b30d30cd0cb0d00c80c70cc0d20b10c00c60c20d10cb0d20ce0ab0bf0c70c50ca0d10b80cd0b80c60ce0bf0cf0c10d10bf0d30c10bb0c70c90d10bd0be0c20cc0c20be0ca0c80d2⟩,
⟨1014188,1095604,128,0xd10d20d70db0e00c20d80dc0d90de0da0d50d60e00d60bd0cb0c90dc0d80dd0d90c20cf0d40d60bf0dd0d80de0d80df0d90cf0cb0c50db0c40dc0d70dd0d70d60d90d30da0cb0d20d00c70d70d60d80d60d90ca0d50ca0dd0ca0ce0d70ce0d90d20dd0b80c90d70d40d80c90d30d60dc0c70cc0d00d50d20c40d80c40c90d40d30bc0cb0d90cb0d20c50ca0cf0ca0c50d00d70d00da0c00c50d60ab0d10d50c90c60cf0b80d20d90d20c60cb0d40bd0cd0d30cd0d80ce0cc0d50bd0d60d10cb⟩,
⟨1095605,1328267,128,0xed0f60ed0f90e40bf0f20f00f30d60f50f10f60c60e10e80d30f30f00f40f00f50f00d80ec0e30e50ef0e5a1d0d80de0e60e10e70e20dc0e30dc0e40e00e50c70d50dd0e70dd0d50e20d10e40d80e50e00e60dc0d00d10db0e10c10e30d70e50d60da0ba0d40dc0d40e20d40e40d40d90db0d90d40de0e00de0cf0d50e20df0e30df0e40df0e50da0d70d50d40e00dd0c60d60c60c00d20da0d70d30dd0e10dd0e40dd0c30d20d30c80ce0e00d00d40dd0c70df0db0d80c70e10dc0d60dd0da⟩,
⟨1328268,1598808,128,0x1030f71090f70fe0fc0fb1070f11080f410310210a1060fd1070e81080f60fc0f6a1e0f90eb0cf0fc0d80f70f40f80ef0f00f50f90f60f30fe0f30ed0fa0f70e00d30f50f20fc0f20e50e40f60f00e90fa0ea0de0f80dc0ed0ee0f20f60fa0de0fb0f70e80f80e80f90f40df0eb0df0f60e90f70f30f80ed0f90f40fa0f50ef0f10e30f80f30f90e30e80e00db0e90ec0f80ec0f90e50e40db0eb0f00d90f80f20f90e60f10f30ea0e60df0f50df0f60dd0f80dd0f00f20e70ee0e70e90f10eb⟩,
⟨1598809,1702163,128,0x10210d1041071100e310b10e10610510c10f0df1100e610210710b0ee10c10f1061101061050ec0ff10e0ff10110b0fd10c1071090f00fc0f010210810f10b10010d0fa0fe0fa1091070fe0fa10310b10610c0ff0f80eb10e10210910a0fa1070f010b0fa10d0f010e1060e61041090f61010ff0fc0f40f710910b1051070f40e90ee0fb1060fb10b10910c0f71031051070fa0fc10a10810b0f41061091010ff10310a10410b10810d1080f41090f40ea1000ea10710a10710d101102108102⟩,
⟨1702164,2031198,128,0x11811a10511311412311e12411c12711c11f10b12012110f12211b12310f12711711a11e11510511211110b12611610c11b10c12111f12210c12511a10b10c10611511812211f12410711610711210e11312311f11d1201110f710f11811912111912211611a12011da1f1080fd10d0fd1061121101140f110f11110f0fc10c10a0ff11210d11310d0f91080f90fd1031121031060f910a0f910911110910410f11210f10410b0f61100f610d10a11210a0f510f1051060ed10b10e11110310c⟩,
⟨2031199,2149105,128,0x12c11a12711a11711c11712112812511e12c11710f11f12e10b12212a11212412812c11212d12912612311811f11c11b11312512912611312112a12712b0fe12d12812412211312911e11412012c12112312010812812412911c12212512b12612c11c11312711311212312811311d12411912512212611e12711412812312911412111811f12612212712211811c12811c12911c11411611812412112611212812211a11f10912310612411912611911d11911e12211e10a10f123115126101⟩,
⟨2149106,2270370,128,0x13012c12b10e13312f12511b13411713613012e13112913212912412113412313612711113111111d12612a12c13610112413112213212813312213412212310312d12512a13012a13112a12912b13412b11d11b12612f12611910d13012d13111d13411211f12e11f12a11f12f11f11a12913012913312911111f12312511d12e12c12f12112a12112712911812e12c12512310712812a11b12b11812712e12712f11f12412c10512012a12312612f11912911212112d12512e12b12812611a⟩,
⟨2270371,2862654,128,0x14914815015615115715115915114814d14c14e13c14614414715014715111c15214215414814e14c15614314a15113615314715414b15514b14d14514e13c14415013815314a15413812e13e14d14f14d14b14e151149a21a2012513712512711a13b13513c13612713012913113413111913811e13b11e12e13511c11e12313013413812f13a12f12411712c13511a11711e13712012d13412912012713513212813312511912b12c12111913113511e12f13213813312412311313411312e⟩,
⟨2862655,3004915,128,0x16113f14814b15415c15414b15915d14315214315f14815615b14615015314a15815c14e15d14615e15915f14415515a14815413814915215c15714c15813e15914713514015415615e15714f15213014a12615b15514814915e15615414913c14614d15914d15214f15b14015d15515315614715715415814715914715a12d13e14a15215514c14f15315615315713a15a15414e14915114012c14514b15614b15815315913f14615414612f15014c14a15514015614715a15213f15311e154⟩,
⟨3004916,3149017,128,0x12f15316116415d13c14515f16215015e16015b15c14c15916415914615514d15a15816215f16316014815c15615315b15314b15914b16214016315716516015a14b14e16113514f15416315616515115916014816115a15715516215515c14813f15b15d16015d16115215615216415a14e15515816015d14b14a16313e13f15a15c15f15416015716115d16315815515e13d14d14f15914f16013414c15d14c15714c15e14c15814c13915516014115015c15014115a14114614115b15f146⟩,
⟨3149018,3295727,128,0x16a15616d15616315615015f16616816416914216d15b16016515e14416315d16616914615316115f15c15916515116816016c16615815615b16416216115d16815f16515f15a14515c16013d16714f15916215016615015f15015b15016315015415314715a15516216513d14315115216315215714716016616516714115c16115615e16314815f16616416716515415d16215d14915315915b16316614915015c15e16514515a16214e14115d16316115112515915b15f15e15c157166157⟩,
⟨3295728,3445543,128,0x16e16d16516016a15615214516c14515816916d16215816a15a17216816515a16716016d16f15917115916416614d16816b16e16c15c15216f15d16316215315214c16e16b16816c16116d15016715015516316e16317016c14e15f15d15c16916715a16e15a15c15a15b14416814916015816616e16216716a16715614d16c14d15915f15016916116616316b16316c16316d15d16e16815c16914b16414516c16716d15b15f16815016114616a15e16c15e16d16015915515d158165169156⟩,
⟨3445544,3599536,128,0x16117217515b17716f17117016d17416d15216916817217517317617317717317817316b15d16815d16017417116f16017516e17816e14416015b15516115517117516b17616b16f15316716c16014e16517414817615616214f16f17215f16b16916c15d15616715616a15017216f15715617515e16b15616c15615417316f16716d16615b15616016117116416016117316c16916f16917015b16d15b17116717316717415916516b16516c15f15b13215215315c16b16116c161171161160⟩,
⟨3599537,4221039,128,0x18a18919118b18119619219017816e19319719319818118317f18d19518819617018217e19818f18b18a17817518919417819517c17519119819218619319018e16f19417519517518a18c17d19117d19217d18118318d17319419019517018f17017519118517318a19318819417919617518916217019217018318718c18717ca2216716216c17417616e17216a17816a16f16a17916a17316316717115d17717417815d17916917d16916616d16f17516f16e17017816c17917417b174158⟩,
⟨4221040,4393033,128,0x18c19217a19919419a19e18e1a019b19818f19519c19518f19119d19619e19619718d19416f19818918c19319519e19519319918918c18819a18e19b17618119819219418a18618119918119518d19b18719619018b19819115c18c19918c18e19219a15b19519718919319619817418517119018819b18818019218016e18e18c16b19918f19a18f19b18f18619119019717719818a19919619b16f19318418b18e18c19719419819019919519a19519b19019219616617818518d169198194⟩,
⟨4393034,5133207,128,0x1aa1a51ac1a51b51a51b719b1b81831a01a11a61ae1ad1b11a01b51a21b71a01b81b41ba19a19e1a21b219a1ac1a01aa1b51aa1b71aa1b81aa1901b41ae1a119519e1b219e1b31b51a01b81a019c1b01b11ac19818b1ae1aa1b21b71981ad17ca2319e19c19119318f17f1a018d19b18d1a318d18a19e19c17f19619f1981a119d1a317a19b17a19719e18e19919519f1951a018018919219a19218919018919619b19e18918f1941a01941a219c18f19717a19d19a19118719819b1a118716a⟩,
⟨5133208,5322346,128,0x1b01bd1ba1b21b11bf1a71b31a71af1a71ad1bc18c1b61b91bd1b91b71ba1bf1a51c01a219a1bb19a1bc1b81a21981b01b31b61ba1b41ab1791a81a31bf1ba1b11b31b71ae1b41bb1b41bc1971be1b81bf1b81a31b91b51ba1b619d1b71bb1a31aa1a319b1b819d1b919b1b01b51b01ae1bb1b61bc1b71bd1b71be1ae19e1b81a91b91a91af1a31bb1b51b11b618c1911ad1b818d1a61b21b41b51ac1b61ac1a71961b81a41a91961a01b01b41b51b41b61991b31a81b81a81b91a81bb1b118b⟩,
⟨5322347,5514493,128,0x1871a61b31a61bf1c019d1c21c61c31c81be1b81b01bc1b01af1bf1c01bf1c11a61b91b21bd1b21af1bb1be1b41b61b31c61c01b71c118f1a61a91bd1a91b51bb1c61a91b11c01ba1c11ba1c21bf1bc1b61b81881a21a61b91c01b31c11b01c31b019e1ba1bc19d19e1b619b1c01be1c11a61bb1b91b11b21bc1a51ae1b31bd1c11b81c31be1bb1bf1b01b91a81ad1bc1ad1a81c11a81c31a81af1b81b21bf1b217d1b31b91bc1c01b31c31b31ba1bd19619e1a51bf1b41b81a91c31bc1b91b7⟩,
⟨5514494,5710832,128,0x1be1cb1be1cc1be1b51a81ce1c81c31b91d21c91b41ca1c51cb1c61b21b81cd1c71ce1b81bc1c41c21c91b21be1c31a31891d01c71a01c81b91c91ac1b51c21cc1c21b11c51ce1c61b31bc1b31a81b81c81b11ca1c01cc1c11cd1c11c41b31ab1c61ab1bf1bd1c91901bc1c01c41b81ba1c71971c91a51cd1bd1af1b01b61c51c41be1bc1c11bc1c81b91ca1b91cc1a11c31b31a41af1b01c61b81c71c41c81b81cb19b1a21b01c21b01c31bc1b11c719f1a01a61b71bb1ba1ac1c21b81be1c8⟩,
⟨5710833,5910317,128,0x1c01b91d41cb1c41cc1d51d11d61d21d71b91b41c71ca1d41d01cd1c51d51bc1ce1cb1ac1cc1bd1c31c91d31c91d41cf1b01c01d61ca1b01d21b01cb1b01d41bf1be1cf1d61cf1ba1b41c21d11cd1ae1b61cb1b61cc1b61b91d01b91bc1ae1b81cd1ca1ce1d41c71aa1c21bf1be1c51ba1c01ba1cd1d31cd1b51ce1ba1c71cb1d01a41d21bc1d41c41c91c41c31c61b91bf1bb1c71cb1c71b91d21b91c01be1b61ce1c91c61ca1cf1ca1d01c21a91c31ba1b71c81cd1c81ce1bc1b71bf1c51b5⟩,
⟨5910318,6113972,128,0x1d41c11ba1d61b31b91d81c51d91cf1da1cf1dc1c51d51d71b81d41d61c91cb1d81b21d91cc1dc1ba1cd1ba1c41d71c21d31d21d41d61d81c21dd1c71b81c31b81d71d51cc1d11d81d61d91c61dd1ba1cf1ca1d01ba1b41bb1d51d81bc1b81d61c71d11b81c91cc1c51cf1d71bb1bc1d01d81ba1bc1c21ca1d61ca1ba1d31c81bc1d71bc1d81c01c31cb1cd1d51bb1d01bf1cc1bf1b51d31d71d41b51ba1d11ca1c41d51c81cf1cd1d71d31cc1d41cc1ce1b71c21d21d51b71d61b71d71b71b9⟩,
⟨6113973,6321770,128,0x1cb1d71d81e21d81e41cb1c01d01c01b41d61d91d41ce1d21e31d21e71de1dc1d81d51bb1a41c81d31e61d31da1d61db1de1cd1c21dc1df1c81d81c81e01d71e11d71e41bf1b91d51d91c81d21bf1db1df1dc1e01dd1d61c71d81b41cc1b41d91de1bf1df1bc1e11dc1d01bc1cd1d21d81bf1c21c91d91df1c21bf1db1c01dc1c01d41c01ce1c01cb1d81c81cf1e01c01d11d61d71da1c81db1c81dd1c21b91c51cd1d81d41c41b91db1d71dd1ce1c31d11de1d11cf1bd1b51cb1d01bd1b31db⟩,
⟨6321771,6534208,128,0x1e81e41e91df1e11e51ea1e61db1c41d41e71ee1c41dc1e81dc1e01e41d91dd1d11df1eb1df1ec1e61c01e71d11b41e21e91e31ad1e41e01c51ed1e51d61dc1d71df1d71d21d91c51e31ea1e31ec1e41d51de1e01e51d51e61cf1e71d41e91d41df1d41ec1d41dc1bf1dd1e41c01e61e01e71c01e91c01da1d81df1e31b41d11dc1e51dc1e61dc1d11e01e81dd1ea1bd1d51e11de1a01d31e31df1e41d71e61d71e71d71e91c21d81e01d81dd1de1e31a41e61df1e71df1e81b11cb1e01cb1db⟩,
⟨6534209,6750028,128,0x1f21cf1f31cf1ec1be1f61e51e21f01c71e61ed1e11e81f21e91f31e91f41dd1eb1ee1e71e41da1ef1da1f01d41e01ed1f21d41f41d41de1e81e61e91eb1ef1ec1f01e11f11e71f21d21e41ed1d41d21dc1df1e51ef1e01f01eb1e91ec1f21d41e21dd1d21e71da1e11ea1ee1d61f01d61f31eb1e81ec1e81e51e91e51cd1ed1cd1e01e21ee1df1f01ea1d61cd1dc1e41e11d51e91ed1dd1e51d81ee1d81f11d81cc1ba1e71e21cc1df1cd1d01e11f01cd1e51cd1e61dc1e71e21e01ed1e01ef⟩,
⟨6750029,6969510,128,0x1ff1f71ef1db1d91ac1e71f91f51fb1ed1ee1f11fe1ed1ee1ed1eb1f61eb1d71cf1ea1e61f91e61fa1e61fc1f51fd1f51dd1f01f31cc1d01f71df1f11df1db1ee1f91ee1fb1dd1ed1df1f21f51de1df1d81e81f31ec1d81e11f41f91ea1e91d81f11db1b81e01ed1f61ed1f71ed1e01e61fa1f41f01d91e41cb1d41cb1e91ee1f21ee1e91b01ed1e21e51f01dc1eb1e61ec1f61ec1d41e01ee1e01ea1e81cc1e91cc1ed1f01f51dd1f81f11af1ec1db1c81e61c81df1f51df1f71d81e91f11e0⟩,
⟨6969511,8080377,128,0x1f020b21b20b2141f82152191dd21a21c20122021220e20c21720f1f621b20821020721420721c20720a20920420b21721221821b1d820f20e20c21921421a2162021e21f821821221121c1e420b20120f20120320e20320121021b20021c2182061e21ff2112132192132111e91de21521b20820a21620aa241fc1ef1f51f41fd1ea1fe1d92001f91f21f01c91fa1f61fb1ee1d91e71fd1db2001db1cb1ef1ba1e11e91e11f61fc1f71fd1eb2001eb1ea1f31ea1ee1db1ec1d11fb1d11fc1f6⟩,
⟨8080378,8320275,128,0x21a20d22521321622022722021621321c2221f02232101ef21d21921722621f20922021521b21c22221c21b2031fc20f22621d21321e21321f20a22020722220c22321a21b2142252142102001ee21e20321f21222020e22220320021320020620821d21821f1f82201f82231f521620520a21321b21e20d21a2172222182231f921120f21521c1f220720b21e21621f21b22020b2231e521321720821820821c20820c21421e21421f2142221ff20c21121921620f2091f721721021f210221⟩,
⟨8320276,8562958,128,0x21f21a22c1f622f2172242281ed21822622a1fa20d22122c21c22e21620d22721f22822421b22521b20d22b22022c20121a21421d2211fd22221e21c22422a21f22b21f2072261e322021922721622821622121d22c21a21c21221420520c22020c21721522b21b22122421821d21822620521f21c21a20f22020a22120e21221b21721e22321e21722821121f2112152112191f02102242101ff22121322221320a2281f721e1f71ff22422020c21421721922822220c20f21822320c1ea21e⟩,
⟨8562959,8809370,128,0x21821322123022c22622722920423121a1f821d23422d21322e21322f22022522023022021e1fc23322722620021b22d21f22f1fe22422c23321223421221722021722721722e22622f21e23021722821721222c22121f21621822522d21622f21622720a23322621422c20621e20c22e22921922423022420a21121f22220a22c22822620a22d20a22f1fd20e22a20e21720e22422722521e22c20e22120e23021620a22a20122021422c21422521d22e21d23020a21c21e22621e22122a21b⟩,
⟨8809371,9058775,128,0x23b21b22b22322e21b21e1e321c23122823722622922823922822a22222420321222c22723622b23821223122f21f21220c23020c21d22323620223a22d22c23422c22e21822b23222722222522223622223a21222023422822d22822e22c21c23222f23323822623021b2272341f022122522923123522522e23222123322a22c22f22821d20c22221521e23521e22021122d23321221122f22422a23422a22423023520521f22b21c21220f22122e1f722f22c23020221722823120223322e⟩,
⟨9058776,9312927,128,0x22b23123b24223c24422522c23d23222522f23f23922521e23621e24221b2341fb22d23021323523123f23121b22e24123a24221722823222823c21e23323723d23822f23421121e24323a22721623022d1f922e23723f21124223421b23923523a22f22321b22823623d21b24123722023022022922d23923223a22d23423323b23323c22e23d21a22a22022723722722f21521a22221a23123c23523d23523f2222302321ff23720222e22423a21a23f21a1f91fd21b23221523822323a223⟩,
⟨9312928,9571602,128,0x23623424623223623424823424a23423b21f23c23f24223521d23924323a23724724424824424a23824123822322f22a23e23b24523623124324723624822523124423922a24022a23422d22222323222c24322323b22e23020d23624021b23a24523a23d24223724323822f23f24420122b24024524124624122322223624223d20723e24423723523822c24022c21822424222424323d23923624423623a22220922f20924023b24123b23823c22421e24422d23923e23a23f23022722b240⟩,
⟨9571603,9834043,128,0x23724624a24e23e24f23e24723724124b22a21c23924523924c23923822a23524a22b23624623623c24222b22a24023422b24e22b22a23022a20d24624b24423d23b24d23b24224824222323a23c24523c23a24a23a24024322f23624c23622622b22624422a24922a24a24524b23d23724624024724024323723923423a23824923824a22b24b22b24c22b20c24223624723124324024924024a22a24b23b23923c23e23723f24623f24722424821b24a224230224222240234245234236244⟩,
⟨9834044,10098851,128,0x23924725224725424124225025625024d2411fc21522d24422d25322d25524623b24f23e22d24522623c24022f25324a25523623d24224124f24c25021324624d24b24425124425224425524e23924523924a24325024321d24825124d25322224b22224624e24624923425023424423425124c25224c25421722323c23d24824b24323725023724924625323723424c24a24d21523824524e24524224425024025123623f22623224623b24724a23a23223d23221b24522624424224c249240⟩,
⟨10098852,10368125,128,0x24d25924b25322c24a25725e25725423523825824c23523e25923e24e23825d23825325724624521623f25525124a25b24a25d24c25222624e25725323521f25821f25925525c24925124f24b25025225625224624324a24e25925425d25524d23c25123c24224f25223e25325922e22024e24c24824a23d23f25625125724d25824725a25224524724f25324524725023521023f23d24e24925724925824924b25123525223525322b24d24f24325024a23923d24825724823d23924623924e⟩,
⟨10368126,10639979,128,0x25e25c25f25324125726020c24d25426225426325422725e25b25f25c22225d26025626125023625726225726424124624a25a25f25b25425c26124726324723025225525725924f24825325a26025b26125c21a25125424c21f25625525224a26025a26124a24b25c24f25d25823a24323c24624425425125924224924225524225c23c25d25224725822f23a26124f22f25025624b25725b25125c21d25524a23c25826025222d24c24925b25625c24625d25724f23a25f25125523a248247⟩,
⟨10639980,13842230,128,0x28a29129d29128a29829e2a228028c2802a329f2a428a29c28028728e28d2a128429729d2a228427e28929b29f28526f2832822912902992902832a22862a629a29729f28a29528e2a029828d2722a22932a529d28727f28929f296279297a27a26a2525c24e26126625d26825d24e25525e24625f25821626425623d25725026125025425022825225d25e26225f26323a26523a25826025824724d26124a25b25124e25e26325f26421e25424f24b24824925225825a238262255263255265⟩,
⟨13842231,14155610,128,0x2a62aa2942ab25e28b2a128b28d29a2982a32852a42a82a52a928b28d2a628529629e29328528e27026b2a32a829f2922a529429b2a229129828629e2a729e29c2732a12a32ab27d27c2a528628c29728c26a2a729d2a029d2aa27c29a29428d2a528d28b26b2822912a72742aa29629926728f2a328f29728f29e28429329a2a728729f2702942702a02a32852a629b2712902a82952892a229f26d27e28f2982a52982a62982a72a127529b27529927526e2972a32972a42972952a028a2a1⟩,
⟨14155611,14475810,128,0x2a22ae2a22982942a32942a12ab2b12962a42962a52ad2a528e2aa29a2a62a027a2912922782a22a32ac2a327d2a82992a12992a92ae2a52af29e2b129b2a729b2932ab2832ac2a02ad2a82842a32a22a92982aa2b028829f2a42982a529c2ab2a72a627b2962702ae2a82af26d2942aa2972a32972822a22ab2882a52a729029f2af2882a127c29d2a929d29c28527a28c2a329e2ad28c2af29a2a529a28829329528c26c2962a12772912ac29129729d2a329d2972a72972912a42992a5288⟩,
⟨14475811,14797036,128,0x2a92a62aa2902b22b02962b12852902b62902ba2ad2af29028e2892a22892ab2b32ab2a92b02a92a22b52b12aa29629825f2af2972902b328b2b52b028e2a729a2a52aa2ac2a12a22af2b228e2b428c29d2b02a82b12992ab2a92a42aa2ac2aa2a428b2b627d2982b02822b12a62a12ae2ab2932b22932a32a92a729d29a2b029f27c2a528f2ae2b42a62ab28628f2812a12a928f2b02ad2b12a728429c2b329c28428f2a02a52ab29129d29f2ac2b029d2b129d29f29d2a929d2aa280294298⟩,
⟨14797037,15123378,128,0x2b62be2b72942b92bf2ac2c22af2b42af27d2ba2b52bb2a32bd2a32be2a22ad2b72c22b82b32b92a72a82b02a827a2bb2b52bc2b52bd2762ac2b62bf2b62a42b72b229c2b32ae2a52ba2b42bb2ad2bd2a52be2b52bf2932ab2b129c2b72af2b82af2b92892ba28b2bd2ac2a72a32a12b52ae28f29f2b629f2b72842b12b22ba2912be2af2a22ab2802b528f2b728f2b02a72ba2a72be2b22ad2b329d2af29a2ab2aa2b62932b92932bd2932ac2ae2b02a22b12b32a82a52ad2b62992b928a290⟩,
⟨15123379,15454498,128,0x2ad2bb29d2c329d2c529a2aa2b32c62892c92c02aa2c12b62c22ae29f29b2a82b72c32b72c42ac2bb2b12c72b82c92b22b52b92792a429f2b32b62c329f2c52ab2c829f2b42b72ad2bf2ad2b02bc2c02ad2b82bd2b92be2ae29e2c529e2a92a52ba2b62b32bf2bb2c02a72c229f2b92be2c729f2a82b52b02af2982a32ba2bf2ab2c12b12c22b32a32bc2c52bd29f2be2b82b42b92a62932bf2862c12ba2c22b22c52bb2b62bd2af2b32922a42b92b42922bf2ad2c22942a12a02a52bc2b62bd⟩,
⟨15454499,15788983,128,0x2cf2692b32962c72ac2bd2ac2c12cc2c12cd2c92ce2a92ba2b82c52b82ac2be2b22972b62ca2bf2cb2932b12c82cf2c92c32bc2c42c12a22bd2a22b32ab2ca2ab2cb2ba2cc2c62cd2c62ce2c72cf2ba2be2c82ae29b2b929b2c42c12b42ca2b42ce2b02bd2c62bd2b02aa2c92b72b52be2ad2b82c02c52c12b92c22c72a02ac2bd2ac2af2ae2a02bf2c32cb2c32ae2be2ae2c52ae2b72ba2882b52c72b02c92bb2b92912cb2a62a72c32a72b62ab2a62b42be2c02c62c02c72ab2902a92ca2a9⟩,
⟨15788984,16127172,128,0x2a42c12d12c12d22c12d42c12cc2c12c82ab2bd2ab2c92c22ce2ca2bf2b72c32d12c32d22cf2d42cf2d52c32cb2c42c729c2cc2982cd2be2c82d02c82be2ce2d529b2ac2bc2cb2a22c62c32cc2bd2cd2bf29e2ab2ce2b52c82c52a62a42c92ca2932c02a62c12d02cc2d12c62a62c72c32ce2c32ab2c42cf2bc2c82b82c92cb2d02a02b62b92b02cd2b02c02b02ce2b02c62b02c72b32be2c32d02ca2c22c42b52cb2c92cc2a72bf2a72bc2ae2bd2b22af2ba2c12c32c82cb2b92cc2c92cd2be⟩,
⟨16127173,20807498,128,0x2de2dd2e830d31330d3092fe3042fa3143063153012ff30f3163103173102d43112fd31230c3022da30330d2f12f83152f22fb30e3172f22f63102f630730b31130b2f22f63122e630130c3142ff3083053162fc2fa2f43092f43032e62d83123043133043002e23152e22dd30d2e92fb3082fb2f83052fe2ff2f931130a31230231330331530b2fca2aa29a282b02b32d12b32d22ca2d42b32d62912af2cb2a52c82cf2bf2bb2cc2b82d12b82d22b82d42b82d52b82c32a42c42c62902d02c0⟩,
⟨20807499,21197862,128,0x31830a2db2ef2f72ef31b2f231c31131d3113083172fb3023153022fb31230030630e31830e3192ee3133093072f131d3052ff2f72fa30a30d3012f23192f230b30831c30e3132fe2e63163023173143103073003033183153112e231c2e42f32d73133083013172ef2f431430f2ef3102ef2fa2e731130d2f62f72fe2fc3053163053033133032fe2fc3003183002fc3142f72f63083153102f63042d32f831631230631331931330730a2fb31430e2dc3023153023053102e2308316311317⟩,
⟨21197863,21589713,128,0x2fe3042fe30a3082f430c31631e31631f30e3183073192fd3022f431230b30d2f43092f431a31e30331f31b3223132e92f831931d3013172f430a2ed30e30831e30831f31a3062f430431c30730d3183163103132fc2f430031e3002ff2e42ef31b2fe31c30e30c30a2e431931631531f2fb2fd30630531030531a30531b2fd31c2fa31d2fa31131431e3192e630e30c31531731a3003023132ff2ef31030d31e2fc3063193063142e330531630530731b31731c31231d2e52f63042eb2e530a⟩,
⟨21589714,21986565,128,0x32531c32631c32731031230632830632a3202f231d2f231931e2fc31b32431b32531b32631f2ff30e3293133073083113203113212f72e431732331732431e31d2ff32731a31830a3192f330f31230032130031c30c3232ee32731e3282ec31d30931330430e3043053203193152eb3242fc31c30230631e2ea31f31d30f2f031430732030a3103073252f530331930c31331c3012fa2d93093203093223093233093162fa2f530d2e131231431231731931c31f2fb2fa31032231d3252fb2f4⟩,
⟨21986566,22387620,128,0x32e32931f32130032232731930e31731232b2fc32331a32c32832e30333031232431232532932530930431232632a30432132732231f32b30432f2de32332831530430732932430431c2eb32632b32732e2df30130f31b32831b31d30130532432a2e732b3262f631e32031e30531c32131832231630331f30331530a30e32432b32430130330e32630130d30130330131e32132830131430132a30131f30131132431131331832630330131930132032831632932131b32231e30330f32331f⟩,
⟨22387621,22790472,128,0x33532e33632931832432b3113052de30733230b31630b33432c33532833632d33830f32731f2e532932b30b31d33231d3243213353223372fe31c32e31c3283102fe3272fc3133232ff33431331b3202f132c32a32d3143213193222ef31d32633232b33632731631c32332c30732e32a32031f32f32433032533232533430332832b30a31b32932c31e32d31e32e31e32f3233342e030732430732532831f31c31532132c32932632232e31132f2fc30f30031331e31b32b31032430d32c30d⟩,
⟨22790473,23199082,128,0x33430b31633032a30b32d33931630233633c31633f31632932332633732131033332f3222f933533a31f33e33632b32e31e33731e33831e31a33331a33433a2f833c33531a32632332c30730331d32131933733133833232732b30232833a31d32a33332a31d30f32432f2fc30f32533031931f33731f2e533232e2fb32033431e33532a32832f33631130932133832133a2f632c3223242fa31733332e33430f33531733631731132f30c33030c31a32333132333232332032c3202fd33432d⟩,
⟨23199083,23611256,128,0x33b34333c34432c34532c31d33133533732f33f32032d32434032434232434433b34533b32e33031932433333e33431f32932533a33733534033534133534333534433532532b31f33c31f32f31733e32133f32831e32e34233932333a3232fc33732233833b2fd31733133e33233f32c33632c3432fe32933a32733333033433733b31732e33833e31531931732833130c33231a33a32f32332133b32133332b33e32b33f33831731f33532232e30a2ec33a30930832433c309316325333338⟩,
⟨23611257,24027362,128,0x34632c33233834834232734334933b31233c34a34434c31e33931d2fb34532033e34032d34132d34232d32f32b33432b33b33133c33934533a3462e633d32633e34134c30d32434432132832133b30434632d32f33934933934a33133d34133d34233e34331833231832532732b31834632734830433730932234032234133834333d33a33e34432232333434633f34931733132f32932a33b32a33c34032d33533234233232a32934433e34631333a338330313336313328333328340328341⟩,
⟨24027363,24446581,128,0x34f32f34732f34832f35534c34131934931934334534332433a34f32035234a35434a33c34434733834834c34033133332634932634234f32435334331d33e31d34b31d34c34734434832433b32433633733c34e33c35134933734033730233f34134534233534b34634d34733d31c33e32232c34932c32233334033933c33a34b33f34c33f34233434334833631333d33830434a30434c34534d31c32e32f34233f33c34732e34832e33a31b34934433332a34a32734c33d33732330f33632c⟩,
⟨24446582,24870470,128,0x34f35734a33a35035935035a35135b34233a35234934b33335433334c33334333334734e35834f34832035c33e33734a33735233735334433432234b32234c32235934e35a34e33434f34230a34735134333830e35433f35533f35731034034e34c34f33e31333635134135233635333635434735534235634235933634a32d33534333534e34b34f33532d34535130735333735533735834634432832932833033d33334e30833834b35132035333b35533b33234d32832032c32633f34e33f⟩,
⟨24870471,39065311,128,0x39c3b33ae3aa3a836837339b3bc3b53c03a63a0a2f36a37337c37a36738336738437d38537e36b37738637738737738937538b37536838036d38136d37837436a36237037c38336f38436f37a36538937d360365366380369382364361363385a2ea2da2ca2b33935e33935f34633733a35335933735a35434e34934f35535d30634b35635035735135834c34532f34235334234d33b33d35d33d34a35534a33d34635633835733c32f34b35934735a35235b35335d34834035433533934e344⟩,
⟨39065312,39603979,128,0x36e3c63bc3973bd39739239539e3a43b73a439e3a83c13a83b03a13c33713c63ad3a63773b93bc39a3bd39a3a93a33b536c3ae3b23c03ab3c13ab3c23ab3c33bb3af3b338b37d3b837f3b039139f3b43a53bf3a53ad3a53c03a53c13a53a83b13983aa3b63993a43a63ae37c3a93bc3af3bd3af39d3a13a239b3c23b03b43763953ba39e3b136c38d3b73b23a83bc3a83bd3a83aa3a03a53ae3c13ae3b33a03723af3ab3a93a63a43b43ba3963bb3b53953ac3bc39f3bf3b73c03b739a3b83a1⟩,
⟨39603980,40145725,128,0x3c03a63b03bc3b03893c23c73b53c83793983b63983803923c53973a03af3ac3c03a03b43bc3c13bc3c23b23a43a239f3c93c33ca3c33cc3983a03bb3a23b53a23c53a53c63b339a3a33c73c03c83a338c3c23cb3813b13ae3bd39339e3ba39e3c43953903b23933ac3c73b93993c03993a93aa3c13b63b33b03863bc3863b73c43a13c63a13953b83c83bf3a53a438d3c03a23a83a33c33a33ac3bc3ac3b63c43b63c53b63c63bd3ac3a63c83a338c3a73ba3a73ad3aa3bb3b83a93c23683b1⟩,
⟨40145726,40690490,128,0x3cc3a43ba3a43cd3ac3bf3883d03c33b337b3af3b13c73ca3b83ad3c83cc3a53c53c13cd3c23ce39f3a03a93bf3b039c3c939c3bc3b73b43763bd3ae3cd3aa3c53b33ac3c138c3c23a73a83b13c93be3ca3bf3cb3bf3a23b63a23ba3a23ad3ce3c83d03ad3c43c03bd3b23c63b238f3c13b03c23b43ca3b43cb3b03cc38c3cd39c3d03be3b83a33b33b53ae3a53c53ba3bc3c03c63c93c63ca3853cc3b93cd3b93cf3b93bb39b3ac3c73823743793bf3b23b43c43c93c53ca3c53cb3ad3cd3b8⟩,
⟨40690491,41241958,128,0x3b03be3bc3a93b73a93d33bf3ca3ce3c23a93cb3cf3d63c43d73c43d93a63db3c53cc3a63c73a638e3a43cd3b23c83d33c83d43c33c93a33c03ce3c03a13ca3cf3903b83a63bb3a93a33b63be3a03c43bc3d33cd3d53863d639d3ad3ce3c93bd3b43a43ca3c33b93a73b13a03cc3d13cc3d33943d83cd39d3c13c43c73c43b53c53cf3c93d03bb3c83c63aa3b03d23b03d53b03d63cc39f3b03c339c3a139c3b239c39f3c039f3d03ae3c73ae3ac3c43d23ca3d53ae3c83cb3c83c53a43a83b9⟩,
⟨41241959,41793017,128,0x3d439c3be3c53ab3db3c339c3b13cc3d63c13cf3dd3cf3d13c93e03c93c13d83a43c73d33b13d43ca3a43db39a3cb39a3dc39f3dd3d639b3b33ae3d73d13b03c03b03bc3b03d33c93d43db3b43a43ba3dd3ba3bf3d63a43c13ad3ce3d13bb3aa3cf3cc3db3d33d03d43dc3d53dd3a43b23b73c93b73b23aa3b93d73ca3c03b93aa3c33c63c73ce3af3bc3d33cf3d53d03cc3aa3c83c13d63b83d83a63b63a63db3a63c43d23ce3cb3863d53cf3c73d038a39c3a93ac3d83ac3c83ac3db3ac3cd⟩,
⟨41793018,42348043,128,0x3d73af3ab3ac3b53bd3d93cc3e13ac3be3dc3e23af3e43c03a13ac3ab3de3db3ac3cf3d73cb3df3cb3d83cb3e03cb3e13cb3cd39d3d93b53b73763da3dd3af3de3c93cc3db3ba3d33df3c13e03c13e13c83e239e3d83d53b33dc3d93cf3bc3dd3cd3de3da3a63d13df3db3e03d23933d33b43b63d83d43be3d53b43bd3b43dd3b43c43da3cf3bf3e13bf3d03db37c3ac39a3d33d73dc3d73a13c63dd3c63de3d93d53c23ce38a3a63ab3d63ab3d03d23ca3cd3d73dd3d83de3c83d33c43e13c4⟩,
⟨42348044,42908585,128,0x3d73e83d73e93e23ea3c83eb3dc3db3e43b039c3c23e53be3d43be3dd3e13e73c23d53c43e93c43ea3be3eb3be3da3e33c93e43a13dc3a13d83df3cf3973e73e03d03e13e839e3d93ae3ed3d63de3ae3d43e33bf3e43d53b53da3e53a53e63df3dc3a43e93e03ec3c63d83c637e3bc3de3e33d93bc3d33e53a73e63d03e73d03ea3df3bc3da3dc3e03bc3e13bb3cc3953e23dd3e33d83c13ca3c43c33e73d23ea3d93c43c33b33df3b33e03b33d33c53a939a3e33a23d03a23e73de3e93de3af⟩,
⟨42908586,43470871,128,0x3ef3c339c3dd3f03e23df3db3f33db3f53c73cc3ec3e73e33cc3de3a53af3e83ef3cf3d73ea3f23da3f43a93d83eb3e63ec3d53d138a3bd3d93e43e03ef3e03db3d93de3e93f03e93f33e139d3dc36f3c83c53ee3c53da3c53ef3df3e33c53f33d83e43e93cc3bd3d63e13d63eb3cf3ec3cf3d93d13ee39f3ef3d23e23943cb3e83e33e93cb3df3bd3a03da3eb3c73ec3c73d73c73ee3de3d83e63c93e73b73c63e23e83cd3c63e33ea3d53c63e43eb37a3ed3953e03b43d23e63af3ca3d03b4⟩,
⟨43470872,44038344,128,0x3f13fa3db3fb3db3c63f33e23eb3c63e53d63d03e83f43e83ec39e3d83e93d83bc3c83f03ed3e43ee3f23ee3d33c83cc3c83b33de3df3de3eb3c83ce3d93f93d93ce39f3e03e93d43d13ee3e33db3ea3e13cb3c93f43e73f53e73f63d53fa3dd3883c63d63f03df3f23dc3de3da3e23a53ea3e03f63e63f93e63943e73ae3db3ec3db39a3dd38d3d43ed3f43e53f53e53d43b63ea3d13d73ef3d73e63d73dc3d53e03eb3e73d83cd3e43f33e43da3b43f63ac3d23ed3cd3ee3cd3ce3e93aa3ca⟩,
⟨44038345,44610554,128,0x3f63fb3e63e83b73b63e23fe3f73ff3c64003f84063f93da3fa3da3bb3ea3d93e53f23e53fb3ef3fc3f63d93993ff3a93ed3f73ee3f93e83fa3d33e63d33b93f43f03e93fb3e03ec3f53fe3f63ff3f64013d63dc3ef3d73f73f33f93c73fa3c73e53db3c53e33fc3f43fe3c73eb3f63f13e43f23d13e63e93ac3ef3f33c73da3c73e73fb3cf3fe3cf3e03ed3d23ee3dd3f63d93d53f13d53f23f73eb3f83eb3f93e13fa3d93e33d23fd3d23dc3d23cf3e63e43f43a03f53ea3f63df3e73f03f9⟩,
⟨44610555,50823144,128,0x43142e40d42940d43442743b40a41c41a41743f41743742243243c44043c43241744241143943d43941c428435a303ec3f73fb4023ec3da3d94043fc4063d63dd3ae3f33d43c43f63c43ff3d74003ef4023cd3e53fb4043eb4063eb3e53fc4093cb3f83f43cc3e43fa3fe3ea3de3f33de3a54023d53e13fb4073fb3e13e63f03fc3e13e23e83ef3f13fd3f23fe3f23ff3d83eb3ee4023e94053d83f63f33d53fb3d53fc3dd3dc3f73fd3f83fe3f93ff3e44013fa3f43f13ef3f23c23c43e63e8⟩,
⟨50823145,51437158,128,0x40143943242442e44742e44842e44a44044b44042444143042642542a43e43d43f4423fe43743b44541a4483fa40b3fa42b44142f42940b43c41844243a44343f44441544542844742844a42841343b41143541144041141843841842644242642c43443c43444743f44943442441343d43a3fb41342542f43242f42d43b4183ee3f442742941142e43143941940e43643343d4163e84413ed42a42c44242c44442c44642c41643241640642643f42643843543942b42143d417436425431442⟩,
⟨51437159,52054715,128,0x44f43245142b45342b43044940c44a44342343e43a43144043f44b44544d42d44e43c45043c45142d42344741c42141343d44244a40541e44444b43344043e44e44544f43342a40a42744743a43443244941f41344242c42244b44344d43b44e43b45143b43d41743141743941742944740142442d40842644b44244c44245043543342643c42643741143d44644143b3ed43e43841143044e4424274434273f542143a42b43544044844144944143542b42943d44d43342942142d40f401434⟩,
⟨52054716,52678548,128,0x45541345644f45743944244140544744345243b45344b45444c44944d4553ff45644545943742d44f42d45042a45144245343144144b45444344844c45544d45641644941140343444a44f41444542643b43c45243c45342645442945544b45644244744242844c42841f44844344144e44944442845042845144a42142843643745442845542843a42842144b42944c44644d44742342143e44844f42945044943f42943844045544a43c44142543b43943340444b43d44c43d42642b44e447⟩,
⟨52678549,53307721,128,0x46045644544e43f44243141b45445742e45842e45942e45a42e45b42e45145545e44c46143144443845242e45342e42c41042845743245843245944045a43245d44146042c43645544242c41d44c44a44d41d42844345740445944445a42645d45445e45444742e43b40a44f41b44845544840643745642f44542f45745245842f45a45345b45345d43744d43743c44a44145444e42f43444343a45645042043d45745145845145c43442f43d44b45244b43d42443444c43442f40642c44a42c⟩,
⟨53307722,53942817,128,0x45b43e44546345c46545d45244546741b45341b45745e44842344045f44045045945044042c45a46244945645446445446544946645b46745b43744943745d45144043743f42844142844e45245f45246045244145846143545545946445946545946645344145a44144644a45b44f45c45641245045441343141344245146245746345746644544245841842a45545244e45b42e45d43d42a43545e43146044446144446444445444441245744643b44745144d45a40345b42c43e42c45e448⟩,
⟨53942818,118119350,128,0x4de4d34e74bd4e84da4cc4ca4eb4ca4d14db4df4ca4ed4ca4d84a34ef4e44f14d54f34e5a39a38a37a36a35a3447e48a47b47349348b48848748948147148d47148e48546b47147247c48f47c49046d48347649248a47a47d47f48047548c47748d47848e46c47047948148448f48449048549147446e47b46f48a482486a33a32a3146443745442542044b45944846844846a45f42844442846145b45344f46245c43c3f646545046645045743046845e46944645445f41641244e43e445462⟩,
⟨118119351,119063884,128,0x4f74d74f94ee4fa4c24fb4c24a64e34b54f04d54f14954f24e94f34e94de4e14cb4b54e54db4f64dc4f74ec4f84dc4f94ed4ae49e4d04ef4ba4f04ba4f14e74f24e84c44d44d74ea4f44e04e44eb4f74ba4fb4e14de4ed4d84d54d24e24e64ee4d24bc4cd4ef4cd4f04ad4a94df4f34df49e4ca4f44ca4f64b24fa4ea4a04c54e44ec49d4994c94d04d14ef4e64f04de4cb4ce4f34c04f44d84f84c04db4e84dc4d24e34a84c64ed4c64a84d64ee4c84e04bb4f049b4cd4e64f34bb4f449a4bd⟩,
⟨119063885,120014339,128,0x4e94ef4ea4ff4f55004c85034b34d74eb4d74f74d04e34c14f94c14c34f24ec4b74fb4b74fc4d84e44e74fd4e74df4d84ff4c55034e84c34f64ef4a94d14c14f04f74d64c14f14d34e64b44b64bc4f34fc4b64e34b65014b84b44f44b44b64d94f54d94b84e44e84ef4f84f04f94df4e94df4fa4e54ea4f14fb4ba4fc4bf5004f24be4e64a44a54ec4da4ed4ce4d04f64e34e04ee4f74de4f84de4e74ef4fa4be4e84a94fe4e44ca4be4d14af4cf4af4eb4af4ba4d44ba4c94ed4f64dd4c94d7⟩,
⟨120014340,120970288,128,0x5064d45074fd4b64e44bf4ff4bf4e04fa5004fa4f449f4dd4e75024e74ec4fb5034e74ec4c84f54da4f64da5064fc5074e84a24f24e14f34e64df4ee4e94f84fe4a04ea4f95004d55014fa5024d55034e24eb4b35054fb5064d54db4f04d74fc4f54f14f64d94ec4de4ed4fe4e54ff4e54f24f84f349e5024f94c24ee5064d84e94e64ea4fb4c24ef4f44d34e34fc4d64dd4eb4f04f54fd4d64bb4c54f14da5014f75034f84bb4ed4f24f94f34c54e74fa4c34c54cd4d24cd4cc4ce4fc4ce4c5⟩,
⟨120970289,121925802,128,0x4bb4e34e24d25034e74fa4f54f350b4f350d4ca4dd4ca4d25044d24fb4ff4ec4f05065004ed4d94aa4e450850250950250a4ea50b5034d84b94df4b94964eb4f54e54f64f34ff4975004de4d55094f750b4f04ec5024b35034ed4a14da4f94f44f149c5054d74ea4fe5064b14e04f55074f64f25004f34cf4eb4d34d04ef4e55034e54db4d04df4d04f84d95044d95054d05064ec4dc4f45074fe5084ed4fa4ff4f14d04b74b04d84d64fb5014d85024e95034f24d24ea4ee4fc4ee4f3504498⟩,
⟨121925803,122884027,128,0x5014f74f44a550a4c74ef4ec5024ec50b4f84e94f350d4fe4ea4f950e4ff50f4d75104cd5114cd4f64bb4cf4d44f150a4f15014e64ee4e64da50650d4cf4d14d650f4d65105075115074e84f84de4c54cd5084cd4ca4fc4f35044c54f54dd4f650d4d84d94e550f4d85104fd4d94d84ca5074e34f14fb4db4a44eb4ee5094ca50a4f44f850450b50550c4e75004c850f4c84e65064f24c84d04f55025074d54c84c34e44ed4f04c34e94c34ff5045105054f14c35004c34e54c34da4ee4f9507⟩,
⟨122884028,123848420,128,0x51950e51a4d04e650f4e64ed4ef4e44ab5074ab4b14eb5134eb5144eb4d14e05164ff5174ff5184ff5194eb4d94f04f74c45094c44e850050a5104a84de4ee4de50b5124cc4c250451650451750c51850d51950d51a4f94f65054f64d34cb50f4fc4dd4ec5104ec5064ec51150a4c54be51550b5164ed5184ed5004f74944fd4fb4f84f050e5015054f050f4f04db4e64e75025114f55134f551550a51a4f64e450b4e44fc4ff4f14ee50c4ee4c05074c050050e4dc50f4dc5104cf5054e2515⟩,
⟨123848421,224264269,128,0xa40a3fa3ea3da3ca3ba3a5094e550550350050750a4fa5124fa5134a751450e51551b4c051d4fc50f4fc51f50b5205164e54fc4b151850850651051a4f550c4fe50d4e84d75094d74ff50251251b50451c50451d50451e5044d44f64d94fb4d95055074e850f51750f4ac4d951a4fd5004d94a85084f34f451b4f451e4d94c64d44ee5154ee4fa5015164f75174f75184f74fe50f5194f74d95074d94e950551051d4f84bc5034ec4ea4f551250d5134fb5144fb5154ec4ea5005165064fd4f6⟩,
⟨224264270,252878934,128,0x59056556157452157c59153b57156d59358d56758e58157559557556755258652559756e59956e59b55253456658757d58858f58959058a58455d57e57259157259257255257a57752659557358558e54d57b59953356056454d57c58657455855753f58f58759058855a57857557159258b56857959354d55a54d59655b53c58354955656555655e55c58055c54957256f58f56f57b53557358756c58859158156c58959358a59556659756656156954f55f54f58d54f58e54f58257d579a41⟩,
⟨252878935,254269706,128,0x57d57458a57457157a58b59e52a5a259552758c55259658f56c57b56555258058258058658d53859857c59958353b59256856a59d58759e59359f5885a057056856a56859457259556054853f57657356758558c54659759057752f59953556b57a58d57a57e58658e55354757452b58257f55c57159458058758458853c58952954555e58b56256358f59856259a59058c55e59e56255358555355156959256f53053858657055557655257754156a58756a59758459858458957f552580552⟩,
⟨254269707,255660702,128,0x52459055353058558a55355255857555e59152358c58656557257b5985a15985a259857b59954a58f54a58758e59057c59b57c58857c57352956952358a57659e5825915715925775a05715a25775a35775a655256e52659356c56259a56256858459b55056655059c58d56657a54558e59e56759f56758756f5a256f5a554359157b55259857f59957f59a58057c57858257959d59558357358657359f5735a05965a157359055257658457658e54154f57759757756d58759859259955359a⟩,
⟨255660703,257057828,128,0x5a258659055556559d5975355a657159859557d59e59953f5a95815ad57b59157b57859659258858d5765795a159b5a258e5a358e58956b58a59c5a45745a559d54756157c56f59756f5a756f5ac56f57756b58459559958654453655c56355c5a25915755925455445a658253359d58758d5aa56956657256658e58f58356658558959f56659459056d5995a055355258b5a258b5a356654a5325a659b59657b57358458659157e56856e57c57959e57f57659759356a58d59857759958e588⟩,
⟨257057829,258457753,128,0x58958158a53f57e5ae5a658e59b5b258358659559753e5735715925715a059c57359d5985a75625a85a158f5a257f5995aa5a35ab57358c59a5af5935675a556758758556f57a56256959b5695625405685a05a758d59552859d5a15aa5a15ac5a254d5a35ae58e5b25925705995685a45825a558259a58258658f57b5685545415815905a758c59b58c54b5a05ac54e5af5a159457e59c57e59d57e57c5555585a452259959e59258958059f56c56a5a95845aa5845ad58456c58b59b55855c⟩,
⟨258457754,259863552,128,0x57c5a159e5a256c56d58b5ae56c58e59355d5985b05a757e5a857e5a95b55995b655b5825855ba5855a65aa57e58557e5ac58259a5825ad56d58156d56c5915ae5875a15875af58759559e58f56d5a35885b55a75b65975b85975b95a853d55456158356c5985a557f56c5ad59c58a59d56258d5ae56c5805865b05865b25865b35865b45865a258e53a5a75765a952e5785955aa5955ac5a45ad5a553658f55757b57d56e5b259c5b357b5b857b5875485885625a256259a5a95a352f58959e⟩,
⟨259863553,261274966,128,0x5bb56b5a35b05bd5795aa5b15bf5b25ab5815c156d5935b35935815735b45ad5b55735895605965865b85825a05ae56d57f5ba5a65bb59857958f5915b05a15b15a25b25925995aa58d58b59f56d5b559c5905ad59056d5b85855b958558e56d5ba5ae5bd53957b5af5a85975a95975a05b057b5b153758c59659e5aa5b45a15b65ac59858857d5ad57d5655bb5655bf5655945ae53b59158f5655a759259a5b05a85b15a95b25955b35865b45a054c5ab5b75ab5b85905b958d5ba58d5bd58d⟩,
⟨261274967,262687989,128,0x5bc59e5bd5785a059a5645965bf5aa5975ab5975b859059259d5ac59d5925b05a559059f5c55925a15a65b25ad5a25ba5a75bb5585bd5a356559856e58a5bf5b65c057a59b5505af5b75c15b85c35315785aa57859e5a057a5485a45b15855b25855345bd5b35a659c57e5a15be5b45bf57859f59d5595b65c158d5c55a95ae58f57a5555525635525aa5b05ba5925bb5b15ac5b258752d5be5b35bf5b35c054a59e5b459e58c5995a75995695795b75ae5a85815a957956659f59c59a5ba546⟩,
⟨262687990,264104373,128,0x57a5b95be5c65b35c75aa59e5c059e5ab5ca5ab5cd5b45895ac5af59c5895445855c15bc57a5b05c458a5c55a95b758a5b85b15c75be5c856f5c95bf5ca5bf5cb5855b95825a15785ae59b5a25a55995825ba5b45915c15915c35af5c45bc5ac5965c65965c85a75ca59a5b75b05b85bf5975c058b5b258b5a95a05425785b359d5c15ba5c25ba5635ae5c45ae5b45485c75bc59f59558d5a15a55a25ac5bf5b85b059b5a35b95b158f5b258e5c158e5c358e5c458e5a95ba5c758e58356a59e⟩,
⟨264104374,265523163,128,0x5ce5ac5cf5ac5d05ac5d659e5525c65a859459d54d5b95a35a65b458b5ca5c25b55c35b555b5cc58b5bf55a5cf5c55d05c55d35c55c05a054055559f5c65495c75ae5ab5955c859559a55f5ca5c15935b95cc5c25a15af5d05a85b45c45be5a45a25a95b55795905ba5b65c656e59c5a35c85845b15845b25b75cc5b85cd5b85cf5c158d5ae5795845b35b956a5c55ac5a75bf59f5995af5c05c659957a5965c85965a85ad5865b65cb5705bb5705b05a15bc5c155f5c358c59a5a558e597570⟩,
⟨265523164,266951165,128,0x5d15995b65995d45c95d65ca5d75ca5da5995de5995805ad5805cc58b5ba5c65cd5b75c15bf57d5b85ce5975c35c05d05c85d158b5d458b5d556d5d75925db5975b45c95b45975c55ca5bd5b95485aa5b55975a75cc53e5cd5b65b159a5ce5a55ac5c75cf5a55d05a55d15a55d45be5d65be5d75be5a35c85a35a55a35bf5915775705c058e5b758a5a05c559a5b35af5925645705cf5b45d15c65d25c65d75c756d5655b05c85775be5c25be5c35c95aa5985ab5a75b25cc5c55cd59e59c5ac⟩,
⟨266951166,268381988,128,0x5c85a75d754d5da56b5db5985dc5ce5c95755925cf5df5895e05985e25d05ab5d15955895925a25cb5a25925d65ac5ba5b85d75b85d85955da5955db5c55dc5955ae5be5df5ce5bb5925c95cf5415b959f5d15c15d259f5c059f5d459f5c65b65925cc5c75a35da5a35a05cd5dc5cd5dd5af5df57c5a057c5925ce5925c55a75cf5ba5aa5a65d25ca5d45825d55825bf5bb5d75bb5d85bb5da5bb5db5c15dd5cc5de5865b05865c05cd5c05c25875a85b95b55995a95c85a95995c45b15d0599⟩,
⟨268381989,269816889,128,0x5dc5b359f5d25dd5305a25be5615c95c65495df5d55ad5bf5ad5c45e15d75e25c55e35d95e45c55e55da5e95c057a5db5d05dc5c85dd5c15aa5d25de5b25775d35a05a85af56d5e05d65e15a95e25a95e45b95c65a959b5d85ce5d95b65da57b5be5c75c45a45855ac5bf5d05bf5bc5cb5d15cc5d25df5d35e05d45e159e5e259e58f5d65955b05ae5b75955d85955c25ce5c35ba5985c65dd5cf59855f5b15d05b15b55df5b55b15d15e05b55e15d25e45b55cb5d35cc5685a65bb5b25d55b2⟩,
⟨269816890,271258590,128,0x5d45c85e15dc5b35ce5aa5c05e25c05d55b05cb5b05e45b05cc5de5cc5b05b95c45a55835e75915e958f59f5df5ea5df5d85d05ec5c95a55e05c75d15c75985db5a95a15d35dc5e25ab5d45ab5e35dd5985a15e55ce5e65de5e75de5e85ab5d65c25ea5ab5eb5c85a95be5bc5c35bc5ab5cb5a55b75e05d95a55da58a5b85af5db5e25c65e35c65c45dc5c456c5e65dd5e75dd5d35685c05c75ca5635d556359c56359a5e05d75585d85e15d95c85cb5e25bb5e45db5c25a25e55a25e959c5d1⟩,
⟨271258591,272703360,128,0x5d05f15dd5f25e65f35dd5935be5bd5e95d75a25af5de5d85ea5af5d25d95925e25bf5b95b15e35d35ce5ec5e45df5db5ee5db5f05db5c75af5b15e55b15c95c25e65e05dc5d55cf5d65dd5cd5b45b25ea5c05b45b25d052c5de5bb5ec5a55d15e35ee5e35f25e45d25da56d5c45df5e55b55e65d45ce5c65e95e05b85cb5735cc5ea5ad5c55e15bc5d55dd5c15ec5955f05c75c95e25c95be5de5e35ae5d75d05905ca5d85975c25d15e65df5da5845c35d25c35415db5e05ba5d35c85d45ed⟩,
⟨272703361,274148755,128,0x5b45a75c35f25da5f358b5f55a65f65eb5f85bd5f95db5d55a65e75d05e85a65be5ed5e95e25df5ee5df5ef5515d15ac5a65ea5f25ac5f45d75b55ce5f65ce5f85e05b55d85b55eb5995ca5995b75995c15e65c15c85ed5e75c15e85a759b5cf5e959c59b5ac59b5f35d55f55a55f65ea5c65df5c65d65e35d65c658c5dc5875bb5955dd5e05d15ec5c75d75c35b05cb5f05e75e15e85d95cc5f25de5f35e95f55cc5ce5895da5d35b05ea55c59a5e35bc5ca5eb5a25d55a55c45dc5c85e55f0⟩,
⟨274148756,275598942,128,0x5cf5b65c55ea5ed5d45985b65d85c25e55f75e55f85e55c95ee5c95ef5dd5b85f95805c25cb5fb5b85fc5f15c25da5a75f25a75f359b5e95e35b85d55f55de5895e45f65a75d15ed5f85ce5ea5b15f95ef5d25f05fc5b65a35a75cd5f15bf5c75bf5f25eb5f35bb5f45e25f559e5d95885b25e35f857c5e05ed5f95e45fa5e45b25de5b25ef5a75f05d05d55b25c15db5d65a75e55815f45eb5f55d15915c55ca5dc5df5d25bc59f5e959f5c25dd5c65e35d85ee5d85ef5b45f05b45e45e05d4⟩,
⟨275598943,277051234,128,0x5f15e05ea5e05c25b16005a95d05e65d05b15f35c55e35ed5e35e75d95e85f55fa5c35ce5e45fb5c35ef5da5fc5da5f05f65fd5df5fe5856005f75d65f85d65b35f15b35935c95f25e55ea5db5f358a5e25fa5bc5c65f55e05cf5b75c85e75cb5fe5cb5ff5e35e85f659f5c85f05bc5d45eb5dc5cc59f5ae59f5f959f5ac5dd5fa5f35ac5c75da5ea5fd5f55fe5d55c15c45ac5d65d15765cd5f75cd5f85f05de5db5b85d25e35d25eb5d25b85b65e45f25fc5f35fd5f35fe5f45ec5e15d75f5⟩,
⟨277051235,278503568,128,0x5a55f05f55b15fd5e45de5c35e85905d15cb5d95dc5a55cc6005cc5ed5e06015f25f75fb6065d66095b15e25f35995e55965f45ee5775965fe5f05bb5ea5e65d35ff5df6005db5e75fa6035f16065e45e85aa5f75aa5de5f25e95fc5cd5f35b95ce5c95f45d85eb5ee5f55ef5ff5b96005d95e55f06015f06065825c85b95d55ea59c5da5e65f15dd5e35d65b95f85b95e75f25e15fe5e15b15ed5e45936005936045f95b15cc5db5ee5b15ef5eb5fa5995f05b15fb5b15a15bf5fc5e55e25f7⟩,
⟨278503569,279965109,128,0x5f16095eb60a59360c5ff60d5c06115e75ea5c05fc5e85f65f95f65db5696015fd6035ef5c05d15e25f76065fe6075f85f45bb6095a060a5a560d5b96115b95b75b65966005d55de5e35d95796015d66025b05b65f66045dc6055dc6075dc5e65dc6095dc60a5fe60b5fe60c5fe5d25e45fa5d65f35f85e75915fb6005c25c95c86015ec6025ec6035e96045d36085fd6095fd60a5d35f95d35f15fe5cd5b25935a25eb5ff5eb5ce5c05e35f35c35fb5c35e16015c05ef5f46045e66085fc60a⟩,
⟨279965110,281432333,128,0x5e960e5e96105f76115f75bd6045a75f16126056156066176075b45b96005fd5bd5e05d65e45ef60b5d660c5d660d5d65fe60160e5d66105fb6115f65ec5f05f35d66145e66175d65f96055d96075ff5fc5cb5f75ce5e86005e85ed60a5ce60b5ce60d5de5f15de60f5de6115de59a5d35fe6025dc5da5e96045e95fb5d06055f26075d06085d05e15d05ef5ff5e55f960a5f360b5f360c5f360d5e360e5e36115d06145ec5f75f45f86015c65fa5cc5f55fe5dd5ad5e45e66075e66085cc5ed⟩,
⟨281432334,282898267,128,0x6085f361c6115c15d85ab5b35f65b95fa6015fa6125a860260a5ca60b61660b6175e15fd5f15d960d5e75b461b5c56055f75f960f6066105ee6115e85f86085f85ba5ec5d46126096135a46155e36165e35fc5eb60260b60360c57060d5e55ff60460e5ed60f5ed6106056115b05da6076006085945b06145fe5de6096165f95de5df5ca59c5ab60c60360d6035ee5fc5ee5cd5ef6046105b55e25f25e25cf5e75fd5f06086145cd6175f36185f35f66095dd5e15eb5fe5d760b5d760c60157c⟩,
⟨282898268,384129766,128,0x69463768267266267d65d63e64566567868967868a62467e64565b64568b66368c67964267a68d663667a45a44a43a425ed61c60660d61461e60761f5f85c85d65f96165bc5e35df5e860f5e85df5f36116096025d66035db5dd61a5dd60a5dd61c60461d5fe60b61260b5f65f461360c5a05db60560d5f15d66175d65fa5d66085ee5d361054c6016195eb61b5eb61c5fd61e5fd5f76025ff6035d85f960a5f05fb6135fb6145d360460c6045a161758d5fe5ed6065ed60760e5b560f61a610⟩,
⟨384129767,385847332,128,0x67763966d65c69568269868269a65666d65666068c66067166065668864d63365c62c68e66e68f66e68363369066a64a68969265b66665b67b65b68564866c68b67667868667467368262064567764566368e66368f66364b65e67a66963c65769265769467f68365e69865765866467165464865a68465a68563a64b63a64868067c68d68768166166e66168268864a62267864b69467665f64b66a67e64268a68367364265966f65566068b66068c68466662164168668e68765167b65c63e⟩,
⟨385847333,387571785,128,0x69c67869d6236a06286a669068365968b65967d69167d69266269366267966f68168d62c66669566669668469868569a68568968e69b68e69c67e69e65e6a068f6a268f65266267368664e69064e67464e67066d69264e69364e63a68c64b65367167c69564e69868d69968d69a65069d65067565067268e66366568968468a65964864a66864a68264a66b69266b69462b62565f69568c69668c69768c69866c69e63063265f65364566f67363263764e63067869066768468069268169364e⟩,
⟨387571786,389299869,128,0x6716846a76846476956aa68563a69767268c63a67967d67a63a69c68969d68a68d69262969369f65a6a16836a365a6a465a68e67568067568162d65969565669765969868268b66f69a65669b65668567b63d64863d6916a06926a267c68d69368d67c6a66946a868a66a66867366864167068e67d67969563869767a65963767463769c68069d69069e68169f66e6a166e6a366e6a566e6a869167e66e67268268467668d62666968967565e66c69568e69668669868769968f69a66c677678⟩,
⟨389299870,391031191,128,0x6a966c68866c6ab65967d6906b26a168d6a265d68469768569869169969269a66068e6a766866069b69468f68b67e68662e68769e68768368062f6496896496a266666567c6656966a56976656986796446a76996a869a69163b67a6756a969b6ab67568468e69469d66569e6696676346a06346a26376a36776a46776a56776a66956906966896976a76976a86706836706a96996aa6996ab69a66768067e67069169b69167069268167369d69365d66069f66068e6606a266066566e6a464f⟩,
⟨391031192,392768166,128,0x6b268a6916a86916956b566368c69669f6846a06636936986a16856a26a96946996a369a67967c6a463e67a68168d6636836af6776b16776b36776b467769d6776866a763666168766166f6746a068e69169668b6976926aa6a268f68869a6786b06a56b36a66b462768466b69c66b6856a769d6a869d64e65567e69e66b64c67067564e6a06aa66e6ab6a16966a26836a36ae6a36b16816b368668368168e6876996a569a6a664066e67969467666169b6a769b68c69c66e68968266c65d69e⟩,
⟨392768167,394506088,128,0x6b66ab69066e6b766e6996826bb6ac6bd68265168e68c6546706ae6706b065167769c6876916b369167769267767b6a567b6956aa6b769e6b869e6b96ab6ba6ab6bb69367968d6646ad6a769f6696a066967c6996a169a6b06646a266468468b6a366468066468567f6b867f6ba69c65e6aa6a56696816ab6a669d64e69167d6ad6956836716736976af6a86b067169f6716b26986946866b46786b66996b76716a269a6736716a36436356906636ab6a569c6a66ad63f68868e6ae6896b16a7⟩,
⟨394506089,396251614,128,0x69767b6c167b6c36886a46886ac68869869e6856b56856b668567b6a568f68565b6a66b767a6b869a6836af68367a69f6b06ba67a6a06b16bc6916aa6b26c06b26c26756696926a166c6ab6896a26a86476936a36b66ac64067c6b76966b86966866906ba6a56bb6af6bc68c6be6986c268c68766968e6b266569969f69a6a06b468f67867f6b56316766a26766ac6916ad6b96656926a36ba6a36bc65f68d65f6816ae6846a46846b069d6956936b16766b26a96b36946976896b466e698669⟩,
⟨396251615,545265016,128,0x6ce6fa74273a7227136f371972372f7446fa7456df7467307477307356fa74972074a72074c72072473ea49a48a47a466936c46936b267069f6a66b368e67f6ba67f6ad67f69b6b46bc62a6bd6896be68968f6a26bf6b56c06966c16b66c26966c36896ae6976c464769d6aa6b06a36a86b86756b96756ab6806a46806ba6b36bb6806876576a568b6bd68b6be6b46ad68b6a665d6c36b56c46b665f6796936516ae6a16466b86b06b969469569c69067b6846b26846a86bc6b366469d6bd67b⟩,
⟨545265017,547318368,128,0x74a6ea72372074d6ea74f71a72c74272c71a75171a75371a75571a73371673471672473673d72870c6c77257377407466ce7486eb72f6ff70172673072e74c72e73a71374f6eb7516eb70471472b7076f97197176fc71c70e71874571870e73d6fc72273673474772c6fc72371f6c674b71d74c6d874f6e175372470974172f71e6e872d73b72573c7427297257306e672a7356c570b7106e071674673174873d70672b74973f74b74074c74074d73274e6d0727733727734737711738741739⟩,
⟨547318369,549377557,128,0x75a73d75c73e70574a6e470873174c72674d72673572672974374f7446ed73272a74575074572a73b70873c70873370871675474675574670d72d75774874170571d72772f71f73672e72b74a72b74b72272073074c73774d71e74e7236d96fd7507437217447407397536fd75572475872475a7246d670e6e373c72873274174971b73371774a7177346fe71974274d74274e72a74f72a72673670071875272f75372f75573775774473f73874070b72772b7157486cd71271f73b73573c741⟩,
⟨549377558,551439493,128,0x74a74374b7447316d170f6f971375874d72b71372474e72471c73574f73571374673973d72e75e72e75f75076175073e73374871c6d67426f47136e970370b75470b7556e971473072874b75772c75871a71d72675a6fd6de6d276074f72971f72a73772a6c871075174773874872073d75373d6f473e7547227327496f473f75772372174a75974b7216df75c72b75d72b73b74c74374d6eb6e774574f6fd7197077507077157077367467526e170a7487546e173772875772875870873873d⟩,
⟨551439494,553506502,128,0x72a75f74774e72a72774876173476275676375776473476572a76673871175872770d71175975070d6cf73974375a74373975175b74475c71174171174a73d6f573e75e73e75f75472475576075576171176573f70274674e74072b71d74f7587027366f27317026e175075a6e471575171e6e575d74373875372874472873574a73576273576671873371871572f73471f6fd75674d72c6fd73e74e7586cb73074f70272975a71974874275c7506db6fd75e7227617527656fd736723703754⟩,
⟨553506503,555571270,128,0x73772874072274576774572270976975071371d74a71674b73975871672970375976072972770076274c76374c74775a76574d76675b71974e76771475570076b74f71e73673c70074975d74975e6e473f7577507036f073073774a71f70d76470d7656e876670d72b75a72b7036f274c72072d72074d7546d57556cc72670472172e75673d75774374176074176174976275876370076575974570076771c73671c7526fb71272c75375c72372f70472774672773374d75575d73775e737727⟩,
⟨555571271,557648054,128,0x76675372a75d72a75e72a6fe74f71a73b75f73b72c73573d73c75575a73e76876076974a74674b76b74b76c74b74676276e7187737186f176471c76571c75775173f74876674871872573871c71a75d76775e74d71c74471c75975371871c76870476a6e276e76077374975a6fd72f75571073275c76475c72171070475074a71372671373374673675173d75d73d75e73d71376974776a74776b75f76c75f76e7527216f573e74873473c72675374d7617347417266df74e76374372d73f765⟩,
⟨557648055,559724747,128,0x70e74970e75274e6d375774076f7407707407237677606f674f75374f71477671477971473672b76373576476874775471674376575575076b7286f576676d6fc75f6fc7726fc71a73777473d77576777671674d72f76072f76175270870674e71f71a73872776975872d74f76a73273f76572474175d74675e76677174677371a77471a74b71a7297507297336f375b74373476073476175c74475172e76975776a74d75273a76c72576e70076f76577076577176577375877575871a72a753⟩,
⟨559724748,561806725,128,0x7397627676ec74f74a77a74a77c76d77e76e78076375e72a75676470775370772f73f77375f71a73575c73577473573676873676977573172f75872f73577875077975075476077a76077b76b77c76073673172f74075574074176e72a76274d76f72a77172a77272a71675d76475e77475e71b74e7656d877876975b75677d74f70273774a76b74372e74b72e74476d74475874472e6c977172277375475972274272272675576370a7776fe77971677b75d6e076976574d75a76a73975f766⟩,
⟨561806726,563895052,128,0x75072d74374d77074274476277276973777a77377b7377406e777e76773b77478077475575178175178375f78575176b75172672376c72374875973b74a72d74576d74576e71f74f74b72d72376672377077a77171f77276877377e77377f73c76973c78273c75375675a72d76a72d73875d73877573872d75b77676377770575076475074c77972270a76e75f6dc77a76577b75477c75477d76f77e75478077078277174974d6d47556ea73d75973d7697467606f17616f174377674377876b⟩,
⟨563895053,565986025,128,0x75d78275d6f475e78475e75c74678676c78776c78876c78a74678f74674975974474c72d76d74170576377e73977f76874d75074d7777127787677567717567837197367457857657876ea78f73d75a73d74e76b76077a75477b76176c6f473375b77d6f975875577f75576e72473477778277770c77876f76878671a78c76975976375f7217347646f176a73a77a73f72c75377c75376b77476b75377d75377e73f76c73f78077578171178376078477678577676d73476e77775776175775a⟩,
⟨565986026,568084897,128,0x78472476b77c76b71378577378676477877d7876ca78a6dd78c77f72a75378e75379178079278070177476076873678176170c74a75e74a78373677571c78477a72f71c76a77078677c77677178872978973673977278b77277776278d76278f76279177e79374072074b76b6f97337577797146da75175478274f77473976473978476d73676e73677a78673976877b78877b7896ed74277c78d76779076779276772c77d76572774277077777f75877175875b77878076a772742761742773⟩,
⟨568084898,570180848,128,0x77d77979378479475572d72c74377079578577f76577578679677179772879c78778077274371070478b77678c77677373b77a78178d73b77b77779078276878379277879375879476276974376678479575379675379875377477972f78673871a72f76376a76f73478b73477074677173478f74679078179176b77275c6e678377b72f77376079876077c78474f77870676777d78574972f77e78773f77976978975476e73f6fa70b78f76674775579477576f76a7967827707837716eb763⟩,
⟨570180849,572284985,128,0x7a37947a579474877178771278877975e7727896fd77578277d76078b76075a77375a79777e76178d76178e78476d79b79079c77679f7917a376e73979273977778579476a73277a77873975f78774c78879573975b78978178a76f77c7966fc79778b78278c74c76b79976b79a76b79c76b7a076771076277179074c79178477e77279274c79374c79476672977372976977673c76378770d78879675777778979878977778a79973b79f77b78178b77878c72c73b78278e75d790711791755⟩,
⟨572284986,574386756,128,0x78376272478a74b74277a79b72478b77b79e77577376d76a7957a079578d76e7a371c78f7857a771675278674e77674e76076471678278876b79975b77e78379b75b79c75b76174979e75b79f77477874978b7497687497a57847a876c73f77a76974975077b75079675075779079775078575074977974975578679274979379b77379c79479e7177887477a07477a378278974774276a77679578b7206e373f7536f378e79778e73f77879879077476f79979176b72d77b72d79f793786770⟩,
⟨574386757,576504542,128,0x7927af79277479f78a77174e75f79675f74e7a074e75878b77278c7a278c77d79876a71f6f97817857527a678d7a876e77378e7aa79a7ab79a78679b7ac79b7ad79b78678f79574977379077379d73173c77f79177f7497887a075879275877b7897307657a478072479878476b7a676b7a87657a978b7ab76577c78c6f771f74979b76f79c76978d76979d78579e76278e77d78f7627817777a07777907777a17777747707a37707917967a57877827787a77717a977e7ab797792762793798⟩,
⟨576504543,578617556,128,0x77d76f79073072a7a07aa7897917a176278a7ac7707ad7a27997a37af77077e7707b177076277a79a7a47937a579b78b74278c79c77178577b77f7a677f79679d74e79e74e7357407357aa7357127a079872878f7a17ae7a17b07807b178079070e7997957737a47737a577378979a78a7927a676b7687937a876b7a979d7757277aa79478c7317637317b078575c76077a7a177a76079877978d76c76f76678e71378f7617677877707a679a7a779b7a87917a979c75277178979d7ac7927ad⟩,
⟨578617557,580729943,128,0x7af77a7b07737417a77b17997b27257a175978e75978f79a7b479b7b77597a37897907ab77f79c71175976075f7a579d76f7ad76f75f7757af79873b78578b7927b17a678c79372a7a87a07867b47707b77a97a179471d77177d7aa77d7ab7a27717a379a6ef7ac78e79c77978878f7ae7847af7847b073679d79079e76d77677e7b37a678a76477b7686f877f79577f73879276b7aa78b7697737937827697a27ac6e77ad77c7ae7787b07787467a57807967b475b79d75b78778e6d37a8788⟩,
⟨580729944,582846517,128,0x7a67977b47ad7a77527957887a87a27b87af78d75277675279d75279e77973c75279f7b278f74b7aa7a47807a57ab73479077d71a79978574f7ac7397917b67917b77ad7a67777b97a179a75779b7af74a7b074a75779c77b77e7a377e75771d79379579874a78779e7877847b37847a47707b477f7b677f7817ac75778e77c78f7997ae7a67a076d7b078a7a178279679a7b176e7b27697727697a27657857837b37747977aa7b478b7b779d7b978c7a47797767ac7767417937ad7207ae77a⟩,
⟨582846518,584964110,128,0x7a37887ac76177479679979376a78378d7b37ba7a97bc75d7bd7677c07677a478976a77e7b077e78e79479a77e7957a07857aa78f76776a7737b17b979079872172d7a675d7577767a77bc79d7be79d7c174d7767a87ad74d78c79f7ae78178476f7af7b57b07b67997b77997797a47877a57b874f7aa7687887b27a079b7bc77779775d77d7357ac7b37897a778378f7ad70b77576d73879e7af75e7b075e76b76e7577527a478678b7be7b27ab7647967647527327a077f77479a7ac79b781⟩,
⟨584964111,587089370,128,0x7be77b76d7707907417997af79579f7c579f7c679f7c878b7a377077678c7827977877a77b470376e7ba76e7bc7887b27887be7b77987a47bf7a47987837a97a57717b87c47b87c57b87c67ad7467b976b78376b76d75d7ae7a17927657af7717b07aa75478d76e7497ba7857967a27a67a277f7a37bf7b579f7607c27b77c576577775c7a875c6f47867417ad7a97a47457617b37617297af78c7ba78c7bc78c79c78c7bd78c7917b47c07aa7c17aa79178c7727317877807b17477b27a2782⟩,
⟨587089371,589219328,128,0x7927bb7c77bc7c978d7cb7ac7b97ac7d179f7847be7847867b17c07a277e7937b47937ad79a78279b78f77c7a67aa7c37aa7c47aa7827387b77ab7c777c7cb77c7cf7ba7a77bb7b077c71d78b7a078b7b97be7b977c7a87a47397a578778c7a17c27a977377479d7747c477479e7b27c67887c87747cc7917737887737747b77ba7977bc6e67bd7a67ab7857c07b079a7857c178579b7a779279872b78d7c478d7c67a87c77a87cb7a878a7357a47a07ac7a072278e7b678f7b778f7ad7bd784⟩,
⟨589219329,591357407,128,0x7b67c677976378f7937bf7c77c07937877c97877ca76d7747977cc73d7cd7b17747c27d07c27d17527d37aa7d77aa76677378b7b97a17ab7bb7c476677978c7907a87c67a877378c7737af79f76b7c778c7c878c7ca7bf7cb7bf7907c07907b67987947d27c17d378c79879477b79a77b71b78879b7757a375d7c375d7c57ba7817bb7b17bc77779179c7ad7967bd7c97917967a67967be7967917cf7b47817c07857957857a07ab7b57777af7777797467a87a57a179d7c475578a79e7c67b3⟩,
⟨591357408,593495473,128,0x7b47b97a57a777f7907797c17667d776679c7c77ad7ba7da7c87c27c97a87ab7847bc7847cb7b37cc7a37797ae7cd7ae7ce7977947c37b27c47b27977d17707d27a97d37707d47897d77707d87897d97897a07b07c17917867c97ac7ca7a67ba77b7bb7a17bc7837ce7837b67627d17c37bd7c47b77ad7d479a7be79a7d879a7d979a7b178d77d79b7957a877d7967b279677d7c97497ca7b876a7b97cc7c27a27927cd7927cf7927ba7927d177d7d27927d37927d479277b7c475a7747b57ac⟩,
⟨593495474,595642684,128,0x7827887d373a7b27ca7b67bf7d57cb7c378f7c478f7ac7cc7c578f7b77b077676e7d978f7a27cd7ba7c17da7ce7db7cf7c67887dd7887e178876877d7a37d278277d7a87677957847c87b47c97ab7b87847ca7d77be77d7cb7d87b97a07617d97cc7c37827da7bf7db7bf7c57c07df7c07887cd7887ce78877f78f77f7b17857b67d17887ae74977f75978c7497937c77d579a7d77c87937c97d879a79f7ca7d97cb7db7bd7dd7bd78c7a67b07cc7937be7937ac7c37cd7c47cf7c57b87a47bf⟩,
⟨595642685,597788545,128,0x7b57987a97d37db7537967bd76d7c67dd7a67b77a67df7be7e07be7e17be7967d77e27d77e37d77b77be7e67987cf7877917947d07c77477c07d17657637c97d27a27c37db7c37ca7c47dc7c47b47d37a27c57c17bc7a77d47877b87e67d57e87d579d7d67a37d77a37c679d7af7c27d879d7b37ce7bd7ac7767b57d97b57917d07be7b67a079e7c779e7dc7d27917497df7b77e17736d77c47767d57767d67cc7ad7347d875c7c67cd7c67ce6ee77078e7d078e79c78878b7dd7b17df7d27e5⟩,
⟨597788546,599942226,128,0x7e77db7e87b27d57a07a37dc7c97a07d77a07f078d7c27dd7ca78d79f7df7cb7ad79f7d279f7e079f7887b87e37d97d37cc7e57ba7947b97e77b97e87da7e97697d47bb7ea7db7ec7db7ef7bb77e7a777e7bc77e7cf7d67857d77c37c17c47c87d07c97857ae7c57847857ca7bd7a17d27a17917c27e77c27e977a7eb79c7be79c7c67da7a87cc7737db7ac7797b47797467aa7d57dd7bf7797c07de7997cf7b27e07997b07c77e27d87b07997e67527e77c87d17c97ab7d97b97c17d27ca7c5⟩,
⟨599942227,602094568,128,0x7b17cc7f17b67f37e47f77e57867d878b7a77d37e77c77c57567947c87ce7de7d97c97cf7d47ea7ad7957e07ed7bb7ef7e17c07ca7f07ad7f27d57d07e37427cb7db7727487867dc7627d27e77977cc7977e97c179d7947bd7607eb7de7ec7de78b79a7ef79a7f07c77f37e079d7e17ae7d47be7b87cf7c27b57c97da7c97917e67b67b974f7e77dc7e97bf7cb7c679478b7ea7dd7947b77ef7b77f07b77bc7df7cc77d7a97d37a97e07a97e17d97917a979179b7a27587e57cd7e67c37c77c4⟩,
⟨602094569,604254632,128,0x7d17ed7e67ef7b67b87c77f07d27d77927f17e87547e97f37a17f57a17f77c97e17db7f97d37977a17c67b77cf7dc7e37ca7c17a97e47ed7e57ee7ae7cb7e67ac7b47be7d07be7b47f27e77f37d17f47d17f57e87f67d17f77d17f87d17df7e97c378a7c47ba7d77da7ac7d27e173f7c57ea7a17ec7a17bb7d87ed7d87ee7a17bc7e47bc7e57f07c07c87e67f27a17f47ce7f67ce7827cf7ab7e87ca7d978278c7de78c7af7d07cb78c7d57697e07ea7b57eb7e17ec7af7c17d67b87d77b87e3⟩,
⟨604254633,606419407,128,0x7e17e87c97fa7c97fb7a57fc7d27ff7d98007a58027e27cd7e37bc7a577678e7dd7af7ce7b97b77c37cf7f47ea7f57ea7b97b77f67eb7f77ec7cb7de7c07b37f97ed7fa7b37fb7647e77ef8007a37c57e07a87a37d47f07e97a37dc7297a57c77937e27937f37d57f47d57f57a57f67a57e47ea7e57dd7c87eb7c87ec7fa7d67fb7a87fd7a47907ed7c97ee7907cd7907887e77887a37b07977a57e97f27977e17977f37cb7f57dc7f67dc7f77ad7e27d47f97ad7ff7ea7c27c476d7ec7b57bf⟩,
⟨606419408,608583561,128,0x7c58027c57e47f78067de7e57ba7d57df7747ab7e67cb7be7f97be7ab7cf7c17b97d97f17d378d7fe78d7ec7e78007c77a57e88017e87cc7497e27f67e37f77ef7477ae7f87da7c87d47bf78b77e7a87c07db7df7e67fe7f17ff7f27ca7d58007d57ca7cd8017a87c47f37ec7dc7c47f479b7f57d97f67ed7cf7cb7bd7c57f87ef7e97d37a87b57a87e37fa7547fb7f07fc77a7fd7887a17e47d87da8017f18027f27a87e67c77b67df7f37a87db7eb7f57ec79a7d179a7a879a7ed7e778f7c6⟩,
⟨608583562,610750388,128,0x7fe80c7dd80d7ad7ba7e77f77cc7ea8007e27d379c7ad7d67e87d78017c47f17c47f27f97d97e48047fa7897b08077fb8087ee8097ee80a77a7ad7ef7f47e67ad7c17f57ca7e07d87f67d87d47bc7f77f07cd7b07f87b07b57e77da7dd7b58037b58067e28097e380b7fb7217c77f37c77de7d67d371d79c7e679c7c87f77c87b87a87e07f07f87f07b88037b87c97e18087e180a7e17c97ea7c37fa7e77eb7f27fb79e7d47c47fc7c478e7dd7fe7997ff7f37da7ab7ed7ca7b47f57b47b7801⟩,
⟨610750389,612921686,128,0x7cd7db8037fe8047be8057ff8067be7f87997d97998077c67a88008097c67d47e27f97e37c37d27a87dc80e7f48107f48117d87df7d87e88027fb7f579a7757c17f67e97ec7c88067c87f77c87cc7738077d58087e07e67f17b78007ed7da7b77c58107d07dd7d67ef7f37fa7ad77f7f47fb7e27e77e37d98067d97b97f07b97fe8077e88087ff7f77c07dc7cd80c7e980d7e97f88007e47d47e57f17ad76a7c27ce7f97917ee8027bd7957937f37ef7e17fb8057ad7f47fc8077c68087c680a⟩,
⟨612921687,615099019,128,0x7f478a76c80480d7cd7bf8058007e380f7fa7d67968117687ee7fb8138088167f17c07f28017bd7ef80a7e87c87ba7cf7f880b7e07fe7e07a57d27d47e980d7e97d47ba80e8037f380480f7d27d48057d48068118067d47e17d47d28007db7f47d27ec7f07d98077a68087a67cc7c97c07a67fb8017d87a680b7ed78974a80d7de80e7de7b47df8117df7ff8038137ef7ad8067d37ca7a27e88007c27f38087e480977279e7eb7e07f580b80180c7ec7fb7bb80d7e680e7f67fc7917be7f77be⟩,
⟨615099020,617279800,128,0x7e77dd80680c7fc7dd7e07e48157e48167e48177e481a80d7ed8017fd80e8077817ff80f8088107f58028097f977c7d67cf7cc7ef7cc7f67d77758128007ea80b8037f781580c8177a68067957d27a67eb7e27ec80e7c17e377380f8078017977f07fd8117fe7ca8097b17ff80276a7b17e77f97f58147f58167f58177f581a80b7d980c7d97ee7e48007e47e08057f68067e87f180e7dd7ef7fb7ef7f280f79d7d87b48118077e17fc7e97ea8018098137907c37fe7427ec7c480b7c480c7f0⟩,
⟨617279801,619466822,128,0x8248007d780880d8127dd8097ef7cb80e7cb79f7b17f581580f81681080a8047eb8058188058197fd81a80681b81181c79580b7ff8217ff8247ff8017b87e77e47cb7b87fa7f77d080780281380d8087e87f080e81480e8157e88167e88007fb78480f8198107f87ed81d76b8238037de8047b37e97b080680b76280c7f57cd7fe7b08127ea7d97f977f7f17e380d8157c88167f28177f27f680e81980280880281b7d381e7d37d980f8097d37d97d37987d87987ec80a7db7d57c87d18047f8⟩,
⟨619466823,621654455,128,0x7c57e280a7ca7f581c79e7dd8127e381380f8028107fc7e980b7cf7618248148077dc8118168268168277957cf7f08088178087f07ca7fd7ca8187ca7fe80981a8097f779b8037ee81d7fa81e7ca80e7ca80580a7ea8138218018237ca80f7cf8277cf7f87ef7e18157868167d57d88118177c280c8008187d57e58077d87c281b7f181c7c281e7f280d8098207c28227c282481280e7e87f67ad7fe7b57e67c58108147ff8167f77fa7f07b57db80b8118197db81b75681d76081f7f8820807⟩,
⟨621654456,623852247,128,0x81d80d81e80d80a82880a82980a82a7fd82c7fd82e7c779c7fe7e17a37cf7f88177db78782480780b8187de8197de8107e47b18128087ed81b8137fb8277cf80381c8287d382a81d82d7b980481e7e48017de8117db81f7d17f08068207e582180d8227e58237e57f680082480080a7e57ca7b080280e8258187b87df82781a8287bb7ce81b7f780f7ce7bb81381d7ce81e7bd7f37fe7ef80c81f7eb7d17ff8228148238157e67ec8098167e67d37f48048257d382780d8018057d17ca7fb81a⟩,
⟨623852248,626048562,128,0x8167fb8257ac7c881f8177ac8267d38278207398138117c07e77fc81a82378780182c80182d80e81b80e82e80e82f80e83180e8347bc81c7cb80b8088008257e27e68058167e27f27e28108067cb7fa7d37ea8027867ee8217c482282b82282c81282d7f581982382e7e28317ea7d77e281a7f57e67e28117e280a7e281b80d7ee78e81c82581d7e381e8267ba81577d80781f8167ba82a80b82c8207d17ef8178218017e07d18047fc7988198248098057f77f979b7d37e98257e9795802826⟩,
⟨626048563,628252445,128,0x7cd7f38217f382f8078307f38317f38158278327f38237f38047f38347ff8167ff8377ff83a81d8247ea7fb8087fb81e7a67df8067df80b82c80b8137f782d7bb8098257df81882f81983080c8207f17ad8268337ee7f48278358277f47ee80f7ee82381b8107f27df8287df82982481c7df82a7df81d81682c7f082d7c58017eb82e7eb82f8178308178317df8327df8078118367eb7f88268208187d47e98217e97fd7e982280b7d47ec7fe8057d17e480282c80280c78e7cb81582f81081e⟩,
⟨628252446,630458953,128,0x80b81983b7ef83d7b47f482f83f82f7fe7f77b08317f47dc82883281580e82980e80c7fb7968347ff7dc82179a82c81c78d7d182d83a81783b81782681783e7f980f7f981e82e81082f7c98317fc8187e883281f7cf8068338068088298347f883582083681483781483882b83a82c83b81583e82181b82d8098227837bb82682381c82e81c7e880e7e87fa83081d8318127df7fa8327da81781e8337da7d08008018298368008387da83a80083d82a8017c07e880f7df80a7fe8207fe7da7ea⟩,
⟨630458954,632664530,128,0x8427fd84583581d7ed7d082282e83682e7ed8117ed81e7fe80083980079c7fb83b8147f580883d81582482682b7c87f982784183484581682d7c281b8357e77eb7ee8367ee7dd80b81781c82182f83a8308228258297cd83c7cd82383282a7cd83f80c81883380e7cd7f37f68248027d682782d8147d68367d68378057cd82e8397f08207b97f283083c83083d80683e8317d481383f8138428138218327f18257f181c82a8337988348237f082b7f07f281e8008368098378098388098277f7⟩,
⟨632664531,893605868,128,0x8bf8658c088c8c38658c58598678b38678708678b4a4da4ca4ba4a80684483981383a81382d8468018488167b67a283483c7e780e7ae83e80882e8247fa7ed82f7ed83f82a8308118407ed8208378437ed84481c8277ed84682b84782b79581d8218097f783b83382d81883c8187ed7f781e7f783e7f78148108258237ed8287ed83582e8127ed82984281a82f8368457f780d83783080b81f83881682478283a8267dd80481b80482b80482c8277e68207dd81782d7fd81c7fd7dd80e807821⟩,
⟨893605869,896241650,128,0x8b48bd8718bf8b58ad8a688688a8c188a8af8b68688718a18718c58a88c785988788b87b8818b085b8568aa86f89c88e8828b187e89187e8538bb8b289d8928bd8988768b488f8b58c18b58c28b58c387c8ac8558ad89a8968a68a08618978618728618908618578b88b08618578b98858a98858ba8858738b18bb8b18bd8a28be8a285f8b28c08b38c284b8ab8b48c58678738b587386788a86789d88d8ac85d8ae89889e8678af8a58658b78958a686888786889a8a08678658a88968bd88f⟩,
⟨896241651,898881636,128,0x8588a085a8508a58928c38b78528a18a684a8b28ac8c58ac8b38558548ad8958b98c78ae8c88818a88af87487e8cc87e8ce8698748a28878bd8b68be8968bf8a985b87d88288d89a89e8c189e8c289e8c38498668b78668888c58ab8b18b88a48758c78758c988e8cb8b98cc8b98cd8b989b88e8a68ac87f86d8b48ad88c8bc8838bd8628be8638558b68c086288084f8c388f8c48a98b08aa8c58848518b78c789d8c989d8ca8b88cd8858b187a88989e8898ab8898908b38ba8b389f86d8bc⟩,
⟨898881637,901526596,128,0x8cf8948d08c48d28988d48988898ab8d78ab8ba8c58738868a788689786a8bc86a8738998b189a8be89a89d8ac8bf8a28a886c8648b78c08cc8738cd87f8ce87f8cf8828d18c38d28738d587f8d68b485c89285c86b89b8a084e87a8a48b68b087a89084d8958c888d8ab8a58938808cb86c8cd8b18ce8b18cf89c8d189c8d289c8ac8c186b8c388c8b388c8a88ae8c48a28978af89d8778c58b984c8848b587b8c78ba89e87b8798858ca8bb8b68858cb8858cc8bd8cd8858cf8be8d38bf860⟩,
⟨901526597,1409516242,128,0x8ef9258ef96b95b90d94f97d9269568ed8e594396d95c97f9759809669819509838f19859678ee97694192295892298c94b94795f96396897194596494594c97a90d97b96597d91296a8e497e91292794e93097396c95a98095a98197498395b98495b9858dd9879499279429569549069378e5978970a52a51a50a4fa4e86e8d086888587e8d287e8d487e89f89b8d689b8d889b8bd8ae8788c68b28958bf8958938c88a08c98a08a38aa8ca8c085e8b48cb85d8a48c28cd8c28738c38ce8a1⟩,
⟨1409516243,1412838044,128,0x93496a93496b98196b98294393197897292992f96c9418fd8e494495f97a92295996795992694f9898f592697c98b97c98c97d98f8f492f95397595396095390e96f90e92592f97f96891693795096995094798294798393798493794b8ee92997898694898796a95196b9888e992997998997998a97a98b97a98d90b9208f690a97d95d8f69739588f897e97490b97590b9258ea93298093298193298297698392593893297092596496093e9558f297897196198996198c929965929901979⟩,
⟨1412838045,1416159769,128,0x97c96b97d93897193894498895697696693897e93894e93691e98996796397296d97f98b93a96492e98e93a96e98099094a99198199298199393a99698399894a92593a97993a95c97397a8f597b9749259758f394f97098897d91193d92e94898997e98a94897695e96b8ff98c8ff98f97f99095f99195f99394299898096c94295098197898295498396d9849468fa97996195a95696497397b94c95b9888ec94d97c94d97d98996598a90793f93b98c97098e93b9908df99595c91797f94e⟩,
⟨1416159770,1419484672,128,0x98999e9679a197a90892d98297b95598b98395492992d96598d96598e96597c94a99093b97293b99192190998692d92999595299695299898892d95f99a97796997899e96f93f9309489308e791a95a97097496098198b96a94698297a95b94b98398d91397b98493092d99198593791397d91399592699696499892699b96d99e95c97e9888da96e95093992993397f98995393396895594198b94194c94192e97398e96998f98297996299196299297497a90c94d97599598597094193396a⟩,
⟨1419484673,1422814084,128,0x9329909a296e9a396e98891893c95897299396991894b94095c9958db99697c96f98a99896398495299995296695299b96a98598b90398c99c98c97097e97795d9a097397892e96792795999098794f91599194997594993d9719939718f99449208e699697b99797b99897b92798998298a99b96892795a99d97c95097d99f97d9a197d9a397d90e98c95096996098e93e98f95799096f94c9619919878d995194d92e96a97099497099597097f96699690799895395c91094597994596799d⟩,
⟨1422814085,1426148743,128,0x97a9a496b9a59969a69459a89879aa99798c99898c9548e294598d99998d92f94f99a98f99b94f96098197c95296c95597d95599d98293298392f9779a099396d98497495c98995c9a496897599592b99692f93a92b99798b93a94c95098c97994c96395999a95999b98d97a98e95d91d95697699c99099d99097b97698897691e9809179919569929a29819a392e9a699397c94d97d94d95e94d93597091692e94791193a97897e95a98b94690499b95795b97593296d94e98e99e98f932960⟩,
⟨1426148744,1429484068,128,0x95095f95b98a9a797196e9249939589869589ad9589b099c96695898795897495892c9069959779449789449a09629a28ee96a99796a99894b96f9a496f94b97e9a597e9a697e9909519849449a799a9a89449aa95c9ae95c94b98994e97697a98a97a99c99399d94b97094b97f97b8f799499f9959a095998b9878e096d9a39739499989a697d98d98898e91c98f9749aa99996396e98299a9789759838e99918e199299d94594298598998590394595a91899f94596f9799a197992394595b⟩,
⟨1429484069,1432824282,128,0x99092f9439aa94392f96498099f9ac99f9ad9a09809868fb9709b09a29b19479b294798194799a9a390b9a498b97e91e9889839a691b94f91e96599c9a79569a89568fc9739a98e79599539ac9539ae95399795399899f9b19a09b29538f39a290299199999196b9a396b97c99a95d97895d9809a592394c90692e98b9a894493a99c9a999d9aa98299498c9889529ac9529ae9839b09529b28e899698d95798e9579a095e9799689a291499094d96d91695099994492599199a9a599a9a6989⟩,
⟨1432824283,1436168378,128,0x9ad96497e96499096f95c9a49549969af97a95c9749b195199e98399199897297b96c9329b59099b89329629a892893299f93297797097f9aa97f98597896594397c94797d95d98d99498e9579af9959019a49b194392396e9b29a599c96799d9a699d99699096799e8f097698a91f9979879989719a899194797e9799929aa99f9739a099996a9ab93a9ac9a19ad9a299a99399b96b9b095a9b19a397b9229b49a495895b96f99497599598d97f98e97299c97299d92f98f92f9639a897c978⟩,
⟨1436168379,1439514069,128,0x90a98499097c9a797d9889a19a89a28e39509739859919b39a99509aa98b95a99799c99899d9b795a9b89ab9a499e9bb9ac9bc9ac9be99e94691898c9809589939589749a69af9729b097297a97e98198d98197e92f94699f99b9b29a790598799495e9b495e9a195e9a295e98a9a99b79aa9b89249be93790f96790f9ac98499c9a49ae95395f99897f9539af9a59b097c92197d8f996a95294e9639a79b496b99f99a9a094e9b799b9809199a198e97395495198f97998698195c9899ac9a3⟩,
⟨1439514070,1442870187,128,0x9929a098298691d9579679739769879839a29b69a29b79879839af9b89b099391b99c91096098e9bc97f9be97f9c09579849579c798f9a998f9729b29aa9999559a49559749559579609b396099a9949909639a598599b9ac9b59859a69639b69ae9b79559579a09b89558f793e9bb9969bd98b9bf98b9c29a197a9a29579559a897e92e9479819b299c96497b9a39aa9279939b39939b499e98692d9a492b9b598296196b9b69ac9b79ac98e9ad9b896b9619839bb9839bd98396198a99b99f⟩,
⟨1442870188,1446228427,128,0x9599b895996e9559a19b29b99559bb9749ac99d9bd9469be95599996b9c19949c29949829b49c39a797c98b97c9599c59599c69a89c79a897c9b59c99b59ca9749a39749af96a9b09869919b79a494e9b19879929b89929aa93c97f9659b993c91b9849bc9b299f9849be9849bf9659c09849c19849ab9019c49899799939c79b49ca9659a19659ae98a95f9b595f99c98f9a795f9199af9199719689a39b89a390b9599b992399597b9bd8dc9c099b9c298195c96c9c994e9ab9a699695599f⟩,
⟨1446228428,1449587828,128,0x9bd9d299d9a195e9a295e9b59c09b595e9759c299a9889019c398a96299b9969ab9629489c596c98e9ac9c696c97c9a397c96c9a796c9ca96498f9ae9cf9b99d19ba97d9a49b39099b49bc9b49bd96f9bf99f9c09909c198397f9b59a58de94195999c9a19c59a19879b69c69b79c79a299d9999c994297a9ab9cb9b899e99194b9ac98c9ad8f49bb9a79ae8f89899b39429b49bf97b9c191e9c29449a49449c49b59b098e95594b9709a99c69979c79269b199897098f9ce98f9a59a0970976⟩,
⟨1449587829,1452957725,128,0x9489739b99739ba9c79bb9649369959a79c89a79b59bc96495f96799f9679a89ad97f9cb9329cc9c19cd95f9b69c29cf9b29b79219d19549779c39d795491395f9b89a29a69a99789c598f99b9af9869279c79b09b496491492f9c99bb9769499ca9749879bd9b59be95f9989cd9989ce9909cf9909a39c09d09909d29c19d596794397498b9a79b69c39ad97e9139a89a48fd94399f9809a099497598c96c9959c892a9b39b99ca9b999999c9a98fe9899a69cd9a69ce9a69cf9bc9aa9a69d0⟩,
⟨1452957726,1456325023,128,0x9ca9db9ca9dd9889ab9b89b49b199e9a89899499ac9cb97b9a19c498c97b9cc97b9a29989ce9a59cf9369839a69d09ae9d198a93494f9d39c799496b9d696b9da96b97e9b69429b79c09ca96e9af9a395c92399991b9879b39b89b394a9c39cd9b499f98f9cf9a49b19ab95c99c9709969d29c59b99ac9d39ac9d49969a89969d89c69dc9c798095f9bd99e9709a59be98597c9909299a69299b79c19979a99cb9c295f97d9cd9aa9ce97d9cf9819af9c49d09359d298c9729b49899889729a3⟩,
⟨1456325024,1459701030,128,0x9e39c09a99ae9b89c199d99b9aa9d19c896794597a9989b59a49d39a49c39a49d499e94d9759d69759d79bb9d89789a79cb9679929dc9929a19789df9789c59bc9a29bd9b69ab9959cf9959be9519819c79b39b19d09b19ac9469b498f9c198f9ad9c89a69c99a698f9c298f9d498f8fa96b9d696b9d896b9c396b9dd9a99de96b9b59b998b9aa9939cc9939cd96897f98299c99a9bc9889bd9c69d09a09d19b69be9b79d29b09a496e9d399b9d499b9d59a79c09c997b99b9d699b9d89569b3⟩,
⟨1459701031,1463079261,128,0x9d49e79d49ea9c69979ab9b098e99c99b9cd9749c29d79c299b9ce98e94796e9cf9749a39db9a39c893c9749839bb9d09e09d19959b79e298b9e598b9bc98b9bd9aa97c97995c9d49be9d595c9769899849cc9d79a29d895c9da9a79849c19849779db9cf9dc99098497d9de9779999779c89779c99d09e19a89e39a89e59d19849c39b996e9ca9d29ab9c49ab9619bb99694e97d98c9d59769b694e9b19cb9d69bd9d79ad9c59b39d99b398099a9db9b49c69ce9de9339e09cf9a99ae9e19c0⟩,
⟨1463079262,1466454135,128,0x99298f98b9da9e79b19979c09e99869eb9869ec9db9ae9c195d9dd9c699b9a79899c79df9ba9959d398199d9239a89cd93e9e293e9c49c898a98599f9bc9e69d79e79bd9e89af9909a39ea9d99eb9d99ec9af99f9ca9ab9a39b29be9d096e9a09dc9d199e98a9bf9c596e9ac9df9169e095a97f9c697f95a9c29d49e39c79e49d59cc9249cd9b99e89a19ea9ba9ce9a19999ae9999969c39d99b69da9b691496e9db9079dd91b9de9699df9699919a59a89b89e190a9af9d39e59b29cb9b29e6⟩,
⟨1466454136,1469835747,128,0x9a49ab9909a29b49ca9af9e999b9c19c59ea99b9b69e09b79ba9ac9b09f09b09f29b092a9c69d79e19b29e29d891b9ad9d19d99c79da9e499c9669c39aa99d9bc9c49e79dc9e89cc9b19ae9c89cd9d39de9eb9ce9d49df9ed9df9f29e099f99e9ca9a89969a39969e19969e29889b39d79e39969619849d09d998d9da98d9c29d19889ba9889999b79e89849bb9cb9d29dc9ea9dd9eb9ab9ec9889809c398e9cc9d39df98e9c49b09b29bc9ac9d59ce9a497b8eb9a29a99929d69e49ca9929d7⟩,
⟨1469835748,1473221366,128,0x9da9919449ca9eb98b99d95397b9e39db9969ee9969dc9e49c69b89f19299bd9d59f39d59bd91f9f59e696b9b39839929ac9e89ac9a99e09d699e9b49bf9e996b9ea97b99f9c899f9ad9d99c99da9e19aa9c09ed9e29ee9839ef96a9f19a79f29a79f39e49db9e59ce9629ba9a79dc9d39dd9679a09c29cf9e69bb9489de98a9a69e89a693495d9e99b59ea9b59839c79d69d09c39bc9d79bd9ed9bd9ee9d19c49e19f096c9f39e29da9e394a9d29949e59949c89db9709959e69a49d39ce9e7⟩,
⟨1473221367,1476606728,128,0x9e49de9fa9de9539999d69ca9cd9909b29ed9c69ee9c69c39e69e09be9629d99f19c79b19cf9f29b69b19e89f394699e9bf9d39bf9299139f59e99f79489fc9ea9b99379e39dd9cb9979ab9c19e49d09e59ec9ab9979bb9ed9b59d193a9a09c59f09e69f19cc9569d79e09e79d29ac9f49d99939da9f59bc9f79699939c69aa9a39b09ad9c39ad9e29eb9b49db9b49c79e39dc9d49dd9e49ed9e595f9879bf9879de9829b69829f29e69f39829ae9829c09a19f79b99649ba9539cc9649449a4⟩,
⟨1476606729,1480000980,128,0x9ef9fa9e29fb9e29d29f09fe9d6a019f19579e39579b89e99779b29d89ea9c29579d99eb9f491d9c89e09779bc9c99a59a39bd9e69bd9ab9d49ab9ed9f99d59fa9d59fb9d59d0973a029b69e89739dc9f09dc9f19d19be9dd9e29709cd9c49e39e999c9a79d69de9bf9a79ce9d29e49a79e59ac9d79b99aa9df9af9ba9f89ec9fa9e09ff9ed9a29ee9a29bb9c19d39909ef9e79829b09f09b09f19e89a89c89f29db9a89b39f39b896c9d09e29d09c59999e39ea97b9d19f59b49f69eb9f7999⟩,
⟨1480000981,1483399292,128,0x9fd9a79fe9a79d79a7a009a7a029de9e29b4a059b4a0b9e89ed9b49a99c69a99d39ee9d39e39b19d99a79ca9a799a9f69d09d49e59cc9f09f89f19f99879d59879fa9f29fb9879fd9aa9fe9db9ff9879ac9e6a049e6a0898c9ac9dc9c29f49ec9d29729e796c9bc9e19bc9a89bd9ee9e893a9929c89c59ef9929e39f89649cb9f09fa99f9be9d99fd9d99d39e59be9f2a029589929f39e099f9d49b596e9c49c69f49d59b99cc9a09ec9559c79ae9ed9dc9c09f69969bb9ce9f89ce9f99ce9bb⟩,
⟨1483399293,1486802905,128,0x9f5a029c59d49da9ba9e2a049e2a069f69f29bfa099f7a0b9579af9f89c99a19bb9b89c49a59e09e48fc9a29b09ee9b09c69b09fe9129ef9d6a019ca9a69b69c79f59f09b6a069d7a089d7a0b9f6a0c9eba109d89d39e19f29b79de9f89a69d09e79e29f39bd9cd9fa9cd9da9cd9ec9cd9fb9cd9fc9d49fd9e895e9df9fe9f49ed9d59ff99ea0099ea029ce9e49b5a049e0a069e0a0896fa0a9a2a0c9f59679e99679a69c59f69c59929be9a69d29f89b39c99f29eb9b399e9009fb9f39fc9cb⟩,
⟨1486802906,1490216186,128,0x9b19d0a0c9fd9a29d7a0d9d7a10994a129f2a139f2a159f2a1690e9ce9ff9b79d89b1a019f69f39689b59f79b59819d99b3a049eea059b39e99d5a0899b9b29cf9e19cf9f49cfa0b9ef9ea99ea0c9fba0d9fca0e9fca0f9fca109aca129ac9729f09d29df9b29f19b29e79b298d9a39bd9a3a019579e89db9a19f69b49e4a039e4a0498ba069e5a079a39d69dca099dca0a9f9a0b9eda0c9cca109eea1494a9ad9fb9ad9fc9e99d396e9fd99a9ef9d09a39ad9fe99a9b995a9f09e1a009d99f1⟩,
⟨1490216187,1493626560,128,0x997a10a029f19a2a119a29aa997a159ec9e1a039e1a049bda05a1ba06976a089fc9c69e29ed9e99e69fd9c29dba0a9db9d69f3a0b9db9d69319609d39e09ea9f69e39529ffa0d9dca10a009efa019869eb9f89eba149eba159f4a169dda199859a19a39f0a039f09e59c7a059f19be9b9a089b99aa9a1a099a1a0a9da9a39f29de907a0c9d2961974a0f9f39ed9e1a129ff9f69e9a15a00a16a019e69e29919c39919ac995a04991a059919b69e7a079e7a089e09ac9faa099f09a29c09c49fc⟩,
⟨1493626561,14087928124708,128,0xaa6aa5aa4aa3aa2aa1aa0a9fa9ea9da9ca9ba9aa99a98a97a96a95a94a93a92a91a90a8fa8ea8da8ca8ba8aa89a88a87a86a85a84a83a82a81a80a7fa7ea7da7ca7ba7aa79a78a77a76a75a74a73a72a71a70a6fa6ea6da6ca6ba6aa69a68a67a66a65a64a63a62a61a60a5fa5ea5da5ca5ba5aa59a58a57a56a55a54a53a139f59eaa05a15a059fca06a16a07a17a08a18a08a199c4a1a9d9a1b9aaa1ca099989f69eb9ef9fea0b9fe9da9e59709c19e89c1a0c9ab9999f49cca009f8a01a0e⟩,
⟨14087928124709,1000000000000000000,95,0xb05b04b03b02b01b00affafeafdafcafbafaaf9af8af7af6af5af4af3af2af1af0aefaeeaedaecaebaeaae9ae8ae7ae6ae5ae4ae3ae2ae1ae0adfadeaddadcadbadaad9ad8ad7ad6ad5ad4ad3ad2ad1ad0acfaceacdaccacbacaac9ac8ac7ac6ac5ac4ac3ac2ac1ac0abfabeabdabcabbabaab9ab8ab7ab6ab5ab4ab3ab2ab1ab0aafaaeaadaacaabaaaaa9aa8aa7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem allBlocks : coverCheck primeData tripleData (10^18) 2082 blocks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem primeData_checked : allPacked P156LowTrial.primeTrial30 16 2589 primeData = true := by
  decide +kernel

theorem primeData_prime (i : Nat) (hi : i < 2589) : (get 16 primeData i).Prime := by
  exact P156LowTrial.primeTrial30_sound _
    (allPacked_sound P156LowTrial.primeTrial30 16 2589 primeData primeData_checked i hi)


/-- All low-range interval arithmetic and the small-prime table are checked.
The remaining hypothesis asks for the233 already-known prime triples. -/
theorem low_range_of_triples
    (ht : ∀ i < 233, TriplePrime (get 27 tripleData i)) :
    ∀ n : Nat, 2082 ≤ n → n ≤ 10^18 →
      ∃ p : Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  exact coverCheck_sound primeData tripleData (10^18) 2082 blocks
    primeData_prime ht allBlocks

end P156Packed

/-! A kernel-evaluable Lucas certificate checker. -/

namespace P156Lucas

def powMod (n a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % n
  | fuel + 1, e =>
      if e = 0 then 1 % n else
      let x := powMod n a fuel (e / 2)
      let y := (x*x) % n
      if e % 2 = 0 then y else (y*a) % n

theorem powMod_lt (n a fuel e : Nat) (hn : 0 < n) : powMod n a fuel e < n := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hn
  | succ fuel =>
      simp only [powMod]
      split
      · exact Nat.mod_lt _ hn
      · split <;> exact Nat.mod_lt _ hn

theorem powMod_cast (n a fuel e : Nat) (he : e < 2^fuel) :
    (powMod n a fuel e : ZMod n) = (a : ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
      have : e = 0 := by simpa using he
      subst e
      simp [powMod]
  | succ fuel ih =>
      have hhalf : e / 2 < 2^fuel := by
        have hh : e < 2^fuel * 2 := by simpa only [pow_succ] using he
        omega
      by_cases hz : e = 0
      · subst e; simp [powMod]
      · simp only [powMod, hz, if_false]
        split
        · rename_i heven
          simp only [ZMod.natCast_mod, Nat.cast_mul, ih _ hhalf]
          rw [← pow_two, ← pow_mul]
          congr 1
          omega
        · rename_i hodd
          simp only [ZMod.natCast_mod, Nat.cast_mul, ih _ hhalf]
          rw [← pow_two, ← pow_mul, ← pow_succ]
          congr 1
          omega

def factorProduct (fs : List (Nat × Nat)) : Nat :=
  (fs.map fun qe => qe.1^qe.2).prod

theorem prime_dvd_factorProduct {q : Nat} (hq : q.Prime)
    (fs : List (Nat × Nat)) (hd : q ∣ factorProduct fs) :
    ∃ qe ∈ fs, q ∣ qe.1 := by
  induction fs with
  | nil =>
      simp [factorProduct] at hd
      exact (hq.ne_one hd).elim
  | cons qe fs ih =>
      have hh : q ∣ qe.1^qe.2 * factorProduct fs := by
        simpa only [factorProduct, List.map_cons, List.prod_cons] using hd
      rcases hq.dvd_mul.mp hh with hhead | htail
      · exact ⟨qe, List.mem_cons_self, hq.dvd_of_dvd_pow hhead⟩
      · obtain ⟨r, hr, hqr⟩ := ih htail
        exact ⟨r, List.mem_cons_of_mem _ hr, hqr⟩

def lucasCheck (n a fuel : Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (1 < n ∧ n < 2^fuel) &&
  (factorProduct fs == n-1) &&
  (powMod n a fuel (n-1) == 1) &&
  fs.all (fun qe => powMod n a fuel ((n-1)/qe.1) != 1)

theorem prime_of_lucasCheck (n a fuel : Nat) (fs : List (Nat × Nat))
    (hprime : ∀ qe ∈ fs, Nat.Prime qe.1)
    (hc : lucasCheck n a fuel fs = true) : n.Prime := by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hn, hnf⟩, hprod⟩, hpow⟩, hf⟩ := hc
  have hn1 : n-1 < 2^fuel := lt_of_le_of_lt (Nat.sub_le _ _) hnf
  apply lucas_primality n (a : ZMod n)
  · rw [← powMod_cast n a fuel (n-1) hn1, hpow]
    simp
  · intro q hq hqd
    have hd : q ∣ factorProduct fs := by rwa [hprod]
    obtain ⟨qe, hqe, hdqe⟩ := prime_dvd_factorProduct hq fs hd
    have heq : q = qe.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime qe hqe)).mp hdqe
    subst q
    have htest := List.all_eq_true.mp hf qe hqe
    have hne : powMod n a fuel ((n-1)/qe.1) ≠ 1 := by simpa using htest
    have hbound : (n-1)/qe.1 < 2^fuel :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hn1
    rw [← powMod_cast n a fuel ((n-1)/qe.1) hbound]
    intro hbad
    have hv := congrArg ZMod.val hbad
    simp only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hv
    rw [Nat.mod_eq_of_lt (powMod_lt _ _ _ _ (by omega)), Nat.mod_eq_of_lt hn] at hv
    exact hne hv

def indexedFactors (values : Nat → Nat) (fs : List (Nat × Nat)) :
    List (Nat × Nat) := fs.map fun ie => (values ie.1, ie.2)

def dagCheckAt (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel i : Nat) : Bool :=
  if values i = 2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    lucasCheck (values i) (bases i) fuel (indexedFactors values (factors i))

theorem dagCheckAt_sound (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel count : Nat)
    (hc : ∀ i < count, dagCheckAt values bases factors fuel i = true) :
    ∀ i < count, (values i).Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hci := hc i hi
      by_cases ht : values i = 2
      · rw [ht]; exact Nat.prime_two
      · simp only [dagCheckAt, ht, if_false, Bool.and_eq_true] at hci
        apply prime_of_lucasCheck _ _ _ _ ?_ hci.2
        intro qe hqe
        obtain ⟨ie, hie, heq⟩ := List.mem_map.mp hqe
        subst qe
        have hlt : ie.1 < i := by
          simpa only [decide_eq_true_eq] using List.all_eq_true.mp hci.1 ie hie
        exact ih ie.1 hlt (lt_trans hlt hi)

def rangeCheck (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | count + 1 => test start && rangeCheck test (start+1) count

theorem rangeCheck_sound (test : Nat → Bool) (start count : Nat)
    (hc : rangeCheck test start count = true) :
    ∀ i, start ≤ i → i < start+count → test i = true := by
  induction count generalizing start with
  | zero => intro i hlo hhi; omega
  | succ count ih =>
      have hh : test start = true ∧ rangeCheck test (start+1) count = true := by
        simpa only [rangeCheck, Bool.and_eq_true] using hc
      intro i hlo hhi
      by_cases heq : i = start
      · subst i; exact hh.1
      · exact ih (start+1) hh.2 i (by omega) (by omega)

theorem prime_of_rangeCheck (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel count : Nat)
    (hc : rangeCheck (dagCheckAt values bases factors fuel) 0 count = true) :
    ∀ i < count, (values i).Prime := by
  apply dagCheckAt_sound values bases factors fuel count
  intro i hi
  exact rangeCheck_sound _ 0 count hc i (Nat.zero_le _) (by simpa using hi)

theorem powMod_ne_one (n a fuel e : Nat) (hn : 1 < n) (he : e < 2^fuel)
    (hc : powMod n a fuel e ≠ 1) : (a : ZMod n)^e ≠ 1 := by
  rw [← powMod_cast n a fuel e he]
  intro hbad
  have hv := congrArg ZMod.val hbad
  simp only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at hv
  rw [Nat.mod_eq_of_lt (powMod_lt _ _ _ _ (by omega)), Nat.mod_eq_of_lt hn] at hv
  exact hc hv

def lucasHalfCheck (n a fuel : Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (2 < n ∧ n % 2 = 1 ∧ n < 2^fuel) &&
  (factorProduct fs == n-1) &&
  (powMod n a fuel ((n-1)/2) == n-1) &&
  fs.all (fun qe => (qe.1 == 2) || (powMod n a fuel ((n-1)/qe.1) != 1))

theorem prime_of_lucasHalfCheck (n a fuel : Nat) (fs : List (Nat × Nat))
    (hprime : ∀ qe ∈ fs, Nat.Prime qe.1)
    (hc : lucasHalfCheck n a fuel fs = true) : n.Prime := by
  simp only [lucasHalfCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hn, hodd, hnf⟩, hprod⟩, hhalf⟩, hf⟩ := hc
  have hn1 : n-1 < 2^fuel := lt_of_le_of_lt (Nat.sub_le _ _) hnf
  have hhbound : (n-1)/2 < 2^fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hn1
  have hhalfcast : (a : ZMod n)^((n-1)/2) = -1 := by
    rw [← powMod_cast n a fuel ((n-1)/2) hhbound, hhalf,
      Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  apply lucas_primality n (a : ZMod n)
  · have heven : (n-1)/2*2 = n-1 := by omega
    rw [← heven, pow_mul, hhalfcast]
    simp
  · intro q hq hqd
    by_cases htwo : q = 2
    · subst q
      apply powMod_ne_one n a fuel ((n-1)/2) (by omega) hhbound
      rw [hhalf]
      omega
    · have hd : q ∣ factorProduct fs := by rwa [hprod]
      obtain ⟨qe, hqe, hdqe⟩ := prime_dvd_factorProduct hq fs hd
      have heq : q = qe.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime qe hqe)).mp hdqe
      subst q
      have htest := List.all_eq_true.mp hf qe hqe
      have hne : powMod n a fuel ((n-1)/qe.1) ≠ 1 := by
        simpa [htwo] using htest
      exact powMod_ne_one n a fuel _ (by omega)
        (lt_of_le_of_lt (Nat.div_le_self _ _) hn1) hne

def dagHalfCheckAt (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel i : Nat) : Bool :=
  if values i = 2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    lucasHalfCheck (values i) (bases i) fuel (indexedFactors values (factors i))

theorem dagHalfCheckAt_sound (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel count : Nat)
    (hc : ∀ i < count, dagHalfCheckAt values bases factors fuel i = true) :
    ∀ i < count, (values i).Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hci := hc i hi
      by_cases ht : values i = 2
      · rw [ht]; exact Nat.prime_two
      · simp only [dagHalfCheckAt, ht, if_false, Bool.and_eq_true] at hci
        apply prime_of_lucasHalfCheck _ _ _ _ ?_ hci.2
        intro qe hqe
        obtain ⟨ie, hie, heq⟩ := List.mem_map.mp hqe
        subst qe
        have hlt : ie.1 < i := by
          simpa only [decide_eq_true_eq] using List.all_eq_true.mp hci.1 ie hie
        exact ih ie.1 hlt (lt_trans hlt hi)

theorem prime_of_halfRangeCheck (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel count : Nat)
    (hc : rangeCheck (dagHalfCheckAt values bases factors fuel) 0 count = true) :
    ∀ i < count, (values i).Prime := by
  apply dagHalfCheckAt_sound values bases factors fuel count
  intro i hi
  exact rangeCheck_sound _ 0 count hc i (Nat.zero_le _) (by simpa using hi)

end P156Lucas

namespace P156LucasFast

def forceNat (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

theorem forceNat_eq (n : Nat) (f : Nat → Bool) : forceNat n f = f n := by
  cases n <;> rfl

/-- F is the product of the unprocessed prime powers. The incoming base is
already raised to the product of the processed prime powers. -/
def descCheck (n fuel : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (q,e)::fs, a, F =>
    forceNat q fun q =>
    forceNat e fun e =>
    forceNat (q^e) fun W =>
    forceNat (F/q) fun E =>
      decide (1 < q ∧ 0 < e ∧ W < 2^fuel ∧ E < 2^fuel) &&
      (if q = 2 then P156Lucas.powMod n a fuel E == n-1
        else P156Lucas.powMod n a fuel E != 1) &&
      match fs with
      | [] => true
      | _::_ => forceNat (P156Lucas.powMod n a fuel W) fun b =>
        forceNat (F/W) fun G => descCheck n fuel fs b G

def lucasDescCheck (n a fuel : Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (2 < n ∧ n % 2 = 1 ∧ n < 2^fuel) &&
  (P156Lucas.factorProduct fs == n-1) &&
  fs.any (fun qe => qe.1 == 2) &&
  descCheck n fuel fs.reverse a (n-1)

def headProperty (n a F q : Nat) : Prop :=
  if q = 2 then (a : ZMod n)^(F/q) = -1 else (a : ZMod n)^(F/q) ≠ 1

end P156LucasFast

namespace P156LucasFast

open P156Lucas

theorem factorProduct_cons (qe : Nat × Nat) (fs : List (Nat × Nat)) :
    factorProduct (qe::fs) = qe.1^qe.2 * factorProduct fs := rfl

theorem factorProduct_reverse (fs : List (Nat × Nat)) :
    factorProduct fs.reverse = factorProduct fs := by
  simp only [factorProduct, List.map_reverse, List.prod_reverse]

theorem factor_dvd_factorProduct (fs : List (Nat × Nat))
    (qe : Nat × Nat) (hqe : qe ∈ fs) (he : 0 < qe.2) : qe.1 ∣ factorProduct fs := by
  have hpower : qe.1 ∣ qe.1^qe.2 := by
    refine ⟨qe.1^(qe.2-1), ?_⟩
    rw [← pow_succ']
    congr 1
    omega
  apply dvd_trans hpower
  exact List.dvd_prod (List.mem_map.mpr ⟨qe, hqe, rfl⟩)

/-- Each checked condition is transported back to the original base. -/
theorem descCheck_sound (n fuel : Nat) (hn : 2 < n) (fs : List (Nat × Nat)) :
    ∀ a F, F = factorProduct fs → descCheck n fuel fs a F = true →
      ∀ qe ∈ fs, 1 < qe.1 ∧ 0 < qe.2 ∧ headProperty n a F qe.1 := by
  induction fs with
  | nil =>
    intro a F hF hc qe hqe
    simp at hqe
  | cons qe fs ih =>
    rcases qe with ⟨q,e⟩
    intro a F hF hc
    simp only [descCheck, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hq, he, hW, hE⟩, hhead⟩, htail⟩ := hc
    have hheadProp : headProperty n a F q := by
      unfold headProperty
      split
      · rename_i htwo
        have htest : powMod n a fuel (F/q) = n-1 := by
          simpa [htwo] using hhead
        rw [← powMod_cast n a fuel (F/q) hE, htest,
          Nat.cast_sub (by omega : 1 ≤ n)]
        simp
      · rename_i htwo
        have htest : powMod n a fuel (F/q) ≠ 1 := by
          simpa [htwo] using hhead
        exact powMod_ne_one n a fuel (F/q) (by omega) hE htest
    intro qe hqe
    rcases List.mem_cons.mp hqe with heq | hqe
    · subst qe
      exact ⟨hq, he, hheadProp⟩
    · have hWpos : 0 < q^e := pow_pos (by omega) e
      have hF' : F = q^e * factorProduct fs := by
        simpa only [factorProduct_cons] using hF
      have hG : F/(q^e) = factorProduct fs := by
        rw [hF', Nat.mul_div_cancel_left _ hWpos]
      have hcTail : descCheck n fuel fs (powMod n a fuel (q^e)) (F/(q^e)) = true := by
        cases fs with
        | nil => simp at hqe
        | cons t ts => simpa only [forceNat_eq] using htail
      obtain ⟨hqq, hqePos, hs⟩ :=
        ih (powMod n a fuel (q^e)) (F/(q^e)) hG hcTail qe hqe
      have hdiv : qe.1 ∣ factorProduct fs := factor_dvd_factorProduct fs qe hqe hqePos
      have hpower : (powMod n a fuel (q^e) : ZMod n)^((F/(q^e))/qe.1) =
          (a : ZMod n)^(F/qe.1) := by
        rw [powMod_cast n a fuel (q^e) hW, ← pow_mul, hG,
          ← Nat.mul_div_assoc _ hdiv, ← hF']
      refine ⟨hqq, hqePos, ?_⟩
      simpa only [headProperty, hpower] using hs

/-- No primality assumptions are used here: the shared-power checks imply the
original independent-power checks, so the existing DAG proof remains valid. -/
theorem lucasDescCheck_implies_half (n a fuel : Nat) (fs : List (Nat × Nat))
    (hc : lucasDescCheck n a fuel fs = true) : lucasHalfCheck n a fuel fs = true := by
  simp only [lucasDescCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hn, hodd, hnf⟩, hprod⟩, htwo⟩, hdesc⟩ := hc
  have hF : n-1 = factorProduct fs.reverse := by
    rw [factorProduct_reverse, hprod]
  have hs := descCheck_sound n fuel hn fs.reverse a (n-1) hF hdesc
  have hs' : ∀ qe ∈ fs, 1 < qe.1 ∧ 0 < qe.2 ∧ headProperty n a (n-1) qe.1 := by
    intro qe hqe
    exact hs qe (by simpa only [List.mem_reverse] using hqe)
  have hn1 : n-1 < 2^fuel := lt_of_le_of_lt (Nat.sub_le _ _) hnf
  have hhbound : (n-1)/2 < 2^fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hn1
  obtain ⟨qe, hqe, hqeTwo⟩ := List.any_eq_true.mp htwo
  have hqeTwo' : qe.1 = 2 := by simpa using hqeTwo
  have hhalfCast : (a : ZMod n)^((n-1)/2) = -1 := by
    have h := (hs' qe hqe).2.2
    simpa [headProperty, hqeTwo'] using h
  have hnCast : ((n-1 : Nat) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have hresCast : (powMod n a fuel ((n-1)/2) : ZMod n) = ((n-1 : Nat) : ZMod n) := by
    rw [powMod_cast n a fuel ((n-1)/2) hhbound, hhalfCast, hnCast]
  have hhalf : powMod n a fuel ((n-1)/2) = n-1 := by
    have h := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hresCast
    rw [Nat.mod_eq_of_lt (powMod_lt n a fuel _ (by omega)),
      Nat.mod_eq_of_lt (by omega : n-1 < n)] at h
    exact h
  have hall : fs.all (fun qe => (qe.1 == 2) || (powMod n a fuel ((n-1)/qe.1) != 1)) = true := by
    apply List.all_eq_true.mpr
    intro qe hqe
    by_cases h2 : qe.1 = 2
    · simp [h2]
    · have hneCast : (a : ZMod n)^((n-1)/qe.1) ≠ 1 := by
        simpa only [headProperty, if_neg h2] using (hs' qe hqe).2.2
      have hbound : (n-1)/qe.1 < 2^fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hn1
      have hne : powMod n a fuel ((n-1)/qe.1) ≠ 1 := by
        intro hbad
        apply hneCast
        rw [← powMod_cast n a fuel ((n-1)/qe.1) hbound, hbad, Nat.cast_one]
      simp [h2, hne]
  simp only [lucasHalfCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hn, hodd, hnf⟩, hprod⟩, hhalf⟩, hall⟩

def dagDescCheckAt (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel i : Nat) : Bool :=
  if values i = 2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    lucasDescCheck (values i) (bases i) fuel (indexedFactors values (factors i))

theorem dagDescCheckAt_implies_half (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel i : Nat)
    (hc : dagDescCheckAt values bases factors fuel i = true) :
    dagHalfCheckAt values bases factors fuel i = true := by
  by_cases ht : values i = 2
  · simp [dagHalfCheckAt, ht]
  · simp only [dagDescCheckAt, ht, if_false, Bool.and_eq_true] at hc
    simp only [dagHalfCheckAt, ht, if_false, Bool.and_eq_true]
    exact ⟨hc.1, lucasDescCheck_implies_half _ _ _ _ hc.2⟩

theorem rangeCheck_mono (f g : Nat → Bool) (hfg : ∀ i, f i = true → g i = true)
    (start count : Nat) (hc : rangeCheck f start count = true) :
    rangeCheck g start count = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    have hh : f start = true ∧ rangeCheck f (start+1) count = true := by
      simpa only [rangeCheck, Bool.and_eq_true] using hc
    simp only [rangeCheck, Bool.and_eq_true]
    exact ⟨hfg start hh.1, ih (start+1) hh.2⟩

end P156LucasFast

/-! A partial-factor primality certificate with a shared modular power. -/

namespace P156Pocklington

def forceNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem forceNat_eq (n : ℕ) (f : ℕ → Bool) : forceNat n f = f n := by
  cases n <;> rfl

/-- A divisor which fails the `n / q` test contains the entire supplied
prime power dividing `n`. The exponent need not be the exact valuation. -/
theorem prime_pow_dvd_of_dvd_not_dvd_div (q K n r : ℕ)
    (hq : q.Prime) (hpow : q ^ K ∣ n) (hr : r ∣ n)
    (hquot : ¬ r ∣ n / q) : q ^ K ∣ r := by
  obtain ⟨t, ht⟩ := hr
  have hcop : Nat.Coprime q t := by
    apply hq.coprime_iff_not_dvd.mpr
    intro hqt
    obtain ⟨u, hu⟩ := hqt
    apply hquot
    refine ⟨u, ?_⟩
    rw [ht, hu, Nat.mul_left_comm r q u]
    exact Nat.mul_div_cancel_left _ hq.pos
  apply (hcop.pow_left K).dvd_of_dvd_mul_right
  simpa only [ht] using hpow

/-- A Pocklington criterion using one known prime power greater than `√N`.
The gcd condition ensures that the order test survives in every prime
quotient of `ZMod N`. -/
theorem prime_of_prime_pow_dvd_pred (N q K w : ℕ) (a : ZMod N)
    (hN : 1 < N) (hq : q.Prime) (hdiv : q ^ K ∣ N - 1)
    (hsize : N < (q ^ K) ^ 2) (hpow : a ^ (N - 1) = 1)
    (hw : a ^ ((N - 1) / q) = (w : ZMod N))
    (hcop : Nat.gcd (w + N - 1) N = 1) : N.Prime := by
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  let : Fact p.Prime := ⟨hp⟩
  let f : ZMod N →+* ZMod p := ZMod.castHom hpN (ZMod p)
  let b : ZMod p := f a
  have hbpow : b ^ (N - 1) = 1 := by
    simpa only [map_pow, map_one] using congrArg f hpow
  have hbw : b ^ ((N - 1) / q) = (w : ZMod p) := by
    simpa only [map_pow, map_natCast] using congrArg f hw
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hbpow
    exact zero_ne_one hbpow
  have hord : orderOf b ∣ N - 1 := orderOf_dvd_of_pow_eq_one hbpow
  have hquot : ¬ orderOf b ∣ (N - 1) / q := by
    intro hd
    have hone : b ^ ((N - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hwone : (w : ZMod p) = 1 := hbw.symm.trans hone
    have hNzero : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpN
    have hwd : p ∣ w + N - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ w + N), Nat.cast_add,
        Nat.cast_one, hwone, hNzero]
      simp
    have hpone : p ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd hwd hpN
    exact hp.ne_one (Nat.dvd_one.mp hpone)
  have hF : q ^ K ∣ orderOf b :=
    prime_pow_dvd_of_dvd_not_dvd_div q K (N - 1) (orderOf b) hq hdiv hord hquot
  have hFp : q ^ K ∣ p - 1 := hF.trans (ZMod.orderOf_dvd_card_sub_one hb)
  have hbound : q ^ K ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
  have hle : q ^ K ≤ p := hbound.trans (Nat.sub_le p 1)
  have hsquare : (q ^ K) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hle 2
  exact (not_lt_of_ge (hsquare.trans hpsq)) hsize

/-- Computing `w = a^((N-1)/q)` once allows the Fermat test to be replaced
with `w^q = 1`. This retains the short quotient exponent and shares its work. -/
theorem prime_of_shared_power (N q K w : ℕ) (a : ZMod N)
    (hN : 1 < N) (hq : q.Prime) (hK : 0 < K)
    (hdiv : q ^ K ∣ N - 1) (hsize : N < (q ^ K) ^ 2)
    (hw : a ^ ((N - 1) / q) = (w : ZMod N))
    (hwpow : (w : ZMod N) ^ q = 1)
    (hcop : Nat.gcd (w + N - 1) N = 1) : N.Prime := by
  have hqd : q ∣ N - 1 := (dvd_pow_self q (Nat.ne_of_gt hK)).trans hdiv
  have hpow : a ^ (N - 1) = 1 := by
    rw [← Nat.div_mul_cancel hqd, pow_mul, hw]
    exact hwpow
  exact prime_of_prime_pow_dvd_pred N q K w a hN hq hdiv hsize hpow hw hcop

/-- A Boolean certificate. The selected factor `q` is independently proved
prime by an earlier node of the certificate DAG. -/
def check (N a q K fuel : ℕ) : Bool :=
  forceNat q fun q =>
  forceNat K fun K =>
  forceNat (q ^ K) fun Q =>
    decide (1 < N ∧ 0 < K ∧ Q ∣ N - 1 ∧ N < Q ^ 2 ∧ N < 2 ^ fuel) &&
    forceNat ((N - 1) / q) fun E =>
    forceNat (P156Lucas.powMod N a fuel E) fun w =>
      (P156Lucas.powMod N w fuel q == 1) && (Nat.gcd (w + N - 1) N == 1)

theorem prime_of_check (N a q K fuel : ℕ) (hq : q.Prime)
    (hc : check N a q K fuel = true) : N.Prime := by
  simp only [check, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨hN, hK, hdiv, hsize, hnf⟩, hwpow, hcop⟩ := hc
  let w := P156Lucas.powMod N a fuel ((N - 1) / q)
  have hqd : q ∣ N - 1 := (dvd_pow_self q (Nat.ne_of_gt hK)).trans hdiv
  have hqle : q ≤ N - 1 := Nat.le_of_dvd (by omega) hqd
  have hqfuel : q < 2 ^ fuel := lt_of_le_of_lt (hqle.trans (Nat.sub_le _ _)) hnf
  have hquotfuel : (N - 1) / q < 2 ^ fuel :=
    lt_of_le_of_lt ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) hnf
  apply prime_of_shared_power N q K w (a : ZMod N) hN hq hK hdiv hsize
  · exact (P156Lucas.powMod_cast N a fuel _ hquotfuel).symm
  · rw [← P156Lucas.powMod_cast N w fuel q hqfuel]
    change (P156Lucas.powMod N (P156Lucas.powMod N a fuel ((N - 1) / q)) fuel q :
      ZMod N) = 1
    rw [hwpow]
    simp
  · exact hcop

end P156Pocklington

namespace P156Pocklington

open P156Lucas

/-- Prefer the shared-power Pocklington certificate when one supplied prime
power is already larger than `√n`; otherwise use the full Lucas certificate. -/
def hybridCheck (n a fuel : Nat) (fs : List (Nat × Nat)) : Bool :=
  match fs.find? (fun qe => decide (n < (qe.1 ^ qe.2) ^ 2)) with
  | none => P156LucasFast.lucasDescCheck n a fuel fs
  | some (q,K) => check n a q K fuel

theorem prime_of_hybridCheck (n a fuel : Nat) (fs : List (Nat × Nat))
    (hprime : ∀ qe ∈ fs, Nat.Prime qe.1)
    (hc : hybridCheck n a fuel fs = true) : n.Prime := by
  cases hfind : fs.find? (fun qe => decide (n < (qe.1 ^ qe.2) ^ 2)) with
  | none =>
      have hd : P156LucasFast.lucasDescCheck n a fuel fs = true := by
        simpa only [hybridCheck, hfind] using hc
      exact prime_of_lucasHalfCheck n a fuel fs hprime
        (P156LucasFast.lucasDescCheck_implies_half n a fuel fs hd)
  | some qe =>
      rcases qe with ⟨q,K⟩
      have hm : (q,K) ∈ fs := List.mem_of_find?_eq_some hfind
      have hp : q.Prime := hprime (q,K) hm
      apply prime_of_check n a q K fuel hp
      simpa only [hybridCheck, hfind] using hc

def dagHybridCheckAt (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel i : Nat) : Bool :=
  if values i = 2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    hybridCheck (values i) (bases i) fuel (indexedFactors values (factors i))

theorem dagHybridCheckAt_sound (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel count : Nat)
    (hc : ∀ i < count, dagHybridCheckAt values bases factors fuel i = true) :
    ∀ i < count, (values i).Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
      intro hi
      have hci := hc i hi
      by_cases ht : values i = 2
      · rw [ht]; exact Nat.prime_two
      · simp only [dagHybridCheckAt, ht, if_false, Bool.and_eq_true] at hci
        apply prime_of_hybridCheck _ _ _ _ ?_ hci.2
        intro qe hqe
        obtain ⟨ie, hie, heq⟩ := List.mem_map.mp hqe
        subst qe
        have hlt : ie.1 < i := by
          simpa only [decide_eq_true_eq] using List.all_eq_true.mp hci.1 ie hie
        exact ih ie.1 hlt (lt_trans hlt hi)

theorem prime_of_hybridRangeCheck (values bases : Nat → Nat)
    (factors : Nat → List (Nat × Nat)) (fuel count : Nat)
    (hc : rangeCheck (dagHybridCheckAt values bases factors fuel) 0 count = true) :
    ∀ i < count, (values i).Prime := by
  apply dagHybridCheckAt_sound values bases factors fuel count
  intro i hi
  exact rangeCheck_sound _ 0 count hc i (Nat.zero_le _) (by simpa using hi)

end P156Pocklington

namespace P156DAG

inductive DataTree where
  | leaf : Nat → DataTree
  | node : DataTree → DataTree → DataTree

def treeGet : DataTree → Nat → Nat
  | .leaf n, _ => n
  | .node a b, i => if i % 2 = 0 then treeGet a (i/2) else treeGet b (i/2)

def field (width data offset : Nat) : Nat :=
  (data >>> offset) &&& ((1 <<< width)-1)

def valueTree : DataTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0x4de67258dc662b0f86c1e02fb78bbdd2e571b7da6c762b057eb559ab54ea34ea5d2a8b44a0cfe71369acce6530964a64f2491c863d1d8d45e2b148943e1d0b84c220d0581c0a030109) (.leaf 0x6c6e6bfc19caebc19c001eeaebc19c001ee9ebc19c00049be68404ccd0f4e5b55a000d32e5b55a000d31e5b55a000abfe268abe2bea7e00000002184e00000002183e00000001eb1da9ca5000de0da9ca5000306da9ca5000305d6f34c5e5401d586ba002364d586ba002363d586ba000e97d4eb198defdcd0b9dd00d188d0b9dd00d187d0b9dd0006abcc31fa006474cc31fa006473cc31fa0004efc7eb3000412ec7eb30001560c7eb3000155fc3e1da002e32c3e1da002e31c3e1da000c24c01283001815c01283000102c01283000101bc79e60034dabc79e60034d9bc79e60019efbb01895f93d3b914fa007362b914fa007361b914fa001dcab5e0ce001692b5e0ce001691b5e0ce000f75b2daad003ceab2daad003ce9b2daad000699b20bd80d19dbb13455f15f53b000000010c2b000000010b0b000000010afad4e52802e98ad4e52802e97ad4e52800183ad40399fc961aac35d005736aac35d005735aac35d0011b2aa8102fd5f66aa0ec6e46e4aa94b308b6159a88f1172849ab0)) (.node (.leaf 0x4db93e6bdab326979864ecc2c7e5c3532add594b3bca461e4f9ff275d393ae8c9cae64c1cb260e39219ec8a9b6402e71dcaf8e42bc7027e37a671894b8b3e9c57b662bdaf154cb89b6bc3f6261d0f70b74385128c213561099b0699183499c183260c18f0575b81d44c091fdf5b1ef79697b912bdc88deb99ef4b3b79e7dbc76b5e37c6f054778027bbb1d5dc362eb5d175647baa90dd2f6ae943174a17ba21ddce572e632372e3395) (.leaf 0x0))) (.node (.node (.leaf 0x62adc51b894f120e217c393871f08de0dfc0f3817efe2df65bec77c26f6cde8bbc8b75e6ea7dd47b9f371f6e3bdc4bb88f7016dd8da4db4276806cd8d945b22f6176c2dd855b01f5ebeba6d6ffade75a6eb3ad64dac97585eb0ad5c9aacf558ea9ed4f7a98b5276a36d449a86b4ffe9f7d3dba70f4b269638f) (.leaf 0x0)) (.node (.leaf 0x78f3f9e7dc49254f3622a1bcd88a85f229fd0fc5c074af008c37bb323c76ecc8f1d7af06814e957e207a39578be80812cb9a4449ae691126799e3726e5f8ae5f96d5bb7e56a5d239551aa9e4bff93b8e13953e2bd3d27848a17ee0b3d57382cf55be02a126b8000687e0001a1b754df7ddb2c2b9b6cb0ae5da9cd47366fb7a3d88974e757d7f30d5f5fcbf57ba380d586d0474d4c437d2058def470ad42d10b9043442e40fd0f18d47431882bd0b9e6f342b62edcf4a48233aba265cc69275331a49d3cc31fc2b2fffc8dca3906f727e9b19c9ce81c3237a5c4c80a7dab2029f69c7eb450f1d9bd98c50270ef135ba0e9e) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x5a4ecdb669b2ad916c4b615b09d81eb9b5c1adad66eabf543a9bd496a3f511a82d38e9ab4b1a4fd2668eb471a37d11685f421a0dcfce7db3eb9efcebe70f3819aecd2668b34399bcc6661b2fd966cae651f27392fc8c641b1fb8f3c7163571a78d0c66e31b1838b48d) (.leaf 0x43e1da000000edae1f0ed000000313b0f876800000189b8025060000056dfc01283000000a236009418000005116f1e7980000166bd78f3cc00000b35dbc79e6000000dc6dc8a7d0000011012e453e80000088077229f4000002784b5e0ce000001318daf0670000003572d78338000001ab765b55a000003114b2daad000001889d96d5680000010eec0000000000fac9600000000007d63b0000000000241e56a729400001e42eb5394a0000005a15a9ca50000002cfaac35d000004c775561ae80000263b6ab0d7400000178f50b9dd0000036f6a85cee800001b7ad42e77400000cbde9863f400000af5d4c31fa0000057ada618fd0000000c4d1facc000001405a8fd66000000a02b47eb3000000247ba1f0ed00000091850f87680000048be87c3b4000000c4f40128300000350aa00941800001a84d004a0c00000288e78f3cc00000b35f3c79e60000059469e3cf3000002ca2ce453e800000880a7229f400000081d3914fa00000040d9af067000000dce4d78338000006e6e6bc19c000000d5d32daad0000038b2996d56800001c58ccb6ab400000622a60000000000b551300000000005aa7980000000001f594b5394a0000432925a9ca50000219472d4e528000001689561ae80000263bcab0d74000002e6a5586ba000001733285cee80000f2dcbd)) (.node (.leaf 0x5db7bceddb3f36cbadfb52372da91b8ed071db66721bb2ba8bd84bba6c082275c283facefdbd5e4546ab574355ab9fa87a64d3b77f69ba0034c4c35a5b505d24d7b68c375b4569e5a2a821d146626874c9342254da112a5d0724067e56a33f236d9b2004ccea8f66700f32fb97197dcb7cbe31a6548a3729c82d949a7bc9bf4ce43ea1b1e5ead8f2f55c6c76fe34e6631777ab8ad490c458db61cb32b0e061987030bc2a4eb61408db05799d8175f8c07c20e0384df00ff5d7f4b68bfa5b3dfcdee2fc3b237da0e199) (.leaf 0x0))) (.node (.node (.leaf 0x4182305aec16b7057ac149f04c7c12f70464bffc2fec7bf202fc20beaaafaa9be926f936be452f6fcbd8bef623bd3def31bbc9b6f111bbe9aef60bbabeee62bb986ed8fbb086e9a0ba486e7c8b978ee592b9646e3d8b8d3ae231b7fa6df9eb71dadc53b7066db1ab694ad93eb642ed8b3b627ad890b623ed7d3b5ea6d75ab59bad60ab581ed5d4b4eb6d39bb4966d12e92) (.leaf 0x0)) (.node (.leaf 0x6752a4928f96d5689abe5b55a0cdb96d568335e53c5db0238f34ee0b1e0000049cb800001271e000000fdb6a7295c26da9ca570976a729449bd73bce16d357943462dd5b727efb3561aeaa12d586baa847561ae97e8d4c131bd6344d014cffd0b9dd84c342e77612fd0b9dd03e730c7e8b40cc31fa2cff30c7e803ccc31fa00ef2c9e902acca436f00871fc36bca3c7eb3049fb1facc127dc7eb30166b1486d2934c4e2b9fb23111111169c3e1da35370f8768618c3e1da185f0489a489cc01283f393004a0fce3c012831bc2fd877199bbdb6de5176f6bb2c720bd933498a2f24a03b3cbc79e6dec2f1e79b7afbc79e63faaf0fbe5770ba0b89bc12e453ea010b914fa803ee453e8195b6f8b158fad9ad87ec7b5e0ce0aa6d783381f8b5e0ce07dececd0101cb2daadb492cb6ab6d23a6) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x452c4fc4dc38c34c2ec2cc29c28c1fc19c14c13c11c10c0ac02bfbbf6bf5bf0bedbe9be7be4be1bddbdabcfbcebc6bc5bbcbb9bb6bb0babbaaba8ba7b9bb93b8fb89b84b7eb7db7bb78b6fb6cb69b66b62b5db5cb51b50b4eb42b41b3fb3cb328c) (.leaf 0x6bc19c0000088baf06700000221e5b55a0000d08f96d5680001db8e5b55a000076df8000000000fdee0000000003f778000000000579da9ca500004fcb6a729400013f1da9ca500003dfb6a72940000f7dd73091e5c0b4cf561ae80002544d586ba0000950f561ae80001635d0b9dd000279f342e7740009e7bd0b9dd0000af6b30c7e80005811cc31fa0000249330c7e80000923c9fd60912cb9771facc0000bbd4c7eb300001507b1facc0000541dc3e1da00007ccb0f87680001f31c3e1da000020a3004a0c00018b4c01283000062cf004a0c0000759bce32ccccccd12f1e7980002e5fbc79e600001982f1e798000065fb914fa0001d41ae453e80007505b914fa00000b06d78338000141cb5e0ce0000506ed783380000111b2daad000140d2cb6ab40005033b2daad00003b72c3449b6db6db7b0ced3dd87bc96c000000003834b000000000e0cec0000000007efad4e5280003ae2b5394a0000eb7ad4e5280001efeb3d377972f1c8aac35d00011c2aab0d740004709aac35d00004a8aa173ba0004f3ea85cee800132daa173ba0004cb5a618fd0000124a9863f40000491a618fd0000034a9863f400000d1b6)) (.node (.leaf 0x4db5f19791672c73fe580c6ca83fd94ad1b295a2e52582c8f0a7919b57208d4640c4dc7e4e98d82e318e44e30f6ac61ed38aa05f12979e1a490c3239785872f0ac24e1439bc256bf8443b308875e0bf05c0a2df7dee92fa28d5f3c9ebe5de97cbbcef95ce5ef666bdaf1b7aa4def42adde5e41bc7f8b76bb2aeb6205d6c3fba9133738c1ae5c355c8d86b915ef718562e2d195c57bfb8acd3709802e06915c010ab7fc0f6f74fede17d5bc2f9b7396f6e6d3edafd8db12a597) (.leaf 0x0))) (.node (.node (.leaf 0x6fd5efb4efb3ef14eed0ee37ed28ed14ecf8ece9ec5fec48ec47eb8aeaf7ea86ea85ea71e98ae92ce8e1e897e896e7d4e732e70ae6ece6dde630e62ce584e582e49ee48ce48be46ee467e3dee3abe39ce320e2afe22be22ae1b3e1b2e192e13de0ede0a4e078e077e032dfeedfb8df46df13ded9de8bde79ddeddde7dde4dd1490) (.leaf 0x0)) (.node (.leaf 0x5ecec740f6a72a0ccda9ca6f9b6a729be5da68502275c522e84d6430d29b579ebf06d586ba3c3561ae8efd586ba13b55317845d3b3edca746769309d161897d742e7839cd0b9e0e6f42e7746fcf2909c573b8bbc77ce04e04e334400006cc79abc2730c7fba4cc31fb59330c7ed63cb0aa0cff23d42314c884785271facc423c7eb305131facc143c682b017314fd0272c51d9a23311dbb17dc3e1debf30f877afbc3e1db24b0895d677c16f50877038a1f7ec01283fc3004a0c36c012830d6ffcb14cebec665222fa22d840be33707a6f6bc36c1bcf4c8e8af1e7b606bc79ed816f1e79fd1bb1759e4eeade4817ba1e7d60ae55c888bb91500d0ae4540341b914fa2c6d8bf4774b5e0cf1a2d7833c67a2) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x5e17784dd63751dcdf72ddcaf719dc4b706dc0f700dbbf6e9db6b6d9dae36a6da3b683d9df674d9c7667d96f620d85f607d7e75f3d7475ccd72f5c6d6f759fd67b593d627575d5c7566d53b536d4d7500d3db4f4d3874dfd31f4b2d27f488d20b46cd1ab44fd0c342ed0b7428d07b40f8e) (.leaf 0x5586ba0000000635fd0b9dd00000006c06d0b9dd00000006c05cc31fa00000001662cc31fa00000001661c7eb30000000024d2c7eb30000000024d1c3e1da000000049dac3e1da000000049d9c0128300000002a24c0128300000002a23bc79e6000000019aabc79e6000000019a9b914fa0000000f4c8b914fa0000000f4c7b5e0ce0000000ab9cb5e0ce0000000ab9bb2daad00000005d9cb2daad00000005d9bb0000000000007b5ab0000000000007b59ad4e528000000634ead4e528000000026aad4e5280000000269aac35d0000000b07caac35d0000000b07baac35d000000031b0a85cee80000019dfaa85cee80000019df9a85cee80000003603a618fd00000010950a618fd0000001094fa618fd00000000b31a3f5980000000939ca3f5980000000939ba3f59800000001269a3f59800000001268a1f0ed00000003ed6a1f0ed00000003ed5a1f0ed000000024eda0094180000001512a009418000000054ca009418000000054b9e3cf300000001b7e9e3cf300000001b7d9e3cf300000000cd59c8a7d0000000ae009c8a7d0000000adff9c8a7d00000007a649af067000000055ce9af06700000000cd29af06700000000cd1996d5680000005454996d5680000005453996d5680000002ece98000000000003dad98000000000002f2298000000000002f2196a7294000000fcb496a7294000000fcb396a729400000001359561ae800000065be9561ae800000065bd9561ae8000000583ec4)) (.node (.leaf 0x7cb729bf7be6f7e85714fcf4c9bf727017ebe62b7d656c57acad89f523527e65b233cc695a798b68ef2cf73fe47eb93c6be5df8b09cbf0d0a61e0ad713c0923c77da98fef7cd3fddba4abbb7494f6d36d1eb8365dd445e77a7e83974f5993e95fa6dd231523a40f9af443a48e88748fd04c7f39b591ef343335e55886bc8e66838f72d6f1519d9e28cf69c519ecf88ad81f07ef6bdefdb7bbdec02b7b4d0eef1364edcee619b9dcc2f6f3999ed75471d8c6141afbb7275e77dd6bcefb9d6483b9abcfe4b4eca5fe95ba59d29b439a53686f45b2886870c319b) (.leaf 0x0))) (.node (.node (.leaf 0x58009afec35fbd6be0cd7943adecb58a8ead2cd51abaa0a35413ea7a9d4bfba833f4f8269ec4d3ccba73f34c3a68d4bd1799a2f2f45216810ad01a79ff5f3f7767e12cf5a39e4233c0e672f7cdccf9aea734a06693fcd1b59a2bf342066330cbdc9963cf28efe501ac970992ba3257364ae5c8e6f9139b1fcbe3f13c7df78f9671f1c63e1ac791b8e2cb1c2fe3283c61518b9e3153562a6993) (.leaf 0x0)) (.node (.leaf 0x5a9ca50bae3b5394a06ed36a09e00040ebe7ac12b67d586ba18f9dab0d7431f37561ae8073e691e9e64d90d0b9dd0723da173ba0e47742e7740fb46792088f2cacc31fa04efd9863f409df730c7e80322e4fc20ba5adc7eb30025878fd660029131facc00521e3a09a4d273c3e1da019c987c3b40338f0f8768021c614e5165165c1748092f1180672bf3ebf004a0c2bf6e0094181d16c0128303a2b78f3cc0190af1e7980320de3cf300075bc79e6000e9752490543c2e453e807da5c8a7d00fb3b914fa011cb6ee0c5962c2d7833805d05af06700b9fb5e0ce000c165b55a09a3acb6ab40720596d5680e3fb24e640a7d561a24db7002c0000023105800000461fb00000009735a9ca50bae6b5394a016e56a729402dbad413c01f915586ba18f9eab0d7413565561ae826aba85cee8391f50b9dd0592aa173ba0b24d41f8065068a685079503b4cccccce5ae9863f4130e530c7e8261bab) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x4939172063fc698c71762ac4f89311621c3f85b09e0dc1981f02603bfd7f6fd5f8be57bef5de8bcb78eee5d9bad752e85cbb8f716dddb9b716dad7dadb596aad1d9eb3b66ecd595b2963ac4d82b015f2bd577ae75c6b756b8b) (.leaf 0x65b55a0000c7fc29eaaaaaaab780000000215d70000000042b9e000000002689bf911555560936a72940027d26d4e528004fa3da9ca50003b2fab0d74000a33b561ae8001466eac35d0000fa8d0b9dd0012abda173ba002557742e77400169566d67063e7068ccdcef90274d19863f40013a2b30c7e8002744e618fd0004d2bcc1bf800009a993f082e8bb5df1facc000147663f59800014b8c7eb30000296f87c3b4000502b0f8768000a04e1f0ed000111cc01283000298f8025060004d73004a0c0009addfeab8da19471bd9334924945978f3cc000e74af1e798001ce8de3cf30000516b914fa00082bd7229f40010576e453e800051f5af06700051f0b5e0ce000a3df6bc19c000b85ecb6ab400245d596d5680048b9b2daad000271f6318c6318c77ec4359d38a1bfd830c26666709b0000000042bb6000000008572c0000000109b5800000002135aee3ad89d97655a9ca5000f182b5394a001e2fd6a72940027d2aac35d00028cf5586ba00022caab0d74000458d45198000007fa85cee800955f50b9dd000a3b2a173ba001475d30c7e8002745b3)) (.node (.leaf 0x4d3cd334507ccd8e33268fcc852b30c9dcbe31b2e619cad39f295a3c9d74b275d1c8f0a72367ec8d38322fa0c7947b1ae46c6b49b1a558c668b718ce2c61ed7167d2c59f4715137c445930b7bec221db08875c2133707be6c1a64706932c1a4c70618dc00a12feef2bfaa56fe2c2bf2d46fc872becc66faebabe5deaf860abde5a2f7967bdc65af66d4bcb43ef1ccabc643aeeae8bb5792eba1ebad882ea900ba5ed2e97b3ba3c36e8877b9a63ae5c6796) (.leaf 0x0))) (.node (.node (.leaf 0x4b1dcad8ca93ca52c962c941c8cec86fc85cc7dcc7dbc7cfc6b8c66ec5f0c5ecc5d7c5abc524c4cac4c0c449c442c3fbc3c7c3c2c377c368c367c359c2e9c2d2c2d1c2aec2a8c277c15ec158c097c073c052c047c020bfe7bfb0bfa5bf8abf89bf4dbeeabebabe9fbe9cbe99be7bbe76be1bbe0dbe03bdf5bdd7bd7abce6bc7d90) (.leaf 0x0)) (.node (.leaf 0x6bc19c96ebc19c95e82f4397e80828fce666668ae5b56f1ee5b5604ee5b5604de01dfaa8e00017d3e000156ce000156bdb707879da9cb568da9cb567da9cad10da8b7762d9a6716cd586ce6ad586ce69d586bf3ad3951370d1d5a349d0b9e70ed0b9e70dd0b9e051cff7acb7cf83ce0fcebe148fcc31fc94cc31fc93cc31fa0fcb25cffec922a2b8c7eb392ac7eb3929c7eb31e6c7eb31e5c3e1f896c3e1f895c3e1f0fbc30c4fe4c2ae6585c257d2d2c246b04ac18d31a5c012879ec012879dc01283d2be17d561bc79fcf2bc79fcf1bc79e945bbc44e9ebbc14adbbb74b7dcbb169c8fba8d8318b9d1635ab914fe86b914fe85b914faf6b8f71d7bb8124788a0) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x42e70a7c227076c1cf062c173044c0fb03bc0d3016c05300ec036fffbfcefe9bf3afccbef6fbabea2fa5be1ef65bd8ef62bd76f50bc7af09bc02ef0bbb6ed9bb4eecfbb12ebebae2e7cb9e6e70b96ee5ab932e46b902e27b896e22b85ae15b832e04b7eede2b77edc8b706db5b69eda38e) (.leaf 0x6000000000002b74e000000000002b73da9ca5000000d8a8da9ca5000000d8a7da9ca500000008e5d586ba0000004fe0d586ba0000001794d586ba0000001793d0b9dd000000c10bd0b9dd0000002d00d0b9dd0000002cffcc31fa00000046e6cc31fa00000046e5cc31fa00000020a6c7eb3000000068d0c7eb3000000068cfc7eb3000000033b7c3e1da0000003df2c3e1da000000263ac3e1da0000002639c0128300000071cac01283000000069cc01283000000069bbc79e60000004faabc79e60000004fa9bc79e6000000383ab914fa000001148ab914fa0000011489b914fa0000007254b5e0ce0000008730b5e0ce000000872fb5e0ce0000007d46b2daad0000005d27b2daad0000002a66b2daad0000002a65b0000000000015bab000000000001560b00000000000155fad4e528000006c54ad4e52800000089aad4e528000000899aac35d0000005100aac35d00000050ffaac35d0000000bcaa85cee8000007ce0a85cee8000007cdfa85cee8000001680a618fd0000002373a618fd00000009a2a618fd00000009a1a3f5980000003468a3f5980000001e36a3f5980000001e35a1f0ed000000131da1f0ed00000009a2a1f0ed00000009a1a00941800000034ea0094180000001b0a0094180000001af9e3cf300000038ca9e3cf300000038c99e3cf300000027d59c8a7d0000008a459c8a7d00000054b4c0)) (.node (.leaf 0x6d6c88fb17d7debca1d7ace87deadb3c7a21d24e82a4c39cab80e72adff9ab0e0e4ada5b8fb4c9e3cad2b8a33dae18692f8512f4e144bcf829c9fdee49537b4d0edde43ef73b986dc340d76ed9f8dbb67df6dc178db4769b64d903d8771b3606097d7da1475e77ddd79add359dfb6d677ed7558e21d48c6ff500c7ed39bccb4a6d0ed186eb3461babd0741433fe410cf4550f378a4ccd87e97356353cd576df338078cce01df30fe14cad1f472ab651c96ebd3221e90c87d43321f50bc6a210f14eee0c458db311636bc3e6edb0e31ef9a) (.leaf 0x0))) (.node (.node (.leaf 0x6c677b0daebbf7ad98eaf2faac8ea4afa7f6e9fc3a4b3e8d87a0b8e82dfa082e7c379d33e5543953be533392b7e467790aae420f8e55e35338c5ae31678c20e2c638a92e25d78947e1ac3861de15f37ff3df19f7bf7decbb7918dd7cb75f1dcef77105dc37f6ff8dbca76f22dba936e53dac87679ad99ab62b1d827b609dd721f5ab3d62a757acd55535414d4f5353b692) (.leaf 0x0)) (.node (.leaf 0x4012831085de3cf300d6af1e79806b378f3cc007bbc04b52b555d5cd0d0aa2e453e8e0597229f4702bb914fa11c5dbb9f8e2bd6db6db6e0b76bc19c0b1cb5e0ce00ff5af067007f6cb6ab428bd65b55a145db2daad04d1583060c1852c00000915160000048a7b0000010ec57c4b2a6696bc9e9ae9af5a9ca505dcad4e5282edd6a729400daac372cccdb5586ba0477aac35d010e5561ae8086ea9f054655954c6b70969aa4da87dcdd49d42815dea25dccce1550fd01a0c9a85cee9617542e774b0b6a173ba0a274f41c614dea65b4ccd24d30c7e8c7529863f463a74c31fa1e00a3f5982cd651facc166ae8fd6601d2347b690f1bea276c993fcd1219f115e687c3b42d7943e1da16bba1f0ed00b5d0f6db3fe9e824e5087f14012831086a00941845f5004a0c22f67fde589a073f3d4cdc7d9e8dd98c7ccf38cb3385678f3cc08a13c79e6044fa9) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x6deedbed5ed1ec6ec5ec3ec0ebceaae9fe9ee96e95e90e89e81e80e7de78e75e72e71e63e5de5ce5ae59e4ee4ae48e3be36e30e2fe2de08e05e03dfddfadf4df0deede7ddcddbdc6dc4dbddb7db2daedabda8da3d96d91d8dd8ad81d79d78d768c) (.leaf 0x6bc19c000027e0f5e0ce0000057b796d56800008e21cb6ab40000470fe5b55a00000b77f0000000000c363800000000061afc00000000011c7db54c333333699ed4e5280000b0136a729400001cc9b5394a00000e63d586ba0000100e6ac35d00000806f561ae8000021e5a173ba0000caced0b9dd00006566e85cee80000a7af30c7e8000077899863f4000013eccc31fa000009f5e3f59800001d41b1facc00000ea0b8fd6600000079bc3e1da000035a061f0ed00001acff0f8768000027df8025060000751bc012830000057f600941800002bf6f1e798000052a578f3cc00002951bc79e600001063dc8a7d000039f62e453e80001cfaf7229f4000006b7b9047c000000525af06700001948ad783380000ca436bc19c000027e1b2daad000023b8596d56800011dbecb6ab4000047116000000000186cb0000000000a11580000000005086b5394a000047b95a9ca5000023dbad4e52800003995561ae80000403aab0d7400000b7d5586ba000005bda85cee80005181542e77400028c06a173ba0000cacf4c37f9435e5102a618fd00002529530c7e8000129469863f4000013ed4c31fa000009f5a5f611f246badfd2399a740da74528fd6600000750747eb3000001bccb9)) (.node (.leaf 0x541544d27205d24633d21d84d111eed0cf88d08953d08952d07cbad077e6cf87b6cf87b5ce63cbcd4a35cceed8cbee5ccb08a2cb018ccb018bca0aa1c9fb20c95314c8d9fac8d382c836c2c797abc7947ac70bacc6c170c6c16fc6b49ac64afbc63fc4c5a08bc38186c38185c36655c2c396c2c395c1ea19c13046c08b97bffb25bfa5b4bef748bef747bef085bec1c6bdd7c6bd9c01bd1081bd0ab7bc3251bc0267bbfc0fbba245bb937fbb5d94bb5d93ba9133b9c02fb89721b7fc0eb7fc0d98) (.leaf 0x0))) (.node (.node (.leaf 0x52d6e91fb485da290d0f0e8503427fa088cff6e7a5b3b1f9d8eceade74b3394f9c8ccdf0e6c4f35f59aebcd6ce6a0f34ff994bcc66662e3316f9875cbf365ddb2ea59717cb61e58a72be395c0ca71e505b280b93fbc9c964d1f25479282c940e461b21758ec1c6aee35231a738cf0c6416304f174f8b8ec5ab62d5716778b2ec4c76259f12b7894c91) (.leaf 0x0)) (.node (.leaf 0x600001017da9ca569cda9ca5366da9ca5365da827800dd90958abcd8c56a42ed586bb4afd586ba528d586ba527d0b9ddec4d0b9ddec3d0b9dd879cf14814fbce58d1392cc31fb22dcc31fab0acc31fab09cbb1d6e0fc7eb30bdcc7eb30bdbc7eb30051c6981642dc4e379cfac3e1daf03c3e1da2eec3e1da2edc360617d1c2ee2d943c2b4ae528c01283465c01283030c0128302fbc79e665dbc79e6054bc79e6053bb93e7999bb8775954b9acd5e8ab914fb566b914fb565b914fb389b5e0ce6d8b5e0ce426b5e0ce425b563ac63fb49b35427b30a4a0f6b2daad741b2daad096b2daad095b22bfc563b1c713b9db15fc7359b02127f45b000019f2b0000114cb0000114baf6763a07ad6636b3fad4e54198ad4e54197ad4e529b3ac59e8a27a4) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x438d87170da61abc33786670b4e144c27384ab079e0e5c17b82cb04fe084c0f981ef02f6048c0438062ffa5fc5bf657dfefb5df61be777b92f645ebdbd757ae6f50de7bbcb57912f1c5e32bc437802effddebbbb7773eee25db8bb3975faeb55d66ba877456e80dcf5b9af7336e655cc5b94d7246e475c808f) (.leaf 0x0)) (.node (.leaf 0x53014d8e885c823431882b9fef4aecff7a56e7cd376f37595659a8c9c8ccb69ab663493ab30aedb796ca3eccb651f5e4f171cb26eee01924a5dac87d992e43eaef72029f6b8e2aa10c715507e323eb3f14906738a42afac3ebd7fe1cc822f0ddc5e1860a9a2c3054d0e181a1f704def098012daebfd71a35f984f22fcc278f7e47a7abe2ed1b5f0bd946f24365b78bfca0bb9380b5dc9c056eaac4ef742b078b91fae4dc76142ee3aa9a571d1f79b8d7cbbdc560d8ee0ad7117056b87b75a0cfdaf18bbed6abc4569eb326b4f5992da63bdaacee156966d647bb36954d599a459ecaccdb16537eb49d) (.leaf 0x0))) (.node (.node (.leaf 0x53454d30e8d30e7d2899d1938d12e2d063ad031bcfcdacf92ecf0d4cea52ce5eece5edcdda5cc23fcb950cb58acb41acadaeca6a3ca034ca033c99e2c9839c9638c8bf1c7949c5cf0c5cefc57b6c4c6dc36a3c349fc2f77c2618c2617c1d7ec1cc0c1832c131ec111dc0bd1c0a84c06f5c023fbfc72bf21cbf1e8bf1b8bef3abed5abed59beaa4be3abbdc89bdaf7bd841bd4d2bd478bcc0cbc36fbc323bbf9194) (.leaf 0x0)) (.node (.leaf 0x43e1da02f59b0f87680bd65c3e1da00a2030252c333488c0128302566b004a0c09599c0128300075ef1e798026d0bc79e6009b3ef1e79800ecab914fa01342ae453e804d09b914fa0000aae037d043e94b5e0ce004ffad78338013fdb5e0ce001a96cb6ab401f32b2daad007cc6cb6ab400879b2d34f0ca23ac6071f9953bb0000000f8d2c0000003e33b000000099dabf9115555abad4e52801fcab5394a007f1ad4e5280168eab0d74019b9aac35d001d2aab0d7400749aa8102fd5f66a173ba02808a85cee8094e2a173ba02537a751b101767e9863f401b4ea618fd006d369863f4004bfa539e7d35a9691d73e72d0ca434300001568fd660008caa3f598000f4a8fd660003d1a2539230e67e87c3b405eb3a1f0ed00277a87c3b4009dda1ef20c9c6428798f37eb3da1ded862cd8286d58d93e7ca0e08af8b0ba834faa64ccfa0ba4049788a8129619ae8da00941812b368025060109ea0094180427679eead5461a9e6b9137fb1a78f3cc0487eae) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x59f62d7b59d5752d434ad2746d0f41d033bcd734ccb2fcb32bca325c831dc7319c5b11c3b05c12febeef9bd6f3bbee9b9ee6b92e0b76dbb62d7b4ad1b32c8b1ac2afebdaeab7aceb0abaadaa2a5a7a9c8a) (.leaf 0x4c31fa00033ab30c7e8000ce9c9b92be2be2c71facc00030a2c7eb30000c2871facc0000a5cc3e1da00159f30f876800567bc3e1da0002817004a0c002994c01283000a64f004a0c0009aebd60305494032f1e79800269abc79e60009a66f1e798001ce9b914fa000cacae453e80032b1b914fa00082beda48a4154525b5e0ce000a3e2d78338000936b5e0ce00024d6d7833800060fb3dd9b380e92accccccccccfbb2daad0009176cb6ab400157eb2daad00055f6c00000003d62b00000000f586c0000000109bad4e5280078c2b5394a001bc0ad4e528006efeb4c4ea425dd4acfd8a22721feab0d74001d2eaac35d00074b6ab0d74000459a85cee80051daa173ba000d56a85cee80035569879ed25e6aea618fd000277a9863f40009dda618fd00019d68fd66000825ca3f598002096e8fd660001851a235e40000c8687c3b4002b3ea1f0ed000612287c3b4001847a00941800c0aa802506003029a00941800532a78f3cc0033de9e3cf3000cf7678f3cc00134d9e1dd5be80e1e7229f4003b949c8a7d000ee4e7229f4001959b2)) (.node (.leaf 0x6fd4ef785f7bbf2ddc500ee27ff65e83ae063d52d3e8d6a745ff3a1307d083fe835673f01b9f80bce99ce475cf236d390571c588fe23f7711fb787393c1575e02d36fd7177cb97bc7b9dda31eeb3db747f3b94badca5cee47876a293b32e9d8ac26c44f75f46faed68d76b3ebb00b5b9adabc8ad572fea987b51eada8588d3aed69846f4bed3a575bd28996944c744f61a1e56d07fde7d3cb393c39bf15cddd666ed2b376939b82695) (.leaf 0x0))) (.node (.node (.leaf 0x78a1f10be20fc1ef7e1ebf7d767a92f42de7e7ceaf9abf2f5e5c7cacf94df27fe487c81f87ff0ede1cbbfd77daef17dc77b3d764bec73d8bfb0c75deeb89d60baa1f4e0e989d307a5274a3e90bd1c3a15f425e845cfcb9eaf3b7e6c5cc8396972abe54dca9794bf290e4f7c9279237233e421c8078d071828f) (.leaf 0x0)) (.node (.leaf 0x6bc1a051d783409faf06725f5d8636ceaac78abd31bd5479b591ee72dab76ee5b56edbcb6ac09f913277c71d0323ee2e043b3c000343b8000686f0000ab6de38ffe5ba6ba6336c41ed46d4e6a38da9cd46fb5396ad3632022fec4cfb78d86a58afb0bc80c3608a6846b24e893d586d045ab0da087561b39aea5708f1d29e56fba224879b43e5b84e85ed900d0b9e70fa173cde342e79bbe6503778cc31fc959863f85330c7f09e5f784d9c90591c990faa4c31fad14363f5a285c7eb31e78e8f40d317137c2e2c212e4c55b36c189add073135ba0de1f0fc4bc340be5382c253eb039c9b360739365c012879f7c8d38faf4c3c115e9878219f) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x6cdf65faf3d64eae755baabd44e9f74f7a4dd1ae8bf45ba21d08e8174079fdcf6e76f3639abcc0e5e72b7951c98e46f22b8f5c72e3671af8c1c59e29f0ff87dc3be126feb7f3bf4df86fab7bfbcfde56f1b77bbb1dd76e83723b84dbb6dc36dbb6cdb0ed5f6a9b4f8d) (.leaf 0x7229f400000152cfc823e000000087aebc19c000001654baf0670000005951ebc19c0000010e6396d568000004e3ce5b55a00000138ef96d568000001533e0000000000199cb800000000006671e000000000002ac36a7294000000f0cda9ca50000003c2f6a729400000044dd586ba000000a203561ae8000001ed8d586ba0000007b5f42e77400000598ed0b9dd000001663742e774000003e70cc31fa000001e34b30c7e80000078d1cc31fa00000013471facc0000006d56c7eb30000001b5571facc0000000f1bc46bc80000003fe70f8768000003b6ac3e1da000000eda70f87680000004d1c01283000002b6fb004a0c00000adbdc012830000000362f1e79800000371abc79e6000000dc66f1e798000001c65b914fa0000013c22e453e8000004f07b914fa000000a96ad78338000004c62b5e0ce0000013186d78338000002ca9b2daad0000009c7acb6ab4000000876b2daad00000021d6c00000000009078b0000000000241dec00000000003339b00000000000cce2b5394a00000f216ad4e52800003c856b5394a000000786aac35d0000005e3aab0d7400000178daac35d0000003db2a173ba0000065eea85cee80000197b6a173ba000002cc7a618fd000000f1a69863f4000000312a618fd0000000c468fd6600000048f6a3f59800000123d68fd6600000036abbe)) (.node (.leaf 0x4322a2f0b1c4cc1967a70655d5c171167052064c0b399b020827c0709bb01c26dbff43eeff6567bf070d6fac3f8bd8c9f2f435a1bce331af31941bcc17baf305edbca90aef266debc53272f14397bc02722ee9e6cbb5d182eb5d10ba07c66e64cd2b9863b6e526ccb949b2ee4e7d1b8ec19ee0ae3db781712dd58ceb6b644ad82258b603ed2d80fb3b56d9e2d249e2b40babace55c0b333412cbc448b2f111ecaa589b1de3a2c710bab1b697ac3d623b0a25eac163c4b05393ec0ee0ab0078dac01e35b004ebebf5e36afcf0e6bc495d9a) (.leaf 0x0))) (.node (.node (.leaf 0x5499f5183d3ee34e4fd38474d84d360f4915d179b44ccd06134069d001b3f04cf83f3d39cf1733b1ecec773a78ce99339f7ce6b73884cd83b35d4cd73334a0cc89b3199cc3c72e51cb75f2bd3cabd729c6ca7172774c9a0f2678c95cf2483c8d5320e7c813b1d87c64131903c626b1781c54d70e87c380f0cfdc2ba30abec2abb0974c25cf0917c23ab0839c203b070d92) (.leaf 0x0)) (.node (.leaf 0x78f3cc035bea819999abc911456f1f914fa3816f229f41411e453e8281fc00baaf87f6ef9dd616ebc19c0979d7833812efaf067007ff2daad1356e5b55a26abcb6ab428bf875bcb9acf037a22222e0000048a9c000001fb38000003f5ee2110965dda9ca5126db5394a24d76a72941776ac35d2fd0d586ba5f9fab0d74043b5140164e9685cee9617d0b9dd03e5a173ba07c73fe08613ee618fd18eacc31fa2d019863f459ff2cd27bfc1e4ce4cc67dc91659771f90c110bdaf1fc36bca3e3f5982cd6c7eb3016698fd6602ccf1c4629221e1f0ed1a9ac3e1da353387c3b42d7b0f38f019b614f2cb1bcc0ec19d13b8025063783004a0c6efe00941845fbe950ae69178f3cc7f52f1e798fe9de3cf30228bc79e6044f76ce00003ee453e82825c8a7d032ab914fa06536bc19c154ad783382a8daf067025ea7) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x573d72d6cd67d60d5ed5ad55d4fd4cd4bd49d45d42d40d3fd3dd37d33d31d30d2bd1ed1cd18d10d0fcfbcfacf7cf5cf1cecce3cd4cd1ccdcc7cc4cc2cbbcb8cafcaccaaca7ca6c9ac97c92c91c8ec83c82c7cc77c74c70c6ec6dc61c5fc5ec568c) (.leaf 0x47eb3000001bcbc64824865bf6e0c3e1da000048e4c3e1da000048e3c3e1da000035a0c1e608a60dd81ec186f97dd49c3ac0128300000c00c0128300000bffc012830000057fc012830000057ebc79e600002dd2bc79e600002dd1bc79e6000014a9bc79e6000014a8b914fa000073ecb914fa00000b52b914fa00000b51b63e966666668ab5e0ce00003291b5e0ce00001ce0b5e0ce00001cdfb2daad00006846b2daad00006845b2daad000023b8b2845aca6b2a5db0000000000af2b0000000000af1b0000000000a11ad4e52800027e4ad4e52800027e3ad4e52800011eeab0159999999c1aac35d00002c6aaac35d00002c69aac35d000002dfa85cee800057b4a85cee800057b3a85cee80005181a857fd54e37b41a618fd0000b022a618fd0000b021a618fd00002529a51c18e7ac98eba3f598000177a8a3f598000177a7a3f59800000de6a1f0ed00002472a1f0ed00001050a1f0ed0000104fa0094180000eb2a0094180000eb1a00941800006009ed995d6bfb2739e3cf300005cbe9e3cf300005cbd9e3cf3000016e99c8a7d000005a99c8a7d000005a89c8a7d000005829c8a7d000005819b65c92492494c9af06700000e709af06700000e6fb8)) (.node (.leaf 0x6f74ffdd1c63b5bb1f696baeb046bd56c57a66a074cd3fe8ec09ccf44396b4ff294c0e49fedc7255b8e4aaf18af1e2e71dc5b1a38957a70d06bdf4473be4a877b7fbef6ff6dece89bd06ef79c29eef2c6dde58bbb4beb756336e9f83dcdbc9b90feb6ac83ecb9ecd8f8cdb10dcb621b8ebfde5d7ddadae93ef5c7396b2dcbd54b97a97973515e5e9d528d378b9a6f16f4b06f694459d15a79a2225343e626833c8d06047a0116f3e335e7c3dbcec5359d8a673a378e7130897) (.leaf 0x0))) (.node (.node (.leaf 0x44886234711298841c3c361ba30d9b866ac2e5615730ab784c9c25d612cf08958375c12f6096703a3819cc061e029700b18051bfa55fd26fe577eb6bf4c5f556f9117bf8bdd8deb32f2ed78d2bc1e5e0eeef4d7793bb98ddb16ed5b7674bb35dd842ebdf7598bab15d066e75573a9b9a3dcb26e40b71ffb8bf5c432e1ef70e8b850dc0f6e045701391) (.leaf 0x0)) (.node (.leaf 0x587dc04fdab0d74a53561ae84e6ac35d09bd1d6a6c17a173bbd8b42e7746f685cee8ddcd7b21d919863fdd2330c7fba3e618fd585c92fd7f0b924098f4b1facc42363f598845c7eb30bdd8d302c85b120608b8e1f0ed924c3e1db24787c3b45df0ac60537e0104d9f7c01283fc1802507f7f004a0c0c5ff50fd56bfbeb9ba77efad391af1e79fd15e3cf3fa1bc79e60557364d712ae5a0137cdca1f590db914fb5677229f458ae453e8b0dc22bce77b755e90fd6dc68a13ed8ec6cd2db04aa800b5e0ce4456bc19c886d7833909daab1e2acb5286f02369e042ecad0410095d986dd5dab2dab153d65b562a76cb6ab425d95a5828fb1a4696d962bce04d6c50a41d7d848e6a0cb017805c160000271ac00004e2d800008a6a3) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x71ffc6bf193c53f11fbf8eebbba2edc7b5ced5fb36ecd7b1dec0badbeb33abbeae3ab7ea77a8bea13a78e94ba2ae8379d6e6ff9afe60f97ce5e7965e55b953e53393de4bb92ce42b904e3ef8f6e2db8a2e273890e21387ee1f7872e06f806dfdb7e8df9f7d9df577d2df077bade8b7948e) (.leaf 0x5a9ca50000000c69cda9ca50000000c69bd586ba00000006360c4)) (.node (.leaf 0x653304ce48ed05e3dcb5ae3dcb59e162bb1df69ca6de8a941de26c9cde26c9bdd7f6bedcd2858dc35d21dc146bedbeff08db24fbfdadf57dda5f559d9f5d67d8c6140d8c613fd875191d56e051d4d1025d4d1024d454ea3d3b297ed3b297dd27175cd21941ed0c620acff7a57cee96eecee96edcecd17ccebb668cd6b72dcd10870ccb7091cb893ebcb651f6ca6b527ca677b6ca677b5c8a53adc792c34c715508c6de259c626642c626641c60f065c5ee3ecc582536c559ba9c4d5390c3da546c3a5b23c3054d1c223658c223657c186f4dc170ba5bf309e4be688aabe5b94e9c) (.leaf 0x0))) (.node (.node (.leaf 0x773e1ed747dac97b591f61e3ead2fd591fa6b6f4aa7e9433d10ef9d3bf37c3e5f3bcb8cf9245eff25dfe47bbf2f76b3edfb7d86d7b0c47603beb8d9d65c3aaf8f50d9e9fc1d3f7fa7b17400be7a99cec5b9886f2b0ae4675c8ce7911ef1cb9e2d2fc4eff894ff0f98e16c3c24337d456f8d1df19dbe3377599ee72bdcd97b9b2b71ee6dbd6dacd9b541b69c1ecf34d9e67b3c8b666aecc0793) (.leaf 0x0)) (.node (.leaf 0x78f3cc0487df8f3cc01368f229f4034e6f229f4034e5f229f402685ebc19c061daebc19c061d9ebc19c009ffe80ac408551e5b55a01296e5b55a01295e5b55a00f99e57aa000168e4a2de2035ae0000002502e0000002501e0000001f1ada9ca503768da9ca503767da9ca5003f9d7447fca6dad586ba01cf8d586ba01cf7d586ba003a5d0b9dd03ed0d0b9dd03ecfd0b9dd0129ccecb1a7a843cc31fa00da7cc31fa00c8acc31fa00c89c8686000024c7eb3002586c7eb3002585c7eb30001e9c651ba91fa8c3e1da00870c3e1da0086fc3e1da004efc012830afdac012830afd9c012830084fbc79e60243fbc79e6000eabc79e6000e9bb1be8ba2eab914fa01a73b914fa011cab914fa011c9b7ba7f3967fb5e0ce030edb5e0ce000c0b5e0ce000bfb4ed0e588dbb2daad04d1cb2daad04d1bb2daad0094bb0d06ebdd98b02271d305eb0000001281b0000000972b0000000971ae4a32419bfad4e5285d72ac) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x65bcab94f26e49c8f9071ee2fc4787f0be11c1b81efddf3bcf76eeadd1b9f72ee4dbfb676b6d5da7b3f666cad93b1f606bbd65abb55ea8d2fa5349e8dd17a2b44685d09a073fe7eceb9c335667ccd98f3065ecb195328e4e8b) (.leaf 0x47eb300001507e3f5980000a83b1facc000022c98fd6600001163c3e1da000148561f0ed0000a4270f87680001f3384e2d135a656cc094b0cccd4f36009418001651b004a0c000b28b8025060000c5abc79e60000bc45e3cf300005e1ef1e79800006617229f40006bbeb914fa00035dedc8a7d0000ea0ed7833800060fd6bc19c000307db5e0ce00005075a44795aed00d2cb6ab4000503565b55a0000c7eb2daad000063ed8000000009a22c000000004d0f6000000001c1aaf1dfa2587d55d6a7294000ecbab5394a000765b5a9ca5000075caac35d00011c2d561ae80007d42ab0d740003e9f50b9dd0005a54a85cee8002d29d42e774000996e9b28cdb6dc1454c31fa0009a56a618fd0004d2ad30c7e800001a68fd660000a3b147eb3000051d7a3f598000045950f876800088e287c3b4000446f43e1da0001485a009418001651d004a0c000a63a802506000531b3c79e60000bc49e3cf300005164f1e79800028ae7229f40006bbf3914fa000147c9c8a7d0000a3dcd7833800170ba6bc19c000b85b35e0ce000183f9af0670000c1f4d3ed66081a8a665b55a0004e3d32daad000271db5)) (.node (.leaf 0x6b6a9fabcb8e99a83a4a17e8bfe3a2ff7e7e42f9d436e6755395beee4c67792b78e41dff8e7d8e392af8d527e2c47b8b11de2c3577f406dfae6f7e44fdf4a3b7c2fbdec2d777963ddb94f75a3add2c7b747f2dd1fc7747ecdd1bc3728ffdc6ab36f215dbaadb6884ed9810f656fbd91587621b9d880b35f46ed7d1b75e4fbd76a735917ad5c6e3567b9d4bc9350b0cd378bb4c117d2fb4b4bed1d1ad7344b8acec537393c2ce4f073869ccde6df3733c96) (.leaf 0x0))) (.node (.node (.leaf 0x5c7cdc7bdbe5dbc8db59dab7da7bd9e2d98ed8f2d898d883d874d7bad7a7d77ed72cd6f3d69fd678d5f8d5ebd535d526d4c9d49cd49bd498d44bd41bd3dcd3d8d387d328d29dd29ad24dd211d180d0e2d0e1d0c6d0a0cff2ceadcde2cddecdd0cd75cd5bcd3fcce6cce5cc98cc64cc5ccc53cc37cc14cc0acbd2cba8cba1cb1e90) (.leaf 0x0)) (.node (.leaf 0x6bc19c88f5778bb8fa7ea46ebce6ce148e5b56f1e72dab78ef96d58a9fc5d28e05e273916f70000be9b80005f4bc00004e3dfa40b376f5f18c2f6a72b441b5395a1fda9ca6f9eac35f9d3561afce7ab0d7478d148d135685cf073b42e78145a173c0a1cf5ce9bfe7194eeab336a95cf98f35784cc31fb596618fd07b30c7e83b96c758d3c96bb9a1e3f59c9531face4a78fd660a2c7320f12e2a48aaa7133bd70d88edd8bec3e1f0fb61f0f87d70f877afd87c3bd7dc30b335be13f00e570847d2c5809716a0c02c3545e00941e93004a0f478025061bbc79ed81de3cf4a2af1e7a5137842581abbc44e9edd8b4e47ee577acf7722a01a1b914faf65c8a7d7aed94c18416bc19e34a1) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x4f733cdcf2b3b9cebf3aacdeb377cdbb365cd93359cd37332ccb331acc4f30acc0b2fccbef2f0cb1b2b9ca8729eca63283ca0326fc99b233c89b20cc82f1f1c7bb1e2c74f1cac6d71a9c68b19ac66715bc54714fc50f131c49711cc44b110c4370fac3e30f4c3bb0ebc38f0e0c32f0ca8e) (.leaf 0x50b9dd00000033bf742e7740000001ed8d0b9dd00000007b5f30c7e80000009e1ccc31fa0000002786f30c7e800000084a8c7eb300000001273b1facc0000000279cc7eb3000000009e6f0f87680000011220c3e1da0000004487f0f87680000001f6bc012830000000f04b004a0c0000003c11c0128300000000a9af1e7980000000dbfbc79e6000000005d2f1e7980000000173b914fa0000002458ae453e80000009161b914fa00000015c02d7833800000014eeb5e0ce000000053b6d783380000000669b2daad000000766e2cb6ab4000001d9b7b2daad0000000a8aac000000000015f84b0000000000057e0ec000000000001791ad4e528000001f96ab5394a00000011caad4e5280000004726ab0d740000009fc0aac35d00000027efeab0d7400000032dfa85cee8000006085aa173ba0000018215a85cee80000003db29863f40000004f0ea618fd000000105329863f4000000414ba3f59800000019dba8fd660000000676da3f59800000004f3a87c3b40000008910a1f0ed0000001ef9287c3b40000007be3a0094180000038e52802506000000e393a009418000000782678f3cc00000070749e3cf30000001c1ce78f3cc00000000ba9c8a7d000000392a27229f4000000e4a79c8a7d000000122c66bc19c000000fa8c9af0670000003ea2e6bc19c0000000a77996d568000003b37265b55a000000ba4e996d568000002e936600000000000afc2c2)) (.node (.leaf 0x4f9f75d9dd564f3ba5bbe6f1498cde292f9b396c3356353e6937e7cd2110199d838330c98a655498cca677b7945aabb25baf464b75e7c8a53ad910f4871de2bf632ea62c6266438bade6314eee0629ddbfc4e2ded88823eb0e96c8e1816edc302c9b849011f088d9660ece59c148191829031f012e2d60153edbf8d6d97e74926fce7c2df3f5febe5b94f7cb729af6327c5ec64f7bc8ed8378d6972f136b35e0e9b4bb26b4f764bc8aeb4624dd656c5ba07c65740f8c6e6416e5c66137b8cae157176116e2d5995c1dfd5b7835336edd256dd58cedb5b2249b) (.leaf 0x0))) (.node (.node (.leaf 0x4496b89067111661b37c35d185caf09fc6130cc21f983b83076160d54c1a7182d7305ade097bc0f45817a30295e0463c04877f92efec25f901bed5b7d486fa07df22fbe1537c0caf7055edf8bdbef7b79af66d5ec20bcd8d78fb2f176de210bb7af76b26e9a05d33fba3257443ae5c65c965b8dbb717c2e22edc098b7f936fd5adf6fdb8a9b714d6e296dbe2db5e2b6b476d17ed9dedb1e293) (.leaf 0x0)) (.node (.leaf 0x4c31fa04eff2674a29d00c7eb30073b31facc01cebc7eb300148b0f8768108cc3e1da0422f0f87680672c18269aaed7049ca10fe2c0e270a5bd3004a0c453cc01283114ef004a0c0e8bbdc2412168af1e7980321bc79e6003daf1e79800f5ba949507516e453e84716b914fa11c56e453e807dab5e0ce058e2d783381637b5e0ce01742d7833805cfb44a139bcbecef99f80f1b2daad04d12cb6ab41343b2daad01c82c68259b493b0000010ec2c0000043afb0000008c42bd08c7b6d3ad4e52805bab5394a006cad4e52801aeb343249d0aabb843282f2aec0680682aac35d04d5aab0d7408eeaac35d023b6a936a1f737aa26f0f99eaa173ba0b25a85cee8289aa173ba0a25a618fd0f0029863f43bffa618fd04c3a979682ceb8a4204315d5a8fd6601d22a3f598074868fd6600e76a1f0ed0211a87c3b402d6a1f0ed00b568576f2c2b7a0094188a7a802506210caa) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x458e28f12d88ac3f61e30e7858c2be14b0a384ec1ee0f3073834c14607b025807bff5ff6fe97ecbf4df76fb57d9beb5f4ef957bfbd4de9ef43783bbbdddaedb76abb45d72e95747b9f5ceae7172eb965caee4b71db89dc42e1d70bb825bfadf36f3b795ba6dc96e38d) (.leaf 0x50b9dd00001e5b7a173ba000006def30c7e80000f5556618fd00001eaa9cc31fa0000057af8fd66000000a02f1facc0000001da63f5980000003b3c3e1da00001d0c587c3b400003a1870f87680000048c600941800008b7ac012830000116f3802506000006a16f1e79800001651de3cf3000000336bc79e600000066b7229f40000044eae453e80000089cdc8a7d000000207b5e0ce0000057b56bc19c00000af66d78338000006e7596d56800002ddeb2daad000005bbb65b55a000007166c00000000016aa58000000000238eb0000000000471b5a9ca500002194ab5394a00002c0456a729400005807aac35d0000043c95586ba00000878eab0d74000002e6d42e7740000796ea85cee80000f2db50b9dd000014f5aa173ba000029ead34c0cf359c0275a618fd00001eaab4c31fa00001de229863f400003bc3d3017eaaaaaaafea3f598000001e6d47eb30000003cd68fd660000000ed5192b0fac687e17a1f0ed00000e86343e1da000009f7a87c3b4000013eed02081999999a89a0094180001d46d40128300003a8d6802506000022decf34655555556389e3cf300000831d3c79e600001063678f3cc000000cdce453e800000d6e9c8a7d000001adb3914fa0000022766c9ad1a3468d24cd7833800004fc2bb)) (.node (.leaf 0x7d4162fcfd7ffcba5efb424dfb233dfa0139f982f7f8dea4f89e52f804cef804cdf7800ef5076df37360f29366f2361af195c2f15efef12e42f12e41efe9d9efd520ee6d3eec07daebfb98eb7f5aeab62aeab629e9ef00e6d4d6e65b52e5f8a1e5e224e58ce5e54171e4ada5e49fece49febe1e7cee063bde00f1be009d7df3159df0b3bdef569dedfeededfeddca3fedb5c2fda91b9d973d8d973d7d91e01d8b0ead82d7dd71ce5d674a6d63a02d56ae8d532abd4f63cd45ca8d45796d4579598) (.leaf 0x0))) (.node (.node (.leaf 0x6896f423fa0cbd05ce82373eff9945cbd8e56172b079513ca61e3bef1ce38e6fc6abe316f180f8895c405e0b87046b8055be8cdee4eef6b77b3bb01dd7cee7ab7249b7c9dab0ed5036a5fb44bd9e26c79363c7b1ccd87eec13f600fafd7d7daeb7a35ba1adbbd6946b49754d5aa69d52aea4075115a84dd3f9e9ebb4f47a6c2d34de99a34c45a5c391) (.leaf 0x0)) (.node (.leaf 0x65b55a0cdf256ad2133849e00047c183060c2e0000101770000080b7800001273bfc88026dda9ca5709ed4e52b4e36a7295a6fab0d7695ed586bb4aeeac35d542755b8105c5a8d06d6cdd0b9dd879685ceec3c742e77613199b378205cc8a4ccd4e618fd916b30c7ec8b39863f401eca4448d086514c3e33f213bae2278fd66093fc7eb3005163f59802871bd2c062d89a141947c3e1daf0361f0ed78170f876861986a9bb45bc10b8fc5d6069e85613024dff28d802507e72c01283465600941a326f6c5d745f78f3cdbd8bc79e665d5e3cf332e6ee4f9e66774182f134b914fb3895c8a7d9c46e453ea0116d54b5afeb5e0ce6d85af06736bed783381f969c1379eeb32446386596d56da4acb6ab5d0565b55ae81b2bd500fcd8c5e69b1ac000067c96000033e3a5) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x52c3a54b4a76949d26da4c3492e8e5d189a28f438e850d09fa07f3f667d2cf879e4b3ad6748ce5f9c1738166a8cce799c331ce610cc1b97b32eee58fcadb950f29f652bca419257247e481c8b990f32166423c8138fdb1f763c4c7878e9b1ce6387c6a98d3b1a36345c67b8c07171e2bbc4d788b30fae1e38f) (.leaf 0x0)) (.node (.leaf 0x44a8154b0faf5fec3ebd7f70dfdeb1c366113f045b79ec0e726cf0025b5cc0096d6efcc4053bef447defa5c068be25ad0ef4c3c11bc5fe502f17f93fbbdde926ea07e5dba79a41ee6c4543b925c9eee433e2bb8ec285ae3b0a15b8cb7f66e2be898b8854d26df6b3bab7d5d2b2df07a23b66478eed991e3ab6223a5ad6abc44b5aaf10ed2afc40b47c8d92cf1cf94b3488936cd080c3b2bd5072ca66098b299825ec9085d1b207f002c709ca9b061876ac167aaeb01d848abed394cafb4e52ebbc87dcaee3ae5eb6a9897ad9615ceb658572ad1e251eb3ebaceacfaeb36abebf98aa68812aa9a2049aa380536a62929a9e) (.leaf 0x0))) (.node (.node (.leaf 0x72704f1715f13dbf130df074cefc29ee280edfb6edfb5edabaed916ed653eb4a8eaf50eae00ead28ea5ade8016e8015e7e03e71dee621be519ee4bffe45e6e253ee253de23f7e1d19e1ce0e1664e1440e0f3fe0b01dfa8cdf6a0dcea0dcd96dcd95dcd78dcd33dca5ddca5cdc5fbdbd0adaf71dabb2da7a4d9c43d9ba1d873ad8256d7ef4d7ef3d7ce0d7782d76b4d72dcd71cdd6c88d5d88d4339d3dc6d396a94) (.leaf 0x0)) (.node (.leaf 0x50b9dd00d189a173ba010c5342e77402189e618fd00360ccc31fa006c179863f400c8eb2b6fcdfb23863f598005274c7eb3000a4e78fd660002ac30f87680288061f0ed0050ffc3e1da002e3383e23bdca7e7004a0c001d76009418003adc012830001037ec84e01a71af64cd2495365e3cf3001d94bc79e6003b2778f3cc0069b6e65c3b542e65cbc29999a68b914fa0073637229f4000152e453e800029db1f4b333368b5e0ce001a956bc19c003526d78338005a4d9fee28b623ab34202666eb765b55a0079d6cb6ab400879596d568010f1b1253b1e5fb5611ae470c982c0000002676580000004cebb000000010b15db90539782ab9b2bf237bcd7108849277ead9d3000010b5a9ca5005d32b5394a005a356a729400b45abc89a9387cf5586ba00cdcaab0d74019b8d561ae802b9ba96c2e2be46f50b9dd014042a173ba02807d42e7740218aa618fd00360d4c31fa0025fa9863f4004bed2c40644f69fa3f59800527547eb300046528fd660008c9d129c918733faf) (.leaf 0x0))))))))

def factorTree : DataTree := (.node (.node (.node (.node (.node (.node (.node (.leaf 0x10054488e1108185100a4410803a20c5850c0c188022214c8430804a208403f10b0020cd043200871c10e20098831e10c201d8821005c418b0a09082021822103064c20980428f09314222030420178821006c410805a21508410d0852410c200b88210044410e0831a1042c442060d0041990861007c410e08524104a021460418803220868419108516141030e30208504880c1080262086841080222145841980862210428242060c58410c085221048020c80410a082121064020840410002f39710b4e58a2b39528a6e51a27e93a89ae4c4258925090246422390707f23e61e98f0073a3801b18d186663201868bc05a62c01568a284ee26412388d044220e0fd87783961b80ca86082be14209784481fe0ec06c82d814609003e81a80ae0440188078016000) (.leaf 0x16694410b4b2208502313bc4786841410a42a20d88d140a090838316344438b4222184ec91039c40cd1005440111060429038847a205d8c090830518074428b55a21c5aef10e29368858e20378c090830515834438a69221de8d0b0a0910382154dc410973e24008810e202388282143bc4bdd14323052e2ceb88711aac416f101b4786858504842470bbc620c589910a2f8689f118c44415100b440211c16121080a2d3988515aec458b47220c524f10d64402314222060e29bd880322008a93028712dfc41751039c401716141070e2db28851495c421310144605041810bcf621c5e25116265389426206391102821776c410a20a25978c0b0910302129c441f3103cc70685041c109446222f8806254282420e18588511a2e9d88a173c4410b91a2084e13114e440e5161220622283d88fc220598a0828216964418a7f62085e6110c2d0888215c1c4188456204d8805a201388042200d8a0840b16ab4410b4ae22c5b511162290886162105880422480c14537510e29a48877a342c282420e0c534f13bbc6041010a7ae20851af12edc589041430a1de25ee8a191028617cfc410a38228be891020213b3c40c3101e44065121060426178941a20178a11103026fbb769b26d3c68fb40992ac3c60fb0097cab8c5b7ac615f6aa052ca8f13969ae4c8a5d12028e4463a2a90a28003ca9de0e3e7023729a50cee6282e39598a9252c28793c893244821590387e23d41db8cc06262f616c89d84b22020e186982be11807d82f00b2000)) (.node (.leaf 0x1033c4093121040625608821145c418841220840792614221050620b68803a246081c404f1008c401320404248b885135244188516214411d26141210506209b8805a8060c423f106249a885100e470689041410806a20168b0a1028a101fc4013181220504233e8821113c41880be20128d090828b1078c4288a6220841ef104208b8803a282420a08404b100c488c1028807e20158c0a08287103f4402f2210406201c88022484420a18415914323041621da8821029c4011181410514210c88711e3c41082ea20842e310621458821130c428900e2344a0f10c22d08a711304438830220c408114423043823b588a12624410930629441ed10423e988210b6c41081e2201b8b0820210124786050484181899ce21840c9101144881010809a20148a20203103d4402f40306277988b114a44108022302c286440c1841af12e204188082302082c4eeb1162362885104fc404d1210404277188754ca9f14bea42502a7192fa9604a1a4991d28b244aa1e10767f43d69e40ee672c3879bc8daa68e3279820b925822a694c09d24cc25792488ea45821d90788023e41e38ea86ea35819d8c786022e41638a204862260f386a02e215409b83c81aa09603c817003a000) (.leaf 0x0))) (.node (.node (.leaf 0x1028c438803e382c408084123106201f893018a10054510841018808a2c246081442bd11a20db88210f6c431b08510ae445880c221440171814122050e205188210cac41881ba20c4683104212a8861053c438835e20c467910e382c486080c424910a2037883119bc410807a200a89082061011c6848810288096214447f10420118b190820390116200c8b0a202061016441080a620c40131a1412205042037882111cc41160831006c401322104062023882100fc705041038811e2084105104205f882101bc431003a208439f10c20898821008c5088c108881d2214439910420b48821004cd04841018802a2c4840808b8410844e20840151004c48c10288106208411f10a21c68831188c4108c3e21441311162025887457a1e90ba8303fd9f18f5278c3b79d70e7e7223729b20d5668e3389950c6e61a2fe9748b6a5982bd94f0a0e4ea266926090a45021990587b23bc1cf8e3069a33017d8b785822a414389a849a2300fd87783821a40b784e824e10a06582b812207402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x12c4c410807e200d8802a34302860e0c55ed10427ad8821537c418a0a6218454d109345048814509032200c8e0a091030615f044109e1624c57b91042b4d88711ecc40171614222060c28ac8851089c40331006c605041810a3a220848711005c401514121060c27d788311694405710055010189aea2084e771042bd288b14524410a96e208404d100fc403514223061a294788b101444033100c4401114206062a518861173440a526204062af488214604458af22208458f14723041c29d08871484c410838e20288802624a0a14467110094685850418389a3e24c4c9312e2630883141f44508dde23459018210dcc409f14125051628a188b100dc4035100cc4023141060c2bbd885115b44031161412306162aa98821398c4188eca226989082021057440311007c5048c1870817620278c1b0828712bfc4109eee2144739100e4402312105042b1888212e3c470843a20479418203147bc4509a0e2084b5510a21f788436288080c4e7f10a24e38825bbac595f2adc55faa894b6a0c4f7a74936a9984a4a4b11a68b642ea100fee7da3de9e80f067663869bc0d1a6703189850bee5da2d29620ad651a26592b892247422b90807b23bc1ac8cf05da2d015989d04361d40db866829212c087834016609603c80e803a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x4037104200c8b0a102021019c428838220878904881010807220c404910a201d88210c1c438802a2844408184013126031a2059882100ac450819221c4135104202988310064604881028803e38242080c4087106203888352106200d8802a40608408510620098d0b08207103bc418e0c0b10203100e4450818a21c41a3104200c8b1108206100445940c28805a2084017100444841010e12091020610b1c410858a2144063116384c242080dc042880422c244080840e110620208821004c705041030856e234401d1a30306200f880224060948458813a20840d91066824c4113104214f885100c4478c0b0a0910282100846848410108056214409510c3c382c20814406b106200e89281871042441082ea208402d1042065883462a2410e6856415a038fe27d43db9e08eaa73838d9bf8dc26c43479968c7a6203069758b725842b394f0a3e50227292c09064662138ff07be3c21d28de86ce33218a8be05862a613c890845e2120fa878838a1a80c5856024610607482f814207402b80e803a000) (.leaf 0x15bf44221101c440151a1412108042c0f89a4620258a09103061711c410a02a26678803220098f0c0a090848317a54410c19e20856ed1496458508881810b6e620856c712c6c4319141210606291c890b2218d8808e2460c14636f12623b388c6e2063880e62c48646104c60d91042f4588517014458a4d623c18d13391830517ae4488c5b620c5b5b10a30a088e16924428b732214523713ff44029100544941850a30621b98852220488c0a0838b166d4438b7822085825130b4408514121060c2c818851576c4fa11c181614107042f3c88517694410b5a62085d151042f8a8821699c410bfba20c5c5b10a2f3888b1607c4d231012c504841818bbda208536d144b4801124105042f4a88315bb45259161422106062d7f8821510453931008c7841410a472242c8863620238910307188fc410ba12208513f14014416f323051e2f8888d17a2c410a90223cb881164c282440e08591d104293588f06344ce440c085da310a2c1088716d6c428b25a21c57cd12d2440671004441488a46e27fe88052200a8920305166d4430b8ea238608710429378879e2052940a1118387648b0e1836ba05c1ad9962eafa550a8f94429ae4c8a5d12ae908475a33916289443ba168fee78c3b79d48df26dc34299a0c9662e30897d0bae5ba2ce9600a4e50a25c927089a4301ef8df06be3421788b5056e25611c87a839a1b00c985d82360b804d81f80c2000)) (.node (.leaf 0x491f104264e88d1439c42881a2302c286440c184baf104276c882142344108dc62144659106249a88313ec441880225c342c282420e1c50a9106204b880262c44a0a144119101ac605041458807a20088b0a191830b13d5c41080724d8060c48e7104217f88346242080c40df102845848814109cea2285297104220b88510754405b223040a200d8802a38344460c28404d1006c98504881810a6e2208403b628030a228188311a6c410982a20c412b100846088814308202302c284460c4440a31016450490145884aa20199308207145cc41885a6201d8c09082831106c41088222344131100bc4019121050427938821361441088d62284f8b10a222c8831180c41087aa2021a81831073c40131614122061c244988211fcc468a6722444e0d10e285b882101bc40511a162050620e28804a308080c41b31018cc841010813a20108e0b09083031013c40231e161220604201e88022382c2480c2c4add11a250f88512ac4418813220168e0a09083035b8ad5166eaf256aaae1536a7e530a91144e9da4dea5d925e8e0461a2590f283a3f99f58f7279c3ae9c38d7e6a233a9960c7661e2eb9648a9650c27792a091646e20e90007c63c61d48e306de3381748b3055e29213a89604221d20c985101ea0a604481b009e000) (.leaf 0x0))) (.node (.node (.leaf 0x401b1a14124050e20098c0b0a09103061110c410926e208440110c58302c2420a1c4adf10420198c0a091829c1a16142250522228e883100cc5200c1884ae20c401510044508881410806a20178b0820210eb4410802a6c24408184123106205b88f100dc40151e1040a201f8802e342081c447710a20588861011c40411210404227c8821027c410812e20c401b1004c9841038839620842b3104234389612a94410805e2c24c083c41f91042296883102fc41881da22843711042041880228060c801110620408802e2820808405718321040a200e880262c2440a0848cd1042134883101544021141040420158804e28408084011145220404200a88022342440a0847ab10620418b120820b10194705881010c0b0a11282c51299c468825a21440671816121050620228802e284080841a9114245e882101ec7060410288022382c2860a0c405f5210304205988312964410e0b12111028654aa941466a164fca71935296c49ca4711de8d2445a13105e7fa3ee9f00f027423929c20d926ac34799c8c666162fc9770b7e58a2b69540a6651627c930894a4662188fa879a3b01b88cc85fa2b614c899045e1fc0ef870830a14609484301ae09a0368140066000) (.leaf 0x0)) (.node (.leaf 0x15634458b4ee20c526311a25c3888fa202f8820212fd4402b182612406142578880d220138d0b0830513dbc41096162545920820615674410ab122084f71104283888312f644b471230414290b88212ddc410f2e30406269f8887a284440a085a1f11420e5882ea20128b0a092039715b94418b28e20c566710e23698842e202b8f0829313c4c4188c9e20eb920938287169d44389bfa201d88036282460c1c513312e297d88511c0c4347103344841410a86e22c4569103ac40111614222072427668821475c4109e922284d53100ec78584901828aa9a2144f89104263c8811634282480c7c517f12624fd888f2342860a0c4cc71e18162412307222b6788d145e4428b5222344fcf10426418b393020a11d744039100c4401d405062087881de200a88022284460e2c50db11c2d1d8871343c4aa9122040423cd880fe200a88022a0a0c45511069440111a143060e2bd788515cdc4588902202a8807e200e910830312c8c4051100bc9081418a59620c58cf10423a388b46382480a1c53791162b348831021440131c2a1814223080e2d07887643b1a989ac045daad7167eb00571ab19552a8c526a8c13e29aa4c6a4b121e8f246aa2110ce8204019ea8f1a77038f9c08d426843339928bf65de2e095c8aaa50e260929090e46a226906077a35219a8c605b227e11288203d618809b84681fa0b604c81f003a000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x402b10420b788510244428a1920197101c4418806e208402f11420138821e1640306202e8871057c4108026446061c404510a20448821a1450306200e8821e322030420aa8872a10420a988216225030a20128831a18161040a200b9908183100b4428810a208401b1004440c1080263840608689048410188172208401116122040a202b8821019c4188286208789080c10804220c408110c20128821a224031438302820838402710a2011883104dc42880a62189088c0c58808a218401d104842284017124030a203d886100a443880622084013141220404205388210064584841018803620c4079106200f8831007441080862089841080ea20c40112230316204f8824089fd0fae7b43cb9de8eba74038e9c00dc66b634c99f0cb263c30c97f0bd25cc2d49630ac253428b93e898649623591388323fc1ef8f0873e3821b28d2064a2fa16e8b0054628613189184522160f4873035e1920ae85002160ee06882d012e07a033812803a000) (.leaf 0x17a74410ab622a018b082021615c4189f8a26758f0e0b092038516d8c4e8b66a2145ad110c3066882151bc51c914222050c2f72882151ec4dc5162412206042e3388616c244b8b69221c44f5107344187101b440351e107162a3688262294420a0c5457105b4403b1008488c1850b29621c55a7100fc40351c1a1412208042f2c88217a94528c40a21c5c771062a8f899a234282460c2c549d12f0c402514122061430fe8821447c4e67100d4604881810a996280e8802a2820a085d3d10a2c0a88513b54472911a04605041838aa4e238da30908282150544c531814223060e2ed688c15d84438c24224c5a3110a2b94886142b447b51013440111a121070429578a19a2c282460c4457c51162f4e8821634c450b51221c4fc5133ac78705848c1c58a86222fd900422820a345f81104296c8a366284460a1c5cf310e2d9a88315714404d100e458508901cb8bf6e234547b1371458904841830967622f988af62011a028314b6c4613114ac4881410af9e2085b491042a2b882da201d880424440c1453231008c40152c161422208042fcf88217a94410b5ca208580d1142ed888267bb2e1936c44613b0297dabd05c4adb163ab00571ab194a2a0a4d3a629242904473a32915a85e4029fa0f1e73e3909c10d5666430a97e0bb65be2d09610a324ca25692408e64561ff8eb872234a1968c4055e29212187a032e17a0ae83e812207402b80e803a000)) (.node (.leaf 0x466d11c26fb88211d2c418814620218b0910282114d441096da21c4e69104208e88026382440a18516710e21278f0b110828210154706859014188fca21843df10a402188d1256c4108352203d89102021187441080be20188b0a09083031291448886c620c409f1012c6048414188c0220c4777104201a8805a38282420c0c4f9b10621e38871451446882ea344c2420a1c412510154684105883ca200b911820a1047c402116122050a20cb880e62440818486310a206088052302820a2c4be7106207e8803e6440808437510427038871037c406b1a1040e25198831043440c3141040c20b188046282440a08402d28127040e20eb8802e2c2820a1c41e91064440c109c66208409f100846848814108af2214403d100d46860414508c7221440d910074604881410803638502c2420c0c427b11420c38950185101bc406514122050e20c08802e2c2440a0842ad10626e98851080c40232220404223088212e444189ea22144ab910423128875acacf163ead855daa79502a3a50ea7813469864b4a53125e8f0469a2110ce84a4019f98f9277a3ae9d00e466e635399a0c425e22e295f8ac252228293a095248c22690187a238a1a98cd85de2d214589b844e1e20e286602a210a076834012207402b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x433f10421528851006c785850414388a1a20c405922503143c30286420a0c40bd10620288d091820e1020c418819e20848c510a302c284480a9840c511a217b8821016440431030a20198a19102021009440171810404203d883100ac788881010807a200f98183122b4410e0b1211082831062c410815623840171c161220504201c9410182104fc41883ca2084039141250422205f883100bc402930306201388046244080948430d0c0a111829110e84438824e208488910a21f6882621063868246081c40231a60306204e883115cc418811e20c409b106201188032284080840531004448810288052200a8c08202104e4418832620cd8428815a22c421d10421eb8821055c49880e621840231e16121050624308821217c42881f2208406310e216e8861094c428802e20088b182034baa5612368fe468a27910284c417a048fea7c23d29e20ea271c36e9b00d1665431b9810bce5ca2c69580a86526278935093a45e22590607f63de1e08e9072236619c8c705fe2e21628a1848e2080f5873837619e0c0859028e12a076834016609603c817007e000) (.leaf 0x0)) (.node (.leaf 0x10b5c427d10054585041838a68221c56151042c52882136bc410853a201a8805a2014982831600c410a3ca208489f100cc50c941458acb221c48811036458c881478a9d222846531009c705108418189f7a208423d1072c4029321050420238805640098a191830715004438ab9e22c578311625fe885100e440291005c78688901c789266204c8804a2440a0859c91042a4188a106a440111624523062c2bcb88b159bc4289fae22856eb1042bb7883100e440371e2814223071c216588282203b8b082871349445094ea201192191028214b74418b3622084e0f13e2cd488d14e5c450a0b221c4aef11abc5041010a7d220847a71051c5049414989a8220850331042b8f886103ec403d2a16144060c28e988d15754418992e208440d102ec407d122050426258821416c4108f0e20c08d0a090830e1104c41b11017448414188ba620dc880f6208144c3d10420ce88226201a8802e20a1446df100ac40151e122060425ac8820e342820a08413d1033c40b7141210604290f89f1077440112c14224060e2a0988b5f7af4976ab985bdac81606ae654faa09476a1e4e7a6c92c2908475a3391628944199f88f8a7a83ac9cf0e3e7023729b20ce262030196f0b3e5822b29520a5650e26792c88d644e218905078a3a81c58db863a3001718a504861fa0ee86082520e204481b003a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x405f104200d8b0a18203100b48900c28807a20840791062045882103bc41880528420608431f10420518821010442c8083100d4784841018802238282420a0c6890888103089122084101106202f88310c44410807621440274210306205b8871025c418802e200a8a0820b100c440211030a201089301871004c6850484141888de21d10468846620c4173104200a8a1118207104544388276228401f16141210504200c8a190820310be441080de20c40451042116882102f4410805a302440814403332203042029882100bc4023103052022c42df1042022887105944108082214405910c2098885111444b88052448061cd0410835220c40251a122040a210a8861e1c50306200c8b11102051056c410803628248081c403510420158d0a0820747ea32113687e430a11104e7fa3ee9f00f467903ad9c78de66d635c9a70cfe66231a9860bf65bc2c29560a364fe275933896247c22f910880a3d01d98e586f235c19f8c285ba2c014489d84b223c10f88083ca1c80d585f82d614e08c83f01b20a4043814806a000) (.leaf 0x606111629fa8a55a219a8c0a09103821663c41c51020c401b2a16107042bcf89c8e20198e0d0a09104021899c410ac4e2b018d1a0910306198dc410a93228db8847e20099110302162fc53911006c401114106042f7788518ec4468a192222b8814e202f88076200d911040215c0c4fa71007c401d1624107042de788b15f24554b103545041438b136251d8805a20088a191838e166fc4d5d12aac41058c3e229449f11195445d510e1443471060e261188bce21f08827a20198b111040513eec4869118ec413f1824107042f9688a15e3c54fd100a4c881410a70e24a69011a200a8b0a0838214cc44211101d44045100d4685048c2470b1ea2739880aa20108b0830717824488c7422084e8112c6444b11011440131a141080429fa8a55a219a8c0a09083831839c468b34e265d88042200e8802220c1c579f1391c40331c1a1412108042d8a8871679454871005c5841438ac4e2b018d1a090830216dd4418b9722085f171042a4c8a36e211f880264420c085eef10a2c4e89bae20088e1209183871888c458be0621462b11042864888ae2053880be201d88036442100858051289c6860504a81c38beaa2445bcf10e2c4d89476201688022286440e3456c915acc590881410c5fa20855631491c4649123050a2bed881be206e8811a342c282103861f110c261188bce21f08827a20198b11084021803c410b19624a78808a200e8c0b08382182a4438b39a20c68817a20328b0a0838715e3c54fd100a4c841410c9fa21461c7104299888422203a8808a201a8d0a09104828e0c5821eb08c837c082006fa079ebc81e06e7c708b7d1b46d38677b3498cabe85bead8161eaa450fa6f133e982482a29110e81a3d89e50e866f436b9ae8d3a63a30e96f0b3e5822b2937890e46a2268f8873637e1968ae853a22010186602f611005f828810a000)) (.node (.leaf 0x156b4410a0fe20c4adb1062a27885120bc458a66e20853671042879882149044188a5e21299818310764401d1006c50c1430949e208443b1044c50484143097b620c49a31222094880ca306420a0c4eb310a201d88052382c282460e2c4c351142232884ea282084c46b110e27d288214e54410938a20c51d510427c188213fa4410a84a20c533f10424bc88314b0c4509f6e21446f71222149880f22c2460a2c457d112e440c1085aa20a28b090828212ce44189e762144a57104271e88211f1c47893b621c4c5110e256588511dd44108a3a20318a091028615564410a1ba21880152a241230522274788710264403b100a4504841818868620568c0908282100acb8704981428a396208431d1030c5048814109ffe2084a2b11622a99003e406084085100dc4021161210606242e8821393c428a0ea21c41071e16325051e29338824ffa78938a9a84c5a5b92a293448ba38111e872415a038fe27aa3c69cd8e326da35e9a80d0666632498b0c1e5f22ea96e0b3657e2b094689c649c23f918888a4282058fb87a23b41cb8d4066631616c8af04c621c0ef87082f615e0a0842816209403b816803a000) (.leaf 0x0))) (.node (.node (.leaf 0x103b4428808684a061c40131004450c881438825e21c40291a16321050424768821062c45080fe200e891820b10e1c410839221c41c511626818821004c78585088418589506218409f1614123054c24e088311eec4288afe20c589148c1088805620148802620814403514423041a202c940b0820b12de441082a62084ce910a20328802e3c2084c40651a322041c20128803e200890202102cc68c841010814a200ea018310054401314223051a229d88310c4c468999a208411d10a3854302820a384079100548881010830621440131c1470406201e8c0b28203100dca048c107085ce20c40731c181210506204e8b19102021092c41885be20c40bb1c2220404202d8808e2820808407518261040a22188821285442883de20c4351106400a88326341240422201388022284440a1847f110423068831020c70c84101884ce214406518164040c200b880222c2480a34402d1e14222050c2128882567aa894b6a3e500a79138e9884b5a539262914467a2c90ea85841da078fe67aa3ba9d00e467063749aa8cea62c2fb9700af255c29f9488a0a4d224991d888240c1eb8ee86fa3481958c385b229a132892045620e0f887503521620a284a01e60d6050816803a000) (.leaf 0x0)) (.node (.leaf 0x16eac430b19a22c54b1104265a88242205d930828515804430ab36218566b10a227d880622013880422c44a0e1452a51042e6c88213c944d79124040a28d0882165e4430ae4e218565710426e189612200e890828713afc419f1006c58504841c38acea21c54c51162d50883153dc438a37621c556912e2a13882139c44ba5224040a2894897a2302081458a710627458802620088c0a211038714f14410b41a2184bed11d64404f161050c2966882139bc4a0310054c1018b5362384eff1097c404b123050a2ac7887138bc4677100848841428b60221858b112a2ee688d1165c401f1005cd0c981838b94622c53cf1142ba588b1417441631007c6881410afea22c518f1142a7c88d1526c410a59e20c4109102bc40a9100645888c1c509a9e214788046302820c2c4a091125490c901470ac0221c50a51004ca09048c18889b062501880822081c52a510c29ee88710e6c40a9100e4802f105042a338911550c410b872214579910a29fc8875a7acc962aac4553aa294daa024f2a72131296c4a7a4c922a8c4431a11905280c3f79f48f6a7983ac9c68dfa69c33f9988c225f42d59638a7a52026792c892a47820f90087ca3c81bb8d6867a3201818b984f62220ed86f82de12608483b012207402b80e803a000) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x1a14221040420168857010a2008920819110074458e0c0908202100548880c1080ea20840131e1030a20208831a16122040a201c8821014c418805e21840211062c48242081c403f10620278831006c428806a238705048810508182208401118203062c448062c402d10e3028442081840bb10a2011883100c443080222c24208147058c0c188036208401d10434446061540418e19081871a1614104222023882102ac4293082181440306201488210294428d0c0908202100dc418804e20840a11162008911018210084410808220c40191048420c4033106202d882100fc41080ae20a00458f0a181861632203046820c401f10a200c8831008c43140853e89ed0f427743ab9cb0dfe6e235a9a60cda6503199858bf25ce2d89650aee55a29794489ca4c225291e88ba4402118fb87963ae1c88db86b63381868bc05a62c014e8a004c623810d87f83c21b40cb85e82ba14a09684401e60d606182800fa06a02680c0026000) (.leaf 0x17f24418b7422084aa111ee4f0904881810c23a208547511dc4589048c1898a82e291a89182051750c428ad4e22c55871062c7c882174c4410b5922284a3511d3c45751c12206042d38882173f4438963e20838815a201f992030514a0c40651008c60585049020b8b40a2145c0d104288d89856202d8a090830f1654c438aeea2185aaf11e2c3e88517c4c470be562185e8d1042f6089116aec4189d462621880b6282460c2c5b1713a2fd58821609c418b2562185ccb1042984882ce38882440c184ee112efc6058904881c10afae20859f1104266a887ba202c92112830717f6c438a69622bb884a22420a18509d1229c425f122050e2d32886172dc418b05e21c57dd10c2a8c88312a8447b93c2412106162eae88314d7c52f912204042ee5882176e4410a6fe243b8a113028b16e44438ba8621858f91062730886ce202988022342440e3857d51042b5188b128d4474f115d4704841818a22620918802a34286460e1c5fa910e2d028825a5acb95beac2539a8d142e9fa4eea701346986496a4411e6890413a028fda7943bb9d68e7a7203819b98d926ac34798d8c325fc2ef9708b4a55627f938898a46c2278ff875a3901b98d5867231c1668ac04e225411b87c03a61b60cc84b82220f404d80e803a000)) (.node (.leaf 0x403f10044585048c1858908222c40251004d0901070856221c413d1017c4881010a0f220840511011c401120404228d88212a4c41896da20c411d26141220514283488212c044108b8e20841b7326030e202a8d0a093028710f0c41081c220408910202134c4410814220088a092029610b8c41083d620841a9101ec4841010822e200e8a091028612fac411e08b137ec418936e20843c710c2660882140f4410815a204e891020a140ec410851620846a710c218288210094401314323054424a888611f34410929e2184bc11042790882103fc401f321040424a18821218c4308d7e208408114424041c240788b105ac40b32030426dd88310114402f24121050625eb882110044708aba21c40771013c50c103080b620189210202100b4a049810288086652061440111816143230622244788d102b470d041010a00e21c41a528122040428008914ffa7893469864a3a4a91c28c4453a22909a8304099fd8f9278c3b79cc0e266cc3579a48ca660c2f79770b7e5a22c295a0a9650c277934896a49822890d082e3fa1ee8f007023641a38ca85ea2d81508a1047a220101879834e16809984181820a4037814803a000) (.leaf 0x0))) (.node (.node (.leaf 0x1009440191610404205b883105d4428808e2c44408144033100544881028803a3c2c2420a4445c110420988831028c43080522c446083c4079122206b885100a4401540306206d8821024c46880a2486060c413f116200c88026282420a0c402124123041a206a886182470306224388211654410890620c478110a2010930910206100cc78884103081fe22c40131c16141050e208d88210ad4410861a208407f1042067882100acc900c58805a200c8a0820710bf44108032382480828435711621508871159c41082da20c78c980c2880323c2c2420a0c4155106223088210bac410869620840b310422aa8821005c40151620404200c88022382081443c5106207388a102bc438803234282440a18418d116204688a100f4d040c5880fe20c421d106201188036244081841e910420258f0a082024baa561276906463a2290da8504199ff8fc27c43c69dc0ea67263849b08d1a67032698c0c265f62ec9690ade55228a93e09b64be25092108ae4181fd8f1875238c1b78d4865e2f216a8ae053627e130891040a1c60d486302de13208a83e01960ae048814806a000) (.leaf 0x0)) (.node (.leaf 0x492b10044785888818109e5e2084bf3106238c88066200c8b1828611234402d10054784881810863a20598f0c09103021517441082a22031880ba2c2820c184aaf10e29f388613b944709042202c8803e2c20a1c557d104264388515d74438983e27455c110624c2881a2386080c487b10cec88810288b5a20698c120828211b044045100648881410870220358c112828f1545c41096ca20845df1127440111040428628821051c4051100b44015121060627bc885132cc4288c7a344c284460c4450fb1222386888fe282420a4c4de110c20c1880f64c4480a2c47ed1090c504881410879a218b8806a2080848bf102e4508881410a576208494b1012458504881810896220148803e200e88282154ac430966a20c4a631042b6b882146344188e1e204292110828211a84401718161412207142ad188215b544108ce6202b8d0b0a0830212c4c430844e202d8808a3c20a08564f10425e288210a5c42011007c504148888ba21768e1820315bcc458831620198802e6480a3848c110dfc5081010a9be208492d10f7458410108256204488032342440c2c56e310e2b2d883659b2598f2c285e7ae016c6b0a576ab41566a62522a8a14169ee4e8a6492a690c45da1d10ae83a3f89f50ee275439b9bc8daa68e33898a8bc659a2a994d89ce48c237914886a4181fd8ed06ba3401918b5056e26612488b03b619c0bf84b81de0d204980e803a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x106fc41080264c2420814402d1c1210404200d931018210f8c42880ca218408b10a20448871816322040c203a8831008c70c0c18804e20099018236114202088210354410d0b0a1108291106c441887a6208b0410810e244402b1c121040620118c091020210134428805e284420838401f24121040c2066882100cc41880a220840111e22104064c28a0630401b14222040e20ce88390122203388310ed441080a620840111814121050c202f8851614323041a200b8e091020210124438806a2147868504841410c0b09282052624121040c20268821008c5048c103880262c4440819c0428872e21440271c1210404201299101821036c428806a20840151004cc0c1880223424608284185106210f88210094401f1030a4c448061440bf10450208406510c21bc88549ba40919a8a0441a19909282c4009f90f6e7803b69d40e667003719b18d6669633098b0c1e5da2d29620ad654e28c93d89824a424891d08ae43a1fe8f8076a3801b18d186262e815e8a804d623611188183a21a40c385a82660fe070831011a06a02680e803a000) (.leaf 0x1639c40951009440111c1614123092c2c898ac9a200a882131672c438b0ce277388e8a2083462f31042b0d88d4a20168d13093038b18ea4428b86221c547113dfc455914221060c2fd68851542c4fc3126645041458ad122235885c220178a091038a1705c410acc227b488272342440c08628510a2cdb88d1657c56df22104062dda88218c44428c1722185ab91042fb288e18aa44b8bdae20854e51415c41b5100b441410c732208555b1357c4829222050e31298821692c458b87a2145a1d10e29d88a0ee236c91102861807c418b58a22862951042c738812a201288022382c2824412085d411162e7d8871672c4388362204b880864019880323c2c2884414185fc11042f8788518584438c7522085e4d10a27428974e241a880323c2820e2c5fad10a2b44888d621708805e282420e0c597b10a2efe88218a14428a8162746895ea2440a08600310431888831611448a310494401112206042e0c88217d94410c44a2145dc11222eca882147f44ef5137445041410bdae208555b1357c482922105042dd188e5e6ae116ceb1e580aa81506a66506a7c133e93448ba2f9142884422a0a10167ee3e89ed0f2e77a38f9c08d6269433b9968c7a5ec2e796c8b2a51a27e938098643620c8ff07be3c21d28ce863a2b214a89e04b620a0f687402da15009984581f20dc04581b803a000)) (.node (.leaf 0x11b5c4688eda20851d9106226d951208202152ac4109f6e21c425d10054c941028960e214529910e23d888d14ee4410a1e2208525110423e38821118c402318161050a213088056342460a2840c110194401b141053a2a4788510a5c40111a22305162544882149ec469002a54482440a0840511007470a841410993a234501111620618804e848081441f51075c50810188bc22144df910a28f488712814410863a20618a090828310a3c4123123041e2008970d0b0a09103861027c408d101244101084b2204f99082021243c428a4222084bf11042727882139d4458a38e21c402346225041a235d883106d4415114121050620388802230482460c684e65104274d8851056440111e14221060e20808c0b0a112030d13f944b89c2220c43891013460484145891d220843331030c48c1028923620c4f2710a21cb882be28208344cd911a21228806224c081441cf1004c585048c1928849a201e8804e2082c450b1042508883591ac195d2ab454ba9e9476a1e500a79138e9aa4c6a5c12528e2448a1d105a8103f99ed8ede75239a9bd8d6e69a33e9980c865fc2de95c0a4e4e826592b892247422b90e880a3e81d08d4866a3181648a104ce24a101879834e18a0b684b82220d204180e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x804510420f78821121441080ca2010a01831011498504841430848e21440291009c5848414188f2e2187870584941450980621c4047100ac8841010807a2c282480a44414f11620d988210234401b161040420868911068c418815e24443a5106201588026284420a30411510620378d0a09102861019c68604841418844a20840c7106211b8821017c68585041430867a20c40711007500c18802e342c282440c08402b1c24121050420c488710074785941018834620841831142053880c22061440611a18121050620588851034441082da20c434110421aa88210bbc43888d220849051062024920920207100c47870484141093f2208b86850c10588d9a21c408118321040620318804a2440808438310620108f21082031008470508881450883a20848ef106201888046282420a0c48e510620168803e286080c406d1c143040620e48871019c6858c1018804a20108c1020354aa9e14b6a244f3a729306966499a4591ae89a43ea1810428043f39f28f5a7663a49c30d9e6b234a99e0c7661e2f39688aca54828993d89b24a2232912085640e1f88f5076e39a1be8d206162ee1618a984e223210a87803461860b4848820a0c604881d007e000) (.leaf 0x0)) (.node (.leaf 0x4c8f123244013141051c26568815e20088c0a0910396137d44def16104042cfc88b11d5c4561108fc81010ac1220c4a891034c989048c1958b2ba22c5b8710622b588a6e215f89082821534c42899fe24ee8a091829a1191c46211009cc881410b51620858351042a1f882133e4407910134c881428b7f220c4ce3109dc984901450a6a223459771262e1488313b0c434b100645841428a5da214592710e278e882d220088a091030212d0c422d100ac6048418109b6220c88802a342420c1444f710414404f1614123077a297e88b11bf44113101b440153050628d2883167bc458b81e20c55f1104298e88213ea4462b16122050a23e888df620348a08282129b440ef1005c70504841c18a8462085411104210f8812220378803e4460c1c585910e20418809e200b8b0a1150391117dc417b102ac5048c18389ae6249888036208445bf11062d638821455c4309e1e269989082021124c4035100849108c1838a7e221c542f10a24b0881f238302c4420e0c582d10e2bdf88213abc405d101448881410971a22018d0c0a0830613e7c4c5512104062a1a882157d4410a14620840df101bc4041261412507222e4788d69cb361932c7c619b05978ebaa5c6acf163ead8543a9a949aa304efa7092f695e4a0a4911a68b644ca100fce78e3969c40d6a69833d9978c826242ee9630a5650e27892388e24101db8db86a233418b8b604fe26212287b83a21b40b184501aa0b804d81f803a000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x101ec410d0a19082071007c6048410108116208b0410842a20840d3106e021c40a51062092882100ec4194083101dc428810e208585049410b080ce20840171422104070020c40471042008912018a1004c784841010c120910206100c4410807220c4053106200b8c18183101cc411a086101c443080222c2840828402510a20098c0a0820b1007c504881038c1128187107bc428802a38242080c405710620128824210c20148821c14222040c201e88b1e145030620088c091020210774429a08e1076c488820a2084019223031a201d8821e18161040ac4214410110420e48851014c418802e34242081468605081010f1209082021004c9840c1081fa20841bb104205a882162440306203288242fa0d0ffe7e23e79ec8f2a7823b29d20e5671837d9b78d666963309938c626042e79690b0e56a2a69480a064f0269927890244c20b8fd07ae3a21c28da06aa3381868bc059a29813d89a049622e10087903721a60c485b029e11a077831012e07a02e810003a000) (.leaf 0x5ff31042f8c882138b44b111021c401116125070a2cf388b16f34418b5ce214571d127d4402f18141060e2b1b8a3da384420a144cc3131ec4bb132105062a918a886282460a1c575314f5448c1050ab2227958f0e0a083071668c468bb5e21c536310d2c416d1017c4881810c0de208513514454408f1005441410ad522b11890820518424468b84a24c630911a2c2a8851781c41092e622148837620438802a28242100c5a5b10a2ce78871730c428b5ee218600510c317588215a4c44051009cd04881890c5c62085dc910630ab8851559c547f2410416261f88f52204b8804a2c8420e1857011020c4081100f448c1858c2ea2085def10e2fc488714eec50211432505162d55887138b44b111021c401116124075e2d7388513fb4478d100fc4023161412208043092882175b4438ac9621ca8802e6c2820c1c57531042cd188216ecc430bc7a2085f1b10430f7882181bc418a71e205e8812e201e8d091038616c84410ab1626958812a2820a085c251162b868821662c418bbd6228585510a2da2887606afc170ab685a5acb95aaa8e51ea7d936e9684a5a4b91968ae429a050fee7da3de9e80f067063749b30d5e69233a9960bfe5e22e296a0ad24fe24d91f88c24441fe8f806ea3581728b2055625211a88603f61de0e0869030e11c07f82b812207402b80e803a000)) (.node (.leaf 0x1237c428826e207791082021340442881f220108c091828512f4c4289af6214404d1006c9850484181888e2208401d1006c401314222060e27f3882102fc404918122051a21478815e2820808502d12e22d58821316c4188146202c8a091828d106ec408b14204042051880862c2460a28501911a22638821073c40356030621fa88314594410a2c620843fd10426c28831457c41080a6201c880426080c804311a202988082383020a2c515b10421db88d101e4402d263040627b688511fcc430898a2084ad7104230088213f84410839620a6890820212f8441080e6200d940908283104d44025100444841418807a20088e0b091830b107944017224040a23b48871023440191e14121060422a58851362c4109ac62084a4110a29198931213441080c2302c484420c0c41a71029458410289f722084d1b10a20b188046282460a384a2d10e291388712ee4428f150c0b0a090838310ab44011181220522242888257daaf153ea5851da87939e9b24aca4f11ea8b644ca1f10be8183ec9e48eea7583909c10dce6ca3569a40ce662a3069718b5258c2a694c0a264f626c92f093e4602218ff075635c18e8c0056229413b896847a22010186f82fe1620a283f81c20c4053819003a000) (.leaf 0x0))) (.node (.node (.leaf 0x100b44029161040421f1882102d443960871070441080362824e081c449110e205a8851103c418812e20842e31062012880362c4080849a710a205b8851021c42880ca200d9818310224410813a20c4067100b480c10933e21c4117104203d8861266c428807a201a8908203100f46058c101880a66480614417311620cb8821132c4108f8620842f91042359883100b4401514121050c21908821049441081b220ca05850884143080be382840808410710a20978851072c41082aa21440311006c8841018803a3c2c2440a0840d310c20998821e1a241220504229088210f2c410808230248081c40351a3210406200c8c0a28206100e4605048814108cf620c40fb10623c588210064401314122050c2079882200e4418818220c448f11420128b12090828610eec4588066200989182054aaa4e1236908475a2d913287c42fa10904a7e63e49eb0f1e75839d9c78dce6ca3569a40ce66342ff9748b6a5982bd9578a8252426e930094648622990788023e41e38ea86d632e1888bd05822a4143894843a1e80d586382e215408683c01a60b604c817007e000) (.leaf 0x0)) (.node (.leaf 0x1280440211007468504841c18a20621c47af11ab4704881410ab6e218465f1026440211a16106042ab689612cfc4283100444881428842a21018803234282420e0c4fd312223c2881ce20178802220a34517110e2c07887107dc40bf1c16242210706292988513a3c4109996208c8803e2420a08576510424f58829a342c2820c0858b910627fc887126944031100544011161060e280188716b74410af6e208562510a20548806a20198f0b0a0910402158d4410abe620840bb1009c40151e16341071c2a5d88d11e6443d7181612106042a54885113ac41af1816241060e27c288211f2446e514123050e26f688715c8441090ae20308804a3060a0c549710c29248821215444d9100c441010a4d2208403d1005440113814124072a247b881ee20088a09103021369c430839620098f0e0d2108386156cc418a4e2208529b104257088152302c2440c14563d104267688d1382441099be20b49209082821667c4108992201c8803a34282440e08557b11a29f789d169fc428a68627c534111a270a88711ebc46ad1c121050c2b3d883613b029786ba65a6acc15bea7e530a8193d29cc4baa5612768ea466a1f90c28443f09f10f4e78a3b69c10dce6ca3349930bfa5e02c895d0a5a510279928890a46820f90087423481958b5056e29a13e88b84221f40eb86402e611207a836017609e040819003a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x403f18122040e3c342c2820a1840ff10a54218418f10a20118803a2420808430d106213788352104203c882101a4488813a208b0410802a286440818418510a21318831816323041e2102893106dc41082b620c401d16241040e20158d201831027c41885d620c43d110420818851025c42880ea20840191a1412105182077885101644188046200d890820210044788881030d140a082021151441160831005c58504881430808a20c414510620888821049c4150087105b4458802e20089108203114ec42881aa214403d116204188a10254418808e208406b10420138803e40608406110620eb882182432104042046882100dc40111210406201988052206084025181420404205d88a1015c410806a2013881821006c7050810140085462a2490ea862422a018fd27cc3dc9e70efe7623a79c68dfa6e035a9a60cf665e31497f0bbe5c22d29620ad654e28893d09ae49823190e08364081e58eb87223741ab8d1064e2e81658ab852227412b88e843a1e60e486b030216409283b817209c03f8120026000) (.leaf 0x0)) (.node (.leaf 0x1560c41086e6204f8a092028715b144108faa21c45551c26241050e272488512b8c410834220138e0d20283107a46899088141082ba20188803e282440c084209100eca05841458a20221454d111a21118802620088d0a1030710354d84a410288a92201b8d0b1028211ddc40151e1412106062aae883147bc418806e200d92212828e13734470981623442751006c589088418388656202c941020210274405b1c16141210706283688311264405d165040621f28806630282440c0852c1104243788212a14418875e203b8b111028614afc41091ae22c522511c293f88211b4440791c2040626558821231c410a11e214482f10c29aa882135ac418858621288920217159944108c2a20858a090828d142444589276208566310a2954883100ec40291c16141240734294088d12e844309d3220c4447101a4508881410a84a21840d3101dc4041141050420539002a3c2c40a0841bb106745048c1468ac762144b95104210e883ae200c8820510e8c40ff144040629498835d5ad9168eb2a576ab41566a6c517a75931e9724aaa3f118e880418a050fee7b03c99dd8e4e6e834899d0c6a5e62e496b0b1e54829594389e24d424a91e08b643e21090107ce3a81c58d1064e30a1768b404f225c11f88883b61be0b684981be0c2052817003a000) (.leaf 0x0))) (.node (.node (.leaf 0x103c4401b12304162c48a48082c4665116261388e10ec44188026344c4440a184205104211a887102244049122040420848802a2c40808405f28123040a248e882114ec4288072200a8f0a0828610ca44108e26214421d106204088026384080c4041342220404204988082244080840271007d0841028813a2c64608144aa71222658882124d4410809a484480838425910623138821005c401116125050a20168803e342820a2c404b100c4888103080ea201d9108202102a440171c1040a203a880b6282081c40b11c16141051c2326885100bc401d1a1410522238b88210f8c41889862184c7510420ef88613774410816634306081840111c243210504246d886103944011222041420768c1118205108ec418813e2015a01831015490c881058812620088a0910286125a4410806a20178b1820310c0c4288ed62084b7d10c26dc882101747058508141080d6688060c4065100bc48c103887e623440f72e1031425b788257eab4956aa9853da8f9442a044e2a6192a293448ba34116689643ca0e900a7c63c39d48e6a71837d9b18d5268c32297f8b7e5802a0940898a4a8230911084e40a1f68f4076637e1a08c905ca2b0149897044e1e00e186102ce14a09684401a60a6033812803a000) (.leaf 0x0)) (.node (.leaf 0x1785c430b1762085b7710e2ea588512634458d108545048818109bbe26028803a3420a085cb31062cd989117124438ac8e2185d0510c2d2a88612c84416710184401314122070e26c888636203e8f1828313664498f182412206042d548821194443131053c404512106042a0e88616a3c410b8fe2084903101c4405b1005450c881c38ae9a20c584b10a2f0288b16324410b342214550310a2aa388613e4442a7100c4904841818ac8a20859fd10c24c9891c62017880222820c085031102c4401d2a12106042cfd88712bcc40671008478904901c38ac3222c4e5d10cdc40611422106062863880b2302c484440e085d2110429b288b138d445bd101345848418189c62202088022502c2460e1454bd10429e3882163ac410ae4620859c110e2f0b88512cf44723106bc4881410abfe21c53571062a078821282c48f51016d81018b11e20c4f351132440a71220504273e8834a200a880226420c445e4f1042bfb88512634458d10854504841810957620f1880223c2c2824410344e9111bc44047181050427ef8939a200b891028514104438d1c16222060c269e889ca20088a1910302685b3b99a2cb462db0297dabd05d9ae596f2b5c578aa814a2a344e8a6d132e97a487a3c91aa8b844da1f90c28443f59f38f6274e37a9b60cee65a30096a8b1a57028b92d893247c22f910884a4081db8e686fa36018b8be8552246114883036614a07c82a00b2000) (.leaf 0x0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0x1023c4588042208589080c10802228242080c401510a5420940428c0a0910202100744108096208787040c28806e22dc0418b0a1108203100d4410c0b181831c222030420198832410e20088d081871005c41880f620980428f0a09082031009c41880ee2084043104342c2420808c841080262086850c0c18807a208406b10a201688726104a420c406711a20328821816121040620088821e123031ac020c706840c10805223cc8428803621c58504881010f0c081821c123032a4820c608880c288062208405510a64208401510420118861014443a80831004c410809e208584900c50c0a0908203100ac410d091818a3b99d58e666fe3709b38d766903399958c666163019760b765982ba9560a8a51827d93789964a0241919889241e2058fb87963ae1c88dd06c234e1988c505d22cc1548a584e625612188983f61d80da86882fe1620a284c822a0f806d832015608e0358100046000) (.leaf 0x14e7c40851008c60588881c10baee2085f371042ad088215dcc430b0fa22851cf1434c5048c1438997a261d88032200a8d0830b17cac450a9c22145fbf10e275189886202d8a091030215f9c4189bb62096880b23c384440e08529511adc411114105042c9588a17b9c428a9222084ee112efc6058904841c30a17a26ca881f2208084cd510f74405924224061a290a883623450282440e285b251042fa688516f0c430b942214509d1229c425f121050a29038847a205d8c09103021291c4a3711d745041410a4da2163880de302440c08569710429af8a5f2242080c537f121dc508941468ac1a2144ca911edc46f3141051c278289bb2201e891828511e74465d10d344019161060e2355882de20368f0d0b0a0910482158a44109cc221b3880a620088d09083821444c4123100546850c881c508c62220a8805a20108e0b091040e17de4410beae2145a391042a2288214e7c40851008c60588841c28a49e21ac88046284460c1c54ff1162ad088217e9c410a39e28698a0910282179ec428a3c2238f94120828717894410a58a214d8808e342820c0854e11042511888be2018950a091038214f844157100ec6058418309bb62096880b23c384420e085321145545841028b91a2145be110e2f73882717b849beadd86ddb679aaecf466bb2e993ac44613af196eab5859dac7958ea7e512a7393629944bba5692128b042fa018fd27aa3b19d18dea6a43209740b6654827391d08ae43a20e900073e3461948c305de2a8145891044e1ce0d885401ee09602b80e803a000)) (.node (.leaf 0x1022c58d04841438840620c4edb104200e92094820e10a8c48882b264c061c422710620548e0d110828310114403f183040621028871077c4188bc620c40b5102bcc0c188046200a92111028212d044109ac220c46c3104241f88a4810626f588311efc41099ae2084183243210404230b88b1005ca85888814589baa20c404d1004c4011161051a247f882102fc40232410416262f8861371c410827a2884408084fab104200b88022308420a08406b1016450484146092a620c48991062537882200a4418819a200f8920207100ac401726141050e200d8803220098b102821095448883be21840f11023448410b881ca20158b1020210254402d1820404202488046448081c42c310c24b088b127a44188e862144c27104205e880e62820828402110074504941438837220840af1005c684841418902e20849bf10424bb882100e4786058c1428865221841eb11421a188652fa90944a9f04e9a69931294c486a3c11a68b643fa0e10367fe3f09f10f627943bb9d68e4a7083659ab8cba6403009790b8e5922ba94b89ce4ca25692408e64341f68e706fe3621918b9054a26612488b041e1f20ea865829e132075833816209402b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x1015c418824e20840e11043c28844080840411650306238e88210284438e13111020210754410806238442082c401d16142210506200b8f0b090828310584410809e2084075104238388210524418d1a11082021010c5850484143883ea20c40291822204045820c41c31042152882101a4458883220c4091104201d88032242081c40f110620188d0c082051034c42880b220840171005448c1038821a208403314321040c200e9130185101f44288052200b8a08202105d4438c13120820710b8c430824620c42dd116211e88211384410807220119018210ff4410839e20c44d5104204f883106944108072382c208144279104216688210714428822e20c46b510a206f8821a1814222050c2029885100bc8940c2880d6208409b106225d882477a34916a88a42ea1010467f83ed9e98ed272c3879bc8daa6b834d99c0c666162f09738b625942bb9568a7a4fe27092b091e47221990587c23b41cb8d606763101798b5857229c13f892045620e0f8875036e1820b2852025610e078835014208402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x4f0b1162233881ca200b8b08287124ac40111e16221060a22db8838e386080c4d1d10429d988215c244189f5e214461b1024c401b141050c2a2e883123c4404d16124051a2850887132fc458a9462085847104277288214974438a8b22284317100cc6891014308b1e28e48081c484b1044c4019104162643885157f4418a28220c4ef710626868851094c401b1005c401340506214688062201293082851324c43094b6218487b10cec8841018979220c549510428ca88212b44428906e3445208144b6510622b6880622c282480c344c9911a2526883118f4689850888189895fe23c5679126286f882111fc402928123053a2250881422824a0a2c4b5510a2524882122fc40b914221050c275e8831418441089a2208f99182071010c401d10044a181418938e234481d1029c40231040e24a588313094410a3e22084685100c460584881828920e20298f0a0828211a8440171816141210718226588296200c90202117bc4583122040a28248825b0ac41582a82532a921456a0e4dea6812b293c48fa4091ca8c8455a23908e8123e49eb0f1e7723aa9ce0dba68c3379948c265f62ec96f0b3e56a2a693f89c24c423f918888a4281f08e686fa36018c8bf05be2a012788c83d21cc0d786482860fc052817003a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x1006d0840c28804e4c2061c436f10420938831e14223042c206788210db441080f2228403b10421b48821c182220404200d8d0910202105cc428804a4840608786140c188086214401714222040c21ae8821081441080562c2440808416f1042020885100a450884101b80871012c430804230282080908438802a348060c7058c841018806e21841f1104201099101821007c5048c1099608d182260314201c88210394438f0c0a090828b107ac4108066214401716123040a20148b09102051037c410e0a1118207101544188046484060841531222193885102fc428808220840db1042014880322060840111a1420406200a893018710074588841010804a306060c404b104201189281871a242210404200d8e181831051c410862a21440132430306202b88648ba3a919a8b0442a1a109682e4089fd0f927943bb9d28e4e70a36a9ae0d3666632498b0bee5e42e39648afe55229394289da4c024591e08aa43820d8fa07963ae1bc8d1064e2fc16f8ac852a27812d88f84421ea0da86202a61260848370162084033812803a000) (.leaf 0x594910e2c3a8a19e20208a1028213c24471510bec415d14222070e303f882170f4478b53e214615f10e2d62883155e4496f109bc68504881c30c93e2085d411262be3883e220408805a2c2460e145739146c440a3141051620d88812e202190066200c8f0b0a210850217c3c428c66e2145b0b1222bd48aca2282440a185f051042f2688517b24410c5ea208597b104300088218614410a8162746895ea2420a0c63911042b7e8844220388802a3428244101862cd1042c22891462092880222420c0850151333c40191004c7860504882438c0b221c622510a2b6389636218c8a09103021694c410bb2a2084767118dc40c7101cc5890c902058aee22aec880362082c5ba3104306c88515cac537d100a450414109e12238a885f620ae8a110838316a7c410c5b62184ba710f5c40c7102bc40891004c41c10b49222860b71222abc892de21378d0a0908382180cc430b7322085d391042be3883e220408805a2c2440e145825130b4408514122060c29878869a20308809a200e8e0838618cdc450bcf22145bb71042bd48aca2282420a185ec91062e8a882178d4410bfba20854f3135b440451c16141070e30008836b4b46195ac90639b159872c1c5ddae79702b16562a8e14369fe4f0a6692fa9604a1a4992128ec467a1f90c27ee3e89db8de66d635c9980c866262d995a8a9a53026f91d08ae43a1dd8e787023201818b9859225e10286402e615609c83c81aa0b804d81f803a000)) (.node (.leaf 0x147fc4989d4a20c4d291042564882128fc4108a96214428d10064685881410990a294409d1008470584881810948620840831008cb04841438833220368e0908283121b44109f022144de713a22d888210ffc404b1820406260388211b2c430953e20840751010c4021161050e27cc882133ec418894620c46e110624ac89113bf4418a02620c4f411042441882122e441095aa21446a91162135882ae2c208084a7710a234f882109c440cf123040a285a88213f044108652200f8c2020310824403316123050a20c5880a2342820a2c4a25106280d88212c0c410960e214487d10a202b9002a4480814414b1e1a181410616207f8807e200e8908283106b4419340306246e882100cc40111c18141220704203288046200d8b090830310984402b1a1220504201f8804a5c6080c419b101e45850414389b7a208513710428bd88214eb44289c3e2084c95104284f882533a92945aa104f9a75931e972491a41917e87842da0f90428043e29ea0f1676e38e9c00dc66c63549a30cde65231a9860bf65de2e09608aca54828493b099e49022490087ca3c81d58e386e23321768a704ca2480f886602a211206582b812207402b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x1029442881122016890820310e345290046214414b10420de88e11a24438805a20098b0a08282100d45108810108032542460814f842880ae3848208084041100446881010830e20c4039100b4884101880ee5820608409b1c123040a217188212da441081122009a0183102347848c105881d223440271004c68484141080762010891820711b2441080d6201598183109ec428823a21c406f1011480c10969e2084187104204e882103644188036382c282420c1c406f100c4484101140b0a111028610adc41080aa304460814413310e2045992018d102ec41880c6201c8908206100ec605048c148880ea2017890820311a54410815620c40391814123050e2033880362c2081c4103104201188022382420a0c402d1e142210504c421848431062229882100a468890102881b220844f3104208b88511b544b8907620c403d100bc4881010868a21c40b31042419885539a8d142e9fa4eea70134695c493a3c91be8aa435a13901e7e23d69e40ee673c3839ba8d466643239840be65d62cf9608aca548295939894e47422b908880a3d81dd8df067e3001718b1851224a11687983521960bc857024e10a076834016609602b80e803a000) (.leaf 0x0)) (.node (.leaf 0x4cad102bc4011181412107042786881723c6440a08591110a2544881a64c482440c18491110214405714124061a258e88772209788207135444cf1161040e278a8862e2015902021299446ed24123050e2a998911191c46211009cc841428b4ee21447ad1069c40431a141060c2c1a8831334c48a926104042b7b8821338c427726123050a2ace887128bc42e71006c585041838b252208507110e298888214bb4410839620ba8804a2c2824a0e9852b7116227b8820a20278b0a091038e119c442571004460504881c109f522744f1310124b848814109e46256c8a0820213a4c41191006c6841410843e2048880de200f91103021193c41d72412805382e2788d13e8c41898c621978802a3420a084abf11844402b121051a2807883171144588bee20bd88156282440c2851d711a29188871385c4cfd121040627c488216a344108926201a88042488440c084cf9101e4404d222050c2ae48831583c410a2f22144b4f12c1490410389d5e202e880a24420a344db71008c706851018189a1e2554891820715fb443881be2037880824c282480e7447af1099440591c105162abb8851244440851015c5048c18a88902202a8807e200e911030214fdc410b19e2084d9b1097498504145094ca2376920910282720b7e9bbad8e69ab3b195ac6460eb00175eb9259cac715baac053ca9714069e64e4a6b131e92e488a2c109e8323f59eb0eb66f83589a50cee6262ea96e0b3654229294209924ac24790d87ca3c81d58e3869e2fe15789c04a61f20d086102560c8055823808e000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x401514221040c200c8e1018210224418816220d8041880c62184041104342c282420a0c4047106201d885101cc43880323024208084027104207988270126201588510114410805e21ce04288156208402d1064c642060c403f104201c8851012c41a10871005c585041038e1209082061a2620304200c8802a20614401d321030420088c0a08202161422304222021883100d44288082208418f10420c68851008c43080262c2440808404f10a2023883100e44588022346060c405b104204d8851c161420406200a8f10182100749040c68d0a111020710134410803e208605850484141881a62084019163030a201e8931e14123040e201388342104201a88210084410812620c401b1a20304200b8a0910202438a11104e80a3fb9f68f7a78a3b69d40e666fe3709b10d6269433b9968c8e62a30697a8b9a5b02c99600a9652027e931893246421c90707fe3e21e28ea071635619c8c705fe2d215a8a604da24010987a03961ae0bd8578262114074833017209c03f818806a000) (.leaf 0x15fe4458b0d221458df10e30d98871696c428aeaa2085a3f10428ce882ce302c482560ea4588d122300288616b6c410acda2a39891020216af4430ad2622028804e682420c2853bd11d0441c9164050630ab88517944430c5162085cbb10430ba8821754c458c50222c585710c30aa88214eec50211432405442dc288218334410ba0e2084fed11e34403f1008c58504842018a8de28e48a111828b189b4438bada2084b25125ec414910094685041c10a8da20988a511028214e9c4b93107cc5841410b76621855a7100fc40351c1a14123085c2a5389f1a200f8c0828717c6c410b31a2085e5910c308b88216c84410982623f788c66202089083031547c4cd11a1412406262a268a4063c2c20a1c5b4510c2c6f88a174f4428ab4a2a618a0821a1549c471b46122050c2af78820a20138e1a0830614674416718162412a071a2bef887176b4410ad2a208566d151cc4841010bca220c5d93106285688f6a202688022342440e145a3d1042a2f89faa2c282460c2c5d5310e309f8875e5aeb9722b745abace963aac6554aa314dea30509a6e92d294c497a4491ea8d845da27910286440ea000fc67c63a99c30dde6d23339880b9e5b22a493e09b64be25092108ce4041da8db86a233418b8b605222380f0871034e18a0a584b82220a604480e803a000)) (.node (.leaf 0x520d10a204488026284480a2c4643106203d8802e30282440c0841412004458410288e6e20840711009449c102897aa21c482311c228c88310e2c43082f22844e081c4123100fc504881410840a201c9110206100cc40271a1614106042559882100bcb05888814108d2622840a91024450c101888be2144c8910420778805a3c2420a084d5b10624848821307441881262008970820b12d6c42885ae2344387104243c88210604401716142050420fb880ba442080c409d101cc58c1018914a208501f10620a7930a091828d11b9449880ca2016920910286105cc401f261040420278806630282420c0c491310e257c8851303c41093ca20c801f12621a788513fdc428806620098d112028e106044057123040e2121880f2282082c403b1009ca8810109c4a20c4d8111e207688076446081c470b11a200d8802e2008912028512d7c418880621c408f10104401f1040e205f88092302420a0c403b100754881030858a208805b10425fd88a5a8ac295daa9e52fa9094069e64e4a6b131e95a489a35110a868415a038f9e7b23ca9d38e6271437b9ae0d3667e3309910bfa5be2bf9588a8a50827592908ca4161fc8f7077e3a21c28da06963041628a1848e22a10687383621600a184981ba09602b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x401b1c125040a205a8871165c418808e302c2420a08402d1e182040420e288a1195c410802e200a8a091028e10104d080c18819e21c442510e20cb8821045c41080ba20088b0820510084401916204042058882100644017182040620309309082021016c404d1030420158b0a0918291101d4428925e2088017114203e88211184411b0821025c438810a20c43cf106200a88022284420a1c411510621e0883109b441080e620c428110420ac8821e14423040e21fd8871055c41087f221441cb104212c8821006478684841419708b10074401b14121050c211c88310184785841028804e200fa01831036c4188bd2208401d1614222050420ab882105ac42881da22cb0410812a21c405b100a480c10838e20c4067281031621c9883106d4418817220840b3104213e885496a4411e68b6440a19108e8003e99ed8f3277c3af9c80dc26c43429940c325dc2df9688b0a5682a594e0a364fe27092688fa46022190988123ec1e08e9070e36a1a68cc05e62e014c89f048e2100f9875833217c0af850825e11206d82f812207402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x11ad442a31015c810109fa627448811036458c8c1428a25e22c52a710c28b88821573c45098e22056880a6208084fd11162a41885153ac458aeca208513910425ae886963c40808576f126282388213fe4410aa2a2084de911429cb88b1203445e51006c410388152201a880663c2c28242100c4a291041440691040e2a6488511e9c414714126050e20b788046400a8f0b08307152a4450a9aa2184ff5106282a88211e1c41811a14122060425c0883fa20108820211f2446e514122051a25478809a3c2c2440c0846751044c6090484181080d6201a8d140b190838b14924430827a20678816e282440c0850ab1042b9a885160ec410ae662344c4f1042122880562008e020314bfc430910e240a8d08202123dc40f710044504841818b1ee20c57a7104287588e158e449898d220850b910e2bf488212b8440a91816121060a26228831046440e510054585048c1c888b1220138f0b210830215a74418ab2621447db1009c401d126050a22a58828634302440c084f5f10c2abd8825cfae09676b1e580ab9158ea7e530a91144ea0a4f6a6b93229744aba4e923a90045ba13900a7e83d09d20e5670e3789b50d0a63c2fa9698aae50027192288da45021990587f23b01c98d505f62de1608a9050e26a12688c03c21c40b184501ee0da04480e803a000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x41cd1162018920908203100ac4011303062156883100f441880a220c4181104201f886101dc410806a386060c4299106200da1101821016c41081ca20843711048822cd8418851e20c785089010b0829221c410b1042023883108344194083105d441080b22087868c84101086ae208e841880de234407f10a20328831133c41080b2214401d10044488107084f220c41fb10620138d0b08202101ec41880a223440e710420f98831066c438804e284440808433910420b088216242230416201f88a10314428f0c0a091028e112cc410808a218a0438803248244080843311043828448081c405d11a200b8c0a090828211294410865a208425910a219488228106205f8874089f70f4a7883b59d38e6271437b9b28d5a6803319918c526163019798b7659e2c09590a8e53428b93e899e4b224f92088ca448215903879e3b21ca8d806863261848bb059e29a13e898046a2180fd872035618e0bd85182520fe070829010e06a02680c003a000) (.leaf 0xbe5a23461d510e2f0489600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e803a000)) (.node (.leaf 0x43091057488c1028a88e2084a5710c24468821232c410a80a20854e7104286e893147cc4888d1221e49018210e44436740306275488212ccc410a08620c42291023c98484141880aa200a8f140b083021091441251e12105042095881122c284420c0c402b2e1c127050a287088b1467c4188dd62084f3310421b088052342c60a18473310c20428806e20108b0910302101dc80151a2410504208f880ee200a891828d10c9440f7161220504231688222284080847d510628cc88213b444109e522144967122278f88211b744689b0e20849a9106288088210314401336141210618202288082344c2440c084d9f1042aef8821088440e31c30406201b88036488480a5c44c51012c40271040428b788210bb441bf1e104042199880d2304420a144e7911422ad880563c2440a084d6510421c088336a060c4aad1042ae588510f94403318141210604242389d1452c43881ca201c8802e6420a0844d710744584101091ae23c409910194b881010813e40148a09102825bfad8968ab28585abb95a2ab454ba981452a0c4f7a74931693c47aa2990d284c417a048fea7ae3c89ce0de26a032c9868bfa5e02e19698b1256c2a794c8a2a4f8254916887a4201f08e686a233417a8ab852224a11687d83b21bc0b685402660e2051821808e000) (.leaf 0x0))) (.node (.node (.leaf 0x11c94418916e20c40291005c5088814308032504c20808474d10625b08831183c46884d622c40371004c605841428835e21c4da5104232488310724410809a200e8a09102861368c4108782208407310074888102893de2084b31104204f8802e282420a0c412b10a26be8821230c4188fb2214415d10620388e092821610ccc410815230284420a087870584981428939e234415b10420089b19082051015c6090c1018835220843b310425f788210454410803a2c882080848e110a25748831053c4288062302c6420a0c405134221040620108e122020610cec4108082502460874406914422040420128f0e1108282101846860488141093162184ac310623fc883108a4418866220849fd10620ca88211cd4458806a200f8e102021155445880c620128918205107cc488817e201189102021345c4108052200aa1082034f1a7192fe94a496a4411e68d6447a1c90aa83840d9f50f6e79a3ad9cf8e426da35e9a80d066663249850bee5ba2c395a8a9a518271931895248c23790e883a4001f18e986e233c18f8ba856a27811d88784021e40e386a831a1700a984501ee0b804d817007e000) (.leaf 0x0)) (.node (.leaf 0x10c044293100e4402d1a18107042cd988d13ab446991005c584881870a436221c8805a2820a085d0510427a5889ba203f8910282122e446bd1036c5850418109b3224c78c120908303172d4410b53222c5bfb1042a0e88716d4c418aec6208567d1142eb58821612c410b19a2445a2f11a2a81882146fc4e4d12204042b3588712eac44bd101ec585041858b3fa2144f25135e44941028acbe2344af31019c40211e24123070e2a358831431c4059181624221070e2b2b88213e744f6b18104042c7988313afc419f1006c58504881c50a20e2284881222080858eb1062bbf883155a4468a19626848e0821f12cf44723106bc4841418b14e2085873104255d883c620088f0b0a0908403134f444e51004450c841860a59a22c5e3f10425c588e42203f8a1028213ab446991005c5848418189c5e233b880424440a084afb107c440773410504297088513d2c44dd101fc48414108b2e200f8802e6864e0c9c583110e2b5c8861728c450a5422445a9910627ae893ce282480a4453e51042b3e8831526c410a3ce218545110c296788660aafe173eb4e598ab8150ea3850da7f93c29c44d3a6292da950499a4591f28dc44ea20104e80a3e59eb8e9a73036c9af0cfa6602ff96d8b3257c2af948099e4b224a90b07a63b61cc8d205de29e12688c03be1860b4853025e11207a82b812207402b80e803a000) (.leaf 0x0)))))) (.node (.node (.node (.node (.node (.leaf 0x101cc41a10821045c410802a344060c402510e2014885601063c2c244082c403b10a20248821004cc840c18803224c4031106200d882101b4428e0a110820210434410808e22c40371042049882100544900c70820e21478684841010802e286060c9843310832810420099208182101a441881fe21c4051106382c244081840151004440c10805620dc041880ca23440111412204046c20840f710a38288060c70684841018c0a091820d103bc46881da208401516121040c3448406090845080362084011163030c20738821009c4188026304060840171043424a061c4035104200c883101f4410803a215804188066208904900c58808a20c40d710420108873f79f70f7e7923ba9d60e8a71a37e9b80d6669633c9970c7e6142fb9768b7a5a02b99558a564fe275936098a49823d91788824161ef8f0875e3921ae8d2865a30a16f8ad052e27a122888841e1f20e286a031615e0a084782020e406382a812e07a02b80e803a000) (.leaf 0x549d12f0c4025141210616285d8943a20f58c1028214ddc403b100d440151814123088a2c2d88715d7c428a86626a3940a082821447c4e67100d4604841810b71e20c58dd1042e1388a160f4410b02a20856e911a2b5788715d84428b48e2084d7f11e5445411a14106042d1888317f44450c30e20852af143345850488181093a221ce880fa3c3028446101c58d310a2fe488a179a4410a8ea23b88b12092030d1614c468a5b228d98a111028214f0c438f3c161050e2ac388217e5c410ab8a24452db1184c452b12105042d648851826c458b9fa24450a711d1441671008441438a64620118802a582c28442100c54dd103ac40a1100ac81410a2362615880b6282440c1c59011042c0688216abc478b95624c5377100ec40351005460504882030bd8221c5353125544029261050e2baf8821709c418b57620860771042b7488514c2441671c44123060e2e2c88b1691c418b3e2228578112229a588aee212889102821540440a910104402f14106042fe888318344410a51a263b881562420a085cb710c2c0e8825faae91662b1457baac14aea3a50ea8013c69c64d4a6312de95247ca37117e8a24299fa8f9a7b03c99d10e4e6e034c99f0cbe6422f89750b6e59a29f93588f64222028fa07963ae19d8c7859a2b014989d84b223c0f687403661960bc84a018a0a804580e803a000)) (.node (.leaf 0x404b1008c4021121050626bb883101c44025126040a225b88510814401b124041e272f8871006c40131a1614121071e20a5880322c2440a0841b3101f4c0c188cfe208485b10a26ac8831049440e7121040620e38803a248083c4205100e48841028936620c4deb1042721882101fc401b281040425cb88211f7c42889fa20c402d1e1814222060c2158893112ec41085ae20c4a7910626e488512bdc4109b8e208484910c205288042282460a7040c31008c494102883222020910820310cfc4188056200e8a21082821257c4788dce20842f310e20e4882a22064442a310420328805a482420a0841ef1018cc0c190052228403b100dc705841410826234682082c43ad106216a88210114403f224040a22f7883101d44051163040c250b883106044057122042c2207885127a443891b22184051100bc5848c14589eea208403b100754841010937e21840df1004468584141097ee21c4b2b10a271f883554aa3149aa304f8a7512fa93647fa38918a8a8434a0a8fd67ce3d89e50eaa73838d9bf8d7269c33f9988c8a62830597b8ba258a2a594309de4a824591b88a241a1fe8ed86fe36218d8b985922ac13689404221f40da86602f615e08b83e817609e02b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x109244288282234413f10420178c0920205107a44108a8620c416f10620108d0a091028210ed4428802230284440a2858510901058805a342c2420a0c40171c223041c202c8f09102051060443887562084115106241688d104cc49885f220c403f16124041620168803e282084440f110420278b11102021071c419708d10144a040c5885d220c451310622888831089442885be20c480510a209988711fec410807220189018210a74410808a200e89082028010620098e0b0910286100cc40191410404202e8821006c504981088812a208422d10421ad882117c4410805a2824a087c406b104200c880222c2420a0c403b16241040e202b8e0910216100f440151410404200d8f09202071109c41880a66460614404d1a22104062028880722061440c710a22ed882103ac41080e22144155104207388d4d5a6392e293c48fa4091ca8a8445a1390467e63d89df0ebe7423929c20dd66ce34c9968c7a6082f59760b5658e2b89550a6e51a27e938098648c23790c083a3e01d08e1069e33218a8be05b62a6144890841a1d80cc859028e11a07282b812207402b80e803a000) (.leaf 0x0)) (.node (.leaf 0x14bfc468a2ee20c574310c2170884fa2014a020310c7440b31e18123060a22648828e201c8a0828e142e4468af96208524310429f388214cbc4308a9620a18d0c0908306138744108fc620b78803a2420a0c4c1f11c2bda887158544188d822022880324460a284c9f10e244f88066286480a3449b5113345081010808e201590026286440c3850c510429958821372c418ad32214586110c2783883106a440111624522060c2386888fe282440a084c811042ba2883148ec4388fda21218a091828b164e44388072201b8f140a111038a1496c418a79a208512b10c25b1882154ac41086f621298d12082821383c410a11220851851062741882155ac488ab7620c507310a2b6a88515ec44589a822144c4b11a2b2788215e8c410a21a20859151042c87885142044288dbe20158802a3c2420c08412b1022440191a123060a2bca89313e1c42883ba2008960a1118313535a9394629e84cca52125690e478a35116e8684259fe8fba7c03d19d48e6a6ee3579958c7261c2ff9788b8a5a82ac94489ea4d825d91d08ae4001f18f1875238c1b78ca06162ee1688ad052e27a12e89004462060f4873035e1920ba85602760e204481b009e000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x10064401530306202088210114410e0c1908202110dc45882462084075116202388310484410810a22840291c30306201e8821008d0840c10d0b191020a1027c4288096218406d10a2158882104644129087100ec4888066228402f3220304220f882101ac410854a2087058510101881ea21e0041940961012441083ce20c4033104302c282460a34404512620f08831c143220404201c8862a10620088c111020a10774418808220c40231005c80c108212214401f1c141040420e88831005468604101080ba20c40bb10620258821e1816121051620148a091821710044785081010d0b0928205100c4410803e200c901821014c468802a2c286083c405910420138804620614403f1062864c064441c3106203e882440a19108e81c3ff9f88f8a7a83c59db8e8272437b9b30d5e69233a9960c7662830597b8b825a42c395a8a7e52228793f09be4c225291c88aa4382068fc07ba3a81c58db866e31a1728b2052627612c88f04121d40cf85d02ae120081833816207a02e80e803a000) (.leaf 0x63a11042d1688b17cbc438bc4e2145fe510e307388e16c54450b7fa214630711a2a3088db6223a8e0b093038514cb4502f13b2c5041498b972214630510e2ba88aa8a202c8b08282162744dd71004470904881c10be0620c5c21114310a88d16894410a5aa27e389ee62820a0858051289c6860504a41c389d4e20938811a202188076342c28444142863831042b648ad662c8420a585d7510a2d8988d1558c5247119244881410b17a29c692111828b17f4c438c01e20860a910a31798821617c506f1015c685041810ac3623528805a344c24e0e1464cb126327e883151c44f7f11564508881810aa7e27c9882a2204588282168b44b8bc4e214566113da441391a123060a30918871657c56df22204042c08898422060880422820c085bfd1042a3088db6223a8e0b092838516ed4438ad0e29e9880b24820a2c5ab911627f189b3a2398881aa2820c44630510431cc8871801c438b8422085a4b12229c28a57a206a8f0c0831316894410a762283b88db24460a1c5c9f10e27538824e204688086201d8d0b0a1108503175d4428c03e2145897156d4785041430b17a29c6921110286684b3b199ecb264ab1e18b6c3e610af016deb5259aab91506a66524a8b141e9be4b3a36917a87642ca0f0fd67a43c39da8e9a73036b99d8cb263c2f19620ad654e27a936093243620c8ee073634a1968b2855a29013989584721e00e185c82aa0c8055823808e000)) (.node (.leaf 0x40ad1018c40131620506254b8851466441880e220088c1209203071017c40331005c984143880ca20108802e28a0a0c552110a2535883100ac401b100544a014288e2220c4409109fcc0c18839620568a09182871011440411a261210606296f88b10ccc40c3124040a20508803a20088e0a0830711894418aa222084a9110c2283880626440808516f10620c38806a200ba020310914403112704142222880ee482081c412110104401f122050424dd886126f44108fee20c498710426c48911211c438a0be208454b1014c490102885d620199a0820b102dc40831005c4881410a22e208519b10a272888214ba4430a7fa208409f200a450484145880c63c583440a084de710e24dc88710ad4404f241210504286888314a44410913a20c51f910a24b18821081c41bd1a1040429b388213d04410807220098c0b1a08306129cc45881e6200d9b090828514f7c4108f22208419b1016440212040424a2883110fc404310064410289f4a20c54b510427e088f5a6acc1626ac4539a88940a9e84cba5e92868fc456a2410a27f83ed9ef8f427623a29bf0d7a67e3169840be65d62dc9670afe562291939092647622c90f083e4021dd8df86c234417e8b805862a614489b045a2100f9869030e140091841817a0a002b80e803a000) (.leaf 0x0))) (.node (.node (.leaf 0x44e310624fb8821140c430805e200e8c090828b10dbc4188aae21440d510623268871008c4017141230522203b8a093020d10054401324122050e20f98a15610620098c0b0a0918311131ec48898e6234482b10423ad88312284438832e20c40191e2a1040a218a88c1249c41898d6208409310044504841410808a200c8b09082831221449882e223440a51008450410108a122084059100dc4881010816e302480814439311c20fe8821005c4015181420514201e8802ac060c401b10044588881450920220c4645104209388510ba44308052200b8a1108282100bc5849c1028818222c42cb10420348f0d1020212394418841a2084171104203899281851007c40111e141050c20098c0a11202a2101cc401d2210406253f8821017c78c841018831220c426910a203d8c0b0a082821088c4188092382c2440a144031181614121060c20fd885100d4b848410188056200b8f1020254eaa014c6a1c4ffa78938a9a84b0a4b11ca8c845aa1c10a683640c9ff0fbe7c23c69dc0ea67363779aa0d1666e3179848ba659e2c09590a3a4e624f92088ca4482158f9075e3921ba8d006463061748af04ea2380fc877034e18a0b684c02260d604881d007e000) (.leaf 0x0)) (.node (.leaf 0x165e441893aa201688032302520c4451b911c20d0880da401f8802a2c20c2c56751042a298851392c4ac71814105162a7b8861235442f1100c4984841838ba262085b331162df188511d04449b101446850418889d1620098802230288420e0c50451186c508881410b41a22859f91042d0988214874410b70e20854d710e277f884be20258910282133fc49dd14124050e2e11887162c4438b2de21c5b4710e2af2882133e4407910134c8c1428ab7221c53cf10a24678814e2024931108303165dc4a89b6624e48c0b082871463c42896e2205188056306420c184109102bc40a910064588881c309e3a20b488022282460c74548510e2a9c88215774438b32221450a510e26d888322200a8d091030215734410ba7e2144ffb1226c504881410a7ba2284a6d103bc40171c14122070428da8821020c404f1005c58508ac1c5890fe22f68859e2082c57991042c9288315b9c410b7e2214593f10428dc8861514c428a85e2184ba31013440211e16141070c232688a7a4c286420c0c5be31042bdf885601aea971ab2a586abc1552a8c519a8593f29dc4c1a4891b68be450a2110ce84a4169f70f2a7783ad9cf8e427043599a58cf262030196f0b3e54626d92088ca44821590387e23981bd8d7862e2fa14c89f04361d20da86602f615e0a0849020e0ea04480e803a000) (.leaf 0x0))))) (.node (.node (.node (.node (.leaf 0x100bc410804a20c404910420b58821059c41080e620c403510620178851008c585041038804e208426f10420b18821005c784841010802a386060c40a310c2c48246082c4013224030a20ae8821056c41080822304015181220404204f8821030441950854211420118c09082031009441080324c2060840211c2030421298851053c41081e2218401f1005c40c1081da20c401516221040420738851a261210406202a883108ec4108052208402b10a2024887101fc4121083100d4410802e484060860584901028827220870c8c0c28812223440211005440c1081ba208422910a201d8831006c58488101081b621440ad10620288821c16141210504206b883100f441080462089888c0c888036200c8818543fa18908a8284059fb8fa27b43bf9d88e8a7283799b18d5267e32898d0c2e5fa2e296a0b165782b294c0a264e625c92708fe46221590387b23bc1c88dd06ae33a18e8c005c62d01598a184b623e10d87f838e1aa0c685c027611e080839016209403b816806e000) (.leaf 0x18edc468b20620c4f011394c4017162442207042ab98957a205a8806e20a085da51062f8a88317554470b8ca21c527d13d6440671614122071c2cc18821716c428ba1622c57eb14bac4019104042ef688216bfc438c1f6238595510c2d34882135144811117e4401f181410704311f88317c64430b1d2208513f14014416f322050a2de688217474410a90223cb881164c282420e085da31142b1b8a3da384440a145ce31042c968821548c544314124052a2dec89114d8c434b105b4405f123060a2c2888b171d4418a4de21e78814a50284440e184f2d119ac42c7104645841830ad522b118910205170ec430b64622c4f011394c40171624421070e308489317ed4458ad22254e880262c4840c084973110a441bb1021c401514122080e2e8f88217554410b92e21c527d13d644067161412107142e61885143fc504b100ec689041810c57e2085af71042f418861742c410c2fa2185dc91042a4688b3a215a9a08282183ec430987e23d48812e20128b21103821604c410b4d22085b191042fc4882601af9970ab2a586abc15a6ab652aa8e14369fe4daa6612f695e4a0a49117289c43fa1890227f43eb9dd8eb271237a9b60d2267430897d0bae576289935096e49a21c90707fe3a61948c305de2d213889503f61de0e0869030e16a0a683f01be07402b80e803a000)) (.node (.leaf 0x4081100744015222050a209288062304420a0c45c510420e988142342080841d5100950841018824220748a090828211b2c418815220448d182031022c404724122052220308c0b12111031312c64410840e2009a110202112a441087062012b018312b54410a44220841a1200544881030a43220878a86058504881cb08f9620880131e1c3210516249488314814410841220198b091028610ddc70504901458861620108b091028211cdc4109c5620840d31007640c188f4a24c4c7f10420478805238282420c1c40572005488c1028a12621841ab1006c6888414108b9622c4123100fc5048c149880ea20288f0b08287126744389c4e208513710c209d880e648208444965104275c88c110844109ab620852d110428de88210afc78d04109881a2302c286420c3c414f2614124052e227888d105bc408d141210514212488176244080849e1104295588210d7440171004481010855a20268b102031025c401316224051e260488312ef443894a220c4ff7104203d8c1b0a082825ccad4966aaf655ba9c14a6a144e6a6212d692c487a36117689e42fa108ffe7e23d29e20ed67243739a80d066663179848bea5a62b39528a064e624f916087641e2008f0874a3881b58d3866231416f8a684ba2400fc86e833a18009b83e016209403b816807a000) (.leaf 0x0))) (.node (.node (.leaf 0x4a53104400b88511e24418807a2c282460a5c40bf10421ea8851164c41081ae20c405d10064488103083a6208411d104205f88210354418e1a092021f10efc43888e220c4237104203a88046242080c4025341220404204c8821038c430806e302c2440a08413710420398a111820b100ac401914121051420318b0a091028610b0441082922144341104205688210064b0c0c188e7620841131042009923818311cc441880a638282420a1c40211a14123050e20088c0a1118291100ec40151a1040e21d7885106d4418804238284420a0c4209106219288310724410803e2c282480a744035325030a206b883108bc42880b248442080c40f110420458821e1c14321051a20608821007470c881010832221c4583116201e951018210c3c418837a21840f510a201392092021610fa4410803220088a11082834dca6712fe942492a4211d68ce447a1c90aa83840d9fc0fa67b63cc9d68e4a7083759ab8d2265c30a9760b7659e2c09590a6e51a27e934096647621c8ff077a3a01c18d1865230c1778ac850a26812588583f21dc0d486302ae13a08e83c01a60b604c819008e000) (.leaf 0x0)) (.node (.leaf 0x1498c430841a2062880262c482460e58596710a2c6d8821280440211007468504881c10a02e2084f6f10626088845a38282420c305589146288188714ea4458842a21018803234282440e1848091168c406910404269f8887a284420a0853591042d58882107dc40bf1c1624222070c2543888f6201f882021599c470b21a21c4e0b104266588232200f89102821686c4109bfa201d88036282440c084f4d106297b885144944288ad22075880222c284420e1c500310425ab893b23020808420f10154401b1a161412208142c5488515894428a6322084c791022c685048c18b0ae7e23c590b10429e088d1151c401b1005440131e122070e26638f0c0b12091039611e6443d71816122060426938817a20148a0828214474418a1b62f44f8510426da898de206085b3711a21a98805e201188026282460e84526910c262c880822013920828215ebc428adc2208403d1005440113814125073a2b1588711d1c45a31c123050a240f880e6200f8a11103061476c450810a20098e150c0a111041314a6c410907a23518f0a0828215084410962a20418d0a111030211324403910074685048c1c389836210c8f0b082876b3b4199d2ccc635b139862be25e2aea1716b2a570aa694faa60504a7013469864b4a4611f68a2442a1a10967ea3e69e38e4a7083759b38cfe66232298a0b7a570290934096649623c910884a3ba1ce8d3065e3121588a5049a1f40eb85e02b611407b82a008e000) (.leaf 0x0)))) (.node (.node (.node (.leaf 0x4037182210404200d880322440808407f10620398821017441081de20c437d1045c20842cf106201a880662061440131c16121050a200d8a0928207103744588c02214402916143040621078861004c68c84105882a62084029100444881010814222841c310a20df882110cc410832620c405710a200c8a092820b100d478504101080262c24a084c4055104208b8851023c41081ce21840251a181040422e788710184410809e22c60c980cb88466208405510e20178b0a090828310144418822221440b31064009885100649088410188826208402916222040c201c8b091820a108b446950851007c401b30306201b8e0a0821d1e1c163040622058821006c585048814308b562084031100544841010806a200989082021018c430818a214402f182210406e42144591104204488b4aaa4591f28dc45fa28910a87242aa078fc27ac3c79dc8e7a7203759b38d1e67232a98e0c365fe2f096b0aee54229294209d64ce24c91f08be44220f90087ca3a81c58db86a233417f8b8855a27812d89204221dc0d886502ae13a07d82f013e08202680e803a000) (.leaf 0x0)) (.node (.leaf 0x503f104204e880b6382c282440e1846f9107746841010a8b62084eb1106222d8804234302440c084685100c460584841818875e203b8b111828d149dc458a97221447d7100dc4019121050628888831468c4288bde22c189082021423c428951a21c42891026c40152210516271b88311ba440dd1004c41068abda20c55eb10c20a6880e6308420a0c46151042c504881410916a2084a5d10428f588a14eac41083ea20178d0b111030610dfc40511005448c1450aa92244481910625d488210a5440dd42204042223880d2284460a1c4185105447060414589e0620c531310c219088046200d8b182831456441085ea202d8807e2420a14415f1042c4025304062184882ba448081451751162ae388210474402d12b040a24ab882153c4410809a201f8806a284440c2c41b31005c7858504881c50a80a214531b10e2aab883104644033461040a214288476284420a18518110c266288214c1c468825620448b0a1110306133dc410838e2028880262480a284f3310c2b688821095441f3181410504287488260eaf1970eb6a5a6abf955ea68525a8b93ba9c04d1a59128e92a46ca2f10e685641c9fc8f5678e3b89d50e6e6e834b99e8cba64030096e8ae655629c93a099647a2188fc87aa3b81bc8d7067e2e614789c84aa2380fc86c832a1780ad84301de09e040819003a000) (.leaf 0x0))) (.node (.node (.leaf 0x10554438865220c4bbb12e265f8821049450c8c105883c2208401d24128040e2095880264440814405d1008c58504141083ca26849e3104251088311e7c4988b6621680470806a201091202071060c41080226c644082c4b8510420118802a484420a1848f3104275d885126bc410815e200d8b09082861048c98508107080a2684440808411f102e440c108f7e20c48ab106201b8d1130205116bc418805a4824e081c44ff10620b488310104686050c14308042200891302051083c41884522084e95104219e88b11774418827a20c46d110621fb8831063c41091a620842e510420448805e24608144c4d10c200d8802e302c2420c1c4aa3104200c8802e382c40a0840131004450c8c14388ffe29446451062025880922c4080840cd1007c48c10688072342c4460a7440471010c7041010885e22c40111a26124051624be882112fc410823e20089110205527a8c942a9f84e1a6992e2932475a33916289443ba16908e8083f59ed8f3275239a9c60df66b433f9928c265f62ec9690b0e55229a94609b649c23f918888a4282058fb87a23b41cb8de86ba31e1808ac852a24e10387a839a18e0a784481a60b603c817007e000) (.leaf 0x0)) (.node (.leaf 0x16264428b7ae268559f1162bff88515af44b8b4e62084697116e44533125050a2e9789115c14438a6f62145b77114291188042200e8d0c120838716d94410ad6a2185cb310425a288336206a940a083021329c4a131031c8841410a62e23ee88072408085bcb1062b238aa17614468a20a25978c0b09083021718c418ae2e20c5d3b1042590882ce203088026282460e445a6310e2e7088d1194443131053c40451220604257288a4e204f880262820c084e13114e440e5161210604287a889e6200e921028316a74468a7f62345c7f10c2b8a88615334430b44621458c910a2ddc88d1695c5109f7e21589c0a1028216a1c410b27a208522f128e4401912105042290886162105880422460c144f9110a9c403124122060427698938638302c20c0856b71062b2288216884410a7ae24c58c11062cfd89312b4c49f3101644017105162deb88215ffc410a6ca20853ff1042c35883174bc470a78e22c51ab1092440f9141050e2f9188559bac695faae0561aa994aaa3850da7f93c29804b1a5192528d043fa0d90327fc3ef9e40ee675639c9b38d626943189738aea52428393a899a4b024991d88b243c20f8f6077639e1a68ba852224211288203d61ce0d8865027211c07f838818a0a804581b803a000) (.leaf 0x0))))))))

def value (i : Nat) : Nat :=
  match treeGet valueTree (i/64) with
  | 0 => 0
  | r+1 =>
    let width := (r+1) &&& 127
    field width (r+1) (7+width*(i%64))

def row (i : Nat) : Nat :=
  match treeGet factorTree (i/64) with
  | 0 => 0
  | r+1 => (r+1) >>> (832+field 13 (r+1) (13*(i%64)))

def base (i : Nat) : Nat := row i &&& 127

def readFactors : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | count+1, d =>
      let w := if d%2 = 0 then 3 else 13
      let i := field w d 1
      let e := field 4 d (1+w)
      (i,e) :: readFactors count (d >>> (5+w))

def factors (i : Nat) : List (Nat × Nat) :=
  let r := row i
  readFactors (field 4 r 7) (r >>> 11)

def forceNat (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => f 0
  | n+1 => f (n+1)

def checked (i : Nat) : Bool :=
  forceNat (value i) fun n =>
  if n = 2 then true else
  (factors i).all (fun ie => decide (ie.1 < i)) &&
    forceNat (base i) fun a =>
    P156Pocklington.hybridCheck n a 70 (P156Lucas.indexedFactors value (factors i))

theorem forceNat_eq (n : Nat) (f : Nat → Bool) : forceNat n f = f n := by
  cases n <;> rfl

theorem rangeCheck_append (test : Nat → Bool) (start a b : Nat) :
    P156Lucas.rangeCheck test start (a+b) =
      (P156Lucas.rangeCheck test start a && P156Lucas.rangeCheck test (start+a) b) := by
  induction a generalizing start with
  | zero => simp [P156Lucas.rangeCheck]
  | succ a ih =>
      simp only [Nat.succ_add, P156Lucas.rangeCheck, ih, Bool.and_assoc]
      congr 2


theorem checked_eq (i : Nat) : checked i = P156Pocklington.dagHybridCheckAt value base factors 70 i := by
  simp only [checked, forceNat_eq, P156Pocklington.dagHybridCheckAt]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_0 : P156Lucas.rangeCheck checked 0 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_1 : P156Lucas.rangeCheck checked 256 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_2 : P156Lucas.rangeCheck checked 512 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_3 : P156Lucas.rangeCheck checked 768 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_4 : P156Lucas.rangeCheck checked 1024 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_5 : P156Lucas.rangeCheck checked 1280 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_6 : P156Lucas.rangeCheck checked 1536 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_7 : P156Lucas.rangeCheck checked 1792 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_8 : P156Lucas.rangeCheck checked 2048 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_9 : P156Lucas.rangeCheck checked 2304 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_10 : P156Lucas.rangeCheck checked 2560 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_11 : P156Lucas.rangeCheck checked 2816 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_12 : P156Lucas.rangeCheck checked 3072 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_13 : P156Lucas.rangeCheck checked 3328 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_14 : P156Lucas.rangeCheck checked 3584 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_15 : P156Lucas.rangeCheck checked 3840 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_16 : P156Lucas.rangeCheck checked 4096 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_17 : P156Lucas.rangeCheck checked 4352 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_18 : P156Lucas.rangeCheck checked 4608 256 = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem dag_19 : P156Lucas.rangeCheck checked 4864 67 = true := by decide +kernel

theorem all_checked : P156Lucas.rangeCheck checked 0 4931 = true := by
  have tail19 : P156Lucas.rangeCheck checked 4864 67 = true := dag_19
  have tail18 : P156Lucas.rangeCheck checked 4608 323 = true := by
    rw [rangeCheck_append checked 4608 256 67, dag_18, tail19]
    rfl
  have tail17 : P156Lucas.rangeCheck checked 4352 579 = true := by
    rw [rangeCheck_append checked 4352 256 323, dag_17, tail18]
    rfl
  have tail16 : P156Lucas.rangeCheck checked 4096 835 = true := by
    rw [rangeCheck_append checked 4096 256 579, dag_16, tail17]
    rfl
  have tail15 : P156Lucas.rangeCheck checked 3840 1091 = true := by
    rw [rangeCheck_append checked 3840 256 835, dag_15, tail16]
    rfl
  have tail14 : P156Lucas.rangeCheck checked 3584 1347 = true := by
    rw [rangeCheck_append checked 3584 256 1091, dag_14, tail15]
    rfl
  have tail13 : P156Lucas.rangeCheck checked 3328 1603 = true := by
    rw [rangeCheck_append checked 3328 256 1347, dag_13, tail14]
    rfl
  have tail12 : P156Lucas.rangeCheck checked 3072 1859 = true := by
    rw [rangeCheck_append checked 3072 256 1603, dag_12, tail13]
    rfl
  have tail11 : P156Lucas.rangeCheck checked 2816 2115 = true := by
    rw [rangeCheck_append checked 2816 256 1859, dag_11, tail12]
    rfl
  have tail10 : P156Lucas.rangeCheck checked 2560 2371 = true := by
    rw [rangeCheck_append checked 2560 256 2115, dag_10, tail11]
    rfl
  have tail9 : P156Lucas.rangeCheck checked 2304 2627 = true := by
    rw [rangeCheck_append checked 2304 256 2371, dag_9, tail10]
    rfl
  have tail8 : P156Lucas.rangeCheck checked 2048 2883 = true := by
    rw [rangeCheck_append checked 2048 256 2627, dag_8, tail9]
    rfl
  have tail7 : P156Lucas.rangeCheck checked 1792 3139 = true := by
    rw [rangeCheck_append checked 1792 256 2883, dag_7, tail8]
    rfl
  have tail6 : P156Lucas.rangeCheck checked 1536 3395 = true := by
    rw [rangeCheck_append checked 1536 256 3139, dag_6, tail7]
    rfl
  have tail5 : P156Lucas.rangeCheck checked 1280 3651 = true := by
    rw [rangeCheck_append checked 1280 256 3395, dag_5, tail6]
    rfl
  have tail4 : P156Lucas.rangeCheck checked 1024 3907 = true := by
    rw [rangeCheck_append checked 1024 256 3651, dag_4, tail5]
    rfl
  have tail3 : P156Lucas.rangeCheck checked 768 4163 = true := by
    rw [rangeCheck_append checked 768 256 3907, dag_3, tail4]
    rfl
  have tail2 : P156Lucas.rangeCheck checked 512 4419 = true := by
    rw [rangeCheck_append checked 512 256 4163, dag_2, tail3]
    rfl
  have tail1 : P156Lucas.rangeCheck checked 256 4675 = true := by
    rw [rangeCheck_append checked 256 256 4419, dag_1, tail2]
    rfl
  have tail0 : P156Lucas.rangeCheck checked 0 4931 = true := by
    rw [rangeCheck_append checked 0 256 4675, dag_0, tail1]
    rfl
  exact tail0

theorem value_prime (i : Nat) (hi : i < 4931) : (value i).Prime := by
  apply P156Pocklington.prime_of_hybridRangeCheck value base factors 70 4931 ?_ i hi
  have heq : checked = P156Pocklington.dagHybridCheckAt value base factors 70 := funext checked_eq
  rw [← heq]
  exact all_checked

def tripleRefsCheckAt (values : Nat → Nat) (ms refs bound i : Nat) : Bool :=
  let m := field 27 ms (27*i)
  let ip := field 13 refs (39*i)
  let iq := field 13 refs (39*i+13)
  let ir := field 13 refs (39*i+26)
  decide (ip < bound ∧ iq < bound ∧ ir < bound ∧
    values ip = 6*m+1 ∧ values iq = 12*m-1 ∧ values ir = 12*m+1)

theorem tripleRefsCheckAt_sound (values : Nat → Nat) (ms refs bound i : Nat)
    (hp : ∀ j < bound, (values j).Prime)
    (hc : tripleRefsCheckAt values ms refs bound i = true) :
    (6*field 27 ms (27*i)+1).Prime ∧
    (12*field 27 ms (27*i)-1).Prime ∧
    (12*field 27 ms (27*i)+1).Prime := by
  simp only [tripleRefsCheckAt, decide_eq_true_eq] at hc
  obtain ⟨hip,hiq,hir,hep,heq,her⟩ := hc
  rw [← hep, ← heq, ← her]
  exact ⟨hp _ hip, hp _ hiq, hp _ hir⟩


def existingTriples : Nat := 0x5bc935aad13123465a56e6760e0c885f6988c16df01df8e9e640e8b94ea886c0f6b0cbc31398037f3ad47e555561e74a0ffb812f962ca3c74b643775887f37b88efe4e69c45ab7354fc3a6486d48bd8e2c165719b2a206984f6f56495c8f611a7331214991e3ec4868765d700df31951a4dcfa319a5245d88858b05e6414c931a2731e5c49e8c388b5f0c106cd3c1efa2083a694f86e245a0cfb188187a3f02e27d00570acc0a421a81357ecc247983044c740081b0fc0f491501cd2a483659f206680280c14e0816c84902af5bd05101fa098c48812014f021f60c0400a12078c24c0e3c7c01ad8710329ee805f74e40b4041015373c028019a04b742c08e483810c55201f9ffa03ba29007074c80d4149019008402f2ba005904c80a7e8c013c9dc02552b40466700084c3900fa64201d824c037a5d006906f00c63c20175f9c02c169005327e009cec001281fc022eaa0041d85007c2a600ea2f401ba91803434b006274600b9a8c015e19802943c004dd3c0092e000115008020bfd003dc3e00748f000dc198019f370031026005ca4800aeb300149830026e080049524008aac8010635001ef32003a9f8006ebe000d0fd0018abc002e8a0005882000a78f0013c86002550c0046a800085df000fd9a001df780038ae0006ca2000cdc00018744002e33800573a000a4a800137800024b88004574000841e000f94c001d628003796000690a000c68400176b0002c3e000538e0009eec001321800241800045ba00084d0000fa78001da600038ce0006b80000cba000186b0002e7200058e8000a9b800140a000268e0004a780008e080010c200020280003da800070d0000d7b00019a200032140005fd0000b3c00016460002a5c00050580008c600010e200020980003f9800075d0000e620001b9800035c00005f60000b4200015a800028f80005000000980000122400023a000041500007f80000f3c0001d1000038900006ba0000ca800018100002ef000055a000096400011a800022b000042400007fc0000da00001a9000033600005900000b1800014f000021e000036000006180000a10000138000021c00003c800006e
def existingRefs : Nat := 0x3129892c00622b1117f2c416202fc987ac3c5f630e186ebe161930c57b2c276132f41842c205e4b071836bc460ab05177cc0d6062ed980ac045d6aff97faba75fc2fdd740bf15f82e617d2be85c92f797bab895eb2f556febce5e6ade978cbc55b72f0d784b695de2eed6c2bb45d9ad61758bab5a92e91746b475cf2e75684b975cb2ced71ab8c5972e2170eb245beadf1632b785bbac416dab6c585ad996cab055b02d7d5fab565aaabcd6a0b4f575ad1968aae15a02cfd5aeb3959c2b31654b295612c8163eaba58bac59564b0f5872aa9612b085502c0d604a9857e2bed524af15782a255d2ae85422b7d5bca7a56aab514e2acb565298d580abf52caae156ea525582abd492aa8553a8f953ca9d51a2a5d52ca2a5472a3543ca875432859506a82507a9dd4eca06536a9b13f2a6052fa7c54aea564f4294149e9df522a9113aea3c51da739464a314e2a8954489b950ea871360a1550a269941aa0c4cea8114069944fb27d53149ed4f626093ca9e44bd276d3b49734e927452d29cd4e625713829c04a8a6d53689444d726b52789a34d124c9334999495264d3249224c3261522c9814c0241d2f297847ea5c92e28f14b2258d1cc95a4aca35929e94e465a50d2848c549d24e516c930497a2a524c925451a47d23c89348aa45110e90548221f91f68fa43b23bd1dc86c47123850c28d4469a1651928c8426a31118684545aa2d106a8a8453a0a113c89d40e2245120815442a21100c87c43d9fe50e48713f621ad0d47e4430217cfac85842b9f1d09684a3de21090827b141920c4f4e8274131e8503681a3cc2051026788402a010eec7f83fb9dacfdc7ed3b01f98fca7553ed1f64e967cb3e51cf4f7c7bd3969eccf647203d51ea4e287a33d11c08f3879b37c1e30f166e73be9df0dac76f3b71b2cec676235b9d6ceb46ab3a79d38d367443a19a30e6c7353411cace5467738e9c70cc8711388195ce027003269bc8de263e3701b7cc5c6d536a1880d8e6c630a1ad0d665fc3531a94bde69734b178cd126882eb19e8cf25c433719b4b6a65c32d966cca26502c59918c8a57331998c8ac4624311955cc3861b2a51830c1653430017fca545f22f89460bcc5e52819768bb24f62e697309d25ba2dc9354b4c5a52641650b264ba2c3961895c5762ba9278ace566249156cab447c2a695308ea53e29e91a0a6052f22e9478a3a445286943086c4ff27f10a49cc4e520493609ae3f5266132c7ce4c025f8f8096c4b51e892909463bd250127c7724912480ea08fc47d1cb91648b036722591286b843a21c8d308664321a3107483832520990486344012000c307e83f31810f4079e2da1df8ef85863af1d70adc73e39e1518e5872a29f1c00dfc51e3741b989fc6da36c13d8d3869a25a1a40d1c4a8331198091464031f11b0c506262301820c0c4442ec17588445bc2dd1050b505a62031590ac43d828b14507204ee2760da89bc4dc1af12f897833e25612a866044a2240b4087843a16410b08542b81f80fb84e43ec1f509c07943c812a0d286901fe1660b2834429c14d05f84842400a208c846013c0fe07e82301ca0e404003581aa078

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem existing_refs_checked :
    P156Lucas.rangeCheck (tripleRefsCheckAt value existingTriples existingRefs 4931) 0 233 = true := by
  decide +kernel

theorem existing_triple_prime (i : Nat) (hi : i < 233) :
    (6*field 27 existingTriples (27*i)+1).Prime ∧
    (12*field 27 existingTriples (27*i)-1).Prime ∧
    (12*field 27 existingTriples (27*i)+1).Prime := by
  apply tripleRefsCheckAt_sound value existingTriples existingRefs 4931 i value_prime
  exact P156Lucas.rangeCheck_sound _ 0 233 existing_refs_checked i (Nat.zero_le _) (by simpa using hi)

end P156DAG

namespace P156DAG

theorem low_range : ∀ n : Nat, 2082 ≤ n → n ≤ 10^18 →
    ∃ p : Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  apply P156Packed.low_range_of_triples
  intro i hi
  exact existing_triple_prime i hi

end P156DAG

namespace P156Ordinary

def tripleCheck (values : Nat → Nat) (primeCount m ip iq ir : Nat) : Bool :=
  decide (ip < primeCount ∧ iq < primeCount ∧ ir < primeCount ∧
    values ip = 6*m+1 ∧ values iq = 12*m-1 ∧ values ir = 12*m+1)

theorem tripleCheck_sound (values : Nat → Nat) (primeCount m ip iq ir : Nat)
    (hp : ∀ i < primeCount, (values i).Prime)
    (hc : tripleCheck values primeCount m ip iq ir = true) :
    (6*m+1).Prime ∧ (12*m-1).Prime ∧ (12*m+1).Prime := by
  simp only [tripleCheck, decide_eq_true_eq] at hc
  obtain ⟨hip, hiq, hir, hep, heq, her⟩ := hc
  exact ⟨hep ▸ hp ip hip, heq ▸ hp iq hiq, her ▸ hp ir hir⟩

def lower (m : Nat) : Nat := 96*m^2-2*m

def upper (m : Nat) : Nat := 108*m^2+3*m-2

def coverCheck (ms : Nat → Nat) (start lo : Nat) : Nat → Bool
  | 0 => true
  | count+1 =>
      let m := ms start
      decide (5 ≤ m ∧ lower m ≤ lo ∧ lo ≤ upper m) &&
        coverCheck ms (start+1) (upper m+1) count

def coverEnd (ms : Nat → Nat) (start lo : Nat) : Nat → Nat
  | 0 => lo
  | count+1 => coverEnd ms (start+1) (upper (ms start)+1) count

theorem coverCheck_sound (ms : Nat → Nat) (start lo count : Nat)
    (hp : ∀ i, start ≤ i → i < start+count →
      (6*ms i+1).Prime ∧ (12*ms i-1).Prime ∧ (12*ms i+1).Prime)
    (hc : coverCheck ms start lo count = true) :
    ∀ n : Nat, lo ≤ n → n < coverEnd ms start lo count →
      ∃ p : Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  induction count generalizing start lo with
  | zero =>
      intro n hlo hhi
      simp only [coverEnd] at hhi
      omega
  | succ count ih =>
      simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨hm, hl, hu⟩, ht⟩ := hc
      intro n hlo hhi
      by_cases hn : n ≤ upper (ms start)
      · obtain ⟨hpp, hqp, hrp⟩ := hp start (by omega) (by omega)
        exact P156.prime_triplet_interval (ms start) n hm hpp hqp hrp
          (hl.trans hlo) hn
      · have hp' : ∀ i, start+1 ≤ i → i < start+1+count →
            (6*ms i+1).Prime ∧ (12*ms i-1).Prime ∧ (12*ms i+1).Prime := by
          intro i hi0 hi1
          exact hp i (by omega) (by omega)
        exact ih (start+1) (upper (ms start)+1) hp' ht n (by omega) hhi

end P156Ordinary

namespace P156Bridge

def data : Nat := 0xf1a1b8000000211ae411f00000001090d744f80000001201cb2ff000000003bbbfc8800000000623b504f00000000c4faadc080000000706a1451000000004479837f000000028cc8facd00000001c9a879c780000000f9a800000000000148f78d0dc00000000677208f80000001d6a6ba27c00000044ff6597f80000002c385fe440000000189a5a82780000000a79556e0400000000e250a28800000004954c1bf80000001d0047d668000000022343ce3c0000000e0e40000000000007db3c686e0000002a1e39047c00000010f535d13e000000052432cbfc0000001a5a2ff220000000069a2d413c0000002db02ab7020000000a03285144000000003e260dfc000000183b23eb34000000037d21e71e0000004ef42000000000003a961e343700000002f71c823e0000001aa01ae89f00000040591965fe0000000ae217f910000000113d16a09e00000014a6155b8100000025ee1428a200000012be1306fe000000261c11f59a00000029c210f38f0000001f0d100000000000073e0f1a1b800000241c0e411f00000003ee0d744f80000007800cb2ff0000000bd10bfc8800000011780b504f000000065f0aadc0800000011a0a14510000000d4709837f0000002e1708facd00000016880879c780000007110800000000000390078d0dc00000016f07208f8000000d8006ba27c0000014d006597f800000019b05fe44000000050905a827800000019b0556e04000000048050a28800000097704c1bf8000000e1e047d668000000ee3043ce3c000000d0a040000000000111303c686e000000282039047c000000524035d13e000000eed032cbfc00000142302ff22000000123902d413c0000009e702ab702000001cf5028514400000092f0260dfc000000d2c023eb34000000cbb021e71e000000169020000000000181401e343700000285901c823e0000003ed01ae89f0000010fd01965fe000000083017f910000000c29016a09e00000020d0155b8100000036101428a2000001de501306fe000000b56011f59a00000023a010f38f00000082e01000000000014e600f1a1b80000007800e411f00000197d00d744f80000092900cb2ff000000e9d00bfc88000000d5900b504f00000030800aadc08000008d700a1451000000ee1009837f0000000ad008facd00000049a00879c78000009730080000000000f1c0078d0dc00002cc6007208f8000001ef006ba27c0000287a006597f8000051c7005fe4400000009e005a8278000026bb00556e040000173f0050a28800000089004c1bf8000002df0047d6680000074f0043ce3c000007a500400000000005ed003c686e00000eac0039047c000005a60035d13e00000df90032cbfc000013ec002ff22000000289002d413c000006a5002ab702000027090028514400000aed00260dfc0000023d0023eb3400000d4b0021e71e00000bd80020000000000824001e343700000266001c823e0000055a001ae89f000021cd001965fe000003520017f910000013810016a09e000011e000155b81000001d5001428a2000006e3001306fe000026a40011f59a000010db0010f38f00000be8001000000000035b000f1a1b800005fa000e411f000000f5000d744f80001b2b000cb2ff00000c63000bfc88000004a2000b504f00000c26000aadc080000200000a1451000007a30009837f000001e30008facd000004d0000879c78000116100080000000001d300078d0dc00006a60007208f800007670006ba27c0000e9e0006597f80001d5b0005fe4400003e9c0005a827800002b8000556e04000027300050a2880000f750004c1bf800000eb00047d668000005b00043ce3c00004f400040000000002a50003c686e000029500039047c000063600035d13e0001a6a00032cbfc00001860002ff2200000e050002d413c00005330002ab702000041e0002851440000110000260dfc000138100023eb34000035a00021e71e0000d5e000200000000095e0001e343700002740001c823e0000bd70001ae89f0000cc90001965fe000002300017f91000002e600016a09e00006d7000155b810000ee10001428a200003ec0001306fe00011f500011f59a000081500010f38f0000215000100000000066c0000f1a1b80009dd0000e411f00005380000d744f8000f0e0000cb2ff00019b90000bfc880000da40000b504f00005b40000aadc080006ed0000a145100001b200009837f000036a00008facd0000f5d0000879c780006850000800000000b1f000078d0dc000d4600007208f80006cd00006ba27c0018e500006597f8000d1700005fe44000037400005a82780003570000556e0400033a000050a2880009a300004c1bf8000ae5000047d668000da8000043ce3c000c1f000040000000058900003c686e000a10000039047c000173000035d13e0006d2000032cbfc00022700002ff22000081b00002d413c000e6a00002ab7020006ee000028514400066f0000260dfc000873000023eb34000189000021e71e0003950000200000000a3b00001e34370004a000001c823e0004dd00001ae89f00023900001965fe0001a5000017f9100015ba000016a09e00040c0000155b8100080700001428a20008a500001306fe0009ee000011f59a000527000010f38f000233000010000000059600000f1a1b80008100000e411f0005e600000d744f8022ec00000cb2ff0010be00000bfc8800039000000b504f0007b300000aadc080002b00000a14510008cf000009837f00133b000008facd0003c300000879c7800a2700000800000002c80000078d0dc007c4000007208f800e89000006ba27c00b2e000006597f800902000005fe44000dbe000005a827800d8000000556e040009d0000050a288004ee000004c1bf80000e0000047d668002370000043ce3c002d30000040000000cd2000003c686e001e10000039047c008930000035d13e00d580000032cbfc00195000002ff220002ee000002d413c01f91000002ab702018ef000002851440067800000260dfc00cd70000023eb34003550000021e71e005330000020000000a5e000001e343700153000001c823e00137000001ae89f00634000001965fe0048d0000017f910000a30000016a09e001a500000155b81002c5000001428a200c15000001306fe008d10000011f59a0104f0000010f38f00319000001000000062b000000f1a1b8093c000000e411f004d4000000d744f80a78000000cb2ff00217000000bfc8800641000000b504f00168000000aadc081d4f000000a1451000270000009837f002f70000008facd00020000000879c780cda000000800000019300000078d0dc0f930000007208f8214d0000006ba27c09850000006597f806950000005fe44001b60000005a82780226000000556e0404d900000050a288010b0000004c1bf8029e00000047d66801f000000043ce3c02600000004000000bb00000003c686e007a00000039047c067200000035d13e03b700000032cbfc065a0000002ff22004d20000002d413c02c20000002ab7020b8a0000002851440029000000260dfc0bd900000023eb3403b400000021e71e03360000002000000b480000001e343700120000001c823e017d0000001ae89f01b10000001965fe0a0000000017f91004db00000016a09e0079000000155b8105820000001428a2008f0000001306fe12b200000011f59a005500000010f38f03650000001000000c1c0000000f1a1b80fa0000000e411f005a0000000d744f875d0000000cb2ff084e0000000bfc880ef20000000b504f03ca0000000aadc081750000000a145100b800000009837f01ac00000008facd00ca0000000879c783390000000800000152000000078d0dc18900000007208f87f800000006ba27c05300000006597f83c000000005fe4401de00000005a827846f0000000556e04250000000050a28854e00000004c1bf8087000000047d6680e3000000043ce3c089000000040000031300000003c686e4b1000000039047c703000000035d13e588000000032cbfc00a00000002ff22031500000002d413c10400000002ab702a2600000002851449480000000260dfc558000000023eb34054000000021e71e786000000020000055d00000001e343723400000001c823e6e500000001ae89f2d300000001965fe60f000000017f91001b000000016a09e5010000000155b8117700000001428a221f00000001306fe683000000011f59a248000000010f38f26b00000001000008a600000000f1a1b89100000000e411f0dc00000000d744fa7600000000cb2ff1d700000000bfc881fa00000000b504f07d00000000aadc080800000000a145100e000000009837f391000000008facd0b100000000879c781900000000800002e20000000078d0e044000000007208f81a000000006ba27c25000000006597fe8c000000005fe44161000000005a82798600000000556e05500000000050a28a9b000000004c1bf83b0000000047d6685b0000000043ce41c500000000400001a1000000003c686f510000000039047c280000000035d1409a0000000032cbfce6000000002ff22036000000002d413f2a000000002ab70209000000002851490100000000260e008b0000000023eb34bc0000000021e7250a00000000200007f1000000001e3439b0000000001c823fbe000000001ae8a01b000000001965fe050000000017f9130e0000000016a0a5a900000000155b8146000000001428a317000000001306fe520000000011f59a190000000010f3900d0000000010000392000000000f1a1e3c000000000e412267000000000d74512d000000000cb2ff6e000000000bfc8851000000000b505419000000000aadc145000000000a1454d30000000009837fc10000000008facd5c000000000879c93d000000000800022d00000000078d11b4000000000720915b0000000006ba28940000000006597fae0000000005fe45c1
def refs : Nat := 0x4d0a68332a9a04cfe64b33e99ecc8a67933b98fccea67331c99c4cde63133699acc5e6693339894cca66330f9984cbe61d32e996cc2665932b9844ca6651303993cc9a601324991cbfe64332097d4c7a63b2f998d4c665e931698acbc66293139784c466212eb986cc325d130b9854b9660f3069714c166092e19814c065b92fe97ecb665f92fb96c4be25ef2d397b4bd65a52f39794b365df2ee9654bb65d92c79754ba65892e79734b0e5c92e39604b825bf2bb96f4b765752db96d4ade5af2d69594b565a92af968cb4255d2cf9674aae5992cb9534b265912a39634b165412c2960ca7e57f2be94e4af657929995ccae25292b695aca465692b39484ac656128d956cab25152aa954ca1e5512a79414a965492819514a864f729e94ec9e253729a93aca6252f27294b4a564e329394949b251f28e934ca32517266944ca224c5286942c97e50928392e4a024ff25993ec9f24ad27a93cc9564ef27692849d24e724c93849be49326e936c91a4d726a922c9a24cf240932498e47f26193048f24bd25d91bc96e4b523492c495e467254929c8ba4a5251915c93a49b22a925c92a44b248923c88a48924390fc90a48321c91f48f643323b91d485a47323890ac8da46b21291948c641b230917c82a45b22c903c8a6451204913c89a407224911c7fa4432208fdc87a43b1fa90dc86a3eb21890bc7ca4292138f8c8464211ec907c83a3d320c905c79a4132088f2c81a40b1e290148063bb2008ffc7723fb1fc8ebc7e63f11d18fbc7da39f1f48f9c7263e11ef8e2c7ba3db1c28f5c7aa37d1e88f3c6ee3c91e38dc47863c11b68efc77a3631da8ecc6ba3ad1d58d6c74e3a51a88e7473634b1cb8e5469238f1c68cfc71238719c8e046fe3311bd8de46563751b98ca46d636918f8d9c6ca31d1b08d7c6263591ab8c2c6aa3531818d3c69a2f71a38d145da3431a08b9467a33b1708cd46662d91978cb459e3271928b1c6463211608c6c6322b918b8c5456630f1868aac6022ff1518bec5f22a11788bbc52e2e91738a3c5be2dd1468b5c5aa2831698b444f62cb16489c458a2c31378af457626115b8ad44b62af156896454e2a51288a7c53a24714d8a6448229314888f451228711989fc4fa22d13c89dc44e27513988744d626910b89944c620f12f897441a25712a881c49e24d0ff892c4921f3122890c3d223b11c878c46e2350ee88c445e1d711588a43a622110f87244362190e0884c4221bf105882436a20310086b43f61f90d387dc3ea1a10f687ac33e1e70f286643c21df0c9876c3b21890e8873c2fe1cd0e585dc38a1c30b786f43761690dc86dc2c61b10d785643561a90a986943461490ce866c28e1970ca84e432218f099863431612d0c1860424e17b0bc847c2e617108885b42d610f0b3859420e15d0ad84042a214f07a85342960ef0a2850c1d213d09d838426e13506d84c425e0d709584a419611b08c830422a11305f84342160b1082840c15e0ff07e828c1f20f704e83cc1e209907683ac11e0e507182241be0dd04083541a6079064831c0e20c506181a417a0bb03382d416605b05682ac0a60a7052813414209f025825c12a041049824407e08d04580d410a08301681f40f602703a81cc04206d035806c0ca063008817c0ba00902b8153ffe0510277fd4092046ff68114085fe701e80ebfbe03901b7f5406202efe780ac051fc3012808bf7a01900b7ebc02a012fd28034015f98ffe7febf21ff8ffb7e3bfe1feefc37fabfd1f7aff17f83ee5fd8feb7db3f99fcafb37f1bf89f5efdd7ee3eb1fb2fd87d3bf45fa0fa37e73f35f44fca7e4be79f8cfc57cc3f09f82f947dfbef9f20fbb7dd3e15f70fb77bf3ed5f68f7b7d8bec1ef0fae7d6bdd1f52fa87b7be95f48f6c7d0be81ed0f9d7ce3d95f34f997b1be4df24f5d7c7be39eb2f847c1bd59f00f7f7aabdf5ef8f517bd3de5e9af767babd1dee2f707a23db9edaf3e7b53da5e72f677b33cd5ec4f61798bd7debcf2f7adbd69e52f587abbc95ea8f537903d41e9ef1b7a63d2de2ef497a43c59e86f42787bd01e7ef0e79dbce9e14f3779b3c1de66f3277fbcb9e5aefb795bca9df0f24791bbc9e44f217783c75e38eea78cbc61dcef1578a3b85e22f1076ebc35e18edb784bc21daaf06782bb41e02f00765bbf5df8ec677d3be5d8aef4779bb05ddeeee75e3bb1dd6eb7774bba1d68ee37713abddbeede755bb69db2ea676a3b4dd48ecf7673a65d9aecc74a3b21d8ee917623b0dd16ec075fba21d7cebd73fbae5d70e7c759bac9ceaeb175839c9d5aeac737baa1d4ee69751ba89ccce9b74d3991d2ce957303a4dd24e58746ba31ca4e877433931d02e8072439edcf4e4573bb9d9c80e74739b8f9cdce6d71bb9adcd4e34734399dc5ce6373138a5cbee5e714395dcace1f72a394dc36e4e726b855c94e49706b911c86e087213905c0ae3d71e37fdc72e386fcb8d9c6adf771838bdbe4e2b71537b5c4ce256f43885c40de470d3865bbae1770b3761c1ee0e6ea3829c12dcd702380db92e017003719bf6dfa6dfb7d9beadbe6fa37cdb70def6f736cdbd4de96d8378dbc4daa6efb779b4edd76eb3685ba6dd26cf373db9cd966e5b729b2adc56e2363db82dc06c436f5b78d816dbb6d9afcdb56da35e9b5edae6ba36b1b56d6f6d33695ad4da06cfb595b3ad9c6afb661b2ed5b6ca364daa2d8e6c6b525b0ed866a0360db04d3e6beb5f1a6ad796bc34b9aecd7569435c5ae0d226b635ada32d676b33455ac2d606853569ab2d036a9b5499fed4b6a533e5a84d4167a34f5a78cef69bb4d99d8d30697b3a9a4ed26671b485a40cdc68db4699aad14689b331a18d0b665b415a08cc4680b401980cfb67d32e99eccf565b33c59e0cb067733b5956ce967432999c4ce165033799bac9d66bb35992ecce666b23d994cc9645b30d984c8265fb2f98facb965c31d996acb463832c9962c6a656b2b18c2ca8653b16d944ca162bb26d934c4f64cb261890c91648310d91ac8c61fb211906c3b63fb1f986cc7863bb0b98e4c7161231b18d6c1f631b189832c5a62cb0458acc55605b1458a0c03

def field (width data offset : Nat) : Nat :=
  (data >>> offset) &&& ((1 <<< width)-1)

def value (i : Nat) : Nat := field 64 data (64*i)

def refCheck (values : Nat → Nat) (i : Nat) : Bool :=
  P156Ordinary.tripleCheck values 4931 (value i)
    (field 13 refs (39*i)) (field 13 refs (39*i+13)) (field 13 refs (39*i+26))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem refs_checked : P156Lucas.rangeCheck (refCheck P156DAG.value) 0 449 = true := by
  decide +kernel

theorem primes (hp : ∀ i < 4931, (P156DAG.value i).Prime) (i : Nat) (hi : i < 449) :
    (6*value i+1).Prime ∧ (12*value i-1).Prime ∧ (12*value i+1).Prime := by
  apply P156Ordinary.tripleCheck_sound P156DAG.value 4931 (value i)
    (field 13 refs (39*i)) (field 13 refs (39*i+13)) (field 13 refs (39*i+26)) hp
  exact P156Lucas.rangeCheck_sound _ 0 449 refs_checked i (Nat.zero_le _) (by omega)

def finish : Nat := P156Ordinary.coverEnd value 0 (10^18+1) 449

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000000 in
theorem intervals_checked : P156Ordinary.coverCheck value 0 (10^18+1) 449 = true := by
  decide +kernel

theorem covered (hp : ∀ i < 4931, (P156DAG.value i).Prime)
    (n : Nat) (hlo : 10^18+1 ≤ n) (hhi : n < finish) :
    ∃ p : Nat, p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ n.centralBinom := by
  apply P156Ordinary.coverCheck_sound value 0 (10^18+1) 449 ?_ intervals_checked n hlo hhi
  intro i _ hi
  exact primes hp i (by omega)

end P156Bridge

namespace P156

/-- If a divisor of n does not divide n/2, it contains every power of two
    which divides n. No factorization or valuation computation is required. -/
theorem two_pow_dvd_of_dvd_not_dvd_half (K n r : ℕ)
    (hpow : 2 ^ K ∣ n) (hr : r ∣ n) (hhalf : ¬ r ∣ n / 2) :
    2 ^ K ∣ r := by
  obtain ⟨t, ht⟩ := hr
  have hcop : Nat.Coprime 2 t := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro htwo
    obtain ⟨u, hu⟩ := htwo
    apply hhalf
    refine ⟨u, ?_⟩
    rw [ht, hu, Nat.mul_left_comm r 2 u]
    simp
  apply (hcop.pow_left K).dvd_of_dvd_mul_right
  simpa only [ht] using hpow

/-- A partial-factor Proth criterion. The power of two need not be the full
    two-part of N-1, and its odd cofactor need not be factored. -/
theorem prime_of_two_pow_dvd_pred (N K : ℕ) (a : ZMod N)
    (hN : 1 < N) (hK : 0 < K) (hdiv : 2 ^ K ∣ N - 1)
    (hsize : N < (2 ^ K) ^ 2) (ha : a ^ ((N - 1) / 2) = -1) : N.Prime := by
  by_contra hnot
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hqsq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have htwo : 2 ∣ N - 1 := by
    apply dvd_trans _ hdiv
    exact dvd_pow_self 2 (Nat.ne_of_gt hK)
  have hqgt : 2 < q := by
    have hq2 := hq.two_le
    by_contra hh
    have hqe : q = 2 := by omega
    rw [hqe] at hqN
    obtain ⟨s, hs⟩ := hqN
    obtain ⟨t, ht⟩ := htwo
    omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨hqgt⟩
  let f : ZMod N →+* ZMod q := ZMod.castHom hqN (ZMod q)
  let b : ZMod q := f a
  have hminus : b ^ ((N - 1) / 2) = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg f ha
  have heven : (N - 1) / 2 * 2 = N - 1 := Nat.div_mul_cancel htwo
  have hpow : b ^ (N - 1) = 1 := by
    calc
      b ^ (N - 1) = (b ^ ((N - 1) / 2)) ^ 2 := by rw [← pow_mul, heven]
      _ = 1 := by rw [hminus]; simp
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hord : orderOf b ∣ N - 1 := orderOf_dvd_of_pow_eq_one hpow
  have hhalf : ¬ orderOf b ∣ (N - 1) / 2 := by
    intro hd
    have hone : b ^ ((N - 1) / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    exact ZMod.neg_one_ne_one (hminus.symm.trans hone)
  have hF : 2 ^ K ∣ orderOf b :=
    two_pow_dvd_of_dvd_not_dvd_half K (N - 1) (orderOf b) hdiv hord hhalf
  have hFq : 2 ^ K ∣ q - 1 := hF.trans (ZMod.orderOf_dvd_card_sub_one hb)
  have hbound : 2 ^ K ≤ q - 1 := Nat.le_of_dvd (by omega) hFq
  have hle : 2 ^ K ≤ q := hbound.trans (Nat.sub_le q 1)
  have hsquare : (2 ^ K) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
  exact (not_lt_of_ge (hsquare.trans hqsq)) hsize

/-- Natural-remainder form, convenient for a modular-power certificate. -/
theorem prime_of_two_pow_mod_eq_pred (N K a : ℕ)
    (hN : 1 < N) (hK : 0 < K) (hdiv : 2 ^ K ∣ N - 1)
    (hsize : N < (2 ^ K) ^ 2)
    (ha : a ^ ((N - 1) / 2) % N = N - 1) : N.Prime := by
  apply prime_of_two_pow_dvd_pred N K (a : ZMod N) hN hK hdiv hsize
  have hcast := congrArg (fun x : ℕ => (x : ZMod N)) ha
  rw [ZMod.natCast_mod, Nat.cast_pow] at hcast
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, ZMod.natCast_self, zero_sub] at hcast
  exact hcast

/-- A stored residue of exact power-of-two order suffices. The checker needs
    only k squarings followed by comparison with -1; no factorization or
    congruence involving N-1 is an input. -/
theorem prime_of_two_power_order (N k : ℕ) (y : ZMod N)
    (hN : 1 < N) (hodd : Odd N)
    (hsize : N < (2 ^ (k + 1)) ^ 2) (hy : y ^ (2 ^ k) = -1) : N.Prime := by
  by_contra hnot
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqN : q ∣ N := Nat.minFac_dvd N
  have hqsq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hqgt : 2 < q := by
    have hq2 := hq.two_le
    by_contra hh
    have hqe : q = 2 := by omega
    rw [hqe] at hqN
    obtain ⟨s, hs⟩ := hqN
    obtain ⟨t, ht⟩ := hodd
    omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨hqgt⟩
  let f : ZMod N →+* ZMod q := ZMod.castHom hqN (ZMod q)
  let b : ZMod q := f y
  have hminus : b ^ (2 ^ k) = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg f hy
  have hpow : b ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hminus]
    simp
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  have hord : orderOf b ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hpow
  have hhalf : ¬ orderOf b ∣ 2 ^ (k + 1) / 2 := by
    intro hd
    have he : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    rw [he] at hd
    have hone : b ^ (2 ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    exact ZMod.neg_one_ne_one (hminus.symm.trans hone)
  have hF : 2 ^ (k + 1) ∣ orderOf b :=
    two_pow_dvd_of_dvd_not_dvd_half (k + 1) (2 ^ (k + 1))
      (orderOf b) (dvd_refl _) hord hhalf
  have hFq : 2 ^ (k + 1) ∣ q - 1 := hF.trans (ZMod.orderOf_dvd_card_sub_one hb)
  have hbound : 2 ^ (k + 1) ≤ q - 1 := Nat.le_of_dvd (by omega) hFq
  have hle : 2 ^ (k + 1) ≤ q := hbound.trans (Nat.sub_le q 1)
  have hsquare : (2 ^ (k + 1)) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
  exact (not_lt_of_ge (hsquare.trans hqsq)) hsize

/-- Natural-remainder version of the stored-residue criterion. -/
theorem prime_of_two_power_order_mod (N k y : ℕ)
    (hN : 1 < N) (hodd : Odd N) (hsize : N < (2 ^ (k + 1)) ^ 2)
    (hy : y ^ (2 ^ k) % N = N - 1) : N.Prime := by
  apply prime_of_two_power_order N k (y : ZMod N) hN hodd hsize
  have hcast := congrArg (fun x : ℕ => (x : ZMod N)) hy
  rw [ZMod.natCast_mod, Nat.cast_pow] at hcast
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, ZMod.natCast_self, zero_sub] at hcast
  exact hcast

end P156

/-!
Norm-one elements in the quadratic algebra with omega squared equal to -1.
The argument also applies when this algebra is split and has zero divisors.
-/

namespace P156Gaussian

abbrev Quad (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

theorem omega_sq (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 2 = -1 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp

theorem omega_four (p : ℕ) : (QuadraticAlgebra.omega : Quad p) ^ 4 = 1 := by
  calc
    (QuadraticAlgebra.omega : Quad p) ^ 4 =
        ((QuadraticAlgebra.omega : Quad p) ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [omega_sq]; simp

theorem omega_pow_of_mod_four_one (p : ℕ) (hp : p % 4 = 1) :
    (QuadraticAlgebra.omega : Quad p) ^ p = QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 1 := by omega
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 1) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = QuadraticAlgebra.omega := by rw [pow_add, pow_mul, omega_four]; simp

theorem omega_pow_of_mod_four_three (p : ℕ) (hp : p % 4 = 3) :
    (QuadraticAlgebra.omega : Quad p) ^ p = -QuadraticAlgebra.omega := by
  have he : p = 4 * (p / 4) + 3 := by omega
  have hthree : (QuadraticAlgebra.omega : Quad p) ^ 3 = -QuadraticAlgebra.omega := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, omega_sq]
    simp
  calc
    (QuadraticAlgebra.omega : Quad p) ^ p =
        (QuadraticAlgebra.omega : Quad p) ^ (4 * (p / 4) + 3) :=
      congrArg (fun n : ℕ => (QuadraticAlgebra.omega : Quad p) ^ n) he
    _ = -QuadraticAlgebra.omega := by
      rw [pow_add, pow_mul, omega_four, hthree]
      simp

theorem decompose {p : ℕ} (z : Quad p) :
    z = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega := by
  ext <;> simp

theorem pow_prime {p : ℕ} (hp : p.Prime) (z : Quad p) :
    z ^ p = algebraMap (ZMod p) (Quad p) z.re +
      algebraMap (ZMod p) (Quad p) z.im * (QuadraticAlgebra.omega : Quad p) ^ p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (Quad p) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  calc
    z ^ p = (algebraMap (ZMod p) (Quad p) z.re +
        algebraMap (ZMod p) (Quad p) z.im * QuadraticAlgebra.omega) ^ p :=
      congrArg (fun w : Quad p => w ^ p) (decompose z)
    _ = _ := by
      rw [add_pow_char, mul_pow]
      simp only [← map_pow, ZMod.pow_card]

theorem pow_prime_of_mod_four_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) : z ^ p = z := by
  rw [pow_prime hp, omega_pow_of_mod_four_one p hmod]
  exact (decompose z).symm

theorem pow_prime_of_mod_four_three {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) : z ^ p = star z := by
  rw [pow_prime hp, omega_pow_of_mod_four_three p hmod]
  ext <;> simp

theorem mul_star_eq_one {p : ℕ} (z : Quad p) (hz : z.norm = 1) :
    z * star z = 1 := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hz, map_one]

theorem norm_one_pow_pred {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 := by
  have hnorm := mul_star_eq_one z hz
  calc
    z ^ (p - 1) = z ^ (p - 1) * (z * star z) := by rw [hnorm, mul_one]
    _ = (z ^ (p - 1) * z) * star z := by rw [mul_assoc]
    _ = z ^ p * star z := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    _ = 1 := by rw [pow_prime_of_mod_four_one hp hmod, hnorm]

theorem norm_one_pow_succ {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p + 1) = 1 := by
  rw [pow_succ, pow_prime_of_mod_four_three hp hmod, mul_comm]
  exact mul_star_eq_one z hz

theorem norm_one_pow_pred_or_pow_succ {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hmod with hmod | hmod
  · exact Or.inl (norm_one_pow_pred hp hmod z hz)
  · exact Or.inr (norm_one_pow_succ hp hmod z hz)

theorem norm_one_pow_pred_or_pow_succ_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (z : Quad p) (hz : z.norm = 1) : z ^ (p - 1) = 1 ∨ z ^ (p + 1) = 1 :=
  norm_one_pow_pred_or_pow_succ hp (hp.odd_of_ne_two hp2) z hz

end P156Gaussian

/-!
A Gaussian norm-one primality criterion using only a power-of-two half-order
witness. No divisibility assumption on N+1 is needed.
-/

namespace P156Gaussian

def reduce {N p : ℕ} (h : p ∣ N) : Quad N →+* Quad p where
  toFun z := ⟨ZMod.castHom h (ZMod p) z.re, ZMod.castHom h (ZMod p) z.im⟩
  map_zero' := by ext <;> simp [-ZMod.castHom_apply]
  map_one' := by
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, -ZMod.castHom_apply]
  map_add' z w := by ext <;> simp [-ZMod.castHom_apply]
  map_mul' z w := by ext <;> simp [-ZMod.castHom_apply]

theorem norm_reduce {N p : ℕ} (h : p ∣ N) (z : Quad N) :
    (reduce h z).norm = ZMod.castHom h (ZMod p) z.norm := by
  simp [reduce, QuadraticAlgebra.norm_def, -ZMod.castHom_apply]

theorem neg_one_ne_one {p : ℕ} (hp : 2 < p) : (-1 : Quad p) ≠ 1 := by
  let : Fact (2 < p) := ⟨hp⟩
  intro h
  apply ZMod.neg_one_ne_one (n := p)
  simpa [QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re h

theorem orderOf_of_half_power {p k : ℕ} (hp : 2 < p) (z : Quad p)
    (hz : z ^ (2 ^ k) = -1) : orderOf z = 2 ^ (k + 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow
  · rw [hz]
    exact neg_one_ne_one hp
  · rw [pow_succ, pow_mul, hz]
    simp

/-- A norm-one half-power witness forces a large power of two to divide
one of p-1,p+1 for every odd prime divisor p of the modulus. -/
theorem two_pow_dvd_prime_pred_or_succ {N p k : ℕ}
    (hp : p.Prime) (hpodd : Odd p) (hd : p ∣ N)
    (z : Quad N) (hnorm : z.norm = 1) (hhalf : z ^ (2 ^ k) = -1) :
    2 ^ (k + 1) ∣ p - 1 ∨ 2 ^ (k + 1) ∣ p + 1 := by
  have hp2 : 2 < p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hpodd
    omega
  let w : Quad p := reduce hd z
  have hwnorm : w.norm = 1 := by
    change (reduce hd z).norm = 1
    rw [norm_reduce, hnorm, map_one]
  have hwhalf : w ^ (2 ^ k) = -1 := by
    change (reduce hd z) ^ (2 ^ k) = -1
    rw [← map_pow, hhalf, map_neg, map_one]
  have hwOrder : orderOf w = 2 ^ (k + 1) := orderOf_of_half_power hp2 w hwhalf
  rcases norm_one_pow_pred_or_pow_succ hp hpodd w hwnorm with h | h
  · exact Or.inl (hwOrder ▸ orderOf_dvd_of_pow_eq_one h)
  · exact Or.inr (hwOrder ▸ orderOf_dvd_of_pow_eq_one h)

/-- Gaussian primality criterion. The statement is also valid for k=0,
since in that case its strict size hypothesis contradicts 1<N. -/
theorem prime_of_norm_one_half_power {N k : ℕ} (hN : 1 < N) (hodd : Odd N)
    (hsize : N < (2 ^ (k + 1) - 1) ^ 2)
    (z : Quad N) (hnorm : z.norm = 1) (hhalf : z ^ (2 ^ k) = -1) :
    N.Prime := by
  by_contra hprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  have hd : p ∣ N := Nat.minFac_dvd N
  have hpodd : Odd p := hodd.of_dvd_nat hd
  have hpsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega : 0 < N) hprime
  have hdiv := two_pow_dvd_prime_pred_or_succ hp hpodd hd z hnorm hhalf
  have hle : 2 ^ (k + 1) ≤ p + 1 := by
    rcases hdiv with hdiv | hdiv
    · have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      have := Nat.le_of_dvd hp1 hdiv
      omega
    · exact Nat.le_of_dvd (by omega : 0 < p + 1) hdiv
  have hle' : 2 ^ (k + 1) - 1 ≤ p := by omega
  have hsq : (2 ^ (k + 1) - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hle' 2
  exact (not_lt_of_ge (hsq.trans hpsq)) hsize

end P156Gaussian

/-! Small certificate evaluators. Every numerical check is ordinary kernel reduction. -/

namespace P156Cert

def sqIter : ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | k + 1, x, n => sqIter k (x * x % n) n

def chebIter : ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | k + 1, x, n => chebIter k ((2 * x * x + n - 1) % n) n

theorem sqIter_cast (k x n : ℕ) :
    (sqIter k x n : ZMod n) = (x : ZMod n) ^ (2 ^ k) := by
  induction k generalizing x with
  | zero => simp [sqIter]
  | succ k ih =>
    rw [sqIter, ih]
    simp only [ZMod.natCast_mod, Nat.cast_mul]
    rw [← pow_two, ← pow_mul, pow_succ]
    congr 1
    omega

private theorem step_cast (x n : ℕ) (hn : 0 < n) :
    (((2 * x * x + n - 1) % n : ℕ) : ZMod n) = 2 * (x : ZMod n) ^ 2 - 1 := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega : 1 ≤ 2 * x * x + n)]
  simp [pow_two, mul_assoc]

open P156Gaussian in
theorem re_square {n : ℕ} (z : Quad n) (hz : z.norm = 1) :
    (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa [QuadraticAlgebra.norm_def, pow_two] using hz
  simp only [pow_two, QuadraticAlgebra.re_mul, neg_mul, one_mul]
  linear_combination -hnorm

open P156Gaussian in
theorem chebIter_cast {n : ℕ} (hn : 0 < n) (z : Quad n) (hz : z.norm = 1)
    (k x : ℕ) (hx : (x : ZMod n) = z.re) :
    (chebIter k x n : ZMod n) = (z ^ (2 ^ k)).re := by
  induction k generalizing z x with
  | zero => simpa [chebIter] using hx
  | succ k ih =>
    rw [chebIter]
    have hnorm : (z ^ 2).norm = 1 := by rw [map_pow, hz, one_pow]
    rw [ih (z ^ 2) hnorm _ (by rw [step_cast _ _ hn, hx, re_square z hz])]
    rw [← pow_mul, pow_succ]
    congr 2
    omega

open P156Gaussian in
theorem square_eq_neg_one_of_re_zero {n : ℕ} (z : Quad n)
    (hz : z.norm = 1) (hre : z.re = 0) : z ^ 2 = -1 := by
  have him : z.im ^ 2 = 1 := by
    simpa [QuadraticAlgebra.norm_def, hre, pow_two] using hz
  have himmul : z.im * z.im = 1 := by simpa [pow_two] using him
  ext <;> simp [pow_two, hre, himmul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

open P156Gaussian in
theorem pow_eq_neg_one_of_chebIter_zero {n : ℕ} (hn : 0 < n)
    (z : Quad n) (hz : z.norm = 1) (k x : ℕ) (hx : (x : ZMod n) = z.re)
    (hcheck : chebIter k x n = 0) : z ^ (2 ^ (k + 1)) = -1 := by
  have hre : (z ^ (2 ^ k)).re = 0 := by
    rw [← chebIter_cast hn z hz k x hx, hcheck, Nat.cast_zero]
  have hnorm : (z ^ (2 ^ k)).norm = 1 := by rw [map_pow, hz, one_pow]
  have h := square_eq_neg_one_of_re_zero (z ^ (2 ^ k)) hnorm hre
  simpa only [← pow_mul, ← pow_succ] using h

end P156Cert

namespace P156Compact

/-- The trace of a norm-one square is `t^2-2`. -/
def traceIter : Nat → Nat → Nat → Nat
  | 0, x, n => x % n
  | k + 1, x, n => traceIter k ((x * x + n - 2) % n) n

/-- Binary Lucas ladder for `(V_e(p), V_(e+1)(p))`, with an explicit
bit-count bound. The branch at `e=0` makes excess fuel inexpensive. -/
def tracePair (n p : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (2 % n, p % n)
  | bits + 1, e =>
    if e = 0 then (2 % n, p % n) else
      let ab := tracePair n p bits (e / 2)
      let middle := (ab.1 * ab.2 + n - p) % n
      if e % 2 = 0 then
        ((ab.1 * ab.1 + n - 2) % n, middle)
      else
        (middle, (ab.2 * ab.2 + n - 2) % n)

/-- For `n=3 mod 17`, this is `30/17 mod n`. In the intended family
`n=12m-1` and `m=6 mod17`. -/
def fixedTrace (n : Nat) : Nat := (7 * n + 30) / 17

/-- The trace of `((15+8i)/17)^(u*2^k)`; a zero result is the desired
Gaussian certificate. Soundness also requires `u < 2^bits`. -/
def gaussianTrace (n bits k u : Nat) : Nat :=
  traceIter k (tracePair n (fixedTrace n) bits u).1 n

end P156Compact

namespace P156Compact

open P156Gaussian

theorem trace_square_mul {n : ℕ} (z w : Quad n) (hz : z.norm = 1) :
    QuadraticAlgebra.trace (z ^ 2 * w) =
      QuadraticAlgebra.trace z * QuadraticAlgebra.trace (z * w) -
        QuadraticAlgebra.trace w := by
  rw [QuadraticAlgebra.sq_eq_trace_smul_sub_norm, hz, map_one,
    sub_mul, one_mul, smul_mul_assoc, map_sub, map_smul]
  rfl

theorem trace_square {n : ℕ} (z : Quad n) (hz : z.norm = 1) :
    QuadraticAlgebra.trace (z ^ 2) = (QuadraticAlgebra.trace z) ^ 2 - 2 := by
  simpa [pow_two] using trace_square_mul z 1 hz

theorem trace_pow_even {n : ℕ} (z : Quad n) (hz : z.norm = 1) (e : ℕ) :
    QuadraticAlgebra.trace (z ^ (2 * e)) =
      (QuadraticAlgebra.trace (z ^ e)) ^ 2 - 2 := by
  rw [mul_comm, pow_mul]
  exact trace_square (z ^ e) (by rw [map_pow, hz, one_pow])

theorem trace_pow_odd {n : ℕ} (z : Quad n) (hz : z.norm = 1) (e : ℕ) :
    QuadraticAlgebra.trace (z ^ (2 * e + 1)) =
      QuadraticAlgebra.trace (z ^ e) * QuadraticAlgebra.trace (z ^ (e + 1)) -
        QuadraticAlgebra.trace z := by
  rw [pow_succ, mul_comm 2 e, pow_mul]
  simpa only [pow_succ] using
    trace_square_mul (z ^ e) z (by rw [map_pow, hz, one_pow])

theorem trace_step_cast (n x : ℕ) (hn : 2 ≤ n) :
    (((x * x + n - 2) % n : ℕ) : ZMod n) = (x : ZMod n) ^ 2 - 2 := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega : 2 ≤ x * x + n)]
  simp [pow_two]

theorem trace_middle_cast (n p x y : ℕ) (hp : p ≤ n) :
    (((x * y + n - p) % n : ℕ) : ZMod n) =
      (x : ZMod n) * (y : ZMod n) - (p : ZMod n) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega : p ≤ x * y + n)]
  simp

/-- Correctness of the two-register binary trace ladder. -/
theorem tracePair_cast {n : ℕ} (hn : 2 ≤ n) (p : ℕ) (hp : p ≤ n)
    (z : Quad n) (hz : z.norm = 1) (htrace : (p : ZMod n) = QuadraticAlgebra.trace z)
    (bits e : ℕ) (he : e < 2 ^ bits) :
    ((tracePair n p bits e).1 : ZMod n) = QuadraticAlgebra.trace (z ^ e) ∧
    ((tracePair n p bits e).2 : ZMod n) = QuadraticAlgebra.trace (z ^ (e + 1)) := by
  induction bits generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst e
    simpa [tracePair] using And.intro (rfl : (2 : ZMod n) = 2) htrace
  | succ bits ih =>
    by_cases he0 : e = 0
    · subst e
      simpa [tracePair] using And.intro (rfl : (2 : ZMod n) = 2) htrace
    have hediv : e / 2 < 2 ^ bits := by
      rw [pow_succ] at he
      omega
    obtain ⟨ha, hb⟩ := ih (e / 2) hediv
    have hmiddle :
        ((((tracePair n p bits (e / 2)).1 * (tracePair n p bits (e / 2)).2 + n - p) % n
          : ℕ) : ZMod n) = QuadraticAlgebra.trace (z ^ (2 * (e / 2) + 1)) := by
      rw [trace_middle_cast _ _ _ _ hp, ha, hb, htrace, trace_pow_odd z hz]
    rcases Nat.mod_two_eq_zero_or_one e with heven | hodd
    · have hexp : e = 2 * (e / 2) := by omega
      simp only [tracePair, he0, ↓reduceIte, heven]
      constructor
      · rw [trace_step_cast _ _ hn, ha, ← trace_pow_even z hz, ← hexp]
      · simpa only [← hexp] using hmiddle
    · have hexp : e = 2 * (e / 2) + 1 := by omega
      have hnext : e + 1 = 2 * (e / 2 + 1) := by omega
      simp only [tracePair, he0, ↓reduceIte, hodd, Nat.one_ne_zero]
      constructor
      · simpa only [← hexp] using hmiddle
      · rw [trace_step_cast _ _ hn, hb, ← trace_pow_even z hz, ← hnext]

theorem traceIter_cast {n : ℕ} (hn : 2 ≤ n) (z : Quad n) (hz : z.norm = 1)
    (k x : ℕ) (hx : (x : ZMod n) = QuadraticAlgebra.trace z) :
    (traceIter k x n : ZMod n) = QuadraticAlgebra.trace (z ^ (2 ^ k)) := by
  induction k generalizing z x with
  | zero => simpa [traceIter] using hx
  | succ k ih =>
    rw [traceIter]
    have hnorm : (z ^ 2).norm = 1 := by rw [map_pow, hz, one_pow]
    rw [ih (z ^ 2) hnorm _ (by rw [trace_step_cast _ _ hn, hx, trace_square z hz])]
    rw [← pow_mul, pow_succ]
    congr 2
    omega

theorem square_eq_neg_one_of_trace_zero {n : ℕ} (z : Quad n)
    (hz : z.norm = 1) (ht : QuadraticAlgebra.trace z = 0) : z ^ 2 = -1 := by
  rw [QuadraticAlgebra.sq_eq_trace_smul_sub_norm, hz, ht, zero_smul, map_one, zero_sub]

theorem pow_eq_neg_one_of_traceIter_zero {n : ℕ} (hn : 2 ≤ n)
    (z : Quad n) (hz : z.norm = 1) (k x : ℕ)
    (hx : (x : ZMod n) = QuadraticAlgebra.trace z)
    (hcheck : traceIter k x n = 0) : z ^ (2 ^ (k + 1)) = -1 := by
  have ht : QuadraticAlgebra.trace (z ^ (2 ^ k)) = 0 := by
    rw [← traceIter_cast hn z hz k x hx, hcheck, Nat.cast_zero]
  have hnorm : (z ^ (2 ^ k)).norm = 1 := by rw [map_pow, hz, one_pow]
  have h := square_eq_neg_one_of_trace_zero (z ^ (2 ^ k)) hnorm ht
  simpa only [← pow_mul, ← pow_succ] using h

end P156Compact

namespace P156Compact

open P156Gaussian

def inverse17 (n : ℕ) : ℕ := (11 * n + 1) / 17

def fixedAlpha (n : ℕ) : Quad n :=
  ⟨15 * (inverse17 n : ZMod n), 8 * (inverse17 n : ZMod n)⟩

theorem inverse17_spec {n : ℕ} (hmod : n % 17 = 3) :
    (17 : ZMod n) * (inverse17 n : ZMod n) = 1 := by
  have hd : 17 ∣ 11 * n + 1 := by omega
  have h := congrArg (fun t : ℕ => (t : ZMod n)) (Nat.div_mul_cancel hd)
  simpa [inverse17, mul_comm] using h

theorem fixedAlpha_norm {n : ℕ} (hmod : n % 17 = 3) : (fixedAlpha n).norm = 1 := by
  have h := inverse17_spec hmod
  simp only [fixedAlpha, QuadraticAlgebra.norm_def]
  calc
    _ = ((17 : ZMod n) * (inverse17 n : ZMod n)) ^ 2 := by ring
    _ = 1 := by rw [h]; simp

theorem fixedTrace_lt {n : ℕ} (hn : 3 < n) : fixedTrace n < n := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 17)).2
  omega

theorem fixedTrace_spec {n : ℕ} (hmod : n % 17 = 3) :
    (fixedTrace n : ZMod n) = QuadraticAlgebra.trace (fixedAlpha n) := by
  have hd : 17 ∣ 7 * n + 30 := by omega
  have h := congrArg (fun t : ℕ => (t : ZMod n)) (Nat.div_mul_cancel hd)
  have ht : (17 : ZMod n) * (fixedTrace n : ZMod n) = 30 := by
    simpa [fixedTrace, mul_comm] using h
  have hi := inverse17_spec hmod
  have heq : (fixedTrace n : ZMod n) = 30 * (inverse17 n : ZMod n) := by
    calc
      (fixedTrace n : ZMod n) =
          ((17 : ZMod n) * (inverse17 n : ZMod n)) * (fixedTrace n : ZMod n) := by
        rw [hi, one_mul]
      _ = (inverse17 n : ZMod n) * ((17 : ZMod n) * (fixedTrace n : ZMod n)) := by ring
      _ = 30 * (inverse17 n : ZMod n) := by rw [ht]; ring
  rw [heq]
  simp only [fixedAlpha, QuadraticAlgebra.trace_def, zero_mul, add_zero]
  ring

/-- The compact fixed-alpha trace test implies primality. No Gaussian
coordinates or modular-power residues occur in the certificate data. -/
theorem prime_of_gaussianTrace {n bits k u : ℕ} (hn : 3 < n) (hodd : Odd n)
    (hmod : n % 17 = 3) (hu : u < 2 ^ bits)
    (hsize : n < (2 ^ (k + 2) - 1) ^ 2)
    (hcheck : gaussianTrace n bits k u = 0) : n.Prime := by
  let z := fixedAlpha n
  have hz : z.norm = 1 := fixedAlpha_norm hmod
  have htr := (tracePair_cast (by omega : 2 ≤ n) (fixedTrace n)
    (Nat.le_of_lt (fixedTrace_lt hn)) z hz (fixedTrace_spec hmod) bits u hu).1
  have hzpow : (z ^ u).norm = 1 := by rw [map_pow, hz, one_pow]
  have hhalf := pow_eq_neg_one_of_traceIter_zero (by omega : 2 ≤ n) (z ^ u) hzpow
    k (tracePair n (fixedTrace n) bits u).1 htr hcheck
  apply prime_of_norm_one_half_power (by omega : 1 < n) hodd hsize (z ^ u) hzpow
  exact hhalf

end P156Compact

namespace P156Packed

/-- A four-step block of scalar modular squarings. -/
def squareBlock4 (x n : ℕ) : ℕ :=
  let a := x * x % n
  let b := a * a % n
  let c := b * b % n
  c * c % n

def squareBlocks4 : ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | f + 1, x, n => squareBlocks4 f (squareBlock4 x n) n

def squareFast (k x n : ℕ) : ℕ :=
  P156Cert.sqIter (k % 4) (squareBlocks4 (k / 4) x n) n

/-- The seed is deterministic; scalar primality soundness only needs the
subsequent power-of-two order test, so no specification of this seed is assumed. -/
def scalarSeed (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | fuel + 1, e =>
      if e = 0 then 1 % n else
        let a := scalarSeed n fuel (e / 16)
        squareBlock4 a n * 17 ^ (e % 16) % n

/-- A four-step block of the norm-one trace recurrence. -/
def traceBlock4 (x n : ℕ) : ℕ :=
  let a := (x * x + n - 2) % n
  let b := (a * a + n - 2) % n
  let c := (b * b + n - 2) % n
  (c * c + n - 2) % n

def traceBlocks4 : ℕ → ℕ → ℕ → ℕ
  | 0, x, n => x % n
  | f + 1, x, n => traceBlocks4 f (traceBlock4 x n) n

def traceFast (k x n : ℕ) : ℕ :=
  P156Compact.traceIter (k % 4) (traceBlocks4 (k / 4) x n) n

def highCheck (k s : ℕ) : Bool :=
  let m := s * 2 ^ k
  let p := 6 * m + 1
  let q := 12 * m - 1
  let r := 12 * m + 1
  let u := 3 * s
  (squareFast k (scalarSeed p 16 u) p == p - 1) &&
    (squareFast (k + 1) (scalarSeed r 16 u) r == r - 1) &&
    (traceFast k (P156Compact.tracePair q (P156Compact.fixedTrace q) 64 u).1 q == 0)

theorem squareBlock4_cast (x n : ℕ) :
    (squareBlock4 x n : ZMod n) = (x : ZMod n) ^ 16 := by
  simp only [squareBlock4, ZMod.natCast_mod, Nat.cast_mul]
  ring

theorem squareBlocks4_cast (f x n : ℕ) :
    (squareBlocks4 f x n : ZMod n) = (x : ZMod n) ^ (2 ^ (4 * f)) := by
  induction f generalizing x with
  | zero => simp [squareBlocks4]
  | succ f ih =>
    rw [squareBlocks4, ih, squareBlock4_cast, ← pow_mul]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
    congr 2
    omega

theorem squareFast_cast (k x n : ℕ) :
    (squareFast k x n : ZMod n) = (x : ZMod n) ^ (2 ^ k) := by
  rw [squareFast, P156Cert.sqIter_cast, squareBlocks4_cast, ← pow_mul, ← pow_add]
  congr 2
  omega

theorem prime_of_squareFast (n k x : ℕ) (hn : 1 < n) (hodd : Odd n)
    (hsize : n < (2 ^ (k + 1)) ^ 2) (hcheck : squareFast k x n = n - 1) :
    n.Prime := by
  apply P156.prime_of_two_power_order n k (x : ZMod n) hn hodd hsize
  rw [← squareFast_cast, hcheck, Nat.cast_sub (by omega : 1 ≤ n)]
  simp

theorem traceBlock4_eq (x n : ℕ) :
    traceBlock4 x n = P156Compact.traceIter 4 x n := by
  simp only [traceBlock4, P156Compact.traceIter, Nat.mod_mod]

open P156Gaussian in
theorem traceBlocks4_cast {n : ℕ} (hn : 2 ≤ n)
    (z : Quad n) (hz : z.norm = 1) (f x : ℕ)
    (hx : (x : ZMod n) = QuadraticAlgebra.trace z) :
    (traceBlocks4 f x n : ZMod n) =
      QuadraticAlgebra.trace (z ^ (2 ^ (4 * f))) := by
  induction f generalizing z x with
  | zero => simpa [traceBlocks4] using hx
  | succ f ih =>
    rw [traceBlocks4]
    have hb : (traceBlock4 x n : ZMod n) = QuadraticAlgebra.trace (z ^ 16) := by
      rw [traceBlock4_eq]
      exact P156Compact.traceIter_cast hn z hz 4 x hx
    rw [ih (z ^ 16) (by rw [map_pow, hz, one_pow]) _ hb, ← pow_mul]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
    congr 3
    omega

open P156Gaussian in
theorem traceFast_cast {n : ℕ} (hn : 2 ≤ n)
    (z : Quad n) (hz : z.norm = 1) (k x : ℕ)
    (hx : (x : ZMod n) = QuadraticAlgebra.trace z) :
    (traceFast k x n : ZMod n) = QuadraticAlgebra.trace (z ^ (2 ^ k)) := by
  rw [traceFast]
  have hb := traceBlocks4_cast hn z hz (k / 4) x hx
  rw [P156Compact.traceIter_cast hn (z ^ (2 ^ (4 * (k / 4))))
    (by rw [map_pow, hz, one_pow]) (k % 4) _ hb, ← pow_mul, ← pow_add]
  congr 3
  omega

open P156Gaussian in
theorem prime_of_traceFast {n bits k u : ℕ} (hn : 3 < n) (hodd : Odd n)
    (hmod : n % 17 = 3) (hu : u < 2 ^ bits)
    (hsize : n < (2 ^ (k + 2) - 1) ^ 2)
    (hcheck : traceFast k
      (P156Compact.tracePair n (P156Compact.fixedTrace n) bits u).1 n = 0) :
    n.Prime := by
  let z := P156Compact.fixedAlpha n
  have hz : z.norm = 1 := P156Compact.fixedAlpha_norm hmod
  have htr := (P156Compact.tracePair_cast (by omega : 2 ≤ n)
    (P156Compact.fixedTrace n) (Nat.le_of_lt (P156Compact.fixedTrace_lt hn))
    z hz (P156Compact.fixedTrace_spec hmod) bits u hu).1
  have hzpow : (z ^ u).norm = 1 := by rw [map_pow, hz, one_pow]
  have ht : QuadraticAlgebra.trace ((z ^ u) ^ (2 ^ k)) = 0 := by
    rw [← traceFast_cast (by omega : 2 ≤ n) (z ^ u) hzpow k _ htr,
      hcheck, Nat.cast_zero]
  have hnorm : ((z ^ u) ^ (2 ^ k)).norm = 1 := by rw [map_pow, hzpow, one_pow]
  have hhalf := P156Compact.square_eq_neg_one_of_trace_zero _ hnorm ht
  apply P156Gaussian.prime_of_norm_one_half_power (by omega : 1 < n) hodd
    hsize (z ^ u) hzpow
  rw [pow_succ, pow_mul]
  exact hhalf

theorem highCheck_sound (k s : ℕ)
    (hm : 5 ≤ s * 2 ^ k) (hu : 3 * s < 2 ^ 64)
    (hmod : (12 * (s * 2 ^ k) - 1) % 17 = 3)
    (hp : 6 * (s * 2 ^ k) + 1 < (2 ^ (k + 1)) ^ 2)
    (hr : 12 * (s * 2 ^ k) + 1 < (2 ^ (k + 2)) ^ 2)
    (hq : 12 * (s * 2 ^ k) - 1 < (2 ^ (k + 2) - 1) ^ 2)
    (hcheck : highCheck k s = true) :
    (6 * (s * 2 ^ k) + 1).Prime ∧
      (12 * (s * 2 ^ k) - 1).Prime ∧
      (12 * (s * 2 ^ k) + 1).Prime := by
  simp only [highCheck, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨hcp, hcr⟩, hcq⟩ := hcheck
  have hpodd : Odd (6 * (s * 2 ^ k) + 1) := ⟨3 * (s * 2 ^ k), by omega⟩
  have hrodd : Odd (12 * (s * 2 ^ k) + 1) := ⟨6 * (s * 2 ^ k), by omega⟩
  have hqodd : Odd (12 * (s * 2 ^ k) - 1) := ⟨6 * (s * 2 ^ k) - 1, by omega⟩
  exact ⟨prime_of_squareFast _ k _ (by omega) hpodd hp hcp,
    prime_of_traceFast (by omega) hqodd hmod hu hq hcq,
    prime_of_squareFast _ (k + 1) _ (by omega) hrodd hr hcr⟩

end P156Packed

namespace P156Packed

/-- A constructor match exposes the natural argument before reusing it. -/
def highForceNat (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem highForceNat_eq (n : ℕ) (f : ℕ → Bool) : highForceNat n f = f n := by
  cases n <;> rfl

end P156Packed

namespace P156Packed

def crtIter : Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | k + 1, x, T, C => crtIter k ((x*x + T - C) % T) T C

def crtBlock4 (x T C : Nat) : Nat :=
  let x1 := (x*x + T - C) % T
  let x2 := (x1*x1 + T - C) % T
  let x3 := (x2*x2 + T - C) % T
  (x3*x3 + T - C) % T

def crtBlocks4 : Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | f + 1, x, T, C => crtBlocks4 f (crtBlock4 x T C) T C

def crtFast (k x T C : Nat) : Nat :=
  crtIter (k % 4) (crtBlocks4 (k / 4) x T C) T C


/-- Projection of a natural remainder to any divisor of its modulus. -/
theorem crt_mod_cast (x T p : ℕ) (hp : p ∣ T) :
    ((x % T : ℕ) : ZMod p) = (x : ZMod p) := by
  let f : ZMod T →+* ZMod p := ZMod.castHom hp (ZMod p)
  have h := congrArg f (ZMod.natCast_mod x T)
  simpa only [map_natCast] using h

/-- The bound is exactly what prevents truncated subtraction in the recurrence. -/
theorem crt_step_cast (x T C p : ℕ) (hC : C ≤ T) (hp : p ∣ T) :
    (((x*x + T - C) % T : ℕ) : ZMod p) = (x : ZMod p)^2 - (C : ZMod p) := by
  rw [crt_mod_cast _ _ _ hp, Nat.cast_sub (by omega : C ≤ x*x + T)]
  have hT : (T : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff T p).2 hp
  simp only [Nat.cast_add, Nat.cast_mul, hT, add_zero, pow_two]

theorem crt_step_square_cast (x T C p : ℕ) (hC : C ≤ T)
    (hpT : p ∣ T) (hpC : p ∣ C) :
    (((x*x + T - C) % T : ℕ) : ZMod p) = (x : ZMod p)^2 := by
  rw [crt_step_cast _ _ _ _ hC hpT,
    (ZMod.natCast_eq_zero_iff C p).2 hpC, sub_zero]

theorem crt_step_trace_cast (x T C q : ℕ) (hC : C ≤ T)
    (hqT : q ∣ T) (hCq : C % q = 2) :
    (((x*x + T - C) % T : ℕ) : ZMod q) = (x : ZMod q)^2 - 2 := by
  have hc : (C : ZMod q) = 2 := by
    simpa using congrArg (fun a : ℕ => (a : ZMod q)) hCq
  rw [crt_step_cast _ _ _ _ hC hqT, hc]

theorem crtIter_cast_square {p T C : ℕ} (hC : C ≤ T)
    (hpT : p ∣ T) (hpC : p ∣ C) (k x : ℕ) :
    (crtIter k x T C : ZMod p) = (x : ZMod p) ^ (2 ^ k) := by
  induction k generalizing x with
  | zero =>
    rw [crtIter, crt_mod_cast _ _ _ hpT]
    simp
  | succ k ih =>
    rw [crtIter, ih, crt_step_square_cast _ _ _ _ hC hpT hpC, ← pow_mul, pow_succ]
    congr 1
    omega

/-- The same integer trajectory projects to the Gaussian trace recurrence. -/
theorem crtIter_cast_traceIter {q T C : ℕ} (hq : 2 ≤ q) (hC : C ≤ T)
    (hqT : q ∣ T) (hCq : C % q = 2) (k x tau : ℕ)
    (hx : (x : ZMod q) = (tau : ZMod q)) :
    (crtIter k x T C : ZMod q) = (P156Compact.traceIter k tau q : ZMod q) := by
  induction k generalizing x tau with
  | zero =>
    rw [crtIter, P156Compact.traceIter, crt_mod_cast _ _ _ hqT, ZMod.natCast_mod]
    exact hx
  | succ k ih =>
    rw [crtIter, P156Compact.traceIter]
    apply ih
    rw [crt_step_trace_cast _ _ _ _ hC hqT hCq,
      P156Compact.trace_step_cast q tau hq, hx]

open P156Gaussian in
theorem crtIter_cast_trace {q T C : ℕ} (hq : 2 ≤ q) (hC : C ≤ T)
    (hqT : q ∣ T) (hCq : C % q = 2)
    (z : Quad q) (hz : z.norm = 1) (k x : ℕ)
    (hx : (x : ZMod q) = QuadraticAlgebra.trace z) :
    (crtIter k x T C : ZMod q) = QuadraticAlgebra.trace (z ^ (2 ^ k)) := by
  rw [crtIter_cast_traceIter hq hC hqT hCq k x x rfl]
  exact P156Compact.traceIter_cast hq z hz k x hx

theorem crtBlock4_eq (x T C : ℕ) : crtBlock4 x T C = crtIter 4 x T C := by
  simp only [crtBlock4, crtIter, Nat.mod_mod]

theorem crtBlocks4_cast_square {p T C : ℕ} (hC : C ≤ T)
    (hpT : p ∣ T) (hpC : p ∣ C) (f x : ℕ) :
    (crtBlocks4 f x T C : ZMod p) = (x : ZMod p) ^ (2 ^ (4*f)) := by
  induction f generalizing x with
  | zero =>
    rw [crtBlocks4, crt_mod_cast _ _ _ hpT]
    simp
  | succ f ih =>
    rw [crtBlocks4, ih, crtBlock4_eq,
      crtIter_cast_square hC hpT hpC, ← pow_mul, ← pow_add]
    congr 2
    omega

theorem crtFast_cast_square {p T C : ℕ} (hC : C ≤ T)
    (hpT : p ∣ T) (hpC : p ∣ C) (k x : ℕ) :
    (crtFast k x T C : ZMod p) = (x : ZMod p) ^ (2 ^ k) := by
  rw [crtFast, crtIter_cast_square hC hpT hpC,
    crtBlocks4_cast_square hC hpT hpC, ← pow_mul, ← pow_add]
  congr 2
  omega

open P156Gaussian in
theorem crtBlocks4_cast_trace {q T C : ℕ} (hq : 2 ≤ q) (hC : C ≤ T)
    (hqT : q ∣ T) (hCq : C % q = 2)
    (z : Quad q) (hz : z.norm = 1) (f x : ℕ)
    (hx : (x : ZMod q) = QuadraticAlgebra.trace z) :
    (crtBlocks4 f x T C : ZMod q) =
      QuadraticAlgebra.trace (z ^ (2 ^ (4*f))) := by
  induction f generalizing z x with
  | zero =>
    rw [crtBlocks4, crt_mod_cast _ _ _ hqT]
    simpa using hx
  | succ f ih =>
    rw [crtBlocks4]
    have hb : (crtBlock4 x T C : ZMod q) = QuadraticAlgebra.trace (z ^ 16) := by
      rw [crtBlock4_eq]
      exact crtIter_cast_trace hq hC hqT hCq z hz 4 x hx
    rw [ih (z ^ 16) (by rw [map_pow, hz, one_pow]) _ hb, ← pow_mul]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
    congr 3
    omega

open P156Gaussian in
theorem crtFast_cast_trace {q T C : ℕ} (hq : 2 ≤ q) (hC : C ≤ T)
    (hqT : q ∣ T) (hCq : C % q = 2)
    (z : Quad q) (hz : z.norm = 1) (k x : ℕ)
    (hx : (x : ZMod q) = QuadraticAlgebra.trace z) :
    (crtFast k x T C : ZMod q) = QuadraticAlgebra.trace (z ^ (2 ^ k)) := by
  rw [crtFast]
  have hb := crtBlocks4_cast_trace hq hC hqT hCq z hz (k/4) x hx
  rw [crtIter_cast_trace hq hC hqT hCq (z ^ (2 ^ (4*(k/4))))
    (by rw [map_pow, hz, one_pow]) (k%4) _ hb, ← pow_mul, ← pow_add]
  congr 3
  omega

theorem prime_of_crtFast_mod (p T C k x : ℕ) (hC : C ≤ T)
    (hpT : p ∣ T) (hpC : p ∣ C)
    (hp : 1 < p) (hodd : Odd p) (hsize : p < (2 ^ (k+1)) ^ 2)
    (hcheck : crtFast k x T C % p = p-1) : p.Prime := by
  apply P156.prime_of_two_power_order p k (x : ZMod p) hp hodd hsize
  rw [← crtFast_cast_square hC hpT hpC]
  have h := congrArg (fun t : ℕ => (t : ZMod p)) hcheck
  simpa only [ZMod.natCast_mod, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one, ZMod.natCast_self, zero_sub] using h

theorem prime_of_crtFast_mod_square (p T C k x : ℕ) (hC : C ≤ T)
    (hpT : p ∣ T) (hpC : p ∣ C)
    (hp : 1 < p) (hodd : Odd p) (hsize : p < (2 ^ (k+2)) ^ 2)
    (hcheck : (crtFast k x T C * crtFast k x T C) % p = p-1) : p.Prime := by
  apply P156.prime_of_two_power_order p (k+1) (x : ZMod p) hp hodd hsize
  rw [pow_succ, pow_mul, ← crtFast_cast_square hC hpT hpC]
  have h := congrArg (fun t : ℕ => (t : ZMod p)) hcheck
  simpa only [ZMod.natCast_mod, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,
    ZMod.natCast_self, zero_sub, Nat.cast_mul, pow_two] using h

open P156Gaussian in
theorem prime_of_crtFast_trace {n T C bits k u x : ℕ}
    (hn : 3 < n) (hodd : Odd n) (hmod : n % 17 = 3) (hu : u < 2 ^ bits)
    (hsize : n < (2 ^ (k+2)-1) ^ 2)
    (hC : C ≤ T) (hnT : n ∣ T) (hCn : C % n = 2)
    (hseed : x % n = (P156Compact.tracePair n (P156Compact.fixedTrace n) bits u).1)
    (hcheck : crtFast k x T C % n = 0) : n.Prime := by
  let z := P156Compact.fixedAlpha n
  have hz : z.norm = 1 := P156Compact.fixedAlpha_norm hmod
  have htr := (P156Compact.tracePair_cast (by omega : 2 ≤ n)
    (P156Compact.fixedTrace n) (Nat.le_of_lt (P156Compact.fixedTrace_lt hn))
    z hz (P156Compact.fixedTrace_spec hmod) bits u hu).1
  have hseed_cast : (x : ZMod n) =
      ((P156Compact.tracePair n (P156Compact.fixedTrace n) bits u).1 : ZMod n) := by
    simpa only [ZMod.natCast_mod] using
      congrArg (fun t : ℕ => (t : ZMod n)) hseed
  have hx : (x : ZMod n) = QuadraticAlgebra.trace (z ^ u) := hseed_cast.trans htr
  have hzpow : (z ^ u).norm = 1 := by rw [map_pow, hz, one_pow]
  have hc : (crtFast k x T C : ZMod n) = 0 := by
    simpa only [ZMod.natCast_mod, Nat.cast_zero] using
      congrArg (fun t : ℕ => (t : ZMod n)) hcheck
  have ht : QuadraticAlgebra.trace ((z ^ u) ^ (2 ^ k)) = 0 := by
    rw [← crtFast_cast_trace (by omega : 2 ≤ n) hC hnT hCn (z ^ u) hzpow k x hx]
    exact hc
  have hnorm : ((z ^ u) ^ (2 ^ k)).norm = 1 := by rw [map_pow, hzpow, one_pow]
  have hhalf := P156Compact.square_eq_neg_one_of_trace_zero _ hnorm ht
  apply P156Gaussian.prime_of_norm_one_half_power (by omega : 1 < n) hodd
    hsize (z ^ u) hzpow
  rw [pow_succ, pow_mul]
  exact hhalf

end P156Packed

namespace P156Packed

def crtAddIter : Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | k + 1, x, T, D => crtAddIter k ((x*x + D) % T) T D

def crtAddBlock4 (x T D : Nat) : Nat :=
  let x1 := (x*x + D) % T
  let x2 := (x1*x1 + D) % T
  let x3 := (x2*x2 + D) % T
  (x3*x3 + D) % T

def crtAddBlocks4 : Nat → Nat → Nat → Nat → Nat
  | 0, x, T, _ => x % T
  | f + 1, x, T, D => crtAddBlocks4 f (crtAddBlock4 x T D) T D

def crtAddFast (k x T D : Nat) : Nat :=
  crtAddIter (k % 4) (crtAddBlocks4 (k / 4) x T D) T D



theorem crtAddIter_eq {T C : ℕ} (hC : C ≤ T) (k x : ℕ) :
    crtAddIter k x T (T-C) = crtIter k x T C := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [crtAddIter, crtIter, ih, Nat.add_sub_assoc hC]

theorem crtAddBlock4_eq {T C : ℕ} (hC : C ≤ T) (x : ℕ) :
    crtAddBlock4 x T (T-C) = crtBlock4 x T C := by
  simp only [crtAddBlock4, crtBlock4, Nat.add_sub_assoc hC]

theorem crtAddBlocks4_eq {T C : ℕ} (hC : C ≤ T) (f x : ℕ) :
    crtAddBlocks4 f x T (T-C) = crtBlocks4 f x T C := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    simp only [crtAddBlocks4, crtBlocks4, ih, crtAddBlock4_eq hC]

theorem crtAddFast_eq {T C : ℕ} (hC : C ≤ T) (k x : ℕ) :
    crtAddFast k x T (T-C) = crtFast k x T C := by
  simp only [crtAddFast, crtFast, crtAddIter_eq hC, crtAddBlocks4_eq hC]

end P156Packed

namespace P156Packed

def highCheckCRT (k s : Nat) : Bool :=
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (P156Compact.tracePair q (P156Compact.fixedTrace q) 64 u).1
  let alpha := scalarSeed A 16 u
  highForceNat (alpha + A*((tau+q-alpha%q)*(4*m)%q)) fun x0 =>
    decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
      highForceNat (crtFast k x0 T C) fun x =>
        (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0)

def highCheckCRTAdd (k s : Nat) : Bool :=
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (P156Compact.tracePair q (P156Compact.fixedTrace q) 64 u).1
  let alpha := scalarSeed A 16 u
  highForceNat T fun T => highForceNat C fun C =>
    highForceNat (T-C) fun D =>
      highForceNat (alpha + A*((tau+q-alpha%q)*(4*m)%q)) fun x0 =>
        decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
          highForceNat (crtAddFast k x0 T D) fun x =>
            (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0)


theorem highCheckCRT_sound (k s : ℕ)
    (hm : 5 ≤ s * 2 ^ k) (hu : 3 * s < 2 ^ 64)
    (hmod : (12 * (s * 2 ^ k) - 1) % 17 = 3)
    (hp : 6 * (s * 2 ^ k) + 1 < (2 ^ (k + 1)) ^ 2)
    (hr : 12 * (s * 2 ^ k) + 1 < (2 ^ (k + 2)) ^ 2)
    (hq : 12 * (s * 2 ^ k) - 1 < (2 ^ (k + 2) - 1) ^ 2)
    (hcheck : highCheckCRT k s = true) :
    (6 * (s * 2 ^ k) + 1).Prime ∧
      (12 * (s * 2 ^ k) - 1).Prime ∧
      (12 * (s * 2 ^ k) + 1).Prime := by
  let m := s*2^k
  let p := 6*m+1
  let q := 12*m-1
  let r := 12*m+1
  let u := 3*s
  let A := p*r
  let T := A*q
  let C := 8*m*A
  let tau := (P156Compact.tracePair q (P156Compact.fixedTrace q) 64 u).1
  let alpha := scalarSeed A 16 u
  let x0 := alpha + A*((tau+q-alpha%q)*(4*m)%q)
  change highForceNat x0 (fun x0 =>
    decide (C ≤ T) && (C%q == 2) && (x0%q == tau) &&
      highForceNat (crtFast k x0 T C) (fun x =>
        (x%p == p-1) && ((x*x)%r == r-1) && (x%q == 0))) = true at hcheck
  simp only [highForceNat_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
  obtain ⟨⟨⟨hC, hCq⟩, hseed⟩, ⟨⟨hcp, hcr⟩, hcq⟩⟩ := hcheck
  have hm' : 5 ≤ m := hm
  have hpodd : Odd p := ⟨3*m, by dsimp [p]; omega⟩
  have hrodd : Odd r := ⟨6*m, by dsimp [r]; omega⟩
  have hqodd : Odd q := ⟨6*m-1, by dsimp [q]; omega⟩
  have hpT : p ∣ T := ⟨r*q, by dsimp [T, A]; ring⟩
  have hpC : p ∣ C := ⟨8*m*r, by dsimp [C, A]; ring⟩
  have hrT : r ∣ T := ⟨p*q, by dsimp [T, A]; ring⟩
  have hrC : r ∣ C := ⟨8*m*p, by dsimp [C, A]; ring⟩
  have hqT : q ∣ T := ⟨A, by dsimp [T]; ring⟩
  exact ⟨prime_of_crtFast_mod p T C k x0 hC hpT hpC
      (by dsimp [p]; omega) hpodd hp hcp,
    prime_of_crtFast_trace (n := q) (T := T) (C := C) (bits := 64)
      (k := k) (u := u) (x := x0)
      (by dsimp [q]; omega) hqodd hmod hu hq hC hqT hCq hseed hcq,
    prime_of_crtFast_mod_square r T C k x0 hC hrT hrC
      (by dsimp [r]; omega) hrodd hr hcr⟩

theorem highCheckCRTAdd_sound (k s : ℕ)
    (hm : 5 ≤ s * 2 ^ k) (hu : 3 * s < 2 ^ 64)
    (hmod : (12 * (s * 2 ^ k) - 1) % 17 = 3)
    (hp : 6 * (s * 2 ^ k) + 1 < (2 ^ (k + 1)) ^ 2)
    (hr : 12 * (s * 2 ^ k) + 1 < (2 ^ (k + 2)) ^ 2)
    (hq : 12 * (s * 2 ^ k) - 1 < (2 ^ (k + 2) - 1) ^ 2)
    (hcheck : highCheckCRTAdd k s = true) :
    (6 * (s * 2 ^ k) + 1).Prime ∧
      (12 * (s * 2 ^ k) - 1).Prime ∧
      (12 * (s * 2 ^ k) + 1).Prime := by
  apply highCheckCRT_sound k s hm hu hmod hp hr hq
  have hC : 8*(s*2^k)*((6*(s*2^k)+1)*(12*(s*2^k)+1)) ≤
      ((6*(s*2^k)+1)*(12*(s*2^k)+1))*(12*(s*2^k)-1) := by
    have h := hcheck
    simp only [highCheckCRTAdd, highForceNat_eq, Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.1
  simpa only [highCheckCRTAdd, highCheckCRT, highForceNat_eq, crtAddFast_eq hC] using hcheck

end P156Packed

namespace P156Packed

def highLower (k s : ℕ) : ℕ :=
  let m := s * 2 ^ k
  96 * m ^ 2 - 2 * m

def highUpper (k s : ℕ) : ℕ :=
  let m := s * 2 ^ k
  108 * m ^ 2 + 3 * m - 2

/-- Every numerical side condition needed by the three primality criteria. -/
def highValid (k s : ℕ) : Bool :=
  let m := s * 2 ^ k
  decide (5 ≤ m ∧ 3 * s < 2 ^ 64 ∧
    (12 * m - 1) % 17 = 3 ∧
    6 * m + 1 < (2 ^ (k + 1)) ^ 2 ∧
    12 * m + 1 < (2 ^ (k + 2)) ^ 2 ∧
    12 * m - 1 < (2 ^ (k + 2) - 1) ^ 2) && highCheckCRTAdd k s

def highTarget (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n ≤ 5 * p ^ 2 ∧ p ^ 2 ∣ n.centralBinom

theorem highValid_target (k s n : ℕ) (h : highValid k s = true)
    (hlo : highLower k s ≤ n) (hhi : n ≤ highUpper k s) : highTarget n := by
  simp only [highValid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hu, hmod, hp, hr, hq⟩, hc⟩ := h
  obtain ⟨hpp, hqp, hrp⟩ := highCheckCRTAdd_sound k s hm hu hmod hp hr hq hc
  exact P156.prime_triplet_interval (s * 2 ^ k) n hm hpp hqp hrp hlo hhi

/-- The packed offset format is little-endian with30 bits per field. -/
def highField (packed : ℕ) : ℕ := packed &&& 1073741823

def highTail (packed : ℕ) : ℕ := packed >>> 30

/-- A block checks every triple and covers from `lo` through its last interval.
The state and its transition are completely explicit inputs; they contain the
small schedule parameters rather than800-bit endpoints. -/
def highBlockCheck {σ : Type} (next : σ → σ) (params : σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => true
  | state, count + 1, packed, lo =>
      let a := params state (highField packed)
      highValid a.1 a.2 && decide (highLower a.1 a.2 ≤ lo) &&
        decide (lo ≤ highUpper a.1 a.2) &&
        highBlockCheck next params (next state) count (highTail packed)
          (highUpper a.1 a.2 + 1)

/-- The first integer after the last interval; no endpoint literal is stored. -/
def highBlockEnd {σ : Type} (next : σ → σ) (params : σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → ℕ
  | _, 0, _, lo => lo
  | state, count + 1, packed, _ =>
      let a := params state (highField packed)
      highBlockEnd next params (next state) count (highTail packed)
        (highUpper a.1 a.2 + 1)

theorem highBlockCheck_sound {σ : Type}
    (next : σ → σ) (params : σ → ℕ → ℕ × ℕ)
    (state : σ) (count packed lo : ℕ)
    (h : highBlockCheck next params state count packed lo = true) :
    ∀ n : ℕ, lo ≤ n → n < highBlockEnd next params state count packed lo →
      highTarget n := by
  induction count generalizing state packed lo with
  | zero =>
    intro n hlo hhi
    simp only [highBlockEnd] at hhi
    omega
  | succ count ih =>
    simp only [highBlockCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hv, hl⟩, hu⟩, ht⟩ := h
    intro n hlo hhi
    by_cases hn : n ≤ highUpper (params state (highField packed)).1
        (params state (highField packed)).2
    · exact highValid_target _ _ n hv (hl.trans hlo) hn
    · apply ih (next state) (highTail packed)
        (highUpper (params state (highField packed)).1
          (params state (highField packed)).2 + 1) ht n (by omega)
      exact hhi

def highBlockStart {σ : Type} (params : σ → ℕ → ℕ × ℕ)
    (state : σ) (packed : ℕ) : ℕ :=
  let a := params state (highField packed)
  highLower a.1 a.2

/-- Each proof-carrying block needs only a small state, count, packed offsets,
and a single kernel-checked Boolean certificate. -/
structure HighBlock (σ : Type) (next : σ → σ) (params : σ → ℕ → ℕ × ℕ) where
  state : σ
  count : ℕ
  packed : ℕ
  checked : highBlockCheck next params state count packed
    (highBlockStart params state packed) = true

def highBlockMake {σ : Type} {next : σ → σ} {params : σ → ℕ → ℕ × ℕ}
    (state : σ) (count packed : ℕ)
    (checked : highBlockCheck next params state count packed
      (highBlockStart params state packed) = true) : HighBlock σ next params :=
  ⟨state, count, packed, checked⟩

def HighBlock.lower {σ : Type} {next : σ → σ} {params : σ → ℕ → ℕ × ℕ}
    (b : HighBlock σ next params) : ℕ := highBlockStart params b.state b.packed

def HighBlock.finish {σ : Type} {next : σ → σ} {params : σ → ℕ → ℕ × ℕ}
    (b : HighBlock σ next params) : ℕ :=
  highBlockEnd next params b.state b.count b.packed b.lower

theorem HighBlock.covers {σ : Type} {next : σ → σ}
    {params : σ → ℕ → ℕ × ℕ} (b : HighBlock σ next params)
    (n : ℕ) (hlo : b.lower ≤ n) (hhi : n < b.finish) : highTarget n :=
  highBlockCheck_sound next params b.state b.count b.packed b.lower b.checked n hlo hhi

/-- Only the junctions between already-proved blocks remain numerical checks. -/
def highChainCheck {σ : Type} {next : σ → σ} {params : σ → ℕ → ℕ × ℕ} :
    List (HighBlock σ next params) → ℕ → Bool
  | [], _ => true
  | b :: bs, lo => decide (b.lower ≤ lo) && highChainCheck bs b.finish

def highChainEnd {σ : Type} {next : σ → σ} {params : σ → ℕ → ℕ × ℕ} :
    List (HighBlock σ next params) → ℕ → ℕ
  | [], lo => lo
  | b :: bs, _ => highChainEnd bs b.finish

theorem highChainCheck_sound {σ : Type} {next : σ → σ}
    {params : σ → ℕ → ℕ × ℕ} (bs : List (HighBlock σ next params))
    (lo : ℕ) (h : highChainCheck bs lo = true) :
    ∀ n : ℕ, lo ≤ n → n < highChainEnd bs lo → highTarget n := by
  induction bs generalizing lo with
  | nil =>
    intro n hlo hhi
    simp only [highChainEnd] at hhi
    omega
  | cons b bs ih =>
    simp only [highChainCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n hlo hhi
    by_cases hn : n < b.finish
    · exact b.covers n (h.1.trans hlo) hn
    · exact ih b.finish h.2 n (by omega) hhi

end P156Packed

namespace P156Packed

/-- Normalize both parameters from the packed schedule before the expensive
certificate and before reusing them in the interval endpoints. -/
def highBlockCheckForcedParams {σ : Type}
    (next : σ → σ) (params : σ → ℕ → ℕ × ℕ) :
    σ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => true
  | state, count + 1, packed, lo =>
      let a := params state (highField packed)
      highForceNat a.1 fun k => highForceNat a.2 fun s =>
        highValid k s && decide (highLower k s ≤ lo) &&
          decide (lo ≤ highUpper k s) &&
          highBlockCheckForcedParams next params (next state) count (highTail packed)
            (highUpper k s + 1)

theorem highBlockCheckForcedParams_eq {σ : Type}
    (next : σ → σ) (params : σ → ℕ → ℕ × ℕ)
    (state : σ) (count packed lo : ℕ) :
    highBlockCheckForcedParams next params state count packed lo =
      highBlockCheck next params state count packed lo := by
  induction count generalizing state packed lo with
  | zero => rfl
  | succ count ih =>
      simp only [highBlockCheckForcedParams, highForceNat_eq, highBlockCheck, ih]

/-- The equality bridge keeps the previously proved block and chain API. -/
def highBlockForcedMake {σ : Type}
    {next : σ → σ} {params : σ → ℕ → ℕ × ℕ}
    (state : σ) (count packed : ℕ)
    (checked : highBlockCheckForcedParams next params state count packed
      (highBlockStart params state packed) = true) : HighBlock σ next params :=
  highBlockMake state count packed
    (by simpa only [highBlockCheckForcedParams_eq] using checked)

end P156Packed

namespace P156Packed

abbrev HighState := ℕ × ℕ

private def highScheduleGet (packed width index : ℕ) : ℕ :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def highScheduleParams (state : HighState) (d : ℕ) : ℕ × ℕ :=
  let a := if state.1 = 0 then
    let b := 65 + state.2 / 12
    let k := max (b - 56) ((b + 2) / 2)
    let c := highScheduleGet 0xf1a1bf208fb5d13f965febfc885a827aab703428a29837f47d66a1e71f00000 21 (state.2 % 12)
    (k, c * 2 ^ (b - 21 - k))
  else state
  let c := highScheduleGet 0xe9feb2ec77 5 (a.1 % 8)
  (a.1, a.2 + ((c + 34 - a.2 % 34) % 34) + 34 * d)

def highScheduleNext (state : HighState) : HighState :=
  if state.1 = 0 then
    if state.2 = 575 then (57, 2 ^ 55) else (0, state.2 + 1)
  else
    let v := 21213 * state.2 / 20000
    if v < 2 ^ 56 then (state.1, v) else (state.1 + 1, v / 2)

end P156Packed

namespace P156Packed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
def highFullBlocks : List (HighBlock HighState highScheduleNext highScheduleParams) :=
  [highBlockForcedMake (0, 0) 32 0xc0500000e080000aa64000097c000072500002ab000000c54000087a00002390000048e000015a000017410000510800024cf000006c00001d5c000002dc00015d000000524000212e000023500000141000022000000b98000053d400026c80000b6c00000fe100000600000157c000030ac00003da (by decide +kernel),
   highBlockForcedMake (0, 32) 32 0x58400000676000052600002414000017940000d14000011100000f57000014ec000054b000056ec0003b87000042700000e9f000081b4000175a000002300003008000000ac0000d6f00004d040003460000068840000e09000096ac000245100006da8000108800006ab40000cd0000007b0000103a (by decide +kernel),
   highBlockForcedMake (0, 64) 32 0x132640004933000030d80006d9d000029280002de70000631c0001d4100000af40000bef00006a3400012a0000008a00001a15000002e4000135b000007f000014b900003704000067500001e1400011d30000988c0003c8c00008150000392f0001b8c0000040e000052180003d9a0000cde80000416 (by decide +kernel),
   highBlockForcedMake (0, 96) 32 0x64200003ec8000078a800032470000005400015030000c14800009a700003e6000007ab0000131800016c30000a23c00004a800003f5c000379300000c9c00089dc000137640004cf10000145400000a30000503800011b500003f940000402000023600000065000031b400011cb000087d40000a47 (by decide +kernel),
   highBlockForcedMake (0, 128) 32 0x90400017aa00004a34000093e000035c40002449000013ec000525d00005d70000020200007b9000019810000a1380002f67000079b40001f480000dfb0000757e000056cc00007f90000031c00001060000b0d800059ef0000c5100001e43000071180000fa900002df00002afd0000861800002cd (by decide +kernel),
   highBlockForcedMake (0, 160) 32 0x2fc8000022a000037380000bc2000046f40000b9a00001a64000540c000160d0000137f00004bf000025e00000b5c000016c700001fb0000367b000039280001344000082600004c5b0000a08c00002b5000007840002eaf000061680000c6b00010a600002c5100003d8000016500000609c0000202 (by decide +kernel),
   highBlockForcedMake (0, 192) 32 0x848c000106600004b3c000163e0000aecc0002573000154c000003a70000200c000412a000035f80002d59000040240002fb40000219c000366500015b6000004c300001384000080c0000c47c00099f500000b3c00011b00000eb6400006e0000002840000523000061380000ea3000056cc0001b0c (by decide +kernel),
   highBlockForcedMake (0, 224) 32 0x1e700001f030000bdc80004745000094100001d0e00018a2c000048800000c880000283000097380002b8000005d980001005000040f00005c260001c8f40002d3800000fac00014bf00005ee8000034d0000bb84000057300003e34000213300000f8c000008400001e100001634000022a00007a2f (by decide +kernel),
   highBlockForcedMake (0, 256) 32 0x8d80000a9190000865800020400001a1340001a610001257c000262e0000016c0005aad0002704c00104fd00010b10000c9230001bcb40009a5b0000bb1800026d50000b7240005ab70001001c0003efb000009700007248000005bc0002ccd000080b800026a9000025040002a8600003d60000287f (by decide +kernel),
   highBlockForcedMake (0, 288) 32 0x95800001a570003fbe00000a4100003dc0000104a0002d0b40001c2b0000e5e000027eb0001d608000d4690000627800012d20000dca0000684e0000c3440005efd0001bbe40004472000189b0000209700002324000b91200003618000048e00003e7000027fc0000e6980000cbe0000d3540003f14 (by decide +kernel),
   highBlockForcedMake (0, 320) 32 0xb5c00008d1b00002a2c0007c3500017eb8000273e000145f0000140500009be400007fc00002d14000550900001684000118d00002390000496c000198180000e1800006948000062000002ff40002fed0001be2c00010500002268800017bb00017de400003ec0000fb4400024e50000e7840001cb7 (by decide +kernel),
   highBlockForcedMake (0, 352) 32 0x1129400019e30002b81400030be000036dc000893a00021530000824e000168b4000072c000093ec000a3f0000022040001a1a0001ad08000062400005ba0000046300007e640002bb700007b5800069ad000197440007d8c0000ebc40001dab0000cb900004d220000f518000612800004f94000049b (by decide +kernel),
   highBlockForcedMake (0, 384) 32 0x16b680005a0300021c38000099b000112e0000025500021bbc00082f10000520c000605a0000ec6400008c30000f7800002e2500009a50000130100001d080001fbc00003a180004be100043c24000075600002ea80000fff00001a2000003f200029e0c00043fd00006384000155400000398000097d (by decide +kernel),
   highBlockForcedMake (0, 416) 32 0x1e170000130000008d580002ebe0000a3d000085fa0000527400024ec0001bef00008d1800001bac000092d0000c67800092320000dec00006ca200014a2800083fd00013a0000015820001d2dc0007e770003040c000371700006088000036a000070c800088b000000db8000680b0001d7ac00016ec (by decide +kernel),
   highBlockForcedMake (0, 448) 32 0x56640001a3d0001a470000c4b90000b7d000016180001c084000047d000035600005d1400004040000bccd0001fba0000061a00001248000820b000026bc000a6c300025ee400006570000532000035a40000a38000082880001c00000004910000e3f00004c6b0000030800025e4000195c00002793 (by decide +kernel),
   highBlockForcedMake (0, 480) 32 0x16040005bc0000173c00000a2800017394000562b000230b800000510000ee280001c000000cbf400014ca0001c5cc00028520000b078000006b00003eb00009c6000003ce800007230000b3d0000c286000008440006d3e00017a6c0000010000098f400014ee00015b000000b2700009a800003924 (by decide +kernel),
   highBlockForcedMake (0, 512) 32 0x309d80003b3b00008800000505700001848000364b000071ac0000f5f000074180001cea00005f5c0002fb100005fb80006cf20002c6e00002d4c000038740006b47000056e00000e5200008e5400111ce0000dd600000f30000160c4000cde60001326c0001538000063000002ed6000011f000135c5 (by decide +kernel),
   highBlockForcedMake (0, 544) 32 0xc0f0000090a000177b00007952000054b40001a8b000026b000015570000006400099f300010020000e7b90000956800071ef0000042000016d7000000d4000057b000000600008ec800012fac00001850001033c0004a2400009b640004d4e00058bbc000128f0000d0d4000437900028b500001301 (by decide +kernel),
   highBlockForcedMake (57, 36028797018963968) 32 0x6e0c0010b8000009a7c0012c6d0000161c001277e000067ec00027ba0003b1240000e510000cacc0004c70000040f000038dd0002a2800004a6b0000307c000db4200003714000d4ce00024354000662700011728000784c0001e6000001b530002614c000073600026ef40003a9c00015af4000178f (by decide +kernel),
   highBlockForcedMake (59, 59278451705918794) 32 0xe19800340750001892c00043d900006dc40004ad90000c47800000a100006e88000737e0003e058000de7f00001de40005dd700017a68001803d00014408000e4e90001845c000a82000000e6c000270300003398000d436000075a8000a1af0001ec340010a5e00029fec000204b0000dddc0000cfc (by decide +kernel),
   highBlockForcedMake (62, 48765642033528993) 32 0x3e4000cfa10003a044000857000007424000afc200004704000aa970000632c000a7180000443c001093c0000ed0400043a3000198280007ea2000011c000097f40002ef94000e134000068a000021b900015ef80007d3200021250001702c000208800003eca0000e9c40001b8800023f640004765 (by decide +kernel),
   highBlockForcedMake (65, 40117239477508894) 32 0x1d9c800057200003343c000b355000013e400097ef0000f3dc0004ae3000398b8000131700005ba800024cb0002b494000927000005b40000542a0003428800043570000ea88000d5d400003a9c000298500001dc80002cde0001642400013a90000496c000194f0002a27c0013f3e000214fc0028fd3 (by decide +kernel),
   highBlockForcedMake (67, 66005196945392583) 32 0xd85c0006ebb00009a64001a2c8000139f400026f500014364000dabc00018df00002ac9000366f8000507300003cf400045e60004b48c0009eff0000a7b00008c3300012d180000b7b00004e7c00063cc000163640005e5d0006cf840000db9000324d0000310e000047a0000b4cd0000aab4000062d (by decide +kernel),
   highBlockForcedMake (70, 54299424393876487) 32 0x6b84000753e0005409c000108e0000391c00105430000d23000203cc00078d24000605200042fa40000b9f0007024c00045930000fe54000932f00033fa8000101d00017af80019f2000016448000a4ce000042fc000ad7d00011508000729000066208000927f000232200004ab1000268fc0018ec9 (by decide +kernel),
   highBlockForcedMake (73, 44669626422683079) 32 0x33b7400025dc000187b4000c43a0001bca8000d4a800021878000a5e0000069e80003556000768a000046fc00017a1c0019b18000021380001e2d00006d180012c370000f9f400003120005da0c000751500005670001e452000288c400044970000f1440007ade00010f5c0002e0300017208000653e (by decide +kernel),
   highBlockForcedMake (76, 36747636775447862) 32 0x3c60800026ab0002d068001d15c00009e8400028de0000afb80000e3900007ef40001b0e000069ac001664b00018f8c000c55600025fcc00080df00088aac00112c6000307a40008761000174a800055a60003016c00067a200085e20000486400015c24000714700064804000a53500023a200024318 (by decide +kernel),
   highBlockForcedMake (78, 60461164183568160) 32 0xe070000f20700002d50000118e0000942c00025ca0001914800052ce00008ea400089e0000058ac000957e00008ea8001785000005ea0000684000077c54000b5a40001f7d0000c7d30004f9500002a8a00080e8c0001e630007515c00041220001848c0007f5d000369d4000440a0002273800023da (by decide +kernel),
   highBlockForcedMake (81, 49738604917238700) 32 0x7c38000016ad000036c400149d000082898000775c0001973c00023980001c95000014bf00040300000120f0000d3a00004fed00012dec00109330001ff0c00094b50001a854001e4cf0000518c000f50f000032d4000427500006e5000129be00071ff000057110003304c00055f40000e028000c71a (by decide +kernel),
   highBlockForcedMake (84, 40917651066095650) 32 0x3cfc0007e1f0000141800010a70006bd8000076b400005d0c000a20a000367f8000b7b600007dd0000eabd000227f8000705c00000ea400048ea000381e800002bc0002eea800192690000ef700005de7000686a0000701e0001a2000002cdb00028830001adef00048808000421a00001e200026401 (by decide +kernel),
   highBlockForcedMake (86, 67322120174162166) 32 0xd6580002db5000065200003976000493d00005fcd0000d4c400013de0003ecc400049eb000023a4000c19b00026d980005cab0009845400257b30004f868000ca1d0000c3c0002335800057b3c00004d300007cb4001927f0004416400077ec0001afa00000dc2000291b4000be1100009c9c000b8d2 (by decide +kernel),
   highBlockForcedMake (89, 55382796258553650) 32 0x143080024b170004375c000a8a7000290ec0020e5a0005459800092f6000317900004b1400011b180004ea800062cb8000a1a900036e2c000171c0003c3500006210000328c800073f6000070b000170150002cc180002ab500052798000153e00012b3000089880000115c00069af0003479c0007860 (by decide +kernel),
   highBlockForcedMake (92, 45560866376184904) 32 0x34a0c0033b3800012268002dddc000693500002ab100014150000022100025d2c002056a00003ee4000f2a00008ac380001114000147a000002e20006a064001ed7d00091f3800180b2000248f40008f470001b4440006b35000c630c00005ae0003544c000d9900005888c0003f3a000613dc0001dd1 (by decide +kernel),
   highBlockForcedMake (95, 37480818687048117) 32 0xb6b98000427e0003b61000624990003c0480012818000313e0000d64b000217d80014bae000a4a000007cf500051d1000058e80000d4040007b4f0004aaf80008e5e000717a00003dd70003bb2c0005fa9000b0b780002f290009b96000074e80000da0400048b20004566c00055ce0002f5c4002205d (by decide +kernel),
   highBlockForcedMake (97, 61667473917295117) 32 0xda664000aa35000cced0000b9b100012178000f2ed000050cc0000a27000007880050a580003506400256bc00028440000a342000890c4000fb4b00056fc000206d6000ef730001db36000321c0000c96c000ba614001697f000442c8000cbf10003d2b000027a40000c5ac0008e560000b618001763f (by decide +kernel),
   highBlockForcedMake (100, 50730980172724948) 32 0x4f89400020020000ede80001b340000e008000494f0000e19c0002d7b00025c1c000a0900001f700000205f0000da84000bc34000022440024755000483a40002c420003c234000109c0006f6d80000b72000243b400022e900081688001a0fd00024e6c0001e2d0000aa50000281e000cc2200021446 (by decide +kernel),
   highBlockForcedMake (103, 41734032315593470) 32 0x1165000013db00007160000e2e400011b7c0014f050004dfcc000a6380001bf100006242000ce224000154000005b5800288b90003d7700009b5800014c94000a3e40001fef00003ab0000876fc0011c86000f3048002292100045c58000146d0001ba88001216a0008295c0017173000353540002b18 (by decide +kernel),
   highBlockForcedMake (105, 68665318406578910) 32 0x6b7500025c430000c49c00328cb000169ac00099d100035df0001c574000575dc001104300010ac40009e740003c9a80001deb0002c4d8000276b000c61280007f1a000c6b8000135300008a8c4000a598000103f800218490004d9ec000cb4b000215a800026cd00036dd800063380004b0380006807 (by decide +kernel),
   highBlockForcedMake (108, 56487783354152230) 32 0x1583c00012890002588800089e2000221a800283a10004d328002c41c0004291000082a20000e9b8000a18c0008d5200023f2200039114001d9b900030dc8000caa4000008200007f4f000625e40005d0e00008658002430c0004e18c0001a8c000105b400023f2000236900004f0c000340d800015a2 (by decide +kernel),
   highBlockForcedMake (111, 46469888180987696) 32 0x1133fc001270b0001fed0002444600006990005e12f0006ccb40013b44000532180017b960003956c000f80000086530001ce6f0010717000146810001c90c0006b7e00080cf8000f82b000e4cac0007139000830d0002df93000ef97c0012a5b0001760c00068ba000133740028ecd000503ec001c448 (by decide +kernel),
   highBlockForcedMake (114, 38228628905736051) 32 0xcac640018b6f00067fcc001d72f0010241000124aa0005a7b8002c5d60004ac10004167e0006c678000d14a00035718000b9230003e83c0037dff00030d840021ceb0002f1040035be20009329c00103750003a0f4000cee70003265400184fc00030430001eb600005266c002e016000358240018223 (by decide +kernel),
   highBlockForcedMake (116, 62897851715098147) 32 0x21a3400180170001e99c000560a0002505000318c7000029c0000b1d50005f20000052c200032e44002fbe600044a8400108740001e918000d1f10005fb4800138df00002dd800102ba0010e3440001cc60002793400130cc000db99c00046cb0000f7480012f2400031cbc0010352000643980022d39 (by decide +kernel),
   highBlockForcedMake (119, 51743155111964688) 32 0xf9160001d4130001bcc800031ab0000e6dc0001da9000348dc00022760005ed400000b9d0000080000254fc000005300034b030004d6440005abf000628b000046fe00023368000a30f000a7e6c0028d83000ef138000e83a0005b1980017581000351400017cea00032a900032b200005d39c002d659 (by decide +kernel),
   highBlockForcedMake (122, 42566701849662047) 32 0x50b80000ba5e0005cbc000030c100062ee800066910006c6a80063d42002611dc000284400059ee400120550019055c0035c4100054a3c0009a6c00072b5000087fd0009c2a80023a7f0009a84c00161e0000b92a8000f3a50002100400101550003997c0010ba20002e2fc0020c9b000143e400303e5 (by decide +kernel),
   highBlockForcedMake (124, 70035315876555313) 32 0x96740003e4000042444002e0bc000484180004c5200089aa000244a10012105400105b10006eb04000c3eb000f6b7c002d2050000c11c00129ad000232b400053e5000417bc00172ef00046c8000070ed0016e030002a78b0000d66c001de14000942f40012871001b9748000281f000195ac001905d (by decide +kernel),
   highBlockForcedMake (127, 57614816943678979) 32 0xcc1640000e0f00059f1c000208800002b6800087a90014424c00182da0000d854005752c00007478000f73d0014c6e800758530014403c000b66000014d58000b8070001e7cc0006ec000084f9000085880007aaa0001547900153ed0001bee80004568c001c87700003d9c0000c5c00045b540058fd8 (by decide +kernel),
   highBlockForcedMake (130, 47397046617231682) 32 0x14cdc003aaab000f32c80001fd40005ae90004c04d000585c000106570001a9fc00078a100005ffc000cb950007f5000087cba000c9444000deda000372e800100960003b3d0001b8400009d6dc0031ac2000db9a80003a400002316c000c6b5001280680052e980009addc002228c0000c1080000940 (by decide +kernel),
   highBlockForcedMake (133, 38991359292733090) 32 0x73d4400046bf000c6a50000b1b80000e3c000023550003c6b000056130005f290000b579001025d80003313000325280025cee000a9974000d5c4000bcb90000807e0003d3d00023c9e0007377c00103270004cdf40008d60000aaff8001091e0003f0c0001a9b200023d60000ffe90006de900006a43 (by decide +kernel),
   highBlockForcedMake (135, 64152777778448036) 32 0x24c28003d175000d75e40009546001fd1a00001a3e00156cf40025292000048cc00139400001dfa4000da80000bae6c000a0ed000f5acc004c6a10001f464003e0a8000969b8005cc01000debbc00140550004e6d8001230b0011d4ec0022e330001ba2c00046690002c7a4004e806000e9644001129a (by decide +kernel),
   highBlockForcedMake (138, 52775524774510312) 32 0x1e70c000507c0001c13c005a27400013290001511e0000e3300021ba000077aa4002c9ef0000396800071a50003f2d0000ffbc00066e74009345b00124910001be830009e66800132890003162400005ad0004af18003621700033d60001f7e90000b50c001be4f0010c820000ccd800020d900011045 (by decide +kernel),
   highBlockForcedMake (141, 43415984649080177) 32 0x5a4f8006938100003ccc003e28d00052a2400374dd000e8ca4003beed0001ed30004667c000703940010b54000507240017bf0000621ac002a84b0004be64006648100024f04000ad1000025a4c001b8250007aee80026e920009b394000b4da0007bc600016fa5000916640026e1200075ac8002018b (by decide +kernel),
   highBlockForcedMake (143, 71432647277419911) 32 0x135824000b8f9001447c8000137e0000fb380010d9f000b5110000e0400003f22c000d7c6000c38d0001e5ab000f4b7c00121ea000222ec0027050001199a0002293b000a230c00653b3000566c400608cd00108474007d1cf000810c4003261d0008f314003158200102c64000e8a300041310000bb0a (by decide +kernel),
   highBlockForcedMake (146, 58764336894618741) 32 0x5689c00014570004d34c002f2dd000595cc0026347000394c40021704001819a000130c80003fb74002ab060003c8d4005b4e900051ba8000eff4000a5124000ca320009c5bc003620d0004682000914aa00008cc400870eb000561ac001815b0015a624003499d001737a8000037b0002584c00111cb (by decide +kernel),
   highBlockForcedMake (149, 48342703543563504) 32 0x107f10009017f000b3ed40022edc000c30e4003d08300165790001057d000299300030b9b000e018c006d0a9000250f8000e3c10009e3dc004f720001479a0005fa19000dc7a00019d8d0000fe7c006e6170009a4a4001c44b00093ce40002ee50002dc40003fce3000711b4001374c0002b450004be44 (by decide +kernel),
   highBlockForcedMake (152, 39769307532420674) 32 0x266380057ee5001ae9000007b4e0001f97c001e71800007f200008642000d251400416f30016eb500008cb5000607f0005e68c000225bc000dc86000281e80026212000181b0000876d000904b80029c0e00097d240001d480000ba10000ab7c0004f22c001dafa0006f860006609f0001f7dc001431c (by decide +kernel),
   highBlockForcedMake (154, 65432741889704700) 32 0x599dc001adb2002bea78006b383001099b0001846500016df00011e2200043050000c0ea000b3ef00041df9000732040004b51001fc90400050ca0003b6e8001b61100043628004ee920006672000778ca000a6d6c000d616000fc154001bbe50011fe7c00012cd0004d270002dd960001e880000c091 (by decide +kernel),
   highBlockForcedMake (157, 53828492081668814) 32 0x120fc002f2180001d2680007dcb0004fe84004f02c00058fc4000f60d00077fc4002f6ee001a7e4800a72660004f08c001ebbe00016b0c0004604000dd51c005c4ef00082398001339c000036ec001148f000a6034002e5bf000886a400124ed0004f1cc002c34e000847e800017fe000430b4000f6fd (by decide +kernel),
   highBlockForcedMake (160, 44282212178581820) 32 0xcc740011e7200198314000693c0008ee3000292bb0009b02c00787720007ef1400109d300001860001e40c0006acd4001429d000672fc000d954000938f40001df300169ef800bbc6f001f3c100052cad000621800014572000475c8000dd8c001275c000093bb0004bd38002812a000520a000146ba (by decide +kernel),
   highBlockForcedMake (163, 36428928985300805) 32 0x59b400347d00004bdac00086bc000247b40023fba0000375c001c11200081900000496f0006b50c0059ce90019fbe000ae4a2000ba4a800086b10002ff10003312b00048010005a30e000fd51c00ac9e8001884f8001d199000247c8003e61a000cd64c0003c4c000880cc0014b71001f5ccc000daa2 (by decide +kernel),
   highBlockForcedMake (165, 59936791850609381) 32 0x1347c000c189000e492c000ccb3000ac8600023cd50007efd4001a0cc00075b4000518e6000b3da8005118e0003890c001a231002133f0001902300068734005433a0015e2680017ebf000117ac000267b000071480009519000983bc002c6f10002f50000124c0000187c4000f537000548540020a6f (by decide +kernel),
   highBlockForcedMake (168, 49307228038365171) 32 0x2d14004d6f3000caae40000c5100096214001c544000de9e000662f00001e06c002c0c2000b9e5800517ae000233c0000049f0003a220000ee5c001f20800016b8100064d1400012d6000c26880008b6e0005e4c4000f0380006c5b40009d22000aca74001d9f3000883a4002549d0005b4ec0006f2e (by decide +kernel),
   highBlockForcedMake (171, 40562777248522792) 32 0x115b6c003e0a800119b7c006d764000360980012d21000393d0003ae2f0015c78400215f7000156cc0063a040011530400307d30021c2300037a1f00080648002511c0005f04400553d1000064b0001fe3500207cf400002ef00036b800001d350009b8c8001b9be0009bf48004298f0002188c00239cd (by decide +kernel),
   highBlockForcedMake (173, 66738243603273184) 32 0x161d000422770001ebac00b5e77000f17380029e40000ca2e8004153f0011f9080069e8a00029e80003e3580007b538000fb6c0000370400001fc001108680019b05000124e400178c700060f0c0025c8a0016a93400142bd000b0b3400b4ee300262718000a97c000920000013c5300220cac005601f (by decide +kernel),
   highBlockForcedMake (176, 54902467993756994) 32 0x273400020f79001ad7840028961000403f4000748700293220008f2bc000b20f400afc780004033c00058d6000baae8000b5ba001689c8000cfaa001b00bc000cf85000f853400491ae000bc754000664d00177850004070500093598000b3d000009b30004a23900001dd0000d70e0000913c004859f (by decide +kernel),
   highBlockForcedMake (179, 45165722516222700) 32 0x342d18006b702000c2bf00050ce400063708001929f001cfee000087370005966c004169600054478001b4b9000b115800e052a000f9564004ace5000b5f68000d3450014c8b4000ea7a001ab56c001cd7a00031334001a5380000c9180050b85000b744000323dd00030664001a1e5001df0840070439 (by decide +kernel),
   highBlockForcedMake (182, 37155752099238775) 32 0x50e8005cfbe0001633c0057748002b7578003af4b000046cc002bbd50003a1740016a7e00111698005f773003c394c002e10e00024fb40036a4600017ec00001bc5000d33f400005b5002df1f400277b7000dfe180017bfa00002000000722f000720e400174af000766d8002a170001640cc0001f79 (by decide +kernel),
   highBlockForcedMake (184, 61132639406541918) 32 0x2dea94000d41f001388180007d09001045b0004f4b9000440c0002769f0002c98000586770000dcc4000198400126d2c00e808c001228cc000944800039928003dded000431d00072f920006bef800be774000808540013fd100088cf0001a4470005cbb80061dd20006bb180010b06000b8b6c00128bd (by decide +kernel),
   highBlockForcedMake (187, 50290996543800918) 32 0x11cebc0000c6300346ecc000f3a00031c098004b5a50000be880001100000ef1580004fc10007ece4008e60b00005c74002280c000660f4009f21500116b34004c8430023b4f0003f6ff00069abc00762250004994800c1cd8002a92cc001e0860004d5ac00562020002d9ec001a27900306bdc0042a60 (by decide +kernel),
   highBlockForcedMake (190, 41372078122606681) 32 0x153a0000443cb001ce5a4006827d001a816c0030175001fbfa8000173600084e1400593f800044c98001ffc800004f600004dce002368ac004d1d80018169c0000b0e00032f280003245000987e0000556d0006249c002e16f000538980014315000a0620007899f0001fe8000158d8000093f8005850d (by decide +kernel),
   highBlockForcedMake (192, 68069792440573756) 32 0x407100040bfd0007676c004485300129f80004ee43000d06c800c2a2a0016193400061eb0006998c0012ce7002087700006ad7000f371c009481d000178f40012d9e000931e0001897e00070570006b49f000e8fd0000833b0005ee9800ad5ee00035e6c00078f80005590c00111f200291ac40012b09 (by decide +kernel),
   highBlockForcedMake (195, 55997871670494355) 32 0x11eaf4005393100102c74000a8840005bfe0001bdd5002be084002ede70002fa70000cb8c0036bf5c00119bb0004c314000df3d000352bc000ca3d001e8a3c001c6f3000d6200006c10d000e923000a4a8900124d64004fb6000207a70004166000150e8400caebd0006bc18008b9d000007db8005fa05 (by decide +kernel),
   highBlockForcedMake (198, 46066860485328126) 32 0x13ca5c0009edb000a31340010db2001546f80015bb100028b680052c72000cc5f80065bc4001bbc7000182f30002252c00545770004136c002ada00005312c0002d91000e9a5000204b800037330002324f0005fb18001e36a001141200008940001f54440011f460000fefc0012ced0010e86c002e3b8 (by decide +kernel),
   highBlockForcedMake (201, 37897076650733915) 32 0xfe08401211540004bba8001b2b00006dfa0000bf39000ace60002b452001e1c04000bade00257578000b2b6001162980003a8e0013db4400b3499003457b00028b3c001e9d8c0012f47000c31580023807000475a80011228002e51980018812000a48f4004cfe30003430c002b217003a37c00005a63 (by decide +kernel),
   highBlockForcedMake (203, 62352346287154276) 32 0x9e0ec00376bc0002c6dc0000536000fe240002e0380001a3b800070350017ffcc0054fd00000c6bc0030bd500010c2400ab807000332280008d0600050c14007aed2003299140028dad000da5c4005700200160c3000427e4000eb1c0000c6c00014ddb0000597a002736940087002000c0230003554e (by decide +kernel),
   highBlockForcedMake (206, 51294393012737971) 32 0xd4f3c004ccd7002c1478003cb0e000e1594001de64001350c800b5ef90004902c004d05d000aa5ec0031d7e001275300024d4e0009444000571bf00051c9c0049061001141f000486ec000e7c240068c72000c486c0020057002156a40008b0d000c3e10000b1c200089c80002059d00064cac008ddea (by decide +kernel),
   highBlockForcedMake (209, 42197526014947728) 32 0x5dcec001d6bd00022188001856b0004ba9c00428e7000b71e800478cb00068624001e1430001cbf8000e86a0007c10c00b8bb60020d768002135b0001d26c00223d00042a4e4002143f0000342000bc16e003bc19400be5bb001bd71800196fc000668dc000ad3e0013cf0800054080008f8a0005a0ba (by decide +kernel),
   highBlockForcedMake (211, 69427908088901842) 32 0x1d3788007629f0014ba8400838e400108ad000011cf001e257c009bb08000332dc000844500004ec0001b1d20034ffbc005a88a0005e148001d90c0001bea8006fa2b001628e8006524300001328001972d0006d97800dccab000c2054004f0f1001eb2a800640480008e51c019bee2002934b4013461b (by decide +kernel),
   highBlockForcedMake (214, 57115130634595956) 32 0x1d274000c90c7002b4d6400b031500080090005cee60011d674002fb5c00247d640037d8100714028005dc14000937f4008127b0000c59800312fa0002e8a4000b17500250f78001609a0023274800437c7000d66d4000d4d10031144c002748e0009463000727f1000ea3dc00479fc0010dae8001b876 (by decide +kernel),
   highBlockForcedMake (217, 46985977789073255) 32 0x4a891400320a2000b87b000c6bd4000fbd2800d020b001c7a9c0067a86000014fc0124ad8000187e8001bbf9000ba83c0063b88002ac8d80003c120001f2f00035e57000d5148007e9e000151be40057391000ab93800762e1002b05200012d52003235cc010fdb900069dc00000e3e002c2630024bf6f (by decide +kernel),
   highBlockForcedMake (220, 38653191969730720) 32 0x305d5800485970010f0a4004cecf001c467400909200015ab78006cdee002418ec000e48b003f8758001892b00120ed00024485000bad340069855002dcd4400138fb0008bfe8002206900019854004bd95000b5e400082dcc0022eef80000614002e167c00c8472000ccf9400dbfe100088d1c0017eda (by decide +kernel),
   highBlockForcedMake (222, 63596388529188219) 32 0x55f58c009997700288260008a33c002906a00002d26004fc11c0049fff0011da5400090540003c430000d8f1002297f80041172000ad824006e0b1000da41000838b10003b7e800735140004641c0003966001050940003d7b000a5d1800cb9f60032c1a40033a7d000162ac004933f0019aa64006b62c (by decide +kernel),
   highBlockForcedMake (225, 52317809058598671) 32 0x14c29400105cd00132ee4008c20a0030cff80029c17000c9ab80057e35000837f80014ae7000ffcd400252fe00093f9c00808b300034818000374a000bf7b4000d7520002beb40070cc70054dec0001b6a6004ed3d400a6eaf00238688001a9780000be84006ea4c00008b24000bd69000f101800490fa (by decide +kernel),
   highBlockForcedMake (228, 43039443087805915) 32 0x26a144000b647003f78b800156950023b0cc01445390006fa540015b90002bbf1400046a00020282c009ad260059a800000216f00131ab400916db000a2cf80003e39000259a000077490005ea08001c293002b068c008d82e000e4f90000ed8e0000ce24002d1ed0019168c0073d3d001e287c001463a (by decide +kernel),
   highBlockForcedMake (230, 70813120604255698) 32 0x1d1478005d0dd0006783c004a67b001408b8001366d00059fc00000e6d00006568001afe0002903d800628c30003367c002854d0005f63800372f0002566d4002d863000117ac00c30210027f7b00060d80000199b800ef50f0002dc38003753900040bc8006cb28000cb4e8007821e003a99880059051 (by decide +kernel),
   highBlockForcedMake (233, 58254680938629379) 32 0x3067bc010705f001c54a4009648e00188ffc01732880009705400104f700073770007c3060033d3d40014c230027529c0160eef000a03ac0194a3a001e142c000d5940048cda4001bbf20009f18400e0fdb0064b1600064e04000e84e40097abd00019b2000769b00007a09400b286a0015642c0026edb (by decide +kernel),
   highBlockForcedMake (236, 47923433147748633) 32 0x1b8850003ee1800082aa800a59be0002a578000ae6600115914006ab2f000bde68004e7dd003307f400222f5000ec2e400c1fa900070b840039d100005b358000894a00058a0400bbe8f000e1f34004028b006170fc001f6480004615c0229f8400175614001684a00043a800056d660014b9880025c1e (by decide +kernel),
   highBlockForcedMake (239, 39424393158830138) 32 0xdbc24002792c001a118400980060010bd4800be952000a083400224390053a27800173b8006b0d9c00016d10001332c0005c60001411e800586770016d71c001b4150017e4c00023d5b002aa788006cdc500034f24001d612004f4cb0005f0f800566d8c00fe66d00029be8003169f00065fd00010652 (by decide +kernel),
   highBlockForcedMake (241, 64865251667180705) 32 0x3c6bc01386f100089e600063e580005c8b4001463d001a432c023643a00373dcc001176400223ff001ae72a000c1d1c01fb2760000ca8c000c9170003ead40076d2400274bf000442e1001e40440026c8f0001bbbc000ba1b0000025c00b2e3e001116b800b14d9000a08200135e800044abd00010d93 (by decide +kernel),
   highBlockForcedMake (244, 53361644108202430) 32 0x75adc0068c13001236a8005d5a0003a07900103d930001dd5800415db0005d8b4011074e0001fdd400a9c500017d7dc019ade7000ad860006cee0002a043c0061437001c64c0015a75c0033278000084ff00854fa40035eec00289a6c006c8cc00058ee800302e8000fffc40007bb40006cfcc0153288 (by decide +kernel),
   highBlockForcedMake (247, 43898157931161808) 32 0x1832d40025596001aeaa0000dfd70002d38400702880014912800c0a5900084df8012a8040008d368011168b000c9b4800bbe5800469000003d532003b71b000235100002398000544ba00037d30003513e004b56a8002680600017a4c001236a0022b47800e2f6200377cf0018f9f8000f8124004506f (by decide +kernel),
   highBlockForcedMake (250, 36112985309105385) 32 0x10b3940090dcb00015ae800903370027222401c2aa8002385080007acd000a037400c069c005124dc0134dea0016543800751cc001706ac01a7f4d00232bc00074a620006431400b97be001410400034f1e0038bb180020dfa00242a50004b1b5000284e80015e9c003055d00040618000729d80061fee (by decide +kernel),
   highBlockForcedMake (252, 59416967335200700) 32 0x58279800cde3d002fdd9400523ad000443680218b1b000a0bd000746d800480b48006474700889068002c9dc00016028005aa1a0011c65c00280e700067c84016bd4a0018f5b80043d41000a34dc0051e21001cfb480019f09000fc29000589970007e154004820d0048ee4c01264b80021918000f362e (by decide +kernel),
   highBlockForcedMake (255, 48879592438764292) 32 0x8921c00452a300199d5c01b06bf001106700000e4e0042ac9c0114f73004baa08020b59f0040cec400358c100048288002c36800081f980079d390006bfd8003809100065378006b037002efc2400a3ba1000cc8ac005014a006241b00161e4e0025734000079cd001ca7a80026215001b3994006cb7f (by decide +kernel),
   highBlockForcedMake (258, 40210981208464484) 32 0x866a0002d10b001e24b40091c4d000069800012c6a00041b4000a40c7004bb154002958f0005cba801914970019f13c01eabb20033276800061720007fcc8003945d0005a3f80071c4a0029f1d001863c400013f00002e4d500077f2000c2b9200055ae401171000000e4bc009a62e002b804400d342c (by decide +kernel),
   highBlockForcedMake (260, 66159430922962117) 32 0x71ec008cdf60025e2e00029cdb001403a000341880016c94c00190340023cd44006d04f00009304016ceee00414300000d116000059300016e34000a631000f285400121c5c00bfe34000631a00114758003b13f4003903d000da91400b810c00002d2c001531c00057a0400310c4001e85e400a7dd9 (by decide +kernel),
   highBlockForcedMake (263, 54426305557657156) 32 0x1a76dc000a14b001d883400b4718003e0f74000dd45001bd28400431c3000ab37000494dd000f0c60000a422002721f8005fd2c000271940053ae100a29c740103a3d0001335c013f8a50017deb80070086005ff4f8021c4ca00680540002fd2300054380001f78e0014374c0082a34000027ec01641df (by decide +kernel),
   highBlockForcedMake (266, 44774005690961231) 32 0x89a834001f282001eb2b0008ed490004a6040056625000493f0009ef84001617a00050f8f0004afc800ce903000a68f40057a6c0007e2b8000432c0017792c00b5bd50027573c00a1a6100037314026c4aa00363e6c00780ce00666978006e8ff001f4a800055b260077d534000269600127de800865aa (by decide +kernel),
   highBlockForcedMake (269, 36833504774460826) 32 0x7848000a79c9001a6dd800de09b007cb254006b2000000562c0046dd400049298009cad8007296d000003b60005d450019db080015ef2800061e30011ed7001059a6002a296000884fa0004080c0013d20000c931c0047e65002b560800380520004bd2c0050084000c2d84001894b003ed650007a738 (by decide +kernel),
   highBlockForcedMake (271, 60602443450536045) 32 0x1d9b040019b60000c19a0003d409003db10c004c8ca0003a51c00b40e2000092c800233a0005b17f8007edfc00049a240046ee50015649401eed590001cf48001731e00105d3400ead4f0012221c0153883001c3e68018f09200166ca0007a282003e653800978b1000e6854012eabc001f0a0400199a3 (by decide +kernel),
   highBlockForcedMake (274, 49854828839447305) 32 0x2e43c8004bf4b00199228007ad84000b50e000eb2d00047b9b00094699004af4ec000b1e40044dc4801e4d480006c85c009ca4e0013ef98001cefd00bdf63400e27cd001b610000510ab006053e400d5437000b32240077313000048ec001f8a1000aaf2800f6e3b0003c85800bd33a0024197400bfd29 (by decide +kernel),
   highBlockForcedMake (277, 41013263114370375) 32 0x501e0005881d0005be1000faa3b0007b17001662160008203c00b6ec60042245c007c97f0026c46400b70e4000d8808036329900609fb4003770e000f7ba000a63ed0009b00c000ff0c006339d001e7a760020303c006c8f00012e8540079254000c431c00d68030011943400142b2003540a40025394 (by decide +kernel),
   highBlockForcedMake (279, 67479431398935335) 32 0x1654c8002c122001410cc0032d90004dfc80016778300317b6c02445da0022172800633280090af88002484c001f246401164b00003b78c020c1a70017128400193b6002dd07c00031f5001367a00070aee000b36b000489030021b254008a126000a45c400329aa00101e4c003aa1f002754f80084f6b (by decide +kernel),
   highBlockForcedMake (282, 55512208931361002) 32 0x2ca330005ab220015f74000e6c73001275f0007696e002b4c40005d57a000d9f700043c52000d7574007b9d9001053f40084e3b00157f000180df40009b90401962b40030e1240042bcf005e68a00052c07000f6e740012367001c4b2c0055e4d005c7d640005b740022c0b80011b3f003998080072fe9 (by decide +kernel),
   highBlockForcedMake (285, 45667328199918662) 32 0x823ac00004b700072890004894a0013dae4008396400a9ccb400b1d3c004bd36c0268a50001307dc005fdae00047a84009c5d40038a840002e27a000b17a4004a975000e8b6800dd2b3000d51a00308227004c41900006d800005a0b0003b464001291100002bd70025c32802ec37e0018add4000e68a (by decide +kernel),
   highBlockForcedMake (288, 37568399908166931) 32 0x4b8c2c0027cfd0021adc4014ae190011c1e0003da2900195a78000877c0003d2300085c2a00004814005dd7e001606e000e90e5005dce9000eab6e001031ec002cc26000859a800a309f005291e800a31170038c9a801572200007217400124f5002bbc78000d791000ce4f8004a193005212f00000807 (by decide +kernel),
   highBlockForcedMake (290, 61811571961526356) 32 0x492f7000a1910001ac7d800532a00008e2c4011c5ca001d0580006ee9400031604000f4ec0014d05000ae536001b8930003c3eb004e19c00090e6f001ff93000218500023e8b800c44ba00036f780054a6b0009b5c8005fe170021593c002da9e000bd0f8004fb1a001195140098afe002d878c00e5aec (by decide +kernel),
   highBlockForcedMake (293, 50849522972688303) 32 0x2362c0000bafc0030a2cc006dcba002b3de8000d72e00068fac003ce17004bf094017e2c4001d2088008b293003ace0c00157a800062790000a2e0006a1890032290f001d7528017425e000d909c00bd772000b575000c87560011d9ec016d8ff0004bfb0012c1d80023f2f00039834003804b40059127 (by decide +kernel),
   highBlockForcedMake (296, 41831551997405401) 32 0xbb120008fb09000af344002d6a200127a2c00fe749002628b00104cec00069840015448a003163700282e8c0007585c0145f7100ab3134017c27b003040080066854006d909c0045e95000ad2c0005bc8d00164a1000fa13d0031a95000176ab0013b84000b02ed001e3c880051b2d002b6e3000e90d6 (by decide +kernel),
   highBlockForcedMake (298, 68825768275210999) 32 0x6730e8005b9c3000cd1200050f05001b26f00040cec0045e14c0171e6e004d89d001388cf00071a3001328070029430c01ef1b200417f28006cf63000965a8021424600099f5800406ec00106adc0102efe001068580049d38000305fc00c472e003dffd000c3ae6002050f0000ccb0002e94c00330e22 (by decide +kernel),
   highBlockForcedMake (301, 56619778044176467) 32 0x14ed800132fec00329e54012589400662be000c5355001167d80085a7b00a6e800007cd9c0068988c016a827009b4998001bfd30018c5640161cfb0039197800bb41e00017fc400cad1d0002c80c0061b15003cb730003e15d014cc68c00917ed00025fe800b622f004348a4011113500344134001d311 (by decide +kernel),
   highBlockForcedMake (304, 46578474110930361) 32 0xb210a8001f4cf002a2e88000c09500166f98018ef8700861838000fd1800206c500071c3a006c41b0001daf00021ccfc0040e38006d4bbc00270d500636de80047927004d2014001737b0011039c0060aee00273e9c00e34c4005b311c0058e8d000a39cc02bd4960000882800d7e5900043f9c0047d70 (by decide +kernel),
   highBlockForcedMake (307, 38317957530844749) 32 0x28a4f00101a1600080aec001563a007af360009f017000cfc1c01018cc00ccf27400721000025eda4007f957003c41c000083f800063ab8006e5a70042f9a0000e9a0002137d000ae0ea000d7dfc00bf23c0030b43400a2ddc001bd354006193c0075b2980183275001505ec005433c00022da8013eba0 (by decide +kernel),
   highBlockForcedMake (309, 63044824776304573) 32 0x126a0800213e900201b640038976003942e4007193a0051591000a3cb4003dadac021c8420001647000bf41200ad312c00761a7008dacac005261e005044e0008e1110034507002160ec0001f5140073e62001190f000484b2003a7d0c00ef9a30024ced0008d40f000a97000108acf00383cfc0014b94 (by decide +kernel),
   highBlockForcedMake (312, 51864063055494005) 32 0x14d130016e54e00de24b0006c5670016ecc800eabfc0076e4e800b048e003ce598004e5e90018fd0800a5dbd00a2552c00f519200300fe4007591f000f2e6801477e40002c49c01047030008f5b8002a62c00165ea000cf4730017293c00ba033004e9d18004a11100a522c80000323000b89ec005dfc8 (by decide +kernel),
   highBlockForcedMake (315, 42666167225755401) 32 0x9dbfe0021dee900043af40011aae00c6f19401f25ed004270fc00db91f00138604028c6a90005b3a4024f96d010418c401b19aa001f0d6c017dcb10026da5c018a7910035f88800fd92b0028edc40014d7f0029567001365cc000b8c2c00a22050051ed8c001475f005dd790007ce63000441bc0042714 (by decide +kernel),
   highBlockForcedMake (317, 70198967010676095) 32 0xf22c0042c2a00138630021470b002d06dc013290e003669d80082f1a001653c800868c60046da1001268d0001f0c64010c52d00169bbc005cbe40010c45c000bb0000a1198400727030047de3400a15aa007a036001ea7ba00101294033255001064b04005e552000035c805a601d002a6a7c008948a (by decide +kernel),
   highBlockForcedMake (320, 57749445166840187) 32 0xafa56c0019b430057a6200007afb0047ed700087ce20019884c0106471003b1b20005b6f900238fdc0076e79002c3fd400522da002ed1cc004d6c8001cadf000a2965000a4d1000a5259001276140070f5d001b9ce00012683001159b8002935f0001f02800216590009f924011a537009c44ec00e4511 (by decide +kernel),
   highBlockForcedMake (323, 47507799033149357) 32 0x17e04000a8c15017ba7b40022901000e5f4c00990c50055f2740235d3c00516d04020255e004092f8008712d00065c64008e20e00d392b801697ce009045f8008f70900156380007eb2a00075038002a143001360040310edb000d5cec01d65430056222000ed699004392880091c55003e26f40049eac (by decide +kernel),
   highBlockForcedMake (326, 39082470185706206) 32 0x4c6cac005ce0b000fc1380108da200312af0017efed0008176000a8f81008c89f8010a4d200e2e1c8017c213003b2154000acd40067f8f000636b30029a3a400572f10038c55800c763f00379df4002b0da0002af9c026a9dd0001f97000e582a00661f0800a083f003d22ec012068e0070eccc00bbc32 (by decide +kernel),
   highBlockForcedMake (328, 64302683218425597) 32 0x14ef94003efeb0027b52000001a3001016b0021bf210036207800b99d300194df801c4af50063284c012d19f004dc3500291dcb00069f60003a3fb005e94e400e744900aad12800f22d9002dfdbc00f75ab001d777002de23300083c2400c10880016686803c6edc002c252c0022bc80014377c00b2b50 (by decide +kernel),
   highBlockForcedMake (331, 52898845050503524) 32 0x21769401829dc00716d44001f00900ad69a8000b3f000520e240025e9a0022caf40009efb004d254400cdfb700c5e4400026142000337bc014fc9b001533380083c81001bd248006e91b004f5278007d2900045e508009a138005910c000132c8007b00cc00279ca00263e540039af200367c840266839 (by decide +kernel),
   highBlockForcedMake (334, 43517434539579939) 32 0xfcc6402686540021ca64002d9f90191547c00390e2003241d800f5a7b000c1dac01cb00b00128ba0004e287000d17d0018f5ba0000874c01ac9ba0074f67400c0f2b000458a401b1e88008d5a2c003f01e0004c32c0006599002d0900003381d0026f0e8000fd6a0072d6f0009a7800002c5b400c55b2 (by decide +kernel),
   highBlockForcedMake (336, 71599563548074063) 32 0x2ad6c002c447000a920c007346500297614000fa6c001ddaa000ca8a4001ca03800291320006f21000a79f7000199e80159a83002bdfb00070a2b003b95000229db1004c2a800094cb8001c031800fe5b7001ac24000544fe00075da402094e90062a5b000bf6ab00265c3800965b4004dbf9000e75f7 (by decide +kernel),
   highBlockForcedMake (339, 58901651194672890) 32 0x9fb6c00e834e0006e67400768ea0005ddac01386510045a2e00021133007c378400fb88b001141cc014e9400099220400d7690011fea5c009f2630049ac4c01549610081997800aa07600166980002ae6e0042424400657cd00196d700121f5a002fdf000075635005553ac004cf9a0028a0380027271 (by decide +kernel),
   highBlockForcedMake (342, 48455665670775348) 32 0x67ce800024996005eb91000d2e80006df97000f0d5e0038499c0000611004c6ec400b96940051735800606ce0057d0300065e2800208588003842e00145cc0019156b0020f2b8036b614008c168c0066ed1000842e802c1b5b0012bc6000056ee00775300012dddc007703240031f67000935ec003f792 (by decide +kernel),
   highBlockForcedMake (345, 39862236252730165) 32 0x18756c0004f4300293fd802ac48400635b40001e1cb00026af8008c1380037333c00491b000112968006b1ba000a9a5801647390055f83c002b0a1000bb0e000105dc0023c5b8002e2c60064357c002650b0037d6240044e85003046f4003a7ce004cc248006496a0023995000355540008062001c6f62 (by decide +kernel),
   highBlockForcedMake (347, 65585638214721033) 32 0x543cc014a0d5006a01700033a760026999400783a90049ad44001a32000291934003e829005cc544003141f0051f33003b56ec00089afc00a17d900874ef40226d7a00360210008c44700290cac018a23b000345d40093ec3001bf82c000dbb2001e32d8006d6c8002db92402f93d7006574a803085c4 (by decide +kernel),
   highBlockForcedMake (350, 53954272820527822) 32 0x34796c0000b37001dfd4400b2c7f000cc17402a68e10019314400517840016990400573ce003160e0002a9520017f2f00122ee7004a531400c532c004a05f0005a57d0014f118003251a0004b3640100b38005c553000510fa000b8e14020d65500175fc00225e91001a54d401679af00495e3002617f4 (by decide +kernel),
   highBlockForcedMake (353, 44385686178144779) 32 0x506f001ac79b00003cf80172b630047358c00d4397008e984c02287a7002b0a3400fff96002dc33800c69af00480298007e707000a8c4002e8b1f00200710005b15b002c7e2400c29ca004882e4003f48600098d58005a0e70004b7ac0046e25000be6b001074860113284800c4963003dde7c000c156 (by decide +kernel),
   highBlockForcedMake (356, 36514052261588419) 32 0x817dbc0140d3000472d5c00232e7001398b400ceda5000fa8980081351002c977800aff9201816cc400aa7e60019216c00222d20004f5ac033847500382034001110e00ba811401c17d1002d0e44016051a002c5fbc018ec59002a3e4802fe2fe006c576400d3b120062ba3000e38e2000c1ff80172a91 (by decide +kernel),
   highBlockForcedMake (358, 60076845819655560) 32 0x1111b802083d2009880f401e7776003a7980020896b003ce77000b1cce00c2b460002ce1b0012a90c00f6a700017a460012ea930009e30000c56e5010fb2d800332a2010d7064005ca4a000abea00051389000ca064008222700724ad400b8ea4003fa26c00770e7006515d801c9900000a232c005af3d (by decide +kernel),
   highBlockForcedMake (361, 49422443964613780) 32 0x2a15dc020c75a0052eedc01f1933001b85dc00439650076eedc0119bb6009ab00001f62cf0010f2d80041bef00059ce800d288a001a5844017ee6900381f8c007aa2000275dc402982bf001cffe401944ef003d1a5801383ed0040c10c004936d00feb2ac01fe8f70048f8b0012b2e90017d6f4015e6ad (by decide +kernel),
   highBlockForcedMake (364, 40657560065116502) 32 0x6b8f700368ae7001b7110009031d0016363000bd06700aa1e4c007e3dc0065f4c000214610027f9a8003e68c0082eb94007c89c0047323402a956c005f543800834cd000ef1600058881002badf000b86af00d58f50014226d002c0ee4031d9a100b44d0c0088727005d13c004cd99600b2023801f4482 (by decide +kernel),
   highBlockForcedMake (366, 66894190486901962) 32 0xbc79640022e6d0070557000dfbd7005049d400f0b5d00571da000bde1401610168014254900225480024c731003935dc01fb369004d770c0443318005a7a7001975a0001994a001439a500798740004fb60002dee3003ef80b00a2f75800ff527001d64d00620e920062ed9400aaa7a000791a40234ce8 (by decide +kernel),
   highBlockForcedMake (369, 55030758286172409) 32 0x921c0028b29700319694005fba4001383180099dd70004ba5001834c30031c848021e7070024d6c8039eee8000397480055273000888d400884b10067fd50013fb9900339f400020895002cc488009c95a00756a940066f2800a279e8020806700707b040321c75000d9ed0008137e0069e99800e1407 (by decide +kernel),
   highBlockForcedMake (372, 45271261009490775) 32 0x133932c00f74e000404a5800d5314000ec318011ac00006c32b0010bc220066b780060e527003ce54400b10eb00047590002f8d100c5af3c00b58d000cbdeb000475290088cb24004f30100205fcc016416f00063674004fc2500c835dc03dbdc0000238e4028b491002e02f402041d1001ea28000a27d9 (by decide +kernel),
   highBlockForcedMake (375, 37242573739065025) 32 0x5d91c00b893b00ebca6800ccbdd0018764801ab3be0018bd340069dbd006b2ba001613540022bd44020ca320007f8e801cff5a001b2730000e2e00007651800ab3450027b810023dc84004c460c00d4770007c0d6801e3bd80015faf8001ea63003984040008985004a1538007e7b5002075ac01af521 (by decide +kernel),
   highBlockForcedMake (377, 61275487705938647) 32 0x29fffc00f3397002a4f5000c4abb0029af580010dbe0004f4480004b1800230610007ac61001f359400d297800056900008832f0081fd980046adb0034447000e9c00011ffb6000e0bbd0002fdd400102fc0047625c0052e8d0010807c041c81600995ea402af8f000080dc801a78240020f3e00010df9 (by decide +kernel),
   highBlockForcedMake (380, 50408511236459189) 32 0x92394400f6a220037635c02080f5001c186c01342bd0040abf000215ed0143dcb00045b93001299c40601261003b4c00014edda011b126401acb540048960c002edfa003c605800c1e62002ba3a80215f2e00253afc002298d0009d0d000498ff004818cc02b811a009d5e74012457b000454e00009a1b (by decide +kernel),
   highBlockForcedMake (383, 41468752028063646) 32 0x36ce4c01266ec0080e3a800c707e0014d4a40023594008d3a240145bff001982f40179af60022127c00b6815004f2d2402fa3d6001fbbb802bc057003f636400a302a004a49f4022eb000033c21800ec59d00ec63f80086fe10005697800379aa00074e1802cc280002796240123d910024715800e57fc (by decide +kernel),
   highBlockForcedMake (385, 68228850746984511) 32 0x4fa080127fce00826d780231dcd001ed74400cbae30004f68c014f740000af6e400849aa0083e8a40404a63002d765400acfec001e491c007d7d900cb5ec800308050040b87800c9f5f005e86ac00a4d4d0001fe9800874ae00028f8801239440039c6a0006a53d010edb6403c51a1008baebc008a4ea (by decide +kernel),
   highBlockForcedMake (388, 56128721586604965) 32 0x2eb05c00c055e001d9dc00432c11009ef82c0118cfe000a5db80158378001949c801495a7006772bc0103101013ab14400d1e4b0066cc2c00478e70061f5ec002ffe80002b5a80009ea60077809400f789f014b4a4c00cb1f600721eb000700ef000442240583d5f00cc7254005e53600028138017d76c (by decide +kernel),
   highBlockForcedMake (391, 46174504662689966) 32 0xe163ac00d00df021bf8b801059a000145d00017547c002667ec0008a14004b6244000017b004d7574006e638011d0ef403b7814004f123801d7492001ff8380040dc6004bb2b002196d2001475080199b6c0008f9e80235b0200277cbc015110300311e24041281f0107a638008f9bb003a1d080025165 (by decide +kernel),
   highBlockForcedMake (394, 37985630539527492) 32 0x1073fa8011547000eda91001d5a5600151a14002aa5300668cec001ece30021a93c019f89c0024aee401922b10088c8b4037237500bb91a40198cb5005abdc80043b7b000bac5c02afc550032da0c01642bb0000bc7c01435d3010386b8004435900415d0402fe6f6000c229400b1b9c00514ae002d10a0 (by decide +kernel),
   highBlockForcedMake (396, 62498044668853186) 32 0x131cf94022b3690011acc0000fd070059d2a4018bdb700c30b8400fe548002ab388047e93e005fd8d4013ed1e001045e8028423f001ccac8052b86200f1a568010e637003f1d5c00f91b9004502800264b18005c6b6c029aa8600b23e9c008680b00502dd8003f81c008746d80143f1e00093938006d9a3 (by decide +kernel),
   highBlockForcedMake (399, 51414252336359339) 32 0xa502bc0147b6c00f8453c010899d0020f43002d48640025d3280001291004a4a2800fa4fc0013c7d80151a51004ec70c0009c5700005cc000057d6006f28bc029a3760009ac80015e640002ffb180207f2e000ec8c401303ed00a2b5c000dbce00061dda800139430168ea800199bef0006ae340391ad0 (by decide +kernel),
   highBlockForcedMake (402, 42296128739915944) 32 0x2f390c001a2e5003970b800bc0c70035784c006d26e00246db40097acb004fe2ac0102b530003671400a4b730028bcb005914a30045ee0800e9ce100118ce401e462e0010221001aed3000282c2c0042ee400d8678c0397ce700074508003d90200e1dbe00155ab9007552300443f5e0022e10000eeaae (by decide +kernel),
   highBlockForcedMake (404, 69590139896614535) 32 0x386a2c00ad1f5007398d003ab71d00406db8008accf000bfa0400c9c92002aab78035154100773034005b4220005ad84015db7c002adc1c0808f0a000a84bc002e38300337764003b97e0017991c009c7650021f474000baf200031158025c1e90003597003d2447000a6db40086aef004ce89c03c8c44 (by decide +kernel),
   highBlockForcedMake (407, 57248591243530509) 32 0x25909800ef99d01238c3801d4193000ba2c800efa98003b374001e94a6000eb994013c337003faf90002064a000af85c02a909d0056d02c0052dbf00d56398003a13f00f5c5ec01a449d0078ceb000a052401217ee4011d65f003cfa300195b4b0041bfe00163dff002ecb8400bacfe00100c2002153a2 (by decide +kernel),
   highBlockForcedMake (410, 47095769662740385) 32 0xde703c035a9000053defc004d61c00130488013de5c00417270024385b001c258800bba8400897db80051e70009b453c02b3f6100667aa400cc590003095e400dedc9005c7bb801247210003c2b4009da4d00171a8c02a3466000d2348051bcab0031507405ed73d00aff564008f3d1004bee7c05ea854 (by decide +kernel),
   highBlockForcedMake (413, 38743512668995996) 32 0x81324015c7f40024f3c8009b5ed002d5238003aa7d0097c448000ac2800d2c6840022dce004dd02c01c035b00027e180276c6600587224016944700fea8a400804530017cb94012a93000216968009614e00413f1002f5540005d4c0000bb3ab0083da3c027ac9900c422980094af201005b28013805e (by decide +kernel),
   highBlockForcedMake (415, 63744993857493331) 32 0xedeba4004ed0500098d4800641670010404c040bee5002dbfe4009b98c0002300c023f60500aaab740056ca10084b9bc010070100cbbbec03d8b5d0080b2dc022aec1008607f0030bdc80093584001d2018007bac4c0068bfb0029742003c08700005d4400071a2900a5cfa000f92c1001fa8d8034d8a2 (by decide +kernel),
   highBlockForcedMake (418, 52440059792817471) 32 0x1878ec039be6600487a7c037adf1002bce30001b4290000662000b9a0e002c6bb401d86c40027316c00d3ff200a43b9801c456e0056866c03026f50020656c01144d4020626f8000d3d80043f7a00096e690008e3e40008c7900201c9801134c5000c4fe802ac341000137a00052313003cafbc0154bca (by decide +kernel),
   highBlockForcedMake (421, 43140013115728134) 32 0x6e73c000946b600ee1f3c0012afe0018d60c006a22d00e7a4f800ac8a000ea2afc0154b8700442108016f5f9009e547800d938400916b8401b60ca0077d9bc029250700c2dfa001a7e8d002f0f68022f6dd008d15840138c6e0002a614018bc56008b7d98015854200680294039b6260128cc4c03a39db (by decide +kernel),
   highBlockForcedMake (423, 70978589230369194) 32 0xabced800c846400890ba803ebed80190b8ec0130d89010ad6c00243938012c8c9802eec090048a69000017f80004d75401921b9004d0610006411f00aa8adc021629d0076136803ea1de00a9a3e400800f100570088019f960003e50c004511c10019935807e7770004e9008029242a0008910404ed0ae (by decide +kernel),
   highBlockForcedMake (426, 58390804328438240) 32 0xfdb64000e04c006746580298c3d00ab9cb801b3086007d66480326a670112bb080145a4c003d474400d718e004c6fd400c773b000e6a000107fe7003e87b4012649b00791ea40039bb80020a36403e2c1b00329b10001b7b7002cb01c0165625000c19300396cb4003dcbc00007046000b623803fa99f (by decide +kernel),
   highBlockForcedMake (429, 48035415568152277) 32 0x9394808369bb00080c70034409901cbdcc4049dd46006a04280041a070087f6200228202007ce41406518270005300405459650000acdc00c5a2c0007c56800222cd0054592c0005a81005240c8037f8440029a34400255e5000567f80296bd500873aa402ad95d014cc4ec01d88d100d1c5a803db980 (by decide +kernel),
   highBlockForcedMake (432, 39516515919636101) 32 0x5b1a08019091f005eedb001b06ec0009e4fc00306f7007609d8029681e006637200219e2300154120003cded00c2dfb0024c92800a7f45800e053a0070bb5808bf3b2000b96dc021076400939b24062beea0071f56400df39c00ca2b58024689f000af400031dd4500326434013a6d200e59d1c0394de3 (by decide +kernel),
   highBlockForcedMake (434, 65016821940941933) 32 0xb24580000192b0029f578009ff5e0096ada802a5b830015543c010aa8000c8b1a400251fe012fcf6001f647e013108c00061dab00fd6f48032a0950025698c0441c8e002e88540199e5b0061219000e6671001248a4039221e005d236401b73d1000be540020b768007399bc00221150037f23c00c7e79 (by decide +kernel),
   highBlockForcedMake (437, 53486333965991449) 32 0x4d87500087c0501bab03c05ce38800a1f0d8061b4d3003508080063cf8002b3d7402f0e580005685c039df5400aa57c8031553c01c47c500140f05005fe79406ea49300406c7c00ccdb201057bf800b6721014c8cfc000a4f5025127e800207db0053b5f8001c73500d853dc007fae40020ed280153ce3 (by decide +kernel),
   highBlockForcedMake (440, 44000734513295172) 32 0x4b3900043527d001c7ab00638aac0061969c035cbfc003b385000fe4470096f088017f70b0109d26003f394400084868008008e01af77fc07214960146eea80007eba0128d218019a730004fb11402998c0007415e404d54f20020722400df9e800053e800180ae500b938cc007af4400d138b802f651f (by decide +kernel),
   highBlockForcedMake (443, 36197370321557374) 32 0x4caac802105d600797e040248b890040a030014b91e000496bc004bbe201b6b4ec0042fa60064eb20003219a01f8b0c401004fe009048ac01c09cc0075d52401115a1011fd22402624bc003ac80401c307b004365a4008ccf000100220017eb12003556200021a45007ec9d002e03a500523f20017632b (by decide +kernel),
   highBlockForcedMake (445, 59555806633185190) 32 0x38477801411670090db0403e18900001af0400713160076545404860a900a4b2f8008ae920184f780005a6a20018f0c800c8ff500b38ee000f2b0f00b12ddc0357d0e00269b1402513010002b5a404109060133650c00b6d5b00465a4c00fe50100191f8402c65930072026400a0b7b0007e43c0172e20 (by decide +kernel),
   highBlockForcedMake (448, 48993809111279410) 32 0x51c54002dd73700838544007527a013b156400dd9f000577650070e8cf002f82a80b42763008894f8005027400cc5e000183a4b007b3b44001a61b00a55c4400efcad0153810c03ef25c000425f4058ffa6000cbf84003d3b40141c63c01194c70036504c00a9b7a00615cd4017b552009f7190010f14c (by decide +kernel),
   highBlockForcedMake (451, 40304941985202806) 32 0x18e3801c842d003f7c880110cf6002d8d2c086eacb000425b001d9a1000cd83540399bad001382a00039921001d858801114b101087200002e25d0004af1c008093f007793b4004d0f00020becc0177833002e3e2400d95190018b27404dbbdf00c95da002b0d8e003ebf7004a5ed9015dc4640342269 (by decide +kernel),
   highBlockForcedMake (453, 66314025298211494) 32 0x290a740365f13007841a80111ae80047566c013788a003eee80024c97b00a2e800006d52b0246e5100211155002bf3f0001863e00d80ed000a619f00815768035d80e0018e63003a242100c637340143b4f007bc66c02b4115004a6a6c00fbc0d0004eaf000c06af001c1fa8020e6f3000f9a24012bb5c (by decide +kernel),
   highBlockForcedMake (456, 54553483203949418) 32 0x9f384019b6d000c3c854004d87600c42ee005c2c7400d57e94003f173001c3c6c0479fe8000e4da401f3419002056c405d070a004de71c001383701d794ac017f96102af771c046eef20016b56803d1015001d881000818820035f930014d8e20059cfa0003f5ed0005ecb001852730061d0d4003bae5 (by decide +kernel),
   highBlockForcedMake (459, 44878628861696574) 32 0x10204c009d85200240b8805496d8012faca00061bee0003115c019efc9000880040098639006a396001ca57e00400ca8013e08c00d38ac800af762014a7990018d3db001d089c02c180100142d4401edc500127fa4404d0fc7008efb6800bf4e6001d28f4032366000c634ac014abe3001bc72c02fee7f (by decide +kernel),
   highBlockForcedMake (462, 36919573420750776) 32 0xd38838007de840164a8940197c3900f24e5004549680028872800e68d7001e1cb0003243f00aa789c0091bdf004c97d4039199d0012f884030a3160050307c0075cd400785bbc00ddb70003ff300018b6080028f10002ceed301594c100387ec7009a49a80316f2d00197d4400150b7002b83a4003fcdf (by decide +kernel),
   highBlockForcedMake (464, 60744052843983377) 32 0xee4ee80340f4f004087e80063f2600065cc4047c25c002d1d8c00a1adf0002a56800cc4710092666c01be26e01a6df8c00d3c480055efe4038166100876d7004abbc30161393c047cde200b133d80216fad000431900013a59000576c004c5d580098ef9000a0fcd0018543004681a401c534c8024d867 (by decide +kernel),
   highBlockForcedMake (467, 49971324341450242) 32 0x1adacd806de51800320b2405814400073c270005d38200039f78028a30400830804014f9a3001ab2a4000b92700050d94015ba9602b1b95c000e6bb00e30a0c00f0acf00c876e0014774500109acc03e1664004d169c0a7756600397dd0015a038006eb968004662e015081bc01e26ac0013c2ec030a36a (by decide +kernel),
   highBlockForcedMake (470, 41109098578787954) 32 0x2cdc84005c5fb00309c7c009040b00e70808051747d024737f40223f9600ac746c0017a6f00652cb4009c13400c48e0c020dd6e00679d94023611c007d1458022873f0032241c007f92800406ac402abd990054b754004747d0051c124001531800b43f7c019e1d60050c438011b7bb006807ec02fcf41 (by decide +kernel),
   highBlockForcedMake (472, 67637110211974849) 32 0x38bd0022b9c100b728300788f260020f248033651800151dec00071b2016426f403c5b36004b61580031ff60065797c005ad28017cf3600482842004629dc027eb9100b1065c00efb0100c3629c001a9060006d994000cc4d00035e34039c793002500a002410ef00593764017712b0155cba8007a666 (by decide +kernel),
   highBlockForcedMake (475, 55641924002043070) 32 0xa80380325b6600c57820012db91024e7b8000c7688002b09b4002d05500190c7c00c44cf003c9054031ea9800b8e98c001656400648c9005caa24013ac3d400895680016f6cc001f8c40014e69402ccbc2001f48ec03001ae0043e6d403264f6001a8050032708300548f9800039bd00b2dd080183c8e (by decide +kernel),
   highBlockForcedMake (478, 45774038792405408) 32 0x477e2401bd36d01705bec00e3b2b005e6a1c016d28f0053df34036e6c800ce69d400d7968003ee50c01fe7e8016cc4e40150ff20094b118010800f002e5e0004465be007373e4012ce99000d9d4401ee6e202957e5802e2871008193c40085cde01fa0fa407a3849003da670017a34f010646a40105283 (by decide +kernel),
   highBlockForcedMake (481, 37656185779839336) 32 0x6bf70c018edb8006aeedc0033a30005fd28c03ca3d00014731c064181a0006ce180267a9300224b8001bed20001dc13806b7879014ee7440fe587e003827540434cca016d4210006ec96006a9350068dbc800aadb580055d9900726d9c072eed300094000017313b00be56680024ddb008337dc0039bb1 (by decide +kernel),
   highBlockForcedMake (483, 61956006718858265) 32 0x122121c01115f801509fa403e87e1001e2c1c01944520059c0a005c5567016227b803a8352011e958c009be6a001e13e4004373200c34df800f93b5002f137802cbf8d003b6dc000ccbcc003c91b004506ca0003f1340163f510062b6d0000b6b00016e0b40799a6d00c7870001fcb91019af3880164ad8 (by decide +kernel),
   highBlockForcedMake (486, 50968342770954799) 32 0x12a281400e75520040c5300124383004a863801b058d004c0c4c01381240089ce1000630af00f869d800065e5008809600061b300045a940003a0a1003a0f58001f90d0013fc90058058800aaec24030501c0015a6e400dfe82004057c80288d8300edb51802b991f00b9d6280100db8004853a80162532 (by decide +kernel),
   highBlockForcedMake (489, 41929299552916902) 32 0x12030c0046c2a3017e15f400365880024dde40399501007e12f00125af50336eb7800a614100b0396c01b07410016eb9c00de19500a008480067c8d01079b38001f29400031af40242d6700155fd00273ad7007210e80337e17002a285002f785b0105160c00af2f700edd928011ed84001395640a88b1f (by decide +kernel),
   highBlockForcedMake (491, 68986593066161151) 32 0x9eaa940197cb3013dbd70014501000bb34ac047b25c0015722c00e778d0037d464012088b00b0d5dc01c7fca004e3bf800146c8007fb8ec026000200160d3c00856df006d74ac01e46b100a6eb1c08998f700a2942805e1a14006d9b38011435401971f7804e8bb8012516e002bbffd0022f76c02a7471 (by decide +kernel),
   highBlockForcedMake (494, 56752081165460744) 32 0xb09fe0000683e0234020003c3d53000e82700083b0e001a6f1c013204f0017dd7402a43d6009bdd2400642f400582118051d48501ce6cb802daf540032f6f803e21b20013dcf0003796200cf7c5c032f8a90072251400ae6bd001db8a800640a30155df5000c6cce0033a25000ad863008e238c0142e52 (by decide +kernel),
   highBlockForcedMake (497, 46687313773013223) 32 0x107d6b002095ad022f8e0c00c6348001f9ac4003ec0700879b40086bcd1006cfcc8010c2d900a8a96c003fa15003d537402bf9c600aab7a00502666013032b401bbbff0000d9d005623e1004816a0022f519026659b000141420002da3003bcaa700361fec02fe86a0107ed20009cdb400738d0800c165d (by decide +kernel),
   highBlockForcedMake (500, 38407494889656248) 32 0xb066980159cea0077e0a401a23ec000c17f002f4eec000ea4a80fa961300546de4002d68c003f368c010199f015df86c07625210011991c0359e110082c3c00165b4600b506440080585001200dc018590f00d673dc03d94a100975d2c047c30b011530c007c1222002fc8e005b6158002b97600221778 (by decide +kernel),
   highBlockForcedMake (502, 63192141268647888) 32 0x1816c053c7a7006abf0c017f3c90039efe80249dc5009436c4018fd08009ca8880572a2e0024c11001331ca00b15f780282107010fabc800d066d001b5aac024d3c60012b1d0011dcc400105bcc0192e3001fdfd3800736cd0090e03801506ca00fada08019db53018b9c840352da200835e30013c86d (by decide +kernel),
   highBlockForcedMake (505, 51985253523944315) 32 0x135cb7002eb7b800d6777c039641b00e12eec056428b0009f2fc030b07f003b6ff00013d6b006506a0000dbf4003dd2a8005b0ce001f9fb0000340600998ff0016b497030a427405320350075541800248670190695c02c0ac8000239f00037258025dba2c02b72f1000d8064052841700089c4c01fe7f9 (by decide +kernel),
   highBlockForcedMake (508, 42765865022041352) 32 0xe7dab8010d3ba009bd7e80197022012752a4003ab9b010f326001910720249d5c0029fa3600ccb98c003d25500e62b4c0069c230026e298023e0d600779fcc03d8736003e6fb00109ce600254cbc0072fb8000cefdc0120c8a0056d2b003cb25b001e0c180addb8600a9b5fc017b302022472ac0897515 (by decide +kernel),
   highBlockForcedMake (510, 70363000547494229) 32 0x1c0a5c000c01f008df27806255290044de280e0306901bbda5003963f000048f60004819900b947840062ec400950a40001e8ae004d9cd8025a4e000f4ded402a5724019bc64c036c99f01584c4800d86b80095d1380589cb901bcbdac04b42b6020f267800f179f0049636405db735001c2ee0005ef74 (by decide +kernel),
   highBlockForcedMake (513, 57884387975023685) 32 0xdaf13c007fe630033e04c00327e4011ffc5803b048701b295c80216d3801410a9c00cb18600ceaa2401b59140000fd740273d200251013401504f202639804018ae90004dcb340032912005d0b200b5c4d1002c5cf8049a4db003b2f3000aeec9003a77480147ebc018404a801b0e96007cdc80028a3bb (by decide +kernel),
   highBlockForcedMake (516, 47618810243622970) 32 0x181455405c7d71008629b407fb125011a61100681d970025469801fd6be01c382e800cbce300190dd4025b6740032e19800f7cec000ccf3c007f29d01346f2001990610047121c0b931f100493b0401f8d3801feb9a4000ef640020ed5c033a5fa000b32fc00aa1cd006097dc02436fd047ff2cc013af08 (by decide +kernel),
   highBlockForcedMake (519, 39173793976997545) 32 0x160cb4c05d5f080046b0f403a85d3008c72e4000ca4600f5069805e85cd010dce7402101e2005099a0002980c002955480a3834e03eb8dfc02505b900df615403403fb0043bddc029204500271eec00ad1d1003e18f80175dcc00fe5d2402dea660022f1e404b46da00c2642400596b8005ce36800508e4 (by decide +kernel),
   highBlockForcedMake (521, 64452938941613235) 32 0x5c5894040a2fd0051bc0801c6253006848b40020e8a0012d3ec0153b560018b89c01439d0007b09240970e1e00bf9694002a00300cfb95001789f2015d28440098eff01292ee000c9bef01b6a11003e5a4d0257e4e4018f9c30023a66c00e6a760090c83402d80ee0085db2c01a5e8e0033a8d002d670b (by decide +kernel),
   highBlockForcedMake (524, 53022453488301604) 32 0x2542e1c02e90ff00b3941c0d4b33c000b7db0042f9bd00795a7009aa76100e685dc01661dc040d53b401b53cd006eec7c04eccb00025c228031718d0051f48003107340062921c0301db400dd35e802a53f600703a6002a3e39006c78c001e34c3002629ec00e589402280d40035351200c2b76800e5c6b (by decide +kernel),
   highBlockForcedMake (527, 43619121487476101) 32 0x5e5ee801c3784009c326402b630f004945f80347284015c90e80223d060178016c01e500d004f2b580d9845500a192b403370f6015006f4022405f00464e5c00f9ba90062bccc02554260041d10802d86d1012c7c9800196bf0036fb00012135000134068020fef800620430013e53e058f45dc0432655 (by decide +kernel),
   highBlockForcedMake (529, 71766869851051988) 32 0x234b30c06c7d1c01df97b4016c7be0094580401826260138c3f801e11520045b38c04d025d004308540294956005d6edc02da630034efde404d437e0212ed8402b6ca7005d6a0c01acc44008dd96000d3e3c00c2ebbc002f63a00bf224c0246fc000bf14a802c2c6700357ee4013a88d007a22b002130cb (by decide +kernel),
   highBlockForcedMake (532, 59039286356290314) 32 0x160b9e002cbf8201396948051507600ee35cc03066680084a330029849401a31154029055a0057f6e004230d8001de1d402aa786008c95b001bd884014a37f404a112f001f6b900118e62000956480386eaf0020306c01e270e00c39178014866800a045840426ff800513a9c07bb57d002e021c01b65a7 (by decide +kernel),
   highBlockForcedMake (535, 48568891755963263) 32 0xc0aca00315c7e0001fe18068500e027f68fc025b68e005c389000817a60111288400f36ee01817a04040bddf006fcd5003659cd007671dc16c85ea009f59a80101fcc035c8534012f5fd001b96f40091e710028a71403b95480068a4fc0066b61016b7c1808d7025013fe2a00114b6600b06368041e0b7 (by decide +kernel),
   highBlockForcedMake (538, 39955382119064933) 32 0x3c7a004e43ef006172640258aeb0229fb0c01e28e300bbd02000fa51601170f2418b370700d9303400d82830042f834029f494016c12f8032c197016aa154037c53c0144f0d80094757009c5f0c09477280108e4ac00fe4ca00c511740731ffd00ec8308035285301522cbc017e10500044da4044741b (by decide +kernel),
   highBlockForcedMake (540, 65738891811731924) 32 0x68e6f0000989c02cd62c0011baff00bdf270081ef2f0024eaa000f96a60283621c03d72d20146b1b001602300031f57c04b60a802cda04001db7a10022dbac072e2b201373ff4002ef5a00da926802feb7d01ec699c025ae940279aee0069d99f0056fb38046cd00007986a4028640e0032b4e80583969 (by decide +kernel),
   highBlockForcedMake (543, 54080347470541624) 32 0x4f84fc0a44be8000c76d001ef68c010065b8016167d006e840808ad0fb000a7868028a08e019ab9240598c0c00899c3002eda340019a8f0000729400d9081c00c657b021306d40389d42014365cc01763bd000ac3580013c3a000d184803d886c002a9a7c023c1c1000a1db001895f601fdcb2004c4bab (by decide +kernel),
   highBlockForcedMake (546, 44489401964828551) 32 0x14a044400162df001b9214022d32d0086171c028d50800bfddc803a75b701ea01f0022f717019468cc05280870031ca300359a93013fcc6c052539000284e840054baf00262fe404b1ad502895e80009aff20000e6b4017ea1e00258c300336292024fc3200222c0d003693e400b145f00495af002af504 (by decide +kernel),
   highBlockForcedMake (549, 36599374444963555) 32 0x1dd2cc80413b1f0013347403ce1ff0027ded0016af78008519f80b841370236b39c01d6bde01c1b35c023148401053c90015c0db0049df3c00f0e44003f9494029aef4001db69406f759501717bf400dd7da004211a40262eb60035b30800e465e001a888004c61e7001ea6b40502b8f007465b001dcd79 (by decide +kernel),
   highBlockForcedMake (551, 60217227052034322) 32 0xbc036406e23d5001519ec02e5cb80044e268050237f02ea043c0065dd0007271d003e848d0075b864081382d0034963401dc4ff0021b1ac0017488018d4bf80183485003549bc006f74b004282640cdbae0015b990c0469eb3014a7ec8025bd250028378001d34f100cfef90036902b0080dbc80743fc4 (by decide +kernel),
   highBlockForcedMake (554, 49537929115278145) 32 0x109bd6c03acdd300cbee6804f6f180050d7f404c6db702a3e6b001bdbdb0082fc2001ffea604d0c93c01a53b10011b774005239e01cb457c0320ba90035863c01041ce01768e8000aa540003107e80146af600457f00005d09000008670030f1f400489154025d0090003bbc4045f39c01cc59bc02dbd36 (by decide +kernel),
   highBlockForcedMake (557, 40752564360191982) 32 0x363a1802a974c0081e5800171df50120ff5003a21f9004d695c008f0ae00760d00030e714004096e802dd58b00fb3fa800dfd6c000bf1300480c7600f92d8c03c3c3c00049c800dd18e4002f40940008ec5004a19d0024202d029374680d67aeb009c774c03dad510024723c0420a3f00456ddc0105702 (by decide +kernel),
   highBlockForcedMake (559, 67050501770748666) 32 0x9debc001097b902b54f4001e97ee0191ee7c01b2d8f01004c10007dd8f00017f480094694001ebeb801a6bb50009a9b40212bf901486fe4057cc3400c632f80219675005505c001ebfe9013cc0ac009822a0219ff2c002a25001400e10012590f00628eec030f22a015c1ec403d1ed5002d6b140024ec0 (by decide +kernel),
   highBlockForcedMake (562, 55159348353802477) 32 0x23a9b5401e2688003399500234b420082d2bc00b7f43015a9d940343ca5017a460c00e5ac2004b268c0229a4d01f9bf64037af70004b6c780002318008d62c4081ebab00631a680808ace017796cc0178313032c7ff40076f1601001c7402c183d01f14d88036350000163ec802336e600b5f6640a0cafd (by decide +kernel),
   highBlockForcedMake (565, 45377046113970638) 32 0x32beb0066512b00d43ad80102b14006921cc088e51400669e7c03b4401014c97a405057d2007048400502f1a0033036c0171f46028ba554013a00b00401d7800665e800093e00013453700db88c000e69bc0082edec02a0bee00c305900aec727014f06e0008679d02e3449c032c520017d86e4048ccb7 (by decide +kernel),
   highBlockForcedMake (568, 37329598254535447) 32 0xa3a1d001c27db00289f680175b92009fd16800ded3202eb6ccc0281895001829c80054a3b0166f6ac01ab2780070394c0d550dd029e543c061a1530019d800094e3f800381da40132cc00149386c00a8a690024666c024c02f005e5dbc053b3a8010f2850011976c008f83bc0106990004d7e20033f482 (by decide +kernel),
   highBlockForcedMake (570, 61418669798164180) 32 0x1bc07f80103b3000034ec4064b793016fa710030542c01716a6c0436e880051c03800894800253e11808b419701265314011fae90347da50052c7000227f048001b6cf0133183c032f1ea006989d40058a1701cb387c03fc67a0074573400d205d022ae1f80340317004820740020510011f6af80557585 (by decide +kernel),
   highBlockForcedMake (573, 50526300525047931) 32 0x4929c8081abdf001bf37c01dec4d006d57a0003257300dddc7c0235184021346f80186a3900839f20042094f004b4ee00e283c2002af558028c48f01551ef409467a800d3316c07758d400b525b003bd96b002156bc0028ffa007e760c010a6980123794c05a6b180022071c02a9bcb0152554c00c496b (by decide +kernel),
   highBlockForcedMake (576, 41565651830899238) 32 0x1bef30c01d8072009aaf84049c45c00d43f140252e9501af516402a0bb800ab387803ecdfc00ef17e0032d5a9002aadf807d200301128ba404f8c6c0122a40c042ce4900298d580c75f9d0386b12805b714a003c11d402f1d7d021a2c480f28c5b009c99b8017e93200929098028c76000173b8406f455c (by decide +kernel),
   highBlockForcedMake (578, 68388280724057545) 32 0x4053f80588a340050454000bd3b2003a941c02000fc0011055803f4e89003ba30400f0e4f008a7abc047a2ff0040ea3402876620226016808987930173058c005b9f70030f98408a5dc3024f15d401cb4ab00290d7c05feff6016616180080826007dcfc400c6943013f72780182b6601e251440356c47 (by decide +kernel),
   highBlockForcedMake (581, 56259877258988712) 32 0x1b87948008e06e023e9dac03bd43e00ebf7d804acd0a000c4cec077e61e02915634009f3bb020dbc4810da5440002ccdc09004e6002f010800c78360416f4a000cca8500e0095802a11140267b07000f7f1500e46df8027bf6801151d84036b52d009b026c02b719c00003d7001f062600fc0770079ae4c (by decide +kernel),
   highBlockForcedMake (584, 46282400371603935) 32 0x5c6a2800bffb00024a4c00350e42018bc71400f201f02b3601007d8e250137fbd001897a300657c640ab7ccb00936c64014359801b7dd680449ef10380a44c00ccbe800b66ad805de6180005befc032e741006472d8042ba4000a9a12404f168e005e06400068d0f01701a4007a99160051d13402fa621 (by decide +kernel),
   highBlockForcedMake (587, 38074391351701792) 32 0x11f0cd0027514200a990a803b4c1200a847d4012d56f000856080933916005093340127ac906be300002fb62d0051ef7007aa8ba01979ce403723f100949130002532a023cff98003871d0058742000bbf5a00236c3001dbde000149e18029591a00ce07b400a6cb40020fda00211d790098d7880240999 (by decide +kernel),
   highBlockForcedMake (589, 62644083503152397) 32 0xb61468099f5e80048eedc0674f830129b6ec022aa360070e57c003a25a003172b00064ca7003e16b0004422d01708b0c086901f01835cf402df3550083c1bc032156000598378052775c006b231005a4b75065cae9400cb0cb0050aaac021e7e20173f938024b3c7002ad4740a86bcb0002ea6804d79dd (by decide +kernel),
   highBlockForcedMake (592, 51534391734597332) 32 0x6f002403d3f61017cc9a00075cd70010ede00982daa01fa7ff400d63b0012eb46002c74b201fb34e8049485a00e6bf5802134b90114e65c0645250019c0e30017f25301309bd0000382b0011f84000901a905a864c4050b116007443f800ba3de00b1f918004120800798344034b8ad010535b003a5339 (by decide +kernel),
   highBlockForcedMake (595, 42394961869324632) 32 0x57039001aff530125095804779e0002592a4020f6550060b94c03cd3350016ed4c019c9310042a46003c4caf00f6d36c00feeed01442f74038072400dec8f402c779201d8f37401cd38d0275bc38000312e004a2b9407ab7a20176904401ab77c01aaf3d001b8366002418fc05fbb290043dd600065047 (by decide +kernel),
   highBlockForcedMake (597, 69752750790492397) 32 0xa35490012ca7401c0d5a80250cc7000b387c0198679012b07000e2f1e900499dc001d5c2f003d891800c3ae80059ec5403626ab003595d808dc1960043e1d0051d87a01166354031446000ded65804dc0260001b76c03893e3006cc1d005f3a8c00f49d4404aca3a00a212980313bf703ffcc40029993f (by decide +kernel),
   highBlockForcedMake (600, 57382363709129646) 32 0x151b720051ac51008acd34005b41a00021c7c00abdec014b347405be0b204b5ca5004623fb001a7e7809f993a002bc2d802465d201f50e8c00a29cc0042fd280d64268002db058067b57300083e20038238f015fb178080836a007557f002fc736013c4dec04be865001e37380f3ba57009e00c00051c41 (by decide +kernel),
   highBlockForcedMake (603, 47205818086469688) 32 0x17d2a2803b9d040347fce4041b4160398f43005e42bb01ccec1003bd07f0105fdc00152e6000fe2528017113f0113b004010284f01713e280da4e20027a7fa8007fde608b1dd8011bc5070195a33802a72f7001c674801ea4bd0407960804c60eb000a579c035a1700010edec02394e40101276800d3d90 (by decide +kernel),
   highBlockForcedMake (606, 38834044420138234) 32 0xdced2c0f61f9800fa49840203ffe0030761c06d5bec0001a6d801f6f1500098638019a4f80047d54005b3fde001e34d00036ed300276110027f19a00b0c38405f1eae02887e3000bbcf7004130cc0592c63006c96d80574a6002aadda4030ae940082da9809de04301b05158009dee10174f9dc0004518 (by decide +kernel),
   highBlockForcedMake (608, 63893946431044777) 32 0x7f67c8032b713000d296c017c91100aeb2f014d1a6200d76db0003c0de004fbd78032ab09005c89a4004278300679b3805d2d0b0068fa8c006c82101be409403b31eb02664a1c0155b5f00a5b62802f5a1800e92b940440de10086ba280abb607019fc868009a77800627f380974fe300b91b2c094564e (by decide +kernel),
   highBlockForcedMake (611, 52562596189648790) 32 0x62541802125b801aa5ab80251ee00166b09c05a407302be570c0144e640006568c033830c013fe4c00a182dc00b7225400b07a303ea8f94004cdec001bf4ec01898ef00140f240b2a51f0029ffc0018993305db17e40cbd1a701f2409c014f1e8001dd5b8010a6460326a730002214b017663d001170f2 (by decide +kernel),
   highBlockForcedMake (614, 43240818145076733) 32 0x1df5400c5e24e0069a3f004b28ec0040a6c40ff7d5502591120037789f00d4ffb0038d6d401c1342402d1b24006846680595388009bb6880f08240007ab3b4022985300d25f10089ffbd020c7d50007e837012549000034414004bb9fc00a1ac70092718c05e3fad02344228030db17011160e8038e205 (by decide +kernel),
   highBlockForcedMake (616, 71144444506103477) 32 0x109c1404c35350123bc28110ec53020585e806882470279fe2c0af395501c70204043d99401a1f17406afa7b003237b81e05be6006fe47405ebe23010e6e38006c9b4005cb100027cb4c004d374c0dfce900449352000ccf1205406c3c0331e4d00c17fa0002f5f80018379401c62b5006c4980011b536 (by decide +kernel),
   highBlockForcedMake (619, 58527245797016994) 32 0xc0de6c04e001b03699710034ee71012c4a1c0434e62009a6a80027a9550074a2d002d7d450066f0400007819019ab4a402b8eb40051d24c08ef1dd011c77f00156af000281eec074bc26067790f004a2080009aa0e800c079b0016aad4113eccd004ba3e000379b10039509c08c957200d3a6d804d8c43 (by decide +kernel),
   highBlockForcedMake (622, 48147659657256519) 32 0x163aa4c021aad700af9824079ff1c00210c6800548d6004dcb48165f42e007627cc039ad5c018dcac8009fd2800387bb80121db20187441000ce44c006b91280156efe00f5e02804efed800041f8c02c413e00a73b84073e80e03043e9c007712c009ec4fc00e572f00f36e0804187a5000965400014b80 (by decide +kernel),
   highBlockForcedMake (625, 39608853943186243) 32 0x5a5fe8002e42f0244c18400e24f0014a8f78034198f005715280890a2e0146c5240aac23501cbc2980a2a87a00f8e90c04b6e6101565a3402ca0d4006fa3d006ec0f600cea948059b36300f754b0000562d00d841cc059552b006044e000d295b00cb4dc80dca0c8000bc9dc01510fc00c28d2c0757579 (by decide +kernel),
   highBlockForcedMake (627, 65168746388121121) 32 0x1ccfd408efc7e01f74430094d48b02bbb0bc10762070257abe80cf45ec00eec5d4091a5590087dfe809778e201020308135d6f904d2034c072bd23022eb740074ea7200c81b98029f61f01dd0f480406845003d43780863f2b021eeeb006b519f024ad3800de1f5c00d03c74030df4e0052e6a80231a0a (by decide +kernel),
   highBlockForcedMake (630, 53611315185879523) 32 0x20fa79405211c7014dc7e803b081f023a35d807237bd002e286001eec98001dba480215a7703a8a2480aea0c700030730000df5100a4dc9c00d665201b42e9c03b81ca0024c8ec00ec3b200ce01b4091c29f000096c400b54b7002f5ce008ee7490178443c0936abe006f0f841213907004048a00210a49 (by decide +kernel),
   highBlockForcedMake (633, 44103550785559030) 32 0x1a47d040d38c1203e868340306f3301515a1002cfb6c01b6d7240be9d340217906807aca2e00f38ea0004e96200b94d7000f29100193b95401caea201a5bbd80c72488020df5e804e1c9502603b100521ed7006ebd5c0033ed705a850a800cec18003ba714059a5d20210d73000d2c5e026fbd4802fa506 (by decide +kernel),
   highBlockForcedMake (636, 36281952515999890) 32 0x38b608c034127702b16b90007ccb9000f9a70016f606004238e80eaabe7000c1b10062fa590069349804ea7160041d6b411ee2680162ac34015728b03001570028dbc3013965b00979063031d2ee0056d247001d64080aad6b500270a5406f66d6012f51ec0934c8f00791fa800158a300eaadbc005308f (by decide +kernel),
   highBlockForcedMake (638, 59694970356187158) 32 0x21fc9b00174c400292578000789cd01344f300ce692a015b0748038619a01bfadf401d54110055a8ec03ee5e601da996c00203a00365a0b4105d0c1039d48780046a9900583064022fa9502cc9f3c04ba0ac000ec09405197c0000bc95c0708bae011370640bcfa270314574000fd7c801bc27e404b0350 (by decide +kernel),
   highBlockForcedMake (641, 49108292673259650) 32 0xc25f1002350180099df9406ca8a2003cf37000aa07c0013e6c0060c7ab013d2abc017405f05a4a0e408a011a00e5567c04bfb2500b8829c00e0a1401ea886005cedf20156cf480b4e378004bacb8058d0db02fcdaf00a6f67604200e94000bbeb0055cb58039b4d5008f49a800971dc001d86e40a07dcd (by decide +kernel),
   highBlockForcedMake (644, 40399122319566937) 32 0x63d6fa0004fcfc02527564068447002772ed00108c4a00278c1400099e90045161c04ef68600aeca5c061b56302a6423c021cd1d0241eb3c065abbd00297a9404c193a0020b334009be44016514ec0a02d900058f16c0445e83019a11a400fd6b5000096e0011cdbd000ece14003a8620344d6400810cab (by decide +kernel),
   highBlockForcedMake (646, 66468980913279986) 32 0x6e52405596a601fbe14800ba6d3006f7ce80de91ed01b2c31006a1ea80121bb8002c41050018a76000e509f01f90380114204501ac324405affb500561f1407f088e012d39d805ffdde0059cd0c03c6fb002b458e00eddb0a00d8e668160fca201f19dcc040136402ce11240eab4a6003b06dc0e031e5 (by decide +kernel),
   highBlockForcedMake (649, 54680958025542323) 32 0x67f2fc0280eca00b753f005f709400ec6ea40b4b5bf0329dad003f5676003652e40219b9d0077576003406dc005235c40436e860001b92809ea32d01da09d003c003a033dee9c004ab22007782c4030a68700f7dba801cacd9006c00140303b9602eff8d80eed491007bff3405a4d140541822809c454b (by decide +kernel),
   highBlockForcedMake (652, 44983496504814637) 32 0x3ce5d5c0151a8000147f3000a59cc009216cc04b032400fc87040d2c64f005b57b800db27000e00ae8003e98501cce498004a76300f0658c06f748500e26024046f6c1028d6000049ff010062a5201b2305d00c4625c039551501d7e6ac01e557a007da6cc017802c00e9cf5002f4c3500d893c400cc72d (by decide +kernel),
   highBlockForcedMake (655, 37005843183169094) 32 0x294560c04e1d0300cf537c0743a54017f27a403eb557010a0b6c01cf7950197213800cc5df002fd54c0bbf69c0305189408436a900a8cd34117e9f800edfdb0054f01f004fd4b8000b3d200dfca78046ae9704aedffc054fea500073a04074597e00c86d5c05baefd009dbf7c0695b9b008e001803f550f (by decide +kernel),
   highBlockForcedMake (657, 60885993135314883) 32 0x350df1401ee87d03da37900880b4104dce04c0f8f54d025d776008594fd0835feb4002264002b34cc01b7a9f50153dbd010e153500be4c6c00184ef00e9ba2401947410033f2681149630028ca72c0558872020f549c0231bc305a53700116cd6d003e982c08545930159daa000198c70237321c002a790 (by decide +kernel),
   highBlockForcedMake (660, 50088092057846513) 32 0x10e0ad0008464e00f0463c01a749307893d5804e518c022362c000cf0c90198a4a00b083540167f0ac057b915058cd134056c6170070157c02c46c701a498e8005676f0049cce404161360120b9b80b8a2c000bb72400969b29000f4e1c095c8f100d22b2405b6abe0212d2c8037098500137a780cbb091 (by decide +kernel),
   highBlockForcedMake (663, 41205157981403634) 32 0x1cdd04089f487002da8ec0a2c26b049257e8041f7ee02ed3f04050036c00df7fb806c6708028c02e000559220032bc2c05e0af3025e88c8036334503f48fdc08964ee0021320402458240015599802f18cd01057c0416304a700c25d6c02849d60214f91011430a600a6872c045954f008c0e0c086a851 (by decide +kernel),
   highBlockForcedMake (665, 67795157472222142) 32 0x1993b300032c8d0148e138024d47800e6df20034fc4903ec1124037780e02955114013edb80027cca0090c6f000b4437004889930076cbe002c61f401812ed80062d8204e12aec021837c02aeab20005c9cc0169961c00a02a5007504d002f352000c04470000913502c05aec024939f02ae06540223f88 (by decide +kernel),
   highBlockForcedMake (668, 55771942177211262) 32 0xa1e5a400fd2780085c680098c53e006f078000e7a56006137f402cb3a4037653bc023b72b016a667805bc13b01b5ec84025439d0457f3fc00737b2010597e803b0f1800e3e804058174301da832802b2d8901116eec02e434d0019633c042411e011c548c070ced6012bc64c02a2f6d008da4380098315 (by decide +kernel),
   highBlockForcedMake (671, 45880998734941687) 32 0x2b2e84c03267c300d21430058578a027b4da400aa3e2000934e4023e11000a6c0d8033cc64006d181802c1bee034a1d00086901d003107f408a540b00e8b7d8037e89f00b941b0019ec9100baa1a4038899d005a87b00716e9c00ce4310015357801bc3440077e4a901deacf404bf46f015e2a000318638 (by decide +kernel),
   highBlockForcedMake (674, 37744176780271119) 32 0x305a76405eb607000415900a15be90216be7c03540b900758dec0246adf00ec26280804f0801a6f08c0694d6a00b07fa40212cdd03c7ab1810bf96c00a28f100a8934200745d7c03f7efc037c163405d23c702099f8802b3edc03bd35bc017b4c400b6b20c13fab4701b43ff409790aa01bc47e00179f8b (by decide +kernel),
   highBlockForcedMake (676, 62100778976086432) 32 0x1eff7440120d3901807f4001b55ca00cfe02802f16df003e655c00b6c1a01ddbc040005e77000bf26010ab68e0203a65c04858590083340804b6c880096aab402e4d7703df52e001e128e03cb945c07339bd018c964c01b7d7f0096c8a404940e9008630f801a059802f142d01b2432700e3aa5403f3829 (by decide +kernel),
   highBlockForcedMake (679, 51087440214784797) 32 0x1e08898006bdcb001a49d004f1eef001bb208060b9290004bfe4026ed6503ac100006471c701179c380127b12001d7d4c049708206d3c27803d9c2c000c01c80096b41038daa2c0c75c200036fc540a9d29703722ff405fed0700076a7002a42920074cea8037354a02db2a740bfd88101038ae402e9930 (by decide +kernel),
   highBlockForcedMake (682, 42027275514599150) 32 0x48648c051d4b1006e2ce8028fad30071022401f42a90217d6600061e440153e2a403c8a07004e86e8051badb0239e83004748ca00bd77f00bb6f9b03b1be8c03326030071ece0062c3930048977c025aad9038a8ef80060701025b9bf0076fc7306de431c02b247a012ffd040dee03f00d410e800c0d15 (by decide +kernel),
   highBlockForcedMake (684, 69147793655508194) 32 0x195215803182770029267014f1fcb003a137010ec20f00aec26404bec7301d7ca4403279140049906c021839301ad753009cf38b0068a0040132b2903896e9814f26ee006aaa280120b810246e8ec07e148500f5d7f02139dc6002a50c0018e2f900eab0b009705840062c0fc0db2420018a3ed8000f468 (by decide +kernel),
   highBlockForcedMake (687, 56884693438714615) 32 0x33535d4001001a0059804c07444ce03fa84e413411cd00128708007b2d60170d9e802db1690279c0680238a7a00eaa8f003f4505006d99d4056749b005552340a0af43005d0ed40bfa23d00f478a80a19df9004adac8080a83103161f2400c325001bd561c00218cb01225164002a3060091439001387ce (by decide +kernel),
   highBlockForcedMake (690, 46796407760130724) 32 0x2009d9004ab358013620900ea938b0100fad808c25c601283cbc081f858005095e81a9652500cc2bb002a5e1202539a2405a872500a524a414a529d01c6f40800f3f36001d2908018db0300a7fff408477e20138c3681ec29a202e2a73c0099e460114f18c0376d6d013df0e406f8b2800f452e8001694b (by decide +kernel),
   highBlockForcedMake (693, 38497241469917408) 32 0x4d4d3402e583e007d0a0c001b95a002baefc0b4b10b01d4174c1a2c256041e8488057d23c00268c6402bc2470066d1bc031ffa20091d27c011aeeb00123c9c0f355ec0219279803d73a7005809ac145578a051132e8013ca570106f9ac0427025011b3ff400988e000550308018eff900522494006fd8e (by decide +kernel),
   highBlockForcedMake (695, 63339801994621674) 32 0xbeb67404dac71010771240e05058007b1670011817506e6b3640660d0e004ebc600fb1587019e20540c9813004c276d80eeeb040399b2e021e72ef00a8684402da3310280a81804550e6002abe500665a4d0156e704041e0450002884000a64580238ccb406426900302d58c0477fa5033681a0081cf76 (by decide +kernel),
   highBlockForcedMake (698, 52106727177489983) 32 0x40cbd8808e868e003e2e30013292a0387ad60031cce50169ed70033f39400485cb0021c60b043f4f9c046d8ab00ac0cec086bfc704113354027869500757a741093046000d7df8015846400984cc0091b0c40036d00c0ca3c4f03377c1800507050126f9380104e4001253a5c01ab6f0002add24040ab84 (by decide +kernel),
   highBlockForcedMake (701, 42865795781614845) 32 0x2cd90d80066b1204ccc03001b43a008438f2c00cbfc500df96e40c08f3c006ffd540c71985034eb4300510caa036cb1d40238a3400c3324000a273c013c246c019654e011b2d6805878b40033673005936e10069504c0d323760038946014c599501eb37b00220e180172c4f810db19b0149a69c08ddf1d (by decide +kernel),
   highBlockForcedMake (703, 70527417380567923) 32 0x1a31da0045e1fe041a2cf80aefa3b00045e200e6b1cb002bcde804f69870077d16c015334400ec2a280798758003d8128005bfec0078694800dbf9300d71da008da4e4018e72c8045cd5400acdb8800904d7054abda00351f4e0220cd74089dc700093c46c0944a8e01475b40092591503c3bd88018e3be (by decide +kernel),
   highBlockForcedMake (706, 58019646103318522) 32 0x1193e8c04ec7d300018ab404bb1810165ac880b9446d013d497000813920002b95c08d7828017458d80114e21007531d408b058000e69bd401b96140016de58090035f01402d5c05def0b00e4a66401c43cd0129e3940cba850006021a003f544a06a9e5b0045993201c37c3413660a0028351000307bc6 (by decide +kernel),
   highBlockForcedMake (709, 47730080853376304) 32 0x211fe2803f834d003a6308043171006b4430011acb280082ebe404d9bb502ab22f801b612e07560f4c0573a160175d06c06b9db60291369c0174ea40278be380dce4fe00a443a4011025a01dc8eb00660e0301f44b7012edff60033cea817ce823019cc3dc0a9523d0041605c173eec901e35574014829a (by decide +kernel),
   highBlockForcedMake (712, 39265331164085408) 32 0x11dda44009620000fedabc01b9b26010a28980aaef20035529cc098d31e0035c6a00fe1fd8017a0fa80b2094e0055b86c0b0d37900c8944401b79fd00cc4130024bd9e00497dcc0382c1400932d8c00561b50109c704030e34501980f3400aef5400a264881f87e26056c498000df2c40138450c0bbfd76 (by decide +kernel),
   highBlockForcedMake (714, 64603545766515755) 32 0x140869c0235c9000d05f2c0519f0b01147be405a4a6204f16514051c51d00337f1805900d7078115a80bb47e7003d7e6c019d296014a8c6008a018002897a6c081df580276b8e807ebfb60203fa5c03dc3740270d3f80898c4f001328b4102a21f029de20805abbb801418874081fc6400fe9e1808770cb (by decide +kernel),
   highBlockForcedMake (717, 53146350761250613) 32 0x5ef1ec030291902a4b40804726080051499403e022a0168b27c0107ca7003307c01453f05033cc0f80a6048d008140f00d9d1ad02dbb8c80df20ac00a744980b306a7023d61fc082fedb051defcc0fc68750082a268096496d0255f93c09af04503f554d0172b53100a42c600dc580501d83e1802f2f3a (by decide +kernel),
   highBlockForcedMake (720, 43721046046699339) 32 0x1f5e69c00553660014a280034c59708c7f1981b46a2f0171f918093159f0181c9881197f340492b8d8069c537026141c00538b0200227b24053837f0015bb680524aa6026ccc48079856803981a6801f1b0201f34d180340c81004c7b6400f052900f4baa402dbd7b00f0111c03a876a0356353407511c2 (by decide +kernel),
   highBlockForcedMake (722, 71934567097740005) 32 0x1ba049c01838da0028302004ab22700092350009136f100b5a6c1b6a6ee04a8825000a50ee01f5337003ecc4800104b00004fe0d00a39e5c038b42002db0b98099f2280092c7a805d3c8700b7c7a005572dc035bf24806f449300723c8c05bd9aa00681a900b8279c00e7c7501e75f9203a72e9c03871e4 (by decide +kernel),
   highBlockForcedMake (725, 59177243129226401) 32 0x13c23d800a8e5b06de65d40572ba401ad034803fe76300b351a4003ff7602b661d80358f6000409e9404a14ff019d23cc0ea72020070c2f0188f1e700abb7ec1ef731a00f26b38039167d0012fbe8012cee1031d68fc022bca700b92f54021322e000dd2f407008ab02bb0efc05e64480009c494085c8bc (by decide +kernel),
   highBlockForcedMake (728, 48682382415916354) 32 0x96981c012a2b400940ac80fb39e7025f25ac0006bb9029f91b00276e610012e7a4007f73400b88118000c4bd0114b458019297b0459dfd402f55ba001bfa1c03aafac009060f400fd46d07eb60780532d5d04a44e1800c14c603694bf82744502028f72b40478c240076b1540768884024537c403e791c (by decide +kernel),
   highBlockForcedMake (731, 40048745638828875) 32 0x2441e9000869100002ca780dcb75301d8e7800ae47ea0086a3ac0382be80109e6280361e2200515284075f85202477d1c03b60c200e9ed24003297b00a1b0d00aa6d0300cb3a5409fd6ef02b6774400a48f0010bd4dc00181a9032dab640f8090f0283ba301724dc1001e7f3408b707100f05bd00450103 (by decide +kernel),
   highBlockForcedMake (733, 65892503515572838) 32 0x109a5f001e237e02287f3407731cc00a10120052a83e0254a89c0fa34f800df6dc8001c40f014a8bfc04e25010140d7c405a4ea8004ba54404f2d0700b9af6c0327f09004ceaec1d8f2bc0370712801a3e290240624c021766f01886ec00a45f470086e2ec0219418033781a4091fb2401786c9402cdb6f (by decide +kernel),
   highBlockForcedMake (736, 54206716718490769) 32 0x351af8c19918c401ac72040c22d8c005d946401db13b003cf1d001d35190146db380097f7501551ea40bec847024f72b8068e649029e606c038e65800f1460415057ba0023ec24076f86b01141be00208c87016a03b4046df6e00be92a806a6760010967f4038b8100025d7dc0a93284002ea0e802b65af (by decide +kernel),
   highBlockForcedMake (739, 44593360103615753) 32 0x7a14c8004acdc01c759f028e18bd005d4198035524a029c5bf00001e420576b0300421b750015296000ebe52007cebc001bb47c045fc2a00d0c22e01afd3600548b96011c4100044ec77010564140a4dfff00a923c00db0fab059386800087d1f007f62800dcc26a00bff73401c6d980066894402963a0 (by decide +kernel),
   highBlockForcedMake (742, 36684896000211304) 32 0x185bc900399e0b008d78e80182e08042ab19810ccd42053ede880704da601f24ce80dbd7a002562c2805ce7d604296a800094666010d4378009bc3400464a380523925017b8ba003b70490181bd7c0069d0a005f8818076552f00d31160006d5410270e7fc194757d048a0fb004836730338461808642d0 (by decide +kernel),
   highBlockForcedMake (744, 60357936312460094) 32 0x1989d34120610c0822630401569bb044927e8007ce0401165d4c022937c00d4cf1c07eb61d0162e228051f9240049cbd803d6c7a012533f000f44e803cb2014018a99c00a8fe9c07a156b03668e600044a82049e5ea40c5212e049474840ea862601da7aa006174610306c1f4056b055005f487013b5522 (by decide +kernel),
   highBlockForcedMake (747, 49653684119453480) 32 0x4bff34800238d900c6252403c55ed08ed399c02014bb05e6d08c0955ea600fd791001ac896028dd84805982e6078de69417d291204d8c6f40074b3700bb169c05d45fb00425a80048c9ca028e4c64074d5e702e00538037b429038aa37c04da71b00afcaec006098b030a0798063382b02b6393c07f96d7 (by decide +kernel),
   highBlockForcedMake (750, 40847790651276778) 1 0x20dfd0f (by decide +kernel) ]

def highFullLower : ℕ := highBlockStart highScheduleParams (0, 0) 986

def highFullEnd : ℕ := highChainEnd highFullBlocks highFullLower

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem highFullChecked : highChainCheck highFullBlocks highFullLower = true := by
  decide +kernel

theorem highFullCovered (n : ℕ) (hlo : highFullLower ≤ n)
    (hhi : n < highFullEnd) : highTarget n :=
  highChainCheck_sound highFullBlocks highFullLower highFullChecked n hlo hhi

end P156Packed

namespace P156Final

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem high_start_le_bridge_finish :
    P156Packed.highFullLower ≤ P156Bridge.finish := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000000 in
theorem high_finish_large : 2^1617 ≤ P156Packed.highFullEnd := by decide +kernel

end P156Final

theorem OMA.solution : OMA.R_oeis_a304916_R1.H2 := by
  intro n hn hu
  by_cases hl : n ≤ 10^18
  · exact P156DAG.low_range n hn hl
  by_cases hb : n < P156Bridge.finish
  · exact P156Bridge.covered P156DAG.value_prime n (by omega) hb
  · exact P156Packed.highFullCovered n
      (P156Final.high_start_le_bridge_finish.trans (by omega))
      (hu.trans_le P156Final.high_finish_large)
