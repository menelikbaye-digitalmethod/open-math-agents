import OMAStatements.S_oeis_a384669

/-!
A counterexample to the conjectured equality of the right limit at zero with A168264.
The finite search and its completeness argument are checked inside Lean.
-/

/-! ## Finite certificate
For each prime through 109 the row gives the maximum ratio (b+1)^6/p^b and its viable exponents. Each choice stores b, p^b, and the reduced ratio relative to that maximum. The depth-first traversal prunes a branch when the remaining multiplicative allowance falls below one. Its leaf computes both coefficients needed for the divisor comparison.
-/

namespace DivisorEndpoint
structure Choice where
  b : ℕ
  cost : ℕ
  num : ℕ
  den : ℕ
deriving DecidableEq
structure Row where
  p : ℕ
  num : ℕ
  den : ℕ
  choices : List Choice
deriving DecidableEq

abbrev bound : ℕ := 5489383369577814070282003044960000
abbrev targetD : ℕ := 53084160
abbrev targetL : ℕ := 580681728

def rows : List Row := [
  ⟨23,64,23,[⟨1,23,1,1⟩]⟩,
  ⟨29,64,29,[⟨1,29,1,1⟩]⟩,
  ⟨31,64,31,[⟨1,31,1,1⟩]⟩,
  ⟨37,64,37,[⟨1,37,1,1⟩]⟩,
  ⟨109,1,1,[⟨0,1,1,1⟩, ⟨1,109,64,109⟩]⟩,
  ⟨107,1,1,[⟨0,1,1,1⟩, ⟨1,107,64,107⟩]⟩,
  ⟨19,64,19,[⟨1,19,1,1⟩, ⟨2,361,729,1216⟩]⟩,
  ⟨103,1,1,[⟨0,1,1,1⟩, ⟨1,103,64,103⟩]⟩,
  ⟨101,1,1,[⟨0,1,1,1⟩, ⟨1,101,64,101⟩]⟩,
  ⟨41,64,41,[⟨0,1,41,64⟩, ⟨1,41,1,1⟩]⟩,
  ⟨97,1,1,[⟨0,1,1,1⟩, ⟨1,97,64,97⟩]⟩,
  ⟨17,64,17,[⟨1,17,1,1⟩, ⟨2,289,729,1088⟩]⟩,
  ⟨43,64,43,[⟨0,1,43,64⟩, ⟨1,43,1,1⟩]⟩,
  ⟨89,1,1,[⟨0,1,1,1⟩, ⟨1,89,64,89⟩]⟩,
  ⟨47,64,47,[⟨0,1,47,64⟩, ⟨1,47,1,1⟩]⟩,
  ⟨83,1,1,[⟨0,1,1,1⟩, ⟨1,83,64,83⟩]⟩,
  ⟨7,729,49,[⟨1,7,448,729⟩, ⟨2,49,1,1⟩, ⟨3,343,4096,5103⟩]⟩,
  ⟨79,1,1,[⟨0,1,1,1⟩, ⟨1,79,64,79⟩]⟩,
  ⟨53,64,53,[⟨0,1,53,64⟩, ⟨1,53,1,1⟩]⟩,
  ⟨13,64,13,[⟨1,13,1,1⟩, ⟨2,169,729,832⟩]⟩,
  ⟨73,1,1,[⟨0,1,1,1⟩, ⟨1,73,64,73⟩]⟩,
  ⟨5,4096,125,[⟨2,25,3645,4096⟩, ⟨3,125,1,1⟩, ⟨4,625,3125,4096⟩]⟩,
  ⟨71,1,1,[⟨0,1,1,1⟩, ⟨1,71,64,71⟩]⟩,
  ⟨59,64,59,[⟨0,1,59,64⟩, ⟨1,59,1,1⟩]⟩,
  ⟨61,64,61,[⟨0,1,61,64⟩, ⟨1,61,1,1⟩]⟩,
  ⟨67,1,1,[⟨0,1,1,1⟩, ⟨1,67,64,67⟩]⟩,
  ⟨11,729,121,[⟨1,11,704,729⟩, ⟨2,121,1,1⟩]⟩,
  ⟨2,531441,256,[⟨5,32,512,729⟩, ⟨6,64,470596,531441⟩, ⟨7,128,524288,531441⟩, ⟨8,256,1,1⟩, ⟨9,512,500000,531441⟩, ⟨10,1024,1771561,2125764⟩, ⟨11,2048,512,729⟩]⟩,
  ⟨3,15625,81,[⟨3,27,12288,15625⟩, ⟨4,81,1,1⟩, ⟨5,243,15552,15625⟩, ⟨6,729,117649,140625⟩, ⟨7,2187,262144,421875⟩]⟩
]
def checkTree : List Row → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], s,d,l,_,_ => decide (bound ≤ s ∨ d < targetD ∨ (d = targetD ∧ targetL < l))
  | r::rs, s,d,l,n,h => r.choices.all fun c =>
      let nn := n*c.num
      let hh := h*c.den
      (nn < hh) || checkTree rs (s*c.cost) (d*(c.b+1)) (l*(c.b+1)+d*c.b) nn hh

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem tree_checked : checkTree rows 1 1 0 7035 4096 = true := by decide +kernel


end DivisorEndpoint

/-! ## Soundness of the certificate
The kernel verifies every row for 0 ≤ b ≤ 112. The global allowance is exactly 7035/4096. A prime p ≥ 110 in the cofactor costs at least 110/64, which exceeds this allowance. The polynomial atom has constant coefficient b+1 and linear coefficient b.
-/

namespace DivisorEndpoint
open Polynomial

noncomputable def atom (b : ℕ) : ℕ[X] := C (b+1) + C b * X

def covered (r : Row) : Bool :=
  decide (0 < r.num ∧ 0 < r.den ∧ 1 < r.p) &&
  (List.range 113).all fun b =>
    let a := (b+1)^6*r.den
    let w := r.p^b*r.num
    (a ≤ w) && ((7035*a < 4096*w) || r.choices.any fun c =>
      decide (c.b=b ∧ c.cost=r.p^b ∧ 0<c.den ∧ c.num*w=c.den*a))

theorem rows_covered : rows.all covered = true := by decide +kernel
theorem envelope_size : 4096*bound*(rows.map Row.num).prod =
    7035*targetD^6*(rows.map Row.den).prod := by decide +kernel
theorem small_list : (rows.map Row.p).Nodup ∧
    (rows.map Row.p).toFinset = (Finset.range 110).filter Nat.Prime := by decide +kernel

def gain (r : Row) (b : ℕ) : ℚ :=
  (((b+1)^6*r.den : ℕ) : ℚ) / ((r.p^b*r.num : ℕ) : ℚ)

private theorem usable {r : Row} (hr : covered r = true) {b : ℕ} (hb : b<113) :
    (0<r.num ∧ 0<r.den ∧ 1<r.p) ∧
    (b+1)^6*r.den ≤ r.p^b*r.num ∧
    (4096*(r.p^b*r.num) ≤ 7035*((b+1)^6*r.den) →
      ∃ c ∈ r.choices, c.b=b ∧ c.cost=r.p^b ∧ 0<c.den ∧ c.num*(r.p^b*r.num)=c.den*((b+1)^6*r.den)) := by
  simp only [covered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, List.any_eq_true] at hr
  obtain ⟨h₀,h₁⟩ := hr.2 b hb
  exact ⟨hr.1,h₀,fun hh => h₁.resolve_left (by omega)⟩

private theorem gain_bounds {r : Row} (hr : covered r = true) {b : ℕ} (hb : b<113) :
    0 ≤ gain r b ∧ gain r b ≤ 1 := by
  obtain ⟨hp,h,_⟩ := usable hr hb
  have hpos : 0 < r.p^b*r.num := by obtain ⟨_,_,_⟩ := hp; positivity
  refine ⟨by unfold gain; positivity, ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hpos)).2
  simpa only [one_mul] using (show (((b+1)^6*r.den : ℕ):ℚ) ≤ ((r.p^b*r.num:ℕ):ℚ) by exact_mod_cast h)

def gains (l : List Row) (b : ℕ → ℕ) : ℚ := (l.map fun r => gain r (b r.p)).prod
def costs (l : List Row) (b : ℕ → ℕ) : ℕ := (l.map fun r => r.p^(b r.p)).prod
noncomputable def jets (l : List Row) (b : ℕ → ℕ) : ℕ[X] := (l.map fun r => atom (b r.p)).prod

private theorem gain_product_bounds (l : List Row) (b : ℕ → ℕ)
    (hv : ∀ r ∈ l, covered r = true ∧ b r.p < 113) : 0 ≤ gains l b ∧ gains l b ≤ 1 := by
  induction l with
  | nil => simp [gains]
  | cons r rs ih =>
    have hr := hv r (by simp)
    have h := gain_bounds hr.1 hr.2
    have t := ih (fun u hu => hv u (by simp [hu]))
    change 0 ≤ gain r (b r.p) * gains rs b ∧ gain r (b r.p) * gains rs b ≤ 1
    exact ⟨mul_nonneg h.1 t.1, mul_le_one₀ h.2 t.1 t.2⟩

private theorem tree_sound (l : List Row) (b : ℕ → ℕ)
    (s : ℕ) (v : ℕ[X]) (n h : ℕ) (hh : 0<h)
    (hv : ∀ r ∈ l, covered r = true ∧ b r.p < 113)
    (hc : 4096*n ≤ 7035*h) (hf : (h:ℚ) ≤ n*gains l b)
    (ht : checkTree l s (v.coeff 0) (v.coeff 1) n h = true) :
    bound ≤ s*costs l b ∨ (v*jets l b).coeff 0 < targetD ∨
      ((v*jets l b).coeff 0 = targetD ∧ targetL < (v*jets l b).coeff 1) := by
  induction l generalizing s v n h with
  | nil => simpa [checkTree,costs,jets] using ht
  | cons r rs ih =>
    have hr := hv r (by simp)
    have ht' : ∀ u ∈ rs, covered u = true ∧ b u.p < 113 := fun u hu => hv u (by simp [hu])
    have hg := gain_bounds hr.1 hr.2
    have hgs := gain_product_bounds rs b ht'
    obtain ⟨hp,_,hex⟩ := usable hr.1 hr.2
    have hpos : 0 < r.p^(b r.p)*r.num := by obtain ⟨_,_,_⟩ := hp; positivity
    change (h:ℚ) ≤ n*(gain r (b r.p)*gains rs b) at hf
    have hnow : (h:ℚ) ≤ n*gain r (b r.p) := hf.trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (by positivity) hg.1) hgs.2)
    have hbnd : (4096:ℚ) ≤ 7035*gain r (b r.p) := by
      have hb' : (4096:ℚ)*n ≤ 7035*h := by exact_mod_cast hc
      have hi := mul_le_mul_of_nonneg_right hb' hg.1
      have hj := mul_le_mul_of_nonneg_left hnow (by norm_num : (0:ℚ)≤4096)
      apply (le_of_mul_le_mul_left (a := (h:ℚ)) _ (by exact_mod_cast hh))
      nlinarith only [hi,hj]
    unfold gain at hbnd
    rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hpos)] at hbnd
    obtain ⟨c,hc',hcb,hcw,hcd,he⟩ := hex (by exact_mod_cast hbnd)
    have he' : (c.num:ℚ) = c.den * gain r (b r.p) := by
      unfold gain
      rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast hpos.ne')]
      exact_mod_cast he
    have hden : (0:ℚ)<c.den := by exact_mod_cast hcd
    have hcn : c.num ≤ c.den := by
      have := mul_le_of_le_one_right hden.le hg.2
      rw [← he'] at this
      exact_mod_cast this
    have hnxt : h*c.den ≤ n*c.num := by
      have hi := mul_le_mul_of_nonneg_right hnow hden.le
      exact_mod_cast (show (h:ℚ)*c.den ≤ n*c.num by rw [he']; linarith only [hi,show (n:ℚ)*(gain r (b r.p)*c.den) = n*(c.den*gain r (b r.p)) by ring,show (n:ℚ)*gain r (b r.p)*c.den=n*(gain r (b r.p)*c.den) by ring])
    simp only [checkTree,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    have hnext := (ht c hc').resolve_left (by omega)
    have hnew : (↑(h*c.den:ℕ):ℚ) ≤ ↑(n*c.num:ℕ)*gains rs b := by
      push_cast
      rw [he']
      calc
        _ ≤ (n*(gain r (b r.p)*gains rs b))*c.den := mul_le_mul_of_nonneg_right hf hden.le
        _ = _ := by ring
    have he0 : (v*atom (b r.p)).coeff 0 = v.coeff 0*(c.b+1) := by
      simp [atom, hcb]
    have he1 : (v*atom (b r.p)).coeff 1 = v.coeff 1*(c.b+1)+v.coeff 0*c.b := by
      simp [Polynomial.mul_coeff_one,atom,hcb,Polynomial.coeff_one,add_comm]
    rw [← he0,← he1] at hnext
    have res := ih (s*c.cost) (v*atom (b r.p)) (n*c.num) (h*c.den)
      (Nat.mul_pos hh hcd) ht' (by
        calc
          _ = (4096*n)*c.num := by ring
          _ ≤ (7035*h)*c.den := Nat.mul_le_mul hc hcn
          _ = _ := by ring) hnew hnext
    simpa [costs,jets,hcw,mul_assoc] using res
def smallD (l : List Row) (b : ℕ → ℕ) : ℕ := (l.map fun r => b r.p+1).prod

private theorem gain_identity (l : List Row) (b : ℕ → ℕ)
    (hv : ∀ r ∈ l, covered r = true ∧ b r.p < 113) :
    gains l b * ((costs l b:ℕ):ℚ) * ((l.map Row.num).prod:ℕ) =
      ((smallD l b:ℕ):ℚ)^6 * ((l.map Row.den).prod:ℕ) := by
  induction l with
  | nil => simp [gains, costs, smallD]
  | cons r rs ih =>
    have h := hv r (by simp)
    have hp := (usable h.1 h.2).1
    have hpos : 0 < r.p^(b r.p)*r.num := by obtain ⟨_,_,_⟩ := hp; positivity
    have he : gain r (b r.p) * (((r.p^(b r.p)*r.num:ℕ)):ℚ) =
        (((b r.p+1)^6*r.den:ℕ):ℚ) := div_mul_cancel₀ _ (by exact_mod_cast hpos.ne')
    have hrest := ih (fun u hu => hv u (by simp [hu]))
    simp only [gains, costs, smallD, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one] at he hrest ⊢
    linear_combination (norm := ring_nf)
      (↑(List.map (fun r => b r.p + 1) rs).prod:ℚ)^6 * ↑(List.map Row.den rs).prod * he +
      gain r (b r.p) * (r.p:ℚ)^(b r.p) * r.num * hrest

private theorem exponent_le_two_pow (b : ℕ) : b+1 ≤ 2^b := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ]; omega

private theorem tail_one (p b : ℕ) (hp : 110≤p) (hb : 0<b) :
    110*(b+1)^6 ≤ 64*p^b := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have hbnd := Nat.pow_le_pow_left (exponent_le_two_pow (a+1)) 6
  rw [← pow_mul, Nat.mul_comm (a+1) 6, pow_mul] at hbnd
  change (a+1+1)^6 ≤ 64^(a+1) at hbnd
  calc
    _ ≤ 110*64^(a+1) := Nat.mul_le_mul_left _ hbnd
    _ = 64*(110*64^a) := by ring
    _ ≤ 64*(p*p^a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp (Nat.pow_le_pow_left (by omega) a))
    _ = _ := by rw [pow_succ]; ring

private theorem tail_bounds (w : Finset ℕ) (b : ℕ → ℕ)
    (hw : ∀ p ∈ w, 110≤p ∧ 0<b p) (hne : w.Nonempty) :
    110*(∏ p ∈ w, (b p+1))^6 ≤ 64*(∏ p ∈ w, p^(b p)) := by
  classical
  obtain ⟨p,hp⟩ := hne
  rw [← Finset.mul_prod_erase w (fun p => b p+1) hp, ← Finset.mul_prod_erase w (fun p => p^(b p)) hp,
    mul_pow, ← Finset.prod_pow]
  have h1 := tail_one p (b p) (hw p hp).1 (hw p hp).2
  have h2 : ∏ i ∈ w.erase p, (b i+1)^6 ≤ ∏ i ∈ w.erase p, i^(b i) := by
    apply Finset.prod_le_prod'
    intro i hi
    have t := hw i (Finset.mem_of_mem_erase hi)
    have ht := tail_one i (b i) t.1 t.2
    omega
  simpa [Nat.mul_assoc] using Nat.mul_le_mul h1 h2

set_option maxHeartbeats 1500000 in
theorem certificate_bound (b : ℕ → ℕ) (w : Finset ℕ)
    (hv : ∀ r ∈ rows, b r.p < 113) (hw : ∀ p ∈ w, 110≤p ∧ 0<b p)
    (hs : costs rows b * (∏ p ∈ w, p^(b p)) < bound)
    (hd : targetD ≤ smallD rows b * (∏ p ∈ w, (b p+1))) :
    w = ∅ ∧ ((jets rows b).coeff 0 < targetD ∨
       ((jets rows b).coeff 0 = targetD ∧ targetL < (jets rows b).coeff 1)) := by
  have hr : ∀ r ∈ rows, covered r=true ∧ b r.p<113 :=
    fun r hr => ⟨List.all_eq_true.mp rows_covered r hr, hv r hr⟩
  let m := (rows.map Row.num).prod
  let v := (rows.map Row.den).prod
  have hm : 0 < m := by dsimp [m]; decide +kernel
  have hc : 0<costs rows b := by
    unfold costs
    apply List.prod_pos
    intro a ha
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp ha
    have hp := (usable (hr r h).1 (hv r h)).1.2.2
    positivity
  let tw := ∏ p ∈ w, p^(b p)
  let td := ∏ p ∈ w, (b p+1)
  have hcross : targetD^6 * (costs rows b * tw) < bound * ((smallD rows b)^6*td^6) := by
    calc
      _ < targetD^6*bound := Nat.mul_lt_mul_of_pos_left hs (by decide)
      _ ≤ _ := by rw [Nat.mul_comm bound, ← mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd 6)
  have eqn : 4096*bound*m=7035*targetD^6*v := envelope_size
  have hnat : 4096*(costs rows b)*tw*m < 7035*v*(smallD rows b)^6*td^6 := by
    apply Nat.lt_of_mul_lt_mul_left (a := targetD^6)
    calc
      _ = (targetD^6*(costs rows b*tw))*(4096*m) := by ring
      _ < (bound*((smallD rows b)^6*td^6))*(4096*m) :=
        Nat.mul_lt_mul_of_pos_right hcross (Nat.mul_pos (by decide) hm)
      _ = (4096*bound*m)*((smallD rows b)^6*td^6) := by ring
      _ = _ := by rw [eqn]; ring
  have he : gains rows b*(costs rows b:ℚ)*m = (smallD rows b:ℚ)^6*v := gain_identity rows b hr
  have hh : (4096:ℚ)*tw < 7035*gains rows b*(td:ℚ)^6 := by
    apply lt_of_mul_lt_mul_right (a := (costs rows b:ℚ)*m) _ (mul_nonneg (by exact_mod_cast hc.le) (by exact_mod_cast hm.le))
    have hn : (4096:ℚ)*(costs rows b)*tw*m < 7035*v*(smallD rows b:ℚ)^6*(td:ℚ)^6 := by exact_mod_cast hnat
    linear_combination (norm := (ring_nf; norm_num)) hn - 7035*(td:ℚ)^6*he
  have hempty : w=∅ := by
    by_contra hn
    have htail := tail_bounds w b hw (Finset.nonempty_iff_ne_empty.mpr hn)
    have ht : (110:ℚ)*(td:ℚ)^6 ≤ 64*tw := by exact_mod_cast htail
    have hg := (gain_product_bounds rows b hr).2
    have hi := mul_le_mul_of_nonneg_right hg (pow_nonneg (Nat.cast_nonneg td : (0:ℚ) ≤ td) 6)
    nlinarith only [ht, hh, hi, pow_nonneg (Nat.cast_nonneg td : (0:ℚ) ≤ td) 6]
  refine ⟨hempty, ?_⟩
  have ha : (4096:ℚ) ≤ 7035*gains rows b := by simpa [tw,td,hempty] using hh.le
  have ht := tree_sound rows b 1 1 7035 4096 (by decide) hr (by decide) ha (by
    simpa [Polynomial.coeff_one] using tree_checked)
  have hsh : costs rows b < bound := by simpa [hempty] using hs
  simpa [Nat.not_le.mpr hsh] using ht

end DivisorEndpoint

/-! ## Radicals and primorials
Compare the primes missing from the primorial with the larger primes present in an arbitrary integer. Each unpaired larger prime contributes at least one factor exceeding the cofactor threshold.
-/

namespace DivisorEndpoint

def extra (m p : ℕ) := m.factorization p - 1
def cofactor (m : ℕ) := ∏ p ∈ m.primeFactors, p^(extra m p)
def radical (m : ℕ) := ∏ p ∈ m.primeFactors, p

theorem extra_succ {m p : ℕ} (h : p ∈ m.primeFactors) : extra m p + 1 = m.factorization p := by
  have v := Nat.mem_primeFactors.mp h
  have := v.1.factorization_pos_of_dvd v.2.2 v.2.1
  unfold extra
  omega

theorem extra_zero {m p : ℕ} (h : p ∉ m.primeFactors) : extra m p = 0 := by
  have he : m.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    simpa using h
  simp [extra,he]

theorem split_cofactor {m : ℕ} (hm : 0 < m) : radical m * cofactor m = m := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hm.ne']
  unfold radical cofactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← extra_succ hp, pow_succ, Nat.mul_comm]

theorem cofactor_pos (m : ℕ) : 0 < cofactor m := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem primorial_compare (s m c : ℕ) (h : (Nat.primesLE s).card+c ≤ m.primeFactors.card) :
    primorial s*(s+1)^c ≤ radical m := by
  let a := Nat.primesLE s
  let t := m.primeFactors
  have h1 : (∏ p ∈ a \ t, p) ≤ (s+1)^(a \ t).card :=
    Finset.prod_le_pow_card _ id _ (fun p hp => by
      have hp' : p ∈ Nat.primesLE s := (Finset.mem_sdiff.mp hp).1
      exact (Nat.mem_primesLE.mp hp').1.trans (Nat.le_succ _))
  have h2 : (s+1)^(t \ a).card ≤ ∏ p ∈ t \ a, p :=
    Finset.pow_card_le_prod _ id _ (fun p hp => by
      obtain ⟨hpt,hpa⟩ := Finset.mem_sdiff.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpt
      change s+1 ≤ p
      by_contra! hz
      exact hpa (Nat.mem_primesLE.mpr ⟨by omega,hpp⟩))
  have ha := Finset.card_sdiff_add_card_inter a t
  have ht := Finset.card_sdiff_add_card_inter t a
  rw [Finset.inter_comm t a] at ht
  change a.card+c ≤ t.card at h
  have hd : (a \ t).card+c ≤ (t \ a).card := by omega
  have hdiff : (∏ p ∈ a \ t, p)*(s+1)^c ≤ ∏ p ∈ t \ a,p := calc
    _ ≤ (s+1)^(a \ t).card*(s+1)^c := Nat.mul_le_mul_right _ h1
    _ = _ := (pow_add ..).symm
    _ ≤ _ := (Nat.pow_le_pow_right (Nat.succ_pos s) hd).trans h2
  change (∏ p ∈ a,p)*(s+1)^c ≤ ∏ p ∈ t,p
  rw [← Finset.prod_inter_mul_prod_sdiff a t (fun p => p), ← Finset.prod_inter_mul_prod_sdiff t a (fun p => p),
    Finset.inter_comm t a, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hdiff

end DivisorEndpoint

/-! ## The universal cofactor inequality
Split the actual prime factorization into the explicit small-prime range and the remaining support. The certificate bounds the two initial coefficients for every positive cofactor below the specified threshold.
-/

namespace DivisorEndpoint
open Polynomial

def smallPrimes := (rows.map Row.p).toFinset
def tail (m : ℕ) := (m.primeFactors \ smallPrimes).filter (fun p => 0 < extra m p)
noncomputable def recordJet (m : ℕ) := ∏ p ∈ m.primeFactors, atom (extra m p)

theorem small_product {M : Type*} [CommMonoid M] (f : ℕ → M) :
    (rows.map fun r => f r.p).prod = ∏ p ∈ smallPrimes, f p := by
  rw [smallPrimes,List.prod_toFinset f small_list.1, List.map_map]
  rfl

private theorem split_product {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → ℕ → M)
    (fz : ∀ p, f p 0 = 1) :
    (∏ p ∈ m.primeFactors, f p (extra m p)) =
      (∏ p ∈ smallPrimes, f p (extra m p)) * ∏ p ∈ tail m, f p (extra m p) := by
  let s := m.primeFactors
  let u := smallPrimes
  let g := fun p => f p (extra m p)
  have hsu : (∏ p ∈ s, g p) = ∏ p ∈ u ∪ s, g p := by
    apply Finset.prod_subset Finset.subset_union_right
    intro p _ hp
    simp [g,extra_zero hp,fz]
  have htl : (∏ p ∈ tail m, g p) = ∏ p ∈ s \ u, g p := by
    apply Finset.prod_subset (Finset.filter_subset ..)
    intro p h hp
    have he : extra m p = 0 := by
      by_contra! hh
      exact hp (Finset.mem_filter.mpr ⟨h,Nat.pos_of_ne_zero hh⟩)
    simp [g,he,fz]
  change (∏ p ∈ s,g p) = (∏ p ∈ u,g p)* ∏ p ∈ tail m,g p
  have hset : u ∪ s = u ∪ (s \ u) := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  calc
    _ = _ := hsu
    _ = ∏ p ∈ u ∪ (s \ u), g p := congrArg (fun t : Finset ℕ => t.prod g) hset
    _ = _ := (Finset.prod_union (f:=g) (show Disjoint u (s \ u) from Finset.disjoint_sdiff)).trans (by rw [htl])

theorem recordJet_zero (m : ℕ) : (recordJet m).coeff 0 = ∏ p ∈ m.primeFactors, (extra m p+1) := by
  change Polynomial.constantCoeff (∏ p ∈ m.primeFactors, atom (extra m p)) = _
  simp [map_prod,atom]

theorem cofactor_certificate (m : ℕ) (hs : cofactor m < bound) :
    (recordJet m).coeff 0 < targetD ∨
      ((recordJet m).coeff 0 = targetD ∧ targetL < (recordJet m).coeff 1) := by
  rcases lt_or_ge ((recordJet m).coeff 0) targetD with hg|hg
  · exact Or.inl hg
  let b := extra m
  have hcost : cofactor m = costs rows b * ∏ p ∈ tail m,p^(b p) := by
    unfold cofactor costs
    rw [small_product (fun p => p^(b p))]
    exact split_product m (fun p b => p^b) (by simp)
  have hd : (recordJet m).coeff 0 = smallD rows b * ∏ p ∈ tail m,(b p+1) := by
    unfold smallD
    rw [recordJet_zero, small_product (fun p => b p+1)]
    exact split_product m (fun _ b => b+1) (by simp)
  have hp : ∀ p ∈ tail m, 110 ≤ p ∧ 0<b p := by
    intro p hp
    obtain ⟨hs,hpos⟩ := Finset.mem_filter.mp hp
    obtain ⟨hmem,hout⟩ := Finset.mem_sdiff.mp hs
    refine ⟨?_,hpos⟩
    by_contra! hn
    apply hout
    rw [smallPrimes,small_list.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,Nat.prime_of_mem_primeFactors hmem⟩
  have hb : ∀ r ∈ rows, b r.p < 113 := by
    intro r hr
    have hrp : r.p ∈ (Finset.range 110).filter Nat.Prime := small_list.2 ▸
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩) : r.p∈smallPrimes)
    have hpr := (Finset.mem_filter.mp hrp).2
    by_cases h : r.p∈m.primeFactors
    · have hsingle : r.p^(b r.p) ≤ cofactor m := by
        apply Finset.single_le_prod' (fun q hq => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos) h
      by_contra! hi
      have hi' := (Nat.pow_le_pow_left hpr.two_le 113).trans (Nat.pow_le_pow_right hpr.pos hi)
      exact (by decide : ¬ 2^113 < bound) (hi'.trans_lt (hsingle.trans_lt hs))
    · simp [b,extra_zero h]
  obtain ⟨hempty,hjet⟩ := certificate_bound b (tail m) hb hp (hcost ▸ hs) (hd ▸ hg)
  have hj : recordJet m = jets rows b := by
    unfold recordJet jets
    rw [small_product (fun p => atom (b p)),split_product m (fun _ b => atom b) (by simp [atom]),
      hempty, Finset.prod_empty, mul_one]
  rwa [hj]

end DivisorEndpoint

/-! ## Comparing the divisor polynomials
After dividing by (k+1) to the power of the number of distinct primes, the divisor count is a fixed polynomial evaluated at -1/(k+1). Its value and first coefficient at zero decide every equal-degree comparison needed here.
-/

namespace DivisorEndpoint
open Polynomial Filter
open scoped Topology

noncomputable def realJet (v : ℕ[X]) : ℝ[X] := v.map (Nat.castRingHom ℝ)
noncomputable def probe (v : ℕ[X]) (k : ℕ) : ℝ :=
  (realJet v).eval (-(1/((k:ℝ)+1)))

private theorem at_zero (v : ℝ[X]) : Tendsto
    (fun k : ℕ => v.eval (-(1/((k:ℝ)+1)))) atTop (𝓝 (v.coeff 0)) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg
  have h := v.continuous.continuousAt.tendsto.comp (by simpa using ht :
    Tendsto (fun k : ℕ => -(1/((k:ℝ)+1))) atTop (𝓝 (0:ℝ)))
  simpa [Function.comp_def,← Polynomial.coeff_zero_eq_eval_zero] using h

theorem probe_limit (v : ℕ[X]) : Tendsto (probe v) atTop (𝓝 (v.coeff 0:ℝ)) := by
  unfold probe
  simpa [realJet] using at_zero (realJet v)

private theorem germ_lt (u v : ℕ[X])
    (h : u.coeff 0 < v.coeff 0 ∨ (u.coeff 0 = v.coeff 0 ∧ v.coeff 1 < u.coeff 1)) :
    ∀ᶠ k in atTop, probe u k < probe v k := by
  rcases h with h | ⟨h0,h1⟩
  · exact (probe_limit u).eventually_lt (probe_limit v) (by exact_mod_cast h)
  have ht : (realJet v).divX.coeff 0 < (realJet u).divX.coeff 0 := by
    simpa [Polynomial.coeff_divX, realJet] using (show (v.coeff 1:ℝ) < u.coeff 1 by exact_mod_cast h1)
  have hz : (realJet u).coeff 0 = (realJet v).coeff 0 := by simp [realJet,h0]
  filter_upwards [(at_zero _).eventually_lt (at_zero _) ht] with k hk
  let t : ℝ := -(1/((k:ℝ)+1))
  have hneg : t<0 := by apply neg_neg_of_pos; positivity
  have he (w : ℝ[X]) : w.eval t = w.divX.eval t*t + w.coeff 0 := by
    conv_lhs => rw [← w.divX_mul_X_add]
    simp
  change (realJet u).eval t < (realJet v).eval t
  rw [he, he (realJet v), hz]
  exact add_lt_add_left (mul_lt_mul_of_neg_right hk hneg) _

theorem scaled_germ_lt (u v : ℕ[X]) (i j : ℕ)
    (hv : 0 < v.coeff 0)
    (h : i < j ∨ (i = j ∧ (u.coeff 0 < v.coeff 0 ∨
         (u.coeff 0 = v.coeff 0 ∧ v.coeff 1 < u.coeff 1)))) :
    ∀ᶠ k : ℕ in atTop, ((k:ℝ)+1)^i*probe u k < ((k:ℝ)+1)^j*probe v k := by
  rcases h with h | ⟨rfl,h⟩
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h.le
    have hd' : 0<d := by omega
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow d
    rw [zero_pow hd'.ne'] at ht
    have hu := ht.mul (probe_limit u)
    rw [zero_mul] at hu
    filter_upwards [hu.eventually_lt (probe_limit v) (by exact_mod_cast hv)] with k hk
    have hbase : (0:ℝ)<k+1 := by positivity
    have hk' := mul_lt_mul_of_pos_left hk (pow_pos hbase j)
    change ((k:ℝ)+1)^j * ((1/((k:ℝ)+1))^d * probe u k) < _ at hk'
    rw [hd,pow_add] at hk' ⊢
    calc
      _ = (((k:ℝ)+1)^i*((k:ℝ)+1)^d)*((1/((k:ℝ)+1))^d*probe u k) := by
        rw [one_div, inv_pow]
        field_simp
      _ < _ := hk'
  · filter_upwards [germ_lt u v h] with k hk
    exact mul_lt_mul_of_pos_left hk (by positivity)
end DivisorEndpoint

/-! ## Two exponent signatures
The witness and its competitor have the same prime divisors. Their exponent lists start with (9,6,5,4,3) and (12,5,4,3,3,3), followed by fourteen and thirteen copies of 2 respectively, and then only ones.
-/

namespace DivisorEndpoint
open Polynomial
open OMA.S_oeis_a384669

def supportPrimes := Nat.primesLE bound
def form (b : ℕ → ℕ) := ∏ p ∈ supportPrimes, p^(b p+1)
def leftB (p : ℕ) : ℕ :=
  match p with
  | 2 => 8 | 3 => 5 | 5 => 4 | 7 => 3 | 11 => 2 | _ => if p≤67 then 1 else 0
def rightB (p : ℕ) : ℕ :=
  match p with
  | 2 => 11 | 3 => 4 | 5 => 3 | 7 => 2 | 11 => 2 | 13 => 2 | _ => if p≤67 then 1 else 0

theorem form_pos (b : ℕ → ℕ) : 0 < form b :=
  Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem form_exponent (b : ℕ → ℕ) (p : ℕ) :
    (form b).factorization p = if p∈supportPrimes then b p+1 else 0 := by
  rw [form, Nat.factorization_prod_apply (S:=supportPrimes) (g:=fun q => q^(b q+1)) (fun q hq => (pow_pos (Nat.prime_of_mem_primesLE hq).pos _).ne')]
  calc
    _ = ∑ q ∈ supportPrimes, if q=p then b p+1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(Nat.prime_of_mem_primesLE hq).factorization_pow, Finsupp.single_apply]
      split <;> simp_all
    _ = _ := by simp

theorem form_support (b : ℕ → ℕ) : (form b).primeFactors = supportPrimes := by
  ext p
  change p ∈ (form b).factorization.support ↔ _
  rw [Finsupp.mem_support_iff,form_exponent]
  split <;> simp_all only [Nat.add_one_ne_zero,ne_eq,not_true_eq_false,not_false_eq_true]

theorem small_subset : smallPrimes ⊆ supportPrimes := by
  intro p hp
  rw [smallPrimes,small_list.2] at hp
  obtain ⟨hlt,hpr⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨(Finset.mem_range.mp hlt).le.trans (by decide : 110 ≤ bound),hpr⟩

private theorem large_cut {p : ℕ} (hp : p∈supportPrimes) (ho : p∉smallPrimes) : 109 < p := by
  by_contra! hh
  apply ho
  rw [smallPrimes,small_list.2]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.prime_of_mem_primesLE hp⟩

private theorem left_out {p : ℕ} (hp : p∈supportPrimes) (ho : p∉smallPrimes) : leftB p=0 := by
  have h := large_cut hp ho
  unfold leftB
  split <;> first | omega | (split_ifs <;> omega)

private theorem right_out {p : ℕ} (hp : p∈supportPrimes) (ho : p∉smallPrimes) : rightB p=0 := by
  have h := large_cut hp ho
  unfold rightB
  split <;> first | omega | (split_ifs <;> omega)

private theorem form_size (b : ℕ → ℕ)
    (hz : ∀ p ∈ supportPrimes, p∉smallPrimes → b p=0) :
    form b = primorial bound * costs rows b := by
  unfold costs
  rw [small_product (fun p => p^(b p))]
  have hj : (∏ p ∈ smallPrimes,p^(b p)) = ∏ p ∈ supportPrimes,p^(b p) :=
    Finset.prod_subset small_subset fun p hp ho => by simp [hz p hp ho]
  rw [hj, primorial_eq_prod_primesLE]
  change form b = (∏ p ∈ supportPrimes,p) * ∏ p ∈ supportPrimes,p^(b p)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by rw [pow_succ,Nat.mul_comm]

theorem left_size : form leftB = primorial bound * bound := by
  rw [form_size leftB (fun _ => left_out), show costs rows leftB = bound by decide +kernel]

theorem witness_lt : form rightB < form leftB := by
  rw [left_size, form_size rightB (fun _ => right_out)]
  exact Nat.mul_lt_mul_of_pos_left (by decide +kernel : costs rows rightB < bound) (primorial_pos _)

private def jetPair : List Row → (ℕ → ℕ) → ℕ × ℕ
  | [],_ => (1,0)
  | r::rs,b =>
      let (d,l) := jetPair rs b
      ((b r.p+1)*d, b r.p*d+(b r.p+1)*l)

private theorem jetPair_eq (l : List Row) (b : ℕ → ℕ) :
    jetPair l b = ((jets l b).coeff 0,(jets l b).coeff 1) := by
  induction l with
  | nil => simp [jetPair,jets,Polynomial.coeff_one]
  | cons r rs ih =>
    simp [jetPair,ih,jets,atom,Polynomial.mul_coeff_one,Polynomial.coeff_one,add_comm]

theorem left_jet : (recordJet (form leftB)).coeff 0 = targetD ∧
    (recordJet (form leftB)).coeff 1 = targetL := by
  have hj : recordJet (form leftB) = jets rows leftB := by
    rw [recordJet,form_support,jets,small_product (fun p => atom (leftB p))]
    calc
      _ = ∏ p ∈ supportPrimes, atom (leftB p) := Finset.prod_congr rfl fun p hp => by
        simp [extra, form_exponent,hp]
      _ = _ := (Finset.prod_subset small_subset (fun p hp ho => by simp [left_out hp ho,atom])).symm
  rw [hj]
  have h : jetPair rows leftB = (targetD,targetL) := by decide +kernel
  simpa [jetPair_eq] using h

end DivisorEndpoint

/-! ## Counting divisors of powers
Identify the normalized polynomial with the divisor count in the registered definition.
-/

namespace DivisorEndpoint
open Polynomial Filter

theorem count_identity {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ((m^k).divisors.card:ℝ) = ((k:ℝ)+1)^m.primeFactors.card * probe (recordJet m) k := by
  rw [Nat.card_divisors (pow_pos hm k).ne', Nat.primeFactors_pow m hk.ne',Nat.factorization_pow]
  rw [probe,realJet,recordJet,Polynomial.map_prod,Polynomial.eval_prod]
  push_cast
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [atom,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Nat.coe_castRingHom,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [← extra_succ hp]
  push_cast
  field_simp
  ring

theorem eventually_more {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hv : 0 < (recordJet n).coeff 0)
    (h : m.primeFactors.card < n.primeFactors.card ∨
      (m.primeFactors.card = n.primeFactors.card ∧ ((recordJet m).coeff 0 < (recordJet n).coeff 0 ∨
      ((recordJet m).coeff 0 = (recordJet n).coeff 0 ∧ (recordJet n).coeff 1 < (recordJet m).coeff 1)))) :
    ∀ᶠ k : ℕ in atTop, (m^k).divisors.card < (n^k).divisors.card := by
  filter_upwards [scaled_germ_lt _ _ _ _ hv h, eventually_gt_atTop 0] with k hk hk0
  rw [← count_identity hm hk0, ← count_identity hn hk0] at hk
  exact_mod_cast hk

end DivisorEndpoint

/-! ## A strict inequality throughout the open interval
Bound 3^x by 2^(8x/5), using 3^5 < 2^8. The remaining polynomial has positive coefficients after translating its argument by one.
-/

namespace DivisorEndpoint
private theorem shifted_pos (z : ℝ) (hz : 1 < z) :
    z^16 + z^13 + z^5 < z^18 + 2*z^8 := by
  obtain ⟨t, ht, rfl⟩ := exists_pos_add_of_lt' hz
  have he : (1+t)^18 + 2*(1+t)^8 - ((1+t)^16+(1+t)^13+(1+t)^5) =
    t^2 + 72*t^3 + 660*t^4 + 3024*t^5 + 8896*t^6 + 18684*t^7 +
    29603*t^8 + 36465*t^9 + 35464*t^10 + 27378*t^11 + 16731*t^12 +
    8007*t^13 + 2940*t^14 + 800*t^15 + 152*t^16 + 18*t^17 + t^18 := by ring
  have hp : 0 < (1+t)^18 + 2*(1+t)^8 - ((1+t)^16+(1+t)^13+(1+t)^5) := by
    rw [he]
    positivity
  linarith

private theorem power_mix (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (x : ℝ) :
    (a^j)^x = (a^x)^j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

theorem signature_lt (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (9:ℝ)^x + 6^x + 2^x < 12^x + 2*3^x := by
  let u := (2:ℝ)^x
  let v := (3:ℝ)^x
  let z := (2:ℝ)^(x/5)
  have hz : 1 < z := Real.one_lt_rpow (by norm_num) (by positivity : 0 < x/5)
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) hx
  have hu2 : u < 2 := by simpa [u] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hx1
  have huv : u ≤ v := Real.rpow_le_rpow (by norm_num) (by norm_num) hx.le
  have hzu : z^5 = u := by
    dsimp [z,u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    norm_num
  have hvz : v < z^8 := by
    have hh := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 3^5) (by norm_num : (3:ℝ)^5 < 2^8)
      (by positivity : 0 < x/5)
    rw [← Real.rpow_natCast (3:ℝ), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3),
      power_mix 2 (by norm_num)] at hh
    convert hh using 2 <;> norm_num [v,z] <;> ring
  have hs : 0 ≤ (z^8+v+u-u^2-2) := by
    nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hu2)]
  have hd := mul_nonneg (sub_nonneg.mpr hvz.le) hs
  have hpoly : (z^8)^2 + (u-u^2-2)*z^8 + u < 0 := by
    rw [← hzu]
    nlinarith only [shifted_pos z hz]
  have h9 : (9:ℝ)^x = v^2 := by
    rw [show (9:ℝ)=3^2 by norm_num, power_mix 3 (by norm_num)]
  have h6 : (6:ℝ)^x = u*v := by
    rw [show (6:ℝ)=2*3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have h12 : (12:ℝ)^x = u^2*v := by
    have h4 := power_mix 2 (by norm_num) 2 x
    rw [show (12:ℝ)=2^2*3 by norm_num, Real.mul_rpow (by positivity) (by norm_num), h4]
  change (9:ℝ)^x + 6^x + u < 12^x + 2*v
  rw [h9,h6,h12]
  nlinarith only [hd,hpoly]

end DivisorEndpoint

/-! ## The divisor record
First compare the number of distinct primes. When this is equal, the smaller integer has a cofactor strictly below the threshold. Finitely many eventual inequalities give one common cutoff.
-/

namespace DivisorEndpoint
open Filter
open scoped Topology
open OMA.S_oeis_a384669

private theorem generic_record (n s : ℕ) (hn : 0 < n)
    (hN : n = primorial s * s) (hcard : n.primeFactors.card = (Nat.primesLE s).card)
    (hv : 0 < (recordJet n).coeff 0)
    (hcmp : ∀ m : ℕ, cofactor m < s →
      (recordJet m).coeff 0 < (recordJet n).coeff 0 ∨
        ((recordJet m).coeff 0 = (recordJet n).coeff 0 ∧ (recordJet n).coeff 1 < (recordJet m).coeff 1)) :
    n ∈ B168264 := by
  have hpair (m : ℕ) (hm : 0 < m) (hmn : m<n) : ∀ᶠ k : ℕ in atTop,
      (m^k).divisors.card < (n^k).divisors.card := by
    apply eventually_more hm hn hv
    rcases lt_trichotomy m.primeFactors.card n.primeFactors.card with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h,?_⟩
      have hc : (Nat.primesLE s).card+0 ≤ m.primeFactors.card := by
        omega
      have hrad : primorial s ≤ radical m := by simpa using primorial_compare s m 0 hc
      have hs : cofactor m < s := by
        apply Nat.lt_of_mul_lt_mul_left (a:=primorial s)
        calc
          _ ≤ radical m * cofactor m := Nat.mul_le_mul_right _ hrad
          _ = m := split_cofactor hm
          _ < _ := hmn.trans_eq hN
      exact hcmp m hs
    · have hc : (Nat.primesLE s).card+1 ≤ m.primeFactors.card := by
        omega
      have hrad : primorial s * (s+1) ≤ radical m := by simpa using primorial_compare s m 1 hc
      have hle : radical m ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
      have hnlt : n < primorial s * (s+1) := hN ▸ Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (primorial_pos _)
      exact False.elim ((hnlt.trans_le (hrad.trans hle)).not_ge hmn.le)
  have hall : ∀ᶠ k : ℕ in atTop, ∀ m ∈ Finset.Ico 1 n, (m^k).divisors.card < (n^k).divisors.card :=
    (Finset.Ico 1 n).eventually_all.mpr fun m hm => hpair m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
  obtain ⟨K,hK⟩ := eventually_atTop.mp hall
  exact ⟨hn,K,fun k hk m hm hmn => hK k hk m (Finset.mem_Ico.mpr ⟨hm,hmn⟩)⟩


theorem deep_record : form leftB ∈ B168264 := by
  apply generic_record (form leftB) bound (form_pos _) left_size
    (congrArg Finset.card (form_support leftB))
  · rw [left_jet.1]
    decide
  · intro m hm
    rw [left_jet.1,left_jet.2]
    exact cofactor_certificate m hm

end DivisorEndpoint

/-! ## Exclusion from every interior record sequence
Cancel equal prime contributions. The strict power-sum comparison leaves an earlier integer with larger score for every 0 < x < 1.
-/

namespace DivisorEndpoint
open Filter
open scoped Topology
open OMA.S_oeis_a384669

private def exceptions : Finset ℕ := {2,3,5,7,11,13}

private theorem form_sum (x : ℝ) (b : ℕ → ℕ) :
    f x (form b) = ∑ p ∈ supportPrimes, ((b p+1:ℕ):ℝ)^x := by
  rw [f,form_support]
  exact Finset.sum_congr rfl fun p hp => by rw [form_exponent,if_pos hp]

private theorem outside_equal {p : ℕ} (hp : p∉exceptions) : leftB p = rightB p := by
  simp only [exceptions,Finset.mem_insert, Finset.mem_singleton] at hp
  unfold leftB rightB
  split <;> split <;> simp_all

theorem missing_record (x : ℝ) (hx : 0<x) (hx1 : x<1) : form leftB ∉ A x := by
  intro h
  have hlt := h.2 (form rightB) (form_pos _) witness_lt
  have he : exceptions ⊆ supportPrimes := by
    exact Finset.Subset.trans (by decide +kernel : exceptions ⊆ smallPrimes) small_subset
  let l := fun p => ((leftB p+1:ℕ):ℝ)^x
  let r := fun p => ((rightB p+1:ℕ):ℝ)^x
  have hsl : (∑ p ∈ exceptions,l p) < ∑ p ∈ exceptions,r p := by
    norm_num [exceptions,l,r,Finset.sum_insert,leftB,rightB]
    linarith only [signature_lt x hx hx1]
  have htail : (∑ p ∈ supportPrimes \ exceptions, l p) = ∑ p ∈ supportPrimes \ exceptions,r p :=
    Finset.sum_congr rfl fun p hp => by dsimp [l,r]; rw [outside_equal (Finset.mem_sdiff.mp hp).2]
  rw [form_sum,form_sum] at hlt
  change (∑ p ∈ supportPrimes, r p) < ∑ p ∈ supportPrimes,l p at hlt
  rw [← Finset.sum_sdiff (f:=r) he,← Finset.sum_sdiff (f:=l) he,htail] at hlt
  linarith


end DivisorEndpoint

/-! ## Failure of termwise convergence
At the fixed index of this divisor record, eventual equality would put it in an interior record sequence.
-/

namespace DivisorEndpoint
open OMA.S_oeis_a384669
open Filter
open scoped Topology
theorem endpoint_fails :
    ¬ (∀ n : ℕ, 1 ≤ n → ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      term x n = Nat.nth (· ∈ B168264) (n - 1)) := by
  classical
  intro hall
  let idx := Nat.count (· ∈ B168264) (form leftB)
  have hi := hall (idx+1) (Nat.succ_pos _)
  have he : Nat.nth (· ∈ B168264) idx = form leftB := Nat.nth_count deep_record
  simp only [Nat.add_sub_cancel,he,term] at hi
  obtain ⟨x,hx,hr⟩ := (hi.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1))).exists
  have hz : Nat.nth (· ∈ A x) idx ≠ 0 := hx ▸ (form_pos leftB).ne'
  exact missing_record x hr.1 hr.2 (hx ▸ Nat.nth_mem_of_ne_zero hz)

end DivisorEndpoint

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384669.main) := by
  intro h
  exact DivisorEndpoint.endpoint_fails h.2.1
