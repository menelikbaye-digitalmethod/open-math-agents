import OMAStatements.S_oeis_a356211

/-!
# Classification of the exceptions in OEIS A356211

There are two finite checks in the proof. For a listed exception, an odd
integer product forces every denominator to be odd. Sort the denominators.
For a tail of length k whose least denominator is at least t, its product
lies between 2^k and (2 + 1/t)^k, strictly above the lower bound when k > 0.
These bounds certify the finite search ruling out all fifteen listed values.

For the converse, use strong induction on the odd integer n. Write
n = 2^e C + 1 with C odd. If C already has a representation then the
identity proved in power_unit lifts it to n. Otherwise C is one of the
fifteen exceptional seeds. Short products handle e from 1 through 16.
For e ≥ 17, descend to the smaller odd integer m using a verified pattern
n = 2^h m + c. Each entry in the pattern splits off one permitted factor.
The remainder checks depend only on e − 17 modulo 840. Lean checks the
table for every exceptional seed and every residue using kernel reduction.

Conjecture: Hugo Pfoertner and Markus Sigg, https://oeis.org/A356211.
-/

namespace OddProductCheck
open OMA.S_oeis_a356211

private def factor (t : ℕ) : ℚ := 2+1/(t:ℚ)
private def value (ds : List ℕ) : ℚ := (ds.map factor).prod

private theorem cross (ds : List ℕ) (h : ∀ t ∈ ds, 1 < t) :
    value ds * (ds.prod:ℚ) = ((ds.map (fun t => 2*t+1)).prod : ℕ) := by
  induction ds with
  | nil => simp [value]
  | cons t ds ih =>
    have ht : 1 < t := h _ (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    change factor t * value ds * ↑(t*ds.prod) = ↑((2*t+1)*(ds.map (fun x => 2*x+1)).prod)
    have hfac : factor t * (t:ℚ) = (2*t+1:ℕ) := by
      unfold factor
      push_cast
      field_simp
    rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ = (factor t*(t:ℚ))*(value ds*(ds.prod:ℚ)) := by ring
      _ = _ := by rw [hfac,hi]

private theorem numerator_odd (ds : List ℕ) : Odd (ds.map (fun t => 2*t+1)).prod := by
  induction ds with
  | nil => decide
  | cons t ds ih => exact (show Odd (2*t+1) from ⟨t,rfl⟩).mul ih

private theorem factor_odd {ds : List ℕ} (h : Odd ds.prod) : ∀ t ∈ ds, Odd t := by
  induction ds with
  | nil => simp
  | cons x ds ih =>
    have ho := Nat.odd_mul.mp h
    simpa using And.intro ho.1 (ih ho.2)

private theorem bounds (lo : ℕ) (hl : 0 < lo) (ds : List ℕ) (h : ∀ t ∈ ds, lo ≤ t) :
    (2:ℚ)^ds.length ≤ value ds ∧ value ds ≤ (factor lo)^ds.length ∧
      (ds ≠ [] → (2:ℚ)^ds.length < value ds) := by
  induction ds with
  | nil => simp [value]
  | cons t ds ih =>
    obtain ⟨hmin,hmax,_⟩ := ih (fun x hx => h x (by simp [hx]))
    have ht := h t (by simp)
    have htpos : 0 < (t:ℚ) := by exact_mod_cast lt_of_lt_of_le hl ht
    have hf : (2:ℚ) < factor t := by unfold factor; linarith [one_div_pos.mpr htpos]
    have hfm : factor t ≤ factor lo := by
      unfold factor
      exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hl) (by exact_mod_cast ht)) _
    have hlower := mul_lt_mul_of_pos_right hf (show 0 < (2:ℚ)^ds.length by positivity)
    have hpos := (show 0 < (2:ℚ) by decide).trans hf
    have hstrict := hlower.trans_le (mul_le_mul_of_nonneg_left hmin hpos.le)
    change 2^(ds.length+1) ≤ factor t * value ds ∧
      factor t * value ds ≤ factor lo^(ds.length+1) ∧ _
    rw [pow_succ',pow_succ']
    exact ⟨hstrict.le,mul_le_mul hfm hmax ((pow_nonneg (by decide : (0:ℚ)≤2) ds.length).trans hmin) (hpos.le.trans hfm),fun _ => by simpa [value, pow_succ'] using hstrict⟩

private def possible : ℕ → ℕ → ℚ → Bool
  | 0, _, q => decide (q=1)
  | 1, lo, q =>
    let t := ⌊1/(q-2)⌋₊
    decide (lo ≤ t ∧ Odd t ∧ q = factor t)
  | k+2, lo, q =>
    if q ≤ 2^(k+2) ∨ factor lo^(k+2) < q then false
    else if q ≤ factor 144^(k+2) then true
    else (List.range 144).any fun t =>
      decide (lo ≤ t ∧ Odd t) && possible (k+1) t (q / factor t)

private theorem sound (ds : List ℕ) (hs : ds.Pairwise (· ≤ ·)) (lo : ℕ) (hl : 0 < lo)
    (hmem : ∀ t ∈ ds, lo ≤ t ∧ Odd t) : possible ds.length lo (value ds) = true := by
  induction ds generalizing lo with
  | nil => rfl
  | cons t ds ih =>
    have ht := hmem t (by simp)
    have htpos := lt_of_lt_of_le hl ht.1
    have htail := List.pairwise_cons.mp hs
    have hw : ∀ u ∈ ds, t ≤ u ∧ Odd u := fun u hu => ⟨htail.1 u hu,(hmem u (by simp [hu])).2⟩
    cases ds with
    | nil =>
      change decide _ = true
      simp only [decide_eq_true_eq]
      have hv : value [t] = factor t := by simp [value]
      have hh : 1/(value [t]-2)= (t:ℚ) := by rw [hv]; simp [factor]
      change lo ≤ ⌊1/(value [t]-2)⌋₊ ∧ Odd ⌊1/(value [t]-2)⌋₊ ∧ _
      rw [hh,Nat.floor_natCast]
      exact ⟨ht.1,ht.2,hv⟩
    | cons u ds =>
      have hh := bounds lo hl (t::u::ds) (fun x hx => (hmem x hx).1)
      change possible (ds.length+2) lo _ = true
      rw [possible]
      have hn : ¬(value (t::u::ds) ≤ 2^(ds.length+2) ∨ factor lo^(ds.length+2) < value (t::u::ds)) :=
        not_or.mpr ⟨not_le.mpr (hh.2.2 (by simp)),not_lt.mpr hh.2.1⟩
      rw [if_neg hn]
      split
      · rfl
      next hcut =>
        have hsmall : t < 144 := by
          by_contra! htbig
          have high := bounds 144 (by decide) (t::u::ds) (by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact htbig; exact htbig.trans (hw _ hx).1)
          exact hcut high.2.1
        apply List.any_eq_true.mpr
        refine ⟨t,List.mem_range.mpr hsmall,?_⟩
        have hv : value (t::u::ds) / factor t = value (u::ds) := by
          change factor t * _ / factor t = _
          exact mul_div_cancel_left₀ _ (by unfold factor; positivity)
        simpa [ht.1,ht.2,hv] using ih htail.2 t htpos hw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem none_of_list (n : ℕ) (hn : n ∈ exceptions) : ¬ Represented (n:ℚ) := by
  rintro ⟨ds,hmem,hprod⟩
  have agree (ys : List ℕ) : value ys = ((ys : List ℚ).map (fun t => 2+1/t)).prod := by
    induction ys with
    | nil => rfl
    | cons x xs ih => change factor x * value xs = (2+1/(x:ℚ))*_; rw [ih]; rfl
  have hval := (agree ds).trans hprod
  have hx := cross ds hmem
  rw [hval] at hx
  have hnumeq : n*ds.prod=(ds.map (fun t=>2*t+1)).prod := by exact_mod_cast hx
  have ho := Nat.odd_mul.mp (hnumeq ▸ numerator_odd ds : Odd (n*ds.prod))
  let xs := ds.mergeSort (· ≤ ·)
  have hperm : xs.Perm ds := List.mergeSort_perm _ _
  have hxv : value xs = n := ((hperm.map factor).prod_eq).trans hval
  have hm : ∀ t ∈ xs, 3 ≤ t ∧ Odd t := by
    intro t ht
    have h := hperm.mem_iff.mp ht
    have hodd := factor_odd ho.2 t h
    exact ⟨by obtain ⟨a,ha⟩ := hodd; have := hmem t h; omega,hodd⟩
  have hw := sound xs (List.pairwise_mergeSort' (· ≤ ·) _) 3 (by decide) hm
  rw [hxv] at hw
  have hnle : n ≤ 127 := by simp [exceptions] at hn; omega
  have hk : xs.length < 7 := by
    by_contra! hlen
    have hpow := pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 2) hlen
    have hb := (bounds 3 (by decide) xs (fun t ht => (hm t ht).1)).1
    rw [hxv] at hb
    norm_num at hpow
    exact (by omega : ¬128 ≤ n) (by exact_mod_cast (show (128:ℚ) ≤ n from hpow.trans hb))
  have chk : ∀ i : Fin 15, ∀ k : Fin 7, possible k.val 3 (exceptions[i.val]'(by exact i.isLt) : ℚ) = false := by
    decide +kernel
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hn
  have hc := chk ⟨i,hi⟩ ⟨xs.length,hk⟩
  change possible xs.length 3 (exceptions[i] : ℚ) = false at hc
  rw [he] at hc
  simp_all
end OddProductCheck

namespace RationalProducts
open OMA.S_oeis_a356211

theorem append {q r : ℚ} (hq : Represented q) (hr : Represented r) :
    Represented (q*r) := by
  obtain ⟨xs,hxs,rfl⟩ := hq
  obtain ⟨ys,hys,rfl⟩ := hr
  refine ⟨xs ++ ys,?_,by simp⟩
  exact fun t ht => (List.mem_append.mp ht).elim (hxs t) (hys t)

theorem single {t : ℕ} (ht : 1 < t) : Represented (2+1/(t:ℚ)) :=
  ⟨[t],by simpa using ht,by simp⟩

/-- Splitting the excess 1/m gives a factor and a smaller exponent. -/
theorem power_unit (k m : ℕ) (hm : 0 < m) (h : 1 < m ∨ 0 < k) :
    Represented ((2:ℚ)^(k+1)+1/(m:ℚ)) := by
  induction k generalizing m with
  | zero =>
    simpa using single (t:=m) (by omega)
  | succ k ih =>
    let a := 2^(k+1)
    let t := a*m+1
    let M := m*(2*t+1)
    have ha : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
    have ht : 1 < t := by dsimp [t]; have := Nat.mul_pos ha hm; omega
    have hM : 1 < M := by dsimp [M]; nlinarith [Nat.mul_le_mul_left (2*t+1) (show 1 ≤ m by omega)]
    have hi := ih M (by omega) (Or.inl hM)
    convert append (single ht) hi using 1
    have hA : (a:ℚ)=(2:ℚ)^(k+1) := by simp [a]
    rw [pow_succ, ← hA]
    have hm' : (m:ℚ) ≠ 0 := by positivity
    have ht' : (t:ℚ) ≠ 0 := by positivity
    have hM' : (M:ℚ) ≠ 0 := by positivity
    field_simp
    push_cast [M,t] at *
    ring

theorem lifted {m : ℕ} (hr : Represented (m:ℚ)) (hm : 0 < m)
    (k : ℕ) (h : 1 < m ∨ 0 < k) : Represented ((2:ℚ)^(k+1)*m+1) := by
  convert append hr (power_unit k m hm h) using 1
  field_simp

/-- A rational prefix can move the induction to a different, smaller integer m. -/
theorem prefixed {n a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m)
    (k : ℕ) (h : 1 < a*m ∨ 0 < k) (he : b*n = a*m*2^(k+1)+1)
    (hp : Represented ((a:ℚ)/b)) (hr : Represented (m:ℚ)) : Represented (n:ℚ) := by
  have hi := append (append hp hr) (power_unit k (a*m) (Nat.mul_pos ha hm) h)
  have he' : (b:ℚ)*n = a*m*(2:ℚ)^(k+1)+1 := by exact_mod_cast he
  convert hi using 1
  push_cast
  field_simp
  linear_combination he'

private theorem peel {A c r m t : ℕ} (hm : 0 < m) (ht : 1 < t)
    (he : c*t = A*m+r)
    (hr : Represented ((A:ℚ)+(r:ℚ)/(m*(2*t+1)))) :
    Represented ((2:ℚ)*A+(c:ℚ)/m) := by
  have hq : (c:ℚ)*t = A*m+r := by exact_mod_cast he
  convert append (single ht) hr using 1
  have h1 : (m:ℚ) ≠ 0 := by positivity
  have h2 : (t:ℚ) ≠ 0 := by positivity
  have h3 : (2*(t:ℚ)+1) ≠ 0 := by positivity
  field_simp
  linear_combination hq

/-- Check divisibility at each factor split, retaining residues modulo the remaining product. -/
private def passes (h c z : ℕ) : List ℕ → Bool
  | [] => decide (0<h ∧ 0<c ∧ c≤501 ∧ c ∣ z)
  | r::rs =>
    let a := 2^(h-1)
    let v := a*z+r
    let w := r*rs.prod
    decide (1<h ∧ 0<c ∧ c≤501 ∧ c ∣ v) &&
      passes (h-1) r ((z*(2*(v/c)+1))%w) rs

private theorem sound_path (rs : List ℕ) (h c z m : ℕ) (hm : 1024 ≤ m)
    (hz : m ≡ z [MOD c*rs.prod]) (pass : passes h c z rs = true) :
    Represented ((2:ℚ)^h+(c:ℚ)/m) := by
  induction rs generalizing h c z m with
  | nil =>
    simp only [passes,decide_eq_true_eq] at pass
    obtain ⟨hh,hc,hc',hd⟩ := pass
    simp only [List.prod_nil,mul_one] at hz
    have hd' : c ∣ m := Nat.dvd_of_mod_eq_zero (Eq.trans hz (Nat.mod_eq_zero_of_dvd hd))
    obtain ⟨u,hu⟩ := hd'
    have hupos : 1 < u := by
      by_contra! hu1
      have := Nat.mul_le_mul_left c hu1
      omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    rw [hk,hu]
    convert power_unit k u (by omega) (Or.inl hupos) using 1
    push_cast
    field_simp
  | cons r rs ih =>
    simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨hh,hc,hc',hd⟩,hr⟩ := pass
    let a := 2^(h-1)
    let t := (a*m+r)/c
    let u := (a*z+r)/c
    let w := r*rs.prod
    change m ≡ z [MOD c*w] at hz
    have hv : a*m+r ≡ a*z+r [MOD c*w] := (hz.mul_left a).add_right r
    have hd' : c ∣ a*m+r := Nat.dvd_of_mod_eq_zero
      (Eq.trans (hv.of_dvd (dvd_mul_right c w)) (Nat.mod_eq_zero_of_dvd hd))
    have he : c*t = a*m+r := Nat.mul_div_cancel' hd'
    have ht : 1 < t := by
      by_contra! hsmall
      have h1 := Nat.mul_le_mul_left c hsmall
      have h2 : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
      have h3 := Nat.mul_le_mul_right m h2
      omega
    have htu : t ≡ u [MOD w] := by
      have hdiv := congrArg (fun x : ℕ => x/c) (show (a*m+r)%(c*w)=(a*z+r)%(c*w) from hv)
      simpa [Nat.ModEq,t,u,Nat.mod_mul_right_div_self] using hdiv
    have hnew := (hz.of_dvd (dvd_mul_left w c)).mul ((htu.mul_left 2).add_right 1)
    have hz' : m*(2*t+1) ≡ (z*(2*u+1))%w [MOD w] := by
      simpa [Nat.ModEq] using hnew
    have hM : 1024 ≤ m*(2*t+1) := by
      have hl := Nat.mul_le_mul_left m (show 1 ≤ 2*t+1 by omega)
      omega
    have hi := ih (h-1) r _ (m*(2*t+1)) hM hz' hr
    have hA : (a:ℚ)=(2:ℚ)^(h-1) := by simp [a]
    have hcast : ((m*(2*t+1):ℕ):ℚ) = (m:ℚ)*(2*t+1) := by push_cast; rfl
    rw [←hA,hcast] at hi
    have hpeel := peel (by omega : 0 < m) ht he hi
    have hpow : (2:ℚ)^h = 2*(a:ℚ) := by
      conv_lhs => rw [show h=h-1+1 by omega,pow_succ']
      rw [hA]
    rw [hpow]; exact hpeel

private structure Pattern where
  h : ℕ
  offset : ℕ
  remainders : List ℕ

private def Pattern.first (p : Pattern) := 2^p.h*p.offset+1
private def Pattern.modulus (p : Pattern) := p.first*p.remainders.prod
private def Pattern.seed (p : Pattern) (C e : ℕ) := C*2^(17-p.h)*2^e-p.offset
private def Pattern.valid (p : Pattern) : Bool := decide
  (0<p.h ∧ p.h≤5 ∧ Odd p.offset ∧ p.offset≤501 ∧ 2^840 % p.modulus=1%p.modulus)
private def Pattern.works (p : Pattern) (C e : ℕ) : Bool :=
  passes p.h p.first (p.seed C e % p.modulus) p.remainders

set_option maxRecDepth 10000 in
private theorem Pattern.sound (p : Pattern) (C e : ℕ) (hC : 0 < C)
    (hv : p.valid = true) (hw : p.works C (e%840) = true)
    (ih : ∀ m < C*2^(17+e)+1, Odd m → m ∉ exceptions → Represented (m:ℚ)) :
    Represented ((C*2^(17+e)+1:ℕ):ℚ) := by
  obtain ⟨hh,hh',ho,hoff,hwmod⟩ : 0<p.h ∧ p.h≤5 ∧ Odd p.offset ∧ p.offset≤501 ∧
      2^840 % p.modulus=1%p.modulus := of_decide_eq_true hv
  let B := C*2^(17-p.h)
  have hB : 4096 ≤ B := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ 17-p.h by omega)
    exact h1.trans (by dsimp [B]; simpa using Nat.mul_le_mul_right (2^(17-p.h)) hC)
  have hg (x : ℕ) : 4096 ≤ B*2^x := hB.trans (by
    simpa using Nat.mul_le_mul_left B (Nat.one_le_pow x 2 (by decide)))
  have hp : 2^e ≡ 2^(e%840) [MOD p.modulus] := by
    have h : 2^840 ≡ 1 [MOD p.modulus] := hwmod
    have z := (h.pow (e/840)).mul_left (2^(e%840))
    rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at z
    exact z
  have hseed : p.seed C e ≡ p.seed C (e%840) [MOD p.modulus] :=
    (hp.mul_left B).sub_right (hoff.trans ((by decide : 501 ≤ 4096).trans (hg e))) (hoff.trans ((by decide : 501 ≤ 4096).trans (hg (e%840))))
  let m := p.seed C e
  have hm : 1024 ≤ m := by change 1024 ≤ B*2^e-p.offset; have := hg e; omega
  have hstep := sound_path p.remainders p.h p.first _ m hm
    (show m ≡ p.seed C (e%840)%p.modulus [MOD p.modulus] by simpa [Nat.ModEq] using hseed) hw
  have hb : m+p.offset=B*2^e := Nat.sub_add_cancel (hoff.trans ((by decide : 501 ≤ 4096).trans (hg e)))
  have hpow : 2^p.h * (B*2^e) = C*2^(17+e) := by
    have hj : (2:ℕ)^p.h * 2^(17-p.h) = 2^17 := by
      rw [←pow_add,show p.h+(17-p.h)=17 by omega]
    calc
      _ = C*(2^p.h*2^(17-p.h))*2^e := by dsimp [B]; ac_rfl
      _ = _ := by rw [hj,pow_add]; ac_rfl
  have he : 2^p.h*m+p.first = C*2^(17+e)+1 := by
    unfold Pattern.first
    rw [←hpow,←hb,Nat.mul_add]
    omega
  have hlt : m < C*2^(17+e)+1 := by
    have hz := Nat.mul_le_mul_right m (Nat.one_le_pow p.h 2 (by decide))
    have hfirst : 0 < p.first := Nat.succ_pos _
    omega
  have hodd : Odd m := by
    have heven : 2 ∣ B*2^e := by
      have heq : 17-p.h = (16-p.h)+1 := by omega
      dsimp [B]
      rw [heq,pow_succ]
      exact ⟨C*2^(16-p.h)*2^e,by ring⟩
    obtain ⟨v,hv⟩ := ho
    rw [Nat.odd_iff]; omega
  have notmem : m ∉ exceptions := by simp [exceptions]; omega
  have hrep := append (ih m hlt hodd notmem) hstep
  rw [←he]
  convert hrep using 1
  push_cast
  have hq : (m:ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  field_simp

/-- The height, odd offset and successive remainders for each large-exponent pattern. -/
private def patterns : List Pattern := [
  ⟨2,1,[]⟩,
  ⟨2,1,[1]⟩,
  ⟨2,1,[3]⟩,
  ⟨3,1,[1]⟩,
  ⟨2,1,[9]⟩,
  ⟨3,1,[7]⟩,
  ⟨2,5,[1]⟩,
  ⟨2,1,[39]⟩,
  ⟨3,1,[13]⟩,
  ⟨2,3,[1]⟩,
  ⟨2,3,[3]⟩,
  ⟨4,1,[1]⟩,
  ⟨2,11,[7]⟩,
  ⟨4,1,[3, 5]⟩,
  ⟨3,3,[9, 1]⟩,
  ⟨3,1,[31]⟩,
  ⟨2,5,[]⟩,
  ⟨2,1,[119]⟩,
  ⟨3,3,[3]⟩,
  ⟨5,1,[1]⟩,
  ⟨4,1,[3]⟩,
  ⟨4,1,[13]⟩,
  ⟨4,1,[15]⟩,
  ⟨2,29,[5]⟩,
  ⟨4,1,[13, 45]⟩,
  ⟨2,1,[29]⟩,
  ⟨2,1,[13]⟩,
  ⟨3,1,[31, 35]⟩,
  ⟨2,1,[129]⟩,
  ⟨2,3,[7]⟩,
  ⟨2,7,[1]⟩,
  ⟨5,1,[7, 3]⟩,
  ⟨2,15,[]⟩,
  ⟨3,1,[7, 11]⟩,
  ⟨3,1,[17, 7]⟩,
  ⟨4,1,[7, 9]⟩,
  ⟨4,1,[11, 15]⟩,
  ⟨3,19,[5, 1]⟩,
  ⟨4,1,[15, 29, 13]⟩,
  ⟨4,1,[61, 15]⟩,
  ⟨2,5,[33]⟩,
  ⟨2,23,[33]⟩,
  ⟨3,1,[13, 17]⟩,
  ⟨4,1,[21, 429]⟩,
  ⟨4,1,[165, 15]⟩,
  ⟨4,1,[11]⟩,
  ⟨3,5,[1]⟩,
  ⟨2,81,[9]⟩,
  ⟨4,1,[11, 41, 5]⟩,
  ⟨2,1,[339]⟩,
  ⟨2,19,[15]⟩,
  ⟨4,1,[165]⟩,
  ⟨4,1,[55, 15]⟩,
  ⟨2,1,[49]⟩,
  ⟨4,1,[31, 3]⟩,
  ⟨4,1,[129, 75]⟩,
  ⟨4,1,[435, 105]⟩,
  ⟨2,3,[11]⟩,
  ⟨2,3,[77]⟩,
  ⟨4,1,[435]⟩,
  ⟨2,5,[123]⟩,
  ⟨3,1,[7, 55]⟩,
  ⟨3,3,[13, 21]⟩,
  ⟨3,3,[39, 3]⟩,
  ⟨3,5,[25, 7]⟩,
  ⟨4,1,[87, 65]⟩,
  ⟨2,7,[403]⟩,
  ⟨4,3,[1]⟩,
  ⟨4,3,[5]⟩,
  ⟨3,13,[29]⟩,
  ⟨2,75,[33]⟩,
  ⟨2,105,[1]⟩,
  ⟨4,31,[1]⟩,
  ⟨3,1,[211, 473]⟩,
  ⟨4,1,[49, 65]⟩,
  ⟨3,3,[29, 3]⟩,
  ⟨3,3,[49, 1]⟩,
  ⟨3,3,[49, 183]⟩,
  ⟨3,5,[29, 55]⟩,
  ⟨3,5,[203, 35]⟩,
  ⟨3,5,[211, 77]⟩,
  ⟨4,3,[221, 3]⟩,
  ⟨3,47,[77, 7]⟩,
  ⟨4,1,[43, 11, 5]⟩,
  ⟨4,1,[49, 65, 15]⟩,
  ⟨4,1,[87, 155, 5]⟩,
  ⟨4,7,[11, 7, 5]⟩,
  ⟨4,7,[245, 31, 369]⟩,
  ⟨4,19,[49, 43, 93]⟩]

private theorem patterns_valid : ∀ p ∈ patterns, p.valid = true := by decide +kernel

private def cores : Fin 15 → ℕ := ![3,7,13,15,27,29,31,53,57,59,61,63,107,123,127]
private theorem core_index {c : ℕ} (hc : c ∈ exceptions) : ∃ i : Fin 15, cores i = c := by
  simp [exceptions] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩
  · exact ⟨10,rfl⟩
  · exact ⟨11,rfl⟩
  · exact ⟨12,rfl⟩
  · exact ⟨13,rfl⟩
  · exact ⟨14,rfl⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem cover_check (i : Fin 15) : ∀ j : Fin 840,
    patterns.any (fun p => p.works (cores i) j.val) = true := by
  fin_cases i <;> decide +kernel

private theorem large (c e : ℕ) (hc : c ∈ exceptions)
    (ih : ∀ m < c*2^(17+e)+1, Odd m → m ∉ exceptions → Represented (m:ℚ)) :
    Represented ((c*2^(17+e)+1:ℕ):ℚ) := by
  obtain ⟨i,rfl⟩ := core_index hc
  obtain ⟨p,hp,hw⟩ := List.any_eq_true.mp (cover_check i ⟨e%840,Nat.mod_lt _ (by decide)⟩)
  exact p.sound _ e (by fin_cases i <;> decide) (patterns_valid p hp) hw ih

/-- Certificates for the remaining small exponents. -/
private inductive Short where
  | known
  | split (a b : ℕ)
  | ratio (m : ℕ) (ds : List ℕ)
  | dyadic (a b m k : ℕ) (ds : List ℕ)

private def smaller (m n : ℕ) : Bool := decide (m<n ∧ Odd m ∧ m ∉ exceptions)
private def listed (ds : List ℕ) (q : ℚ) : Bool :=
  decide ((∀ t ∈ ds, 1<t) ∧ (ds.map (fun t => 2+1/(t:ℚ))).prod=q)

private theorem from_list {ds : List ℕ} {q : ℚ} (h : listed ds q = true) : Represented q := by
  obtain ⟨hb,hq⟩ := of_decide_eq_true h
  exact ⟨ds,hb,hq⟩

private def Short.valid (n : ℕ) : Short → Bool
  | .known => decide (n ∈ exceptions)
  | .split a b => decide (n=a*b) && smaller a n && smaller b n
  | .ratio m ds => decide (0 < m) && smaller m n && listed ds ((n:ℚ)/m)
  | .dyadic a b m k ds =>
    decide (0 < a ∧ 0 < b ∧ 0 < m ∧ (1 < a*m ∨ 0 < k) ∧ b*n=a*m*2^(k+1)+1) &&
      smaller m n && listed ds ((a:ℚ)/b)

private theorem Short.sound (cert : Short) (n : ℕ) (hx : n ∉ exceptions)
    (ih : ∀ m < n, Odd m → m ∉ exceptions → Represented (m:ℚ))
    (h : cert.valid n = true) : Represented (n:ℚ) := by
  have useSmall {m} (hsmall : smaller m n = true) : Represented (m:ℚ) := by
    obtain ⟨hl,ho,he⟩ := of_decide_eq_true hsmall
    exact ih m hl ho he
  cases cert with
  | known => exact (hx (of_decide_eq_true h)).elim
  | split a b =>
    simp only [Short.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨he,ha⟩,hb⟩ := h
    have hrep := append (useSmall ha) (useSmall hb)
    simpa [he] using hrep
  | ratio m ds =>
    simp only [Short.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hm,hs⟩,hl⟩ := h
    convert append (useSmall hs) (from_list hl) using 1
    field_simp
  | dyadic a b m k ds =>
    simp only [Short.valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha,hb,hm,hk,he⟩,hs⟩,hl⟩ := h
    exact prefixed ha hb hm k hk he (from_list hl) (useSmall hs)

private def shortTable : Fin 15 → Fin 16 → Short := ![
  ![.known, .known, .split 5 5, .ratio 5 [3, 11, 115],
     .dyadic 11 5 11 1 [5],
     .dyadic 15 7 45 0 [7],
     .split 5 77, .ratio 91 [9, 693, 342589],
     .dyadic 19 9 91 2 [9],
     .dyadic 15 7 717 0 [7],
     .split 5 1229, .dyadic 51 25 753 2 [25],
     .dyadic 43 9 643 2 [3, 21],
     .split 19 2587, .split 5 19661, .dyadic 1905 469 12101 1 [63, 67]],
  ![.known, .known, .known, .dyadic 77 15 11 0 [3, 5],
     .split 5 45, .dyadic 11 5 51 1 [5],
     .split 23 39, .split 11 163, .split 5 717, .dyadic 71 35 1767 0 [35],
     .split 9 1593, .dyadic 31 15 6937 0 [15],
     .split 5 11469, .dyadic 77 15 11171 0 [3, 5],
     .split 157 1461, .split 79 5807],
  ![.known, .known, .split 5 21, .split 11 19, .ratio 99 [11, 69],
     .dyadic 167 83 207 0 [83],
     .split 5 333, .dyadic 815 189 193 1 [7, 81],
     .split 21 317, .dyadic 335 77 765 1 [7, 33],
     .split 5 5325, .dyadic 11 5 6051 1 [5],
     .split 9 11833, .split 11 19363, .split 5 85197, .split 47 18127],
  ![.known, .known, .split 11 11, .ratio 11 [3, 3, 83, 90013],
     .dyadic 7 3 103 0 [3],
     .ratio 217 [5, 77],
     .split 17 113, .split 23 167, .dyadic 39 19 1871 0 [19],
     .dyadic 27 13 1849 1 [13],
     .dyadic 7 3 6583 0 [3],
     .dyadic 207 49 909 3 [11, 49],
     .split 11 11171, .dyadic 7 3 52663 0 [3],
     .split 17 28913, .split 19 51739],
  ![.split 5 11, .dyadic 49 9 5 1 [3, 3],
     .dyadic 33 7 23 0 [3, 49],
     .dyadic 15 7 101 0 [7],
     .split 5 173, .split 19 91, .dyadic 155 33 23 4 [3, 77],
     .dyadic 15 7 1613 0 [7],
     .split 5 2765, .split 43 643, .split 11 5027, .split 37 2989, .split 5 44237, .split 277 1597, .split 97 9121, .dyadic 15 7 412877 0 [7]],
  ![.known, .dyadic 7 3 25 0 [3],
     .ratio 1 [3, 3, 3, 5, 13, 147, 4543],
     .split 5 93, .dyadic 7 3 199 0 [3],
     .dyadic 11 5 211 1 [5],
     .split 47 79, .split 5 1485, .dyadic 23 5 807 1 [5, 11],
     .split 19 1563, .dyadic 7 3 12727 0 [3],
     .split 5 23757, .split 353 673, .split 9 52793, .split 359 2647, .split 5 380109],
  ![.known, .split 5 25, .ratio 11 [3, 3, 13, 539],
     .ratio 105 [3, 35],
     .ratio 225 [5, 165],
     .split 5 397, .split 9 441, .dyadic 467 233 495 2 [233],
     .split 11 1443, .split 5 6349, .dyadic 367 183 15829 0 [183],
     .split 19 6683, .split 9 28217, .split 5 101581, .split 571 1779, .split 503 4039],
  ![.known, .dyadic 121 25 11 1 [5, 5],
     .split 5 85, .dyadic 23 11 203 0 [11],
     .dyadic 21 5 101 1 [13, 45],
     .split 9 377, .split 5 1357, .dyadic 331 165 1691 1 [165],
     .split 11 2467, .split 79 687, .split 5 21709, .split 9 24121, .split 509 853, .split 37 23469, .split 5 347341, .split 19 182811],
  ![.split 5 23, .ratio 21 [3, 3, 343],
     .dyadic 27 13 55 1 [13],
     .split 11 83, .split 5 365, .split 41 89, .dyadic 151 37 447 1 [37, 75],
     .dyadic 7 3 3127 0 [3],
     .split 5 5837, .dyadic 117 25 1559 2 [3, 175],
     .dyadic 7 3 25015 0 [3],
     .split 23 10151, .split 5 93389, .split 11 84899, .split 113 16529, .dyadic 15 7 871629 0 [7]],
  ![.ratio 25 [3, 25],
     .ratio 25 [3, 35, 355],
     .split 11 43, .split 5 189, .dyadic 31 15 457 0 [15],
     .ratio 925 [25, 629],
     .split 83 91, .split 5 3021, .split 17 1777, .split 9 6713, .dyadic 11 5 13731 1 [5],
     .split 5 48333, .split 11 43939, .split 41 23577, .split 263 7351, .split 5 773325],
  ![.known, .ratio 51 [3, 17],
     .ratio 111 [5, 407],
     .dyadic 11 5 111 1 [5],
     .split 9 217, .split 5 781, .split 19 411, .split 23 679, .split 87 359, .split 5 12493, .split 9 13881, .dyadic 393 95 30199 0 [19, 65],
     .dyadic 49 9 11473 2 [3, 3],
     .split 5 199885, .split 93 21493, .split 11 363427],
  ![.known, .split 11 23, .split 5 101, .ratio 125 [57, 2213, 3349375],
     .dyadic 57 13 115 1 [9, 13],
     .split 37 109, .split 5 1613, .dyadic 19 9 955 2 [9],
     .dyadic 1521 361 957 2 [19, 19],
     .dyadic 11 5 7331 1 [5],
     .split 5 25805, .split 11 23459, .split 19 27163, .dyadic 15 7 240845 0 [7],
     .split 5 412877, .split 137 30137],
  ![.split 5 43, .split 11 39, .dyadic 21 5 51 1 [13, 45],
     .dyadic 7 3 367 0 [3],
     .split 5 685, .split 9 761, .dyadic 7 3 2935 0 [3],
     .split 23 1191, .split 5 10957, .dyadic 7 3 23479 0 [3],
     .split 419 523, .split 9 48697, .split 5 175309, .split 39 44951, .split 43 81539, .split 41 171033],
  ![.ratio 25 [3, 9, 175],
     .dyadic 15 7 115 0 [7],
     .split 5 197, .split 11 179, .dyadic 39 19 959 0 [19],
     .dyadic 7 3 1687 0 [3],
     .split 5 3149, .dyadic 869 195 3533 0 [5, 39],
     .split 71 887, .split 17 7409, .split 5 50381, .dyadic 7 3 107959 0 [3],
     .dyadic 43 21 123023 1 [21],
     .split 11 183203, .split 5 806093, .dyadic 27 13 970297 1 [13]],
  ![.split 5 51, .dyadic 7 3 109 0 [3],
     .split 9 113, .dyadic 11 5 231 1 [5],
     .split 5 813, .split 11 739, .dyadic 71 35 4007 0 [35],
     .split 41 793, .split 5 13005, .split 47 2767, .split 181 1437, .dyadic 151 75 129187 0 [75],
     .split 5 208077, .split 37 56237, .split 9 462393, .split 11 756643]]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem short_check : ∀ i : Fin 15, ∀ j : Fin 16,
    (shortTable i j).valid (cores i*2^(j.val+1)+1) = true := by decide +kernel

theorem classified {n : ℕ} (ho : Odd n) (hx : n ∉ exceptions) : Represented (n:ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hone : n=1
    · subst n; exact ⟨[],by simp,by simp⟩
    obtain ⟨e,c,hc,he⟩ := Nat.exists_eq_two_pow_mul_odd (n:=n-1) (by obtain ⟨a,ha⟩ := ho; omega)
    cases e with
    | zero => simp only [pow_zero, one_mul] at he; obtain ⟨u,hu⟩ := ho; obtain ⟨v,hv⟩ := hc; omega
    | succ k =>
      have hn : n=c*2^(k+1)+1 := by rw [mul_comm]; obtain ⟨v,hv⟩ := ho; omega
      by_cases hexc : c ∈ exceptions
      · obtain ⟨i,rfl⟩ := core_index hexc
        subst n
        by_cases hsmall : k<16
        · exact (shortTable i ⟨k,hsmall⟩).sound _ hx ih (short_check i ⟨k,hsmall⟩)
        · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 16 ≤ k by omega)
          have heq : k+1 = 17+j := by omega
          rw [heq] at ih ⊢
          exact large _ j hexc ih
      · have hcp : 0 < c := by obtain ⟨v,hv⟩ := hc; omega
        have hl : c<n := by
          have h1 := Nat.mul_le_mul_left c (Nat.one_le_pow (k+1) 2 (by decide))
          omega
        have hk : 1<c ∨ 0 < k := by
          by_contra! hh
          have hck : c=1 ∧ k=0 := by omega
          obtain ⟨rfl,rfl⟩ := hck
          exact hx (hn ▸ (by decide : 3 ∈ exceptions))
        have hrep := lifted (ih c hl hc hexc) hcp k hk
        simpa [hn,mul_comm] using hrep

end RationalProducts

theorem OMA.solution : type_of% @OMA.S_oeis_a356211.main := by
  intro n ho
  constructor
  · intro hn
    by_contra hm
    exact hn (RationalProducts.classified ho hm)
  · exact OddProductCheck.none_of_list n
