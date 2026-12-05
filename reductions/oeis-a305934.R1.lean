import OMAStatements.S_oeis_a305934

/-!
# Decimal zeroes in powers of three

Decode the decimal word in positions 5 through t+4 from the right. Within each
exponent class modulo 500 the map from t further exponent digits to that word
is a bijection. The inverse uses binary modular powering and at most ten
trials per digit; it never constructs the full power of three.

For arbitrary translated exponent windows, `decimal_sieve` proves the exact
binomial law for the zero count in the word, a uniform concentration bound
for actual zeroes, and the number of words that still need inspection. For each of them, the two
remaining assertions concern the leading quotient, with its suffix removed.

Source: https://oeis.org/A305934. The suffix-period argument and global
one-zero count were previously described by @perturbedmuffin in desk note
#601014. Credit: @vick33.
-/

namespace OMA.R_oeis_a305934_R1

open Finset Polynomial

lemma nat_eq_indicator_swap (x y : ℕ) : (if x=y then 1 else 0 : ℕ) = (if y=x then 1 else 0) := by
  by_cases h : x=y
  · simp [h]
  · simp [h, Ne.symm h]

lemma card_atMostOne {α : Type} [Fintype α] (z : α → ℕ) :
    (Finset.univ.filter (fun k => z k ≤ 1)).card =
    (Finset.univ.filter (fun k => z k = 0)).card + (Finset.univ.filter (fun k => z k = 1)).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> omega

/-- A suffix with no zeroes leaves exactly-one-zero to be ruled out in the upper quotient. -/
def H1 : Prop :=
  let zeros : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ previous n => previous (n/10) + if n%10=0 then 1 else 0)
  ∃ T : ℕ, ∀ t ≥ T, ∀ j : ℕ, 1 ≤ j → j < 10 → ∀ r < 500, ∀ u : Fin (10^t),
    zeros 4 (3^r) + zeros t u.val = 0 → ∀ x : Fin (10^t),
      let k := r+500*(j*10^t)+500*x.val
      3^k/10000 % 10^t = u.val →
        (Nat.digits 10 ((3^k/10000)/10^t)).count 0 ≠ 1

/-- For a suffix already containing exactly one zero, a single zero in the upper quotient suffices. -/
def H2 : Prop :=
  let zeros : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ previous n => previous (n/10) + if n%10=0 then 1 else 0)
  ∃ T : ℕ, ∀ t ≥ T, ∀ j : ℕ, 1 ≤ j → j < 10 → ∀ r < 500, ∀ u : Fin (10^t),
    zeros 4 (3^r) + zeros t u.val = 1 → ∀ x : Fin (10^t),
      let k := r+500*(j*10^t)+500*x.val
      3^k/10000 % 10^t = u.val →
        0 < (Nat.digits 10 ((3^k/10000)/10^t)).count 0

/- The binomial frequency law, the uniform concentration estimate, and the implication
from the two upper-quotient conditions are certified together. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem decimal_sieve :
  let zeros : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ previous n => previous (n/10) + if n%10=0 then 1 else 0)
  (∀ a t z : ℕ, (@Finset.filter (Fin (10^t*500)) (fun k => zeros t (3^(a+k.val)/10000)=z) (fun k => Nat.decEq (zeros t (3^(a+k.val)/10000)) z) Finset.univ).card = 500*(9^(t-z)*t.choose z)) ∧
  (∀ a r : ℕ, 3*(20*r+4) ≤ a →
    ((Finset.univ : Finset (Fin (10^(20*r)*500))).filter
      (fun k => (Nat.digits 10 (3^(a+k.val))).count 0 ≤ r)).card * 4^r ≤
        (500*10^(20*r))*3^r) ∧
  (∀ a t : ℕ, (@Finset.filter (Fin (10^t*500)) (fun k => zeros t (3^(a+k.val)/10000) ≤ 1) (fun k => Nat.decLe (zeros t (3^(a+k.val)/10000)) 1) Finset.univ).card = 500*(9^t+t*9^(t-1))) ∧
  (∀ a t : ℕ, Function.Bijective (fun x : Fin (10^t) =>
    (⟨3^(a+500*x.val)/10000 % 10^t, Nat.mod_lt _ (by positivity)⟩ : Fin (10^t)))) ∧
  (H1 → H2 → type_of% @OMA.S_oeis_a305934.main) := by
  let width (t : ℕ) : ℕ := 10000 * 10^t
  let stride (t : ℕ) : ℕ := 500 * 10^t

  have pow_linear (x n : ℕ) : ∃ z : ℕ, (1+x)^n = 1+n*x+x^2*z := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨z,h⟩ := ih
      refine ⟨n+z+x*z, ?_⟩
      rw [pow_succ, h]
      ring

  have slope (t : ℕ) : ∃ c : ℕ, 3^(stride t) = 1 + width t * (1+10*c) := by
    induction t with
    | zero => exact ⟨3^500 / 100000, by decide +kernel⟩
    | succ t ih =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨z,hz⟩ := pow_linear (width t * (1+10*c)) 10
      refine ⟨c+100*10^t*(1+10*c)^2*z, ?_⟩
      rw [show stride (t+1) = stride t * 10 by simp [stride,pow_succ,Nat.mul_assoc], pow_mul, hc, hz]
      dsimp [width]
      rw [pow_succ (10:ℕ) t]
      ring

  have multiple_iff (t k : ℕ) :
      3^(500*k) ≡ 1 [MOD width t] → 10^t ∣ k := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro hk
      have hw : width (t+1) = width t * 10 := by simp [width, pow_succ, Nat.mul_assoc]
      have hsmall := hk.of_dvd (show width t ∣ width (t+1) by rw [hw]; exact dvd_mul_right _ _)
      obtain ⟨d, rfl⟩ := ih hsmall
      obtain ⟨c,hc⟩ := slope t
      have hx : 3^(500*(10^t*d)) = (1+width t*(1+10*c))^d := by rw [←hc,←pow_mul]; simp [stride,Nat.mul_assoc]
      obtain ⟨z,hz⟩ := pow_linear (width t*(1+10*c)) d
      rw [hx,hz,hw] at hk
      have hdiv := Nat.modEq_zero_iff_dvd.mp (show d*(width t*(1+10*c))+(width t*(1+10*c))^2*z ≡ 0 [MOD width t*10] by
        apply Nat.ModEq.add_left_cancel' 1
        simpa [Nat.add_assoc] using hk)
      have hadj : d*(width t*(1+10*c))+(width t*(1+10*c))^2*z =
          width t * (d + 10*(d*c + (1000*10^t)*(1+10*c)^2*z)) := by dsimp [width]; ring
      rw [hadj] at hdiv
      have hten : 10 ∣ d+10*(d*c + (1000*10^t)*(1+10*c)^2*z) :=
        Nat.dvd_of_mul_dvd_mul_left (by dsimp [width]; positivity) hdiv
      have hd : 10 ∣ d := (Nat.dvd_add_iff_left (dvd_mul_right _ _)).2 hten
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ hd

  have base_mod (a k : ℕ) : 3^(a+500*k) ≡ 3^a [MOD 10000] := by
    have h : (3^500 : ℕ) ≡ 1 [MOD 10000] := by decide +kernel
    simpa only [pow_add, pow_mul, one_pow, mul_one] using (h.pow k).mul_left (3^a)

  let word (t a k : ℕ) : Fin (10^t) :=
    ⟨(3^(a+500*k)/10000) % (10^t), Nat.mod_lt _ (by positivity)⟩

  have exponent_injective (a t x y : ℕ) (h : word t a x = word t a y) (hxy : x ≤ y) :
      10^t ∣ y-x := by
    have hq : 3^(a+500*x)/10000 ≡ 3^(a+500*y)/10000 [MOD 10^t] := congrArg Fin.val h
    have hm := (base_mod a x).trans (base_mod a y).symm
    have he : 3^(a+500*x) ≡ 3^(a+500*y) [MOD width t] := by
      have h₁ := hq.mul_left' 10000
      have h₂ : 3^(a+500*x)%10000 = 3^(a+500*y)%10000 := hm
      have h₃ := h₁.add_left (3^(a+500*x)%10000)
      conv_rhs at h₃ => rw [h₂]
      simpa [width, Nat.mod_add_div] using h₃
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [show a+500*(x+d) = (a+500*x)+500*d by ring, pow_add (3:ℕ) (a+500*x) (500*d)] at he
    have hcop : (width t).Coprime (3^(a+500*x)) := by
      dsimp [width]
      exact ((show Nat.Coprime 10000 3 by decide).mul_left ((show Nat.Coprime 10 3 by decide).pow_left _)).pow_right _
    have ho : 3^(500*d) ≡ 1 [MOD width t] := by
      apply Nat.ModEq.cancel_left_of_coprime hcop
      simpa using he.symm
    simpa using multiple_iff t d ho

  have word_bijective (t a : ℕ) : Function.Bijective (fun k : Fin (10^t) => word t a k.val) := by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    apply Fin.ext
    rcases le_total x.val y.val with hle | hle
    · have hd := exponent_injective a t _ _ h hle
      have hx := x.isLt
      have hy := y.isLt
      by_contra hn
      have := Nat.le_of_dvd (show 0 < y.val-x.val by omega) hd
      omega
    · have hd := exponent_injective a t _ _ h.symm hle
      have hx := x.isLt
      have hy := y.isLt
      by_contra hn
      have := Nat.le_of_dvd (show 0 < x.val-y.val by omega) hd
      omega

  /- Binary modular powering for the inverse digit search. -/
  let powMod (m n : ℕ) := Nat.binaryRec (motive := fun _ => ℕ) (1%m)
    (fun b _ s => s*s*(if b then 3 else 1)%m) n
  have powMod_eq (m n : ℕ) : powMod m n = 3^n % m := by
    induction n using Nat.binaryRec' with
    | zero => simp only [powMod, Nat.binaryRec_zero, pow_zero]
    | bit b n hb ih =>
      have eqb : powMod m (Nat.bit b n) = (powMod m n * powMod m n*(if b then 3 else 1))%m :=
        Nat.binaryRec_eq _ _ (.inr hb)
      rw [eqb, ih]
      have hm : 3^n%m ≡ 3^n [MOD m] := by simp [Nat.ModEq]
      have hh := (hm.mul hm).mul_right (if b then 3 else 1)
      apply hh.trans
      apply congrArg (fun z : ℕ => z%m)
      cases b <;> simp [Nat.bit, two_mul, pow_add, pow_succ]

  let quickWord (t a k : ℕ) : ℕ := powMod (width t) (a+500*k)/10000

  have quickWord_eq (t a k : ℕ) : quickWord t a k = (word t a k).val := by
    simp only [quickWord, width, powMod_eq, Nat.mod_mul_right_div_self, word]


  have word_shift (t a x b : ℕ) :
      word t a (x+10^t*b) = word t a x := by
    apply Fin.ext
    obtain ⟨c,hc⟩ := slope t
    have hs : 3^stride t ≡ 1 [MOD width t] := by
      rw [hc]; simp [Nat.ModEq, Nat.add_mod]
    have hd : 3^(a+500*(x+10^t*b)) ≡ 3^(a+500*x) [MOD width t] := by
      have hh := (hs.pow b).mul_left (3^(a+500*x))
      simpa only [one_pow, mul_one, ←pow_mul, ←pow_add, stride,
        Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hh
    have hh := congrArg (fun m => m/10000) hd
    simpa only [width, Nat.mod_mul_right_div_self, word] using hh

  have word_truncate (t a x : ℕ) :
      (word (t+1) a x).val % 10^t = (word t a (x%10^t)).val := by
    have he : x = x%10^t + 10^t*(x/10^t) := (Nat.mod_add_div ..).symm
    have hs : word t a x = word t a (x%10^t) := by
      conv_lhs => rw [he]
      exact word_shift t a _ _
    change (3^(a+500*x)/10000 % 10^(t+1)) % 10^t = _
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : t ≤ t+1))]
    exact congrArg Fin.val hs

  /- Recover the exponent index one decimal digit at a time. Each step tests at most ten lifts. -/
  let recover (a : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun t previous u =>
      let x := previous u
      let b := ((List.range 10).find? (fun b =>
        quickWord (t+1) a (x+10^t*b) = u%10^(t+1))).getD 0
      x+10^t*b)

  have recover_spec (a t u : ℕ) :
      recover a t u < 10^t ∧ (word t a (recover a t u)).val = u%10^t := by
    induction t with
    | zero => simp [recover, word, Nat.mod_one]
    | succ t ih =>
      let v := 10^t
      let x := recover a t u
      let U : Fin (10^(t+1)) := ⟨u%10^(t+1), Nat.mod_lt _ (by positivity)⟩
      obtain ⟨y,hy⟩ := (word_bijective (t+1) a).2 U
      change word (t+1) a y.val = U at hy
      have tr := word_truncate t a y.val
      have hlow : y.val % v = x := by
        let l : Fin (10^t) := ⟨y.val%v, Nat.mod_lt _ (by dsimp [v]; positivity)⟩
        let b : Fin (10^t) := ⟨x,ih.1⟩
        apply congrArg Fin.val (show l=b from (word_bijective t a).1 ?_)
        apply Fin.ext
        change (word t a (y.val%v)).val = (word t a x).val
        rw [←tr, hy, ih.2]
        exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : t ≤ t+1))
      have hv : 0 < v := by dsimp [v]; positivity
      have hlim : y.val / v < 10 := by
        apply (Nat.div_lt_iff_lt_mul hv).2
        simpa [v,pow_succ,Nat.mul_comm] using y.isLt
      have hy' : x + 10^t*(y.val/v) = y.val := by rw [←hlow]; exact Nat.mod_add_div .. 
      let p := fun b : ℕ => decide (quickWord (t+1) a (x+10^t*b) = u%10^(t+1))
      have good : p (y.val/v) := by
        dsimp [p]; rw [hy',quickWord_eq]; exact decide_eq_true (congrArg Fin.val hy)
      obtain ⟨b,hfind⟩ : ∃ b, (List.range 10).find? p = some b := by
        by_contra! hh
        have hnone : (List.range 10).find? p = none := by
          cases he : (List.range 10).find? p with
          | none => rfl
          | some b => exact (hh b he).elim
        exact (List.find?_eq_none.mp hnone _ (List.mem_range.mpr hlim)) good
      have hb := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hbp : p b := List.find?_some hfind
      have hout := of_decide_eq_true (show decide (quickWord (t+1) a (x+10^t*b) = u%10^(t+1)) = true from hbp)
      rw [quickWord_eq] at hout
      change x+10^t*((List.range 10).find? p).getD 0 < 10^(t+1) ∧
        (word (t+1) a (x+10^t*((List.range 10).find? p).getD 0)).val = u%10^(t+1)
      rw [hfind]
      simp only [Option.getD_some]
      refine ⟨?_, hout⟩
      have hb' := Nat.mul_le_mul_left v (show b+1 ≤ 10 by omega)
      change x+v*b < v*10
      dsimp [x,v] at * 
      nlinarith [ih.1]


  /- Count zeroes in a fixed-width decimal suffix, including its internal padding. -/
  let zeros : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ previous n => previous (n/10) + if n%10=0 then 1 else 0)

  have zr0 (n : ℕ) : zeros 0 n = 0 := rfl
  have zrS (t n : ℕ) : zeros (t+1) n = zeros t (n/10) + if n%10=0 then 1 else 0 := rfl

  have zeros_mod (t n : ℕ) : zeros t (n%10^t) = zeros t n := by
    induction t generalizing n with
    | zero => rfl
    | succ t ih =>
      simp only [zrS, pow_succ, Nat.mod_mul_left_div_self, ih]
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]

  have zeros_le (t n : ℕ) : zeros t n ≤ t := by
    induction t generalizing n with
    | zero => rfl
    | succ t ih =>
      simp only [zrS]
      have := ih (n/10)
      split <;> omega

  let digitProduct {R : Type} [CommSemiring R] (f : ℕ → R) :=
    Nat.rec (motive := fun _ => ℕ → R) (fun _ => 1)
      (fun _ previous n => f (n%10) * previous (n/10))

  have dp0 {R : Type} [CommSemiring R] (f : ℕ → R) (n : ℕ) : digitProduct f 0 n = 1 := rfl
  have dpS {R : Type} [CommSemiring R] (f : ℕ → R) (t n : ℕ) :
      digitProduct f (t+1) n = f (n%10)*digitProduct f t (n/10) := rfl

  have all_words {R : Type} [CommSemiring R] (f : ℕ → R) (t : ℕ) :
      (∑ i : Fin (10^t), digitProduct f t i.val) = (∑ d : Fin 10, f d.val)^t := by
    induction t with
    | zero => simp [dp0]
    | succ t ih =>
      let e : Fin (10^t) × Fin 10 ≃ Fin (10^(t+1)) := finProdFinEquiv
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have step (x : Fin (10^t)) (d : Fin 10) :
          digitProduct f (t+1) (e (x,d)).val = f d.val * digitProduct f t x.val := by
        change f ((d.val+10*x.val)%10) * digitProduct f t ((d.val+10*x.val)/10) = _
        simp [Nat.add_mul_div_left, Nat.mod_eq_of_lt d.isLt, Nat.div_eq_of_lt d.isLt]
      simp_rw [step, ← Finset.sum_mul]
      rw [← Finset.mul_sum, ih, pow_succ, mul_comm]

  /- Across a full block in each exponent class modulo 500, every word occurs once. -/
  have word_product {R : Type} [CommSemiring R] (f : ℕ → R) (a t : ℕ) :
      (∑ k : Fin (10^t), digitProduct f t (word t a k.val).val) = (∑ d : Fin 10, f d.val)^t := by
    let e := Equiv.ofBijective _ (word_bijective t a)
    exact (e.sum_comp (fun i : Fin (10^t) => digitProduct f t i.val)).trans (all_words f t)

  have weighted_zeros (t n : ℕ) :
      digitProduct (fun d => if d=0 then (1:ℕ) else 2) t n = 2^(t-zeros t n) := by
    induction t generalizing n with
    | zero => simp [zr0, digitProduct]
    | succ t ih =>
      have h := zeros_le t (n/10)
      by_cases hd : n%10=0
      · simp [dpS, zrS, hd, ih]
      · simp only [dpS, zrS, hd, if_false, add_zero, ih]
        rw [show t+1-zeros t (n/10) = (t-zeros t (n/10))+1 by omega, pow_succ, Nat.mul_comm]

  have weighted_words (a t : ℕ) :
      (∑ k : Fin (10^t), 2^(t-zeros t (3^(a+500*k.val)/10000))) = 19^t := by
    have h := word_product (fun d => if d=0 then (1:ℕ) else 2) a t
    simp only [weighted_zeros, word, zeros_mod] at h
    exact h.trans (congrArg (fun x : ℕ => x^t) (by decide))

  have weighted_window (a t : ℕ) :
      (∑ k : Fin (10^t*500), 2^(t-zeros t (3^(a+k.val)/10000))) = 500*19^t := by
    let e : Fin (10^t) × Fin 500 ≃ Fin (10^t*500) := finProdFinEquiv
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have step (d : Fin 500) :
        (∑ x : Fin (10^t), 2^(t-zeros t (3^(a+(e (x,d)).val)/10000))) = 19^t := by
      change (∑ x : Fin (10^t), 2^(t-zeros t (3^(a+(d.val+500*x.val))/10000))) = _
      simpa only [← Nat.add_assoc] using weighted_words (a+d.val) t
    simp [step]

  /- An upper bound using the actual number of zeroes, when the counted suffix is present. -/
  have zeros_le_digits (t n : ℕ) (h : 10^t ≤ n) :
      zeros t n ≤ (Nat.digits 10 n).count 0 := by
    induction t generalizing n with
    | zero => simp [zr0]
    | succ t ih =>
      have hn : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (10:ℕ)^(t+1)) h)
      have hdiv : 10^t ≤ n/10 := (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using h)
      have hh := ih (n/10) hdiv
      rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.count_cons]
      simpa [zr0, zrS] using Nat.add_le_add_right hh (if n%10=0 then 1 else 0)

  have div_digits_count (j n : ℕ) : (Nat.digits 10 (n/10^j)).count 0 ≤ (Nat.digits 10 n).count 0 := by
    induction j generalizing n with
    | zero => simp
    | succ j ih =>
      by_cases hn : n=0
      · simp [hn]
      have hh := ih (n/10)
      rw [Nat.div_div_eq_div_mul] at hh
      rw [pow_succ, Nat.mul_comm (10^j) 10]
      apply hh.trans
      rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.count_cons]
      omega

  have window_count (a t h : ℕ) (ha : 3*(t+4) ≤ a) :
      ((Finset.univ : Finset (Fin (10^t*500))).filter
          (fun k => (Nat.digits 10 (3^(a+k.val))).count 0 ≤ h)).card * 2^(t-h) ≤ 500*19^t := by
    rw [← weighted_window a t, Finset.card_filter, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with hk
    · simp only [one_mul]
      have big : 10^(t+4) ≤ 3^(a+k.val) := calc
        10^(t+4) ≤ (3^3)^(t+4) := Nat.pow_le_pow_left (by decide) _
        _ ≤ 3^(a+k.val) := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have hh : 10^t ≤ 3^(a+k.val)/10000 :=
        (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_add] using big)
      have hz := (zeros_le_digits t _ hh).trans (div_digits_count 4 (3^(a+k.val)))
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp


  /- Exact enumeration in a moving block, for any statistic of the word. -/
  have block_sum {R : Type} [CommSemiring R] (a t : ℕ) (g : Fin (10^t) → R) :
      (∑ k : Fin (10^t*500), g (word t (a+k.val) 0)) = 500 * ∑ u, g u := by
    let e : Fin (10^t) × Fin 500 ≃ Fin (10^t*500) := finProdFinEquiv
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have step (d : Fin 500) :
        (∑ x : Fin (10^t), g (word t (a+(e (x,d)).val) 0)) = ∑ u, g u := by
      let p := Equiv.ofBijective _ (word_bijective t (a+d.val))
      have hp := p.sum_comp g
      change (∑ x : Fin (10^t), g (word t (a+(d.val+500*x.val)) 0)) = _
      change (∑ x : Fin (10^t), g (word t (a+d.val) x.val)) = _ at hp
      simpa only [word, Nat.mul_zero, Nat.add_zero, Nat.add_assoc] using hp
    simp [step]

  have zero_polynomial (a t : ℕ) :
      (∑ k : Fin (10^t*500), (X : ℕ[X]) ^ zeros t (3^(a+k.val)/10000)) = 500*(X+C 9)^t := by
    have product (t n : ℕ) :
        digitProduct (fun d => if d=0 then (X : ℕ[X]) else 1) t n = X^zeros t n := by
      induction t generalizing n with
      | zero => simp [dp0, zeros]
      | succ t ih =>
        by_cases h : n%10=0 <;> simp [dpS, zrS, h, ih, pow_succ, mul_comm]
    have sumdigits : (∑ d : Fin 10, if d.val=0 then (X:ℕ[X]) else 1) = X+C 9 := by
      rw [Fin.sum_univ_succ]
      simp
    have words := all_words (fun d => if d=0 then (X : ℕ[X]) else 1) t
    simp only [product, sumdigits] at words
    have block := block_sum a t (fun u => (X : ℕ[X])^zeros t u.val)
    simpa only [word, Nat.mul_zero, Nat.add_zero, zeros_mod, words] using block

  have exact_frequency (a t z : ℕ) :
      (@Finset.filter (Fin (10^t*500)) (fun k => zeros t (3^(a+k.val)/10000)=z) (fun k => Nat.decEq (zeros t (3^(a+k.val)/10000)) z) Finset.univ).card = 500*(9^(t-z)*t.choose z) := by
    have h := congrArg (fun P : ℕ[X] => P.coeff z) (zero_polynomial a t)
    rw [Finset.card_filter]
    simp only [finsetSum_coeff, coeff_X_pow, coeff_ofNat_mul, coeff_X_add_C_pow, Nat.cast_id] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro k _
    exact nat_eq_indicator_swap _ _


  /- In any block of length 500·10^(20r), once the displayed suffix is present,
  the fraction of powers with at most r decimal zeroes is at most (3/4)^r. -/
  have concentration (a r : ℕ) (ha : 3*(20*r+4) ≤ a) :
      ((Finset.univ : Finset (Fin (10^(20*r)*500))).filter
        (fun k => (Nat.digits 10 (3^(a+k.val))).count 0 ≤ r)).card * 4^r ≤
          (500*10^(20*r))*3^r := by
    let C := ((Finset.univ : Finset (Fin (10^(20*r)*500))).filter
        (fun k => (Nat.digits 10 (3^(a+k.val))).count 0 ≤ r)).card
    change C*4^r ≤ _
    have h := window_count a (20*r) r ha
    change C*2^(20*r-r) ≤ _ at h
    rw [show 20*r-r=19*r by omega] at h
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2^(19*r) by positivity)
    calc
      C*4^r*2^(19*r) = C*2^(19*r)*4^r := by ring
      _ ≤ 500*19^(20*r)*4^r := Nat.mul_le_mul_right _ h
      _ = 500*(19^20*4)^r := by rw [pow_mul, mul_pow]; ring
      _ ≤ 500*(10^20*3*2^19)^r :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = (500*10^(20*r))*3^r*2^(19*r) := by simp only [mul_pow, pow_mul]; ring

  have few_candidate_words (a t : ℕ) :
      (@Finset.filter (Fin (10^t*500)) (fun k => zeros t (3^(a+k.val)/10000) ≤ 1) (fun k => Nat.decLe (zeros t (3^(a+k.val)/10000)) 1) Finset.univ).card =
        500*(9^t + t*9^(t-1)) := by
    rw [card_atMostOne, exact_frequency a t 0, exact_frequency a t 1]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right, mul_one]
    ring


  have split_digits (t n : ℕ) (hn : 10^t ≤ n) :
      (Nat.digits 10 n).count 0 = zeros t n + (Nat.digits 10 (n/10^t)).count 0 := by
    induction t generalizing n with
    | zero => simp [zr0]
    | succ t ih =>
      have hpos := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < (10:ℕ)^(t+1)) hn)
      have hdiv : 10^t ≤ n/10 := (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_succ] using hn)
      have hh := ih (n/10) hdiv
      rw [Nat.digits_eq_cons_digits_div (by decide) hpos, List.count_cons, hh]
      simp only [zrS, Nat.div_div_eq_div_mul, pow_succ, beq_iff_eq]
      rw [Nat.mul_comm 10 (10^t)]
      omega

  let decoding (t a : ℕ) (u : Fin (10^t)) : Fin (10^t) :=
    ⟨recover a t u.val, (recover_spec a t u.val).1⟩

  have decoding_spec (t a : ℕ) (u : Fin (10^t)) : word t a (decoding t a u).val = u := by
    apply Fin.ext
    simpa only [decoding, Nat.mod_eq_of_lt u.isLt] using (recover_spec a t u.val).2

  let blockStart (t j r : ℕ) : ℕ := r+500*(j*10^t)

  let candidate (t j r : ℕ) (u : Fin (10^t)) : ℕ :=
    blockStart t j r + 500*(decoding t (blockStart t j r) u).val

  let upper (t k : ℕ) : ℕ := (Nat.digits 10 ((3^k/10000)/10^t)).count 0

  have large_block (t : ℕ) : 3*(t+4) ≤ 500*10^t := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ]; omega

  have pow_long (t k : ℕ) (hk : 500*10^t ≤ k) : 10^(t+4) ≤ 3^k := calc
    10^(t+4) ≤ ((3:ℕ)^3)^(t+4) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 3^k := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) ((large_block t).trans hk)

  have split_candidate (t j r : ℕ) (hj : 1 ≤ j) (u : Fin (10^t)) :
      (Nat.digits 10 (3^(candidate t j r u))).count 0 =
        zeros 4 (3^r) + zeros t u.val + upper t (candidate t j r u) := by
    let a := blockStart t j r
    let x := (decoding t a u).val
    let k := candidate t j r u
    have e : k = r+500*(j*10^t+x) := by dsimp [k,candidate,x,a,blockStart]; ring
    have low : zeros 4 (3^k) = zeros 4 (3^r) := by
      rw [← zeros_mod 4 (3^k), ← zeros_mod 4 (3^r)]
      apply congrArg (zeros 4)
      rw [e]
      exact base_mod r (j*10^t+x)
    have middle : zeros t (3^k/10000) = zeros t u.val := by
      have hu : word t a x = u := decoding_spec t a u
      rw [← zeros_mod t (3^k/10000)]
      exact congrArg (zeros t) (congrArg Fin.val hu)
    have hlow : 500*10^t ≤ k := by
      have h := Nat.mul_le_mul_right (10^t) hj
      simp only [one_mul] at h
      rw [e]
      omega
    have hb := pow_long t k hlow
    have ht : 10^t ≤ 3^k/10000 :=
      (Nat.le_div_iff_mul_le (by decide)).2 (by simpa [pow_add] using hb)
    have h4 : 10^4 ≤ 3^k := (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ t+4)).trans hb
    change (Nat.digits 10 (3^k)).count 0 = _+_+upper t k
    rw [split_digits 4 _ h4]
    change zeros 4 (3^k) + (Nat.digits 10 (3^k/10000)).count 0 = _
    rw [split_digits t _ ht, low, middle]
    simp only [upper, Nat.add_assoc]

  have representation (k : ℕ) (hk : 500 ≤ k) :
      ∃ (t j r : ℕ) (u : Fin (10^t)), 1 ≤ j ∧ j < 10 ∧ r < 500 ∧
        t = Nat.log 10 (k/500) ∧ k = candidate t j r u := by
    let q := k / 500
    let t := Nat.log 10 q
    let v := 10^t
    have hq : q ≠ 0 := by dsimp [q]; omega
    have hv : 0 < v := by dsimp [v]; positivity
    have hsmall : v ≤ q := Nat.pow_log_le_self _ hq
    have hbig : q < v*10 := by
      simpa [v,t,pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1 < 10) q)
    let j := q / v
    let r := k % 500
    let a := blockStart t j r
    let x : Fin (10^t) := ⟨q%v, Nat.mod_lt _ hv⟩
    let u := word t a x.val
    refine ⟨t,j,r,u, (Nat.le_div_iff_mul_le hv).2 (by simpa using hsmall),
      (Nat.div_lt_iff_lt_mul hv).2 (by simpa [mul_comm] using hbig), Nat.mod_lt _ (by decide), rfl, ?_⟩
    have inv : decoding t a u = x := (word_bijective t a).1 (decoding_spec t a u)
    change k = a+500*(decoding t a u).val
    rw [inv]
    have b := Nat.mod_add_div q v
    have c := Nat.mod_add_div k 500
    change k = k%500+500*((q/v)*v)+500*(q%v)
    rw [Nat.mul_comm (q/v) v]
    omega


  have finish : H1 → H2 → type_of% @OMA.S_oeis_a305934.main := by
    rintro ⟨T₁,h₁⟩ ⟨T₂,h₂⟩
    let T := max T₁ T₂
    let K := 500*10^T
    apply ((Set.finite_lt_nat K).image (fun k : ℕ => 3^k)).subset
    rintro n ⟨⟨k, rfl⟩, hk⟩
    refine ⟨k, ?_, rfl⟩
    change k < K
    by_contra! he
    have hmin : 500 ≤ k := by
      have hpos : 0 < (10:ℕ)^T := by positivity
      dsimp [K] at he
      omega
    obtain ⟨t,j,r,u,hj,hj',hr,ht,hk'⟩ := representation k hmin
    have hT : T ≤ t := by
      rw [ht]
      apply (Nat.le_log_iff_pow_le (by decide) (by omega : k/500 ≠ 0)).2
      apply (Nat.le_div_iff_mul_le (by decide)).2
      simpa [K, Nat.mul_comm] using he
    have hc := split_candidate t j r hj u
    rw [←hk', hk] at hc
    let x := decoding t (blockStart t j r) u
    have hx : 3^(candidate t j r u)/10000 % 10^t = u.val := congrArg Fin.val (decoding_spec t (blockStart t j r) u)
    by_cases hz : zeros 4 (3^r) + zeros t u.val = 0
    · have hh := h₁ t ((le_max_left ..).trans hT) j hj hj' r hr u hz x hx
      change upper t (candidate t j r u) ≠ 1 at hh
      rw [←hk'] at hh
      omega
    · have hh := h₂ t ((le_max_right ..).trans hT) j hj hj' r hr u (show zeros 4 (3^r)+zeros t u.val=1 by omega) x hx
      change 0 < upper t (candidate t j r u) at hh
      rw [←hk'] at hh
      omega

  exact ⟨exact_frequency, concentration, few_candidate_words, fun a t => word_bijective t a, finish⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a305934.main := decimal_sieve.2.2.2.2

end OMA.R_oeis_a305934_R1

