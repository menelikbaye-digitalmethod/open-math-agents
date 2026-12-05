import OMAReductions.R_oeis_a136967_R1

namespace OMA.R_oeis_a136967_R1_H2_R1
open OMA.S_oeis_a136967

def H1 : Prop := ∀ t : ℕ, 10^12 ≤ t →
  (∃ e : ℕ, t / 10^e ∈ ({111,114,333,334} : Finset ℕ)) →
  UsesDigits t → ¬ UsesDigits (1000*t^2 + 264*t + 17)

def H2 : Prop := ∀ t : ℕ, 10^12 ≤ t →
  (∃ e : ℕ, t / 10^e ∈ ({111,114,333,334} : Finset ℕ)) →
  UsesDigits t → ¬ UsesDigits (1000*t^2 + 624*t + 97)

def H3 : Prop := ∀ t : ℕ, 10^12 ≤ t →
  (∃ e : ℕ, t / 10^e ∈ ({111,114,333,334} : Finset ℕ)) →
  UsesDigits t → ¬ UsesDigits (1000*t^2 + 664*t + 110)

lemma unit_digit {n : ℕ} (pos : 0 < n) (good : UsesDigits n) : 1 ≤ n%10 ∧ n%10 ≤ 4 := by
  have last := good (n%10) (by rw [Nat.digits_def' (by decide : 1 < 10) pos]; exact List.mem_cons_self)
  simp only [Finset.mem_insert, Finset.mem_singleton] at last
  omega

lemma strip {n : ℕ} (good : UsesDigits n) (depth : ℕ) : UsesDigits (n/10^depth) := by
  induction depth with
  | zero => simpa using good
  | succ depth ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (OMA.R_oeis_a136967_R1.strip_one ih).2

lemma suffix {k : ℕ} (size : 10000 ≤ k) (pair : k%100=12 ∨ k%100=32)
    (root : UsesDigits k) (square : UsesDigits (k^2)) :
    k%1000 = 132 ∨ k%1000 = 312 ∨ k%1000 = 332 := by
  have gr : UsesDigits (k/100) := strip root 2
  have gs : UsesDigits (k^2/100) := strip square 2
  have rd := unit_digit (by omega : 0 < k/100) gr
  have sp : 100 ≤ k^2 := (by decide : 100 ≤ 10000^2).trans (Nat.pow_le_pow_left size 2)
  have sd := unit_digit (by omega : 0 < k^2/100) gs
  have modsq : k^2%1000 = (k%1000)^2%1000 := Nat.pow_mod k 2 1000
  have table : ∀ r : Fin 1000, (r.val%100=12 ∨ r.val%100=32) →
      1 ≤ r.val/100 → r.val/100 ≤ 4 → 1 ≤ r.val^2/100%10 → r.val^2/100%10 ≤ 4 →
      r.val=132 ∨ r.val=312 ∨ r.val=332 := by decide +kernel
  exact table ⟨k%1000,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

lemma peel (coef linear carry quotient digit : ℕ) :
    (coef*(10*quotient+digit)^2+linear*(10*quotient+digit)+carry)/10 =
      10*coef*quotient^2 + (2*coef*digit+linear)*quotient + (coef*digit^2+linear*digit+carry)/10 ∧
    (coef*(10*quotient+digit)^2+linear*(10*quotient+digit)+carry)%10 =
      (coef*digit^2+linear*digit+carry)%10 := by
  rw [show coef*(10*quotient+digit)^2+linear*(10*quotient+digit)+carry =
    (coef*digit^2+linear*digit+carry) + 10*(10*coef*quotient^2+(2*coef*digit+linear)*quotient) by ring]
  simp [Nat.add_mul_div_left, Nat.add_comm]

lemma head_position (t : ℕ) (ht : 100 ≤ t) : ∃ e : ℕ, 100 ≤ t/10^e ∧ t/10^e < 1000 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t < 1000
    · exact ⟨0, by simpa, by simpa⟩
    · obtain ⟨e,lo,hi⟩ := ih (t/10) (by omega) (by omega)
      exact ⟨e+1, by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using lo,
        by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using hi⟩

lemma square_interval (k place : ℕ) (hp : 0 < place) :
    (k/place)^2 ≤ k^2/place^2 ∧ k^2/place^2 < (k/place+1)^2 := by
  have lower := Nat.div_mul_le_self k place
  have upper : k < (k/place+1)*place := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k/place)]
    have := Nat.mod_lt k hp
    have := Nat.div_add_mod k place
    omega
  constructor
  · apply (Nat.le_div_iff_mul_le (pow_pos hp 2)).2
    rw [← mul_pow]; exact Nat.pow_le_pow_left lower 2
  · apply (Nat.div_lt_iff_lt_mul (pow_pos hp 2)).2
    rw [← mul_pow]; exact Nat.pow_lt_pow_left upper (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma certificates :
    (∀ c v : ℕ, 100 ≤ c → c < 1000 → UsesDigits c → c^2 ≤ v → v < (c+1)^2 →
      UsesDigits v → c ∈ ({111,114,333,334} : Finset ℕ)) ∧
    (∀ r t : ℕ, (r=132 ∨ r=312 ∨ r=332) → t < 10^12 → UsesDigits t →
      ¬ UsesDigits (1000*t^2+2*r*t+r^2/1000)) := by
  let check : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ prev n => n == 0 || (decide (1 ≤ n%10 ∧ n%10 ≤ 4) && prev (n/10)))
  have accepts : ∀ depth n : ℕ, UsesDigits n → check depth n = true := by
    intro depth
    induction depth with
    | zero => intro n good; rfl
    | succ depth ih =>
      intro n good
      change (n == 0 || (decide (1 ≤ n%10 ∧ n%10 ≤ 4) && check depth (n/10))) = true
      by_cases zero : n=0
      · simp [zero]
      · simp [unit_digit (Nat.pos_of_ne_zero zero) good, ih _ (OMA.R_oeis_a136967_R1.strip_one good).2]
  let scan : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ _ carry => check 40 carry) (fun _ prev coef linear carry => check 40 carry ||
      ([1,2,3,4] : List ℕ).any (fun digit => let value := coef*digit^2+linear*digit+carry
        decide (1 ≤ value%10 ∧ value%10 ≤ 4) && prev (10*coef) (2*coef*digit+linear) (value/10)))
  have complete : ∀ fuel coef linear carry t : ℕ, 0 < coef → t < 10^fuel → UsesDigits t →
      UsesDigits (coef*t^2+linear*t+carry) → scan fuel coef linear carry = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro coef linear carry t _ ht _ sq
      have zero : t=0 := by simpa using ht
      subst t
      exact accepts 40 _ (by simpa using sq)
    | succ fuel ih =>
      intro coef linear carry t cpos ht root sq
      change (check 40 carry || ([1,2,3,4] : List ℕ).any (fun digit =>
        let value := coef*digit^2+linear*digit+carry
        decide (1 ≤ value%10 ∧ value%10 ≤ 4) && scan fuel (10*coef) (2*coef*digit+linear) (value/10))) = true
      rw [Bool.or_eq_true]
      by_cases zero : t=0
      · left; subst t; exact accepts 40 _ (by simpa using sq)
      · right
        let digit := t%10
        let quotient := t/10
        have tpos := Nat.pos_of_ne_zero zero
        obtain ⟨dlo,dhi⟩ : 1 ≤ digit ∧ digit ≤ 4 := unit_digit tpos root
        apply List.any_eq_true.mpr
        refine ⟨digit, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, ?_⟩
        rw [Bool.and_eq_true]
        have ident : 10*quotient+digit = t := Nat.div_add_mod t 10
        have parts := peel coef linear carry quotient digit
        rw [ident] at parts
        constructor
        · apply decide_eq_true
          rw [← parts.2]
          exact unit_digit (by positivity) sq
        · apply ih _ _ _ quotient (by positivity)
          · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa [pow_succ] using ht)
          · exact (OMA.R_oeis_a136967_R1.strip_one root).2
          · rw [← parts.1]; exact (OMA.R_oeis_a136967_R1.strip_one sq).2
  constructor
  · have table : (List.range 1000).all (fun c => decide (c < 100) || !check 6 c ||
        decide (c ∈ ({111,114,333,334} : Finset ℕ)) ||
        !(List.range (2*c+1)).any (fun delta => check 6 (c^2+delta))) = true := by decide +kernel
    intro c v lo hi good lower upper square
    have size : v - c^2 < 2*c+1 := by
      rw [show (c+1)^2=c^2+2*c+1 by ring] at upper
      omega
    have possible : (List.range (2*c+1)).any (fun delta => check 6 (c^2+delta)) = true :=
      List.any_eq_true.mpr ⟨v-c^2, List.mem_range.mpr size, by simpa [Nat.add_sub_of_le lower] using accepts 6 v square⟩
    have passed := List.all_eq_true.mp table c (List.mem_range.mpr hi)
    by_contra denied
    simp [Nat.not_lt.mpr lo, accepts 6 c good, denied, possible] at passed
  · have first : scan 12 1000 264 17 = false := by decide +kernel
    have second : scan 12 1000 624 97 = false := by decide +kernel
    have third : scan 12 1000 664 110 = false := by decide +kernel
    intro r t form bound root square
    have present := complete 12 1000 (2*r) (r^2/1000) t (by decide) bound root square
    rcases form with rfl | rfl | rfl
    · change scan 12 1000 264 17 = true at present; simp [first] at present
    · change scan 12 1000 624 97 = true at present; simp [second] at present
    · change scan 12 1000 664 110 = true at present; simp [third] at present

lemma leading {k : ℕ} (root : UsesDigits k) (square : UsesDigits (k^2)) (large : 100 ≤ k/1000) :
    ∃ e : ℕ, (k/1000)/10^e ∈ ({111,114,333,334} : Finset ℕ) := by
  obtain ⟨e,lo,hi⟩ := head_position (k/1000) large
  let place := 10^(3+e)
  have place_eq : place = 1000*10^e := by dsimp [place]; rw [pow_add]; norm_num
  have head_eq : (k/1000)/10^e = k/place := by rw [Nat.div_div_eq_div_mul,place_eq]
  obtain ⟨lower,upper⟩ := square_interval k place (by dsimp [place]; positivity)
  have valid_head : UsesDigits (k/place) := strip root (3+e)
  have valid_square : UsesDigits (k^2/place^2) := by
    dsimp [place]; rw [← pow_mul]; exact strip square _
  refine ⟨e, ?_⟩
  rw [head_eq] at lo hi ⊢
  exact certificates.1 _ _ lo hi valid_head lower upper valid_square

theorem main : H1 → H2 → H3 → OMA.R_oeis_a136967_R1.H2 := by
  intro branch132 branch312 branch332 k size pair root square _
  let r := k%1000
  let t := k/1000
  have endings : r=132 ∨ r=312 ∨ r=332 := suffix size pair root square
  have valid : UsesDigits t := strip root 3
  have ident : 1000*t+r = k := Nat.div_add_mod k 1000
  have sq : UsesDigits (1000*t^2+2*r*t+r^2/1000) := by
    have original : UsesDigits (k^2/1000) := strip square 3
    rw [← ident, show (1000*t+r)^2 = r^2 + 1000*(1000*t^2+2*r*t) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 1000)] at original
    simpa [Nat.add_comm] using original
  by_cases small : t < 10^12
  · exact certificates.2 r t endings small valid sq
  · have big : 10^12 ≤ t := by omega
    have leading_digits := leading root square (show 100 ≤ t by omega)
    rcases endings with first | second | third
    · rw [first] at sq; exact branch132 t big leading_digits valid sq
    · rw [second] at sq; exact branch312 t big leading_digits valid sq
    · rw [third] at sq; exact branch332 t big leading_digits valid sq

end OMA.R_oeis_a136967_R1_H2_R1
