import OMAStatements.S_mo_461569

/-!
MathOverflow 461569 and OEIS A384095 ask about the exceptions to the
known decimal families. Separate the square suffixes 16 and 25, where
only two units of digit sum remain. This gives two exponential
Diophantine problems. For 25 a whole range of separated exponents is
already forced by the gap between successive products k*(k+1).
The other two steps distinguish roots whose squares end in 4 or 1.
-/
namespace OMA.R_mo_461569_R1


private theorem suffix_succ (k x : ℕ) :
    ((Nat.digits 10 x).take (k+1)).sum = x%10 + ((Nat.digits 10 (x/10)).take k).sum := by
  by_cases h : x = 0
  · simp [h]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]; simp

private theorem one_digit (x : ℕ) :
    (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum := by
  by_cases hz : x = 0
  · simp [hz]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.sum_cons]

theorem split_weight (k x : ℕ) :
    (Nat.digits 10 x).sum = ((Nat.digits 10 x).take k).sum + (Nat.digits 10 (x / 10^k)).sum := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    calc
      _ = x % 10 + (Nat.digits 10 (x/10)).sum := one_digit _
      _ = _ := by rw [ih (x/10)]; simp [suffix_succ, Nat.div_div_eq_div_mul, pow_succ', Nat.add_assoc]

private theorem digit_sum_pos (x : ℕ) (hx : 0 < x) : 0 < (Nat.digits 10 x).sum := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [one_digit]
    by_cases h : x < 10
    · rw [Nat.mod_eq_of_lt h]; omega
    · have ha : 0 < x/10 := by omega
      have hh := ih (x/10) (Nat.div_lt_self hx (by decide)) ha
      omega

/-- A proper suffix of a decimal square with digit sum nine has weight at most eight. -/
theorem suffix_obstruction {n k : ℕ} (hsize : 10^k ≤ n^2)
    (hw : (Nat.digits 10 (n^2)).sum = 9) : ((Nat.digits 10 (n^2)).take k).sum ≤ 8 := by
  have hp : 0 < n^2 / 10^k := Nat.div_pos hsize (by positivity)
  have h := digit_sum_pos _ hp
  have he := split_weight k (n^2)
  omega

/-- In particular, no root greater than three may end in 3 or 7. -/
theorem root_endings {n : ℕ} (hn : 3 < n) (hw : (Nat.digits 10 (n^2)).sum = 9) :
    n % 10 ≠ 3 ∧ n % 10 ≠ 7 := by
  have h := suffix_obstruction (n := n) (k := 1) (by norm_num; nlinarith) hw
  simp [suffix_succ, List.take_zero, List.sum_nil, Nat.pow_mod] at h
  constructor <;> intro he <;> norm_num [he] at h

private theorem weight_one_two (x : ℕ) :
    ((Nat.digits 10 x).sum = 1 → ∃ a : ℕ, x = 10^a) ∧
    ((Nat.digits 10 x).sum = 2 → ∃ a b : ℕ, b ≤ a ∧ x = 10^a + 10^b) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hr := one_digit x
    have hdiv := Nat.mod_add_div x 10
    obtain ⟨i1, i2⟩ := ih (x/10) (Nat.div_lt_self (by omega) (by decide))
    have hz : (Nat.digits 10 (x/10)).sum = 0 → x/10 = 0 := by
      intro h
      by_contra hn
      have := digit_sum_pos (x/10) (by omega)
      omega
    constructor
    · intro h
      by_cases hu : x%10 = 0
      · obtain ⟨a, ha⟩ := i1 (by omega)
        exact ⟨a+1, by rw [pow_succ]; omega⟩
      · have := hz (by omega)
        exact ⟨0, by simp; omega⟩
    · intro h
      by_cases hu : x%10 = 0
      · obtain ⟨a,b,hab,ha⟩ := i2 (by omega)
        exact ⟨a+1,b+1,by omega,by simp only [pow_succ]; omega⟩
      · by_cases hv : x%10 = 1
        · obtain ⟨a,ha⟩ := i1 (by omega)
          exact ⟨a+1,0,by omega,by simp only [pow_succ,pow_zero]; omega⟩
        · have := hz (by omega)
          exact ⟨0,0,le_rfl,by simp; omega⟩

/-- For roots ending in five, digit sum nine forces a pronic number
to be the sum of two (possibly equal) powers of ten. -/
theorem ending_five (k : ℕ) (h : (Nat.digits 10 ((10*k+5)^2)).sum = 9) :
    ∃ a b : ℕ, b ≤ a ∧ k*(k+1) = 10^a + 10^b := by
  have hs := split_weight 2 ((10*k+5)^2)
  have he : (10*k+5)^2 = 100*(k*(k+1))+25 := by ring
  rw [h, he] at hs
  let t := k*(k+1)
  change 9 = ((Nat.digits 10 (100*t+25)).take 2).sum + (Nat.digits 10 ((100*t+25)/10^2)).sum at hs
  have h1 : (100*t+25)%10=5 := by omega
  have h2 : ((100*t+25)/10)%10=2 := by omega
  have h3 : (100*t+25)/100=t := by omega
  simp only [suffix_succ, List.take_zero, List.sum_nil, h1, h2, Nat.add_zero, Nat.reduceAdd, Nat.reducePow, h3] at hs
  exact (weight_one_two t).2 (by omega)

/-- If the higher position is even and the lower position is at most
half as high, the lower position and the root are forced. -/
theorem separated_positions {k b h : ℕ} (hb : b ≤ h)
    (he : k*(k+1) = 10^(2*h) + 10^b) : k = 10^h ∧ b = h := by
  have hpow : (10:ℕ)^b ≤ 10^h := Nat.pow_le_pow_right (by decide) hb
  have hpos : 0 < (10:ℕ)^b := by positivity
  rw [two_mul, pow_add] at he
  have hk : k = 10^h := by
    rcases lt_trichotomy k (10^h) with hlt | hh | hgt
    · have := Nat.mul_le_mul (Nat.le_of_lt hlt) hlt
      nlinarith
    · exact hh
    · nlinarith
  refine ⟨hk, ?_⟩
  by_contra hne
  have hh : b < h := by omega
  have := Nat.pow_lt_pow_right (by decide : 1 < 10) hh
  subst k
  nlinarith


/-- The remaining pronic equation outside the separated-position theorem. -/
def H1 : Prop := ∀ k a b : ℕ, 375501 < 10*k+5 → b ≤ a →
  (∀ h : ℕ, a = 2*h → h < b) → k*(k+1) = 10^a + 10^b → ∃ e : ℕ, k = 10^e

/-- The suffix 16 leaves only two powers to be placed above it. -/
def H2 : Prop := ∀ n a b : ℕ, 375501 < n → b ≤ a →
  n^2 ≠ 100*(10^a + 10^b) + 16

/-- If the square ends in 4, the only possible regular roots end in 2. -/
def H3 : Prop := ∀ n : ℕ, 375501 < n → (n%10 = 2 ∨ n%10 = 8) →
  ((Nat.digits 10 (n^2)).take 6).sum ≤ 8 → (Nat.digits 10 (n^2)).sum = 9 → ∃ a : ℕ, n = 10^a + 2

/-- The square ending in 1 has the two remaining possible regular families. -/
def H4 : Prop := ∀ n : ℕ, 375501 < n → (n%10 = 1 ∨ n%10 = 9) →
  ((Nat.digits 10 (n^2)).take 6).sum ≤ 8 → (Nat.digits 10 (n^2)).sum = 9 →
  (∃ a b : ℕ, b ≤ a ∧ n = 10^a+10^b+1) ∨ (∃ a : ℕ, n = 5*10^a+1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_461569.main := by
  intro h1 h2 h3 h4 n hn hw
  have hr := root_endings (n := n) (by omega) hw
  have hs := suffix_obstruction (n := n) (k := 6) (by norm_num; nlinarith) hw
  by_cases h0 : n%10 = 0
  · exact Or.inl ⟨n/10, by omega, by omega⟩
  by_cases h5 : n%10 = 5
  · let k := n/10
    have hk : n = 10*k+5 := by dsimp [k]; omega
    obtain ⟨a,b,hba,he⟩ := ending_five k (hk ▸ hw)
    have hp : ∃ e : ℕ, k = 10^e := by
      by_cases hc : ∃ h : ℕ, a = 2*h ∧ b ≤ h
      · obtain ⟨h, rfl, hh⟩ := hc
        exact ⟨h,(separated_positions hh he).1⟩
      · exact h1 k a b (by omega) hba (by intro h ha; by_contra! hb; exact hc ⟨h,ha,hb⟩) he
    obtain ⟨e,heq⟩ := hp
    exact Or.inr (Or.inr (Or.inr ⟨e+1, by rw [hk, heq, pow_succ]; ring⟩))
  by_cases h46 : n%10 = 4 ∨ n%10 = 6
  · have hlast : n^2%10 = 6 := by rcases h46 with h | h <;> norm_num [Nat.pow_mod, h]
    have hfour : n^2%4 = 0 := by
      have hEven : n = 2*(n/2) := by omega
      have hsquare : n^2 = 4*(n/2)^2 := by
        calc n^2 = (2*(n/2))^2 := congrArg (fun v : ℕ => v^2) hEven
             _ = _ := by ring
      rw [hsquare]; simp
    have limit := suffix_obstruction (n := n) (k := 2) (by norm_num; nlinarith) hw
    simp only [suffix_succ, List.take_zero, List.sum_nil, Nat.add_zero] at limit
    have hu : n^2%100=16 := by omega
    have ht : (n^2/10)%10=1 := by omega
    have split := split_weight 2 (n^2)
    simp only [hw, suffix_succ, List.take_zero, List.sum_nil, hlast, ht, Nat.add_zero, Nat.reduceAdd, Nat.reducePow] at split
    obtain ⟨a,b,hab,he⟩ := (weight_one_two (n^2/100)).2 (by omega)
    exact False.elim (h2 n a b hn hab (by omega))
  by_cases h28 : n%10 = 2 ∨ n%10 = 8
  · obtain ⟨a, ha⟩ := h3 n hn h28 hs hw
    exact Or.inr (Or.inl ⟨a,0,by omega,by simpa using ha⟩)
  rcases h4 n hn (by omega) hs hw with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

end OMA.R_mo_461569_R1
