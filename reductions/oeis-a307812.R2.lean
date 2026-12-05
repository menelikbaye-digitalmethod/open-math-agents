import OMAStatements.S_oeis_a307812

/-!
# Possible indices with triangular digit product equal to the index

Every digit divides the index. For odd indices missing 3 or 7, the allowed
digits generate products of the form 5^a * p^b, with p = 7 or p = 3.
Modulo 2000 the exponent of 5 reduces to the range 0 through 6, and the
other exponent has period 20 or 100. No resulting triangular number has
all three low digits in the required alphabet. For indices coprime to ten,
the two low digits further constrain the exponents modulo four.
-/

namespace OMA.R_oeis_a307812_R2

private theorem suffix (n : ℕ) :
    (n * (n + 1) / 2) % 100 = ((n % 200) * ((n % 200) + 1) / 2) % 100 := by
  have h : n * (n + 1) % 200 = ((n % 200) * (n % 200 + 1)) % 200 := by
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  omega

private theorem closeDigits (s : Finset ℕ) (digits : List ℕ) (one : 1 ∈ s)
    (step : ∀ r ∈ s, ∀ d ∈ digits, (d * r) % 40 ∈ s)
    (xs : List ℕ) (h : ∀ d ∈ xs, d ∈ digits) : xs.prod % 40 ∈ s := by
  induction xs with
  | nil => simpa using one
  | cons a xs ih =>
    rw [List.prod_cons, ← Nat.mul_mod_mod]
    exact step _ (ih fun d hd => h d (by simp [hd])) _ (h a (by simp))

private theorem smallSuffix (n : ℕ) (hn : 6 ≤ n) (eqn : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) :
    (n * (n + 1) / 2) % 10 ∣ n ∧ (n * (n + 1) / 2) / 10 % 10 ∣ n := by
  have ht : 10 ≤ (n * (n + 1) / 2) := by
    have : 42 ≤ n * (n + 1) := Nat.mul_le_mul hn (by omega : 7 ≤ n + 1)
    omega
  have hd := Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : (n * (n + 1) / 2) ≠ 0)
  have hd' := Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : (n * (n + 1) / 2) / 10 ≠ 0)
  constructor
  · apply eqn ▸ List.dvd_prod
    rw [hd]
    simp
  · apply eqn ▸ List.dvd_prod
    rw [hd, hd']
    simp

/-- A product of digits from this alphabet has only the two indicated bases. -/
private theorem factorDigits (p q : ℕ) (xs : List ℕ)
    (ok : ∀ d ∈ xs, d = 1 ∨ d = q ∨ d = p ∨ d = p ^ 2) :
    ∃ a b : ℕ, xs.prod = q ^ a * p ^ b := by
  induction xs with
  | nil => exact ⟨0, 0, by simp⟩
  | cons d xs ih =>
    obtain ⟨a,b,h⟩ := ih fun e he => ok e (by simp [he])
    rw [List.prod_cons, h]
    rcases ok d (by simp) with h | h | h | h <;> subst d
    · exact ⟨a, b, by simp⟩
    · exact ⟨a+1, b, by rw [pow_succ]; ring⟩
    · exact ⟨a, b+1, by rw [pow_succ]; ring⟩
    · exact ⟨a, b+2, by rw [pow_add]; ring⟩

/-- Once a power repeats, the preceding exponent range covers all powers. -/
private theorem powerResidue (p m N : ℕ) (pos : 0 < N)
    (wrap : ∃ j : Fin N, p ^ N % m = p ^ j.val % m) (e : ℕ) :
    ∃ k : Fin N, p ^ e % m = p ^ k.val % m := by
  induction e with
  | zero => exact ⟨⟨0,pos⟩, rfl⟩
  | succ e ih =>
    obtain ⟨k,hk⟩ := ih
    have hs : p ^ (e+1) % m = p ^ (k.val+1) % m := by
      simp only [pow_succ]
      exact Nat.ModEq.mul_right p hk
    by_cases h : k.val+1 < N
    · exact ⟨⟨_,h⟩, hs⟩
    · rw [show k.val+1 = N by omega] at hs
      obtain ⟨j,hj⟩ := wrap
      exact ⟨j, hs.trans hj⟩

private theorem obstruct (p period n : ℕ) (hp : 0 < period)
    (cycle : p ^ period % 2000 = 1) (table : ∀ a : Fin 7, ∀ b : Fin period,
      let x := (5 ^ a.val * p ^ b.val) % 2000
      let t := x * (x + 1) / 2
      let alphabet := [1, 5, p, p ^ 2]
      ¬ (t % 10 ∈ alphabet ∧ t / 10 % 10 ∈ alphabet ∧ t / 100 % 10 ∈ alphabet))
    (hn : 100 ≤ n * (n + 1) / 2) (eqn : (Nat.digits 10 (n * (n + 1) / 2)).prod = n)
    (digits : ∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ∈ [1, 5, p, p ^ 2]) : False := by
  obtain ⟨a, b, hab⟩ := factorDigits p 5 _ (fun d hd => by simpa using digits d hd)
  rw [eqn] at hab
  obtain ⟨i,hi⟩ := powerResidue 5 2000 7 (by decide) ⟨3, by decide⟩ a
  obtain ⟨j,hj⟩ := powerResidue p 2000 period hp ⟨⟨0,hp⟩, by simpa using cycle⟩ b
  let r := (5 ^ i.val * p ^ j.val) % 2000
  have hr : n % 2000 = r := by
    rw [hab]
    unfold r
    exact Nat.ModEq.mul hi hj
  have he : n * (n+1) % 2000 = ((n%2000) * (n%2000+1)) % 2000 := by
    simp only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod]
  let t := n * (n + 1) / 2
  let u := r * (r + 1) / 2
  let alphabet := [1, 5, p, p ^ 2]
  change 100 ≤ t at hn
  change ∀ d ∈ Nat.digits 10 t, d ∈ alphabet at digits
  have ht : t % 1000 = u % 1000 := by unfold t u; rw [← hr]; omega
  have h0 := Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : t ≠ 0)
  have h1 := Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : t / 10 ≠ 0)
  have h2 := Nat.digits_eq_cons_digits_div (b := 10) (by decide) (by omega : t / 10 / 10 ≠ 0)
  apply table i j
  change u % 10 ∈ alphabet ∧ u / 10 % 10 ∈ alphabet ∧ u / 100 % 10 ∈ alphabet
  rw [show u % 10 = t % 10 by omega, show u / 10 % 10 = t / 10 % 10 by omega,
      show u / 100 % 10 = t / 10 / 10 % 10 by omega]
  rw [h0, h1, h2] at digits
  exact ⟨digits _ (by simp), digits _ (by simp), digits _ (by simp)⟩

set_option maxRecDepth 8192 in
theorem oddDivisors (n : ℕ) (hn : 6 ≤ n) (odd : ¬ 2 ∣ n)
    (eqn : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) : 21 ∣ n := by
  by_cases small : n < 14
  · interval_cases n <;> norm_num at *
  have ht : 100 ≤ (n * (n + 1) / 2) := by
    have := Nat.mul_le_mul (by omega : 14 ≤ n) (by omega : 15 ≤ n+1)
    omega
  have dd (d : ℕ) (h : d ∈ Nat.digits 10 (n * (n + 1) / 2)) : d < 10 ∧ d ∣ n :=
    ⟨Nat.digits_lt_base (by decide) h, eqn ▸ List.dvd_prod h⟩
  have seven : 7 ∣ n := by
    by_contra absent
    apply obstruct 3 100 n (by decide) (by decide) (by decide) ht eqn
    intro d hd
    obtain ⟨lt,dvd⟩ := dd d hd
    interval_cases d <;> first
      | decide
      | exact (odd (dvd_trans (by decide : 2 ∣ _) dvd)).elim
      | exact (absent (dvd_trans (by decide : 7 ∣ _) dvd)).elim
  have three : 3 ∣ n := by
    by_contra absent
    apply obstruct 7 20 n (by decide) (by decide) (by decide) ht eqn
    intro d hd
    obtain ⟨lt,dvd⟩ := dd d hd
    interval_cases d <;> first
      | decide
      | exact (odd (dvd_trans (by decide : 2 ∣ _) dvd)).elim
      | exact (absent (dvd_trans (by decide : 3 ∣ _) dvd)).elim
  omega

private theorem splitPower (p e : ℕ) :
    p ^ e = p ^ (e % 4) * (p ^ (e / 4)) ^ 4 := by
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

private theorem reducePower (p e : ℕ) (h : p ^ 4 ≡ 1 [MOD 40]) :
    p ^ e ≡ p ^ (e % 4) [MOD 40] := by
  have he : e = e % 4 + 4 * (e / 4) := by omega
  conv_lhs => rw [he, pow_add, pow_mul]
  simpa using Nat.ModEq.mul_left (p ^ (e % 4)) (h.pow (e / 4))

private theorem quarticForm (n : ℕ) (eqn : (Nat.digits 10 (n * (n + 1) / 2)).prod = n)
    (allowed : ∀ d ∈ Nat.digits 10 (n * (n + 1) / 2), d ∈ ([1,3,7,9] : List ℕ))
    (residue : n % 40 = 21) : ∃ u : ℕ, n = 21 * u ^ 4 ∨ n = 9261 * u ^ 4 := by
  obtain ⟨a,b,h⟩ := factorDigits 3 7 _ (fun d hd => by
    have hh := allowed d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with h|h|h|h <;> subst d <;> decide)
  rw [eqn] at h
  let i : Fin 4 := ⟨a % 4, by omega⟩
  let j : Fin 4 := ⟨b % 4, by omega⟩
  have hr : (7 ^ i.val * 3 ^ j.val) % 40 = 21 := by
    rw [← residue, h]
    exact (Nat.ModEq.mul (reducePower 7 a (by decide)) (reducePower 3 b (by decide))).symm
  have table : ∀ i j : Fin 4, (7 ^ i.val * 3 ^ j.val) % 40 = 21 →
      7 ^ i.val * 3 ^ j.val = 21 ∨ 7 ^ i.val * 3 ^ j.val = 9261 := by decide
  have hk := table i j hr
  change 7 ^ (a % 4) * 3 ^ (b % 4) = 21 ∨ 7 ^ (a % 4) * 3 ^ (b % 4) = 9261 at hk
  refine ⟨7 ^ (a / 4) * 3 ^ (b / 4), ?_⟩
  have he : n = (7 ^ (a % 4) * 3 ^ (b % 4)) * (7 ^ (a / 4) * 3 ^ (b / 4)) ^ 4 := by
    calc
      n = 7 ^ a * 3 ^ b := h
      _ = _ := by conv_lhs => rw [splitPower 7 a, splitPower 3 b]
                  ring
  rcases hk with hk|hk
  · exact Or.inl (hk ▸ he)
  · exact Or.inr (hk ▸ he)

set_option maxRecDepth 8192 in
theorem sieve (n : ℕ) (hn : 6 ≤ n) (eqn : (Nat.digits 10 (n * (n + 1) / 2)).prod = n) :
    (¬ 20 ∣ n) ∧ (¬ 2 ∣ n → 21 ∣ n) ∧
    (¬ 2 ∣ n → ¬ 5 ∣ n → ∃ u : ℕ, n = 21 * u ^ 4 ∨ n = 9261 * u ^ 4) := by
  obtain ⟨units, tens⟩ := smallSuffix n hn eqn
  have hs := suffix n
  let r : Fin 200 := ⟨n % 200, Nat.mod_lt _ (by decide)⟩
  have hu : (n * (n + 1) / 2) % 10 = (r.val * (r.val + 1) / 2) % 10 := by change _ = ((n % 200) * ((n % 200) + 1) / 2) % 10; omega
  have ht : (n * (n + 1) / 2) / 10 % 10 = (r.val * (r.val + 1) / 2) / 10 % 10 := by change _ = ((n % 200) * ((n % 200) + 1) / 2) / 10 % 10; omega
  rw [hu] at units
  rw [ht] at tens
  have hr : r.val = n % 200 := rfl
  constructor
  · intro h
    have fact : ∀ i : Fin 200, i.val % 20 = 0 → (i.val * (i.val + 1) / 2) % 10 = 0 := by decide
    rw [fact r (by omega)] at units
    have := Nat.zero_dvd.mp units
    omega
  constructor
  · intro odd
    exact oddDivisors n hn odd eqn
  · intro odd five
    let xs := Nat.digits 10 (n * (n + 1) / 2)
    have dd (d : ℕ) (h : d ∈ xs) : d < 10 ∧ d ∣ n :=
      ⟨Nat.digits_lt_base (by decide) h, eqn ▸ List.dvd_prod h⟩
    have allowed (d : ℕ) (h : d ∈ xs) : d ∈ ([1,3,7,9] : List ℕ) := by
      obtain ⟨lt, dvd⟩ := dd d h
      interval_cases d <;> first
        | decide
        | exact (odd (dvd_trans (by decide : 2 ∣ _) dvd)).elim
        | exact (five (dvd_trans (by decide : 5 ∣ _) dvd)).elim
    have allR : n % 40 ∈ ({1,3,7,9,21,23,27,29} : Finset ℕ) := by
      rw [← eqn]
      apply closeDigits _ [1,3,7,9] _ _ _ allowed
      · decide
      · intro a ha d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases ha with h|h|h|h|h|h|h|h <;> subst a <;>
          rcases hd with h|h|h|h <;> subst d <;> decide
    have unitOdd : (r.val * (r.val + 1) / 2) % 10 % 2 = 1 := by
      by_contra! h
      have : 2 ∣ (r.val * (r.val + 1) / 2) % 10 := by omega
      exact odd (dvd_trans this units)
    have tensOdd : (r.val * (r.val + 1) / 2) / 10 % 10 % 2 = 1 := by
      by_contra! h
      have : 2 ∣ (r.val * (r.val + 1) / 2) / 10 % 10 := by omega
      exact odd (dvd_trans this tens)
    have unitFive : (r.val * (r.val + 1) / 2) % 10 ≠ 5 := by rintro h; exact five (h ▸ units)
    have filter : ∀ i : Fin 200,
        i.val % 40 ∈ ({1,3,7,9,21,23,27,29} : Finset ℕ) →
        (i.val * (i.val + 1) / 2) % 10 % 2 = 1 → (i.val * (i.val + 1) / 2) / 10 % 10 % 2 = 1 →
        (i.val * (i.val + 1) / 2) % 10 ≠ 5 → i.val % 40 = 21 := by decide
    have rn : r.val % 40 = n % 40 := by omega
    have h21 := filter r (rn ▸ allR) unitOdd tensOdd unitFive
    rw [rn] at h21
    exact quarticForm n eqn allowed h21

/-- Even indices with no forced terminal zero. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → 2 ∣ n → ¬ 20 ∣ n →
  (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

/-- Odd multiples of five must also be divisible by both three and seven. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → ¬ 2 ∣ n → 5 ∣ n → 21 ∣ n →
  (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

/-- Odd indices prime to ten have one of two quartic forms. -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n → ¬ 2 ∣ n → ¬ 5 ∣ n → (∃ u : ℕ, n = 21 * u ^ 4 ∨ n = 9261 * u ^ 4) →
  (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a307812.main := by
  intro even five coprime
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl, _, eqn⟩
    change (Nat.digits 10 (n * (n + 1) / 2)).prod = n at eqn
    by_cases small : n < 6
    · interval_cases n <;> norm_num at *
    · obtain ⟨a,b,c⟩ := sieve n (by omega) eqn
      by_cases he : 2 ∣ n
      · exact (even n (by omega) he a eqn).elim
      by_cases hf : 5 ∣ n
      · exact (five n (by omega) he hf (b he) eqn).elim
      exact (coprime n (by omega) he hf (c he hf) eqn).elim
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, by decide, by decide, by decide⟩
    · exact ⟨5, by decide, by decide, by decide, by decide⟩

end OMA.R_oeis_a307812_R2
