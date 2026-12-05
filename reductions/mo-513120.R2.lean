import OMAStatements.S_mo_513120

/-!
Philip Weiss’s two-move obstruction (https://mathoverflow.net/questions/513120). A least counterexample must
admit a reply through a smaller even losing position for every large prime move. The
reply has at most two odd prime factors and is neither a power of two, twice a prime,
nor four times a prime. The remaining subproblem is to find one prime move without a losing reply of this form.
Unless `w=(p−1)s`, the reply is at least `58 * n/63`. Keeping the subtracted prime in the bound `7 * s ≤ n - p`
sharpens the lower bound on the reply from Weiss’s `173*n/210` to `29 * n/35`.
-/

-- Credit: @n1stal
namespace OMA.R_mo_513120_R2

open OMA.S_mo_513120

private lemma losing_iff (n : ℕ) (hn : 2 ≤ n) :
    losing n = true ↔ ∀ p : ℕ, p.Prime → p ∣ n → losing (n - p) = false := by
  rw [losing.eq_1, dif_pos hn, List.all_eq_true]
  simp [Nat.mem_primeFactorsList (by omega : n ≠ 0)]

private lemma reply_bounds {n p s w : ℕ} (evenN : Even n) (hp : p.Prime) (hs : s.Prime)
    (hp7 : 7 ≤ p) (large : 30 * p ≤ n) (pdiv : p ∣ n) (sdiv : s ∣ n - p)
    (sum : w + s + p = n) :
    (Even w ∧ (∀ a : ℕ, w ≠ 2 ^ a) ∧ (∀ q : ℕ, q.Prime → w ≠ 2 * q ∧ w ≠ 4 * q)) ∧
    29 * n ≤ 35 * w ∧ (w = (p - 1) * s ∨ 58 * n ≤ 63 * w) := by
  have pchild : p ∣ n - p := Nat.dvd_sub pdiv (dvd_refl _)
  have cs : n - p = w + s := by omega
  have sdivw : s ∣ w := by simpa [cs] using sdiv
  have podd := hp.odd_of_ne_two (by omega)
  have en := Nat.even_iff.mp evenN
  have op := Nat.odd_iff.mp podd
  have sodd : Odd s := by
    apply hs.odd_of_ne_two
    rintro rfl
    have := Nat.even_iff.mp ((even_iff_two_dvd).mpr sdiv)
    omega
  have os := Nat.odd_iff.mp sodd
  have evenW : Even w := Nat.even_iff.mpr (by omega)
  have bounds : 7 * s ≤ n - p ∧ (w = (p - 1) * s ∨ 21 * s ≤ n - p) := by
    by_cases h : s = p
    · exact ⟨by omega, Or.inr (by omega)⟩
    · have hprod := ((Nat.coprime_primes hp hs).mpr (Ne.symm h)).mul_dvd_of_dvd_of_dvd pchild sdiv
      obtain ⟨t, ht⟩ := hprod
      have ps : p * s ≤ n - p := Nat.le_of_dvd (by omega : 0 < n - p) ⟨t, ht⟩
      refine ⟨by nlinarith, ?_⟩
      have childOdd : Odd (n - p) := Nat.odd_iff.mpr (by omega)
      rw [ht] at childOdd
      have ot := Nat.odd_iff.mp (Nat.odd_mul.mp childOdd).2
      by_cases one : t = 1
      · left
        rw [one,mul_one] at ht
        have pred : p = p - 1 + 1 := by omega
        rw [pred, Nat.add_mul, one_mul] at ht
        omega
      · right
        have ht3 : 3 ≤ t := by omega
        calc 21 * s = 3*(7 * s) := by ring
             _ ≤ t*(p * s) := Nat.mul_le_mul ht3 (Nat.mul_le_mul_right _ hp7)
             _ = n - p := by rw [ht, Nat.mul_comm]
  refine ⟨⟨evenW, ?_, ?_⟩, by omega, ?_⟩
  rotate_left 2
  · rcases bounds.2 with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  · intro a ha
    rw [ha] at sdivw
    have := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp (hs.dvd_of_dvd_pow sdivw)
    omega
  · intro q hq
    have sq (j : ℕ) (hj : ¬ s ∣ j) (hw : w = j * q) : s = q := by
      rw [hw] at sdivw
      exact (Nat.prime_dvd_prime_iff_eq hs hq).mp ((hs.dvd_mul.mp sdivw).resolve_left hj)
    have oddDiv (k : ℕ) (hk : k < p) (hpos : 0 < k) : ¬ p ∣ k := fun h =>
      (not_le_of_gt hk) (Nat.le_of_dvd hpos h)
    have closed (j : ℕ) (hj : ¬ s ∣ j) (hsmall : j + 1 < p) (hlim : j < 20) (hw : w = j * q) : False := by
      obtain rfl := sq j hj hw
      have div : p ∣ (j + 1)*s := by
        convert pchild using 1
        rw [cs, hw]
        ring
      have eq := (Nat.prime_dvd_prime_iff_eq hp hs).mp ((hp.dvd_mul.mp div).resolve_left (oddDiv _ hsmall (by omega)))
      subst p
      nlinarith
    have nd2 : ¬ s ∣ 2 := by
      intro hd
      have := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp hd
      omega
    exact ⟨closed 2 nd2 (by omega) (by decide), closed 4 (fun h => nd2 (hs.dvd_of_dvd_pow (n := 2) h)) (by omega) (by decide)⟩

/-- The other two odd prime divisors and the factor two leave at least `30` after removing `p`. -/
def H1 : Prop := ∀ n p : ℕ, Even n → 3 ≤ (n.primeFactors.erase 2).card →
  p.Prime → p ∣ n → 7 ≤ p → 30 * p ≤ n

/-- A large prime move avoids all nearby exceptional losses with at most two odd prime factors. -/
def H2 : Prop := ∀ n : ℕ, Even n → 3 ≤ (n.primeFactors.erase 2).card →
  ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 7 ≤ p ∧
    ∀ s w : ℕ, s.Prime → s ∣ n - p → w + s + p = n → 29 * n ≤ 35 * w →
      (w = (p - 1) * s ∨ 58 * n ≤ 63 * w) → (w.primeFactors.erase 2).card ≤ 2 →
      Even w → (∀ a : ℕ, w ≠ 2 ^ a) → (∀ q : ℕ, q.Prime → w ≠ 2 * q ∧ w ≠ 4 * q) →
      losing w = false

theorem main : H1 → H2 → type_of% @OMA.S_mo_513120.main := by
  intro size avoid n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn card
    obtain ⟨p,hp,pdiv,hp7,free⟩ := avoid n hn card
    have large := size n p hn card hp pdiv hp7
    by_contra! hwin
    have child := (losing_iff n (by omega)).mp (by simpa using hwin) p hp pdiv
    have existsReply : ¬ ∀ s : ℕ, s.Prime → s ∣ n - p → losing (n - p - s) = false := by
      intro h
      have := (losing_iff (n - p) (by omega)).mpr h
      simp_all
    push Not at existsReply
    obtain ⟨s,hs,sdiv,loss⟩ := existsReply
    have sle := Nat.le_of_dvd (by omega : 0 < n - p) sdiv
    have sum : n - p - s + s + p = n := by omega
    obtain ⟨⟨evenW, notPow, notSmall⟩, close, narrow⟩ := reply_bounds hn hp hs hp7 large pdiv sdiv sum
    have small : ((n - p - s).primeFactors.erase 2).card ≤ 2 := by
      by_contra! hMore
      exact loss (ih (n - p - s) (by omega) evenW hMore)
    exact loss (free s _ hs sdiv sum close narrow small evenW notPow notSmall)

end OMA.R_mo_513120_R2
