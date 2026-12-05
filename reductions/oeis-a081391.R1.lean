import OMAStatements.S_oeis_a081391

/-!
Two distinct squared prime factors of the central binomial coefficient.
The non-power-of-two case uses Theorem 1* of A. Granville and O. Ramaré
(Mathematika 43 (1996), 73–107) and the binary Kummer carries.
On large powers of two the weighted inequality H2 detects two different
prime bases, because at most one power of each base lies in the interval.
The exact finite checks H3 use two carry positions at each of two primes.
The catalogue statement is due to @darealpandaboi and the OEIS
conjecture is due to Jon E. Schoenfield.
-/

noncomputable section
namespace OMA.R_oeis_a081391_R1
open Finset OMA.S_oeis_a081391


theorem square_of_two_carries {n p i j : ℕ} (hp : Nat.Prime p)
    (hi : 0 < i) (hij : i < j)
    (ci : p^i ≤ 2*(n % p^i)) (cj : p^j ≤ 2*(n % p^j)) :
    p^2 ∣ Nat.choose (2*n) n := by
  rw [two_mul n]
  apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos (by omega)).ne').mpr
  let b := max (j+1) (Nat.log p (n+n)+1)
  have hlog : Nat.log p (n+n) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hjb : j < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  rw [Nat.factorization_choose' hp hlog]
  apply Finset.one_lt_card.mpr
  refine ⟨i,mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,by omega⟩,?_⟩,
    j,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hjb⟩,?_⟩,ne_of_lt hij⟩
  · simpa only [two_mul] using ci
  · simpa only [two_mul] using cj

theorem two_squares_exclude {n p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hc : p^2 ∣ Nat.choose (2*n) n)
    (hd : q^2 ∣ Nat.choose (2*n) n) : ¬IsTerm n := by
  intro ht
  obtain ⟨r,hr⟩ := Set.ncard_eq_one.mp ht
  have hp' : p ∈ ({r} : Set ℕ) := hr ▸ (show p ∈ {s : ℕ | s.Prime ∧ s^2 ∣ Nat.choose (2*n) n} from ⟨hp,hc⟩)
  have hq' : q ∈ ({r} : Set ℕ) := hr ▸ (show q ∈ {s : ℕ | s.Prime ∧ s^2 ∣ Nat.choose (2*n) n} from ⟨hq,hd⟩)
  exact hne ((Set.mem_singleton_iff.mp hp').trans (Set.mem_singleton_iff.mp hq').symm)


theorem binary_nonpower {n : ℕ} (hn : 0 < n) (hpow : ¬∃ k : ℕ, n=2^k) :
    2^2 ∣ Nat.choose (2*n) n := by
  obtain ⟨k,m,hm,heq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm1 : m ≠ 1 := fun h => hpow ⟨k,by simpa [h] using heq⟩
  have hm2 : 2 ≤ m := by obtain ⟨t,ht⟩ := hm; omega
  have hp : 2^(k+1) ≤ n := by
    rw [heq,pow_succ]
    exact Nat.mul_le_mul_left _ hm2
  have hk : k+1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hp
  have hodd : m%2=1 := Nat.odd_iff.mp hm
  apply square_of_two_carries (i:=k+1) (j:=Nat.log 2 n+1) Nat.prime_two (by omega) (by omega)
  · rw [heq,pow_succ,Nat.mul_mod_mul_left,hodd,mul_one,Nat.mul_comm (2^k) 2]
  · rw [Nat.mod_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) n),pow_succ]
    have h := Nat.pow_log_le_self 2 hn.ne'
    omega



theorem marked_bounds {n d : ℕ} (h : d ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d))) :
    n < d^2 ∧ d^2 ≤ 2*n := by
  obtain ⟨hmem,_,_⟩ := Finset.mem_filter.mp h
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hmem
  exact ⟨Nat.sqrt_lt'.mp hl,Nat.le_sqrt'.mp hu⟩

theorem marked_prime_square {n p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hd : p^a ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d))) : p^2 ∣ Nat.choose (2*n) n := by
  have low := (Finset.mem_filter.mp hd).2.2
  have bounds := marked_bounds hd
  apply square_of_two_carries (i:=a) (j:=2*a) hp ha (by omega) low
  rw [show p^(2*a)=(p^a)^2 by rw [mul_comm 2 a,pow_mul],Nat.mod_eq_of_lt bounds.1]
  exact bounds.2

private theorem equal_marked_powers {n p a b : ℕ} (hp : p.Prime)
    (ha : p^a ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d))) (hb : p^b ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d))) : p^a=p^b := by
  have impossible {i j : ℕ} (hi : p^i ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d))) (hj : p^j ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d)))
      (hlt : i < j) : False := by
    have h1 := (marked_bounds hi).1
    have h2 := (marked_bounds hj).2
    have hh : 2*p^i ≤ p^j := calc
      2*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(i+1) := by rw [pow_succ']
      _ ≤ p^j := Nat.pow_le_pow_right hp.pos hlt
    nlinarith [Nat.pow_le_pow_left hh 2]
  rcases lt_trichotomy a b with h | rfl | h
  · exact False.elim (impossible ha hb h)
  · rfl
  · exact False.elim (impossible hb ha h)

theorem mass_excludes (n : ℕ) (hn : 0 < n)
    (hm : Real.log (2*n : ℝ) < ∑ d ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d)), ArithmeticFunction.vonMangoldt d) :
    ¬IsTerm n := by
  intro ht
  obtain ⟨q,hq⟩ := Set.ncard_eq_one.mp ht
  have unique {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hd : p^a ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d))) : p=q := by
    apply Set.mem_singleton_iff.mp
    rw [←hq]
    exact ⟨hp,marked_prime_square hp ha hd⟩
  rcases (((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d))).eq_empty_or_nonempty with hempty | ⟨d,hd⟩
  · rw [hempty,Finset.sum_empty] at hm
    have hn' : (1:ℝ) ≤ 2*n := by exact_mod_cast (show 1 ≤ 2*n by omega)
    exact (not_lt_of_ge (Real.log_nonneg hn')) hm
  · obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff d).mp (Finset.mem_filter.mp hd).2.1
    have heq : ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d)) = {p^a} := by
      ext v
      constructor
      · intro hv
        obtain ⟨s,b,hs,hb,rfl⟩ := (isPrimePow_nat_iff v).mp (Finset.mem_filter.mp hv).2.1
        have hsp : s=p := (unique hs hb hv).trans (unique hp ha hd).symm
        subst s
        exact Finset.mem_singleton.mpr (equal_marked_powers hp hv hd)
      · intro hv
        simp only [Finset.mem_singleton] at hv
        exact hv ▸ hd
    rw [heq,Finset.sum_singleton,ArithmeticFunction.vonMangoldt_apply_pow ha.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp] at hm
    have hbase : p ≤ p^a := by
      calc
        p = p^1 := (pow_one _).symm
        _ ≤ p^a := Nat.pow_le_pow_right hp.pos ha
    have hbound := (marked_bounds hd).2
    have hpos : 1 ≤ p^a := pow_pos hp.pos _
    have hsquare : p^a ≤ (p^a)^2 := by
      simpa only [mul_one,pow_two] using Nat.mul_le_mul_left (p^a) hpos
    have hn2 : p ≤ 2*n := hbase.trans (hsquare.trans hbound)
    exact (not_lt_of_ge (Real.log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast hn2 : (p : ℝ) ≤ 2*n))) hm

def H1 : Prop := ∀ n : ℕ, 2082 ≤ n → ∃ p : ℕ,
  p.Prime ∧ n ≤ 5*p^2 ∧ p^2 ∣ Nat.choose (2*n) n

def H2 : Prop := ∀ e : ℕ, 8192 ≤ e → let n : ℕ := 2^e
  Real.log (2*n : ℝ) < ∑ d ∈ ((Ioc (Nat.sqrt n) (Nat.sqrt (2*n))).filter fun d => IsPrimePow d ∧ d ≤ 2*(n%d)), ArithmeticFunction.vonMangoldt d

def H3 : Prop := ∀ n : ℕ,
  ((787 ≤ n ∧ n < 2082) ∨ (∃ e : ℕ, 10 ≤ e ∧ e < 8192 ∧ n=2^e)) → ¬IsTerm n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a081391.main := by
  intro h1 h2 h3 n hterm
  by_contra! hn
  by_cases hsmall : n < 2082
  · exact h3 n (Or.inl ⟨by omega,hsmall⟩) hterm
  by_cases hpow : ∃ e : ℕ, n=2^e
  · obtain ⟨e,rfl⟩ := hpow
    by_cases he : 8192 ≤ e
    · exact mass_excludes _ (by positivity) (h2 e he) hterm
    have hten : 10 ≤ e := by
      by_contra! h
      have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 9 by omega)
      omega
    exact h3 _ (Or.inr ⟨e,hten,by omega,rfl⟩) hterm
  · obtain ⟨p,hp,hlarge,hdvd⟩ := h1 n (by omega)
    have hne : 2 ≠ p := by rintro rfl; omega
    exact two_squares_exclude Nat.prime_two hp hne
      (binary_nonpower (by omega) hpow) hdvd hterm
end OMA.R_oeis_a081391_R1
