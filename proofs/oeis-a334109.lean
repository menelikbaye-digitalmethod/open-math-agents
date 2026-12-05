import OMAStatements.S_oeis_a334109
import Mathlib

namespace OMA.P334109

open OMA.S_oeis_a334109

private theorem prime_spec (i : ℕ) : primeAt i+1 ≤ primeAt (i+1) ∧ (primeAt (i+1)).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (primeAt i+1))

private theorem at_prime (i : ℕ) : (primeAt i).Prime := by
  cases i with
  | zero => decide
  | succ i => exact (prime_spec i).2

private theorem next_le (i p : ℕ) (hn : primeAt i<p) (hp : p.Prime) : primeAt (i+1)≤p :=
  Nat.find_min' (Nat.exists_infinite_primes (primeAt i+1)) ⟨hn,hp⟩

private theorem doubled (i : ℕ) : primeAt (i+1) ≤ 2*primeAt i := by
  obtain ⟨p,hp,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (primeAt i) (at_prime i).ne_zero
  exact le_trans (next_le i p hlt hp) hle

private theorem p1 : primeAt 1=3 := by
  have a := (prime_spec 0).1
  have b := next_le 0 3 (by decide) (by decide)
  change 2+1≤primeAt 1 at a
  change primeAt 1 ≤ 3 at b
  omega

private theorem prime_small (j : ℕ) : primeAt (j+1)<2^(j+2) := by
  induction j with
  | zero => rw [p1]; decide
  | succ j ih =>
    have h := doubled (j+1)
    rw [pow_succ (2:ℕ) (j+2)]
    omega

private theorem steps_bound (n : ℕ) : 2^steps n ≤ max 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [steps]
    by_cases small : n≤1
    · simp [small]
    by_cases even : n%2=0
    · simp only [if_neg small,if_pos even]
      have hh := ih (n/2) (by omega)
      omega
    · simp only [if_neg small,if_neg even]
      have lehalf : (n-n/n.minFac)/2 ≤ n/2 := Nat.div_le_div_right (Nat.sub_le n _)
      have hh := ih ((n-n/n.minFac)/2) (lt_of_le_of_lt lehalf (Nat.div_lt_self (by omega) (by decide)))
      rw [add_comm,pow_succ]
      omega

private theorem step1 : steps 1=0 := by rw [steps] <;> decide
private theorem step2 : steps 2=0 := by rw [steps]; norm_num [step1]
private theorem step3 : steps 3=1 := by
  rw [steps]
  norm_num [show (3:ℕ).minFac=3 from Nat.prime_three.minFac_eq,step1]

private theorem double_index (j : ℕ) : 2*(j+1) ≤ 2^(j+1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ (2:ℕ) (j+1)]
    omega

private theorem steps_index (j : ℕ) : 2*steps (primeAt j) ≤ 2^j := by
  cases j with
  | zero => change 2*steps 2 ≤ 1; rw [step2]; decide
  | succ j =>
    have hb := steps_bound (primeAt (j+1))
    have hp := (at_prime (j+1)).two_le
    have hg := prime_small j
    have hc : steps (primeAt (j+1)) ≤ j+1 := by
      by_contra! bad
      have hpow : 2^(j+2) ≤ 2^steps (primeAt (j+1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact le_trans (Nat.mul_le_mul_left 2 hc) (double_index j)

private theorem digit_bound (e j : ℕ) : 2*digitCost j e ≤ 2^j*e := by
  induction e using Nat.strong_induction_on generalizing j with
  | h e ih =>
    rw [digitCost]
    by_cases z : e=0
    · simp [z]
    simp only [if_neg z]
    have ht := ih (e/2) (by omega) (j+1)
    have hu := Nat.mul_le_mul_left (e%2) (steps_index j)
    have eq : e%2+2*(e/2)=e := by omega
    calc
      2*(e%2*steps (primeAt j)+digitCost (j+1) (e/2)) =
          e%2*(2*steps (primeAt j))+2*digitCost (j+1) (e/2) := by ring
      _ ≤ e%2*2^j+2^(j+1)*(e/2) := Nat.add_le_add hu ht
      _ = 2^j*(e%2+2*(e/2)) := by rw [pow_succ]; ring
      _ = 2^j*e := by rw [eq]

private theorem s_zero (s : ℕ) : squarefree s 0 = 1 := by rw [squarefree]; simp

private theorem s_even (s k : ℕ) : squarefree s (2*k)=squarefree (s+1) k := by
  by_cases z : k=0
  · subst k; simp [s_zero]
  rw [squarefree]
  simp [z,show (2*k)%2=0 by omega,show (2*k)/2=k by omega]

private theorem s_odd (s k : ℕ) : squarefree s (2*k+1)=primeAt s*squarefree (s+1) k := by
  rw [squarefree]
  simp [show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]

private theorem increment (k s : ℕ) : squarefree s (k+1) ≤ primeAt s*squarefree s k := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with even | odd
    · have he := s_odd s (k/2)
      rw [← even] at he
      have hz := s_even s (k/2)
      rw [← even] at hz
      rw [he,hz]
    · have hk : k/2<k := by omega
      have hstep := ih (k/2) hk (s+1)
      have hpp : primeAt (s+1)≤primeAt s*primeAt s := by
        have hmul := Nat.mul_le_mul_right (primeAt s) (at_prime s).two_le
        exact le_trans (doubled s) hmul
      have he := s_even s (k/2+1)
      rw [show 2*(k/2+1)=k+1 by omega] at he
      have ho := s_odd s (k/2)
      rw [← odd] at ho
      rw [he,ho]
      calc
        squarefree (s+1) (k/2+1) ≤ primeAt (s+1)*squarefree (s+1) (k/2) := hstep
        _ ≤ (primeAt s*primeAt s)*squarefree (s+1) (k/2) := Nat.mul_le_mul_right _ hpp
        _ = primeAt s*(primeAt s*squarefree (s+1) (k/2)) := by ring


private theorem increase_by (s k m : ℕ) : squarefree s (k+m) ≤ (primeAt s)^m*squarefree s k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      squarefree s (k+(m+1)) ≤ primeAt s*squarefree s (k+m) := increment (k+m) s
      _ ≤ primeAt s*((primeAt s)^m*squarefree s k) := Nat.mul_le_mul_left _ ih
      _ = (primeAt s)^(m+1)*squarefree s k := by rw [pow_succ]; ring

private theorem always_minimal (es : List ℕ) (s : ℕ) : (squarefree s (value es))^2 ≤ index s es := by
  induction es generalizing s with
  | nil => simp [index,value,s_zero]
  | cons e es ih =>
    have hd : 2*digitCost 0 e ≤ e := by simpa using digit_bound e 0
    have hp := Nat.pow_le_pow_right (at_prime s).pos hd
    have hz := increase_by s (2*value es) (digitCost 0 e)
    rw [s_even] at hz
    calc
      (squarefree s (value (e::es)))^2 = (squarefree s (2*value es+digitCost 0 e))^2 := by
        rw [value,Nat.add_comm (digitCost 0 e)]
      _ ≤ ((primeAt s)^(digitCost 0 e)*squarefree (s+1) (value es))^2 := Nat.pow_le_pow_left hz 2
      _ = (primeAt s)^(2*digitCost 0 e)*(squarefree (s+1) (value es))^2 := by
        rw [mul_pow,← pow_mul,Nat.mul_comm (digitCost 0 e) 2]
      _ ≤ index s (e::es) := Nat.mul_le_mul hp (ih (s+1))

private theorem cost0 (j : ℕ) : digitCost j 0 = 0 := by rw [digitCost] <;> simp
private theorem cost1 (j : ℕ) : digitCost j 1 = steps (primeAt j) := by
  rw [digitCost]
  norm_num [cost0]
private theorem c2 : digitCost 0 2=1 := by
  rw [digitCost]
  norm_num [cost1,p1,step3]
private theorem realized (k s : ℕ) : ∃ es : List ℕ,
    index s es = (squarefree s k)^2 ∧ value es = k := by
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases z : k=0
    · subst k
      exact ⟨[],by simp [index,s_zero],rfl⟩
    obtain ⟨es,he,hv⟩ := ih (k/2) (by omega) (s+1)
    rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with ev | od
    · have hz := s_even s (k/2)
      rw [← ev] at hz
      refine ⟨0::es,?_,?_⟩
      · simp [index,he,hz]
      · simp [value,cost0,hv,ev.symm]
    · have hz := s_odd s (k/2)
      rw [← od] at hz
      refine ⟨2::es,?_,?_⟩
      · simp [index,he,hz,mul_pow]
      · simp only [value,c2,hv]
        omega

theorem result : type_of% @OMA.S_oeis_a334109.main := by
  intro k
  exact ⟨realized k 0,fun es h => h ▸ always_minimal es 0⟩

end OMA.P334109

theorem OMA.solution : type_of% @OMA.S_oeis_a334109.main := OMA.P334109.result
