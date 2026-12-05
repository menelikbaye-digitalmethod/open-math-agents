import OMAStatements.S_oeis_a086222
import Mathlib

open OMA.S_oeis_a086222

lemma A086222.count {n : ℕ} (f : Fin n → ℕ) (N : ℕ) (J : Fin n → Fin n → Fin n) (top : Fin n)
    (hdiv : N.divisors = Finset.univ.image f) (hmono : StrictMono f)
    (hlcm : ∀ i j, Nat.lcm (f i) (f j) = f (J i j)) (htop : f top = N) :
    a N = ∑ i, ∑ j, ∑ l, if i ≤ j ∧ j ≤ l ∧ J i (J j l) = top then 1 else 0 := by
  subst htop; simp only [a, hdiv, Finset.sum_image fun _ _ _ _ h => hmono.injective h, hmono.le_iff_le, hlcm,
    hmono.injective.eq_iff]

lemma A086222.pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) : a (p * q) = 13 := by
  have := hp.two_le; have := hq.two_le
  rw [A086222.count ![1, p, q, p * q] _ (fun i j => if i = 0 then j else if j = 0 then i else if i = j then i else 3) 3]
  · decide
  · ext d; simp [Nat.divisors_mul, hp.divisors, hq.divisors, Finset.mem_mul, Fin.exists_fin_succ]; aesop
  · simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, hlt]; constructor <;> nlinarith
  · have := ((Nat.coprime_primes hp hq).2 hlt.ne).lcm_eq_mul
    intro i j; fin_cases i <;> fin_cases j <;> simp [this, Nat.lcm_comm q p, Nat.lcm_eq_right, Nat.lcm_eq_left]
  · rfl

lemma A086222.sq {p : ℕ} (hp : p.Prime) : a (p ^ 2) = 6 := by
  have := hp.two_le
  rw [A086222.count ![1, p, p ^ 2] _ (fun i j => max i j) 2]
  · decide
  · ext d; simp [hp.divisors_sq, Fin.exists_fin_succ]; aesop
  · simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ]; constructor <;> nlinarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Nat.lcm_eq_right, Nat.lcm_eq_left, pow_two]
  · rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a086222.main :=
  ⟨fun p q hp hq hne => (lt_or_gt_of_ne hne).elim (A086222.pq hp hq) fun h => mul_comm p q ▸ A086222.pq hq hp h,
    fun _ => A086222.sq⟩
