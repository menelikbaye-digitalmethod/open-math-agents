import OMAStatements.S_mo_254323
import Mathlib

namespace M254

/-- `pm a p f e = a ^ e % p` (binary powering with fuel `f`). -/
def pm (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f + 1, e => if e = 0 then 1 % p else pm a p f (e / 2) ^ 2 * a ^ (e % 2) % p

theorem pm_eq (a p f e : ℕ) (h : e < 2 ^ f) : pm a p f e = a ^ e % p := by
  induction f generalizing e with
  | zero => simp at h; simp [h, pm]
  | succ f ih =>
    have : (a ^ (e / 2)) ^ 2 * a ^ (e % 2) = a ^ e := by rw [← pow_mul, ← pow_add, Nat.div_add_mod']
    simp only [pm]
    split_ifs with h0
    · simp [h0]
    · rw [pow_succ] at h
      rw [ih _ (by omega), ← this]
      exact ((Nat.mod_modEq _ _).pow 2).mul_right _

/-- Lucas test: `p - 1 = (S ++ B).prod` with all factors prime, checked by the kernel. -/
theorem lp {p : ℕ} (a : ℕ) (S B : List ℕ) (hS : ∀ q ∈ S, q.Prime) (hB : ∀ q ∈ B, q.Prime)
    (h : (S ++ B).prod = p - 1 ∧ pm a p p (p - 1) = 1 ∧ ∀ q ∈ S ++ B, pm a p p ((p - 1) / q) ≠ 1) :
    p.Prime := by
  obtain ⟨h1, h2, h3⟩ := h
  have hQ : ∀ q ∈ S ++ B, q.Prime := List.forall_mem_append.2 ⟨hS, hB⟩
  have hp : 0 < (S ++ B).prod := List.prod_pos fun q hq => (hQ q hq).pos
  have hc : ∀ e, e < p → ((a : ZMod p) ^ e = 1 ↔ pm a p p e = 1) := by
    intro e he
    rw [pm_eq _ _ _ _ (he.trans Nat.lt_two_pow_self), ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show 1 < p by omega)]
  refine lucas_primality p a ((hc _ (by omega)).2 h2) fun q hq hd => ?_
  rw [← h1] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hq (hQ x hx)).1 hqx]
  exact fun h => h3 x hx ((hc _ ((Nat.div_le_self _ _).trans_lt (by omega))).1 h)

theorem p23 : Nat.Prime 23 := by norm_num
theorem p47 : Nat.Prime 47 := by norm_num
theorem p89 : Nat.Prime 89 := by norm_num

theorem p142907 : Nat.Prime 142907 := lp 2 [2, 71453] [] (by norm_num) (by simp) (by decide +kernel)

theorem p178481 : Nat.Prime 178481 := lp 3 [2, 2, 2, 2, 5, 23, 97] [] (by norm_num) (by simp) (by decide +kernel)

theorem p370879 : Nat.Prime 370879 := lp 6 [2, 3, 61813] [] (by norm_num) (by simp) (by decide +kernel)

theorem p5337349 : Nat.Prime 5337349 := lp 2 [2, 2, 3, 239, 1861] [] (by norm_num) (by simp) (by decide +kernel)

theorem p14216929 : Nat.Prime 14216929 := lp 7 [2, 2, 2, 2, 2, 3, 11, 13463] [] (by norm_num) (by simp) (by decide +kernel)

theorem p148125737 : Nat.Prime 148125737 := lp 3 [2, 2, 2, 11, 29, 58043] [] (by norm_num) (by simp) (by decide +kernel)

theorem p1042649473 : Nat.Prime 1042649473 := lp 5 [2, 2, 2, 2, 2, 2, 2, 3, 19] [142907] (by norm_num) (by simp [p142907]) (by decide +kernel)

theorem p4103188409 : Nat.Prime 4103188409 := lp 3 [2, 2, 2, 11, 11, 17, 23, 37, 293] [] (by norm_num) (by simp) (by decide +kernel)

theorem p187810636613 : Nat.Prime 187810636613 := lp 2 [2, 2, 19, 463] [5337349] (by norm_num) (by simp [p5337349]) (by decide +kernel)

theorem p199957736328435366769577 : Nat.Prime 199957736328435366769577 := lp 3 [2, 2, 2, 11, 23, 37] [14216929, 187810636613] (by norm_num) (by simp [p14216929, p187810636613]) (by decide +kernel)

theorem p44667711762797798403039426178361 : Nat.Prime 44667711762797798403039426178361 := lp 21 [2, 2, 2, 5, 11, 23, 251, 307] [370879, 148125737, 1042649473] (by norm_num) (by simp [p370879, p148125737, p1042649473]) (by decide +kernel)

end M254

open M254

private theorem count_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

private theorem count_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa using count_prime_pow hp 1

private abbrev mersenneWitness : ℕ := 2 ^ 253 - 1

private theorem witness_factors : mersenneWitness = 23 ^ 2 * (47 * (89 * (178481 * (4103188409 * (199957736328435366769577 * (44667711762797798403039426178361)))))) := by
  norm_num [mersenneWitness]

private theorem hc0 : Nat.Coprime (23 ^ 2) (47 * (89 * (178481 * (4103188409 * (199957736328435366769577 * (44667711762797798403039426178361)))))) := by
  norm_num [Nat.Coprime]

private theorem hc1 : Nat.Coprime (47) (89 * (178481 * (4103188409 * (199957736328435366769577 * (44667711762797798403039426178361))))) := by
  norm_num [Nat.Coprime]

private theorem hc2 : Nat.Coprime (89) (178481 * (4103188409 * (199957736328435366769577 * (44667711762797798403039426178361)))) := by
  norm_num [Nat.Coprime]

private theorem hc3 : Nat.Coprime (178481) (4103188409 * (199957736328435366769577 * (44667711762797798403039426178361))) := by
  norm_num [Nat.Coprime]

private theorem hc4 : Nat.Coprime (4103188409) (199957736328435366769577 * (44667711762797798403039426178361)) := by
  norm_num [Nat.Coprime]

private theorem hc5 : Nat.Coprime (199957736328435366769577) (44667711762797798403039426178361) := by
  norm_num [Nat.Coprime]

private theorem count_mul {m n cm cn : ℕ} (h : m.Coprime n)
    (hm : m.divisors.card = cm) (hn : n.divisors.card = cn) :
    (m * n).divisors.card = cm * cn :=
  h.card_divisors_mul.trans (congrArg₂ (· * ·) hm hn)

private theorem totient_mul_known {m n tm tn : ℕ} (h : m.Coprime n)
    (hm : Nat.totient m = tm) (hn : Nat.totient n = tn) :
    Nat.totient (m * n) = tm * tn :=
  (Nat.totient_mul h).trans (congrArg₂ (· * ·) hm hn)

private theorem witness_count : mersenneWitness.divisors.card = 192 := by
  exact (congrArg (fun m : ℕ => m.divisors.card) witness_factors).trans
    ((count_mul hc0 (count_prime_pow p23 2)
      (count_mul hc1 (count_prime p47)
        (count_mul hc2 (count_prime p89)
          (count_mul hc3 (count_prime p178481)
            (count_mul hc4 (count_prime p4103188409)
              (count_mul hc5 (count_prime p199957736328435366769577)
                (count_prime p44667711762797798403039426178361))))))).trans (by norm_num))

private theorem witness_totient :
    Nat.totient mersenneWitness = 13397814290058187027242671731749193613131906375649571298061920000991343411200 := by
  exact (congrArg Nat.totient witness_factors).trans
    ((totient_mul_known hc0 (Nat.totient_prime_pow_succ p23 1)
      (totient_mul_known hc1 (Nat.totient_prime p47)
        (totient_mul_known hc2 (Nat.totient_prime p89)
          (totient_mul_known hc3 (Nat.totient_prime p178481)
            (totient_mul_known hc4 (Nat.totient_prime p4103188409)
              (totient_mul_known hc5 (Nat.totient_prime p199957736328435366769577)
                (Nat.totient_prime p44667711762797798403039426178361))))))).trans (by norm_num))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254323.main) := by
  intro claim
  have h := claim 253 (by decide)
  change mersenneWitness.divisors.card ∣ Nat.totient mersenneWitness at h
  rw [witness_count, witness_totient, Nat.dvd_iff_mod_eq_zero] at h
  norm_num at h
