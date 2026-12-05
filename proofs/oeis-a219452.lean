import OMAStatements.S_oeis_a219452

open scoped BigOperators

namespace OMA.S_oeis_a219452




/-- Recover the exponent product from a certified factorization with distinct prime bases. -/
private theorem expProduct_of_certificate (n : ℕ) (hn : n ≠ 0)
    (ps : Finset ℕ) (e : ℕ → ℕ) (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hpow : (∏ p ∈ ps, p ^ e p) = n) (hne : ∀ p ∈ ps, e p ≠ 0) :
    expProduct n = ∏ p ∈ ps, e p := by
  let f := Finsupp.onFinset ps (fun p => if p ∈ ps then e p else 0)
    (fun p hp => by by_contra h; simp [h] at hp)
  have hs : f.support ⊆ ps := Finsupp.support_onFinset_subset
  have he (p : ℕ) (hp : p ∈ ps) : f p = e p := by
    simp [f, hp]
  have hf : f = n.factorization := (Nat.eq_factorization_iff hn (fun p hp => hprime p (hs hp))).2 <| by
    rw [Finsupp.prod_of_support_subset f hs (fun p v => p ^ v) (fun p _ => pow_zero p)]
    exact (Finset.prod_congr rfl (fun p hp => congrArg (p ^ ·) (he p hp))).trans hpow
  have hsupport : f.support = ps := by
    ext p
    by_cases hp : p ∈ ps
    · simp [Finsupp.mem_support_iff, he p hp, hne p hp, hp]
    · exact ⟨fun h => False.elim (hp (hs h)), fun h => False.elim (hp h)⟩
  unfold expProduct
  rw [← hf, Finsupp.prod, hsupport]
  exact Finset.prod_congr rfl he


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

private theorem p77249 : Nat.Prime 77249 := lp 3 [2, 2, 2, 2, 2, 2, 17, 71] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p82793 : Nat.Prime 82793 := lp 3 [2, 2, 2, 79, 131] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p118913 : Nat.Prime 118913 := lp 3 [2, 2, 2, 2, 2, 2, 2, 929] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p131797 : Nat.Prime 131797 := lp 5 [2, 2, 3, 3, 7, 523] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p492781 : Nat.Prime 492781 := lp 6 [2, 2, 3, 5, 43, 191] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p914813 : Nat.Prime 914813 := lp 2 [2, 2, 19, 12037] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p17073031 : Nat.Prime 17073031 := lp 3 [2, 3, 5, 13, 43777] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p28896421 : Nat.Prime 28896421 := lp 6 [2, 2, 3, 5, 7, 107, 643] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p65546263 : Nat.Prime 65546263 := lp 3 [2, 3, 3, 73, 83, 601] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p211639 : Nat.Prime 211639 := lp 3 [2, 3, 7, 5039] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p3809503 : Nat.Prime 3809503 := lp 5 [2, 3, 3] [211639] (by norm_num) (by simp [p211639]) (by decide +kernel)

private theorem p1912370507 : Nat.Prime 1912370507 := lp 2 [2, 251] [3809503] (by norm_num) (by simp [p3809503]) (by decide +kernel)

private theorem p3186522923 : Nat.Prime 3186522923 := lp 2 [2, 11, 31, 53, 199, 443] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p12536039 : Nat.Prime 12536039 := lp 23 [2, 17, 307, 1201] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p5415568849 : Nat.Prime 5415568849 := lp 7 [2, 2, 2, 2, 3, 3, 3] [12536039] (by norm_num) (by simp [p12536039]) (by decide +kernel)

private theorem p792691 : Nat.Prime 792691 := lp 7 [2, 3, 5, 26423] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p7170682787 : Nat.Prime 7170682787 := lp 2 [2, 4523] [792691] (by norm_num) (by simp [p792691]) (by decide +kernel)

private theorem p19753319 : Nat.Prime 19753319 := lp 11 [2, 13, 59, 79, 163] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p9244553293 : Nat.Prime 9244553293 := lp 6 [2, 2, 3, 3, 13] [19753319] (by norm_num) (by simp [p19753319]) (by decide +kernel)

private theorem p11746727 : Nat.Prime 11746727 := lp 5 [2, 379, 15497] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p13602709867 : Nat.Prime 13602709867 := lp 3 [2, 3, 193] [11746727] (by norm_num) (by simp [p11746727]) (by decide +kernel)

private theorem p1062781 : Nat.Prime 1062781 := lp 2 [2, 2, 3, 5, 17713] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p10627811 : Nat.Prime 10627811 := lp 2 [2, 5] [1062781] (by norm_num) (by simp [p1062781]) (by decide +kernel)

private theorem p9628796767 : Nat.Prime 9628796767 := lp 3 [2, 3, 151] [10627811] (by norm_num) (by simp [p10627811]) (by decide +kernel)

private theorem p38515187069 : Nat.Prime 38515187069 := lp 2 [2, 2] [9628796767] (by norm_num) (by simp [p9628796767]) (by decide +kernel)

private theorem p453029 : Nat.Prime 453029 := lp 2 [2, 2, 37, 3061] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p60597159041 : Nat.Prime 60597159041 := lp 7 [2, 2, 2, 2, 2, 2, 2, 5, 11, 19] [453029] (by norm_num) (by simp [p453029]) (by decide +kernel)

private theorem p92219 : Nat.Prime 92219 := lp 2 [2, 7, 7, 941] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p689665509079 : Nat.Prime 689665509079 := lp 3 [2, 3, 7, 13, 13697] [92219] (by norm_num) (by simp [p92219]) (by decide +kernel)

private theorem p1226299 : Nat.Prime 1226299 := lp 3 [2, 3, 19, 31, 347] [] (by norm_num) (by simp) (by decide +kernel)

private theorem p834329692837 : Nat.Prime 834329692837 := lp 6 [2, 2, 3, 3, 18899] [1226299] (by norm_num) (by simp [p1226299]) (by decide +kernel)

private theorem term1 : expProduct 30204294806163802932651248 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651248 (by decide) {2, 859, 3186522923, 689665509079} (fun p => if p = 2 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact p3186522923 | exact p689665509079 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term2 : expProduct 30204294806163802932651249 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651249 (by decide) {3, 89, 118913, 914813, 38515187069} (fun p => if p = 3 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p118913 | exact p914813 | exact p38515187069 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term3 : expProduct 30204294806163802932651250 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651250 (by decide) {2, 5, 41, 661, 65546263, 13602709867} (fun p => if p = 5 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p65546263 | exact p13602709867 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term4 : expProduct 30204294806163802932651251 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651251 (by decide) {13, 151, 16741, 77249, 5415568849} (fun p => if p = 13 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p77249 | exact p5415568849 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term5 : expProduct 30204294806163802932651252 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651252 (by decide) {2, 3, 11, 131797, 17073031, 9244553293} (fun p => if p = 2 then 2 else if p = 11 then 2 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p131797 | exact p17073031 | exact p9244553293 | norm_num
  · decide
  · intro p hp
    split <;> (first | decide | split <;> decide)

private theorem term6 : expProduct 30204294806163802932651253 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651253 (by decide) {7, 43, 82793, 492781, 7170682787} (fun p => if p = 7 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p82793 | exact p492781 | exact p7170682787 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term7 : expProduct 30204294806163802932651254 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651254 (by decide) {2, 19, 1912370507, 60597159041} (fun p => if p = 19 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact p1912370507 | exact p60597159041 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term8 : expProduct 30204294806163802932651255 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651255 (by decide) {3, 5, 17, 28896421, 834329692837} (fun p => if p = 17 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p28896421 | exact p834329692837 | norm_num
  · decide
  · intro p hp
    split <;> decide

end OMA.S_oeis_a219452

open OMA.S_oeis_a219452 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219452.main) := by
  intro h
  have hm : 30204294806163802932651247 ∈ plateauPositions 8 := by
    refine ⟨by decide, ?_⟩
    intro i
    rw [show 30204294806163802932651247 + 1 = 30204294806163802932651248 from rfl, term1]
    fin_cases i
    · exact term1
    · exact term2
    · exact term3
    · exact term4
    · exact term5
    · exact term6
    · exact term7
    · exact term8
  have hle := h.2 hm
  omega
