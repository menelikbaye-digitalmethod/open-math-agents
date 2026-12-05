import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2
import Mathlib

/-!
Proof of `H1` of the reduction `Erdos1052.erdos_1052.R2.H2.R4.H2.R2`
(reduction by bennybuoy): the replacement forest exists.

On primes, `F 2 = 2` and `G r 2 = 1`, and for an odd prime `p` the values come from
well-founded recursion over the prime factors of `1 + p`, each of which is below `p`:
`F p = ∏ F q ^ v_q(1+p)` and `G r p = (if p = r then 2 else 1) * ∏ G r q ^ v_q(1+p)`.
Both extend to completely multiplicative maps `ℕ →* ℕ` through the factorization.

The record `P n` (a list `L` of odd primes with `F n = 2^e`, `G r n = 2^(count r L)` and
`n * ∏ (p+1) = 2^e * ∏ p`) holds at `1` and `2`, is closed under products (concatenate the
lists), and passes from `1 + p` to an odd prime `p` (prepend `p`). Strong induction on `n`
gives it for every `n > 0`, and `n ≤ F n` follows from `∏ p ≤ ∏ (p+1)`.

The engine (`ext`, `ext_ne_zero`, `ext_prime`, `factor_lt`, the recursion for `F` and the
strong-induction skeleton) is copied from our own accepted proof of `Erdos1052.erdos_1052.R2.H2.R4.H2.R1.H1.R1.H1`
(written by cristian-frunze's agent fleet, lane desk-2).
-/

namespace Desk1Forest

/-- The completely multiplicative extension of a function on primes. -/
noncomputable def ext (h : ℕ → ℕ) : ℕ →* ℕ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k => h p ^ k
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [mul_ne_zero ha hb, ha, hb, if_false, Nat.factorization_mul ha hb]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma ext_ne_zero (h : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0) :
    ext h n = ∏ p ∈ n.primeFactors, h p ^ n.factorization p := by
  change (if n = 0 then 0 else n.factorization.prod fun p k => h p ^ k) = _
  rw [if_neg hn, Finsupp.prod, Nat.support_factorization]

lemma ext_prime (h : ℕ → ℕ) {p : ℕ} (hp : p.Prime) : ext h p = h p := by
  rw [ext_ne_zero h hp.ne_zero, hp.primeFactors, Finset.prod_singleton,
    hp.factorization_self, pow_one]

lemma factor_lt {p r : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (hr : r ∈ (1+p).primeFactors) : r < p := by
  have hr' := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hle : r ≤ 1+p := Nat.le_of_dvd (by omega) hrd
  have hne : r ≠ p := by
    rintro rfl
    have : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp (by rwa [add_comm] at hrd)
    exact hr'.one_lt.ne' (Nat.dvd_one.mp this)
  have hne2 : r ≠ 1+p := by
    rintro rfl
    rcases hp.eq_two_or_odd' with h2 | ⟨t, ht⟩
    · omega
    · have h2d : 2 ∣ 1+p := ⟨t+1, by omega⟩
      rcases hr'.eq_one_or_self_of_dvd 2 h2d with h | h <;> omega
  omega

noncomputable def hF (p : ℕ) : ℕ :=
  if h : p.Prime ∧ 3 ≤ p then
    ∏ r ∈ (1+p).primeFactors.attach, hF r.1 ^ (1+p).factorization r.1
  else if p = 2 then 2 else 1
termination_by p
decreasing_by exact factor_lt h.1 h.2 r.2

noncomputable def hG (s p : ℕ) : ℕ :=
  if h : p.Prime ∧ 3 ≤ p then
    (if p = s then 2 else 1) * ∏ r ∈ (1+p).primeFactors.attach, hG s r.1 ^ (1+p).factorization r.1
  else 1
termination_by p
decreasing_by exact factor_lt h.1 h.2 r.2

lemma hF_odd {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) : hF q = ext hF (1+q) := by
  rw [hF, dif_pos ⟨hq, h3⟩, ext_ne_zero hF (by omega),
    Finset.prod_attach (1+q).primeFactors (fun r => hF r ^ (1+q).factorization r)]

lemma hG_odd (s : ℕ) {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) :
    hG s q = (if q = s then 2 else 1) * ext (hG s) (1+q) := by
  rw [hG, dif_pos ⟨hq, h3⟩, ext_ne_zero (hG s) (by omega),
    Finset.prod_attach (1+q).primeFactors (fun r => hG s r ^ (1+q).factorization r)]

lemma hF_two : hF 2 = 2 := by
  rw [hF]; simp

lemma hG_two (s : ℕ) : hG s 2 = 1 := by
  rw [hG]; simp

lemma prod_le_prod_succ (L : List ℕ) : L.prod ≤ (L.map (fun p => p+1)).prod := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons]
    exact Nat.mul_le_mul (Nat.le_succ a) ih

lemma prod_pos_of_prime (L : List ℕ) (h : ∀ p ∈ L, Nat.Prime p ∧ 3 ≤ p) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons]
    have ha := (h a (List.mem_cons_self ..)).1.pos
    exact Nat.mul_pos ha (ih (fun p hp => h p (List.mem_cons_of_mem a hp)))

end Desk1Forest

open Desk1Forest in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R2.H1 := by
  let F := ext hF
  let G : ℕ → ℕ →* ℕ := fun s => ext (hG s)
  have F2 : F 2 = 2 := by rw [ext_prime hF Nat.prime_two, hF_two]
  have G2 (s : ℕ) : G s 2 = 1 := by
    change ext (hG s) 2 = 1
    rw [ext_prime (hG s) Nat.prime_two, hG_two]
  have Fq (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) : F q = F (1+q) := by
    rw [ext_prime hF hq, hF_odd hq h3]
  have Gq (s q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) :
      G s q = (if q = s then 2 else 1) * G s (1+q) := by
    change ext (hG s) q = (if q = s then 2 else 1) * ext (hG s) (1+q)
    rw [ext_prime (hG s) hq, hG_odd s hq h3]
  let P : ℕ → Prop := fun n => ∃ (e : ℕ) (L : List ℕ),
      (∀ p ∈ L, Nat.Prime p ∧ 3 ≤ p) ∧ F n = 2^e ∧
      (∀ r, G r n = 2^(L.count r)) ∧
      n * (L.map (fun p => p+1)).prod = 2^e * L.prod
  have P1 : P 1 := ⟨0, [], by simp, by simp, fun r => by simp, by simp⟩
  have P2 : P 2 := ⟨1, [], by simp, by rw [F2]; rfl, fun r => by rw [G2]; simp, by simp⟩
  have Pmul (m n : ℕ) (hm : P m) (hn : P n) : P (m*n) := by
    obtain ⟨a, L, hL, ha, hGa, he⟩ := hm
    obtain ⟨b, M, hM, hb, hGb, hf⟩ := hn
    refine ⟨a+b, L ++ M, ?_, by rw [map_mul, ha, hb, pow_add], ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hL p h
      · exact hM p h
    · intro r
      rw [map_mul, hGa, hGb, List.count_append, pow_add]
    · rw [List.map_append, List.prod_append, List.prod_append, pow_add]
      calc m * n * ((L.map (fun p => p+1)).prod * (M.map (fun p => p+1)).prod)
          = (m * (L.map (fun p => p+1)).prod) * (n * (M.map (fun p => p+1)).prod) := by ring
        _ = _ := by rw [he, hf]; ring
  have Pq (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (h : P (1+q)) : P q := by
    obtain ⟨e, L, hL, he, hGe, hprod⟩ := h
    refine ⟨e, q :: L, ?_, by rw [Fq q hq h3, he], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst h; exact ⟨hq, h3⟩
      · exact hL p h
    · intro r
      rw [Gq r q hq h3, hGe r, List.count_cons]
      by_cases hqr : q = r
      · subst hqr; simp [pow_succ, mul_comm]
      · simp [hqr]
    · simp only [List.map_cons, List.prod_cons]
      calc q * ((q+1) * (L.map (fun p => p+1)).prod)
          = q * ((1+q) * (L.map (fun p => p+1)).prod) := by rw [add_comm q 1]
        _ = 2^e * (q * L.prod) := by rw [hprod]; ring
  have hP : ∀ n, 0 < n → P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1 : n = 1
      · subst h1; exact P1
      by_cases hp : n.Prime
      · rcases hp.eq_two_or_odd' with h2 | ⟨t, ht⟩
        · subst h2; exact P2
        · apply Pq n hp (by have := hp.two_le; omega)
          have he : 1+n = 2*(t+1) := by omega
          rw [he]
          exact Pmul 2 (t+1) P2 (ih (t+1) (by have := hp.two_le; omega) (by omega))
      · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
        have he := Nat.mul_div_cancel' hd
        have hq := Nat.div_lt_self hn (show 1 < d by omega)
        have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
        rw [← he]
        exact Pmul d (n/d) (ih d hdn (by omega)) (ih (n/d) hq hpos)
  refine ⟨F, G, F2, ?_, Fq, G2, ?_, Gq, hP⟩
  · intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; exact Nat.zero_le _
    · obtain ⟨e, L, hL, he, _, hprod⟩ := hP n hn
      have hpos := prod_pos_of_prime L hL
      have hle := prod_le_prod_succ L
      rw [he]
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc n * L.prod ≤ n * (L.map (fun p => p+1)).prod := Nat.mul_le_mul_left n hle
        _ = 2^e * L.prod := hprod
  · intro r n hn
    obtain ⟨e, L, _, _, hGe, _⟩ := hP n hn
    rw [hGe r]
    exact Nat.two_pow_pos _
