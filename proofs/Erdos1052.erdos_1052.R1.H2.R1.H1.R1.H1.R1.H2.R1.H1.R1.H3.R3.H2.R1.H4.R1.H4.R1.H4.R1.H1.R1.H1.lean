import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
A finite abundancy search with bounds from the available odd prime factors.

The telescoping chain estimate and doubling enumeration follow the proof of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1.H4.R1.H1`.
-/

namespace OMA.Large127Search

open Finset

private def supplies : List ℕ := [127, 73, 71, 47, 31, 3, 3]

private def tokens (O : List ℕ) : Prop :=
  ∀ c ∈ O, c.Prime ∧ c ≠ 2

/-- The odd factors of the remaining product of successors come from the available
factors in `O` and the remaining primes in `S`. -/
private def state (O : List ℕ) (S : Finset ℕ) : Prop :=
  ∃ e : ℕ, (∏ r ∈ S, (r + 1)) ∣ 2 ^ e * O.prod * (∏ r ∈ S, r)

private theorem initial_tokens : tokens supplies := by
  intro c hc
  simp [supplies] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem initial_state (S : Finset ℕ)
    (hclosed : ∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S)
    (hsq : ∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hspecial : ∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hthree : (∑ r ∈ S, (r + 1).factorization 3) = 2)
    (hprime : ∀ r ∈ S, r.Prime) : state supplies S := by
  let A := ∏ r ∈ S, (r + 1)
  let B := ∏ r ∈ S, r
  have ha : A ≠ 0 := (Finset.prod_pos fun _ _ => Nat.succ_pos _).ne'
  have hb : B ≠ 0 := (Finset.prod_pos fun r hr => (hprime r hr).pos).ne'
  have hd : supplies.prod ≠ 0 := by decide
  let C := 2 ^ A.factorization 2 * supplies.prod * B
  have hc : C ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) hd) hb
  refine ⟨A.factorization 2, (Nat.factorization_prime_le_iff_dvd ha hc).mp ?_⟩
  intro l hl
  have hdiv : ∀ {k}, l ^ k ∣ C → k ≤ C.factorization l :=
    fun h => (hl.pow_dvd_iff_le_factorization hc).mp h
  by_cases h2 : l = 2
  · subst l
    exact hdiv ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  by_cases h3 : l = 3
  · subst l
    have hA3 : A.factorization 3 = 2 := by
      exact (Nat.factorization_prod_apply fun r _ => Nat.succ_ne_zero r).trans hthree
    rw [hA3]
    have hD3 : 3 ^ 2 ∣ supplies.prod := by decide
    exact hdiv (Dvd.dvd.mul_right (Dvd.dvd.mul_left hD3 _) _)
  by_cases hAl : l ∣ A
  · obtain ⟨r, hr, hrl⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hl) _).mp hAl
    have hspecialOr : l ∈ ({31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S := by
      rcases hclosed r hr l hl hrl with h | h
      · left
        simpa [h2, h3] using h
      · exact Or.inr h
    have H (hn : ¬ l ^ 2 ∣ A) (hy : l ∣ C) : A.factorization l ≤ C.factorization l := by
      have hA := mt (hl.pow_dvd_iff_le_factorization ha).mpr hn
      have hC := (hl.dvd_iff_one_le_factorization hc).mp hy
      omega
    rcases hspecialOr with h | h
    · have hDl : l ∣ supplies.prod := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
      exact H (hspecial l h).2 (Dvd.dvd.mul_right (Dvd.dvd.mul_left hDl _) _)
    · exact H (hsq l h) (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem id h) _)
  · simp [Nat.factorization_eq_zero_of_not_dvd hAl]

/-- Divide a list of prime factors into a selected product and its remaining factors. -/
private def partitions : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (partitions cs).flatMap fun (d, R) => [(d, c :: R), (c * d, R)]

private theorem partitions_complete {O : List ℕ} (ht : tokens O) {d : ℕ}
    (hd : d ∣ O.prod) :
    ∃ A R : List ℕ, (d, R) ∈ partitions O ∧ O.Perm (A ++ R) ∧ A.prod = d := by
  induction O generalizing d with
  | nil =>
    have : d = 1 := Nat.dvd_one.mp hd
    subst d
    exact ⟨[], [], by simp [partitions], List.Perm.refl _, rfl⟩
  | cons c cs ih =>
    have hprime := (ht c (by simp)).1
    have hcs : tokens cs := fun r hr => ht r (List.mem_cons_of_mem _ hr)
    change d ∣ c * cs.prod at hd
    by_cases hcd : c ∣ d
    · obtain ⟨k, rfl⟩ := hcd
      have hk := (Nat.mul_dvd_mul_iff_left hprime.pos).mp hd
      obtain ⟨A, R, hm, hp, he⟩ := ih hcs hk
      refine ⟨c :: A, R, ?_, hp.cons c, by simp [he]⟩
      exact List.mem_flatMap.mpr ⟨(k, R), hm, by simp⟩
    · have hc := (hprime.coprime_iff_not_dvd.mpr hcd).symm
      obtain ⟨A, R, hm, hp, he⟩ := ih hcs (hc.dvd_mul_left.mp hd)
      refine ⟨A, c :: R, ?_, (hp.cons c).trans List.perm_middle.symm, he⟩
      exact List.mem_flatMap.mpr ⟨(d, R), hm, by simp⟩

private theorem even_succ_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    2 ∣ p + 1 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two h2
  omega

private theorem twice_dvd_le {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  apply Nat.le_of_dvd (Nat.succ_pos _)
  exact ((Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)).mul_dvd_of_dvd_of_dvd
    (even_succ_of_prime hp hp2) hd

private theorem next_state {S : Finset ℕ} {O : List ℕ} (ht : tokens O) (hst : state O S)
    (hprime : ∀ r ∈ S, r.Prime) {p : ℕ} (hp : p ∈ S) (hp2 : p ≠ 2)
    (hleast : ∀ r ∈ S, p ≤ r) :
    ∃ (k d : ℕ) (A R : List ℕ), 0 < k ∧ p + 1 = 2 ^ k * d ∧
      (d, R) ∈ partitions O ∧ O.Perm (A ++ R) ∧ A.prod = d ∧
      tokens (p :: R) ∧ state (p :: R) (S.erase p) := by
  obtain ⟨k, d, hodd, hshape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  have heven := even_succ_of_prime (hprime p hp) hp2
  change p + 1 = 2 ^ k * d at hshape
  have hdpos : 0 < d := by obtain ⟨j, hj⟩ := hodd; omega
  have hd2 : ¬ 2 ∣ d := by obtain ⟨j, hj⟩ := hodd; omega
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hshape
    exact hd2 (hshape ▸ heven)
  have hd : d ∣ p + 1 := by rw [hshape]; exact dvd_mul_left _ _
  have cop2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hd2).symm
  have copr (r : ℕ) (hr : r ∈ S) : d.Coprime r := by
    apply Nat.Coprime.symm
    apply (hprime r hr).coprime_iff_not_dvd.mpr
    intro hrd
    have hr2 : r ≠ 2 := by
      intro h
      exact hd2 (h ▸ hrd)
    have := twice_dvd_le (hprime p hp) hp2 (hprime r hr) hr2 (hrd.trans hd)
    have := hleast r hr
    have := (hprime p hp).two_le
    omega
  obtain ⟨e, he⟩ := hst
  have hD : d ∣ O.prod := by
    have h := hd.trans ((Finset.dvd_prod_of_mem (fun r => r + 1) hp).trans he)
    exact (cop2.pow_right e).dvd_mul_left.mp ((Nat.Coprime.prod_right copr).dvd_mul_right.mp h)
  obtain ⟨A, R, hm, hperm, hprod⟩ := partitions_complete ht hD
  have hO : O.prod = d * R.prod := by rw [hperm.prod_eq, List.prod_append, hprod]
  refine ⟨k, d, A, R, hk, hshape, hm, hperm, hprod, ?_, e, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with heq | hr
    · subst r
      exact ⟨hprime p hp, hp2⟩
    · exact ht r (hperm.mem_iff.mpr (List.mem_append_right A hr))
  · rw [← Finset.mul_prod_erase S (fun r => r + 1) hp,
      ← Finset.mul_prod_erase S (fun r => r) hp, hO] at he
    have hcancel := (Nat.mul_dvd_mul_right hd (∏ r ∈ S.erase p, (r + 1))).trans he
    apply (Nat.mul_dvd_mul_iff_left hdpos).mp
    simpa only [List.prod_cons, mul_left_comm, mul_assoc, mul_comm] using hcancel

private def alpha (p : ℕ) : ℚ := ((p : ℚ) + 1) / p

private def beta (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def pureCap (G : ℕ) : ℚ := (G : ℚ) / ((G : ℚ) - 4)

private def mass (S : Finset ℕ) : ℚ := ∏ p ∈ S, alpha p

private def credits (M : ℕ) (O : List ℕ) : ℚ :=
  (O.map fun c => beta (max M (2 * c - 1))).prod

private theorem alpha_nonneg (p : ℕ) : 0 ≤ alpha p := by
  unfold alpha
  positivity

private theorem one_le_alpha {p : ℕ} (hp : 0 < p) : 1 ≤ alpha p := by
  unfold alpha
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  apply (le_div_iff₀ hp').mpr
  linarith

private theorem one_le_mass {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) : 1 ≤ mass S :=
  Finset.one_le_prod fun p h => one_le_alpha (hp p h).pos

private theorem beta_form {p : ℕ} (hp : 2 ≤ p) :
    beta p = 1 + 2 / ((p : ℚ) - 1) := by
  unfold beta
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  field_simp [show (p : ℚ) - 1 ≠ 0 by linarith]
  ring

private theorem beta_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    beta q ≤ beta p := by
  rw [beta_form hp, beta_form (hp.trans hpq)]
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  exact add_le_add (le_refl (1 : ℚ)) (div_le_div_of_nonneg_left (by norm_num)
    (show (0 : ℚ) < (p : ℚ) - 1 by linarith) (by linarith))

private theorem one_le_beta {p : ℕ} (hp : 2 ≤ p) : 1 ≤ beta p := by
  rw [beta_form hp]
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))

private theorem credit_bounds {M : ℕ} (hM : 2 ≤ M) (O : List ℕ) :
    1 ≤ credits M O ∧ credits M O ≤ beta M ^ O.length := by
  induction O with
  | nil => simp [credits]
  | cons c cs ih =>
    have h := one_le_beta (hM.trans (le_max_left M (2 * c - 1)))
    have hh := beta_antitone hM (le_max_left M (2 * c - 1))
    simp only [credits, List.map_cons, List.prod_cons]
    change 1 ≤ beta (max M (2 * c - 1)) * credits M cs ∧
      beta (max M (2 * c - 1)) * credits M cs ≤ beta M ^ (cs.length + 1)
    rw [pow_succ']
    exact ⟨one_le_mul_of_one_le_of_one_le h ih.1,
      mul_le_mul hh ih.2 (zero_le_one.trans ih.1) (zero_le_one.trans (one_le_beta hM))⟩

private theorem pureCap_form {G : ℕ} (hG : 5 ≤ G) :
    pureCap G = 1 + 4 / ((G : ℚ) - 4) := by
  unfold pureCap
  have hG' : (5 : ℚ) ≤ G := by exact_mod_cast hG
  field_simp [show (G : ℚ) - 4 ≠ 0 by linarith]
  ring

private theorem pureCap_antitone {G H : ℕ} (hG : 5 ≤ G) (hGH : G ≤ H) :
    pureCap H ≤ pureCap G := by
  rw [pureCap_form hG, pureCap_form (hG.trans hGH)]
  have hG' : (5 : ℚ) ≤ G := by exact_mod_cast hG
  have hGH' : (G : ℚ) ≤ H := by exact_mod_cast hGH
  exact add_le_add (le_refl (1 : ℚ)) (div_le_div_of_nonneg_left (by norm_num)
    (show (0 : ℚ) < (G : ℚ) - 4 by linarith) (by linarith))

private theorem one_le_pureCap {G : ℕ} (hG : 5 ≤ G) : 1 ≤ pureCap G := by
  rw [pureCap_form hG]
  have hG' : (5 : ℚ) ≤ G := by exact_mod_cast hG
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) (by linarith))

/-- If an odd prime `q` uses `p` as a factor of `q + 1`, then `q ≥ 2 * p - 1`.
At that lower bound the two abundancy factors telescope. -/
private theorem beta_step {p : ℕ} (hp : 2 ≤ p) :
    alpha p * beta (2 * p - 1) = beta p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  unfold alpha beta
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * p)]
  push_cast
  change (((p : ℚ) + 1) / p) * ((2 * (p : ℚ) - 1 + 1) / (2 * (p : ℚ) - 1 - 1)) =
    ((p : ℚ) + 1) / ((p : ℚ) - 1)
  rw [show 2 * (p : ℚ) - 1 - 1 = 2 * ((p : ℚ) - 1) by ring]
  field_simp [show (p : ℚ) - 1 ≠ 0 by linarith, show (p : ℚ) ≠ 0 by linarith]
  ring

/-- After selecting a prime `p` with `p + 1` a power of two, the next such power
is at least `2 * (p + 1)`. The geometric bound absorbs the factor `beta p`. -/
private theorem pureCap_step {p G : ℕ} (hG : 5 ≤ G) (hp : G ≤ p + 1) :
    beta p * pureCap (2 * (p + 1)) ≤ pureCap G := by
  apply le_trans _ (pureCap_antitone hG hp)
  have hp' : (4 : ℚ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  unfold beta pureCap
  push_cast
  have h1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < 2 * ((p : ℚ) + 1) - 4 := by linarith
  have h3 : (0 : ℚ) < (p : ℚ) + 1 - 4 := by linarith
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos h1 h2) h3).mpr
  nlinarith

/-- Each chain contributes at most one factor of `credits` when it starts from an
available odd factor. Chains beginning at primes of the form `2 ^ k - 1`
contribute through the geometric bound `pureCap`. -/
private theorem mass_le_credits (S : Finset ℕ) (O : List ℕ) (M G : ℕ)
    (hM : 3 ≤ M) (hG : 5 ≤ G) (hmin : ∀ p ∈ S, M ≤ p)
    (hprime : ∀ p ∈ S, p.Prime) (ht : tokens O) (hst : state O S)
    (hpure : ∀ p ∈ S, (∃ k : ℕ, p + 1 = 2 ^ k) → G ≤ p + 1) :
    mass S ≤ pureCap G * credits M O := by
  induction S using Finset.strongInductionOn generalizing O G with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let p := S.min' h
      have hp : p ∈ S := S.min'_mem h
      have hl := hmin p hp
      have h2 : 2 ≤ M := by omega
      obtain ⟨k, d, A, R, _, hshape, _, hperm, hprod, hnt, hns⟩ :=
        next_state ht hst hprime hp (by omega) (fun r hr => S.min'_le r hr)
      have herase : S.erase p ⊂ S := Finset.erase_ssubset hp
      have hmin' (q : ℕ) (hq : q ∈ S.erase p) := hmin q (mem_of_mem_erase hq)
      have hprime' (q : ℕ) (hq : q ∈ S.erase p) := hprime q (mem_of_mem_erase hq)
      have hmass : mass S = alpha p * mass (S.erase p) :=
        (Finset.mul_prod_erase S alpha hp).symm
      have hcr : credits M O = credits M A * credits M R := by
        unfold credits
        rw [(hperm.map _).prod_eq, List.map_append, List.prod_append]
      have hcr' : credits M (p :: R) = beta (2 * p - 1) * credits M R := by
        have hle : M ≤ 2 * p - 1 := by omega
        simp [credits, max_eq_right hle]
      have finish {G' : ℕ} (hG' : 5 ≤ G')
          (hpure' : ∀ q ∈ S.erase p, (∃ j : ℕ, q + 1 = 2 ^ j) → G' ≤ q + 1)
          (hpay : beta p * pureCap G' ≤ pureCap G * credits M A) :
          mass S ≤ pureCap G * credits M O := by
        have hrec := ih (S.erase p) herase (p :: R) G' hG' hmin' hprime' hnt hns hpure'
        calc
          mass S = alpha p * mass (S.erase p) := hmass
          _ ≤ alpha p * (pureCap G' * credits M (p :: R)) :=
            mul_le_mul_of_nonneg_left hrec (alpha_nonneg p)
          _ = (beta p * pureCap G') * credits M R := by
            rw [hcr', ← beta_step (by omega : 2 ≤ p)]
            ring
          _ ≤ (pureCap G * credits M A) * credits M R :=
            mul_le_mul_of_nonneg_right hpay (zero_le_one.trans (credit_bounds h2 R).1)
          _ = pureCap G * credits M O := by rw [hcr, mul_assoc]
      cases A with
      | nil =>
        have he : p + 1 = 2 ^ k := by simpa [← hprod] using hshape
        apply finish (G' := 2 * (p + 1)) (by omega)
        · intro q hq hqpow
          obtain ⟨j, hj⟩ := hqpow
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hq
          have hpq : p ≤ q := S.min'_le q hm
          have hkj : k < j := by
            by_contra! h
            have := Nat.pow_le_pow_right (by decide : 0 < 2) h
            omega
          have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show k + 1 ≤ j by omega)
          rw [pow_succ, ← he, ← hj] at hh
          omega
        · simpa [credits] using pureCap_step hG (hpure p hp ⟨k, he⟩)
      | cons c cs =>
        apply finish hG (fun q hq => hpure q (mem_of_mem_erase hq))
        have hc := ht c (hperm.mem_iff.mpr (by simp))
        have hd : c ∣ p + 1 := by
          rw [hshape, ← hprod, List.prod_cons]
          exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
        have hle := twice_dvd_le (hprime p hp) (by omega) hc.1 hc.2 hd
        have hbeta := beta_antitone (p := max M (2 * c - 1)) (q := p)
          (h2.trans (le_max_left _ _)) (max_le hl (by omega))
        have hpay : beta p ≤ credits M (c :: cs) := by
          exact hbeta.trans (le_mul_of_one_le_right
            (zero_le_one.trans (one_le_beta (h2.trans (le_max_left _ _))))
            (credit_bounds h2 cs).1)
        simpa [mul_comm] using
          mul_le_mul_of_nonneg_right hpay (zero_le_one.trans (one_le_pureCap hG))
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [he, mass, Finset.prod_empty]
      exact one_le_mul_of_one_le_of_one_le (one_le_pureCap hG) (credit_bounds (by omega) O).1

private theorem pure_prime_floor {q : ℕ} (hq : 128 ≤ q) (hprime : q.Prime)
    {k : ℕ} (hk : q + 1 = 2 ^ k) : 8192 ≤ q + 1 := by
  have h₁ : 8 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 7 by omega)
    norm_num at this
    omega
  by_cases h₂ : 13 ≤ k
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) h₂
    norm_num at this
    omega
  have h₃ : k ≤ 12 := by omega
  interval_cases k <;> norm_num at hk <;>
    (have hq' : q = _ := Nat.succ.inj hk
     subst q
     norm_num at hprime)

private def base (M : ℕ) : ℕ := max 8192 (M + 1)

private theorem mass_cap {S : Finset ℕ} {O : List ℕ} {M : ℕ}
    (hM : 128 ≤ M) (hmin : ∀ p ∈ S, M ≤ p)
    (hprime : ∀ p ∈ S, p.Prime) (ht : tokens O) (hst : state O S) :
    mass S ≤ pureCap (base M) * beta M ^ O.length := by
  have hG : 5 ≤ base M := (by decide : 5 ≤ 8192).trans (le_max_left _ _)
  have h := mass_le_credits S O M (base M) (by omega) hG hmin hprime ht hst (by
    intro p hp hex
    obtain ⟨k, hk⟩ := hex
    exact max_le (pure_prime_floor (hM.trans (hmin p hp)) (hprime p hp) hk)
      (Nat.succ_le_succ (hmin p hp)))
  exact h.trans (mul_le_mul_of_nonneg_left (credit_bounds (by omega) O).2
    (zero_le_one.trans (one_le_pureCap hG)))

private def lower : ℚ := 100876566552 / 100000000000

private def upper : ℚ := 257 * 8631514233 / 2 ^ 41

private def allowedMinima : Finset ℕ := {191, 281, 283}

private def excluded : Finset ℕ := {257, 331, 661}

private def eligible (p : ℕ) : Prop :=
  p.Prime ∧ p ∉ excluded ∧ (127 ∣ p + 1 → 30000 ≤ p)

private def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private theorem trialDivisors_bounds :
    ∀ c ∈ trialDivisors, 1 < c ∧ c < 128 := by decide

private def keepCandidate (first : Bool) (lo p : ℕ) : Bool :=
  decide (lo ≤ p ∧ p ∉ excluded ∧ (127 ∣ p + 1 → 30000 ≤ p) ∧
    (first = true → p ∉ allowedMinima)) &&
    trialDivisors.all (fun c => p % c != 0)

private theorem keep_of_prime {first : Bool} {lo p : ℕ} (hlo : lo ≤ p)
    (h128 : 128 ≤ lo) (hp : eligible p) (hfirst : first = true → p ∉ allowedMinima) :
    keepCandidate first lo p = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hlo, hp.2.1, hp.2.2, hfirst⟩, ?_⟩
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨h1, h2⟩ := trialDivisors_bounds c hc
  apply bne_iff_ne.mpr
  intro h
  rcases (Nat.dvd_prime hp.1).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

/-- List the multiples obtained by repeatedly doubling the even part of a candidate. -/
private def evenMultiples (limit : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n =>
    if n ≤ limit then n :: evenMultiples limit fuel (n + n) else []

private theorem evenMultiples_complete {limit fuel n k : ℕ} (hk : k < fuel)
    (hn : n * 2 ^ k ≤ limit) : n * 2 ^ k ∈ evenMultiples limit fuel n := by
  induction fuel generalizing n k with
  | zero => omega
  | succ fuel ih =>
    have hle : n ≤ limit := by
      have h := Nat.mul_le_mul_left n (Nat.one_le_pow k 2 (by decide))
      simpa using h.trans hn
    rw [evenMultiples, if_pos hle]
    cases k with
    | zero => simp
    | succ k =>
      have he : n * 2 ^ (k + 1) = (n + n) * 2 ^ k := by rw [pow_succ]; ring
      rw [he] at hn ⊢
      exact List.mem_cons_of_mem _ (ih (by omega) hn)

private def branches (first : Bool) (lo M : ℕ) (O : List ℕ) : List (ℕ × List ℕ) :=
  (partitions O).flatMap fun (d, R) =>
    ((evenMultiples M 16 (2 * d)).filter fun z => keepCandidate first lo (z - 1)).map
      fun z => (z - 1, R)

private theorem branches_complete {first : Bool} {lo M p k d : ℕ} {O R : List ℕ}
    (hk : 0 < k) (hm : p < M) (hlimit : M ≤ 65536)
    (hs : p + 1 = 2 ^ k * d) (hpart : (d, R) ∈ partitions O)
    (hkeep : keepCandidate first lo p = true) :
    (p, R) ∈ branches first lo M O := by
  have hdvd : 2 ^ k ∣ p + 1 := ⟨d, hs⟩
  have hpow := Nat.le_of_dvd (Nat.succ_pos p) hdvd
  have hk' : k ≤ 16 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 17 ≤ k by omega)
    norm_num at this
    omega
  have he : (2 * d) * 2 ^ (k - 1) = p + 1 := by
    rw [hs, show k = (k - 1) + 1 by omega, pow_succ]
    have hn : (k - 1 + 1 - 1) = k - 1 := by omega
    rw [hn]
    ring
  apply List.mem_flatMap.mpr
  refine ⟨(d, R), hpart, List.mem_map.mpr ⟨p + 1, List.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩⟩
  · rw [← he]
    exact evenMultiples_complete (by omega) (by omega)
  · simpa using hkeep

private def cutoffs : List ℕ :=
  [256, 384, 512, 768, 1024, 1280, 1536, 1792, 2048, 2560, 3072, 4096, 5120, 6144, 8192,
    10240, 12288, 16384, 24576, 32768, 49152, 65536]

private def cutoffTest (a : ℚ) (count M : ℕ) : Bool :=
  decide (128 ≤ M ∧ M ≤ 65536 ∧ a * (pureCap (base M) * beta M ^ count) < lower)

/-- Every branch keeps the remaining factors and adds the selected prime as a new factor.
The search closes when the prefix exceeds the upper endpoint or every possible next prime
has been checked using the upper bound for the tail. -/
private def certify : ℕ → Bool → ℕ → List ℕ → ℚ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, first, lo, O, a =>
    if upper ≤ a then true
    else
      match cutoffs.find? (cutoffTest a O.length) with
      | none => false
      | some M =>
        (branches first lo M O).all fun (p, R) =>
          certify fuel false (p + 1) (p :: R) (a * alpha p)

private theorem certify_sound (fuel : ℕ) {first : Bool} {lo : ℕ} {S : Finset ℕ}
    {O : List ℕ} {a : ℚ} (hcert : certify fuel first lo O a = true) (hlo : 128 ≤ lo)
    (hel : ∀ p ∈ S, lo ≤ p ∧ eligible p) (ht : tokens O) (hst : state O S)
    (ha : 0 < a) (hlower : lower ≤ a * mass S) (hupper : a * mass S < upper)
    (hfirst : first = true → ∀ p ∈ S, (∀ r ∈ S, p ≤ r) → p ∉ allowedMinima) :
    False := by
  induction fuel generalizing first lo S O a with
  | zero => simp [certify] at hcert
  | succ fuel ih =>
    have hprime (p : ℕ) (hp : p ∈ S) : p.Prime := (hel p hp).2.1
    by_cases h : upper ≤ a
    · have hle : a ≤ a * mass S := by
        simpa using mul_le_mul_of_nonneg_left (one_le_mass hprime) ha.le
      exact (not_lt_of_ge (h.trans hle)) hupper
    cases hf : cutoffs.find? (cutoffTest a O.length) with
    | none => simp [certify, h, hf] at hcert
    | some M =>
      have htest := List.find?_some hf
      obtain ⟨hM, hlimit, hcut⟩ :
          128 ≤ M ∧ M ≤ 65536 ∧ a * (pureCap (base M) * beta M ^ O.length) < lower :=
        of_decide_eq_true htest
      have hexclude (hmin : ∀ p ∈ S, M ≤ p) : False :=
        (not_lt_of_ge (hlower.trans (mul_le_mul_of_nonneg_left
          (mass_cap hM hmin hprime ht hst) ha.le))) hcut
      have hne : S.Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty] at hn
        exact hexclude (by simp [hn])
      let p := S.min' hne
      have hp : p ∈ S := S.min'_mem hne
      have hleast (r : ℕ) (hr : r ∈ S) : p ≤ r := S.min'_le r hr
      have hpm : p < M := by
        by_contra! hle
        exact hexclude (fun r hr => hle.trans (hleast r hr))
      have hpLo := (hel p hp).1
      obtain ⟨k, d, A, R, hk, hs, hpart, _, _, ht', hst'⟩ :=
        next_state ht hst hprime hp (by omega) hleast
      have hkeep := keep_of_prime hpLo hlo (hel p hp).2 (fun hf' => hfirst hf' p hp hleast)
      have hbr := branches_complete hk hpm hlimit hs hpart hkeep
      have hAll : (branches first lo M O).all (fun (p, R) =>
          certify fuel false (p + 1) (p :: R) (a * alpha p)) = true := by
        simpa [certify, h, hf] using hcert
      have hnew := List.all_eq_true.mp hAll (p, R) hbr
      have hpos : 0 < alpha p := zero_lt_one.trans_le (one_le_alpha (hprime p hp).pos)
      have hmass : (a * alpha p) * mass (S.erase p) = a * mass S := by
        rw [mul_assoc]
        exact congrArg (a * ·) (Finset.mul_prod_erase S alpha hp)
      apply ih hnew (by omega) _ ht' hst' (mul_pos ha hpos)
        (hmass ▸ hlower) (hmass ▸ hupper) (by simp)
      intro r hr
      obtain ⟨hne', hr'⟩ := Finset.mem_erase.mp hr
      have := hleast r hr'
      exact ⟨by omega, (hel r hr').2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem initial_certificate : certify 16 true 128 supplies 1 = true := by
  decide +kernel

private theorem supplier_bound {S : Finset ℕ}
    (hs : ¬ 127 ^ 2 ∣ ∏ r ∈ S, (r + 1))
    (hq : ∃ q ∈ S, 127 ∣ q + 1 ∧ 30000 ≤ q) :
    ∀ p ∈ S, 127 ∣ p + 1 → 30000 ≤ p := by
  obtain ⟨q, hqS, hqd, hqL⟩ := hq
  intro p hp hpd
  have he : p = q := by
    by_contra hne
    have hm : q ∈ S.erase p := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hqS⟩
    apply hs
    rw [← Finset.mul_prod_erase S (fun r => r + 1) hp, pow_two]
    exact Nat.mul_dvd_mul hpd (hqd.trans (Finset.dvd_prod_of_mem (fun r => r + 1) hm))
  exact he ▸ hqL

private theorem window_as_mass {S : Finset ℕ} (hprime : ∀ r ∈ S, r.Prime)
    (hlo : 257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤
      2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1))
    (hhi : 2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r)) :
    lower ≤ mass S ∧ mass S < upper := by
  let A := ∏ r ∈ S, (r + 1)
  let B := ∏ r ∈ S, r
  have hb : (0 : ℚ) < B := by exact_mod_cast Finset.prod_pos fun r hr => (hprime r hr).pos
  have hm : mass S = (A : ℚ) / (B : ℚ) := by
    simp only [mass, alpha, Finset.prod_div_distrib, A, B,
      Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [hm]
  constructor
  · have hlo' : (257 * 8631514233 : ℚ) * (B : ℚ) * 2 ^ 424 ≤
        2 ^ 41 * (A : ℚ) * (2 ^ 424 + 1) := by exact_mod_cast hlo
    calc
      lower ≤ ((257 * 8631514233 : ℚ) * 2 ^ 424) / (2 ^ 41 * (2 ^ 424 + 1)) := by
        decide +kernel
      _ ≤ (A : ℚ) / (B : ℚ) := by
        apply (div_le_div_iff₀ (by positivity) hb).mpr
        simpa only [mul_assoc, mul_comm, mul_left_comm] using hlo'
  · have hhi' : (2 : ℚ) ^ 41 * (A : ℚ) < 257 * 8631514233 * (B : ℚ) := by
      exact_mod_cast hhi
    unfold upper
    apply (div_lt_div_iff₀ hb (by positivity)).mpr
    rwa [mul_comm (A : ℚ)]

end OMA.Large127Search

open OMA.Large127Search in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro S hS hclosed hsq hspecial hthree hq hlo hhi
  have hprime (r : ℕ) (hr : r ∈ S) := (hS r hr).2.1
  have hsup := supplier_bound (hspecial 127 (by simp)).2 hq
  have hel (r : ℕ) (hr : r ∈ S) : 128 ≤ r ∧ eligible r :=
    ⟨(hS r hr).1, hprime r hr, (hS r hr).2.2, hsup r hr⟩
  have hst := initial_state S hclosed hsq hspecial hthree hprime
  obtain ⟨hl, hh⟩ := window_as_mass hprime hlo hhi
  by_contra h
  exact certify_sound 16 initial_certificate (by decide) hel initial_tokens hst zero_lt_one
    (by simpa using hl) (by simpa using hh)
    (fun _ m hm hleast hgood => h ⟨m, hm, hgood, hleast⟩)
