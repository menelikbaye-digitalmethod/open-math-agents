import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Finite.Basic

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2

open Finset

/-- Count only jumps of ratio at least eight on paths of primes congruent to one modulo three.
Ordinary doubling steps are allowed to stay at the same level. -/
def H1 : Prop := ∀ d k : ℕ, (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
  ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
    2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) → ∃ b : ℕ, ∀ (a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
  ∃ c : ℕ → ℕ, (∀ p ∈ T, p % 3 = 1 → c p ≤ b) ∧
    ∀ p ∈ T, p % 3 = 1 → ∀ q ∈ T, q % 3 = 1 → q ∣ p+1 →
      c q + (if 8*q ≤ p+1 then 1 else 0) ≤ c p

/-- Bound the length of a string of consecutive primes of the form 2^i*(x-1)+1 in T.
The mod-five sieve and the Fermat obstruction exclude all other long strings. -/
def H2 : Prop := ∀ d k : ℕ, (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
  ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
    2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) → ∃ b : ℕ, ∀ (a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
  ∀ x n : ℕ, 1 < x → x % 5 = 1 → n < x-1 →
    (∀ i ≤ n, 2^i*(x-1)+1 ∈ T ∧ (2^i*(x-1)+1)%3 = 1) → n ≤ b

theorem shifted_valuation {a d e l : ℕ} {T : Finset ℕ}
    (hd : d ≠ 0) (hl : l.Prime) (hl2 : l ≠ 2)
    (hT : ∀ p ∈ T, p.Prime)
    (eqn : (2^a+1) * (∏ p ∈ T, (1+p)) = 2^e*d*(∏ p ∈ T, p)) :
    ∑ p ∈ T, (1+p).factorization l ≤ d.factorization l + (if l ∈ T then 1 else 0) := by
  classical
  have hn : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hT p hp).ne_zero
  have hs (p : ℕ) (_ : p ∈ T) : 1+p ≠ 0 := by omega
  have hdiv : (∏ p ∈ T, (1+p)) ∣ 2^e*d*(∏ p ∈ T, p) := eqn ▸ dvd_mul_left _ _
  have hv := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hs) (by positivity)).mpr hdiv l
  have h2 : (2^e).factorization l = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h =>
    hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h)))
  have hprod : (∏ p ∈ T, p).factorization l = if l ∈ T then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hT p hp).ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl (fun p hp => by rw [(hT p hp).factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' T l _
  rw [Nat.factorization_prod_apply hs, Nat.factorization_mul (by positivity) hn,
    Nat.factorization_mul (by positivity) hd, Finsupp.add_apply, Finsupp.add_apply,
    hprod, h2, zero_add] at hv
  exact hv

theorem exceptional_count {a d e : ℕ} {T : Finset ℕ}
    (hd : d ≠ 0) (hT : ∀ p ∈ T, p.Prime)
    (eqn : (2^a+1) * (∏ p ∈ T, (1+p)) = 2^e*d*(∏ p ∈ T, p)) :
    (T.filter fun p => p % 3 ≠ 1).card ≤ d.factorization 3 + 2 := by
  classical
  have hv := shifted_valuation hd (by decide : Nat.Prime 3) (by decide) hT eqn
  have aux (p : ℕ) (hp : p ∈ T) :
      (if p % 3 ≠ 1 then 1 else 0) ≤ (if p = 3 then 1 else 0) + (1+p).factorization 3 := by
    split_ifs with h ha ha
    · omega
    · have hz : ¬ 3 ∣ p := fun h => ha (((Nat.prime_dvd_prime_iff_eq (by decide) (hT p hp)).mp h).symm)
      have he : 3 ∣ 1 + p := by omega
      have := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega : 1 + p ≠ 0) he
      omega
    all_goals omega
  have hc := Finset.sum_le_sum aux
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T 3] at hc
  simp only [Finset.sum_boole, Nat.cast_id] at hc
  split_ifs at hv hc <;> omega

lemma liftRank (T E : Finset ℕ) (h b : ℕ) (hE : E.card ≤ b)
    (edge : ℕ → ℕ → Prop) (hdec : ∀ p ∈ T, ∀ q ∈ T, edge p q → q < p)
    (r : ℕ → ℕ) (hb : ∀ p ∈ T, p ∉ E → r p ≤ h)
    (hr : ∀ p ∈ T, p ∉ E → ∀ q ∈ T, q ∉ E → edge p q → r q < r p) :
    ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ (h + 2) * b + (h + 1)) ∧
      ∀ p ∈ T, ∀ q ∈ T, edge p q → rank q < rank p := by
  classical
  let below (p : ℕ) := E.filter (fun s => s ≤ p)
  let off (p : ℕ) := if p ∈ E then 0 else r p + 1
  have ho (p : ℕ) (hp : p ∈ T) : off p ≤ h + 1 := by
    by_cases he : p ∈ E
    · simp [off, he]
    · simpa [off, he] using hb p hp he
  refine ⟨fun p => (h + 2) * (below p).card + off p, ?_, ?_⟩
  · intro p hp
    have hs : (below p).card ≤ b :=
      (Finset.card_le_card (Finset.filter_subset _ E)).trans hE
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hs) (ho p hp)
  · intro p hp q hq he
    have hlt := hdec p hp q hq he
    have hs : below q ⊆ below p := by
      intro i hi
      simp only [below, Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans hlt.le⟩
    have hmono := Nat.mul_le_mul_left (h + 2) (Finset.card_le_card hs)
    by_cases hpc : p ∈ E
    · have hnot : ¬ below p ⊆ below q := by
        intro hang
        have hmp : p ∈ below p := Finset.mem_filter.mpr ⟨hpc, le_rfl⟩
        exact (Nat.not_le_of_lt hlt) (Finset.mem_filter.mp (hang hmp)).2
      have hcard := Finset.card_lt_card (show below q ⊂ below p from ⟨hs, hnot⟩)
      have hle := Nat.mul_le_mul_left (h + 2) hcard
      rw [Nat.mul_succ] at hle
      have hof := ho q hq
      change (h + 2) * (below q).card + off q < (h + 2) * (below p).card + off p
      omega
    · apply Nat.add_lt_add_of_le_of_lt hmono
      by_cases hqc : q ∈ E
      · simp [off, hpc, hqc]
      · simpa [off, hpc, hqc] using hr p hp hpc q hq hqc he

lemma descendingPrimeEdge (p q : ℕ) (hpp : p.Prime) (hp2 : p ≠ 2)
    (hqp : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p + 1) : q < p := by
  have hlo := Nat.le_of_dvd (Nat.succ_pos _) hd
  have hp := hpp.odd_of_ne_two hp2
  have hq := hqp.odd_of_ne_two hq2
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  have hne : q ≠ p := by
    intro heq
    rw [heq] at hd
    have h1 : p ∣ 1 := by simpa using (Nat.dvd_sub hd (dvd_refl p))
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hpp.two_le
    omega
  omega

lemma liftModThreeRank (T : Finset ℕ) (h b : ℕ)
    (hE : (T.filter (fun p => p % 3 ≠ 1)).card ≤ b)
    (hp : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (r : ℕ → ℕ) (hb : ∀ p ∈ T, p % 3 = 1 → r p ≤ h)
    (hr : ∀ p ∈ T, p % 3 = 1 → ∀ q ∈ T, q % 3 = 1 → q ∣ p + 1 → r q < r p) :
    ∃ rank : ℕ → ℕ, (∀ p ∈ T, rank p ≤ (h + 2) * b + (h + 1)) ∧
      ∀ p ∈ T, ∀ q ∈ T, q ∣ p + 1 → rank q < rank p := by
  refine liftRank T _ h b hE (fun p q => q ∣ p + 1) ?_ r ?_ ?_
  · intro p hp' q hq' hd
    exact descendingPrimeEdge p q (hp p hp').1 (hp p hp').2 (hp q hq').1 (hp q hq').2 hd
  · intro p hp' he
    exact hb p hp' (by simpa [hp'] using he)
  · intro p hp' he q hq' hf hd
    exact hr p hp' (by simpa [hp'] using he) q hq' (by simpa [hq'] using hf) hd

lemma rank_exact_doublings {T : Finset ℕ} {h : ℕ}
    (hpT : ∀ p ∈ T, p.Prime)
    (hbound : ∀ x n : ℕ, 1 < x →
      (∀ i ≤ n, 2^i*(x-1)+1 ∈ T ∧ (2^i*(x-1)+1)%3 = 1) → n ≤ h) :
    ∃ f : ℕ → ℕ, (∀ p, f p ≤ h) ∧
      ∀ p ∈ T, p%3 = 1 → ∀ q ∈ T, q%3 = 1 → p+1 = 2*q → f q < f p := by
  classical
  let run (p n : ℕ) : Prop := ∃ x : ℕ, 1 < x ∧
    (∀ i ≤ n, 2^i*(x-1)+1 ∈ T ∧ (2^i*(x-1)+1)%3 = 1) ∧ p = 2^n*(x-1)+1
  let f (p : ℕ) := Nat.findGreatest (run p) h
  refine ⟨f, fun p => Nat.findGreatest_le h, ?_⟩
  intro p hp hpg q hq hqg edge
  have qpos := (hpT q hq).one_lt
  have h0 : run q 0 := by
    refine ⟨q, qpos, ?_, ?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ q)] using And.intro hq hqg
    · simp [Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hs : run q (f q) := Nat.findGreatest_spec (Nat.zero_le h) h0
  obtain ⟨x, hx, seq, htop⟩ := hs
  have htop' : p = 2^(f q+1)*(x-1)+1 := by
    rw [pow_succ, mul_right_comm (2 ^ f q) 2 (x - 1)]
    omega
  have seq' (i : ℕ) (hi : i ≤ f q + 1) :
      2^i*(x-1)+1 ∈ T ∧ (2^i*(x-1)+1)%3 = 1 := by
    rcases Nat.lt_or_eq_of_le hi with hlt | rfl
    · exact seq i (by omega)
    · rw [← htop']
      exact ⟨hp, hpg⟩
  have step : run p (f q + 1) := ⟨x, hx, seq', htop'⟩
  exact Nat.le_findGreatest (hbound x _ hx seq') step

lemma combine_edge_ranks {T : Finset ℕ} {m n : ℕ} {c f : ℕ → ℕ}
    (hc : ∀ p ∈ T, p%3 = 1 → c p ≤ m)
    (hf : ∀ p, f p ≤ n)
    (hedge : ∀ p ∈ T, p%3 = 1 → ∀ q ∈ T, q%3 = 1 → q ∣ p+1 →
      c q + (if p+1 = 2*q then 0 else 1) ≤ c p)
    (hex : ∀ p ∈ T, p%3 = 1 → ∀ q ∈ T, q%3 = 1 → p+1 = 2*q → f q < f p) :
    ∃ r : ℕ → ℕ, (∀ p ∈ T, p%3 = 1 → r p ≤ (n+1)*m+n) ∧
      ∀ p ∈ T, p%3 = 1 → ∀ q ∈ T, q%3 = 1 → q ∣ p+1 → r q < r p := by
  let r (p : ℕ) := (n+1)*c p + f p
  refine ⟨r, fun p hp hpg => Nat.add_le_add (Nat.mul_le_mul_left _ (hc p hp hpg)) (hf p), ?_⟩
  intro p hp hpg q hq hqg dvd
  have hc' := hedge p hp hpg q hq hqg dvd
  dsimp only [r]
  by_cases he : p+1 = 2*q
  · simp only [he, if_true, Nat.add_zero] at hc'
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hc') (hex p hp hpg q hq hqg he)
  · simp only [he, if_false] at hc'
    have h := Nat.mul_le_mul_left (n+1) hc'
    rw [Nat.mul_succ] at h
    have := hf q
    omega

lemma primeEdgeGap (p q : ℕ) (hpp : p.Prime) (hp2 : p ≠ 2)
    (hqp : q.Prime) (hq2 : q ≠ 2) (hp : p % 3 = 1) (hq : q % 3 = 1)
    (hd : q ∣ p + 1) : p + 1 = 2 * q ∨ 8 * q ≤ p + 1 := by
  obtain ⟨m, hm⟩ := hd
  have hmod : m % 3 = 2 := by
    have he := congrArg (fun n => n % 3) hm
    simpa [Nat.add_mod, Nat.mul_mod, hp, hq] using he.symm
  have hpar : m % 2 = 0 := by
    have hpodd := hpp.odd_of_ne_two hp2
    have hqodd := hqp.odd_of_ne_two hq2
    obtain ⟨i, hi⟩ := hpodd
    obtain ⟨j, hj⟩ := hqodd
    have hp' : p % 2 = 1 := by omega
    have hq' : q % 2 = 1 := by omega
    have he := congrArg (fun n => n % 2) hm
    simpa [Nat.add_mod, Nat.mul_mod, hp', hq'] using he.symm
  rcases (show m = 2 ∨ 8 ≤ m by omega) with h | h
  · left
    simpa [h, Nat.mul_comm] using hm
  · right
    rw [hm, Nat.mul_comm q m]
    exact Nat.mul_le_mul_right q h

namespace ChainFermat

theorem run_length_lt_base_pred {x L : ℕ} (hx : x.Prime) (hx2 : 2 < x)
    (hprime : ∀ i ≤ L, Nat.Prime (2^i * (x-1) + 1)) : L < x - 1 := by
  by_contra! h
  have hpow := Nat.ModEq.pow_card_sub_one_eq_one hx (Nat.coprime_primes Nat.prime_two hx |>.mpr (by omega : 2 ≠ x))
  have hmod : 2^(x-1)*(x-1)+1 ≡ (x-1)+1 [MOD x] := by
    simpa only [one_mul] using (hpow.mul_right (x-1)).add_right 1
  rw [show x - 1 + 1 = x by omega] at hmod
  have hdv : x ∣ 2^(x-1)*(x-1)+1 := Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl x)))
  have htw : 2 ≤ (2 : ℕ)^(x-1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ x - 1 by omega))
  have hbig := Nat.mul_le_mul_right (x-1) htw
  have hn := (Nat.dvd_prime (hprime (x-1) h)).mp hdv
  omega

end ChainFermat

theorem cunningham_base_mod_five {x : ℕ} (hx : 5 < x)
    (hp : ∀ i : ℕ, i ≤ 3 → (2^i * (x-1) + 1).Prime) : x % 5 = 1 := by
  have hf (n : ℕ) (hn : n.Prime) (hl : 5 < n) : n % 5 ≠ 0 := by
    intro h
    have hd := hn.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h)
    omega
  have h₀ := hp 0 (by decide)
  have h₁ := hp 1 (by decide)
  have h₂ := hp 2 (by decide)
  have h₃ := hp 3 (by decide)
  change (1*(x-1)+1).Prime at h₀
  change (2*(x-1)+1).Prime at h₁
  change (4*(x-1)+1).Prime at h₂
  change (8*(x-1)+1).Prime at h₃
  have n₀ := hf _ h₀ (by omega)
  have n₁ := hf _ h₁ (by omega)
  have n₂ := hf _ h₂ (by omega)
  have n₃ := hf _ h₃ (by omega)
  have mod_form (k r : ℕ) (hr : (x-1) % 5 = r) :
      (k*(x-1)+1) % 5 = ((k % 5 * r) % 5 + 1 % 5) % 5 := by
    rw [Nat.add_mod, Nat.mul_mod k, hr]
  by_contra h
  have hr : (x-1) % 5 = 1 ∨ (x-1) % 5 = 2 ∨ (x-1) % 5 = 3 ∨ (x-1) % 5 = 4 := by omega
  rcases hr with h₁' | h₂' | h₃' | h₄'
  · exact n₂ ((mod_form 4 1 h₁').trans (by decide))
  · exact n₁ ((mod_form 2 2 h₂').trans (by decide))
  · exact n₃ ((mod_form 8 3 h₃').trans (by decide))
  · exact n₀ ((mod_form 1 4 h₄').trans (by decide))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro coarse strings d k core
  obtain ⟨b, coarse⟩ := coarse d k core
  obtain ⟨s, strings⟩ := strings d k core
  let t := max 2 s
  let h := (t+1)*b+t
  refine ⟨(h+2)*(d.factorization 3+2)+(h+1), ?_⟩
  intro a T sol
  have prim (p : ℕ) (hp : p ∈ T) : p.Prime := (sol.2.1 p hp).1
  have oddp (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ≠ 2 :=
    ⟨prim p hp, (sol.2.1 p hp).2.1⟩
  have count := exceptional_count (by have := core.2.1; omega : d ≠ 0) prim sol.2.2
  obtain ⟨c, cb, ce⟩ := coarse a T sol
  have bounded (x n : ℕ) (hx : 1 < x)
      (seq : ∀ i ≤ n, 2^i*(x-1)+1 ∈ T ∧ (2^i*(x-1)+1)%3 = 1) : n ≤ t := by
    by_cases hn : n ≤ 2
    · exact hn.trans (le_max_left 2 s)
    have allprime (i : ℕ) (hi : i ≤ n) := prim _ (seq i hi).1
    have x0 : 2^0*(x-1)+1 = x := by simp [Nat.sub_add_cancel (by omega : 1 ≤ x)]
    have xT := seq 0 (Nat.zero_le n)
    rw [x0] at xT
    have xgt : 5 < x := by
      have xr := xT.2
      have not_four : x ≠ 4 := by
        rintro rfl
        exact (by decide : ¬ Nat.Prime 4) (prim 4 xT.1)
      omega
    have mod5 := cunningham_base_mod_five xgt (fun i hi => allprime i (by omega))
    have length := ChainFermat.run_length_lt_base_pred (prim x xT.1) (by omega) allprime
    exact (strings a T sol x n hx mod5 length seq).trans (le_max_right 2 s)
  obtain ⟨f, fb, fe⟩ := rank_exact_doublings prim bounded
  have cost (p : ℕ) (hp : p ∈ T) (pg : p % 3 = 1)
      (q : ℕ) (hq : q ∈ T) (qg : q % 3 = 1) (divides : q ∣ p+1) :
      c q + (if p+1 = 2*q then 0 else 1) ≤ c p := by
    have ec := ce p hp pg q hq qg divides
    by_cases eq : p+1 = 2*q
    · have pos := (prim q hq).pos
      have short : ¬ 8*q ≤ p+1 := by omega
      simpa only [if_pos eq, if_neg short] using ec
    · have big := (primeEdgeGap p q (oddp p hp).1 (oddp p hp).2
          (oddp q hq).1 (oddp q hq).2 pg qg divides).resolve_left eq
      simpa only [if_neg eq, if_pos big] using ec
  obtain ⟨r, rb, re⟩ := combine_edge_ranks cb fb cost fe
  exact liftModThreeRank T h _ count oddp r rb re


end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R2
