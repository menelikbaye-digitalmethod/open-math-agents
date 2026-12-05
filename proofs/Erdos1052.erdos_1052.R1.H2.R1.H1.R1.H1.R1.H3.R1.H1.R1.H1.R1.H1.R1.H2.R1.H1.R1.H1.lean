import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @benjorgensen02-glitch
-- Reused merged work: kernel_balance_three and two_val_pos by @cole-dexter
-- (Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1); facts,
-- prime_dvd_prime_pow, one_add_pow_dvd_of_odd_mul and odd_pow_add_one_int from the reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1 by @adammcarter. The chain bound is Graham's.
-- The argument was first proposed by Gemini and checked in Lean here.
--
-- R is the set of simple odd primes reachable from the prime divisors of G. Without a ternary
-- donor the balance on R is dyadic. Chains in R end at Mersenne primes, which forces the
-- Mersenne prime of exponent b+1 into R. The quotient of the balance rules out b = 4, a second
-- chain estimate forces 2^(b+2)-3 into R, and divisibility by 11 rules out b = 2^k.

namespace Pack05Job40

/-- Chain bound in product form: every non-terminal x has its own chosen child f x. -/
lemma chain_bound (S M : Finset ℕ) (f : ℕ → ℕ) (c : ℕ → ℚ) (hM : M ⊆ S)
    (hS : ∀ x ∈ S, 2 ≤ x) (hc : ∀ y ∈ S, 1 ≤ c y)
    (hf : ∀ x ∈ S \ M, f x ∈ S ∧ ((x:ℚ)+1)/((x:ℚ)-1) ≤ c (f x))
    (inj : Set.InjOn f ↑(S \ M)) :
    (∏ x ∈ S, ((x:ℚ)+1)/(x:ℚ)) * (∏ x ∈ S, (x:ℚ)/((x:ℚ)-1)) ≤
      (∏ x ∈ M, ((x:ℚ)+1)/((x:ℚ)-1)) * ∏ y ∈ S, c y := by
  have hpos : ∀ x ∈ S, (0:ℚ) ≤ ((x:ℚ)+1)/((x:ℚ)-1) := by
    intro x hx
    have : (2:ℚ) ≤ x := by exact_mod_cast hS x hx
    exact div_nonneg (by linarith) (by linarith)
  have e : (∏ x ∈ S, ((x:ℚ)+1)/(x:ℚ)) * (∏ x ∈ S, (x:ℚ)/((x:ℚ)-1))
      = ∏ x ∈ S, ((x:ℚ)+1)/((x:ℚ)-1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have : (2:ℚ) ≤ x := by exact_mod_cast hS x hx
    have h0 : (x:ℚ) ≠ 0 := by
      intro h
      linarith
    exact div_mul_div_cancel₀ h0
  rw [e, ← Finset.prod_sdiff hM, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg (fun x hx => hpos x (hM hx)))
  have h1 : ∏ x ∈ S \ M, ((x:ℚ)+1)/((x:ℚ)-1) ≤ ∏ x ∈ S \ M, c (f x) :=
    Finset.prod_le_prod (fun x hx => hpos x (Finset.mem_sdiff.mp hx).1) (fun x hx => (hf x hx).2)
  refine h1.trans ?_
  rw [← Finset.prod_image inj]
  have hsub : (S \ M).image f ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hf x hx).1
  rw [← Finset.prod_sdiff hsub]
  refine le_mul_of_one_le_left
    (Finset.prod_nonneg (fun y hy => le_trans zero_le_one (hc y (hsub hy)))) ?_
  have : ∏ _y ∈ S \ (S \ M).image f, (1:ℚ) ≤ ∏ y ∈ S \ (S \ M).image f, c y :=
    Finset.prod_le_prod (fun _ _ => zero_le_one) (fun y hy => hc y (Finset.mem_sdiff.mp hy).1)
  simpa using this

lemma even_bound (J : Finset ℕ) :
    (∀ j ∈ J, Even j) → ∀ j0 : ℕ, 2 ≤ j0 → (∀ j ∈ J, j0 ≤ j) →
      ∏ j ∈ J, (1 + 1/((2:ℚ)^j - 1)) ≤ 1 + (4/3)/((2:ℚ)^j0 - 2) := by
  have four : ∀ j : ℕ, 2 ≤ j → (4:ℚ) ≤ 2^j := by
    intro j hj
    calc (4:ℚ) = 2^2 := by norm_num
      _ ≤ 2^j := pow_le_pow_right₀ (by norm_num) hj
  induction J using Finset.induction_on_min with
  | empty =>
    intro _ j0 h2 _
    have := four j0 h2
    rw [Finset.prod_empty]
    have : (0:ℚ) ≤ (4/3)/((2:ℚ)^j0 - 2) := div_nonneg (by norm_num) (by linarith)
    linarith
  | insert a s ha ih =>
    intro hE j0 h2 hj
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have haE := hE a (Finset.mem_insert_self _ _)
    have haj := hj a (Finset.mem_insert_self _ _)
    have ha2 : 2 ≤ a := le_trans h2 haj
    have hs : ∏ j ∈ s, (1 + 1/((2:ℚ)^j - 1)) ≤ 1 + (4/3)/((2:ℚ)^(a+2) - 2) := by
      refine ih (fun j h => hE j (Finset.mem_insert_of_mem h)) (a+2) (by omega) (fun j h => ?_)
      have h1 := ha j h
      have h3 := Nat.even_iff.mp (hE j (Finset.mem_insert_of_mem h))
      have h4 := Nat.even_iff.mp haE
      omega
    rw [Finset.prod_insert has]
    have hy := four a ha2
    have hy0 := four j0 h2
    have hle : (2:ℚ)^j0 ≤ 2^a := pow_le_pow_right₀ (by norm_num) haj
    have e : (2:ℚ)^(a+2) = 4 * 2^a := by
      rw [pow_add]
      ring
    rw [e] at hs
    generalize (2:ℚ)^a = y at hs hy hle ⊢
    have h1 : (0:ℚ) ≤ 1 + 1/(y-1) := by
      have : (0:ℚ) ≤ 1/(y-1) := div_nonneg (by norm_num) (by linarith)
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left hs h1) ?_
    have step : (1 + 1/(y-1)) * (1 + (4/3)/(4*y-2)) ≤ 1 + (4/3)/(y-2) := by
      have d1 : (0:ℚ) < y - 1 := by linarith
      have d2 : (0:ℚ) < 4*y - 2 := by linarith
      have d3 : (0:ℚ) < y - 2 := by linarith
      rw [one_add_div d1.ne', one_add_div d2.ne', one_add_div d3.ne', div_mul_div_comm,
        div_le_div_iff₀ (mul_pos d1 d2) d3]
      nlinarith [mul_le_mul_of_nonneg_left hy (le_of_lt d3)]
    refine step.trans ?_
    have : (4/3)/(y-2) ≤ (4/3)/((2:ℚ)^j0 - 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith

lemma mersenne_bound (T : Finset ℕ) (j0 : ℕ) (h2 : 2 ≤ j0)
    (hT : ∀ p ∈ T, ∃ j, p + 1 = 2^(j+1) ∧ Even j ∧ j0 ≤ j) :
    ∏ p ∈ T, ((p:ℚ)+1)/((p:ℚ)-1) ≤ 1 + (4/3)/((2:ℚ)^j0 - 2) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ p ∈ T, p + 1 = 2^(g p + 1) ∧ Even (g p) ∧ j0 ≤ g p := by
    refine ⟨fun p => Nat.log 2 (p+1) - 1, fun p hp => ?_⟩
    obtain ⟨j, h1, he, hj⟩ := hT p hp
    have : Nat.log 2 (p+1) - 1 = j := by
      rw [h1, Nat.log_pow (by norm_num)]
      omega
    simp only [this]
    exact ⟨h1, he, hj⟩
  have inj : Set.InjOn g ↑T := by
    intro x hx y hy h
    have h1 := (hg x hx).1
    have h3 := (hg y hy).1
    rw [h] at h1
    omega
  have key := even_bound (T.image g) (by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (hg p hp).2.1) j0 h2 (by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact (hg p hp).2.2)
  rw [Finset.prod_image inj] at key
  refine le_of_eq_of_le (Finset.prod_congr rfl (fun p hp => ?_)) key
  have h1 := (hg p hp).1
  have hq : (p:ℚ) = 2^(g p + 1) - 1 := by
    have : ((p+1 : ℕ):ℚ) = ((2^(g p + 1) : ℕ) : ℚ) := by rw [← h1]
    push_cast at this
    linarith
  have hy : (4:ℚ) ≤ 2^(g p) := by
    calc (4:ℚ) = 2^2 := by norm_num
      _ ≤ 2^(g p) := pow_le_pow_right₀ (by norm_num) (le_trans h2 (hg p hp).2.2)
  rw [hq, pow_succ]
  generalize (2:ℚ)^(g p) = y at hy ⊢
  have d1 : y - 1 ≠ 0 := by
    intro h
    linarith
  have d2 : y * 2 - 1 - 1 ≠ 0 := by
    intro h
    linarith
  rw [one_add_div d1, div_eq_div_iff d2 d1]
  ring

lemma ineq_large (X : ℚ) (hX : 4096 ≤ X) :
    (1 + 1/(2*X-1)) * (1 + 1/(4*(2*X-1)-1)) * (1 + (4/3)/(4*X-2)) < 1 + (X^6-1)/(X^7+1) := by
  have hX0 : (0:ℚ) < X := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = 1/X := ⟨_, rfl⟩
  have ht0 : 0 < t := by
    rw [ht]
    positivity
  have ht1 : t ≤ 1/4096 := by
    rw [ht]
    exact one_div_le_one_div_of_le (by norm_num) hX
  have a1 : 1/(2*X-1) ≤ (501/1000) * t := by
    rw [ht, mul_one_div, div_le_div_iff₀ (by linarith) hX0]
    linarith
  have a2 : 1/(4*(2*X-1)-1) ≤ (126/1000) * t := by
    rw [ht, mul_one_div, div_le_div_iff₀ (by linarith) hX0]
    linarith
  have a3 : (4/3)/(4*X-2) ≤ (334/1000) * t := by
    rw [ht, mul_one_div, div_le_div_iff₀ (by linarith) hX0]
    linarith
  have n1 : (0:ℚ) ≤ 1/(2*X-1) := div_nonneg (by norm_num) (by linarith)
  have n2 : (0:ℚ) ≤ 1/(4*(2*X-1)-1) := div_nonneg (by norm_num) (by linarith)
  have n3 : (0:ℚ) ≤ (4/3)/(4*X-2) := div_nonneg (by norm_num) (by linarith)
  have hprod : (1 + 1/(2*X-1)) * (1 + 1/(4*(2*X-1)-1)) * (1 + (4/3)/(4*X-2))
      ≤ (1 + (501/1000) * t) * (1 + (126/1000) * t) * (1 + (334/1000) * t) := by
    refine mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
      (by linarith) (by linarith) ?_
    exact mul_nonneg (by linarith) (by linarith)
  have hmid : (1 + (501/1000) * t) * (1 + (126/1000) * t) * (1 + (334/1000) * t)
      < 1 + (99/100) * t := by
    have h2 : t * t ≤ t * (1/4096) := mul_le_mul_of_nonneg_left ht1 ht0.le
    have h3 : t * t * t ≤ t * (1/4096) * (1/4096) :=
      mul_le_mul h2 ht1 ht0.le (by positivity)
    nlinarith
  have hlow : (99/100) * t ≤ (X^6-1)/(X^7+1) := by
    have h7 : (0:ℚ) < X^7 + 1 := by positivity
    rw [ht, mul_one_div, div_le_div_iff₀ hX0 h7]
    have h6 : 100 * X + 99 ≤ X^7 := by
      have h5 : (4096:ℚ)^6 ≤ X^6 := pow_le_pow_left₀ (by norm_num) hX 6
      have : (200:ℚ) * X ≤ X^6 * X :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) h5) hX0.le
      rw [pow_succ X 6]
      linarith
    have e : (X^6-1) * X = X^7 - X := by ring
    rw [e]
    linarith
  linarith

end Pack05Job40

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n b q hn hs he hm h4 _ hq h7 hab G
  have haP := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.two_val_pos hn
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.kernel_balance_three hn hs
  rw [hab] at E haP h4
  obtain ⟨e, hedef⟩ : ∃ e, n.factorization 3 = e := ⟨_, rfl⟩
  rw [hedef] at E he hm ⊢
  obtain ⟨P, hPdef⟩ : ∃ P, (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P :=
    ⟨_, rfl⟩
  rw [hPdef] at E hP
  have hPn : P ⊆ n.primeFactors := by
    intro p hp
    rw [← hPdef] at hp
    exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hP3 : ∀ p ∈ P, p ≠ 3 := by
    intro p hp
    rw [← hPdef] at hp
    simpa using (Finset.mem_filter.mp hp).2
  have hPgt : ∀ p ∈ P, 3 < p := by
    intro p hp
    have h1 := (hP p hp).1.two_le
    have h2 := (hP p hp).2
    have h3 := hP3 p hp
    omega
  obtain ⟨s1, s2, s3, _, s5, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (m := b*q) (N := {3}) (P := P) hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (z := 3) (e := e) (by decide)) E
  have not3 : ∀ c : ℕ, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun c h => by simpa using h
  have hb : 0 < b := Nat.pos_of_mul_pos_right haP
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hsplit : b * (q-1) + b = b * q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hGX : G * (2^b+1) = 2^(b*q) + 1 := by
    have hd : 2^b+1 ∣ (2^b)^q + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow (2^b) 1 hqodd
      simpa using this
    have := Nat.div_mul_cancel hd
    rw [← pow_mul] at this
    show ((2^b)^q+1)/(2^b+1) * (2^b+1) = 2^(b*q) + 1
    rw [← pow_mul]
    exact this
  clear_value G
  have hapow : 2^(b*q) = 2^b * 2^(b*(q-1)) := by
    rw [← pow_add, add_comm, hsplit]
  have hX2 : 2 ≤ 2^b := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) hb
  have hGodd : ¬ 2 ∣ G := by
    intro h
    have h1 : 2 ∣ 2^(b*q) + 1 := hGX ▸ h.mul_right _
    have h2 : 2 ∣ 2^(b*q) := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2).mp h1
    omega
  have hG3 : ¬ 3 ∣ G := by
    intro h
    have h1 : 3 ∣ 2^(b*q) + 1 := hGX ▸ h.mul_right _
    rcases Nat.even_or_odd b with ⟨k, hk⟩ | hbodd
    · have e4 : 2^(b*q) = 4^(k*q) := by
        rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
        congr 1
        rw [hk]
        ring
      have : 4^(k*q) % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
    · have h3X : 3 ∣ 2^b + 1 := by
        have := Odd.nat_add_dvd_pow_add_pow 2 1 hbodd
        simpa using this
      obtain ⟨k, hk⟩ := hqodd
      obtain ⟨c, hc⟩ :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.odd_pow_add_one_int ((2:ℤ)^b) k
      have hGZ : (G:ℤ) * ((2:ℤ)^b+1) = ((2:ℤ)^b)^(2*k+1) + 1 := by
        rw [← hk, ← pow_mul]
        exact_mod_cast hGX
      have hXne : ((2:ℤ)^b+1) ≠ 0 := by positivity
      have hGq : (G:ℤ) - (2*(k:ℤ)+1) = ((2:ℤ)^b+1) * c := by
        apply mul_left_cancel₀ hXne
        linear_combination hGZ + hc
      have h3Z : (3:ℤ) ∣ (2:ℤ)^b+1 := by exact_mod_cast h3X
      have h3G : (3:ℤ) ∣ (G:ℤ) := by exact_mod_cast h
      have h3q : (3:ℤ) ∣ 2*(k:ℤ)+1 := by
        have h2 : (3:ℤ) ∣ (G:ℤ) - (2*(k:ℤ)+1) := hGq ▸ h3Z.mul_right c
        have := dvd_sub h3G h2
        simpa using this
      have h3qn : 3 ∣ q := by
        rw [hk]
        exact_mod_cast h3q
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3qn
      omega
  have hG1 : 1 < G := by
    by_contra hc
    have h1 : G * (2^b+1) ≤ 1 * (2^b+1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2^b < 2^(b*q) := Nat.pow_lt_pow_right (by norm_num) (by
      calc b = b * 1 := (mul_one b).symm
        _ < b * q := Nat.mul_lt_mul_of_pos_left (by omega) hb)
    omega
  have hGP : ∀ r : ℕ, r.Prime → r ∣ G → r ∈ P := by
    intro r hr hrG
    have hr2 : r ≠ 2 := fun h => hGodd (h ▸ hrG)
    have hr3 : r ≠ 3 := fun h => hG3 (h ▸ hrG)
    exact s2 r hr hr2 (not3 r hr3) (hGX ▸ hrG.mul_right _)
  obtain ⟨st, hst⟩ : ∃ st : ℕ → ℕ → Prop,
      st = fun s t => s ∈ P ∧ t ∈ P ∧ t < s ∧ t ∣ s+1 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ,
      R = P.filter (fun p => ∃ r ∈ P, r ∣ G ∧ Relation.ReflTransGen st r p) := ⟨_, rfl⟩
  have memR : ∀ p, p ∈ R ↔ p ∈ P ∧ ∃ r ∈ P, r ∣ G ∧ Relation.ReflTransGen st r p := by
    intro p
    rw [hR, Finset.mem_filter]
  have hRP : R ⊆ P := fun p hp => ((memR p).mp hp).1
  have hroot : ∀ r : ℕ, r.Prime → r ∣ G → r ∈ R := by
    intro r hr hrG
    have := hGP r hr hrG
    exact (memR r).mpr ⟨this, r, this, hrG, Relation.ReflTransGen.refl⟩
  have hchild : ∀ p ∈ R, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ p+1 →
      t ∈ R ∧ 2 * t ≤ p+1 := by
    intro p hp t ht ht2 ht3 htd
    have hpP := hRP hp
    have htP : t ∈ P := s1 t ht ht2 (not3 t ht3) p hpP htd
    have hpodd : p % 2 = 1 := (hP p hpP).1.eq_two_or_odd.resolve_left (hP p hpP).2
    have h2p : 2 ∣ p+1 := by omega
    have hcop : Nat.Coprime 2 t :=
      (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
    have h2t : 2 * t ∣ p+1 := hcop.mul_dvd_of_dvd_of_dvd h2p htd
    have hle : 2 * t ≤ p+1 := Nat.le_of_dvd (by omega) h2t
    have htp : t < p := by
      have := ht.two_le
      have := hPgt p hpP
      omega
    obtain ⟨_, r, hrP, hrG, hpath⟩ := (memR p).mp hp
    have hstep : st p t := by
      rw [hst]
      exact ⟨hpP, htP, htp, htd⟩
    exact ⟨(memR t).mpr ⟨htP, r, hrP, hrG, hpath.tail hstep⟩, hle⟩
  have hpathR : ∀ p ∈ R, ∃ r ∈ R, r ∣ G ∧
      Relation.ReflTransGen (fun s t => s ∈ R ∧ t ∈ R ∧ t < s ∧ t ∣ s+1) r p := by
    intro p hp
    obtain ⟨hpP, r, hrP, hrG, hpath⟩ := (memR p).mp hp
    refine ⟨r, hroot r (hP r hrP).1 hrG, hrG, ?_⟩
    clear hp hpP
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s t h1 h2 ih =>
      have h2' := h2
      rw [hst] at h2'
      obtain ⟨hsP, htP, hlt, hdv⟩ := h2'
      exact ih.tail ⟨(memR s).mpr ⟨hsP, r, hrP, hrG, h1⟩,
        (memR t).mpr ⟨htP, r, hrP, hrG, h1.tail h2⟩, hlt, hdv⟩
  have hsimpleR : ∀ p ∈ P, ¬ p * p ∣ 2^(b*q+1) * 3^e * ∏ s ∈ P, s := by
    intro p hp hd
    have hpp := (hP p hp).1
    rw [← Finset.mul_prod_erase P (fun s => s) hp] at hd
    have e1 : 2^(b*q+1) * 3^e * (p * ∏ s ∈ P.erase p, s)
        = p * (2^(b*q+1) * 3^e * ∏ s ∈ P.erase p, s) := by ring
    rw [e1] at hd
    have hd' := Nat.dvd_of_mul_dvd_mul_left hpp.pos hd
    rcases hpp.dvd_mul.mp hd' with h | h
    · rcases hpp.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h)
        exact (hP p hp).2 this
      · have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow h)
        exact hP3 p hp this
    · obtain ⟨s, hs', hps⟩ := hpp.prime.exists_mem_finset_dvd h
      have hsP := Finset.mem_of_mem_erase hs'
      have := (Nat.prime_dvd_prime_iff_eq hpp (hP s hsP).1).mp hps
      exact Finset.ne_of_mem_erase hs' this.symm
  have hLdvd : G * (∏ p ∈ R, (p+1)) * ((2^b+1) * (1+3^e)) ∣ 2^(b*q+1) * 3^e * ∏ s ∈ P, s := by
    rw [← E, ← hGX]
    have h1 : (∏ p ∈ R, (p+1)) ∣ ∏ p ∈ P, (p+1) := Finset.prod_dvd_prod_of_subset _ _ _ hRP
    have e1 : G * (∏ p ∈ R, (p+1)) * ((2^b+1) * (1+3^e))
        = G * (2^b+1) * (1+3^e) * ∏ p ∈ R, (p+1) := by ring
    rw [e1]
    exact mul_dvd_mul_left _ h1
  have hLp : ∀ p ∈ R, p ∣ G * ∏ s ∈ R, (s+1) := by
    intro p hp
    obtain ⟨r, _, hrG, hpath⟩ := hpathR p hp
    rcases Relation.ReflTransGen.cases_tail hpath with h | ⟨s, _, hsR, _, _, hdv⟩
    · rw [h]
      exact hrG.mul_right _
    · exact (hdv.trans (Finset.dvd_prod_of_mem (fun s => s+1) hsR)).mul_left _
  have h6 : ∀ p ∈ R, ¬ p ∣ (2^b+1) * (1+3^e) := by
    intro p hp hd
    exact hsimpleR p (hRP hp) ((mul_dvd_mul (hLp p hp) hd).trans hLdvd)
  have h5 : 5 ∉ R := by
    intro h
    have h10 : 1 + 3^2 ∣ 1 + 3^e :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 2) hm
    have : 5 ∣ 1 + 3^e := (show 5 ∣ 1 + 3^2 by norm_num).trans h10
    exact h6 5 h (this.mul_left _)
  refine ⟨R, ⟨hRP.trans hPn, fun p hp => hPgt p (hRP hp), h5, fun r hr _ hrG => hroot r hr hrG,
    ?_, h6, ?_⟩, ?_⟩
  · intro p hp t ht ht3 htd
    exact (hchild p hp t ht (by omega) (by omega) htd).1
  · intro p hp
    obtain ⟨r, hrR, hrG, hpath⟩ := hpathR p hp
    have hrp := (hP r (hRP hrR)).1
    have : Fact r.Prime := ⟨hrp⟩
    have : Fact q.Prime := ⟨hq⟩
    have hz : ((2^(b*q) + 1 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hGX ▸ hrG.mul_right _)
    have hxq : (-(((2:ℕ)^b : ℕ) : ZMod r))^q = 1 := by
      rw [hqodd.neg_pow]
      push_cast at hz ⊢
      rw [← pow_mul]
      linear_combination -hz
    have hx1 : (-(((2:ℕ)^b : ℕ) : ZMod r)) ≠ 1 := by
      intro h
      have h0 : ((2^b+1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_add, Nat.cast_one]
        linear_combination -h
      have hrX := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have h3 := hPgt r (hRP hrR)
      exact s5 r hrp (by omega) (not3 r (by omega)) (hGX ▸ mul_dvd_mul hrG hrX)
    have hord : orderOf (-(((2:ℕ)^b : ℕ) : ZMod r)) = q := orderOf_eq_prime hxq hx1
    have hx0 : (-(((2:ℕ)^b : ℕ) : ZMod r)) ≠ 0 := by
      intro h
      rw [h, zero_pow (by omega)] at hxq
      exact zero_ne_one hxq
    refine ⟨r, hrR, hrG, hord, ?_, hpath⟩
    have h1 := ZMod.orderOf_dvd_card_sub_one hx0
    rwa [hord] at h1
  by_cases donor : ∃ p ∈ R, 3 ∣ p+1
  · exact Or.inl donor
  right
  have hY1 : 1 < 2^(b*(q-1)) := Nat.one_lt_pow (Nat.mul_pos hb (by omega)).ne' (by norm_num)
  have hXY : G * (2^b+1) = 2^b * 2^(b*(q-1)) + 1 := by rw [hGX, hapow]
  have hBpos : 0 < ∏ p ∈ R, p := Finset.prod_pos (fun p hp => (hP p (hRP hp)).1.pos)
  have hApos : 0 < ∏ p ∈ R, (p+1) := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have hdy : G * (∏ p ∈ R, (p+1)) = 2^(b*(q-1)) * ∏ p ∈ R, p := by
    have hBL : (∏ p ∈ R, p) ∣ G * ∏ p ∈ R, (p+1) :=
      Finset.prod_primes_dvd _ (fun p hp => (hP p (hRP hp)).1.prime) hLp
    obtain ⟨m, hmL⟩ := hBL
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, mul_zero] at hmL
      have : 0 < G * ∏ p ∈ R, (p+1) := Nat.mul_pos (by omega) hApos
      omega
    have h2only : ∀ {d : ℕ}, d.Prime → d ∣ m → d = 2 := by
      intro t ht htm
      by_contra ht2
      have htL : t ∣ G * ∏ p ∈ R, (p+1) := hmL ▸ htm.mul_left _
      have htR : t ∈ R := by
        rcases ht.dvd_mul.mp htL with h | h
        · exact hroot t ht h
        · obtain ⟨s, hsR, hts⟩ := ht.prime.exists_mem_finset_dvd h
          have ht3 : t ≠ 3 := fun h3 => donor ⟨s, hsR, h3 ▸ hts⟩
          exact (hchild s hsR t ht ht2 ht3 hts).1
      have htt : t * t ∣ G * ∏ p ∈ R, (p+1) :=
        hmL ▸ mul_dvd_mul (Finset.dvd_prod_of_mem (fun p => p) htR) htm
      exact hsimpleR t (hRP htR) ((htt.mul_right _).trans hLdvd)
    obtain ⟨E2, hE2⟩ : ∃ E2, m = 2^E2 := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hm0 h2only⟩
    rw [hE2] at hmL
    have hRne : R.Nonempty := by
      obtain ⟨r, hr, hrG⟩ := Nat.exists_prime_and_dvd (n := G) (by omega)
      exact ⟨r, hroot r hr hrG⟩
    have hBA : ∏ p ∈ R, p < ∏ p ∈ R, (p+1) :=
      Finset.prod_lt_prod_of_nonempty (fun p hp => (hP p (hRP hp)).1.pos)
        (fun p _ => Nat.lt_succ_self p) hRne
    have hA2 : ∏ p ∈ R, (p+1) < 2 * ∏ p ∈ R, p := by
      have E' := E
      rw [← Finset.prod_sdiff hRP, ← Finset.prod_sdiff (f := fun p => p) hRP] at E'
      have hCpos : 0 < ∏ p ∈ P \ R, p :=
        Finset.prod_pos (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
      have hCC : ∏ p ∈ P \ R, p ≤ ∏ p ∈ P \ R, (p+1) :=
        Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
      generalize (∏ p ∈ P \ R, p) = C at E' hCpos hCC
      generalize (∏ p ∈ P \ R, (p+1)) = C' at E' hCC
      generalize hA : (∏ p ∈ R, (p+1)) = A at E' ⊢
      generalize (∏ p ∈ R, p) = B at E' ⊢
      have hApos' : 0 < A := hA ▸ hApos
      have h1 : (2^(b*q)+1) * (1+3^e) * A * C ≤ 2^(b*q+1) * 3^e * B * C := by
        calc (2^(b*q)+1) * (1+3^e) * A * C ≤ (2^(b*q)+1) * (1+3^e) * A * C' :=
              Nat.mul_le_mul_left _ hCC
          _ = (2^(b*q)+1) * (1+3^e) * (C' * A) := by ring
          _ = 2^(b*q+1) * 3^e * (C * B) := E'
          _ = 2^(b*q+1) * 3^e * B * C := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hCpos
      have h3 : 2^(b*q) * 3^e * A < (2^(b*q)+1) * (1+3^e) * A := by
        refine Nat.mul_lt_mul_of_pos_right ?_ hApos'
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_succ_self _) (by omega) (by positivity)
      have h4' : 2^(b*q) * 3^e * A < 2^(b*q) * 3^e * (2 * B) := by
        have e1 : 2^(b*q+1) * 3^e * B = 2^(b*q) * 3^e * (2 * B) := by
          rw [pow_succ]
          ring
        exact lt_of_lt_of_le h3 (h2.trans_eq e1)
      exact Nat.lt_of_mul_lt_mul_left h4'
    have hGY : G < 2^(b*(q-1)) := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2^b+1)
      have e1 : 2^(b*(q-1)) * (2^b+1) = 2^b * 2^(b*(q-1)) + 2^(b*(q-1)) := by ring
      omega
    have hYG : 2^(b*(q-1)) < 2 * G := by
      apply Nat.lt_of_mul_lt_mul_right (a := 2^b+1)
      have e1 : 2^(b*(q-1)) * (2^b+1) = 2^b * 2^(b*(q-1)) + 2^(b*(q-1)) := by ring
      have e2 : 2 * G * (2^b+1) = 2 * (G * (2^b+1)) := by ring
      have h1 : 2 * 2^(b*(q-1)) ≤ 2^b * 2^(b*(q-1)) := Nat.mul_le_mul_right _ hX2
      omega
    have hGE : G < 2^E2 := by
      have h1 : G * (∏ p ∈ R, p) < G * ∏ p ∈ R, (p+1) :=
        Nat.mul_lt_mul_of_pos_left hBA (by omega)
      rw [hmL, mul_comm G] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have hEG : 2^E2 < 2 * G := by
      have h1 : G * (∏ p ∈ R, (p+1)) < G * (2 * ∏ p ∈ R, p) :=
        Nat.mul_lt_mul_of_pos_left hA2 (by omega)
      have e1 : G * (2 * ∏ p ∈ R, p) = (∏ p ∈ R, p) * (2 * G) := by ring
      rw [hmL, e1] at h1
      exact Nat.lt_of_mul_lt_mul_left h1
    have hEY : E2 = b*(q-1) := by
      have h1 : 2^E2 < 2^(b*(q-1)+1) := by
        rw [pow_succ]
        omega
      have h2 : 2^(b*(q-1)) < 2^(E2+1) := by
        rw [pow_succ]
        omega
      have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      have h4' := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
      omega
    rw [hmL, hEY, mul_comm]
  -- rational form of the dyadic balance
  have hRge : ∀ x ∈ R, 2 ≤ x := fun x hx => (hP x (hRP hx)).1.two_le
  have hRq : ∀ x ∈ R, (2:ℚ) ≤ x := fun x hx => by exact_mod_cast hRge x hx
  obtain ⟨X, hXdef⟩ : ∃ X : ℚ, X = 2^b := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℚ, Y = 2^(b*(q-1)) := ⟨_, rfl⟩
  have hXq : (2:ℚ) ≤ X := by
    rw [hXdef]
    exact_mod_cast hX2
  have hY6 : X^6 ≤ Y := by
    rw [hXdef, hYdef, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left b (by omega))
  have hYpos : 0 < Y := by
    rw [hYdef]
    positivity
  obtain ⟨Z, hZ⟩ : ∃ Z : ℚ, Z = ∏ x ∈ R, ((x:ℚ)+1)/(x:ℚ) := ⟨_, rfl⟩
  have hZbal : Z * (X*Y+1) = Y * (X+1) := by
    have h1 : (G:ℚ) * ∏ p ∈ R, ((p:ℚ)+1) = Y * ∏ p ∈ R, (p:ℚ) := by
      rw [hYdef]
      have := congrArg (Nat.cast : ℕ → ℚ) hdy
      push_cast at this
      exact this
    have h2 : (G:ℚ) * (X+1) = X*Y+1 := by
      rw [hXdef, hYdef]
      exact_mod_cast hXY
    have h3 : (∏ p ∈ R, (p:ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun x hx => by
        have := hRq x hx
        intro h
        linarith)
    have h4' : Z * ∏ p ∈ R, (p:ℚ) = ∏ p ∈ R, ((p:ℚ)+1) := by
      rw [hZ, Finset.prod_div_distrib, div_mul_cancel₀ _ h3]
    apply mul_right_cancel₀ h3
    linear_combination (X*Y+1) * h4' - (∏ p ∈ R, ((p:ℚ)+1)) * h2 + (X+1) * h1
  have hden : 0 < X*Y+1 := by
    have : 0 < X*Y := mul_pos (by linarith) hYpos
    linarith
  have hZup : Z * X < X+1 := by
    have h1 : (Z * X) * (X*Y+1) < (X+1) * (X*Y+1) := by
      have e1 : (Z * X) * (X*Y+1) = (Z * (X*Y+1)) * X := by ring
      rw [e1, hZbal]
      nlinarith
    exact lt_of_mul_lt_mul_right h1 hden.le
  have h7pos : (0:ℚ) < X^7+1 := by
    have : (0:ℚ) < X := by linarith
    positivity
  have hZlow : 1 + (X^6-1)/(X^7+1) ≤ Z := by
    have h1 : (1 + (X^6-1)/(X^7+1)) * (X*Y+1) ≤ Z * (X*Y+1) := by
      rw [hZbal, one_add_div h7pos.ne', div_mul_eq_mul_div, div_le_iff₀ h7pos]
      have : 0 ≤ (X+1) * (Y - X^6) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    exact le_of_mul_le_mul_right h1 hden
  have hfac : ∀ x ∈ R, (1:ℚ) ≤ ((x:ℚ)+1)/(x:ℚ) := by
    intro x hx
    have := hRq x hx
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hbig : ∀ p ∈ R, 2^b < p := by
    intro p hp
    have hpq := hRq p hp
    have h1 : ((p:ℚ)+1)/(p:ℚ) ≤ Z := by
      rw [hZ, ← Finset.mul_prod_erase R _ hp]
      refine le_mul_of_one_le_right (le_trans zero_le_one (hfac p hp)) ?_
      have : ∏ _x ∈ R.erase p, (1:ℚ) ≤ ∏ x ∈ R.erase p, ((x:ℚ)+1)/(x:ℚ) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun x hx => hfac x (Finset.mem_of_mem_erase hx))
      simpa using this
    rw [div_le_iff₀ (by linarith)] at h1
    have h2 : X < (p:ℚ) := by
      have h3 := mul_le_mul_of_nonneg_right h1 (show (0:ℚ) ≤ X by linarith)
      have h4' := mul_lt_mul_of_pos_right hZup (show (0:ℚ) < p by linarith)
      have e1 : Z * (p:ℚ) * X = Z * X * p := by ring
      nlinarith
    rw [hXdef] at h2
    exact_mod_cast h2
  -- chains end at Mersenne primes
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, M = R.filter (fun p => ∃ m, p+1 = 2^m) := ⟨_, rfl⟩
  have hMR : M ⊆ R := by
    rw [hM]
    exact Finset.filter_subset _ _
  have hfex : ∀ x : ℕ, ∃ t : ℕ, x ∈ R \ M → t.Prime ∧ t ≠ 2 ∧ t ∈ R ∧ t ∣ x+1 ∧ 2*t ≤ x+1 := by
    intro x
    by_cases hx : x ∈ R \ M
    · obtain ⟨hxR, hxM⟩ := Finset.mem_sdiff.mp hx
      have : ∃ t : ℕ, t.Prime ∧ t ∣ x+1 ∧ t ≠ 2 := by
        by_contra hc
        apply hxM
        rw [hM, Finset.mem_filter]
        refine ⟨hxR, _, Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (Nat.succ_ne_zero x) ?_⟩
        intro d hd hdx
        by_contra hd2
        exact hc ⟨d, hd, hdx, hd2⟩
      obtain ⟨t, ht, htd, ht2⟩ := this
      have ht3 : t ≠ 3 := fun h3 => donor ⟨x, hxR, h3 ▸ htd⟩
      obtain ⟨htR, hle⟩ := hchild x hxR t ht ht2 ht3 htd
      exact ⟨t, fun _ => ⟨ht, ht2, htR, htd, hle⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using hfex
  have finj : Set.InjOn f ↑(R \ M) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_coe.mp hx
    have hy' := Finset.mem_coe.mp hy
    obtain ⟨ht, ht2, htR, htd, _⟩ := hf x hx'
    obtain ⟨_, _, _, htd', _⟩ := hf y hy'
    rw [← hxy] at htd'
    exact s3 (f x) ht ht2 (not3 _ (hP3 _ (hRP htR))) x (hRP (Finset.mem_sdiff.mp hx').1)
      y (hRP (Finset.mem_sdiff.mp hy').1) htd htd'
  have hgen : ∀ y ∈ R, (1:ℚ) ≤ (y:ℚ)/((y:ℚ)-1) := by
    intro y hy
    have := hRq y hy
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hstepB : ∀ x ∈ R \ M, ((x:ℚ)+1)/((x:ℚ)-1) ≤ (f x : ℚ)/((f x : ℚ)-1) := by
    intro x hx
    obtain ⟨_, _, htR, _, hle⟩ := hf x hx
    have h1 := hRq _ htR
    have h2 := hRq x (Finset.mem_sdiff.mp hx).1
    have h3 : 2 * (f x : ℚ) ≤ (x:ℚ)+1 := by exact_mod_cast hle
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hMers : ∀ p ∈ M, ∃ m, p+1 = 2^m ∧ Odd m ∧ b < m ∧ 3 ≤ m := by
    intro p hp
    have hpR := hMR hp
    rw [hM, Finset.mem_filter] at hp
    obtain ⟨_, m, hpm⟩ := hp
    have hp3 := hPgt p (hRP hpR)
    have hpp := (hP p (hRP hpR)).1
    have hm1 : m ≠ 1 := by
      intro h
      rw [h] at hpm
      omega
    have hm0 : m ≠ 0 := by
      intro h
      rw [h] at hpm
      omega
    have hm2 : m ≠ 2 := by
      intro h
      rw [h] at hpm
      omega
    have hpe : 2^m - 1 = p := by omega
    have hmp : m.Prime := (Nat.prime_of_pow_sub_one_prime hm1 (hpe.symm ▸ hpp)).2
    have hbm : b < m := by
      have h1 : 2^b < 2^m := by
        have := hbig p hpR
        omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    exact ⟨m, hpm, hmp.odd_of_ne_two hm2, hbm, by omega⟩
  have hmem : 2^(b+1)-1 ∈ R := by
    by_contra hno
    have hZM : Z ≤ ∏ x ∈ M, ((x:ℚ)+1)/((x:ℚ)-1) := by
      have h1 := Pack05Job40.chain_bound R M f (fun y => (y:ℚ)/((y:ℚ)-1)) hMR hRge hgen
        (fun x hx => ⟨(hf x hx).2.2.1, hstepB x hx⟩) finj
      rw [← hZ] at h1
      refine le_of_mul_le_mul_right h1 ?_
      exact Finset.prod_pos (fun y hy => lt_of_lt_of_le zero_lt_one (hgen y hy))
    have hMne : ∀ p ∈ M, ∀ m, p+1 = 2^m → m ≠ b+1 := by
      intro p hp m hpm h
      apply hno
      rw [h] at hpm
      have : 2^(b+1) - 1 = p := by omega
      rw [this]
      exact hMR hp
    by_cases hb1 : b = 1
    · have h7' : ∏ x ∈ M.erase 7, ((x:ℚ)+1)/((x:ℚ)-1) ≤ 1 + (4/3)/((2:ℚ)^4 - 2) := by
        refine Pack05Job40.mersenne_bound _ 4 (by norm_num) (fun p hp => ?_)
        have hpM := Finset.mem_of_mem_erase hp
        have hp7 := Finset.ne_of_mem_erase hp
        obtain ⟨m, hpm, hmo, _, hm3⟩ := hMers p hpM
        have hm3' : m ≠ 3 := by
          intro h
          rw [h] at hpm
          omega
        obtain ⟨k, hk⟩ := hmo
        refine ⟨m-1, ?_, ?_, ?_⟩
        · rw [hpm]
          congr 1
          omega
        · exact ⟨k, by omega⟩
        · omega
      have hnn : ∀ x ∈ M, (0:ℚ) ≤ ((x:ℚ)+1)/((x:ℚ)-1) := by
        intro x hx
        have := hRq x (hMR hx)
        exact div_nonneg (by linarith) (by linarith)
      have hsplit7 : ∏ x ∈ M, ((x:ℚ)+1)/((x:ℚ)-1)
          ≤ (4/3) * ∏ x ∈ M.erase 7, ((x:ℚ)+1)/((x:ℚ)-1) := by
        by_cases h : 7 ∈ M
        · rw [← Finset.mul_prod_erase M _ h]
          apply le_of_eq
          norm_num
        · rw [Finset.erase_eq_of_notMem h]
          exact le_mul_of_one_le_left (Finset.prod_nonneg hnn) (by norm_num)
      have hX : X = 2 := by
        rw [hXdef, hb1, pow_one]
      have h1 := hZlow
      rw [hX] at h1
      have h2 := hZM.trans (hsplit7.trans (mul_le_mul_of_nonneg_left h7' (by norm_num)))
      have h3 := h1.trans h2
      norm_num at h3
    · have hb2 : 2 ≤ b := by omega
      have h1 : ∏ x ∈ M, ((x:ℚ)+1)/((x:ℚ)-1) ≤ 1 + (4/3)/((2:ℚ)^(b+1) - 2) := by
        refine Pack05Job40.mersenne_bound _ (b+1) (by omega) (fun p hp => ?_)
        obtain ⟨m, hpm, hmo, hbm, _⟩ := hMers p hp
        have := hMne p hp m hpm
        obtain ⟨k, hk⟩ := hmo
        refine ⟨m-1, ?_, ?_, ?_⟩
        · rw [hpm]
          congr 1
          omega
        · exact ⟨k, by omega⟩
        · omega
      have e1 : (2:ℚ)^(b+1) = 2 * X := by
        rw [hXdef, pow_succ]
        ring
      rw [e1] at h1
      have hX4 : (4:ℚ) ≤ X := by
        rw [hXdef]
        calc (4:ℚ) = 2^2 := by norm_num
          _ ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb2
      have h2 : (4/3)/(2*X - 2) < (X^6-1)/(X^7+1) := by
        rw [div_lt_div_iff₀ (by linarith) h7pos]
        have h5' : (4:ℚ)^5 ≤ X^5 := pow_le_pow_left₀ (by norm_num) hX4 5
        have h6' : 1024 * X ≤ X^6 := by
          have := mul_le_mul_of_nonneg_right h5' (show (0:ℚ) ≤ X by linarith)
          rw [pow_succ X 5]
          norm_num at this ⊢
          linarith
        have h7'' : 4 * X^6 ≤ X^7 := by
          have := mul_le_mul_of_nonneg_left hX4 (show (0:ℚ) ≤ X^6 by positivity)
          rw [pow_succ X 6]
          linarith
        have e2 : (X^6-1) * (2*X-2) = 2*X^7 - 2*X^6 - 2*X + 2 := by ring
        rw [e2]
        linarith
      linarith [hZlow, hZM]
  have hp1 : (2^(b+1)-1).Prime := (hP _ (hRP hmem)).1
  have hbp : (b+1).Prime := (Nat.prime_of_pow_sub_one_prime (by omega) hp1).2
  have hb1 : b ≠ 1 := by
    intro h
    have h1 := hPgt _ (hRP hmem)
    rw [h] at h1
    omega
  have hbeven : b % 2 = 0 := by
    have := hbp.eq_two_or_odd
    omega
  have h4b : 4 ∣ b := by
    have hqm : q % 2 = 1 := Nat.odd_iff.mp hqodd
    by_contra hc
    have hb4 : b % 4 = 2 := by omega
    apply h4
    rw [Nat.mul_mod, hb4]
    omega
  have hbne4 : b ≠ 4 := by
    intro hb4
    have hQeq : (2^b+1) * (1+3^e) * (∏ p ∈ P \ R, (p+1))
        = 2^(b+1) * 3^e * ∏ p ∈ P \ R, p := by
      have E' := E
      rw [← Finset.prod_sdiff hRP, ← Finset.prod_sdiff (f := fun p => p) hRP, ← hGX] at E'
      have e1 : 2^(b*q+1) = 2^(b+1) * 2^(b*(q-1)) := by
        rw [← pow_add]
        congr 1
        omega
      rw [e1] at E'
      have hpos : 0 < 2^(b*(q-1)) * ∏ p ∈ R, p := Nat.mul_pos (by positivity) hBpos
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc (2^(b*(q-1)) * ∏ p ∈ R, p) * ((2^b+1) * (1+3^e) * ∏ p ∈ P \ R, (p+1))
          = (G * ∏ p ∈ R, (p+1)) * ((2^b+1) * (1+3^e) * ∏ p ∈ P \ R, (p+1)) := by rw [hdy]
        _ = G * (2^b+1) * (1+3^e) * ((∏ p ∈ P \ R, (p+1)) * ∏ p ∈ R, (p+1)) := by ring
        _ = 2^(b+1) * 2^(b*(q-1)) * 3^e * ((∏ p ∈ P \ R, p) * ∏ p ∈ R, p) := E'
        _ = (2^(b*(q-1)) * ∏ p ∈ R, p) * (2^(b+1) * 3^e * ∏ p ∈ P \ R, p) := by ring
    have e17 : 2^b + 1 = 17 := by
      rw [hb4]
      norm_num
    have e32 : 2^(b+1) = 32 := by
      rw [hb4]
      norm_num
    rw [e17, e32] at hQeq
    obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = P \ R := ⟨_, rfl⟩
    rw [← hQ] at hQeq
    have hQP : ∀ p ∈ Q, p ∈ P := by
      intro p hp
      rw [hQ] at hp
      exact (Finset.mem_sdiff.mp hp).1
    have hQmem : ∀ c : ℕ, c.Prime → ¬ c ∣ 32 → c ≠ 3 → c ∣ 17 * (1+3^e) → c ∈ Q := by
      intro c hc hc32 hc3 hcd
      have h1 : c ∣ 32 * 3^e * ∏ p ∈ Q, p := hQeq ▸ hcd.mul_right _
      rcases hc.dvd_mul.mp h1 with h | h
      · rcases hc.dvd_mul.mp h with h | h
        · exact absurd h hc32
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)) hc3
      · obtain ⟨p, hp, hcp⟩ := hc.prime.exists_mem_finset_dvd h
        have := (Nat.prime_dvd_prime_iff_eq hc (hP p (hQP p hp)).1).mp hcp
        exact this ▸ hp
    have h17 : 17 ∈ Q := hQmem 17 (by norm_num) (by norm_num) (by norm_num) (dvd_mul_right _ _)
    have h5e : 5 ∣ 1 + 3^e :=
      (show 5 ∣ 1 + 3^2 by norm_num).trans
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 2) hm)
    have h5Q : 5 ∈ Q := hQmem 5 (by norm_num) (by norm_num) (by norm_num) (h5e.mul_left _)
    have h17' : 17 ∈ Q.erase 5 := Finset.mem_erase.mpr ⟨by norm_num, h17⟩
    rw [← Finset.mul_prod_erase Q (fun p => p+1) h5Q,
      ← Finset.mul_prod_erase Q (fun p => p) h5Q,
      ← Finset.mul_prod_erase (Q.erase 5) (fun p => p+1) h17',
      ← Finset.mul_prod_erase (Q.erase 5) (fun p => p) h17'] at hQeq
    obtain ⟨Q', hQ'⟩ : ∃ Q' : Finset ℕ, Q' = (Q.erase 5).erase 17 := ⟨_, rfl⟩
    rw [← hQ'] at hQeq
    have hQ'mem : ∀ p ∈ Q', p.Prime ∧ p ≠ 2 ∧ 7 ≤ p := by
      intro p hp
      rw [hQ'] at hp
      have h1 := Finset.mem_of_mem_erase hp
      have h2 := Finset.mem_of_mem_erase h1
      have h3 := Finset.ne_of_mem_erase h1
      have hpP := hQP p h2
      refine ⟨(hP p hpP).1, (hP p hpP).2, ?_⟩
      have h4' := hPgt p hpP
      have h6' : p ≠ 4 := by
        intro h
        have := (hP p hpP).1
        rw [h] at this
        exact absurd this (by norm_num)
      have h7' : p ≠ 6 := by
        intro h
        have := (hP p hpP).1
        rw [h] at this
        exact absurd this (by norm_num)
      omega
    have hred : 27 * (1+3^e) * (∏ p ∈ Q', (p+1)) = 40 * 3^e * ∏ p ∈ Q', p := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 68 by norm_num)
      calc 68 * (27 * (1+3^e) * ∏ p ∈ Q', (p+1))
          = 17 * (1+3^e) * ((5+1) * ((17+1) * ∏ p ∈ Q', (p+1))) := by ring
        _ = 32 * 3^e * (5 * (17 * ∏ p ∈ Q', p)) := hQeq
        _ = 68 * (40 * 3^e * ∏ p ∈ Q', p) := by ring
    have hBodd : ¬ 2 ∣ ∏ p ∈ Q', p := by
      intro h
      obtain ⟨p, hp, h2p⟩ := Nat.prime_two.prime.exists_mem_finset_dvd h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ'mem p hp).1).mp h2p
      exact (hQ'mem p hp).2.1 this.symm
    have h3odd : ¬ 2 ∣ 3^e := by
      intro h
      have := Nat.prime_two.dvd_of_dvd_pow h
      omega
    have h8 : ¬ 8 ∣ ∏ p ∈ Q', (p+1) := by
      rintro ⟨t, ht⟩
      have h1 : 8 * (27 * (1+3^e) * t) = 8 * (5 * 3^e * ∏ p ∈ Q', p) := by
        calc 8 * (27 * (1+3^e) * t) = 27 * (1+3^e) * (8 * t) := by ring
          _ = 40 * 3^e * ∏ p ∈ Q', p := by rw [← ht, hred]
          _ = 8 * (5 * 3^e * ∏ p ∈ Q', p) := by ring
      have h2 := Nat.eq_of_mul_eq_mul_left (show 0 < 8 by norm_num) h1
      have h3 : 2 ∣ 1 + 3^e := by omega
      have h4' : 2 ∣ 5 * 3^e * ∏ p ∈ Q', p := h2 ▸ (h3.mul_left 27).mul_right t
      rcases Nat.prime_two.dvd_mul.mp h4' with h | h
      · rcases Nat.prime_two.dvd_mul.mp h with h | h
        · omega
        · exact h3odd h
      · exact hBodd h
    have hcard : Q'.card ≤ 2 := by
      by_contra hc
      apply h8
      have h1 : ∏ _p ∈ Q', 2 ∣ ∏ p ∈ Q', (p+1) := by
        refine Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)
        have := (hQ'mem p hp).1.eq_two_or_odd.resolve_left (hQ'mem p hp).2.1
        omega
      rw [Finset.prod_const] at h1
      exact (show 8 ∣ 2^Q'.card from
        (show (8:ℕ) = 2^3 by norm_num) ▸ pow_dvd_pow 2 (by omega)).trans h1
    have hAB : 3 * (∏ p ∈ Q', (p+1)) ≤ 4 * ∏ p ∈ Q', p := by
      have hc : Q'.card = 0 ∨ Q'.card = 1 ∨ Q'.card = 2 := by omega
      rcases hc with hc | hc | hc
      · rw [Finset.card_eq_zero.mp hc]
        simp
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
        have h7x := (hQ'mem x (hx ▸ Finset.mem_singleton_self x)).2.2
        rw [hx, Finset.prod_singleton, Finset.prod_singleton]
        omega
      · obtain ⟨x, y, hxy, hx⟩ := Finset.card_eq_two.mp hc
        have h7x := (hQ'mem x (by rw [hx]; simp)).2.2
        have h7y := (hQ'mem y (by rw [hx]; simp)).2.2
        rw [hx, Finset.prod_pair hxy, Finset.prod_pair hxy]
        have h1 : 7 * y ≤ x * y := Nat.mul_le_mul_right _ h7x
        have h2 : x * 7 ≤ x * y := Nat.mul_le_mul_left _ h7y
        have e1 : 3 * ((x+1) * (y+1)) = 3 * (x*y) + 3*x + 3*y + 3 := by ring
        omega
    have h27 : 27 ≤ 3^e := by
      calc 27 = 3^3 := by norm_num
        _ ≤ 3^e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hBp : 0 < ∏ p ∈ Q', p := Finset.prod_pos (fun p hp => (hQ'mem p hp).1.pos)
    have h1 : 120 * 3^e * (∏ p ∈ Q', p) ≤ 108 * (1+3^e) * ∏ p ∈ Q', p := by
      calc 120 * 3^e * (∏ p ∈ Q', p) = 3 * (40 * 3^e * ∏ p ∈ Q', p) := by ring
        _ = 3 * (27 * (1+3^e) * ∏ p ∈ Q', (p+1)) := by rw [hred]
        _ = 27 * (1+3^e) * (3 * ∏ p ∈ Q', (p+1)) := by ring
        _ ≤ 27 * (1+3^e) * (4 * ∏ p ∈ Q', p) := Nat.mul_le_mul_left _ hAB
        _ = 108 * (1+3^e) * ∏ p ∈ Q', p := by ring
    have h2 := Nat.le_of_mul_le_mul_right h1 hBp
    omega
  have hbne8 : b ≠ 8 := by
    intro h
    rw [h] at hbp
    exact absurd hbp (by norm_num)
  have hb12 : 12 ≤ b := by omega
  have hX4096 : (4096:ℚ) ≤ X := by
    rw [hXdef]
    calc (4096:ℚ) = 2^12 := by norm_num
      _ ≤ 2^b := pow_le_pow_right₀ (by norm_num) hb12
  have hsecond : 2^(b+2)-3 ∈ R := by
    by_contra hno
    obtain ⟨p1, hp1def⟩ : ∃ p1, p1 = 2^(b+1)-1 := ⟨_, rfl⟩
    have hp1R : p1 ∈ R := hp1def ▸ hmem
    have hp1M : p1 ∈ M := by
      rw [hM, Finset.mem_filter]
      refine ⟨hp1R, b+1, ?_⟩
      have : 0 < 2^(b+1) := by positivity
      omega
    have hp1q := hRq p1 hp1R
    have hp1odd : p1 % 2 = 1 :=
      (hP p1 (hRP hp1R)).1.eq_two_or_odd.resolve_left (hP p1 (hRP hp1R)).2
    have h2b : 2^b % 3 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k := ⟨b/2, by omega⟩
      rw [hk, pow_mul, Nat.pow_mod]
      norm_num
    have hp13 : p1 % 3 = 1 := by
      have h1 : 2^(b+1) = 2^b * 2 := pow_succ 2 b
      omega
    have hfar : ∀ x ∈ R \ M, f x = p1 → 8 * p1 ≤ x+1 := by
      intro x hx hfx
      have hxR := (Finset.mem_sdiff.mp hx).1
      obtain ⟨_, _, _, htd, _⟩ := hf x hx
      rw [hfx] at htd
      have hxodd : x % 2 = 1 :=
        (hP x (hRP hxR)).1.eq_two_or_odd.resolve_left (hP x (hRP hxR)).2
      have hcop : Nat.Coprime 2 p1 := (Nat.coprime_primes Nat.prime_two
        (hP p1 (hRP hp1R)).1).mpr (Ne.symm (hP p1 (hRP hp1R)).2)
      have h2p : 2 * p1 ∣ x+1 := hcop.mul_dvd_of_dvd_of_dvd (by omega) htd
      obtain ⟨m, hmx⟩ := h2p
      by_contra hc
      have hm4 : m < 4 := by
        by_contra h
        have : 2 * p1 * 4 ≤ 2 * p1 * m := Nat.mul_le_mul_left _ (by omega)
        omega
      have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm' with h | h | h | h
      · rw [h] at hmx
        omega
      · rw [h] at hmx
        apply hno
        have h1 : 2^(b+2) = 2^(b+1) * 2 := pow_succ 2 (b+1)
        have : 0 < 2^(b+1) := by positivity
        have : 2^(b+2) - 3 = x := by omega
        rw [this]
        exact hxR
      · rw [h] at hmx
        have h3x : 3 ∣ x := by omega
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP x (hRP hxR)).1).mp h3x
        exact hP3 x (hRP hxR) this.symm
      · rw [h] at hmx
        exact donor ⟨x, hxR, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, c = fun y =>
        if y = p1 then 4*(p1:ℚ)/(4*(p1:ℚ)-1) else (y:ℚ)/((y:ℚ)-1) := ⟨_, rfl⟩
    have hc1 : ∀ y ∈ R, 1 ≤ c y := by
      intro y hy
      rw [hc]
      dsimp only
      split
      · rw [le_div_iff₀ (by linarith)]
        linarith
      · exact hgen y hy
    have hcf : ∀ x ∈ R \ M, f x ∈ R ∧ ((x:ℚ)+1)/((x:ℚ)-1) ≤ c (f x) := by
      intro x hx
      refine ⟨(hf x hx).2.2.1, ?_⟩
      rw [hc]
      dsimp only
      split
      · rename_i hfx
        have h1 := hfar x hx hfx
        have h2 : 8 * (p1:ℚ) ≤ (x:ℚ)+1 := by exact_mod_cast h1
        have h3 := hRq x (Finset.mem_sdiff.mp hx).1
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · exact hstepB x hx
    have h1 := Pack05Job40.chain_bound R M f c hMR hRge hc1 hcf finj
    rw [← hZ] at h1
    have ec : ∏ y ∈ R, c y
        = 4*(p1:ℚ)/(4*(p1:ℚ)-1) * ∏ y ∈ R.erase p1, (y:ℚ)/((y:ℚ)-1) := by
      rw [← Finset.mul_prod_erase R c hp1R]
      congr 1
      · rw [hc]
        simp
      · refine Finset.prod_congr rfl (fun y hy => ?_)
        rw [hc]
        dsimp only
        rw [if_neg (Finset.ne_of_mem_erase hy)]
    rw [ec, ← Finset.mul_prod_erase R (fun y : ℕ => (y:ℚ)/((y:ℚ)-1)) hp1R,
      ← Finset.mul_prod_erase M (fun y : ℕ => ((y:ℚ)+1)/((y:ℚ)-1)) hp1M] at h1
    have hrest : ∏ x ∈ M.erase p1, ((x:ℚ)+1)/((x:ℚ)-1) ≤ 1 + (4/3)/((2:ℚ)^(b+2) - 2) := by
      refine Pack05Job40.mersenne_bound _ (b+2) (by omega) (fun p hp => ?_)
      have hpM := Finset.mem_of_mem_erase hp
      have hpne := Finset.ne_of_mem_erase hp
      obtain ⟨m, hpm, hmo, hbm, _⟩ := hMers p hpM
      have hmne : m ≠ b+1 := by
        intro h
        rw [h] at hpm
        apply hpne
        omega
      obtain ⟨k, hk⟩ := hmo
      refine ⟨m-1, ?_, ?_, ?_⟩
      · rw [hpm]
        congr 1
        omega
      · exact ⟨k, by omega⟩
      · omega
    have e1 : (2:ℚ)^(b+2) = 4 * X := by
      rw [hXdef, pow_add]
      ring
    rw [e1] at hrest
    have hp1X : (p1:ℚ) = 2*X-1 := by
      have h2 : p1 + 1 = 2^(b+1) := by
        have : 0 < 2^(b+1) := by positivity
        omega
      have h3 : (p1:ℚ) + 1 = 2^(b+1) := by exact_mod_cast h2
      rw [pow_succ, ← hXdef] at h3
      linarith
    have hW : 0 < ∏ y ∈ R.erase p1, (y:ℚ)/((y:ℚ)-1) :=
      Finset.prod_pos (fun y hy =>
        lt_of_lt_of_le zero_lt_one (hgen y (Finset.mem_of_mem_erase hy)))
    obtain ⟨W, hWdef⟩ : ∃ W : ℚ, W = ∏ y ∈ R.erase p1, (y:ℚ)/((y:ℚ)-1) := ⟨_, rfl⟩
    obtain ⟨V, hVdef⟩ : ∃ V : ℚ, V = ∏ x ∈ M.erase p1, ((x:ℚ)+1)/((x:ℚ)-1) := ⟨_, rfl⟩
    rw [← hWdef, ← hVdef] at h1
    rw [← hWdef] at hW
    rw [← hVdef] at hrest
    obtain ⟨C, hCdef⟩ : ∃ C : ℚ, C = 4*(p1:ℚ)/(4*(p1:ℚ)-1) := ⟨_, rfl⟩
    rw [← hCdef] at h1
    have d1 : (0:ℚ) < (p1:ℚ) - 1 := by linarith
    have d2 : (0:ℚ) < (p1:ℚ) := by linarith
    have hC0 : 0 ≤ C := by
      rw [hCdef]
      exact div_nonneg (by linarith) (by linarith)
    have h2 : Z * ((p1:ℚ)/((p1:ℚ)-1)) ≤ ((p1:ℚ)+1)/((p1:ℚ)-1) * V * C := by
      refine le_of_mul_le_mul_right ?_ hW
      calc Z * ((p1:ℚ)/((p1:ℚ)-1)) * W = Z * ((p1:ℚ)/((p1:ℚ)-1) * W) := by ring
        _ ≤ ((p1:ℚ)+1)/((p1:ℚ)-1) * V * (C * W) := h1
        _ = ((p1:ℚ)+1)/((p1:ℚ)-1) * V * C * W := by ring
    have h3 : Z ≤ (1 + 1/(p1:ℚ)) * C * V := by
      have hk : (0:ℚ) < (p1:ℚ)/((p1:ℚ)-1) := div_pos d2 d1
      refine le_of_mul_le_mul_right (h2.trans (le_of_eq ?_)) hk
      have n1 := d1.ne'
      have n2 := d2.ne'
      field_simp
    have hCe : C = 1 + 1/(4*(2*X-1)-1) := by
      have d3 : 4*(2*X-1)-1 ≠ 0 := by
        intro h
        linarith
      rw [hCdef, hp1X, one_add_div d3]
      congr 1
      ring
    have h4' : Z ≤ (1 + 1/(2*X-1)) * (1 + 1/(4*(2*X-1)-1)) * (1 + (4/3)/(4*X-2)) := by
      refine h3.trans ?_
      rw [← hCe, ← hp1X]
      refine mul_le_mul_of_nonneg_left hrest (mul_nonneg ?_ hC0)
      have : (0:ℚ) ≤ 1/(p1:ℚ) := div_nonneg (by norm_num) d2.le
      linarith
    have h5' := Pack05Job40.ineq_large X hX4096
    linarith [hZlow]
  refine ⟨donor, hb12, h4b, hbp, hmem, hsecond, ?_, hdy⟩
  intro k hk
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, pow_zero] at hk
    omega
  obtain ⟨j, hj⟩ := Nat.pow_of_pow_add_prime (a := 2) (by norm_num) hk0 (hk ▸ hbp)
  have hj2 : 2 ≤ j := by
    by_contra h
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with h' | h' <;> (rw [hj, h'] at hk; norm_num at hk; omega)
  obtain ⟨i, hi⟩ : ∃ i, j = i + 2 := ⟨j-2, by omega⟩
  have h16 : b = 16^(2^i) := by
    rw [hk, hj, hi, show (16:ℕ) = 2^4 by norm_num, ← pow_mul]
    congr 1
    rw [pow_add]
    ring
  have h10 : ∀ t : ℕ, 16^(t+1) % 10 = 6 := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have hb10 : b % 10 = 6 := by
    obtain ⟨t, ht⟩ : ∃ t, 2^i = t+1 := ⟨2^i - 1, by
      have : 0 < 2^i := by positivity
      omega⟩
    rw [h16, ht]
    exact h10 t
  obtain ⟨s, hs'⟩ : ∃ s, b + 2 = 10 * s + 8 := ⟨b/10, by omega⟩
  have h11 : 2^(b+2) % 11 = 3 := by
    rw [hs', pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hbig2 : 2^14 ≤ 2^(b+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h11d : 11 ∣ 2^(b+2) - 3 := by omega
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 11)
    (hP _ (hRP hsecond)).1).mp h11d
  omega
