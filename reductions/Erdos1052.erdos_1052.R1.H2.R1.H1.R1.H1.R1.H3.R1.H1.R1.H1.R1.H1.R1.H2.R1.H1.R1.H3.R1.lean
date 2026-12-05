import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Split of the bound for the component without a ternary donor. All primes of the component
are then 1 modulo 3, and the exact dyadic balance leaves a budget just under 2^(-b). A chain
estimate shows that the two primes 2^(b+1)-1 and 2^(b+2)-3 forced by the parent cannot carry
that budget with too few further primes: either 2^(b+3)-1 is not in R, and then R contains
2^(b+3)-7 and 2^(b+4)-15, or R contains 2^(b+3)-1 together with 2^(b+3)-7 or 2^(b+4)-3. So
b = 12 cannot occur, and factor certificates exclude every other b below 200. H1 is the case of
a longer chain, H2 the case of a second Mersenne prime. Neither bound is proved here.
Credit: @benjorgensen02-glitch. The parent split builds on work by @cole-dexter, @drdedge and
@VestigeClub; the chain bound is Graham's. Found while checking an argument by Gemini. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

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

lemma factor_not_prime (d N : ℕ) (hd : d ∣ N) (h1 : 1 < d) (h2 : d < N) : ¬ N.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d hd with h | h <;> omega

lemma ineq_three (X a b c : ℚ) (hX : 4096 ≤ X) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (h : (a+b+c) * X ≤ 995/1000) :
    (1+a) * (1+b) * (1+c) ≤ 1 + (999/1000) / X := by
  have hX0 : (0:ℚ) < X := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℚ, s = a+b+c := ⟨_, rfl⟩
  rw [← hs] at h
  have s0 : 0 ≤ s := by linarith
  have h1 : s ≤ (995/1000) / X := (le_div_iff₀ hX0).mpr h
  have h2 : s ≤ 1/4096 := by
    refine h1.trans ?_
    rw [div_le_div_iff₀ hX0 (by norm_num)]
    linarith
  have hab : a*b+a*c+b*c ≤ s*s := by
    rw [hs]
    nlinarith [mul_nonneg a0 b0, mul_nonneg a0 c0, mul_nonneg b0 c0, mul_self_nonneg a,
      mul_self_nonneg b, mul_self_nonneg c]
  have habc : a*b*c ≤ s*s*s :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) b0 s0) (by linarith) c0
      (mul_nonneg s0 s0)
  have h3 : s*s ≤ s * (1/4096) := mul_le_mul_of_nonneg_left h2 s0
  have h4 : s*s*s ≤ s * (1/4096) * (1/4096) := mul_le_mul h3 h2 s0 (by positivity)
  have e : (1+a) * (1+b) * (1+c) = 1 + s + (a*b+a*c+b*c) + a*b*c := by
    rw [hs]
    ring
  have e2 : (999/1000) / X = (999/995) * ((995/1000) / X) := by ring
  rw [e, e2]
  linarith

lemma ineq_low (X : ℚ) (hX : 4096 ≤ X) : (999/1000) / X < (X^6-1)/(X^7+1) := by
  have hX0 : (0:ℚ) < X := by linarith
  have h7 : (0:ℚ) < X^7 + 1 := by positivity
  have h5 : (4096:ℚ)^6 ≤ X^6 := pow_le_pow_left₀ (by norm_num) hX 6
  have h6 : (100000:ℚ) * X ≤ X^6 * X :=
    mul_le_mul_of_nonneg_right (le_trans (by norm_num) h5) hX0.le
  rw [← pow_succ] at h6
  rw [div_lt_div_iff₀ hX0 h7]
  have e : (X^6-1) * X = X^7 - X := by ring
  rw [e]
  norm_num at h6
  linarith

set_option maxHeartbeats 2000000 in
lemma forced {b q G : ℕ} {R : Finset ℕ} (hb12 : 12 ≤ b) (h4b : 4 ∣ b) (hbp : (b+1).Prime)
    (hq7 : 7 ≤ q) (hGX : G * (2^b+1) = 2^(b*q) + 1)
    (hRp : ∀ p ∈ R, p.Prime) (hRgt : ∀ p ∈ R, 3 < p)
    (hclos : ∀ p ∈ R, ∀ t, t.Prime → 3 < t → t ∣ p+1 → t ∈ R)
    (donor : ¬ ∃ p ∈ R, 3 ∣ p+1)
    (hmem : 2^(b+1)-1 ∈ R) (hsecond : 2^(b+2)-3 ∈ R)
    (hdy : G * (∏ p ∈ R, (p+1)) = 2^(b*(q-1)) * ∏ p ∈ R, p) :
    (2^(b+3)-1 ∉ R → 2^(b+3)-7 ∈ R ∧ 2^(b+4)-15 ∈ R) ∧
    (2^(b+3)-1 ∈ R → 2^(b+3)-7 ∈ R ∨ 2^(b+4)-3 ∈ R) := by
  classical
  have hsplit : b * (q-1) + b = b * q := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hapow : 2^(b*q) = 2^b * 2^(b*(q-1)) := by
    rw [← pow_add, add_comm, hsplit]
  have hXY : G * (2^b+1) = 2^b * 2^(b*(q-1)) + 1 := by rw [hGX, hapow]
  have hX4096n : 4096 ≤ 2^b := by
    calc 4096 = 2^12 := by norm_num
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) hb12
  have hRne2 : ∀ p ∈ R, p ≠ 2 := fun p hp => by
    have := hRgt p hp
    omega
  have hRodd : ∀ p ∈ R, p % 2 = 1 := fun p hp =>
    (hRp p hp).eq_two_or_odd.resolve_left (hRne2 p hp)
  have hR3 : ∀ p ∈ R, p % 3 = 1 := by
    intro p hp
    have h1 : ¬ 3 ∣ p+1 := fun h => donor ⟨p, hp, h⟩
    have h2 : ¬ 3 ∣ p := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hRp p hp)).mp h
      have := hRgt p hp
      omega
    omega
  have hsimple : ∀ t ∈ R, ¬ t * t ∣ 2^(b*(q-1)) * ∏ s ∈ R, s := by
    intro t ht hd
    have htp := hRp t ht
    rw [← Finset.mul_prod_erase R (fun s => s) ht] at hd
    have e1 : 2^(b*(q-1)) * (t * ∏ s ∈ R.erase t, s)
        = t * (2^(b*(q-1)) * ∏ s ∈ R.erase t, s) := by ring
    rw [e1] at hd
    have hd' := Nat.dvd_of_mul_dvd_mul_left htp.pos hd
    rcases htp.dvd_mul.mp hd' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq htp Nat.prime_two).mp (htp.dvd_of_dvd_pow h)
      exact hRne2 t ht this
    · obtain ⟨s, hs', hts⟩ := htp.prime.exists_mem_finset_dvd h
      have hsR := Finset.mem_of_mem_erase hs'
      have := (Nat.prime_dvd_prime_iff_eq htp (hRp s hsR)).mp hts
      exact Finset.ne_of_mem_erase hs' this.symm
  have huniq : ∀ t ∈ R, ∀ x ∈ R, ∀ y ∈ R, t ∣ x+1 → t ∣ y+1 → x = y := by
    intro t ht x hx y hy htx hty
    by_contra hne
    apply hsimple t ht
    rw [← hdy]
    have hsub : ({x, y} : Finset ℕ) ⊆ R := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.mp hz]
        exact hy
    have h1 : t * t ∣ ∏ s ∈ ({x, y} : Finset ℕ), (s+1) := by
      rw [Finset.prod_pair hne]
      exact mul_dvd_mul htx hty
    exact (h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)).mul_left _
  -- rational form of the dyadic balance
  have hRge : ∀ x ∈ R, 2 ≤ x := fun x hx => (hRp x hx).two_le
  have hRq : ∀ x ∈ R, (2:ℚ) ≤ x := fun x hx => by exact_mod_cast hRge x hx
  obtain ⟨X, hXdef⟩ : ∃ X : ℚ, X = 2^b := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℚ, Y = 2^(b*(q-1)) := ⟨_, rfl⟩
  have hX4096 : (4096:ℚ) ≤ X := by
    rw [hXdef]
    exact_mod_cast hX4096n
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
        Finset.prod_le_prod (fun _ _ => zero_le_one)
          (fun x hx => hfac x (Finset.mem_of_mem_erase hx))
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
  have hfex : ∀ x : ℕ, ∃ t : ℕ, x ∈ R \ M → t ∈ R ∧ t ∣ x+1 ∧ 2*t ≤ x+1 := by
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
      have ht2le := ht.two_le
      have htR : t ∈ R := hclos x hxR t ht (by omega) htd
      have h2x : 2 ∣ x+1 := by
        have := hRodd x hxR
        omega
      have hcop : Nat.Coprime 2 t :=
        (Nat.coprime_primes Nat.prime_two ht).mpr (Ne.symm ht2)
      have hle : 2 * t ≤ x+1 :=
        Nat.le_of_dvd (Nat.succ_pos x) (hcop.mul_dvd_of_dvd_of_dvd h2x htd)
      exact ⟨t, fun _ => ⟨htR, htd, hle⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using hfex
  have finj : Set.InjOn f ↑(R \ M) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_coe.mp hx
    have hy' := Finset.mem_coe.mp hy
    obtain ⟨htR, htd, _⟩ := hf x hx'
    obtain ⟨_, htd', _⟩ := hf y hy'
    rw [← hxy] at htd'
    exact huniq (f x) htR x (Finset.mem_sdiff.mp hx').1 y (Finset.mem_sdiff.mp hy').1 htd htd'
  have hgen : ∀ y ∈ R, (1:ℚ) ≤ (y:ℚ)/((y:ℚ)-1) := by
    intro y hy
    have := hRq y hy
    rw [le_div_iff₀ (by linarith)]
    linarith
  -- a node y without the parent 2y-1 only has parents of size at least 8y-1
  have hcut : ∀ T : Finset ℕ, T ⊆ R → (∀ y ∈ T, 2*y-1 ∉ R) →
      Z ≤ (∏ x ∈ M, ((x:ℚ)+1)/((x:ℚ)-1)) *
        ∏ y ∈ T, (4*(y:ℚ)/(4*(y:ℚ)-1)) * (((y:ℚ)-1)/(y:ℚ)) := by
    intro T hTR hT
    obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℚ, κ = fun y : ℕ =>
        (4*(y:ℚ)/(4*(y:ℚ)-1)) * (((y:ℚ)-1)/(y:ℚ)) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, c = fun y : ℕ =>
        if y ∈ T then 4*(y:ℚ)/(4*(y:ℚ)-1) else (y:ℚ)/((y:ℚ)-1) := ⟨_, rfl⟩
    have hc1 : ∀ y ∈ R, 1 ≤ c y := by
      intro y hy
      rw [hc]
      dsimp only
      split
      · have := hRq y hy
        rw [le_div_iff₀ (by linarith)]
        linarith
      · exact hgen y hy
    have hcf : ∀ x ∈ R \ M, f x ∈ R ∧ ((x:ℚ)+1)/((x:ℚ)-1) ≤ c (f x) := by
      intro x hx
      obtain ⟨htR, htd, hle⟩ := hf x hx
      have hxR := (Finset.mem_sdiff.mp hx).1
      refine ⟨htR, ?_⟩
      have h1 := hRq _ htR
      have h2 := hRq x hxR
      rw [hc]
      dsimp only
      split
      · rename_i hfT
        have hfar : 8 * f x ≤ x+1 := by
          have hcop : Nat.Coprime 2 (f x) := (Nat.coprime_primes Nat.prime_two
            (hRp _ htR)).mpr (Ne.symm (hRne2 _ htR))
          have h2x : 2 ∣ x+1 := by
            have := hRodd x hxR
            omega
          obtain ⟨m, hmx⟩ := hcop.mul_dvd_of_dvd_of_dvd h2x htd
          by_contra hcon
          have hm4 : m < 4 := by
            by_contra h
            have : 2 * f x * 4 ≤ 2 * f x * m := Nat.mul_le_mul_left _ (by omega)
            omega
          have hx3 := hR3 x hxR
          have ht3 := hR3 _ htR
          have hm' : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
          rcases hm' with h | h | h | h
          · rw [h] at hmx
            omega
          · rw [h] at hmx
            apply hT _ hfT
            have : 2 * f x - 1 = x := by omega
            rw [this]
            exact hxR
          · rw [h] at hmx
            omega
          · rw [h] at hmx
            omega
        have h3 : 8 * (f x : ℚ) ≤ (x:ℚ)+1 := by exact_mod_cast hfar
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · have h3 : 2 * (f x : ℚ) ≤ (x:ℚ)+1 := by exact_mod_cast hle
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
    have h1 := chain_bound R M f c hMR hRge hc1 hcf finj
    rw [← hZ] at h1
    have ec : ∏ y ∈ R, c y = (∏ y ∈ R, (y:ℚ)/((y:ℚ)-1)) * ∏ y ∈ T, κ y := by
      have e1 : ∀ y ∈ R, c y = (y:ℚ)/((y:ℚ)-1) * (if y ∈ T then κ y else 1) := by
        intro y hy
        have h2 := hRq y hy
        have n1 : (y:ℚ) ≠ 0 := by
          intro h
          linarith
        have n2 : (y:ℚ)-1 ≠ 0 := by
          intro h
          linarith
        have n3 : 4*(y:ℚ)-1 ≠ 0 := by
          intro h
          linarith
        rw [hc, hκ]
        dsimp only
        split
        · field_simp
        · rw [mul_one]
      rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, Finset.prod_ite_mem,
        Finset.inter_eq_right.mpr hTR]
    have hW : 0 < ∏ y ∈ R, (y:ℚ)/((y:ℚ)-1) :=
      Finset.prod_pos (fun y hy => lt_of_lt_of_le zero_lt_one (hgen y hy))
    rw [ec] at h1
    have h2 : Z ≤ (∏ x ∈ M, ((x:ℚ)+1)/((x:ℚ)-1)) * ∏ y ∈ T, κ y := by
      refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) hW
      ring
    rw [hκ] at h2
    exact h2
  -- the Mersenne primes outside a given set have large exponent
  have hrest : ∀ F : Finset ℕ, F ⊆ M → ∀ j0 : ℕ, 2 ≤ j0 →
      (∀ p ∈ M, p ∉ F → ∀ m, p+1 = 2^m → m.Prime → Odd m → b < m → j0 < m) →
      ∏ x ∈ M, ((x:ℚ)+1)/((x:ℚ)-1)
        ≤ (1 + (4/3)/((2:ℚ)^j0 - 2)) * ∏ x ∈ F, ((x:ℚ)+1)/((x:ℚ)-1) := by
    intro F hFM j0 hj0 hfar
    rw [← Finset.prod_sdiff hFM]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun x hx => ?_))
    · refine mersenne_bound _ j0 hj0 (fun p hp => ?_)
      obtain ⟨hpM, hpF⟩ := Finset.mem_sdiff.mp hp
      have hpR := hMR hpM
      have hp3 := hRgt p hpR
      have hpM' := hpM
      rw [hM, Finset.mem_filter] at hpM'
      obtain ⟨_, m, hpm⟩ := hpM'
      have hm1 : m ≠ 1 := by
        intro h
        rw [h] at hpm
        omega
      have hm2 : m ≠ 2 := by
        intro h
        rw [h] at hpm
        omega
      have hpe : 2^m - 1 = p := by omega
      have hmp : m.Prime := (Nat.prime_of_pow_sub_one_prime hm1 (hpe.symm ▸ hRp p hpR)).2
      have hbm : b < m := by
        have h1 : 2^b < 2^m := by
          have := hbig p hpR
          omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      have hmo := hmp.odd_of_ne_two hm2
      have hlt := hfar p hpM hpF m hpm hmp hmo hbm
      obtain ⟨k, hk⟩ := hmo
      refine ⟨m-1, ?_, ⟨k, by omega⟩, by omega⟩
      rw [hpm]
      congr 1
      omega
    · have := hRq x (hMR (hFM hx))
      exact div_nonneg (by linarith) (by linarith)
  -- the explicit primes
  have hP1 : 1 ≤ 2^(b+1) := Nat.one_le_two_pow
  have e1 : 2^(b+1) = 2 * 2^b := by rw [pow_succ]; ring
  have e2 : 2^(b+2) = 4 * 2^b := by rw [pow_add]; ring
  have e3 : 2^(b+3) = 8 * 2^b := by rw [pow_add]; ring
  have e4 : 2^(b+4) = 16 * 2^b := by rw [pow_add]; ring
  have hp1M : 2^(b+1)-1 ∈ M := by
    rw [hM, Finset.mem_filter]
    exact ⟨hmem, b+1, by omega⟩
  have cast_sub : ∀ k c : ℕ, c ≤ k * 2^b → ((k * 2^b - c : ℕ) : ℚ) = (k:ℚ) * X - c := by
    intro k c h
    rw [Nat.cast_sub h, hXdef]
    push_cast
    ring
  have q1 : ((2^(b+1)-1 : ℕ) : ℚ) = 2*X-1 := by
    have : 2^(b+1)-1 = 2 * 2^b - 1 := by omega
    rw [this, cast_sub 2 1 (by omega)]
    norm_num
  have q2 : ((2^(b+2)-3 : ℕ) : ℚ) = 4*X-3 := by
    have : 2^(b+2)-3 = 4 * 2^b - 3 := by omega
    rw [this, cast_sub 4 3 (by omega)]
    norm_num
  have q3 : ((2^(b+3)-7 : ℕ) : ℚ) = 8*X-7 := by
    have : 2^(b+3)-7 = 8 * 2^b - 7 := by omega
    rw [this, cast_sub 8 7 (by omega)]
    norm_num
  have qm : ((2^(b+3)-1 : ℕ) : ℚ) = 8*X-1 := by
    have : 2^(b+3)-1 = 8 * 2^b - 1 := by omega
    rw [this, cast_sub 8 1 (by omega)]
    norm_num
  have hZgt : 1 + (999/1000) / X < Z := by
    have := ineq_low X hX4096
    linarith
  have small : ∀ u d k : ℚ, 0 < d → u * X ≤ k * d → (u / d) * X ≤ k := by
    intro u d k hd h
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    exact h
  have B1 : (2*X-1+1)/(2*X-1-1) = X/(X-1) := by
    rw [div_eq_div_iff (by intro h; linarith) (by intro h; linarith)]
    ring
  have V2 : X/(X-1) * ((4*(4*X-3)/(4*(4*X-3)-1)) * ((4*X-3-1)/(4*X-3)))
      = 1 + 13/(16*X-13) := by
    have n1 : X - 1 ≠ 0 := by intro h; linarith
    have n2 : 4*X - 3 ≠ 0 := by intro h; linarith
    have n3 : 16*X - 13 ≠ 0 := by intro h; linarith
    have e5 : 4*(4*X-3)-1 = 16*X-13 := by ring
    have e6 : 4*X-3-1 = 4*(X-1) := by ring
    rw [e5, e6, one_add_div n3, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero n1 (mul_ne_zero n3 n2)) n3]
    ring
  have V3 : X/(X-1) * ((4*(8*X-7)/(4*(8*X-7)-1)) * ((8*X-7-1)/(8*X-7)))
      = 1 + 29/(32*X-29) := by
    have n1 : X - 1 ≠ 0 := by intro h; linarith
    have n2 : 8*X - 7 ≠ 0 := by intro h; linarith
    have n3 : 32*X - 29 ≠ 0 := by intro h; linarith
    have e5 : 4*(8*X-7)-1 = 32*X-29 := by ring
    have e6 : 8*X-7-1 = 8*(X-1) := by ring
    rw [e5, e6, one_add_div n3, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero n1 (mul_ne_zero n3 n2)) n3]
    ring
  have Vm : (8*X-1+1)/(8*X-1-1) * ((4*(8*X-1)/(4*(8*X-1)-1)) * ((8*X-1-1)/(8*X-1)))
      = 1 + 5/(32*X-5) := by
    have n1 : 8*X - 1 - 1 ≠ 0 := by intro h; linarith
    have n2 : 8*X - 1 ≠ 0 := by intro h; linarith
    have n3 : 32*X - 5 ≠ 0 := by intro h; linarith
    have e5 : 4*(8*X-1)-1 = 32*X-5 := by ring
    have e6 : 8*X-1+1 = 8*X := by ring
    rw [e5, e6, one_add_div n3, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero n1 (mul_ne_zero n3 n2)) n3]
    ring
  have hκ0 : ∀ y ∈ R, 0 ≤ (4*(y:ℚ)/(4*(y:ℚ)-1)) * (((y:ℚ)-1)/(y:ℚ)) := by
    intro y hy
    have := hRq y hy
    exact mul_nonneg (div_nonneg (by linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))
  -- without a second Mersenne prime two exponents higher
  have noM : 2^(b+3)-1 ∉ R → ∀ y : ℕ, y ∈ R → 2*y-1 ∉ R →
      ∀ a : ℚ, 0 ≤ a → a * X ≤ 910/1000 →
      X/(X-1) * ((4*(y:ℚ)/(4*(y:ℚ)-1)) * (((y:ℚ)-1)/(y:ℚ))) = 1 + a → False := by
    intro hno y hy hy2 a a0 ha hval
    have h1 := hcut {y} (by simpa using hy) (fun z hz => by
      rw [Finset.mem_singleton.mp hz]
      exact hy2)
    rw [Finset.prod_singleton] at h1
    have h2 := hrest {2^(b+1)-1} (by simpa using hp1M) (b+4) (by omega) (by
      intro p hpM hpF m hpm _ hmo hbm
      have hne1 : m ≠ b+1 := by
        intro h
        apply hpF
        rw [Finset.mem_singleton]
        rw [h] at hpm
        omega
      have hne3 : m ≠ b+3 := by
        intro h
        apply hno
        rw [h] at hpm
        have : 2^(b+3)-1 = p := by omega
        rw [this]
        exact hMR hpM
      obtain ⟨k, hk⟩ := hmo
      obtain ⟨l, hl⟩ := h4b
      omega)
    rw [Finset.prod_singleton, q1, B1] at h2
    have e5 : (2:ℚ)^(b+4) = 16 * X := by
      rw [hXdef, pow_add]
      ring
    rw [e5] at h2
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (hκ0 y hy))
    rw [mul_assoc, hval] at h3
    have hc : (4/3)/(16*X-2) * X ≤ 84/1000 :=
      small _ _ _ (by linarith) (by linarith)
    have h4' := ineq_three X a ((4/3)/(16*X-2)) 0 hX4096 a0
      (div_nonneg (by norm_num) (by linarith)) le_rfl (by linarith)
    have e6 : (1 + (4/3)/(16*X-2)) * (1+a) = (1+a) * (1 + (4/3)/(16*X-2)) * (1+0) := by ring
    rw [e6] at h3
    linarith
  have A1 : 2^(b+3)-1 ∉ R → 2^(b+3)-7 ∈ R := by
    intro hno
    by_contra h3
    have h2y : 2*(2^(b+2)-3)-1 ∉ R := by
      have : 2*(2^(b+2)-3)-1 = 2^(b+3)-7 := by omega
      rw [this]
      exact h3
    have ha : 13/(16*X-13) * X ≤ 814/1000 := small _ _ _ (by linarith) (by linarith)
    refine noM hno _ hsecond h2y (13/(16*X-13)) (div_nonneg (by norm_num) (by linarith))
      (by linarith) ?_
    rw [q2]
    exact V2
  have A2 : 2^(b+3)-1 ∉ R → 2^(b+4)-15 ∈ R := by
    intro hno
    by_contra h4'
    have h3 := A1 hno
    have h2y : 2*(2^(b+3)-7)-1 ∉ R := by
      have : 2*(2^(b+3)-7)-1 = 2^(b+4)-15 := by omega
      rw [this]
      exact h4'
    have ha : 29/(32*X-29) * X ≤ 907/1000 := small _ _ _ (by linarith) (by linarith)
    refine noM hno _ h3 h2y (29/(32*X-29)) (div_nonneg (by norm_num) (by linarith))
      (by linarith) ?_
    rw [q3]
    exact V3
  refine ⟨fun h => ⟨A1 h, A2 h⟩, fun hmm => ?_⟩
  by_contra hcon
  obtain ⟨h3, hr⟩ := not_or.mp hcon
  have hb3 : (b+3).Prime := (Nat.prime_of_pow_sub_one_prime (by omega) (hRp _ hmm)).2
  have hbmod : b % 3 = 1 := by
    have n1 : ¬ 3 ∣ b+1 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hbp).mp h
      omega
    have n3 : ¬ 3 ∣ b+3 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb3).mp h
      omega
    omega
  have hne : 2^(b+2)-3 ≠ 2^(b+3)-1 := by omega
  have hmmM : 2^(b+3)-1 ∈ M := by
    rw [hM, Finset.mem_filter]
    exact ⟨hmm, b+3, by omega⟩
  have hne1 : 2^(b+1)-1 ≠ 2^(b+3)-1 := by omega
  have h1 := hcut {2^(b+2)-3, 2^(b+3)-1} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hsecond
    · rw [Finset.mem_singleton.mp hz]
      exact hmm) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have : 2*(2^(b+2)-3)-1 = 2^(b+3)-7 := by omega
      rw [this]
      exact h3
    · rw [Finset.mem_singleton.mp hz]
      have : 2*(2^(b+3)-1)-1 = 2^(b+4)-3 := by omega
      rw [this]
      exact hr)
  rw [Finset.prod_pair hne] at h1
  have h2 := hrest {2^(b+1)-1, 2^(b+3)-1} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hp1M
    · rw [Finset.mem_singleton.mp hz]
      exact hmmM) (b+6) (by omega) (by
    intro p hpM hpF m hpm hmp hmo hbm
    have m1 : m ≠ b+1 := by
      intro h
      apply hpF
      rw [h] at hpm
      have : p = 2^(b+1)-1 := by omega
      rw [this]
      exact Finset.mem_insert_self _ _
    have m3 : m ≠ b+3 := by
      intro h
      apply hpF
      rw [h] at hpm
      have : p = 2^(b+3)-1 := by omega
      rw [this]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have m5 : m ≠ b+5 := by
      intro h
      have h3m : 3 ∣ m := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp h3m
      omega
    obtain ⟨k, hk⟩ := hmo
    obtain ⟨l, hl⟩ := h4b
    omega)
  rw [Finset.prod_pair hne1, q1, qm, B1] at h2
  rw [q2, qm] at h1
  have e5 : (2:ℚ)^(b+6) = 64 * X := by
    rw [hXdef, pow_add]
    ring
  rw [e5] at h2
  have k2 := hκ0 _ hsecond
  have km := hκ0 _ hmm
  rw [q2] at k2
  rw [qm] at km
  have h4' := h1.trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg k2 km))
  have e6 : ∀ s t u v w : ℚ, s * (t * u) * (v * w) = (t * v) * (u * w) * s := by
    intro s t u v w
    ring
  rw [e6, V2, Vm] at h4'
  have ha : 13/(16*X-13) * X ≤ 814/1000 := small _ _ _ (by linarith) (by linarith)
  have hb' : 5/(32*X-5) * X ≤ 157/1000 := small _ _ _ (by linarith) (by linarith)
  have hc : (4/3)/(64*X-2) * X ≤ 21/1000 := small _ _ _ (by linarith) (by linarith)
  have h5' := ineq_three X (13/(16*X-13)) (5/(32*X-5)) ((4/3)/(64*X-2)) hX4096
    (div_nonneg (by norm_num) (by linarith)) (div_nonneg (by norm_num) (by linarith))
    (div_nonneg (by norm_num) (by linarith)) (by linarith)
  linarith

/-- Factor certificates below 200. -/
lemma small_index (b : ℕ) (h12 : 12 ≤ b) (h200 : b < 200) (h4b : 4 ∣ b) (hbp : (b+1).Prime) :
    b = 12 ∨ b = 16 ∨ ¬ (2^(b+1)-1).Prime ∨ ¬ (2^(b+2)-3).Prime := by
  have c28 : ¬ (2^(28+2)-3).Prime :=
    factor_not_prime 23 _ (by norm_num) (by norm_num) (by norm_num)
  have c36 : ¬ (2^(36+2)-3).Prime :=
    factor_not_prime 11 _ (by norm_num) (by norm_num) (by norm_num)
  have c40 : ¬ (2^(40+2)-3).Prime :=
    factor_not_prime 47 _ (by norm_num) (by norm_num) (by norm_num)
  have c52 : ¬ (2^(52+1)-1).Prime :=
    factor_not_prime 6361 _ (by norm_num) (by norm_num) (by norm_num)
  have c60 : ¬ (2^(60+2)-3).Prime :=
    factor_not_prime 37 _ (by norm_num) (by norm_num) (by norm_num)
  have c72 : ¬ (2^(72+2)-3).Prime :=
    factor_not_prime 23 _ (by norm_num) (by norm_num) (by norm_num)
  have c88 : ¬ (2^(88+2)-3).Prime :=
    factor_not_prime 1823 _ (by norm_num) (by norm_num) (by norm_num)
  have c96 : ¬ (2^(96+2)-3).Prime :=
    factor_not_prime 11 _ (by norm_num) (by norm_num) (by norm_num)
  have c100 : ¬ (2^(100+2)-3).Prime :=
    factor_not_prime 2549927 _ (by norm_num) (by norm_num) (by norm_num)
  have c108 : ¬ (2^(108+2)-3).Prime :=
    factor_not_prime 743 _ (by norm_num) (by norm_num) (by norm_num)
  have c112 : ¬ (2^(112+2)-3).Prime :=
    factor_not_prime 613 _ (by norm_num) (by norm_num) (by norm_num)
  have c136 : ¬ (2^(136+2)-3).Prime :=
    factor_not_prime 11 _ (by norm_num) (by norm_num) (by norm_num)
  have c148 : ¬ (2^(148+1)-1).Prime :=
    factor_not_prime 86656268566282183151 _ (by norm_num) (by norm_num) (by norm_num)
  have c156 : ¬ (2^(156+2)-3).Prime :=
    factor_not_prime 11 _ (by norm_num) (by norm_num) (by norm_num)
  have c172 : ¬ (2^(172+1)-1).Prime :=
    factor_not_prime 730753 _ (by norm_num) (by norm_num) (by norm_num)
  have c180 : ¬ (2^(180+1)-1).Prime :=
    factor_not_prime 43441 _ (by norm_num) (by norm_num) (by norm_num)
  have c192 : ¬ (2^(192+2)-3).Prime :=
    factor_not_prime 2699 _ (by norm_num) (by norm_num) (by norm_num)
  have c196 : ¬ (2^(196+2)-3).Prime :=
    factor_not_prime 11 _ (by norm_num) (by norm_num) (by norm_num)
  have hlist : b = 12 ∨ b = 16 ∨ b = 28 ∨ b = 36 ∨ b = 40 ∨ b = 52 ∨ b = 60 ∨ b = 72 ∨ b = 88 ∨ b = 96 ∨ b = 100 ∨ b = 108 ∨ b = 112 ∨ b = 136 ∨ b = 148 ∨ b = 156 ∨ b = 172 ∨ b = 180 ∨ b = 192 ∨ b = 196 := by
    obtain ⟨k, hk⟩ := h4b
    have k1 : 3 ≤ k := by omega
    have k2 : k < 50 := by omega
    interval_cases k <;> subst hk <;> first | omega | exact absurd hbp (by norm_num)
  rcases hlist with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · subst h
    exact Or.inr (Or.inr (Or.inr c28))
  · subst h
    exact Or.inr (Or.inr (Or.inr c36))
  · subst h
    exact Or.inr (Or.inr (Or.inr c40))
  · subst h
    exact Or.inr (Or.inr (Or.inl c52))
  · subst h
    exact Or.inr (Or.inr (Or.inr c60))
  · subst h
    exact Or.inr (Or.inr (Or.inr c72))
  · subst h
    exact Or.inr (Or.inr (Or.inr c88))
  · subst h
    exact Or.inr (Or.inr (Or.inr c96))
  · subst h
    exact Or.inr (Or.inr (Or.inr c100))
  · subst h
    exact Or.inr (Or.inr (Or.inr c108))
  · subst h
    exact Or.inr (Or.inr (Or.inr c112))
  · subst h
    exact Or.inr (Or.inr (Or.inr c136))
  · subst h
    exact Or.inr (Or.inr (Or.inl c148))
  · subst h
    exact Or.inr (Or.inr (Or.inr c156))
  · subst h
    exact Or.inr (Or.inr (Or.inl c172))
  · subst h
    exact Or.inr (Or.inr (Or.inl c180))
  · subst h
    exact Or.inr (Or.inr (Or.inr c192))
  · subst h
    exact Or.inr (Or.inr (Or.inr c196))

/-- The component whose chain from the first Mersenne prime has at least four primes. -/
def H1 : Prop :=
  ∃V : ℕ, ∀n b q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    800<n.factorization 3 → n.factorization 3%4=2 →
    padicValNat 2 n%4≠2 → padicValNat 2 n%18≠9 →
    q.Prime → 7≤q → padicValNat 2 n=b*q →
    let G := ((2^b)^q+1)/(2^b+1)
    ∀R : Finset ℕ, (R⊆n.primeFactors ∧ (∀p∈R,3<p) ∧ 5∉R ∧
      (∀r, r.Prime → 3<r → r∣G → r∈R) ∧
      (∀p∈R, ∀t, t.Prime → 3<t → t∣p+1 → t∈R) ∧
      (∀p∈R, ¬p∣(2^b+1)*(1+3^(n.factorization 3))) ∧
      (∀p∈R, ∃r∈R, r∣G ∧ orderOf (-(((2:ℕ)^b : ℕ) : ZMod r))=q ∧ q∣r-1 ∧
        Relation.ReflTransGen (fun s t => s∈R ∧ t∈R ∧ t<s ∧ t∣s+1) r p)) → (¬(∃p∈R,3∣p+1) ∧ 12≤b ∧ 4∣b ∧ (b+1).Prime ∧
      2^(b+1)-1∈R ∧ 2^(b+2)-3∈R ∧ (∀k : ℕ, b≠2^k) ∧
      G*(∏p∈R,(p+1))=2^(b*(q-1))*(∏p∈R,p)) → 200≤b → 2^(b+3)-1∉R → 2^(b+3)-7∈R →
      2^(b+4)-15∈R → q≤V

/-- The component containing a second Mersenne prime two exponents above the first. -/
def H2 : Prop :=
  ∃V : ℕ, ∀n b q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    800<n.factorization 3 → n.factorization 3%4=2 →
    padicValNat 2 n%4≠2 → padicValNat 2 n%18≠9 →
    q.Prime → 7≤q → padicValNat 2 n=b*q →
    let G := ((2^b)^q+1)/(2^b+1)
    ∀R : Finset ℕ, (R⊆n.primeFactors ∧ (∀p∈R,3<p) ∧ 5∉R ∧
      (∀r, r.Prime → 3<r → r∣G → r∈R) ∧
      (∀p∈R, ∀t, t.Prime → 3<t → t∣p+1 → t∈R) ∧
      (∀p∈R, ¬p∣(2^b+1)*(1+3^(n.factorization 3))) ∧
      (∀p∈R, ∃r∈R, r∣G ∧ orderOf (-(((2:ℕ)^b : ℕ) : ZMod r))=q ∧ q∣r-1 ∧
        Relation.ReflTransGen (fun s t => s∈R ∧ t∈R ∧ t<s ∧ t∣s+1) r p)) → (¬(∃p∈R,3∣p+1) ∧ 12≤b ∧ 4∣b ∧ (b+1).Prime ∧
      2^(b+1)-1∈R ∧ 2^(b+2)-3∈R ∧ (∀k : ℕ, b≠2^k) ∧
      G*(∏p∈R,(p+1))=2^(b*(q-1))*(∏p∈R,p)) → 200≤b → 2^(b+3)-1∈R → (b+3).Prime → b%12=4 →
      (2^(b+3)-7∈R ∨ 2^(b+4)-3∈R) → q≤V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨V1, h1⟩ := h1
  obtain ⟨V2, h2⟩ := h2
  refine ⟨max V1 V2, ?_⟩
  intro n b q hn hs he hm h4 h18 hq h7 hab G R layer bal
  have hbal := bal
  obtain ⟨donor, hb12, h4b, hbp, hmem, hsecond, hpow, hdy⟩ := hbal
  have lay := layer
  obtain ⟨hsub, hgt, _, _, hclos, _, _⟩ := lay
  have hRp : ∀ p ∈ R, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hGX : G * (2^b+1) = 2^(b*q) + 1 := by
    have hd : 2^b+1 ∣ (2^b)^q + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow (2^b) 1 hqodd
      simpa using this
    show ((2^b)^q+1)/(2^b+1) * (2^b+1) = 2^(b*q) + 1
    rw [Nat.div_mul_cancel hd, ← pow_mul]
  have F := forced hb12 h4b hbp h7 hGX hRp hgt hclos donor hmem hsecond hdy
  have hb200 : 200 ≤ b := by
    by_contra hc
    rcases small_index b hb12 (by omega) h4b hbp with h | h | h | h
    · have no : 2^(b+3)-1 ∉ R := by
        intro h'
        have := hRp _ h'
        rw [h] at this
        norm_num at this
      have := hRp _ (F.1 no).1
      rw [h] at this
      norm_num at this
    · exact hpow 4 (by rw [h]; norm_num)
    · exact h (hRp _ hmem)
    · exact h (hRp _ hsecond)
  by_cases hmm : 2^(b+3)-1 ∈ R
  · have hb3 : (b+3).Prime := (Nat.prime_of_pow_sub_one_prime (by omega) (hRp _ hmm)).2
    have hmod : b % 12 = 4 := by
      have n1 : ¬ 3 ∣ b+1 := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hbp).mp h
        omega
      have n3 : ¬ 3 ∣ b+3 := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb3).mp h
        omega
      omega
    exact (h2 n b q hn hs he hm h4 h18 hq h7 hab R layer bal hb200 hmm hb3 hmod
      (F.2 hmm)).trans (le_max_right _ _)
  · exact (h1 n b q hn hs he hm h4 h18 hq h7 hab R layer bal hb200 hmm (F.1 hmm).1
      (F.1 hmm).2).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
