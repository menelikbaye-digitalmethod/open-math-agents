import OMAReductions.R_mo_113959_R1

/-!
# Reducing odd starts to terms coprime to 30

For an odd start above five, a block with least prime factor 3 ends.
After such a block, any terms with least prime factor 5 stay coprime
to 6, so they cannot return to a block with least prime factor 3.
A run with constant least prime factor p cannot last longer than the
exponent of p in the initial value shifted by p. This forces a term
coprime to 30. The two cases split those starts by divisibility by 7.

Source: https://mathoverflow.net/questions/113959/a-function-whose-fixed-points-are-the-primes
-/

-- Credit: @kumagi

namespace OMA.R_mo_113959_R1_H2_R1

open OMA.S_mo_113959

private theorem le_step {n : ℕ} (hn : 2 ≤ n) : n ≤ f n := by
  have h := Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos n)
  unfold f
  omega

private theorem le_iterate {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : n ≤ f^[j] n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_step (hn.trans ih))

private theorem step_shifted {n p : ℕ} (hp : n.minFac = p) :
    f n-p = (p+1)*(n/p-1) := by
  have hmul : p*(n/p) = n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (hp ▸ Nat.minFac_dvd n)
  unfold f
  rw [hp, Nat.sub_sub, Nat.mul_sub_left_distrib, Nat.mul_one,
    Nat.add_mul, one_mul, hmul, Nat.add_comm 1 p]

/-- Iterating with a fixed least prime factor multiplies the shift away from
that factor by \((p+1)/p\) at each step. -/
private theorem fixed_minFac_run (n p r : ℕ) (h : ∀ j < r, (f^[j] n).minFac = p) :
    p^r*(f^[r] n-p) = (p+1)^r*(n-p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpre := ih (fun j hj => h j (by omega))
    have hcur := h r (Nat.lt_succ_self _)
    have hdiv : p*((f^[r] n)/p-1) = f^[r] n-p := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm p]
      rw [Nat.div_mul_cancel (hcur ▸ Nat.minFac_dvd _)]
    rw [Function.iterate_succ_apply', step_shifted hcur, pow_succ, pow_succ]
    calc
      _ = (p+1)*(p^r*(p*((f^[r] n)/p-1))) := by ring
      _ = _ := by rw [hdiv, hpre]; ring

/-- A run of length \(r\) with least prime factor \(p\) requires \(p^r\mid n-p\). -/
private theorem pow_dvd_shift_of_run (n p r : ℕ) (h : ∀ j < r, (f^[j] n).minFac = p) :
    p^r ∣ n-p := by
  have hdiv : p^r ∣ (p+1)^r*(n-p) := ⟨_, (fixed_minFac_run n p r h).symm⟩
  have hco : p.Coprime (p+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right p)
  exact (hco.pow _ _).dvd_of_dvd_mul_left hdiv

/-- For a composite start, the length of a fixed-factor run is bounded by
the exponent of that prime in the shifted starting value. -/
private theorem run_length_le_factorization (n p r : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hr : 0 < r) (h : ∀ j < r, (f^[j] n).minFac = p) :
    r ≤ (n-p).factorization p := by
  have hmin : n.minFac = p := h 0 hr
  have hp : p.Prime := hmin ▸ Nat.minFac_prime (by omega)
  have hlt : p < n := by
    rw [← hmin]
    have hle := Nat.minFac_le (by omega : 0 < n)
    have hne : n.minFac ≠ n := fun he => hnp (he ▸ Nat.minFac_prime (by omega))
    omega
  exact (hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hlt)).mp
    (pow_dvd_shift_of_run n p r h)

private theorem minFac_three_of_odd {n : ℕ} (_hn : 3 ≤ n) (ho : Odd n) (hd : 3 ∣ n) :
    n.minFac = 3 := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hle := Nat.minFac_le_of_dvd (show 2 ≤ 3 by decide) hd
  have hne : n.minFac ≠ 2 := by
    intro hh
    obtain ⟨k,hk⟩ := ho
    obtain ⟨v,hv⟩ : 2 ∣ n := hh ▸ Nat.minFac_dvd n
    omega
  have := hp.two_le
  omega

private theorem odd_base_three (u a : ℕ) (hu : Even u) : Odd (3+a*u) :=
  (by decide : Odd (3 : ℕ)).add_even (hu.mul_left _)

private theorem step_three {j u : ℕ} (hu : Even u) :
    f (3+3^(j+1)*u) = 3+3^j*4*u := by
  have hmin : (3+3^(j+1)*u).minFac = 3 :=
    minFac_three_of_odd (by omega) (odd_base_three _ _ hu)
      (dvd_add (dvd_refl 3) ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans (dvd_mul_right _ _)))
  have hf := step_shifted hmin
  have hsplit : 3+3^(j+1)*u = 3*(1+3^j*u) := by rw [pow_succ]; ring
  have hdiv : (3+3^(j+1)*u)/3 = 1+3^j*u := by rw [hsplit, Nat.mul_div_cancel_left _ (by decide)]
  rw [hdiv, Nat.add_sub_cancel_left] at hf
  have hself : 3 ≤ f (3+3^(j+1)*u) :=
    (show 3 ≤ 3+3^(j+1)*u by omega).trans (le_step (by omega))
  calc
    f (3+3^(j+1)*u) = 3+(f (3+3^(j+1)*u)-3) := by omega
    _ = _ := by rw [hf]; ring

/-- The exact values in the initial block of an odd orbit divisible by three. -/
private theorem three_block_values (k u : ℕ) (hu : Even u) (j : ℕ) (hj : j ≤ k) :
    f^[j] (3+3^k*u) = 3+3^(k-j)*4^j*u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have he : k-j = (k-(j+1))+1 := by omega
    rw [he, show 3^((k-(j+1))+1)*4^j*u = 3^((k-(j+1))+1)*(4^j*u) by ring]
    rw [step_three (hu.mul_left _), pow_succ]
    ring

/-- For an even cofactor coprime to three, the initial block has exactly
the claimed length, and the next term is again odd. -/
private theorem three_block_exact (k u : ℕ) (hu : Even u) (h3 : ¬ 3 ∣ u) :
    (∀ j < k, (f^[j] (3+3^k*u)).minFac = 3) ∧
      ¬ 3 ∣ f^[k] (3+3^k*u) ∧ Odd (f^[k] (3+3^k*u)) := by
  constructor
  · intro j hj
    rw [three_block_values k u hu j hj.le]
    apply minFac_three_of_odd (by omega)
    · rw [Nat.mul_assoc]
      exact odd_base_three _ _ (hu.mul_left _)
    · exact dvd_add (dvd_refl 3)
        ((dvd_pow_self _ (by omega : k-j ≠ 0)).trans
          ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  · rw [three_block_values k u hu k le_rfl, Nat.sub_self, pow_zero, one_mul]
    refine ⟨?_, odd_base_three _ _ hu⟩
    intro hd
    have hdu := (Nat.dvd_add_iff_right (dvd_refl 3)).mpr hd
    exact h3 ((Nat.prime_three.dvd_mul.mp hdu).resolve_left
      (fun hh => (by decide : ¬ 3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow hh)))

private theorem odd_step {n : ℕ} (ho : Odd n) : Odd (f n) := by
  have hm : n = n.minFac*(n/n.minFac) := by
    rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm
  have hodd : Odd (n/n.minFac) := (Nat.odd_mul.mp (hm ▸ ho)).2
  obtain ⟨u, hu⟩ := ho
  obtain ⟨v, hv⟩ := hodd
  exact ⟨u+v, by unfold f; omega⟩

private theorem odd_iterate {n : ℕ} (ho : Odd n) (j : ℕ) : Odd (f^[j] n) := by
  induction j with
  | zero => exact ho
  | succ j ih => rw [Function.iterate_succ_apply']; exact odd_step ih

/-- Every odd start above three admits the explicit decomposition for the
initial block with least prime factor three. -/
private theorem odd_three_block (n : ℕ) (hn : 3 < n) (ho : Odd n) :
    ∃ k u, Even u ∧ ¬ 3 ∣ u ∧ n = 3+3^k*u ∧
      (∀ j ≤ k, f^[j] n = 3+3^(k-j)*4^j*u) ∧
      (∀ j < k, (f^[j] n).minFac = 3) ∧ ¬ 3 ∣ f^[k] n := by
  have hn0 : n-3 ≠ 0 := by omega
  obtain ⟨k,u,h3,hku⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 3 (by decide)
  have h2 : 2 ∣ n-3 := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j-1, by omega⟩
  rw [hku] at h2
  have hu : Even u := by
    apply even_iff_two_dvd.mpr
    exact (Nat.prime_two.dvd_mul.mp h2).resolve_left
      (fun hh => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hh))
  have hstart : n = 3+3^k*u := by omega
  refine ⟨k,u,hu,h3,hstart,?_⟩
  rw [hstart]
  exact ⟨fun j hj => three_block_values k u hu j hj,
    (three_block_exact k u hu h3).1, (three_block_exact k u hu h3).2.1⟩

/-- Every sufficiently large odd orbit has arbitrarily late terms coprime to
six. For a divergent orbit these are composite terms with least prime
factor at least five. -/
private theorem arbitrarily_late_coprime_six (n : ℕ) (hn : 3 < n) (ho : Odd n) (start : ℕ) :
    ∃ j ≥ start, (f^[j] n).Coprime 6 := by
  let m := f^[start] n
  have hm : 3 < m := hn.trans_le (le_iterate (by omega) start)
  have hodd : Odd m := odd_iterate ho start
  obtain ⟨k,u,hu,hu3,hstart,hvalue,hblock,hn3⟩ := odd_three_block m hm hodd
  have hcop3 : (f^[k] m).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hn3).symm
  have hcop2 : (f^[k] m).Coprime 2 := Nat.coprime_two_right.mpr (odd_iterate hodd k)
  refine ⟨k+start, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  exact hcop2.mul_right hcop3

private theorem five_dvd_of_not_coprime_thirty {n : ℕ}
    (h6 : n.Coprime 6) (h30 : ¬n.Coprime 30) : 5 ∣ n := by
  by_contra h5
  have hco5 : n.Coprime 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
  exact h30 (h6.mul_right hco5)

private theorem minFac_five_of_coprime_six {n : ℕ}
    (hn : 5 < n) (h6 : n.Coprime 6) (h5 : 5 ∣ n) : n.minFac = 5 := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hlow := hp.two_le
  have hhigh := Nat.minFac_le_of_dvd (show 2 ≤ 5 by decide) h5
  have h23 (d : ℕ) (hd : d ∣ 6) (hnd : ¬d ∣ 1) : n.minFac ≠ d := by
    intro he
    have hg : d ∣ n.gcd 6 := Nat.dvd_gcd (he ▸ Nat.minFac_dvd n) hd
    exact hnd (h6.gcd_eq_one ▸ hg)
  have h2 := h23 2 (by decide) (by decide)
  have h3 := h23 3 (by decide) (by decide)
  have h4 : n.minFac ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp)
  omega

private theorem step_coprime_six_of_minFac_five {n : ℕ} (h5 : n.minFac = 5) :
    (f n).Coprime 6 := by
  let u := n/5
  have hm : 5*u = n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (h5 ▸ Nat.minFac_dvd n)
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := by omega
    exact (by decide : (0 : ℕ).minFac ≠ 5) (hz ▸ h5)
  have hplus : f n+1 = 6*u := by
    unfold f
    rw [h5]
    change n+u-1+1 = 6*u
    omega
  have hd : (f n).gcd 6 ∣ f n+1 :=
    hplus ▸ ((Nat.gcd_dvd_right (f n) 6).trans (dvd_mul_right 6 u))
  have hone := Nat.dvd_sub hd (Nat.gcd_dvd_left (f n) 6)
  rw [Nat.add_sub_cancel_left] at hone
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hone)

/-- An orbit above five and coprime to six reaches a term coprime to thirty. -/
private theorem eventually_coprime_thirty_of_coprime_six (n : ℕ) (hn : 5 < n) (h6 : n.Coprime 6) :
    ∃ j, (f^[j] n).Coprime 30 := by
  by_contra! h
  have hco (j : ℕ) : (f^[j] n).Coprime 6 := by
    induction j with
    | zero => exact h6
    | succ j ih =>
      have hn' : 5 < f^[j] n := hn.trans_le (le_iterate (by omega) j)
      have h5 := five_dvd_of_not_coprime_thirty ih (h j)
      rw [Function.iterate_succ_apply']
      exact step_coprime_six_of_minFac_five (minFac_five_of_coprime_six hn' ih h5)
  have hn5 : 5 ∣ n := five_dvd_of_not_coprime_thirty h6 (h 0)
  have hnp : ¬n.Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hn5 with hx | hx <;> omega
  let r := (n-5).factorization 5 + 1
  have hr : 0 < r := Nat.succ_pos _
  have hrun : ∀ j < r, (f^[j] n).minFac = 5 := by
    intro j _
    exact minFac_five_of_coprime_six (hn.trans_le (le_iterate (by omega) j)) (hco j)
      (five_dvd_of_not_coprime_thirty (hco j) (h j))
  have hlt := run_length_le_factorization n 5 r (by omega) hnp hr hrun
  dsimp only [r] at hlt
  omega

/-- Every odd orbit starting above five contains arbitrarily late terms
coprime to thirty. A divergent orbit therefore has infinitely many
composite terms with least prime factor at least seven. -/
private theorem arbitrarily_late_coprime_thirty (n : ℕ) (hn : 5 < n) (ho : Odd n) (start : ℕ) :
    ∃ j ≥ start, (f^[j] n).Coprime 30 := by
  obtain ⟨s,hs,h6⟩ := arbitrarily_late_coprime_six n (by omega) ho start
  have hm : 5 < f^[s] n := hn.trans_le (le_iterate (by omega) s)
  obtain ⟨j,hj⟩ := eventually_coprime_thirty_of_coprime_six _ hm h6
  refine ⟨j+s, by omega, ?_⟩
  rwa [Function.iterate_add_apply]


/-- Remaining composite starts whose least prime factor is seven. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → n.Coprime 30 → 7 ∣ n → ¬ n.Prime →
  ∃ j : ℕ, (f^[j] n).Prime

/-- Remaining composite starts with no prime factor below eleven. -/
def H2 : Prop := ∀ n : ℕ, 5 < n → n.Coprime 210 → ¬ n.Prime →
  ∃ j : ℕ, (f^[j] n).Prime

theorem main : H1 → H2 → OMA.R_mo_113959_R1.H2 := by
  intro hseven hlarge n hn hodd hcomposite
  have hn5 : 5 < n := by
    by_contra! h
    have hs : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hs with hs | hs | hs
    · rw [hs] at hcomposite
      exact hcomposite (by decide)
    · rw [hs] at hodd
      exact (by decide : ¬Odd (4 : ℕ)) hodd
    · rw [hs] at hcomposite
      exact hcomposite (by decide)
  obtain ⟨k, _, hcop⟩ := arbitrarily_late_coprime_thirty n hn5 hodd 0
  let m := f^[k] n
  by_cases hp : m.Prime
  · exact ⟨k, hp⟩
  have hm : 5 < m := hn5.trans_le (le_iterate hn.le k)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (f^[j] m).Prime := by
    by_cases h7 : 7 ∣ m
    · exact hseven m hm hcop h7 hp
    · have hco7 := ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm
      exact hlarge m hm (hcop.mul_right hco7) hp
  exact ⟨j+k, by rwa [Function.iterate_add_apply]⟩

end OMA.R_mo_113959_R1_H2_R1
