import OMAReductions.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1

/-! Odd Chebyshev quotients and a Jacobi-symbol obstruction to square traces. -/

open Polynomial Polynomial.Chebyshev

namespace M6Cheb

noncomputable def tr (a n : ℤ) : ℤ := (T ℤ n).eval a

lemma tr_neg (a n : ℤ) : tr a (-n) = tr a n := by
  simp [tr, T_neg]

lemma tr_two (a : ℤ) : tr a 2 = 2*a^2-1 := by
  simp [tr, T_two]

lemma tr_product (a m n : ℤ) :
    2*tr a m*tr a n = tr a (m+n)+tr a (m-n) := by
  simpa [tr] using congrArg (Polynomial.eval a) (T_mul_T ℤ m n)

def oddTrace (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 4*a^2-3
  | k+2 => (4*a^2-2)*oddTrace a (k+1)-oddTrace a k

lemma oddTrace_growth (a : ℤ) (ha : 1 ≤ a) (k : ℕ) :
    1 ≤ oddTrace a k ∧ oddTrace a k ≤ oddTrace a (k+1) := by
  induction k with
  | zero =>
    simp only [oddTrace]
    constructor
    · norm_num
    · nlinarith
  | succ k ih =>
    obtain ⟨hp, hi⟩ := ih
    have hq : 1 ≤ oddTrace a (k+1) := hp.trans hi
    constructor
    · exact hq
    · rw [show k+1+1=k+2 by omega, oddTrace]
      have hm : 0 ≤ (4*a^2-4)*oddTrace a (k+1) :=
        mul_nonneg (by nlinarith) (by linarith)
      nlinarith

lemma oddTrace_residue (a : ℤ) (k : ℕ) :
    ∃ u : ℤ, oddTrace a k = (-1)^k*(2*(k : ℤ)+1)+4*a^2*u := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · exact ⟨0, by simp [oddTrace]⟩
  · refine ⟨1, ?_⟩
    simp only [oddTrace, pow_one, Nat.cast_one]
    ring
  · intro k hk hk1
    obtain ⟨u,hu⟩ := hk
    obtain ⟨v,hv⟩ := hk1
    refine ⟨(4*a^2-2)*v-u-(-1)^k*(2*(k : ℤ)+3), ?_⟩
    rw [oddTrace, hu, hv]
    push_cast
    simp only [pow_add, pow_one, pow_two]
    ring

lemma oddTrace_mod_four (a : ℤ) (k : ℕ) : oddTrace a k % 4 = 1 := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · norm_num [oddTrace]
  · norm_num [oddTrace, Int.sub_emod, Int.mul_emod, pow_two]
  · intro k hk hk1
    rw [oddTrace]
    norm_num [Int.sub_emod, Int.mul_emod, pow_two, hk, hk1]

set_option maxHeartbeats 2000000 in
lemma trace_odd (a : ℤ) (k : ℕ) :
    tr a (2*(k : ℤ)+1) = a*oddTrace a k := by
  refine Nat.twoStepInduction ?_ ?_ ?_ k
  · simp [tr, oddTrace]
  · have h := congrArg (Polynomial.eval a) (T_add_two ℤ 1)
    norm_num [tr, T_one, T_two, oddTrace] at h ⊢
    nlinarith
  · intro k hk hk1
    have h := tr_product a 2 (2*((k+1 : ℕ) : ℤ)+1)
    rw [show 2+(2*((k+1 : ℕ) : ℤ)+1) = 2*((k+2 : ℕ) : ℤ)+1 by push_cast; ring,
      show 2-(2*((k+1 : ℕ) : ℤ)+1) = -(2*(k : ℤ)+1) by push_cast; ring,
      tr_neg, tr_two, hk, hk1] at h
    rw [oddTrace]
    push_cast at h ⊢
    nlinarith

def W (a n : ℕ) : ℕ := (oddTrace (a : ℤ) (n/2)).toNat

lemma W_cast {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    (W a n : ℤ) = oddTrace (a : ℤ) (n/2) := by
  exact Int.toNat_of_nonneg (by
    have := (oddTrace_growth (a : ℤ) (by exact_mod_cast ha) (n/2)).1
    omega)

lemma W_pos {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : 0 < W a n := by
  have h := (oddTrace_growth (a : ℤ) (by exact_mod_cast ha) (n/2)).1
  rw [← W_cast ha n] at h
  omega

lemma W_one (a : ℕ) : W a 1 = 1 := by norm_num [W, oddTrace]

lemma W_mod_four {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : W a n % 4 = 1 := by
  have h := oddTrace_mod_four (a : ℤ) (n/2)
  rw [← W_cast ha n] at h
  omega

lemma trace_factor {a n : ℕ} (ha : 1 ≤ a) (hn : Odd n) :
    tr (a : ℤ) (n : ℤ) = (a : ℤ)*(W a n : ℤ) := by
  have he : (n : ℤ) = 2*((n/2 : ℕ) : ℤ)+1 := by
    obtain ⟨k,hk⟩ := hn
    omega
  rw [he, trace_odd, W_cast ha]

lemma W_index_residue {a n : ℕ} (ha : 1 ≤ a) (hn : n%4=1) :
    ∃ u : ℤ, (W a n : ℤ) = (n : ℤ)+4*(a : ℤ)^2*u := by
  obtain ⟨u,hu⟩ := oddTrace_residue (a : ℤ) (n/2)
  have hk : n/2 = 2*(n/4) := by omega
  have he : 2*((n/2 : ℕ) : ℤ)+1 = n := by omega
  have hs : (-1 : ℤ)^(n/2) = 1 := by rw [hk, pow_mul]; norm_num
  refine ⟨u, ?_⟩
  rw [W_cast ha]
  simpa only [hs, one_mul, he] using hu

lemma W_odd {a : ℕ} (ha : 1 ≤ a) (n : ℕ) : Odd (W a n) := by
  have h := W_mod_four ha n
  exact ⟨W a n/2, by omega⟩

lemma jacobi_add_mul (x k : ℤ) (b : ℕ) :
    jacobiSym (x+k*(b : ℤ)) b = jacobiSym x b := by
  apply jacobiSym.mod_left'
  simp [Int.add_emod]

lemma jacobi_neg_one {b : ℕ} (hb : b%4=1) : jacobiSym (-1) b = 1 := by
  have hbo : Odd b := ⟨b/2, by omega⟩
  rw [jacobiSym.mod_right (-1) hbo]
  norm_num [hb]

lemma jacobi_neg {b : ℕ} (hb : b%4=1) (x : ℤ) :
    jacobiSym (-x) b = jacobiSym x b := by
  rw [show -x=(-1)*x by ring, jacobiSym.mul_left, jacobi_neg_one hb, one_mul]

lemma W_reflect {a n m r : ℕ} (ha : 1 ≤ a)
    (hn : Odd n) (hm : Odd m) (hr : Odd r)
    (he : (n : ℤ)-2*(m : ℤ)=(r : ℤ) ∨
      (n : ℤ)-2*(m : ℤ)=-(r : ℤ)) :
    ∃ c : ℤ, (W a n : ℤ)=-(W a r : ℤ)+c*(W a m : ℤ) := by
  have ht : tr (a : ℤ) ((n : ℤ)-2*(m : ℤ)) = tr (a : ℤ) (r : ℤ) := by
    rcases he with h | h
    · rw [h]
    · rw [h, tr_neg]
  have h := tr_product (a : ℤ) ((n : ℤ)-(m : ℤ)) (m : ℤ)
  rw [show (n : ℤ)-(m : ℤ)+(m : ℤ)=n by ring,
    show (n : ℤ)-(m : ℤ)-(m : ℤ)=(n : ℤ)-2*(m : ℤ) by ring,
    ht, trace_factor ha hn, trace_factor ha hm, trace_factor ha hr] at h
  have heq : (a : ℤ)*((W a n : ℤ)+(W a r : ℤ)) =
      (a : ℤ)*((2*tr (a : ℤ) ((n : ℤ)-(m : ℤ)))*(W a m : ℤ)) := by
    calc
      _ = (a : ℤ)*(W a n : ℤ)+(a : ℤ)*(W a r : ℤ) := by ring
      _ = 2*tr (a : ℤ) ((n : ℤ)-(m : ℤ))*((a : ℤ)*(W a m : ℤ)) := h.symm
      _ = _ := by ring
  have ha0 : (a : ℤ) ≠ 0 := by omega
  have hc := mul_left_cancel₀ ha0 heq
  refine ⟨2*tr (a : ℤ) ((n : ℤ)-(m : ℤ)), ?_⟩
  linarith

lemma W_reflect_jacobi {a n m r : ℕ} (ha : 1 ≤ a)
    (hn : Odd n) (hm : Odd m) (hr : Odd r)
    (he : (n : ℤ)-2*(m : ℤ)=(r : ℤ) ∨
      (n : ℤ)-2*(m : ℤ)=-(r : ℤ)) :
    jacobiSym (W a n : ℤ) (W a m) = jacobiSym (W a r : ℤ) (W a m) := by
  obtain ⟨c,hc⟩ := W_reflect ha hn hm hr he
  rw [hc, jacobi_add_mul, jacobi_neg (W_mod_four ha m)]

set_option maxHeartbeats 2000000 in
lemma W_jacobi (a : ℕ) (ha : 1 ≤ a) (n m : ℕ)
    (hn : Odd n) (hm : Odd m) (hcop : n.Coprime m) :
    jacobiSym (W a n : ℤ) (W a m)=1 := by
  have aux : ∀ s : ℕ, ∀ u v : ℕ, u+v=s → Odd u → Odd v → u.Coprime v →
      jacobiSym (W a u : ℤ) (W a v)=1 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro u v huv hu hv hcv
      have ordered : ∀ x y : ℕ, x+y=s → Odd x → Odd y → x.Coprime y → y<x →
          jacobiSym (W a x : ℤ) (W a y)=1 := by
        intro x y hxy hx hy hc hlt
        have hx2 : x%2=1 := by obtain ⟨k,hk⟩ := hx; omega
        have hy1 : 1 ≤ y := by obtain ⟨k,hk⟩ := hy; omega
        by_cases h2 : 2*y ≤ x
        · let r := x-2*y
          have hr : Odd r := ⟨r/2, by dsimp [r]; omega⟩
          have hc1 : (x-y).Coprime y :=
            (Nat.coprime_sub_self_left (by omega : y ≤ x)).2 hc
          have hc2 : ((x-y)-y).Coprime y :=
            (Nat.coprime_sub_self_left (by omega : y ≤ x-y)).2 hc1
          have heq : r=(x-y)-y := by dsimp [r]; omega
          have hcr : r.Coprime y := by rwa [heq]
          rw [W_reflect_jacobi ha hx hy hr (Or.inl (by dsimp [r]; omega))]
          exact ih (r+y) (by dsimp [r]; omega) r y rfl hr hy hcr
        · let r := 2*y-x
          have hr : Odd r := ⟨r/2, by dsimp [r]; omega⟩
          have hc1 : (x-y).Coprime y :=
            (Nat.coprime_sub_self_left (by omega : y ≤ x)).2 hc
          have hc2 : (y-(x-y)).Coprime y :=
            (Nat.coprime_self_sub_left (by omega : x-y ≤ y)).2 hc1
          have heq : r=y-(x-y) := by dsimp [r]; omega
          have hcr : r.Coprime y := by rwa [heq]
          rw [W_reflect_jacobi ha hx hy hr (Or.inr (by dsimp [r]; omega))]
          exact ih (r+y) (by dsimp [r]; omega) r y rfl hr hy hcr
      rcases lt_trichotomy u v with h | h | h
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four (W_mod_four ha u) (W_odd ha v)]
        exact ordered v u (by omega) hv hu hcv.symm h
      · subst v
        have hu1 : u=1 := by simpa [Nat.Coprime] using hcv
        subst u
        simp [W_one]
      · exact ordered u v huv hu hv hcv h
  exact aux (n+m) n m rfl hn hm hcop

lemma W_mod_divisor {a n d : ℕ} (ha : 1 ≤ a) (hn : n%4=1) (hd : d ∣ a) :
    Nat.ModEq d (W a n) n := by
  obtain ⟨u,hu⟩ := W_index_residue ha hn
  obtain ⟨c,hc⟩ := hd
  have hi : (W a n : ℤ)%(d : ℤ) = (n : ℤ)%(d : ℤ) := by
    rw [hu, hc]
    push_cast
    simp [Int.add_emod, Int.mul_emod, pow_two]
  change W a n % d = n%d
  exact_mod_cast hi

set_option maxHeartbeats 3000000 in
lemma nonresidue_coprime (p b : ℕ) (hp : p.Prime) (hp4 : p%4=1) (hb : 0 < b) :
    ∃ n : ℕ, n%4=1 ∧ n.Coprime p ∧ n.Coprime b ∧ jacobiSym (n : ℤ) p = -1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one (F := ZMod p) hchar
  have ht : jacobiSym (z.val : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p]
    simpa [legendreSym] using hz
  let c : ℕ := ∏ q ∈ b.primeFactors.erase p, q
  have hpc : p.Coprime c := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hprime : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).1
    exact (Nat.coprime_primes hp hprime).2 hqp.symm
  have hpc4 : p.Coprime 4 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) h
    have hpp := hp.two_le
    omega
  let cr := Nat.chineseRemainder (hpc4.mul_right hpc) z.val 1
  let n : ℕ := cr.val
  have hnp : Nat.ModEq p n z.val := cr.prop.1
  have hnc : Nat.ModEq (4*c) n 1 := cr.prop.2
  have hn4 : n%4=1 := by
    have h := hnc.of_dvd (dvd_mul_right 4 c)
    simpa [Nat.ModEq] using h
  have hnJ : jacobiSym (n : ℤ) p = -1 := by
    apply Eq.trans (jacobiSym.mod_left' ?_) ht
    exact_mod_cast (show n%p=z.val%p from hnp)
  have hncp : n.Coprime p := by
    by_contra h
    have hpn : p ∣ n := by
      by_contra hpn
      exact h (hp.coprime_iff_not_dvd.mpr hpn).symm
    have hi : (n : ℤ)%(p : ℤ)=0 :=
      Int.emod_eq_zero_of_dvd (by exact_mod_cast hpn)
    have hj : jacobiSym (n : ℤ) p = 0 := by
      rw [jacobiSym.mod_left, hi, jacobiSym.zero_left hp.one_lt]
    omega
  have hncb : n.Coprime b := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    by_contra h
    obtain ⟨q,hq,hqg⟩ := Nat.exists_prime_and_dvd h
    have hqn : q ∣ n := hqg.trans (Nat.gcd_dvd_left n b)
    have hqb : q ∣ b := hqg.trans (Nat.gcd_dvd_right n b)
    by_cases hqp : q=p
    · subst q
      have hd : p ∣ n.gcd p := Nat.dvd_gcd hqn (dvd_refl p)
      rw [hncp.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    · have hmem : q ∈ b.primeFactors.erase p :=
        Finset.mem_erase.mpr ⟨hqp, Nat.mem_primeFactors.mpr ⟨hq,hqb,hb.ne'⟩⟩
      have hqc : q ∣ c := Finset.dvd_prod_of_mem (fun q : ℕ => q) hmem
      have hmod := hnc.of_dvd (dvd_mul_of_dvd_right hqc 4)
      have hone : n%q=1 := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using hmod
      have hzero : n%q=0 := Nat.mod_eq_zero_of_dvd hqn
      omega
  exact ⟨n,hn4,hncp,hncb,hnJ⟩

set_option maxHeartbeats 3000000 in
lemma prime_square_trace_nonsquare (p b x : ℕ)
    (hp : p.Prime) (hp4 : p%4=1) (hb : 0 < b) :
    tr ((p : ℤ)*(b : ℤ)^2) (p : ℤ) ≠ (x : ℤ)^2 := by
  let a : ℕ := p*b^2
  have ha0 : a ≠ 0 := mul_ne_zero hp.ne_zero (pow_ne_zero 2 hb.ne')
  have ha : 1 ≤ a := by omega
  obtain ⟨n,hn4,hncp,hncb,hnJ⟩ := nonresidue_coprime p b hp hp4 hb
  have hn : Odd n := ⟨n/2, by omega⟩
  have hpo : Odd p := ⟨p/2, by omega⟩
  have hpa : p ∣ a := dvd_mul_right p (b^2)
  have hba : b ∣ a := ⟨p*b, by dsimp [a]; ring⟩
  have hWb := W_mod_divisor ha hn4 hba
  have hWp := W_mod_divisor ha hn4 hpa
  have hcopWb : (W a n).Coprime b := by
    show Nat.gcd (W a n) b=1
    rw [hWb.gcd_eq]
    exact hncb.gcd_eq_one
  have hgb : (b : ℤ).gcd (W a n : ℤ)=1 := by
    simpa [Int.gcd] using hcopWb.symm.gcd_eq_one
  have hpW : jacobiSym (p : ℤ) (W a n)=-1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four hp4 (W_odd ha n)]
    apply Eq.trans (jacobiSym.mod_left' ?_) hnJ
    exact_mod_cast (show W a n % p = n % p from hWp)
  have haW : jacobiSym (a : ℤ) (W a n)=-1 := by
    have he : (a : ℤ)=(p : ℤ)*(b : ℤ)^2 := by simp [a]
    rw [he, jacobiSym.mul_left, jacobiSym.sq_one' hgb, hpW]
    norm_num
  have hpair : jacobiSym (W a p : ℤ) (W a n)=1 :=
    W_jacobi a ha p n hpo hn hncp.symm
  have htrace : jacobiSym (tr (a : ℤ) (p : ℤ)) (W a n)=-1 := by
    rw [trace_factor ha hpo, jacobiSym.mul_left, haW, hpair]
    norm_num
  intro hsq
  have hsq' : tr (a : ℤ) (p : ℤ)=(x : ℤ)^2 := by simpa [a] using hsq
  rw [hsq', jacobiSym.pow_left] at htrace
  nlinarith [sq_nonneg (jacobiSym (x : ℤ) (W a n))]

end M6Cheb

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro p b x hp hp4 hb _
  exact M6Cheb.prime_square_trace_nonsquare p b x hp hp4 hb
