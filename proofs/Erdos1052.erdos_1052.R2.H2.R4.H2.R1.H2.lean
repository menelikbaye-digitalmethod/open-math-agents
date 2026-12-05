import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1

/-!
On the tower, bounded expansion forces the exponent of the power-of-two
majorant to grow by exactly the expected amount at every sufficiently late
stage. Such an expansion requires a Mersenne prime whose exponent belongs
to a short interval. Periodicity produces late stages where every integer
in that interval is composite.
-/

namespace Tower1052

-- The weight counts the twos after recursively replacing odd primes by their successors.
private theorem weight_exists : ∃ H : ℕ → ℕ, H 1 = 0 ∧ H 2 = 1 ∧
    (∀ a b, a ≠ 0 → b ≠ 0 → H (a*b) = H a + H b) ∧
    (∀ q : ℕ, q.Prime → 3 ≤ q → H q = H ((q+1)/2) + 1) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ) : ℕ :=
    if h : 3 ≤ p then
      (((p+1)/2).primeFactorsList.attach.map (fun q =>
        child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).sum + 1
    else 1
  let w : ℕ → ℕ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) := WellFounded.fix_eq _ _ _
  let H (n : ℕ) := (n.primeFactorsList.map w).sum
  have hp (q : ℕ) (hq : q.Prime) : H q = w q := by
    simp [H,Nat.primeFactorsList_prime hq]
  refine ⟨H, by simp [H], ?_, ?_, ?_⟩
  · rw [hp 2 Nat.prime_two, hw]; rfl
  · intro a b ha hb
    dsimp [H]
    rw [((Nat.perm_primeFactorsList_mul ha hb).map w).sum_eq]
    simp
  · intro q hq h
    rw [hp q hq, hw]
    simp [step,h,H]

private theorem half_double {q : ℕ} (hq : q.Prime) (h : 3 ≤ q) :
    q+1 = 2*((q+1)/2) := by
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
  omega

private theorem dominates (H : ℕ → ℕ) (h1 : H 1 = 0) (h2 : H 2 = 1)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → H (a*b) = H a + H b)
    (hp : ∀ q : ℕ, q.Prime → 3 ≤ q → H q = H ((q+1)/2) + 1) (n : ℕ) :
    n ≤ 2^(H n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h1,h2]
    by_cases hprime : n.Prime
    · rw [hp _ hprime (by omega), pow_succ]
      have := ih ((n+1)/2) (by omega)
      have := half_double hprime (by omega)
      omega
    · obtain ⟨a,ha,ha1,han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hprime
      obtain ⟨b, rfl⟩ := ha
      have hb : 0 < b := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hn
      have hb' : b < a*b := by nlinarith
      rw [hm a b (by omega) hb.ne', pow_add]
      exact Nat.mul_le_mul (ih a han) (ih b hb')

private def excess (a A : ℕ) := if a < A then A-a+1 else 0

private theorem excess_mul {a b A B : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (hA : 0 < A) (hB : 0 < B) :
    excess (a*b) (A*B) ≤ excess a A * B + excess b B * A := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : (a+x)*(b+y) = a*b+(x*b+a*y+x*y) := by ring
  unfold excess
  rw [he]
  simp only [Nat.add_sub_cancel_left]
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y; simp
    · simp [show 0 < y by omega]
      split_ifs <;> nlinarith
  · by_cases hy : y = 0
    · subst y
      simp [show 0 < x by omega]
      split_ifs <;> nlinarith
    · simp [show 0 < x by omega,show 0 < y by omega]
      nlinarith

private theorem close_factor {a b A B U : ℕ} (hb : b ≤ B) (hB : 0 < B)
    (h : (A*B-a*b)*U ≤ A*B) : (A-a)*U ≤ A := by
  apply Nat.le_of_mul_le_mul_right _ hB
  calc (A-a)*U*B = (A-a)*B*U := by ring
       _ ≤ (A*B-a*b)*U := by
         apply Nat.mul_le_mul_right
         rw [Nat.sub_mul]
         exact Nat.sub_le_sub_left (Nat.mul_le_mul_left a hb) _
       _ ≤ A*B := h

private theorem estimate (H : ℕ → ℕ) (h1 : H 1 = 0) (h2 : H 2 = 1)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → H (a*b) = H a + H b)
    (hp : ∀ q : ℕ, q.Prime → 3 ≤ q → H q = H ((q+1)/2) + 1)
    (hd : ∀ n, n ≤ 2^(H n)) (M C : ℕ)
    (gap : ∀ d : ℕ, M ≤ d → d ≤ M+C → ¬ d.Prime) (n : ℕ) (hn : 0 < n)
    (hc : (2^(H n)-n)*2^M ≤ 2^(H n)) :
    excess n (2^(H n)) * (M * 2^(M+C)) ≤ 2^(H n) * (2 * H n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 2
    · interval_cases n <;> simp [h1,h2,excess]
    by_cases hq : n.Prime
    · let z := (n+1)/2
      let A := 2^(H z)
      have hnz : n+1 = 2*z := half_double hq (by omega)
      have he : H n = H z + 1 := hp n hq (by omega)
      have hcap : 2^(H n) = 2*A := by rw [he, pow_succ]; exact Nat.mul_comm _ _
      have hz : z ≤ A := hd z
      rw [hcap] at hc ⊢
      by_cases hex : z = A
      · have hh : 2*A-n = 1 := by omega
        have hmle : M ≤ H n := by
          apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          rw [hh,one_mul] at hc
          rwa [hcap]
        have hmers : (mersenne (H n)).Prime := by
          have heq : mersenne (H n) = n := by
            change 2^H n - 1 = n
            omega
          rwa [heq]
        have hl : M+C < H n := by
          by_contra! e
          exact gap _ hmle e hmers.of_mersenne
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hl.le
        rw [excess,if_pos (by omega),hh]
        calc 2 * (M * 2^(M+C)) ≤ 2 * (H n * 2^(H n)) := by gcongr
             _ = 2*A*(2*H n) := by rw [← hcap]; ring
      · have hz' : z < A := by omega
        have hdiff : 2*(A-z) ≤ 2*A-n := by omega
        have hclose : (A-z)*2^M ≤ A := by
          have hh := (Nat.mul_le_mul_right (2^M) hdiff).trans hc
          rw [Nat.mul_assoc] at hh
          omega
        have hi := ih z (by omega) (by omega) hclose
        change excess z A * _ ≤ A * _ at hi
        rw [excess, if_pos hz'] at hi
        have hex' : excess n (2*A) = 2*(A-z+1) := by
          rw [excess,if_pos (by omega)]; omega
        rw [hex',Nat.mul_assoc,he]
        nlinarith
    · obtain ⟨a,ha,ha1,han⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hq
      obtain ⟨b,rfl⟩ := ha
      have hb : 0 < b := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hn
      have hb' : b < a*b := by nlinarith
      let A := 2^(H a)
      let B := 2^(H b)
      have hA : 0 < A := pow_pos (by decide) _
      have hB : 0 < B := pow_pos (by decide) _
      have he := hm a b (by omega) hb.ne'
      rw [he,pow_add] at hc ⊢
      have ia := ih a han (by omega) (close_factor (hd b) hB hc)
      have ib := ih b hb' hb (close_factor (a := b) (b := a) (A := B) (B := A) (hd a) hA
        (by rw [Nat.mul_comm b a, Nat.mul_comm B A]; exact hc))
      let K := M*2^(M+C)
      change excess a A * K ≤ A*(2*H a) at ia
      change excess b B * K ≤ B*(2*H b) at ib
      change excess (a*b) (A*B)*K ≤ A*B*(2*(H a+H b))
      calc _ ≤ (excess a A * B + excess b B * A) * K :=
              Nat.mul_le_mul_right _ (excess_mul (hd a) (hd b) hA hB)
           _ = (excess a A*K)*B + (excess b B*K)*A := by ring
           _ ≤ (A*(2*H a))*B + (B*(2*H b))*A := by gcongr
           _ = _ := by ring

-- Repeat the residues of a whole finite block at a larger tower index.
private theorem prime_gap {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (C N : ℕ) :
    ∃ i ≥ N, ∀ d : ℕ, L*p^i ≤ d → d ≤ L*p^i+C → ¬ d.Prime := by
  let j := N+1
  let m := L*p^j
  let T := (m+C).factorial
  have hT : 0 < T := Nat.factorial_pos _
  have hdvd : p ∣ m := dvd_mul_of_dvd_right (dvd_pow_self p (by simp [j])) L
  have hm : 0 < m := Nat.mul_pos hL (pow_pos hp.pos _)
  have hpm : p ≤ m := Nat.le_of_dvd hm hdvd
  have hbig : 1 < p^T := one_lt_pow₀ hp.one_lt hT.ne'
  have hinc : m < m*p^T := by nlinarith
  refine ⟨j+T,by dsimp [j]; omega,?_⟩
  intro d hlo hhi
  have he : L*p^(j+T) = m*p^T := by simp only [pow_add,m,Nat.mul_assoc]
  rw [he] at hlo hhi
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hlo
  have ht : t ≤ C := by omega
  by_cases h : p ∣ m+t
  · have hpt := (Nat.dvd_add_right hdvd).mp h
    exact Nat.not_prime_of_dvd_of_lt (dvd_add (dvd_mul_of_dvd_left hdvd _) hpt)
      hp.two_le (by omega)
  · have hcop := hp.coprime_iff_not_dvd.mpr h
    have h0 : 0 < (m+t).totient := Nat.totient_pos.mpr (by omega)
    obtain ⟨v,hv⟩ := Nat.dvd_factorial h0
      (le_trans (Nat.totient_le (m+t)) (show m+t ≤ m+C by omega))
    have hpow : p^T ≡ 1 [MOD m+t] := by
      change p ^ (m+C).factorial ≡ 1 [MOD m+t]
      rw [hv,pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop).pow v
    have hcong : m*p^T+t ≡ m+t [MOD m+t] := by
      simpa using (hpow.mul_left m).add_right t
    exact Nat.not_prime_of_dvd_of_lt
      (Nat.modEq_zero_iff_dvd.mp (hcong.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))
      (by have := hp.two_le; omega) (by omega)

private theorem level {p M : ℕ} (hodd : Odd p) (hp : 1 < p) (hM : 0 < M) :
    ∃ q : ℕ, (2^M+1)*q = 2^(M*p)+1 ∧
      q < 2^(M*(p-1)) ∧ 2^(M*(p-1)) < 2*q ∧
      (2^(M*(p-1))-q)*2^M ≤ 2^(M*(p-1)) ∧
      2^(M*(p-1)) ≤ (2^M+1)*(2^(M*(p-1))-q+1) := by
  have hd : 2^M+1 ∣ 2^(M*p)+1 := by
    simpa only [pow_mul,one_pow] using hodd.nat_add_dvd_pow_add_pow (2^M) 1
  obtain ⟨q,hq⟩ := hd
  let A := 2^M
  let V := 2^(M*(p-1))
  have hA : 1 < A := one_lt_pow₀ (by decide) hM.ne'
  have hV : 1 < V := one_lt_pow₀ (by decide) (mul_ne_zero hM.ne' (by omega))
  have hs : M*p = M + M*(p-1) := by
    rw [← mul_one_add]; congr 1; omega
  have he : (A+1)*q = A*V+1 := by simpa only [hs,pow_add,A,V] using hq.symm
  have hqv : q < V := by
    by_contra! h
    have := Nat.mul_le_mul_left (A+1) h
    nlinarith
  have hqpos : 0 < q := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at he
  have he' : (A+1)*(V-q)+1 = V := by
    have h : V-q+q = V := Nat.sub_add_cancel hqv.le
    have := congrArg ((A+1)*·) h
    nlinarith
  refine ⟨q,hq.symm,hqv,?_,?_,?_⟩
  · change V < 2*q
    by_contra! h
    have hh := Nat.mul_le_mul_left A h
    nlinarith [show q ≤ A*q by nlinarith]
  · change (V-q)*A ≤ V
    nlinarith
  · change V ≤ (A+1)*(V-q+1)
    nlinarith

private theorem weight_test (H : ℕ → ℕ) (h1 : H 1 = 0) (h2 : H 2 = 1)
    (hm : ∀ a b, a ≠ 0 → b ≠ 0 → H (a*b) = H a + H b)
    (hp : ∀ q : ℕ, q.Prime → 3 ≤ q → H q = H ((q+1)/2) + 1)
    (hd : ∀ n, n ≤ 2^(H n)) :
    ∃ f : ℕ →* ℕ, (∀ n, n ≠ 0 → f n = 2^(H n)) ∧ f 2 = 2 ∧
      (∀ n, n ≤ f n) ∧ (∀ q, Nat.Prime q → 3 ≤ q → f q ≤ f (1+q)) := by
  let F (n : ℕ) := if n = 0 then 0 else 2^(H n)
  let f : ℕ →* ℕ := {
    toFun := F
    map_one' := by simp [F,h1]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [ha,F]
      by_cases hb : b = 0
      · simp [hb,F]
      simp [F,ha,hb,mul_ne_zero ha hb,hm a b ha hb,pow_add] }
  have hf (n : ℕ) (hn : n ≠ 0) : f n = 2^(H n) := if_neg hn
  refine ⟨f,hf,by simp [hf,h2],?_,?_⟩
  · intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · rw [hf n hn.ne']; exact hd n
  · intro q hq h
    have hhalf := half_double hq h
    rw [hf q hq.ne_zero, hf (1+q) (by omega), Nat.add_comm 1 q, hhalf,
      hm 2 _ (by decide) (by omega),h2,hp q hq h]
    simp [Nat.add_comm]

private theorem incompatible {M C p q : ℕ} (hM : 0 < M) (hC : 4*(p-1) < 2^C)
    (hlt : q < 2^(M*(p-1)))
    (hv : 2^(M*(p-1)) ≤ (2^M+1)*(2^(M*(p-1))-q+1))
    (hest : excess q (2^(M*(p-1))) * (M*2^(M+C)) ≤ 2^(M*(p-1))*(2*(M*(p-1)))) :
    False := by
  let A := 2^M
  let V := 2^(M*(p-1))
  let U := V-q+1
  have hA : 0 < A := pow_pos (by decide) _
  have hU : 0 < U := Nat.succ_pos _
  rw [excess,if_pos hlt,pow_add] at hest
  change U*(M*(A*2^C)) ≤ V*(2*(M*(p-1))) at hest
  have hv' : V ≤ (2*A)*U :=
    hv.trans (Nat.mul_le_mul_right U (show A+1 ≤ 2*A by omega))
  have hb : (U*M*A)*2^C ≤ (U*M*A)*(4*(p-1)) := calc
    _ = U*(M*(A*2^C)) := by ring
    _ ≤ V*(2*(M*(p-1))) := hest
    _ ≤ ((2*A)*U)*(2*(M*(p-1))) := Nat.mul_le_mul_right _ hv'
    _ = _ := by ring
  exact (Nat.not_le_of_gt hC) (Nat.le_of_mul_le_mul_left hb (by positivity))

private theorem solve : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H2 := by
  classical
  intro c _ _ k p hp ho
  by_contra! hall
  obtain ⟨H,h1,h2,hm,hpstep⟩ := weight_exists
  have hd := dominates H h1 h2 hm hpstep
  obtain ⟨f,hf,hf2,hdom,hstep⟩ := weight_test H h1 h2 hm hpstep hd
  let L := 2^k
  let m (i : ℕ) := L*p^i
  let u (i : ℕ) := 2^(m i)+1
  let N (i : ℕ) := m i*(p-1)
  let D (i : ℕ) := H (u i)-m i
  have hL : 0 < L := pow_pos (by decide) _
  have hmpos (i : ℕ) : 0 < m i := Nat.mul_pos hL (pow_pos hp.pos _)
  have hu (i : ℕ) : 0 < u i := Nat.succ_pos _
  have hle (i : ℕ) : m i ≤ H (u i) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((show 2^(m i) ≤ u i from Nat.le_succ _).trans (hd _))
  have hD (i : ℕ) : H (u i) = m i + D i := by dsimp [D]; have := hle i; omega
  have hmnext (i : ℕ) : m (i+1) = m i*p := by simp only [m,pow_succ,Nat.mul_assoc]
  have hN (i : ℕ) : m (i+1) = m i + N i := by
    rw [hmnext]; dsimp [N]; rw [← mul_one_add]; congr 1; have := hp.one_lt; omega
  have stages (i : ℕ) : ∃ q : ℕ, 0 < q ∧ H (u (i+1)) = H (u i)+H q ∧ N i ≤ H q ∧
      q < 2^(N i) ∧ (2^(N i)-q)*2^(m i) ≤ 2^(N i) ∧
      2^(N i) ≤ (2^(m i)+1)*(2^(N i)-q+1) := by
    obtain ⟨q,hq,hl,hh,hclose,hv⟩ := level ho hp.one_lt (hmpos i)
    have hq0 : 0 < q := by omega
    have he : u (i+1) = u i*q := by simpa only [u,hmnext] using hq.symm
    refine ⟨q,hq0,by rw [he,hm _ _ (hu _).ne' hq0.ne'],?_,hl,hclose,hv⟩
    by_contra! hlt
    have hh' := Nat.pow_le_pow_right (by decide : 0 < 2) (show H q + 1 ≤ N i by omega)
    rw [pow_succ] at hh'
    change 2^(N i) < 2*q at hh
    have := hd q
    omega
  have hmono : Monotone D := by
    apply monotone_nat_of_le_succ
    intro i
    obtain ⟨q,_,he,hg,_⟩ := stages i
    rw [hD (i+1),hD i,hN] at he
    omega
  let K := 4*f c*f (2^L+1)
  have hb (i : ℕ) : D i ≤ K := by
    have hdiv : 2^L+1 ∣ u i := by
      simpa only [u,m,pow_mul,one_pow] using (ho.pow (n := i)).nat_add_dvd_pow_add_pow (2^L) 1
    let x := u i / (2^L+1)
    have hex : x*(2^L+1) = u i := Nat.div_mul_cancel hdiv
    have htest : f x ≤ 2*f c*x := (hall i).1 f hf2 hdom hstep
    have hx : x ≤ u i := Nat.div_le_self _ _
    have hux : u i ≤ 2*2^(m i) := by dsimp [u]; have := Nat.one_le_two_pow (n := m i); omega
    have hh : 2^(m i)*2^(D i) ≤ 2^(m i)*K := calc
      _ = f (u i) := by rw [hf _ (hu _).ne',hD,pow_add]
      _ = f x * f (2^L+1) := by rw [← map_mul,hex]
      _ ≤ (2*f c*(2*2^(m i)))*f (2^L+1) :=
        Nat.mul_le_mul_right _ (htest.trans (Nat.mul_le_mul_left _ (hx.trans hux)))
      _ = _ := by dsimp [K]; ring
    exact (D i).lt_two_pow_self.le.trans (Nat.le_of_mul_le_mul_left hh (by positivity))
  let P (v : ℕ) := ∃ i, D i = v
  obtain ⟨j,hj⟩ := Nat.findGreatest_spec (P := P) (hb 0) (show P (D 0) from ⟨0,rfl⟩)
  have hmax (i : ℕ) : D i ≤ D j := by
    rw [hj]
    exact Nat.le_findGreatest (P := P) (hb i) ⟨i,rfl⟩
  let C := 4*p
  obtain ⟨i,hji,hgap⟩ := prime_gap hp hL C j
  obtain ⟨q,hq,he,_,hlt,hclose,hv⟩ := stages i
  have de : D (i+1) = D i := le_antisymm ((hmax _).trans (hmono hji))
    (hmono (Nat.le_succ _))
  rw [hD (i+1),hD i,hN,de] at he
  have eqN : H q = N i := by omega
  have est := estimate H h1 h2 hm hpstep hd (m i) C hgap q hq (by rwa [eqN])
  rw [eqN] at est
  have hC : 4*(p-1) < 2^C := lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)) C.lt_two_pow_self
  exact incompatible (hmpos i) hC hlt hv est

end Tower1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1.H2 :=
  Tower1052.solve
