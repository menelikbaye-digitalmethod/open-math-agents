import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @g7adrian
/-! Follow a supplying prime backwards through shifts. As long as the multiplier is
    two, the only possible prime at depth j is 2^j*(n-1)+1. For an odd core
    prime p dividing k this integer at depth p-2 is divisible by p and bigger
    than p. Thus a path does not need arbitrary depth: it terminates at a
    seed divisor or makes a genuinely larger even jump before that depth.
    A terminal divisor of the fixed core product is bounded without hypotheses. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1_H3_R1

-- A bounded-depth doubling successor divides the variable seed.
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      let b := 2^a*c
      let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
      let m := ∏ l ∈ T, l
      let A := u*(∏ l ∈ T, (1+l))
      let B := (2*b)*m
      let n := A/(A.gcd B)
      let v := B/(A.gcd B)
      let k := (n+1).gcd v
      let P := (n+1)/k
      5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → k.Coprime m →
      (let x := P.minFac
       let y := P/x
       x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
        P=x*y ∧ v=k*((1+x)*(1+y)) ∧
        let W := insert n (insert x (insert y T))
        4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →
      (∃ l ∈ T, n ∣ 1 + l) → 2 ∣ k → k ∣ 2 * b →
      (∃ p ∈ c.primeFactors, p ∣ k ∧ ∃ j : ℕ, 0 < j ∧ j < p-2 ∧
        (2^j*(n-1)+1).Prime ∧ 2^j*(n-1)+1 ∣ 2^a+1) →
      P.minFac ≤ K

-- A multiplier at least four occurs before the forced composite.
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      let b := 2^a*c
      let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)
      let m := ∏ l ∈ T, l
      let A := u*(∏ l ∈ T, (1+l))
      let B := (2*b)*m
      let n := A/(A.gcd B)
      let v := B/(A.gcd B)
      let k := (n+1).gcd v
      let P := (n+1)/k
      5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → k.Coprime m →
      (let x := P.minFac
       let y := P/x
       x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
        P=x*y ∧ v=k*((1+x)*(1+y)) ∧
        let W := insert n (insert x (insert y T))
        4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →
      (∃ l ∈ T, n ∣ 1 + l) → 2 ∣ k → k ∣ 2 * b →
      (∃ p ∈ c.primeFactors, p ∣ k ∧ ∃ j : ℕ, j < p-2 ∧
        (2^j*(n-1)+1).Prime ∧ ∃ l ∈ T, ∃ t : ℕ, 4 ≤ t ∧ Even t ∧
        l+1=t*(2^j*(n-1)+1)) →
      P.minFac ≤ K

theorem fork_finish {P x y v k K : ℕ} (hp : P = x*y) (hv : v = k*((1+x)*(1+y)))
    (hk : 0 < k) (hx : x ≤ K) : P ≤ K*(v/k-P) := by
  rw [hp,hv,Nat.mul_div_cancel_left _ hk, show (1+x)*(1+y)=1+x+y+x*y by ring,Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_right y hx).trans (Nat.mul_le_mul_left K (by omega))


/-- Every prime in `W` either divides the outside numerator or is supplied by a
shifted prime in `W`, with an even multiplier of at least two. -/
theorem supplier {u b q : ℕ} {W : Finset ℕ}
    (hprime : ∀ r ∈ W, Nat.Prime r) (hthree : ∀ r ∈ W, 3 ≤ r)
    (heq : u * (∏ r ∈ W, (1 + r)) = (2 * b) * ∏ r ∈ W, r) (hq : q ∈ W) :
    q ∣ u ∨ ∃ l ∈ W, ∃ t : ℕ, 2 ≤ t ∧ Even t ∧ l + 1 = t * q := by
  have hp := hprime q hq
  have hdiv : q ∣ u * (∏ r ∈ W, (1 + r)) := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _
  rcases hp.dvd_mul.mp hdiv with hu | hw
  · exact Or.inl hu
  right
  obtain ⟨l, hl, t, ht⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ ↦ 1 + r)).mp hw
  have hqo := hp.odd_of_ne_two (by have := hthree q hq; omega)
  have hlo := (hprime l hl).odd_of_ne_two (by have := hthree l hl; omega)
  have he : Even (q * t) := by
    rw [← ht, Nat.add_comm]
    exact hlo.add_one
  have het : Even t := (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr hqo)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨s, hs⟩ := het
  exact ⟨l, hl, t, by omega, ⟨s, hs⟩, by simpa [Nat.add_comm, Nat.mul_comm] using ht⟩

/-- Recover the exact identity from the two H3 quotient definitions, `P = x*y`,
and the given factorization of `v`. No primality or coprimality is needed. -/
theorem identity_of_raw (u b : ℕ) (T : Finset ℕ) {x y : ℕ} :
    let A := u * (∏ r ∈ T, (1 + r))
    let B := (2 * b) * ∏ r ∈ T, r
    let n := A / A.gcd B
    let v := B / A.gcd B
    let k := (n + 1).gcd v
    let P := (n + 1) / k
    x ≠ y → x ≠ n → y ≠ n → x ∉ T → y ∉ T → n ∉ T →
      P = x * y → v = k * ((1 + x) * (1 + y)) →
      let W := insert n (insert x (insert y T))
      u * (∏ r ∈ W, (1 + r)) = (2 * b) * ∏ r ∈ W, r := by
  intro A B n v k P hxy hxn hyn hxT hyT hnT hP hv W
  have hnA : n * A.gcd B = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have hvB : v * A.gcd B = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have hcross : A * v = B * n := calc
    A * v = (n * A.gcd B) * v := congrArg (· * v) hnA.symm
    _ = (v * A.gcd B) * n := by ac_rfl
    _ = B * n := by rw [hvB]
  have hPk : P * k = n + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left (n + 1) v)
  have hn : n ∉ insert x (insert y T) := by simp [Ne.symm hxn, Ne.symm hyn, hnT]
  have hx : x ∉ insert y T := by simp [hxy, hxT]
  dsimp only [W]
  simp only [Finset.prod_insert hn, Finset.prod_insert hx, Finset.prod_insert hyT]
  calc
    _ = A * ((1 + n) * ((1 + x) * (1 + y))) := by dsimp only [A]; ac_rfl
    _ = (A * v) * P := by rw [Nat.add_comm 1 n, ← hPk, hv]; ac_rfl
    _ = _ := by rw [hcross, hP]; dsimp only [B]; ac_rfl

theorem q_zero {n : ℕ} (hn : 1 < n) : (2^0*(n-1)+1) = n := by
  simp only [pow_zero, one_mul]; omega

theorem q_step (n j : ℕ) : (2^(j + 1)*(n-1)+1) + 1 = 2 * (2^j*(n-1)+1) := by
  rw [pow_succ]; ring

/-- The all-two path ends at a multiple of p because 2^(p-1) is 1 modulo p. -/
theorem terminal_dvd {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ n + 1)
    (hn : 1 < n) : p ∣ (2^(p - 2)*(n-1)+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (n : ZMod p) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  have hf := ZMod.pow_card_sub_one_eq_one h2
  rw [show p - 1 = (p - 2) + 1 by omega, pow_succ] at hf
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ n)]
  linear_combination (2 : ZMod p) ^ (p - 2) * hz - hf

/-- A prime on the all-two path either divides the seed or has a supplier
with an even multiplier at least four, strictly before the terminal index. -/
theorem path_dichotomy {p n U : ℕ} {W : Finset ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hd : p ∣ n + 1) (hpn : p < n)
    (hn : 1 < n) (hnP : n.Prime) (hnW : n ∈ W)
    (supply : ∀ j < p - 2, ((2^j*(n-1)+1)).Prime → (2^j*(n-1)+1) ∈ W → n ≤ (2^j*(n-1)+1) →
      (2^j*(n-1)+1) ∣ U ∨ ∃ l ∈ W, l.Prime ∧ ∃ t : ℕ, Even t ∧ 2 ≤ t ∧ l + 1 = t * (2^j*(n-1)+1)) :
    ∃ j < p - 2, ((2^j*(n-1)+1)).Prime ∧ (2^j*(n-1)+1) ∈ W ∧
      ((2^j*(n-1)+1) ∣ U ∨ ∃ l ∈ W, l.Prime ∧ ∃ t : ℕ, Even t ∧ 4 ≤ t ∧ l + 1 = t * (2^j*(n-1)+1)) := by
  by_contra noExit
  have reach : ∀ j ≤ p - 2, ((2^j*(n-1)+1)).Prime ∧ (2^j*(n-1)+1) ∈ W ∧ n ≤ (2^j*(n-1)+1) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [q_zero hn]; exact ⟨hnP, hnW, le_rfl⟩
    | succ j ih =>
      intro hbound
      have hj : j < p - 2 := by omega
      obtain ⟨hP, hW, hle⟩ := ih hj.le
      rcases supply j hj hP hW hle with hU | ⟨l, hlW, hlP, t, he, ht, heq⟩
      · exact (noExit ⟨j, hj, hP, hW, Or.inl hU⟩).elim
      · by_cases h4 : 4 ≤ t
        · exact (noExit ⟨j, hj, hP, hW, Or.inr ⟨l, hlW, hlP, t, he, h4, heq⟩⟩).elim
        · obtain ⟨k, hk⟩ := he
          have ht2 : t = 2 := by omega
          rw [ht2, ← q_step] at heq
          have hl : l = (2^(j + 1)*(n-1)+1) := Nat.add_right_cancel heq
          rw [← hl]
          exact ⟨hlP, hlW, by have := q_step n j; omega⟩
  obtain ⟨hP, _, hle⟩ := reach (p - 2) le_rfl
  have := (Nat.prime_dvd_prime_iff_eq hp hP).mp (terminal_dvd hp hp2 hd hn)
  omega


set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro h1 h2 c hc hcf
  obtain ⟨K1,f1⟩ := h1 c hc hcf
  obtain ⟨K2,f2⟩ := h2 c hc hcf
  set Uc := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨max (1+Uc) (max K1 K2), ?_⟩
  intro a T
  dsimp only
  intro ha hnp hnd hkcop hW hsrc hke hkb hpCore
  rcases hW with ⟨hxy, hxn, hyn, hxT, hyT, hnT, hPxy, hvden, hW4, hWI, hWp⟩
  set b := 2 ^ a * c
  set u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
  set m := ∏ l ∈ T, l
  set A := u * ∏ l ∈ T, (1 + l)
  set B := 2 * b * m
  set g := A.gcd B
  set n := A / g
  set v := B / g
  set k := (n + 1).gcd v
  set P := (n + 1) / k
  set x := P.minFac
  set y := P / x
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc0
  have hu_pos : 0 < u := Finset.prod_pos fun l _ => Nat.add_pos_left Nat.one_pos _
  have hT_pos : 0 < ∏ l ∈ T, (1 + l) := Finset.prod_pos fun l _ => Nat.add_pos_left Nat.one_pos _
  have hm_pos : 0 < m := Finset.prod_pos fun l hl =>
    (hWp l (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)))).1.pos
  have hA_pos : 0 < A := Nat.mul_pos hu_pos hT_pos
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero hb0)) hm_pos
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
  have hn_dvd_A : n ∣ A := ⟨g, by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left A B)]⟩
  have hv_dvd_B : v ∣ B := ⟨g, by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right A B)]⟩
  have hnW : n ∈ insert n (insert x (insert y T)) := Finset.mem_insert_self _ _
  have hxW : x ∈ insert n (insert x (insert y T)) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hyW : y ∈ insert n (insert x (insert y T)) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  let W := insert n (insert x (insert y T))
  have hcore : 0 < Uc := Finset.prod_pos fun _ _ => Nat.add_pos_left Nat.one_pos _
  obtain ⟨p,hpc,hpk⟩ := hpCore
  have hpp := Nat.prime_of_mem_primeFactors hpc
  have hpd := Nat.dvd_of_mem_primeFactors hpc
  have hp2 : 2 < p := by
    have hpne : p ≠ 2 := by rintro rfl; exact hc.not_two_dvd_nat hpd
    have := hpp.two_le; omega
  have hk0 : 0 < k := Nat.gcd_pos_of_pos_left v (Nat.succ_pos n)
  have hn1 : k*P = n+1 := by
    rw [mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left (n+1) v)
  have hnxy : k*(x*y) = n+1 := hPxy ▸ hn1
  have hps : p ∣ n+1 := hpk.trans (Nat.gcd_dvd_left _ _)
  have hx3 := (Finset.mem_Icc.mp (hWI hxW)).1
  have hy3 := (Finset.mem_Icc.mp (hWI hyW)).1
  have hpkle := Nat.le_of_dvd hk0 hpk
  have hkP : 3*k ≤ k*(x*y) := Nat.mul_comm 3 k ▸ Nat.mul_le_mul_left k (by nlinarith)
  have hpn : p < n := by omega
  have hxlt : x < n := by nlinarith [Nat.le_mul_of_pos_left (x*y) hk0, Nat.mul_le_mul_left x hy3]
  have hylt : y < n := by nlinarith [Nat.le_mul_of_pos_left (x*y) hk0, Nat.mul_le_mul_right y hx3]
  have hEqW : u*(∏ l ∈ W, (1+l)) = (2*b)*(∏ l ∈ W, l) := by
    exact identity_of_raw u b T hxy hxn hyn hxT hyT hnT hPxy hvden
  have hor : ∀ q ∈ W, q ∣ u ∨ ∃ l ∈ W, ∃ t : ℕ, 2 ≤ t ∧ Even t ∧ l+1=t*q := by
    intro q hq; exact supplier (fun r hr => (hWp r hr).1) (fun r hr => (Finset.mem_Icc.mp (hWI hr)).1) hEqW hq
  have dich : ∃ j : ℕ, j < p-2 ∧ (2^j*(n-1)+1).Prime ∧
      ((2^j*(n-1)+1 ∣ u) ∨ ∃ l ∈ W, ∃ t : ℕ, 4 ≤ t ∧ Even t ∧ l+1=t*(2^j*(n-1)+1)) := by
    have hpath := path_dichotomy (U := u) hpp hp2 hps hpn hnp.one_lt hnp hnW (by
      intro j _ _ hmem _
      rcases hor _ hmem with hs | ⟨l,hl,t,ht,he,hm⟩
      · exact Or.inl hs
      · exact Or.inr ⟨l,hl,(hWp l hl).1,t,he,ht,hm⟩)
    obtain ⟨j,hj,hq,_,hs|⟨l,hl,_,t,he,ht,hm⟩⟩ := hpath
    · exact ⟨j,hj,hq,Or.inl hs⟩
    · exact ⟨j,hj,hq,Or.inr ⟨l,hl,t,ht,he,hm⟩⟩
  obtain ⟨j,hj,hq,case1|case2⟩ := dich
  · have hnq : n ≤ 2^j*(n-1)+1 := by
      have := Nat.le_mul_of_pos_left (n-1) (show 0 < 2^j by positivity)
      have := hnp.pos; omega
    rw [show u=(1+2^a)*Uc from OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1.u_split (by omega) hc] at case1
    rcases hq.dvd_mul.mp case1 with hseed|hfixed
    · rw [Nat.add_comm 1 (2^a)] at hseed
      have hjpos : 0 < j := by
        by_contra! hh
        have hz : j = 0 := by omega
        rw [hz, pow_zero, one_mul, Nat.sub_add_cancel hnp.pos] at hseed
        exact hnd hseed
      have hb := f1 a T ha hnp hnd hkcop ⟨hxy,hxn,hyn,hxT,hyT,hnT,hPxy,hvden,hW4,hWI,hWp⟩ hsrc hke hkb ⟨p,hpc,hpk,j,hjpos,hj,hq,hseed⟩
      change x ≤ K1 at hb
      exact fork_finish hPxy hvden hk0 (hb.trans (le_trans (le_max_left K1 K2) (le_max_right _ _)))
    · have hnle := hnq.trans (Nat.le_of_dvd hcore hfixed)
      exact fork_finish hPxy hvden hk0 (le_trans (by omega : x ≤ 1+Uc) (le_max_left _ _))
  · obtain ⟨l,hl,t,ht,he,heq⟩ := case2
    have hnq : n ≤ 2^j*(n-1)+1 := by
      have := Nat.le_mul_of_pos_left (n-1) (show 0 < 2^j by positivity)
      have := hnp.pos; omega
    have hbig := Nat.mul_le_mul_right (2^j*(n-1)+1) ht
    have hlt : n < l := by omega
    have hmem : l ∈ T := by
      change l ∈ insert n (insert x (insert y T)) at hl
      simp only [Finset.mem_insert] at hl
      rcases hl with h|h|h|h <;> first | assumption | omega
    have hb := f2 a T ha hnp hnd hkcop ⟨hxy,hxn,hyn,hxT,hyT,hnT,hPxy,hvden,hW4,hWI,hWp⟩ hsrc hke hkb ⟨p,hpc,hpk,j,hj,hq,l,hmem,t,ht,he,heq⟩
    change x ≤ K2 at hb
    exact fork_finish hPxy hvden hk0 (hb.trans (le_trans (le_max_right K1 K2) (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H1_R1_H3_R1
