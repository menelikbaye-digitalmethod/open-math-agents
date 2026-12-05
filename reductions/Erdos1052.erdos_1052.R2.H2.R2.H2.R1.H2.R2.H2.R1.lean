import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

/-!
# Pure-dyadic vs. branching-parent split for higher-arity `gcd(k, m) > 1` forks

Reduction of `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H2`:
from `¬ k.Coprime m` (`k = (n + 1).gcd v`, `m = ∏ l ∈ T, l`), we unconditionally construct:
1. A prime divisor `z ∈ T` with `2 * z ∣ k` (`z < n`, forcing `1 + x < n` and `1 + y < n`).
2. `n ∣ u * ∏ l ∈ T, (1 + l)`. The `n ∣ u` branch is eliminated outright with the core-only
   bound `Uc + 1` where `Uc = ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)`.
3. In the remaining case `n ∣ ∏ l ∈ T, (1 + l)`, some `t ∈ T.erase z` satisfies `2 * n ∣ 1 + t`
   (`z < n < t`, `2 ≤ T.card`, `5 ≤ W.card`). Splitting `ordCompl[2] (1 + t) / n` yields:
   - `H1`: pure dyadic parent `1 + t = 2 ^ (1 + t).factorization 2 * n`.
   - `H2`: branching parent with an odd prime `w ≠ n` dividing `ordCompl[2] (1 + t) / n`,
     forcing `2 * (n * w) ∣ 1 + t` and `w ∣ c ∨ w ∈ (T.erase z).erase t`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R1

open scoped BigOperators

/-- A product of distinct primes in a Finset is squarefree. -/
lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime) :
    Squarefree (∏ s ∈ T, s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ t ∈ s, t.Prime := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime x (∏ t ∈ s, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs t ht).dvd_iff_eq hx.ne_one).mp hd ▸ ht)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- A prime not dividing `c` that divides `c * ∏ s ∈ S, s` lies in `S`. -/
lemma mem_S_of_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hpnc : ¬ p ∣ c)
    (hdvd : p ∣ c * ∏ s ∈ S, s) : p ∈ S := by
  have hcop : Nat.Coprime p c := hp.coprime_iff_not_dvd.mpr hpnc
  have hprod : p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨s, hsS, hps⟩ := (hp.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hprod
  have hEq : p = s := ((hS s hsS).dvd_iff_eq hp.ne_one).mp hps |>.symm
  exact hEq ▸ hsS

/-- A prime whose square divides `c * ∏ s ∈ S, s` must divide `c`. -/
lemma dvd_c_of_sq_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hsq : p * p ∣ c * ∏ s ∈ S, s) : p ∣ c := by
  by_contra hpnc
  have hcop : Nat.Coprime (p * p) c :=
    (hp.coprime_iff_not_dvd.mpr hpnc).mul_left (hp.coprime_iff_not_dvd.mpr hpnc)
  have hprod : p * p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hsq
  exact hp.not_isUnit (squarefree_prod_primes hS p hprod)

/-- Pure dyadic parent case: `z ∈ T` divides `k / 2`, and `t ∈ T.erase z` has
`1 + t = 2 ^ (1 + t).factorization 2 * n`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
      let m := ∏ l ∈ T, l
      let A := u * (∏ l ∈ T, (1 + l))
      let B := (2 * b) * m
      let n := A / (A.gcd B)
      let v := B / (A.gcd B)
      let k := (n + 1).gcd v
      let P := (n + 1) / k
      5 ≤ a → 2 ≤ T.card → n.Prime → ¬ n ∣ 2 ^ a + 1 → ¬ k.Coprime m →
      (let x := P.minFac
       let y := P / x
       x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
        P = x * y ∧ v = k * ((1 + x) * (1 + y)) ∧
        let W := insert n (insert x (insert y T))
        5 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬ l ∣ b)) →
      (∃ z ∈ T, ∃ t ∈ T.erase z, 2 * z ∣ k ∧ 1 + t = 2 ^ (1 + t).factorization 2 * n) →
        P ≤ K * (v / k - P)

/-- Branching parent case: `z ∈ T` divides `k / 2`, and `t ∈ T.erase z` has `2 * (n * w) ∣ 1 + t`
for an odd prime `w ≠ n` satisfying `w ∣ c ∨ w ∈ (T.erase z).erase t`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ l ∈ b.primeFactors, (1 + l ^ b.factorization l)
      let m := ∏ l ∈ T, l
      let A := u * (∏ l ∈ T, (1 + l))
      let B := (2 * b) * m
      let n := A / (A.gcd B)
      let v := B / (A.gcd B)
      let k := (n + 1).gcd v
      let P := (n + 1) / k
      5 ≤ a → 2 ≤ T.card → n.Prime → ¬ n ∣ 2 ^ a + 1 → ¬ k.Coprime m →
      (let x := P.minFac
       let y := P / x
       x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
        P = x * y ∧ v = k * ((1 + x) * (1 + y)) ∧
        let W := insert n (insert x (insert y T))
        5 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬ l ∣ b)) →
      (∃ z ∈ T, ∃ t ∈ T.erase z, ∃ w : ℕ,
        w.Prime ∧ w ≠ 2 ∧ w ≠ n ∧ (w ∣ c ∨ w ∈ (T.erase z).erase t) ∧
        2 * z ∣ k ∧ 2 * (n * w) ∣ 1 + t) →
        P ≤ K * (v / k - P)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  let Uc := ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
  refine ⟨max (max K₁ K₂) (Uc + 1), ?_⟩
  intro a T b u m A B n v k P ha hnP hn_nseed hncop hmeta
  rcases hmeta with ⟨hxy, hxn, hyn, hxT, hyT, hnT, hPxy, hv_eq, hWcard, hWsub, hWS⟩
  let x := P.minFac
  let y := P / x
  let W := insert n (insert x (insert y T))
  have hm_pos : 0 < m := Finset.prod_pos fun l hl => by
    have hmem : l ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl))
    have := (Finset.mem_Icc.mp (hWsub hmem)).1
    omega
  have hB_pos : 0 < B := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos a) hc.pos)) hm_pos
  have hg_pos : 0 < A.gcd B := Nat.gcd_pos_of_pos_right A hB_pos
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd hB_pos (Nat.gcd_dvd_right A B)) hg_pos
  have hk_pos : 0 < k := by
    by_contra! hk0
    have : k = 0 := by omega
    rw [this, zero_mul] at hv_eq
    omega
  have hxW : x ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self x (insert y T))
  have hyW : y ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self y T))
  have hnW : n ∈ W := Finset.mem_insert_self n (insert x (insert y T))
  have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (hWsub hxW)).1
  have hy3 : 3 ≤ y := (Finset.mem_Icc.mp (hWsub hyW)).1
  have hn3 : 3 ≤ n := (Finset.mem_Icc.mp (hWsub hnW)).1
  have hxP : x.Prime := (hWS x hxW).1
  have hyP : y.Prime := (hWS y hyW).1
  have hsub_pos : 1 ≤ v / k - P := by
    have hvk : v / k = (1 + x) * (1 + y) := by
      rw [hv_eq, Nat.mul_div_cancel_left _ hk_pos]
    have hex : (1 + x) * (1 + y) = x * y + (x + y + 1) := by ring
    have hP_eq : P = x * y := hPxy
    omega
  have hcompl : A * ((1 + n) * ((1 + x) * (1 + y))) = B * (n * (x * y)) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.complete hPxy hv_eq
  have hk_dvd_n1 : k ∣ n + 1 := Nat.gcd_dvd_left (n + 1) v
  have hk_dvd_v : k ∣ v := Nat.gcd_dvd_right (n + 1) v
  have hkxy : k * (x * y) = n + 1 := by
    have hP_eq : P = x * y := hPxy
    rw [← hP_eq]
    exact Nat.mul_div_cancel' hk_dvd_n1
  have h2_dvd_n1 : 2 ∣ n + 1 := by
    obtain ⟨q, hq⟩ := hnP.odd_of_ne_two (by omega)
    exact ⟨q + 1, by omega⟩
  have h2_dvd_v : 2 ∣ v := by
    obtain ⟨q, hq⟩ := hxP.odd_of_ne_two (by omega)
    have h2x : 2 ∣ 1 + x := ⟨q + 1, by omega⟩
    rw [hv_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2x (1 + y)) k
  have h2_dvd_k : 2 ∣ k := Nat.dvd_gcd h2_dvd_n1 h2_dvd_v
  have hgkm_ne1 : k.gcd m ≠ 1 := fun h => hncop h
  let z := (k.gcd m).minFac
  have hzP : z.Prime := Nat.minFac_prime hgkm_ne1
  have hzdvd : z ∣ k.gcd m := Nat.minFac_dvd (k.gcd m)
  have hzk : z ∣ k := hzdvd.trans (Nat.gcd_dvd_left k m)
  have hzm : z ∣ m := hzdvd.trans (Nat.gcd_dvd_right k m)
  have hzT : z ∈ T := by
    obtain ⟨l, hlT, hzl⟩ := (hzP.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hzm
    have hlP : l.Prime := (hWS l (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hlT)))).1
    have hEq : z = l := ((hlP.dvd_iff_eq hzP.ne_one).mp hzl).symm
    exact hEq ▸ hlT
  have hzW : z ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT))
  have hz3 : 3 ≤ z := (Finset.mem_Icc.mp (hWsub hzW)).1
  have h2zk : 2 * z ∣ k := (Nat.coprime_two_left.mpr (hzP.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd h2_dvd_k hzk
  have h2zk_le : 2 * z ≤ k := Nat.le_of_dvd hk_pos h2zk
  have hkxy_le : 2 * z * (x * y) ≤ n + 1 := by
    rw [← hkxy]
    exact Nat.mul_le_mul_right (x * y) h2zk_le
  have hzn_lt : z < n := by
    have h1 : (1 + z + 1) + 1 ≤ n + 1 :=
      calc (1 + z + 1) + 1 = 3 + z := by ring
        _ ≤ z + z := Nat.add_le_add_right hz3 z
        _ ≤ (2 * z) * (3 * 3) := by
          calc z + z = 2 * z := (Nat.two_mul z).symm
            _ = (2 * z) * 1 := (Nat.mul_one (2 * z)).symm
            _ ≤ (2 * z) * (3 * 3) := Nat.mul_le_mul_left (2 * z) (by decide)
        _ ≤ (2 * z) * (x * y) :=
          Nat.mul_le_mul_left (2 * z) (Nat.mul_le_mul hx3 hy3)
        _ ≤ n + 1 := hkxy_le
    exact Nat.lt_of_le_of_lt (Nat.le_add_left z 1) (Nat.lt_of_succ_le (Nat.le_of_succ_le_succ h1))
  have hxn_lt : 1 + x < n := by
    have h1 : (1 + x + 1) + 1 ≤ n + 1 :=
      calc (1 + x + 1) + 1 = 3 + x := by ring
        _ ≤ x + x := Nat.add_le_add_right hx3 x
        _ ≤ (2 * 3) * (x * 3) := by
          calc x + x = 2 * x := (Nat.two_mul x).symm
            _ ≤ 18 * x := Nat.mul_le_mul_right x (by decide)
            _ = (2 * 3) * (x * 3) := by ring
        _ ≤ (2 * z) * (x * y) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz3) (Nat.mul_le_mul_left x hy3)
        _ ≤ n + 1 := hkxy_le
    exact Nat.lt_of_succ_le (Nat.le_of_succ_le_succ h1)
  have hyn_lt : 1 + y < n := by
    have h1 : (1 + y + 1) + 1 ≤ n + 1 :=
      calc (1 + y + 1) + 1 = 3 + y := by ring
        _ ≤ y + y := Nat.add_le_add_right hy3 y
        _ ≤ (2 * 3) * (3 * y) := by
          calc y + y = 2 * y := (Nat.two_mul y).symm
            _ ≤ 18 * y := Nat.mul_le_mul_right y (by decide)
            _ = (2 * 3) * (3 * y) := by ring
        _ ≤ (2 * z) * (x * y) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz3) (Nat.mul_le_mul_right y hx3)
        _ ≤ n + 1 := hkxy_le
    exact Nat.lt_of_succ_le (Nat.le_of_succ_le_succ h1)
  have hn_dvd_A : n ∣ A := by
    have hn_rhs : n ∣ B * (n * (x * y)) := dvd_mul_of_dvd_right (dvd_mul_right n (x * y)) B
    rw [← hcompl] at hn_rhs
    have hnot1 : ¬ n ∣ 1 + n := fun hd =>
      hnP.not_dvd_one ((Nat.dvd_add_right (dvd_refl n)).mp (Nat.add_comm 1 n ▸ hd))
    have hnotx : ¬ n ∣ 1 + x := fun hd =>
      Nat.not_le_of_gt hxn_lt (Nat.le_of_dvd (by positivity) hd)
    have hnoty : ¬ n ∣ 1 + y := fun hd =>
      Nat.not_le_of_gt hyn_lt (Nat.le_of_dvd (by positivity) hd)
    have hn_left := (hnP.dvd_mul.mp hn_rhs).resolve_right fun hd => by
      rcases hnP.dvd_mul.mp hd with h1 | h23
      · exact hnot1 h1
      · exact (hnP.dvd_mul.mp h23).elim hnotx hnoty
    exact hn_left
  by_cases hnu : n ∣ u
  · obtain ⟨l, hlb, hnl⟩ := (hnP.prime.dvd_finsetProd_iff (fun t : ℕ => 1 + t ^ b.factorization t)).mp hnu
    have hlP : l.Prime := Nat.prime_of_mem_primeFactors hlb
    have hlb_dvd : l ∣ 2 ^ a * c := Nat.dvd_of_mem_primeFactors hlb
    have hnl2a : ¬ l ∣ 2 ^ a := by
      intro hl2a
      have hl2d : l ∣ 2 := hlP.dvd_of_dvd_pow hl2a
      have hl2 : l = 2 := ((Nat.prime_two.dvd_iff_eq hlP.ne_one).mp hl2d).symm
      have h2nc : ¬ 2 ∣ c := by obtain ⟨q, hq⟩ := hc; omega
      have hval2 : b.factorization 2 = a := by
        dsimp [b]
        rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
          Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd h2nc, Nat.add_zero]
      rw [hl2, hval2] at hnl
      exact hn_nseed (by simpa only [add_comm 1 (2 ^ a)] using hnl)
    have hlc : l ∣ c := (hlP.coprime_iff_not_dvd.mpr hnl2a).dvd_of_dvd_mul_left hlb_dvd
    have hlcpf : l ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hlP, hlc, hc.pos.ne'⟩
    have hvall : b.factorization l = c.factorization l := by
      dsimp [b]
      rw [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnl2a, Nat.zero_add]
    have hnUc : n ∣ Uc := by
      rw [hvall] at hnl
      exact hnl.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1 + t ^ c.factorization t) hlcpf)
    have hUc_pos : 0 < Uc := Finset.prod_pos fun _ _ => by omega
    have hn_le_Uc : n ≤ Uc := Nat.le_of_dvd hUc_pos hnUc
    have hP_le : P ≤ Uc + 1 := (Nat.div_le_self (n + 1) k).trans (by omega)
    have hP_mul : P ≤ (Uc + 1) * (v / k - P) :=
      hP_le.trans (Nat.le_mul_of_pos_right (Uc + 1) hsub_pos)
    exact hP_mul.trans (Nat.mul_le_mul_right (v / k - P) (le_max_right _ _))
  · have hnT_prod : n ∣ ∏ l ∈ T, (1 + l) :=
      (hnP.coprime_iff_not_dvd.mpr hnu).dvd_of_dvd_mul_left hn_dvd_A
    obtain ⟨t, htT, hnt⟩ := (hnP.prime.dvd_finsetProd_iff (fun l : ℕ => 1 + l)).mp hnT_prod
    have htW : t ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem htT))
    have htP : t.Prime := (hWS t htW).1
    have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hWsub htW)).1
    have h2t : 2 ∣ 1 + t := by
      obtain ⟨q, hq⟩ := htP.odd_of_ne_two (by omega)
      exact ⟨q + 1, by omega⟩
    have h2nt : 2 * n ∣ 1 + t :=
      (Nat.coprime_two_left.mpr (hnP.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd h2t hnt
    have hnt_lt : n < t := by
      have := Nat.le_of_dvd (by omega) h2nt
      omega
    have htz_ne : t ≠ z := by omega
    have ht_erz : t ∈ T.erase z := Finset.mem_erase.mpr ⟨htz_ne, htT⟩
    have hT2 : 2 ≤ T.card := by
      have hsub2 : ({z, t} : Finset ℕ) ⊆ T := by
        intro s hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl <;> assumption
      have hcard2 : ({z, t} : Finset ℕ).card = 2 :=
        Finset.card_pair (fun h => htz_ne h.symm)
      exact hcard2 ▸ Finset.card_le_card hsub2
    have hy_not_T : y ∉ T := hyT
    have hx_not_yT : x ∉ insert y T := by
      simp only [Finset.mem_insert]
      exact fun h => h.elim hxy hxT
    have hn_not_xyT : n ∉ insert x (insert y T) := by
      simp only [Finset.mem_insert]
      intro h
      rcases h with h1 | h1 | h1
      · exact hxn h1.symm
      · exact hyn h1.symm
      · exact hnT h1
    have hW5 : 5 ≤ W.card := by
      dsimp [W]
      rw [Finset.card_insert_of_notMem hn_not_xyT,
        Finset.card_insert_of_notMem hx_not_yT,
        Finset.card_insert_of_notMem hy_not_T]
      omega
    have hW_prod1 : ∏ l ∈ W, (1 + l) = (1 + n) * ((1 + x) * ((1 + y) * ∏ l ∈ T, (1 + l))) := by
      dsimp [W]
      rw [Finset.prod_insert hn_not_xyT, Finset.prod_insert hx_not_yT, Finset.prod_insert hy_not_T]
    have hW_prod0 : ∏ l ∈ W, l = n * (x * (y * ∏ l ∈ T, l)) := by
      dsimp [W]
      rw [Finset.prod_insert hn_not_xyT, Finset.prod_insert hx_not_yT, Finset.prod_insert hy_not_T]
    have hW_bal : u * (∏ l ∈ W, (1 + l)) = (2 * b) * ∏ l ∈ W, l := by
      rw [hW_prod1, hW_prod0]
      calc u * ((1 + n) * ((1 + x) * ((1 + y) * ∏ l ∈ T, (1 + l))))
          = (u * ∏ l ∈ T, (1 + l)) * ((1 + n) * ((1 + x) * (1 + y))) := by ring
        _ = ((2 * b) * ∏ l ∈ T, l) * (n * (x * y)) := hcompl
        _ = (2 * b) * (n * (x * (y * ∏ l ∈ T, l))) := by ring
    have hseed : (2 ^ a + 1) * (∏ l ∈ W, ordCompl[2] (1 + l)) ∣ c * ∏ l ∈ W, l :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc W hW_bal
    have hn_ordt : n ∣ ordCompl[2] (1 + t) := by
      have hcop2n : Nat.Coprime n (2 ^ (1 + t).factorization 2) :=
        (hnP.coprime_iff_not_dvd.mpr fun h => by
          have := (Nat.prime_two.dvd_iff_eq hnP.ne_one).mp h
          omega).pow_right _
      have h1 : n ∣ 2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]
        exact hnt
      exact hcop2n.dvd_of_dvd_mul_left h1
    let d := ordCompl[2] (1 + t) / n
    have hnd_eq : n * d = ordCompl[2] (1 + t) := Nat.mul_div_cancel' hn_ordt
    have hmeta5 : x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧
        P = x * y ∧ v = k * ((1 + x) * (1 + y)) ∧
        5 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬ l ∣ b) :=
      ⟨hxy, hxn, hyn, hxT, hyT, hnT, hPxy, hv_eq, hW5, hWsub, hWS⟩
    by_cases hd1 : d = 1
    · have hord_eq : ordCompl[2] (1 + t) = n := by
        rw [← hnd_eq, hd1, mul_one]
      have hdyad : 1 + t = 2 ^ (1 + t).factorization 2 * n := by
        rw [← hord_eq, Nat.ordProj_mul_ordCompl_eq_self]
      have hres := hK₁ a T ha hT2 hnP hn_nseed hncop hmeta5 ⟨z, hzT, t, ht_erz, h2zk, hdyad⟩
      exact hres.trans (Nat.mul_le_mul_right (v / k - P) ((le_max_left K₁ K₂).trans (le_max_left _ _)))
    · let w := d.minFac
      have hwP : w.Prime := Nat.minFac_prime hd1
      have hwd : w ∣ d := Nat.minFac_dvd d
      have hnw_ordt : n * w ∣ ordCompl[2] (1 + t) := by
        rw [← hnd_eq]
        exact Nat.mul_dvd_mul_left n hwd
      have hw_ordt : w ∣ ordCompl[2] (1 + t) := (dvd_mul_left w n).trans hnw_ordt
      have hw_not2 : w ≠ 2 := by
        intro hw2
        rw [hw2] at hw_ordt
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hw_ordt
      have h2nw_t : 2 * (n * w) ∣ 1 + t := by
        have hcop2 : Nat.Coprime 2 (n * w) :=
          Nat.coprime_two_left.mpr ((hnP.odd_of_ne_two (by omega)).mul (hwP.odd_of_ne_two hw_not2))
        have hnw_t : n * w ∣ 1 + t := hnw_ordt.trans (Nat.ordCompl_dvd (1 + t) 2)
        exact hcop2.mul_dvd_of_dvd_of_dvd h2t hnw_t
      have hW_primes : ∀ l ∈ W, l.Prime := fun l hl => (hWS l hl).1
      have hw_ne_n : w ≠ n := by
        intro hwn
        have hnn_ordt : n * n ∣ ordCompl[2] (1 + t) := by
          rw [hwn] at hnw_ordt
          exact hnw_ordt
        have hnn_all : n * n ∣ c * ∏ l ∈ W, l :=
          (hnn_ordt.trans (Finset.dvd_prod_of_mem (fun l => ordCompl[2] (1 + l)) htW)).trans
            ((dvd_mul_left _ (2 ^ a + 1)).trans hseed)
        have hnc : n ∣ c := dvd_c_of_sq_dvd_c_mul_prod hW_primes hnP hnn_all
        exact (hWS n hnW).2 (dvd_mul_of_dvd_right hnc _)
      have hw_loc : w ∣ c ∨ w ∈ (T.erase z).erase t := by
        by_cases hwc : w ∣ c
        · exact Or.inl hwc
        · have hw_all : w ∣ c * ∏ l ∈ W, l :=
            (hw_ordt.trans (Finset.dvd_prod_of_mem (fun l => ordCompl[2] (1 + l)) htW)).trans
              ((dvd_mul_left _ (2 ^ a + 1)).trans hseed)
          have hwW : w ∈ W := mem_S_of_dvd_c_mul_prod hW_primes hwP hwc hw_all
          have hw_ne_t : w ≠ t := by
            intro hwt
            have hwt_dvd : t ∣ 1 + t := by
              rw [hwt] at h2nw_t
              exact (dvd_mul_left t (2 * n)).trans (by simpa [mul_assoc] using h2nw_t)
            have ht1 : t ∣ 1 := (Nat.dvd_add_right (dvd_refl t)).mp (Nat.add_comm 1 t ▸ hwt_dvd)
            exact htP.not_dvd_one ht1
          have hw_not_div_n1 : ∀ q0 ∈ W, q0 ∣ n + 1 → w ≠ q0 := by
            intro q0 hq0W hq0_n1 hweq
            have hq0P : q0.Prime := (hWS q0 hq0W).1
            have hq0_3 : 3 ≤ q0 := (Finset.mem_Icc.mp (hWsub hq0W)).1
            have hcop2q0 : Nat.Coprime q0 (2 ^ (1 + n).factorization 2) :=
              (hq0P.coprime_iff_not_dvd.mpr fun h => by
                have := (Nat.prime_two.dvd_iff_eq hq0P.ne_one).mp h
                omega).pow_right _
            have hq0_ordn : q0 ∣ ordCompl[2] (1 + n) := by
              have h1 : q0 ∣ 2 ^ (1 + n).factorization 2 * ordCompl[2] (1 + n) := by
                rw [Nat.ordProj_mul_ordCompl_eq_self]
                simpa [add_comm 1 n] using hq0_n1
              exact hcop2q0.dvd_of_dvd_mul_left h1
            have hw_ordn : w ∣ ordCompl[2] (1 + n) := hweq ▸ hq0_ordn
            have hnt_ne : n ≠ t := hnt_lt.ne
            have hpair : ordCompl[2] (1 + n) * ordCompl[2] (1 + t) ∣ ∏ l ∈ W, ordCompl[2] (1 + l) := by
              rw [← Finset.mul_prod_erase W _ hnW,
                ← Finset.mul_prod_erase (W.erase n) _ (Finset.mem_erase.mpr ⟨hnt_ne.symm, htW⟩),
                ← mul_assoc]
              exact dvd_mul_right _ _
            have hww : w * w ∣ c * ∏ l ∈ W, l :=
              ((Nat.mul_dvd_mul hw_ordn hw_ordt).trans hpair).trans
                ((dvd_mul_left _ (2 ^ a + 1)).trans hseed)
            exact hwc (dvd_c_of_sq_dvd_c_mul_prod hW_primes hwP hww)
          have hxy_n1 : x * y ∣ n + 1 := ⟨k, by rw [← hkxy, mul_comm]⟩
          have hw_ne_x : w ≠ x := hw_not_div_n1 x hxW ((dvd_mul_right x y).trans hxy_n1)
          have hw_ne_y : w ≠ y := hw_not_div_n1 y hyW ((dvd_mul_left y x).trans hxy_n1)
          have hw_ne_z : w ≠ z := hw_not_div_n1 z hzW (hzk.trans hk_dvd_n1)
          have hwT : w ∈ T := by
            simp only [W, Finset.mem_insert] at hwW
            rcases hwW with h | h | h | h
            · exact False.elim (hw_ne_n h)
            · exact False.elim (hw_ne_x h)
            · exact False.elim (hw_ne_y h)
            · exact h
          exact Or.inr (Finset.mem_erase.mpr ⟨hw_ne_t, Finset.mem_erase.mpr ⟨hw_ne_z, hwT⟩⟩)
      have hres := hK₂ a T ha hT2 hnP hn_nseed hncop hmeta5 ⟨z, hzT, t, ht_erz, w, hwP, hw_not2, hw_ne_n, hw_loc, h2zk, h2nw_t⟩
      exact hres.trans (Nat.mul_le_mul_right (v / k - P) ((le_max_right K₁ K₂).trans (le_max_left _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R1
